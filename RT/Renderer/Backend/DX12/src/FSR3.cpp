#include "FSR3.h"
#include "GlobalDX.h"
#include "Resource.h"

#include "ffx_api/ffx_api.h"
#include "ffx_api/dx12/ffx_api_dx12.h"
#include "ffx_api/ffx_upscale.h"
#include "ffx_api/ffx_framegeneration.h"

#include <cmath>

using namespace RT;

static float FsrModeScalingFactors[FSR_MODE_NUM_MODES] = { 1.0f, 1.5f, 1.7f, 2.0f, 3.0f };

#define FFX_CALL(ffx_code_) \
    do { \
		ffxReturnCode_t ffx_code = ffx_code_; \
		if (ffx_code != FFX_API_RETURN_OK) \
		{ \
			RT_FATAL_ERROR(RT_ArenaPrintF(&g_thread_arena, "FSR threw an error with code: %u", ffx_code_)); \
		} \
	} \
	while (false)

static void FSR2_MessageCallback(uint32_t type, const wchar_t* message)
{
	if (type == FFX_API_MESSAGE_TYPE_ERROR)
	{
		// TODO: Eh.. we cant use RT_FATAL_ERROR with wide chars yet
		OutputDebugStringW(message);
		__debugbreak();
		ExitProcess(1);
	}
	else if (type == FFX_API_MESSAGE_TYPE_WARNING)
	{
		OutputDebugStringW(message);
	}
}

struct Data
{
#ifdef interface
#undef interface
#endif
	ffxCreateContextDescUpscale context_desc;
	ffxCreateBackendDX12Desc backend_desc;
	ffxContext context;
} static data;

void FSR3::Init(ID3D12Device5* device)
{
	// FSR context description
	data.context_desc.header.type = FFX_API_CREATE_CONTEXT_DESC_TYPE_UPSCALE;
	data.context_desc.maxRenderSize = { g_d3d.output_width, g_d3d.output_height };
	data.context_desc.maxUpscaleSize = { g_d3d.output_width, g_d3d.output_height };
	data.context_desc.fpMessage = FSR2_MessageCallback;
	data.context_desc.flags = FFX_UPSCALE_ENABLE_HIGH_DYNAMIC_RANGE | FFX_UPSCALE_ENABLE_AUTO_EXPOSURE;
	
	// DX12 backend
	data.backend_desc.header.type = FFX_API_CREATE_CONTEXT_DESC_TYPE_BACKEND_DX12;
	data.backend_desc.device = device;

	data.context_desc.header.pNext = &data.backend_desc.header;

	FFX_CALL(ffxCreateContext(&data.context, &data.context_desc.header, nullptr));
}

void FSR3::Exit()
{
	FFX_CALL(ffxDestroyContext(&data.context, nullptr));
}

void FSR3::Dispatch(ID3D12CommandList* command_list, ID3D12Resource* rt_color, ID3D12Resource* rt_depth,
	ID3D12Resource* rt_motion_vector, ID3D12Resource* rt_reactive, ID3D12Resource* rt_output, uint32_t render_width, uint32_t render_height,
	float camera_jitter_x, float camera_jitter_y, float camera_near, float camera_far, float camera_vfov_angle, float delta_time, bool reset)
{
	ffxDispatchDescUpscale dispatch_desc = {};
	dispatch_desc.header.type = FFX_API_DISPATCH_DESC_TYPE_UPSCALE;
	dispatch_desc.commandList = command_list;
	dispatch_desc.color = ffxApiGetResourceDX12(rt_color, FFX_API_RESOURCE_STATE_COMPUTE_READ);
	dispatch_desc.depth = ffxApiGetResourceDX12(rt_depth, FFX_API_RESOURCE_STATE_COMPUTE_READ);
	dispatch_desc.motionVectors = ffxApiGetResourceDX12(rt_motion_vector, FFX_API_RESOURCE_STATE_COMPUTE_READ);
	dispatch_desc.reactive = ffxApiGetResourceDX12(rt_reactive, FFX_API_RESOURCE_STATE_COMPUTE_READ);
	dispatch_desc.exposure = ffxApiGetResourceDX12(nullptr, FFX_API_RESOURCE_STATE_COMPUTE_READ);
	dispatch_desc.transparencyAndComposition = ffxApiGetResourceDX12(nullptr, FFX_API_RESOURCE_STATE_COMPUTE_READ);
	dispatch_desc.output = ffxApiGetResourceDX12(rt_output, FFX_API_RESOURCE_STATE_COMPUTE_READ);
	// Jitter offsets can be calculated using ffxFsr2GetJitterPhaseCount and ffxFsr2GetJitterOffset
	// However we can also supply our own, which we already have implemented, so we will use our own halton sequence
	dispatch_desc.jitterOffset.x = camera_jitter_x / (float)render_width;
	dispatch_desc.jitterOffset.y = camera_jitter_y / (float)render_height;
	dispatch_desc.motionVectorScale.x = (float)render_width;
	dispatch_desc.motionVectorScale.y = (float)render_height;
	// Used to reset the temporal accumulation in case of jump cuts
	dispatch_desc.reset = reset;
	dispatch_desc.enableSharpening = false;
	dispatch_desc.sharpness = 0.0;
	dispatch_desc.frameTimeDelta = delta_time;
	dispatch_desc.preExposure = 1.0;
	dispatch_desc.renderSize.width = render_width;
	dispatch_desc.renderSize.height = render_height;
	dispatch_desc.cameraFar = camera_far;
	dispatch_desc.cameraNear = camera_near;
	dispatch_desc.cameraFovAngleVertical = camera_vfov_angle;

	FFX_CALL(ffxDispatch(&data.context, &dispatch_desc.header));
}

void FSR3::AdjustRenderResolutionForFSRMode(uint32_t output_width, uint32_t output_height, uint32_t& render_width, uint32_t& render_height)
{
	switch (g_d3d.amd_fsr2_mode)
	{
	case FSR_MODE_NO_UPSCALING:
	{
		render_width = output_width;
		render_height = output_height;
		break;
	}
	case FSR_MODE_QUALITY:
	{
		render_width = (uint32_t)((float)output_width / FsrModeScalingFactors[FSR_MODE_QUALITY]);
		render_height = (uint32_t)((float)output_height / FsrModeScalingFactors[FSR_MODE_QUALITY]);
		break;
	}
	case FSR_MODE_BALANCED:
	{
		render_width = (uint32_t)((float)output_width / FsrModeScalingFactors[FSR_MODE_BALANCED]);
		render_height = (uint32_t)((float)output_height / FsrModeScalingFactors[FSR_MODE_BALANCED]);
		break;
	}
	case FSR_MODE_PERFORMANCE:
	{
		render_width = (uint32_t)((float)output_width / FsrModeScalingFactors[FSR_MODE_PERFORMANCE]);
		render_height = (uint32_t)((float)output_height / FsrModeScalingFactors[FSR_MODE_PERFORMANCE]);
		break;
	}
	case FSR_MODE_ULTRA_PERFORMANCE:
	{
		render_width = (uint32_t)((float)output_width / FsrModeScalingFactors[FSR_MODE_ULTRA_PERFORMANCE]);
		render_height = (uint32_t)((float)output_height / FsrModeScalingFactors[FSR_MODE_ULTRA_PERFORMANCE]);
		break;
	}
	}

	render_width = std::max(render_width, 1u);
	render_height = std::max(render_height, 1u);
}

void FSR3::RescaleResolutionForFSRMode(uint32_t& width, uint32_t& height)
{
	width = (uint32_t)((float)width / FsrModeScalingFactors[g_d3d.amd_fsr2_mode]);
	height = (uint32_t)((float)height / FsrModeScalingFactors[g_d3d.amd_fsr2_mode]);
}

RT_Vec2 FSR3::GetMipBiasForFSRMode(uint32_t output_width, uint32_t output_height, uint32_t render_width, uint32_t render_height)
{
	return RT_Vec2Make(std::log2f((float)render_width / (float)output_width) - 1.0f, std::log2f((float)render_height / (float)output_height) - 1.0f);
}

void FSR3::OnWindowResize(uint32_t width, uint32_t height)
{
	width = std::max(width, 2u);
	height = std::max(height, 2u);

	FFX_CALL(ffxDestroyContext(&data.context, nullptr));

	data.context_desc.maxUpscaleSize = { width, height };
	data.context_desc.maxRenderSize = { width, height };
	FFX_CALL(ffxCreateContext(&data.context, &data.context_desc.header, nullptr));
}
