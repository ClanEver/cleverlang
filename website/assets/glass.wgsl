// CleverLang 6-Act Optical Refractive Crystal Prism Shader (WebGPU WGSL)
// Clear optics: low roughness (0.04-0.08), Schlick Fresnel rim highlights,
// subtle RGB chromatic dispersion along curved prism bevels on #FAFAFA canvas.
// 3-state optical light coupling:
//   - Velocity (default): focused Vermilion (#FF4D00) refractive beam
//   - Verified / Trust:   crisp Emerald (#10B981) optical glint
//   - Trap / Fracture:    sharp Crimson (#DC2626) fracture stress lines

struct Uniforms {
  res: vec2<f32>,
  mouse: vec2<f32>,
  time: f32,
  verified: f32,
  fracture: f32,
  ior: f32,
  scroll: f32,
  pad0: f32,
  pad1: f32,
  pad2: f32,
};

@group(0) @binding(0) var<uniform> u: Uniforms;

@vertex
fn vs(@builtin(vertex_index) idx: u32) -> @builtin(position) vec4<f32> {
  var pos = array<vec2<f32>, 3>(
    vec2<f32>(-1.0, -3.0),
    vec2<f32>( 3.0,  1.0),
    vec2<f32>(-1.0,  1.0)
  );
  return vec4<f32>(pos[idx], 0.0, 1.0);
}

// Smooth optical prism potential that glides with scroll across all 6 Acts
fn prismField(p: vec2<f32>, t: f32, m: vec2<f32>, scr: f32, frac: f32) -> f32 {
  let drift = scr * 1.45;
  let c1 = vec2<f32>(0.24 + 0.14 * sin(t * 0.34 + drift), 0.22 + 0.10 * cos(t * 0.29 + drift * 0.7));
  let c2 = vec2<f32>(0.78 + 0.12 * cos(t * 0.27 - drift * 0.9), 0.30 + 0.12 * sin(t * 0.33 + drift * 0.5));
  let c3 = mix(vec2<f32>(0.50 + 0.14 * sin(t * 0.21 + drift * 1.2), 0.72 + 0.09 * cos(t * 0.25 - drift)), m, 0.32);

  var v = 0.0;
  v += 0.044 / (dot(p - c1, p - c1) + 0.046);
  v += 0.042 / (dot(p - c2, p - c2) + 0.054);
  v += 0.054 / (dot(p - c3, p - c3) + 0.046);

  // Subtle crystalline facet ripple; sharpens immediately under Crimson fracture
  let facet = sin(p.x * 14.0 + t * 0.6 + drift * 2.0) * cos(p.y * 11.0 - t * 0.45) * (0.020 + 0.14 * frac);
  return v + facet;
}

@fragment
fn fs(@builtin(position) frag: vec4<f32>) -> @location(0) vec4<f32> {
  let uv = frag.xy / u.res;
  let aspect = u.res.x / max(u.res.y, 1.0);
  let p = vec2<f32>((uv.x - 0.5) * aspect + 0.5, uv.y);
  let m = vec2<f32>((u.mouse.x - 0.5) * aspect + 0.5, u.mouse.y);

  let eps = 0.0032;
  let f  = prismField(p, u.time, m, u.scroll, u.fracture);
  let fx = (prismField(p + vec2<f32>(eps, 0.0), u.time, m, u.scroll, u.fracture) - f) / eps;
  let fy = (prismField(p + vec2<f32>(0.0, eps), u.time, m, u.scroll, u.fracture) - f) / eps;
  let nrm = normalize(vec3<f32>(-fx * 0.17, -fy * 0.17, 1.0));
  let grad = length(vec2<f32>(fx, fy));

  // Schlick Fresnel with live IOR uniform (crown glass 1.48 default)
  let ior = clamp(u.ior, 1.10, 2.00);
  let f0s = (ior - 1.0) / (ior + 1.0);
  let f0 = f0s * f0s;
  let fresnel = f0 + (1.0 - f0) * pow(clamp(1.0 - nrm.z, 0.0, 1.0), 4.6);

  // Chromatic dispersion edge separation along refracted bevels
  let disp = (1.0 - 1.0 / ior) * 0.019;
  let fR = prismField(p + nrm.xy * disp, u.time, m, u.scroll, u.fracture);
  let fG = f;
  let fB = prismField(p - nrm.xy * disp, u.time, m, u.scroll, u.fracture);
  let dispEdge = clamp(abs(fR - fB) * 0.85 + abs(fR - fG) * 0.45, 0.0, 1.0);

  // Cursor-focused optical beam (tight specular focus, low roughness ~0.05)
  let beamDist = length(p - m);
  let cursorBeam = exp(-beamDist * beamDist * 5.8) * smoothstep(0.60, 1.55, f);

  let caustic = smoothstep(0.96, 2.35, f);
  let rim = smoothstep(0.85, 3.65, grad) * smoothstep(0.65, 1.38, f);
  let sharpSpec = pow(clamp(1.0 - abs(f - 1.30) * 2.8, 0.0, 1.0), 4.5);
  let crack = smoothstep(0.80, 0.97, abs(sin((p.x * 28.0 - p.y * 22.0) + f * 8.0))) * u.fracture;

  // Exact palette anchors: #FAFAFA, #FFF1EB, #FF4D00, #10B981, #DC2626
  let canvasCol = vec3<f32>(0.9804, 0.9804, 0.9804);
  let warmTint  = vec3<f32>(1.0000, 0.9451, 0.9216);
  let vermilion = vec3<f32>(1.0000, 0.3020, 0.0000);
  let emerald   = vec3<f32>(0.0627, 0.7255, 0.5059);
  let crimson   = vec3<f32>(0.8627, 0.1490, 0.1490);

  let baseBeam = mix(vermilion, emerald, clamp(u.verified, 0.0, 1.0));
  let activeBeam = mix(baseBeam, crimson, clamp(u.fracture, 0.0, 1.0));

  var col = mix(canvasCol, warmTint, clamp(caustic * 0.46 * (1.0 - u.verified * 0.55), 0.0, 0.46));
  col = mix(col, activeBeam, clamp(rim * 0.17 + fresnel * 0.10 + dispEdge * 0.20 + cursorBeam * 0.16, 0.0, 0.30));
  col = mix(col, crimson, clamp(crack * 0.32, 0.0, 0.34));
  col = mix(col, vec3<f32>(1.0, 1.0, 1.0), clamp(sharpSpec * 0.44, 0.0, 0.44));

  return vec4<f32>(col, 1.0);
}
