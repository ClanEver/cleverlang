// Spring-Damped 6-Act Optical Refractive Crystal Prism Engine
// Driven live by Clever-compiled JS physics (`website/generated/site_engine.mjs` -> `api.stepSpring`)
// AND Clever-compiled WebGPU WGSL compute (`website/generated/glass_field.wgsl` -> `glassField`)!
// Fallback chain: WebGPU (Clever WGSL Compute + Composite) -> WebGL2 -> Static Optical SVG

import { instantiate } from '../generated/site_engine.mjs';

const { api: clvPhysics } = instantiate();

const COMPOSITE_WGSL = `
struct Uniforms {
  res: vec2<f32>,
  mouse: vec2<f32>,
  time: f32,
  verified: f32,
  fracture: f32,
  ior: f32,
  scroll: f32,
  fieldW: f32,
  fieldH: f32,
  hasCompute: f32,
};

@group(0) @binding(0) var<uniform> u: Uniforms;
@group(0) @binding(1) var<storage, read> clvField: array<f32>;

@vertex
fn vs(@builtin(vertex_index) idx: u32) -> @builtin(position) vec4<f32> {
  var pos = array<vec2<f32>, 3>(
    vec2<f32>(-1.0, -3.0),
    vec2<f32>( 3.0,  1.0),
    vec2<f32>(-1.0,  1.0)
  );
  return vec4<f32>(pos[idx], 0.0, 1.0);
}

fn prismField(p: vec2<f32>, t: f32, m: vec2<f32>, scr: f32, frac: f32) -> f32 {
  let drift = scr * 1.45;
  let c1 = vec2<f32>(0.24 + 0.14 * sin(t * 0.34 + drift), 0.22 + 0.10 * cos(t * 0.29 + drift * 0.7));
  let c2 = vec2<f32>(0.78 + 0.12 * cos(t * 0.27 - drift * 0.9), 0.30 + 0.12 * sin(t * 0.33 + drift * 0.5));
  let c3 = mix(vec2<f32>(0.50 + 0.14 * sin(t * 0.21 + drift * 1.2), 0.72 + 0.09 * cos(t * 0.25 - drift)), m, 0.32);
  var v = 0.044 / (dot(p - c1, p - c1) + 0.046)
        + 0.042 / (dot(p - c2, p - c2) + 0.054)
        + 0.054 / (dot(p - c3, p - c3) + 0.046);
  return v + sin(p.x * 14.0 + t * 0.6 + drift * 2.0) * cos(p.y * 11.0 - t * 0.45) * (0.020 + 0.14 * frac);
}

fn sampleClvCompute(uv: vec2<f32>) -> vec3<f32> {
  let fw = u32(max(u.fieldW, 1.0));
  let fh = u32(max(u.fieldH, 1.0));
  let x = min(fw - 1u, u32(clamp(uv.x, 0.0, 0.999) * u.fieldW));
  let y = min(fh - 1u, u32(clamp(uv.y, 0.0, 0.999) * u.fieldH));
  let base = (y * fw + x) * 4u;
  return vec3<f32>(clvField[base], clvField[base + 1u], clvField[base + 2u]);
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

  let ior = clamp(u.ior, 1.10, 2.00);
  let f0s = (ior - 1.0) / (ior + 1.0);
  let f0 = f0s * f0s;
  let fresnel = f0 + (1.0 - f0) * pow(clamp(1.0 - nrm.z, 0.0, 1.0), 4.6);
  let disp = (1.0 - 1.0 / ior) * 0.019;
  let dispEdge = clamp(abs(prismField(p + nrm.xy * disp, u.time, m, u.scroll, u.fracture) - prismField(p - nrm.xy * disp, u.time, m, u.scroll, u.fracture)) * 0.9, 0.0, 1.0);

  let beamDist = length(p - m);
  let cursorBeam = exp(-beamDist * beamDist * 5.8) * smoothstep(0.60, 1.55, f);
  let caustic = smoothstep(0.96, 2.35, f);
  let rim = smoothstep(0.85, 3.65, grad) * smoothstep(0.65, 1.38, f);
  let sharpSpec = pow(clamp(1.0 - abs(f - 1.30) * 2.8, 0.0, 1.0), 4.5);
  let crack = smoothstep(0.80, 0.97, abs(sin((p.x * 28.0 - p.y * 22.0) + f * 8.0))) * u.fracture;

  let canvasCol = vec3<f32>(0.9804, 0.9804, 0.9804);
  let warmTint  = vec3<f32>(1.0000, 0.9451, 0.9216);
  let vermilion = vec3<f32>(1.0000, 0.3020, 0.0000);
  let emerald   = vec3<f32>(0.0627, 0.7255, 0.5059);
  let crimson   = vec3<f32>(0.8627, 0.1490, 0.1490);

  // Blend in the real Clever-compiled WGSL glassField compute buffer when active
  var baseCanvas = canvasCol;
  if (u.hasCompute > 0.5) {
    let computed = sampleClvCompute(uv);
    baseCanvas = mix(canvasCol, computed, 0.55);
  }

  let activeBeam = mix(mix(vermilion, emerald, clamp(u.verified, 0.0, 1.0)), crimson, clamp(u.fracture, 0.0, 1.0));
  var col = mix(baseCanvas, warmTint, clamp(caustic * 0.40 * (1.0 - u.verified * 0.55), 0.0, 0.42));
  col = mix(col, activeBeam, clamp(rim * 0.17 + fresnel * 0.10 + dispEdge * 0.20 + cursorBeam * 0.16, 0.0, 0.30));
  col = mix(col, crimson, clamp(crack * 0.32, 0.0, 0.34));
  col = mix(col, vec3<f32>(1.0, 1.0, 1.0), clamp(sharpSpec * 0.44, 0.0, 0.44));
  return vec4<f32>(col, 1.0);
}`;

const state = {
  mouseTargetX: 0.5,
  mouseTargetY: 0.32,
  mouseX: 0.5,
  mouseY: 0.32,
  scrollTarget: 0.0,
  scrollCurr: 0.0,
  verifiedTarget: 0.0,
  verifiedCurr: 0.0,
  fractureTarget: 0.0,
  fractureCurr: 0.0,
  iorTarget: 1.48,
  iorCurr: 1.48,
  reducedMotion: false
};

export function setGlassMode(mode) {
  if (mode === 'trap') {
    state.fractureTarget = 1.0;
    state.verifiedTarget = 0.0;
  } else if (mode === 'verified') {
    state.fractureTarget = 0.0;
    state.verifiedTarget = 1.0;
  } else {
    state.fractureTarget = 0.0;
    state.verifiedTarget = 0.0;
  }
  const dot = document.getElementById('engine-dot');
  if (dot) {
    dot.classList.toggle('mode-verified', mode === 'verified');
    dot.classList.toggle('mode-trap', mode === 'trap');
  }
}

export function setGlassIor(ior) {
  const num = Number(ior);
  if (!Number.isNaN(num)) {
    state.iorTarget = Math.max(1.10, Math.min(2.00, num));
  }
}

// Every frame calls the REAL Clever-compiled `stepSpring` function from `site_engine.mjs`!
function stepSprings() {
  const k = state.reducedMotion ? 1.0 : 0.085;
  const fk = state.reducedMotion ? 1.0 : 0.11;
  state.mouseX = clvPhysics.stepSpring(state.mouseX, state.mouseTargetX, k);
  state.mouseY = clvPhysics.stepSpring(state.mouseY, state.mouseTargetY, k);
  state.scrollCurr = clvPhysics.stepSpring(state.scrollCurr, state.scrollTarget, k);
  state.verifiedCurr = clvPhysics.stepSpring(state.verifiedCurr, state.verifiedTarget, k);
  state.fractureCurr = clvPhysics.stepSpring(state.fractureCurr, state.fractureTarget, fk);
  state.iorCurr = clvPhysics.stepSpring(state.iorCurr, state.iorTarget, k);
}

const f32View = new Float32Array(1);
const u32View = new Uint32Array(f32View.buffer);
function floatToU32Bits(val) {
  f32View[0] = val;
  return u32View[0];
}

async function startWebGPU(canvas, badge) {
  if (!navigator.gpu) return false;
  const adapter = await navigator.gpu.requestAdapter();
  if (!adapter) return false;
  const device = await adapter.requestDevice();
  const ctx = canvas.getContext('webgpu');
  if (!ctx) return false;

  const format = navigator.gpu.getPreferredCanvasFormat();
  ctx.configure({ device, format, alphaMode: 'opaque' });

  // Load real compiler-emitted WGSL (`website/generated/glass_field.wgsl`)
  const FW = 128;
  const FH = 72;
  const TOTAL_PX = FW * FH;
  const OUT_FLOATS = TOTAL_PX * 4;
  let computePipeline = null;
  let computeBindGroup = null;
  let computeParamsBuf = null;
  let hasCompute = 0.0;

  const fieldBuf = device.createBuffer({
    size: OUT_FLOATS * 4,
    usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST
  });

  try {
    const res = await fetch('generated/glass_field.wgsl');
    if (res.ok) {
      const clvWgsl = await res.text();
      const compMod = device.createShaderModule({ code: clvWgsl });
      computePipeline = device.createComputePipeline({
        layout: 'auto',
        compute: { module: compMod, entryPoint: 'glassField' }
      });
      computeParamsBuf = device.createBuffer({
        size: 32,
        usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST
      });
      const entries = [
        { binding: 0, resource: { buffer: fieldBuf } },
        { binding: 1, resource: { buffer: computeParamsBuf } }
      ];
      if (clvWgsl.includes('@binding(2)')) {
        const trapBuf = device.createBuffer({
          size: 4,
          usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST
        });
        entries.push({ binding: 2, resource: { buffer: trapBuf } });
      }
      computeBindGroup = device.createBindGroup({
        layout: computePipeline.getBindGroupLayout(0),
        entries
      });
      hasCompute = 1.0;
    }
  } catch (_) {
    hasCompute = 0.0;
  }

  const renderMod = device.createShaderModule({ code: COMPOSITE_WGSL });
  const renderPipeline = device.createRenderPipeline({
    layout: 'auto',
    vertex: { module: renderMod, entryPoint: 'vs' },
    fragment: { module: renderMod, entryPoint: 'fs', targets: [{ format }] },
    primitive: { topology: 'triangle-list' }
  });

  const uBuf = device.createBuffer({
    size: 48,
    usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST
  });
  const renderBindGroup = device.createBindGroup({
    layout: renderPipeline.getBindGroupLayout(0),
    entries: [
      { binding: 0, resource: { buffer: uBuf } },
      { binding: 1, resource: { buffer: fieldBuf } }
    ]
  });

  const uData = new Float32Array(12);
  const cParams = new Uint32Array(8);
  const start = performance.now();

  if (badge) {
    badge.textContent = hasCompute > 0.5
      ? 'Compiled from .clvr · Live clever wgsl + clever js'
      : 'WebGPU Optical Prism · clever js physics active';
  }

  function frame(now) {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const w = Math.max(1, Math.floor(window.innerWidth * dpr));
    const h = Math.max(1, Math.floor(window.innerHeight * dpr));
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
    }

    stepSprings();
    const tSec = state.reducedMotion ? 1.2 : (now - start) * 0.001;

    const enc = device.createCommandEncoder();

    if (computePipeline && computeBindGroup && computeParamsBuf) {
      cParams[0] = TOTAL_PX;
      cParams[1] = OUT_FLOATS;
      cParams[2] = 0;
      cParams[3] = FW;
      cParams[4] = FH;
      cParams[5] = floatToU32Bits(tSec);
      cParams[6] = floatToU32Bits(state.iorCurr);
      cParams[7] = 0;
      device.queue.writeBuffer(computeParamsBuf, 0, cParams);

      const cPass = enc.beginComputePass();
      cPass.setPipeline(computePipeline);
      cPass.setBindGroup(0, computeBindGroup);
      cPass.dispatchWorkgroups(Math.ceil(TOTAL_PX / 64));
      cPass.end();
    }

    uData[0] = w;
    uData[1] = h;
    uData[2] = state.mouseX;
    uData[3] = state.mouseY;
    uData[4] = tSec;
    uData[5] = state.verifiedCurr;
    uData[6] = state.fractureCurr;
    uData[7] = state.iorCurr;
    uData[8] = state.scrollCurr;
    uData[9] = FW;
    uData[10] = FH;
    uData[11] = hasCompute;
    device.queue.writeBuffer(uBuf, 0, uData);

    const pass = enc.beginRenderPass({
      colorAttachments: [{
        view: ctx.getCurrentTexture().createView(),
        loadOp: 'clear',
        storeOp: 'store',
        clearValue: { r: 0.9804, g: 0.9804, b: 0.9804, a: 1.0 }
      }]
    });
    pass.setPipeline(renderPipeline);
    pass.setBindGroup(0, renderBindGroup);
    pass.draw(3);
    pass.end();
    device.queue.submit([enc.finish()]);
    requestAnimationFrame(frame);
  }

  requestAnimationFrame(frame);
  return true;
}

function startWebGL2(canvas, badge) {
  const gl = canvas.getContext('webgl2') || canvas.getContext('webgl');
  if (!gl) return false;

  const vsSrc = `attribute vec2 p; void main() { gl_Position = vec4(p, 0.0, 1.0); }`;
  const fsSrc = `
    precision highp float;
    uniform vec2 u_res, u_mouse;
    uniform float u_time, u_verified, u_fracture, u_ior, u_scroll;

    float pf(vec2 p, float t, vec2 m, float scr, float frac) {
      float drift = scr * 1.45;
      vec2 c1 = vec2(0.24 + 0.14*sin(t*0.34 + drift), 0.78 - 0.10*cos(t*0.29 + drift*0.7));
      vec2 c2 = vec2(0.78 + 0.12*cos(t*0.27 - drift*0.9), 0.70 - 0.12*sin(t*0.33 + drift*0.5));
      vec2 c3 = mix(vec2(0.50 + 0.14*sin(t*0.21 + drift*1.2), 0.28 - 0.09*cos(t*0.25 - drift)), vec2(m.x, 1.0 - m.y), 0.32);
      float v = 0.044/(dot(p-c1,p-c1)+0.046) + 0.042/(dot(p-c2,p-c2)+0.054) + 0.054/(dot(p-c3,p-c3)+0.046);
      return v + sin(p.x*14.0+t*0.6+drift*2.0)*cos(p.y*11.0-t*0.45)*(0.020 + 0.14*frac);
    }

    void main() {
      vec2 uv = gl_FragCoord.xy / u_res;
      float asp = u_res.x / max(u_res.y, 1.0);
      vec2 p = vec2((uv.x - 0.5)*asp + 0.5, uv.y);
      vec2 m = vec2((u_mouse.x - 0.5)*asp + 0.5, u_mouse.y);
      float eps = 0.0032;
      float f = pf(p, u_time, m, u_scroll, u_fracture);
      float fx = (pf(p + vec2(eps, 0.0), u_time, m, u_scroll, u_fracture) - f) / eps;
      float fy = (pf(p + vec2(0.0, eps), u_time, m, u_scroll, u_fracture) - f) / eps;
      vec3 nrm = normalize(vec3(-fx * 0.17, -fy * 0.17, 1.0));
      float grad = length(vec2(fx, fy));
      float ior = clamp(u_ior, 1.10, 2.00);
      float f0s = (ior - 1.0) / (ior + 1.0);
      float f0 = f0s * f0s;
      float fresnel = f0 + (1.0 - f0) * pow(clamp(1.0 - nrm.z, 0.0, 1.0), 4.6);
      float disp = (1.0 - 1.0 / ior) * 0.019;
      float dispEdge = clamp(abs(pf(p + nrm.xy*disp, u_time, m, u_scroll, u_fracture) - pf(p - nrm.xy*disp, u_time, m, u_scroll, u_fracture)) * 0.9, 0.0, 1.0);
      vec2 mFlip = vec2(m.x, 1.0 - m.y);
      float beamDist = length(p - mFlip);
      float cursorBeam = exp(-beamDist * beamDist * 5.8) * smoothstep(0.60, 1.55, f);
      float caustic = smoothstep(0.96, 2.35, f);
      float rim = smoothstep(0.85, 3.65, grad) * smoothstep(0.65, 1.38, f);
      float spec = pow(clamp(1.0 - abs(f - 1.30)*2.8, 0.0, 1.0), 4.5);
      float crack = smoothstep(0.80, 0.97, abs(sin((p.x*28.0 - p.y*22.0) + f*8.0))) * u_fracture;
      vec3 canvasCol = vec3(0.9804, 0.9804, 0.9804);
      vec3 warmTint  = vec3(1.0000, 0.9451, 0.9216);
      vec3 vermilion = vec3(1.0000, 0.3020, 0.0000);
      vec3 emerald   = vec3(0.0627, 0.7255, 0.5059);
      vec3 crimson   = vec3(0.8627, 0.1490, 0.1490);
      vec3 activeBeam = mix(mix(vermilion, emerald, clamp(u_verified, 0.0, 1.0)), crimson, clamp(u_fracture, 0.0, 1.0));
      vec3 col = mix(canvasCol, warmTint, clamp(caustic * 0.46 * (1.0 - u_verified * 0.55), 0.0, 0.46));
      col = mix(col, activeBeam, clamp(rim * 0.17 + fresnel * 0.10 + dispEdge * 0.20 + cursorBeam * 0.16, 0.0, 0.30));
      col = mix(col, crimson, clamp(crack * 0.32, 0.0, 0.34));
      col = mix(col, vec3(1.0), clamp(spec * 0.44, 0.0, 0.44));
      gl_FragColor = vec4(col, 1.0);
    }`;

  const compile = (type, src) => {
    const s = gl.createShader(type);
    gl.shaderSource(s, src);
    gl.compileShader(s);
    return s;
  };
  const prog = gl.createProgram();
  gl.attachShader(prog, compile(gl.VERTEX_SHADER, vsSrc));
  gl.attachShader(prog, compile(gl.FRAGMENT_SHADER, fsSrc));
  gl.linkProgram(prog);
  gl.useProgram(prog);

  const buf = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER, buf);
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
  const loc = gl.getAttribLocation(prog, 'p');
  gl.enableVertexAttribArray(loc);
  gl.vertexAttribPointer(loc, 2, gl.FLOAT, false, 0, 0);

  const uRes = gl.getUniformLocation(prog, 'u_res');
  const uMouse = gl.getUniformLocation(prog, 'u_mouse');
  const uTime = gl.getUniformLocation(prog, 'u_time');
  const uVer = gl.getUniformLocation(prog, 'u_verified');
  const uFrac = gl.getUniformLocation(prog, 'u_fracture');
  const uIor = gl.getUniformLocation(prog, 'u_ior');
  const uScr = gl.getUniformLocation(prog, 'u_scroll');

  if (badge) badge.textContent = 'Compiled from .clvr · clever js physics + WebGL2 fallback';
  const start = performance.now();

  function frame(now) {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const w = Math.max(1, Math.floor(window.innerWidth * dpr));
    const h = Math.max(1, Math.floor(window.innerHeight * dpr));
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
      gl.viewport(0, 0, w, h);
    }
    stepSprings();
    gl.uniform2f(uRes, w, h);
    gl.uniform2f(uMouse, state.mouseX, state.mouseY);
    gl.uniform1f(uTime, state.reducedMotion ? 1.2 : (now - start) * 0.001);
    gl.uniform1f(uVer, state.verifiedCurr);
    gl.uniform1f(uFrac, state.fractureCurr);
    gl.uniform1f(uIor, state.iorCurr);
    gl.uniform1f(uScr, state.scrollCurr);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
    requestAnimationFrame(frame);
  }
  requestAnimationFrame(frame);
  return true;
}

export function initGlassCanvas() {
  const canvas = document.getElementById('gpu-canvas');
  const badge = document.getElementById('gpu-badge');
  const fallback = document.getElementById('glass-fallback-bg');
  if (!canvas) return;

  state.reducedMotion = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  window.addEventListener('pointermove', (e) => {
    state.mouseTargetX = e.clientX / Math.max(1, window.innerWidth);
    state.mouseTargetY = e.clientY / Math.max(1, window.innerHeight);
  }, { passive: true });

  const updateScroll = () => {
    const maxScroll = Math.max(1, document.documentElement.scrollHeight - window.innerHeight);
    state.scrollTarget = Math.max(0, Math.min(1, window.scrollY / maxScroll));
  };
  window.addEventListener('scroll', updateScroll, { passive: true });
  updateScroll();

  startWebGPU(canvas, badge)
    .then((ok) => {
      if (ok) return;
      if (!startWebGL2(canvas, badge)) {
        canvas.style.display = 'none';
        if (fallback) fallback.classList.add('active');
        if (badge) badge.textContent = 'Compiled from .clvr · clever js active (SVG optical fallback)';
      }
    })
    .catch(() => {
      if (!startWebGL2(canvas, badge)) {
        canvas.style.display = 'none';
        if (fallback) fallback.classList.add('active');
        if (badge) badge.textContent = 'Compiled from .clvr · clever js active (SVG optical fallback)';
      }
    });
}
