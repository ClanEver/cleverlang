/* CleverLang live refractive glass field.
   WebGPU (WGSL fragment shader) first, WebGL2/WebGL fallback, static CSS gradient last.
   API: window.CleverGlass.stress(0..1)  — fractures the glass (e.g. when a bug is injected)
        window.CleverGlass.pulse()       — a short ripple (e.g. when a compile succeeds)
        window.CleverGlass.mode          — "webgpu" | "webgl2" | "webgl" | "css"           */
(function () {
  'use strict';
  const canvas = document.getElementById('gpu-canvas');
  const state = { stressTarget: 0, stress: 0, pulse: 0, mx: 0.5, my: 0.35, mode: 'css' };
  const api = {
    stress(v) { state.stressTarget = Math.max(0, Math.min(1, +v || 0)); },
    pulse() { state.pulse = 1; },
    get mode() { return state.mode; },
  };
  window.CleverGlass = api;
  if (!canvas) return;

  const reduced = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  const badges = () => document.querySelectorAll('[data-gpu-badge]');
  const setBadge = (t) => { badges().forEach((b) => { b.textContent = t; }); document.documentElement.dataset.gpu = state.mode; };

  window.addEventListener('pointermove', (e) => {
    state.mx = e.clientX / window.innerWidth;
    state.my = e.clientY / window.innerHeight;
  }, { passive: true });

  let visible = true;
  document.addEventListener('visibilitychange', () => { visible = !document.hidden; });

  const WGSL = /* wgsl */ `
struct U { res: vec2<f32>, mouse: vec2<f32>, time: f32, stress: f32, pulse: f32, pad: f32, };
@group(0) @binding(0) var<uniform> u: U;

@vertex
fn vs(@builtin(vertex_index) i: u32) -> @builtin(position) vec4<f32> {
  var p = array<vec2<f32>, 3>(vec2<f32>(-1.0, -3.0), vec2<f32>(3.0, 1.0), vec2<f32>(-1.0, 1.0));
  return vec4<f32>(p[i], 0.0, 1.0);
}

fn field(p: vec2<f32>, t: f32, m: vec2<f32>, s: f32, pu: f32) -> f32 {
  let c1 = vec2<f32>(0.20 + 0.14 * sin(t * 0.45), 0.24 + 0.10 * cos(t * 0.37));
  let c2 = vec2<f32>(0.82 + 0.12 * cos(t * 0.33), 0.30 + 0.14 * sin(t * 0.41));
  let c3 = mix(vec2<f32>(0.50 + 0.16 * sin(t * 0.27), 0.74 + 0.10 * cos(t * 0.31)), m, 0.35);
  var v = 0.055 / (dot(p - c1, p - c1) + 0.045);
  v += 0.050 / (dot(p - c2, p - c2) + 0.055);
  v += 0.060 / (dot(p - c3, p - c3) + 0.048);
  let d = length(p - m);
  let ring = sin(d * 38.0 - t * 9.0) * exp(-d * 5.0) * pu * 0.25;
  return v + sin(p.x * 11.0 + t * 0.8) * cos(p.y * 9.0 - t * 0.6) * (0.04 + 0.16 * s) + ring;
}

@fragment
fn fs(@builtin(position) frag: vec4<f32>) -> @location(0) vec4<f32> {
  let uv = frag.xy / u.res;
  let asp = u.res.x / max(u.res.y, 1.0);
  let p = vec2<f32>((uv.x - 0.5) * asp + 0.5, uv.y);
  let m = vec2<f32>((u.mouse.x - 0.5) * asp + 0.5, u.mouse.y);
  let e = 0.004;
  let f = field(p, u.time, m, u.stress, u.pulse);
  let fx = field(p + vec2<f32>(e, 0.0), u.time, m, u.stress, u.pulse) - f;
  let fy = field(p + vec2<f32>(0.0, e), u.time, m, u.stress, u.pulse) - f;
  let g = length(vec2<f32>(fx, fy)) / e;
  let caustic = smoothstep(0.95, 2.55, f);
  let rim = smoothstep(0.8, 3.8, g) * smoothstep(0.65, 1.4, f);
  let frac = abs(sin((p.x * 24.0 - p.y * 18.0) + f * 6.0)) * u.stress * 0.24;
  var col = mix(vec3<f32>(0.996, 0.994, 0.990), vec3<f32>(1.0, 0.84, 0.74), clamp(caustic * 0.42, 0.0, 0.48));
  col = mix(col, vec3<f32>(1.0, 0.30, 0.0), clamp(rim * 0.26 + frac, 0.0, 0.44));
  let spec = pow(clamp(1.0 - abs(f - 1.35) * 2.2, 0.0, 1.0), 3.0) * 0.35;
  col = mix(col, vec3<f32>(1.0, 1.0, 1.0), spec);
  return vec4<f32>(col, 1.0);
}`;

  const GLSL_FS = `
precision highp float;
uniform vec2 u_res, u_mouse; uniform float u_time, u_stress, u_pulse;
float field(vec2 p, float t, vec2 m, float s, float pu) {
  vec2 c1 = vec2(0.20 + 0.14*sin(t*0.45), 0.76 - 0.10*cos(t*0.37));
  vec2 c2 = vec2(0.82 + 0.12*cos(t*0.33), 0.70 - 0.14*sin(t*0.41));
  vec2 c3 = mix(vec2(0.50 + 0.16*sin(t*0.27), 0.26 - 0.10*cos(t*0.31)), m, 0.35);
  float v = 0.055/(dot(p-c1,p-c1)+0.045) + 0.050/(dot(p-c2,p-c2)+0.055) + 0.060/(dot(p-c3,p-c3)+0.048);
  float d = length(p - m);
  float ring = sin(d*38.0 - t*9.0) * exp(-d*5.0) * pu * 0.25;
  return v + sin(p.x*11.0+t*0.8)*cos(p.y*9.0-t*0.6)*(0.04+0.16*s) + ring;
}
void main() {
  vec2 uv = gl_FragCoord.xy / u_res;
  float asp = u_res.x / max(u_res.y, 1.0);
  vec2 p = vec2((uv.x - 0.5)*asp + 0.5, uv.y);
  vec2 m = vec2((u_mouse.x - 0.5)*asp + 0.5, 1.0 - u_mouse.y);
  float e = 0.004, f = field(p, u_time, m, u_stress, u_pulse);
  float fx = field(p + vec2(e,0.0), u_time, m, u_stress, u_pulse) - f;
  float fy = field(p + vec2(0.0,e), u_time, m, u_stress, u_pulse) - f;
  float g = length(vec2(fx, fy)) / e;
  float caustic = smoothstep(0.95, 2.55, f);
  float rim = smoothstep(0.8, 3.8, g) * smoothstep(0.65, 1.4, f);
  float frac = abs(sin((p.x*24.0 - p.y*18.0) + f*6.0)) * u_stress * 0.24;
  vec3 col = mix(vec3(0.996,0.994,0.990), vec3(1.0,0.84,0.74), clamp(caustic*0.42, 0.0, 0.48));
  col = mix(col, vec3(1.0,0.30,0.0), clamp(rim*0.26 + frac, 0.0, 0.44));
  float spec = pow(clamp(1.0 - abs(f - 1.35)*2.2, 0.0, 1.0), 3.0) * 0.35;
  gl_FragColor = vec4(mix(col, vec3(1.0), spec), 1.0);
}`;

  const t0 = performance.now();
  function tick() {
    state.stress += (state.stressTarget - state.stress) * 0.08;
    state.pulse *= 0.965;
  }
  function size() {
    const dpr = Math.min(window.devicePixelRatio || 1, 1.5);
    const w = Math.max(1, Math.floor(window.innerWidth * dpr)), h = Math.max(1, Math.floor(window.innerHeight * dpr));
    const changed = canvas.width !== w || canvas.height !== h;
    if (changed) { canvas.width = w; canvas.height = h; }
    return [w, h, changed];
  }
  // reduced motion: draw a still frame, re-draw only on state changes (cheap)
  const timeNow = (now) => reduced ? 6.0 : (now - t0) * 0.001;

  async function initWebGPU() {
    if (!navigator.gpu) return false;
    try {
      const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'low-power' });
      if (!adapter) return false;
      const device = await adapter.requestDevice();
      const ctx = canvas.getContext('webgpu');
      if (!ctx) return false;
      const format = navigator.gpu.getPreferredCanvasFormat();
      ctx.configure({ device, format, alphaMode: 'opaque' });
      const module = device.createShaderModule({ code: WGSL });
      const pipeline = device.createRenderPipeline({
        layout: 'auto',
        vertex: { module, entryPoint: 'vs' },
        fragment: { module, entryPoint: 'fs', targets: [{ format }] },
        primitive: { topology: 'triangle-list' },
      });
      const ubuf = device.createBuffer({ size: 32, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
      const bind = device.createBindGroup({ layout: pipeline.getBindGroupLayout(0), entries: [{ binding: 0, resource: { buffer: ubuf } }] });
      const ud = new Float32Array(8);
      state.mode = 'webgpu';
      setBadge('Live WebGPU · WGSL refractive glass');
      const frame = (now) => {
        requestAnimationFrame(frame);
        if (!visible) return;
        const [w, h] = size();
        tick();
        ud[0] = w; ud[1] = h; ud[2] = state.mx; ud[3] = state.my; ud[4] = timeNow(now); ud[5] = state.stress; ud[6] = state.pulse;
        device.queue.writeBuffer(ubuf, 0, ud);
        const enc = device.createCommandEncoder();
        const pass = enc.beginRenderPass({ colorAttachments: [{ view: ctx.getCurrentTexture().createView(), loadOp: 'clear', storeOp: 'store', clearValue: { r: 1, g: 1, b: 1, a: 1 } }] });
        pass.setPipeline(pipeline); pass.setBindGroup(0, bind); pass.draw(3); pass.end();
        device.queue.submit([enc.finish()]);
      };
      requestAnimationFrame(frame);
      return true;
    } catch (e) {
      return false;
    }
  }

  function initGL() {
    let gl = canvas.getContext('webgl2', { antialias: false, alpha: false });
    let mode = 'webgl2';
    if (!gl) { gl = canvas.getContext('webgl', { antialias: false, alpha: false }); mode = 'webgl'; }
    if (!gl) return false;
    const sh = (t, s) => { const o = gl.createShader(t); gl.shaderSource(o, s); gl.compileShader(o); return gl.getShaderParameter(o, gl.COMPILE_STATUS) ? o : null; };
    const vs = sh(gl.VERTEX_SHADER, 'attribute vec2 p; void main(){ gl_Position = vec4(p, 0.0, 1.0); }');
    const fs = sh(gl.FRAGMENT_SHADER, GLSL_FS);
    if (!vs || !fs) return false;
    const pr = gl.createProgram();
    gl.attachShader(pr, vs); gl.attachShader(pr, fs); gl.linkProgram(pr);
    if (!gl.getProgramParameter(pr, gl.LINK_STATUS)) return false;
    gl.useProgram(pr);
    const buf = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, buf);
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
    const loc = gl.getAttribLocation(pr, 'p'); gl.enableVertexAttribArray(loc); gl.vertexAttribPointer(loc, 2, gl.FLOAT, false, 0, 0);
    const U = (n) => gl.getUniformLocation(pr, n);
    const uRes = U('u_res'), uMouse = U('u_mouse'), uTime = U('u_time'), uStress = U('u_stress'), uPulse = U('u_pulse');
    state.mode = mode;
    setBadge(mode === 'webgl2' ? 'Live WebGL2 glass (WebGPU unavailable here)' : 'Live WebGL glass');
    const frame = (now) => {
      requestAnimationFrame(frame);
      if (!visible) return;
      const [w, h, changed] = size();
      if (changed) gl.viewport(0, 0, w, h);
      tick();
      gl.uniform2f(uRes, w, h); gl.uniform2f(uMouse, state.mx, state.my);
      gl.uniform1f(uTime, timeNow(now)); gl.uniform1f(uStress, state.stress); gl.uniform1f(uPulse, state.pulse);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
    };
    requestAnimationFrame(frame);
    return true;
  }

  function initCSS() {
    state.mode = 'css';
    canvas.style.background = 'radial-gradient(ellipse 60% 40% at 18% 12%, rgba(255,77,0,.10), transparent 60%), radial-gradient(ellipse 50% 40% at 85% 25%, rgba(255,140,80,.10), transparent 60%), #fff';
    setBadge('Static glass (no GPU context available)');
  }

  initWebGPU().then((ok) => { if (!ok && !initGL()) initCSS(); });
})();
