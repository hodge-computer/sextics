/* WebGL surface renderer used by the visualization worker. */
(() => {
  'use strict';
  function shader(gl, type, source) {
    const s = gl.createShader(type);
    if (!s) throw new Error('The graphics device could not allocate a shader.');
    gl.shaderSource(s, source);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) {
      const info = gl.getShaderInfoLog(s);
      gl.deleteShader(s);
      throw new Error('Shader compilation failed: ' + info);
    }
    return s;
  }

  function program(gl, vsSource, fsSource) {
    const p = gl.createProgram(),
      compiled = [];
    if (!p) throw new Error('The graphics device could not allocate a program.');
    try {
      compiled.push(shader(gl, gl.VERTEX_SHADER, vsSource));
      compiled.push(shader(gl, gl.FRAGMENT_SHADER, fsSource));
      for (const s of compiled) gl.attachShader(p, s);
      gl.linkProgram(p);
      if (!gl.getProgramParameter(p, gl.LINK_STATUS))
        throw new Error('Shader link failed: ' + gl.getProgramInfoLog(p));
      return p;
    } catch (error) {
      gl.deleteProgram(p);
      throw error;
    } finally {
      for (const s of compiled) gl.deleteShader(s);
    }
  }

  const VS = `#version 300 es
precision highp float;
precision highp int;
layout(location=0) in vec3 aPosition;
layout(location=1) in vec3 aNormal;
layout(location=2) in vec2 aComplex;
layout(location=3) in float aCurvature;
uniform mat4 uModel;
uniform mat4 uView;
uniform mat4 uProjection;
out vec3 vPosition;
out vec3 vNormal;
out vec2 vComplex;
out float vCurvature;
void main() {
  vec4 world = uModel * vec4(aPosition, 1.0);
  vPosition = world.xyz;
  vNormal = mat3(uModel) * aNormal;
  vComplex = aComplex;
  vCurvature = aCurvature;
  gl_Position = uProjection * uView * world;
}`;

  const curveColors = `
vec3 curveColor(int layer) {
  if (layer == 1) return vec3(1., .03, .245); // Bitangents
  if (layer == 2) return vec3(.005, .86, 1.); // Branch
  if (layer == 4) return vec3(1., .295, .006); // X2
  return vec3(.40, 1., .05); // Chart
}`;

  const FS = `#version 300 es
precision highp float;
precision highp int;
in vec3 vPosition;
in vec3 vNormal;
in vec2 vComplex;
in float vCurvature;
uniform vec3 uCamera;
uniform vec3 uCamRight;
uniform vec3 uCamUp;
uniform vec3 uCamBack;
uniform vec3 uOriginalCenter;
uniform float uDisplayScale;
uniform float uDivisorStrength;
uniform float uFocalPixels;
uniform float uThemeDark;
uniform float uProjectionBox;
uniform int uShaderMode; // 0: observable, 1: copperplate, 2: ceramic, 3: cage, 4: crystal
uniform bool uHomeScene;
uniform bool uDepthOnly;
uniform int uRenderPass; // 0: opaque, 2: depth peel / glass interior, 3: glass front G-buffer
uniform bool uHasPreviousDepth;
uniform highp sampler2D uPreviousDepth;
uniform highp sampler2D uAccumulated;
layout(location = 0) out vec4 outColor;
layout(location = 1) out vec4 outAux;
const float PI = 3.141592653589793;
const float TAU = 6.283185307179586;

uniform highp usampler2D uGrid;
uniform highp sampler2D uSegments;
${curveColors}

// The grid is in display space, so rotating or zooming does not rebuild it.
// Project the segments themselves. Using each triangle's tangent plane to
// measure pixel distances makes the line jump at grazing angles.
float curveDistance(vec3 v, vec3 dx, vec3 dy, out int layer) {
  layer = 0;
  ivec3 cell = clamp(ivec3((v + 1.) * 32.), ivec3(0), ivec3(63));
  int c = cell.x + 64 * (cell.y + 64 * cell.z);
  uvec2 info = texelFetch(uGrid, ivec2(c & 1023, c >> 10), 0).xy;
  if (info.y == 0u) return 100.;
  vec3 n = cross(dx, dy);
  float den = max(dot(n,n), 1e-25);
  vec3 eye = uCamera - v;
  float depth = dot(eye, uCamBack);
  vec3 tx = uCamRight - (dot(eye, uCamRight)/depth)*uCamBack;
  vec3 ty = uCamUp - (dot(eye, uCamUp)/depth)*uCamBack;
  float best = 100., colorBest = 100.;
  for (int k = int(info.x); k < int(info.x + 2u * info.y); k += 2) {
    vec4 start = texelFetch(uSegments, ivec2(k & 2047, k >> 11), 0);
    vec3 a = start.xyz - v, b = texelFetch(uSegments, ivec2((k+1) & 2047, (k+1) >> 11), 0).xyz;
    vec2 p = vec2(dot(a,tx), dot(a,ty)), q = vec2(dot(b,tx), dot(b,ty));
    // Projected displacement is proportional to (p+t*q)/(z+t*dz).
    // Its derivative has constant direction. At the closest point the
    // displacement is perpendicular to that direction. If the derivative
    // of squared distance cannot change from minus to plus, take the deeper end.
    float z = depth - dot(a, uCamBack), dz = -dot(b, uCamBack);
    vec2 dir = z*q - dz*p;
    float slope = dot(q,dir);
    float t = slope > 0. ? clamp(-dot(p,dir)/slope, 0., 1.) : step(0.,dz);
    float segmentDepth = z + t*dz;
    if (segmentDepth <= 0.) continue;
    vec3 offset = a + t*b;
    // Avoid painting a nearby fold of the same surface.
    if (abs(dot(n,offset)) > .004 * sqrt(den)) continue;
    vec2 delta = (p + t*q) * (uFocalPixels/segmentDepth);
    // Isolated zeros are encoded as point segments. Keep their two-pixel
    // diameter even with a finer stroke on the one-dimensional traces.
    float scale = all(equal(b, vec3(0.))) ? .70 : 1.;
    float d = max(dot(delta,delta)*scale*scale, 25.*smoothstep(.014, .020, length(offset)));
    best = min(best, d);
    // Let the branch remain visible where a bitangent follows it within a pixel.
    float score = d + (start.w == 1. ? .18 : 0.);
    if (score < colorBest) {
      layer = int(start.w);
      colorBest = score;
    }
  }
  return sqrt(best);
}

float pixelNoise(ivec2 pixel) {
  highp uint h=uint(pixel.x)*0x9E3779B9u ^ uint(pixel.y)*0x85EBCA6Bu;
  h ^= h>>16; h *= 0x7FEB352Du; h ^= h>>15; h *= 0x846CA68Bu; h ^= h>>16;
  return float(h & 0x00FFFFFFu) / 16777216.0;
}
float hash31(vec3 p) {
  p = fract(p * 0.1031);
  p += dot(p, p.yzx + 33.33);
  return fract((p.x + p.y) * p.z);
}
float valueNoise3D(vec3 p) {
  vec3 i = floor(p);
  vec3 f = fract(p);
  f = f * f * (3.0 - 2.0 * f);
  float n000 = hash31(i + vec3(0,0,0));
  float n100 = hash31(i + vec3(1,0,0));
  float n010 = hash31(i + vec3(0,1,0));
  float n110 = hash31(i + vec3(1,1,0));
  float n001 = hash31(i + vec3(0,0,1));
  float n101 = hash31(i + vec3(1,0,1));
  float n011 = hash31(i + vec3(0,1,1));
  float n111 = hash31(i + vec3(1,1,1));
  return mix(
    mix(mix(n000, n100, f.x), mix(n010, n110, f.x), f.y),
    mix(mix(n001, n101, f.x), mix(n011, n111, f.x), f.y),
    f.z
  );
}
// C2-continuous quintic 3D noise for subtle dielectric roughness modulation.
float smoothNoise3D(vec3 p) {
  vec3 i = floor(p);
  vec3 f = fract(p);
  f = f * f * f * (f * (f * 6.0 - 15.0) + 10.0);
  float n000 = hash31(i + vec3(0,0,0));
  float n100 = hash31(i + vec3(1,0,0));
  float n010 = hash31(i + vec3(0,1,0));
  float n110 = hash31(i + vec3(1,1,0));
  float n001 = hash31(i + vec3(0,0,1));
  float n101 = hash31(i + vec3(1,0,1));
  float n011 = hash31(i + vec3(0,1,1));
  float n111 = hash31(i + vec3(1,1,1));
  return mix(
    mix(mix(n000, n100, f.x), mix(n010, n110, f.x), f.y),
    mix(mix(n001, n101, f.x), mix(n011, n111, f.x), f.y),
    f.z
  );
}
float studioSoftboxFS(vec3 dir, vec3 center, vec3 axisU, vec3 axisV, vec2 halfSize, float rough) {
  float facing = dot(dir, center);
  if (facing <= 0.0) return 0.0;
  vec3 p = dir / max(facing, 0.18) - center;
  float u = abs(dot(p, axisU));
  float v = abs(dot(p, axisV));
  float feather = mix(0.03, 0.88, rough);
  vec2 edge = halfSize + vec2(feather);
  float sx = 1.0 - smoothstep(max(halfSize.x - feather * 0.35, 0.0), edge.x, u);
  float sy = 1.0 - smoothstep(max(halfSize.y - feather * 0.35, 0.0), edge.y, v);
  float norm = (halfSize.x * halfSize.y) / max((halfSize.x + feather * 0.62) * (halfSize.y + feather * 0.62), 1e-4);
  return sx * sy * mix(1.0, norm, 0.62) * smoothstep(0.0, 0.25, facing);
}
// Camera-rigged studio lightbox environment for dielectric ceramic reflections.
vec3 sampleOpaqueStudioEnv(vec3 R, float rough, float themeDark, vec3 keyDir) {
  vec3 d = normalize(R);
  float upDot = dot(d, uCamUp);
  float horizon = smoothstep(-0.18, 0.24, upDot);
  vec3 floorCol = mix(vec3(0.022, 0.019, 0.017), vec3(0.010, 0.018, 0.032), themeDark);
  vec3 ceilCol = mix(vec3(0.105, 0.100, 0.095), vec3(0.062, 0.088, 0.130), themeDark);
  vec3 env = mix(floorCol, ceilCol, horizon);
  vec3 kRef = abs(dot(keyDir, uCamUp)) > 0.94 ? uCamRight : uCamUp;
  vec3 kU = normalize(cross(kRef, keyDir));
  vec3 kV = cross(keyDir, kU);
  float sbKey = studioSoftboxFS(d, keyDir, kU, kV, vec2(0.36, 0.28), rough);
  env += mix(vec3(2.35, 2.26, 2.12), vec3(1.95, 2.20, 2.60), themeDark) * sbKey;
  vec3 fillDir = normalize(-0.86 * uCamRight + 0.22 * uCamUp + 0.34 * uCamBack);
  vec3 fU = normalize(cross(uCamUp, fillDir));
  vec3 fV = cross(fillDir, fU);
  float sbFill = studioSoftboxFS(d, fillDir, fU, fV, vec2(0.20, 0.68), mix(rough, 0.48, 0.35));
  env += mix(vec3(0.46, 0.54, 0.66), vec3(0.34, 0.68, 1.02), themeDark) * sbFill;
  vec3 rimDir = normalize(-0.55 * uCamRight - 0.38 * uCamUp - 0.74 * uCamBack);
  vec3 rU = normalize(cross(uCamUp, rimDir));
  vec3 rV = cross(rimDir, rU);
  float sbRim = studioSoftboxFS(d, rimDir, rU, rV, vec2(0.72, 0.34), mix(rough, 0.55, 0.4));
  env += mix(vec3(0.34, 0.30, 0.26), vec3(0.20, 0.42, 0.66), themeDark) * sbRim;
  return env;
}
// Exact Björn Ottosson OKLab -> linear sRGB cyclic wheel with uniform perceptual lightness.
vec3 oklchPhase(float t, float L, float C) {
  float ang = TAU * t + 0.45;
  float a = C * cos(ang);
  float b = C * sin(ang);
  float l_ = L + 0.3963377774 * a + 0.2158037573 * b;
  float m_ = L - 0.1055613458 * a - 0.0638541728 * b;
  float s_ = L - 0.0894841775 * a - 1.2914855480 * b;
  float l = l_*l_*l_, m = m_*m_*m_, s = s_*s_*s_;
  vec3 rgb = vec3(
    +4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s,
    -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s,
    -0.0041960863 * l - 0.7034186147 * m + 1.7076147010 * s
  );
  return max(rgb, 0.0);
}

float distributionGGX(vec3 N, vec3 H, float roughness) {
  float a = roughness*roughness;
  float a2 = a*a;
  float NdotH = max(dot(N,H), 0.0);
  float d = NdotH*NdotH*(a2-1.0)+1.0;
  return a2 / max(PI*d*d, 1e-5);
}
float geometrySchlickGGX(float NdotV, float roughness) {
  float r = roughness + 1.0;
  float k = (r*r)/8.0;
  return NdotV / max(NdotV*(1.0-k)+k, 1e-5);
}
float geometrySmith(vec3 N, vec3 V, vec3 L, float roughness) {
  return geometrySchlickGGX(max(dot(N,V),0.0), roughness) *
         geometrySchlickGGX(max(dot(N,L),0.0), roughness);
}
float schlick5(float cosTheta) {
  float c = clamp(1.0 - cosTheta, 0.0, 1.0);
  float c2 = c * c;
  return c2 * c2 * c;
}
float safePow(float base, float e) {
  return base > 0.0 ? pow(base, e) : 0.0;
}
vec3 fresnelSchlick(float cosTheta, vec3 F0) {
  return F0 + (1.0 - F0) * schlick5(cosTheta);
}
vec3 pbrLight(vec3 N, vec3 V, vec3 L, vec3 lightColor, vec3 albedo, float roughness, float metallic) {
  vec3 VL = V + L;
  float vlLen = length(VL);
  vec3 H = vlLen > 1e-5 ? VL / vlLen : N;
  float NdotL = clamp(dot(N, L), 0.0, 1.0);
  float NdotV = clamp(dot(N, V), 0.0, 1.0);
  vec3 F0 = mix(vec3(0.035), albedo, metallic);
  float NDF = distributionGGX(N, H, roughness);
  float G = geometrySmith(N, V, L, roughness);
  vec3 F = fresnelSchlick(clamp(dot(H, V), 0.0, 1.0), F0);
  vec3 specular = (NDF * G * F) / max(4.0 * NdotV * NdotL, 0.002);
  vec3 kD = (1.0 - F) * (1.0 - metallic);
  return (kD * albedo / PI + specular) * lightColor * NdotL;
}
// Disney / Burley physically based rough diffuse + GGX dielectric specular (IOR ~ 1.5 -> f0 ~ 0.04).
vec3 pbrBurleyLight(vec3 N, vec3 V, vec3 L, vec3 lightColor, vec3 albedo, float roughness, float f0, float specScale) {
  float NdotL = clamp(dot(N, L), 0.0, 1.0);
  float NdotV = clamp(dot(N, V), 0.001, 1.0);
  if (NdotL <= 0.0) return vec3(0.0);
  vec3 VL = V + L;
  float vlLen = length(VL);
  vec3 H = vlLen > 1e-5 ? VL / vlLen : N;
  float LdotH = clamp(dot(L, H), 0.0, 1.0);
  float fd90 = 0.5 + 2.0 * roughness * LdotH * LdotH;
  float lightScatter = 1.0 + (fd90 - 1.0) * schlick5(NdotL);
  float viewScatter = 1.0 + (fd90 - 1.0) * schlick5(NdotV);
  vec3 diff = (albedo / PI) * lightScatter * viewScatter;
  float NDF = distributionGGX(N, H, roughness);
  float G = geometrySmith(N, V, L, roughness);
  float F = f0 + (1.0 - f0) * schlick5(LdotH);
  float msLift = 1.0 + roughness * 0.32;
  vec3 spec = vec3((NDF * G * F) / max(4.0 * NdotV * NdotL, 0.003)) * msLift * specScale;
  return (diff * (1.0 - F) + spec) * lightColor * NdotL;
}
vec3 aces(vec3 x) {
  return clamp((x*(2.51*x+0.03))/(x*(2.43*x+0.59)+0.14),0.0,1.0);
}
float isoLine(float value, float stepSize, float valueWidth, float widthPx) {
  float coord = value / stepSize;
  float fw = max(valueWidth / stepSize, 1e-5);
  float dist = abs(fract(coord - 0.5) - 0.5) / fw;
  // Fade lines cleanly before they compress below ~2px spacing to avoid moire.
  float aliasFade = 1.0 - smoothstep(0.32, 0.72, fw);
  return (1.0 - smoothstep(widthPx - 0.45, widthPx + 0.55, dist)) * aliasFade;
}

bool dropped() {
  if(uRenderPass == 2) {
    ivec2 pixel = ivec2(gl_FragCoord.xy);
    highp float z = gl_FragCoord.z;
    // Highp depth sampling is essential on mobile. Two 24-bit depth units
    // avoid re-peeling the identical surface sample; lowp samplers break this.
    if(uHasPreviousDepth && z <= texelFetch(uPreviousDepth,pixel,0).r + 1.2e-7) return true;
    if(texelFetch(uAccumulated,pixel,0).a >= 0.9999) return true;
  }
  // The mathematical projection box is [-10,10]^3. Dissolve the last shell
  // instead of exposing marching-cube cut faces at the finite box boundary.
  vec3 stereo = vPosition*uDisplayScale + uOriginalCenter;
  float boxDistance = max(abs(stereo.x),max(abs(stereo.y),abs(stereo.z)));
  float edgeFade = uProjectionBox > 0.0 ? 1.0-smoothstep(0.825*uProjectionBox,0.992*uProjectionBox,boxDistance) : 1.0;
  return edgeFade < 1.0 && pixelNoise(ivec2(gl_FragCoord.xy)) > edgeFade;
}
void main() {
  if(uDepthOnly) {
    if(dropped()) discard;
    outColor = vec4(0.0);
    outAux = vec4(0.0);
    return;
  }
  // Screen derivatives need neighbouring fragments, including those this pass drops.
  vec2 complexValue = vComplex;
  vec3 stereo = vPosition * uDisplayScale + uOriginalCenter;
  float stereoR2 = dot(stereo, stereo);
  float sphereW = (stereoR2 - 1.0) / (1.0 + stereoR2);
  float phase = fract(atan(complexValue.y, complexValue.x) / TAU + 1.0);
  float magnitude = length(complexValue);
  float logMag = log2(max(magnitude, 1e-4));
  // Branch-cut-free analytical screen-space derivative of arg(z) / TAU.
  float zR2 = max(dot(complexValue, complexValue), 1e-10);
  vec2 dzx = dFdx(complexValue);
  vec2 dzy = dFdy(complexValue);
  float dPhase = (abs(complexValue.x * dzx.y - complexValue.y * dzx.x) +
                  abs(complexValue.x * dzy.y - complexValue.y * dzy.x)) / (zR2 * TAU);
  float dLogMag = fwidth(logMag);
  vec3 dPos = fwidth(vPosition);
  float dSphereW = fwidth(sphereW);

  vec3 dPx = dFdx(vPosition);
  vec3 dPy = dFdy(vPosition);
  float nLen = length(vNormal);
  vec3 N;
  if (nLen > 1e-5) {
    N = vNormal / nLen;
  } else {
    vec3 gn = cross(dPx, dPy);
    float gnLen = length(gn);
    N = gnLen > 1e-10 ? gn / gnLen : vec3(0.0, 0.0, 1.0);
  }
  if (!gl_FrontFacing) N = -N;
  vec3 toCam = uCamera - vPosition;
  float distToCam = length(toCam);
  vec3 V = distToCam > 1e-7 ? toCam / distToCam : vec3(0.0, 0.0, 1.0);
  // Keep interpolated shading normals continuously in the view hemisphere at grazing silhouettes/pinches.
  float rawNdotV = dot(N, V);
  if (rawNdotV < 0.0) {
    N = normalize(N - rawNdotV * V + 1e-4 * V);
  }
  float NdotV = clamp(dot(N, V), 0.0, 1.0);
  float oneMinusNdotV = max(1.0 - NdotV, 0.0);
  float dNLen = length(fwidth(N));
  // Intrinsic C0 vertex-interpolated mean curvature (view-oriented with gl_FrontFacing).
  float meanH = gl_FrontFacing ? vCurvature : -vCurvature;
  vec2 hatchUV = (gl_FragCoord.xy * mat2(0.866, -0.5, 0.5, 0.866));

  if(dropped()) discard;

  int layer = 0;
  float divisorDist = 100.;
  if (uDivisorStrength > 0.) divisorDist = curveDistance(vPosition, dPx, dPy, layer);
  if (!uHomeScene) layer = 0;
  float rim = safePow(oneMinusNdotV, 2.4);
  // Keep a full pixel of antialiasing, but leave room between close branches.
  float divisorCore = (1.0 - smoothstep(0.15, 1.25, divisorDist)) * uDivisorStrength;
  float divisorCasing = (1.0 - smoothstep(0.85, 1.85, divisorDist)) * (1.0 - divisorCore) * uDivisorStrength;
  float divisorHalo = (1.0 - smoothstep(0.95, 3.1, divisorDist)) * (1.0 - divisorCore) * uDivisorStrength * mix(0.45, 0.7, uThemeDark);

  outAux = vec4(0.0);

  // Pass 3: Front Glass Layer-0 G-Buffer for Crystal pipeline.
  if (uRenderPass == 3) {
    outColor = vec4(N, distToCam);
    outAux = vec4(divisorCore, divisorCasing, divisorHalo, float(layer));
    return;
  }

  vec3 color;
  float finalAlpha = 1.0;

  if (uShaderMode == 1) {
    // Copperplate: archival Swiss engraving & lithograph on antique ivory / silver vellum.
    const float inkStrength = 1.10;
    const float hatchAmount = 0.45;
    const float phaseTint = 0.25;
    vec3 paper = mix(vec3(0.93, 0.885, 0.775), vec3(0.82, 0.865, 0.92), uThemeDark);
    vec3 baseMat = mix(paper, oklchPhase(phase, 0.74, 0.14), 0.38 * phaseTint);
    vec3 Lkey = normalize(vec3(0.66, 0.78, 0.98));
    float NdotL = max(dot(N, Lkey), 0.0);
    color = baseMat * mix(0.26, 0.18, uThemeDark);
    color += pbrLight(N, V, Lkey, mix(vec3(2.45, 2.32, 2.08), vec3(2.35, 2.55, 2.85), uThemeDark), baseMat, 0.54, 0.02);
    color += pbrLight(N, V, normalize(vec3(-0.85, 0.22, 0.52)), mix(vec3(0.85, 0.98, 1.25), vec3(0.85, 1.22, 1.75), uThemeDark), baseMat, 0.62, 0.01);
    color += pbrLight(N, V, normalize(vec3(0.08, -0.88, 0.36)), vec3(0.52, 0.54, 0.62), baseMat, 0.66, 0.01);

    float latMajor = isoLine(sphereW, 0.20, dSphereW, 0.92 * inkStrength);
    float latMinor = isoLine(sphereW, 0.0667, dSphereW, 0.48 * inkStrength) * 0.48;
    float magMask = smoothstep(0.010, 0.055, magnitude);
    float phaseMajor = isoLine(phase, 1.0 / 6.0, dPhase, 0.96 * inkStrength) * magMask;
    float phaseMinor = isoLine(phase, 1.0 / 18.0, dPhase, 0.50 * inkStrength) * magMask * 0.52;
    float modLine = isoLine(logMag, 0.75, dLogMag, 0.72 * inkStrength) * smoothstep(0.008, 0.04, magnitude);

    float silEdge = smoothstep(0.36, 0.11, NdotV);
    float crease = smoothstep(0.16, 0.44, dNLen) * 0.72;
    float penOutline = clamp(max(silEdge * 0.96, crease) * inkStrength, 0.0, 1.0);

    float shadowMask = smoothstep(0.74, 0.22, NdotL);
    float deepShadow = smoothstep(0.42, 0.06, NdotL);
    float h1 = 1.0 - smoothstep(0.24, 0.46, abs(fract(hatchUV.x / 4.8) - 0.5) * 2.0);
    float h2 = 1.0 - smoothstep(0.22, 0.44, abs(fract(hatchUV.y / 5.4) - 0.5) * 2.0);
    float hatch = clamp((h1 * shadowMask * 0.68 + h2 * deepShadow * 0.62) * hatchAmount, 0.0, 0.88);

    vec3 inkCol = mix(vec3(0.032, 0.020, 0.014), vec3(0.010, 0.018, 0.034), uThemeDark);
    vec3 cobaltInk = mix(vec3(0.04, 0.18, 0.58), vec3(0.10, 0.52, 1.38), uThemeDark);
    float darkInk = clamp(max(max(latMajor * 0.90, latMinor), max(penOutline, hatch)), 0.0, 1.0);
    float obsInk = clamp(max(max(phaseMajor * 0.94, phaseMinor), modLine * 0.72), 0.0, 1.0);
    color = mix(color, cobaltInk, obsInk * 0.92);
    color = mix(color, inkCol, darkInk * 0.94);
    color += mix(vec3(0.88, 0.76, 0.58), vec3(0.34, 0.68, 1.05), uThemeDark) * safePow(oneMinusNdotV, 4.4) * 0.55;

    color *= (1.0 - 0.88 * divisorCasing);
    color += vec3(1.25, 0.22, 0.14) * divisorHalo * 0.36;
    vec3 divCol = vec3(2.85, 0.28, 0.14) * mix(1.0, 1.15, uThemeDark);
    color = mix(color, layer == 0 ? divCol : 2.4 * curveColor(layer), divisorCore);

  } else if (uShaderMode == 2) {
    // Ceramic: smooth, dense, clean minimal architectural glazed porcelain.
    vec3 Lkey   = normalize( 0.66 * uCamRight + 0.62 * uCamUp + 0.36 * uCamBack);
    vec3 Lfill  = normalize(-0.88 * uCamRight + 0.20 * uCamUp + 0.24 * uCamBack);
    vec3 Lunder = normalize( 0.10 * uCamRight - 0.90 * uCamUp + 0.32 * uCamBack);

    float microSmooth = (smoothNoise3D(vPosition * 28.0) - 0.5);
    vec3 porcelain = mix(vec3(0.825, 0.812, 0.790), vec3(0.765, 0.798, 0.848), uThemeDark);
    float rough = clamp(0.37 + microSmooth * 0.03, 0.33, 0.44);

    // Physical cavity ambient occlusion in [0.55, 1.0]: applies only to indirect illumination,
    // using exact multi-bounce diffuse radiosity ao / (1 - albedo * (1 - ao)) so bright porcelain
    // cavities keep warm interreflection instead of staining directly lit concave folds grey.
    float hCav = tanh(meanH * 0.26) * smoothstep(0.0, 0.20, NdotV);
    float ao = clamp(1.0 - 0.45 * max(hCav, 0.0), 0.55, 1.0);
    vec3 multiAO = ao / (1.0 - porcelain * (1.0 - ao));

    float hemi = 0.5 + 0.5 * dot(N, uCamUp);
    vec3 ambLow = mix(vec3(0.026, 0.023, 0.021), vec3(0.014, 0.023, 0.040), uThemeDark);
    vec3 ambHigh = mix(vec3(0.095, 0.094, 0.092), vec3(0.066, 0.086, 0.120), uThemeDark);
    color = mix(ambLow, ambHigh, hemi) * porcelain * multiAO;

    float wrapKey = clamp((dot(N, Lkey) + 0.16) / 1.16, 0.0, 1.0);
    color += porcelain * wrapKey * mix(vec3(0.048, 0.046, 0.044), vec3(0.042, 0.052, 0.068), uThemeDark) * multiAO;

    vec3 keyCol = mix(vec3(1.88, 1.84, 1.78), vec3(1.66, 1.79, 2.00), uThemeDark);
    vec3 fillCol = mix(vec3(0.28, 0.32, 0.38), vec3(0.25, 0.40, 0.60), uThemeDark);
    vec3 underCol = mix(vec3(0.22, 0.20, 0.18), vec3(0.14, 0.20, 0.30), uThemeDark);

    color += pbrBurleyLight(N, V, Lkey, keyCol, porcelain, rough, 0.042, 1.48);
    color += pbrBurleyLight(N, V, Lfill, fillCol, porcelain, 0.48, 0.040, 0.90);
    color += pbrBurleyLight(N, V, Lunder, underCol, porcelain, 0.56, 0.038, 0.55);

    vec3 R = reflect(-V, N);
    float fCer = 0.04 + 0.58 * safePow(oneMinusNdotV, 4.4);
    vec3 envCer = sampleOpaqueStudioEnv(R, rough - 0.03, uThemeDark, Lkey);
    color = mix(color, envCer, fCer * 0.42 * ao);

    color += mix(vec3(0.66, 0.64, 0.62), vec3(0.40, 0.66, 0.96), uThemeDark) * safePow(oneMinusNdotV, 3.4) * 0.15;

    color *= (1.0 - 0.88 * divisorCasing);
    vec3 divCol = mix(vec3(2.35, 0.68, 0.12), vec3(0.18, 1.88, 2.60), uThemeDark);
    color += divCol * divisorHalo * 0.36;
    color = mix(color, layer == 0 ? divCol : 2.4 * curveColor(layer), divisorCore);

  } else if (uShaderMode == 3) {
    // Cage: material-intrinsic translucent 6-layer architectural lattice & S3 rings.
    const float cellOpacity = 0.11;
    const float gridDensity = 0.30;
    float form = 0.35 + 0.65 * max(dot(N, normalize(vec3(0.6, 0.75, 1.0))), 0.0);
    vec3 cellTint = mix(vec3(0.045, 0.038, 0.034), vec3(0.018, 0.034, 0.068), uThemeDark) * form;
    vec3 an = abs(N);
    float wx = 1.0 - an.x * 0.75;
    float wy = 1.0 - an.y * 0.75;
    float wz = 1.0 - an.z * 0.75;
    float majorGrid = max(
      max(isoLine(vPosition.x, gridDensity, dPos.x, 0.78) * wx, isoLine(vPosition.y, gridDensity, dPos.y, 0.78) * wy),
      isoLine(vPosition.z, gridDensity, dPos.z, 0.78) * wz
    );
    float minorGrid = max(
      max(isoLine(vPosition.x, gridDensity * 0.5, dPos.x, 0.42) * wx, isoLine(vPosition.y, gridDensity * 0.5, dPos.y, 0.42) * wy),
      isoLine(vPosition.z, gridDensity * 0.5, dPos.z, 0.42) * wz
    );
    float s3Ring = isoLine(sphereW, 0.20, dSphereW, 0.68);
    float silhouette = smoothstep(0.46, 0.90, 1.0 - NdotV);

    vec3 majorCol = mix(vec3(1.18, 0.76, 0.42), vec3(0.32, 0.86, 1.55), uThemeDark);
    vec3 minorCol = mix(vec3(0.45, 0.34, 0.26), vec3(0.14, 0.38, 0.72), uThemeDark);
    vec3 ringCol = mix(vec3(1.25, 1.08, 0.88), vec3(0.78, 0.94, 1.28), uThemeDark);

    float lineAlpha = clamp(max(max(majorGrid * 0.92, minorGrid * 0.42), max(s3Ring * 0.78, silhouette * 0.74)), 0.0, 0.95);
    color = cellTint;
    color = mix(color, minorCol, minorGrid * 0.65);
    color = mix(color, majorCol, majorGrid * 0.95);
    color = mix(color, ringCol, s3Ring * 0.72);
    color += majorCol * silhouette * 0.55;

    vec3 divCol = mix(vec3(0.35, 2.35, 1.65), vec3(0.42, 2.55, 1.65), uThemeDark);
    color *= (1.0 - 0.78 * divisorCasing);
    color += divCol * divisorHalo * 0.36;
    color = mix(color, layer == 0 ? divCol : 2.4 * curveColor(layer), divisorCore);

    float divAlpha = clamp(divisorCore * 0.98 + divisorCasing * 0.68, 0.0, 0.985);
    finalAlpha = clamp(max(max(cellOpacity + 0.18 * silhouette, lineAlpha), divAlpha), 0.04, 0.985);

  } else if (uShaderMode == 4) {
    // Crystal (Interior Peel Pass 2 — Linear HDR submerged glass walls & glowing D=0 filaments).
    // Frozen preset: Frost = 0.70, Texture = 0.05, Thickness = 0.50.
    vec3 Lkey = normalize(vec3(0.42, 0.84, 0.58));
    vec3 Lfill = normalize(vec3(-0.88, 0.16, 0.44));
    vec3 Lright = normalize(vec3(0.86, -0.06, 0.49));
    vec3 keyCol = mix(vec3(3.1, 2.75, 2.30), vec3(2.35, 2.85, 3.65), uThemeDark);
    vec3 fillCol = mix(vec3(1.15, 1.55, 2.20), vec3(0.85, 1.85, 2.85), uThemeDark);
    vec3 rightCol = mix(vec3(1.65, 1.15, 0.74), vec3(0.95, 1.35, 2.05), uThemeDark);

    vec3 innerTint = mix(vec3(0.68, 0.76, 0.78), vec3(0.50, 0.78, 0.92), uThemeDark);
    float innerF = safePow(oneMinusNdotV, 2.15);
    float wrapK = clamp((dot(N, Lkey) + 0.32) / 1.32, 0.0, 1.0);
    float wrapF = clamp((dot(N, Lfill) + 0.38) / 1.38, 0.0, 1.0);
    float wrapR = clamp((dot(N, Lright) + 0.34) / 1.34, 0.0, 1.0);
    vec3 internalBody = innerTint * (0.045 + 0.34 * wrapK * keyCol + 0.24 * wrapF * fillCol + 0.16 * wrapR * rightCol);
    vec3 internalSpec = pbrLight(N, V, Lkey, keyCol * 1.45, vec3(1.0), 0.28, 0.92) * 0.46
                      + pbrLight(N, V, Lfill, fillCol * 1.35, vec3(1.0), 0.32, 0.88) * 0.38
                      + pbrLight(N, V, Lright, rightCol * 1.25, vec3(1.0), 0.34, 0.86) * 0.32;
    vec3 internalRim = mix(vec3(1.05, 0.96, 0.84), vec3(0.62, 1.05, 1.32), uThemeDark) * innerF * 0.92;
    color = internalBody + internalSpec + internalRim;

    // Luminous submerged D = 0 filaments in linear HDR so they refract & glow organically through thick frosted crystal.
    vec3 divCol = mix(vec3(5.2, 2.35, 0.48), vec3(0.42, 3.85, 4.75), uThemeDark);
    color *= (1.0 - 0.74 * divisorCasing);
    color += divCol * divisorHalo * 0.44;
    color = mix(color, layer == 0 ? divCol : 2.4 * curveColor(layer), divisorCore);

    float wallAlpha = clamp(0.30 + 0.54 * innerF + clamp(dot(internalSpec, vec3(0.16)), 0.0, 0.34), 0.18, 0.88);
    float divAlpha = clamp(divisorCore * 0.985 + divisorCasing * 0.68 + divisorHalo * 0.26, 0.0, 0.99);
    finalAlpha = max(wallAlpha, divAlpha);
    outAux = vec4(N, distToCam);
    if (uRenderPass == 2) {
      color = max(color, vec3(0.0));
      outColor = vec4(color * finalAlpha, finalAlpha);
      return;
    }

  } else {
    // Observable (default): material-intrinsic semi-opaque OKLCH perceptually uniform domain coloring.
    const float chroma = 0.152;
    const float isoStrength = 0.48;
    const float baseAlpha = 0.64;
    const float transAmt = 1.0 - baseAlpha;

    vec3 albedo = oklchPhase(phase, 0.72, chroma);
    float magShade = mix(0.52, 1.14, smoothstep(0.012, 0.48, magnitude));
    albedo *= magShade;
    float logIso = isoLine(logMag, 1.0, dLogMag, 0.56) * smoothstep(0.008, 0.04, magnitude);
    float phaseTick = isoLine(phase, 1.0 / 12.0, dPhase, 0.42) * smoothstep(0.015, 0.06, magnitude) * 0.45;
    albedo *= (1.0 - (0.18 * logIso + 0.08 * phaseTick) * isoStrength);

    float roughness = clamp(0.17 + 0.12 * logIso * isoStrength, 0.12, 0.34);
    float metallic = 0.16;
    float vitalLift = mix(1.0, 1.24, transAmt);
    color = albedo * mix(0.11, 0.08, uThemeDark) * vitalLift;
    vec3 keyCol = mix(vec3(5.2, 4.8, 4.4), vec3(4.9, 4.8, 6.1), uThemeDark);
    vec3 fillCol = mix(vec3(1.5, 2.2, 3.4), vec3(1.5, 2.9, 4.9), uThemeDark);
    vec3 underCol = mix(vec3(2.4, 1.45, 1.25), vec3(3.2, 1.25, 2.5), uThemeDark);
    vec3 keyLit = pbrLight(N, V, normalize(vec3(0.75, 0.64, 1.08)), keyCol, albedo, roughness, metallic);
    vec3 fillLit = pbrLight(N, V, normalize(vec3(-0.82, 0.20, 0.54)), fillCol, albedo, 0.27, metallic);
    vec3 underLit = pbrLight(N, V, normalize(vec3(0.02, -0.92, 0.35)), underCol, albedo, 0.24, metallic);
    color += (keyLit + fillLit + underLit) * vitalLift;
    color += albedo * rim * mix(0.46, 0.72, transAmt)
           + mix(vec3(0.45, 0.38, 0.30), vec3(0.28, 0.48, 0.78), uThemeDark) * rim * 0.24;

    color *= (1.0 - 0.78 * divisorCasing);
    vec3 divisorColor = mix(vec3(1.0, 0.88, 0.64), vec3(0.70, 0.96, 1.0), 0.5 + 0.5 * sin(TAU * phase));
    if (layer != 0) divisorColor = curveColor(layer);
    color += mix(vec3(0.32, 0.92, 1.18), divisorColor, 0.45) * divisorHalo * 0.44;
    color = mix(color, divisorColor * mix(2.25, 2.65, uThemeDark), divisorCore);

    float fresnelLift = safePow(oneMinusNdotV, 2.2) * 0.56 * transAmt;
    float specLift = clamp(dot(keyLit + fillLit, vec3(0.07)) - 0.12, 0.0, 0.30) * transAmt;
    float contourLift = (0.10 * logIso + 0.05 * phaseTick) * isoStrength * transAmt;
    float shellAlpha = clamp(baseAlpha + fresnelLift + specLift + contourLift, 0.16, 1.0);
    float divAlpha = clamp(divisorCore * 0.99 + divisorCasing * 0.76 + divisorHalo * 0.28, 0.0, 0.995);
    finalAlpha = max(shellAlpha, divAlpha);
  }

  color = aces(color);
  color = pow(color, vec3(1.0 / 2.2));
  color += (pixelNoise(ivec2(gl_FragCoord.xy)) - 0.5) / 420.0;

  outColor = (uRenderPass == 2) ? vec4(color * finalAlpha, finalAlpha) : vec4(color, 1.0);
}`;

  // Six-layer front-to-back depth peeling for translucent materials (Observable, Cage)
  // and multi-pass physical refractive frosted-glass studio pipeline (Crystal).
  const PEEL_FULLSCREEN_VS = `#version 300 es
precision highp float;
precision highp int;
void main() {
  vec2 p = vec2(float((gl_VertexID << 1) & 2), float(gl_VertexID & 2));
  gl_Position = vec4(p * 2.0 - 1.0, 0.0, 1.0);
}`;
  const PEEL_COPY_FS = `#version 300 es
precision highp float;
precision highp int;
uniform highp sampler2D uLayer;
out vec4 outColor;
void main() { outColor = texelFetch(uLayer, ivec2(gl_FragCoord.xy), 0); }
`;
  const PEEL_RESOLVE_FS = `#version 300 es
precision highp float;
precision highp int;
uniform highp sampler2D uFront;
out vec4 outColor;
void main() {
  ivec2 pixel = ivec2(gl_FragCoord.xy);
  vec4 front = texelFetch(uFront, pixel, 0);
  // The canvas was created with premultipliedAlpha:false. Intermediate layers
  // are premultiplied, so convert back to straight alpha on resolve.
  outColor = vec4(front.rgb / max(front.a, 1e-7), front.a);
}`;

  const GLASS_BLUR_FS = `#version 300 es
precision highp float;
uniform highp sampler2D uSource;
uniform vec2 uInvOutSize;
uniform vec2 uStep;
out vec4 outColor;
void main() {
  vec2 uv = gl_FragCoord.xy * uInvOutSize;
  vec4 acc = texture(uSource, uv) * 0.204164;
  acc += (texture(uSource, clamp(uv + uStep * 1.407333, 0.001, 0.999)) +
          texture(uSource, clamp(uv - uStep * 1.407333, 0.001, 0.999))) * 0.304005;
  acc += (texture(uSource, clamp(uv + uStep * 3.294215, 0.001, 0.999)) +
          texture(uSource, clamp(uv - uStep * 3.294215, 0.001, 0.999))) * 0.093913;
  outColor = acc;
}`;

  // Blender-fidelity studio glass resolve anchored at Frost=70%, Texture=5%, Thickness=50%:
  // mullioned loft skylight + matte-black negative-fill flags + tabletop contact-shadow bounce +
  // 8-tap world-space horizon crevice AO + 4-tap ground-glass frosted refraction + AgX-style tone curve.
  const GLASS_RESOLVE_FS = `#version 300 es
precision highp float;
${curveColors}
precision highp int;
uniform highp sampler2D uFrontGeom;
uniform highp sampler2D uFrontMeta;
uniform highp sampler2D uBackGeom;
uniform highp sampler2D uInteriorSharp;
uniform highp sampler2D uInteriorMed;
uniform highp sampler2D uInteriorWide;
uniform vec2 uResolution;
uniform mat4 uViewProj;
uniform vec3 uCamera;
uniform vec3 uCamRight;
uniform vec3 uCamUp;
uniform vec3 uCamBack;
uniform float uTanHalfFov;
uniform vec2 uLensOffset;
uniform float uAspect;
uniform float uThemeDark;
out vec4 outColor;
const float PI = 3.141592653589793;

float pixelNoise(ivec2 pixel) {
  highp uint h=uint(pixel.x)*0x9E3779B9u ^ uint(pixel.y)*0x85EBCA6Bu;
  h ^= h>>16; h *= 0x7FEB352Du; h ^= h>>15; h *= 0x846CA68Bu; h ^= h>>16;
  return float(h & 0x00FFFFFFu) / 16777216.0;
}
float hash31(vec3 p) {
  p = fract(p * 0.1031);
  p += dot(p, p.yzx + 33.33);
  return fract((p.x + p.y) * p.z);
}
// C2-continuous quintic 3D noise so clearcoat reflections glide with zero lattice creases.
float smoothNoise3D(vec3 p) {
  vec3 i = floor(p);
  vec3 f = fract(p);
  f = f * f * f * (f * (f * 6.0 - 15.0) + 10.0);
  float n000 = hash31(i + vec3(0,0,0));
  float n100 = hash31(i + vec3(1,0,0));
  float n010 = hash31(i + vec3(0,1,0));
  float n110 = hash31(i + vec3(1,1,0));
  float n001 = hash31(i + vec3(0,0,1));
  float n101 = hash31(i + vec3(1,0,1));
  float n011 = hash31(i + vec3(0,1,1));
  float n111 = hash31(i + vec3(1,1,1));
  return mix(
    mix(mix(n000, n100, f.x), mix(n010, n110, f.x), f.y),
    mix(mix(n001, n101, f.x), mix(n011, n111, f.x), f.y),
    f.z
  );
}
float glassWaveHeight(vec3 p) {
  return 0.65 * smoothNoise3D(p * 6.8) + 0.35 * smoothNoise3D(p * 14.5 + vec3(4.1, 2.7, 8.3));
}
float glassGrainHeight(vec3 p) {
  return 0.62 * smoothNoise3D(p * 42.0 + vec3(11.3, 3.7, 7.1)) + 0.38 * smoothNoise3D(p * 94.0 + vec3(2.9, 17.4, 5.2));
}
void computeTactileNormals(vec3 P, vec3 N, vec3 V, float pxWorld, float frost, float texAmt, out vec3 Ncore, out vec3 Ncoat, out float microSatin) {
  float grazingFade = smoothstep(0.06, 0.38, max(dot(N, V), 0.0));
  float effTex = texAmt * grazingFade;
  if (effTex <= 0.001) {
    Ncore = N;
    Ncoat = N;
    microSatin = 0.0;
    return;
  }
  float ew = 0.012;
  vec3 gWave = vec3(
    glassWaveHeight(P + vec3(ew, 0.0, 0.0)) - glassWaveHeight(P - vec3(ew, 0.0, 0.0)),
    glassWaveHeight(P + vec3(0.0, ew, 0.0)) - glassWaveHeight(P - vec3(0.0, ew, 0.0)),
    glassWaveHeight(P + vec3(0.0, 0.0, ew)) - glassWaveHeight(P - vec3(0.0, 0.0, ew))
  ) / (2.0 * ew);
  gWave -= N * dot(gWave, N);

  float grainAA = 1.0 - smoothstep(0.14, 0.48, pxWorld * 52.0);
  vec3 gGrain = vec3(0.0);
  if (grainAA > 0.01) {
    float eg = 0.0028;
    gGrain = vec3(
      glassGrainHeight(P + vec3(eg, 0.0, 0.0)) - glassGrainHeight(P - vec3(eg, 0.0, 0.0)),
      glassGrainHeight(P + vec3(0.0, eg, 0.0)) - glassGrainHeight(P - vec3(0.0, eg, 0.0)),
      glassGrainHeight(P + vec3(0.0, 0.0, eg)) - glassGrainHeight(P - vec3(0.0, 0.0, eg))
    ) / (2.0 * eg);
    gGrain -= N * dot(gGrain, N);
    gGrain *= grainAA;
  }

  float waveStrength = 0.016 * effTex;
  float grainStrength = 0.0032 * effTex * mix(0.45, 1.25, frost);
  Ncore = normalize(N - gWave * waveStrength - gGrain * grainStrength);
  Ncoat = normalize(N - gWave * (waveStrength * 0.50) - gGrain * (grainStrength * 0.14));
  if (dot(Ncore, V) < 0.06) Ncore = normalize(mix(N, Ncore, 0.35));
  if (dot(Ncoat, V) < 0.06) Ncoat = normalize(mix(N, Ncoat, 0.35));
  microSatin = clamp(length(gGrain) * 0.018 * effTex * grainAA, 0.0, 0.35);
}

float distributionGGX(vec3 N, vec3 H, float roughness) {
  float a = roughness * roughness;
  float a2 = a * a;
  float NdotH = max(dot(N, H), 0.0);
  float d = NdotH * NdotH * (a2 - 1.0) + 1.0;
  return a2 / max(PI * d * d, 1e-5);
}
float geometrySchlickGGX(float NdotV, float roughness) {
  float r = roughness + 1.0;
  float k = (r * r) / 8.0;
  return NdotV / max(NdotV * (1.0 - k) + k, 1e-5);
}
vec3 specGGX(vec3 N, vec3 V, vec3 L, vec3 lightColor, float roughness, float f0) {
  vec3 H = normalize(V + L);
  float NdotL = max(dot(N, L), 0.0);
  float NdotV = max(dot(N, V), 0.001);
  if (NdotL <= 0.0) return vec3(0.0);
  float NDF = distributionGGX(N, H, roughness);
  float G = geometrySchlickGGX(NdotV, roughness) * geometrySchlickGGX(NdotL, roughness);
  float F = f0 + (1.0 - f0) * pow(clamp(1.0 - max(dot(H, V), 0.0), 0.0, 1.0), 5.0);
  float msLift = 1.0 + roughness * 0.42;
  return vec3((NDF * G * F) / max(4.0 * NdotV * NdotL, 0.003)) * lightColor * NdotL * msLift;
}

// Blender 4.x AgX-inspired studio filmic tone mapper: vivid midtone contrast + pure luminous pearl highlights.
vec3 blenderAgX(vec3 x) {
  x = max(x, vec3(0.0));
  const mat3 inset = mat3(
    0.856627, 0.137319, 0.111898,
    0.095121, 0.761242, 0.076799,
    0.048252, 0.101439, 0.811303
  );
  const mat3 outset = mat3(
    1.127100, -0.141330, -0.141330,
   -0.110607,  1.157824, -0.110607,
   -0.016493, -0.016493,  1.251936
  );
  vec3 v = inset * x;
  v = (v * (2.62 * v + 0.025)) / (v * (2.42 * v + 0.54) + 0.12);
  v = clamp(outset * v, 0.0, 1.0);
  return mix(v, v * v * (3.0 - 2.0 * v), 0.14);
}

float studioSoftbox(vec3 dir, vec3 center, vec3 axisU, vec3 axisV, vec2 halfSize, float rough) {
  float facing = dot(dir, center);
  if (facing <= 0.0) return 0.0;
  vec3 p = dir / max(facing, 0.18) - center;
  float u = abs(dot(p, axisU));
  float v = abs(dot(p, axisV));
  float feather = mix(0.024, 0.84, rough);
  vec2 edge = halfSize + vec2(feather);
  float sx = 1.0 - smoothstep(max(halfSize.x - feather * 0.35, 0.0), edge.x, u);
  float sy = 1.0 - smoothstep(max(halfSize.y - feather * 0.35, 0.0), edge.y, v);
  float norm = (halfSize.x * halfSize.y) / max((halfSize.x + feather * 0.58) * (halfSize.y + feather * 0.58), 1e-4);
  return sx * sy * mix(1.0, norm, 0.60) * smoothstep(0.0, 0.24, facing);
}

// Architectural paned studio loft skylight with dark mullions softening naturally with roughness.
float studioWindowGrid(vec3 dir, vec3 center, vec3 axisU, vec3 axisV, vec2 halfSize, vec2 panes, float rough) {
  float facing = dot(dir, center);
  if (facing <= 0.0) return 0.0;
  vec3 p = dir / max(facing, 0.18) - center;
  float u = dot(p, axisU);
  float v = dot(p, axisV);
  float feather = mix(0.020, 0.82, rough);
  float sx = 1.0 - smoothstep(max(halfSize.x - feather * 0.30, 0.0), halfSize.x + feather, abs(u));
  float sy = 1.0 - smoothstep(max(halfSize.y - feather * 0.30, 0.0), halfSize.y + feather, abs(v));
  float mullionVis = 1.0 - smoothstep(0.05, 0.36, rough);
  float pu = abs(fract((u / (2.0 * halfSize.x) + 0.5) * panes.x) - 0.5) * 2.0;
  float pv = abs(fract((v / (2.0 * halfSize.y) + 0.5) * panes.y) - 0.5) * 2.0;
  float mullion = smoothstep(0.84, 0.94, max(pu, pv)) * mullionVis;
  float norm = (halfSize.x * halfSize.y) / max((halfSize.x + feather * 0.56) * (halfSize.y + feather * 0.56), 1e-4);
  return sx * sy * (1.0 - 0.86 * mullion) * mix(1.0, norm, 0.58) * smoothstep(0.0, 0.24, facing);
}

// Photorealistic Blender Photography Loft Environment:
// warm/cool studio room temperature split + mullioned ceiling skylight + matte-black negative-fill flags +
// tabletop horizon & contact-shadow underside reflection + dark-field glass rim diffusers.
vec3 sampleStudioRoom(vec3 dir, float rough, bool forRefraction) {
  vec3 d = normalize(dir);
  vec3 roomFloor = mix(vec3(0.032, 0.024, 0.018), vec3(0.008, 0.020, 0.038), uThemeDark);
  vec3 roomWall  = mix(vec3(0.016, 0.013, 0.012), vec3(0.005, 0.014, 0.030), uThemeDark);
  vec3 roomCeil  = mix(vec3(0.068, 0.064, 0.060), vec3(0.028, 0.062, 0.112), uThemeDark);
  float horizon = smoothstep(-0.04, 0.08, d.y);
  float tableShadow = 1.0 - 0.72 * smoothstep(-0.48, -0.92, d.y);
  float tableSheen = smoothstep(-0.02, -0.28, d.y) * smoothstep(-0.75, -0.22, d.y) * (1.0 - 0.45 * rough);
  vec3 lowerHalf = roomFloor * tableShadow + mix(vec3(0.16, 0.12, 0.085), vec3(0.06, 0.16, 0.28), uThemeDark) * tableSheen;
  vec3 upperHalf = mix(roomWall, roomCeil, smoothstep(0.0, 0.85, d.y));
  vec3 env = mix(lowerHalf, upperHalf, horizon);

  // Overhead 3x2 Mullioned Studio Skylight
  vec3 box1C = normalize(vec3(0.36, 0.86, 0.52));
  vec3 box1U = normalize(cross(vec3(0.0, 0.0, 1.0), box1C));
  vec3 box1V = cross(box1C, box1U);
  float sbKey = studioWindowGrid(d, box1C, box1U, box1V, vec2(0.62, 0.30), vec2(3.0, 2.0), rough);
  vec3 sbKeyCol = mix(vec3(5.6, 5.05, 4.35), vec3(4.2, 5.05, 6.25), uThemeDark);
  env += sbKeyCol * sbKey;

  // Tall Left Cool North-Window Softbox
  vec3 box2C = normalize(vec3(-0.88, 0.16, 0.44));
  vec3 box2U = normalize(cross(vec3(0.0, 1.0, 0.0), box2C));
  vec3 box2V = cross(box2C, box2U);
  float sbLeft = studioWindowGrid(d, box2C, box2U, box2V, vec2(0.18, 0.88), vec2(1.0, 3.0), rough);
  vec3 sbLeftCol = mix(vec3(2.45, 3.35, 4.95), vec3(1.65, 3.85, 5.80), uThemeDark);
  env += sbLeftCol * sbLeft;

  // Right Tall Warm Tungsten-Amber Studio Strip
  vec3 box3C = normalize(vec3(0.86, -0.04, 0.50));
  vec3 box3U = normalize(cross(vec3(0.0, 1.0, 0.0), box3C));
  vec3 box3V = cross(box3C, box3U);
  float sbRight = studioSoftbox(d, box3C, box3U, box3V, vec2(0.15, 0.78), rough);
  vec3 sbRightCol = mix(vec3(3.65, 2.50, 1.55), vec3(1.55, 2.85, 4.25), uThemeDark);
  env += sbRightCol * sbRight;

  // Matte-Black Negative-Fill Studio Flags
  vec3 flL = normalize(vec3(-0.56, 0.06, 0.82));
  vec3 flLU = normalize(cross(vec3(0.0, 1.0, 0.0), flL));
  vec3 flLV = cross(flL, flLU);
  float flagL = studioSoftbox(d, flL, flLU, flLV, vec2(0.20, 0.92), rough * 0.85);
  vec3 flR = normalize(vec3(0.56, -0.04, 0.82));
  vec3 flRU = normalize(cross(vec3(0.0, 1.0, 0.0), flR));
  vec3 flRV = cross(flR, flRU);
  float flagR = studioSoftbox(d, flR, flRU, flRV, vec2(0.18, 0.86), rough * 0.85);
  float negFill = clamp(flagL + flagR, 0.0, 1.0) * (1.0 - 0.52 * rough);
  env *= (1.0 - 0.76 * negFill);

  // Behind-Glass Dark-Field Studio Rim Diffusers
  vec3 rimL = normalize(-uCamBack * 0.50 - uCamRight * 0.85 + uCamUp * 0.14);
  vec3 rimR = normalize(-uCamBack * 0.50 + uCamRight * 0.85 - uCamUp * 0.10);
  float sbRimL = studioSoftbox(d, rimL, uCamUp, normalize(cross(rimL, uCamUp)), vec2(0.88, 0.19), mix(rough, 0.26, 0.35));
  float sbRimR = studioSoftbox(d, rimR, uCamUp, normalize(cross(rimR, uCamUp)), vec2(0.88, 0.19), mix(rough, 0.26, 0.35));
  float rimGain = forRefraction ? 1.42 : 0.88;
  env += mix(vec3(1.65, 1.85, 2.25), vec3(0.85, 1.85, 2.65), uThemeDark) * sbRimL * rimGain;
  env += mix(vec3(2.15, 1.65, 1.18), vec3(1.10, 1.75, 2.35), uThemeDark) * sbRimR * rimGain * 0.86;

  if (forRefraction) {
    float ribBand = smoothstep(0.62, 0.96, cos(d.y * 12.0)) * (1.0 - smoothstep(0.18, 0.86, rough));
    float sideMask = smoothstep(0.18, 0.68, abs(dot(d, uCamRight)));
    env += mix(vec3(0.32, 0.28, 0.24), vec3(0.14, 0.34, 0.52), uThemeDark) * ribBand * sideMask * 0.40;
  }
  return env;
}

vec4 sampleFrostedLevel(vec2 uv, float blurAmt) {
  vec2 cuv = clamp(uv, vec2(0.002), vec2(0.998));
  vec4 s0 = texture(uInteriorSharp, cuv);
  vec4 s1 = texture(uInteriorMed, cuv);
  vec4 s2 = texture(uInteriorWide, cuv);
  if (blurAmt < 0.5) return mix(s0, s1, blurAmt * 2.0);
  return mix(s1, s2, (blurAmt - 0.5) * 2.0);
}

// 4-tap rotated ground-glass micro-gather for stochastic Blender-style frosted refraction.
vec4 sampleGroundGlassInterior(vec2 uv, float blurAmt, float jitterAng) {
  float rad = blurAmt * 0.0042;
  if (rad < 0.0005) return sampleFrostedLevel(uv, blurAmt);
  vec2 r0 = vec2(cos(jitterAng), sin(jitterAng)) * rad;
  vec2 r1 = vec2(-r0.y, r0.x);
  return 0.25 * (
    sampleFrostedLevel(uv + r0, blurAmt) +
    sampleFrostedLevel(uv - r0, blurAmt) +
    sampleFrostedLevel(uv + r1, blurAmt) +
    sampleFrostedLevel(uv - r1, blurAmt)
  );
}

// Multi-scale world-space horizon ambient occlusion for sculptural crevice & tunnel depth.
float computeGlassAO(ivec2 pixel, vec3 P0, vec3 Ngeom, float jitterAng) {
  float occ = 0.0;
  float weightSum = 0.0;
  ivec2 maxPx = ivec2(uResolution) - ivec2(1);
  for (int i = 0; i < 8; i++) {
    float fi = float(i);
    float ang = jitterAng + fi * 2.3999632;
    float rad = (i < 4) ? 7.0 : 21.0;
    ivec2 sp = clamp(pixel + ivec2(round(vec2(cos(ang), sin(ang)) * rad)), ivec2(0), maxPx);
    vec4 ng = texelFetch(uFrontGeom, sp, 0);
    if (ng.w > 0.0) {
      vec2 suv = (vec2(sp) + 0.5) / uResolution;
      vec2 sndc = suv * 2.0 - 1.0 + uLensOffset;
      vec3 sRay = normalize(sndc.x * uAspect * uTanHalfFov * uCamRight + sndc.y * uTanHalfFov * uCamUp - uCamBack);
      vec3 Ps = uCamera + sRay * ng.w;
      vec3 diff = Ps - P0;
      float dist = length(diff);
      if (dist > 0.004 && dist < 0.80) {
        vec3 dir = diff / dist;
        float horizon = max(dot(dir, Ngeom) - 0.14, 0.0);
        float falloff = 1.0 - smoothstep(0.08, 0.68, dist);
        occ += horizon * falloff;
      }
      weightSum += 1.0;
    }
  }
  float rawOcc = occ / max(weightSum, 1.0);
  return clamp(1.0 - rawOcc * 1.65, 0.36, 1.0);
}

vec3 applyVolumeAttenuation(vec3 radiance, float dist, vec3 attenColor, float attenDist) {
  vec3 coeff = -log(max(attenColor, vec3(1e-4))) / max(attenDist, 1e-4);
  return radiance * exp(-coeff * dist);
}

vec2 projectTransmissionUV(vec3 P0, vec3 refractDir, float transThickness, vec2 baseUV) {
  vec3 exitPos = P0 + normalize(refractDir) * transThickness;
  vec4 clip = uViewProj * vec4(exitPos, 1.0);
  vec2 projUV = (clip.xy / max(clip.w, 0.08)) * 0.5 + 0.5;
  vec2 delta = clamp(projUV - baseUV, vec2(-0.14), vec2(0.14));
  return baseUV + delta;
}

void main() {
  ivec2 pixel = ivec2(gl_FragCoord.xy);
  vec4 front = texelFetch(uFrontGeom, pixel, 0);
  if (front.w <= 0.0) {
    outColor = vec4(0.0);
    return;
  }
  vec4 meta = texelFetch(uFrontMeta, pixel, 0);
  float divCore0 = meta.x;
  float divCasing0 = meta.y;
  float divHalo0 = meta.z;

  vec2 uv = gl_FragCoord.xy / uResolution;
  vec2 ndc = uv * 2.0 - 1.0 + uLensOffset;
  vec3 rayDir = normalize(
    ndc.x * uAspect * uTanHalfFov * uCamRight +
    ndc.y * uTanHalfFov * uCamUp -
    uCamBack
  );
  vec3 V = -rayDir;
  vec3 P0 = uCamera + rayDir * front.w;
  vec3 Ngeom = normalize(front.xyz);
  float pxWorld = max(front.w * uTanHalfFov * 2.0 / max(uResolution.y, 1.0), 1e-4);
  float jitterAng = pixelNoise(pixel) * 6.2831853;

  // Frozen trial preset: Frost = 70%, Surface texture = 5%, Optical thickness = 50% (IOR = 1.52 optical glass).
  const float frost = 0.70;
  const float texAmt = 0.05;
  const float thickCtl = 1.235;
  const float ior = 1.52;
  const float disp = 0.0085;

  vec3 Ncore, Ncoat;
  float microSatin;
  computeTactileNormals(P0, Ngeom, V, pxWorld, frost, texAmt, Ncore, Ncoat, microSatin);
  float NdotV = max(dot(Ncore, V), 0.002);
  float NcoatDotV = max(dot(Ncoat, V), 0.002);
  float NgeomDotV = max(dot(Ngeom, V), 0.002);

  float glassAO = computeGlassAO(pixel, P0, Ngeom, jitterAng);

  vec4 back = texelFetch(uBackGeom, pixel, 0);
  bool hasBack = back.w > front.w + 0.004;
  float geomGap = hasBack ? clamp(back.w - front.w, 0.02, 2.8) : 0.0;
  float cosThetaT = sqrt(max(1.0 - (1.0 - NgeomDotV * NgeomDotV) / (ior * ior), 0.08));
  float wallPath = 0.24 / max(cosThetaT, 0.28);
  float cloud = smoothNoise3D(P0 * 4.2) * 0.65 + smoothNoise3D(P0 * 10.5) * 0.35;
  float opticalThickness = (hasBack ? (0.42 * wallPath + 0.90 * geomGap) : (1.16 * wallPath)) * thickCtl * (0.90 + 0.20 * cloud);
  float rayThick = clamp(hasBack ? (0.30 * wallPath + 0.50 * geomGap) : (0.54 * wallPath), 0.08, 1.10) * thickCtl;

  vec3 refrR = refract(rayDir, Ncore, 1.0 / (ior - disp));
  vec3 refrG = refract(rayDir, Ncore, 1.0 / ior);
  vec3 refrB = refract(rayDir, Ncore, 1.0 / (ior + disp));

  vec2 uvR = projectTransmissionUV(P0, refrR, rayThick, uv);
  vec2 uvG = projectTransmissionUV(P0, refrG, rayThick, uv);
  vec2 uvB = projectTransmissionUV(P0, refrB, rayThick, uv);

  float depthBlur = hasBack ? clamp(0.16 + geomGap * 0.92, 0.16, 1.0) : 0.48;
  float blurAmt = clamp(frost * mix(0.38, 1.0, depthBlur) * 0.96, 0.18, 0.98);

  vec4 intR = sampleGroundGlassInterior(uvR, blurAmt, jitterAng);
  vec4 intG = sampleGroundGlassInterior(uvG, blurAmt, jitterAng + 1.047);
  vec4 intB = sampleGroundGlassInterior(uvB, blurAmt, jitterAng + 2.094);

  vec3 backN = hasBack ? normalize(back.xyz) : -Ncore;
  float cosExit = abs(dot(refrG, backN));
  float sin2Crit = clamp((1.0 - cosExit * cosExit) * (ior * ior), 0.0, 1.4);
  float tirBlend = smoothstep(0.84, 1.04, sin2Crit);
  vec3 reflExit = reflect(refrG, backN);
  vec3 rawExitR = refract(refrR, backN, ior - disp);
  vec3 rawExitG = refract(refrG, backN, ior);
  vec3 rawExitB = refract(refrB, backN, ior + disp);
  vec3 safeExitR = (dot(rawExitR, rawExitR) > 0.001) ? normalize(rawExitR) : reflExit;
  vec3 safeExitG = (dot(rawExitG, rawExitG) > 0.001) ? normalize(rawExitG) : reflExit;
  vec3 safeExitB = (dot(rawExitB, rawExitB) > 0.001) ? normalize(rawExitB) : reflExit;
  vec3 envDirR = normalize(mix(safeExitR, reflExit, tirBlend));
  vec3 envDirG = normalize(mix(safeExitG, reflExit, tirBlend));
  vec3 envDirB = normalize(mix(safeExitB, reflExit, tirBlend));

  float envRefrRough = clamp(0.36 + clamp(opticalThickness * 0.14, 0.0, 0.28), 0.34, 0.82);
  vec3 envBg;
  envBg.r = sampleStudioRoom(envDirR, envRefrRough, true).r;
  envBg.g = sampleStudioRoom(envDirG, envRefrRough, true).g;
  envBg.b = sampleStudioRoom(envDirB, envRefrRough, true).b;

  vec3 behindGlass = vec3(
    intR.r + (1.0 - intR.a) * envBg.r,
    intG.g + (1.0 - intG.a) * envBg.g,
    intB.b + (1.0 - intB.a) * envBg.b
  );
  behindGlass *= mix(1.0, 1.08, tirBlend);

  vec3 attenColor = mix(vec3(0.70, 0.82, 0.82), vec3(0.56, 0.82, 0.94), uThemeDark);
  vec3 attenuated = applyVolumeAttenuation(behindGlass, opticalThickness, attenColor, 1.05);

  float scatterAmount = (1.0 - exp(-frost * 1.18 * opticalThickness)) * 0.56;
  vec3 Lkey = normalize(vec3(0.36, 0.86, 0.52));
  vec3 Lfill = normalize(vec3(-0.88, 0.16, 0.44));
  vec3 Lright = normalize(vec3(0.86, -0.04, 0.50));
  vec3 Lunder = normalize(vec3(0.04, -0.92, 0.36));
  vec3 keyCol = mix(vec3(3.15, 2.82, 2.40), vec3(2.45, 2.95, 3.75), uThemeDark);
  vec3 fillCol = mix(vec3(1.25, 1.70, 2.45), vec3(0.90, 2.05, 3.15), uThemeDark);
  vec3 rightCol = mix(vec3(1.85, 1.28, 0.82), vec3(0.95, 1.55, 2.25), uThemeDark);

  float wrapKey = clamp((dot(Ncore, Lkey) + 0.34) / 1.34, 0.0, 1.0);
  float wrapFill = clamp((dot(Ncore, Lfill) + 0.40) / 1.40, 0.0, 1.0);
  float wrapRight = clamp((dot(Ncore, Lright) + 0.36) / 1.36, 0.0, 1.0);
  float backScatter = pow(clamp(dot(-V, Lkey), 0.0, 1.0), 2.6) * 0.50
                    + pow(clamp(dot(-V, Lfill), 0.0, 1.0), 2.3) * 0.36
                    + pow(clamp(dot(-V, Lright), 0.0, 1.0), 2.3) * 0.32;
  float rimTranslucency = exp(-abs(opticalThickness - 0.55) * 0.85) * pow(1.0 - NgeomDotV, 1.8) * 0.42;
  float caustic = pow(clamp(dot(refrG, -Lkey), 0.0, 1.0), 5.0) * 0.42;
  float selfOccl = mix(1.0, 0.48, smoothstep(0.45, 2.1, opticalThickness)) * mix(0.55, 1.0, glassAO);

  vec3 fogAlbedo = mix(vec3(0.84, 0.83, 0.80), vec3(0.64, 0.84, 0.95), uThemeDark);
  vec3 litFog = fogAlbedo * (
    mix(vec3(0.035, 0.034, 0.036), vec3(0.024, 0.058, 0.095), uThemeDark) +
    keyCol * (0.28 * wrapKey + 0.30 * backScatter + rimTranslucency) +
    fillCol * (0.22 * wrapFill) +
    rightCol * (0.16 * wrapRight)
  ) * selfOccl;

  vec3 transmitted = attenuated * mix(1.0, 0.54, scatterAmount) * mix(0.68, 1.0, glassAO)
                   + litFog * scatterAmount
                   + keyCol * fogAlbedo * caustic * exp(-opticalThickness * 0.42);

  float tirMargin = smoothstep(0.04, 0.22, NgeomDotV) * (1.0 - smoothstep(0.22, 0.48, NgeomDotV)) * 0.26;
  transmitted *= (1.0 - tirMargin);

  const float f0 = 0.0426;
  float fresnelCore = f0 + (1.0 - f0) * pow(1.0 - NdotV, 4.5);
  float baseReflW = clamp(mix(fresnelCore, f0 + (0.56 - f0) * pow(1.0 - NdotV, 3.0), 0.38), 0.04, 0.92);
  vec3 coreEnvRefl = sampleStudioRoom(reflect(rayDir, Ncore), 0.38, false) * mix(0.52, 1.0, glassAO);
  vec3 coreSpec = (
    specGGX(Ncore, V, Lkey, keyCol * 1.45, 0.30, f0) +
    specGGX(Ncore, V, Lfill, fillCol * 1.25, 0.34, f0) +
    specGGX(Ncore, V, Lright, rightCol * 1.15, 0.36, f0) +
    specGGX(Ncore, V, Lunder, vec3(0.75, 0.80, 0.90), 0.42, f0) * 0.45
  ) * (1.0 + 0.28 * microSatin) * mix(0.60, 1.0, glassAO);

  vec3 baseGlass = mix(transmitted, coreEnvRefl, baseReflW) + coreSpec;

  const float clearcoatStrength = 0.82;
  const float coatRough = 0.036;
  float fCoat = 0.042 + 0.958 * pow(1.0 - NcoatDotV, 4.8);
  vec3 coatEnvRefl = sampleStudioRoom(reflect(rayDir, Ncoat), coatRough, false) * mix(0.45, 1.0, glassAO);
  vec3 coatSpec = (
    specGGX(Ncoat, V, Lkey, keyCol * 2.4, coatRough, 0.045) +
    specGGX(Ncoat, V, Lfill, fillCol * 1.75, coatRough + 0.018, 0.045) * 0.78 +
    specGGX(Ncoat, V, Lright, rightCol * 1.60, coatRough + 0.020, 0.045) * 0.72
  ) * mix(0.55, 1.0, glassAO);
  vec3 color = baseGlass * (1.0 - clearcoatStrength * fCoat * 0.78)
             + clearcoatStrength * (coatEnvRefl * fCoat * 0.92 + coatSpec * 0.76);

  vec3 divCol = mix(vec3(4.2, 1.95, 0.42), vec3(0.36, 3.25, 4.05), uThemeDark);
  color *= (1.0 - 0.80 * divCasing0);
  color += divCol * divHalo0 * 0.36;
  if (meta.w > 0.) divCol = 2.4 * curveColor(int(meta.w));
  color = mix(color, divCol, divCore0);

  color = blenderAgX(color);
  color = pow(color, vec3(1.0 / 2.2));
  color += (pixelNoise(pixel) - 0.5) / 420.0;
  outColor = vec4(color, 1.0);
}`;

  function createDepthPeeler(gl, surfaceProgram) {
    if (!gl.getExtension('EXT_color_buffer_float'))
      throw new Error('The 3D view requires floating-point render targets.');
    const copyProgram = program(gl, PEEL_FULLSCREEN_VS, PEEL_COPY_FS);
    const resolveProgram = program(gl, PEEL_FULLSCREEN_VS, PEEL_RESOLVE_FS);
    const blurProgram = program(gl, PEEL_FULLSCREEN_VS, GLASS_BLUR_FS);
    const glassResolveProgram = program(gl, PEEL_FULLSCREEN_VS, GLASS_RESOLVE_FS);
    const copyLayerLoc = gl.getUniformLocation(copyProgram, 'uLayer');
    const resolveFrontLoc = gl.getUniformLocation(resolveProgram, 'uFront');
    const blurLoc = {
      source: gl.getUniformLocation(blurProgram, 'uSource'),
      invOutSize: gl.getUniformLocation(blurProgram, 'uInvOutSize'),
      step: gl.getUniformLocation(blurProgram, 'uStep')
    };
    const glassLoc = {
      frontGeom: gl.getUniformLocation(glassResolveProgram, 'uFrontGeom'),
      frontMeta: gl.getUniformLocation(glassResolveProgram, 'uFrontMeta'),
      backGeom: gl.getUniformLocation(glassResolveProgram, 'uBackGeom'),
      interiorSharp: gl.getUniformLocation(glassResolveProgram, 'uInteriorSharp'),
      interiorMed: gl.getUniformLocation(glassResolveProgram, 'uInteriorMed'),
      interiorWide: gl.getUniformLocation(glassResolveProgram, 'uInteriorWide'),
      resolution: gl.getUniformLocation(glassResolveProgram, 'uResolution'),
      viewProj: gl.getUniformLocation(glassResolveProgram, 'uViewProj'),
      camera: gl.getUniformLocation(glassResolveProgram, 'uCamera'),
      camRight: gl.getUniformLocation(glassResolveProgram, 'uCamRight'),
      camUp: gl.getUniformLocation(glassResolveProgram, 'uCamUp'),
      camBack: gl.getUniformLocation(glassResolveProgram, 'uCamBack'),
      tanHalfFov: gl.getUniformLocation(glassResolveProgram, 'uTanHalfFov'),
      lensOffset: gl.getUniformLocation(glassResolveProgram, 'uLensOffset'),
      aspect: gl.getUniformLocation(glassResolveProgram, 'uAspect'),
      themeDark: gl.getUniformLocation(glassResolveProgram, 'uThemeDark')
    };
    const fullscreenVao = gl.createVertexArray();
    const passLoc = gl.getUniformLocation(surfaceProgram, 'uRenderPass');
    const prevLoc = gl.getUniformLocation(surfaceProgram, 'uHasPreviousDepth');
    const prevSampler = gl.getUniformLocation(surfaceProgram, 'uPreviousDepth');
    const accSampler = gl.getUniformLocation(surfaceProgram, 'uAccumulated');
    let targets = null;
    const zero = new Float32Array([0, 0, 0, 0]);
    const one = new Float32Array([1]);
    function bindTexture(unit, texture) {
      gl.activeTexture(gl.TEXTURE0 + unit);
      gl.bindTexture(gl.TEXTURE_2D, texture);
    }
    function releaseTargets() {
      if (!targets) return;
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      for (let i = 0; i < 6; i++) bindTexture(i, null);
      targets.framebuffers.forEach((f) => gl.deleteFramebuffer(f));
      targets.textures.forEach((t) => gl.deleteTexture(t));
      targets = null;
    }
    function allocate(width, height) {
      const textures = [],
        framebuffers = [];
      function texture(internalFormat, w = width, h = height, filter = gl.NEAREST) {
        const t = gl.createTexture();
        if (!t) throw new Error('Unable to allocate a transparency texture.');
        textures.push(t);
        gl.bindTexture(gl.TEXTURE_2D, t);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, filter);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, filter);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
        gl.texStorage2D(gl.TEXTURE_2D, 1, internalFormat, w, h);
        return t;
      }
      function framebuffer(color, depth = null, color1 = null) {
        const f = gl.createFramebuffer();
        if (!f) throw new Error('Unable to allocate a transparency framebuffer.');
        framebuffers.push(f);
        gl.bindFramebuffer(gl.FRAMEBUFFER, f);
        gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, color, 0);
        if (color1)
          gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT1, gl.TEXTURE_2D, color1, 0);
        if (depth)
          gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, depth, 0);
        gl.drawBuffers(color1 ? [gl.COLOR_ATTACHMENT0, gl.COLOR_ATTACHMENT1] : [gl.COLOR_ATTACHMENT0]);
        if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE)
          throw new Error('Depth-peeling framebuffer is not supported.');
        return f;
      }
      try {
        const halfW = Math.max(1, width >> 1),
          halfH = Math.max(1, height >> 1);
        const quarterW = Math.max(1, width >> 2),
          quarterH = Math.max(1, height >> 2);
        const layerColor = texture(gl.RGBA16F),
          depth0 = texture(gl.DEPTH_COMPONENT24),
          depth1 = texture(gl.DEPTH_COMPONENT24);
        const accumulation = texture(gl.RGBA16F, width, height, gl.LINEAR);
        const glassFrontGeom = texture(gl.RGBA16F),
          glassFrontMeta = texture(gl.RGBA16F),
          glassBackGeom = texture(gl.RGBA16F);
        const blurHalfA = texture(gl.RGBA16F, halfW, halfH, gl.LINEAR),
          blurHalfB = texture(gl.RGBA16F, halfW, halfH, gl.LINEAR);
        const blurQuarterA = texture(gl.RGBA16F, quarterW, quarterH, gl.LINEAR),
          blurQuarterB = texture(gl.RGBA16F, quarterW, quarterH, gl.LINEAR);

        const peelFbo = [framebuffer(layerColor, depth0), framebuffer(layerColor, depth1)];
        const accumulationFbo = framebuffer(accumulation);
        const glassFrontFbo = framebuffer(glassFrontGeom, depth0, glassFrontMeta);
        const glassPeelBackFbo = framebuffer(layerColor, depth1, glassBackGeom);
        const blurHalfAFbo = framebuffer(blurHalfA);
        const blurHalfBFbo = framebuffer(blurHalfB);
        const blurQuarterAFbo = framebuffer(blurQuarterA);
        const blurQuarterBFbo = framebuffer(blurQuarterB);

        const err = gl.getError();
        if (err !== gl.NO_ERROR)
          throw new Error('Transparency allocation failed (WebGL ' + err + ').');
        return {
          width,
          height,
          halfW,
          halfH,
          quarterW,
          quarterH,
          layerColor,
          depth: [depth0, depth1],
          accumulation,
          glassFrontGeom,
          glassFrontMeta,
          glassBackGeom,
          blurHalfA,
          blurHalfB,
          blurQuarterA,
          blurQuarterB,
          peelFbo,
          accumulationFbo,
          glassFrontFbo,
          glassPeelBackFbo,
          blurHalfAFbo,
          blurHalfBFbo,
          blurQuarterAFbo,
          blurQuarterBFbo,
          textures,
          framebuffers
        };
      } catch (error) {
        gl.bindFramebuffer(gl.FRAMEBUFFER, null);
        gl.bindTexture(gl.TEXTURE_2D, null);
        framebuffers.forEach((f) => gl.deleteFramebuffer(f));
        textures.forEach((t) => gl.deleteTexture(t));
        throw error;
      }
    }
    function ensureTargets(width, height) {
      if (targets && targets.width === width && targets.height === height) return;
      releaseTargets();
      if (width * height * 60 > 256 * 1024 * 1024)
        throw new Error('Transparency exceeds the 256 MiB render-target budget.');
      targets = allocate(width, height);
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      for (let i = 0; i < 6; i++) bindTexture(i, null);
    }
    function render(width, height, vao, drawLayer, layers = 6) {
      ensureTargets(width, height);
      const t = targets;
      gl.viewport(0, 0, width, height);
      gl.disable(gl.CULL_FACE);
      gl.disable(gl.BLEND);
      gl.enable(gl.DEPTH_TEST);
      gl.depthFunc(gl.LEQUAL);
      gl.depthMask(true);
      gl.colorMask(true, true, true, true);
      gl.useProgram(surfaceProgram);
      gl.bindVertexArray(vao);
      gl.uniform1i(prevSampler, 1);
      gl.uniform1i(accSampler, 2);
      for (let i = 0; i < 6; i++) bindTexture(i, null);

      gl.bindFramebuffer(gl.FRAMEBUFFER, t.accumulationFbo);
      gl.clearBufferfv(gl.COLOR, 0, zero);

      for (let layer = 0; layer < layers; layer++) {
        const current = layer & 1;
        gl.bindFramebuffer(gl.FRAMEBUFFER, t.peelFbo[current]);
        gl.enable(gl.DEPTH_TEST);
        gl.depthMask(true);
        gl.disable(gl.BLEND);
        gl.clearBufferfv(gl.COLOR, 0, zero);
        gl.clearBufferfv(gl.DEPTH, 0, one);
        gl.useProgram(surfaceProgram);
        gl.bindVertexArray(vao);
        bindTexture(1, layer ? t.depth[current ^ 1] : null);
        bindTexture(2, t.accumulation);
        gl.uniform1i(passLoc, 2);
        gl.uniform1i(prevLoc, layer ? 1 : 0);
        drawLayer();

        gl.bindFramebuffer(gl.FRAMEBUFFER, t.accumulationFbo);
        gl.disable(gl.DEPTH_TEST);
        gl.depthMask(false);
        gl.enable(gl.BLEND);
        gl.blendEquation(gl.FUNC_ADD);
        gl.blendFuncSeparate(gl.ONE_MINUS_DST_ALPHA, gl.ONE, gl.ONE_MINUS_DST_ALPHA, gl.ONE);
        gl.useProgram(copyProgram);
        gl.bindVertexArray(fullscreenVao);
        bindTexture(0, t.layerColor);
        bindTexture(1, null);
        bindTexture(2, null);
        gl.uniform1i(copyLayerLoc, 0);
        gl.drawArrays(gl.TRIANGLES, 0, 3);
      }
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      gl.disable(gl.BLEND);
      gl.disable(gl.DEPTH_TEST);
      gl.depthMask(true);
      gl.clearColor(0, 0, 0, 0);
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
      gl.useProgram(resolveProgram);
      gl.bindVertexArray(fullscreenVao);
      bindTexture(0, t.accumulation);
      bindTexture(1, null);
      bindTexture(2, null);
      gl.uniform1i(resolveFrontLoc, 0);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
      for (let i = 0; i < 3; i++) bindTexture(i, null);
      gl.useProgram(surfaceProgram);
      gl.bindVertexArray(vao);
      gl.uniform1i(passLoc, 0);
      gl.enable(gl.DEPTH_TEST);
      gl.depthMask(true);
    }
    function renderGlass(width, height, vao, drawLayer, cfg) {
      ensureTargets(width, height);
      const t = targets;
      gl.viewport(0, 0, width, height);
      gl.disable(gl.CULL_FACE);
      gl.disable(gl.BLEND);
      gl.enable(gl.DEPTH_TEST);
      gl.depthFunc(gl.LEQUAL);
      gl.depthMask(true);
      gl.colorMask(true, true, true, true);
      gl.useProgram(surfaceProgram);
      gl.bindVertexArray(vao);
      gl.uniform1i(prevSampler, 1);
      gl.uniform1i(accSampler, 2);
      for (let i = 0; i < 6; i++) bindTexture(i, null);

      // Pass 1: Front Glass Layer-0 G-Buffer (world normal + linear depth + front D=0 metadata -> depth[0]).
      gl.bindFramebuffer(gl.FRAMEBUFFER, t.glassFrontFbo);
      gl.clearBufferfv(gl.COLOR, 0, zero);
      gl.clearBufferfv(gl.COLOR, 1, zero);
      gl.clearBufferfv(gl.DEPTH, 0, one);
      gl.uniform1i(passLoc, 3);
      gl.uniform1i(prevLoc, 0);
      drawLayer();

      gl.bindFramebuffer(gl.FRAMEBUFFER, t.accumulationFbo);
      gl.clearBufferfv(gl.COLOR, 0, zero);

      // Pass 2: Peel 5 interior layers behind Layer 0 into linear HDR accumulation, capturing Layer 1 back-wall geometry.
      for (let layer = 1; layer <= 5; layer++) {
        const current = layer & 1;
        const prev = current ^ 1;
        gl.bindFramebuffer(gl.FRAMEBUFFER, layer === 1 ? t.glassPeelBackFbo : t.peelFbo[current]);
        gl.enable(gl.DEPTH_TEST);
        gl.depthMask(true);
        gl.disable(gl.BLEND);
        gl.clearBufferfv(gl.COLOR, 0, zero);
        if (layer === 1) gl.clearBufferfv(gl.COLOR, 1, zero);
        gl.clearBufferfv(gl.DEPTH, 0, one);
        gl.useProgram(surfaceProgram);
        gl.bindVertexArray(vao);
        bindTexture(1, t.depth[prev]);
        bindTexture(2, t.accumulation);
        gl.uniform1i(passLoc, 2);
        gl.uniform1i(prevLoc, 1);
        drawLayer();

        gl.bindFramebuffer(gl.FRAMEBUFFER, t.accumulationFbo);
        gl.disable(gl.DEPTH_TEST);
        gl.depthMask(false);
        gl.enable(gl.BLEND);
        gl.blendEquation(gl.FUNC_ADD);
        gl.blendFuncSeparate(gl.ONE_MINUS_DST_ALPHA, gl.ONE, gl.ONE_MINUS_DST_ALPHA, gl.ONE);
        gl.useProgram(copyProgram);
        gl.bindVertexArray(fullscreenVao);
        bindTexture(0, t.layerColor);
        bindTexture(1, null);
        bindTexture(2, null);
        gl.uniform1i(copyLayerLoc, 0);
        gl.drawArrays(gl.TRIANGLES, 0, 3);
      }

      // Pass 3: Multi-scale separable Gaussian frosted blur pyramid (linear HDR premultiplied RGBA16F).
      gl.disable(gl.BLEND);
      gl.disable(gl.DEPTH_TEST);
      gl.depthMask(false);
      gl.useProgram(blurProgram);
      gl.bindVertexArray(fullscreenVao);
      gl.uniform1i(blurLoc.source, 0);

      gl.viewport(0, 0, t.halfW, t.halfH);
      gl.bindFramebuffer(gl.FRAMEBUFFER, t.blurHalfAFbo);
      bindTexture(0, t.accumulation);
      gl.uniform2f(blurLoc.invOutSize, 1 / t.halfW, 1 / t.halfH);
      gl.uniform2f(blurLoc.step, 1.35 / t.halfW, 0);
      gl.drawArrays(gl.TRIANGLES, 0, 3);

      gl.bindFramebuffer(gl.FRAMEBUFFER, t.blurHalfBFbo);
      bindTexture(0, t.blurHalfA);
      gl.uniform2f(blurLoc.step, 0, 1.35 / t.halfH);
      gl.drawArrays(gl.TRIANGLES, 0, 3);

      gl.viewport(0, 0, t.quarterW, t.quarterH);
      gl.bindFramebuffer(gl.FRAMEBUFFER, t.blurQuarterAFbo);
      bindTexture(0, t.blurHalfB);
      gl.uniform2f(blurLoc.invOutSize, 1 / t.quarterW, 1 / t.quarterH);
      gl.uniform2f(blurLoc.step, 1.55 / t.quarterW, 0);
      gl.drawArrays(gl.TRIANGLES, 0, 3);

      gl.bindFramebuffer(gl.FRAMEBUFFER, t.blurQuarterBFbo);
      bindTexture(0, t.blurQuarterA);
      gl.uniform2f(blurLoc.step, 0, 1.55 / t.quarterH);
      gl.drawArrays(gl.TRIANGLES, 0, 3);

      // Pass 4: Blender-fidelity studio glass resolve to canvas.
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      gl.viewport(0, 0, width, height);
      gl.clearColor(0, 0, 0, 0);
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
      gl.useProgram(glassResolveProgram);
      gl.bindVertexArray(fullscreenVao);
      bindTexture(0, t.glassFrontGeom);
      bindTexture(1, t.glassFrontMeta);
      bindTexture(2, t.glassBackGeom);
      bindTexture(3, t.accumulation);
      bindTexture(4, t.blurHalfB);
      bindTexture(5, t.blurQuarterB);
      gl.uniform1i(glassLoc.frontGeom, 0);
      gl.uniform1i(glassLoc.frontMeta, 1);
      gl.uniform1i(glassLoc.backGeom, 2);
      gl.uniform1i(glassLoc.interiorSharp, 3);
      gl.uniform1i(glassLoc.interiorMed, 4);
      gl.uniform1i(glassLoc.interiorWide, 5);
      gl.uniform2f(glassLoc.resolution, width, height);
      gl.uniformMatrix4fv(glassLoc.viewProj, false, cfg.viewProj);
      gl.uniform3fv(glassLoc.camera, cfg.eye);
      gl.uniform3fv(glassLoc.camRight, cfg.right);
      gl.uniform3fv(glassLoc.camUp, cfg.up);
      gl.uniform3fv(glassLoc.camBack, cfg.back);
      gl.uniform1f(glassLoc.tanHalfFov, cfg.tanHalfFov);
      gl.uniform2f(glassLoc.lensOffset, cfg.projection[8], cfg.projection[9]);
      gl.uniform1f(glassLoc.aspect, width / Math.max(1, height));
      gl.uniform1f(glassLoc.themeDark, cfg.themeDark);
      gl.drawArrays(gl.TRIANGLES, 0, 3);

      for (let i = 0; i < 6; i++) bindTexture(i, null);
      gl.useProgram(surfaceProgram);
      gl.bindVertexArray(vao);
      gl.uniform1i(passLoc, 0);
      gl.enable(gl.DEPTH_TEST);
      gl.depthMask(true);
    }
    return {
      render,
      renderGlass,
      releaseTargets,
      dispose() {
        releaseTargets();
        gl.deleteProgram(copyProgram);
        gl.deleteProgram(resolveProgram);
        gl.deleteProgram(blurProgram);
        gl.deleteProgram(glassResolveProgram);
        gl.deleteVertexArray(fullscreenVao);
      }
    };
  }

  /* Camera-only math: a unit quaternion maps camera-local right/up/back into
   world coordinates. Free dragging composes rotations in this local frame,
   never converts back to Euler angles, and never resets the up vector.
   Reference: Ken Shoemake's quaternion/trackball construction; no dependency. */
  const ScreenTrackball = Object.freeze({
    normalize(q) {
      const n = Math.hypot(q[0], q[1], q[2], q[3]);
      if (!Number.isFinite(n) || n < 1e-15) throw new Error('Invalid camera orientation.');
      return q.map((x) => x / n);
    },
    multiply(a, b) {
      const [x, y, z, w] = a,
        [X, Y, Z, W] = b;
      return [
        w * X + x * W + y * Z - z * Y,
        w * Y - x * Z + y * W + z * X,
        w * Z + x * Y - y * X + z * W,
        w * W - x * X - y * Y - z * Z
      ];
    },
    basis(q) {
      const [x, y, z, w] = q;
      return {
        right: [1 - 2 * (y * y + z * z), 2 * (x * y + w * z), 2 * (x * z - w * y)],
        up: [2 * (x * y - w * z), 1 - 2 * (x * x + z * z), 2 * (y * z + w * x)],
        back: [2 * (x * z + w * y), 2 * (y * z - w * x), 1 - 2 * (x * x + y * y)]
      };
    },
    rotate(q, horizontal, vertical) {
      // Rotate around the camera's own up/right axes, in radians.
      const x = -vertical,
        y = horizontal,
        angle = Math.hypot(x, y);
      if (angle < 1e-15) return q.slice();
      const s = Math.sin(angle / 2) / angle;
      return this.normalize(this.multiply(q, [x * s, y * s, 0, Math.cos(angle / 2)]));
    },
    slerp(a, b, t) {
      // Shortest path only for damping/reset/mode transitions, not drag integration.
      let end = b,
        d = a.reduce((s, x, i) => s + x * b[i], 0);
      if (d < 0) {
        end = b.map((x) => -x);
        d = -d;
      }
      d = Math.max(-1, Math.min(1, d));
      t = Math.max(0, Math.min(1, t));
      if (d > 0.9995) return this.normalize(a.map((x, i) => x + (end[i] - x) * t));
      const angle = Math.acos(d),
        denom = Math.sin(angle);
      const u = Math.sin((1 - t) * angle) / denom,
        v = Math.sin(t * angle) / denom;
      return this.normalize(a.map((x, i) => u * x + v * end[i]));
    },
    pan(center, dx, dy, q, distance, fov, height) {
      // Translation in the view plane: exact pixel tracking for points at the
      // target plane's depth, including when the camera is rolled.
      const { right, up } = this.basis(q),
        s = (2 * distance * Math.tan(fov / 2)) / Math.max(1, height);
      return center.map((c, i) => c - right[i] * dx * s + up[i] * dy * s);
    }
  });

  function mat4Identity() {
    return new Float32Array([1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]);
  }
  function mat4Multiply(a, b) {
    const out = new Float32Array(16);
    for (let c = 0; c < 4; c++) {
      for (let r = 0; r < 4; r++) {
        out[c * 4 + r] =
          a[r] * b[c * 4] +
          a[4 + r] * b[c * 4 + 1] +
          a[8 + r] * b[c * 4 + 2] +
          a[12 + r] * b[c * 4 + 3];
      }
    }
    return out;
  }
  function perspective(fovy, aspect, near, far) {
    const f = 1 / Math.tan(fovy / 2),
      nf = 1 / (near - far);
    return new Float32Array([
      f / aspect,
      0,
      0,
      0,
      0,
      f,
      0,
      0,
      0,
      0,
      (far + near) * nf,
      -1,
      0,
      0,
      2 * far * near * nf,
      0
    ]);
  }
  function lookAt(eye, center, up) {
    let zx = eye[0] - center[0],
      zy = eye[1] - center[1],
      zz = eye[2] - center[2];
    let zn = Math.hypot(zx, zy, zz);
    zx /= zn;
    zy /= zn;
    zz /= zn;
    let xx = up[1] * zz - up[2] * zy,
      xy = up[2] * zx - up[0] * zz,
      xz = up[0] * zy - up[1] * zx;
    let xn = Math.hypot(xx, xy, xz);
    xx /= xn;
    xy /= xn;
    xz /= xn;
    const yx = zy * xz - zz * xy,
      yy = zz * xx - zx * xz,
      yz = zx * xy - zy * xx;
    return new Float32Array([
      xx,
      yx,
      zx,
      0,
      xy,
      yy,
      zy,
      0,
      xz,
      yz,
      zz,
      0,
      -(xx * eye[0] + xy * eye[1] + xz * eye[2]),
      -(yx * eye[0] + yy * eye[1] + yz * eye[2]),
      -(zx * eye[0] + zy * eye[1] + zz * eye[2]),
      1
    ]);
  }

  // The offline camera fitter uses the same projection and camera axes.
  function verticalFov(aspect) {
    const fov = (36.5 * Math.PI) / 180;
    return aspect < 1.22
      ? 2 * Math.atan(Math.tan(fov / 2) * (1.22 / Math.max(0.48, aspect)))
      : fov;
  }

  function cameraBasis(orientation) {
    return ScreenTrackball.basis(ScreenTrackball.normalize(orientation));
  }

  function createCurveGrid(gl, U) {
    const grid = gl.createTexture(), lines = gl.createTexture();
    if (!grid || !lines) throw new Error('Could not allocate curve textures.');
    gl.uniform1i(U.Grid, 6);
    gl.uniform1i(U.Segments, 7);
    function store(slot, texture, format, type, internal, width, height, data) {
      gl.activeTexture(gl.TEXTURE0 + slot);
      gl.bindTexture(gl.TEXTURE_2D, texture);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
      gl.texImage2D(gl.TEXTURE_2D, 0, internal, width, height, 0, format, type, data);
    }

    // Bin each segment into the cells of a 64³ grid within reach of its halo.
    // First count the entries, then fill contiguous runs without per-cell lists.
    function upload(segments) {
      const size = segments.length ? 64 ** 3 : 1;
      const ranges = new Uint32Array(2 * size);
      const cell = (v) => Math.max(0, Math.min(63, Math.floor((v + 1) * 32)));
      function visit(put) {
        for (let i = 0; i < segments.length; i += 7) {
          const lo = (j) => cell(Math.min(segments[i+j], segments[i+j+3]) - 0.020);
          const hi = (j) => cell(Math.max(segments[i+j], segments[i+j+3]) + 0.020);
          const x0 = lo(0), x1 = hi(0), y0 = lo(1), y1 = hi(1), z0 = lo(2), z1 = hi(2);
          for (let z = z0; z <= z1; z++)
            for (let y = y0; y <= y1; y++)
              for (let x = x0; x <= x1; x++) put(2 * (x + 64 * (y + 64 * z)), i);
        }
      }
      visit((cell) => ranges[cell + 1]++);
      let count = 0;
      for (let i = 0; i < ranges.length; i += 2) {
        ranges[i] = 2 * count;
        count += ranges[i + 1];
        ranges[i + 1] = 0;
      }
      const rows = Math.ceil(count / 1024);
      if (rows > gl.getParameter(gl.MAX_TEXTURE_SIZE) || rows > 2048)
        throw new Error('Curve data exceeds the 64 MiB texture budget.');
      const data = new Float32Array(rows ? 8192 * rows : 4);
      visit((cell, i) => {
        const offset = 4 * (ranges[cell] + 2 * ranges[cell + 1]++);
        for (let j = 0; j < 3; j++) {
          data[offset + j] = segments[i + j];
          data[offset + 4 + j] = segments[i + j + 3] - segments[i + j];
        }
        data[offset + 3] = segments[i + 6];
      });
      // Even a shader with the overlay disabled needs complete sampler bindings.
      store(6, grid, gl.RG_INTEGER, gl.UNSIGNED_INT, gl.RG32UI,
            size > 1 ? 1024 : 1, size > 1 ? 256 : 1, ranges);
      store(7, lines, gl.RGBA, gl.FLOAT, gl.RGBA32F, rows ? 2048 : 1, rows || 1, data);
      gl.activeTexture(gl.TEXTURE0);
      if (gl.getError() !== gl.NO_ERROR) throw new Error('Curve texture upload failed.');
    }
    return { upload, dispose() { gl.deleteTexture(grid); gl.deleteTexture(lines); } };
  }

  function create(canvas, options = {}) {
    // In production this core runs only in a dedicated worker, drawing into a
    // worker-owned OffscreenCanvas. The host forwards sizes and input and
    // presents finished frames; no graphics API is called by the page's UI thread.
    const { view: window, page: document, reducedMotion: reduced } = options.host;
    const assetBase = new URL('.', location.href);
    const onStatus = typeof options.onStatus === 'function' ? options.onStatus : () => {};
    const onModeChange =
      typeof options.onModeChange === 'function' ? options.onModeChange : () => {};
    const onControls = typeof options.onControls === 'function' ? options.onControls : () => {};
    // Called after each completed frame, so the host can present it.
    const onFrame = typeof options.onFrame === 'function' ? options.onFrame : () => {};
    const SHADER_MODES = Object.freeze({
      observable: 0,
      copperplate: 1,
      contours: 1,
      ceramic: 2,
      cage: 3,
      wireframe: 3,
      crystal: 4
    });
    const gl = canvas.getContext('webgl2', {
      alpha: true,
      antialias: true,
      premultipliedAlpha: false,
      preserveDrawingBuffer: false,
      powerPreference: 'high-performance',
      failIfMajorPerformanceCaveat: true
    });
    if (!gl) throw new Error('WebGL 2 is required for the mathematical surface.');
    gl.disable(gl.DITHER);
    gl.enable(gl.DEPTH_TEST);
    gl.depthFunc(gl.LEQUAL);
    gl.disable(gl.CULL_FACE);
    gl.clearColor(0, 0, 0, 0);
    const p = program(gl, VS, FS);
    const U = {};
    for (const name of [
      'Model', 'View', 'Projection', 'Camera', 'CamRight', 'CamUp', 'CamBack',
      'OriginalCenter', 'DisplayScale', 'DivisorStrength', 'FocalPixels', 'ThemeDark', 'ProjectionBox',
      'ShaderMode', 'HomeScene', 'RenderPass', 'DepthOnly', 'Grid', 'Segments'
    ]) U[name] = gl.getUniformLocation(p, 'u' + name);
    gl.useProgram(p);
    gl.uniformMatrix4fv(U.Model, false, mat4Identity());
    // Units 0–5 belong to depth peeling and glass.
    const curves = createCurveGrid(gl, U);

    let activeVao = null,
      activeBuffers = [],
      activeCount = 0,
      activeMeta = null;
    let job = 0,
      sceneId = null,
      destroyed = false,
      contextLost = false,
      graphicsFault = false,
      needsDraw = true;
    let depthPeeler = null,
      frameFence = null,
      frameId = 0,
      fenceStarted = 0,
      frameJob = 0,
      awaitingFirstFrame = false,
      resumeTrace = null,
      lastFrameTick = performance.now();
    const listeners = [];
    const minDistance = 0.035,
      maxDistance = 12;
    let baseDistance = 1,
      baseCenter = [0, 0, 0];
    let homeOrientation = [0, 0, 0, 1];
    let cameraMode = 'stage',
      cameraOrientation = homeOrientation.slice(),
      orbitOrientation = homeOrientation.slice();
    let cameraDistance = baseDistance,
      orbitDistance = baseDistance,
      cameraCenter = [0, 0, 0],
      orbitCenter = [0, 0, 0];
    let shaderModeName = 'observable',
      shaderMode = 0,
      divisorEnabled = true,
      themeDark = 0,
      autoRotate = !reduced,
      paused = false;
    let drag = null,
      touchGesture = null,
      last = performance.now(),
      lastDraw = 0;
    const touches = new Map(),
      heldKeys = new Set(),
      clamp = (x, a, b) => Math.max(a, Math.min(b, x)),
      clone3 = (v) => v.slice();
    function emitControls() {
      onControls({ shaderMode: shaderModeName, divisorEnabled, autoRotate });
    }
    function pauseAutoRotate() {
      if (!autoRotate) return;
      autoRotate = false;
      emitControls();
    }
    function listen(target, name, fn, opts) {
      target.addEventListener(name, fn, opts);
      listeners.push(() => target.removeEventListener(name, fn, opts));
    }
    function status(state, message, meta) {
      onStatus({ sceneId, state, message, meta: meta || undefined });
    }
    function cancel() {
      loading?.abort();
      loading = null;
      job++;
      awaitingFirstFrame = false;
      resumeTrace?.();
      resumeTrace = null;
    }
    function stop(message) {
      if (graphicsFault || destroyed) return;
      graphicsFault = true;
      cancel();
      cancelAnimationFrame(frameId);
      // Never delete or reuse handles from a lost/restored context. The owner
      // terminates the worker and discards this canvas. Any background recovery
      // starts a fresh worker and context, with none of these handles.
      activeVao = null;
      activeBuffers = [];
      activeCount = 0;
      frameFence = null;
      depthPeeler = null;
      status('error', message);
      options.onFatal?.(message);
    }
    function usable() {
      if (destroyed || contextLost || graphicsFault) return false;
      if (gl.isContextLost()) {
        contextLost = true;
        stop('The graphics context was lost.');
        return false;
      }
      return true;
    }
    function clearMesh() {
      if (!usable()) return;
      if (activeVao) gl.deleteVertexArray(activeVao);
      for (const b of activeBuffers) gl.deleteBuffer(b);
      activeVao = null;
      activeBuffers = [];
      activeCount = 0;
    }
    /* Align triangle winding to stored smooth normals and populate each vertex's
       intrinsic signed mean curvature H = -½ div_M(N) into the 9th vertex float
       (offset 32) via the exact Divergence-Theorem integral on each triangle.
       Using vertex-interpolated curvature eliminates C⁻¹ per-triangle faceting,
       2×2 quad derivative noise, and quantization blowup near pinches/saddles. */
    function prepareMeshGeometry(V, IX, vertexCount, triangleCount) {
      const accH = new Float64Array(vertexCount);
      const accW = new Float64Array(vertexCount);
      const fbH = new Float64Array(vertexCount);
      const fbW = new Float64Array(vertexCount);
      const H_CAP = 10.0;
      const SQRT3_4 = 4.0 * Math.sqrt(3.0);

      for (let t = 0; t < triangleCount; t++) {
        const o = 3 * t;
        const ia = IX[o],
          ib = IX[o + 1],
          ic = IX[o + 2];
        const a = 9 * ia,
          b = 9 * ib,
          c = 9 * ic;
        const ax = V[a],
          ay = V[a + 1],
          az = V[a + 2];
        const bx = V[b],
          by = V[b + 1],
          bz = V[b + 2];
        const cx = V[c],
          cy = V[c + 1],
          cz = V[c + 2];

        const eabx = bx - ax,
          eaby = by - ay,
          eabz = bz - az;
        const eacx = cx - ax,
          eacy = cy - ay,
          eacz = cz - az;
        const ebcx = cx - bx,
          ebcy = cy - by,
          ebcz = cz - bz;
        const ecax = ax - cx,
          ecay = ay - cy,
          ecaz = az - cz;

        const px = eaby * eacz - eabz * eacy;
        const py = eabz * eacx - eabx * eacz;
        const pz = eabx * eacy - eaby * eacx;
        const area2 = Math.hypot(px, py, pz);
        if (area2 < 1e-14) continue;

        const inv2A = 1.0 / area2;
        const gx = px * inv2A,
          gy = py * inv2A,
          gz = pz * inv2A;
        const nax = V[a + 3],
          nay = V[a + 4],
          naz = V[a + 5];
        const nbx = V[b + 3],
          nby = V[b + 4],
          nbz = V[b + 5];
        const ncx = V[c + 3],
          ncy = V[c + 4],
          ncz = V[c + 5];

        const nsx = nax + nbx + ncx,
          nsy = nay + nby + ncy,
          nsz = naz + nbz + ncz;
        const nDot = gx * nsx + gy * nsy + gz * nsz;
        // Enforce the renderer's two-sided winding invariant (agrees with stored normals).
        if (nDot < 0) {
          IX[o + 1] = ic;
          IX[o + 2] = ib;
        }

        // Exact triangle integral: int_T H dA = -1/4 g . (e_bc x n_a + e_ca x n_b + e_ab x n_c).
        // Winding-invariant because swapping b <-> c negates both g and the cyclic edge-cross sum.
        const sx =
          ebcy * naz - ebcz * nay + (ecay * nbz - ecaz * nby) + (eaby * ncz - eabz * ncy);
        const sy =
          ebcz * nax - ebcx * naz + (ecaz * nbx - ecax * nbz) + (eabz * ncx - eabx * ncz);
        const sz =
          ebcx * nay - ebcy * nax + (ecax * nby - ecay * nbx) + (eabx * ncy - eaby * ncx);
        const A = 0.5 * area2;
        const rawH = (-0.25 * (gx * sx + gy * sy + gz * sz)) / A;
        const r = rawH / H_CAP;
        const boundedH = rawH / Math.sqrt(1.0 + r * r);

        const l2 =
          eabx * eabx +
          eaby * eaby +
          eabz * eabz +
          ebcx * ebcx +
          ebcy * ebcy +
          ebcz * ebcz +
          ecax * ecax +
          ecay * ecay +
          ecaz * ecaz;
        const quality = Math.min(1.0, (SQRT3_4 * A) / Math.max(l2, 1e-20));
        const nsl = Math.hypot(nsx, nsy, nsz);
        const align = Math.abs(nDot) / Math.max(nsl, 1e-12);
        const coherence = Math.min(1.0, nsl / 3.0);
        const w = A * quality * align * align * coherence * coherence;

        const wH = w * boundedH;
        const aH = A * boundedH;
        accH[ia] += wH;
        accW[ia] += w;
        fbH[ia] += aH;
        fbW[ia] += A;
        accH[ib] += wH;
        accW[ib] += w;
        fbH[ib] += aH;
        fbW[ib] += A;
        accH[ic] += wH;
        accW[ic] += w;
        fbH[ic] += aH;
        fbW[ic] += A;
      }

      const curH = new Float64Array(vertexCount);
      for (let i = 0; i < vertexCount; i++) {
        const h =
          accW[i] > 1e-24
            ? accH[i] / accW[i]
            : fbW[i] > 1e-24
              ? fbH[i] / fbW[i]
              : 0.0;
        curH[i] = Number.isFinite(h) ? h : 0.0;
      }

      // Two passes of normal-guided bilateral diffusion across mesh edges suppress single-vertex
      // discretization/quantization spikes while preserving sharp geometric folds and creases.
      const nextH = new Float64Array(vertexCount);
      const nextW = new Float64Array(vertexCount);
      for (let pass = 0; pass < 2; pass++) {
        for (let i = 0; i < vertexCount; i++) {
          const sw = accW[i];
          nextH[i] = sw * curH[i];
          nextW[i] = sw;
        }
        for (let t = 0; t < triangleCount; t++) {
          const o = 3 * t;
          const ia = IX[o],
            ib = IX[o + 1],
            ic = IX[o + 2];
          const a = 9 * ia,
            b = 9 * ib,
            c = 9 * ic;
          const dab = Math.max(0.0, V[a + 3] * V[b + 3] + V[a + 4] * V[b + 4] + V[a + 5] * V[b + 5]);
          const dbc = Math.max(0.0, V[b + 3] * V[c + 3] + V[b + 4] * V[c + 4] + V[b + 5] * V[c + 5]);
          const dca = Math.max(0.0, V[c + 3] * V[a + 3] + V[c + 4] * V[a + 4] + V[c + 5] * V[a + 5]);
          const wab = dab * dab * (dab * dab);
          const wbc = dbc * dbc * (dbc * dbc);
          const wca = dca * dca * (dca * dca);
          const wa = fbW[ia],
            wb = fbW[ib],
            wc = fbW[ic];
          const eab = wab * 0.5 * (wa + wb);
          const ebc = wbc * 0.5 * (wb + wc);
          const eca = wca * 0.5 * (wc + wa);
          nextH[ia] += eab * curH[ib] + eca * curH[ic];
          nextW[ia] += eab + eca;
          nextH[ib] += ebc * curH[ic] + eab * curH[ia];
          nextW[ib] += ebc + eab;
          nextH[ic] += eca * curH[ia] + ebc * curH[ib];
          nextW[ic] += eca + ebc;
        }
        for (let i = 0; i < vertexCount; i++) {
          if (nextW[i] > 1e-24) curH[i] = nextH[i] / nextW[i];
        }
      }

      for (let i = 0; i < vertexCount; i++) {
        V[9 * i + 8] = curH[i];
      }
    }
    function upload(mesh, selected, segments, divisorPending) {
      if (!usable()) return;
      const { meta, buffer, indexBuffer } = mesh;
      const V = new Float32Array(buffer.slice(0));
      const IX = new Uint32Array(indexBuffer.slice(0));
      prepareMeshGeometry(V, IX, meta.vertexCount, meta.triangleCount);
      const vao = gl.createVertexArray(),
        vbo = gl.createBuffer(),
        ebo = gl.createBuffer();
      if (!vao || !vbo || !ebo) throw new Error('The graphics device could not allocate a mesh.');
      gl.bindVertexArray(vao);
      gl.bindBuffer(gl.ARRAY_BUFFER, vbo);
      gl.bufferData(gl.ARRAY_BUFFER, V, gl.STATIC_DRAW);
      for (const [location, size, offset] of [
        [0, 3, 0],
        [1, 3, 12],
        [2, 2, 24],
        [3, 1, 32]
      ]) {
        gl.enableVertexAttribArray(location);
        gl.vertexAttribPointer(location, size, gl.FLOAT, false, 36, offset);
      }
      gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, ebo);
      gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, IX, gl.STATIC_DRAW);
      if (!usable()) return;
      if (gl.getError() !== gl.NO_ERROR) {
        gl.deleteVertexArray(vao);
        gl.deleteBuffer(vbo);
        gl.deleteBuffer(ebo);
        throw new Error('Surface upload failed.');
      }
      clearMesh();
      activeVao = vao;
      activeBuffers = [vbo, ebo];
      activeCount = meta.triangleCount * 3;
      const hasD = segments.length > 0;
      gl.useProgram(p);
      curves.upload(segments);
      activeMeta = {
        ...meta,
        sceneId,
        divisorPending,
        divisorVisible: hasD,
        divisorSegments: segments.length / 7,
        xray: { enabled: true, reach: 2.0, layers: 6 },
        cameraDefault: {
          orientation: homeOrientation.slice(),
          distance: baseDistance,
          center: baseCenter.slice()
        },
        sliceDescription: 'A real two-dimensional section of X, on a fixed phase-rotated real four-plane; stereographic projection in [−10, 10]³.'
      };
      gl.uniform3fv(U.OriginalCenter, new Float32Array(meta.centerOriginal));
      gl.uniform1f(U.DisplayScale, meta.displayScale);
      gl.uniform1f(U.ProjectionBox, meta.projectionBox);
      gl.uniform1f(U.DivisorStrength, hasD && divisorEnabled ? 1 : 0);
      gl.uniform1i(U.ShaderMode, shaderMode);
      gl.uniform1i(U.HomeScene, selected.id === 'home' ? 1 : 0);
      label(selected);
      needsDraw = true;
      awaitingFirstFrame = true;
    }
    function label(selected) {
      options.onLabel?.(
        selected.title +
          ' — real slice of F = 0' +
          (activeMeta.divisorVisible ? ', with curves highlighted' : '')
      );
    }
    let generated = null, loading = null;
    async function generate(selected, id) {
      const r = selected.render;
      const home = selected.id === 'home';
      const controller = loading = new AbortController();
      let deadline = performance.now() + 16;
      async function checkpoint() {
        if (id !== job) throw new Error('Cancelled');
        if (performance.now() < deadline) return;
        await new Promise((resolve) => setTimeout(resolve, 0));
        if (id !== job || !usable()) throw new Error('Cancelled');
        deadline = performance.now() + 16;
      }
      // Adjacent targets can share the entire surface. Always trace their own divisors.
      const key = JSON.stringify([selected.F, r.planeMatrix, r.phaseSigns, r.centerOriginal,
                                  r.displayScale, r.complexScale]);
      const [mesh, packed] = await Promise.all([
        generated?.key === key ? generated.mesh : HodgeSliceMesh.build({
          terms: selected.F,
          planeMatrix: r.planeMatrix,
          phaseSigns: r.phaseSigns,
          centerOriginal: r.centerOriginal,
          displayScale: r.displayScale,
          complexScale: r.complexScale
        }, checkpoint),
        home ? HodgePackedCurves.load(new URL(r.curves, assetBase), controller.signal) : null
      ]);
      await checkpoint();
      if (id !== job || !usable()) return;
      generated = { key, mesh };
      const trace = !home && selected.formalStatus === 'proved' &&
        !!(r.divisorProgram || r.divisorTerms?.length);
      upload(mesh, selected, packed || new Float32Array(), trace);
      if (!trace || id !== job || !usable()) return;

      // Let the first surface frame reach the page before any tracing. A scene
      // switch also releases this wait, even when animation is paused.
      await new Promise((resolve) => { resumeTrace = resolve; });
      if (id !== job || !usable()) return;
      let divisorSegments = 0;
      try {
        const segments = r.divisorProgram?.curves
          ? await HodgePackedCurves.load(new URL(r.divisorProgram.curves, assetBase), controller.signal)
          : await options.traceDivisor(selected, mesh, controller.signal);
        if (id !== job || !usable()) return;
        // Only the textures change. Keep the user's live camera and controls.
        curves.upload(segments);
        divisorSegments = segments.length / 7;
        needsDraw = true;
      } catch (error) {
        if (id !== job || !usable()) return;
        // A failed optional overlay must not take the surface down with it.
        console.warn('Divisor unavailable:', error);
        curves.upload(new Float32Array());
      }
      activeMeta = { ...activeMeta, divisorPending: false, divisorVisible: divisorSegments > 0, divisorSegments };
      label(selected);
      status('ready', 'Surface ready', activeMeta);
    }
    async function setCase(selected) {
      if (!usable()) return;
      cancel();
      const id = job;
      sceneId = selected.id;
      activeCount = 0;
      needsDraw = true;
      status('loading', 'Preparing the saved slice…');
      try {
        const r = selected.render;
        const saved = r.camera;
        if (
          !Number.isFinite(saved.distance) ||
          saved.distance < minDistance ||
          saved.distance > maxDistance ||
          !Array.isArray(saved.center) ||
          saved.center.length !== 3 ||
          !saved.center.every(Number.isFinite)
        )
          throw new Error('Invalid saved camera.');
        baseDistance = saved.distance;
        baseCenter = saved.center.slice();
        if (
          !Array.isArray(saved.orientation) ||
          saved.orientation.length !== 4 ||
          !saved.orientation.every(Number.isFinite)
        )
          throw new Error('Invalid saved camera orientation.');
        homeOrientation = ScreenTrackball.normalize(saved.orientation);
        resetCamera(false);
        await generate(selected, id);
      } catch (error) {
        if (id !== job || !usable()) return;
        status('error', error.message || String(error));
        throw error;
      }
    }
    function freezeVisibleCamera() {
      orbitOrientation = cameraOrientation.slice();
      orbitDistance = cameraDistance;
      orbitCenter = clone3(cameraCenter);
    }
    function resetCamera(animate = true) {
      heldKeys.clear();
      orbitOrientation = homeOrientation.slice();
      orbitDistance = baseDistance;
      orbitCenter = baseCenter.slice();
      if (!animate) {
        cameraOrientation = homeOrientation.slice();
        cameraDistance = baseDistance;
        cameraCenter = baseCenter.slice();
      }
      drag = null;
      touches.clear();
      touchGesture = null;
      needsDraw = true;
    }
    function setMode(mode) {
      heldKeys.clear();
      cameraMode = mode === 'free' ? 'free' : 'stage';
      drag = null;
      touches.clear();
      touchGesture = null;
      freezeVisibleCamera();
      needsDraw = true;
      onModeChange(cameraMode);
    }
    function setShaderMode(mode) {
      if (!Object.prototype.hasOwnProperty.call(SHADER_MODES, mode)) return;
      shaderModeName = mode;
      shaderMode = SHADER_MODES[mode];
      needsDraw = true;
      emitControls();
    }
    function setDivisorVisible(visible) {
      divisorEnabled = !!visible;
      needsDraw = true;
      emitControls();
    }
    function setAutoRotate(enabled) {
      autoRotate = !!enabled;
      needsDraw = true;
      emitControls();
    }
    function setTheme(theme) {
      const next = theme === 'dark' ? 1 : 0;
      if (themeDark === next) return;
      themeDark = next;
      needsDraw = true;
    }
    function setPaused(value) {
      const next = !!value;
      if (paused === next) return;
      paused = next;
      heldKeys.clear();
      drag = null;
      touches.clear();
      touchGesture = null;
      if (!paused) {
        last = lastFrameTick = fenceStarted = performance.now();
        needsDraw = true;
      }
    }
    function beginDrag(pointerId, action, x, y) {
      pauseAutoRotate();
      freezeVisibleCamera();
      return {
        pointerId,
        action,
        x,
        y,
        orientation: orbitOrientation.slice(),
        center: clone3(orbitCenter),
        distance: orbitDistance
      };
    }
    // Hold still to inspect a detail without moving the eye through a sheet.
    // The lens lives only for this press. A normal drag cancels it.
    const magnification = 12;
    function beginOrbit(e) {
      const gesture = beginDrag(e.pointerId, 'orbit', e.clientX, e.clientY);
      gesture.inspectAt = performance.now() + 500;
      gesture.focusX = 2 * e.offsetX / canvas.clientWidth - 1;
      gesture.focusY = 1 - 2 * e.offsetY / canvas.clientHeight;
      return gesture;
    }
    function effectiveFov() {
      return verticalFov(canvas.width / Math.max(1, canvas.height));
    }
    function pannedCenter(center, dx, dy, orientation, distance) {
      return ScreenTrackball.pan(
        center,
        dx,
        dy,
        orientation,
        distance,
        effectiveFov(),
        canvas.clientHeight
      );
    }
    function rotateCamera(dx, dy) {
      // Move the visible surface in screen directions, even when rolled.
      orbitOrientation = ScreenTrackball.rotate(orbitOrientation, -dx * 0.0047, dy * 0.0042);
      needsDraw = true;
    }
    function zoomCamera(amount) {
      orbitDistance = clamp(orbitDistance * Math.exp(amount), minDistance, maxDistance);
      needsDraw = true;
    }
    listen(
      window,
      'blur',
      () => {
        if (drag?.action === 'inspect') needsDraw = true;
        heldKeys.clear();
        drag = null;
        touches.clear();
        touchGesture = null;
      },
      { passive: true }
    );
    listen(canvas, 'contextmenu', (e) => {
      e.preventDefault();
    });
    listen(
      canvas,
      'dblclick',
      (e) => {
        e.preventDefault();
        resetCamera(true);
      },
      { passive: false }
    );
    listen(
      canvas,
      'wheel',
      (e) => {
        e.preventDefault();
        pauseAutoRotate();
        if (drag?.action !== 'inspect') zoomCamera(e.deltaY * 0.00135);
      },
      { passive: false }
    );
    listen(
      canvas,
      'pointerdown',
      (e) => {
        e.preventDefault();
        if (drag?.action === 'inspect') needsDraw = true;
        canvas.setPointerCapture?.(e.pointerId);
        if (e.pointerType === 'touch') {
          touches.set(e.pointerId, { x: e.clientX, y: e.clientY });
          if (touches.size === 1) {
            drag = beginOrbit(e);
            touchGesture = null;
          } else if (touches.size === 2) {
            pauseAutoRotate();
            freezeVisibleCamera();
            const pts = [...touches.values()];
            touchGesture = {
              mx: (pts[0].x + pts[1].x) / 2,
              my: (pts[0].y + pts[1].y) / 2,
              separation: Math.max(8, Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y)),
              distance: orbitDistance,
              center: clone3(orbitCenter),
              orientation: orbitOrientation.slice()
            };
            drag = null;
          }
          return;
        }
        drag = e.button === 0 && !e.shiftKey && !e.altKey && !e.ctrlKey && !e.metaKey
          ? beginOrbit(e)
          : beginDrag(e.pointerId, 'pan', e.clientX, e.clientY);
      },
      { passive: false }
    );
    listen(
      canvas,
      'pointermove',
      (e) => {
        if (e.pointerType === 'touch' && touches.has(e.pointerId)) {
          touches.set(e.pointerId, { x: e.clientX, y: e.clientY });
          if (touches.size >= 2 && touchGesture) {
            e.preventDefault();
            const pts = [...touches.values()].slice(0, 2),
              mx = (pts[0].x + pts[1].x) / 2,
              my = (pts[0].y + pts[1].y) / 2,
              separation = Math.max(8, Math.hypot(pts[1].x - pts[0].x, pts[1].y - pts[0].y));
            orbitDistance = clamp(
              (touchGesture.distance * touchGesture.separation) / separation,
              minDistance,
              maxDistance
            );
            orbitCenter = pannedCenter(
              touchGesture.center,
              mx - touchGesture.mx,
              my - touchGesture.my,
              touchGesture.orientation,
              touchGesture.distance
            );
            needsDraw = true;
            return;
          }
        }
        if (!drag || drag.pointerId !== e.pointerId) return;
        e.preventDefault();
        const dx = e.clientX - drag.x,
          dy = e.clientY - drag.y;
        if (drag.action === 'orbit') {
          if (drag.inspectAt && Math.hypot(dx, dy) < 4) return;
          drag.inspectAt = 0;
          rotateCamera(dx, dy);
          drag.x = e.clientX;
          drag.y = e.clientY;
        } else if (drag.action === 'inspect') {
          drag.focusX -= 2 * dx / (canvas.clientWidth * magnification);
          drag.focusY += 2 * dy / (canvas.clientHeight * magnification);
          drag.x = e.clientX;
          drag.y = e.clientY;
          needsDraw = true;
        } else {
          orbitCenter = pannedCenter(drag.center, dx, dy, drag.orientation, drag.distance);
          needsDraw = true;
        }
      },
      { passive: false }
    );
    function endPointer(e) {
      if (drag?.action === 'inspect') needsDraw = true;
      if (e.pointerType === 'touch') {
        touches.delete(e.pointerId);
        if (touches.size === 1) {
          const [id, pt] = touches.entries().next().value;
          drag = beginDrag(id, 'orbit', pt.x, pt.y);
          touchGesture = null;
        } else if (!touches.size) {
          drag = null;
          touchGesture = null;
        }
      } else if (drag?.pointerId === e.pointerId) drag = null;
      try {
        canvas.releasePointerCapture?.(e.pointerId);
      } catch (_) {}
    }
    listen(canvas, 'pointerup', endPointer, { passive: true });
    listen(canvas, 'pointercancel', endPointer, { passive: true });
    listen(canvas, 'lostpointercapture', endPointer, { passive: true });
    listen(window, 'keydown', (e) => {
      if (cameraMode !== 'free' && !e.canvasFocused) return;
      const key = e.key.toLowerCase();
      if (/^(arrow(up|down|left|right)|[wasdzx])$/.test(key)) {
        pauseAutoRotate();
        heldKeys.add(key);
      } else if (e.key === 'Escape' && cameraMode === 'free') setMode('stage');
      else if (key === 'r') resetCamera(true);
    });
    listen(window, 'keyup', (e) => heldKeys.delete(e.key.toLowerCase()));
    listen(canvas, 'webglcontextlost', () => {
      contextLost = true;
      stop('The graphics context was lost.');
    });
    function resize() {
      if (!usable()) return;
      const w = window.pixelWidth,
        h = window.pixelHeight;
      if (canvas.width !== w || canvas.height !== h) {
        canvas.width = w;
        canvas.height = h;
        gl.viewport(0, 0, w, h);
        needsDraw = true;
      }
    }
    listen(window, 'resize', resize, { passive: true });
    listen(document, 'visibilitychange', () => {
      heldKeys.clear();
      needsDraw = true;
      lastFrameTick = fenceStarted = performance.now();
    });
    resize();
    function stepDraw(now, force = false) {
      if (document.hidden || paused) return;
      if (frameFence) {
        const state = gl.clientWaitSync(frameFence, 0, 0);
        if (!usable()) return;
        if (state === gl.TIMEOUT_EXPIRED) {
          if (now - fenceStarted > 5000) stop('The graphics device stopped responding.');
          return;
        }
        gl.deleteSync(frameFence);
        frameFence = null;
        if (state === gl.WAIT_FAILED) {
          stop('Graphics synchronization failed.');
          return;
        }
        if (awaitingFirstFrame && frameJob === job) {
          awaitingFirstFrame = false;
          status('ready', 'Surface ready', activeMeta);
          resumeTrace?.();
          resumeTrace = null;
        }
      }
      if (!force && now - lastDraw < 15 && !needsDraw) return;
      // Follow elapsed time during slow frames; cap only long suspension gaps.
      const dt = Math.min(0.25, Math.max(0, (now - last) / 1000));
      last = now;
      resize();
      if (!activeCount || !activeVao) {
        if (needsDraw || force) {
          gl.bindFramebuffer(gl.FRAMEBUFFER, null);
          gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
          needsDraw = false;
          onFrame();
        }
        return;
      }
      if (drag?.inspectAt && now >= drag.inspectAt) {
        drag.action = 'inspect';
        drag.inspectAt = 0;
        needsDraw = true;
      }
      if (heldKeys.size && drag?.action !== 'inspect') {
        const has = (key, alias) => heldKeys.has(key) || heldKeys.has(alias);
        const dx = has('arrowright', 'd') - has('arrowleft', 'a'),
          dy = has('arrowdown', 's') - has('arrowup', 'w'),
          dz = heldKeys.has('x') - heldKeys.has('z');
        if (dx || dy) rotateCamera(dx * 200 * dt, dy * 200 * dt);
        if (dz) zoomCamera(dz * 1.2 * dt);
      }
      const rotating = autoRotate && !drag && !touchGesture && !heldKeys.size;
      if (rotating && dt > 0) {
        orbitOrientation = ScreenTrackball.rotate(orbitOrientation, 0.135 * dt, 0);
      }
      const desiredOrientation = orbitOrientation,
        desiredDistance = orbitDistance,
        desiredCenter = orbitCenter,
        cameraEase = 1 - Math.exp(-dt * (drag || touchGesture ? 22 : 12));
      const turning =
        1 -
          Math.abs(
            cameraOrientation.reduce((sum, value, i) => sum + value * desiredOrientation[i], 0)
          ) >
        1e-11;
      const moving =
        turning ||
        Math.abs(desiredDistance - cameraDistance) > 1e-6 ||
        desiredCenter.some((value, i) => Math.abs(value - cameraCenter[i]) > 1e-6);
      if (!force && !needsDraw && !moving && !rotating) return;
      lastDraw = now;
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
      cameraOrientation = ScreenTrackball.slerp(cameraOrientation, desiredOrientation, cameraEase);
      cameraDistance += (desiredDistance - cameraDistance) * cameraEase;
      for (let i = 0; i < 3; i++)
        cameraCenter[i] += (desiredCenter[i] - cameraCenter[i]) * cameraEase;
      const basis = ScreenTrackball.basis(cameraOrientation),
        eye = cameraCenter.map((c, i) => c + cameraDistance * basis.back[i]);
      const showDivisor = !!(activeMeta.divisorVisible && divisorEnabled);
      gl.useProgram(p);
      gl.bindVertexArray(activeVao);
      const viewMat = lookAt(eye, cameraCenter, basis.up);
      const projMat = perspective(
        effectiveFov(),
        canvas.width / Math.max(1, canvas.height),
        Math.max(0.0005, Math.min(0.035, cameraDistance * 0.025)),
        40
      );
      if (drag?.action === 'inspect') {
        // Shift the projection so the held detail is at the center of the canvas.
        projMat[0] *= magnification;
        projMat[5] *= magnification;
        projMat[8] = magnification * drag.focusX;
        projMat[9] = magnification * drag.focusY;
      }
      gl.uniformMatrix4fv(U.View, false, viewMat);
      gl.uniformMatrix4fv(U.Projection, false, projMat);
      gl.uniform1f(U.FocalPixels, 0.5 * canvas.height * projMat[5]);
      gl.uniform3fv(U.Camera, new Float32Array(eye));
      gl.uniform3fv(U.CamRight, new Float32Array(basis.right));
      gl.uniform3fv(U.CamUp, new Float32Array(basis.up));
      gl.uniform3fv(U.CamBack, new Float32Array(basis.back));
      gl.uniform1i(U.ShaderMode, shaderMode);
      gl.uniform1f(U.DivisorStrength, showDivisor ? 1 : 0);
      gl.uniform1f(U.ThemeDark, themeDark);
      // Where a divisor is evaluated, lay down depth with the cheap fragment tests alone and
      // then shade only where the depth matches: hidden fragments, and those a pass drops,
      // never reach the divisor. Other scenes shade cheaply and are drawn once.
      const triangles = () => gl.drawElements(gl.TRIANGLES, activeCount, gl.UNSIGNED_INT, 0),
        draw = !showDivisor
          ? triangles
          : () => {
              gl.uniform1i(U.DepthOnly, 1);
              gl.colorMask(false, false, false, false);
              gl.depthFunc(gl.LEQUAL);
              gl.depthMask(true);
              triangles();
              gl.uniform1i(U.DepthOnly, 0);
              gl.colorMask(true, true, true, true);
              gl.depthFunc(gl.EQUAL);
              gl.depthMask(false);
              triangles();
              gl.depthFunc(gl.LEQUAL);
              gl.depthMask(true);
            };
      // Transparency is a property of the material alone (Observable, Cage, Crystal),
      // independent of camera distance. Copperplate and Ceramic render in a single opaque pass.
      if (shaderMode === 0 || shaderMode === 3 || shaderMode === 4) {
        try {
          if (!depthPeeler) depthPeeler = createDepthPeeler(gl, p);
          if (shaderMode === 4) {
            depthPeeler.renderGlass(canvas.width, canvas.height, activeVao, draw, {
              viewProj: mat4Multiply(projMat, viewMat),
              eye: new Float32Array(eye),
              right: new Float32Array(basis.right),
              up: new Float32Array(basis.up),
              back: new Float32Array(basis.back),
              projection: projMat,
              tanHalfFov: 1 / projMat[5],
              themeDark
            });
          } else {
            depthPeeler.render(canvas.width, canvas.height, activeVao, draw, 6);
          }
        } catch (error) {
          if (!usable()) return;
          if (depthPeeler) depthPeeler.dispose();
          stop(error.message);
          return;
        }
      } else {
        gl.bindFramebuffer(gl.FRAMEBUFFER, null);
        gl.viewport(0, 0, canvas.width, canvas.height);
        gl.useProgram(p);
        gl.bindVertexArray(activeVao);
        gl.uniform1i(U.RenderPass, 0);
        gl.depthMask(true);
        gl.enable(gl.DEPTH_TEST);
        gl.disable(gl.BLEND);
        gl.disable(gl.CULL_FACE);
        draw();
      }
      if (!usable()) return;
      frameJob = job;
      fenceStarted = performance.now();
      frameFence = gl.fenceSync(gl.SYNC_GPU_COMMANDS_COMPLETE, 0);
      if (!frameFence) {
        stop('Graphics synchronization is unavailable.');
        return;
      }
      gl.flush();
      needsDraw = false;
      onFrame();
    }
    function renderNow() {
      if (!usable()) return;
      needsDraw = true;
      stepDraw(performance.now(), true);
    }
    function frame(now) {
      const delayed = now - lastFrameTick > 5000;
      lastFrameTick = now;
      if (!usable()) return;
      frameId = requestAnimationFrame(frame);
      if (document.hidden || paused) return;
      // Animation callbacks can resume before the forwarded visibility event.
      // Sleep/background time must not consume the GPU's response deadline.
      if (delayed) fenceStarted = now;
      stepDraw(now, false);
    }
    frameId = requestAnimationFrame(frame);
    return {
      setCase,
      setMode,
      setShaderMode,
      setDivisorVisible,
      setAutoRotate,
      setTheme,
      setPaused,
      resetCamera,
      renderNow,
      getMeta: () => activeMeta,
      getMode: () => cameraMode,
      getControls: () => ({ shaderMode: shaderModeName, divisorEnabled, autoRotate }),
      getCamera: () => ({
        orientation: cameraOrientation.slice(),
        distance: cameraDistance,
        center: cameraCenter.slice(),
        mode: cameraMode
      }),
      destroy() {
        const valid = usable();
        cancel();
        cancelAnimationFrame(frameId);
        listeners.forEach((f) => f());
        if (valid) {
          if (frameFence) gl.deleteSync(frameFence);
          if (depthPeeler) depthPeeler.dispose();
          clearMesh();
          curves.dispose();
          gl.deleteProgram(p);
        }
        destroyed = true;
      }
    };
  }
  globalThis.HodgeSurfaceCore = Object.freeze({ create, verticalFov, cameraBasis });
})();
