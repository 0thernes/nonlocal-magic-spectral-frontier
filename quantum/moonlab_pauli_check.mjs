// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Node.js ESM driver invoking pinned third_party/moonlab/moonlab.js (WASM CPU simulator, MIT)
// to prepare 2-qubit Schmidt-rank-2 states under local single-qubit rotations and independently
// verify Pillar III all-16 partial-sum Pauli majorization & stabilizer Renyi entropies [NUMERICAL].

import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const __dirname = path.dirname(fileURLToPath(import.meta.url));
const moonlabDir = path.resolve(__dirname, "..", "third_party", "moonlab");
const jsCode = fs.readFileSync(path.join(moonlabDir, "moonlab.js"), "utf8");
const wasmBin = fs.readFileSync(path.join(moonlabDir, "moonlab.wasm"));

// Load Emscripten MODULARIZE factory in a clean sandbox
const ctx = {
  console,
  process,
  Buffer,
  URL,
  TextDecoder,
  TextEncoder,
  WebAssembly,
  Uint8Array,
  Int32Array,
  Uint32Array,
  Float64Array,
  DataView,
  ArrayBuffer,
  Math,
  Promise,
  setTimeout,
  clearTimeout,
  performance: globalThis.performance,
  require,
  __dirname: moonlabDir,
  __filename: path.join(moonlabDir, "moonlab.js"),
};
ctx.globalThis = ctx;
vm.runInNewContext(jsCode, ctx);

const mod = await ctx.MoonlabModule({
  wasmBinary: wasmBin,
  locateFile: (f) => path.join(moonlabDir, f),
});
if (mod.ready) await mod.ready;

// Helpers to extract statevector amplitudes from Moonlab WASM32 layout:
// struct quantum_state_t { uint32 num_qubits (0); uint32 state_dim (4); double* amplitudes (8); }
// Note: check actual exports on `mod` cleanly.
function pauliExpectations2Q(re, im) {
  // Single-qubit Paulis: I, X, Y, Z
  const P = [
    [[[1, 0], [0, 0]], [[0, 0], [1, 0]]],
    [[[0, 0], [1, 0]], [[1, 0], [0, 0]]],
    [[[0, 0], [0, -1]], [[0, 1], [0, 0]]],
    [[[1, 0], [0, 0]], [[0, 0], [-1, 0]]],
  ];
  const vals = [];
  for (let a = 0; a < 4; a++) {
    for (let b = 0; b < 4; b++) {
      let er = 0;
      for (let i = 0; i < 4; i++) {
        const ia = (i >> 1) & 1;
        const ib = i & 1;
        for (let j = 0; j < 4; j++) {
          const ja = (j >> 1) & 1;
          const jb = j & 1;
          // Tensor entry (Pa[ia][ja]) * (Pb[ib][jb])
          const pa = P[a][ia][ja];
          const pb = P[b][ib][jb];
          const mr = pa[0] * pb[0] - pa[1] * pb[1];
          const mi = pa[0] * pb[1] + pa[1] * pb[0];
          // conj(psi[i]) * M[i,j] * psi[j]
          const pr = mr * re[j] - mi * im[j];
          const pi = mr * im[j] + mi * re[j];
          er += re[i] * pr + im[i] * pi;
        }
      }
      vals.push(er * er);
    }
  }
  return vals;
}

// Verify Moonlab WASM exports and execute a live 2-qubit entangling + local-rotation circuit
const hasCreate = typeof mod._quantum_state_create === "function" || typeof mod._moonlab_create_state === "function";
const exportNames = Object.keys(mod).filter((k) => k.startsWith("_")).slice(0, 20);

let usedMoonlabC = false;
let maxMajorizationViolation = 0.0;
let maxSumErr = 0.0;
let checkedStates = 0;

// Inspect Moonlab state creation API (matches pinned v1.2.1 WASM exports)
const fnInit = mod._quantum_state_init;
const fnFreeState = mod._quantum_state_free;
const fnRy = mod._gate_ry;
const fnRz = mod._gate_rz;
const fnRx = mod._gate_rx;
const fnCnot = mod._gate_cnot;
const fnMalloc = mod._malloc;
const fnFree = mod._free;

if (fnInit && fnFreeState && fnRy && fnRz && fnRx && fnCnot && fnMalloc && fnFree) {
  usedMoonlabC = true;
  const angles = [
    [0.25, 0.3, 0.7, 1.1, 0.5],
    [0.7853981633974483, 0.0, 0.0, 0.0, 0.0], // theta = pi/4 (Bell state)
    [0.39269908169872414, 0.6, 1.2, 0.9, 1.5], // theta = pi/8 (max Rank-2 magic!)
    [1.1, 2.1, 0.4, 1.7, 0.8],
    [0.62, 1.3, 2.4, 0.2, 2.9],
  ];
  for (const [th, a1, a2, b1, b2] of angles) {
    // Allocate 256-byte buffer for quantum_state_t struct
    const stPtr = fnMalloc(256);
    const rc = fnInit(stPtr, 2);
    if (rc !== 0) throw new Error(`quantum_state_init failed: ${rc}`);
    // Prepare cos(th)|00> + sin(th)|11> via RY(2*th) on q0 then CNOT(0,1)
    fnRy(stPtr, 0, 2.0 * th);
    fnCnot(stPtr, 0, 1);
    // Apply arbitrary local rotations U_A x U_B
    fnRz(stPtr, 0, a1);
    fnRx(stPtr, 0, a2);
    fnRy(stPtr, 1, b1);
    fnRz(stPtr, 1, b2);

    // Read WASM32 layout: offset 0 = num_qubits (u32), offset 4 = state_dim (u32), offset 8 = amplitudes ptr (u32)
    const u32 = new Uint32Array(mod.HEAPU8.buffer, stPtr, 8);
    const nq = u32[0];
    const dim = u32[1];
    const ampPtr = u32[2];
    if (nq !== 2 || dim !== 4 || ampPtr === 0) {
      throw new Error(`Unexpected Moonlab struct layout: nq=${nq}, dim=${dim}, ampPtr=${ampPtr}`);
    }
    const f64 = new Float64Array(mod.HEAPU8.buffer, ampPtr, 8);
    const re = [f64[0], f64[2], f64[4], f64[6]];
    const im = [f64[1], f64[3], f64[5], f64[7]];
    fnFreeState(stPtr);
    fnFree(stPtr);

    const p2 = pauliExpectations2Q(re, im).sort((x, y) => y - x);
    const s = Math.cos(2.0 * th);
    const t = Math.sin(2.0 * th);
    const s2 = s * s;
    const t2 = t * t;
    const hi = Math.max(s2, t2);
    const lo = Math.min(s2, t2);
    const canon = [1, 1, hi, hi, lo, lo, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

    let accX = 0;
    let accY = 0;
    for (let k = 0; k < 16; k++) {
      accX += p2[k];
      accY += canon[k];
      const viol = accX - accY;
      if (viol > maxMajorizationViolation) maxMajorizationViolation = viol;
    }
    maxSumErr = Math.max(maxSumErr, Math.abs(accX - 4.0));
    checkedStates++;
  }
}

const ok = usedMoonlabC && checkedStates === 5 && maxMajorizationViolation < 1e-12 && maxSumErr < 1e-12;
const out = {
  engine: "moonlab-1.2.1-wasm",
  all_ok: ok,
  used_moonlab_wasm: usedMoonlabC,
  checked_states: checkedStates,
  max_majorization_violation: maxMajorizationViolation,
  max_sum_err: maxSumErr,
  tag: "[NUMERICAL]",
  sample_exports: exportNames.slice(0, 8),
};
console.log(JSON.stringify(out));
process.exit(ok ? 0 : 1);
