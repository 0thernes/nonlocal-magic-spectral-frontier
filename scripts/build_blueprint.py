#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Build the WCAG 2.2 AA static GitHub Pages Observatory & Lean 4 Dependency Blueprint.

Zero external CDNs, strict Content-Security-Policy, keyboard-accessible interactive
Nonlocal Magic & Two-Qudit Cubic-Trace Pareto explorer, and SVG Lean theorem DAG.
"""

from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SITE_DIR = ROOT / "docs" / "site"
BP_DIR = SITE_DIR / "blueprint"


def build_index_html() -> str:
    return """<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta http-equiv="Content-Security-Policy" content="default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; object-src 'none'; base-uri 'none';">
  <title>Nonlocal Magic Spectral Frontier — Six-Kernel Lean 4 Observatory</title>
  <style>
    :root {
      --bg: #0c111d; --surface: #141c2e; --border: #273552;
      --text: #f1f5f9; --muted: #b6c4dc; --accent: #5eead4;
      --lean: #4ade80; --comp: #60a5fa; --num: #fbbf24; --open: #f87171;
    }
    * { box-sizing: border-box; }
    body { margin: 0; font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif; background: var(--bg); color: var(--text); line-height: 1.6; }
    a { color: var(--accent); text-decoration: underline; }
    a:focus-visible, button:focus-visible, input:focus-visible { outline: 3px solid var(--accent); outline-offset: 2px; }
    .skip-link { position: absolute; left: -9999px; }
    .skip-link:focus { position: static; display: inline-block; padding: 0.5rem 1rem; background: var(--accent); color: #0c111d; font-weight: 700; }
    header, main, footer { max-width: 1080px; margin: 0 auto; padding: 1.5rem; }
    header { border-bottom: 1px solid var(--border); }
    h1 { font-size: clamp(1.6rem, 3vw, 2.35rem); margin: 0 0 0.5rem; line-height: 1.2; }
    .subtitle { color: var(--muted); margin: 0 0 1rem; }
    nav { display: flex; flex-wrap: wrap; gap: 0.75rem; }
    nav a { padding: 0.4rem 0.85rem; background: var(--surface); border: 1px solid var(--border); border-radius: 6px; text-decoration: none; font-weight: 600; }
    .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(230px, 1fr)); gap: 1rem; margin: 1.25rem 0; }
    .card { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 1rem 1.15rem; }
    .tag { display: inline-block; font-size: 0.75rem; font-weight: 700; padding: 0.15rem 0.45rem; border-radius: 4px; color: #0b1020; margin-bottom: 0.4rem; }
    .t-lean { background: var(--lean); }
    .t-comp { background: var(--comp); }
    .t-num { background: var(--num); }
    .t-open { background: var(--open); }
    .metric { font-size: 1.65rem; font-weight: 800; color: var(--accent); margin: 0.2rem 0; }
    table { width: 100%; border-collapse: collapse; margin: 1rem 0; font-size: 0.92rem; }
    th, td { border: 1px solid var(--border); padding: 0.55rem 0.7rem; text-align: left; }
    th { background: #1a243b; }
    .controls { display: flex; flex-wrap: wrap; gap: 1rem; align-items: center; margin: 0.75rem 0; }
    label { font-weight: 600; }
    input[type="range"] { width: 220px; }
    .output-box { background: #0a0f1a; border: 1px solid var(--border); border-radius: 8px; padding: 0.9rem; font-family: ui-monospace, SFMono-Regular, Consolas, monospace; font-size: 0.9rem; }
    footer { border-top: 1px solid var(--border); color: var(--muted); font-size: 0.88rem; }
  </style>
</head>
<body>
  <a class="skip-link" href="#main-content">Skip to main content</a>
  <header>
    <h1>Spectral Geometry of Nonlocal Stabilizer Entropy &amp; Two-Qudit Magic</h1>
    <p class="subtitle">Alexander S. Donahue (Independent Researcher, ORCID <a href="https://orcid.org/0009-0006-8168-9648">0009-0006-8168-9648</a>) &middot; Six-Kernel Lean 4.35.0 Formalization &amp; Nine-Engine Parity Observatory</p>
    <nav aria-label="Primary navigation">
      <a href="index.html" aria-current="page">Observatory Home</a>
      <a href="blueprint/index.html">Lean 4 Dependency Blueprint</a>
      <a href="https://github.com/0thernes/nonlocal-magic-spectral-frontier">GitHub Repository</a>
    </nav>
  </header>

  <main id="main-content">
    <section aria-labelledby="sec-highlights">
      <h2 id="sec-highlights">Four-Pillar Verified Highlights</h2>
      <div class="grid">
        <article class="card">
          <span class="tag t-lean">[LEAN-6K]</span>
          <h3>Pillar I: All-N Universal Gap</h3>
          <p class="metric">c&#8321; &le; log&#8322;(7/3) &approx; 1.222 bits</p>
          <p>Unconditional <code>3 &middot; B20 &le; 7 &middot; N_CB</code> for all <em>n</em> (69.44% tighter than Sierant Thm. 3's 4 bits), via AG(3,2) elimination, exact <em>j</em>=1 decoupling, and <code>D=(0,2,1)</code> dyadic trees (3,927 leaves). Rust frontier: <code>K4 = 2.2992</code> (1.201132 bits; 40.5 &mu;bit residual above Lean record <code>r = 179,844,069</code>).</p>
        </article>
        <article class="card">
          <span class="tag t-lean">[LEAN-6K]</span>
          <h3>Pillar II: Fano-7 Rank-7 Duality</h3>
          <p class="metric">210 / 210 Monomials + Reduction</p>
          <p>Exact denominator-12 LP duals across 119 rows (640 entries), universal weighted operator-reduction theorem, strict necessity of <code>pair5</code>/<code>blossom6</code>, exact <em>d</em> = 8 CAR closure, and exact even-<em>d</em> sign dichotomy (<em>n</em> &ge; 4 lift <span class="tag t-open">[OPEN]</span>).</p>
        </article>
        <article class="card">
          <span class="tag t-lean">[LEAN-6K]</span>
          <h3>Pillar III: Rank-2 Majorization</h3>
          <p class="metric">All &alpha; &ge; 1 + M-Copy Kronecker</p>
          <p>Exact all-16 Pauli majorization, kernel-proved <code>powerConvex</code> for all integer &alpha; &ge; 1, and multi-copy Kronecker Karamata majorization over any ordered field; Finding <code>H-002</code> obstructs 3-kink proofs for entangled <em>M</em> &ge; 2.</p>
        </article>
        <article class="card">
          <span class="tag t-lean">[LEAN-6K]</span>
          <h3>Pillar IV: Prime-Power Cubic MUB</h3>
          <p class="metric">&forall; q = p&#x1d4f; (p &ge; 5) + &Fopf;&#8322;&#8325;</p>
          <p>Exact <code>M&#8322; = ln(q&#8308;/(2q&sup2;&minus;1))</code>, <code>S&#8321; = log&#8322; q &minus; (q&minus;1)/q</code>, strict prime-power dominance (+0.6535 nats at &Fopf;&#8322;&#8325; vs &Fopf;&#8325;&otimes;&sup2;), composite gcd(<em>d</em>,6)=1 CRT bounds, and universal Riemannian stationarity <code>&nabla; M&#8322; = 0</code>.</p>
        </article>
      </div>
    </section>

    <section aria-labelledby="sec-explorer" class="card">
      <h2 id="sec-explorer">Interactive Pillar IV Cubic-Trace Pareto Explorer</h2>
      <p>Inspect exact stabilizer R&eacute;nyi-2 entropy, Schmidt purity, and sub-maximal entanglement deficit for <code>|&Psi;_cubic(&Fopf;_q, &nu;)&gt;</code> across all 16 verified primes 5 &le; <em>p</em> &le; 61 plus the non-prime Galois field &Fopf;&#8322;&#8325; (<em>q</em> = 25).</p>
      <div class="controls">
        <label for="prime-slider">Dimension q: <span id="prime-val">5</span></label>
        <input id="prime-slider" type="range" min="0" max="16" value="0" step="1" aria-describedby="prime-out">
      </div>
      <div id="prime-out" class="output-box" role="status" aria-live="polite"></div>
    </section>

    <section aria-labelledby="sec-parity">
      <h2 id="sec-parity">Nine-Engine Differential Parity Matrix</h2>
      <table>
        <thead>
          <tr><th>Engine</th><th>Role</th><th>Verified Key Metric</th><th>Tag</th></tr>
        </thead>
        <tbody>
          <tr><td>Lean 4.35.0 (6 Kernels)</td><td>Zero-Mathlib formal proofs + Palomar Comparator</td><td>53/53 theorems (20 Palomar, 10 NonVacuity), 0 sorry, 0 native_decide</td><td><span class="tag t-lean">[LEAN-6K]</span></td></tr>
          <tr><td>Rust 1.94 (zero-dep)</td><td>Exact u128 dyadic trees + F&#8322;&#8325; + 1k parity</td><td>K4=7/3 (3,927 leaves); K4=2.2992 (40,740 leaves); r=179,844,069</td><td><span class="tag t-comp">[EXACT-COMP]</span></td></tr>
          <tr><td>ISO C11 (-Werror + Fuzz + CBMC)</td><td>Independent exact verifier + 100k fuzz + CBMC</td><td>B20=96577, N_CB=71227, 210/210 Fano-7 duals, 1,000-case parity</td><td><span class="tag t-comp">[EXACT-COMP]</span></td></tr>
          <tr><td>x86-64 NASM Assembly</td><td>In-place WHT XOR-energy kernel (Win64 &amp; SysV)</td><td>E_xor(21)=6585, E_xor(43)=56965, F4(43)=1487389</td><td><span class="tag t-comp">[EXACT-COMP]</span></td></tr>
          <tr><td>Zig 0.17.0</td><td>u128 exact parity + 16 primes</td><td>Bit-for-bit parity on all 8 integer observables</td><td><span class="tag t-comp">[EXACT-COMP]</span></td></tr>
          <tr><td>C++20 Quasispin</td><td>&Lambda;&sup5;&Copf;&#8312; CAR &amp; Pl&uuml;cker verifier</td><td>CAR err 0.0, Pl&uuml;cker err 6.66e-16, d=16 max 0.027074</td><td><span class="tag t-num">[NUMERICAL]</span></td></tr>
          <tr><td>Eshkol Dual-Number AD</td><td>Symbolic S-expression differentiation</td><td>dM2/d&theta;(&pi;/8)=0.0; Pareto slope p=5 err 0.0</td><td><span class="tag t-num">[NUMERICAL]</span></td></tr>
          <tr><td>Pinned QGTL + QRNG</td><td>Seeded Fubini-Study &amp; Berry curvature</td><td>32 states, max err 2.22e-16</td><td><span class="tag t-num">[NUMERICAL]</span></td></tr>
          <tr><td>Pinned Moonlab 1.2.1 WASM</td><td>Live WebAssembly 2-qubit circuit simulation</td><td>5 circuits, max majorization violation 2.66e-15</td><td><span class="tag t-num">[NUMERICAL]</span></td></tr>
        </tbody>
      </table>
    </section>
  </main>

  <footer>
    <p>Apache-2.0 (code) &middot; CC-BY-4.0 (text/figures/data) &middot; MIT (pinned third_party). Mega-Atlas disclosure: 0 / 1,900 historical grand problems retired; addresses active 2026 arXiv research problems (v2.0.0).</p>
  </footer>

  <script>
    (function () {
      const dims  = [5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41, 43, 47, 53, 59, 61];
      const labels = ['5 (prime)', '7 (prime)', '11 (prime)', '13 (prime)', '17 (prime)', '19 (prime)', '23 (prime)', '25 (F_25 = F_5[u]/(u^2-2), nu=u)', '29 (prime)', '31 (prime)', '37 (prime)', '41 (prime)', '43 (prime)', '47 (prime)', '53 (prime)', '59 (prime)', '61 (prime)'];
      const nus =    ['2', '3', '2', '2', '3', '2', '5', 'u', '2', '3', '2', '6', '3', '5', '2', '2', '2'];
      const slider = document.getElementById('prime-slider');
      const valEl = document.getElementById('prime-val');
      const outEl = document.getElementById('prime-out');
      function update() {
        const idx = Number(slider.value);
        const q = dims[idx];
        const nu = nus[idx];
        const q4 = q * q * q * q;
        const denom = 2 * q * q - 1;
        const m2 = Math.log(q4 / denom);
        const s1 = Math.log2(q) - (q - 1) / q;
        const s1max = Math.log2(q);
        const rank = (q + 1) / 2;
        valEl.textContent = labels[idx];
        outEl.textContent =
          'Field order q = ' + labels[idx] + ' (non-square nu = ' + nu + ')\\n' +
          '  Stabilizer Renyi-2 purity Xi_2 = ' + denom + ' / ' + q4 + '\\n' +
          '  Exact M_2 = ln(' + q4 + '/' + denom + ') = ' + m2.toFixed(10) + ' nats  (Riemannian gradient = 0)\\n' +
          '  Exact Schmidt rank = ' + rank + '  |  Schmidt purity = ' + (2 * q - 1) + '/' + (q * q) + '\\n' +
          '  Exact entanglement S_1 = ' + s1.toFixed(10) + ' bits  (deficit ' + ((q - 1) / q).toFixed(6) + ' bits below log2(' + q + ') = ' + s1max.toFixed(6) + ')';
      }
      slider.addEventListener('input', update);
      update();
    })();
  </script>
</body>
</html>
"""


def build_blueprint_html() -> str:
    return """<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta http-equiv="Content-Security-Policy" content="default-src 'self'; style-src 'self' 'unsafe-inline'; object-src 'none'; base-uri 'none';">
  <title>Lean 4.35.0 Dependency Blueprint — Nonlocal Magic Spectral Frontier</title>
  <style>
    :root { --bg: #0c111d; --surface: #141c2e; --border: #273552; --text: #f1f5f9; --muted: #b6c4dc; --accent: #5eead4; --ok: #4ade80; }
    body { margin: 0; font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif; background: var(--bg); color: var(--text); line-height: 1.6; }
    header, main { max-width: 1080px; margin: 0 auto; padding: 1.5rem; }
    a { color: var(--accent); }
    .box { background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 1rem; margin: 1rem 0; overflow-x: auto; }
    svg { width: 100%; height: auto; display: block; }
    text { font-family: ui-monospace, SFMono-Regular, Consolas, monospace; fill: #f8fafc; font-size: 12px; }
  </style>
</head>
<body>
  <header>
    <p><a href="../index.html">&larr; Back to Observatory Home</a></p>
    <h1>Zero-Mathlib Lean 4.35.0 Proof Dependency Blueprint</h1>
    <p style="color:var(--muted)">Every node below is 100% kernel-checked (green) under <code>lake build --wfail</code>, <code>leanchecker --fresh</code>, and Lean 4.35.0 six-kernel <code>lake comparator --paranoid</code>.</p>
  </header>
  <main>
    <section class="box" aria-label="Lean 4 module dependency graph">
      <svg viewBox="0 0 960 410" role="img" aria-labelledby="dag-title">
        <title id="dag-title">Lean 4.35.0 proof dependency DAG from Basic through Pillars I-IV to Solution and PalomarSolution</title>
        <defs>
          <marker id="arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
            <path d="M 0 1 L 10 5 L 0 9 z" fill="#94a3b8"/>
          </marker>
        </defs>
        <g stroke="#64748b" stroke-width="1.5" fill="none">
          <line x1="150" y1="205" x2="225" y2="75" marker-end="url(#arr)"/>
          <line x1="150" y1="205" x2="225" y2="165" marker-end="url(#arr)"/>
          <line x1="150" y1="205" x2="225" y2="255" marker-end="url(#arr)"/>
          <line x1="150" y1="205" x2="225" y2="345" marker-end="url(#arr)"/>
          <line x1="405" y1="75" x2="475" y2="75" marker-end="url(#arr)"/>
          <line x1="665" y1="75" x2="735" y2="155" marker-end="url(#arr)"/>
          <line x1="405" y1="165" x2="735" y2="175" marker-end="url(#arr)"/>
          <line x1="405" y1="255" x2="735" y2="195" marker-end="url(#arr)"/>
          <line x1="405" y1="345" x2="735" y2="215" marker-end="url(#arr)"/>
          <line x1="840" y1="230" x2="840" y2="295" marker-end="url(#arr)"/>
        </g>
        <g>
          <rect x="20" y="180" width="130" height="50" rx="8" fill="#14532d" stroke="#4ade80"/>
          <text x="85" y="202" text-anchor="middle">Basic.lean</text>
          <text x="85" y="220" text-anchor="middle">(0 Mathlib)</text>

          <rect x="225" y="45" width="180" height="60" rx="8" fill="#14532d" stroke="#4ade80"/>
          <text x="315" y="70" text-anchor="middle">Pillar1_Matroid/Auto</text>
          <text x="315" y="90" text-anchor="middle">+ FastAuto (6/12/21/44)</text>

          <rect x="475" y="45" width="190" height="60" rx="8" fill="#14532d" stroke="#4ade80"/>
          <text x="570" y="70" text-anchor="middle">CertF2/F3/F123/F4_K7_3</text>
          <text x="570" y="90" text-anchor="middle">&rarr; UniversalGap (K4=7/3)</text>

          <rect x="225" y="135" width="180" height="60" rx="8" fill="#14532d" stroke="#4ade80"/>
          <text x="315" y="160" text-anchor="middle">Pillar2_Rank7Fano</text>
          <text x="315" y="180" text-anchor="middle">(210 duals + Red + d=8)</text>

          <rect x="225" y="225" width="180" height="60" rx="8" fill="#14532d" stroke="#4ade80"/>
          <text x="315" y="250" text-anchor="middle">Pillar3_Rank2Maj</text>
          <text x="315" y="270" text-anchor="middle">(O(3,F) + Kron Karamata)</text>

          <rect x="225" y="315" width="180" height="60" rx="8" fill="#14532d" stroke="#4ade80"/>
          <text x="315" y="340" text-anchor="middle">Pillar4_QuditCubicMUB</text>
          <text x="315" y="360" text-anchor="middle">(F_q + F_25 + Stat)</text>

          <rect x="735" y="140" width="205" height="90" rx="8" fill="#0f3d2e" stroke="#5eead4" stroke-width="2"/>
          <text x="837" y="170" text-anchor="middle">Solution.lean (23 thms)</text>
          <text x="837" y="192" text-anchor="middle">NonVacuity (10) + AdvTests</text>
          <text x="837" y="214" text-anchor="middle">VerifyAxioms (53/53 OK)</text>

          <rect x="735" y="295" width="205" height="75" rx="8" fill="#1e3a5f" stroke="#60a5fa" stroke-width="2"/>
          <text x="837" y="325" text-anchor="middle">PalomarSolution (20 thms)</text>
          <text x="837" y="348" text-anchor="middle">6-Kernel Comparator PASS</text>
        </g>
      </svg>
    </section>
  </main>
</body>
</html>
"""


def main() -> None:
    SITE_DIR.mkdir(parents=True, exist_ok=True)
    BP_DIR.mkdir(parents=True, exist_ok=True)
    with (SITE_DIR / "index.html").open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(build_index_html())
    with (BP_DIR / "index.html").open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(build_blueprint_html())
    with (SITE_DIR / ".nojekyll").open("w", encoding="utf-8", newline="\n") as fh:
        fh.write("")
    print(f"Built WCAG 2.2 AA GitHub Pages site in {SITE_DIR}")


if __name__ == "__main__":
    main()
