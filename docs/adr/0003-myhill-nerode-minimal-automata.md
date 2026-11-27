# ADR 0002: Myhill–Nerode Minimal Backward Automata for Dyadic Trees

- **Status:** Accepted (2026-11-27)
- **Context:** Directly evaluating the 256-state bitwise trie inside the Lean 4 kernel at thousands of dyadic certificate leaves caused unacceptable kernel reduction times and prevented certifying $K_4 = 3$ ($2{,}769$ leaves) without `native_decide`.
- **Decision:** Minimize the MSB-to-LSB comparison automata via exact backward Myhill–Nerode equivalence ($F_2$: 6 states, $F_3$: 12 states, 7-constraint $F_{123}$: 21 states, $F_4$: 44 states), encode transitions using balanced BST dispatch over pure tail-recursive `Nat` primitives, and prove kernel-checked bisimulations against the raw 256-state specification in `Pillar1_FastAuto.lean`.
- **Consequences:** $370\times$ kernel speedup; all five certificate modules compile in parallel in 7.3s with zero `native_decide`, unlocking unconditional machine-checked `B20 <= 3 * N_CB` (`c1 <= log2 3`).
