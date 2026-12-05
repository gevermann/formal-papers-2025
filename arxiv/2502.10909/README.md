# Exponential-Time Approximation (Schemes) for Vertex-Ordering Problems

Lean 4 (`v4.36.0`) formalization of *Exponential-Time Approximation (Schemes) for Vertex-Ordering
Problems* by Matthias Bentert, Fedor V. Fomin, Tanmay Inamdar, and Saket Saurabh
(`arXiv:2502.10909`).

All definitions, algorithms, operational step counts, and theorems live under
`namespace Papers.arxiv_2502_10909` and are exported via `Papers/arxiv_2502_10909.lean`. Every
result is proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorems or custom axioms.

**Scope note on Theorem 2 (`Directed Pathwidth`):** The paper's `O(1.66^n)` time bound for
`Directed Pathwidth` (`thm:pw`) relies on the external `O(1.89^n)` exact algorithm of Kitsunai et
al. [KKKTT16]. We formalize the full prefix-DP + suffix-exact reduction parameterized over an
explicit `ExactDPWSolver` interface (`theorem_dpw_two_approx_189`, yielding `O(1.66^n)` for any
`O*(1.89^n)` exact solver) and instantiate `ExactDPWSolver` unconditionally with our proved
`O*(2^n)` subset-DP solver `heldKarpExactDPWSolver` to obtain an unconditional `2`-approximation in
`O(1.71^n)` operational steps (`theorem_dpw_two_approx_unconditional`).

## Source & Attribution

- **Title**: *Exponential-Time Approximation (Schemes) for Vertex-Ordering Problems*
- **Author(s)**: Matthias Bentert, Fedor V. Fomin, Tanmay Inamdar, Saket Saurabh
- **Copyright**: Copyright © 2025 Matthias Bentert, Fedor V. Fomin, Tanmay Inamdar, Saket Saurabh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10909 (`arXiv:2502.10909`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Explicit external-algorithm parameter (not a kernel axiom):** `theorem_dpw_two_approx_189`
  takes an explicit `ExactDPWSolver` structure argument representing any `O*(1.89^n)` exact
  `Directed Pathwidth` solver (such as Kitsunai et al. [KKKTT16]); `heldKarpExactDPWSolver`
  instantiates `ExactDPWSolver` unconditionally in `O*(2^n)` steps.

## Upstream Reuse

This formalization directly reuses canonical carriers and theorems from upstream libraries:

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`, `Digraph.induce`) and
  `Mathlib.Combinatorics.SimpleGraph.Basic` (`SimpleGraph`)
- `CslibFrontier` (`Cslib.Circuits.Arithmetic.MatrixMultiplication`):
  `ComputesMatMul`, `matMulCircuitSize`, `omega` (matrix multiplication exponent `ω`),
  `two_le_omega` (`2 ≤ ω`), and `omega_le_nine_quarters` (`ω ≤ 9/4 < 3`).

## Formalized Results

All 13 compiled lemmas, propositions, and theorems from `main.tex`
are formalized under `namespace Papers.arxiv_2502_10909`:

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Proposition 1 (`prop:dkmc`, L318) | `dkmcAlgorithm`, `proposition_dkmc` | Exact `DKMC` in `O*(min(2^(τ n / 3), n^(τ k)))` for every `τ > ω` |
| Lemma 1 (`cor:2approx`, L353) | `fasTwoApprox`, `fasTwoApprox_le`, `lemma_fas_two_approx` | `2`-approximation for `FAS` in `O*(2^(τ n / 3))` (`τ > ω`) |
| Theorem 1 (`thm:fas`, L429) | `exists_fas_inv_approx`, `theorem_fas_approx_scheme` | For all `ε > 0`, `∃ δ > 0`, `(1 + ε)`-approx for `FAS` in `O((2 - δ)^n)` |
| Proposition 2 (`prop:cw`, L500) | `dcwTwoApprox`, `dcwTwoApprox_le`, `proposition_dcw_two_approx` | `2`-approx for `Directed Cutwidth` in `O*(2^(τ n / 3))` (`τ > ω`) |
| Proposition 3 (`prop:dola`, L590) | `dolaApprox`, `dolaApprox_le`, `proposition_dola_approx` | `(1 + 1 / (1 - α))`-approx for `DOLA` in `O*(2^(τ n / 3) + 2^((1 - α / 2) n))` |
| Proposition 4 (L617) | `olaApprox`, `olaApprox_le`, `proposition_ola_approx` | `(1 + 1 / (2 (1 - α)))`-approx for `OLA` in `O*(2^(τ n / 3) + 2^((1 - α / 2) n))` |
| Theorem 2 (`thm:pw`, L684) | `dpwTwoApprox`, `dpwTwoApprox_le`, `theorem_dpw_two_approx_189`, `theorem_dpw_two_approx_unconditional` | `2`-approx for `Directed Pathwidth`: `O(1.66^n)` given any `O*(1.89^n)` exact solver ([KKKTT16]), and unconditional `O(1.71^n)` via `heldKarpExactDPWSolver` |
| Proposition 5 (`prop:wdkmc`, L720) | `wdkmcAlgorithm`, `proposition_wdkmc` | `(1 + ε)`-approx for `WDKMC` in `O(2^(τ n / 3) log₂(w_max) (1 / ε)^2 (k^2 + 1))` |
| Proposition 6 (`cor:3approx`, L749) | `wfasThreeApprox`, `wfasThreeApprox_le`, `proposition_wfas_three_approx` | `3`-approx for `WFAS` in `O(2^(τ n / 3) log₂(w_max) (n^2 + 1))` |
| Theorem 3 (L768) | `exists_wfas_inv_approx`, `theorem_wfas_approx_scheme` | For all `ε > 0`, `∃ δ > 0`, `(1 + ε)`-approx for `WFAS` in `O((2 - δ)^n log₂(w_max))` |
| Proposition 7 (L820) | `wdcwApprox`, `wdcwApprox_le`, `proposition_wdcw_approx` | `(2 + ε)`-approx for `WDCW` in `O(2^(τ n / 3) log₂(w_max) (1 / ε)^2 (n^2 + 1))` |
| Proposition 8 (L844) | `wdolaApprox`, `wdolaApprox_le`, `proposition_wdola_approx` | `(1 + 1 / (1 - α))`-approx for `WDOLA` in `O*((2^(τ n / 3) + 2^((1 - α / 4) n)) log₂(w_max))` |
| Proposition 9 (L848) | `wolaApprox`, `wolaApprox_le`, `proposition_wola_approx` | `(1 + 1 / (2 (1 - α)))`-approx for `WOLA` in `O*((2^(τ n / 3) + 2^((1 - α / 4) n)) log₂(w_max))` |

## Module Overview

- `Papers/arxiv_2502_10909/Defs.lean`: Vertex orderings (`VertexOrdering`), directed cuts
  (`weightedDirectedCut`, `optWDKMC`, `optDKMC`), and Feedback Arc Set (`wfasCost`, `optWFAS`,
  `optFAS`).
- `Papers/arxiv_2502_10909/OrderingObjectives.lean`: Directed Cutwidth (`wdcwCost`, `optWDCW`),
  DOLA and OLA (`wdolaCost`, `wolaCost`, reversal averaging), and Directed Pathwidth (`dpwCost`,
  `prefDPWCost`, `optDPW`).
- `Papers/arxiv_2502_10909/CostModel.lean`: Upstream `CslibFrontier` matrix multiplication exponent
  `ω`, Boolean matrix multiplication via `ComputesMatMul ℚ` circuits (`boolMatMul`), bit-length
  cost `wordBits`, binary entropy bounds, polynomial absorption, and root-existence theorems.
- `Papers/arxiv_2502_10909/SubsetDP.lean`: Generic subset-ordering dynamic programming engine
  (Held–Karp / Bodlaender et al. [BFK+12]) and exact instantiations for WFAS, WDCW, WDOLA, WOLA,
  and prefix/full Directed Pathwidth.
- `Papers/arxiv_2502_10909/BalancedCut.lean`: Exact tripartite triangle detection for `DKMC`
  (Proposition 1), self-contained dyadic-bucketing `(1 + ε)`-approximate minimum-weight triangle
  detection (Zwick [Zwick02] / Williams [Williams04]) for `WDKMC` (Proposition 5), and undirected
  `MKC`/`WMKC`.
- `Papers/arxiv_2502_10909/FeedbackArcSet.lean`: `2`-approx for `FAS` (Lemma 1), `3`-approx for
  `WFAS` (Proposition 6), unified boosting engine (`fasBoostStep`), and Theorems 1 and 3.
- `Papers/arxiv_2502_10909/CutwidthAndOLA.lean`: Propositions 2, 3, 4, 7, 8, and 9 for unweighted
  and weighted Directed Cutwidth, DOLA, and OLA.
- `Papers/arxiv_2502_10909/Pathwidth.lean`: Theorem 2 (`dpwTwoApprox`,
  `theorem_dpw_two_approx_189`, `theorem_dpw_two_approx_unconditional`), non-degenerate witnesses
  (`witness_cycle3_strictly_positive`, `witness_weighted_k3_strictly_positive`), and compiling
  source-note witnesses.
- `Papers/arxiv_2502_10909.lean`: Thin root module exporting all submodules.

## Modeling & Scope Notes

- **Matrix multiplication exponent `τ > ω`:** Because `ω` is defined as an infimum of circuit
  exponents (`Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℚ`), operational step bounds
  depending on fast matrix multiplication are stated for every `τ > ω` (`matMulExponent < τ`),
  matching the standard convention for `O(N^ω)` algorithms.
- **Unbound `k^2` notation in Proposition 6 (`cor:3approx`, L751) and Proposition 7 (L821):**
  Both statements in `arXiv:2502.10909` write a `k^2` factor inherited from `prop:wdkmc` even
  though neither `WFAS` nor `WDCW` takes a cut-size parameter `k`. Their proofs invoke `prop:wdkmc`
  at `k = ⌊n / 2⌋`, giving `(⌊n / 2⌋)^2 + 1 ≤ n^2 + 1`, which we state explicitly in
  `proposition_wfas_three_approx` and `proposition_wdcw_approx`.
- **Explicit word-size tracking in Section 4:** Following `main.tex` L707–708, weighted step counts
  explicitly track `wordBits` (and `log₂(w_max)` under the Section 4 standing regime `n < w_max`,
  `2 ≤ w_max`), including for Propositions 8 and 9 (`proposition_wdola_approx`,
  `proposition_wola_approx`), where `main.tex` L844–850 absorbs `log(w_max)` into `O*`.

## Formalization Notes

During formalization of `arXiv:2502.10909`, two local proof steps in `main.tex`
required minor adjustments while leaving all stated propositions intact:

1. **Arc direction in the proof of Proposition 5 (`prop:wdkmc`, `main.tex` L733–735):** The proof
   defines `d(v_j^i)` and the cross-part edge weights by summing arcs from `V_j^i` to
   `V_i \ V_j^i` (and `V_j^i` to `V_{i'} \ V_{j'}^{i'}`), which measures arcs leaving `L` rather
   than entering `L` as required by the paper's definition of a directed `(k, n - k)`-cut
   (`main.tex` L156–161). On the 3-vertex digraph with a single unit-weight arc `0 → 1` and
   `L = {1}`, the true cut weight is `1` while the reversed formula yields `0`
   (`Papers.arxiv_2502_10909.source_note_wdkmc_reversed_arc_counterexample`; non-degenerate
   intended-domain witnesses are given in `witness_cycle3_strictly_positive` and
   `witness_weighted_k3_strictly_positive`). Using the intended arc direction from `V \ L` into `L`
   restores the exact doubled-cut identity (`triEdgeWeight_sum_eq_two_mul_cut`) and proves
   Proposition 5 (`proposition_wdkmc`) in full.
2. **Per-part binomial bound in the proof of Proposition 1 (`prop:dkmc`, `main.tex` L331):** The
   proof states that the auxiliary graph has `O(min(2^{n/3}, C(n/3, k)))` vertices, which evaluates
   to `0` whenever `k > n / 3` (witnessed at `n = 6, k = 3` by
   `Papers.arxiv_2502_10909.source_note_dkmc_binom_vanishes`). For any balanced triple
   `(k₁, k₂, k₃)` summing to `k`, each part size satisfies `C(|V_i|, k_i) ≤ min(2^⌈n/3⌉, n^k)`,
   which yields the stated complexity `O*(min(2^(ω n / 3), n^(ω k)))` of Proposition 1
   (`proposition_dkmc`) unconditionally for all `k ≤ n`.
