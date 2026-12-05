# Semi-Monotone Goldstein Line Search Strategy with Application in Sparse Recovery

Lean 4 formalization of Shima Shabani and Michael Breuß, *Semi-Monotone Goldstein Line Search
Strategy with Application in Sparse Recovery* (`arXiv:2503.13099v1`).

## Formalization Notes

These notes document minor hypothesis clarifications and statement refinements encountered while
formalizing Shima Shabani and Michael Breuß, *Semi-Monotone Goldstein Line Search Strategy with
Application in Sparse Recovery* (`arXiv:2503.13099v1`).

### 1. Step-Size Upper Bound `α_k ≤ 1` in Theorem 4.1 (Eqs. (20)–(21))

- **Source reference**: Section 4.1, Theorem 4.1 (Eq. (20) and Eq. (21)).
- **Note**: In the derivation of Eq. (21), convexity of the regularizer `c` is used to bound
  `c(x_k + α_k d_k) - c(x_k) ≤ α_k (c(x_k + d_k) - c(x_k))`. For a general convex function `c`,
  the secant slope inequality holds on `α_k ∈ [0, 1]` but can fail for `α_k > 1`.
- **Formalization & witness**: `bounded_gain_of_semiMonotoneGoldstein` (`GlobalConvergence.lean`)
  includes the explicit step-size bound `α ≤ 1`. The theorem `counterexample_thm1_step_gt_one`
  (`SparseRecovery.lean`) constructs an explicit 1D witness (`f(x) = -2x`, `c(x) = x^2`, `μ = 1`,
  `L = 1/2`, `x = 0`, `d = 1`, `α = 3/2 > 1`, `R = 0`, `θ = 1/4`) satisfying all hypotheses of
  Theorem 4.1 except `α ≤ 1`, for which `(F(x) - F(x + α d)) (‖d‖^2 / Δ^2) = 3/4 < 2 θ / L = 1`.

### 2. Two-Sided Bracket (Eq. (14)) vs. Sufficient Descent (Eq. (16))

- **Source reference**: Section 3, Eqs. (14) and (16).
- **Note**: Theorem 4.1 explicitly assumes Eq. (16) (`ν(α_k) |1 - λ(α_k)| ≥ θ`), which is
  motivated in Section 3 by the relaxed bracket Eq. (14)
  (`F_k + θ_2 α_k Δ_k ≤ F_{k+1} ≤ R_k + θ_1 α_k Δ_k`). When `R_k > F_k`, Eq. (14) alone permits
  `F_{k+1} = F_k` (`ν(α_k) = 0`) as well as `F_{k+1} = R_k + α_k Δ_k` (`λ(α_k) = 1`), so Eq. (16)
  cannot be deduced from Eq. (14) without `R_k = F_k`.
- **Formalization**: Theorem 4.1 (`bounded_gain_of_semiMonotoneGoldstein` in
  `GlobalConvergence.lean`) takes `IsSemiMonotoneSufficientDescent` (Eq. (16)) directly as stated
  in Theorem 4.1, and `isSemiMonotoneSufficientDescent_of_monotoneBracket` proves that Eq. (14)
  implies Eq. (16) with `θ = θ_1 (1 - θ_2)` in the monotone regime `R_k = F_k` (`η_k = 0`).

### 3. Uniform Descent-Ratio Bound (Eq. (28)) vs. Oscillation Bound (Eq. (26)) in Theorem 4.2

- **Source reference**: Section 4.2, Theorem 4.2 (Eqs. (26) and (28)).
- **Note**: Theorem 4.2 states the Warth–Werner oscillation bound Eq. (26)
  (`sup_{k ≥ 1} ‖d_k‖^2 (‖d_k‖^2 / Δ̃_k^2 - ‖d_{k-1}‖^2 / Δ̃_{k-1}^2) < ∞`) as its hypothesis
  and immediately notes (Eq. (28)) that the proximal-gradient step rule (Eq. (9), Eq. (25))
  yields the stronger uniform bound `‖d_k‖^4 / Δ̃_k^2 ≤ 4 τ_max^2`. Under Eq. (26) and the gain
  bound Eq. (20) alone, an alternating sequence can satisfy Eq. (26) with `F_k` bounded below
  while `‖d_{2m}‖ = 1` and `‖d_{2m+1}‖ = 2^{-(m+1)}`, so `lim_{k → ∞} ‖d_k‖ = 0` need not hold
  without Eq. (28) (or a positive lower bound on nonzero directions).
- **Formalization & witness**: `tendsto_norm_dir_zero_or_tendsto_obj_atBot` and
  `global_convergence_semiMonotoneGoldstein` (`GlobalConvergence.lean`) prove full convergence
  `lim_{k → ∞} ‖d_k‖ = 0 ∨ lim_{k → ∞} F_k = -∞` under Eq. (28);
  `warthWerner_liminf_norm_dir_or_tendsto_obj_atBot` proves the exact
  `liminf_{k → ∞} ‖d_k‖ = 0 ∨ lim_{k → ∞} F_k = -∞` dichotomy under Eq. (26) alone via harmonic
  series divergence; and `counterexample_thm3_oscillating_dir` (`SparseRecovery.lean`) constructs
  the explicit alternating witness with `‖d_{2m}‖ = 1` and `‖d_{2m+1}‖ = 2^{-(m+1)}`.

### 4. Standing Hypotheses and Objective-to-Residual Growth in Theorem 4.3

- **Source reference**: Section 4.3, Theorem 4.3 (Eq. (41)).
- **Note**: Theorem 4.3 omits restating the standing section hypotheses (`L`-Lipschitz gradient of
  `f`, `L'`-strong convexity of `f`, convexity of `c`, `μ > 0`, `0 < τ_min ≤ τ_k ≤ τ_max`, and
  the semi-monotone Goldstein step conditions). Moreover, while Lemma 2 (Eq. (33)) and Remark 3
  (Eq. (40)) unconditionally yield `‖x_k - x*‖ = O(‖d_k‖)` and `F_k - F(x*) = O(‖d_k‖)`,
  obtaining the quadratic objective decay `F_k - F(x*) ≤ ξ_1 q^{2k}` at a general nonsmooth kink
  where `∇f(x*) ≠ 0` requires a local quadratic objective-to-residual bound
  `F(x_k) - F(x*) ≤ C_2 ‖d_k‖^2`.
- **Formalization & witness**: `rLinear_local_convergence_of_quadBound` (`LinearConvergence.lean`)
  proves the full R-linear conclusion `F_k - F(x*) ≤ ξ_1 q^{2k}`, `‖x_k - x*‖ ≤ ξ_2 q^k`, and
  `‖d_k‖ ≤ ξ_3 q^k` under all standing hypotheses together with the local quadratic growth bound;
  `rLinear_local_convergence_of_smooth_reg` proves that this bound holds automatically whenever
  `c` has a Lipschitz gradient (in particular when `c = 0`);
  `eventually_compositeObj_sub_le_linear_norm_proxDir_euclidean` establishes the unconditional
  linear bound `F(x_k) - F(x*) ≤ C_1 ‖d_k‖` on `ℝ^n`; and
  `not_eventually_compositeObj_sub_le_quad_abs_witness` constructs a 1D nonsmooth witness
  (`f(x) = (1/2)(x - 1)^2`, `c(x) = |x|`, `x* = 0`, `x_k = -2^{-k}/100`) where `F_k - F(x*)`
  decays linearly (`O(2^{-k})`) rather than quadratically (`O(4^{-k})`).

## Source & Attribution

- **Title**: *Semi-Monotone Goldstein Line Search Strategy with Application in Sparse Recovery*
- **Author(s)**: Shima Shabani, Michael Breuß
- **Copyright**: Copyright © 2025 Shima Shabani, Michael Breuß (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13099v1 (`arXiv:2503.13099v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, proximal operator properties, stationarity equivalences, bounded-gain
bounds, global convergence results, local R-linear convergence theorems, basis pursuit denoising
(`smISGA`) instantiations, adaptive parameter bounds, and Dolan–Moré performance profile
properties are proved unconditionally **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), without custom axioms or external theorem postulates.

- **Formalized**: All mathematical definitions and theoretical results of Sections 1–5
  (Eqs. (1)–(42) and (44), Remark 4.1, Remarks 2–3, Lemmas 1–2, and Theorems 4.1–4.3).
- **Not evaluated numerically**: Empirical MATLAB runtime, iteration count, function evaluation
  count, and relative-error benchmarks on randomized compressed-sensing instances (`Table 1`,
  `Table 2`, `Figure 1`, and `Figure 2` in Section 5).
- **Statement clarifications**: See `## Formalization Notes` for four minor hypothesis/statement
  clarifications uncovered during formalization, together with compiling Lean witnesses.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2503_13099` and are built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, real Hilbert spaces,
`StrongConvexOn`, `TauCeti.proximalMap`, `TauCeti.proxGradStep`, and `EuclideanSpace.softThreshold`):

- [`Papers/arxiv_2503_13099.lean`](Papers/arxiv_2503_13099/): Top-level re-export module.
- [`Defs.lean`](Papers/arxiv_2503_13099/Defs.lean): Composite objective `compositeObj` (Eq. (1)), proximal operator
  `proxOp` (Eq. (8)), proximal gradient step `proxStep` and direction `proxDir` (Eq. (7)),
  directional descent measure `descentMeasure` (Eq. (4)), Goldstein quotients `goldsteinQuot`
  (Eq. (10)) and `relaxedGoldsteinQuot` (Eq. (15)), nonmonotone memory schedule `windowMaxObj`
  (Eq. (12)) and reference value `refObj` (Eq. (13)), semi-monotone acceptance predicates
  (`semiMonotoneGoldsteinBracket`, `IsSemiMonotoneSufficientDescent`,
  `IsSemiMonotoneCurvatureBound`), epigraph `epigraphSet` (Eq. (29)), stationarity
  `IsStationary` (Eq. (30)), and `HasStrongConvexGrad` (Eq. (32)).
- [`ProximalProperties.lean`](Papers/arxiv_2503_13099/ProximalProperties.lean): Variational characterization of `proxOp`,
  properties P1–P3 of Lemma 1 (`proxOp_variational_ineq`, `norm_proxOp_sub_sq_le_inner`,
  `lipschitzWith_proxOp`), equivalence between epigraph stationarity, global composite minimality,
  and zero proximal direction (Eq. (30), Remark 4.1(i)), and quadratic descent-measure bounds
  (Remark 4.1(ii), Eq. (25), Eq. (28)).
- [`GlobalConvergence.lean`](Papers/arxiv_2503_13099/GlobalConvergence.lean): Reference-value sandwich bounds, Lipschitz
  gradient descent lemma (Eq. (18)), convex step-size inequality, bounded gain theorem
  (`bounded_gain_of_semiMonotoneGoldstein`, Theorem 4.1 / Eq. (20)), and global convergence to
  stationarity or unbounded descent (`tendsto_norm_dir_zero_or_tendsto_obj_atBot`,
  `warthWerner_liminf_norm_dir_or_tendsto_obj_atBot`,
  `global_convergence_semiMonotoneGoldstein`, Theorem 4.2 / Eqs. (26)–(28)).
- [`LinearConvergence.lean`](Papers/arxiv_2503_13099/LinearConvergence.lean): Equivalence of `StrongConvexOn` with
  gradient monotonicity (`strongConvexOn_iff_hasStrongConvexGrad`, Remark 2 / Eq. (32)),
  distance-to-stationary error bound (`norm_sub_stationary_le_of_strongConvex`, Lemma 2 /
  Eq. (33)), quadratic single-step objective decrease (`obj_sub_div_norm_proxDir_sq_ge`,
  Remark 3 / Eq. (40)), local R-linear convergence theorems
  (`rLinear_local_convergence_of_quadBound`, `rLinear_local_convergence_of_smooth_reg`,
  `rLinear_local_convergence_euclidean`, Theorem 4.3 / Eq. (41)), and the unconditional linear
  residual bound `eventually_compositeObj_sub_le_linear_norm_proxDir_euclidean`.
- [`SparseRecovery.lean`](Papers/arxiv_2503_13099/SparseRecovery.lean): Basis pursuit denoising (Eq. (2)), exact Fréchet
  gradient and `‖A‖ ^ 2`-Lipschitz bound, equivalence of `proxOp l1Norm` with
  `EuclideanSpace.softThreshold` (Eq. (42)), `smISGA` convergence instantiation and 2D
  non-degenerate witness (`exists_smisga_2d_witness`), adaptive `η_k` schedule bounds
  (`adaptiveEtaSeq_mem_Icc`), Dolan–Moré performance profiles (Eq. (44)), and formalization-note
  counterexamples (`counterexample_thm1_step_gt_one`, `counterexample_thm3_oscillating_dir`).
