# On Hermite-Type Sampling Kantorovich Operators in Mixed-Norm Spaces

Lean 4 formalization of Puja Sonawane and A. Sathish Kumar, *On Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces* (`arXiv:2506.02468v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Puja Sonawane and A. Sathish Kumar, *On Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces* (`arXiv:2506.02468v1`, compiled source `main.tex`, lines 62–969).

### 1. Theorem 1 (`main.tex`, line 224) — Missing `n ≥ 1` Hypothesis (or Uniform Continuity at `n = 0`)

#### Source statement
Theorem 1 (`main.tex`, lines 223–225) asserts that if $\phi$ and $\psi_i$ ($i = 1, \dots, d$) are kernels of order $n$ and $f \in C_b^n(\mathbb{R} \times \mathbb{R}^d)$ (continuous and bounded with continuous bounded partial derivatives up to order $n$, without assuming uniform continuity), then
$$\lim_{w \to \infty} \|K_{n,w}^{\phi,\psi} f - f\|_\infty = 0.$$

#### Note
The proof (`main.tex`, line 253) bounds $\|K_{n,w}^{\phi,\psi} f - f\|_\infty \le C / w^n$ and concludes convergence to $0$ as $w \to \infty$. That step requires $n \ge 1$. When $n = 0$, $w^{-0} = 1$ does not vanish as $w \to \infty$, and uniform convergence fails in general on $C_b^0(\mathbb{R} \times \mathbb{R}^d) = C_b(\mathbb{R} \times \mathbb{R}^d)$ without uniform continuity.

#### Counterexample (under standard Lean axioms)
In `Papers/arxiv_2506_02468/DirectTheorems.lean`, `Papers.arxiv_2506_02468.thm1_counterexample_at_zero` proves that for every spatial dimension $d \in \mathbb{N}$, taking $\phi = \psi_i = B_2$ (the quadratic cardinal $B$-spline, which is a compactly supported kernel of order $0$) and the continuous bounded function
$$f(x, \mathbf{y}) = \sum_{m=0}^{\infty} \max\!\left(0,\; 1 - 2^{m+1} |x - (m + 1)|\right) \in C_b^0(\mathbb{R} \times \mathbb{R}^d),$$
all hypotheses of Theorem 1 hold at $n = 0$, yet $\|K_{0,w}^{\phi,\psi} f - f\|_\infty \ge \frac{3}{4}$ for arbitrarily large $w > 0$, so $\|K_{0,w}^{\phi,\psi} f - f\|_\infty \not\to 0$.

#### Repair and downstream impact
- **Formalization**: `Papers.arxiv_2506_02468.thm1` establishes Theorem 1 under the added hypothesis `0 < n` ($n \ge 1$).
- **Uniform-continuity case at $n = 0$**: When $f \in C^0(\mathbb{R} \times \mathbb{R}^d)$ (uniformly continuous and bounded), uniform convergence holds for all $n \ge 0$ (including $n = 0$) and is proved in `Papers.arxiv_2506_02468.thm2_i`.
- **Downstream results**: All remaining results in the paper (Proposition 1, Lemma 1, and Theorems 2–6) hold without modification; Theorem 4 applies the $n = 0$ case only to top-order derivatives of $f \in C^n(\mathbb{R} \times \mathbb{R}^d)$, which are uniformly continuous and bounded.

### 2. Kernel Moment-Series Convention (`HasMomentSeries`)

In Section 1.1 (condition (ii) of a kernel of order $n$, and Remark 1), the paper requires that $\sum_{k \in \mathbb{Z}} |u - k|^n |\chi(u - k)|$ be "uniformly convergent in $\mathbb{R}$." In Lean (`Papers/arxiv_2506_02468/KernelsAndModulus.lean`), `Papers.arxiv_2506_02468.HasMomentSeries` interprets this condition as uniform convergence on compact sets (equivalently, uniform convergence of the integer tails on $\mathbb{R}$ as stated in Remark 1) together with global boundedness of the kernel (`BddAbove (Set.range fun x ↦ |g x|)`). Global boundedness is implicit in Remark 1 (finiteness of the absolute moment $M_0(\chi)$) and automatic for continuous kernels.

## Source & Attribution

- **Title**: *On Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces*
- **Author(s)**: Puja Sonawane, A. Sathish Kumar
- **Copyright**: Copyright © 2025 Puja Sonawane, A. Sathish Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02468v1 (`arXiv:2506.02468v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope**: All mathematical definitions, remarks, propositions, lemmas, theorems, and examples in the active compiled source `main.tex` (lines 62–969, excluding the commented-out `\begin{comment}...\end{comment}` block at lines 445–474 and the empirical MATLAB surface plots and numerical error values in Figures 1–9 and Table 1).
- **Canonical carriers**: Built on `ℝ × EuclideanSpace ℝ (Fin d)`, `PaperLib.MeasureTheory.Function.MixedLp` (`eMixedLpNorm`, `MemMixedLp`), `TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList` (`TauCeti.iteratedFDerivAlong`), and Mathlib's `MeasureTheory.convolution` and `TaylorIntegral`.
- **Formalization note (repaired with counterexample)**: Theorem 1 (`main.tex`, line 224) is stated for `f ∈ C_b^n(ℝ × ℝ^d)` without requiring `n ≥ 1` (or uniform continuity at `n = 0`). At `n = 0`, `Papers.arxiv_2506_02468.thm1_counterexample_at_zero` disproves the literal claim for every dimension `d : ℕ` using `B_2` and a continuous bounded non-uniformly-continuous tent series. `Papers.arxiv_2506_02468.thm1` proves the adjusted formulation under `0 < n`, while the `n = 0` uniform-continuity case is covered by `Papers.arxiv_2506_02468.thm2_i`. See `## Formalization Notes`.
- **Additional fidelity notes**:
  - **Kernel moment-series convention (`HasMomentSeries`)** (Section 1.1, Remark 1): `Papers.arxiv_2506_02468.HasMomentSeries` interprets the paper's "uniformly convergent in $\mathbb{R}$" moment-series condition as uniform convergence on compact sets together with global boundedness of the kernel (implicit in Remark 1 and automatic for continuous kernels).
  - **Theorem 3** (`main.tex`, line 388): `Papers.arxiv_2506_02468.thm3` omits the redundant `"and not null"` condition on discrete algebraic moments (which is unused in the proof and excludes symmetric kernels such as $B_2$ whose first moment vanishes), strictly generalizing the stated theorem.
  - **Theorem 5** (`main.tex`, lines 583–596): `Papers.arxiv_2506_02468.thm5` states the quantitative estimate in extended nonnegative reals (`ℝ≥0∞`) via `eAbsMoment` under the exact stated hypotheses of Theorem 5, while `Papers.arxiv_2506_02468.thm5_real` gives the real-valued (`ℝ`) inequality via `absMoment` when the derivative kernels also have finite order-`(n + 1)` absolute moments.
  - **Section 4 Examples** (`main.tex`, lines 725–829): Cardinal $B$-splines $B_n$, their kernel/moment bridges, Example 1 ($B_2$ and a smooth compactly supported truncation agreeing with $(1+x)y/(1+x^2)$ on $[-2, 2]^2$), Example 2 ($B_4$, $\sin x \cos y$, and $\partial_{xy} f = -\cos x \sin y$), and joint non-vacuity witnesses for Theorems 1–6 are formalized in `Papers/arxiv_2506_02468/Examples.lean`. Empirical surface plots (Figures 1–9) and numerical error evaluations (Table 1) are illustrative numerical experiments rather than formal theorem claims.

## Module Map

| Module | Main Declarations | Source Correspondence (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_02468.lean` | Umbrella re-exporting all modules | Full paper |
| `Papers/arxiv_2506_02468/SpacesAndDerivatives.lean` | `multiAbs`, `multiFact`, `multiChoose`, `multiPow`, `eMixedLpSpaceNorm`, `eMixedSeqNorm`, `mixedPartial`, `IsContinuousBounded`, `IsUniformlyContinuousBounded`, `supNorm`, `IsMixedCb`, `IsMixedCu` | Section 1.1 (lines 117–135) |
| `Papers/arxiv_2506_02468/KernelsAndModulus.lean` | `HasMomentSeries`, `IsKernelOfOrder`, `algMoment`, `eAbsMoment`, `absMoment`, `HasMomentSeries.tendsto_tail_uniform`, `tsum_iteratedDeriv_eq_zero`, `algMoment_iteratedDeriv_const`, `modulusOfContinuity`, `tendsto_modulusOfContinuity`, `abs_sub_le_modulusOfContinuity` | Section 1.1 (lines 136–153), Section 2.1 (lines 259–272), Section 3 |
| `Papers/arxiv_2506_02468/CardinalBSpline.lean` | `cardinalBSpline0`, `cardinalBSpline`, `hasCompactSupport_cardinalBSpline`, `cardinalBSpline_contDiff`, `sum_cardinalBSpline_eq_one`, `cardinalBSpline_moment_eq_const`, `cardinalBSpline_one_eq`, `cardinalBSpline_two_moment_two` | Section 4 (lines 725–745, 788) |
| `Papers/arxiv_2506_02468/TaylorFormula.lean` | `taylorHomogTerm`, `taylorPoly`, `iteratedFDeriv_apply_const_eq_sum`, `taylor_integral_eq`, `taylorPoly_sub_self_eq`, `taylor_integral_top_eq`, `abs_taylorPoly_sub_self_le`, `mixedPartial_taylorPoly` | Multivariate Taylor machinery for Sections 2–3 |
| `Papers/arxiv_2506_02468/KantorovichOperator.lean` | `boxInterval`, `boxCube`, `kantorovichTerm`, `kantorovichHermiteOp`, `abs_kantorovichHermiteOp_le`, `kantorovichHermiteOp_sub_self_eq`, linearity lemmas | Section 1.1 Definition (lines 155–169) |
| `Papers/arxiv_2506_02468/OperatorRegularity.lean` | `continuous_kantorovichHermiteOp`, `hasFDerivAt_kantorovichHermiteOp`, `prop1`, `contDiff_kantorovichHermiteOp_of_isMixedCu`, `lemma1` | Proposition 1 (lines 176–219), Lemma 1 (lines 479–512) |
| `Papers/arxiv_2506_02468/DirectApproximation.lean` | `centeredError`, `centeredError_eq_kantorovichHermiteOp_sub`, `centeredError_eq_kantorovichHermiteOp`, `abs_centeredError_le_of_bdd`, `tendsto_wn_mul_tsum_of_kernel_bounds`, `tendsto_supNorm_centeredError`, `ennreal_supNorm_centeredError_le`, `supNorm_centeredError_le_modulusOfContinuity` | Centered remainder and rate estimates for Sections 2–3 |
| `Papers/arxiv_2506_02468/DirectTheorems.lean` | `thm1`, `thm1_counterexample_at_zero`, `thm2_i`, `thm2_ii`, `thm2_iii`, `voronovskajaLimit`, `tendsto_wn_succ_mul_centeredError`, `thm3` | Theorem 1 (lines 223–257), Theorem 2 (lines 274–383), Theorem 3 (lines 387–444) |
| `Papers/arxiv_2506_02468/SimultaneousApproximation.lean` | `thm4`, `thm5`, `thm5_real`, `thm6` | Theorem 4 (lines 513–581), Theorem 5 (lines 583–653), Theorem 6 (lines 655–719) |
| `Papers/arxiv_2506_02468/Examples.lean` | `cardinalBSpline_isKernelOfOrder`, `isMixedCb_of_hasCompactSupport`, `example1Func`, `example1_thm2_iii`, `example1_thm3`, `example2Func`, `example2Func_mixedPartial_one_one`, `example2_thm4`, `nonvacuity_thm1_to_thm6`, `nonvacuity_thm6_example2` | Section 4 Examples 1–2 (lines 735–829) and joint non-vacuity witnesses |
