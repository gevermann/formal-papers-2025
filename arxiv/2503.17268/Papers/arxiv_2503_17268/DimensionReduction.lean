/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268,
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17268.Defs
public import Papers.arxiv_2503_17268.ExistenceBoundedness
public import Papers.arxiv_2503_17268.ConvergenceGalerkin
public import Papers.arxiv_2503_17268.ExamplesModels
public import Papers.arxiv_2503_17268.SpectralReduction

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# GBB Dimension Reduction, Convergence Theorems, and End-to-End Witnesses

This module formalizes Section 4.1 and Appendix C of *Dimensional reduction of dynamical systems
on graphons* (`arXiv:2503.17268v2`), establishing the discrete–continuum GBB functional bridges,
Theorem 5 (`\label{thm:dim_red_convergence}`, uniform convergence of the GBB observable on
`[0, T]`), Remark 4 (`\label{rem:1}`, almost-everywhere continuity and $L^2$ convergence of
weighted degrees and $\beta_{\mathrm{eff}}$, together with the unnormalized discrete weighted
degree counterexample), Lemma 2 (Grönwall stability and convergence of the reduced 1D GBB ODE),
and joint end-to-end non-vacuity witnesses on the Wilson–Cowan dynamics with modular and
Erdős–Rényi graphons (see `GBBAccuracy.lean` for v2 Proposition 1 and Theorem 4 and
`InvariantConvergence.lean` for bounded-domain versions).

## Main declarations

- **GBB discrete–continuum bridges**: `graphonWeightedDegreeLp`,
  `gbbDiscreteOp_eq_sum_discreteWeightedDegree`, `gbbOp_eq_double_integral`,
  `stepFun_discreteWeightedDegree_eq`, `gbbDiscreteOp_eq_gbbOp`,
  `gbbDiscreteOp_weightedDegree_eq`.
- **Theorem 5**: `gbbOp_step_sub_gbbOp_eq`, `abs_gbbOp_step_sub_gbbOp_le`,
  `theorem_5_dim_red_convergence`, `theorem_5_dim_red_convergence_cellAvg`.
- **Remark 4 and scaling note**:
  `ae_continuousAt_graphonWeightedDegree_of_aeContinuous`,
  `norm_graphonWeightedDegreeLp_sub_le`, `tendsto_discreteWeightedDegree_L2`,
  `remark_1_beta_eff_convergence`, `discreteWeightedDegree_unnormalized_counterexample`.
- **Lemma 2 (1D reduced GBB ODE)**: `gbbReducedRHS_lipschitzWith`, `gbbReducedSolution`,
  `isGBBReducedSolution_gbbReducedSolution`, `eq_gbbReducedSolution`,
  `lemma_2_gbb_gronwall_bound`, `lemma_2_gbb_convergence`.
- **Joint non-vacuity witnesses**: `witness_wilsonCowan_modularGraphon_pipeline`,
  `witness_wilsonCowan_erGraphon_spectral`.

## Source correspondence

- `arXiv_v2.tex` (`arXiv:2503.17268v2`):
  - Section 4.1: `\eqref{eq_45}`, `\eqref{eq_46}`, `\eqref{eq_47}`, `\eqref{eq_48}`,
    `\label{thm:dim_red_convergence}`
    (`\eqref{eq:L-convergence-proof-1}`–`\eqref{eq:L1_Cauchy}`), `\label{lemma_2}`
    (`\eqref{eq:1-dimen_ini}`–`\eqref{eq:1-dimen_cgs}`).
  - Appendix C: `lemma_2_gbb_gronwall_bound`,
    `lemma_2_gbb_convergence`.

## Formalization notes

- Unnormalized degree $s_i = \sum_j A_{ij}$ in `\eqref{eq_45}`–`\eqref{eq_46}` grows as $O(N)$
  and causes $\beta_{N,\mathrm{eff}}$ to diverge at $W \equiv 1$
  (`discreteWeightedDegree_unnormalized_counterexample`), whereas the continuum-normalized
  `discreteWeightedDegree` converges to $\beta_{\mathrm{eff}}$ (`remark_1_beta_eff_convergence`).
- Appendix C omits the $T$ factor multiplying
  $C_1 \|\beta_{N,\mathrm{eff}} - \beta_{\mathrm{eff}}\|$ in the Grönwall bound;
  `lemma_2_gbb_gronwall_bound` supplies the sharp bound with the explicit $T$ factor.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_17268

/-! ### 1. GBB Discrete–Continuum Bridges -/

section GBBBridges

/-- The graphon weighted degree $s(y) = \int_0^1 W(y, y')\,dy'$ bundled in $L^2(I)$. -/
def graphonWeightedDegreeLp (W : Graphon I (volume : Measure I)) :
    Lp ℝ 2 (volume : Measure I) :=
  (memLp_graphonWeightedDegree W 2).toLp (graphonWeightedDegree W)

theorem graphonWeightedDegreeLp_def (W : Graphon I (volume : Measure I)) :
    graphonWeightedDegreeLp W =
      (memLp_graphonWeightedDegree W 2).toLp (graphonWeightedDegree W) := by
  rw [graphonWeightedDegreeLp]

theorem coeFn_graphonWeightedDegreeLp (W : Graphon I (volume : Measure I)) :
    (graphonWeightedDegreeLp W : I → ℝ) =ᵐ[volume] graphonWeightedDegree W := by
  rw [graphonWeightedDegreeLp_def]
  exact (memLp_graphonWeightedDegree W 2).coeFn_toLp

/-- Weighted-degree ratio representation `\eqref{eq_45}` using `discreteWeightedDegree`. -/
theorem gbbDiscreteOp_eq_sum_discreteWeightedDegree {N : ℕ} [NeZero N]
    (A : Fin N → Fin N → ℝ) (u : Fin N → ℝ) :
    gbbDiscreteOp A u =
      (∑ i : Fin N, discreteWeightedDegree A i * u i) /
        (∑ i : Fin N, discreteWeightedDegree A i) := by
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [gbbDiscreteOp_def]
  have hnum : ∑ i : Fin N, discreteWeightedDegree A i * u i =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, A i j * u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [discreteWeightedDegree_def]
    dsimp only
    rw [mul_assoc, Finset.sum_mul]
  have hden : ∑ i : Fin N, discreteWeightedDegree A i =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, A i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [discreteWeightedDegree_def]
  rw [hnum, hden, mul_div_mul_left _ _ hN]

/-- Weighted-degree ratio representation `\eqref{eq_45}` using
`unnormalizedDiscreteWeightedDegree`. -/
theorem gbbDiscreteOp_eq_sum_unnormalizedDiscreteWeightedDegree {N : ℕ}
    (A : Fin N → Fin N → ℝ) (u : Fin N → ℝ) :
    gbbDiscreteOp A u =
      (∑ i : Fin N, unnormalizedDiscreteWeightedDegree A i * u i) /
        (∑ i : Fin N, unnormalizedDiscreteWeightedDegree A i) := by
  rw [gbbDiscreteOp_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unnormalizedDiscreteWeightedDegree_def]
    dsimp only
    rw [Finset.sum_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unnormalizedDiscreteWeightedDegree_def]

private lemma integrable_graphon_mul_fst (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    Integrable (fun p : I × I ↦ W p.1 p.2 * (u : I → ℝ) p.1)
      ((volume : Measure I).prod (volume : Measure I)) := by
  have hmeas : AEStronglyMeasurable (fun p : I × I ↦ W p.1 p.2 * (u : I → ℝ) p.1)
      ((volume : Measure I).prod (volume : Measure I)) :=
    W.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).comp_fst
  have hu_int : Integrable (u : I → ℝ) volume := (Lp.memLp u).integrable one_le_two
  have hdom : Integrable (fun p : I × I ↦ ‖(u : I → ℝ) p.1‖ * (1 : ℝ))
      ((volume : Measure I).prod (volume : Measure I)) :=
    hu_int.norm.mul_prod (integrable_const (1 : ℝ))
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg p.1 p.2), Real.norm_eq_abs, mul_one]
  exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one p.1 p.2)

/-- Double-integral formula `\eqref{eq_48}` for the continuum GBB functional `gbbOp`. -/
theorem gbbOp_eq_double_integral (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    gbbOp W u =
      (∫ p : I × I, W p.1 p.2 * (u : I → ℝ) p.1
          ∂((volume : Measure I).prod (volume : Measure I))) /
        (∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) := by
  rw [gbbOp_def, integral_graphonWeightedDegree_eq W,
    integral_prod _ (integrable_graphon_mul_fst W u)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [integral_mul_const, graphonWeightedDegree_def]

/-- The step-function embedding of `discreteWeightedDegree` equals `graphonWeightedDegree` of
`inducedStepGraphon W N` pointwise on `I`. -/
theorem stepFun_discreteWeightedDegree_eq (W : Graphon I (volume : Measure I))
    (N : ℕ) [NeZero N] (y : I) :
    stepFun (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))) y =
      graphonWeightedDegree (inducedStepGraphon W N) y := by
  rw [stepFun_apply, discreteWeightedDegree_def, graphonWeightedDegree_def]
  dsimp only
  have hslice : (fun y' : I ↦ inducedStepGraphon W N y y') =
      stepFun (fun j : Fin N ↦ (inducedBlockMatrix W N (cellFin N y) j : ℝ)) := by
    funext y'
    rw [inducedStepGraphon_apply, stepFun_apply]
  rw [hslice, integral_stepFun]

/-- The $L^2(I)$ embedding of `discreteWeightedDegree` equals `graphonWeightedDegreeLp` of
`inducedStepGraphon W N`. -/
theorem stepFunLp_discreteWeightedDegree_eq (W : Graphon I (volume : Measure I))
    (N : ℕ) [NeZero N] :
    stepFunLp 2 (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))) =
      graphonWeightedDegreeLp (inducedStepGraphon W N) := by
  apply Lp.ext
  filter_upwards [coeFn_stepFunLp 2
      (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))),
    coeFn_graphonWeightedDegreeLp (inducedStepGraphon W N)] with y hy1 hy2
  rw [hy1, hy2, stepFun_discreteWeightedDegree_eq]

/-- Discrete–continuum GBB functional bridge `\eqref{eq_47}`:
`gbbDiscreteOp` evaluated on `inducedBlockMatrix W N` equals `gbbOp` evaluated on
`inducedStepGraphon W N` and `stepFunLp 2 u`. -/
theorem gbbDiscreteOp_eq_gbbOp (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (u : Fin N → ℝ) :
    gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)) u =
      gbbOp (inducedStepGraphon W N) (stepFunLp 2 u) := by
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [gbbDiscreteOp_eq_sum_discreteWeightedDegree, gbbOp_def]
  have hnum :
      ∫ y : I, graphonWeightedDegree (inducedStepGraphon W N) y * (stepFunLp 2 u : I → ℝ) y =
        (N : ℝ)⁻¹ *
          ∑ i : Fin N,
            discreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) i * u i := by
    have hcongr :
        (fun y : I ↦
            graphonWeightedDegree (inducedStepGraphon W N) y * (stepFunLp 2 u : I → ℝ) y) =ᵐ[
          volume]
          stepFun (fun i : Fin N ↦
            discreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) i * u i) := by
      filter_upwards [coeFn_stepFunLp 2 u] with y hy
      rw [hy, ← stepFun_discreteWeightedDegree_eq W N y, stepFun_apply, stepFun_apply,
        stepFun_apply]
    rw [integral_congr_ae hcongr, integral_stepFun]
  have hden :
      ∫ y : I, graphonWeightedDegree (inducedStepGraphon W N) y =
        (N : ℝ)⁻¹ *
          ∑ i : Fin N,
            discreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) i := by
    have hcongr :
        (fun y : I ↦ graphonWeightedDegree (inducedStepGraphon W N) y) =
          stepFun (discreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))) := by
      funext y
      exact (stepFun_discreteWeightedDegree_eq W N y).symm
    rw [hcongr, integral_stepFun]
  rw [hnum, hden, mul_div_mul_left _ _ hN]

/-- Discrete–continuum bridge for $\beta_{N,\mathrm{eff}} = \mathcal{L}_N(\mathbf{s}_N)$:
`gbbDiscreteOp A_N (discreteWeightedDegree A_N)` equals
`gbbOp (inducedStepGraphon W N) (graphonWeightedDegreeLp (inducedStepGraphon W N))`. -/
theorem gbbDiscreteOp_weightedDegree_eq (W : Graphon I (volume : Measure I))
    (N : ℕ) [NeZero N] :
    gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))
        (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))) =
      gbbOp (inducedStepGraphon W N) (graphonWeightedDegreeLp (inducedStepGraphon W N)) := by
  rw [gbbDiscreteOp_eq_gbbOp, stepFunLp_discreteWeightedDegree_eq]

end GBBBridges

/-! ### 2. Theorem 5: Uniform Convergence of the GBB Observable -/

section Theorem5

private lemma integral_prod_fst_sq (w : Lp ℝ 2 (volume : Measure I)) :
    ∫ p : I × I, |(w : I → ℝ) p.1| ^ 2 ∂((volume : Measure I).prod (volume : Measure I)) =
      ‖w‖ ^ 2 := by
  have hw_sq : Integrable (fun y : I ↦ |(w : I → ℝ) y| ^ 2) volume := by
    have hm := (Lp.memLp w).norm.integrable_mul (Lp.memLp w).norm
    exact hm.congr (ae_of_all _ fun y ↦ by simp [sq])
  have hp_int : Integrable (fun p : I × I ↦ |(w : I → ℝ) p.1| ^ 2)
      ((volume : Measure I).prod (volume : Measure I)) :=
    (hw_sq.mul_prod (integrable_const (1 : ℝ))).congr (ae_of_all _ fun p ↦ by simp)
  rw [integral_prod _ hp_int]
  simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul]
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq w]
  simp only [Real.norm_eq_abs]

private lemma abs_integral_prod_mul_fst_le (K : I × I → ℝ)
    (hK : MemLp K 2 ((volume : Measure I).prod (volume : Measure I)))
    (w : Lp ℝ 2 (volume : Measure I)) :
    |∫ p : I × I, K p * (w : I → ℝ) p.1 ∂((volume : Measure I).prod (volume : Measure I))| ≤
      ‖w‖ * Real.sqrt (∫ p : I × I, K p ^ 2 ∂((volume : Measure I).prod (volume : Measure I))) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  have : IsProbabilityMeasure (volume : Measure I) := ⟨measure_univ⟩
  have hw_mem : MemLp (fun p : I × I ↦ (w : I → ℝ) p.1) 2 μ₂ :=
    (Lp.memLp w).comp_measurePreserving MeasureTheory.measurePreserving_fst
  have hnorm_le : |∫ p : I × I, K p * (w : I → ℝ) p.1 ∂μ₂| ≤
      ∫ p : I × I, |K p| * |(w : I → ℝ) p.1| ∂μ₂ := by
    have h1 := norm_integral_le_integral_norm (fun p : I × I ↦ K p * (w : I → ℝ) p.1) (μ := μ₂)
    simpa only [Real.norm_eq_abs, abs_mul] using h1
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hK.norm hw_mem.norm
  simp only [Real.norm_eq_abs] at hcs
  have hK_sq : ∫ p : I × I, |K p| ^ 2 ∂μ₂ = ∫ p : I × I, K p ^ 2 ∂μ₂ := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ sq_abs (K p))
  have hw_sq : ∫ p : I × I, |(w : I → ℝ) p.1| ^ 2 ∂μ₂ = ‖w‖ ^ 2 :=
    integral_prod_fst_sq w
  change (∫ p : I × I, |K p| * |(w : I → ℝ) p.1| ∂μ₂) ^ 2 ≤
      (∫ p : I × I, |K p| ^ 2 ∂μ₂) * ∫ p : I × I, |(w : I → ℝ) p.1| ^ 2 ∂μ₂ at hcs
  rw [hK_sq, hw_sq] at hcs
  have hK_nn : 0 ≤ ∫ p : I × I, K p ^ 2 ∂μ₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hrhs_nn : 0 ≤ ‖w‖ * Real.sqrt (∫ p : I × I, K p ^ 2 ∂μ₂) := by positivity
  have hsq_le : |∫ p : I × I, K p * (w : I → ℝ) p.1 ∂μ₂| ^ 2 ≤
      (‖w‖ * Real.sqrt (∫ p : I × I, K p ^ 2 ∂μ₂)) ^ 2 := by
    calc |∫ p : I × I, K p * (w : I → ℝ) p.1 ∂μ₂| ^ 2
        ≤ (∫ p : I × I, |K p| * |(w : I → ℝ) p.1| ∂μ₂) ^ 2 := by
          gcongr
      _ ≤ (∫ p : I × I, K p ^ 2 ∂μ₂) * ‖w‖ ^ 2 := hcs
      _ = (‖w‖ * Real.sqrt (∫ p : I × I, K p ^ 2 ∂μ₂)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hK_nn, mul_comm]
  rw [← abs_abs (∫ p : I × I, K p * (w : I → ℝ) p.1 ∂μ₂), ← abs_of_nonneg hrhs_nn]
  exact sq_le_sq.mp hsq_le

/-- Exact numerator/denominator difference formula `\eqref{eq:L-convergence-proof-1}` between
`gbbOp (inducedStepGraphon W N) u` and `gbbOp W v`. -/
theorem gbbOp_step_sub_gbbOp_eq (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (u v : Lp ℝ 2 (volume : Measure I)) :
    gbbOp (inducedStepGraphon W N) u - gbbOp W v =
      (∫ p : I × I,
          (inducedStepGraphon W N p.1 p.2 * (u : I → ℝ) p.1 - W p.1 p.2 * (v : I → ℝ) p.1)
          ∂((volume : Measure I).prod (volume : Measure I))) /
        (∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) := by
  rw [gbbOp_eq_double_integral, gbbOp_eq_double_integral, integral_inducedStepGraphon_eq W,
    ← sub_div, ← integral_sub (integrable_graphon_mul_fst (inducedStepGraphon W N) u)
      (integrable_graphon_mul_fst W v)]

/-- Quantitative Cauchy–Schwarz error bound `\eqref{eq:L-convergence-proof-1}`–
`\eqref{eq:L1_Cauchy}` between `gbbOp (inducedStepGraphon W N) u` and `gbbOp W v` when
$\int_{I^2} W > 0$. -/
theorem abs_gbbOp_step_sub_gbbOp_le (W : Graphon I (volume : Measure I))
    (hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    (N : ℕ) [NeZero N] (u v : Lp ℝ 2 (volume : Measure I)) :
    |gbbOp (inducedStepGraphon W N) u - gbbOp W v| ≤
      (‖u - v‖ *
          Real.sqrt (∫ p : I × I, inducedStepGraphon W N p.1 p.2 ^ 2
            ∂((volume : Measure I).prod (volume : Measure I))) +
        ‖v‖ *
          Real.sqrt (∫ p : I × I, (inducedStepGraphon W N p.1 p.2 - W p.1 p.2) ^ 2
            ∂((volume : Measure I).prod (volume : Measure I)))) /
        (∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  let W_N := inducedStepGraphon W N
  rw [gbbOp_step_sub_gbbOp_eq, abs_div, abs_of_pos hW_pos]
  refine div_le_div_of_nonneg_right ?_ hW_pos.le
  have hsplit :
      (fun p : I × I ↦ W_N p.1 p.2 * (u : I → ℝ) p.1 - W p.1 p.2 * (v : I → ℝ) p.1) =ᵐ[μ₂]
        fun p : I × I ↦
          W_N p.1 p.2 * ((u - v : Lp ℝ 2 (volume : Measure I)) : I → ℝ) p.1 +
            (W_N p.1 p.2 - W p.1 p.2) * (v : I → ℝ) p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub u v)] with p hp
    rw [hp, Pi.sub_apply]
    ring
  have hint1 : Integrable (fun p : I × I ↦
      W_N p.1 p.2 * ((u - v : Lp ℝ 2 (volume : Measure I)) : I → ℝ) p.1) μ₂ :=
    integrable_graphon_mul_fst W_N (u - v)
  have hint2 : Integrable (fun p : I × I ↦ (W_N p.1 p.2 - W p.1 p.2) * (v : I → ℝ) p.1) μ₂ := by
    have hrew : (fun p : I × I ↦ (W_N p.1 p.2 - W p.1 p.2) * (v : I → ℝ) p.1) =
        fun p : I × I ↦ W_N p.1 p.2 * (v : I → ℝ) p.1 - W p.1 p.2 * (v : I → ℝ) p.1 := by
      funext p
      ring
    rw [hrew]
    exact (integrable_graphon_mul_fst W_N v).sub (integrable_graphon_mul_fst W v)
  rw [integral_congr_ae hsplit, integral_add hint1 hint2]
  have hWN_mem : MemLp (fun p : I × I ↦ W_N p.1 p.2) 2 μ₂ :=
    MemLp.of_bound W_N.measurable.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (W_N.nonneg p.1 p.2)]
      exact W_N.le_one p.1 p.2)
  have hdiff_mem : MemLp (fun p : I × I ↦ W_N p.1 p.2 - W p.1 p.2) 2 μ₂ :=
    hWN_mem.sub (MemLp.of_bound W.measurable.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg p.1 p.2)]
      exact W.le_one p.1 p.2))
  have hb1 := abs_integral_prod_mul_fst_le (fun p : I × I ↦ W_N p.1 p.2) hWN_mem (u - v)
  have hb2 := abs_integral_prod_mul_fst_le (fun p : I × I ↦ W_N p.1 p.2 - W p.1 p.2) hdiff_mem v
  exact (abs_add_le _ _).trans (add_le_add hb1 hb2)

private lemma sqrt_integral_graphon_sq_le_one (V : Graphon I (volume : Measure I)) :
    Real.sqrt (∫ p : I × I, V p.1 p.2 ^ 2
      ∂((volume : Measure I).prod (volume : Measure I))) ≤ 1 := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  have hint : Integrable (fun p : I × I ↦ V p.1 p.2 ^ 2) μ₂ :=
    Integrable.of_bound (V.measurable.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_sq]
      nlinarith [V.nonneg p.1 p.2, V.le_one p.1 p.2])
  have hle : ∫ p : I × I, V p.1 p.2 ^ 2 ∂μ₂ ≤ 1 := by
    have h1 := integral_mono hint (integrable_const (1 : ℝ)) fun p ↦ by
      nlinarith [V.nonneg p.1 p.2, V.le_one p.1 p.2]
    simpa [measureReal_def] using h1
  exact (Real.sqrt_le_sqrt hle).trans_eq Real.sqrt_one

/-- Theorem 5 (`\label{thm:dim_red_convergence}`, Section 4.1): uniform convergence on $[0, T]$
for any $T \ge 0$ of the discrete GBB observable $\mathcal{L}_N(\mathbf{x}_N(t))$ to the
continuum GBB observable $\mathcal{L}(\mathbf{x}(t))$ when $\int_{I^2} W > 0$ and the initial
conditions converge in $L^2(I)$. -/
theorem theorem_5_dim_red_convergence (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 ≤ T) (W : Graphon I (volume : Measure I))
    (hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    (g : Lp ℝ ∞ (volume : Measure I)) (gN : (N : ℕ) → Fin (N + 1) → ℝ)
    (hgN : Filter.Tendsto (fun N : ℕ ↦ ‖stepFunLp 2 (gN N) - lpTopToTwo g‖) atTop (𝓝 0)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
        |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
            (finiteNetworkSolution f G hf hG
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) (gN N) t.1) -
          gbbOp W (graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1)|)
      atTop (𝓝 0) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  let D : ℝ := ∫ p : I × I, W p.1 p.2 ∂μ₂
  let T₁ : ℝ := T + 1
  have hT₁ : 0 < T₁ := by linarith
  let M₀ : ℝ := Real.exp ((Lf + 2 * LG) * T₁) * ‖g‖ +
    (|f 0| + |G 0 0|) * T₁ * Real.exp ((Lf + 2 * LG) * T₁)
  have hx_inf_bd := theorem_2_global_gronwall_bound f G hf hG hT₁ W g
    (graphonSolution f G hf hG W ∞ g) (isGraphonSolution_graphonSolution f G hf hG W ∞ g)
  have hx_l2_bd : ∀ t ∈ Icc (0 : ℝ) T,
      ‖graphonSolution f G hf hG W 2 (lpTopToTwo g) t‖ ≤ M₀ := fun t ht ↦ by
    rw [graphonSolution_lpTopToTwo]
    refine (norm_lpTopToTwo_le _).trans ?_
    exact hx_inf_bd t ⟨ht.1, by linarith [ht.2]⟩
  let xN_err : ℕ → Icc (0 : ℝ) T₁ → ℝ := fun N s ↦
    ‖stepFunLp 2
        (finiteNetworkSolution f G hf hG
          (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
          (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) (gN N) s.1) -
      graphonSolution f G hf hG W 2 (lpTopToTwo g) s.1‖
  have hxN_err_bdd : ∀ N : ℕ, BddAbove (Set.range (xN_err N)) := fun N ↦ by
    have hcont : Continuous (xN_err N) := by
      have h1 : Continuous fun s : Icc (0 : ℝ) T₁ ↦
          stepFunLp 2 (finiteNetworkSolution f G hf hG
            (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
            (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) (gN N) s.1) := by
        simpa only [Function.comp_def, stepFunLpCLM_apply, finiteNetworkSolution_def] using
          (stepFunLpCLM 2 (N := N + 1)).continuous.comp
            ((ODE.continuous_globalSolution_apply _ _ (gN N)).comp continuous_subtype_val)
      have h2 : Continuous fun s : Icc (0 : ℝ) T₁ ↦
          graphonSolution f G hf hG W 2 (lpTopToTwo g) s.1 :=
        (continuous_graphonSolution_apply f G hf hG W 2 (lpTopToTwo g)).comp
          continuous_subtype_val
      exact (h1.sub h2).norm
    simpa only [Set.image_univ] using (isCompact_univ.image hcont).bddAbove
  let S₁ : ℕ → ℝ := fun N ↦ ⨆ s : Icc (0 : ℝ) T₁, xN_err N s
  let S₂ : ℕ → ℝ := fun N ↦
    Real.sqrt (∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂)
  let B : ℕ → ℝ := fun N ↦ (S₁ N + M₀ * S₂ N) / D
  let err : ℕ → Icc (0 : ℝ) T → ℝ := fun N t ↦
    |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
        (finiteNetworkSolution f G hf hG
          (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
          (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) (gN N) t.1) -
      gbbOp W (graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1)|
  have hB_bound : ∀ N : ℕ, ∀ t : Icc (0 : ℝ) T, err N t ≤ B N := fun N t ↦ by
    dsimp only [err]
    rw [gbbDiscreteOp_eq_gbbOp]
    have hcs := abs_gbbOp_step_sub_gbbOp_le W hW_pos (N + 1)
      (stepFunLp 2 (finiteNetworkSolution f G hf hG
        (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
        (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) (gN N) t.1))
      (graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1)
    have h1 : ‖stepFunLp 2 (finiteNetworkSolution f G hf hG
          (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
          (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) (gN N) t.1) -
        graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1‖ ≤ S₁ N :=
      le_ciSup (hxN_err_bdd N) ⟨t.1, t.2.1, by linarith [t.2.2]⟩
    have h2 : Real.sqrt (∫ p : I × I, inducedStepGraphon W (N + 1) p.1 p.2 ^ 2 ∂μ₂) ≤ 1 :=
      sqrt_integral_graphon_sq_le_one (inducedStepGraphon W (N + 1))
    have h3 : ‖graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1‖ ≤ M₀ :=
      hx_l2_bd t.1 t.2
    have hnum :
        ‖stepFunLp 2 (finiteNetworkSolution f G hf hG
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) (gN N) t.1) -
            graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1‖ *
            Real.sqrt (∫ p : I × I, inducedStepGraphon W (N + 1) p.1 p.2 ^ 2 ∂μ₂) +
          ‖graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1‖ * S₂ N ≤
          S₁ N * 1 + M₀ * S₂ N :=
      add_le_add
        (mul_le_mul h1 h2 (Real.sqrt_nonneg _) ((norm_nonneg _).trans h1))
        (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
    calc |gbbOp (inducedStepGraphon W (N + 1)) _ - gbbOp W _|
        ≤ _ / D := hcs
      _ ≤ (S₁ N * 1 + M₀ * S₂ N) / D := div_le_div_of_nonneg_right hnum hW_pos.le
      _ = B N := by simp only [B, mul_one]
  have hS₁_tendsto : Filter.Tendsto S₁ atTop (𝓝 0) :=
    theorem_3_convergence f G hf hG hT₁ W g gN hgN
  have hS₂_tendsto : Filter.Tendsto S₂ atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp (inducedStepGraphon_tendsto_L2 W)
    rwa [Real.sqrt_zero] at hc
  have hB_tendsto : Filter.Tendsto B atTop (𝓝 0) := by
    have h0 : (0 + M₀ * 0) / D = 0 := by simp
    simpa only [h0] using ((hS₁_tendsto.add (hS₂_tendsto.const_mul M₀)).div_const D)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tendsto
    (fun N ↦ le_ciSup_of_le ⟨B N, Set.forall_mem_range.mpr (hB_bound N)⟩
      ⟨0, le_rfl, hT⟩ (abs_nonneg _))
    fun N ↦ Real.iSup_le (hB_bound N) ((abs_nonneg _).trans (hB_bound N ⟨0, le_rfl, hT⟩))

/-- Corollary of Theorem 5 for cell-averaged initial data `cellAvgStep (N + 1) (lpTopToTwo g)`. -/
theorem theorem_5_dim_red_convergence_cellAvg (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 ≤ T) (W : Graphon I (volume : Measure I))
    (hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    (g : Lp ℝ ∞ (volume : Measure I)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
        |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
            (finiteNetworkSolution f G hf hG
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
              (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2)
              (cellAvgStep (N + 1) (lpTopToTwo g)) t.1) -
          gbbOp W (graphonSolution f G hf hG W 2 (lpTopToTwo g) t.1)|)
      atTop (𝓝 0) := by
  refine theorem_5_dim_red_convergence f G hf hG hT W hW_pos g
    (fun N ↦ cellAvgStep (N + 1) (lpTopToTwo g)) ?_
  have htend := tendsto_cellAvgStepLp_L2 (lpTopToTwo g)
  rw [tendsto_iff_norm_sub_tendsto_zero] at htend
  simpa only [cellAvgStepLp_def] using htend

end Theorem5

/-! ### 3. Remark 4: Weighted Degree Regularity, Convergence, and Scaling Note -/

section Remark1

/-- Remark 4 (`\label{rem:1}`, Section 4.1): if $W$ is continuous a.e. on $I^2$, then its
weighted degree `graphonWeightedDegree W` is continuous a.e. on $I$. -/
theorem ae_continuousAt_graphonWeightedDegree_of_aeContinuous
    {W : Graphon I (volume : Measure I)} (hW : IsGraphonAEContinuous W) :
    ∀ᵐ y : I ∂(volume : Measure I), ContinuousAt (graphonWeightedDegree W) y := by
  rw [isGraphonAEContinuous_iff] at hW
  filter_upwards [Measure.ae_ae_of_ae_prod hW] with y hy
  rw [graphonWeightedDegree_def, ContinuousAt]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : I ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun z ↦
      (W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ae_of_all _ fun y' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg z y')]
      exact W.le_one z y')
    (integrable_const (1 : ℝ)) ?_
  filter_upwards [hy] with y' hy'
  have hmap : ContinuousAt (fun z : I ↦ (z, y')) y :=
    continuousAt_id.prodMk continuousAt_const
  exact hy'.tendsto.comp hmap

private lemma integrable_graphon_sub_sq_local (W₁ W₂ : Graphon I (volume : Measure I)) :
    Integrable (fun p : I × I ↦ (W₁ p.1 p.2 - W₂ p.1 p.2) ^ 2)
      ((volume : Measure I).prod (volume : Measure I)) := by
  refine Integrable.of_bound ((W₁.measurable.sub W₂.measurable).pow_const 2).aestronglyMeasurable
    4 (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]
  have h1 : |W₁ p.1 p.2 - W₂ p.1 p.2| ≤ 2 := by
    have ha : |W₁ p.1 p.2| ≤ 1 := by
      rw [abs_of_nonneg (W₁.nonneg p.1 p.2)]; exact W₁.le_one p.1 p.2
    have hb : |W₂ p.1 p.2| ≤ 1 := by
      rw [abs_of_nonneg (W₂.nonneg p.1 p.2)]; exact W₂.le_one p.1 p.2
    linarith [abs_sub (W₁ p.1 p.2) (W₂ p.1 p.2)]
  nlinarith [abs_nonneg (W₁ p.1 p.2 - W₂ p.1 p.2), sq_abs (W₁ p.1 p.2 - W₂ p.1 p.2)]

/-- $L^2(I)$ distance between the weighted degrees of two graphons is bounded by the $L^2(I^2)$
distance between the graphons. -/
theorem norm_graphonWeightedDegreeLp_sub_le (W₁ W₂ : Graphon I (volume : Measure I)) :
    ‖graphonWeightedDegreeLp W₁ - graphonWeightedDegreeLp W₂‖ ^ 2 ≤
      ∫ p : I × I, (W₁ p.1 p.2 - W₂ p.1 p.2) ^ 2
        ∂((volume : Measure I).prod (volume : Measure I)) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  have hsq_eq : ‖graphonWeightedDegreeLp W₁ - graphonWeightedDegreeLp W₂‖ ^ 2 =
      ∫ y : I, (graphonWeightedDegree W₁ y - graphonWeightedDegree W₂ y) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (graphonWeightedDegreeLp W₁) (graphonWeightedDegreeLp W₂),
      coeFn_graphonWeightedDegreeLp W₁, coeFn_graphonWeightedDegreeLp W₂] with y hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs]
  have hint_lhs : Integrable
      (fun y : I ↦ (graphonWeightedDegree W₁ y - graphonWeightedDegree W₂ y) ^ 2) volume := by
    have hm := (memLp_graphonWeightedDegree W₁ 2).sub (memLp_graphonWeightedDegree W₂ 2)
    exact (hm.integrable_mul hm).congr (ae_of_all _ fun y ↦ (sq _).symm)
  have hprod_int := integrable_graphon_sub_sq_local W₁ W₂
  have hpt : ∀ y : I,
      (graphonWeightedDegree W₁ y - graphonWeightedDegree W₂ y) ^ 2 ≤
        ∫ y' : I, (W₁ y y' - W₂ y y') ^ 2 := fun y ↦ by
    have hmV : ∀ V : Graphon I (volume : Measure I),
        MemLp (fun y' : I ↦ V y y') 2 (volume : Measure I) := fun V ↦
      MemLp.of_bound
        (V.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun y' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (V.nonneg y y')]
          exact V.le_one y y')
    have hdiff_eq : graphonWeightedDegree W₁ y - graphonWeightedDegree W₂ y =
        ∫ y' : I, (W₁ y y' - W₂ y y') * (1 : ℝ) := by
      rw [graphonWeightedDegree_def, graphonWeightedDegree_def]
      dsimp only
      rw [← integral_sub ((hmV W₁).integrable one_le_two) ((hmV W₂).integrable one_le_two)]
      refine integral_congr_ae (ae_of_all _ fun y' ↦ by ring)
    rw [hdiff_eq]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      ((hmV W₁).sub (hmV W₂)) (memLp_const (1 : ℝ))
    simpa only [Pi.sub_apply, one_pow, integral_const, smul_eq_mul, measureReal_def,
      measure_univ, ENNReal.toReal_one, mul_one] using hcs
  rw [hsq_eq]
  exact (integral_mono hint_lhs hprod_int.integral_prod_left hpt).trans_eq
    (integral_prod (fun p : I × I ↦ (W₁ p.1 p.2 - W₂ p.1 p.2) ^ 2) hprod_int).symm

/-- Remark 4 (`\label{rem:1}`, Section 4.1): $L^2(I)$ convergence of the discrete weighted
degree $\mathbf{s}_N$ to the graphon weighted degree $\mathbf{s}$. -/
theorem tendsto_discreteWeightedDegree_L2 (W : Graphon I (volume : Measure I)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ‖stepFunLp 2
            (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))) -
          graphonWeightedDegreeLp W‖)
      atTop (𝓝 0) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  let S : ℕ → ℝ := fun N ↦
    Real.sqrt (∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂)
  have hS : Filter.Tendsto S atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp (inducedStepGraphon_tendsto_L2 W)
    rwa [Real.sqrt_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  rw [stepFunLp_discreteWeightedDegree_eq, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_graphonWeightedDegreeLp_sub_le (inducedStepGraphon W (N + 1)) W)

/-- Remark 4 (`\label{rem:1}`, Section 4.1): convergence of the discrete effective weighted degree
$\beta_{N,\mathrm{eff}} = \mathcal{L}_N(\mathbf{s}_N)$ to $\beta_{\mathrm{eff}} =
\mathcal{L}(\mathbf{s})$ when $\int_{I^2} W > 0$. -/
theorem remark_1_beta_eff_convergence (W : Graphon I (volume : Measure I))
    (hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) :
    Filter.Tendsto
      (fun N : ℕ ↦
        gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
          (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))))
      atTop (𝓝 (gbbOp W (graphonWeightedDegreeLp W))) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  let D : ℝ := ∫ p : I × I, W p.1 p.2 ∂μ₂
  let M : ℝ := ‖graphonWeightedDegreeLp W‖
  let S : ℕ → ℝ := fun N ↦
    Real.sqrt (∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ N : ℕ,
      ‖gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
          (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))) -
        gbbOp W (graphonWeightedDegreeLp W)‖ ≤ (1 + M) * S N / D := fun N ↦ by
    rw [Real.norm_eq_abs, gbbDiscreteOp_weightedDegree_eq]
    have hcs := abs_gbbOp_step_sub_gbbOp_le W hW_pos (N + 1)
      (graphonWeightedDegreeLp (inducedStepGraphon W (N + 1))) (graphonWeightedDegreeLp W)
    have hdeg_le : ‖graphonWeightedDegreeLp (inducedStepGraphon W (N + 1)) -
        graphonWeightedDegreeLp W‖ ≤ S N := by
      have hsq := norm_graphonWeightedDegreeLp_sub_le (inducedStepGraphon W (N + 1)) W
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have hW_le := sqrt_integral_graphon_sq_le_one (inducedStepGraphon W (N + 1))
    have hnum :
        ‖graphonWeightedDegreeLp (inducedStepGraphon W (N + 1)) -
            graphonWeightedDegreeLp W‖ *
            Real.sqrt (∫ p : I × I, inducedStepGraphon W (N + 1) p.1 p.2 ^ 2 ∂μ₂) +
          M * S N ≤ (1 + M) * S N := by
      have h1 : ‖graphonWeightedDegreeLp (inducedStepGraphon W (N + 1)) -
          graphonWeightedDegreeLp W‖ *
          Real.sqrt (∫ p : I × I, inducedStepGraphon W (N + 1) p.1 p.2 ^ 2 ∂μ₂) ≤
          S N * 1 :=
        mul_le_mul hdeg_le hW_le (Real.sqrt_nonneg _) ((norm_nonneg _).trans hdeg_le)
      linarith
    exact hcs.trans (div_le_div_of_nonneg_right hnum hW_pos.le)
  have hS_tendsto : Filter.Tendsto S atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp (inducedStepGraphon_tendsto_L2 W)
    rwa [Real.sqrt_zero] at hc
  have hB_tendsto : Filter.Tendsto (fun N : ℕ ↦ (1 + M) * S N / D) atTop (𝓝 0) := by
    have h0 : (1 + M) * 0 / D = 0 := by simp
    simpa only [h0] using ((hS_tendsto.const_mul (1 + M)).div_const D)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tendsto
    (fun _ ↦ norm_nonneg _) hle

/-- Case-1 scaling counterexample for `\eqref{eq_45}`–`\eqref{eq_46}`: at the constant graphon
$W \equiv 1$, the unnormalized discrete weighted degree $\sum_{j=1}^N A_{ij}$ and unnormalized
$\beta_{N,\mathrm{eff}}$ evaluate to $N$ instead of $1$ and therefore diverge as $N \to \infty$,
whereas the normalized `discreteWeightedDegree` and
`gbbDiscreteOp A_N (discreteWeightedDegree A_N)` equal `1`. -/
theorem discreteWeightedDegree_unnormalized_counterexample :
    let W : Graphon I (volume : Measure I) := erGraphon 1
    IsGraphonAEContinuous W ∧
      (0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) ∧
      gbbOp W (graphonWeightedDegreeLp W) = 1 ∧
      (∀ (N : ℕ) [NeZero N] (i : Fin N),
        unnormalizedDiscreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) i =
            (N : ℝ) ∧
          discreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) i = 1) ∧
      (∀ (N : ℕ) [NeZero N],
        gbbDiscreteOp (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))
            (unnormalizedDiscreteWeightedDegree
              (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))) = (N : ℝ) ∧
          gbbDiscreteOp (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))
            (discreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))) = 1) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N →
        gbbDiscreteOp (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))
            (unnormalizedDiscreteWeightedDegree
              (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))) ≠
          gbbOp W (graphonWeightedDegreeLp W)) ∧
      ¬ Filter.Tendsto
          (fun N : ℕ ↦
            gbbDiscreteOp (fun j k ↦ (inducedBlockMatrix W (N + 1) j k : ℝ))
              (unnormalizedDiscreteWeightedDegree
                (fun j k ↦ (inducedBlockMatrix W (N + 1) j k : ℝ))))
          atTop (𝓝 (gbbOp W (graphonWeightedDegreeLp W))) := by
  intro W
  have hW_ae : IsGraphonAEContinuous W := isGraphonAEContinuous_erGraphon 1
  have hW_pos :
      0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) :=
    integral_erGraphon_pos (by norm_num)
  have hA : ∀ (N : ℕ) [NeZero N] (j k : Fin N), (inducedBlockMatrix W N j k : ℝ) = 1 := by
    intro N _ j k
    rw [inducedBlockMatrix_eq_setAverage]
    have hm : MeasurableSet ((cellFin N ⁻¹' {j}) ×ˢ (cellFin N ⁻¹' {k})) :=
      (measurable_cellFin (measurableSet_singleton j)).prod
        (measurable_cellFin (measurableSet_singleton k))
    have hconst : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
        p ∈ (cellFin N ⁻¹' {j}) ×ˢ (cellFin N ⁻¹' {k}) → W p.1 p.2 = (1 : ℝ) :=
      ae_of_all _ fun p _ ↦ by dsimp [W]; simp
    have hvol : ((volume : Measure I).prod (volume : Measure I))
        ((cellFin N ⁻¹' {j}) ×ˢ (cellFin N ⁻¹' {k})) ≠ 0 := by
      rw [Measure.prod_prod, preimage_cellFin_singleton, preimage_cellFin_singleton,
        volume_preimage_cellIdx j.isLt, volume_preimage_cellIdx k.isLt]
      simp
    rw [setAverage_congr_fun hm hconst, setAverage_const hvol (measure_ne_top _ _)]
  have hdegW : ∀ y : I, graphonWeightedDegree W y = 1 := fun y ↦ by
    rw [graphonWeightedDegree_def]
    simp [W]
  have hgbbW : gbbOp W (graphonWeightedDegreeLp W) = 1 := by
    rw [gbbOp_def]
    have hnum : ∫ y : I, graphonWeightedDegree W y * (graphonWeightedDegreeLp W : I → ℝ) y = 1 := by
      have hcongr : (fun y : I ↦
          graphonWeightedDegree W y * (graphonWeightedDegreeLp W : I → ℝ) y) =ᵐ[volume]
          fun _ : I ↦ (1 : ℝ) := by
        filter_upwards [coeFn_graphonWeightedDegreeLp W] with y hy
        rw [hy, hdegW y, one_mul]
      rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul]
    have hden : ∫ y : I, graphonWeightedDegree W y = 1 := by
      simp [hdegW, measureReal_def]
    rw [hnum, hden, div_one]
  have hdeg_eval : ∀ (N : ℕ) [NeZero N] (i : Fin N),
      unnormalizedDiscreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) i =
          (N : ℝ) ∧
        discreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) i = 1 := by
    intro N _ i
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    constructor
    · rw [unnormalizedDiscreteWeightedDegree_def]
      simp [hA N]
    · rw [discreteWeightedDegree_def]
      simp [hA N, hN]
  have hgbb_eval : ∀ (N : ℕ) [NeZero N],
      gbbDiscreteOp (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))
          (unnormalizedDiscreteWeightedDegree
            (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))) = (N : ℝ) ∧
        gbbDiscreteOp (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))
          (discreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ))) = 1 := by
    intro N _
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hsum_un : ∀ i : Fin N,
        unnormalizedDiscreteWeightedDegree
          (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) i = (N : ℝ) := fun i ↦
      (hdeg_eval N i).1
    have hsum_n : ∀ i : Fin N,
        discreteWeightedDegree (fun j k ↦ (inducedBlockMatrix W N j k : ℝ)) i = 1 := fun i ↦
      (hdeg_eval N i).2
    constructor
    · rw [gbbDiscreteOp_eq_sum_unnormalizedDiscreteWeightedDegree]
      simp_rw [hsum_un]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hN]
    · rw [gbbDiscreteOp_eq_sum_discreteWeightedDegree]
      simp_rw [hsum_n]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, div_self hN]
  refine ⟨hW_ae, hW_pos, hgbbW, hdeg_eval, hgbb_eval, ?_, ?_⟩
  · intro N _ hN2 heq
    rw [(hgbb_eval N).1, hgbbW] at heq
    have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  · intro htend
    rw [hgbbW, Metric.tendsto_atTop] at htend
    obtain ⟨N₀, hN₀⟩ := htend 1 one_pos
    have h1 := hN₀ (max N₀ 2) (le_max_left N₀ 2)
    rw [(hgbb_eval (max N₀ 2 + 1)).1, Real.dist_eq] at h1
    have hge : (3 : ℝ) ≤ ((max N₀ 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (le_max_right N₀ 2))
    rw [abs_of_nonneg (by linarith)] at h1
    linarith

end Remark1

/-! ### 4. Lemma 2: Stability and Convergence of the 1D Reduced GBB ODE -/

section Lemma2

/-- Global Lipschitz bound for the 1D GBB/spectral reduced ODE vector field `gbbReducedRHS`. -/
theorem gbbReducedRHS_lipschitzWith (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) (β : ℝ) :
    LipschitzWith ⟨Lf + 2 * |β| * LG, by
        have := hf.nonneg
        have := hG.nonneg
        positivity⟩
      (gbbReducedRHS f G β) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, gbbReducedRHS_def, gbbReducedRHS_def]
  have hf_le : |f u - f v| ≤ Lf * |u - v| := (isSelfLipschitz_iff f Lf).mp hf u v
  have hG_le : |G u u - G v v| ≤ 2 * LG * |u - v| := by
    calc |G u u - G v v| ≤ LG * (|u - v| + |u - v|) := hG.abs_sub_le_add u u v v
      _ = 2 * LG * |u - v| := by ring
  calc |(f u + β * G u u) - (f v + β * G v v)|
      = |(f u - f v) + β * (G u u - G v v)| := by ring_nf
    _ ≤ |f u - f v| + |β * (G u u - G v v)| := abs_add_le _ _
    _ = |f u - f v| + |β| * |G u u - G v v| := by rw [abs_mul]
    _ ≤ Lf * |u - v| + |β| * (2 * LG * |u - v|) :=
        add_le_add hf_le (mul_le_mul_of_nonneg_left hG_le (abs_nonneg β))
    _ = (Lf + 2 * |β| * LG) * |u - v| := by ring

/-- Canonical global solution trajectory `ℝ → ℝ` of the 1D GBB/spectral reduced ODE IVP
`\eqref{eq_46}` with coupling coefficient `β` and initial value `x₀`. -/
def gbbReducedSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) (β x₀ : ℝ) : ℝ → ℝ :=
  ODE.globalSolution (gbbReducedRHS f G β) (gbbReducedRHS_lipschitzWith f G hf hG β) x₀

theorem gbbReducedSolution_def (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) (β x₀ : ℝ) :
    gbbReducedSolution f G hf hG β x₀ =
      ODE.globalSolution (gbbReducedRHS f G β) (gbbReducedRHS_lipschitzWith f G hf hG β) x₀ := by
  rw [gbbReducedSolution]

@[simp]
theorem gbbReducedSolution_zero (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) (β x₀ : ℝ) :
    gbbReducedSolution f G hf hG β x₀ 0 = x₀ := by
  rw [gbbReducedSolution_def]
  exact ODE.globalSolution_zero _ _ x₀

/-- `gbbReducedSolution` is differentiable everywhere with derivative `gbbReducedRHS`. -/
theorem hasDerivAt_gbbReducedSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) (β x₀ t : ℝ) :
    HasDerivAt (gbbReducedSolution f G hf hG β x₀)
      (gbbReducedRHS f G β (gbbReducedSolution f G hf hG β x₀ t)) t := by
  rw [gbbReducedSolution_def]
  exact ODE.hasDerivAt_globalSolution _ _ x₀ t

/-- `gbbReducedSolution` is continuous in time. -/
theorem continuous_gbbReducedSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) (β x₀ : ℝ) :
    Continuous (gbbReducedSolution f G hf hG β x₀) := by
  rw [gbbReducedSolution_def]
  exact ODE.continuous_globalSolution_apply _ _ x₀

/-- `gbbReducedSolution` solves `IsGBBReducedSolution`. -/
theorem isGBBReducedSolution_gbbReducedSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG) (β x₀ : ℝ) :
    IsGBBReducedSolution f G β x₀ (gbbReducedSolution f G hf hG β x₀) := by
  rw [isGBBReducedSolution_iff]
  exact ⟨gbbReducedSolution_zero f G hf hG β x₀, hasDerivAt_gbbReducedSolution f G hf hG β x₀⟩

/-- Uniqueness of solutions to `IsGBBReducedSolution`. -/
theorem eq_gbbReducedSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {β x₀ : ℝ} {x : ℝ → ℝ} (hx : IsGBBReducedSolution f G β x₀ x) :
    x = gbbReducedSolution f G hf hG β x₀ := by
  rw [isGBBReducedSolution_iff] at hx
  rw [gbbReducedSolution_def, ← hx.1]
  exact ODE.eq_globalSolution _ _ hx.2

/-- Appendix C: quantitative Grönwall stability bound
comparing two 1D reduced ODE solutions with effective parameters `(β₁, x₁₀)` and `(β₂, x₂₀)`
on `[0, T]`. -/
theorem lemma_2_gbb_gronwall_bound (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 ≤ T) (β₁ β₂ x₁₀ x₂₀ : ℝ) (x₁ x₂ : ℝ → ℝ)
    (hx₁ : IsGBBReducedSolution f G β₁ x₁₀ x₁)
    (hx₂ : IsGBBReducedSolution f G β₂ x₂₀ x₂)
    {C₁ : ℝ} (hGbd : ∀ t ∈ Icc (0 : ℝ) T, |G (x₂ t) (x₂ t)| ≤ C₁) :
    ∀ t ∈ Icc (0 : ℝ) T,
      |x₁ t - x₂ t| ≤
        (|x₁₀ - x₂₀| + C₁ * |β₁ - β₂| * T) * Real.exp ((Lf + 2 * |β₁| * LG) * T) := by
  rw [isGBBReducedSolution_iff] at hx₁ hx₂
  let z : ℝ → ℝ := fun t ↦ x₁ t - x₂ t
  let z' : ℝ → ℝ := fun t ↦ gbbReducedRHS f G β₁ (x₁ t) - gbbReducedRHS f G β₂ (x₂ t)
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (z' t) t := fun t ↦ (hx₁.2 t).sub (hx₂.2 t)
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt).continuousOn
  have hz_init : ‖z 0‖ ≤ |x₁₀ - x₂₀| := by
    simp only [z, Real.norm_eq_abs, hx₁.1, hx₂.1, le_rfl]
  let K : ℝ := Lf + 2 * |β₁| * LG
  let ε : ℝ := C₁ * |β₁ - β₂|
  have hK_nn : 0 ≤ K := by
    have := hf.nonneg
    have := hG.nonneg
    positivity
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hGbd 0 ⟨le_rfl, hT⟩)
  have hε_nn : 0 ≤ ε := mul_nonneg hC₁_nn (abs_nonneg _)
  have hderiv_bound : ∀ t ∈ Ioo (0 : ℝ) T, ‖z' t‖ ≤ K * ‖z t‖ + ε := fun t ht ↦ by
    dsimp only [z', z]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, gbbReducedRHS_def, gbbReducedRHS_def]
    have hsplit : (f (x₁ t) + β₁ * G (x₁ t) (x₁ t)) - (f (x₂ t) + β₂ * G (x₂ t) (x₂ t)) =
        ((f (x₁ t) - f (x₂ t)) + β₁ * (G (x₁ t) (x₁ t) - G (x₂ t) (x₂ t))) +
          (β₁ - β₂) * G (x₂ t) (x₂ t) := by
      ring
    have hf_le : |f (x₁ t) - f (x₂ t)| ≤ Lf * |x₁ t - x₂ t| :=
      (isSelfLipschitz_iff f Lf).mp hf (x₁ t) (x₂ t)
    have hG_le : |G (x₁ t) (x₁ t) - G (x₂ t) (x₂ t)| ≤ 2 * LG * |x₁ t - x₂ t| := by
      calc |G (x₁ t) (x₁ t) - G (x₂ t) (x₂ t)|
          ≤ LG * (|x₁ t - x₂ t| + |x₁ t - x₂ t|) := hG.abs_sub_le_add _ _ _ _
        _ = 2 * LG * |x₁ t - x₂ t| := by ring
    have hbd_2 := hGbd t ⟨ht.1.le, ht.2.le⟩
    calc |(f (x₁ t) + β₁ * G (x₁ t) (x₁ t)) - (f (x₂ t) + β₂ * G (x₂ t) (x₂ t))|
        ≤ |(f (x₁ t) - f (x₂ t)) + β₁ * (G (x₁ t) (x₁ t) - G (x₂ t) (x₂ t))| +
            |(β₁ - β₂) * G (x₂ t) (x₂ t)| := by
          rw [hsplit]
          exact abs_add_le _ _
      _ ≤ (|f (x₁ t) - f (x₂ t)| + |β₁| * |G (x₁ t) (x₁ t) - G (x₂ t) (x₂ t)|) +
            |β₁ - β₂| * |G (x₂ t) (x₂ t)| := by
          rw [← abs_mul, ← abs_mul]
          exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (Lf * |x₁ t - x₂ t| + |β₁| * (2 * LG * |x₁ t - x₂ t|)) + |β₁ - β₂| * C₁ := by
          gcongr
      _ = K * |x₁ t - x₂ t| + ε := by dsimp only [K, ε]; ring
  intro t ht
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0) ⟨le_rfl, hT⟩ hz_cont
    (fun s _ ↦ hz_deriv s) hz_init hderiv_bound t ht
  rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hgron
  have hmono := gronwallBound_mono (abs_nonneg (x₁₀ - x₂₀)) hε_nn hK_nn ht.2
  have hdecomp : gronwallBound |x₁₀ - x₂₀| K ε T =
      |x₁₀ - x₂₀| * Real.exp (K * T) + gronwallBound 0 K ε T := by
    by_cases hK0 : K = 0
    · simp [gronwallBound_K0, hK0]
    · simp only [gronwallBound_of_K_ne_0 hK0, zero_mul, zero_add]
  have hzero_bound := TauCeti.gronwallBound_zero_le_mul_exp hK_nn hε_nn (x := T)
  calc |x₁ t - x₂ t| ≤ gronwallBound |x₁₀ - x₂₀| K ε T := hgron.trans hmono
    _ = |x₁₀ - x₂₀| * Real.exp (K * T) + gronwallBound 0 K ε T := hdecomp
    _ ≤ |x₁₀ - x₂₀| * Real.exp (K * T) + ε * T * Real.exp (K * T) := by linarith
    _ = (|x₁₀ - x₂₀| + ε * T) * Real.exp (K * T) := by ring

/-- Exact $L^2([0, T])$ norm of a constant function on `[0, T]` (`0 ≤ T`). -/
theorem norm_lpConst_Icc_eq {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T)) c‖ = |c| * Real.sqrt T := by
  let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  have hfin : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Icc]⟩
  have hsq : ‖Lp.const (2 : ℝ≥0∞) μT c‖ ^ 2 = (|c| * Real.sqrt T) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ t : ℝ, ‖(Lp.const (2 : ℝ≥0∞) μT c : ℝ → ℝ) t‖ ^ 2 ∂μT =
        ∫ _ : ℝ, |c| ^ 2 ∂μT := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) μT c] with t ht
      rw [ht, Function.const_apply, Real.norm_eq_abs, sq_abs]
    rw [hcongr, integral_const, smul_eq_mul, measureReal_def]
    simp only [μT, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hT]
    rw [mul_pow, Real.sq_sqrt hT]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]

/-- Uniform bound `|β_{N,eff}| ≤ 1` for the continuum-normalized discrete effective coupling. -/
theorem abs_gbbDiscreteOp_weightedDegree_le_one (W : Graphon I (volume : Measure I))
    (N : ℕ) [NeZero N] :
    |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))
        (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)))| ≤ 1 := by
  let A : Fin N → Fin N → ℝ := fun i j ↦ (inducedBlockMatrix W N i j : ℝ)
  have hA_nonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ (inducedBlockMatrix W N i j).2.1
  have hA_le_one : ∀ i j, A i j ≤ 1 := fun i j ↦ (inducedBlockMatrix W N i j).2.2
  have hs_mem : ∀ i, 0 ≤ discreteWeightedDegree A i ∧ discreteWeightedDegree A i ≤ 1 := fun i ↦ by
    rw [discreteWeightedDegree_def]
    dsimp only
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ hA_nonneg i j)
    · calc (N : ℝ)⁻¹ * ∑ j : Fin N, A i j
          ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (1 : ℝ) := by
            gcongr with j _
            exact hA_le_one i j
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hN_pos.ne']
  rw [gbbDiscreteOp_def]
  have hden_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, A i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA_nonneg i j
  have hnum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, A i j * discreteWeightedDegree A i :=
    Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA_nonneg i j) (hs_mem i).1
  have hnum_le : ∑ i : Fin N, ∑ j : Fin N, A i j * discreteWeightedDegree A i ≤
      ∑ i : Fin N, ∑ j : Fin N, A i j := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_of_le_one_right (hA_nonneg i j) (hs_mem i).2
  rcases eq_or_lt_of_le hden_nn with hden0 | hden_pos
  · rw [← hden0, div_zero, abs_zero]
    exact zero_le_one
  · rw [abs_div, abs_of_nonneg hnum_nn, abs_of_pos hden_pos]
    exact (div_le_one hden_pos).mpr hnum_le

/-- Scalar and $L^2([0, T])$ uniform convergence for Lemma 2 (`\label{lemma_2}`, Appendix C)
assuming scalar convergence of initial conditions `|x₀N N - x₀| → 0` and $\int_{I^2} W > 0$. -/
theorem lemma_2_gbb_convergence_scalar (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 ≤ T) (W : Graphon I (volume : Measure I))
    (hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    (x₀ : ℝ) (x₀N : ℕ → ℝ)
    (hx₀ : Filter.Tendsto (fun N : ℕ ↦ |x₀N N - x₀|) atTop (𝓝 0)) :
    let β : ℝ := gbbOp W (graphonWeightedDegreeLp W)
    let βN : ℕ → ℝ := fun N ↦
      gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
        (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)))
    Filter.Tendsto
        (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
          |gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 -
            gbbReducedSolution f G hf hG β x₀ t.1|)
        atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
          ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T))
            (gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 -
              gbbReducedSolution f G hf hG β x₀ t.1)‖)
        atTop (𝓝 0) := by
  intro β βN
  let x := gbbReducedSolution f G hf hG β x₀
  have hG_cont : Continuous fun t : Icc (0 : ℝ) T ↦ |G (x t.1) (x t.1)| :=
    (hG.continuous.comp ((continuous_gbbReducedSolution f G hf hG β x₀).comp
      continuous_subtype_val |>.prodMk
      ((continuous_gbbReducedSolution f G hf hG β x₀).comp continuous_subtype_val))).abs
  obtain ⟨C₁, hC₁⟩ := (isCompact_univ.image hG_cont).bddAbove
  have hGbd : ∀ t ∈ Icc (0 : ℝ) T, |G (x t) (x t)| ≤ C₁ := fun t ht ↦
    hC₁ ⟨⟨t, ht⟩, Set.mem_univ _, rfl⟩
  let B : ℕ → ℝ := fun N ↦
    (|x₀N N - x₀| + C₁ * |βN N - β| * T) * Real.exp ((Lf + 2 * LG) * T)
  have hB_bound : ∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
      |gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 - x t.1| ≤ B N := fun N t ↦ by
    have hgr := lemma_2_gbb_gronwall_bound f G hf hG hT (βN N) β (x₀N N) x₀
      (gbbReducedSolution f G hf hG (βN N) (x₀N N)) x
      (isGBBReducedSolution_gbbReducedSolution f G hf hG (βN N) (x₀N N))
      (isGBBReducedSolution_gbbReducedSolution f G hf hG β x₀) hGbd t.1 t.2
    have hβN : |βN N| ≤ 1 := abs_gbbDiscreteOp_weightedDegree_le_one W (N + 1)
    have hexp : Real.exp ((Lf + 2 * |βN N| * LG) * T) ≤ Real.exp ((Lf + 2 * LG) * T) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hT)
      have hLG : 0 ≤ LG := hG.nonneg
      have hmul : |βN N| * LG ≤ LG := mul_le_of_le_one_left hLG hβN
      linarith
    have hpref_nn : 0 ≤ |x₀N N - x₀| + C₁ * |βN N - β| * T := by
      have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hGbd 0 ⟨le_rfl, hT⟩)
      positivity
    exact hgr.trans (mul_le_mul_of_nonneg_left hexp hpref_nn)
  have hβ_tendsto : Filter.Tendsto (fun N : ℕ ↦ |βN N - β|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      tendsto_iff_norm_sub_tendsto_zero.mp (remark_1_beta_eff_convergence W hW_pos)
  have hB_tendsto : Filter.Tendsto B atTop (𝓝 0) := by
    have h0 : (0 + C₁ * 0 * T) * Real.exp ((Lf + 2 * LG) * T) = 0 := by simp
    simpa only [h0] using
      ((hx₀.add ((hβ_tendsto.const_mul C₁).mul_const T)).mul_const
        (Real.exp ((Lf + 2 * LG) * T)))
  have htend_scalar : Filter.Tendsto
      (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
        |gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 - x t.1|)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tendsto
      (fun N ↦ le_ciSup_of_le ⟨B N, Set.forall_mem_range.mpr (hB_bound N)⟩
        ⟨0, le_rfl, hT⟩ (abs_nonneg _))
      fun N ↦ Real.iSup_le (hB_bound N) ((abs_nonneg _).trans (hB_bound N ⟨0, le_rfl, hT⟩))
  refine ⟨htend_scalar, ?_⟩
  have h_l2_eq : ∀ N : ℕ,
      (⨆ t : Icc (0 : ℝ) T,
        ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T))
          (gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 -
            gbbReducedSolution f G hf hG β x₀ t.1)‖) =
      (⨆ t : Icc (0 : ℝ) T,
        |gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 -
          gbbReducedSolution f G hf hG β x₀ t.1|) * Real.sqrt T := by
    intro N
    simp_rw [norm_lpConst_Icc_eq hT, ← Real.iSup_mul_of_nonneg (Real.sqrt_nonneg T)]
  simp_rw [h_l2_eq]
  simpa only [zero_mul] using htend_scalar.mul_const (Real.sqrt T)

/-- Lemma 2 (`\label{lemma_2}`, `\eqref{eq:1-dimen_ini}`–`\eqref{eq:1-dimen_cgs}`, Section 4.1
and Appendix C): for any fixed $T > 0$ and $\int_{I^2} W > 0$, $L^2([0, T])$ convergence of the
initial values implies both scalar uniform convergence on $[0, T]$ and $L^2([0, T])$ convergence
of the 1D reduced GBB solution `gbbReducedSolution`. -/
theorem lemma_2_gbb_convergence (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I))
    (hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    (x₀ : ℝ) (x₀N : ℕ → ℝ)
    (hx₀ : Filter.Tendsto
      (fun N : ℕ ↦ ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T)) (x₀N N - x₀)‖)
      atTop (𝓝 0)) :
    let β : ℝ := gbbOp W (graphonWeightedDegreeLp W)
    let βN : ℕ → ℝ := fun N ↦
      gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
        (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)))
    Filter.Tendsto
        (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
          |gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 -
            gbbReducedSolution f G hf hG β x₀ t.1|)
        atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
          ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T))
            (gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 -
              gbbReducedSolution f G hf hG β x₀ t.1)‖)
        atTop (𝓝 0) := by
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hx₀_scalar : Filter.Tendsto (fun N : ℕ ↦ |x₀N N - x₀|) atTop (𝓝 0) := by
    have hrew : (fun N : ℕ ↦ |x₀N N - x₀|) =
        fun N : ℕ ↦
          ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T)) (x₀N N - x₀)‖ / Real.sqrt T := by
      funext N
      rw [norm_lpConst_Icc_eq hT.le, mul_div_cancel_right₀ _ hsqrt_pos.ne']
    rw [hrew]
    simpa only [zero_div] using hx₀.div_const (Real.sqrt T)
  exact lemma_2_gbb_convergence_scalar f G hf hG hT.le W hW_pos x₀ x₀N hx₀_scalar

end Lemma2

/-! ### 5. End-to-End Joint Non-Vacuity Witnesses -/

section EndToEndWitnesses

/-- End-to-end joint non-vacuity witness on the Wilson–Cowan model (`wilsonCowanSelf`,
`wilsonCowanCoupling 1 3 1`) and the two-community modular graphon ($\gamma = 1/3$,
$p_{\mathrm{in}} = 1/5$, $p_{\mathrm{out}} = 1/100$), simultaneously instantiating
v2 Theorem 1, Theorem 2, Definition 1
(`isWeakSolution_of_isGraphonSolution`), Theorem 3 (`theorem_4_galerkin_equiv`), Theorem 5
(`theorem_5_dim_red_convergence_cellAvg`), Remark 4 (`remark_1_beta_eff_convergence`), and
Lemma 2 (`lemma_2_gbb_convergence`) with non-constant initial data $0$ on $[0, 1/2)$ and $8$
on $[1/2, 1]$. -/
theorem witness_wilsonCowan_modularGraphon_pipeline :
    let f := wilsonCowanSelf
    let G := wilsonCowanCoupling 1 3 1
    let hf := isSelfLipschitz_wilsonCowanSelf
    let hG : IsCouplingLipschitz G (1 / 4) := by
      have h := isCouplingLipschitz_wilsonCowanCoupling 1 3 1
      have hnum : |(1 : ℝ)| * |1| / 4 = 1 / 4 := by norm_num
      rwa [hnum] at h
    let W := modularGraphon (1 / 3) ⟨1 / 5, by norm_num, by norm_num⟩
      ⟨1 / 100, by norm_num, by norm_num⟩
    let g₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 8
    let gInf : Lp ℝ ∞ (volume : Measure I) := stepFunLp ∞ g₀
    let g2 : Lp ℝ 2 (volume : Measure I) := lpTopToTwo gInf
    let x2 : ℝ → Lp ℝ 2 (volume : Measure I) := graphonSolution f G hf hG W 2 g2
    let xInf : ℝ → Lp ℝ ∞ (volume : Measure I) := graphonSolution f G hf hG W ∞ gInf
    let x₀ : ℝ := gbbOp W g2
    let x₀N : ℕ → ℝ := fun N ↦
      gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
        (cellAvgStep (N + 1) g2)
    let β : ℝ := gbbOp W (graphonWeightedDegreeLp W)
    let βN : ℕ → ℝ := fun N ↦
      gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
        (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)))
    let xN2 : ℝ → Fin 2 → ℝ :=
      finiteNetworkSolution f G hf hG
        (fun i j ↦ (inducedBlockMatrix W 2 i j : ℝ))
        (fun i j ↦ (inducedBlockMatrix W 2 i j).2) (cellAvgStep 2 g2)
    IsGraphonAEContinuous W ∧
      (0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) ∧
      MemLp (Function.uncurry ⇑W) (ENNReal.ofReal 2) ((volume : Measure I).prod volume) ∧
      (IsGraphonSolution f G hf hG W 2 g2 x2 ∧ ContDiff ℝ 1 x2) ∧
      (IsGraphonSolution f G hf hG W ∞ gInf xInf ∧ ContDiff ℝ 1 xInf ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖xInf t‖ ≤ Real.exp ((1 + 2 * (1 / 4 : ℝ)) * 1) * ‖gInf‖ +
            (|f 0| + |G 0 0|) * 1 * Real.exp ((1 + 2 * (1 / 4 : ℝ)) * 1)) ∧
      (∃ u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I))) 0 1,
        IsWeakSolution f G hf hG W one_pos g2 u ∧
          TauCeti.EvolutionSpace.value u =ᵐ[volume.restrict (Ioo 0 1)] x2 ∧
          ∀ t : Icc (0 : ℝ) 1, TauCeti.EvolutionSpace.toContinuousMap one_pos u t = x2 t.1) ∧
      ((stepFunLp 2 (xN2 0) = cellAvgStepLp 2 g2 ∧
          ∃ xN_deriv : ℝ → Fin 2 → ℝ, ∀ t : ℝ,
            HasDerivAt (fun s ↦ stepFunLp 2 (xN2 s)) (stepFunLp 2 (xN_deriv t)) t ∧
              ∀ i : Fin 2,
                inner ℝ
                  (stepFunLp 2 (xN_deriv t) - graphonRHSLp f G hf hG W 2 (stepFunLp 2 (xN2 t)))
                  (stepFunLp 2 (Pi.single i (1 : ℝ))) = 0) ∧
        IsFiniteNetworkSolution f G (fun i j ↦ (inducedBlockMatrix W 2 i j : ℝ))
          (cellAvgStep 2 g2) xN2) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) 1,
          ‖stepFunLp 2
              (finiteNetworkSolution f G hf hG
                (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
                (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2)
                (cellAvgStep (N + 1) g2) t.1) -
            x2 t.1‖)
        atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) 1,
          |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
              (finiteNetworkSolution f G hf hG
                (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
                (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2)
                (cellAvgStep (N + 1) g2) t.1) -
            gbbOp W (x2 t.1)|)
        atTop (𝓝 0) ∧
      Filter.Tendsto βN atTop (𝓝 β) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) 1,
          |gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 -
            gbbReducedSolution f G hf hG β x₀ t.1|)
        atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) 1,
          ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) 1))
            (gbbReducedSolution f G hf hG (βN N) (x₀N N) t.1 -
              gbbReducedSolution f G hf hG β x₀ t.1)‖)
        atTop (𝓝 0) := by
  intro f G hf hG W g₀ gInf g2 x2 xInf x₀ x₀N β βN xN2
  have hW_ae : IsGraphonAEContinuous W := isGraphonAEContinuous_modularGraphon _ _ _
  have hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) :=
    integral_modularGraphon_pos (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have ht1 := theorem_1_exists_unique_lq f G hf hG W 2
  have ht1c := theorem_1_exists_unique_conj f G hf hG W (p := 2) le_rfl
  have ht2 := theorem_2_exists_unique_C1 f G hf hG W
  have hx2_sol : IsGraphonSolution f G hf hG W 2 g2 x2 :=
    isGraphonSolution_graphonSolution f G hf hG W 2 g2
  have hxInf_sol : IsGraphonSolution f G hf hG W ∞ gInf xInf :=
    isGraphonSolution_graphonSolution f G hf hG W ∞ gInf
  have hxN2_sol : IsFiniteNetworkSolution f G (fun i j ↦ (inducedBlockMatrix W 2 i j : ℝ))
      (cellAvgStep 2 g2) xN2 :=
    isFiniteNetworkSolution_finiteNetworkSolution f G hf hG _ _ (cellAvgStep 2 g2)
  have hxN2_gal := (theorem_4_galerkin_equiv f G hf hG W g2 xN2).mpr hxN2_sol
  have hx₀_tendsto : Filter.Tendsto (fun N : ℕ ↦ |x₀N N - x₀|) atTop (𝓝 0) := by
    let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
    let D : ℝ := ∫ p : I × I, W p.1 p.2 ∂μ₂
    have hcell_tend := tendsto_cellAvgStepLp_L2 g2
    rw [tendsto_iff_norm_sub_tendsto_zero] at hcell_tend
    have hS₂_tend : Filter.Tendsto
        (fun N : ℕ ↦
          Real.sqrt (∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂))
        atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp (inducedStepGraphon_tendsto_L2 W)
      rwa [Real.sqrt_zero] at hc
    have hB_tend : Filter.Tendsto
        (fun N : ℕ ↦
          (‖stepFunLp 2 (cellAvgStep (N + 1) g2) - g2‖ * 1 +
            ‖g2‖ * Real.sqrt
              (∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂)) / D)
        atTop (𝓝 0) := by
      have h0 : (0 * 1 + ‖g2‖ * 0) / D = 0 := by simp
      simpa only [h0, cellAvgStepLp_def] using
        (((hcell_tend.mul_const 1).add (hS₂_tend.const_mul ‖g2‖)).div_const D)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tend
      (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    dsimp only [x₀N, x₀]
    rw [gbbDiscreteOp_eq_gbbOp]
    have hcs := abs_gbbOp_step_sub_gbbOp_le W hW_pos (N + 1)
      (stepFunLp 2 (cellAvgStep (N + 1) g2)) g2
    have hW_le := sqrt_integral_graphon_sq_le_one (inducedStepGraphon W (N + 1))
    refine hcs.trans (div_le_div_of_nonneg_right ?_ hW_pos.le)
    gcongr
  have hx₀_l2 : Filter.Tendsto
      (fun N : ℕ ↦ ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) 1)) (x₀N N - x₀)‖)
      atTop (𝓝 0) := by
    simp_rw [norm_lpConst_Icc_eq zero_le_one, Real.sqrt_one, mul_one]
    exact hx₀_tendsto
  have hL2 := lemma_2_gbb_convergence f G hf hG one_pos W hW_pos x₀ x₀N hx₀_l2
  refine ⟨hW_ae, hW_pos, ht1c.1, ⟨hx2_sol, ht1.2.1 g2 x2 hx2_sol⟩,
    ⟨hxInf_sol, ht2.2.2 gInf xInf hxInf_sol,
      theorem_2_global_gronwall_bound f G hf hG one_pos W gInf xInf hxInf_sol⟩,
    isWeakSolution_of_isGraphonSolution f G hf hG W one_pos g2 x2 hx2_sol,
    ⟨hxN2_gal, hxN2_sol⟩,
    theorem_3_convergence_cellAvg f G hf hG one_pos W gInf,
    theorem_5_dim_red_convergence_cellAvg f G hf hG zero_le_one W hW_pos gInf,
    remark_1_beta_eff_convergence W hW_pos,
    hL2.1, hL2.2⟩

private lemma abs_wilsonCowan_secondDeriv_le (t : ℝ) :
    |Real.exp (3 - t) * (Real.exp (3 - t) - 1) / (1 + Real.exp (3 - t)) ^ 3| ≤ 1 / 4 := by
  let e : ℝ := Real.exp (3 - t)
  have he_pos : 0 < e := Real.exp_pos _
  have hden_pos : 0 < (1 + e) ^ 3 := by positivity
  have h1 : e / (1 + e) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (1 - e)]
  have h2 : |e - 1| / (1 + e) ≤ 1 := by
    rw [div_le_one (by positivity), abs_le]
    constructor <;> linarith
  have hrew : |e * (e - 1) / (1 + e) ^ 3| = (e / (1 + e) ^ 2) * (|e - 1| / (1 + e)) := by
    rw [abs_div, abs_mul, abs_of_pos he_pos, abs_of_pos hden_pos]
    have h1e : 1 + e ≠ 0 := by positivity
    field_simp [h1e]
  rw [hrew]
  calc (e / (1 + e) ^ 2) * (|e - 1| / (1 + e))
      ≤ (1 / 4) * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = 1 / 4 := mul_one _

/-- End-to-end joint non-vacuity witness for Appendix D (`spectral_taylor_decomposition`,
`spectral_taylor_remainder_bound`, and `spectral_taylor_remainder_bound_of_bounded`) together with
Theorem 5, Remark 4, and Lemma 2 on `wilsonCowanSelf`, `wilsonCowanCoupling 1 3 1`, and the
Erdős–Rényi graphon `erGraphon ⟨1 / 10, ...⟩` at the non-constant state
$u = 8 \cdot \mathbf{1}_{[1/2, 1]}$. -/
theorem witness_wilsonCowan_erGraphon_spectral :
    let f := wilsonCowanSelf
    let G := wilsonCowanCoupling 1 3 1
    let hf := isSelfLipschitz_wilsonCowanSelf
    let hG : IsCouplingLipschitz G (1 / 4) := by
      have h := isCouplingLipschitz_wilsonCowanCoupling 1 3 1
      have hnum : |(1 : ℝ)| * |1| / 4 = 1 / 4 := by norm_num
      rwa [hnum] at h
    let W := erGraphon ⟨1 / 10, by norm_num, by norm_num⟩
    let α : ℝ := 1 / 10
    let a : I → ℝ := fun _ ↦ 1
    let u₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 8
    let u : Lp ℝ 2 (volume : Measure I) := stepFunLp 2 u₀
    let R : ℝ := spectralOp a u
    let J₂ : ℝ := Real.exp (3 - R) / (1 + Real.exp (3 - R)) ^ 2
    IsGraphonAEContinuous W ∧
      (0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I))) ∧
      IsGraphonEigenpair W α a ∧
      (∀ᵐ y : I ∂volume, graphonWeightedDegree W y = α) ∧
      MemLp (u : I → ℝ) 4 (volume : Measure I) ∧
      R = 4 ∧
      (∫ y : I, a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y')) =
        (f R + α * G R R) +
          0 * (∫ y : I, a y * (graphonWeightedDegree W y - α) * u y) +
          (∫ y : I, a y * (f (u y) - (f R + (-1 : ℝ) * (u y - R)))) +
          (∫ p : I × I, a p.1 * W p.1 p.2 *
            (G (u p.1) (u p.2) - (G R R + 0 * (u p.1 - R) + J₂ * (u p.2 - R)))
            ∂((volume : Measure I).prod (volume : Measure I)))) ∧
      |(∫ y : I, a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) -
          (f R + α * G R R)| ≤
        0 * (∫ y : I, |a y| * (u y - R) ^ 2) +
          (1 / 4 : ℝ) * (∫ p : I × I, |a p.1| * W p.1 p.2 *
            ((u p.1 - R) ^ 2 + (u p.2 - R) ^ 2)
            ∂((volume : Measure I).prod (volume : Measure I))) ∧
      |(∫ y : I, a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) -
          (f R + α * G R R)| ≤
        (0 + 2 * (1 / 4 : ℝ)) * 1 *
          ‖u - Lp.const 2 (volume : Measure I) R‖ ^ 2 ∧
      Filter.Tendsto
        (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) 1,
          |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
              (finiteNetworkSolution f G hf hG
                (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
                (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2)
                (cellAvgStep (N + 1) (lpTopToTwo (stepFunLp ∞ u₀))) t.1) -
            gbbOp W (graphonSolution f G hf hG W 2 (lpTopToTwo (stepFunLp ∞ u₀)) t.1)|)
        atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
            (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))))
        atTop (𝓝 (gbbOp W (graphonWeightedDegreeLp W))) := by
  intro f G hf hG W α a u₀ u R J₂
  have hW_ae : IsGraphonAEContinuous W := isGraphonAEContinuous_erGraphon _
  have hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) :=
    integral_erGraphon_pos (by norm_num)
  have hEig : IsGraphonEigenpair W α a :=
    isGraphonEigenpair_erGraphon ⟨1 / 10, by norm_num, by norm_num⟩
  have ha_mem : MemLp a 2 (volume : Measure I) := memLp_const (1 : ℝ)
  have hreg : ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = α :=
    ae_of_all _ fun y ↦ by
      rw [graphonWeightedDegree_def]
      simp [W, α]
  have hu4 : MemLp (u : I → ℝ) 4 (volume : Measure I) := by
    refine MemLp.of_bound (Lp.aestronglyMeasurable u) 8 ?_
    filter_upwards [coeFn_stepFunLp 2 u₀] with y hy
    rw [hy, Real.norm_eq_abs, stepFun_apply]
    generalize cellFin 2 y = i
    fin_cases i <;> norm_num [u₀]
  have hR_eq : R = 4 := by
    dsimp only [R, a, u]
    rw [spectralOp_def]
    have hcongr : (fun y : I ↦ (1 : ℝ) * (stepFunLp 2 u₀ : I → ℝ) y) =ᵐ[volume] stepFun u₀ := by
      filter_upwards [coeFn_stepFunLp 2 u₀] with y hy
      rw [hy, one_mul]
    rw [integral_congr_ae hcongr, integral_stepFun, Fin.sum_univ_two]
    norm_num [u₀]
  have hf_err : ∀ᵐ y : I ∂volume,
      |f (u y) - (f R + (-1 : ℝ) * (u y - R))| ≤ 0 * (u y - R) ^ 2 :=
    ae_of_all _ fun y ↦ by
      have hz : f (u y) - (f R + (-1 : ℝ) * (u y - R)) = 0 := by
        dsimp only [f]
        rw [wilsonCowanSelf_apply, wilsonCowanSelf_apply]
        ring
      rw [hz, abs_zero, zero_mul]
  let φ : ℝ → ℝ := fun t ↦ 1 / (1 + Real.exp (3 - t))
  let φ' : ℝ → ℝ := fun t ↦ Real.exp (3 - t) / (1 + Real.exp (3 - t)) ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 3 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (3 : ℝ)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (3 - s))
        (Real.exp (3 - t) * (-1)) t := by
      simpa using hlin.exp.const_add (1 : ℝ)
    have hq := (hasDerivAt_const t (1 : ℝ)).fun_div hden (by positivity)
    convert hq using 1
    dsimp only [φ']
    ring
  have hφ'_deriv : ∀ t : ℝ,
      HasDerivAt φ' (Real.exp (3 - t) * (Real.exp (3 - t) - 1) / (1 + Real.exp (3 - t)) ^ 3) t :=
    fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 3 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (3 : ℝ)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (3 - s)) (-Real.exp (3 - t)) t := by
        simpa using hlin.exp
      have hden1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (3 - s)) (-Real.exp (3 - t)) t := by
        simpa using hexp.const_add (1 : ℝ)
      have hden2 : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (3 - s)) ^ 2)
          (2 * (1 + Real.exp (3 - t)) ^ 1 * (-Real.exp (3 - t))) t :=
        hden1.pow 2
      have hq := hexp.fun_div hden2 (by positivity)
      convert hq using 1
      have hne : 1 + Real.exp (3 - t) ≠ 0 := by positivity
      field_simp [hne]
      ring
  have hφ'_lip : LipschitzWith (1 / 4 : ℝ≥0) φ' := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hφ'_deriv t).differentiableAt) fun t ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hφ'_deriv t).deriv, Real.norm_eq_abs]
    exact (abs_wilsonCowan_secondDeriv_le t).trans_eq (by norm_num)
  have hG_err : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |G (u p.1) (u p.2) - (G R R + 0 * (u p.1 - R) + J₂ * (u p.2 - R))| ≤
        (1 / 4 : ℝ) * ((u p.1 - R) ^ 2 + (u p.2 - R) ^ 2) := by
    refine ae_of_all _ fun p ↦ ?_
    let y : ℝ := u p.2
    have hrew : G (u p.1) (u p.2) - (G R R + 0 * (u p.1 - R) + J₂ * (u p.2 - R)) =
        φ y - (φ R + φ' R * (y - R)) := by
      simp [G, wilsonCowanCoupling_apply, φ, φ', J₂, y]
    rw [hrew]
    let ψ : ℝ → ℝ := fun t ↦ φ t - (φ R + φ' R * (t - R))
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (φ' t - φ' R) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ φ R + φ' R * (s - R)) (φ' R) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - R) 1 t := (hasDerivAt_id' t).sub_const R
        simpa using (h1.const_mul (φ' R)).const_add (φ R)
      exact (hφ_deriv t).sub hlin
    have hψR : ψ R = 0 := by simp [ψ]
    have hquad : |ψ y| ≤ (1 / 4 : ℝ) * (y - R) ^ 2 := by
      rcases lt_trichotomy y R with hlt | heq | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (φ' · - φ' R) hlt
          (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ hψ_deriv t)
        have hdiff_eq : ψ y = -(φ' c - φ' R) * (R - y) := by
          rw [hψR, zero_sub] at hslope
          have hne : R - y ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp [hne] at hslope
          linarith
        have hc_dist : |c - R| ≤ |y - R| := by
          rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hlt)]
          linarith [hc.1]
        have hφ'_dist : |φ' c - φ' R| ≤ (1 / 4 : ℝ) * |c - R| := by
          have hd := hφ'_lip.dist_le_mul c R
          rw [Real.dist_eq, Real.dist_eq] at hd
          exact hd.trans_eq (by norm_num)
        calc |ψ y| = |φ' c - φ' R| * |R - y| := by rw [hdiff_eq, abs_mul, abs_neg]
          _ = |φ' c - φ' R| * |y - R| := by rw [abs_sub_comm R y]
          _ ≤ ((1 / 4 : ℝ) * |c - R|) * |y - R| :=
            mul_le_mul_of_nonneg_right hφ'_dist (abs_nonneg _)
          _ ≤ ((1 / 4 : ℝ) * |y - R|) * |y - R| := by gcongr
          _ = (1 / 4 : ℝ) * (y - R) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      · simp [ψ, heq]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (φ' · - φ' R) hgt
          (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ hψ_deriv t)
        have hdiff_eq : ψ y = (φ' c - φ' R) * (y - R) := by
          rw [hψR, sub_zero] at hslope
          have hne : y - R ≠ 0 := sub_ne_zero.mpr hgt.ne'
          field_simp [hne] at hslope
          linarith
        have hc_dist : |c - R| ≤ |y - R| := by
          rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hgt)]
          linarith [hc.2]
        have hφ'_dist : |φ' c - φ' R| ≤ (1 / 4 : ℝ) * |c - R| := by
          have hd := hφ'_lip.dist_le_mul c R
          rw [Real.dist_eq, Real.dist_eq] at hd
          exact hd.trans_eq (by norm_num)
        calc |ψ y| = |φ' c - φ' R| * |y - R| := by rw [hdiff_eq, abs_mul]
          _ ≤ ((1 / 4 : ℝ) * |c - R|) * |y - R| :=
            mul_le_mul_of_nonneg_right hφ'_dist (abs_nonneg _)
          _ ≤ ((1 / 4 : ℝ) * |y - R|) * |y - R| := by gcongr
          _ = (1 / 4 : ℝ) * (y - R) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    have hle_sum : (y - R) ^ 2 ≤ (u p.1 - R) ^ 2 + (u p.2 - R) ^ 2 :=
      le_add_of_nonneg_left (sq_nonneg _)
    exact hquad.trans (mul_le_mul_of_nonneg_left hle_sum (by norm_num))
  have ha_bd : ∀ᵐ y : I ∂volume, |a y| ≤ 1 := ae_of_all _ fun _ ↦ by simp [a]
  refine ⟨hW_ae, hW_pos, hEig, hreg, hu4, hR_eq,
    spectral_taylor_decomposition hf hG hEig ha_mem u (-1) 0 J₂,
    spectral_taylor_remainder_bound hf hG hEig ha_mem hreg u hu4 hf_err hG_err,
    spectral_taylor_remainder_bound_of_bounded hf hG hEig ha_mem hreg ha_bd u
      le_rfl (by norm_num) hf_err hG_err,
    theorem_5_dim_red_convergence_cellAvg f G hf hG zero_le_one W hW_pos (stepFunLp ∞ u₀),
    remark_1_beta_eff_convergence W hW_pos⟩

end EndToEndWitnesses

end Papers.arxiv_2503_17268
