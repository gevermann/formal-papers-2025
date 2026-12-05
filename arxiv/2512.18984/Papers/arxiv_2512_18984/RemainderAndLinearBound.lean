module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.ProblemFormulation
public import PaperLib.Analysis.Convex.HessianTaylor
public import PaperLib.Analysis.ODE.LogarithmicNorm

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Taylor Remainders, Linear Error Bound, and Safe State-Space Radius

Formalizes the non-autonomous linearization remainder analysis, Lemma 1 (linear error bound for
$L^1$ / piecewise-continuous generators), and Lemma 2 (safe state-space radius) from
`arXiv:2512.18984v1` (Section 4.3.1, Section 4.3.2, and Appendix A):

* **Non-autonomous Taylor remainder & tube bound**: `fullTaylorRemainder`, reduction to
  `Convex.taylorRemainder` for time-varying control-affine dynamics `fNat t ξ + B t u`
  (`fullTaylorRemainder_controlAffine_eq`), and the quadratic bound `(H / 2) * ‖ξErr‖ ^ 2` under
  a uniform $C^2$ Hessian bound on `Metric.closedBall ξRef ρ` (`norm_taylorRemainder_le_of_tube`).
* **Piecewise-continuous & $L^1$ linear error bound (`lem:lemma_1`)**: operator norm bound
  `norm_linearPropagator_le_exp` for `ODE.l1LinearPropagator`, `[a, b]`-local Duhamel variation
  of constants (`duhamel_eq_on_Icc`, `duhamel_eq_on_Icc_init`) for $L^1$ / piecewise-continuous
  generators, and both the sharp shifted bound `norm_linearError_le_shifted` and its unshifted
  `[0, 1]` consequence `norm_linearError_le`.
* **Safe state-space radius (`lem:lemma_2`) and saturation ratio (`eq:rsat_def`)**: `safeRadiusHat`,
  `safeRadius`, `saturationRatio`, proof that `safeRadiusHat < fmin / α` for `α > 0, ε ∈ (0, 1)`
  (`safeRadiusHat_lt_div`), the quadratic equation `safeRadius_quad_eq`, and the non-autonomous
  relative-error guarantees `norm_taylorRemainder_le_eps_linear_of_safeRadius_at` and
  `norm_taylorRemainder_le_eps_linear_of_safeRadius`.

## Main declarations

* `Papers.arxiv_2512_18984.fullTaylorRemainder`,
  `Papers.arxiv_2512_18984.fullTaylorRemainder_controlAffine_eq`,
  `Papers.arxiv_2512_18984.norm_taylorRemainder_le_of_tube`.
* `Papers.arxiv_2512_18984.IsPiecewiseContinuousOn.clm_apply`,
  `Papers.arxiv_2512_18984.IsPiecewiseContinuousOn.aestronglyMeasurable_of_Icc`,
  `Papers.arxiv_2512_18984.IsPiecewiseContinuousOn.intervalIntegrable_of_norm_le`,
  `Papers.arxiv_2512_18984.continuousOn_l1LinearPropagator_right`.
* `Papers.arxiv_2512_18984.linearErrorBound`,
  `Papers.arxiv_2512_18984.norm_linearPropagator_le_exp`,
  `Papers.arxiv_2512_18984.duhamel_eq_on_Icc_init`,
  `Papers.arxiv_2512_18984.duhamel_eq_on_Icc`,
  `Papers.arxiv_2512_18984.norm_linearError_le_shifted`,
  `Papers.arxiv_2512_18984.norm_linearError_le`,
  `Papers.arxiv_2512_18984.lemma1_unshifted_integral_counterexample`.
* `Papers.arxiv_2512_18984.abs_norm_sub_norm_le_add`,
  `Papers.arxiv_2512_18984.safeRadiusHat`,
  `Papers.arxiv_2512_18984.safeRadius`,
  `Papers.arxiv_2512_18984.saturationRatio`,
  `Papers.arxiv_2512_18984.safeRadiusHat_pos`,
  `Papers.arxiv_2512_18984.safeRadiusHat_lt_div`,
  `Papers.arxiv_2512_18984.safeRadius_eq_hat`,
  `Papers.arxiv_2512_18984.safeRadius_pos`,
  `Papers.arxiv_2512_18984.safeRadius_quad_eq`,
  `Papers.arxiv_2512_18984.saturationRatio_pos_lt_one`,
  `Papers.arxiv_2512_18984.norm_taylorRemainder_le_eps_linear_of_safeRadius_at`,
  `Papers.arxiv_2512_18984.norm_taylorRemainder_le_eps_linear_of_safeRadius`,
  `Papers.arxiv_2512_18984.lemma2_without_control_effectiveness_counterexample`.

## Source correspondence

* `sections/theoretical_results.tex`: Eq. `eq:dynamics`–`eq:jacobians`, Assumptions `(A1)`–`(A4)`,
  Lemma `lem:lemma_1`, Lemma `lem:lemma_2`.
* `sections/experimental_results.tex`: Eq. `eq:delta_min_decomposition`–`eq:rsat_def`.
* `sections/appendix.tex`: Appendix `app:taylor_expansion` (Eq. `eq:remainder_bound`),
  Appendix `app:reverse_triangle_inequality` (Eq. `eq:reverse_triangle_inequality`).

## Formalization Notes

See `README.md#formalization-notes` (Erratum 2): Lemma `lem:lemma_2` requires an explicit
lower bound `0 < fmin ≤ ‖B t (uErr t)‖` (not implied by `(A2)`), and Eq. `eq:remainder_bound`
requires the uniform Hessian bound `H` on the closed tube `closedBall (ξRef t) ρ` with `δ ≤ ρ`
and input-affine forcing `fTil t ξ u = fNat t ξ + B t u`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section TaylorRemainder

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Non-autonomous second-order Taylor remainder `r(t, ξErr)` of `fTil : ℝ → E → U → E` about
`(ξRef, uRef)` along increments `(ξErr, uErr)` (`eq:dynamics`–`eq:jacobians`). -/
noncomputable def fullTaylorRemainder (fTil : ℝ → E → U → E) (t : ℝ) (ξRef : E) (uRef : U)
    (ξErr : E) (uErr : U) : E :=
  fTil t (ξRef + ξErr) (uRef + uErr) - fTil t ξRef uRef -
    fderiv ℝ (fun ξ ↦ fTil t ξ uRef) ξRef ξErr -
    fderiv ℝ (fun u ↦ fTil t ξRef u) uRef uErr

/-- Definitional characterization of `fullTaylorRemainder`. -/
theorem fullTaylorRemainder_def (fTil : ℝ → E → U → E) (t : ℝ) (ξRef : E) (uRef : U)
    (ξErr : E) (uErr : U) :
    fullTaylorRemainder fTil t ξRef uRef ξErr uErr =
      fTil t (ξRef + ξErr) (uRef + uErr) - fTil t ξRef uRef -
        fderiv ℝ (fun ξ ↦ fTil t ξ uRef) ξRef ξErr -
        fderiv ℝ (fun u ↦ fTil t ξRef u) uRef uErr :=
  rfl

/-- For non-autonomous control-affine dynamics `fTil s ξ u = fNat s ξ + B s u` with continuous
linear `B t : U →L[ℝ] E`, the full `(ξ, u)` remainder at time `t` reduces identically to
`Convex.taylorRemainder (fNat t) (ξRef + ξErr) ξRef`. -/
theorem fullTaylorRemainder_controlAffine_eq {fNat : ℝ → E → E} (B : ℝ → U →L[ℝ] E) (t : ℝ)
    {ξRef : E} (hf : DifferentiableAt ℝ (fNat t) ξRef) (uRef : U) (ξErr : E) (uErr : U) :
    fullTaylorRemainder (fun s ξ u ↦ fNat s ξ + B s u) t ξRef uRef ξErr uErr =
      Convex.taylorRemainder (fNat t) (ξRef + ξErr) ξRef := by
  have hξ : HasFDerivAt (fun ξ ↦ fNat t ξ + B t uRef) (fderiv ℝ (fNat t) ξRef) ξRef :=
    hf.hasFDerivAt.add_const (B t uRef)
  have hu : HasFDerivAt (fun u ↦ fNat t ξRef + B t u) (B t) uRef :=
    (B t).hasFDerivAt.const_add (fNat t ξRef)
  rw [fullTaylorRemainder_def, hξ.fderiv, hu.fderiv, Convex.taylorRemainder_def]
  simp only [add_sub_cancel_left, map_add]
  abel

/-- Tube Hessian bound (`eq:remainder_bound`): if `fNat t` is `C²` on an open set `Uopen`
containing `Metric.closedBall ξRef ρ` (`0 ≤ ρ`) and `‖D² (fNat t) z‖ ≤ H` throughout
`Metric.closedBall ξRef ρ`, then for every deviation `ξErr` with `‖ξErr‖ ≤ ρ`,
`‖Convex.taylorRemainder (fNat t) (ξRef + ξErr) ξRef‖ ≤ (H / 2) * ‖ξErr‖ ^ 2`. -/
theorem norm_taylorRemainder_le_of_tube [CompleteSpace E] {fNat : ℝ → E → E} {Uopen : Set E}
    (hU : IsOpen Uopen) {t : ℝ} (hf : ContDiffOn ℝ 2 (fNat t) Uopen) {ξRef : E} {ρ H : ℝ}
    (hρ : 0 ≤ ρ) (hsub : Metric.closedBall ξRef ρ ⊆ Uopen)
    (hH : ∀ z ∈ Metric.closedBall ξRef ρ, ‖fderiv ℝ (fderiv ℝ (fNat t)) z‖ ≤ H)
    {ξErr : E} (hξ : ‖ξErr‖ ≤ ρ) :
    ‖Convex.taylorRemainder (fNat t) (ξRef + ξErr) ξRef‖ ≤ (H / 2) * ‖ξErr‖ ^ 2 := by
  have hx : ξRef + ξErr ∈ Metric.closedBall ξRef ρ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
  have hy : ξRef ∈ Metric.closedBall ξRef ρ := Metric.mem_closedBall_self hρ
  simpa using Convex.norm_taylorRemainder_le_of_convex hU hf (convex_closedBall ξRef ρ)
    hsub hH hx hy

end TaylorRemainder

section PiecewiseContinuousHelpers

/-- Composition of a piecewise-continuous operator family with a piecewise-continuous argument is
piecewise continuous on `S`. -/
theorem IsPiecewiseContinuousOn.clm_apply {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {B : ℝ → U →L[ℝ] E} {u : ℝ → U} {S : Set ℝ}
    (hB : IsPiecewiseContinuousOn B S) (hu : IsPiecewiseContinuousOn u S) :
    IsPiecewiseContinuousOn (fun t ↦ B t (u t)) S := by
  classical
  obtain ⟨FB, hFB⟩ := hB
  obtain ⟨Fu, hFu⟩ := hu
  refine ⟨FB ∪ Fu, ContinuousOn.clm_apply ?_ ?_⟩
  · exact hFB.mono fun t ht ↦ ⟨ht.1, fun hmem ↦ ht.2 (Finset.mem_coe.mpr
      (Finset.mem_union_left Fu (Finset.mem_coe.mp hmem)))⟩
  · exact hFu.mono fun t ht ↦ ⟨ht.1, fun hmem ↦ ht.2 (Finset.mem_coe.mpr
      (Finset.mem_union_right FB (Finset.mem_coe.mp hmem)))⟩

/-- Any piecewise-continuous function on `[a, b]` into a pseudo-metrizable space is
a.e. strongly measurable on `volume.restrict (Icc a b)`. -/
theorem IsPiecewiseContinuousOn.aestronglyMeasurable_of_Icc {F : Type*}
    [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F] {u : ℝ → F} {a b : ℝ}
    (hu : IsPiecewiseContinuousOn u (Icc a b)) :
    AEStronglyMeasurable u (volume.restrict (Icc a b)) := by
  obtain ⟨K, hK⟩ := hu
  have hmeas : MeasurableSet (Icc a b \ (K : Set ℝ)) :=
    measurableSet_Icc.diff K.finite_toSet.measurableSet
  have hae : (Icc a b \ (K : Set ℝ) : Set ℝ) =ᵐ[volume] Icc a b := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, measure_mono_null
      (fun t ht ↦ by simp only [Set.mem_sdiff, not_and, not_not] at ht; exact ht.2 ht.1)
      (K.finite_toSet.measure_zero volume)⟩
    rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty]
  rw [← Measure.restrict_congr_set hae]
  exact hK.aestronglyMeasurable hmeas

/-- A bounded piecewise-continuous function on `[a, b]` is Bochner interval-integrable on `a..b`.
-/
theorem IsPiecewiseContinuousOn.intervalIntegrable_of_norm_le {F : Type*}
    [NormedAddCommGroup F] {u : ℝ → F} {a b M : ℝ} (hab : a ≤ b)
    (hu : IsPiecewiseContinuousOn u (Icc a b)) (hbd : ∀ t ∈ Icc a b, ‖u t‖ ≤ M) :
    IntervalIntegrable u volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
    (IsPiecewiseContinuousOn.aestronglyMeasurable_of_Icc hu) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hbd t ht

end PiecewiseContinuousHelpers

section LinearErrorBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Closed-form linear error norm envelope from Lemma 1: `(fmax / α) * (exp (α * t) - 1)` when
`0 < α`, and `fmax * t` when `α = 0`. -/
noncomputable def linearErrorBound (α fmax t : ℝ) : ℝ :=
  if 0 < α then (fmax / α) * (Real.exp (α * t) - 1) else fmax * t

/-- Definitional characterization of `linearErrorBound`. -/
theorem linearErrorBound_def (α fmax t : ℝ) :
    linearErrorBound α fmax t =
      if 0 < α then (fmax / α) * (Real.exp (α * t) - 1) else fmax * t :=
  rfl

omit [CompleteSpace E] in
private lemma intervalIntegrable_clm_apply {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L : ℝ → U →L[ℝ] E} {v : ℝ → U} {a b : ℝ} (hab : a ≤ b)
    (hL : ContinuousOn L (Icc a b)) (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s ↦ L s (v s)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hv ⊢
  refine (hv.norm.const_mul (max M 0)).mono' ?_ ?_
  · have hpair : AEStronglyMeasurable (fun s ↦ (L s, v s)) (volume.restrict (Icc a b)) :=
      AEStronglyMeasurable.prodMk (hL.aestronglyMeasurable measurableSet_Icc)
        hv.aestronglyMeasurable
    exact Continuous.comp_aestronglyMeasurable
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := U) (F := E)).continuous hpair
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((L s).le_opNorm (v s)).trans
      (mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

private lemma l1LinearPropagator_right_sub_eq {A : ℝ → E →L[ℝ] E} {a b s₀ r₁ r₂ : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b))
    (hs₀ : s₀ ∈ Icc a b) (hr₁ : r₁ ∈ Icc a b) (hr₂ : r₂ ∈ Icc a b) :
    ODE.l1LinearPropagator A s₀ r₁ - ODE.l1LinearPropagator A s₀ r₂ =
      ODE.l1LinearPropagator A s₀ r₁ ∘L
        (ODE.l1LinearPropagator A r₂ a - ODE.l1LinearPropagator A r₁ a) ∘L
        ODE.l1LinearPropagator A a r₂ := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have h1 : ODE.l1LinearPropagator A r₂ a ∘L ODE.l1LinearPropagator A a r₂ = 1 := by
    rw [ODE.l1LinearPropagator_comp hab hA hAnorm hr₂ ha hr₂, ODE.l1LinearPropagator_self]
  have h2 : ODE.l1LinearPropagator A s₀ r₁ ∘L ODE.l1LinearPropagator A r₁ a =
      ODE.l1LinearPropagator A s₀ a :=
    ODE.l1LinearPropagator_comp hab hA hAnorm ha hr₁ hs₀
  have h3 : ODE.l1LinearPropagator A s₀ a ∘L ODE.l1LinearPropagator A a r₂ =
      ODE.l1LinearPropagator A s₀ r₂ :=
    ODE.l1LinearPropagator_comp hab hA hAnorm hr₂ ha hs₀
  simp_rw [← ContinuousLinearMap.mul_def] at h1 h2 h3 ⊢
  rw [sub_mul, mul_sub, h1, mul_one, ← mul_assoc, h2, h3]

private lemma l1LinearPropagator_uniform_bound {A : ℝ → E →L[ℝ] E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖ODE.l1LinearPropagator A t s‖ ≤ M := by
  refine ⟨Real.exp (∫ τ in Icc a b, ‖A τ‖), (Real.exp_pos _).le, fun t ht s hs ↦ ?_⟩
  have hsub : uIcc s t ⊆ Icc a b := by
    rw [← uIcc_of_le hab]; exact uIcc_subset_uIcc (uIcc_of_le hab ▸ hs) (uIcc_of_le hab ▸ ht)
  refine (ODE.norm_l1LinearPropagator_le_exp_integral_norm
    (hA.mono_set hsub) (hAnorm.mono_set hsub)).trans (Real.exp_le_exp.mpr ?_)
  exact setIntegral_mono_set hAnorm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ hx ↦ hsub hx)

/-- Continuity of the second argument `s ↦ ODE.l1LinearPropagator A s₀ s` on `[a, b]` for
$L^1$-Carathéodory linear generators `A`. -/
theorem continuousOn_l1LinearPropagator_right {A : ℝ → E →L[ℝ] E} {a b s₀ : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hs₀ : s₀ ∈ Icc a b) :
    ContinuousOn (fun s ↦ ODE.l1LinearPropagator A s₀ s) (Icc a b) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hU_cont : ContinuousOn (fun r ↦ ODE.l1LinearPropagator A r a) (Icc a b) :=
    (ODE.absolutelyContinuousOnInterval_l1LinearPropagator hab hA hAnorm ha).continuousOn.mono
      (by rw [uIcc_of_le hab])
  obtain ⟨M, hM0, hM⟩ := l1LinearPropagator_uniform_bound hab hA hAnorm
  intro r₂ hr₂
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C : ℝ := M ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hU_cont r₂ hr₂) (ε / C)
    (div_pos hε hC_pos)
  refine ⟨δ, hδ_pos, fun r₁ hr₁ hr_dist ↦ ?_⟩
  rw [dist_eq_norm, l1LinearPropagator_right_sub_eq hab hA hAnorm hs₀ hr₁ hr₂]
  have h1 : ‖ODE.l1LinearPropagator A s₀ r₁‖ ≤ M := hM s₀ hs₀ r₁ hr₁
  have h2 : ‖ODE.l1LinearPropagator A a r₂‖ ≤ M := hM a ha r₂ hr₂
  have hU_lt : ‖ODE.l1LinearPropagator A r₂ a - ODE.l1LinearPropagator A r₁ a‖ < ε / C := by
    simpa only [dist_comm, dist_eq_norm] using hδ hr₁ hr_dist
  have hop : ‖ODE.l1LinearPropagator A s₀ r₁ ∘L
      (ODE.l1LinearPropagator A r₂ a - ODE.l1LinearPropagator A r₁ a) ∘L
      ODE.l1LinearPropagator A a r₂‖ ≤
      M * (‖ODE.l1LinearPropagator A r₂ a - ODE.l1LinearPropagator A r₁ a‖ * M) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul h1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (norm_nonneg _) hM0)
  calc
    ‖ODE.l1LinearPropagator A s₀ r₁ ∘L
        (ODE.l1LinearPropagator A r₂ a - ODE.l1LinearPropagator A r₁ a) ∘L
        ODE.l1LinearPropagator A a r₂‖
      ≤ M ^ 2 * ‖ODE.l1LinearPropagator A r₂ a - ODE.l1LinearPropagator A r₁ a‖ := by
          linarith
    _ ≤ C * ‖ODE.l1LinearPropagator A r₂ a - ODE.l1LinearPropagator A r₁ a‖ :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg M]) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hU_lt hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma absolutelyContinuousOnInterval_l1LinearPropagator_right {A : ℝ → E →L[ℝ] E}
    {a b s₀ : ℝ} (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hs₀ : s₀ ∈ Icc a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ ODE.l1LinearPropagator A s₀ s) a b := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hU_ac := ODE.absolutelyContinuousOnInterval_l1LinearPropagator hab hA hAnorm ha
  obtain ⟨M, hM0, hM⟩ := l1LinearPropagator_uniform_bound hab hA hAnorm
  have hlim := Filter.Tendsto.const_mul (M ^ 2) hU_ac
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hlim
  rw [eventually_inf_principal]
  filter_upwards with ⟨n, I⟩ hnI
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hr₁ : (I i).1 ∈ Icc a b := uIcc_of_le hab ▸ (hnI.1 i hi).1
  have hr₂ : (I i).2 ∈ Icc a b := uIcc_of_le hab ▸ (hnI.1 i hi).2
  rw [dist_eq_norm, l1LinearPropagator_right_sub_eq hab hA hAnorm hs₀ hr₁ hr₂]
  have hop : ‖ODE.l1LinearPropagator A s₀ (I i).1 ∘L
      (ODE.l1LinearPropagator A (I i).2 a - ODE.l1LinearPropagator A (I i).1 a) ∘L
      ODE.l1LinearPropagator A a (I i).2‖ ≤
      M * (‖ODE.l1LinearPropagator A (I i).2 a - ODE.l1LinearPropagator A (I i).1 a‖ * M) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hM s₀ hs₀ (I i).1 hr₁)
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hM a ha (I i).2 hr₂) (norm_nonneg _)))
        (norm_nonneg _) hM0)
  rw [dist_comm (ODE.l1LinearPropagator A (I i).1 a), dist_eq_norm]
  linarith

private lemma ae_hasDerivAt_l1LinearPropagator_right_left {A : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) :
    ∀ᵐ r ∂volume.restrict (Icc a b),
      HasDerivAt (fun s ↦ ODE.l1LinearPropagator A a s)
        (-(ODE.l1LinearPropagator A a r ∘L A r)) r := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  let U : ℝ → E →L[ℝ] E := fun r ↦ ODE.l1LinearPropagator A r a
  let Uinv : ℝ → E →L[ℝ] E := fun r ↦ ODE.l1LinearPropagator A a r
  have hUinv_cont : ContinuousOn Uinv (Icc a b) :=
    continuousOn_l1LinearPropagator_right hab hA hAnorm ha
  have hU_deriv := ODE.ae_hasDerivAt_l1LinearPropagator hab hA hAnorm ha
  have hne_ab : ∀ᵐ r : ℝ, r ≠ a ∧ r ≠ b := by
    rw [ae_iff, show {x : ℝ | ¬(x ≠ a ∧ x ≠ b)} = ({a, b} : Set ℝ) by ext x; simp; tauto]
    exact ((Set.finite_singleton b).insert a).measure_zero volume
  rw [ae_restrict_iff' measurableSet_Icc] at hU_deriv ⊢
  filter_upwards [hU_deriv, hne_ab] with r hUr hr_ab hr_mem
  have hr_Ioo : r ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hr_mem.1 hr_ab.1.symm, lt_of_le_of_ne hr_mem.2 hr_ab.2⟩
  have hUinv_at : ContinuousAt Uinv r := hUinv_cont.continuousAt (Icc_mem_nhds hr_Ioo.1 hr_Ioo.2)
  have hUr_d : HasDerivAt U (A r ∘L U r) r := hUr hr_mem
  have hslope_U : Tendsto (fun τ : ℝ ↦ (τ - r)⁻¹ • (U τ - U r)) (𝓝[≠] r) (𝓝 (A r ∘L U r)) :=
    (hasDerivAt_iff_tendsto_slope.mp hUr_d).congr (fun τ ↦ slope_def_module U r τ)
  simp_rw [← ContinuousLinearMap.mul_def] at hslope_U ⊢
  have hcomp_lim : Tendsto
      (fun τ : ℝ ↦ -(Uinv τ * (((τ - r)⁻¹ • (U τ - U r)) * Uinv r)))
      (𝓝[≠] r) (𝓝 (-(Uinv r * ((A r * U r) * Uinv r)))) := by
    have h1 : Tendsto Uinv (𝓝[≠] r) (𝓝 (Uinv r)) := hUinv_at.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun τ : ℝ ↦ ((τ - r)⁻¹ • (U τ - U r)) * Uinv r) (𝓝[≠] r)
        (𝓝 ((A r * U r) * Uinv r)) := hslope_U.mul_const (Uinv r)
    exact (h1.mul h2).neg
  have htarget : -(Uinv r * ((A r * U r) * Uinv r)) = -(Uinv r * A r) := by
    have hswap : U r * Uinv r = 1 := by
      simp_rw [ContinuousLinearMap.mul_def]
      rw [ODE.l1LinearPropagator_comp hab hA hAnorm hr_mem ha hr_mem, ODE.l1LinearPropagator_self]
    rw [mul_assoc (A r) (U r) (Uinv r), hswap, mul_one]
  have hev : (fun τ : ℝ ↦ -(Uinv τ * (((τ - r)⁻¹ • (U τ - U r)) * Uinv r))) =ᶠ[𝓝[≠] r]
      fun τ : ℝ ↦ slope Uinv r τ := by
    have hmem : Icc a b ∈ 𝓝[≠] r := nhdsWithin_le_nhds (Icc_mem_nhds hr_Ioo.1 hr_Ioo.2)
    filter_upwards [hmem] with τ hτ
    have hsub : Uinv τ - Uinv r = -(Uinv τ * ((U τ - U r) * Uinv r)) := by
      have h1 : Uinv τ * U τ = 1 := by
        simp_rw [ContinuousLinearMap.mul_def]
        rw [ODE.l1LinearPropagator_comp hab hA hAnorm ha hτ ha, ODE.l1LinearPropagator_self]
      have h2 : U r * Uinv r = 1 := by
        simp_rw [ContinuousLinearMap.mul_def]
        rw [ODE.l1LinearPropagator_comp hab hA hAnorm hr_mem ha hr_mem,
          ODE.l1LinearPropagator_self]
      rw [sub_mul, mul_sub, ← mul_assoc (Uinv τ), h1, one_mul, h2, mul_one, neg_sub]
    rw [slope_def_module, hsub, smul_neg, neg_inj, smul_mul_assoc, mul_smul_comm]
  rw [hasDerivAt_iff_tendsto_slope, ← htarget]
  exact hcomp_lim.congr' hev

omit [CompleteSpace E] in
private lemma absolutelyContinuousOnInterval_clm_apply {L : ℝ → E →L[ℝ] E} {w : ℝ → E}
    {a b : ℝ} (hL : AbsolutelyContinuousOnInterval L a b)
    (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun r ↦ L r (w r)) a b := by
  obtain ⟨CL, hCL⟩ := hL.exists_bound
  obtain ⟨Cw, hCw⟩ := hw.exists_bound
  have hlim := (Filter.Tendsto.const_mul CL hw).add (Filter.Tendsto.const_mul Cw hL)
  rw [mul_zero, mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hlim
  rw [eventually_inf_principal]
  filter_upwards with ⟨n, I⟩ hnI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 : (I i).1 ∈ uIcc a b := (hnI.1 i hi).1
  have h2 : (I i).2 ∈ uIcc a b := (hnI.1 i hi).2
  calc
    dist (L (I i).1 (w (I i).1)) (L (I i).2 (w (I i).2))
      = ‖L (I i).1 (w (I i).1 - w (I i).2) + (L (I i).1 - L (I i).2) (w (I i).2)‖ := by
          rw [dist_eq_norm, map_sub, sub_apply]; abel_nf
    _ ≤ ‖L (I i).1 (w (I i).1 - w (I i).2)‖ + ‖(L (I i).1 - L (I i).2) (w (I i).2)‖ :=
        norm_add_le _ _
    _ ≤ CL * dist (w (I i).1) (w (I i).2) + Cw * dist (L (I i).1) (L (I i).2) := by
        rw [dist_eq_norm, dist_eq_norm]
        refine add_le_add ?_ ?_
        · exact ((L (I i).1).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hCL _ h1) (norm_nonneg _))
        · exact ((L (I i).1 - L (I i).2).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hCw _ h2) (norm_nonneg _)) |>.trans_eq (mul_comm _ _)

/-- Operator norm bound for `ODE.l1LinearPropagator` under an $L^1$ / uniform operator-norm bound
on `[s, t]` (`eq:state_transition_matrix_norm_bound`). -/
theorem norm_linearPropagator_le_exp {A : ℝ → E →L[ℝ] E} {s t α : ℝ} (hst : s ≤ t)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc s t)))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc s t))
    (hA_bd : ∀ τ ∈ Icc s t, ‖A τ‖ ≤ α) :
    ‖ODE.l1LinearPropagator A t s‖ ≤ Real.exp (α * (t - s)) := by
  have hprop := ODE.norm_l1LinearPropagator_le_exp_integral_norm
    (by rwa [uIcc_of_le hst]) (by rwa [uIcc_of_le hst])
  refine hprop.trans (Real.exp_le_exp.mpr ?_)
  rw [uIcc_of_le hst, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
  have hint : IntervalIntegrable (fun τ ↦ ‖A τ‖) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hA_norm
  have hle := intervalIntegral.integral_mono_on hst hint (intervalIntegrable_const (c := α)) hA_bd
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm α] using hle

/-- Interval variation-of-constants identity (`eq:variation_of_constants`, nonzero initial state)
for any $L^1$-Carathéodory matrix family `A` and interval-integrable forcing `g` on `[a, b]` along
continuous curves differentiable off a finite breakpoint set `F : Finset ℝ`. -/
theorem duhamel_eq_on_Icc_init {A : ℝ → E →L[ℝ] E} {g w : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b))
    (hg_int : IntervalIntegrable g volume a b)
    (hw_cont : ContinuousOn w (Icc a b)) {F : Finset ℝ}
    (hw_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt w (A t (w t) + g t) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    w t = ODE.l1LinearPropagator A t a (w a) +
      ∫ s in a..t, ODE.l1LinearPropagator A t s (g s) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hAw_int : IntegrableOn (fun s ↦ A s (w s)) (Icc a b) :=
    ((ODE.isCaratheodoryLipschitzOn_linear hab hA_meas hA_norm
      (integrableOn_zero (μ := volume))).integrableOn_comp hw_cont).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Icc
  have hg_icc : IntegrableOn g (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg_int
  have htot_icc : IntegrableOn (fun s ↦ A s (w s) + g s) (Icc a b) := hAw_int.add hg_icc
  have hw_int_eq : ∀ r ∈ Icc a b, w r = w a + ∫ s in a..r, (A s (w s) + g s) := fun r hr ↦ by
    have hr_int : IntervalIntegrable (fun s ↦ A s (w s) + g s) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (htot_icc.mono_set (Icc_subset_Icc_right hr.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
      (uIcc_of_le hr.1 ▸ hw_cont.mono (Icc_subset_Icc_right hr.2))
      (fun s hs ↦ by
        rw [min_eq_left hr.1, max_eq_right hr.1] at hs
        exact hw_deriv s ⟨⟨hs.1.1, hs.1.2.trans_le hr.2⟩, hs.2⟩)
      hr_int
    exact eq_add_of_sub_eq' hftc.symm
  have hw_ac_deriv :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      htot_icc).mpr hw_int_eq
  let Uinv : ℝ → E →L[ℝ] E := fun r ↦ ODE.l1LinearPropagator A a r
  have hUinv_cont : ContinuousOn Uinv (Icc a b) :=
    continuousOn_l1LinearPropagator_right hab hA_meas hA_norm ha
  have hUinv_ac : AbsolutelyContinuousOnInterval Uinv a b :=
    absolutelyContinuousOnInterval_l1LinearPropagator_right hab hA_meas hA_norm ha
  have hUinv_deriv := ae_hasDerivAt_l1LinearPropagator_right_left hab hA_meas hA_norm
  have hprod_ac : AbsolutelyContinuousOnInterval (fun r ↦ Uinv r (w r)) a b :=
    absolutelyContinuousOnInterval_clm_apply hUinv_ac hw_ac_deriv.1
  have hUg_iv : IntervalIntegrable (fun r ↦ Uinv r (g r)) volume a b :=
    intervalIntegrable_clm_apply hab hUinv_cont hg_int
  have hUg_icc : IntegrableOn (fun r ↦ Uinv r (g r)) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hUg_iv
  have hprod_deriv : ∀ᵐ r ∂volume.restrict (Icc a b),
      HasDerivAt (fun τ ↦ Uinv τ (w τ)) (Uinv r (g r)) r := by
    filter_upwards [hUinv_deriv, hw_ac_deriv.2] with r hr_Uinv hr_w
    refine (hr_Uinv.clm_apply hr_w).congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.comp_apply, map_add]
    abel
  have hprod_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hUg_icc).mp ⟨hprod_ac, hprod_deriv⟩ t ht
  simp only [Uinv, ODE.l1LinearPropagator_self, one_apply_eq_self] at hprod_eq
  have hUt := congrArg (ODE.l1LinearPropagator A t a) hprod_eq
  have hcomp_t : (ODE.l1LinearPropagator A t a) (Uinv t (w t)) = w t := by
    change (ODE.l1LinearPropagator A t a ∘L ODE.l1LinearPropagator A a t) (w t) = w t
    rw [ODE.l1LinearPropagator_comp hab hA_meas hA_norm ht ha ht, ODE.l1LinearPropagator_self,
      one_apply_eq_self]
  have hUg_sub : IntervalIntegrable (fun s ↦ Uinv s (g s)) volume a t :=
    hUg_iv.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
  have hcomm := (ODE.l1LinearPropagator A t a).intervalIntegral_comp_comm hUg_sub
  rw [hcomp_t, map_add, ← hcomm] at hUt
  rw [hUt]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hs_icc : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
  change (ODE.l1LinearPropagator A t a ∘L ODE.l1LinearPropagator A a s) (g s) =
    ODE.l1LinearPropagator A t s (g s)
  rw [ODE.l1LinearPropagator_comp hab hA_meas hA_norm hs_icc ha ht]

/-- Interval variation-of-constants identity (`eq:variation_of_constants`, zero initial state) on
`[a, b]` for $L^1$ / piecewise-continuous `A` and `g` and curves differentiable off `F : Finset ℝ`.
-/
theorem duhamel_eq_on_Icc {A : ℝ → E →L[ℝ] E} {g w : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b))
    (hg_int : IntervalIntegrable g volume a b) (hwa : w a = 0)
    (hw_cont : ContinuousOn w (Icc a b)) {F : Finset ℝ}
    (hw_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt w (A t (w t) + g t) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    w t = ∫ s in a..t, ODE.l1LinearPropagator A t s (g s) := by
  have h := duhamel_eq_on_Icc_init hab hA_meas hA_norm hg_int hw_cont hw_deriv ht
  simpa [hwa] using h

private lemma intervalIntegral_exp_sub_const {α a t : ℝ} (hα : 0 < α) (hat : a ≤ t) :
    ∫ s in a..t, Real.exp (α * (t - s)) = (Real.exp (α * (t - a)) - 1) / α := by
  have _ := hat
  have hsub : (fun s : ℝ ↦ Real.exp (α * (t - s))) =
      fun s ↦ Real.exp (α * t) * Real.exp ((-α) * s) := by
    ext s
    rw [← Real.exp_add]
    ring_nf
  rw [hsub, intervalIntegral.integral_const_mul]
  have hderiv : ∀ s ∈ uIcc a t,
      HasDerivAt (fun r ↦ -(Real.exp ((-α) * r) / α)) (Real.exp ((-α) * s)) s := fun s _ ↦ by
    have h := (((hasDerivAt_id s).const_mul (-α)).exp.div_const α).neg
    refine h.congr_deriv ?_
    dsimp only [id]
    field_simp [hα.ne']
  have hint : IntervalIntegrable (fun s ↦ Real.exp ((-α) * s)) volume a t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp : Real.exp (α * t) * (-(Real.exp ((-α) * t) / α) - -(Real.exp ((-α) * a) / α)) =
      (Real.exp (α * t) * Real.exp ((-α) * a) - Real.exp (α * t) * Real.exp ((-α) * t)) / α := by
    ring
  rw [hexp, ← Real.exp_add, ← Real.exp_add]
  have h1 : α * t + (-α) * a = α * (t - a) := by ring
  have h2 : α * t + (-α) * t = 0 := by ring
  rw [h1, h2, Real.exp_zero]

/-- **Sharp shifted linear error bound (Lemma 1)** for $L^1$ / piecewise-continuous generators
on `[τ₁, τ₂]`: if `ξL` solves `ξL' = A t (ξL t) + g t` off a finite set `F` with `ξL τ₁ = 0`,
`‖A t‖ ≤ α`, and `‖g t‖ ≤ fmax` on `[τ₁, τ₂]`, then `‖ξL t‖ ≤ linearErrorBound α fmax (t - τ₁)`
for every `t ∈ [τ₁, τ₂]`. -/
theorem norm_linearError_le_shifted {A : ℝ → E →L[ℝ] E} {g ξL : ℝ → E} {τ₁ τ₂ α fmax : ℝ}
    (hτ : τ₁ ≤ τ₂) (hα : 0 ≤ α)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₁ τ₂)))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₁ τ₂))
    (hg_int : IntervalIntegrable g volume τ₁ τ₂) (hinit : ξL τ₁ = 0)
    (hcont : ContinuousOn ξL (Icc τ₁ τ₂)) {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo τ₁ τ₂ \ (F : Set ℝ), HasDerivAt ξL (A t (ξL t) + g t) t)
    (hA_bd : ∀ t ∈ Icc τ₁ τ₂, ‖A t‖ ≤ α) (hg_bd : ∀ t ∈ Icc τ₁ τ₂, ‖g t‖ ≤ fmax)
    {t : ℝ} (ht : t ∈ Icc τ₁ τ₂) :
    ‖ξL t‖ ≤ linearErrorBound α fmax (t - τ₁) := by
  rw [duhamel_eq_on_Icc hτ hA_meas hA_norm hg_int hinit hcont hderiv ht]
  have hle : ∀ s ∈ Ioc τ₁ t,
      ‖ODE.l1LinearPropagator A t s (g s)‖ ≤ Real.exp (α * (t - s)) * fmax := fun s hs ↦ by
    have hsub : Icc s t ⊆ Icc τ₁ τ₂ := Icc_subset_Icc hs.1.le ht.2
    have hΦ := norm_linearPropagator_le_exp hs.2 (hA_meas.mono_set hsub) (hA_norm.mono_set hsub)
      fun τ hτ' ↦ hA_bd τ (hsub hτ')
    calc
      ‖ODE.l1LinearPropagator A t s (g s)‖
          ≤ ‖ODE.l1LinearPropagator A t s‖ * ‖g s‖ := (ODE.l1LinearPropagator A t s).le_opNorm _
      _ ≤ Real.exp (α * (t - s)) * fmax :=
          mul_le_mul hΦ (hg_bd s ⟨hs.1.le, hs.2.trans ht.2⟩) (norm_nonneg _) (Real.exp_pos _).le
  have hint_exp : IntervalIntegrable (fun s ↦ Real.exp (α * (t - s)) * fmax) volume τ₁ t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const).intervalIntegrable τ₁ t
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Filter.Eventually.of_forall hle) hint_exp
  rw [intervalIntegral.integral_mul_const] at hnorm
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      linearErrorBound, lt_self_iff_false, ↓reduceIte] at hnorm ⊢
    exact hnorm.trans_eq (by ring)
  · rw [intervalIntegral_exp_sub_const hα_pos ht.1] at hnorm
    simpa [linearErrorBound, hα_pos, div_mul_eq_mul_div, mul_comm fmax] using hnorm

/-- Specialization of `norm_linearError_le_shifted` for piecewise-continuous `A` and `g` (`PC`). -/
theorem norm_linearError_le_shifted_pc {A : ℝ → E →L[ℝ] E} {g ξL : ℝ → E} {τ₁ τ₂ α fmax : ℝ}
    (hτ : τ₁ ≤ τ₂) (hα : 0 ≤ α)
    (hA_pc : IsPiecewiseContinuousOn A (Icc τ₁ τ₂))
    (hg_pc : IsPiecewiseContinuousOn g (Icc τ₁ τ₂)) (hinit : ξL τ₁ = 0)
    (hcont : ContinuousOn ξL (Icc τ₁ τ₂)) {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo τ₁ τ₂ \ (F : Set ℝ), HasDerivAt ξL (A t (ξL t) + g t) t)
    (hA_bd : ∀ t ∈ Icc τ₁ τ₂, ‖A t‖ ≤ α) (hg_bd : ∀ t ∈ Icc τ₁ τ₂, ‖g t‖ ≤ fmax)
    {t : ℝ} (ht : t ∈ Icc τ₁ τ₂) :
    ‖ξL t‖ ≤ linearErrorBound α fmax (t - τ₁) := by
  have hA_int : IntervalIntegrable A volume τ₁ τ₂ :=
    IsPiecewiseContinuousOn.intervalIntegrable_of_norm_le hτ hA_pc hA_bd
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₁ τ₂)) :=
    IsPiecewiseContinuousOn.aestronglyMeasurable_of_Icc hA_pc
  have hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₁ τ₂) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mp hA_int).norm
  have hg_int : IntervalIntegrable g volume τ₁ τ₂ :=
    IsPiecewiseContinuousOn.intervalIntegrable_of_norm_le hτ hg_pc hg_bd
  exact norm_linearError_le_shifted hτ hα hA_meas hA_norm hg_int hinit hcont hderiv
    hA_bd hg_bd ht

/-- **Lemma 1 (unshifted `[0, 1]` bound)** for $L^1$ / piecewise-continuous generators: when
`0 ≤ τ₁`, the sharp shifted bound implies `‖ξL t‖ ≤ linearErrorBound α fmax t`. -/
theorem norm_linearError_le {A : ℝ → E →L[ℝ] E} {g ξL : ℝ → E} {τ₁ τ₂ α fmax : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hα : 0 ≤ α) (hfmax : 0 ≤ fmax)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc τ₁ τ₂)))
    (hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc τ₁ τ₂))
    (hg_int : IntervalIntegrable g volume τ₁ τ₂) (hinit : ξL τ₁ = 0)
    (hcont : ContinuousOn ξL (Icc τ₁ τ₂)) {F : Finset ℝ}
    (hderiv : ∀ t ∈ Ioo τ₁ τ₂ \ (F : Set ℝ), HasDerivAt ξL (A t (ξL t) + g t) t)
    (hA_bd : ∀ t ∈ Icc τ₁ τ₂, ‖A t‖ ≤ α) (hg_bd : ∀ t ∈ Icc τ₁ τ₂, ‖g t‖ ≤ fmax)
    {t : ℝ} (ht : t ∈ Icc τ₁ τ₂) :
    ‖ξL t‖ ≤ linearErrorBound α fmax t := by
  have hshifted := norm_linearError_le_shifted hτ hα hA_meas hA_norm hg_int hinit hcont hderiv
    hA_bd hg_bd ht
  refine hshifted.trans ?_
  dsimp only [linearErrorBound]
  split_ifs with hα_pos
  · have hle : α * (t - τ₁) ≤ α * t := by nlinarith
    gcongr
  · nlinarith

/-- Counterexample showing that the unshifted intermediate integral evaluation
`∫ s in τ₁..t, exp (α * (t - s)) = (exp (α * t) - 1) / α` fails whenever `0 < τ₁`. -/
theorem lemma1_unshifted_integral_counterexample :
    ∫ s in (1 : ℝ)..2, Real.exp (1 * (2 - s)) ≠ (Real.exp (1 * 2) - 1) / 1 := by
  rw [intervalIntegral_exp_sub_const one_pos (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

end LinearErrorBound

section SafeRadius

/-- Reverse triangle inequality in additive form (`app:reverse_triangle_inequality`):
`|‖x‖ - ‖y‖| ≤ ‖x + y‖` in any normed additive commutative group. -/
theorem abs_norm_sub_norm_le_add {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    |‖x‖ - ‖y‖| ≤ ‖x + y‖ := by
  simpa [norm_neg, sub_neg_eq_add] using abs_norm_sub_norm_le x (-y)

/-- Nonlinearity-limited safe radius `δ̂(ε)` from Lemma 2:
`(√(ε² α² + 2 ε H fmin) - ε α) / H` when `0 < α`, and `√(2 ε fmin / H)` when `α = 0`. -/
noncomputable def safeRadiusHat (ε α H fmin : ℝ) : ℝ :=
  if 0 < α then (Real.sqrt (ε ^ 2 * α ^ 2 + 2 * ε * H * fmin) - ε * α) / H
  else Real.sqrt (2 * ε * fmin / H)

/-- Safe state-space radius `δ(ε)` from Lemma 2 (`eq:delta_min_decomposition`):
`min (safeRadiusHat ε α H fmin) (fmin / α)` when `0 < α`, and `safeRadiusHat ε α H fmin`
when `α = 0`. -/
noncomputable def safeRadius (ε α H fmin : ℝ) : ℝ :=
  if 0 < α then min (safeRadiusHat ε α H fmin) (fmin / α)
  else safeRadiusHat ε α H fmin

/-- Control-saturation ratio `r_sat(ε) = δ(ε) / (fmin / α)` (`eq:rsat_def`). -/
noncomputable def saturationRatio (ε α H fmin : ℝ) : ℝ :=
  safeRadius ε α H fmin / (fmin / α)

/-- Positivity of `safeRadiusHat` for `0 < ε`, `0 ≤ α`, `0 < H`, `0 < fmin`. -/
theorem safeRadiusHat_pos {ε α H fmin : ℝ} (hε : 0 < ε) (hα : 0 ≤ α)
    (hH : 0 < H) (hfmin : 0 < fmin) :
    0 < safeRadiusHat ε α H fmin := by
  dsimp only [safeRadiusHat]
  split_ifs with hα_pos
  · refine div_pos (sub_pos.mpr ?_) hH
    have hsq : ε * α < Real.sqrt (ε ^ 2 * α ^ 2 + 2 * ε * H * fmin) := by
      rw [← Real.sqrt_sq (mul_nonneg hε.le hα)]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      nlinarith [mul_pos (mul_pos hε hH) hfmin]
    exact hsq
  · exact Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (by norm_num) hε) hfmin) hH)

/-- For `0 < α`, `0 < ε`, `0 < H`, `0 < fmin`, the nonlinearity-limited radius `safeRadiusHat`
is strictly smaller than the control-saturation threshold `fmin / α`. -/
theorem safeRadiusHat_lt_div {ε α H fmin : ℝ} (hε0 : 0 < ε)
    (hα : 0 < α) (hH : 0 < H) (hfmin : 0 < fmin) :
    safeRadiusHat ε α H fmin < fmin / α := by
  dsimp only [safeRadiusHat]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hα).elim), div_lt_iff₀ hH, sub_lt_iff_lt_add,
    Real.sqrt_lt' (by positivity)]
  have hdiff : (fmin / α * H + ε * α) ^ 2 - (ε ^ 2 * α ^ 2 + 2 * ε * H * fmin) =
      H ^ 2 * fmin ^ 2 / α ^ 2 := by
    field_simp [hα.ne']
    ring
  have hpos : 0 < H ^ 2 * fmin ^ 2 / α ^ 2 := by positivity
  linarith

/-- Under `0 < ε`, `0 < H`, `0 < fmin`, `safeRadius` equals `safeRadiusHat`. -/
theorem safeRadius_eq_hat {ε α H fmin : ℝ} (hε0 : 0 < ε)
    (hH : 0 < H) (hfmin : 0 < fmin) :
    safeRadius ε α H fmin = safeRadiusHat ε α H fmin := by
  dsimp only [safeRadius]
  split_ifs with hα_pos
  · exact min_eq_left (safeRadiusHat_lt_div hε0 hα_pos hH hfmin).le
  · rfl

/-- Positivity of `safeRadius` under `0 < ε`, `0 ≤ α`, `0 < H`, `0 < fmin`. -/
theorem safeRadius_pos {ε α H fmin : ℝ} (hε0 : 0 < ε)
    (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin) :
    0 < safeRadius ε α H fmin := by
  rw [safeRadius_eq_hat hε0 hH hfmin]
  exact safeRadiusHat_pos hε0 hα hH hfmin

/-- The safe radius `δ = safeRadius ε α H fmin` solves `(H / 2) * δ² + ε α δ - ε fmin = 0`. -/
theorem safeRadius_quad_eq {ε α H fmin : ℝ} (hε0 : 0 < ε)
    (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin) :
    (H / 2) * (safeRadius ε α H fmin) ^ 2 + ε * α * safeRadius ε α H fmin - ε * fmin = 0 := by
  rw [safeRadius_eq_hat hε0 hH hfmin]
  dsimp only [safeRadiusHat]
  split_ifs with hα_pos
  · have hrad : 0 ≤ ε ^ 2 * α ^ 2 + 2 * ε * H * fmin := by positivity
    have hsq := Real.sq_sqrt hrad
    rw [div_pow, sub_sq, hsq]
    field_simp [hH.ne']
    ring
  · have hα0 : α = 0 := le_antisymm (not_lt.mp hα_pos) hα
    subst hα0
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * ε * fmin / H by positivity)
    rw [hsq]
    field_simp [hH.ne']
    ring

/-- Saturation ratio bounds `0 < saturationRatio ε α H fmin < 1` for `0 < ε`, `0 < α`, `0 < H`,
`0 < fmin`. -/
theorem saturationRatio_pos_lt_one {ε α H fmin : ℝ} (hε0 : 0 < ε)
    (hα : 0 < α) (hH : 0 < H) (hfmin : 0 < fmin) :
    0 < saturationRatio ε α H fmin ∧ saturationRatio ε α H fmin < 1 := by
  have hpos : 0 < fmin / α := div_pos hfmin hα
  rw [saturationRatio, safeRadius_eq_hat hε0 hH hfmin]
  exact ⟨div_pos (safeRadiusHat_pos hε0 hα.le hH hfmin) hpos,
    (div_lt_one hpos).mpr (safeRadiusHat_lt_div hε0 hα hH hfmin)⟩

/-- **Pointwise time-slice Safe State-Space Radius estimate (`lem:lemma_2`)**:
for non-autonomous `fNat : ℝ → E → E` at time `t`, under `0 < ε`, `0 ≤ α`, `0 < H`, `0 < fmin`,
`safeRadius ε α H fmin ≤ ρ`, `ContDiffOn ℝ 2 (fNat t) Uopen` with `closedBall ξRef ρ ⊆ Uopen`,
Hessian bound `‖D² (fNat t) z‖ ≤ H`, Jacobian bound `‖A‖ ≤ α`, and explicit control-effectiveness
lower bound `fmin ≤ ‖Bu‖`, `‖ξErr‖ ≤ safeRadius ε α H fmin` implies
`‖Convex.taylorRemainder (fNat t) (ξRef + ξErr) ξRef‖ ≤ ε * ‖A ξErr + Bu‖`. -/
theorem norm_taylorRemainder_le_eps_linear_of_safeRadius_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {fNat : ℝ → E → E} {Uopen : Set E} (hU : IsOpen Uopen) {t : ℝ}
    (hf : ContDiffOn ℝ 2 (fNat t) Uopen) {ξRef : E} {ρ α H fmin ε : ℝ}
    (hε0 : 0 < ε) (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin)
    (hδρ : safeRadius ε α H fmin ≤ ρ)
    (hsub : Metric.closedBall ξRef ρ ⊆ Uopen)
    (hHess : ∀ z ∈ Metric.closedBall ξRef ρ, ‖fderiv ℝ (fderiv ℝ (fNat t)) z‖ ≤ H)
    {A : E →L[ℝ] E} (hA : ‖A‖ ≤ α) {Bu : E} (hBu : fmin ≤ ‖Bu‖)
    {ξErr : E} (hξ : ‖ξErr‖ ≤ safeRadius ε α H fmin) :
    ‖Convex.taylorRemainder (fNat t) (ξRef + ξErr) ξRef‖ ≤ ε * ‖A ξErr + Bu‖ := by
  let δ : ℝ := safeRadius ε α H fmin
  have hδ_pos : 0 < δ := safeRadius_pos hε0 hα hH hfmin
  have hρ_nonneg : 0 ≤ ρ := hδ_pos.le.trans hδρ
  have hrem : ‖Convex.taylorRemainder (fNat t) (ξRef + ξErr) ξRef‖ ≤ (H / 2) * δ ^ 2 := by
    refine (norm_taylorRemainder_le_of_tube hU hf hρ_nonneg hsub hHess (hξ.trans hδρ)).trans ?_
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg ξErr]) hξ) (by positivity)
  have hAξ : ‖A ξErr‖ ≤ α * δ :=
    (A.le_opNorm ξErr).trans (mul_le_mul hA hξ (norm_nonneg ξErr) hα)
  have hrev : fmin - α * δ ≤ ‖A ξErr + Bu‖ := by
    have htri := abs_norm_sub_norm_le_add Bu (A ξErr)
    rw [add_comm] at htri
    linarith [(abs_le.mp htri).2]
  have hquad := safeRadius_quad_eq hε0 hα hH hfmin
  have hlin_bound : (H / 2) * δ ^ 2 ≤ ε * (fmin - α * δ) := by
    dsimp [δ]
    linarith
  exact hrem.trans (hlin_bound.trans (mul_le_mul_of_nonneg_left hrev hε0.le))

/-- **Safe State-Space Radius Theorem (`lem:lemma_2`, repaired, time-varying `fNat`)**:
for non-autonomous `fNat : ℝ → E → E` that is `C²` on `Uopen ⊇ closedBall (ξRef t) ρ` at each
`t ∈ [τ₁, τ₁ + Δτ]`, under `0 < ε`, `0 ≤ α`, `0 < H`, `0 < fmin`, `safeRadius ε α H fmin ≤ ρ`,
uniform tube Hessian bound `H`, Jacobian bound `‖fderiv ℝ (fNat t) (ξRef t)‖ ≤ α`, and explicit
control-effectiveness lower bound `fmin ≤ ‖B t (uErr t)‖`, any state deviation satisfying
`‖ξErr t‖ ≤ safeRadius ε α H fmin` on `[τ₁, τ₁ + Δτ]` satisfies the relative Taylor remainder
bound `‖Convex.taylorRemainder (fNat t) (ξRef t + ξErr t) (ξRef t)‖ ≤
ε * ‖fderiv ℝ (fNat t) (ξRef t) (ξErr t) + B t (uErr t)‖` for all `t ∈ [τ₁, τ₁ + Δτ]`. -/
theorem norm_taylorRemainder_le_eps_linear_of_safeRadius
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {fNat : ℝ → E → E} {Uopen : Set E} (hU : IsOpen Uopen)
    {B : ℝ → U →L[ℝ] E} {ξRef ξErr : ℝ → E} {uErr : ℝ → U}
    {τ₁ Δτ ρ α H fmin ε : ℝ}
    (hf : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ContDiffOn ℝ 2 (fNat t) Uopen)
    (hε0 : 0 < ε) (hα : 0 ≤ α) (hH : 0 < H) (hfmin : 0 < fmin)
    (hδρ : safeRadius ε α H fmin ≤ ρ)
    (hsub : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), Metric.closedBall (ξRef t) ρ ⊆ Uopen)
    (hHess : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ∀ z ∈ Metric.closedBall (ξRef t) ρ,
      ‖fderiv ℝ (fderiv ℝ (fNat t)) z‖ ≤ H)
    (hA : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖fderiv ℝ (fNat t) (ξRef t)‖ ≤ α)
    (hBu : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), fmin ≤ ‖B t (uErr t)‖)
    (hξ : ∀ t ∈ Icc τ₁ (τ₁ + Δτ), ‖ξErr t‖ ≤ safeRadius ε α H fmin) :
    ∀ t ∈ Icc τ₁ (τ₁ + Δτ),
      ‖Convex.taylorRemainder (fNat t) (ξRef t + ξErr t) (ξRef t)‖ ≤
        ε * ‖fderiv ℝ (fNat t) (ξRef t) (ξErr t) + B t (uErr t)‖ :=
  fun t ht ↦ norm_taylorRemainder_le_eps_linear_of_safeRadius_at hU (hf t ht) hε0 hα hH hfmin hδρ
    (hsub t ht) (hHess t ht) (hA t ht) (hBu t ht) (hξ t ht)

/-- Counterexample showing that Assumptions `(A1)`–`(A4)` (`‖B‖ ≤ β`, `u_min ≤ ‖u†‖ ≤ u_max`,
`f_min = β * u_min`) without a lower bound on `‖B u_err‖` do not suffice for Lemma 2: on `ℝ²`
with invertible diagonal `B = diag(1, 1/2)` (`‖B‖ = 1 = β`), `u† = (0, 1)` (`u_min = 1`,
`f_min = 1`), `A = 0`, `fNat(x) = (x 0 ^ 2, 0)` (`H = 2`), and `ε = 1/2`, the deviation
`ξErr = (δ, 0)` has `‖ξErr‖ = δ` yet `‖r‖ > ε * ‖A ξErr + B (-u†)‖`. -/
theorem lemma2_without_control_effectiveness_counterexample :
    let B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u i ↦ if i = 0 then u 0 else (1 / 2 : ℝ) * u 1
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp; ring }
    let uRef : Fin 2 → ℝ := ![0, 1]
    let fmin : ℝ := 1
    let H : ℝ := 2
    let ε : ℝ := 1 / 2
    let δ : ℝ := safeRadius ε 0 H fmin
    let ξErr : Fin 2 → ℝ := ![δ, 0]
    let fNat : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 ^ 2, 0]
    Function.Bijective B ∧ ContDiff ℝ 2 fNat ∧ fderiv ℝ fNat 0 = 0 ∧
      (∀ z : Fin 2 → ℝ, ‖fderiv ℝ (fderiv ℝ fNat) z‖ ≤ H) ∧
      ‖B‖ ≤ 1 ∧ (1 : ℝ) ≤ ‖uRef‖ ∧ ‖uRef‖ ≤ 1 ∧ ‖ξErr‖ ≤ δ ∧
      ε * ‖fderiv ℝ fNat 0 ξErr + B (-uRef)‖ <
        ‖Convex.taylorRemainder fNat (0 + ξErr) 0‖ := by
  intro B uRef fmin H ε δ ξErr fNat
  have hB_bij : Function.Bijective B := by
    refine ⟨fun u v huv ↦ ?_, fun y ↦ ?_⟩
    · ext i; fin_cases i
      · simpa [B] using congrFun huv 0
      · have h1 := congrFun huv 1; simp [B] at h1; simpa using h1
    · refine ⟨![y 0, 2 * y 1], ?_⟩
      ext i; fin_cases i <;> simp [B]
  let e₀ : Fin 2 → ℝ := ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by rw [Pi.norm_def]; norm_num [e₀, Fin.univ_succ, NNReal.coe_one]
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  have hp₀_norm : ∀ v : Fin 2 → ℝ, |p₀ v| ≤ ‖v‖ := fun v ↦ norm_le_pi_norm v 0
  have hfNat_eq : fNat = fun x : Fin 2 → ℝ ↦ (p₀ x ^ 2) • e₀ := by
    ext x i; fin_cases i <;> simp [fNat, e₀, p₀]
  have hfNat_cd : ContDiff ℝ 2 fNat := by
    rw [hfNat_eq]
    exact (p₀.contDiff.pow 2).smul contDiff_const
  have hf_fderiv_all : ∀ z : Fin 2 → ℝ,
      fderiv ℝ fNat z = (2 * p₀ z) • (p₀.smulRight e₀) := fun z ↦ by
    have hsq : HasFDerivAt (fun x : Fin 2 → ℝ ↦ p₀ x ^ 2) ((2 * p₀ z) • p₀) z := by
      have hmul : HasFDerivAt (fun x : Fin 2 → ℝ ↦ p₀ x * p₀ x) (p₀ z • p₀ + p₀ z • p₀) z :=
        (p₀.hasFDerivAt (x := z)).fun_mul (p₀.hasFDerivAt (x := z))
      rw [← add_smul, ← two_mul] at hmul
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ sq (p₀ x))
    have hsm : HasFDerivAt (fun x : Fin 2 → ℝ ↦ (p₀ x ^ 2) • e₀)
        (((2 * p₀ z) • p₀).smulRight e₀) z := hsq.smul_const e₀
    rw [hfNat_eq, hsm.fderiv]
    ext v i
    simp only [FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hf_fderiv0 : fderiv ℝ fNat 0 = 0 := by
    rw [hf_fderiv_all 0]; simp [p₀]
  have hf_hess : ∀ z : Fin 2 → ℝ, ‖fderiv ℝ (fderiv ℝ fNat) z‖ ≤ H := fun z ↦ by
    let B₂ : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
      (2 : ℝ) • ((p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight (p₀.smulRight e₀))
    have hfderiv_eq : fderiv ℝ fNat = fun x ↦ B₂ x := by
      ext x v i
      rw [hf_fderiv_all x]
      simp [B₂]
      ring
    have hD2 : fderiv ℝ (fderiv ℝ fNat) z = B₂ := by
      rw [hfderiv_eq, B₂.hasFDerivAt.fderiv]
    rw [hD2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num [H]) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    change ‖((2 : ℝ) • (p₀ v • p₀.smulRight e₀)) w‖ ≤ H * ‖v‖ * ‖w‖
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have hv := hp₀_norm v
    have hw := hp₀_norm w
    dsimp [H]
    nlinarith [abs_nonneg (p₀ v), abs_nonneg (p₀ w)]
  have hB : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound B zero_le_one fun u ↦ ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro i; fin_cases i
    · simpa [B] using norm_le_pi_norm u 0
    · simpa [B, abs_mul] using
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
          (by linarith [norm_nonneg u])
  have hu : (1 : ℝ) ≤ ‖uRef‖ ∧ ‖uRef‖ ≤ 1 := by
    have hnorm : ‖uRef‖ = 1 := by
      rw [Pi.norm_def]
      norm_num [uRef, Fin.univ_succ, NNReal.coe_one]
    exact ⟨hnorm.ge, hnorm.le⟩
  have hδ : δ = 1 / Real.sqrt 2 := by
    dsimp [δ, safeRadius, safeRadiusHat, ε, H, fmin]
    simp [Real.sqrt_inv]
  have hBu : ‖B (-uRef)‖ = 1 / 2 := by
    rw [Pi.norm_def]
    simp [B, uRef, Fin.univ_succ]
  have hξ : ‖ξErr‖ ≤ δ := by
    have hδ0 : 0 ≤ δ := (safeRadius_pos (by norm_num) le_rfl (by norm_num) (by norm_num)).le
    rw [pi_norm_le_iff_of_nonneg hδ0]
    intro i; fin_cases i <;> simp [ξErr, abs_of_nonneg hδ0, hδ0]
  have hrem : ‖Convex.taylorRemainder fNat (0 + ξErr) 0‖ = 1 / 2 := by
    rw [((hfNat_cd.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt).taylorRemainder_eq,
      hf_fderiv0]
    simp only [zero_add, fNat, sub_zero, zero_apply]
    have hδsq : δ ^ 2 = 1 / 2 := by rw [hδ]; norm_num
    rw [Pi.norm_def]
    simp [ξErr, Fin.univ_succ, hδsq]
  refine ⟨hB_bij, hfNat_cd, hf_fderiv0, hf_hess, hB, hu.1, hu.2, hξ, ?_⟩
  rw [hf_fderiv0, zero_apply, zero_add, hBu, hrem]
  dsimp [ε]
  norm_num

end SafeRadius

end Papers.arxiv_2512_18984
