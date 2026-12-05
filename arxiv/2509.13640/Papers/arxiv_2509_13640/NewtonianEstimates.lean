/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "Local energy decay for 2-D
   wave equations with variable coefficients", arXiv:2509.13640,
   https://arxiv.org/abs/2509.13640, DOI: https://doi.org/10.1016/j.jmaa.2026.130554. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13640.Basic
public import PaperLib.Analysis.PDE.ElasticWave.NewtonianPotential

import PaperLib.Analysis.StokesOseenExterior.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Newtonian Potential and `L²` Growth Estimates (`arXiv:2509.13640`, §2)

Scalar planar Newtonian potential `h`, Poisson equation `-Δ h = u₁`, far-field and local `L²`
gradient estimates (Lemmas N3, N10, N13), the time-antiderivative energy inequality `(N7)`,
Proposition 2.7 (`‖u(t)‖ = O(√(log t))`), and the counterexample at `L = 1 / 4, t = 0` showing
Lemma N10 requires `2 L ≥ 1` (or `log((2L + k₁ t) / (2L))`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13640.scalarNewtonianPotential`,
  `Papers.arxiv_2509_13640.scalarNewtonianPotential_eq_integral`,
  `Papers.arxiv_2509_13640.contDiff_scalarNewtonianPotential`,
  `Papers.arxiv_2509_13640.laplacian_scalarNewtonianPotential`: scalar Newtonian potential
  `(N1)` and Poisson equation `(N2)`.
- `Papers.arxiv_2509_13640.lemma_N3`: far-field gradient decay with sharp `1 / π` constant.
- `Papers.arxiv_2509_13640.newtonianLocalL2`, `Papers.arxiv_2509_13640.lemma_N13`: local
  `L²(B_{2L})` bound `I_h ≤ 128 π L⁴ ‖u₁‖_∞²`.
- `Papers.arxiv_2509_13640.ineq_N7`: `L²` energy bound via `timeAntideriv` and integration by
  parts.
- `Papers.arxiv_2509_13640.lemma_N10_sharp`, `Papers.arxiv_2509_13640.lemma_N10_of_half_le`,
  `Papers.arxiv_2509_13640.erratum2_lemma_N10_false_at_quarter`: sharp annular gradient bound
  with `log((2L + c t)/(2L))`, literal Lemma N10 for `1 / 2 ≤ L`, and counterexample at
  `L = 1 / 4, t = 0`.
- `Papers.arxiv_2509_13640.prop2_7_l2_growth`: `L²` growth estimate Proposition 2.7.

## Source correspondence

`2025-local_decay.tex`, Section 2 (`\label{2-7}`, `\eqref{N1}`–
`\eqref{N13}`, Lemmas `\ref{N3}`, `\ref{N10}`, `\ref{N13}`).

## Formalization Notes

Lemma `\ref{N10}` omits `- log(2L)` in `(N9)` (`2025-local_decay.tex:334-336`), so its literal
inequality fails for `0 < L < 1 / 2` near `t = 0` (`erratum2_lemma_N10_false_at_quarter`). The
sharp bound `lemma_N10_sharp` restores `prop2_7_l2_growth` for all `L > 0`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13640

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib Set Topology VariableWave
open scoped ContDiff Convolution Gradient RealInnerProductSpace

section ScalarPotential

private def embedSource (u₁ : E2 → ℝ) (y : E2) : E2 :=
  u₁ y • EuclideanSpace.single 0 (1 : ℝ)

private lemma embedSource_zero (u₁ : E2 → ℝ) (y : E2) :
    embedSource u₁ y 0 = u₁ y := by
  simp [embedSource]

private lemma norm_embedSource (u₁ : E2 → ℝ) (y : E2) :
    ‖embedSource u₁ y‖ = |u₁ y| := by
  have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : E2)‖ = 1 := by simp
  rw [embedSource, norm_smul, Real.norm_eq_abs, hnorm, mul_one]

private lemma contDiff_embedSource {k : WithTop ℕ∞} {u₁ : E2 → ℝ} (hu₁ : ContDiff ℝ k u₁) :
    ContDiff ℝ k (embedSource u₁) :=
  hu₁.smul contDiff_const

private lemma hasCompactSupport_embedSource {u₁ : E2 → ℝ} (hc : HasCompactSupport u₁) :
    HasCompactSupport (embedSource u₁) :=
  HasCompactSupport.of_support_subset_isCompact hc.isCompact fun y hy ↦ by
    by_contra hy'
    have hu : u₁ y = 0 := Function.notMem_support.mp fun h ↦ hy' (subset_tsupport _ h)
    exact hy (by simp [embedSource, hu])

private lemma support_embedSource_subset {u₁ : E2 → ℝ} {L : ℝ}
    (hsupp : Function.support u₁ ⊆ closedBall 0 L) :
    ∀ y, L < ‖y‖ → embedSource u₁ y = 0 := by
  intro y hy
  have hu : u₁ y = 0 := Function.notMem_support.mp fun h ↦
    hy.not_ge (mem_closedBall_zero_iff.mp (hsupp h))
  simp [embedSource, hu]

/-- Scalar planar Newtonian potential `(N1)`:
`h(x) := -(2π)⁻¹ ∫ log ‖x - y‖ u₁(y) dy`, realized via the `0`-th component of
`Elasticity.planarVectorNewtonianPotential`. -/
def scalarNewtonianPotential (u₁ : E2 → ℝ) (x : E2) : ℝ :=
  Elasticity.planarVectorNewtonianPotential (embedSource u₁) x 0

/-- Definitional unfolding of `scalarNewtonianPotential`. -/
theorem scalarNewtonianPotential_def (u₁ : E2 → ℝ) (x : E2) :
    scalarNewtonianPotential u₁ x =
      Elasticity.planarVectorNewtonianPotential
        (fun y ↦ u₁ y • EuclideanSpace.single 0 (1 : ℝ)) x 0 := by
  rw [scalarNewtonianPotential]
  rfl

private lemma scalarNewtonianPotential_eq_complex (u₁ : E2 → ℝ) (x : E2) :
    scalarNewtonianPotential u₁ x =
      (TauCeti.planarNewtonianKernel ⋆ fun z : ℂ ↦ u₁ (Elasticity.planeToComplex.symm z))
        (Elasticity.planeToComplex x) := by
  rw [scalarNewtonianPotential, Elasticity.planarVectorNewtonianPotential_apply,
    MeasureTheory.convolution_def, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Function.comp_apply, embedSource_zero]
  rw [← Elasticity.measurePreserving_planeToComplex.integral_comp
    Elasticity.planeToComplex.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← map_sub]
  simp

/-- Integral formula `(N1)` for `scalarNewtonianPotential`:
`h(x) = -(1 / (2π)) * ∫ y, log ‖x - y‖ * u₁ y`. -/
theorem scalarNewtonianPotential_eq_integral (u₁ : E2 → ℝ) (x : E2) :
    scalarNewtonianPotential u₁ x = -(1 / (2 * Real.pi)) * ∫ y, Real.log ‖x - y‖ * u₁ y := by
  rw [scalarNewtonianPotential, Elasticity.planarVectorNewtonianPotential_apply,
    MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Function.comp_apply, embedSource_zero]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun t : E2 ↦ TauCeti.planarNewtonianKernel (Elasticity.planeToComplex t) * u₁ (x - t))
    volume x]
  simp_rw [sub_sub_cancel, TauCeti.planarNewtonianKernel_def, Elasticity.planeToComplex.norm_map,
    one_div]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  ring

@[simp, grind =]
theorem scalarNewtonianPotential_zero (x : E2) : scalarNewtonianPotential 0 x = 0 := by
  simp [scalarNewtonianPotential_eq_integral]

/-- Smoothness of `scalarNewtonianPotential u₁`: `C^k` regularity with compact support is
preserved for all `k : ℕ∞`. -/
theorem contDiff_scalarNewtonianPotential {k : ℕ∞} {u₁ : E2 → ℝ} (hu₁ : ContDiff ℝ k u₁)
    (hc : HasCompactSupport u₁) : ContDiff ℝ k (scalarNewtonianPotential u₁) := by
  have hfun : scalarNewtonianPotential u₁ =
      (TauCeti.planarNewtonianKernel ⋆ fun z : ℂ ↦ u₁ (Elasticity.planeToComplex.symm z)) ∘
        Elasticity.planeToComplex :=
    funext (scalarNewtonianPotential_eq_complex u₁)
  rw [hfun]
  have hu₁' : ContDiff ℝ k (fun z : ℂ ↦ u₁ (Elasticity.planeToComplex.symm z)) :=
    hu₁.comp Elasticity.planeToComplex.symm.contDiff
  have hc' : HasCompactSupport (fun z : ℂ ↦ u₁ (Elasticity.planeToComplex.symm z)) :=
    hc.comp_homeomorph Elasticity.planeToComplex.symm.toHomeomorph
  exact (TauCeti.contDiff_planarNewtonianKernel_convolution hu₁' hc').comp
    Elasticity.planeToComplex.contDiff

/-- Poisson's equation `(N2)`: `-Δ (scalarNewtonianPotential u₁) x = u₁ x` for compactly
supported `C²` data `u₁`. -/
theorem laplacian_scalarNewtonianPotential {u₁ : E2 → ℝ} (hu₁ : ContDiff ℝ 2 u₁)
    (hc : HasCompactSupport u₁) (x : E2) :
    -Δ (scalarNewtonianPotential u₁) x = u₁ x := by
  have hfun : scalarNewtonianPotential u₁ =
      fun y ↦ Elasticity.planarVectorNewtonianPotential (embedSource u₁) y 0 :=
    funext fun y ↦ by rw [scalarNewtonianPotential]
  rw [hfun, Elasticity.laplacian_planarVectorNewtonianPotential_apply
    (contDiff_embedSource hu₁) (hasCompactSupport_embedSource hc) x 0, embedSource_zero]
  ring

end ScalarPotential

section NewtonianGradientEstimates

/-- Lemma N3: for `u₁ ∈ C¹` supported in `closedBall 0 L` with `0 < L` and
`2 * L ≤ ‖x‖`, `‖x‖ * ‖∇ (scalarNewtonianPotential u₁) x‖ ≤ (1 / π) * ‖u₁‖₁`. -/
theorem lemma_N3 {u₁ : E2 → ℝ} {L : ℝ} (hu₁ : ContDiff ℝ 1 u₁) (hL : 0 < L)
    (hsupp : Function.support u₁ ⊆ closedBall 0 L) {x : E2} (hx : 2 * L ≤ ‖x‖) :
    ‖x‖ * ‖∇ (scalarNewtonianPotential u₁) x‖ ≤ (1 / Real.pi) * l1Norm u₁ := by
  have hx₀ : 0 < ‖x‖ := by linarith
  have hfun : scalarNewtonianPotential u₁ =
      fun y ↦ Elasticity.planarVectorNewtonianPotential (embedSource u₁) y 0 :=
    funext fun y ↦ by rw [scalarNewtonianPotential]
  have hgrad := Elasticity.norm_grad_planarVectorNewtonianPotential_le
    (contDiff_embedSource hu₁) hL.le (support_embedSource_subset hsupp) hx hx₀ 0
  rw [← hfun] at hgrad
  have hint : ∫ y, ‖embedSource u₁ y‖ = l1Norm u₁ := by
    rw [l1Norm_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    exact norm_embedSource u₁ y
  rw [hint] at hgrad
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hx_ne : ‖x‖ ≠ 0 := hx₀.ne'
  calc ‖x‖ * ‖∇ (scalarNewtonianPotential u₁) x‖
      ≤ ‖x‖ * ((Real.pi * ‖x‖)⁻¹ * l1Norm u₁) :=
        mul_le_mul_of_nonneg_left hgrad (norm_nonneg x)
    _ = (1 / Real.pi) * l1Norm u₁ := by
        field_simp

/-- Local `L²` gradient integral `I_h := ∫_{B_{2L}} ‖∇ h(x)‖² dx`. -/
def newtonianLocalL2 (u₁ : E2 → ℝ) (L : ℝ) : ℝ :=
  ∫ x in closedBall 0 (2 * L), ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2

/-- Definitional unfolding of `newtonianLocalL2`. -/
theorem newtonianLocalL2_def (u₁ : E2 → ℝ) (L : ℝ) :
    newtonianLocalL2 u₁ L =
      ∫ x in closedBall 0 (2 * L), ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 := by
  rw [newtonianLocalL2]

theorem newtonianLocalL2_nonneg (u₁ : E2 → ℝ) (L : ℝ) :
    0 ≤ newtonianLocalL2 u₁ L := by
  rw [newtonianLocalL2_def]
  exact setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem newtonianLocalL2_zero (L : ℝ) : newtonianLocalL2 0 L = 0 := by
  have h0 : scalarNewtonianPotential 0 = 0 := funext scalarNewtonianPotential_zero
  rw [newtonianLocalL2_def, h0]
  simp [gradient]

/-- Lemma N13: `I_h ≤ 128 π L⁴ ‖u₁‖_∞²` for `C¹` data `u₁` supported in
`closedBall 0 L` (`0 ≤ L`). -/
theorem lemma_N13 {u₁ : E2 → ℝ} {L : ℝ} (hu₁ : ContDiff ℝ 1 u₁) (hL : 0 ≤ L)
    (hsupp : Function.support u₁ ⊆ closedBall 0 L) :
    newtonianLocalL2 u₁ L ≤ 128 * Real.pi * L ^ 4 * linfNorm u₁ ^ 2 := by
  have hb : BddAbove (Set.range fun y ↦ |u₁ y|) :=
    bddAbove_abs_of_continuous_support_subset hu₁.continuous hsupp
  have hM : 0 ≤ linfNorm u₁ := linfNorm_nonneg hb
  have hbound : ∀ y, ‖embedSource u₁ y‖ ≤ linfNorm u₁ := fun y ↦ by
    rw [norm_embedSource]
    exact abs_apply_le_linfNorm hb y
  have hvec := Elasticity.integral_closedBall_grad_sq_planarVectorNewtonianPotential_le
    (contDiff_embedSource hu₁) hL hM hbound (support_embedSource_subset hsupp)
  have hcoord0 : (fun y ↦ Elasticity.planarVectorNewtonianPotential (embedSource u₁) y 0) =
      scalarNewtonianPotential u₁ :=
    funext fun y ↦ by rw [scalarNewtonianPotential]
  have hcoord1 :
      (fun y ↦ Elasticity.planarVectorNewtonianPotential (embedSource u₁) y 1) = 0 := by
    ext y
    simp [Elasticity.planarVectorNewtonianPotential_apply, embedSource,
      MeasureTheory.convolution_def]
  have hsum : ∀ x,
      (∑ i : Fin 2, ‖∇ (fun y ↦ Elasticity.planarVectorNewtonianPotential
        (embedSource u₁) y i) x‖ ^ 2) = ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 := by
    intro x
    rw [Fin.sum_univ_two, hcoord0, hcoord1]
    have h0 : ∇ (0 : E2 → ℝ) x = 0 := by simp [gradient]
    rw [h0, norm_zero, zero_pow two_ne_zero, add_zero]
  simp only [hsum] at hvec
  rwa [newtonianLocalL2_def]

private lemma support_gradient_timeAntideriv_subset {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    {k_m L t : ℝ} (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) (ht : 0 ≤ t) :
    Function.support (fun x ↦ ∇ (timeAntideriv u t) x) ⊆
      closedBall 0 (L + supWaveSpeed K * t) := by
  intro x hx
  by_contra hx'
  have hopen : IsOpen (closedBall (0 : E2) (L + supWaveSpeed K * t))ᶜ :=
    isClosed_closedBall.isOpen_compl
  have hev : timeAntideriv u t =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hx'] with y hy
    exact Function.notMem_support.mp fun h ↦
      hy (support_timeAntideriv_subset hbc hK1 hinit hcauchy ht h)
  have hgrad : ∇ (timeAntideriv u t) x = 0 := by rw [gradient, hev.fderiv_eq]; simp
  exact hx hgrad

private lemma continuous_gradient_scalarNewtonianPotential {u₁ : E2 → ℝ}
    (hu₁ : ContDiff ℝ 1 u₁) (hc : HasCompactSupport u₁) :
    Continuous (∇ (scalarNewtonianPotential u₁)) := by
  have hh1 : ContDiff ℝ 1 (scalarNewtonianPotential u₁) :=
    contDiff_scalarNewtonianPotential hu₁ hc
  exact hh1.continuous_gradient one_ne_zero

/-- Estimate `(N7)` (`\label{N4}`–`\label{N7}`):
`‖u(t)‖² ≤ ‖u₀‖² + (1 / k_m) ∫_{B_{2L + k₁ t}} ‖∇ h(x)‖² dx` for `t ≥ 0`. -/
theorem ineq_N7 {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    l2Norm (u t) ^ 2 ≤
      l2Norm u₀ ^ 2 +
        (1 / k_m) *
          ∫ x in closedBall 0 (2 * L + supWaveSpeed K * t),
            ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 := by
  have ⟨hk_pos, hk_lb⟩ := (hasK1_iff K k_m).mp hK1
  have ⟨hL_pos, _, hu₁_cd, _, hsupp_u1⟩ := (hasInitialData_iff L u₀ u₁).mp hinit
  have hK_cd : ContDiff ℝ 1 K := ((isBC1_iff K).mp hbc).1
  have hc_u1 : HasCompactSupport u₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 L) hsupp_u1
  have hh_cd : ContDiff ℝ ∞ (scalarNewtonianPotential u₁) :=
    contDiff_scalarNewtonianPotential hu₁_cd hc_u1
  have hh2 : ContDiff ℝ 2 (scalarNewtonianPotential u₁) := hh_cd.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hcauchy.toSolution.contDiff
  have hv_unc : ContDiff ℝ (2 : ℕ∞) (Function.uncurry (timeAntideriv u)) :=
    contDiff_uncurry_timeAntideriv (n := (2 : ℕ∞)) hu2
  have hv2 : ContDiff ℝ 2 (timeAntideriv u t) := contDiff_slice hv_unc t
  have hv1 : ContDiff ℝ 1 (timeAntideriv u t) := hv2.of_le (by norm_num)
  have hgrad_h1 : ContDiff ℝ 1 (∇ (scalarNewtonianPotential u₁)) := by
    have heq : ∇ (scalarNewtonianPotential u₁) =
        (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap ∘
          fderiv ℝ (scalarNewtonianPotential u₁) := by
      ext x
      rfl
    rw [heq]
    exact (ContinuousLinearMap.contDiff _).comp (hh2.fderiv_right (m := 1) (by norm_num))
  let v : E2 → ℝ := timeAntideriv u t
  let h : E2 → ℝ := scalarNewtonianPotential u₁
  let R₀ : ℝ := L + supWaveSpeed K * t
  let R : ℝ := 2 * L + supWaveSpeed K * t
  have hR₀_le : R₀ ≤ R := by dsimp [R₀, R]; linarith [hL_pos]
  have hsupp_v : Function.support v ⊆ closedBall 0 R₀ :=
    support_timeAntideriv_subset hbc hK1 hinit hcauchy ht
  have hsupp_grad_v : Function.support (∇ v) ⊆ closedBall 0 R₀ :=
    support_gradient_timeAntideriv_subset hbc hK1 hinit hcauchy ht
  let Z : E2 → E2 := fun x ↦ v x • ∇ h x
  have hZ : ContDiff ℝ 1 Z := hv1.smul hgrad_h1
  have hZcs : HasCompactSupport Z :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun x hx ↦
      hsupp_v fun hv0 ↦ hx (by simp [Z, hv0])
  have hdiv0 : ∫ x, TauCeti.PDE.pointwiseDiv Z x = 0 :=
    TauCeti.PDE.integral_pointwiseDiv_eq_zero_of_hasCompactSupport hZ hZcs
  have hdiv_pt : ∀ x : E2,
      TauCeti.PDE.pointwiseDiv Z x = ⟪∇ v x, ∇ h x⟫_ℝ - u₁ x * v x := fun x ↦ by
    have hv_diff : DifferentiableAt ℝ v x := hv1.differentiable one_ne_zero x
    have hgrad_diff : DifferentiableAt ℝ (∇ h) x := hgrad_h1.differentiable one_ne_zero x
    rw [TauCeti.PDE.pointwiseDiv_smul hv_diff hgrad_diff, TauCeti.PDE.pointwiseDiv_gradient]
    have hlap : -Δ h x = u₁ x :=
      laplacian_scalarNewtonianPotential (hu₁_cd.of_le (by norm_num)) hc_u1 x
    have hΔ : Δ h x = -u₁ x := by linarith
    rw [hΔ]
    ring
  have hint_inner : Integrable (fun x ↦ ⟪∇ v x, ∇ h x⟫_ℝ) := by
    have hcont : Continuous (fun x ↦ ⟪∇ v x, ∇ h x⟫_ℝ) :=
      (hv1.continuous_gradient one_ne_zero).inner hgrad_h1.continuous
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun x hx ↦
        hsupp_grad_v fun hgv0 ↦ hx (by simp [hgv0]))
  have hint_uv : Integrable (fun x ↦ u₁ x * v x) := by
    have hcont : Continuous (fun x ↦ u₁ x * v x) := hu₁_cd.continuous.mul hv1.continuous
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun x hx ↦
        hsupp_v fun hv0 ↦ hx (by simp [hv0]))
  have hibp : ∫ x, u₁ x * v x = ∫ x, ⟪∇ v x, ∇ h x⟫_ℝ := by
    have hcongr : (fun x ↦ TauCeti.PDE.pointwiseDiv Z x) =
        fun x ↦ ⟪∇ v x, ∇ h x⟫_ℝ - u₁ x * v x := funext hdiv_pt
    have h0 : ∫ x, (⟪∇ v x, ∇ h x⟫_ℝ - u₁ x * v x) = 0 := hcongr ▸ hdiv0
    rw [integral_sub hint_inner hint_uv] at h0
    linarith
  have hinner_ball : ∫ x, ⟪∇ v x, ∇ h x⟫_ℝ = ∫ x in closedBall 0 R, ⟪∇ v x, ∇ h x⟫_ℝ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hx' : x ∉ closedBall (0 : E2) R₀ := fun hmem ↦
      hx (closedBall_subset_closedBall hR₀_le hmem)
    have hgv0 : ∇ v x = 0 := Function.notMem_support.mp fun hs ↦ hx' (hsupp_grad_v hs)
    simp [hgv0]
  have hgradv_ball : (∫ x, ‖∇ v x‖ ^ 2) = ∫ x in closedBall 0 R, ‖∇ v x‖ ^ 2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hx' : x ∉ closedBall (0 : E2) R₀ := fun hmem ↦
      hx (closedBall_subset_closedBall hR₀_le hmem)
    have hgv0 : ∇ v x = 0 := Function.notMem_support.mp fun hs ↦ hx' (hsupp_grad_v hs)
    simp [hgv0]
  have hamgm_int :
      (∫ x in closedBall 0 R, ⟪∇ v x, ∇ h x⟫_ℝ) ≤
        (1 / (2 * k_m)) * (∫ x in closedBall 0 R, ‖∇ h x‖ ^ 2) +
          (k_m / 2) * (∫ x in closedBall 0 R, ‖∇ v x‖ ^ 2) := by
    have hi1 : IntegrableOn (fun x ↦ ⟪∇ v x, ∇ h x⟫_ℝ) (closedBall 0 R) :=
      hint_inner.integrableOn
    have hi2 : IntegrableOn (fun x ↦ ‖∇ h x‖ ^ 2) (closedBall 0 R) :=
      (hgrad_h1.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)
    have hi3 : IntegrableOn (fun x ↦ ‖∇ v x‖ ^ 2) (closedBall 0 R) :=
      ((hv1.continuous_gradient one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)
    have hrhs : IntegrableOn
        (fun x ↦ (1 / (2 * k_m)) * ‖∇ h x‖ ^ 2 + (k_m / 2) * ‖∇ v x‖ ^ 2) (closedBall 0 R) :=
      (hi2.const_mul _).add (hi3.const_mul _)
    have hpt : ∀ x ∈ closedBall (0 : E2) R, ⟪∇ v x, ∇ h x⟫_ℝ ≤
        (1 / (2 * k_m)) * ‖∇ h x‖ ^ 2 + (k_m / 2) * ‖∇ v x‖ ^ 2 := fun x _ ↦ by
      have hkne : k_m ≠ 0 := hk_pos.ne'
      have hsq : 0 ≤ (‖∇ h x‖ - k_m * ‖∇ v x‖) ^ 2 / (2 * k_m) := by positivity
      have hid : (1 / (2 * k_m)) * ‖∇ h x‖ ^ 2 + (k_m / 2) * ‖∇ v x‖ ^ 2 -
          ‖∇ v x‖ * ‖∇ h x‖ = (‖∇ h x‖ - k_m * ‖∇ v x‖) ^ 2 / (2 * k_m) := by
        field_simp
        ring
      linarith [real_inner_le_norm (∇ v x) (∇ h x)]
    have hmono := setIntegral_mono_on hi1 hrhs measurableSet_closedBall hpt
    rw [integral_add (hi2.const_mul _) (hi3.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hu_cd : ContDiff ℝ 1 (u t) := (contDiff_slice hu2 t).of_le (by norm_num)
  have hint_ut : Integrable (fun x ↦ u t x ^ 2) :=
    integrable_sq_of_continuous_support_subset hu_cd.continuous
      (support_u_subset hbc hK1 hinit hcauchy ht)
  have hint_gv : Integrable (fun x ↦ ‖∇ v x‖ ^ 2) :=
    ((hv1.continuous_gradient one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun x hx ↦
        hsupp_grad_v fun hgv0 ↦ hx (by
          have h0 : ∇ (timeAntideriv u t) x = 0 := hgv0
          simp [h0]))
  have hint_ed : Integrable (fun x ↦ energyDensity K v (u t) x) := by
    have hcont : Continuous (fun x ↦ energyDensity K v (u t) x) := by
      have heq : energyDensity K v (u t) =
          fun x ↦ (1 / 2 : ℝ) * (u t x ^ 2 + K x * ‖∇ v x‖ ^ 2) :=
        funext fun x ↦ energyDensity_def K v (u t) x
      rw [heq]
      exact continuous_const.mul ((hu_cd.continuous.pow 2).add
        (hK_cd.continuous.mul ((hv1.continuous_gradient one_ne_zero).norm.pow 2)))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀) fun x hx ↦ ?_)
    by_contra hx'
    have hut0 : u t x = 0 := Function.notMem_support.mp fun hs ↦
      hx' (support_u_subset hbc hK1 hinit hcauchy ht hs)
    have hgv0 : ∇ v x = 0 := Function.notMem_support.mp fun hs ↦ hx' (hsupp_grad_v hs)
    exact hx (by simp [energyDensity_def, hut0, hgv0])
  have hlhs_energy :
      (1 / 2 : ℝ) * (∫ x, u t x ^ 2) + (k_m / 2) * (∫ x, ‖∇ v x‖ ^ 2) ≤
        totalEnergy K (timeAntideriv u) t := by
    have htd : timeDeriv (timeAntideriv u) t = u t := by
      ext x
      exact VariableWave.timeDeriv_timeAntideriv (hu2.of_le (by norm_num)) t x
    rw [totalEnergy_def]
    simp only [htd]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_ut.const_mul _) (hint_gv.const_mul _)]
    refine integral_mono ((hint_ut.const_mul _).add (hint_gv.const_mul _)) hint_ed fun x ↦ ?_
    rw [energyDensity_def]
    have hkm := mul_le_mul_of_nonneg_right (hk_lb x) (sq_nonneg (‖∇ v x‖))
    linarith
  have henergy_eq := timeAntideriv_energy_eq hbc hK1 hinit hcauchy ht
  change totalEnergy K (timeAntideriv u) t =
      (1 / 2 : ℝ) * (∫ x, u₀ x ^ 2) + (∫ x, u₁ x * v x) at henergy_eq
  rw [← hgradv_ball] at hamgm_int
  have hlhs_full :
      (1 / 2 : ℝ) * (∫ x, u t x ^ 2) ≤
        (1 / 2 : ℝ) * (∫ x, u₀ x ^ 2) +
          (1 / (2 * k_m)) * (∫ x in closedBall 0 R, ‖∇ h x‖ ^ 2) := by
    linarith [hlhs_energy, henergy_eq, hibp, hinner_ball, hamgm_int]
  rw [l2Norm_sq, l2Norm_sq]
  have hk_ne : k_m ≠ 0 := hk_pos.ne'
  have h2 := mul_le_mul_of_nonneg_left hlhs_full (by norm_num : (0 : ℝ) ≤ 2)
  have hring : 2 * ((1 / 2 : ℝ) * (∫ x, u₀ x ^ 2) +
      (1 / (2 * k_m)) * (∫ x in closedBall 0 R, ‖∇ h x‖ ^ 2)) =
      (∫ x, u₀ x ^ 2) + (1 / k_m) * (∫ x in closedBall 0 R, ‖∇ h x‖ ^ 2) := by
    field_simp
  have hscaled : (∫ x, u t x ^ 2) ≤
      (∫ x, u₀ x ^ 2) + (1 / k_m) * (∫ x in closedBall 0 R, ‖∇ h x‖ ^ 2) := by
    linarith
  exact hscaled

end NewtonianGradientEstimates

section LemmaN10AndProp27

/-- Sharp Lemma N10: for `u₁ ∈ C¹` supported in `closedBall 0 L` with `0 < L`,
`0 ≤ c`, and `0 ≤ t`,
`∫_{B_{2L + c t}} ‖∇ h‖² ≤ I_h + (2 / π) ‖u₁‖₁² log((2L + c t) / (2L))`. -/
theorem lemma_N10_sharp {u₁ : E2 → ℝ} {L c t : ℝ} (hu₁ : ContDiff ℝ 1 u₁) (hL : 0 < L)
    (hsupp : Function.support u₁ ⊆ closedBall 0 L) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ∫ x in closedBall 0 (2 * L + c * t), ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 ≤
      newtonianLocalL2 u₁ L +
        (2 / Real.pi) * l1Norm u₁ ^ 2 * Real.log ((2 * L + c * t) / (2 * L)) := by
  have hc_u1 : HasCompactSupport u₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 L) hsupp
  have hgrad_cont : Continuous (fun x ↦ ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2) :=
    (continuous_gradient_scalarNewtonianPotential hu₁ hc_u1).norm.pow 2
  set R : ℝ := 2 * L + c * t
  have hR_ge : 2 * L ≤ R := by dsimp [R]; nlinarith
  set B : Set E2 := closedBall 0 (2 * L)
  set A_open : Set E2 := {x : E2 | 2 * L < ‖x‖ ∧ ‖x‖ ≤ R}
  set A : Set E2 := {x : E2 | 2 * L ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hdisj : Disjoint B A_open := by
    rw [Set.disjoint_left]
    intro x hxB hxA
    rw [mem_closedBall_zero_iff] at hxB
    exact hxA.1.not_ge hxB
  have hunion : B ∪ A_open = closedBall 0 R := by
    ext x
    simp only [Set.mem_union, mem_closedBall_zero_iff, Set.mem_ofPred_eq, B, A_open]
    constructor
    · rintro (hx | hx)
      · exact hx.trans hR_ge
      · exact hx.2
    · intro hx
      by_cases hle : ‖x‖ ≤ 2 * L
      · exact Or.inl hle
      · exact Or.inr ⟨not_le.mp hle, hx⟩
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hA_compact : IsCompact A :=
    (isCompact_closedBall 0 R).of_isClosed_subset hA_closed fun x hx ↦
      mem_closedBall_zero_iff.mpr hx.2
  have hA_open_meas : MeasurableSet A_open :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hint_B : IntegrableOn (fun x ↦ ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2) B :=
    hgrad_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * L))
  have hint_A_open : IntegrableOn (fun x ↦ ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2) A_open :=
    (hgrad_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2
  have hae : A_open =ᵐ[volume] A := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume 0 (2 * L))
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le, A_open, A] at hx
      exfalso
      exact (hx.2 hx.1.1.le).not_ge hx.1.2
    · refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume 0 (2 * L))
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, mem_sphere_zero_iff_norm,
        A, A_open] at hx ⊢
      have hle : ‖x‖ ≤ 2 * L := not_lt.mp fun hlt ↦ hx.2 hlt hx.1.2
      exact le_antisymm hle hx.1.1
  have hsplit : ∫ x in closedBall 0 R, ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 =
      newtonianLocalL2 u₁ L + ∫ x in A, ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 := by
    rw [← hunion, setIntegral_union hdisj hA_open_meas hint_B hint_A_open,
      newtonianLocalL2_def, setIntegral_congr_set hae]
  set C : ℝ := (1 / Real.pi) ^ 2 * l1Norm u₁ ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  have hh_cont : ContinuousOn (fun x : E2 ↦ C * ‖x‖⁻¹ ^ 2) A := by
    refine continuousOn_const.mul ((continuous_norm.continuousOn.inv₀ fun x hx ↦ ?_).pow 2)
    have hx_mem : 2 * L ≤ ‖x‖ := hx.1
    linarith
  have hmono : ∫ x in A, ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 ≤
      ∫ x in A, C * ‖x‖⁻¹ ^ 2 := by
    refine setIntegral_mono_on (hgrad_cont.continuousOn.integrableOn_compact hA_compact)
      (hh_cont.integrableOn_compact hA_compact) hA_closed.measurableSet fun x hx ↦ ?_
    have hx_mem : 2 * L ≤ ‖x‖ := hx.1
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
    have hn3 := lemma_N3 hu₁ hL hsupp hx_mem
    have hgrad_le : ‖∇ (scalarNewtonianPotential u₁) x‖ ≤ (1 / Real.pi) * l1Norm u₁ * ‖x‖⁻¹ := by
      calc ‖∇ (scalarNewtonianPotential u₁) x‖
          = (‖x‖ * ‖∇ (scalarNewtonianPotential u₁) x‖) * ‖x‖⁻¹ := by field_simp
        _ ≤ ((1 / Real.pi) * l1Norm u₁) * ‖x‖⁻¹ :=
            mul_le_mul_of_nonneg_right hn3 (inv_nonneg.mpr hx_pos.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
    refine hsq.trans_eq ?_
    simp only [C]
    ring
  set AC : Set ℂ := {z : ℂ | 2 * L ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R}
  have hpre : Elasticity.planeToComplex ⁻¹' AC = A := by
    ext x
    simp [AC, A]
  have htrans : ∫ x in A, C * ‖x‖⁻¹ ^ 2 = ∫ z in AC, C * ‖z‖⁻¹ ^ 2 := by
    rw [← hpre, ← Elasticity.measurePreserving_planeToComplex.setIntegral_preimage_emb
      Elasticity.planeToComplex.toHomeomorph.measurableEmbedding (fun z : ℂ ↦ C * ‖z‖⁻¹ ^ 2) AC]
    simp
  have hC_cont : ContinuousOn (fun z : ℂ ↦ C * ‖z‖⁻¹ ^ 2) AC := by
    refine continuousOn_const.mul ((continuous_norm.continuousOn.inv₀ fun z hz ↦ ?_).pow 2)
    have hz_mem : 2 * L ≤ ‖z - 0‖ := hz.1
    rw [sub_zero] at hz_mem
    linarith
  have hpolar : ∫ z in AC, C * ‖z‖⁻¹ ^ 2 =
      ∫ r in (2 * L)..R, r • ∫ θ in (-Real.pi)..Real.pi, C * ‖circleMap 0 r θ‖⁻¹ ^ 2 :=
    TauCeti.integral_annulus_eq_integral_circleMap (by linarith) hR_ge hC_cont
  have hrad : ∫ r in (2 * L)..R, r • ∫ θ in (-Real.pi)..Real.pi, C * ‖circleMap 0 r θ‖⁻¹ ^ 2 =
      (2 / Real.pi) * l1Norm u₁ ^ 2 * Real.log (R / (2 * L)) := by
    have hcongr :
        ∫ r in (2 * L)..R, r • ∫ θ in (-Real.pi)..Real.pi, C * ‖circleMap 0 r θ‖⁻¹ ^ 2 =
          ∫ r in (2 * L)..R, (2 * Real.pi * C) * r⁻¹ := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hR_ge] at hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hcircle : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr_pos]
      simp_rw [hcircle, intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have h0_notMem : (0 : ℝ) ∉ Set.uIcc (2 * L) R := by
      rw [Set.uIcc_of_le hR_ge, Set.mem_Icc]
      rintro ⟨h1, _⟩
      linarith
    rw [integral_inv h0_notMem, Real.log_div (by linarith) (by linarith)]
    simp only [C]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  linarith [hsplit, hmono, htrans, hpolar, hrad]

/-- Literal Lemma N10 holds when `1 / 2 ≤ L` (with sharp constant `C = 1 / π`). -/
theorem lemma_N10_of_half_le {u₁ : E2 → ℝ} {L c t : ℝ} (hu₁ : ContDiff ℝ 1 u₁)
    (hL : 1 / 2 ≤ L) (hsupp : Function.support u₁ ⊆ closedBall 0 L)
    (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ∫ x in closedBall 0 (2 * L + c * t), ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 ≤
      newtonianLocalL2 u₁ L +
        2 * Real.pi * (1 / Real.pi) ^ 2 * l1Norm u₁ ^ 2 * Real.log (2 * L + c * t) := by
  have hL_pos : 0 < L := by linarith
  have hsharp := lemma_N10_sharp hu₁ hL_pos hsupp hc ht
  have h2L_ge : 1 ≤ 2 * L := by linarith
  have hlog_nn : 0 ≤ Real.log (2 * L) := Real.log_nonneg h2L_ge
  have hR_ne : 2 * L + c * t ≠ 0 := by nlinarith
  have h2L_ne : 2 * L ≠ 0 := by linarith
  have hlog_le : Real.log ((2 * L + c * t) / (2 * L)) ≤ Real.log (2 * L + c * t) := by
    rw [Real.log_div hR_ne h2L_ne]
    linarith
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hcoeff : 2 * Real.pi * (1 / Real.pi) ^ 2 = 2 / Real.pi := by field_simp
  rw [hcoeff]
  have hmul : (2 / Real.pi) * l1Norm u₁ ^ 2 * Real.log ((2 * L + c * t) / (2 * L)) ≤
      (2 / Real.pi) * l1Norm u₁ ^ 2 * Real.log (2 * L + c * t) :=
    mul_le_mul_of_nonneg_left hlog_le (by positivity)
  linarith

/-- Erratum #2 (`2025-local_decay.tex:296-336`): when `L = 1 / 4` and `t = 0`,
`log(2L + k₁ t) = log(1 / 2) < 0`, so the literal inequality of Lemma N10 fails for every `C > 0`
even under all standing hypotheses `(I-1)`, `BC¹`, `(K-1)`–`(K-3)`. -/
theorem erratum2_lemma_N10_false_at_quarter :
    IsBC1 (fun _ : E2 ↦ (1 : ℝ)) ∧
    HasK1 (fun _ : E2 ↦ (1 : ℝ)) 1 ∧
    HasK2 (fun _ : E2 ↦ (1 : ℝ)) ∧
    HasK3 (fun _ : E2 ↦ (1 : ℝ)) 1 1 ∧
    ∃ u₁ : E2 → ℝ, HasInitialData (1 / 4) 0 u₁ ∧ u₁ 0 = 1 ∧ (∀ x, 0 ≤ u₁ x) ∧
      ∀ C : ℝ, 0 < C →
        ¬ (∫ x in closedBall 0 (2 * (1 / 4) + supWaveSpeed (fun _ : E2 ↦ (1 : ℝ)) * 0),
              ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 ≤
            newtonianLocalL2 u₁ (1 / 4) +
              2 * Real.pi * C ^ 2 * l1Norm u₁ ^ 2 *
                Real.log (2 * (1 / 4) + supWaveSpeed (fun _ : E2 ↦ (1 : ℝ)) * 0)) := by
  refine ⟨isBC1_const 1, hasK1_const one_pos, hasK2_const 1, hasK3_const 1 one_pos, ?_⟩
  let b : ContDiffBump (0 : E2) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · rw [hasInitialData_iff]
    refine ⟨by norm_num, contDiff_const, b.contDiff, by simp, ?_⟩
    rw [b.support_eq]
    exact ball_subset_closedBall
  · exact b.one_of_mem_closedBall (by simp [b])
  · exact b.nonneg'
  · have hl1_pos : 0 < l1Norm b := by
      have hsupp : Function.support b ⊆ closedBall 0 (1 / 4) := by
        rw [b.support_eq]
        exact ball_subset_closedBall
      have hint_abs : Integrable (fun x : E2 ↦ |b x|) :=
        integrable_abs_of_continuous_support_subset b.continuous hsupp
      have hvol_pos : 0 < Real.pi * (1 / 8 : ℝ) ^ 2 := by positivity
      have heq_ball : ∫ _ in closedBall (0 : E2) (1 / 8), (1 : ℝ) =
          ∫ x in closedBall (0 : E2) (1 / 8), |b x| := by
        refine setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ ?_
        have hbx : b x = 1 := b.one_of_mem_closedBall hx
        simp [hbx]
      have hvol_eq : ∫ _ in closedBall (0 : E2) (1 / 8), (1 : ℝ) = Real.pi * (1 / 8 : ℝ) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_one,
          Elasticity.volume_real_closedBall_plane 0 (by norm_num)]
      have hle_full : ∫ x in closedBall (0 : E2) (1 / 8), |b x| ≤ ∫ x, |b x| :=
        setIntegral_le_integral hint_abs (ae_of_all _ fun x ↦ abs_nonneg _)
      rw [l1Norm_def]
      linarith
    intro C hC hineq
    have hrad : (2 : ℝ) * (1 / 4) + supWaveSpeed (fun _ : E2 ↦ (1 : ℝ)) * 0 = 2 * (1 / 4) := by
      ring
    have hhalf : (2 : ℝ) * (1 / 4) = 2⁻¹ := by norm_num
    rw [hrad, ← newtonianLocalL2_def, hhalf] at hineq
    have hlog_neg : Real.log (2⁻¹ : ℝ) < 0 := by
      rw [Real.log_inv]
      linarith [Real.log_pos one_lt_two]
    have hneg : 2 * Real.pi * C ^ 2 * l1Norm b ^ 2 * Real.log (2⁻¹ : ℝ) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hlog_neg
    linarith

/-- Proposition 2.7: `L²` growth bound
`‖u(t)‖ ≤ C₁ (‖u₀‖ + ‖u₁‖_∞) + C₂ √(log t) ‖u₁‖₁` for `t ≥ T₀`, with constants `T₀ > 1`,
`C₁ > 0`, `C₂ > 0` depending only on `K, k_m, L`. -/
theorem prop2_7_l2_growth {K : E2 → ℝ} {k_m L : ℝ} (hbc : IsBC1 K) (hK1 : HasK1 K k_m)
    (hL : 0 < L) :
    ∃ T₀ C₁ C₂ : ℝ, 1 < T₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ},
        HasInitialData L u₀ u₁ → IsClassicalWaveCauchy K u₀ u₁ u →
          ∀ t, T₀ ≤ t →
            l2Norm (u t) ≤
              C₁ * (l2Norm u₀ + linfNorm u₁) + C₂ * Real.sqrt (Real.log t) * l1Norm u₁ := by
  have hk_pos : 0 < k_m := ((hasK1_iff K k_m).mp hK1).1
  let k₁ : ℝ := supWaveSpeed K
  have hk₁ : 0 < k₁ := supWaveSpeed_pos hK1 hbc
  let T₀ : ℝ := max (Real.exp 1) (1 + k₁ / (2 * L))
  let C₁ : ℝ := Real.sqrt (max 1 (128 * Real.pi * L ^ 4 / k_m))
  let C₂ : ℝ := Real.sqrt (4 / (k_m * Real.pi))
  have h1_lt_e : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hT₀ : 1 < T₀ := lt_of_lt_of_le h1_lt_e (le_max_left _ _)
  have hC₁ : 0 < C₁ := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hC₂ : 0 < C₂ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨T₀, C₁, C₂, hT₀, hC₁, hC₂, ?_⟩
  intro u₀ u₁ u hinit hcauchy t ht
  have ⟨_, _, hu₁_cd, _, hsupp_u1⟩ := (hasInitialData_iff L u₀ u₁).mp hinit
  have he_le_t : Real.exp 1 ≤ t := (le_max_left _ _).trans ht
  have hkL_le_t : 1 + k₁ / (2 * L) ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := lt_trans one_pos (lt_of_lt_of_le h1_lt_e he_le_t)
  have hlog_ge1 : 1 ≤ Real.log t := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_le_t
  have hlog_nn : 0 ≤ Real.log t := by linarith
  have h2L_pos : 0 < 2 * L := by positivity
  have h2L_ne : 2 * L ≠ 0 := h2L_pos.ne'
  have hfrac_pos : 0 < (2 * L + k₁ * t) / (2 * L) := by positivity
  have hfrac_le : (2 * L + k₁ * t) / (2 * L) ≤ t ^ 2 := by
    have hmul : 1 + k₁ / (2 * L) * t ≤ t * t := by
      have h1 : t * (1 + k₁ / (2 * L)) ≤ t * t := mul_le_mul_of_nonneg_left hkL_le_t ht_pos.le
      have h2 : 1 + k₁ / (2 * L) * t ≤ t * (1 + k₁ / (2 * L)) := by
        have ht_gt1 : 1 < t := lt_of_lt_of_le h1_lt_e he_le_t
        linarith
      exact h2.trans h1
    calc (2 * L + k₁ * t) / (2 * L) = 1 + k₁ / (2 * L) * t := by field_simp
      _ ≤ t * t := hmul
      _ = t ^ 2 := by ring
  have hlog_bound : Real.log ((2 * L + k₁ * t) / (2 * L)) ≤ 2 * Real.log t := by
    calc Real.log ((2 * L + k₁ * t) / (2 * L)) ≤ Real.log (t ^ 2) :=
          Real.log_le_log hfrac_pos hfrac_le
      _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have hn7 := ineq_N7 hbc hK1 hinit hcauchy ht_pos.le
  have hn10 := lemma_N10_sharp (hu₁_cd.of_le (by norm_num)) hL hsupp_u1 hk₁.le ht_pos.le
  have hn13 := lemma_N13 (hu₁_cd.of_le (by norm_num)) hL.le hsupp_u1
  have hlog_term_le :
      (2 / Real.pi) * l1Norm u₁ ^ 2 * Real.log ((2 * L + k₁ * t) / (2 * L)) ≤
        (2 / Real.pi) * l1Norm u₁ ^ 2 * (2 * Real.log t) :=
    mul_le_mul_of_nonneg_left hlog_bound (by positivity)
  have hrearr : (2 / Real.pi) * l1Norm u₁ ^ 2 * (2 * Real.log t) =
      (4 / Real.pi) * Real.log t * l1Norm u₁ ^ 2 := by ring
  have hgrad_bound :
      ∫ x in closedBall 0 (2 * L + k₁ * t), ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 ≤
        128 * Real.pi * L ^ 4 * linfNorm u₁ ^ 2 +
          (4 / Real.pi) * Real.log t * l1Norm u₁ ^ 2 := by
    linarith [hn10, hn13, hlog_term_le, hrearr]
  have hk_inv_nn : 0 ≤ 1 / k_m := by positivity
  have hkm_scaled := mul_le_mul_of_nonneg_left hgrad_bound hk_inv_nn
  have heq1 : (1 / k_m) * (128 * Real.pi * L ^ 4 * linfNorm u₁ ^ 2 +
      (4 / Real.pi) * Real.log t * l1Norm u₁ ^ 2) =
      (128 * Real.pi * L ^ 4 / k_m) * linfNorm u₁ ^ 2 +
        (4 / (k_m * Real.pi)) * Real.log t * l1Norm u₁ ^ 2 := by ring
  rw [heq1] at hkm_scaled
  change l2Norm (u t) ^ 2 ≤
      l2Norm u₀ ^ 2 + (1 / k_m) * ∫ x in closedBall 0 (2 * L + k₁ * t),
        ‖∇ (scalarNewtonianPotential u₁) x‖ ^ 2 at hn7
  have hsq_bound : l2Norm (u t) ^ 2 ≤
      l2Norm u₀ ^ 2 + (128 * Real.pi * L ^ 4 / k_m) * linfNorm u₁ ^ 2 +
        (4 / (k_m * Real.pi)) * Real.log t * l1Norm u₁ ^ 2 :=
    hn7.trans (by linarith [hkm_scaled])
  have hlinf_nn : 0 ≤ linfNorm u₁ :=
    linfNorm_nonneg (bddAbove_abs_of_continuous_support_subset hu₁_cd.continuous hsupp_u1)
  have hl2u0_nn : 0 ≤ l2Norm u₀ := l2Norm_nonneg u₀
  have hl1_nn : 0 ≤ l1Norm u₁ := l1Norm_nonneg u₁
  have hC₁_sq : C₁ ^ 2 = max 1 (128 * Real.pi * L ^ 4 / k_m) :=
    Real.sq_sqrt (by positivity)
  have hC₂_sq : C₂ ^ 2 = 4 / (k_m * Real.pi) :=
    Real.sq_sqrt (by positivity)
  have hterm1 : l2Norm u₀ ^ 2 + (128 * Real.pi * L ^ 4 / k_m) * linfNorm u₁ ^ 2 ≤
      (C₁ * (l2Norm u₀ + linfNorm u₁)) ^ 2 := by
    have hA1 : 1 ≤ C₁ ^ 2 := hC₁_sq ▸ le_max_left _ _
    have hA2 : 128 * Real.pi * L ^ 4 / k_m ≤ C₁ ^ 2 := hC₁_sq ▸ le_max_right _ _
    have h1 : l2Norm u₀ ^ 2 ≤ C₁ ^ 2 * l2Norm u₀ ^ 2 := by
      nlinarith [sq_nonneg (l2Norm u₀)]
    have h2 : (128 * Real.pi * L ^ 4 / k_m) * linfNorm u₁ ^ 2 ≤ C₁ ^ 2 * linfNorm u₁ ^ 2 :=
      mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
    have hcross : 0 ≤ 2 * C₁ ^ 2 * l2Norm u₀ * linfNorm u₁ := by positivity
    nlinarith
  have hterm2 : (4 / (k_m * Real.pi)) * Real.log t * l1Norm u₁ ^ 2 =
      (C₂ * Real.sqrt (Real.log t) * l1Norm u₁) ^ 2 := by
    have hlog_sq : Real.sqrt (Real.log t) ^ 2 = Real.log t := Real.sq_sqrt hlog_nn
    calc (4 / (k_m * Real.pi)) * Real.log t * l1Norm u₁ ^ 2
        = C₂ ^ 2 * Real.sqrt (Real.log t) ^ 2 * l1Norm u₁ ^ 2 := by rw [hC₂_sq, hlog_sq]
      _ = (C₂ * Real.sqrt (Real.log t) * l1Norm u₁) ^ 2 := by ring
  let X : ℝ := C₁ * (l2Norm u₀ + linfNorm u₁)
  let Y : ℝ := C₂ * Real.sqrt (Real.log t) * l1Norm u₁
  have hX_nn : 0 ≤ X := by positivity
  have hY_nn : 0 ≤ Y := by positivity
  have hsum_sq : l2Norm (u t) ^ 2 ≤ (X + Y) ^ 2 := by
    have h2XY : 0 ≤ 2 * X * Y := by positivity
    linarith [hsq_bound, hterm1, hterm2]
  exact le_of_sq_le_sq hsum_sq (add_nonneg hX_nn hY_nn)

end LemmaN10AndProp27

end Papers.arxiv_2509_13640

end
