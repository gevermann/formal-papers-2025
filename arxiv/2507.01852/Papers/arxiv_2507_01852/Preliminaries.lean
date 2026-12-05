/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Koto Omiloli, Ayobami
   Olajube, Olugbenga Anubi, "Predictive Energy Management for Mitigating Load Altering Attacks
   for Islanded Microgrids Using Battery Energy Storage Systems", arXiv:2507.01852,
   https://arxiv.org/abs/2507.01852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SqrtDissipation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import PaperLib.Analysis.ODE.FilippovSignum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Preliminaries for Islanded Microgrid LAA Mitigation

Euclidean vector norm inequalities, the 2x2 quadrature rotation matrix `J`, and a
finite-time reaching Lyapunov comparison principle for nonnegative absolutely continuous
functionals satisfying `(1 / 2) * deriv V t ≤ -m * V t - c * √(V t)`.

## Main declarations

- `Papers.arxiv_2507_01852.norm_le_sum_abs`: $\ell^2 \le \ell^1$ norm inequality on
  `EuclideanSpace ℝ ι`.
- `Papers.arxiv_2507_01852.sum_abs_le_sqrt_mul_norm`: $\ell^1 \le \sqrt{|\iota|}\,\ell^2$
  Cauchy–Schwarz bound on `EuclideanSpace ℝ ι`.
- `Papers.arxiv_2507_01852.skewJ`, `Papers.arxiv_2507_01852.skewJCLM`: the 2x2
  skew-symmetric quadrature rotation matrix and its continuous linear endomorphism on
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2507_01852.skewJ_inner_eq`, `Papers.arxiv_2507_01852.skewJ_inner_skew`,
  `Papers.arxiv_2507_01852.skewJ_inner_self`, `Papers.arxiv_2507_01852.skewJCLM_sq`,
  `Papers.arxiv_2507_01852.norm_skewJCLM`: algebraic and inner-product identities for `skewJ`.
- `Papers.arxiv_2507_01852.sqrt_le_exp_sub_div_of_pos_ac_deriv_le_Icc`,
  `Papers.arxiv_2507_01852.sqrt_le_max_zero_exp_sub_div_of_local_ac_deriv_le`,
  `Papers.arxiv_2507_01852.finiteTimeReachingTime`,
  `Papers.arxiv_2507_01852.eq_zero_of_finiteTimeReaching`: finite-time reaching upper bound
  and forward invariance under negative-square-root dissipation.

## Source correspondence

- `main.tex` (arXiv:2507.01852, Section 2
  `\label{sec:notations_laa}`, lines 90–94): Euclidean inner product, 1-norm, 2-norm, and `J`.
- Auxiliary finite-time reaching comparison lemma supporting Section 3.2 (lines 254–276).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2507_01852

/-! ### 1. Euclidean Norm Inequalities -/

section EuclideanNorms

/-- On `EuclideanSpace ℝ ι`, the Euclidean $2$-norm is bounded by the $\ell^1$ norm
`∑ i, |x.ofLp i|`. -/
theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i : ι, |x.ofLp i| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : ι, ‖x i‖ ^ 2 ≤ (∑ j : ι, |x.ofLp j|) * |x.ofLp i| := fun i ↦ by
    have hi : |x.ofLp i| ≤ ∑ j : ι, |x.ofLp j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (x.ofLp j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    have hsq : |x i| ^ 2 = |x.ofLp i| * |x.ofLp i| := sq _
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  calc ∑ i : ι, ‖x i‖ ^ 2
      ≤ ∑ i : ι, (∑ j : ι, |x.ofLp j|) * |x.ofLp i| :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ j : ι, |x.ofLp j|) ^ 2 := by
        rw [← Finset.mul_sum, sq]

/-- On `EuclideanSpace ℝ ι`, the $\ell^1$ norm satisfies
`∑ i, |x.ofLp i| ≤ √(Fintype.card ι) * ‖x‖`. -/
theorem sum_abs_le_sqrt_mul_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, |x.ofLp i| ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  have hsq : (∑ i : ι, |x.ofLp i|) ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |x.ofLp i|)
    have heq : (∑ i : ι, (1 : ℝ) * |x.ofLp i|) ^ 2 = (∑ i : ι, |x.ofLp i|) ^ 2 := by
      simp
    have hones : ∑ _i : ι, (1 : ℝ) ^ 2 = (Fintype.card ι : ℝ) := by simp
    have hnorm : ∑ i : ι, |x.ofLp i| ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
    rw [heq, hones, hnorm] at hcs
    exact hcs
  have hrhs_nn : 0 ≤ Real.sqrt (Fintype.card ι) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine le_of_sq_le_sq ?_ hrhs_nn
  calc (∑ i : ι, |x.ofLp i|) ^ 2
      ≤ (Fintype.card ι : ℝ) * ‖x‖ ^ 2 := hsq
    _ = (Real.sqrt (Fintype.card ι)) ^ 2 * ‖x‖ ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    _ = (Real.sqrt (Fintype.card ι) * ‖x‖) ^ 2 := by ring

end EuclideanNorms

/-! ### 2. Quadrature Rotation Matrix `J` -/

section SkewMatrix

/-- The $2 \times 2$ quadrature skew-symmetric rotation matrix
`J = [[0, 1], [-1, 0]]`. -/
def skewJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 1 else 0)
    else (if j = 0 then -1 else 0)

/-- Definitional unfolding of `skewJ`. -/
theorem skewJ_def :
    skewJ = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then -1 else 0)) := rfl

@[simp, grind =]
theorem skewJ_apply (i j : Fin 2) :
    skewJ i j = if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then -1 else 0) := rfl

@[simp]
theorem skewJ_transpose : skewJᵀ = -skewJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewJ_def]

@[simp]
theorem skewJ_mul_self : skewJ * skewJ = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, skewJ_def]

/-- Continuous linear endomorphism induced by `skewJ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def skewJCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin skewJ).toContinuousLinearMap

/-- Definitional unfolding of `skewJCLM`. -/
theorem skewJCLM_def :
    skewJCLM = (Matrix.toEuclideanLin skewJ).toContinuousLinearMap := rfl

@[simp, grind =]
theorem skewJCLM_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (skewJCLM x).ofLp i = if i = 0 then x.ofLp 1 else -x.ofLp 0 := by
  change (skewJ *ᵥ x.ofLp) i = _
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, skewJ_def]

/-- Componentwise inner product `⟪x, skewJCLM y⟫_ℝ = x₀ y₁ - x₁ y₀`. -/
theorem skewJ_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, skewJCLM y⟫_ℝ = x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  have h0 : (skewJCLM y) 0 = y.ofLp 1 := by simp
  have h1 : (skewJCLM y) 1 = -y.ofLp 0 := by simp
  change (skewJCLM y) 0 * x.ofLp 0 + (skewJCLM y) 1 * x.ofLp 1 = _
  rw [h0, h1]
  ring

/-- Skew-symmetry of `skewJCLM` under the Euclidean inner product: `⟪x, J y⟫ = -⟪J x, y⟫`. -/
theorem skewJ_inner_skew (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, skewJCLM y⟫_ℝ = -⟪skewJCLM x, y⟫_ℝ := by
  rw [skewJ_inner_eq, real_inner_comm y (skewJCLM x), skewJ_inner_eq]
  ring

/-- Orthogonality of `skewJCLM`: `⟪x, skewJCLM x⟫_ℝ = 0`. -/
@[simp]
theorem skewJ_inner_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, skewJCLM x⟫_ℝ = 0 := by
  rw [skewJ_inner_eq]; ring

/-- Squared rotation identity: `skewJCLM (skewJCLM x) = -x`. -/
@[simp]
theorem skewJCLM_sq (x : EuclideanSpace ℝ (Fin 2)) :
    skewJCLM (skewJCLM x) = -x := by
  ext i
  fin_cases i
  · change (skewJCLM (skewJCLM x)).ofLp 0 = -x.ofLp 0
    simp [skewJCLM_apply]
  · change (skewJCLM (skewJCLM x)).ofLp 1 = -x.ofLp 1
    simp [skewJCLM_apply]

/-- Norm preservation for `skewJCLM`: `‖skewJCLM x‖ = ‖x‖`. -/
@[simp]
theorem norm_skewJCLM (x : EuclideanSpace ℝ (Fin 2)) :
    ‖skewJCLM x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (skewJCLM x) 0 = x.ofLp 1 := by simp
    have h1 : (skewJCLM x) 1 = -x.ofLp 0 := by simp
    change ‖(skewJCLM x) 0‖ ^ 2 + ‖(skewJCLM x) 1‖ ^ 2 ≤ ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    rw [h0, h1, norm_neg]; linarith
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (skewJCLM x) 0 = x.ofLp 1 := by simp
    have h1 : (skewJCLM x) 1 = -x.ofLp 0 := by simp
    change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ ‖(skewJCLM x) 0‖ ^ 2 + ‖(skewJCLM x) 1‖ ^ 2
    rw [h0, h1, norm_neg]; linarith

end SkewMatrix

/-! ### 3. Finite-Time Reaching Lyapunov Comparison -/

section FiniteTimeReaching

private lemma antitoneOn_of_ac_deriv_nonpos {V : ℝ → ℝ} {a b m c : ℝ}
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hV_ac : ODE.IsAbsolutelyContinuousOn V a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      (1 / 2) * deriv V t ≤ -m * V t - c * Real.sqrt (V t)) :
    AntitoneOn V (Icc a b) := by
  intro s hs t ht hst
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hV_st : ODE.IsAbsolutelyContinuousOn V s t :=
    hV_ac.mono hs.1 hst ht.2
  have hderiv_nonpos : ∀ᵐ r ∂volume.restrict (Icc s t), deriv V r ≤ 0 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hderiv
    filter_upwards [ae_restrict_mem measurableSet_Icc, h1] with r hr hineq
    have hV_r : 0 ≤ V r := hV_nn r (hsub hr)
    have hsq_r : 0 ≤ Real.sqrt (V r) := Real.sqrt_nonneg _
    nlinarith
  exact ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hst hV_st hderiv_nonpos

/-- Tight finite-time reaching exponential envelope on `[a, b]` whenever `0 < V t`:
if `V : ℝ → ℝ` is nonnegative and absolutely continuous on `[a, b]` (`a ≤ b`) and satisfies
`(1 / 2) * deriv V t ≤ -m * V t - c * Real.sqrt (V t)` almost everywhere on `[a, b]` (`0 < m`,
`0 ≤ c`), then for any `t ∈ Icc a b` with `0 < V t`,
`Real.sqrt (V t) ≤ Real.exp (-m * (t - a)) * (Real.sqrt (V a) + c / m) - c / m`. -/
theorem sqrt_le_exp_sub_div_of_pos_ac_deriv_le_Icc {V : ℝ → ℝ} {a b m c : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hc : 0 ≤ c)
    (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t) (hV_ac : ODE.IsAbsolutelyContinuousOn V a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      (1 / 2) * deriv V t ≤ -m * V t - c * Real.sqrt (V t))
    {t : ℝ} (ht : t ∈ Icc a b) (hVt_pos : 0 < V t) :
    Real.sqrt (V t) ≤
      Real.exp (-m * (t - a)) * (Real.sqrt (V a) + c / m) - c / m := by
  have hanti := antitoneOn_of_ac_deriv_nonpos hm.le hc hV_nn hV_ac hderiv
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hVs_pos : ∀ s ∈ Icc a t, 0 < V s := fun s hs ↦
    lt_of_lt_of_le hVt_pos (hanti (hsub hs) ht hs.2)
  have hV_ac_t : AbsolutelyContinuousOnInterval V a t :=
    (hV_ac.mono le_rfl ht.1 ht.2).absolutelyContinuousOnInterval ht.1
  let W : ℝ → ℝ := fun s ↦ Real.exp (m * (s - a)) * Real.sqrt (V s)
  have hsqrt_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.sqrt (V s)) a t :=
    hV_ac_t.comp_of_contDiffAt fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ Real.contDiffAt_sqrt (hVs_pos s (uIcc_of_le ht.1 ▸ hs)).ne'
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (m * (s - a))) a t := by
    have hsmooth : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (m * (s - a))) :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hid : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) a t :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    exact hid.comp_of_contDiffAt fun _ _ ↦ hsmooth.contDiffAt
  have hW_ac : AbsolutelyContinuousOnInterval W a t := hexp_ac.mul hsqrt_ac
  have hW_deriv_le : ∀ᵐ s ∂volume.restrict (Icc a t),
      deriv W s ≤ -(c * Real.exp (m * (s - a))) := by
    have hae_V : ∀ᵐ s ∂volume.restrict (Icc a t), HasDerivAt V (deriv V s) s :=
      ae_restrict_of_ae_restrict_of_subset hsub (hV_ac.ae_hasDerivAt_deriv hab)
    have hae_ineq := ae_restrict_of_ae_restrict_of_subset hsub hderiv
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_V, hae_ineq] with s hs hdV hineq
    have hpos : 0 < V s := hVs_pos s hs
    have hsq_pos : 0 < Real.sqrt (V s) := Real.sqrt_pos.mpr hpos
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (m * (r - a)))
        (m * Real.exp (m * (s - a))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).sub_const a).const_mul m).exp
    have hd_sqrt : HasDerivAt (fun r ↦ Real.sqrt (V r))
        (deriv V s / (2 * Real.sqrt (V s))) s :=
      ((Real.hasDerivAt_sqrt hpos.ne').comp s hdV).congr_deriv (by ring)
    have hdW : HasDerivAt W
        (Real.exp (m * (s - a)) *
          ((m * V s + (1 / 2) * deriv V s) / Real.sqrt (V s))) s := by
      refine (hd_exp.mul hd_sqrt).congr_deriv ?_
      have hsq_eq : Real.sqrt (V s) * Real.sqrt (V s) = V s := Real.mul_self_sqrt hpos.le
      field_simp [hsq_pos.ne']
      nlinarith [hsq_eq]
    rw [hdW.deriv]
    have hfrac_le : (m * V s + (1 / 2) * deriv V s) / Real.sqrt (V s) ≤ -c := by
      rw [div_le_iff₀ hsq_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfrac_le (Real.exp_nonneg (m * (s - a)))
    linarith
  have hrhs_int : IntervalIntegrable (fun s ↦ -(c * Real.exp (m * (s - a)))) volume a t :=
    (continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.neg).intervalIntegrable a t
  have hint_le : W t - W a ≤ ∫ s in a..t, -(c * Real.exp (m * (s - a))) := by
    rw [← hW_ac.integral_deriv_eq_sub_of_finiteDimensional]
    exact intervalIntegral.integral_mono_ae_restrict ht.1
      hW_ac.intervalIntegrable_deriv_of_finiteDimensional hrhs_int hW_deriv_le
  have hrhs_eval : ∫ s in a..t, -(c * Real.exp (m * (s - a))) =
      -(c / m) * (Real.exp (m * (t - a)) - 1) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -(c / m) * Real.exp (m * (s - a)))
      (f' := fun s ↦ -(c * Real.exp (m * (s - a))))
      (fun s _ ↦ by
        have hd : HasDerivAt (fun r ↦ Real.exp (m * (r - a)))
            (m * Real.exp (m * (s - a))) s := by
          simpa [mul_comm] using (((hasDerivAt_id s).sub_const a).const_mul m).exp
        exact (hd.const_mul (-(c / m))).congr_deriv (by field_simp [hm.ne']))
      hrhs_int
    rw [hftc]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  rw [hrhs_eval] at hint_le
  have hWa : W a = Real.sqrt (V a) := by simp [W]
  have hWt_le : Real.exp (m * (t - a)) * Real.sqrt (V t) ≤
      (Real.sqrt (V a) + c / m) - (c / m) * Real.exp (m * (t - a)) := by
    dsimp only [W] at hint_le; linarith [hWa]
  have hmul := mul_le_mul_of_nonneg_left hWt_le (Real.exp_nonneg (-m * (t - a)))
  have hexp_cancel : Real.exp (-m * (t - a)) * Real.exp (m * (t - a)) = 1 := by
    rw [← Real.exp_add]; simp [neg_mul]
  calc Real.sqrt (V t)
      = Real.exp (-m * (t - a)) * (Real.exp (m * (t - a)) * Real.sqrt (V t)) := by
          rw [← mul_assoc, hexp_cancel, one_mul]
    _ ≤ Real.exp (-m * (t - a)) *
          ((Real.sqrt (V a) + c / m) - (c / m) * Real.exp (m * (t - a))) := hmul
    _ = Real.exp (-m * (t - a)) * (Real.sqrt (V a) + c / m) - c / m := by
          linear_combination -(c / m) * hexp_cancel

/-- Clamped finite-time reaching envelope on `[a, b]`: under the hypotheses of
`sqrt_le_exp_sub_div_of_pos_ac_deriv_le_Icc`,
`Real.sqrt (V t) ≤ max 0 (Real.exp (-m * (t - a)) * (Real.sqrt (V a) + c / m) - c / m)`
for every `t ∈ Icc a b`. -/
theorem sqrt_le_max_zero_exp_sub_div_of_ac_deriv_le_Icc {V : ℝ → ℝ} {a b m c : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hc : 0 ≤ c)
    (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t) (hV_ac : ODE.IsAbsolutelyContinuousOn V a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      (1 / 2) * deriv V t ≤ -m * V t - c * Real.sqrt (V t)) :
    ∀ t ∈ Icc a b,
      Real.sqrt (V t) ≤
        max 0 (Real.exp (-m * (t - a)) * (Real.sqrt (V a) + c / m) - c / m) := by
  intro t ht
  rcases eq_or_lt_of_le (hV_nn t ht) with h0 | hpos
  · rw [← h0, Real.sqrt_zero]; exact le_max_left _ _
  · exact (sqrt_le_exp_sub_div_of_pos_ac_deriv_le_Icc hab hm hc hV_nn hV_ac hderiv ht hpos).trans
      (le_max_right _ _)

/-- Half-line finite-time reaching envelope on `[0, ∞)`: if `V` is nonnegative on `[0, ∞)`,
absolutely continuous on every `[0, T]` (`T ≥ 0`), and satisfies
`(1 / 2) * deriv V t ≤ -m * V t - c * Real.sqrt (V t)` almost everywhere on `Ici 0` (`0 < m`,
`0 ≤ c`), then for all `t ≥ 0`,
`Real.sqrt (V t) ≤ max 0 (Real.exp (-m * t) * (Real.sqrt (V 0) + c / m) - c / m)`. -/
theorem sqrt_le_max_zero_exp_sub_div_of_local_ac_deriv_le {V : ℝ → ℝ} {m c : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hV_nn : ∀ t ≥ 0, 0 ≤ V t)
    (hV_ac : ∀ T ≥ 0, ODE.IsAbsolutelyContinuousOn V 0 T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici 0),
      (1 / 2) * deriv V t ≤ -m * V t - c * Real.sqrt (V t)) :
    ∀ t ≥ 0,
      Real.sqrt (V t) ≤
        max 0 (Real.exp (-m * t) * (Real.sqrt (V 0) + c / m) - c / m) := by
  intro t ht
  simpa only [sub_zero] using
    sqrt_le_max_zero_exp_sub_div_of_ac_deriv_le_Icc ht hm hc (fun s hs ↦ hV_nn s hs.1) (hV_ac t ht)
      (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hderiv) t ⟨ht, le_rfl⟩

/-- Finite-time reaching upper bound
`t_r = -(1 / m) * Real.log ((c / m) / (r₀ + c / m))` associated with the differential inequality
`(1 / 2) * V' ≤ -m * V - c * √V` when `√(V 0) = r₀`. -/
noncomputable def finiteTimeReachingTime (m c r₀ : ℝ) : ℝ :=
  -(1 / m) * Real.log ((c / m) / (r₀ + c / m))

/-- Definitional unfolding of `finiteTimeReachingTime`. -/
theorem finiteTimeReachingTime_def (m c r₀ : ℝ) :
    finiteTimeReachingTime m c r₀ = -(1 / m) * Real.log ((c / m) / (r₀ + c / m)) := rfl

/-- For `0 < m`, `0 < c`, and `0 < r₀`, the logarithmic argument
`(c / m) / (r₀ + c / m)` lies strictly in `(0, 1)`. -/
theorem finiteTimeReaching_ratio_mem_Ioo {m c r₀ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hr₀ : 0 < r₀) :
    (c / m) / (r₀ + c / m) ∈ Ioo (0 : ℝ) 1 := by
  have hcm : 0 < c / m := div_pos hc hm
  have hden : 0 < r₀ + c / m := add_pos hr₀ hcm
  exact ⟨div_pos hcm hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Whenever `0 < m`, `0 < c`, and `0 ≤ r₀`, `finiteTimeReachingTime m c r₀` is nonnegative (and
strictly positive when `0 < r₀`). -/
theorem finiteTimeReachingTime_nonneg {m c r₀ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hr₀ : 0 ≤ r₀) :
    0 ≤ finiteTimeReachingTime m c r₀ := by
  rw [finiteTimeReachingTime_def]
  have hcm : 0 < c / m := div_pos hc hm
  have hden : 0 < r₀ + c / m := add_pos_of_nonneg_of_pos hr₀ hcm
  have hpos : 0 < (c / m) / (r₀ + c / m) := div_pos hcm hden
  have hle1 : (c / m) / (r₀ + c / m) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hlog : Real.log ((c / m) / (r₀ + c / m)) ≤ 0 := Real.log_nonpos hpos.le hle1
  nlinarith [div_pos one_pos hm]

/-- **Finite-time reaching and forward invariance at zero**: under
`(1 / 2) * deriv V t ≤ -m * V t - c * Real.sqrt (V t)` almost everywhere on `[0, ∞)` with
`0 < m` and `0 < c`, the functional `V` vanishes identically for all
`t ≥ finiteTimeReachingTime m c (Real.sqrt (V 0))`. -/
theorem eq_zero_of_finiteTimeReaching {V : ℝ → ℝ} {m c : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hV_nn : ∀ t ≥ 0, 0 ≤ V t)
    (hV_ac : ∀ T ≥ 0, ODE.IsAbsolutelyContinuousOn V 0 T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici 0),
      (1 / 2) * deriv V t ≤ -m * V t - c * Real.sqrt (V t)) :
    ∀ t ≥ finiteTimeReachingTime m c (Real.sqrt (V 0)), V t = 0 := by
  intro t ht_ge
  have htr_nn : 0 ≤ finiteTimeReachingTime m c (Real.sqrt (V 0)) :=
    finiteTimeReachingTime_nonneg hm hc (Real.sqrt_nonneg _)
  have ht_nn : 0 ≤ t := htr_nn.trans ht_ge
  by_contra hne
  have ht_pos : 0 < V t := lt_of_le_of_ne (hV_nn t ht_nn) (Ne.symm hne)
  have hbound := sqrt_le_exp_sub_div_of_pos_ac_deriv_le_Icc ht_nn hm hc.le
    (fun s hs ↦ hV_nn s hs.1) (hV_ac t ht_nn)
    (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hderiv) ⟨ht_nn, le_rfl⟩ ht_pos
  rw [sub_zero] at hbound
  have hcm : 0 < c / m := div_pos hc hm
  have hden : 0 < Real.sqrt (V 0) + c / m :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hcm
  have hratio_pos : 0 < (c / m) / (Real.sqrt (V 0) + c / m) := div_pos hcm hden
  have hmt : Real.log ((c / m) / (Real.sqrt (V 0) + c / m)) ≥ -m * t := by
    have hmul := mul_le_mul_of_nonneg_left ht_ge hm.le
    rw [finiteTimeReachingTime_def] at hmul
    have hcancel : m * (-(1 / m) * Real.log ((c / m) / (Real.sqrt (V 0) + c / m))) =
        -Real.log ((c / m) / (Real.sqrt (V 0) + c / m)) := by
      field_simp [hm.ne']
    linarith
  have hexp_le : Real.exp (-m * t) ≤ (c / m) / (Real.sqrt (V 0) + c / m) := by
    calc Real.exp (-m * t)
        ≤ Real.exp (Real.log ((c / m) / (Real.sqrt (V 0) + c / m))) := Real.exp_le_exp.mpr hmt
      _ = (c / m) / (Real.sqrt (V 0) + c / m) := Real.exp_log hratio_pos
  have hrhs_le : Real.exp (-m * t) * (Real.sqrt (V 0) + c / m) - c / m ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_right hexp_le hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at h1
    linarith
  have hsqrt_pos : 0 < Real.sqrt (V t) := Real.sqrt_pos.mpr ht_pos
  linarith

end FiniteTimeReaching

end Papers.arxiv_2507_01852
