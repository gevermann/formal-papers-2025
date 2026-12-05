/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Pontus Giselsson, "The
   Symmetry Coefficient of Positively Homogeneous Functions", arXiv:2504.18296,
   https://arxiv.org/abs/2504.18296. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18296.PosHomogeneous
public import Papers.arxiv_2504_18296.Symmetry1D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Higher-Dimensional Power Symmetry Coefficients (Section 5 of arXiv:2504.18296)

Formalization of Section 5 (`sections/5_The_Symmetry_Coefficient_of_nd.tex`, lines 1–105) of Max
Nilsson and Pontus Giselsson, *The Symmetry Coefficient of Positively Homogeneous Functions*
(`arXiv:2504.18296`):

1. **Corollary 5.1 (`bregmanSymmetryCoeff_lpNormPow`)**: `α(‖·‖_p^p) = α(|·|^p)` for `p > 1`
   and `[NeZero n]`.
2. **Theorem 5.2 (`bregmanSymmetryCoeff_l2NormPow`, `bregmanSymmetryCoeff_l2NormPow_of_neZero`)**:
   `α(‖·‖_2^p) = α(|·|^p)` for `p > 1` and `n ≥ 2` (and all `[NeZero n]`), proved via the
   two-parameter ratio `F_p(u, r)` on `([0, ∞) × [-1, 1]) \ {(1, 1)}`, its monotonicity in `r`
   via `G_{1,p}, G_{2,p}` and the mean value theorem, and reduction to the 1D function `f_p`.
3. **Theorem 5.3 (`symmetry_sum_normPow`)**: `α(∑_{i=1}^m λ_i ‖·‖_{r_i}^{p_i}) = min(α(|·|^{p_1}),
   α(|·|^{p_m}))` for `1 < p_1 < p_2 ≤ ... ≤ p_{m-1} < p_m`, `λ_i > 0`, and `r_i ∈ {2, p_i}`.
-/

public section

namespace Papers.arxiv_2504_18296

open Filter Metric Set Topology
open PaperLib
open PaperLib.Optimization (bregmanSymmetryCoeff bregmanSymmetryCoeff_def erealBregmanDiv)
open VariationalAnalysis (InGamma0 IsLegendre)
open scoped InnerProductSpace Topology

/-! ### 1. Power-Norm Equivalences and Corollary 5.1 (`p norm simple`) -/

section LpNormPow

private lemma coe_finset_sum_nd {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- For `p = 2`, the Euclidean power potential `l2NormPow n 2` equals the separable power
potential `lpNormPow n 2` on `EuclideanSpace ℝ (Fin n)`. -/
theorem l2NormPow_two_eq_lpNormPow_two (n : ℕ) : l2NormPow n 2 = lpNormPow n 2 := by
  funext x
  simp only [l2NormPow_apply, lpNormPow_apply, EReal.coe_eq_coe_iff, Real.rpow_two]
  rw [← real_inner_self_eq_norm_sq x, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← sq, sq_abs]

/-- In dimension `1`, `l2NormPow 1 p` equals `lpNormPow 1 p` for every exponent `p : ℝ`. -/
theorem l2NormPow_one_eq_lpNormPow_one (p : ℝ) : l2NormPow 1 p = lpNormPow 1 p := by
  funext x
  simp only [l2NormPow_apply, lpNormPow_apply, EReal.coe_eq_coe_iff, Fin.sum_univ_one,
    Fin.isValue]
  have hnorm_sq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq x, PiLp.inner_apply, Fin.sum_univ_one]
    simp [sq_abs]
  have hnorm_eq : ‖x‖ = |x 0| := by
    nlinarith [norm_nonneg x, abs_nonneg (x 0)]
  rw [hnorm_eq]

/-- **Corollary 5.1 (`p norm simple`)**: for `n ≥ 1` and `p > 1`,
`bregmanSymmetryCoeff (lpNormPow n p) = bregmanSymmetryCoeff (absPow p)`. -/
theorem bregmanSymmetryCoeff_lpNormPow {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p) :
    bregmanSymmetryCoeff (lpNormPow n p) = bregmanSymmetryCoeff (absPow p) := by
  rw [show lpNormPow n p = fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, absPow p (x i) from
    funext fun x ↦ by simp only [lpNormPow_apply, absPow_apply]; exact coe_finset_sum_nd _ _]
  rw [(symmetry_when_separable (fun _ : Fin n ↦ inGamma0_and_isLegendre_absPow hp)).2]
  exact Finset.inf'_const Finset.univ_nonempty _

end LpNormPow

/-! ### 2. Auxiliary Analysis for Theorem 5.2 (`F_p`, `G_{1,p}`, `G_{2,p}`) -/

section L2NormPowHelpers

private def kDom : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 ≤ z.1 ∧ z.2 ∈ Set.Icc (-1) 1 ∧ ¬(z.1 = 1 ∧ z.2 = 1)}

private noncomputable def FpNum (p u r : ℝ) : ℝ :=
  u ^ p - p * r * u + (p - 1)

private noncomputable def FpDen (p u r : ℝ) : ℝ :=
  (p - 1) * u ^ p - p * r * u ^ (p - 1) + 1

private noncomputable def Fp (p u r : ℝ) : ℝ :=
  FpNum p u r / FpDen p u r

private lemma real_inner_eq_norm_mul_norm_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) {y : E} (hy : y ≠ 0) :
    ∃ r ∈ Set.Icc (-1 : ℝ) 1, ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * r := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
  · have hpos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    refine ⟨⟪x, y⟫_ℝ / (‖x‖ * ‖y‖), ?_, (mul_div_cancel₀ _ hpos.ne').symm⟩
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_real_inner_le_norm x y

private lemma mem_kDom_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hxy : x ≠ y) (hy : y ≠ 0) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (hinner : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * r) :
    (‖x‖ / ‖y‖, r) ∈ kDom := by
  refine ⟨div_nonneg (norm_nonneg x) (norm_nonneg y), hr, ?_⟩
  rintro ⟨hu1, rfl⟩
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hnorm : ‖x‖ = ‖y‖ := (div_eq_one_iff_eq hyn).mp hu1
  have hdiff_sq : ‖x - y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hinner, hnorm]; ring
  exact hxy (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)))

private lemma erealBregmanDiv_l2NormPow_formula {n : ℕ} {p : ℝ} (hp : 1 < p)
    (x y : EuclideanSpace ℝ (Fin n)) :
    erealBregmanDiv (l2NormPow n p) x y =
      ‖x‖ ^ p + (p - 1) * ‖y‖ ^ p - p * ‖y‖ ^ (p - 2) * ⟪y, x⟫_ℝ := by
  have hdiff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (l2NormPow n p z).toReal) y :=
    by
    by_cases hy : y = 0
    · exact hy ▸ (hasGradientAt_l2NormPow_toReal_zero hp).differentiableAt
    · exact (hasGradientAt_l2NormPow_toReal_of_ne_zero hy).differentiableAt
  rw [Optimization.erealBregmanDiv_eq_inner hdiff x, toReal_l2NormPow, toReal_l2NormPow,
    gradient_l2NormPow_toReal hp y, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  by_cases hy : y = 0
  · subst hy
    rw [norm_zero, Real.zero_rpow (by linarith : p ≠ 0), inner_zero_left]
    ring
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hpow : ‖y‖ ^ (p - 2) * ‖y‖ ^ 2 = ‖y‖ ^ p := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hyn]
      congr 1; ring
    linear_combination p * hpow

private lemma erealBregmanDiv_l2NormPow_left_eq {n : ℕ} {p : ℝ} (hp : 1 < p)
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) {r : ℝ}
    (hinner : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * r) :
    erealBregmanDiv (l2NormPow n p) x y = ‖y‖ ^ p * FpNum p (‖x‖ / ‖y‖) r := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [erealBregmanDiv_l2NormPow_formula hp x y, real_inner_comm, hinner]
  have hxp : ‖x‖ ^ p = ‖y‖ ^ p * (‖x‖ / ‖y‖) ^ p := by
    rw [Real.div_rpow (norm_nonneg x) hyn.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyn p).ne']
  have hy_pow : ‖y‖ ^ (p - 2) * ‖y‖ = ‖y‖ ^ (p - 1) := by
    rw [← Real.rpow_add_one hyn.ne']; congr 1; ring
  have hy_p : ‖y‖ ^ (p - 1) * ‖y‖ = ‖y‖ ^ p := by
    rw [← Real.rpow_add_one hyn.ne', sub_add_cancel]
  have hterm : p * ‖y‖ ^ (p - 2) * (‖x‖ * ‖y‖ * r) =
      ‖y‖ ^ p * (p * r * (‖x‖ / ‖y‖)) := by
    calc
      p * ‖y‖ ^ (p - 2) * (‖x‖ * ‖y‖ * r)
          = p * r * ‖x‖ * (‖y‖ ^ (p - 2) * ‖y‖) := by ring
      _ = p * r * ‖x‖ * ‖y‖ ^ (p - 1) := by rw [hy_pow]
      _ = p * r * (‖x‖ / ‖y‖) * (‖y‖ ^ (p - 1) * ‖y‖) := by
            field_simp [hyn.ne']
      _ = ‖y‖ ^ p * (p * r * (‖x‖ / ‖y‖)) := by rw [hy_p]; ring
  rw [hxp, hterm]
  dsimp only [FpNum]
  ring

private lemma erealBregmanDiv_l2NormPow_right_eq {n : ℕ} {p : ℝ} (hp : 1 < p)
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) {r : ℝ}
    (hinner : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * r) :
    erealBregmanDiv (l2NormPow n p) y x = ‖y‖ ^ p * FpDen p (‖x‖ / ‖y‖) r := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [erealBregmanDiv_l2NormPow_formula hp y x, hinner]
  have hxp : ‖x‖ ^ p = ‖y‖ ^ p * (‖x‖ / ‖y‖) ^ p := by
    rw [Real.div_rpow (norm_nonneg x) hyn.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyn p).ne']
  have hxp1 : p * ‖x‖ ^ (p - 2) * (‖x‖ * ‖y‖ * r) =
      ‖y‖ ^ p * (p * r * (‖x‖ / ‖y‖) ^ (p - 1)) := by
    by_cases hx : x = 0
    · subst hx
      rw [norm_zero, zero_div, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      ring
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx_pow : ‖x‖ ^ (p - 2) * ‖x‖ = ‖x‖ ^ (p - 1) := by
        rw [← Real.rpow_add_one hxn.ne']; congr 1; ring
      have hdiv_pow : ‖x‖ ^ (p - 1) * ‖y‖ = ‖y‖ ^ p * (‖x‖ / ‖y‖) ^ (p - 1) := by
        rw [Real.div_rpow hxn.le hyn.le,
          show ‖y‖ ^ p = ‖y‖ ^ (p - 1) * ‖y‖ by rw [← Real.rpow_add_one hyn.ne', sub_add_cancel]]
        field_simp [(Real.rpow_pos_of_pos hyn (p - 1)).ne']
      calc
        p * ‖x‖ ^ (p - 2) * (‖x‖ * ‖y‖ * r)
            = p * r * (‖x‖ ^ (p - 2) * ‖x‖) * ‖y‖ := by ring
        _ = p * r * (‖x‖ ^ (p - 1) * ‖y‖) := by rw [hx_pow]; ring
        _ = ‖y‖ ^ p * (p * r * (‖x‖ / ‖y‖) ^ (p - 1)) := by rw [hdiv_pow]; ring
  rw [hxp, hxp1]
  dsimp only [FpDen]
  ring

private lemma exists_pair_realizing_kDom {n : ℕ} (hn : 2 ≤ n) {u r : ℝ} (hmem : (u, r) ∈ kDom) :
    ∃ x y : EuclideanSpace ℝ (Fin n),
      x ≠ y ∧ y ≠ 0 ∧ ‖x‖ / ‖y‖ = u ∧ ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * r := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
  let e1 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i1 (1 : ℝ))
  have he0_inner : ⟪e0, e0⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    simp [e0, Pi.single_apply]
  have he1_inner : ⟪e1, e1⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    simp [e1, Pi.single_apply]
  have he01_inner : ⟪e0, e1⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = i0
    · subst hj; simp [e0, e1, hi01]
    · simp [e0, hj]
  have he10_inner : ⟪e1, e0⟫_ℝ = 0 := (real_inner_comm e0 e1).trans he01_inner
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he0_inner]
    nlinarith [norm_nonneg e0]
  let y : EuclideanSpace ℝ (Fin n) := e0
  let x : EuclideanSpace ℝ (Fin n) := (u * r) • e0 + (u * Real.sqrt (1 - r ^ 2)) • e1
  have hr_sq : 0 ≤ 1 - r ^ 2 := by nlinarith [hmem.2.1.1, hmem.2.1.2]
  have hx_norm_sq : ‖x‖ ^ 2 = u ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [x]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, he0_inner, he1_inner,
      he01_inner, he10_inner]
    have hsqrt : (Real.sqrt (1 - r ^ 2)) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hr_sq
    linear_combination u ^ 2 * hsqrt
  have hx_norm : ‖x‖ = u := by nlinarith [norm_nonneg x, hmem.1]
  have hy_ne : y ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [he0_norm, norm_zero] at this
    exact one_ne_zero this
  have hxy_inner : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ * r := by
    dsimp only [x, y]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he0_inner, he10_inner]
    rw [hx_norm, he0_norm]; ring
  have hxy_ne : x ≠ y := by
    intro heq
    have hu1 : u = 1 := by simpa [y, hx_norm, he0_norm] using congrArg norm heq
    have hr1 : r = 1 := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, y⟫_ℝ) heq
      rw [hxy_inner, hx_norm, hu1, he0_norm, he0_inner] at h
      linarith
    exact hmem.2.2 ⟨hu1, hr1⟩
  refine ⟨x, y, hxy_ne, hy_ne, ?_, hxy_inner⟩
  rw [hx_norm, he0_norm, div_one]

private lemma FpNum_FpDen_pos {p : ℝ} (hp : 1 < p) {u r : ℝ} (hmem : (u, r) ∈ kDom) :
    0 < FpNum p u r ∧ 0 < FpDen p u r := by
  obtain ⟨x, y, hxy, hy, hu, hinner⟩ := exists_pair_realizing_kDom (n := 2) le_rfl hmem
  obtain ⟨hG, hL⟩ := inGamma0_and_isLegendre_l2NormPow (n := 2) hp
  have hdom : {z : EuclideanSpace ℝ (Fin 2) | l2NormPow 2 p z ≠ ⊤} = Set.univ :=
    eq_univ_of_forall fun z ↦ by rw [mem_ofPred_eq, l2NormPow_apply]; exact EReal.coe_ne_top _
  have h1 : 0 < erealBregmanDiv (l2NormPow 2 p) x y :=
    erealBregmanDiv_pos_of_isLegendre hG hL (by rw [hdom]; trivial)
      (by rw [hdom, interior_univ]; trivial) hxy
  have h2 : 0 < erealBregmanDiv (l2NormPow 2 p) y x :=
    erealBregmanDiv_pos_of_isLegendre hG hL (by rw [hdom]; trivial)
      (by rw [hdom, interior_univ]; trivial) hxy.symm
  rw [erealBregmanDiv_l2NormPow_left_eq hp x hy hinner, hu] at h1
  rw [erealBregmanDiv_l2NormPow_right_eq hp x hy hinner, hu] at h2
  have hyp : 0 < ‖y‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) p
  exact ⟨pos_of_mul_pos_right h1 hyp.le, pos_of_mul_pos_right h2 hyp.le⟩

private lemma Fp_pos {p : ℝ} (hp : 1 < p) {u r : ℝ} (hmem : (u, r) ∈ kDom) : 0 < Fp p u r :=
  div_pos (FpNum_FpDen_pos hp hmem).1 (FpNum_FpDen_pos hp hmem).2

private lemma Fp_inv {p u r : ℝ} (hu : 0 < u) :
    Fp p u⁻¹ r = (Fp p u r)⁻¹ := by
  have hpow1 : (u⁻¹) ^ p = u ^ (-p) := by rw [Real.inv_rpow hu.le, Real.rpow_neg hu.le]
  have hpow2 : (u⁻¹) ^ (p - 1) = u ^ (-(p - 1)) := by
    rw [Real.inv_rpow hu.le, Real.rpow_neg hu.le]
  have h1 : u ^ (-p) * u ^ (p - 1) = u⁻¹ := by
    rw [← Real.rpow_add hu, show -p + (p - 1) = -1 by ring, Real.rpow_neg_one]
  have h2 : u ^ (-p) * u ^ p = 1 := by
    rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
  have h3 : u ^ (-p) * u = u ^ (-(p - 1)) := by
    nth_rw 2 [← Real.rpow_one u]
    rw [← Real.rpow_add hu]; congr 1; ring
  have hnum_eq : FpNum p u⁻¹ r = u ^ (-p) * FpDen p u r := by
    dsimp only [FpNum, FpDen]; rw [hpow1]
    linear_combination p * r * h1 - (p - 1) * h2
  have hden_eq : FpDen p u⁻¹ r = u ^ (-p) * FpNum p u r := by
    dsimp only [FpNum, FpDen]; rw [hpow1, hpow2]
    linear_combination p * r * h3 - h2
  rw [Fp, hnum_eq, hden_eq, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hu _).ne', Fp, inv_div]

private lemma tendsto_Fp_inv_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun u : ℝ ↦ Fp p u⁻¹ 0) (𝓝[>] 0) (𝓝 (p - 1)⁻¹) := by
  have hlim : Tendsto (fun u : ℝ ↦ ((u ^ p + (p - 1)) / ((p - 1) * u ^ p + 1))⁻¹)
      (𝓝[>] 0) (𝓝 (p - 1)⁻¹) := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hpow : Tendsto (fun u : ℝ ↦ u ^ p) (𝓝 0) (𝓝 0) := by
      have h := (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).tendsto (0 : ℝ)
      rwa [id_eq, Real.zero_rpow hp0.ne'] at h
    have hnum : Tendsto (fun u : ℝ ↦ u ^ p + (p - 1)) (𝓝 0) (𝓝 (p - 1)) := by
      simpa using hpow.add (tendsto_const_nhds (x := p - 1))
    have hden : Tendsto (fun u : ℝ ↦ (p - 1) * u ^ p + 1) (𝓝 0) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := p - 1)).mul hpow).add (tendsto_const_nhds (x := 1))
    have hdiv := (hnum.div hden one_ne_zero).inv₀ (by simpa [div_one] using (sub_pos.mpr hp).ne')
    rw [div_one] at hdiv
    exact hdiv.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [Fp_inv hu]
  simp [Fp, FpNum, FpDen]

private lemma bregmanSymmetryCoeff_l2NormPow_eq_sInf {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) :
    bregmanSymmetryCoeff (l2NormPow n p) = sInf ((fun z : ℝ × ℝ ↦ Fp p z.1 z.2) '' kDom) := by
  let S : Set ℝ := (fun z : ℝ × ℝ ↦ Fp p z.1 z.2) '' kDom
  have hS_ne : S.Nonempty := ⟨Fp p 0 0, (0, 0), ⟨le_rfl, ⟨by norm_num, by norm_num⟩,
    fun h ↦ zero_ne_one h.1⟩, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro v ⟨z, hz, rfl⟩; exact (Fp_pos hp hz).le⟩
  obtain ⟨hG, hL⟩ := inGamma0_and_isLegendre_l2NormPow (n := n) hp
  have hdom : {z : EuclideanSpace ℝ (Fin n) | l2NormPow n p z ≠ ⊤} = Set.univ :=
    eq_univ_of_forall fun z ↦ by rw [mem_ofPred_eq, l2NormPow_apply]; exact EReal.coe_ne_top _
  have hint : interior {z : EuclideanSpace ℝ (Fin n) | l2NormPow n p z ≠ ⊤} = Set.univ := by
    rw [hdom, interior_univ]
  rw [bregmanSymmetryCoeff_def]
  let A : Set ℝ := {erealBregmanDiv (l2NormPow n p) x y / erealBregmanDiv (l2NormPow n p) y x |
    (x ∈ interior {z | l2NormPow n p z ≠ ⊤}) (y ∈ interior {z | l2NormPow n p z ≠ ⊤})
    (_ : x ≠ y)}
  have hS_sub_A : S ⊆ A := by
    rintro v ⟨⟨u, r⟩, hmem, rfl⟩
    obtain ⟨x, y, hxy, hy, hu, hinner⟩ := exists_pair_realizing_kDom hn hmem
    refine ⟨x, by rw [hint]; trivial, y, by rw [hint]; trivial, hxy, ?_⟩
    rw [erealBregmanDiv_l2NormPow_left_eq hp x hy hinner,
      erealBregmanDiv_l2NormPow_right_eq hp x hy hinner,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) p).ne', hu]
    rfl
  have hA_ne : A.Nonempty :=
    let ⟨v, hv⟩ := hS_ne
    ⟨v, hS_sub_A hv⟩
  have hA_bdd : BddBelow A := ⟨0, by
    rintro v ⟨x, hx, y, hy, _, rfl⟩
    exact div_nonneg
      (Optimization.erealBregmanDiv_nonneg_of_isLegendre hG hL (interior_subset hx) hy)
      (Optimization.erealBregmanDiv_nonneg_of_isLegendre hG hL (interior_subset hy) hx)⟩
  refine le_antisymm (csInf_le_csInf hA_bdd hS_ne hS_sub_A) (le_csInf hA_ne ?_)
  rintro v ⟨x, _, y, _, hxy, rfl⟩
  by_cases hy : y = 0
  · subst hy
    have hratio : erealBregmanDiv (l2NormPow n p) x 0 / erealBregmanDiv (l2NormPow n p) 0 x =
        (p - 1)⁻¹ := by
      rw [erealBregmanDiv_l2NormPow_formula hp x 0, erealBregmanDiv_l2NormPow_formula hp 0 x]
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hxy
      simp only [norm_zero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, add_zero,
        inner_zero_left, inner_zero_right, sub_zero, zero_add]
      field_simp [(Real.rpow_pos_of_pos hxn p).ne', (sub_pos.mpr hp).ne']
    rw [hratio]
    refine ge_of_tendsto (tendsto_Fp_inv_zero hp) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    refine csInf_le hS_bdd ⟨(u⁻¹, 0), ?_, rfl⟩
    exact ⟨(inv_pos.mpr hu).le, ⟨by norm_num, by norm_num⟩, fun h ↦ by norm_num at h⟩
  · obtain ⟨r, hr, hinner⟩ := real_inner_eq_norm_mul_norm_mul x hy
    have hmem : (‖x‖ / ‖y‖, r) ∈ kDom := mem_kDom_of_ne hxy hy hr hinner
    rw [erealBregmanDiv_l2NormPow_left_eq hp x hy hinner,
      erealBregmanDiv_l2NormPow_right_eq hp x hy hinner,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) p).ne']
    exact csInf_le hS_bdd ⟨(‖x‖ / ‖y‖, r), hmem, rfl⟩

private noncomputable def g1pND (p u : ℝ) : ℝ :=
  1 + (p - 1) * u ^ p - u ^ (2 * p - 2) - (p - 1) * u ^ (p - 2)

private noncomputable def g2pND (p u : ℝ) : ℝ :=
  -2 * u ^ p + p * u ^ 2 - (p - 2)

private lemma Fp_sub_Fp {p u r s : ℝ} (hp : 1 < p) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    Fp p u r - Fp p u s =
      (p * (s - r) * u / (FpDen p u r * FpDen p u s)) * g1pND p u := by
  have hmem_r : (u, r) ∈ kDom := ⟨hu.1.le, hr, fun h ↦ hu.2.ne h.1⟩
  have hmem_s : (u, s) ∈ kDom := ⟨hu.1.le, hs, fun h ↦ hu.2.ne h.1⟩
  have hden_r : FpDen p u r ≠ 0 := (FpNum_FpDen_pos hp hmem_r).2.ne'
  have hden_s : FpDen p u s ≠ 0 := (FpNum_FpDen_pos hp hmem_s).2.ne'
  have h1 : u ^ (p - 1) = u * u ^ (p - 2) := by
    nth_rw 1 [show p - 1 = 1 + (p - 2) by ring]
    rw [Real.rpow_add hu.1, Real.rpow_one]
  have h2 : u ^ (2 * p - 2) = u ^ p * u ^ (p - 2) := by
    rw [← Real.rpow_add hu.1]; congr 1; ring
  dsimp only [Fp, FpNum, FpDen, g1pND] at hden_r hden_s ⊢
  rw [div_sub_div _ _ hden_r hden_s, div_mul_eq_mul_div]
  congr 1
  rw [h1, h2]
  ring

private lemma g2pND_neg {p : ℝ} (hp : 2 < p) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    g2pND p u < 0 := by
  have hcont : ContinuousOn (g2pND p) (Set.Icc u 1) :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc u 1) ↦
      Or.inl (hu.1.trans_le ht.1).ne')).add
      (continuousOn_const.mul (continuousOn_pow 2))).sub continuousOn_const
  have hmono : StrictMonoOn (g2pND p) (Set.Icc u 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc u 1) hcont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht0 : 0 < t := hu.1.trans ht.1
    have hd : HasDerivAt (g2pND p) (2 * p * t * (1 - t ^ (p - 2))) t := by
      have hd1 := (Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht0.ne')).const_mul (-2)
      have hd2 := (hasDerivAt_pow 2 t).const_mul p
      refine ((hd1.add hd2).sub_const (p - 2)).congr_deriv ?_
      have hpow : t ^ (p - 1) = t * t ^ (p - 2) := by
        nth_rw 1 [show p - 1 = 1 + (p - 2) by ring]
        rw [Real.rpow_add ht0, Real.rpow_one]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [hpow]; ring
    rw [hd.deriv]
    have hpow_lt : t ^ (p - 2) < 1 := Real.rpow_lt_one ht0.le ht.2 (sub_pos.mpr hp)
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) ht0) (sub_pos.mpr hpow_lt)
  have h1 : g2pND p 1 = 0 := by dsimp only [g2pND]; simp; ring
  have hlt := hmono ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2
  linarith

private lemma g1pND_pos {p : ℝ} (hp : 2 < p) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < g1pND p u := by
  have hcont : ContinuousOn (g1pND p) (Set.Icc u 1) :=
    ((continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc u 1) ↦
        Or.inl (hu.1.trans_le ht.1).ne'))).sub
      (continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc u 1) ↦
        Or.inl (hu.1.trans_le ht.1).ne')).sub
      (continuousOn_const.mul (continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc u 1) ↦
        Or.inl (hu.1.trans_le ht.1).ne'))
  have hanti : StrictAntiOn (g1pND p) (Set.Icc u 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u 1) hcont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht0 : 0 < t := hu.1.trans ht.1
    have hd : HasDerivAt (g1pND p) ((p - 1) * t ^ (p - 3) * g2pND p t) t := by
      have hd1 := (hasDerivAt_const t 1).add
        ((Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht0.ne')).const_mul (p - 1))
      have hd2 := Real.hasDerivAt_rpow_const (x := t) (p := 2 * p - 2) (Or.inl ht0.ne')
      have hd3 := (Real.hasDerivAt_rpow_const (x := t) (p := p - 2)
        (Or.inl ht0.ne')).const_mul (p - 1)
      refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
      have h1 : t ^ (p - 1) = t ^ (p - 3) * t ^ 2 := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; congr 1; ring
      have h2 : t ^ (2 * p - 2 - 1) = t ^ (p - 3) * t ^ p := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have h3 : t ^ (p - 2 - 1) = t ^ (p - 3) := by congr 1; ring
      dsimp only [g2pND]
      rw [zero_add, h1, h2, h3]; ring
    rw [hd.deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (Real.rpow_pos_of_pos ht0 _))
      (g2pND_neg hp ⟨ht0, ht.2⟩)
  have h1 : g1pND p 1 = 0 := by dsimp only [g1pND]; simp
  have hlt := hanti ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2
  linarith

private lemma Fp_antitone_right {p : ℝ} (hp : 2 < p) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    {r s : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hrs : r ≤ s) :
    Fp p u s ≤ Fp p u r := by
  have hmem_r : (u, r) ∈ kDom := ⟨hu.1.le, hr, fun h ↦ hu.2.ne h.1⟩
  have hmem_s : (u, s) ∈ kDom := ⟨hu.1.le, hs, fun h ↦ hu.2.ne h.1⟩
  have hden_r := (FpNum_FpDen_pos (p := p) (by linarith) hmem_r).2
  have hden_s := (FpNum_FpDen_pos (p := p) (by linarith) hmem_s).2
  rw [← sub_nonneg, Fp_sub_Fp (p := p) (by linarith) hu hr hs]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hrs)) hu.1.le)
    (mul_pos hden_r hden_s).le) (g1pND_pos hp hu).le

private lemma Fp_one_eq_fp {p u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : Fp p u 1 = fp p u := by
  rw [fp_of_ne_one hu.2.ne]
  dsimp only [Fp, FpNum, FpDen]
  rw [abs_of_pos hu.1, Real.sign_of_pos hu.1]; ring_nf

private lemma Fp_neg_one_eq_fp {p u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Fp p u (-1) = fp p (-u) := by
  rw [fp_of_ne_one (by linarith [hu.1] : -u ≠ 1)]
  dsimp only [Fp, FpNum, FpDen]
  rw [abs_neg, abs_of_pos hu.1, Real.sign_of_neg (neg_lt_zero.mpr hu.1)]; ring_nf

private lemma Fp_at_zero {p r : ℝ} (hp : 1 < p) : Fp p 0 r = p - 1 := by
  dsimp only [Fp, FpNum, FpDen]
  rw [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  ring

private lemma Fp_at_one {p r : ℝ} (hp : 1 < p) (hr : r ≠ 1) : Fp p 1 r = 1 := by
  dsimp only [Fp, FpNum, FpDen]
  rw [Real.one_rpow, Real.one_rpow]
  have hden : (p - 1) * 1 - p * r * 1 + 1 ≠ 0 := by
    have : (p - 1) * 1 - p * r * 1 + 1 = p * (1 - r) := by ring
    rw [this]
    exact mul_ne_zero (by linarith) (sub_ne_zero.mpr hr.symm)
  rw [div_eq_one_iff_eq hden]; ring

private lemma bregmanSymmetryCoeff_l2NormPow_of_two_lt {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 2 < p) :
    bregmanSymmetryCoeff (l2NormPow n p) = bregmanSymmetryCoeff (absPow p) := by
  have hp1 : 1 < p := by linarith
  rw [bregmanSymmetryCoeff_l2NormPow_eq_sInf hn hp1]
  let S : Set ℝ := (fun z : ℝ × ℝ ↦ Fp p z.1 z.2) '' kDom
  have hS_ne : S.Nonempty := ⟨Fp p 0 0, (0, 0), ⟨le_rfl, ⟨by norm_num, by norm_num⟩,
    fun h ↦ zero_ne_one h.1⟩, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro v ⟨z, hz, rfl⟩; exact (Fp_pos hp1 hz).le⟩
  obtain ⟨hG_abs, hL_abs⟩ := inGamma0_and_isLegendre_absPow hp1
  have hle_one : bregmanSymmetryCoeff (absPow p) ≤ 1 :=
    Optimization.bregmanSymmetryCoeff_le_one hG_abs hL_abs
  have hcompact := (bregmanSymmetryCoeff_absPow_eq_compact_min hp1).1
  have hlower : bregmanSymmetryCoeff (absPow p) ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro v ⟨⟨u, r⟩, hmem, rfl⟩
    dsimp only
    rcases lt_trichotomy u 1 with hu_lt | rfl | hu_gt
    · rcases eq_or_lt_of_le hmem.1 with rfl | hu_pos
      · rw [Fp_at_zero hp1]; linarith
      · have h1 := (hcompact.2 ⟨u, ⟨by linarith [hu_pos], hu_lt.le⟩, rfl⟩).trans
          (min_le_left _ _)
        rw [← Fp_one_eq_fp ⟨hu_pos, hu_lt⟩] at h1
        exact h1.trans (Fp_antitone_right hp ⟨hu_pos, hu_lt⟩ hmem.2.1
          ⟨by norm_num, le_rfl⟩ hmem.2.1.2)
    · have hr1 : r ≠ 1 := fun h ↦ hmem.2.2 ⟨rfl, h⟩
      rw [Fp_at_one hp1 hr1]; exact hle_one
    · let w : ℝ := u⁻¹
      have hw_mem : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr (zero_lt_one.trans hu_gt),
        inv_lt_one_of_one_lt₀ hu_gt⟩
      have hmem_w : (w, r) ∈ kDom := ⟨hw_mem.1.le, hmem.2.1, fun h ↦ hw_mem.2.ne h.1⟩
      have hinv : Fp p u r = (Fp p w r)⁻¹ := by
        simpa [w] using Fp_inv (p := p) (r := r) hw_mem.1
      have hanti : Fp p w r ≤ Fp p w (-1) :=
        Fp_antitone_right hp hw_mem ⟨by norm_num, by norm_num⟩ hmem.2.1 hmem.2.1.1
      have h2 := (hcompact.2 ⟨-w, ⟨by linarith [hw_mem.2], by linarith [hw_mem.1]⟩, rfl⟩).trans
        (min_le_right _ _)
      rw [← Fp_neg_one_eq_fp hw_mem] at h2
      rw [hinv]
      exact h2.trans (inv_anti₀ (Fp_pos hp1 hmem_w) hanti)
  have hupper : sInf S ≤ bregmanSymmetryCoeff (absPow p) := by
    obtain ⟨_, ⟨v₀, ⟨hv₀_mem, hv₀_max⟩, _⟩, hprops⟩ := technical_lemma_part_one hp
    obtain ⟨hv₀_Ioo, _, _⟩ := hprops v₀ hv₀_mem hv₀_max
    have hgreatest : IsGreatest (fp p '' Set.Ioo (-1 : ℝ) 0) (fp p v₀) :=
      ⟨⟨v₀, hv₀_Ioo, rfl⟩, fun y ⟨u, hu, hyu⟩ ↦ hyu ▸ hv₀_max ⟨hu.1.le, by linarith [hu.2]⟩⟩
    have hcoeff : bregmanSymmetryCoeff (absPow p) = (fp p v₀)⁻¹ := by
      rw [(bregmanSymmetryCoeff_absPow_eq_inv_max hp).2.1, hgreatest.csSup_eq]
    let w : ℝ := -v₀
    have hw_Ioo : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hv₀_Ioo.2, by linarith [hv₀_Ioo.1]⟩
    have hmem_winv : (w⁻¹, -1) ∈ kDom := ⟨(inv_pos.mpr hw_Ioo.1).le, ⟨by norm_num, by norm_num⟩,
      fun h ↦ (one_lt_inv₀ hw_Ioo.1 |>.mpr hw_Ioo.2).ne' h.1⟩
    have hFp_eq : Fp p w⁻¹ (-1) = bregmanSymmetryCoeff (absPow p) := by
      rw [Fp_inv hw_Ioo.1, Fp_neg_one_eq_fp hw_Ioo]
      simpa [w] using hcoeff.symm
    rw [← hFp_eq]
    exact csInf_le hS_bdd ⟨(w⁻¹, -1), hmem_winv, rfl⟩
  exact le_antisymm hupper hlower

end L2NormPowHelpers

/-! ### 3. Theorem 5.2 (`p norm hard`) -/

section L2NormPow

/-- **Theorem 5.2 (`p norm hard`)**: for `n ≥ 2` and `p > 1`,
`bregmanSymmetryCoeff (l2NormPow n p) = bregmanSymmetryCoeff (absPow p)`. -/
theorem bregmanSymmetryCoeff_l2NormPow {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) :
    bregmanSymmetryCoeff (l2NormPow n p) = bregmanSymmetryCoeff (absPow p) := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · set q : ℝ := p / (p - 1)
    have hq : 2 < q := by dsimp only [q]; rw [lt_div_iff₀ (sub_pos.mpr hp)]; linarith
    rw [bregmanSymmetryCoeff_l2NormPow_conj hp, bregmanSymmetryCoeff_absPow_conj hp]
    exact bregmanSymmetryCoeff_l2NormPow_of_two_lt hn hq
  · have : NeZero n := ⟨by omega⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨WithLp.toLp 2 (fun _ : Fin n ↦ 0), WithLp.toLp 2 (fun _ : Fin n ↦ 1), fun h0 ↦
        one_ne_zero (congrFun (congrArg WithLp.ofLp h0) ⟨0, NeZero.pos n⟩).symm⟩⟩
    obtain ⟨hG, hL⟩ := inGamma0_and_isLegendre_l2NormPow (n := n) (p := 2) (by norm_num)
    have hquad : bregmanSymmetryCoeff (l2NormPow n 2) = 1 := by
      rw [perfect_symmetry_iff_quadratic_general hG hL]
      refine ⟨(2 : ℝ) • LinearMap.id, 0, 0,
        fun x y ↦ by simp [real_inner_smul_left, real_inner_smul_right],
        fun x hx ↦ ?_, fun x ↦ ?_⟩
      · rw [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hx))
      · simp only [l2NormPow_apply, Real.rpow_two, LinearMap.smul_apply, LinearMap.id_apply,
          real_inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_left, add_zero]
        ring_nf
    rw [hquad, (algorithm1_correctness (p := 2) (by norm_num)).1 rfl]
  · exact bregmanSymmetryCoeff_l2NormPow_of_two_lt hn hp2

/-- Unified dimension version of **Corollary 5.1** and **Theorem 5.2**: for every `[NeZero n]` and
`p > 1`, `bregmanSymmetryCoeff (l2NormPow n p) = bregmanSymmetryCoeff (absPow p)`. -/
theorem bregmanSymmetryCoeff_l2NormPow_of_neZero {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p) :
    bregmanSymmetryCoeff (l2NormPow n p) = bregmanSymmetryCoeff (absPow p) := by
  by_cases hn2 : 2 ≤ n
  · exact bregmanSymmetryCoeff_l2NormPow hn2 hp
  · have hn1 : n = 1 := by have := NeZero.pos n; omega
    subst hn1
    rw [l2NormPow_one_eq_lpNormPow_one]
    exact bregmanSymmetryCoeff_lpNormPow hp

end L2NormPow

/-! ### 4. Theorem 5.3 (`thm::last theorem`) -/

section SumNormPow

private lemma isERealPosHomOn_l2NormPow (n : ℕ) (p : ℝ) :
    IsERealPosHomOn p Set.univ (l2NormPow n p) := by
  rw [isERealPosHomOn_iff]
  intro lam hlam x _ _
  simp only [l2NormPow_apply, norm_smul, Real.norm_of_nonneg hlam.le,
    Real.mul_rpow hlam.le (norm_nonneg x), EReal.coe_mul]

private lemma isERealPosHomOn_lpNormPow (n : ℕ) (p : ℝ) :
    IsERealPosHomOn p Set.univ (lpNormPow n p) := by
  rw [isERealPosHomOn_iff]
  intro lam hlam x _ _
  simp only [lpNormPow_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos hlam, ← EReal.coe_mul, EReal.coe_eq_coe_iff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow hlam.le (abs_nonneg (x i))

private lemma absPow_symmetry_min_le_middle {a x b : ℝ} (ha : 1 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    min (bregmanSymmetryCoeff (absPow a)) (bregmanSymmetryCoeff (absPow b)) ≤
      bregmanSymmetryCoeff (absPow x) := by
  rcases le_or_gt x 2 with hx2 | hx2
  · rcases eq_or_lt_of_le hax with rfl | hlt
    · exact min_le_left _ _
    · have := (bregmanSymmetryCoeff_absPow_strictAnti_and_strictMono (by norm_num : (2 : ℝ) < 3)
        le_rfl hx2 hlt ha).2
      exact (min_le_left _ _).trans this.le
  · rcases eq_or_lt_of_le hxb with rfl | hlt
    · exact min_le_right _ _
    · have := (bregmanSymmetryCoeff_absPow_strictAnti_and_strictMono hlt hx2.le le_rfl
        (by norm_num : (3 / 2 : ℝ) < 2) (by norm_num)).1
      exact (min_le_right _ _).trans this.le

/-- **Theorem 5.3 (`thm::last theorem`)**: for `n ≥ 1`, `m ≥ 2`, exponents
`1 < p 0 < p 1 ≤ ... ≤ p (m - 2) < p (m - 1)`, positive weights `lam i > 0`, and norm types
`r i ∈ {2, p i}`, the weighted sum `H x = ∑ i, lam i * ‖x‖_{r i}^{p i}` is Legendre in `Γ₀`
with symmetry coefficient `min (α(|·|^{p 0})) (α(|·|^{p (m - 1)}))`. -/
theorem symmetry_sum_normPow {n m : ℕ} [NeZero n] (hm : 2 ≤ m) {p lam r : Fin m → ℝ}
    (hp0 : 1 < p ⟨0, by omega⟩) (hmono : Monotone p)
    (hlow : p ⟨0, by omega⟩ < p ⟨1, by omega⟩)
    (hhigh : p ⟨m - 2, by omega⟩ < p ⟨m - 1, by omega⟩)
    (hlam : ∀ i, 0 < lam i) (hr : ∀ i, r i = 2 ∨ r i = p i) :
    (InGamma0 (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin m, ((lam i : ℝ) : EReal) *
          (if r i = 2 then l2NormPow n (p i) x else lpNormPow n (p i) x)) ∧
      IsLegendre (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin m, ((lam i : ℝ) : EReal) *
          (if r i = 2 then l2NormPow n (p i) x else lpNormPow n (p i) x))) ∧
    bregmanSymmetryCoeff (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin m, ((lam i : ℝ) : EReal) *
          (if r i = 2 then l2NormPow n (p i) x else lpNormPow n (p i) x)) =
      min (bregmanSymmetryCoeff (absPow (p ⟨0, by omega⟩)))
        (bregmanSymmetryCoeff (absPow (p ⟨m - 1, by omega⟩))) := by
  let h : Fin m → EuclideanSpace ℝ (Fin n) → EReal := fun i x ↦
    ((lam i : ℝ) : EReal) * (if r i = 2 then l2NormPow n (p i) x else lpNormPow n (p i) x)
  have hp : ∀ i : Fin m, 1 < p i := fun i ↦
    hp0.trans_le (hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
  have hh : ∀ i : Fin m, InGamma0 (h i) ∧ IsLegendre (h i) := fun i ↦ by
    dsimp only [h]
    by_cases hri : r i = 2
    · simp only [hri, ↓reduceIte]
      exact inGamma0_and_isLegendre_smul_pos (inGamma0_and_isLegendre_l2NormPow (hp i)).1
        (inGamma0_and_isLegendre_l2NormPow (hp i)).2 (hlam i)
    · simp only [hri, ↓reduceIte]
      exact inGamma0_and_isLegendre_smul_pos (inGamma0_and_isLegendre_lpNormPow (hp i)).1
        (inGamma0_and_isLegendre_lpNormPow (hp i)).2 (hlam i)
  have hhom : ∀ i : Fin m, IsERealPosHomOn (p i) (interior {x | h i x ≠ ⊤}) (h i) := by
    intro i
    rw [isERealPosHomOn_iff]
    intro c hc x _ _
    dsimp only [h]
    by_cases hri : r i = 2
    · simp only [hri, ↓reduceIte]
      have hl := (isERealPosHomOn_iff.mp (isERealPosHomOn_l2NormPow n (p i))) hc (mem_univ x)
        (mem_univ _)
      rw [hl, mul_left_comm]
    · simp only [hri, ↓reduceIte]
      have hl := (isERealPosHomOn_iff.mp (isERealPosHomOn_lpNormPow n (p i))) hc (mem_univ x)
        (mem_univ _)
      rw [hl, mul_left_comm]
  have hbounds := sum_posHom_symmetry_bounds hm hh hp hhom hmono hlow hhigh
  have hcoeff : ∀ i : Fin m, bregmanSymmetryCoeff (h i) = bregmanSymmetryCoeff (absPow (p i)) := by
    intro i
    dsimp only [h]
    rw [bregmanSymmetryCoeff_smul_pos (hlam i)]
    rcases hr i with hri | hri
    · simp only [hri, ↓reduceIte]
      exact bregmanSymmetryCoeff_l2NormPow_of_neZero (hp i)
    · by_cases hpi2 : p i = 2
      · simp only [hri, hpi2, ↓reduceIte, l2NormPow_two_eq_lpNormPow_two]
        exact bregmanSymmetryCoeff_lpNormPow (by linarith [hp i] : (1 : ℝ) < 2)
      · simp only [hri, hpi2, ↓reduceIte]
        exact bregmanSymmetryCoeff_lpNormPow (hp i)
  refine ⟨hbounds.1, ?_⟩
  have hmem_Icc := hbounds.2
  simp_rw [hcoeff] at hmem_Icc
  have hinf_eq :
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i : Fin m ↦ bregmanSymmetryCoeff (absPow (p i))) =
        min (bregmanSymmetryCoeff (absPow (p ⟨0, by omega⟩)))
          (bregmanSymmetryCoeff (absPow (p ⟨m - 1, by omega⟩))) := by
    refine le_antisymm ?_ ?_
    · exact le_min (Finset.inf'_le _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m)))
        (Finset.inf'_le _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)))
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      exact absPow_symmetry_min_le_middle hp0
        (hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
        (hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)))
  rw [hinf_eq] at hmem_Icc
  exact le_antisymm hmem_Icc.2 hmem_Icc.1

end SumNormPow

end Papers.arxiv_2504_18296
