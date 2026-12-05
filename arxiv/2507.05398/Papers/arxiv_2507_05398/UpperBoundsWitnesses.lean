module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. H. M. Rashid, "Certain Upper Bounds on
the A-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications",
arXiv:2507.05398 (v1), https://arxiv.org/abs/2507.05398v1. Original paper copyright (c) 2025
M. H. M. Rashid, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2507_05398/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SemiHilbert

import Papers.arxiv_2507_05398.Preliminaries
import Papers.arxiv_2507_05398.UpperBounds

/-!
# Background Bounds, Remark Comparisons, and Concrete Witnesses

This module formalizes the literature background inequalities `(IN-3)`--`(IN-8)` and `(CF1)`,
remark specializations and sharp comparisons (Remarks 3.2, 3.5, 3.7, 3.12, and 3.13), and
concrete `2 × 2` operator witnesses and counterexamples on `EuclideanSpace ℂ (Fin 2)` from
Sections 1 and 3 of M. H. M. Rashid, *Certain Upper Bounds on the A-Numerical Radius of Operators
in Semi-Hilbertian Spaces and Their Applications* (`arXiv:2507.05398v1`, `MOHD-2.tex`).

## Main declarations

* `Papers.arxiv_2507_05398.sq_semiNumericalRadius_le_half_deformedOpSeminorm_add` (`IN-3`, `IN-5`)
* `Papers.arxiv_2507_05398.quarter_deformedOpSeminorm_add_le_sq_semiNumericalRadius` (`IN-5`)
* `Papers.arxiv_2507_05398.sq_semiNumericalRadius_le_half_add_semiNumericalRadius_sq` (`IN-4`)
* `Papers.arxiv_2507_05398.semiNumericalRadius_four_mul_pow_one_bound_le_quarter_sq`
  (Remark 3.5(ii))
* `Papers.arxiv_2507_05398.semiNumericalRadius_pow_four_le_three_sixteenths_add` (`IN-6`)
* `Papers.arxiv_2507_05398.semiNumericalRadius_pow_four_le_beta_add_mul` (`IN-7`, Remark 3.2)
* `Papers.arxiv_2507_05398.semiNumericalRadius_pow_four_le_beta_add_sq` (`IN-8`, Remark 3.5(i))
* `Papers.arxiv_2507_05398.semiNumericalRadius_pow_four_le_eighth_add_half_sq` (Remark 3.7)
* `Papers.arxiv_2507_05398.sq_semiNumericalRadius_semiAdjoint_comp_le_half` (`CF1`, Remark 3.12)
* `Papers.arxiv_2507_05398.semiNumericalRadius_semiAdjoint_comp_four_bound_le_qhb`
  (Remark 3.13)
* `Papers.arxiv_2507_05398.exists_counterexample_remark37_one_eighth` (Remark 3.7 disproof)
* `Papers.arxiv_2507_05398.exists_counterexample_rahma1_literal_lhs` (`Rahma1` disproof)
* `Papers.arxiv_2507_05398.exists_strict_improvement_example33_finTwo` (Examples 3.3 & 3.6)

## Formalization Notes

* **Remark 3.7 (`MOHD-2.tex:538-550`)**: Specializing `α = 0, β = 0, r = 1` in Theorem 3.4
  (`Thm3.2`, eq. `Ineq3.2`) gives coefficient `(1 - 0) / (2 * (1 + 0)) = 1 / 2` on `w_A^2(T^2)`
  (`semiNumericalRadius_pow_four_le_eighth_add_half_sq`), whereas the paper prints `1 / 8`, which
  fails for `A = 1, T = 1` on `EuclideanSpace ℂ (Fin 2)` where `1 > 5 / 8`
  (`exists_counterexample_remark37_one_eighth`).
* **Theorem 3.10 (`Rahma1`, `MOHD-2.tex:625-667`)**: Prints `w_A^{4r}(T)` on the left-hand side
  instead of `w_A^{4r}(S^{\sharp_A} T)` (`exists_counterexample_rahma1_literal_lhs`).
* **Remark 3.13 (`MOHD-2.tex:687-695`)**: Drops the outer square root on the final Qiao--Hai--Bai
  comparison line; `semiNumericalRadius_semiAdjoint_comp_four_bound_le_qhb` establishes the exact
  squared comparison for `α ∈ [0, 1 / 2]`.
-/

public section

namespace Papers.arxiv_2507_05398

open ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

section PrivateHelpers

private lemma quarter_opNorm_adjoint_add_le_sq_numericalRadius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) :
    (1 / 4) * ‖L.adjoint ∘L L + L ∘L L.adjoint‖ ≤ L.numericalRadius ^ 2 := by
  set A₁ := L + L.adjoint
  set A₂ := Complex.I • (L - L.adjoint)
  have hA₁_sa : IsSelfAdjoint A₁ :=
    isSelfAdjoint_iff'.mpr (by rw [map_add, adjoint_adjoint, add_comm])
  have hA₂_sa : IsSelfAdjoint A₂ := by
    dsimp only [IsSelfAdjoint, A₂]
    rw [star_smul, star_sub, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint,
      RCLike.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  have hA₁_norm : ‖A₁‖ ≤ 2 * L.numericalRadius := by
    rw [← hA₁_sa.numericalRadius_eq_opNorm]
    calc (L + L.adjoint).numericalRadius
        ≤ L.numericalRadius + L.adjoint.numericalRadius := numericalRadius_add_le L L.adjoint
      _ = 2 * L.numericalRadius := by rw [numericalRadius_adjoint, two_mul]
  have hA₂_norm : ‖A₂‖ ≤ 2 * L.numericalRadius := by
    rw [← hA₂_sa.numericalRadius_eq_opNorm, numericalRadius_smul, Complex.norm_I, one_mul,
      sub_eq_add_neg]
    calc (L + -L.adjoint).numericalRadius
        ≤ L.numericalRadius + (-L.adjoint).numericalRadius := numericalRadius_add_le L (-L.adjoint)
      _ = 2 * L.numericalRadius := by rw [numericalRadius_neg, numericalRadius_adjoint, two_mul]
  have hident : A₁ ^ 2 + A₂ ^ 2 = (2 : ℂ) • (L.adjoint ∘L L + L ∘L L.adjoint) := by
    dsimp only [A₁, A₂]
    rw [smul_pow, Complex.I_sq]
    ext u
    simp only [sq, mul_def, comp_apply, add_apply, sub_apply, neg_one_smul,
      neg_apply, map_add, map_sub, two_smul]
    abel
  have h8 : 2 * ‖L.adjoint ∘L L + L ∘L L.adjoint‖ ≤ 8 * L.numericalRadius ^ 2 := by
    calc 2 * ‖L.adjoint ∘L L + L ∘L L.adjoint‖
        = ‖(2 : ℂ) • (L.adjoint ∘L L + L ∘L L.adjoint)‖ := by rw [norm_smul]; norm_num
      _ = ‖A₁ ^ 2 + A₂ ^ 2‖ := by rw [← hident]
      _ ≤ ‖A₁ ^ 2‖ + ‖A₂ ^ 2‖ := norm_add_le _ _
      _ ≤ ‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 :=
          add_le_add (norm_pow_le' A₁ (by norm_num)) (norm_pow_le' A₂ (by norm_num))
      _ ≤ (2 * L.numericalRadius) ^ 2 + (2 * L.numericalRadius) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hA₁_norm 2)
            (pow_le_pow_left₀ (norm_nonneg _) hA₂_norm 2)
      _ = 8 * L.numericalRadius ^ 2 := by ring
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma semiNumericalRadius_sq_le_of_unit {A B : H →L[ℂ] H} (hA : 0 ≤ A)
    (hB : A.IsSemiBounded B) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : H, A.deformedNorm x = 1 → ‖⟪x, A (B x)⟫_ℂ‖ ^ 2 ≤ C) :
    A.semiNumericalRadius B ^ 2 ≤ C := by
  have hle : A.semiNumericalRadius B ≤ Real.sqrt C := by
    rw [semiNumericalRadius_le_iff hA hB (Real.sqrt_nonneg C)]
    exact fun x hx ↦ Real.le_sqrt_of_sq_le (h x hx)
  calc A.semiNumericalRadius B ^ 2
      ≤ Real.sqrt C ^ 2 := pow_le_pow_left₀ (semiNumericalRadius_nonneg A B) hle 2
    _ = C := Real.sq_sqrt hC

variable [CompleteSpace H]

private lemma norm_deformedInner_mul_semiAdjoint_self {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (x : H) :
    ‖A.deformedInner (T x) x * A.deformedInner x (A.semiAdjoint T x)‖ = ‖⟪x, A (T x)⟫_ℂ‖ ^ 2 := by
  have h1 : A.deformedInner (T x) x = conj ⟪x, A (T x)⟫_ℂ := by
    rw [← deformedInner_apply, deformedInner_conj hA x (T x)]
  have h2 : A.deformedInner x (A.semiAdjoint T x) = conj ⟪x, A (T x)⟫_ℂ := by
    rw [deformedInner_apply, deformedInner_semiAdjoint_right hA hT x x, ← deformedInner_apply,
      ← deformedInner_conj hA x (T x), deformedInner_apply]
  rw [h1, h2, norm_mul, RCLike.norm_conj, sq]

private lemma norm_deformedInner_apply_semiAdjoint_apply {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (x : H) :
    ‖A.deformedInner (T x) (A.semiAdjoint T x)‖ = ‖⟪x, A ((T ^ 2) x)⟫_ℂ‖ := by
  rw [deformedInner_apply, deformedInner_semiAdjoint_right hA hT (T x) x, ← comp_apply, ← mul_def,
    ← sq, ← deformedInner_apply, ← deformedInner_conj hA x ((T ^ 2) x), RCLike.norm_conj,
    deformedInner_apply]

end PrivateHelpers

/-! ### Literature Background Bounds and Refinement Comparisons -/

section GeneralBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Zamani's upper bound** (`IN-3`, `IN-5`): for `0 ≤ A` and an `A`-adjointable operator `T`,
`A.semiNumericalRadius T ^ 2` is bounded above by
`(1 / 2) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T)`. -/
theorem sq_semiNumericalRadius_le_half_deformedOpSeminorm_add {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) :
    A.semiNumericalRadius T ^ 2 ≤
      (1 / 2) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) := by
  have h4 := semiNumericalRadius_four_mul_pow_le hA hT (α := 1) ⟨zero_le_one, le_rfl⟩
    (n := 1) le_rfl (β := 0) le_rfl
  simp only [mul_one, pow_one, mul_zero, add_zero, sub_self, zero_div, zero_mul] at h4
  have hsq : (A.semiNumericalRadius T ^ 2) ^ 2 ≤
      ((1 / 2) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T)) ^ 2 := by
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (deformedOpSeminorm_nonneg A _))

/-- **Feki--Zamani lower bound** (`IN-5`): for `0 ≤ A` and an `A`-adjointable operator `T` on a
complex Hilbert space `H`,
`(1 / 4) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ≤ w_A(T) ^ 2`. -/
theorem quarter_deformedOpSeminorm_add_le_sq_semiNumericalRadius {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) :
    (1 / 4) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ≤
      A.semiNumericalRadius T ^ 2 := by
  have hTb : A.IsSemiBounded T := hT.isSemiBounded hA
  have hTsb : A.IsSemiBounded (A.semiAdjoint T) :=
    (hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA
  set L := A.semiInduced hA T hTb
  have hnorm_eq : A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) =
      ‖L.adjoint ∘L L + L ∘L L.adjoint‖ := by
    rw [← norm_semiInduced hA _ ((hTsb.comp hTb).add hA (hTb.comp hTsb)),
      semiInduced_add hA (hTsb.comp hTb) (hTb.comp hTsb) ((hTsb.comp hTb).add hA (hTb.comp hTsb)),
      semiInduced_comp hA hTsb hTb (hTsb.comp hTb), semiInduced_comp hA hTb hTsb (hTb.comp hTsb),
      ← adjoint_semiInduced hA hT]
  rw [hnorm_eq, semiNumericalRadius_eq_numericalRadius_semiInduced hA T hTb]
  exact quarter_opNorm_adjoint_add_le_sq_numericalRadius L

/-- **Saddi's inequality** (`IN-4`): for `0 ≤ A` and an `A`-adjointable operator `T`,
`A.semiNumericalRadius T ^ 2` is bounded above by
`(1 / 2) * (A.deformedOpSeminorm T ^ 2 + A.semiNumericalRadius (T ^ 2))`. -/
theorem sq_semiNumericalRadius_le_half_add_semiNumericalRadius_sq {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) :
    A.semiNumericalRadius T ^ 2 ≤
      (1 / 2) * (A.deformedOpSeminorm T ^ 2 + A.semiNumericalRadius (T ^ 2)) := by
  have hTb : A.IsSemiBounded T := hT.isSemiBounded hA
  have hTsb : A.IsSemiBounded (A.semiAdjoint T) :=
    (hasSemiAdjoint_semiAdjoint hA hT).isSemiBounded hA
  refine semiNumericalRadius_sq_le_of_unit hA hTb
    (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (semiNumericalRadius_nonneg A _)))
    fun x hx ↦ ?_
  have hbuz := norm_deformedInner_mul_le_half hA (T x) (A.semiAdjoint T x) hx
  rw [norm_deformedInner_mul_semiAdjoint_self hA hT x,
    norm_deformedInner_apply_semiAdjoint_apply hA hT x] at hbuz
  have hTx : A.deformedNorm (T x) ≤ A.deformedOpSeminorm T := by
    simpa only [hx, mul_one] using deformedNorm_apply_le hTb x
  have hTsx : A.deformedNorm (A.semiAdjoint T x) ≤ A.deformedOpSeminorm T := by
    rw [← deformedOpSeminorm_semiAdjoint hA hT]
    simpa only [hx, mul_one] using deformedNorm_apply_le hTsb x
  have hprod : A.deformedNorm (T x) * A.deformedNorm (A.semiAdjoint T x) ≤
      A.deformedOpSeminorm T ^ 2 := by
    rw [sq]
    exact mul_le_mul hTx hTsx (deformedNorm_nonneg A _) (deformedOpSeminorm_nonneg A T)
  have hT2 := norm_deformedInner_self_le_semiNumericalRadius hA ((hT.pow 2).isSemiBounded hA) hx
  linarith

/-- Refinement comparison (Remark 3.5(ii)) showing that for all `α ∈ [0, 1]` and `0 ≤ β`, the
`n = 1` upper bound of `semiNumericalRadius_four_mul_pow_le` is bounded above by
`(1 / 4) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2`. -/
theorem semiNumericalRadius_four_mul_pow_one_bound_le_quarter_sq {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ β) :
    (1 + α + 2 * β) / (8 * (1 + β)) *
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
      (1 - α) / (2 * (1 + β)) * A.semiNumericalRadius (T ^ 2) ^ 2 ≤
      (1 / 4) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 := by
  set X := A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T)
  have hpow2 : A.semiNumericalRadius (T ^ 2) ≤ (1 / 2) * X :=
    (semiNumericalRadius_pow_le hA (hT.isSemiBounded hA) 2).trans
      (sq_semiNumericalRadius_le_half_deformedOpSeminorm_add hA hT)
  have hsq : A.semiNumericalRadius (T ^ 2) ^ 2 ≤ (1 / 4) * X ^ 2 := by
    calc A.semiNumericalRadius (T ^ 2) ^ 2
        ≤ ((1 / 2) * X) ^ 2 := pow_le_pow_left₀ (semiNumericalRadius_nonneg A _) hpow2 2
      _ = (1 / 4) * X ^ 2 := by ring
  have hβ1 : 0 < 1 + β := by linarith
  have hc2 : 0 ≤ (1 - α) / (2 * (1 + β)) := div_nonneg (sub_nonneg.mpr hα.2) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsq hc2
  have hsum : (1 + α + 2 * β) / (8 * (1 + β)) * X ^ 2 +
      (1 - α) / (2 * (1 + β)) * ((1 / 4) * X ^ 2) = (1 / 4) * X ^ 2 := by
    field_simp [hβ1.ne']; ring
  linarith

/-- **Qiao--Hai--Bai fourth-power bound** (`IN-6`): for `0 ≤ A` and an `A`-adjointable operator
`T`, `A.semiNumericalRadius T ^ 4 ≤ (3 / 16) * X ^ 2 + (1 / 8) * X * A.semiNumericalRadius (T ^ 2)`,
where `X = A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T)`. -/
theorem semiNumericalRadius_pow_four_le_three_sixteenths_add {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) :
    A.semiNumericalRadius T ^ 4 ≤
      (3 / 16) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
      (1 / 8) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) *
        A.semiNumericalRadius (T ^ 2) := by
  set X := A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T)
  set Y := A.semiNumericalRadius (T ^ 2)
  have h := semiNumericalRadius_four_mul_pow_le hA hT (α := 1 / 2) ⟨by norm_num, by norm_num⟩
    (n := 1) le_rfl (β := 0) le_rfl
  simp only [mul_one, pow_one, mul_zero, add_zero] at h
  have hYX : 2 * Y ≤ X := by
    have hpow2 : Y ≤ (1 / 2) * X :=
      (semiNumericalRadius_pow_le hA (hT.isSemiBounded hA) 2).trans
        (sq_semiNumericalRadius_le_half_deformedOpSeminorm_add hA hT)
    linarith
  have hY : 0 ≤ Y := semiNumericalRadius_nonneg A (T ^ 2)
  nlinarith

/-- One-parameter `β`-refinement (`0 ≤ β`, `IN-7`, Remark 3.2) of
`semiNumericalRadius_pow_four_le_add_mul` at `α = 0` for `0 ≤ A` and an `A`-adjointable operator
`T`. -/
theorem semiNumericalRadius_pow_four_le_beta_add_mul {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) {β : ℝ} (hβ : 0 ≤ β) :
    A.semiNumericalRadius T ^ 4 ≤
      (1 + 2 * β) / (16 * (1 + β)) *
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
      (2 * β + 3) / (8 * (1 + β)) *
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) *
        A.semiNumericalRadius (T ^ 2) := by
  have h := semiNumericalRadius_pow_four_le_add_mul hA hT (α := 0) ⟨le_rfl, zero_le_one⟩ hβ
  refine h.trans_eq ?_
  have hβ1 : (1 + β) ≠ 0 := by linarith
  field_simp [hβ1]; ring

/-- One-parameter `β`-refinement (`0 ≤ β`, `IN-8`, Remark 3.5(i)) of
`semiNumericalRadius_four_mul_pow_le` at `n = 1, α = 0` for `0 ≤ A` and an `A`-adjointable
operator `T`. -/
theorem semiNumericalRadius_pow_four_le_beta_add_sq {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) {β : ℝ} (hβ : 0 ≤ β) :
    A.semiNumericalRadius T ^ 4 ≤
      (1 + 2 * β) / (8 * (1 + β)) *
        A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
      1 / (2 * (1 + β)) * A.semiNumericalRadius (T ^ 2) ^ 2 := by
  have h := semiNumericalRadius_four_mul_pow_le hA hT (α := 0) ⟨le_rfl, zero_le_one⟩
    (n := 1) le_rfl hβ
  simpa only [mul_one, pow_one, add_zero, sub_zero, zero_add] using h

/-- Exact `α = 0, β = 0, r = 1` specialization of `semiNumericalRadius_four_mul_pow_le`
(Remark 3.7, `MOHD-2.tex:538-550`), yielding coefficient `1 / 2` on
`A.semiNumericalRadius (T ^ 2) ^ 2`. -/
theorem semiNumericalRadius_pow_four_le_eighth_add_half_sq {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) :
    A.semiNumericalRadius T ^ 4 ≤
      (1 / 8) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
      (1 / 2) * A.semiNumericalRadius (T ^ 2) ^ 2 := by
  have h := semiNumericalRadius_pow_four_le_beta_add_sq hA hT (β := 0) le_rfl
  refine h.trans_eq ?_
  norm_num

/-- Sharp comparison (Remark 3.7, `MOHD-2.tex:538-550`): the true `α = 0, β = 0, r = 1`
upper bound `(1 / 8) * X ^ 2 + (1 / 2) * w_A(T ^ 2) ^ 2` of
`semiNumericalRadius_pow_four_le_eighth_add_half_sq` is at most the Qiao--Hai--Bai bound
`(3 / 16) * X ^ 2 + (1 / 8) * X * w_A(T ^ 2)` (`IN-6`). -/
theorem semiNumericalRadius_eighth_add_half_sq_le_qhb {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) :
    (1 / 8) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
      (1 / 2) * A.semiNumericalRadius (T ^ 2) ^ 2 ≤
      (3 / 16) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
      (1 / 8) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) *
        A.semiNumericalRadius (T ^ 2) := by
  set X := A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T)
  set Y := A.semiNumericalRadius (T ^ 2)
  have hYX : 2 * Y ≤ X := by
    have hpow2 : Y ≤ (1 / 2) * X :=
      (semiNumericalRadius_pow_le hA (hT.isSemiBounded hA) 2).trans
        (sq_semiNumericalRadius_le_half_deformedOpSeminorm_add hA hT)
    linarith
  have hX : 0 ≤ X := deformedOpSeminorm_nonneg A _
  have hY : 0 ≤ Y := semiNumericalRadius_nonneg A (T ^ 2)
  have hdiff : ((3 / 16) * X ^ 2 + (1 / 8) * X * Y) - ((1 / 8) * X ^ 2 + (1 / 2) * Y ^ 2) =
      (1 / 16) * (X - 2 * Y) * (X + 4 * Y) := by ring
  have hpos : 0 ≤ (1 / 16) * (X - 2 * Y) * (X + 4 * Y) := by
    have : 0 ≤ X - 2 * Y := by linarith
    positivity
  linarith

/-- One-parameter `β`-refinement (`0 ≤ β`, Remark 3.11, `MOHD-2.tex:669-670`) of
`semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le_pure` at `α = 0`. -/
theorem semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le_zero {A T S : H →L[ℂ] H}
    (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) {n : ℕ} (hn : 1 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ (4 * n) ≤
      (1 + 2 * β) / (8 * (1 + β)) *
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ (2 * n) +
          (A.semiAdjoint S ∘L S) ^ (2 * n)) ^ 2 +
      1 / (2 * (1 + β)) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ (2 * n) := by
  have h := semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le_pure hA hT hS
    (α := 0) ⟨le_rfl, zero_le_one⟩ hn hβ
  simpa only [add_zero, sub_zero, zero_add] using h

/-- Upper bound
`w_A(S^{\sharp_A} T) ^ 2 ≤ (1 / 2) * ‖(T^{\sharp_A} T) ^ 2 + (S^{\sharp_A} S) ^ 2‖_A`
(`CF1`, Remark 3.12) for `0 ≤ A` and `A`-adjointable operators `T, S`. -/
theorem sq_semiNumericalRadius_semiAdjoint_comp_le_half {A T S : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S) :
    A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2 ≤
      (1 / 2) * A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 +
        (A.semiAdjoint S ∘L S) ^ 2) := by
  set Z := A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint S ∘L S) ^ 2)
  have h4 := semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le_pure hA hT hS
    (α := 1) ⟨zero_le_one, le_rfl⟩ (n := 1) le_rfl (β := 0) le_rfl
  simp only [mul_one, mul_zero, add_zero, sub_self, zero_div, zero_mul] at h4
  have hsq : (A.semiNumericalRadius (A.semiAdjoint S ∘L T) ^ 2) ^ 2 ≤ ((1 / 2) * Z) ^ 2 := by
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (deformedOpSeminorm_nonneg A _))

/-- Sharp squared comparison (Remark 3.13, `MOHD-2.tex:687-695`): for `α ∈ [0, 1 / 2]` and
`A`-adjointable operators `T, S`, the `β = 0, r = 1` upper bound of
`semiNumericalRadius_semiAdjoint_comp_four_mul_pow_le_pure` is at most the corresponding
Qiao--Hai--Bai bound. -/
theorem semiNumericalRadius_semiAdjoint_comp_four_bound_le_qhb {A T S : H →L[ℂ] H}
    (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ((1 + α) / 8) *
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint S ∘L S) ^ 2) ^ 2 +
      ((1 - α) / 2) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ 2 ≤
      (3 / 16) *
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint S ∘L S) ^ 2) ^ 2 +
      (1 / 8) *
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint S ∘L S) ^ 2) *
        A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) := by
  set X := A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint S ∘L S) ^ 2)
  set W := A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T)
  have hW_le : W ≤ (1 / 2) * X := by
    simpa only [pow_one, mul_one] using semiNumericalRadius_gram_comp_pow_le hA hT hS (n :=
      1) le_rfl
  have hXW : 0 ≤ X - 2 * W := by linarith
  have hX : 0 ≤ X := deformedOpSeminorm_nonneg A _
  have hW : 0 ≤ W := semiNumericalRadius_nonneg A _
  have h12α : 0 ≤ 1 - 2 * α := by linarith [hα.2]
  have h1α : 0 ≤ 1 - α := by linarith [hα.2]
  have hdiff : ((3 / 16) * X ^ 2 + (1 / 8) * X * W) -
      (((1 + α) / 8) * X ^ 2 + ((1 - α) / 2) * W ^ 2) =
      ((1 - 2 * α) / 16) * X * (X - 2 * W) + ((1 - α) / 4) * W * (X - 2 * W) := by
    ring
  have hpos : 0 ≤ ((1 - 2 * α) / 16) * X * (X - 2 * W) + ((1 - α) / 4) * W * (X - 2 * W) := by
    positivity
  linarith

end GeneralBounds

/-! ### Concrete Two-Dimensional Counterexamples and Strict-Improvement Witness -/

section FinTwoWitnesses

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private noncomputable def finTwoCLM (a b c d : ℂ) : E2 →L[ℂ] E2 :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)).toContinuousLinearMap

private theorem finTwoCLM_apply_zero (a b c d : ℂ) (x : E2) :
    finTwoCLM a b c d x 0 = a * x 0 + b * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem finTwoCLM_apply_one (a b c d : ℂ) (x : E2) :
    finTwoCLM a b c d x 1 = c * x 0 + d * x 1 := by
  simp [finTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem inner_finTwoCLM_right (a b c d : ℂ) (x y : E2) :
    ⟪x, finTwoCLM a b c d y⟫_ℂ =
      (a * y 0 + b * y 1) * conj (x 0) + (c * y 0 + d * y 1) * conj (x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, finTwoCLM_apply_zero, finTwoCLM_apply_one]

private theorem inner_finTwoCLM_left (a b c d : ℂ) (x y : E2) :
    ⟪finTwoCLM a b c d x, y⟫_ℂ =
      y 0 * conj (a * x 0 + b * x 1) + y 1 * conj (c * x 0 + d * x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, finTwoCLM_apply_zero, finTwoCLM_apply_one]

private theorem conj_mul_eq_ofReal_norm_sq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl

private lemma nontrivial_E2 : Nontrivial E2 := by
  refine ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : E2 ↦ v 0) h
  simp at h0

/-- **Counterexample on `EuclideanSpace ℂ (Fin 2)`** refuting the printed coefficient `1 / 8`
on `A.semiNumericalRadius (T ^ 2) ^ 2` in Remark 3.7 (`MOHD-2.tex:539`): for `A = 1` and `T = 1`,
the left-hand side equals `1` while the right-hand side with coefficient `1 / 8` equals `5 / 8`. -/
theorem exists_counterexample_remark37_one_eighth :
    ∃ A T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ A ≠ 0 ∧ T ≠ 0 ∧ A.HasSemiAdjoint T ∧
        ¬ (A.semiNumericalRadius T ^ 4 ≤
          (1 / 8) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
          (1 / 8) * A.semiNumericalRadius (T ^ 2) ^ 2) := by
  let A : E2 →L[ℂ] E2 := 1
  have hA : 0 ≤ A := nonneg_iff_isPositive.mpr isPositive_one
  have hT : A.HasSemiAdjoint A := HasSemiAdjoint.one A
  have := nontrivial_E2
  have hA_ne : A ≠ 0 := one_ne_zero
  have hw1 : A.semiNumericalRadius A = 1 := by
    dsimp only [A]; rw [semiNumericalRadius_one_left, numericalRadius_one]
  have hsq1 : A ^ 2 = A := one_pow 2
  have hsemi1 : A.semiAdjoint A = A := by
    dsimp only [A]; rw [semiAdjoint_one_left, ← star_eq_adjoint, star_one]
  have hsum : A.semiAdjoint A ∘L A + A ∘L A.semiAdjoint A = (2 : ℂ) • (1 : E2 →L[ℂ] E2) := by
    rw [hsemi1]; dsimp only [A]; ext v i; simp [two_smul]
  have hnorm_sum : A.deformedOpSeminorm (A.semiAdjoint A ∘L A + A ∘L A.semiAdjoint A) = 2 := by
    rw [hsum]; dsimp only [A]; rw [deformedOpSeminorm_one, norm_smul, norm_one, mul_one]; norm_num
  refine ⟨A, A, hA, hA_ne, hA_ne, hT, ?_⟩
  rw [hw1, hsq1, hw1, hnorm_sum]; norm_num

/-- **Counterexample on `EuclideanSpace ℂ (Fin 2)`** showing that replacing
`A.semiNumericalRadius (A.semiAdjoint S ∘L T)` by `A.semiNumericalRadius T` on the left-hand side
of `semiNumericalRadius_semiAdjoint_comp_four_mul_rpow_le_pure` (and its `n = 1` specialization)
fails for nonzero operators (`A = 1`, `T = S = (1 / 2) • 1`, `α = 1`, `r = 1`, `β = 0`, where
`1 / 16 > 1 / 256`). -/
theorem exists_counterexample_rahma1_literal_lhs :
    ∃ (A T S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (α r β : ℝ)
      (hA : 0 ≤ A) (hT : A.HasSemiAdjoint T) (hS : A.HasSemiAdjoint S),
      A ≠ 0 ∧ T ≠ 0 ∧ S ≠ 0 ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ r ∧ 0 ≤ β ∧
        ¬ (A.semiNumericalRadius T ^ 4 ≤
            (1 + α + 2 * β) / (8 * (1 + β)) *
              A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 +
                (A.semiAdjoint S ∘L S) ^ 2) ^ 2 +
            (1 - α) / (2 * (1 + β)) *
              A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ 2) ∧
        ¬ (A.semiNumericalRadius T ^ (4 * r) ≤
            (1 + α + 2 * β) / (8 * (1 + β)) *
              ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
                  (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * r) +
                (A.semiInduced hA (A.semiAdjoint S ∘L S)
                  (((hasSemiAdjoint_semiAdjoint hA hS).comp hS).isSemiBounded hA)) ^ (2 * r)‖ ^ 2 +
            (1 - α) / (2 * (1 + β)) *
              A.semiNumericalRadius (A.semiAdjoint S ∘L S ∘L A.semiAdjoint T ∘L T) ^ (2 * r)) := by
  let A : E2 →L[ℂ] E2 := 1
  let c : ℂ := ((1 / 2 : ℝ) : ℂ)
  let T : E2 →L[ℂ] E2 := c • 1
  have hA : 0 ≤ A := nonneg_iff_isPositive.mpr isPositive_one
  have hT : A.HasSemiAdjoint T := (HasSemiAdjoint.one A).smul c
  have := nontrivial_E2
  have hA_ne : A ≠ 0 := one_ne_zero
  have hc_norm : ‖c‖ = 1 / 2 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0
    rw [norm_smul, hc_norm, norm_one, norm_zero] at hn; norm_num at hn
  have hwT : A.semiNumericalRadius T = 1 / 2 := by
    dsimp only [A, T]
    rw [semiNumericalRadius_one_left, numericalRadius_smul, hc_norm, numericalRadius_one, mul_one]
  have hsemiT : A.semiAdjoint T = T := by
    dsimp only [A, T]
    rw [semiAdjoint_one_left, ← star_eq_adjoint, star_smul, star_one, RCLike.star_def,
      Complex.conj_ofReal]
  have hgram_sq : (A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint T ∘L T) ^ 2 =
      (((1 / 8 : ℝ) : ℂ)) • (1 : E2 →L[ℂ] E2) := by
    rw [hsemiT]; ext v i; dsimp only [T, c]
    simp only [sq, mul_def, comp_apply, add_apply, smul_apply, one_def, id_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  have hnorm_gram : A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 +
      (A.semiAdjoint T ∘L T) ^ 2) = 1 / 8 := by
    rw [hgram_sq]; dsimp only [A]
    rw [deformedOpSeminorm_one, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hfalse1 : ¬ (A.semiNumericalRadius T ^ 4 ≤
      (1 + (1 : ℝ) + 2 * (0 : ℝ)) / (8 * (1 + (0 : ℝ))) *
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint T ∘L T) ^ 2) ^ 2 +
      (1 - (1 : ℝ)) / (2 * (1 + (0 : ℝ))) *
        A.semiNumericalRadius (A.semiAdjoint T ∘L T ∘L A.semiAdjoint T ∘L T) ^ 2) := by
    rw [hwT, hnorm_gram]; norm_num
  have hfalse2 : ¬ (A.semiNumericalRadius T ^ (4 * (1 : ℝ)) ≤
      (1 + (1 : ℝ) + 2 * (0 : ℝ)) / (8 * (1 + (0 : ℝ))) *
        ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * (1 : ℝ)) +
          (A.semiInduced hA (A.semiAdjoint T ∘L T)
            (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * (1 : ℝ))‖ ^ 2 +
      (1 - (1 : ℝ)) / (2 * (1 + (0 : ℝ))) *
        A.semiNumericalRadius (A.semiAdjoint T ∘L T ∘L A.semiAdjoint T ∘L T) ^ (2 * (1 : ℝ))) := by
    have hnorm1 : ‖(A.semiInduced hA (A.semiAdjoint T ∘L T)
          (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * (1 : ℝ)) +
        (A.semiInduced hA (A.semiAdjoint T ∘L T)
          (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).isSemiBounded hA)) ^ (2 * (1 : ℝ))‖ =
        A.deformedOpSeminorm ((A.semiAdjoint T ∘L T) ^ 2 + (A.semiAdjoint T ∘L T) ^ 2) := by
      simpa only [Nat.cast_one, mul_one] using
        norm_two_mul_natCast_semiInduced_gram_add hA hT hT 1
    rw [hnorm1, show (4 : ℝ) * (1 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) * (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    exact hfalse1
  exact ⟨A, T, T, 1, 1, 0, hA, hT, hT, hA_ne, hT_ne, hT_ne, ⟨zero_le_one, le_rfl⟩, le_rfl,
    le_rfl, hfalse1, hfalse2⟩

/-- **Strict-improvement witness on `EuclideanSpace ℂ (Fin 2)`**: for
`A = [[1, -1], [-1, 2]]` and `T = [[1, 0], [1, 1]]` at `α = 1 / 2` and `β = 1`, we have `0 ≤ A`,
`A ≠ 0`, `T ≠ 0`, `A.HasSemiAdjoint T`, `A.semiAdjoint T ≠ T.adjoint`, and simultaneously:
1. the upper bound of `semiNumericalRadius_pow_four_le_add_mul` is strictly less (`<`) than the
   Qiao--Hai--Bai upper bound of `semiNumericalRadius_pow_four_le_three_sixteenths_add`, and
2. the `n = 1` upper bound of `semiNumericalRadius_four_mul_pow_le` is strictly less (`<`) than the
   squared Zamani upper bound `(1 / 4) * ‖T^{\sharp_A} T + T T^{\sharp_A}‖_A ^ 2`. -/
theorem exists_strict_improvement_example33_finTwo :
    ∃ (A T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (α β : ℝ),
      0 ≤ A ∧ A ≠ 0 ∧ T ≠ 0 ∧ A.HasSemiAdjoint T ∧ A.semiAdjoint T ≠ T.adjoint ∧
        α ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ β ∧
        ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (16 * (1 + β)) *
            A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
          (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (8 * (1 + β)) *
            A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) *
            A.semiNumericalRadius (T ^ 2) <
          (3 / 16) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
            (1 / 8) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) *
              A.semiNumericalRadius (T ^ 2) ∧
        (1 + α + 2 * β) / (8 * (1 + β)) *
            A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 +
          (1 - α) / (2 * (1 + β)) * A.semiNumericalRadius (T ^ 2) ^ 2 <
          (1 / 4) * A.deformedOpSeminorm (A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T) ^ 2 := by
  let A := finTwoCLM 1 (-1) (-1) 2
  let T := finTwoCLM 1 0 1 1
  let S := finTwoCLM (-1) 4 (-1) 3
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  have hA_quad : ∀ x : E2, ⟪x, A x⟫_ℂ = ((‖x 0 - x 1‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    dsimp only [A]
    rw [inner_finTwoCLM_right, Complex.ofReal_add, ← conj_mul_eq_ofReal_norm_sq (x 0 - x 1),
      ← conj_mul_eq_ofReal_norm_sq (x 1)]
    simp only [map_sub]; ring
  have hA : 0 ≤ A := by
    rw [nonneg_iff_isPositive, isPositive_iff]; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [A]; rw [coe_coe, inner_finTwoCLM_left, inner_finTwoCLM_right]
      simp only [map_add, map_mul, map_neg, map_one, map_ofNat]; ring
    · rw [RCLike.nonneg_iff (K := ℂ), ← inner_conj_symm, hA_quad x, Complex.conj_ofReal,
        RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), rfl⟩
  have hA_inj : ∀ z : E2, A z = 0 → z = 0 := fun z hz ↦ by
    have h0 : A z 0 = 0 := congrArg (fun v : E2 ↦ v 0) hz
    have h1 : A z 1 = 0 := congrArg (fun v : E2 ↦ v 1) hz
    dsimp only [A] at h0 h1
    rw [finTwoCLM_apply_zero] at h0; rw [finTwoCLM_apply_one] at h1
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply]; linear_combination 2 * h0 + h1
    · simp only [Fin.mk_one, Fin.isValue, PiLp.zero_apply]; linear_combination h0 + h1
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₀ 0) h
    simp [A, e₀, finTwoCLM_apply_zero] at h0
  have hT_ne : T ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun L : E2 →L[ℂ] E2 ↦ L e₀ 0) h
    simp [T, e₀, finTwoCLM_apply_zero] at h0
  have hTS : A.IsDeformedAdjoint T S := fun x y ↦ by
    dsimp only [A, T, S]
    rw [inner_finTwoCLM_left, inner_finTwoCLM_right, finTwoCLM_apply_zero, finTwoCLM_apply_one,
      finTwoCLM_apply_zero, finTwoCLM_apply_one]
    simp only [map_add, map_mul, map_neg, map_one, map_ofNat]; ring
  have hT : A.HasSemiAdjoint T := (hasSemiAdjoint_iff_exists_isDeformedAdjoint hA).mpr ⟨S, hTS⟩
  have hsemi : A.semiAdjoint T = S := by
    have hcomp : A ∘L A.semiAdjoint T = A ∘L S :=
      (comp_semiAdjoint hT).trans ((isDeformedAdjoint_iff hA).mp hTS).symm
    refine ContinuousLinearMap.ext fun x ↦ sub_eq_zero.mp (hA_inj _ ?_)
    rw [map_sub, ← comp_apply, ← comp_apply, hcomp, sub_self]
  have hne_adj : A.semiAdjoint T ≠ T.adjoint := fun h ↦ by
    rw [hsemi] at h
    have hi := congrArg (fun L : E2 →L[ℂ] E2 ↦ ⟪L e₀, e₀⟫_ℂ) h
    rw [adjoint_inner_left] at hi; dsimp only [S, T] at hi
    rw [inner_finTwoCLM_left, inner_finTwoCLM_right] at hi
    simp only [e₀, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero,
      mul_one, map_one, map_zero] at hi
    norm_num at hi
  set B := A.semiAdjoint T ∘L T + T ∘L A.semiAdjoint T
  set X := A.deformedOpSeminorm B
  set Y := A.semiNumericalRadius (T ^ 2)
  have hB_bdd : A.IsSemiBounded B :=
    (((hasSemiAdjoint_semiAdjoint hA hT).comp hT).add
      (hT.comp (hasSemiAdjoint_semiAdjoint hA hT))).isSemiBounded hA
  let v : E2 := e₀ + e₁
  have hv0 : v 0 = 1 := by simp [v, e₀, e₁]
  have hv1 : v 1 = 1 := by simp [v, e₀, e₁]
  have hv_norm : A.deformedNorm v = 1 := by
    rw [deformedNorm_def, deformedInner_apply, hA_quad v, hv0, hv1, sub_self, norm_zero, norm_one]
    norm_num
  have hBv : B v = (10 : ℂ) • v := by
    have hBS : B = S ∘L T + T ∘L S := by dsimp only [B]; rw [hsemi]
    rw [hBS]; ext i; fin_cases i <;>
      simp [S, T, hv0, hv1, finTwoCLM_apply_zero, finTwoCLM_apply_one] <;> norm_num
  have hX_ge : 10 ≤ X := by
    have hle := deformedNorm_apply_le hB_bdd v
    rw [hBv, deformedNorm_smul, hv_norm, mul_one, mul_one] at hle; simpa using hle
  have hY_le : Y ≤ 9 / 2 := by
    rw [semiNumericalRadius_le_iff hA ((hT.pow 2).isSemiBounded hA) (by norm_num)]
    intro x hx
    have hx_sum : ‖x 0 - x 1‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      have hsq := sq_deformedNorm hA x
      rw [hx, one_pow, hA_quad x, RCLike.re_to_complex, Complex.ofReal_re] at hsq; exact hsq.symm
    set u : ℂ := x 0 - x 1
    set w : ℂ := x 1
    have hx0 : x 0 = u + w := by simp [u, w]
    have hinner : ⟪x, A ((T ^ 2) x)⟫_ℂ =
        -(conj u * u) - 2 * (conj u * w) + 2 * (conj w * u) + 3 * (conj w * w) := by
      dsimp only [A, T]; rw [sq, mul_def, comp_apply, inner_finTwoCLM_right]
      simp only [finTwoCLM_apply_zero, finTwoCLM_apply_one, hx0, show x 1 = w from rfl, map_add]
      ring
    have htri : ‖⟪x, A ((T ^ 2) x)⟫_ℂ‖ ≤ ‖u‖ ^ 2 + 4 * ‖u‖ * ‖w‖ + 3 * ‖w‖ ^ 2 := by
      rw [hinner]
      calc ‖-(conj u * u) - 2 * (conj u * w) + 2 * (conj w * u) + 3 * (conj w * w)‖
          ≤ ‖-(conj u * u) - 2 * (conj u * w) + 2 * (conj w * u)‖ + ‖3 * (conj w * w)‖ :=
            norm_add_le _ _
        _ ≤ ‖-(conj u * u) - 2 * (conj u * w)‖ + ‖2 * (conj w * u)‖ + ‖3 * (conj w * w)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖-(conj u * u)‖ + ‖2 * (conj u * w)‖ + ‖2 * (conj w * u)‖ + ‖3 * (conj w * w)‖ := by
            gcongr; exact norm_sub_le _ _
        _ = ‖u‖ ^ 2 + 4 * ‖u‖ * ‖w‖ + 3 * ‖w‖ ^ 2 := by
            simp only [norm_neg, norm_mul, RCLike.norm_conj, show ‖(2 : ℂ)‖ = 2 by norm_num,
              show ‖(3 : ℂ)‖ = 3 by norm_num]
            ring
    refine htri.trans ?_
    nlinarith [hx_sum, sq_nonneg (2 * ‖u‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg ‖u‖]
  have hY_nonneg : 0 ≤ Y := semiNumericalRadius_nonneg A (T ^ 2)
  have h2YX : 2 * Y < X := by linarith
  refine ⟨A, T, 1 / 2, 1, hA, hA_ne, hT_ne, hT, hne_adj, ⟨by norm_num, by norm_num⟩,
    zero_le_one, ?_, ?_⟩
  · have hdiff : ((3 / 16) * X ^ 2 + (1 / 8) * X * Y) -
        (((2 * (1 : ℝ) + 1) * (1 + (1 / 2 : ℝ) ^ 2) + 2 * (1 / 2 : ℝ)) / (16 * (1 + (1 : ℝ))) *
            X ^ 2 +
          (1 - (1 / 2 : ℝ)) * (2 + (1 + (1 / 2 : ℝ)) * (1 + 2 * (1 : ℝ))) / (8 * (1 + (1 : ℝ))) *
            X * Y) = (5 / 128) * X * (X - 2 * Y) := by ring
    have hpos : 0 < (5 / 128) * X * (X - 2 * Y) := by
      have : 0 < X := by linarith
      have : 0 < X - 2 * Y := by linarith
      positivity
    linarith
  · have hdiff : (1 / 4) * X ^ 2 -
        ((1 + (1 / 2 : ℝ) + 2 * (1 : ℝ)) / (8 * (1 + (1 : ℝ))) * X ^ 2 +
          (1 - (1 / 2 : ℝ)) / (2 * (1 + (1 : ℝ))) * Y ^ 2) =
        (1 / 32) * (X - 2 * Y) * (X + 2 * Y) := by ring
    have hpos : 0 < (1 / 32) * (X - 2 * Y) * (X + 2 * Y) := by
      have : 0 < X - 2 * Y := by linarith
      have : 0 < X + 2 * Y := by linarith
      positivity
    linarith

end FinTwoWitnesses

end Papers.arxiv_2507_05398
