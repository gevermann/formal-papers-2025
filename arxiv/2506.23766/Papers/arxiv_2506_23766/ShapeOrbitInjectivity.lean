module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766 (v2), https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import Papers.arxiv_2506_23766.TorusOrbits
public import PaperLib.NumberTheory.NumberField.LatticeShape

import all PaperLib.NumberTheory.NumberField.LatticeShape
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbit Separation and Parameter Injectivity for Pure Quartic Shapes

This file establishes orbit disjointness and parameter injectivity for `canonicalTorusShape` on
Funakura normal forms (`Apr_14.tex:1033-1060`): equality of canonical torus shapes forces
equality of the Funakura congruence type `QuarticType` and of the integer parameters
`(|a₁|, b₁, c₁) = (|a₂|, b₂, c₂)`.

## Main results

* `Papers.arxiv_2506_23766.orbit_disjoint_and_params_eq_of_canonicalTorusShape_eq`: orbit
  disjointness and parameter injectivity (`t₁ = t₂`, `|a₁| = |a₂|`, `b₁ = b₂`, `c₁ = c₂`) for
  `canonicalTorusShape` on Funakura normal forms.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Proof of Theorem 1.3 (`Apr_14.tex:1033-1060`) of `Apr_14.tex` (`arXiv:2506.23766v2`).
-/

public section

open NumberField
open scoped Matrix

namespace Papers.arxiv_2506_23766

/-! ### 1. Squarefree Arithmetic, `ℚ(√d)` Linear Independence, and Funakura Parities -/

private lemma not_four_dvd_of_sf {x : ℤ} (hx : Squarefree x) : ¬ (4 : ℤ) ∣ x :=
  fun ⟨k, hk⟩ ↦ by have := Int.isUnit_iff.mp (hx 2 ⟨k, by linarith⟩); omega

private lemma squarefree_neg_int {x : ℤ} (hx : Squarefree x) : Squarefree (-x) :=
  Int.squarefree_natAbs.mp (by simpa using Int.squarefree_natAbs.mpr hx)

private lemma sq_ge_one_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  rcases Int.lt_or_lt_of_ne hx with h | h <;> nlinarith

private lemma sq_eq_one_iff_int {x : ℤ} : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 :=
  ⟨fun h ↦ by
    rcases mul_eq_zero.mp (by linarith : (x - 1) * (x + 1) = 0) with h1 | h1 <;>
      [left; right] <;> omega,
   by rintro (rfl | rfl) <;> norm_num⟩

private lemma unit_sq_eq_one_of_mul {x y : ℤ} (h : x * y = 1 ∨ x * y = -1) :
    x ^ 2 = 1 ∧ y ^ 2 = 1 :=
  ⟨sq_eq_one_iff_int.mpr (Int.isUnit_iff.mp (h.elim (fun h1 ↦ ⟨⟨x, y, h1, mul_comm x y ▸ h1⟩, rfl⟩)
      fun h1 ↦ ⟨⟨x, -y, by linarith, by linarith⟩, rfl⟩)),
   sq_eq_one_iff_int.mpr (Int.isUnit_iff.mp (h.elim (fun h1 ↦ ⟨⟨y, x, mul_comm x y ▸ h1, h1⟩, rfl⟩)
      fun h1 ↦ ⟨⟨y, -x, by linarith, by linarith⟩, rfl⟩))⟩

private lemma squarefree_eq_of_rat_sq_mul {d₁ d₂ : ℕ} (hs₁ : Squarefree d₁) (hs₂ : Squarefree d₂)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {q : ℚ} (hq : q ≠ 0) (heq : q ^ 2 * (d₁ : ℚ) = (d₂ : ℚ)) :
    d₁ = d₂ := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hrat : ((q.num : ℤ) : ℚ) ^ 2 * (d₁ : ℚ) = ((q.den : ℤ) : ℚ) ^ 2 * (d₂ : ℚ) := by
    rw [← Rat.num_div_den q, div_pow] at heq
    have hmul := congrArg (· * (q.den : ℚ) ^ 2) heq
    field_simp [hden_ne] at hmul; push_cast; linarith
  have hN : q.num.natAbs ^ 2 * d₁ = q.den ^ 2 * d₂ := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs
      (by exact_mod_cast hrat : q.num ^ 2 * (d₁ : ℤ) = (q.den : ℤ) ^ 2 * (d₂ : ℤ))
  refine Nat.eq_of_factorization_eq hd₁.ne' hd₂.ne' fun p ↦ ?_
  have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hN
  rw [Nat.factorization_mul (pow_ne_zero 2 hnum_ne) hd₁.ne',
    Nat.factorization_mul (pow_ne_zero 2 q.den_nz) hd₂.ne',
    Nat.factorization_pow, Nat.factorization_pow] at hfac
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfac
  have h1 := (Nat.squarefree_iff_factorization_le_one hd₁.ne').mp hs₁ p
  have h2 := (Nat.squarefree_iff_factorization_le_one hd₂.ne').mp hs₂ p
  omega

private lemma rat_sq_eq_nat_imp_one {d : ℕ} (hsf : Squarefree d) (hd : 0 < d) {q : ℚ}
    (hq : q ^ 2 = (d : ℚ)) : d = 1 := by
  by_cases hq0 : q = 0
  · subst hq0; exact absurd (Nat.cast_eq_zero.mp (by simpa using hq.symm : (d : ℚ) = 0)) hd.ne'
  · exact (squarefree_eq_of_rat_sq_mul squarefree_one hsf zero_lt_one hd hq0
      (by simpa using hq)).symm

private lemma rat_mul_sqrt_eq_rat_imp {d : ℕ} (hsf : Squarefree d) (hd : 1 < d) {q₁ q₂ : ℚ}
    (h : (q₁ : ℝ) * Real.sqrt (d : ℝ) = (q₂ : ℝ)) : q₁ = 0 ∧ q₂ = 0 := by
  by_cases hq₁ : q₁ = 0
  · subst hq₁; exact ⟨rfl, Rat.cast_injective (α := ℝ) (by simpa using h.symm)⟩
  · exfalso
    have hsqrt : Real.sqrt (d : ℝ) = ((q₂ / q₁ : ℚ) : ℝ) := by
      push_cast; field_simp [Rat.cast_ne_zero.mpr hq₁]; linarith
    have hsqR : ((d : ℚ) : ℝ) = (((q₂ / q₁) ^ 2 : ℚ) : ℝ) := by
      calc ((d : ℚ) : ℝ) = Real.sqrt (d : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg d)).symm
        _ = ((q₂ / q₁ : ℚ) : ℝ) ^ 2 := by rw [hsqrt]
        _ = (((q₂ / q₁) ^ 2 : ℚ) : ℝ) := by push_cast; rfl
    have := rat_sq_eq_nat_imp_one hsf (by omega) (Rat.cast_injective (α := ℝ) hsqR).symm; omega

private lemma rat_add_mul_sqrt_cube_eq_rat {d : ℕ} (hsf : Squarefree d) (hd : 1 < d)
    {α β q : ℚ} (h : ((α : ℝ) + (β : ℝ) * Real.sqrt (d : ℝ)) ^ 3 = (q : ℝ)) : β = 0 := by
  have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hcube : Real.sqrt (d : ℝ) ^ 3 = (d : ℝ) * Real.sqrt (d : ℝ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hsq]
  have hexp : ((β * (3 * α ^ 2 + β ^ 2 * (d : ℚ)) : ℚ) : ℝ) * Real.sqrt (d : ℝ) =
      ((q - (α ^ 3 + 3 * α * β ^ 2 * (d : ℚ)) : ℚ) : ℝ) := by
    push_cast; linear_combination h - 3 * (α : ℝ) * (β : ℝ) ^ 2 * hsq - (β : ℝ) ^ 3 * hcube
  rcases mul_eq_zero.mp (rat_mul_sqrt_eq_rat_imp hsf hd hexp).1 with rfl | hsum
  · rfl
  · have hdQ : (1 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    nlinarith [sq_nonneg α, sq_nonneg β]

private lemma squarefree_natAbs_mul_of_isTripleNorm {a b c : ℤ} (hT : IsTripleNorm a b c) :
    Squarefree (a.natAbs * c.natAbs) := by
  rcases (isTripleNorm_iff a b c).mp hT with ⟨hsa, _, hsc, _, _, hca, _, _, _, _, _⟩
  exact Nat.squarefree_mul_iff.mpr
    ⟨(Int.isCoprime_iff_nat_coprime.mp hca).symm, Int.squarefree_natAbs.mpr hsa,
      Int.squarefree_natAbs.mpr hsc⟩

private lemma odd_b_of_isFunakuraNormal_type_II {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .II) : Odd b := by
  rcases typeII_congr hF ht with ⟨_, hb1, _⟩ | ⟨_, hb1, _, _⟩ <;> exact Int.odd_iff.mpr hb1

private lemma even_b_of_isFunakuraNormal_type_IV {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .IV) : b % 4 = 2 :=
  (typeIV_congr hF ht).2.1

private lemma odd_a_of_isFunakuraNormal_type_I_III_V {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = .I ∨
      quarticTypeOf (tripleValue a b c) = .III ∨ quarticTypeOf (tripleValue a b c) = .V) :
    Odd a := by
  rcases ht with h | h | h
  · exact Int.odd_iff.mpr (typeI_congr hF h).1
  · exact Int.odd_iff.mpr (typeIII_congr hF h).1
  · exact Int.odd_iff.mpr (typeV_congr hF h).1

/-! ### 2. Canonical Torus Gram Matrices, `GL_3(ℤ)` Bridge, and `1, √d` Splitting -/

private noncomputable abbrev glReal (U : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ)

private abbrev toRat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  M.map ((↑) : ℤ → ℚ)

private lemma mat_ext3 {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma mat_ext2 {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private def canonMat : QuarticType → Matrix (Fin 3) (Fin 3) ℚ
  | .I   => !![1 / 2, 0, 0; 0, 1, 0; 1 / 4, 1 / 4, 1 / 4]
  | .II  => 1
  | .III => !![1 / 2, 0, 0; 0, 1, 0; 0, 1 / 2, 1 / 2]
  | .IV  => !![1, 0, 0; 1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2]
  | .V   => !![1, 0, 0; 1 / 2, 1 / 2, 0; 1 / 2, 1 / 4, 1 / 4]

private lemma canonicalChangeMatrixThree_eq (t : QuarticType) :
    canonicalChangeMatrixThree t = canonMat t := by
  cases t <;> refine mat_ext3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [canonicalChangeMatrixThree_def, changeMatrixThree_apply, canonicalB_I, canonicalB_II,
      canonicalB_III, canonicalB_IV, canonicalB_V, changeMatrix_I, changeMatrix_II,
      changeMatrix_III, changeMatrix_IV, changeMatrix_V, canonMat]; norm_num

private lemma det_canonMat_pos (t : QuarticType) : 0 < (canonMat t).det := by
  cases t <;> norm_num [canonMat, Matrix.det_fin_three]

private lemma det_map_rat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    (M.map ((↑) : ℚ → ℝ)).det = (M.det : ℝ) := by
  change ((Rat.castHom ℝ).mapMatrix M).det = _; rw [← RingHom.map_det]; rfl

private lemma det_map_int_rat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (toRat M).det = (M.det : ℚ) := by
  change ((Int.castRingHom ℚ).mapMatrix M).det = _; rw [← RingHom.map_det]; rfl

private lemma conj_map_rat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    (A * B * Aᵀ).map ((↑) : ℚ → ℝ) =
      A.map ((↑) : ℚ → ℝ) * B.map ((↑) : ℚ → ℝ) * (A.map ((↑) : ℚ → ℝ))ᵀ := by
  ext i j; simp [Matrix.mul_apply]

private noncomputable def torusGram (t : QuarticType) (x₁ x₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (canonMat t).map ((↑) : ℚ → ℝ) * torusDiagParam x₁ x₂ * ((canonMat t).map ((↑) : ℚ → ℝ))ᵀ

private noncomputable abbrev torusConj (U : GL (Fin 3) ℤ) (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (lam : ℝ) :
    Prop :=
  glReal U * torusGram (quarticTypeOf (tripleValue a₁ b₁ c₁)) (|(a₁ : ℝ)| / (c₁ : ℝ)) (b₁ : ℝ) *
    (glReal U)ᵀ = lam • torusGram (quarticTypeOf (tripleValue a₂ b₂ c₂))
      (|(a₂ : ℝ)| / (c₂ : ℝ)) (b₂ : ℝ)

private lemma det_torusGram_pos (t : QuarticType) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    0 < (torusGram t x₁ x₂).det := by
  rw [torusGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_torusDiagParam hx₁,
    det_map_rat]
  exact mul_pos (mul_pos (Rat.cast_pos.mpr (det_canonMat_pos t)) (one_div_pos.mpr hx₂))
    (Rat.cast_pos.mpr (det_canonMat_pos t))

private lemma det_torusGram_rat {a b c : ℤ} (t : QuarticType)
    (ha : a ≠ 0) (hc : 0 < c) :
    (torusGram t (|(a : ℝ)| / (c : ℝ)) (b : ℝ)).det =
      (((canonMat t).det ^ 2 / (b : ℚ) : ℚ) : ℝ) := by
  have haR : (0 : ℝ) < |(a : ℝ)| / (c : ℝ) :=
    div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr ha)) (Int.cast_pos.mpr hc)
  rw [torusGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_torusDiagParam haR,
    det_map_rat]
  push_cast; ring

private lemma bridge_canonicalTorusShape_eq {t₁ t₂ : QuarticType} {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hsh : canonicalTorusShape t₁ x₁ x₂ = canonicalTorusShape t₂ y₁ y₂) :
    ∃ (U : GL (Fin 3) ℤ) (lam : ℝ), 0 < lam ∧
      glReal U * torusGram t₁ x₁ x₂ * (glReal U)ᵀ = lam • torusGram t₂ y₁ y₂ := by
  rw [canonicalTorusShape_def, canonicalTorusShape_def,
    torusShape_of_pos t₁ (canonicalB t₁) hx₁ hx₂,
    torusShape_of_pos t₂ (canonicalB t₂) hy₁ hy₂] at hsh
  have hq := congrArg (NumberField.shapeSpaceEquivNormPosDefQuotient 3) hsh
  change (NumberField.shapeSpaceEquivNormPosDefQuotient 3)
      ((NumberField.shapeSpaceEquivNormPosDefQuotient 3).symm _) =
    (NumberField.shapeSpaceEquivNormPosDefQuotient 3)
      ((NumberField.shapeSpaceEquivNormPosDefQuotient 3).symm _) at hq
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hq
  obtain ⟨U₀, hU₀⟩ := Quotient.exact hq
  have hmat := congrArg (fun X : NormPosDefMatrix 3 ↦ (U₀⁻¹ • X).mat) hU₀
  rw [inv_smul_smul, NormPosDefMatrix.smul_mat] at hmat
  have hgram : ∀ (t : QuarticType) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂),
      Matrix.gram ℝ (torusRowFrame
        ((torusGL t (canonicalB t) hz₁ hz₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) =
        torusGram t z₁ z₂ := fun t _ _ hz₁ hz₂ ↦ by
    rw [gram_torusRowFrame, torusGL_mul_transpose t (canonicalB t) hz₁ hz₂,
      ← canonicalChangeMatrixThree_def, canonicalChangeMatrixThree_eq, torusGram]
  let G₁ := Matrix.gram ℝ (torusRowFrame
    ((torusGL t₁ (canonicalB t₁) hx₁ hx₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ))
  let G₂ := Matrix.gram ℝ (torusRowFrame
    ((torusGL t₂ (canonicalB t₂) hy₁ hy₂ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ))
  change G₂.det ^ (-1 / ((3 : ℕ) : ℝ)) • G₂ =
    glReal U₀⁻¹ * (G₁.det ^ (-1 / ((3 : ℕ) : ℝ)) • G₁) * (glReal U₀⁻¹)ᵀ at hmat
  have hG₁ : G₁ = torusGram t₁ x₁ x₂ := hgram t₁ hx₁ hx₂
  have hG₂ : G₂ = torusGram t₂ y₁ y₂ := hgram t₂ hy₁ hy₂
  rw [hG₁, hG₂] at hmat
  let s₁ : ℝ := (torusGram t₁ x₁ x₂).det ^ (-1 / ((3 : ℕ) : ℝ))
  let s₂ : ℝ := (torusGram t₂ y₁ y₂).det ^ (-1 / ((3 : ℕ) : ℝ))
  have hs₁ : 0 < s₁ := Real.rpow_pos_of_pos (det_torusGram_pos t₁ hx₁ hx₂) _
  have hs₂ : 0 < s₂ := Real.rpow_pos_of_pos (det_torusGram_pos t₂ hy₁ hy₂) _
  have hsmul : s₁ • (glReal U₀⁻¹ * torusGram t₁ x₁ x₂ * (glReal U₀⁻¹)ᵀ) =
      s₂ • torusGram t₂ y₁ y₂ := by
    simpa [s₁, s₂, Matrix.mul_smul, Matrix.smul_mul] using hmat.symm
  refine ⟨U₀⁻¹, s₁⁻¹ * s₂, mul_pos (inv_pos.mpr hs₁) hs₂, ?_⟩
  have hinv := congrArg (s₁⁻¹ • ·) hsmul
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hs₁.ne', one_smul] at hinv

private def ratPartMat (t : QuarticType) (b : ℤ) : Matrix (Fin 3) (Fin 3) ℚ :=
  canonMat t * Matrix.diagonal ![1 / (b : ℚ), 0, 0] * (canonMat t)ᵀ

private def sqrtPartMat (t : QuarticType) (aNat cNat : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  canonMat t * Matrix.diagonal ![0, 1 / (aNat : ℚ), 1 / (cNat : ℚ)] * (canonMat t)ᵀ

private lemma torusGram_eq_rat_add_sqrt {a b c : ℤ} (t : QuarticType) (ha : a ≠ 0) (hc : 0 < c) :
    torusGram t (|(a : ℝ)| / (c : ℝ)) (b : ℝ) =
      (ratPartMat t b).map ((↑) : ℚ → ℝ) +
        Real.sqrt ((a.natAbs * c.natAbs : ℕ) : ℝ) •
          (sqrtPartMat t a.natAbs c.natAbs).map ((↑) : ℚ → ℝ) := by
  have ha_posR : (0 : ℝ) < (a.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hc_posR : (0 : ℝ) < (c.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hc.ne')
  have haR : (|(a : ℝ)| : ℝ) = (a.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hcR : (c : ℝ) = (c.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hc.le]
  have hsq1 : Real.sqrt (1 / (|(a : ℝ)| / (c : ℝ))) =
      Real.sqrt ((a.natAbs * c.natAbs : ℕ) : ℝ) * (1 / (a.natAbs : ℝ)) := by
    rw [haR, hcR, one_div_div, Real.sqrt_div hc_posR.le, Nat.cast_mul, Real.sqrt_mul ha_posR.le]
    field_simp [ha_posR.ne']; rw [Real.sq_sqrt ha_posR.le]
  have hsq2 : Real.sqrt (|(a : ℝ)| / (c : ℝ)) =
      Real.sqrt ((a.natAbs * c.natAbs : ℕ) : ℝ) * (1 / (c.natAbs : ℝ)) := by
    rw [haR, hcR, Real.sqrt_div ha_posR.le, Nat.cast_mul, Real.sqrt_mul ha_posR.le]
    field_simp [hc_posR.ne']; rw [Real.sq_sqrt hc_posR.le]
  have hdiag : torusDiagParam (|(a : ℝ)| / (c : ℝ)) (b : ℝ) =
      (Matrix.diagonal ![1 / (b : ℚ), 0, 0]).map ((↑) : ℚ → ℝ) +
        Real.sqrt ((a.natAbs * c.natAbs : ℕ) : ℝ) •
          (Matrix.diagonal ![0, 1 / (a.natAbs : ℚ), 1 / (c.natAbs : ℚ)]).map ((↑) : ℚ → ℝ) := by
    rw [torusDiagParam_def, hsq1, hsq2]; refine mat_ext3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  rw [torusGram, hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ratPartMat, sqrtPartMat, conj_map_rat, conj_map_rat]

private lemma mat_conj_ratCast (U : GL (Fin 3) ℤ) (A : Matrix (Fin 3) (Fin 3) ℚ) :
    glReal U * (A.map ((↑) : ℚ → ℝ)) * (glReal U)ᵀ =
      ((toRat (U : Matrix (Fin 3) (Fin 3) ℤ) * A *
        (toRat (U : Matrix (Fin 3) (Fin 3) ℤ))ᵀ).map ((↑) : ℚ → ℝ)) := by
  have hU : glReal U = (toRat (U : Matrix (Fin 3) (Fin 3) ℤ)).map ((↑) : ℚ → ℝ) := by
    ext i j; simp [glReal, toRat]
  rw [hU, conj_map_rat]

private lemma conj_torusGram_split {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (hc₁ : 0 < c₁) (ha₂ : a₂ ≠ 0) (hc₂ : 0 < c₂)
    (U : GL (Fin 3) ℤ) {lam : ℝ} (heq : torusConj U a₁ b₁ c₁ a₂ b₂ c₂ lam) :
    let t₁ := quarticTypeOf (tripleValue a₁ b₁ c₁)
    let t₂ := quarticTypeOf (tripleValue a₂ b₂ c₂)
    let UQ := toRat (U : Matrix (Fin 3) (Fin 3) ℤ)
    ((UQ * ratPartMat t₁ b₁ * UQᵀ).map ((↑) : ℚ → ℝ)) +
      Real.sqrt ((a₁.natAbs * c₁.natAbs : ℕ) : ℝ) •
        ((UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ).map ((↑) : ℚ → ℝ)) =
    lam • ((ratPartMat t₂ b₂).map ((↑) : ℚ → ℝ) +
      Real.sqrt ((a₂.natAbs * c₂.natAbs : ℕ) : ℝ) •
        (sqrtPartMat t₂ a₂.natAbs c₂.natAbs).map ((↑) : ℚ → ℝ)) := by
  intro t₁ t₂ UQ
  rw [← mat_conj_ratCast U (ratPartMat t₁ b₁),
    ← mat_conj_ratCast U (sqrtPartMat t₁ a₁.natAbs c₁.natAbs),
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add,
    ← torusGram_eq_rat_add_sqrt t₁ ha₁ hc₁, heq, torusGram_eq_rat_add_sqrt t₂ ha₂ hc₂]

private def pRat : QuarticType → (Fin 3 → ℤ)
  | .I => ![2, 0, 1] | .II => ![1, 0, 0] | .III => ![1, 0, 0]
  | .IV => ![2, 1, 0] | .V => ![2, 1, 1]

private def ratScale : QuarticType → ℚ
  | .I => 1 / 4 | .II => 1 | .III => 1 / 2 | .IV => 1 / 2 | .V => 1 / 2

private def C12 : QuarticType → Matrix (Fin 2) (Fin 2) ℚ
  | .I => !![1, 0; 1 / 4, 1 / 4] | .II => 1 | .III => !![1, 0; 1 / 2, 1 / 2]
  | .IV => !![1 / 2, 0; 1 / 2, 1 / 2] | .V => !![1 / 2, 0; 1 / 4, 1 / 4]

private lemma canonMat_col_zero (t : QuarticType) (i : Fin 3) :
    canonMat t i 0 = ratScale t * (pRat t i : ℚ) := by
  cases t <;> fin_cases i <;> norm_num [canonMat, ratScale, pRat, Matrix.one_apply]

private lemma canonMat_succ_succ (t : QuarticType) (i j : Fin 2) :
    canonMat t i.succ j.succ = C12 t i j := by
  cases t <;> fin_cases i <;> fin_cases j <;> norm_num [canonMat, C12]

private lemma ratPartMat_eq_vecMulVec (t : QuarticType) (b : ℤ) (i j : Fin 3) :
    ratPartMat t b i j = (ratScale t ^ 2 / (b : ℚ)) * ((pRat t i : ℚ) * (pRat t j : ℚ)) := by
  simp only [ratPartMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    Fin.sum_univ_three, canonMat_col_zero]
  norm_num; ring

private def S12 (t : QuarticType) (aNat cNat : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  C12 t * Matrix.diagonal ![1 / (aNat : ℚ), 1 / (cNat : ℚ)] * (C12 t)ᵀ

private lemma sqrtPartMat_zero_row (t : QuarticType) (aNat cNat : ℕ) (j : Fin 3) :
    sqrtPartMat t aNat cNat 0 j = 0 ∧ sqrtPartMat t aNat cNat j 0 = 0 := by
  simp only [sqrtPartMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  cases t <;> fin_cases j <;> norm_num [canonMat]

private lemma sqrtPartMat_succ_succ (t : QuarticType) (aNat cNat : ℕ) (i j : Fin 2) :
    sqrtPartMat t aNat cNat i.succ j.succ = S12 t aNat cNat i j := by
  have h00 : canonMat t 1 1 = C12 t 0 0 := canonMat_succ_succ t 0 0
  have h01 : canonMat t 1 2 = C12 t 0 1 := canonMat_succ_succ t 0 1
  have h10 : canonMat t 2 1 = C12 t 1 0 := canonMat_succ_succ t 1 0
  have h11 : canonMat t 2 2 = C12 t 1 1 := canonMat_succ_succ t 1 1
  fin_cases i <;> fin_cases j <;> simp [sqrtPartMat, S12, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, h00, h01, h10, h11]

private lemma ratPartMat_zero_zero_pos (t : QuarticType) {b : ℤ} (hb : 0 < b) :
    0 < ratPartMat t b 0 0 := by
  rw [ratPartMat_eq_vecMulVec]; cases t <;> norm_num [ratScale, pRat] <;> positivity

private lemma sqrtPartMat_one_one_pos (t : QuarticType) {aNat cNat : ℕ} (ha : 0 < aNat) :
    0 < sqrtPartMat t aNat cNat 1 1 := by
  change 0 < sqrtPartMat t aNat cNat (0 : Fin 2).succ (0 : Fin 2).succ
  rw [sqrtPartMat_succ_succ, S12]
  have _haQ : (0 : ℚ) < (aNat : ℚ) := Nat.cast_pos.mpr ha
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
  cases t <;> norm_num [C12, Matrix.one_apply] <;> positivity

private lemma extract_rat_scale_and_disc {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂)
    (U : GL (Fin 3) ℤ) {lam : ℝ} (hlam : 0 < lam)
    (heq : torusConj U a₁ b₁ c₁ a₂ b₂ c₂ lam) :
    let d₁ := a₁.natAbs * c₁.natAbs
    let d₂ := a₂.natAbs * c₂.natAbs
    ∃ r : ℚ, 0 < r ∧ (r : ℝ) = lam ∧ ((d₁ = 1 ∧ d₂ = 1) ∨ (1 < d₁ ∧ d₁ = d₂)) := by
  intro d₁ d₂
  set t₁ := quarticTypeOf (tripleValue a₁ b₁ c₁); set t₂ := quarticTypeOf (tripleValue a₂ b₂ c₂)
  rcases (isFunakuraNormal_iff a₁ b₁ c₁).mp hF₁ with ⟨hT₁, _, _, _⟩
  rcases (isFunakuraNormal_iff a₂ b₂ c₂).mp hF₂ with ⟨hT₂, _, _, _⟩
  rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with ⟨_, _, _, _, _, _, _hb₁, hc₁, ha₁, _, _⟩
  rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, _, hb₂, hc₂, ha₂, _, _⟩
  have hsf₁ := squarefree_natAbs_mul_of_isTripleNorm hT₁
  have hsf₂ := squarefree_natAbs_mul_of_isTripleNorm hT₂
  have hd₁_pos := mul_pos (Int.natAbs_pos.mpr ha₁) (Int.natAbs_pos.mpr hc₁.ne')
  have hd₂_pos := mul_pos (Int.natAbs_pos.mpr ha₂) (Int.natAbs_pos.mpr hc₂.ne')
  set UQ := toRat (U : Matrix (Fin 3) (Fin 3) ℤ)
  have hmat_eq := conj_torusGram_split ha₁ hc₁ ha₂ hc₂ U heq
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hmat_eq
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h00
  rw [(sqrtPartMat_zero_row t₂ a₂.natAbs c₂.natAbs 0).1, Rat.cast_zero, mul_zero, add_zero] at h00
  set α : ℚ := (UQ * ratPartMat t₁ b₁ * UQᵀ) 0 0 / ratPartMat t₂ b₂ 0 0
  set β : ℚ := (UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ) 0 0 / ratPartMat t₂ b₂ 0 0
  have hlam_form : lam = (α : ℝ) + (β : ℝ) * Real.sqrt (d₁ : ℝ) := by
    have hrR : (ratPartMat t₂ b₂ 0 0 : ℝ) ≠ 0 :=
      (Rat.cast_pos.mpr (ratPartMat_zero_zero_pos t₂ hb₂)).ne'
    dsimp only [t₁, t₂, UQ, d₁, α, β] at h00 ⊢
    push_cast at h00 ⊢
    field_simp [hrR]
    rw [eq_div_iff hrR]
    linarith
  have hdet_eq := congrArg Matrix.det heq
  have hU_sq : (glReal U).det ^ 2 = 1 := by
    rw [← sq_abs, NormPosDefMatrix.det_glInt_map_eq_one U, one_pow]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show ∀ a b : ℝ, a * b * a = a ^ 2 * b from fun _ _ ↦ by ring,
    hU_sq, one_mul, Matrix.det_smul, Fintype.card_fin,
    det_torusGram_rat t₁ ha₁ hc₁, det_torusGram_rat t₂ ha₂ hc₂] at hdet_eq
  let detQ₁ : ℚ := (canonMat t₁).det ^ 2 / (b₁ : ℚ)
  let detQ₂ : ℚ := (canonMat t₂).det ^ 2 / (b₂ : ℚ)
  have hdetQ₂_pos : 0 < detQ₂ := div_pos (pow_pos (det_canonMat_pos t₂) 2) (Int.cast_pos.mpr hb₂)
  have hlam_cube : lam ^ 3 = ((detQ₁ / detQ₂ : ℚ) : ℝ) := by
    have hd2R : (detQ₂ : ℝ) ≠ 0 := (Rat.cast_pos.mpr hdetQ₂_pos).ne'
    have hdet' : (detQ₁ : ℝ) = lam ^ 3 * (detQ₂ : ℝ) := hdet_eq
    push_cast; field_simp [hd2R]; exact hdet'.symm
  obtain ⟨r, hr_pos, hr_eq⟩ : ∃ r : ℚ, 0 < r ∧ (r : ℝ) = lam := by
    by_cases hd₁_eq : d₁ = 1
    · have hcast : ((α + β : ℚ) : ℝ) = lam := by
        rw [hlam_form, hd₁_eq, Nat.cast_one, Real.sqrt_one]; push_cast; ring
      exact ⟨α + β, Rat.cast_pos.mp (hcast.symm ▸ hlam), hcast⟩
    · have hβ0 := rat_add_mul_sqrt_cube_eq_rat hsf₁ (by omega) (by rw [← hlam_form, hlam_cube])
      have hcast : (α : ℝ) = lam := by rw [hlam_form, hβ0]; simp
      exact ⟨α, Rat.cast_pos.mp (hcast.symm ▸ hlam), hcast⟩
  refine ⟨r, hr_pos, hr_eq, ?_⟩; rw [← hr_eq] at hmat_eq
  have hS₂11_pos : 0 < sqrtPartMat t₂ a₂.natAbs c₂.natAbs 1 1 :=
    sqrtPartMat_one_one_pos t₂ (Int.natAbs_pos.mpr ha₂)
  by_cases hd₁_eq : d₁ = 1
  · left; refine ⟨hd₁_eq, ?_⟩; by_contra hd₂_ne
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hmat_eq
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h11
    rw [show (a₁.natAbs * c₁.natAbs : ℕ) = 1 from hd₁_eq, Nat.cast_one, Real.sqrt_one,
      one_mul] at h11
    have h0 := (rat_mul_sqrt_eq_rat_imp hsf₂ (by omega)
      (q₁ := r * sqrtPartMat t₂ a₂.natAbs c₂.natAbs 1 1)
      (q₂ := (UQ * ratPartMat t₁ b₁ * UQᵀ) 1 1 +
        (UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ) 1 1 - r * ratPartMat t₂ b₂ 1 1)
      (by dsimp only [t₁, t₂, UQ] at *; push_cast at h11 ⊢; linarith)).1
    have := mul_pos hr_pos hS₂11_pos; linarith
  · right
    have hd₁_gt : 1 < d₁ := by omega
    refine ⟨hd₁_gt, ?_⟩
    by_cases hd₂_eq : d₂ = 1
    · exfalso
      have hmat0 : UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ = 0 := by
        ext i j
        have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hmat_eq
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
        rw [show (a₂.natAbs * c₂.natAbs : ℕ) = 1 from hd₂_eq, Nat.cast_one, Real.sqrt_one,
          one_mul] at hij
        exact (rat_mul_sqrt_eq_rat_imp hsf₁ hd₁_gt
          (q₁ := (UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ) i j)
          (q₂ := r * (ratPartMat t₂ b₂ i j + sqrtPartMat t₂ a₂.natAbs c₂.natAbs i j) -
            (UQ * ratPartMat t₁ b₁ * UQᵀ) i j)
          (by dsimp only [t₁, t₂, UQ] at *; push_cast at hij ⊢; linarith)).1
      let UinvQ := toRat ((U⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)
      have hU_inv : UinvQ * UQ = 1 := by
        change ((U⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℚ) *
            ((U : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℚ) = 1
        rw [← Matrix.map_mul,
          show ((U⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) * U = 1 by
            change ((U⁻¹ * U : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = 1; simp]
        exact Matrix.map_one _ Int.cast_zero Int.cast_one
      have hS₁_zero : sqrtPartMat t₁ a₁.natAbs c₁.natAbs = 0 := by
        calc sqrtPartMat t₁ a₁.natAbs c₁.natAbs
            = (UinvQ * UQ) * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * (UQᵀ * UinvQᵀ) := by
              rw [hU_inv, ← Matrix.transpose_mul, hU_inv, Matrix.transpose_one,
                Matrix.one_mul, Matrix.mul_one]
          _ = UinvQ * (UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ) * UinvQᵀ := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hmat0]; simp
      have h11_pos : 0 < sqrtPartMat t₁ a₁.natAbs c₁.natAbs 1 1 :=
        sqrtPartMat_one_one_pos t₁ (Int.natAbs_pos.mpr ha₁)
      rw [hS₁_zero] at h11_pos; norm_num at h11_pos
    · have hd₂_gt : 1 < d₂ := by omega
      have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hmat_eq
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h11
      let C : ℚ := (UQ * ratPartMat t₁ b₁ * UQᵀ) 1 1 - r * ratPartMat t₂ b₂ 1 1
      let B₁ : ℚ := (UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ) 1 1
      let B₂ : ℚ := r * sqrtPartMat t₂ a₂.natAbs c₂.natAbs 1 1
      have hB₂_pos : 0 < B₂ := mul_pos hr_pos hS₂11_pos
      have hlin : (B₂ : ℝ) * Real.sqrt (d₂ : ℝ) = (C : ℝ) + (B₁ : ℝ) * Real.sqrt (d₁ : ℝ) := by
        dsimp only [t₁, t₂, UQ, d₁, d₂, C, B₁, B₂] at *; push_cast at h11 ⊢; linarith
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hlin
      have hsq1 : Real.sqrt (d₁ : ℝ) ^ 2 = (d₁ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d₁)
      have hsq2 : Real.sqrt (d₂ : ℝ) ^ 2 = (d₂ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d₂)
      have hsqrt₁ : ((2 * C * B₁ : ℚ) : ℝ) * Real.sqrt (d₁ : ℝ) =
          ((B₂ ^ 2 * (d₂ : ℚ) - C ^ 2 - B₁ ^ 2 * (d₁ : ℚ) : ℚ) : ℝ) := by
        push_cast; linear_combination (B₂ : ℝ) ^ 2 * hsq2 - (B₁ : ℝ) ^ 2 * hsq1 - hsq
      obtain ⟨h2CB, hsq_rat0⟩ := rat_mul_sqrt_eq_rat_imp hsf₁ hd₁_gt hsqrt₁
      have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ by
        have hq : (C / B₂) ^ 2 = (d₂ : ℚ) := by
          rw [h0] at hsq_rat0; field_simp [hB₂_pos.ne']; linarith
        have := rat_sq_eq_nat_imp_one hsf₂ hd₂_pos hq; omega
      have hC0 : C = 0 := (mul_eq_zero.mp h2CB).resolve_right hB₁_ne |> fun h ↦ by linarith
      have heqQ : (B₁ / B₂) ^ 2 * (d₁ : ℚ) = (d₂ : ℚ) := by
        rw [hC0] at hsq_rat0; field_simp [hB₂_pos.ne']; linarith
      exact squarefree_eq_of_rat_sq_mul hsf₁ hsf₂ hd₁_pos hd₂_pos
        (div_ne_zero hB₁_ne hB₂_pos.ne') heqQ

/-! ### 3. Case `d₁ = d₂ = 1` (Types II and V at `(-1, b, 1)`) -/

private lemma neg_sq_type_and_primMat {b : ℤ} (hF : IsFunakuraNormal (-1) b 1) :
    let t := quarticTypeOf (tripleValue (-1) b 1)
    let μ : ℤ := if t = .II then b else 4 * b
    let M : Matrix (Fin 3) (Fin 3) ℤ :=
      if t = .II then Matrix.diagonal ![1, b, b]
      else Matrix.of ![![4, 2, 2], ![2, b + 1, b / 2 + 1], ![2, b / 2 + 1, b / 2 + 1]]
    (t = .II ∨ t = .V) ∧ 0 < μ ∧ M.det = b ^ 2 ∧
      (∀ k : ℤ, (∀ i j : Fin 3, k ∣ M i j) → k ∣ 1) ∧
      toRat M = (μ : ℚ) • (ratPartMat t b + sqrtPartMat t 1 1) := by
  rcases (isFunakuraNormal_iff (-1) b 1).mp hF with ⟨hT, _, _, _⟩
  rcases (isTripleNorm_iff (-1) b 1).mp hT with ⟨_, hsb, _, _, _, _, hb, _, _, _, _⟩
  have h8 := not_eight_dvd_of_isFunakuraNormal hF
  have hb4 : b % 4 ≠ 0 := fun h ↦ not_four_dvd_of_sf hsb (Int.dvd_of_emod_eq_zero h)
  rcases Int.emod_two_eq_zero_or_one b with hb_even | hb_odd
  · have hm32 : tripleValue (-1) b 1 % 32 = 28 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, b = 2 * k := ⟨b / 2, by omega⟩
      obtain ⟨s, hs⟩ : ∃ s : ℤ, k = 2 * s + 1 := ⟨k / 2, by omega⟩
      rcases Int.even_or_odd s with ⟨u, hu⟩ | ⟨u, hu⟩
      · have h1 : s * (s + 1) = 2 * (u * (2 * u + 1)) := by rw [hu]; ring
        have : tripleValue (-1) b 1 = -4 - 32 * (u * (2 * u + 1)) := by
          rw [tripleValue_def, hk, hs]; linear_combination -16 * h1
        omega
      · have h1 : s * (s + 1) = 2 * ((2 * u + 1) * (u + 1)) := by rw [hu]; ring
        have : tripleValue (-1) b 1 = -4 - 32 * ((2 * u + 1) * (u + 1)) := by
          rw [tripleValue_def, hk, hs]; linear_combination -16 * h1
        omega
    have ht : quarticTypeOf (tripleValue (-1) b 1) = .V :=
      (quarticTypeOf_eq_iff_of_not_eight_dvd h8).2.2.2.2.mpr hm32
    dsimp only; refine ⟨Or.inr ht, ?_⟩
    rw [ht]; simp only [reduceCtorEq, ↓reduceIte]
    have hb_pos := hb
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = 2 * k := ⟨b / 2, by omega⟩
    have hk_div : (2 * k) / 2 = k := Int.mul_ediv_cancel_left k (by decide)
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_three, hk_div]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · intro g hg; obtain ⟨u, hu⟩ := hg 0 1; obtain ⟨v, hv⟩ := hg 1 1
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hu hv
      exact ⟨v - k * u, by linear_combination hv - k * hu⟩
    · refine mat_ext3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [hk_div, toRat, ratPartMat, sqrtPartMat, canonMat, Matrix.map_apply,
          Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, Fin.sum_univ_three, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num <;> field_simp [hkQ] <;> ring
  · have hm4 : tripleValue (-1) b 1 % 4 = 3 := by
      have hb1 : b = 2 * (b / 2) + 1 := by omega
      rw [tripleValue_def, hb1]; ring_nf; omega
    have ht : quarticTypeOf (tripleValue (-1) b 1) = .II :=
      (quarticTypeOf_eq_iff_of_not_eight_dvd h8).2.1.mpr (Or.inr hm4)
    dsimp only; refine ⟨Or.inl ht, ?_⟩
    rw [ht]; simp only [↓reduceIte]
    refine ⟨hb, by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp; ring,
      fun k hk ↦ by simpa using hk 0 0, ?_⟩
    have hbQ : (b : ℚ) ≠ 0 := (Int.cast_pos.mpr hb).ne'
    refine mat_ext3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [toRat, ratPartMat, sqrtPartMat, canonMat, Matrix.map_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three, smul_eq_mul] <;>
      norm_num; field_simp [hbQ]

private lemma solve_d_eq_one_case {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂)
    (hd₁ : a₁.natAbs * c₁.natAbs = 1) (hd₂ : a₂.natAbs * c₂.natAbs = 1)
    (U : GL (Fin 3) ℤ) {r : ℚ} (hr : 0 < r)
    (heq : torusConj U a₁ b₁ c₁ a₂ b₂ c₂ (r : ℝ)) :
    quarticTypeOf (tripleValue a₁ b₁ c₁) = quarticTypeOf (tripleValue a₂ b₂ c₂) ∧
      a₁.natAbs = a₂.natAbs ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rcases (isFunakuraNormal_iff a₁ b₁ c₁).mp hF₁ with ⟨hT₁, _, _, _⟩
  rcases (isFunakuraNormal_iff a₂ b₂ c₂).mp hF₂ with ⟨hT₂, _, _, _⟩
  rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with ⟨_, _, _, _, _, _, hb₁, _, _, _, _⟩
  rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, _, hb₂, _, _, _, _⟩
  have ha₁_abs := Nat.eq_one_of_mul_eq_one_right hd₁; have hc₁_abs :=
    Nat.eq_one_of_mul_eq_one_left hd₁
  have ha₂_abs := Nat.eq_one_of_mul_eq_one_right hd₂; have hc₂_abs :=
    Nat.eq_one_of_mul_eq_one_left hd₂
  have ha₁_neg : a₁ = -1 := by omega
  have hc₁_one : c₁ = 1 := by omega
  have ha₂_neg : a₂ = -1 := by omega
  have hc₂_one : c₂ = 1 := by omega
  subst ha₁_neg; subst hc₁_one; subst ha₂_neg; subst hc₂_one
  set t₁ := quarticTypeOf (tripleValue (-1) b₁ 1); set t₂ := quarticTypeOf (tripleValue (-1) b₂ 1)
  rcases neg_sq_type_and_primMat hF₁ with ⟨_, hμ₁_pos, hdet₁, hprim₁, hM₁_map⟩
  rcases neg_sq_type_and_primMat hF₂ with ⟨_, hμ₂_pos, hdet₂, hprim₂, hM₂_map⟩
  set μ₁ : ℤ := if t₁ = .II then b₁ else 4 * b₁
  set μ₂ : ℤ := if t₂ = .II then b₂ else 4 * b₂
  set M₁ : Matrix (Fin 3) (Fin 3) ℤ := if t₁ = .II then Matrix.diagonal ![1, b₁, b₁]
    else Matrix.of ![![4, 2, 2], ![2, b₁ + 1, b₁ / 2 + 1], ![2, b₁ / 2 + 1, b₁ / 2 + 1]]
  set M₂ : Matrix (Fin 3) (Fin 3) ℤ := if t₂ = .II then Matrix.diagonal ![1, b₂, b₂]
    else Matrix.of ![![4, 2, 2], ![2, b₂ + 1, b₂ / 2 + 1], ![2, b₂ / 2 + 1, b₂ / 2 + 1]]
  set UQ := toRat (U : Matrix (Fin 3) (Fin 3) ℤ)
  have hrat : UQ * (ratPartMat t₁ b₁ + sqrtPartMat t₁ 1 1) * UQᵀ =
      r • (ratPartMat t₂ b₂ + sqrtPartMat t₂ 1 1) := by
    have h1 := conj_torusGram_split (by decide) zero_lt_one (by decide) zero_lt_one U heq
    simp only [Int.natAbs_neg, Int.natAbs_one, mul_one, Nat.cast_one, Real.sqrt_one, one_smul] at h1
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) h1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
    exact Rat.cast_injective (α := ℝ) (by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; exact hij)
  let q : ℚ := r * (μ₁ : ℚ) / (μ₂ : ℚ)
  have hq_pos : 0 < q := div_pos (mul_pos hr (Int.cast_pos.mpr hμ₁_pos)) (Int.cast_pos.mpr hμ₂_pos)
  have hM_rat : toRat ((U : Matrix (Fin 3) (Fin 3) ℤ) * M₁ * (U : Matrix (Fin 3) (Fin 3) ℤ)ᵀ) =
      q • toRat M₂ := by
    have h1 : toRat ((U : Matrix (Fin 3) (Fin 3) ℤ) * M₁ * (U : Matrix (Fin 3) (Fin 3) ℤ)ᵀ) =
        UQ * toRat M₁ * UQᵀ := by ext i j; simp [UQ, toRat, Matrix.mul_apply]
    rw [h1, hM₁_map, hM₂_map, Matrix.mul_smul, Matrix.smul_mul, hrat, smul_smul, smul_smul]
    congr 1; dsimp only [q]; field_simp [(Int.cast_pos.mpr hμ₂_pos).ne']
  have hZ : (q.den : ℤ) • ((U : Matrix (Fin 3) (Fin 3) ℤ) * M₁ * (U : Matrix (Fin 3) (Fin 3) ℤ)ᵀ) =
      q.num • M₂ := by
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M i j) hM_rat
    simp only [toRat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hij
    rw [(Rat.num_div_den q).symm] at hij
    have hQ : ((q.den : ℤ) : ℚ) * (((U : Matrix (Fin 3) (Fin 3) ℤ) * M₁ *
          (U : Matrix (Fin 3) (Fin 3) ℤ)ᵀ) i j : ℚ) = (q.num : ℚ) * (M₂ i j : ℚ) := by
      push_cast; rw [hij]; field_simp [hden_ne]
    exact Int.cast_injective (α := ℚ) (by simpa [Matrix.smul_apply, smul_eq_mul] using hQ)
  have hcop : IsCoprime q.num (q.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)
  have hden1 : (q.den : ℤ) = 1 := Int.le_antisymm
    (Int.le_of_dvd zero_lt_one (hprim₂ (q.den : ℤ) fun i j ↦ by
      have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M i j) hZ
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact hcop.symm.dvd_of_dvd_mul_left ⟨_, hij.symm⟩))
    (Int.natCast_pos.mpr q.den_pos)
  have hnum1 : q.num = 1 := by
    let Uinv : Matrix (Fin 3) (Fin 3) ℤ := ((U⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)
    have hU_inv : Uinv * (U : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
      change ((U⁻¹ * U : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = 1; simp
    have hM₁_rec : M₁ = Uinv * ((U : Matrix (Fin 3) (Fin 3) ℤ) * M₁ *
        (U : Matrix (Fin 3) (Fin 3) ℤ)ᵀ) * Uinvᵀ := by
      calc M₁ = (Uinv * U) * M₁ * ((U : Matrix (Fin 3) (Fin 3) ℤ)ᵀ * Uinvᵀ) := by
            rw [hU_inv, ← Matrix.transpose_mul, hU_inv, Matrix.transpose_one,
              Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    refine Int.le_antisymm (Int.le_of_dvd zero_lt_one (hprim₁ q.num fun i j ↦ ?_))
      (Rat.num_pos.mpr hq_pos)
    rw [hM₁_rec, Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
    rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right ?_ _
    have hkl := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M l k) hZ
    simp only [Matrix.smul_apply, smul_eq_mul, hden1, one_mul] at hkl
    exact ⟨M₂ l k, hkl⟩
  rw [hden1, hnum1, one_smul, one_smul] at hZ
  have hdet_Z := congrArg Matrix.det hZ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet_Z
  have hU_det2 : ((U : Matrix (Fin 3) (Fin 3) ℤ).det) ^ 2 = 1 :=
    sq_eq_one_iff_int.mpr (Int.isUnit_iff.mp U.det.isUnit)
  have hdet_sq : (U : Matrix (Fin 3) (Fin 3) ℤ).det * M₁.det *
      (U : Matrix (Fin 3) (Fin 3) ℤ).det = M₁.det := by
    calc (U : Matrix (Fin 3) (Fin 3) ℤ).det * M₁.det * (U : Matrix (Fin 3) (Fin 3) ℤ).det
        = ((U : Matrix (Fin 3) (Fin 3) ℤ).det) ^ 2 * M₁.det := by ring
      _ = M₁.det := by rw [hU_det2, one_mul]
  rw [hdet_sq, hdet₁, hdet₂] at hdet_Z
  have hb_eq : b₁ = b₂ := by nlinarith
  subst hb_eq; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 4. Case `1 < d₁ = d₂`: Orbit Separation and `2 × 2` Diophantine Reduction -/

private lemma pRat_prim (t : QuarticType) : ∀ g : ℤ, (∀ i : Fin 3, g ∣ pRat t i) → g ∣ 1 := by
  intro g hg; cases t <;> [exact hg 2; exact hg 0; exact hg 0; exact hg 1; exact hg 1]

private def C12Inv : QuarticType → Matrix (Fin 2) (Fin 2) ℚ
  | .I => !![1, 0; -1, 4] | .II => 1 | .III => !![1, 0; -1, 2]
  | .IV => !![2, 0; -2, 2] | .V => !![2, 0; -2, 4]

private lemma C12Inv_mul_C12 (t : QuarticType) : C12Inv t * C12 t = 1 := by
  cases t <;> refine mat_ext2 ?_ ?_ ?_ ?_ <;>
    simp [C12Inv, C12, Matrix.mul_apply, Fin.sum_univ_two]

private lemma C12_mul_C12Inv (t : QuarticType) : C12 t * C12Inv t = 1 := by
  cases t <;> refine mat_ext2 ?_ ?_ ?_ ?_ <;>
    simp [C12Inv, C12, Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_C12 (t : QuarticType) :
    (C12 t).det =
      match t with | .I => 1 / 4 | .II => 1 | .III => 1 / 2 | .IV => 1 / 4 | .V => 1 / 8 := by
  cases t <;> simp [C12, Matrix.det_fin_two] <;> norm_num

private lemma S12_posDef_eq_zero (t : QuarticType) {aNat cNat : ℕ} (ha : 0 < aNat) (hc : 0 < cNat)
    {v : Fin 2 → ℚ} (hv : v ⬝ᵥ (S12 t aNat cNat *ᵥ v) = 0) : v = 0 := by
  let w : Fin 2 → ℚ := (C12 t)ᵀ *ᵥ v
  have haQ : (0 : ℚ) < (aNat : ℚ) := Nat.cast_pos.mpr ha
  have hcQ : (0 : ℚ) < (cNat : ℚ) := Nat.cast_pos.mpr hc
  have hdot : v ⬝ᵥ (S12 t aNat cNat *ᵥ v) = w 0 ^ 2 / (aNat : ℚ) + w 1 ^ 2 / (cNat : ℚ) := by
    simp [S12, w, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h1 : 0 ≤ w 0 ^ 2 / (aNat : ℚ) := div_nonneg (sq_nonneg _) haQ.le
  have h2 : 0 ≤ w 1 ^ 2 / (cNat : ℚ) := div_nonneg (sq_nonneg _) hcQ.le
  have hw0 : w 0 = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right haQ.ne')
  have hw1 : w 1 = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hcQ.ne')
  have hw_zero : w = 0 := by ext i; fin_cases i <;> assumption
  have ht_inv : (C12Inv t)ᵀ * (C12 t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, C12_mul_C12Inv t, Matrix.transpose_one]
  calc v = ((C12Inv t)ᵀ * (C12 t)ᵀ) *ᵥ v := by rw [ht_inv, Matrix.one_mulVec]
    _ = (C12Inv t)ᵀ *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hw_zero, Matrix.mulVec_zero]

private def kappa8 : QuarticType → ℤ
  | .I => 8 | .II => 8 | .III => 16 | .IV => 2 | .V => 1

private lemma ratScale_mul_pRat_zero (t : QuarticType) :
    (ratScale t * (pRat t 0 : ℚ)) ^ 2 * ((kappa8 t : ℚ) / 8) = (C12 t).det := by
  cases t <;> norm_num [ratScale, pRat, kappa8, det_C12]

private lemma solve_gl2_int_ac {a₁ c₁ a₂ c₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hcop₁ : Nat.Coprime a₁ c₁) (hd_eq : a₁ * c₁ = a₂ * c₂) (hd_gt : 1 < a₁ * c₁)
    (hc₁_odd : Odd c₁) (hc₂_odd : Odd c₂)
    (hle₁ : Odd a₁ → c₁ ≤ a₁) (hle₂ : Odd a₂ → c₂ ≤ a₂)
    (W : Matrix (Fin 2) (Fin 2) ℤ) (hdet : W.det = 1 ∨ W.det = -1)
    (h00 : W 0 0 ^ 2 * (c₁ : ℤ) + W 0 1 ^ 2 * (a₁ : ℤ) = (c₂ : ℤ))
    (h11 : W 1 0 ^ 2 * (c₁ : ℤ) + W 1 1 ^ 2 * (a₁ : ℤ) = (a₂ : ℤ))
    (h01 : W 0 0 * W 1 0 * (c₁ : ℤ) + W 0 1 * W 1 1 * (a₁ : ℤ) = 0) :
    a₁ = a₂ ∧ c₁ = c₂ := by
  set w00 := W 0 0; set w01 := W 0 1; set w10 := W 1 0; set w11 := W 1 1
  have hdet' : w00 * w11 - w01 * w10 = 1 ∨ w00 * w11 - w01 * w10 = -1 := by
    simpa [Matrix.det_fin_two] using hdet
  by_cases hw00 : w00 = 0
  · exfalso
    have h01' : w01 * w11 * (a₁ : ℤ) = 0 := by
      rw [hw00, zero_mul, zero_mul, zero_add] at h01; exact h01
    have hw01_ne : w01 ≠ 0 := fun h0 ↦ by rw [hw00, h0] at h00; norm_num at h00; omega
    have hw11 : w11 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h01').resolve_right (by omega))).resolve_left hw01_ne
    obtain ⟨hw01_sq, hw10_sq⟩ := unit_sq_eq_one_of_mul (x := w01) (y := w10) (by
      rw [hw00, hw11, zero_mul, zero_sub] at hdet'; omega)
    have ha₁_eq : a₁ = c₂ := by rw [hw00, hw01_sq] at h00; norm_num at h00; omega
    have hc₁_eq : c₁ = a₂ := by rw [hw11, hw10_sq] at h11; norm_num at h11; omega
    have h1 := hle₁ (ha₁_eq ▸ hc₂_odd); have h2 := hle₂ (hc₁_eq ▸ hc₁_odd)
    have ha₁1 : a₁ = 1 := by simpa [show a₁ = c₁ by omega] using hcop₁
    rw [ha₁1, show c₁ = 1 by omega, mul_one] at hd_gt; omega
  · by_cases hw01 : w01 = 0
    · have h01' : w00 * w10 * (c₁ : ℤ) = 0 := by
        rw [hw01, zero_mul, zero_mul, add_zero] at h01; exact h01
      have hw10 : w10 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h01').resolve_right (by omega))).resolve_left hw00
      obtain ⟨hw00_sq, hw11_sq⟩ := unit_sq_eq_one_of_mul (x := w00) (y := w11) (by
        rw [hw01, hw10, mul_zero, sub_zero] at hdet'; exact hdet')
      rw [hw10, hw11_sq] at h11; rw [hw01, hw00_sq] at h00
      norm_num at h11 h00; exact ⟨by omega, by omega⟩
    · exfalso
      have hw10_ne : w10 ≠ 0 := fun h0 ↦ by
        have h01' : w01 * w11 * (a₁ : ℤ) = 0 := by
          rw [h0, mul_zero, zero_mul, zero_add] at h01; exact h01
        have hw11 : w11 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp h01').resolve_right (by omega))).resolve_left hw01
        rw [h0, hw11] at h11; norm_num at h11; omega
      have hw11_ne : w11 ≠ 0 := fun h0 ↦ hw10_ne ((mul_eq_zero.mp ((mul_eq_zero.mp (by
        rw [h0, mul_zero, zero_mul, add_zero] at h01; exact h01)).resolve_right
        (by omega))).resolve_left hw00)
      have hs00 := sq_ge_one_of_ne_zero hw00; have hs01 := sq_ge_one_of_ne_zero hw01
      have hs10 := sq_ge_one_of_ne_zero hw10_ne; have hs11 := sq_ge_one_of_ne_zero hw11_ne
      have hc₂_ge : (c₁ : ℤ) + (a₁ : ℤ) ≤ (c₂ : ℤ) := by nlinarith
      have ha₂_ge : (c₁ : ℤ) + (a₁ : ℤ) ≤ (a₂ : ℤ) := by nlinarith
      have _hdZ : (a₁ : ℤ) * (c₁ : ℤ) = (a₂ : ℤ) * (c₂ : ℤ) := by exact_mod_cast hd_eq
      nlinarith

private lemma solve_half_gl2_int_ac {a₁ c₁ a₂ c₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (_ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hcop₁ : Nat.Coprime a₁ c₁) (hd_eq : a₁ * c₁ = a₂ * c₂) (hd_gt : 1 < a₁ * c₁)
    (ha₁_odd : Odd a₁) (hc₁_odd : Odd c₁) (hc₂_odd : Odd c₂)
    (hle₁ : c₁ ≤ a₁) (hle₂ : c₂ ≤ a₂)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 4 ∨ M.det = -4)
    (h00 : M 0 0 ^ 2 * (c₁ : ℤ) + M 0 1 ^ 2 * (a₁ : ℤ) = 4 * (c₂ : ℤ))
    (h01 : M 0 0 * M 1 0 * (c₁ : ℤ) + M 0 1 * M 1 1 * (a₁ : ℤ) = 0) :
    a₁ = a₂ ∧ c₁ = c₂ := by
  set m00 := M 0 0; set m01 := M 0 1; set m10 := M 1 0; set m11 := M 1 1
  have hdet' : m00 * m11 - m01 * m10 = 4 ∨ m00 * m11 - m01 * m10 = -4 := by
    simpa [Matrix.det_fin_two] using hdet
  by_cases hm01_0 : m01 = 0
  · have hprod : m00 * m11 = 4 ∨ m00 * m11 = -4 := by
      rw [hm01_0, zero_mul, sub_zero] at hdet'; exact hdet'
    have hnat : m00.natAbs ∣ 4 := Int.natAbs_dvd_natAbs.mpr
      (hprod.elim (fun h ↦ ⟨m11, h.symm⟩) (fun h ↦ ⟨-m11, by linarith⟩))
    have hm_le := Nat.le_of_dvd (by decide) hnat
    have hm_sq := Int.natAbs_sq m00
    have hm00_sq : m00 ^ 2 = 1 ∨ m00 ^ 2 = 4 ∨ m00 ^ 2 = 16 := by
      rcases (by omega : m00.natAbs = 0 ∨ m00.natAbs = 1 ∨ m00.natAbs = 2 ∨
          m00.natAbs = 3 ∨ m00.natAbs = 4) with h | h | h | h | h
      · exfalso; have h0 : m00 = 0 := Int.natAbs_eq_zero.mp h; rw [h0] at hprod; simp at hprod
      · left; rw [h] at hm_sq; norm_num at hm_sq; exact hm_sq.symm
      · right; left; rw [h] at hm_sq; norm_num at hm_sq; exact hm_sq.symm
      · rw [h] at hnat; norm_num at hnat
      · right; right; rw [h] at hm_sq; norm_num at hm_sq; exact hm_sq.symm
    have hdiag : m00 ^ 2 * (c₁ : ℤ) = 4 * (c₂ : ℤ) := by
      rw [hm01_0] at h00; norm_num at h00; exact h00
    rcases hm00_sq with hs | hs | hs
    · exfalso; obtain ⟨k, hk⟩ := hc₁_odd; rw [hs, one_mul] at hdiag; omega
    · have hc_eq : c₁ = c₂ := by rw [hs] at hdiag; omega
      exact ⟨by rw [hc_eq] at hd_eq; exact Nat.eq_of_mul_eq_mul_right hc₂ hd_eq, hc_eq⟩
    · exfalso; obtain ⟨k, hk⟩ := hc₂_odd; rw [hs] at hdiag; omega
  · by_cases hm01_ge : 2 ≤ m01.natAbs
    · exfalso
      have hm01_sq : (4 : ℤ) ≤ m01 ^ 2 := by
        have h1 : (2 : ℤ) ≤ m01.natAbs := by exact_mod_cast hm01_ge
        nlinarith [Int.natAbs_sq m01]
      have hle_c : a₁ ≤ c₂ := by
        have : (4 : ℤ) * (a₁ : ℤ) ≤ m01 ^ 2 * (a₁ : ℤ) := by nlinarith
        have : (0 : ℤ) ≤ m00 ^ 2 * (c₁ : ℤ) := by positivity
        omega
      have hc_eq : c₁ = c₂ := by nlinarith [le_trans hle₁ hle_c, le_trans hle_c hle₂]
      have ha₁1 : a₁ = 1 := by simpa [show a₁ = c₁ by omega] using hcop₁
      rw [ha₁1, show c₁ = 1 by omega, mul_one] at hd_gt; omega
    · have hm01_abs1 : m01.natAbs = 1 := by omega
      have hm01_sq : m01 ^ 2 = 1 := by
        have := Int.natAbs_sq m01; rw [hm01_abs1] at this; norm_num at this; exact this.symm
      obtain ⟨ε, hε_sq, hdet_eps⟩ : ∃ ε : ℤ, ε ^ 2 = 1 ∧ m00 * m11 - m01 * m10 = 4 * ε := by
        rcases hdet' with h | h <;> [exact ⟨1, by norm_num, by linarith⟩;
          exact ⟨-1, by norm_num, by linarith⟩]
      have heq1 : ε * m00 * (c₁ : ℤ) = m11 * (c₂ : ℤ) := by
        have hid : 4 * (ε * m00 * (c₁ : ℤ)) = 4 * (m11 * (c₂ : ℤ)) := by
          linear_combination -(m00 * (c₁ : ℤ)) * hdet_eps - m01 * h01 + m11 * h00
        linarith
      have heq2 : ε * m01 * (a₁ : ℤ) = -m10 * (c₂ : ℤ) := by
        have hid : 4 * (ε * m01 * (a₁ : ℤ)) = 4 * (-m10 * (c₂ : ℤ)) := by
          linear_combination -(m01 * (a₁ : ℤ)) * hdet_eps + m00 * h01 - m10 * h00
        linarith
      have ha₁_div : a₁ = m10.natAbs * c₂ := by
        have hε_abs : ε.natAbs = 1 := by
          have h2 : ε.natAbs ^ 2 = 1 := by exact_mod_cast (Int.natAbs_sq ε).trans hε_sq
          rcases (by omega : ε.natAbs = 0 ∨ ε.natAbs = 1 ∨ 2 ≤ ε.natAbs) with h | h | h <;>
            nlinarith
        simpa [Int.natAbs_mul, hε_abs, hm01_abs1] using congrArg Int.natAbs heq2
      set q := m10.natAbs
      have h00_q : m00 ^ 2 * (c₁ : ℤ) = (4 - (q : ℤ)) * (c₂ : ℤ) := by
        rw [hm01_sq, one_mul, ha₁_div, Nat.cast_mul] at h00; linarith
      have hq_le : q ≤ 4 := by
        have : (0 : ℤ) ≤ m00 ^ 2 * (c₁ : ℤ) := by positivity
        rw [h00_q] at this; have := nonneg_of_mul_nonneg_left this (by positivity); omega
      have hq_mod : q % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp (ha₁_div ▸ ha₁_odd)).1
      rcases (by omega : q = 1 ∨ q = 3) with hq1 | hq3
      · exfalso
        have ha₁_eq : a₁ = c₂ := by rw [ha₁_div, hq1, one_mul]
        have hc₁_a₂ : c₁ = a₂ :=
          Nat.eq_of_mul_eq_mul_right ha₁ (by rw [mul_comm c₁ a₁, hd_eq, ha₁_eq, mul_comm])
        have hc_eq : c₁ = c₂ := by have := ha₁_eq ▸ hle₁; omega
        have ha₁1 : a₁ = 1 := by simpa [show a₁ = c₁ by omega] using hcop₁
        rw [ha₁1, show c₁ = 1 by omega, mul_one] at hd_gt; omega
      · have ha₁_3c₂ : a₁ = 3 * c₂ := by rw [ha₁_div, hq3]
        have hc₂_eq : (c₂ : ℤ) = m00 ^ 2 * (c₁ : ℤ) := by
          rw [hq3] at h00_q; norm_num at h00_q; exact h00_q.symm
        have hc₁_1 : c₁ = 1 := hcop₁.symm.eq_one_of_dvd ⟨3 * m00.natAbs ^ 2, by
          have hc₂_nat : c₂ = m00.natAbs ^ 2 * c₁ := by
            exact_mod_cast (by rw [Int.natAbs_sq]; exact hc₂_eq :
              (c₂ : ℤ) = (m00.natAbs : ℤ) ^ 2 * (c₁ : ℤ))
          rw [ha₁_3c₂, hc₂_nat]; ring⟩
        rw [hc₁_1, Nat.cast_one, mul_one] at heq1 hc₂_eq
        have hm00_ne : m00 ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at hc₂_eq; omega
        have hcancel : ε = m11 * m00 := by
          have h1 : ε * m00 = m11 * m00 * m00 := by
            rw [mul_assoc, ← sq, ← hc₂_eq]; exact heq1
          exact mul_right_cancel₀ hm00_ne h1
        have hm00_sq : m00 ^ 2 = 1 :=
          (unit_sq_eq_one_of_mul (x := m11) (y := m00) (by
            rcases sq_eq_one_iff_int.mp hε_sq with h | h <;>
              rw [← hcancel, h] <;> [left; right] <;> rfl)).2
        have hc₂_1 : c₂ = 1 := by exact_mod_cast (by rw [hc₂_eq, hm00_sq] : (c₂ : ℤ) = 1)
        exact ⟨by rw [hc₁_1, hc₂_1, mul_one, mul_one] at hd_eq; exact hd_eq, by omega⟩

private lemma split_rat_sqrt_of_d_gt_one {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂)
    (hd_gt : 1 < a₁.natAbs * c₁.natAbs) (hd_eq : a₁.natAbs * c₁.natAbs = a₂.natAbs * c₂.natAbs)
    (U : GL (Fin 3) ℤ) {r : ℚ} (heq : torusConj U a₁ b₁ c₁ a₂ b₂ c₂ (r : ℝ)) :
    let t₁ := quarticTypeOf (tripleValue a₁ b₁ c₁)
    let t₂ := quarticTypeOf (tripleValue a₂ b₂ c₂)
    let UQ := toRat (U : Matrix (Fin 3) (Fin 3) ℤ)
    UQ * ratPartMat t₁ b₁ * UQᵀ = r • ratPartMat t₂ b₂ ∧
      UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ = r • sqrtPartMat t₂ a₂.natAbs c₂.natAbs := by
  intro t₁ t₂ UQ
  rcases (isFunakuraNormal_iff a₁ b₁ c₁).mp hF₁ with ⟨hT₁, _, _, _⟩
  rcases (isFunakuraNormal_iff a₂ b₂ c₂).mp hF₂ with ⟨hT₂, _, _, _⟩
  rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with ⟨_, _, _, _, _, _, _, hc₁, ha₁, _, _⟩
  rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, _, _, hc₂, ha₂, _, _⟩
  have hsf := squarefree_natAbs_mul_of_isTripleNorm hT₁
  have hmat := conj_torusGram_split ha₁ hc₁ ha₂ hc₂ U heq
  rw [← hd_eq] at hmat
  have hentry : ∀ i j : Fin 3,
      (UQ * ratPartMat t₁ b₁ * UQᵀ) i j = r * ratPartMat t₂ b₂ i j ∧
        (UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ) i j =
          r * sqrtPartMat t₂ a₂.natAbs c₂.natAbs i j := fun i j ↦ by
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) hmat
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
    have h0 := rat_mul_sqrt_eq_rat_imp hsf hd_gt
      (q₁ := (UQ * sqrtPartMat t₁ a₁.natAbs c₁.natAbs * UQᵀ) i j -
        r * sqrtPartMat t₂ a₂.natAbs c₂.natAbs i j)
      (q₂ := r * ratPartMat t₂ b₂ i j - (UQ * ratPartMat t₁ b₁ * UQᵀ) i j)
      (by dsimp only [t₁, t₂, UQ] at hij ⊢; push_cast at hij ⊢; linarith [hij])
    exact ⟨by linarith, by linarith⟩
  exact ⟨by ext i j; exact (hentry i j).1, by ext i j; exact (hentry i j).2⟩

private lemma block_diag_of_S_conj (t₁ t₂ : QuarticType) {a₁ c₁ a₂ c₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (U : GL (Fin 3) ℤ) (r : ℚ)
    (hS : toRat (U : Matrix (Fin 3) (Fin 3) ℤ) * sqrtPartMat t₁ a₁ c₁ *
        (toRat (U : Matrix (Fin 3) (Fin 3) ℤ))ᵀ = r • sqrtPartMat t₂ a₂ c₂) :
    let U12 : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ (U : Matrix (Fin 3) (Fin 3) ℤ) i.succ j.succ
    (U : Matrix (Fin 3) (Fin 3) ℤ) 0 1 = 0 ∧ (U : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 ∧
      (U : Matrix (Fin 3) (Fin 3) ℤ) 0 0 ^ 2 = 1 ∧ (U12.det = 1 ∨ U12.det = -1) ∧
      toRat U12 * S12 t₁ a₁ c₁ * (toRat U12)ᵀ = r • S12 t₂ a₂ c₂ := by
  intro U12
  set UQ := toRat (U : Matrix (Fin 3) (Fin 3) ℤ)
  have hS00 : (UQ * sqrtPartMat t₁ a₁ c₁ * UQᵀ) 0 0 = 0 := by
    rw [hS, Matrix.smul_apply, (sqrtPartMat_zero_row t₂ a₂ c₂ 0).1, smul_zero]
  let tail : Fin 2 → ℚ := fun i ↦ UQ 0 i.succ
  have hdot : tail ⬝ᵥ (S12 t₁ a₁ c₁ *ᵥ tail) = 0 := by
    have hexp : (UQ * sqrtPartMat t₁ a₁ c₁ * UQᵀ) 0 0 = tail ⬝ᵥ (S12 t₁ a₁ c₁ *ᵥ tail) := by
      have h00 : sqrtPartMat t₁ a₁ c₁ 1 1 = S12 t₁ a₁ c₁ 0 0 := sqrtPartMat_succ_succ t₁ a₁ c₁ 0 0
      have h01 : sqrtPartMat t₁ a₁ c₁ 1 2 = S12 t₁ a₁ c₁ 0 1 := sqrtPartMat_succ_succ t₁ a₁ c₁ 0 1
      have h10 : sqrtPartMat t₁ a₁ c₁ 2 1 = S12 t₁ a₁ c₁ 1 0 := sqrtPartMat_succ_succ t₁ a₁ c₁ 1 0
      have h11 : sqrtPartMat t₁ a₁ c₁ 2 2 = S12 t₁ a₁ c₁ 1 1 := sqrtPartMat_succ_succ t₁ a₁ c₁ 1 1
      dsimp only [tail]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Fin.sum_univ_three, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      rw [(sqrtPartMat_zero_row t₁ a₁ c₁ 0).1, (sqrtPartMat_zero_row t₁ a₁ c₁ 1).1,
        (sqrtPartMat_zero_row t₁ a₁ c₁ 2).1, (sqrtPartMat_zero_row t₁ a₁ c₁ 1).2,
        (sqrtPartMat_zero_row t₁ a₁ c₁ 2).2, h00, h01, h10, h11]
      ring
    linarith
  have htail := S12_posDef_eq_zero t₁ ha₁ hc₁ hdot
  have hU01 : (U : Matrix (Fin 3) (Fin 3) ℤ) 0 1 = 0 :=
    Int.cast_injective (α := ℚ) (by simpa [tail, UQ] using congrFun htail 0)
  have hU02 : (U : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0 :=
    Int.cast_injective (α := ℚ) (by simpa [tail, UQ] using congrFun htail 1)
  have hU_det : (U : Matrix (Fin 3) (Fin 3) ℤ).det =
      (U : Matrix (Fin 3) (Fin 3) ℤ) 0 0 * U12.det := by
    rw [Matrix.det_fin_three, hU01, hU02]
    simp only [U12, Matrix.det_fin_two, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  have hU_unit : (U : Matrix (Fin 3) (Fin 3) ℤ) 0 0 * U12.det = 1 ∨
      (U : Matrix (Fin 3) (Fin 3) ℤ) 0 0 * U12.det = -1 := by
    rw [← hU_det]; exact Int.isUnit_iff.mp U.det.isUnit
  have ⟨hU00_sq, hU12_sq⟩ := unit_sq_eq_one_of_mul hU_unit
  have hS12 : toRat U12 * S12 t₁ a₁ c₁ * (toRat U12)ᵀ = r • S12 t₂ a₂ c₂ := by
    have h00 : sqrtPartMat t₁ a₁ c₁ 1 1 = S12 t₁ a₁ c₁ 0 0 := sqrtPartMat_succ_succ t₁ a₁ c₁ 0 0
    have h01 : sqrtPartMat t₁ a₁ c₁ 1 2 = S12 t₁ a₁ c₁ 0 1 := sqrtPartMat_succ_succ t₁ a₁ c₁ 0 1
    have h10 : sqrtPartMat t₁ a₁ c₁ 2 1 = S12 t₁ a₁ c₁ 1 0 := sqrtPartMat_succ_succ t₁ a₁ c₁ 1 0
    have h11 : sqrtPartMat t₁ a₁ c₁ 2 2 = S12 t₁ a₁ c₁ 1 1 := sqrtPartMat_succ_succ t₁ a₁ c₁ 1 1
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M i.succ j.succ) hS
    rw [Matrix.smul_apply, ← sqrtPartMat_succ_succ, ← Matrix.smul_apply, ← hij]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      (sqrtPartMat_zero_row t₁ a₁ c₁ _).1, (sqrtPartMat_zero_row t₁ a₁ c₁ _).2,
      zero_mul, mul_zero, zero_add, add_zero]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h00, h01, h10, h11,
        U12, UQ, toRat, Matrix.map_apply, Matrix.of_apply]
  exact ⟨hU01, hU02, hU00_sq, sq_eq_one_iff_int.mp hU12_sq, hS12⟩

private lemma rat_vec_and_type_sep (t₁ t₂ : QuarticType) {b₁ b₂ : ℤ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (U : GL (Fin 3) ℤ) (r : ℚ)
    (hU01 : (U : Matrix (Fin 3) (Fin 3) ℤ) 0 1 = 0)
    (hU02 : (U : Matrix (Fin 3) (Fin 3) ℤ) 0 2 = 0)
    (hU00_sq : (U : Matrix (Fin 3) (Fin 3) ℤ) 0 0 ^ 2 = 1)
    (hR : toRat (U : Matrix (Fin 3) (Fin 3) ℤ) * ratPartMat t₁ b₁ *
        (toRat (U : Matrix (Fin 3) (Fin 3) ℤ))ᵀ = r • ratPartMat t₂ b₂) :
    pRat t₁ 0 = pRat t₂ 0 ∧
      ((U : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ pRat t₁ =
        (U : Matrix (Fin 3) (Fin 3) ℤ) 0 0 • pRat t₂) ∧
      r = ((b₂ : ℚ) / (b₁ : ℚ)) *
        ((ratScale t₁ * (pRat t₁ 0 : ℚ)) / (ratScale t₂ * (pRat t₂ 0 : ℚ))) ^ 2 := by
  set UQ := toRat (U : Matrix (Fin 3) (Fin 3) ℤ)
  let w : Fin 3 → ℤ := (U : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ pRat t₁
  have hw0 : w 0 = (U : Matrix (Fin 3) (Fin 3) ℤ) 0 0 * pRat t₁ 0 := by
    simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hU01, hU02]; ring
  have hUR_entry : ∀ i j : Fin 3,
      (UQ * ratPartMat t₁ b₁ * UQᵀ) i j =
        (ratScale t₁ ^ 2 / (b₁ : ℚ)) * ((w i : ℚ) * (w j : ℚ)) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ratPartMat_eq_vecMulVec]
    have hwi : (w i : ℚ) = ∑ k : Fin 3, UQ i k * (pRat t₁ k : ℚ) := by
      simp [w, UQ, toRat, Matrix.mulVec, dotProduct]
    have hwj : (w j : ℚ) = ∑ l : Fin 3, UQ j l * (pRat t₁ l : ℚ) := by
      simp [w, UQ, toRat, Matrix.mulVec, dotProduct]
    rw [hwi, hwj, Finset.sum_mul]; simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hp₁0_pos : 0 < pRat t₁ 0 := by cases t₁ <;> simp [pRat]
  have hp₂0_pos : 0 < pRat t₂ 0 := by cases t₂ <;> simp [pRat]
  have hr_eq : r = ((b₂ : ℚ) / (b₁ : ℚ)) *
      ((ratScale t₁ * (pRat t₁ 0 : ℚ)) / (ratScale t₂ * (pRat t₂ 0 : ℚ))) ^ 2 := by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 0) hR
    rw [hUR_entry 0 0, Matrix.smul_apply, smul_eq_mul, ratPartMat_eq_vecMulVec t₂ b₂ 0 0] at h00
    have hw0_sq : (w 0 : ℚ) ^ 2 = (pRat t₁ 0 : ℚ) ^ 2 := by
      exact_mod_cast (by rw [hw0, mul_pow, hU00_sq, one_mul] : w 0 ^ 2 = pRat t₁ 0 ^ 2)
    have hb₁Q : (b₁ : ℚ) ≠ 0 := (Int.cast_pos.mpr hb₁).ne'
    have hb₂Q : (b₂ : ℚ) ≠ 0 := (Int.cast_pos.mpr hb₂).ne'
    have hs₂ : ratScale t₂ ≠ 0 := by cases t₂ <;> norm_num [ratScale]
    have hp₂Q : (pRat t₂ 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hsq : r * ratScale t₂ ^ 2 * (pRat t₂ 0 : ℚ) ^ 2 / (b₂ : ℚ) =
        ratScale t₁ ^ 2 * (pRat t₁ 0 : ℚ) ^ 2 / (b₁ : ℚ) := by
      calc _ = r * ((ratScale t₂ ^ 2 / (b₂ : ℚ)) * ((pRat t₂ 0 : ℚ) * (pRat t₂ 0 : ℚ))) := by ring
        _ = (ratScale t₁ ^ 2 / (b₁ : ℚ)) * ((w 0 : ℚ) * (w 0 : ℚ)) := h00.symm
        _ = _ := by rw [← sq, hw0_sq]; ring
    rw [div_pow, mul_pow, mul_pow]
    field_simp [hb₁Q, hb₂Q, hs₂, hp₂Q] at hsq ⊢; linear_combination hsq
  have hw_col : ∀ i : Fin 3, pRat t₂ 0 * w i = w 0 * pRat t₂ i := fun i ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 0) hR
    have h0i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 i) hR
    rw [hUR_entry 0 0, Matrix.smul_apply, smul_eq_mul, ratPartMat_eq_vecMulVec t₂ b₂ 0 0] at h00
    rw [hUR_entry 0 i, Matrix.smul_apply, smul_eq_mul, ratPartMat_eq_vecMulVec t₂ b₂ 0 i] at h0i
    have hnz : (ratScale t₁ ^ 2 / (b₁ : ℚ)) * (w 0 : ℚ) * (pRat t₂ 0 : ℚ) ≠ 0 := by
      have hs₁ : ratScale t₁ ≠ 0 := by cases t₁ <;> norm_num [ratScale]
      have hw0_ne : w 0 ≠ 0 := by
        rw [hw0]; exact mul_ne_zero (fun h ↦ by simp [h] at hU00_sq) (by omega)
      exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hs₁) (Int.cast_pos.mpr hb₁).ne')
        (Int.cast_ne_zero.mpr hw0_ne)) (Int.cast_ne_zero.mpr (by omega))
    have hmul : (ratScale t₁ ^ 2 / (b₁ : ℚ) * (w 0 : ℚ) * (pRat t₂ 0 : ℚ)) *
          ((pRat t₂ 0 : ℚ) * (w i : ℚ)) =
        (ratScale t₁ ^ 2 / (b₁ : ℚ) * (w 0 : ℚ) * (pRat t₂ 0 : ℚ)) *
          ((w 0 : ℚ) * (pRat t₂ i : ℚ)) := by
      calc _ = (ratScale t₁ ^ 2 / (b₁ : ℚ) * ((w 0 : ℚ) * (w i : ℚ))) *
              ((pRat t₂ 0 : ℚ) * (pRat t₂ 0 : ℚ)) := by ring
        _ = r * (ratScale t₂ ^ 2 / (b₂ : ℚ) * ((pRat t₂ 0 : ℚ) * (pRat t₂ i : ℚ))) *
              ((pRat t₂ 0 : ℚ) * (pRat t₂ 0 : ℚ)) := by rw [h0i]
        _ = r * (ratScale t₂ ^ 2 / (b₂ : ℚ) * ((pRat t₂ 0 : ℚ) * (pRat t₂ 0 : ℚ))) *
              ((pRat t₂ 0 : ℚ) * (pRat t₂ i : ℚ)) := by ring
        _ = (ratScale t₁ ^ 2 / (b₁ : ℚ) * ((w 0 : ℚ) * (w 0 : ℚ))) *
              ((pRat t₂ 0 : ℚ) * (pRat t₂ i : ℚ)) := by rw [← h00]
        _ = _ := by ring
    exact_mod_cast mul_left_cancel₀ hnz hmul
  have hw_prim : ∀ g : ℤ, (∀ i : Fin 3, g ∣ w i) → g ∣ 1 := fun g hg ↦ by
    let Uinv : Matrix (Fin 3) (Fin 3) ℤ := ((U⁻¹ : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)
    have hU_inv : Uinv * (U : Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
      change ((U⁻¹ * U : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) = 1; simp
    have hp_rec : pRat t₁ = Uinv *ᵥ w := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, hU_inv, Matrix.one_mulVec]
    refine pRat_prim t₁ g fun i ↦ ?_
    rw [hp_rec]; simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hg k) _
  have hp0_eq : pRat t₁ 0 = pRat t₂ 0 := by
    have h1 : pRat t₁ 0 = 1 ∨ pRat t₁ 0 = 2 := by cases t₁ <;> simp [pRat]
    have h2 : pRat t₂ 0 = 1 ∨ pRat t₂ 0 = 2 := by cases t₂ <;> simp [pRat]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2]
    · exfalso
      have hw0_abs := (sq_eq_one_iff_int (x := w 0)).mp (by rw [hw0, h1, mul_one]; exact hU00_sq)
      have hdvd2 := pRat_prim t₂ 2 fun i ↦ by
        have hwi := hw_col i; rw [h2] at hwi
        rcases hw0_abs with h | h <;> [exact ⟨w i, by rw [h, one_mul] at hwi; exact hwi.symm⟩;
          exact ⟨-w i, by rw [h] at hwi; linarith⟩]
      omega
    · exfalso
      have hw0_even : (2 : ℤ) ∣ w 0 := by rw [hw0, h1]; exact ⟨_, by ring⟩
      have hdvd2 := hw_prim 2 fun i ↦ by
        have hwi := hw_col i; rw [h2,
          one_mul] at hwi; rw [hwi]; exact dvd_mul_of_dvd_left hw0_even _
      omega
    · rw [h1, h2]
  have hw_eq : w = (U : Matrix (Fin 3) (Fin 3) ℤ) 0 0 • pRat t₂ := by
    ext i; have hwi := hw_col i; rw [hw0, hp0_eq] at hwi
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ (by omega : pRat t₂ 0 ≠ 0) (by linarith)
  exact ⟨hp0_eq, hw_eq, hr_eq⟩

private lemma type_and_b_eq_of_S12_det {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂)
    (ha₂ : 0 < a₂.natAbs) (hc₂ : 0 < c₂.natAbs)
    (hb₁ : 0 < b₁) (hd_eq : a₁.natAbs * c₁.natAbs = a₂.natAbs * c₂.natAbs)
    (U12 : Matrix (Fin 2) (Fin 2) ℤ) (hU12_det : U12.det = 1 ∨ U12.det = -1) {r : ℚ} (hr : 0 < r)
    (hp0_eq : pRat (quarticTypeOf (tripleValue a₁ b₁ c₁)) 0 =
      pRat (quarticTypeOf (tripleValue a₂ b₂ c₂)) 0)
    (hr_rat : r = ((b₂ : ℚ) / (b₁ : ℚ)) *
      ((ratScale (quarticTypeOf (tripleValue a₁ b₁ c₁)) *
          (pRat (quarticTypeOf (tripleValue a₁ b₁ c₁)) 0 : ℚ)) /
        (ratScale (quarticTypeOf (tripleValue a₂ b₂ c₂)) *
          (pRat (quarticTypeOf (tripleValue a₂ b₂ c₂)) 0 : ℚ))) ^ 2)
    (hS12 : toRat U12 * S12 (quarticTypeOf (tripleValue a₁ b₁ c₁)) a₁.natAbs c₁.natAbs *
        (toRat U12)ᵀ = r • S12 (quarticTypeOf (tripleValue a₂ b₂ c₂)) a₂.natAbs c₂.natAbs) :
    quarticTypeOf (tripleValue a₁ b₁ c₁) = quarticTypeOf (tripleValue a₂ b₂ c₂) ∧
      b₁ = b₂ ∧ r = 1 := by
  set t₁ := quarticTypeOf (tripleValue a₁ b₁ c₁); set t₂ := quarticTypeOf (tripleValue a₂ b₂ c₂)
  set U12Q := toRat U12
  have hdet_S12 : ∀ (t : QuarticType) (aN cN : ℕ),
      (S12 t aN cN).det = (C12 t).det ^ 2 * (1 / ((aN * cN : ℕ) : ℚ)) := fun t aN cN ↦ by
    rw [S12, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
  have hU12Q_sq : U12Q.det ^ 2 = 1 := by
    rw [det_map_int_rat]; rcases hU12_det with h | h <;> rw [h] <;> norm_num
  have hdetS := congrArg Matrix.det hS12
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show U12Q.det * (S12 t₁ a₁.natAbs c₁.natAbs).det * U12Q.det =
      U12Q.det ^ 2 * (S12 t₁ a₁.natAbs c₁.natAbs).det by ring,
    hU12Q_sq, one_mul, Matrix.det_smul, Fintype.card_fin, hdet_S12, hdet_S12, hd_eq] at hdetS
  have hd₂_posQ : (0 : ℚ) < ((a₂.natAbs * c₂.natAbs : ℕ) : ℚ) := by exact_mod_cast mul_pos ha₂ hc₂
  have hC1 : 0 < (C12 t₁).det := by cases t₁ <;> norm_num [det_C12]
  have hC2 : 0 < (C12 t₂).det := by cases t₂ <;> norm_num [det_C12]
  have hr_S12 : r = (C12 t₁).det / (C12 t₂).det := by
    have hsq : r ^ 2 = ((C12 t₁).det / (C12 t₂).det) ^ 2 := by
      field_simp [hd₂_posQ.ne', hC2.ne'] at hdetS ⊢; linarith
    exact (sq_eq_sq₀ hr.le (div_nonneg hC1.le hC2.le)).mp hsq
  have hkappa : b₂ * kappa8 t₂ = b₁ * kappa8 t₁ := by
    have heq_r := hr_rat.symm.trans hr_S12
    rw [← ratScale_mul_pRat_zero t₁, ← ratScale_mul_pRat_zero t₂] at heq_r
    have hs₁ : ratScale t₁ ≠ 0 := by cases t₁ <;> norm_num [ratScale]
    have hp₁ : (pRat t₁ 0 : ℚ) ≠ 0 := by cases t₁ <;> norm_num [pRat]
    have hs₂ : ratScale t₂ ≠ 0 := by cases t₂ <;> norm_num [ratScale]
    have hp₂ : (pRat t₂ 0 : ℚ) ≠ 0 := by cases t₂ <;> norm_num [pRat]
    have hb₁Q : (b₁ : ℚ) ≠ 0 := (Int.cast_pos.mpr hb₁).ne'
    have hk₁Q : (kappa8 t₁ : ℚ) ≠ 0 := by cases t₁ <;> norm_num [kappa8]
    have hk₂Q : (kappa8 t₂ : ℚ) ≠ 0 := by cases t₂ <;> norm_num [kappa8]
    rw [div_pow, mul_pow, mul_pow] at heq_r
    field_simp [hb₁Q, hs₁, hp₁, hs₂, hp₂, hk₁Q, hk₂Q] at heq_r
    exact_mod_cast heq_r
  have ht_eq : t₁ = t₂ := by
    cases ht₁ : t₁ <;> cases ht₂ : t₂
    all_goals try rfl
    all_goals try (simp only [ht₁, ht₂, pRat, Matrix.cons_val_zero] at hp0_eq; omega)
    · have := even_b_of_isFunakuraNormal_type_IV hF₂ ht₂
      rw [ht₁, ht₂] at hkappa; simp only [kappa8] at hkappa; omega
    · have := mod_four_eq_two_of_isFunakuraNormal_type_V hF₂ ht₂
      rw [ht₁, ht₂] at hkappa; simp only [kappa8] at hkappa; omega
    · have := Int.odd_iff.mp (odd_b_of_isFunakuraNormal_type_II hF₁ ht₁)
      rw [ht₁, ht₂] at hkappa; simp only [kappa8] at hkappa; omega
    · have := Int.odd_iff.mp (odd_b_of_isFunakuraNormal_type_II hF₂ ht₂)
      rw [ht₁, ht₂] at hkappa; simp only [kappa8] at hkappa; omega
    · have := even_b_of_isFunakuraNormal_type_IV hF₁ ht₁
      rw [ht₁, ht₂] at hkappa; simp only [kappa8] at hkappa; omega
    · have := even_b_of_isFunakuraNormal_type_IV hF₁ ht₁
      have := mod_four_eq_two_of_isFunakuraNormal_type_V hF₂ ht₂
      rw [ht₁, ht₂] at hkappa; simp only [kappa8] at hkappa; omega
    · have := mod_four_eq_two_of_isFunakuraNormal_type_V hF₁ ht₁
      rw [ht₁, ht₂] at hkappa; simp only [kappa8] at hkappa; omega
    · have := mod_four_eq_two_of_isFunakuraNormal_type_V hF₁ ht₁
      have := even_b_of_isFunakuraNormal_type_IV hF₂ ht₂
      rw [ht₁, ht₂] at hkappa; simp only [kappa8] at hkappa; omega
  have hb_eq : b₁ = b₂ := by
    rw [ht_eq] at hkappa
    exact (mul_right_cancel₀ (by cases t₂ <;> norm_num [kappa8]) hkappa).symm
  have hr1 : r = 1 := by
    rw [ht_eq] at hr_S12; exact hr_S12.trans (div_self (by cases t₂ <;> norm_num [det_C12]))
  exact ⟨ht_eq, hb_eq, hr1⟩

private lemma W_conj_equations (t : QuarticType) {a₁ c₁ a₂ c₂ : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂) (hd_eq : a₁ * c₁ = a₂ * c₂)
    (U12 : Matrix (Fin 2) (Fin 2) ℤ) (hU12_det : U12.det = 1 ∨ U12.det = -1)
    (hS12 : toRat U12 * S12 t a₁ c₁ * (toRat U12)ᵀ = S12 t a₂ c₂) :
    let W : Matrix (Fin 2) (Fin 2) ℚ := C12Inv t * toRat U12 * C12 t
    (W.det = 1 ∨ W.det = -1) ∧
      W 0 0 ^ 2 * (c₁ : ℚ) + W 0 1 ^ 2 * (a₁ : ℚ) = (c₂ : ℚ) ∧
      W 1 0 ^ 2 * (c₁ : ℚ) + W 1 1 ^ 2 * (a₁ : ℚ) = (a₂ : ℚ) ∧
      W 0 0 * W 1 0 * (c₁ : ℚ) + W 0 1 * W 1 1 * (a₁ : ℚ) = 0 := by
  intro W
  set U12Q := toRat U12
  have hInv := C12Inv_mul_C12 t
  have hInvT : (C12 t)ᵀ * (C12Inv t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hInv, Matrix.transpose_one]
  have hW_conj : W * Matrix.diagonal ![1 / (a₁ : ℚ), 1 / (c₁ : ℚ)] * Wᵀ =
      Matrix.diagonal ![1 / (a₂ : ℚ), 1 / (c₂ : ℚ)] := by
    calc W * Matrix.diagonal ![1 / (a₁ : ℚ), 1 / (c₁ : ℚ)] * Wᵀ
        = C12Inv t * (U12Q * S12 t a₁ c₁ * U12Qᵀ) * (C12Inv t)ᵀ := by
            simp only [W, U12Q, S12, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C12Inv t * S12 t a₂ c₂ * (C12Inv t)ᵀ := by rw [hS12]
      _ = (C12Inv t * C12 t) * Matrix.diagonal ![1 / (a₂ : ℚ), 1 / (c₂ : ℚ)] *
            ((C12 t)ᵀ * (C12Inv t)ᵀ) := by simp only [S12, Matrix.mul_assoc]
      _ = _ := by rw [hInv, hInvT, Matrix.one_mul, Matrix.mul_one]
  have hdet_W : W.det = 1 ∨ W.det = -1 := by
    have hdet_C : (C12Inv t).det * (C12 t).det = 1 := by rw [← Matrix.det_mul, hInv, Matrix.det_one]
    have h1 : W.det = U12Q.det := by
      dsimp [W]; rw [Matrix.det_mul, Matrix.det_mul]
      calc (C12Inv t).det * U12Q.det * (C12 t).det
          = ((C12Inv t).det * (C12 t).det) * U12Q.det := by ring
        _ = U12Q.det := by rw [hdet_C, one_mul]
    rw [h1, det_map_int_rat]; rcases hU12_det with h | h <;> rw [h] <;> norm_num
  have ha₁Q : (a₁ : ℚ) ≠ 0 := (Nat.cast_pos.mpr ha₁).ne'
  have hc₁Q : (c₁ : ℚ) ≠ 0 := (Nat.cast_pos.mpr hc₁).ne'
  have ha₂Q : (a₂ : ℚ) ≠ 0 := (Nat.cast_pos.mpr ha₂).ne'
  have hc₂Q : (c₂ : ℚ) ≠ 0 := (Nat.cast_pos.mpr hc₂).ne'
  have hdQ : (a₁ : ℚ) * (c₁ : ℚ) = (a₂ : ℚ) * (c₂ : ℚ) := by exact_mod_cast hd_eq
  refine ⟨hdet_W, ?_, ?_, ?_⟩
  · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) hW_conj
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    field_simp [ha₁Q, hc₁Q, ha₂Q] at h
    exact mul_right_cancel₀ ha₂Q (by linear_combination h + hdQ)
  · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 1) hW_conj
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    field_simp [ha₁Q, hc₁Q, hc₂Q] at h
    exact mul_right_cancel₀ hc₂Q (by linear_combination h + hdQ)
  · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) hW_conj
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    field_simp [ha₁Q, hc₁Q] at h; linarith

private lemma W_int_of_II_IV {t : QuarticType} (ht : t = .II ∨ t = .IV)
    (U12 : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ WZ : Matrix (Fin 2) (Fin 2) ℤ, C12Inv t * toRat U12 * C12 t = toRat WZ := by
  rcases ht with rfl | rfl
  · refine ⟨U12, mat_ext2 ?_ ?_ ?_ ?_⟩ <;>
      simp [C12Inv, C12, toRat, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨Matrix.of ![![1, 0], ![-1, 1]] * U12 * Matrix.of ![![1, 0], ![1, 1]],
        mat_ext2 ?_ ?_ ?_ ?_⟩ <;>
      (simp only [C12Inv, C12, toRat, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring)

private lemma two_smul_W_int_of_I_III_V {t : QuarticType} (ht : t = .I ∨ t = .III ∨ t = .V)
    (U : GL (Fin 3) ℤ)
    (hw_eq : (U : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ pRat t =
      (U : Matrix (Fin 3) (Fin 3) ℤ) 0 0 • pRat t) :
    let U12 : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦ (U : Matrix (Fin 3) (Fin 3) ℤ) i.succ j.succ
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
      (2 : ℚ) • (C12Inv t * toRat U12 * C12 t) = toRat M := by
  intro U12
  rcases ht with rfl | rfl | rfl
  · have hU12_even : (U : Matrix (Fin 3) (Fin 3) ℤ) 1 2 =
        -2 * (U : Matrix (Fin 3) (Fin 3) ℤ) 1 0 := by
      have hw1 := congrFun hw_eq 1
      simp only [pRat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hw1
      omega
    let k := -(U : Matrix (Fin 3) (Fin 3) ℤ) 1 0
    have hU01' : U12 0 1 = 2 * k := by simpa [U12, k] using hU12_even
    refine ⟨Matrix.of ![![2 * U12 0 0 + k, k],
        ![-2 * U12 0 0 - k + 8 * U12 1 0 + 2 * U12 1 1, -k + 2 * U12 1 1]],
        mat_ext2 ?_ ?_ ?_ ?_⟩ <;>
      (simp only [C12Inv, C12, toRat, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
        Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, hU01']; norm_num; ring)
  all_goals
    refine ⟨Matrix.of ![![1, 0], ![-1, 2]] * U12 * Matrix.of ![![2, 0], ![1, 1]],
        mat_ext2 ?_ ?_ ?_ ?_⟩ <;>
      (simp only [C12Inv, C12, toRat, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
        Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num; ring)

private lemma solve_d_gt_one_case {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂)
    (hd_gt : 1 < a₁.natAbs * c₁.natAbs) (hd_eq : a₁.natAbs * c₁.natAbs = a₂.natAbs * c₂.natAbs)
    (U : GL (Fin 3) ℤ) {r : ℚ} (hr : 0 < r) (heq : torusConj U a₁ b₁ c₁ a₂ b₂ c₂ (r : ℝ)) :
    quarticTypeOf (tripleValue a₁ b₁ c₁) = quarticTypeOf (tripleValue a₂ b₂ c₂) ∧
      a₁.natAbs = a₂.natAbs ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  set t₁ := quarticTypeOf (tripleValue a₁ b₁ c₁); set t₂ := quarticTypeOf (tripleValue a₂ b₂ c₂)
  rcases (isFunakuraNormal_iff a₁ b₁ c₁).mp hF₁ with ⟨hT₁, _, hc₁_odd_Z, hle₁_Z⟩
  rcases (isFunakuraNormal_iff a₂ b₂ c₂).mp hF₂ with ⟨hT₂, _, hc₂_odd_Z, hle₂_Z⟩
  rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with ⟨_, _, _, _, _, hca₁, hb₁, hc₁, ha₁, _, _⟩
  rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, _, hb₂, hc₂, ha₂, _, _⟩
  have ha₁_pos := Int.natAbs_pos.mpr ha₁; have hc₁_pos := Int.natAbs_pos.mpr hc₁.ne'
  have ha₂_pos := Int.natAbs_pos.mpr ha₂; have hc₂_pos := Int.natAbs_pos.mpr hc₂.ne'
  obtain ⟨hR, hS⟩ := split_rat_sqrt_of_d_gt_one hF₁ hF₂ hd_gt hd_eq U heq
  obtain ⟨hU01, hU02, hU00_sq, hU12_det, hS12⟩ :=
    block_diag_of_S_conj t₁ t₂ ha₁_pos hc₁_pos U r hS
  obtain ⟨hp0_eq, hw_eq, hr_rat⟩ := rat_vec_and_type_sep t₁ t₂ hb₁ hb₂ U r hU01 hU02 hU00_sq hR
  set U12 : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ (U : Matrix (Fin 3) (Fin 3) ℤ) i.succ j.succ
  obtain ⟨ht_eq, hb_eq, hr1⟩ := type_and_b_eq_of_S12_det hF₁ hF₂ ha₂_pos hc₂_pos
    hb₁ hd_eq U12 hU12_det hr hp0_eq hr_rat hS12
  rw [show t₁ = t₂ from ht_eq, hr1, one_smul] at hS12
  obtain ⟨hW_det, hW_00, _, hW_01⟩ :=
    W_conj_equations t₂ ha₁_pos hc₁_pos ha₂_pos hc₂_pos hd_eq U12 hU12_det hS12
  let W : Matrix (Fin 2) (Fin 2) ℚ := C12Inv t₂ * toRat U12 * C12 t₂
  have hcop₁ : Nat.Coprime a₁.natAbs c₁.natAbs := (Int.isCoprime_iff_nat_coprime.mp hca₁).symm
  have hc₁_odd : Odd c₁.natAbs := Nat.odd_iff.mpr (by have := Int.odd_iff.mp hc₁_odd_Z; omega)
  have hc₂_odd : Odd c₂.natAbs := Nat.odd_iff.mpr (by have := Int.odd_iff.mp hc₂_odd_Z; omega)
  have hac_eq : a₁.natAbs = a₂.natAbs ∧ c₁.natAbs = c₂.natAbs := by
    by_cases ht24 : t₂ = .II ∨ t₂ = .IV
    · obtain ⟨WZ, hWZ⟩ := W_int_of_II_IV ht24 U12
      have hWZ_det : WZ.det = 1 ∨ WZ.det = -1 := by
        have hd : W.det = (WZ.det : ℚ) := by rw [show W = toRat WZ from hWZ, det_map_int_rat]
        rw [hd] at hW_det; rcases hW_det with h | h <;> [left; right] <;> exact_mod_cast h
      have hW_e : ∀ i j, (WZ i j : ℚ) = W i j := fun i j ↦ by
        simpa [W, toRat] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X i j) hWZ.symm
      obtain ⟨hW_00', hW_11, hW_01'⟩ :
          WZ 0 0 ^ 2 * (c₁.natAbs : ℤ) + WZ 0 1 ^ 2 * (a₁.natAbs : ℤ) = (c₂.natAbs : ℤ) ∧
          WZ 1 0 ^ 2 * (c₁.natAbs : ℤ) + WZ 1 1 ^ 2 * (a₁.natAbs : ℤ) = (a₂.natAbs : ℤ) ∧
          WZ 0 0 * WZ 1 0 * (c₁.natAbs : ℤ) + WZ 0 1 * WZ 1 1 * (a₁.natAbs : ℤ) = 0 := by
        have hW_11 :=
          (W_conj_equations t₂ ha₁_pos hc₁_pos ha₂_pos hc₂_pos hd_eq U12 hU12_det hS12).2.2.1
        refine ⟨Int.cast_injective (α := ℚ) (by
            simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
            rw [hW_e 0 0, hW_e 0 1]; exact hW_00),
          Int.cast_injective (α := ℚ) (by
            simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
            rw [hW_e 1 0, hW_e 1 1]; exact hW_11),
          Int.cast_injective (α := ℚ) (by
            simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero]
            rw [hW_e 0 0, hW_e 1 0, hW_e 0 1, hW_e 1 1]; exact hW_01)⟩
      exact solve_gl2_int_ac ha₁_pos hc₁_pos ha₂_pos hc₂_pos hcop₁ hd_eq hd_gt hc₁_odd hc₂_odd
        (fun ha ↦ hle₁_Z (Int.odd_iff.mpr (by have := Nat.odd_iff.mp ha; omega)))
        (fun ha ↦ hle₂_Z (Int.odd_iff.mpr (by have := Nat.odd_iff.mp ha; omega)))
        WZ hWZ_det hW_00' hW_11 hW_01'
    · have ht135 : t₂ = .I ∨ t₂ = .III ∨ t₂ = .V := by
        cases h : t₂ <;> simp [h] at ht24 ⊢
      have ha₁_oddZ := odd_a_of_isFunakuraNormal_type_I_III_V hF₁ (ht_eq ▸ ht135)
      have ha₂_oddZ := odd_a_of_isFunakuraNormal_type_I_III_V hF₂ ht135
      have ha₁_odd : Odd a₁.natAbs := Nat.odd_iff.mpr (by have := Int.odd_iff.mp ha₁_oddZ; omega)
      rw [show t₁ = t₂ from ht_eq] at hw_eq
      obtain ⟨M, hM⟩ := two_smul_W_int_of_I_III_V ht135 U hw_eq
      have hM_det : M.det = 4 ∨ M.det = -4 := by
        have hd : ((2 : ℚ) • W).det = (M.det : ℚ) := by
          rw [show (2 : ℚ) • W = toRat M from hM, det_map_int_rat]
        rw [Matrix.det_smul, Fintype.card_fin] at hd
        rcases hW_det with h | h <;> rw [h] at hd <;> norm_num at hd <;>
          [left; right] <;> exact_mod_cast hd.symm
      have hm_e : ∀ i j : Fin 2, (M i j : ℚ) = 2 * W i j := fun i j ↦ by
        simpa [W, toRat] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X i j) hM.symm
      exact solve_half_gl2_int_ac ha₁_pos hc₁_pos ha₂_pos hc₂_pos hcop₁ hd_eq hd_gt
        ha₁_odd hc₁_odd hc₂_odd (hle₁_Z ha₁_oddZ) (hle₂_Z ha₂_oddZ) M hM_det
        (Int.cast_injective (α := ℚ) (by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
            Int.cast_ofNat]
          rw [hm_e 0 0, hm_e 0 1]; linear_combination 4 * hW_00))
        (Int.cast_injective (α := ℚ) (by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero]
          rw [hm_e 0 0, hm_e 0 1, hm_e 1 0, hm_e 1 1]
          linear_combination 4 * hW_01))
  exact ⟨ht_eq, hac_eq.1, hb_eq, by omega⟩

/-! ### 5. Orbit Disjointness and Parameter Injectivity -/

/-- For Funakura-normal triples `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)`, equality of canonical torus
shapes forces equality of the Funakura congruence types and of the integer parameters
`(|a₁|, b₁, c₁) = (|a₂|, b₂, c₂)`. -/
theorem orbit_disjoint_and_params_eq_of_canonicalTorusShape_eq {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂)
    (hsh : canonicalTorusShape (quarticTypeOf (tripleValue a₁ b₁ c₁))
        (|(a₁ : ℝ)| / (c₁ : ℝ)) (b₁ : ℝ) =
      canonicalTorusShape (quarticTypeOf (tripleValue a₂ b₂ c₂))
        (|(a₂ : ℝ)| / (c₂ : ℝ)) (b₂ : ℝ)) :
    quarticTypeOf (tripleValue a₁ b₁ c₁) = quarticTypeOf (tripleValue a₂ b₂ c₂) ∧
      a₁.natAbs = a₂.natAbs ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  rcases (isFunakuraNormal_iff a₁ b₁ c₁).mp hF₁ with ⟨hT₁, _, _, _⟩
  rcases (isFunakuraNormal_iff a₂ b₂ c₂).mp hF₂ with ⟨hT₂, _, _, _⟩
  rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with ⟨_, _, _, _, _, _, hb₁, hc₁, ha₁, _, _⟩
  rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, _, hb₂, hc₂, ha₂, _, _⟩
  have hx₁ : 0 < |(a₁ : ℝ)| / (c₁ : ℝ) :=
    div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr ha₁)) (Int.cast_pos.mpr hc₁)
  have hy₁ : 0 < |(a₂ : ℝ)| / (c₂ : ℝ) :=
    div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr ha₂)) (Int.cast_pos.mpr hc₂)
  obtain ⟨U, lam, hlam, heq⟩ :=
    bridge_canonicalTorusShape_eq hx₁ (Int.cast_pos.mpr hb₁) hy₁ (Int.cast_pos.mpr hb₂) hsh
  obtain ⟨r, hr, hr_eq, hd_cases⟩ := extract_rat_scale_and_disc hF₁ hF₂ U hlam heq
  rw [← hr_eq] at heq
  rcases hd_cases with ⟨hd₁, hd₂⟩ | ⟨hd_gt, hd_eq⟩
  · exact solve_d_eq_one_case hF₁ hF₂ hd₁ hd₂ U hr heq
  · exact solve_d_gt_one_case hF₁ hF₂ hd_gt hd_eq U hr heq

end Papers.arxiv_2506_23766
