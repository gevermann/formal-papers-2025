module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxing Qiu, Weijun Fang, "New
   constructions of MDS symbol-pair codes via simple-root cyclic codes", arXiv:2503.20137 (v1),
   https://arxiv.org/abs/2503.20137v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_20137.ConstructionThreePrelim
public import Papers.arxiv_2503_20137.RunClassification

/-!
# Section 3.3 Dual Generator Polynomial of `C₂` and `(5, r, 1)` Run Exclusion

Euclidean dual generator polynomial, shifted dual test codewords, and the `(5, r, 1)` two-run
exclusion lemma for the length-`(2q + 2)` cyclic symbol-pair codes over a finite field `F` of odd
cardinality `q` in Rongxing Qiu and Weijun Fang, *"New constructions of MDS symbol-pair codes via
simple-root cyclic codes"* (`arXiv:2503.20137v1`, Section 3.3):

1. **Lemma 14 and dual test words**: explicit coefficients
   `constrThreeDualCoeff` (`b_k`), self-reciprocal dual generator `constrThreeDualGenPoly`
   (`b(x)`), `euclideanDual_constrThreeSubcodeTwo`, and shifted dual codewords `dualTestWordOne`
   and `dualTestWordTwo`.
2. **Lemma 15**: nonexistence of codewords of `(5, r, 1)` two-run form in `C`
   for `1 ≤ r ≤ 2q + 2 - 7` (`constr3_no_five_one_run`).

## Main declarations

* `Papers.arxiv_2503_20137.constrThreeDualCoeff`, `constrThreeDualGenPoly`,
  `euclideanDual_constrThreeSubcodeTwo`, `dualTestWordOne`, `dualTestWordTwo`,
  `dotProduct_dualTestWordOne_eq_zero`, `dotProduct_dualTestWordTwo_eq_zero`.
* `Papers.arxiv_2503_20137.plotkin_two_mul_uv`, `constr3_no_five_one_run`.

## Source correspondence

* `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`, Section 3.3,
  lines `736–876`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20137

open Polynomial Finset

/-! ### 1. Euclidean dual generator polynomial of `C₂` and dual test words (Lemma 14) -/

/-- Frobenius invariance of `(ξ ^ (k + 4) - (ξ ^ k)⁻¹) / (ξ ^ 4 - 1)` for even `k`. -/
theorem constrThree_dualCoeff_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk : Even k) :
    ((ξ ^ (k + 4) - (ξ ^ k)⁻¹) / (ξ ^ 4 - 1)) ^ Fintype.card F =
      (ξ ^ (k + 4) - (ξ ^ k)⁻¹) / (ξ ^ 4 - 1) := by
  have hq3 := three_le_card_of_odd_card hq_odd
  have hξ4_0 : ξ ^ 4 ≠ 0 := pow_ne_zero 4 (constrThree_root_ne_zero hξ)
  have hξ4_ne1 : ξ ^ 4 ≠ 1 := constrThree_root_pow_ne_one hξ (by omega) (by omega)
  have hden1 : ξ ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr hξ4_ne1
  have hden2 : (ξ ^ 4)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hξ4_ne1 (inv_eq_one.mp h)
  rw [div_pow, sub_pow_card, sub_pow_card, one_pow, inv_pow,
    constrThree_root_pow_even_pow_card hξ (hk.add (by decide)),
    constrThree_root_pow_even_pow_card hξ hk,
    constrThree_root_pow_even_pow_card hξ (by decide : Even 4),
    inv_inv, div_eq_div_iff hden2 hden1, pow_add ξ k 4, mul_inv]
  have hinv4 : (ξ ^ 4)⁻¹ * ξ ^ 4 = 1 := inv_mul_cancel₀ hξ4_0
  linear_combination ((ξ ^ k)⁻¹ - ξ ^ k) * hinv4

/-- Coefficient `b_k ∈ F` (`k : ℕ`) of the dual generator polynomial `b(x)` of `C₂` in Lemma 14. -/
noncomputable def constrThreeDualCoeff (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (k : ℕ) : F :=
  if hk : Even k then
    ((mem_range_algebraMap_iff_pow_card _).mpr
      (constrThree_dualCoeff_pow_card hq_odd hξ hk)).choose
  else 0

/-- Generator polynomial `b(x) = ∑_{k=0}^{q-3} b_k X^k ∈ F[X]` of `Submodule.euclideanDual C₂`. -/
noncomputable def constrThreeDualGenPoly (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : F[X] :=
  ∑ k ∈ Finset.range (Fintype.card F - 2), C (constrThreeDualCoeff F hq_odd hξ k) * X ^ k

/-- First dual test codeword `e = (-b_{q-3}, 0, 0, 0, b_0, b_1, …, b_{q-4}) ∈ C₂⊥`. -/
noncomputable def dualTestWordOne (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : Fin (Fintype.card F + 1) → F :=
  ((TauCeti.constacyclicShiftEquiv F (Fintype.card F + 1) (-1 : Fˣ)) ^ 4)
    (TauCeti.polyToCodeword (Fintype.card F + 1) (constrThreeDualGenPoly F hq_odd hξ))

/-- Second dual test codeword `e' = (0, 0, b_0, b_1, …, b_{q-3}, 0) ∈ C₂⊥`. -/
noncomputable def dualTestWordTwo (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : Fin (Fintype.card F + 1) → F :=
  ((TauCeti.constacyclicShiftEquiv F (Fintype.card F + 1) (-1 : Fˣ)) ^ 2)
    (TauCeti.polyToCodeword (Fintype.card F + 1) (constrThreeDualGenPoly F hq_odd hξ))

section DualShiftHelpers

private lemma cyclicShiftPerm_pow_val_local {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ k) j : ℕ) = ((j : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Coordinate evaluation of an iterated negacyclic shift
`((constacyclicShiftEquiv F m (-1)) ^ t) v` for `t ≤ m`. -/
theorem negacyclicShiftEquiv_pow_apply {F : Type*} [Field F] {m t : ℕ} (htm : t ≤ m)
    (v : Fin m → F) (i : Fin m) :
    (((TauCeti.constacyclicShiftEquiv F m (-1 : Fˣ)) ^ t) v i) =
      if hi : i.1 < t then -v ⟨m - t + i.1, by omega⟩ else v ⟨i.1 - t, by omega⟩ := by
  have hm_ne : NeZero m := ⟨by have := i.2; omega⟩
  split_ifs with hi
  · let j : Fin m := ⟨m - t + i.1, by omega⟩
    have hj_perm : ((TauCeti.cyclicShiftPerm m) ^ t) j = i := Fin.ext (by
      rw [cyclicShiftPerm_pow_val_local, show (j : ℕ) + t = i.1 + m by dsimp [j]; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
    have hj_div : ((j : ℕ) + t) / m = 1 := by
      rw [show (j : ℕ) + t = i.1 + 1 * m by dsimp [j]; omega,
        Nat.add_mul_div_right _ _ (by have := i.2; omega : 0 < m), Nat.div_eq_of_lt i.2, zero_add]
    calc (((TauCeti.constacyclicShiftEquiv F m (-1 : Fˣ)) ^ t) v i)
        = (((TauCeti.constacyclicShiftEquiv F m (-1 : Fˣ)) ^ t) v
            (((TauCeti.cyclicShiftPerm m) ^ t) j)) := congrArg _ hj_perm.symm
      _ = -v j := by rw [TauCeti.constacyclicShiftEquiv_pow_apply_shift, hj_div]; simp
  · let j : Fin m := ⟨i.1 - t, by omega⟩
    have hj_perm : ((TauCeti.cyclicShiftPerm m) ^ t) j = i := Fin.ext (by
      rw [cyclicShiftPerm_pow_val_local, show (j : ℕ) + t = i.1 by dsimp [j]; omega,
        Nat.mod_eq_of_lt i.2])
    have hj_div : ((j : ℕ) + t) / m = 0 := by
      rw [show (j : ℕ) + t = i.1 by dsimp [j]; omega, Nat.div_eq_of_lt i.2]
    calc (((TauCeti.constacyclicShiftEquiv F m (-1 : Fˣ)) ^ t) v i)
        = (((TauCeti.constacyclicShiftEquiv F m (-1 : Fˣ)) ^ t) v
            (((TauCeti.cyclicShiftPerm m) ^ t) j)) := congrArg _ hj_perm.symm
      _ = v j := by rw [TauCeti.constacyclicShiftEquiv_pow_apply_shift, hj_div]; simp

end DualShiftHelpers

section DualCodeAPI

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- `constrThreeSubcodeTwo` is closed under arbitrary powers of the negacyclic shift. -/
theorem negacyclicShift_pow_mem_constrThreeSubcodeTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {v : Fin (Fintype.card F + 1) → F}
    (hv : v ∈ constrThreeSubcodeTwo F hq_odd hξ) (t : ℕ) :
    ((TauCeti.constacyclicShiftEquiv F (Fintype.card F + 1) (-1 : Fˣ)) ^ t) v ∈
      constrThreeSubcodeTwo F hq_odd hξ :=
  (isConstacyclicCode_constrThreeSubcodeTwo hq_odd hξ).isQuasiTwistedCode t v hv

/-- Defining equation for `constrThreeDualCoeff`. -/
theorem constrThreeDualCoeff_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (k : ℕ) :
    constrThreeDualCoeff F hq_odd hξ k =
      if hk : Even k then
        ((mem_range_algebraMap_iff_pow_card _).mpr
          (constrThree_dualCoeff_pow_card hq_odd hξ hk)).choose
      else 0 := by rfl

/-- For even `k`, `algebraMap F E (b_k) = (ξ ^ (k + 4) - (ξ ^ k)⁻¹) / (ξ ^ 4 - 1)`. -/
theorem algebraMap_constrThreeDualCoeff_of_even (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk : Even k) :
    algebraMap F E (constrThreeDualCoeff F hq_odd hξ k) =
      (ξ ^ (k + 4) - (ξ ^ k)⁻¹) / (ξ ^ 4 - 1) := by
  rw [constrThreeDualCoeff_def]; simp only [hk, ↓reduceDIte]
  exact ((mem_range_algebraMap_iff_pow_card _).mpr
    (constrThree_dualCoeff_pow_card hq_odd hξ hk)).choose_spec

/-- Cleared-denominator form `(ξ ^ (2 * k + 4) - 1) / (ξ ^ k * (ξ ^ 4 - 1))` for even `k`. -/
theorem algebraMap_constrThreeDualCoeff_of_even' (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk : Even k) :
    algebraMap F E (constrThreeDualCoeff F hq_odd hξ k) =
      (ξ ^ (2 * k + 4) - 1) / (ξ ^ k * (ξ ^ 4 - 1)) := by
  have hq3 := three_le_card_of_odd_card hq_odd
  have hξk : ξ ^ k ≠ 0 := pow_ne_zero k (constrThree_root_ne_zero hξ)
  have hden : ξ ^ 4 - 1 ≠ 0 := constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
  rw [algebraMap_constrThreeDualCoeff_of_even hq_odd hξ hk,
    div_eq_div_iff hden (mul_ne_zero hξk hden)]
  have hpow : ξ ^ (k + 4) * ξ ^ k = ξ ^ (2 * k + 4) := by
    rw [← pow_add, show k + 4 + k = 2 * k + 4 by omega]
  calc (ξ ^ (k + 4) - (ξ ^ k)⁻¹) * (ξ ^ k * (ξ ^ 4 - 1))
      = (ξ ^ (k + 4) * ξ ^ k - (ξ ^ k)⁻¹ * ξ ^ k) * (ξ ^ 4 - 1) := by ring
    _ = (ξ ^ (2 * k + 4) - 1) * (ξ ^ 4 - 1) := by rw [hpow, inv_mul_cancel₀ hξk]

/-- For odd `k`, `constrThreeDualCoeff F hq_odd hξ k = 0`. -/
theorem constrThreeDualCoeff_of_odd (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk : Odd k) :
    constrThreeDualCoeff F hq_odd hξ k = 0 := by
  rw [constrThreeDualCoeff_def]; simp [Nat.not_even_iff_odd.mpr hk]

@[simp]
theorem constrThreeDualCoeff_zero (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeDualCoeff F hq_odd hξ 0 = 1 := by
  have hq3 := three_le_card_of_odd_card hq_odd
  apply (algebraMap F E).injective
  rw [algebraMap_constrThreeDualCoeff_of_even hq_odd hξ Even.zero, pow_zero, inv_one, zero_add,
    div_self (constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)), map_one]

@[simp]
theorem constrThreeDualCoeff_one (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeDualCoeff F hq_odd hξ 1 = 0 := constrThreeDualCoeff_of_odd hq_odd hξ odd_one

/-- `b_2 = β` (`constrThreeBeta`). -/
theorem constrThreeDualCoeff_two (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeDualCoeff F hq_odd hξ 2 = constrThreeBeta F hq_odd hξ := by
  have hq3 := three_le_card_of_odd_card hq_odd
  have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 (constrThree_root_ne_zero hξ)
  have hden : ξ ^ 4 - 1 ≠ 0 := constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
  apply (algebraMap F E).injective
  rw [algebraMap_constrThreeDualCoeff_of_even hq_odd hξ even_two, algebraMap_constrThreeBeta,
    div_eq_iff hden]
  have hinv : (ξ ^ 2)⁻¹ * ξ ^ 4 = ξ ^ 2 := by
    calc (ξ ^ 2)⁻¹ * ξ ^ 4 = ((ξ ^ 2)⁻¹ * ξ ^ 2) * ξ ^ 2 := by ring
      _ = ξ ^ 2 := by rw [inv_mul_cancel₀ hξ2, one_mul]
  calc ξ ^ (2 + 4) - (ξ ^ 2)⁻¹
      = ξ ^ 2 * ξ ^ 4 - ξ ^ 2 + ((ξ ^ 2)⁻¹ * ξ ^ 4) - (ξ ^ 2)⁻¹ := by rw [hinv]; ring
    _ = (ξ ^ 2 + (ξ ^ 2)⁻¹) * (ξ ^ 4 - 1) := by ring

@[simp]
theorem constrThreeDualCoeff_three (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeDualCoeff F hq_odd hξ 3 = 0 := constrThreeDualCoeff_of_odd hq_odd hξ (by decide)

/-- Four-term linear recurrence `b_{k+4} = β * b_{k+2} - b_k` (`MDS_symbol-pair_codes.tex:749`). -/
theorem constrThreeDualCoeff_add_four (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (k : ℕ) :
    constrThreeDualCoeff F hq_odd hξ (k + 4) =
      constrThreeBeta F hq_odd hξ * constrThreeDualCoeff F hq_odd hξ (k + 2) -
        constrThreeDualCoeff F hq_odd hξ k := by
  rcases Nat.even_or_odd k with hk | hk
  · have hq3 := three_le_card_of_odd_card hq_odd
    have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 (constrThree_root_ne_zero hξ)
    have hden : ξ ^ 4 - 1 ≠ 0 := constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
    apply (algebraMap F E).injective
    rw [map_sub, map_mul, algebraMap_constrThreeBeta,
      algebraMap_constrThreeDualCoeff_of_even hq_odd hξ (hk.add (by decide)),
      algebraMap_constrThreeDualCoeff_of_even hq_odd hξ (hk.add even_two),
      algebraMap_constrThreeDualCoeff_of_even hq_odd hξ hk,
      mul_div_assoc', ← sub_div, div_eq_div_iff hden hden]
    congr 1
    have hp1 : (ξ ^ 2)⁻¹ * ξ ^ (k + 2 + 4) = ξ ^ (k + 4) := by
      rw [show k + 2 + 4 = (k + 4) + 2 by omega, pow_add, mul_comm (ξ ^ (k + 4)), ← mul_assoc,
        inv_mul_cancel₀ hξ2, one_mul]
    have hp2 : ξ ^ 2 * (ξ ^ (k + 2))⁻¹ = (ξ ^ k)⁻¹ := by
      rw [pow_add ξ k 2, mul_inv, mul_comm (ξ ^ k)⁻¹, ← mul_assoc, mul_inv_cancel₀ hξ2, one_mul]
    have hp3 : ξ ^ 2 * ξ ^ (k + 2 + 4) = ξ ^ (k + 4 + 4) := by
      rw [← pow_add, show 2 + (k + 2 + 4) = k + 4 + 4 by omega]
    have hp4 : (ξ ^ 2)⁻¹ * (ξ ^ (k + 2))⁻¹ = (ξ ^ (k + 4))⁻¹ := by
      rw [← mul_inv, ← pow_add, show 2 + (k + 2) = k + 4 by omega]
    linear_combination -(hp3 + hp1 - hp2 - hp4)
  · rw [constrThreeDualCoeff_of_odd hq_odd hξ (hk.add_even (by decide)),
      constrThreeDualCoeff_of_odd hq_odd hξ (hk.add_even even_two),
      constrThreeDualCoeff_of_odd hq_odd hξ hk, mul_zero, sub_zero]

/-- Symmetry `b_{q - 3 - k} = b_k` for `k ≤ q - 3`. -/
theorem constrThreeDualCoeff_sub_symm (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk : k ≤ Fintype.card F - 3) :
    constrThreeDualCoeff F hq_odd hξ (Fintype.card F - 3 - k) =
      constrThreeDualCoeff F hq_odd hξ k := by
  have hq3 := three_le_card_of_odd_card hq_odd
  have hhalf := constrThree_root_pow_half hξ
  have hξ0 := constrThree_root_ne_zero hξ
  have ⟨t, ht⟩ := hq_odd
  rcases Nat.even_or_odd k with ⟨b, hb⟩ | ⟨b, hb⟩
  · have hev : Even k := ⟨b, hb⟩
    have hsub_ev : Even (Fintype.card F - 3 - k) := ⟨t - 1 - b, by omega⟩
    apply (algebraMap F E).injective
    rw [algebraMap_constrThreeDualCoeff_of_even hq_odd hξ hsub_ev,
      algebraMap_constrThreeDualCoeff_of_even hq_odd hξ hev]
    have h1 : ξ ^ ((Fintype.card F - 3 - k) + 4) = -(ξ ^ k)⁻¹ :=
      mul_right_cancel₀ (pow_ne_zero k hξ0) (by rw [neg_mul, inv_mul_cancel₀ (pow_ne_zero k hξ0),
        ← pow_add, show (Fintype.card F - 3 - k) + 4 + k = Fintype.card F + 1 by omega, hhalf])
    have h2 : (ξ ^ (Fintype.card F - 3 - k))⁻¹ = -ξ ^ (k + 4) :=
      mul_left_cancel₀ (pow_ne_zero (Fintype.card F - 3 - k) hξ0) (by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hξ0), mul_neg, ← pow_add,
          show (Fintype.card F - 3 - k) + (k + 4) = Fintype.card F + 1 by omega, hhalf, neg_neg])
    rw [h1, h2, sub_neg_eq_add, neg_add_eq_sub]
  · rw [constrThreeDualCoeff_of_odd hq_odd hξ ⟨t - 1 - b - 1, by omega⟩,
      constrThreeDualCoeff_of_odd hq_odd hξ ⟨b, hb⟩]

@[simp]
theorem constrThreeDualCoeff_card_sub_three (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeDualCoeff F hq_odd hξ (Fintype.card F - 3) = 1 := by
  simpa using (constrThreeDualCoeff_sub_symm hq_odd hξ (Nat.le_refl (Fintype.card F - 3))).symm

private lemma constrThreeDualCoeff_card_sub_two (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeDualCoeff F hq_odd hξ (Fintype.card F - 2) = 0 := by
  have ⟨t, ht⟩ := hq_odd; have := three_le_card_of_odd_card hq_odd
  exact constrThreeDualCoeff_of_odd hq_odd hξ ⟨t - 1, by omega⟩

private lemma constrThreeDualCoeff_card_sub_one (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeDualCoeff F hq_odd hξ (Fintype.card F - 1) = 0 := by
  have ⟨t, ht⟩ := hq_odd; have := three_le_card_of_odd_card hq_odd
  have hhalf := constrThree_root_pow_half hξ
  have hξ0 := constrThree_root_ne_zero hξ
  apply (algebraMap F E).injective
  rw [algebraMap_constrThreeDualCoeff_of_even hq_odd hξ ⟨t, by omega⟩, map_zero]
  have hp1 : ξ ^ ((Fintype.card F - 1) + 4) = -(ξ ^ 2) := by
    rw [show (Fintype.card F - 1) + 4 = (Fintype.card F + 1) + 2 by omega, pow_add, hhalf,
      neg_one_mul]
  have hp2 : (ξ ^ (Fintype.card F - 1))⁻¹ = -(ξ ^ 2) :=
    mul_left_cancel₀ (pow_ne_zero (Fintype.card F - 1) hξ0) (by
      rw [mul_inv_cancel₀ (pow_ne_zero _ hξ0), mul_neg, ← pow_add,
        show (Fintype.card F - 1) + 2 = Fintype.card F + 1 by omega, hhalf, neg_neg])
  rw [hp1, hp2, sub_self, zero_div]

/-- Defining equation for `constrThreeDualGenPoly`. -/
theorem constrThreeDualGenPoly_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeDualGenPoly F hq_odd hξ =
      ∑ k ∈ Finset.range (Fintype.card F - 2),
        C (constrThreeDualCoeff F hq_odd hξ k) * X ^ k := by rfl

/-- Coefficient evaluation of `constrThreeDualGenPoly`. -/
@[simp]
theorem coeff_constrThreeDualGenPoly (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (k : ℕ) :
    (constrThreeDualGenPoly F hq_odd hξ).coeff k =
      if k < Fintype.card F - 2 then constrThreeDualCoeff F hq_odd hξ k else 0 := by
  rw [constrThreeDualGenPoly_def]
  change (Polynomial.lcoeff F k) _ = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hnot; exact absurd (mem_range.mpr hk) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjl := mem_range.mp hj; simp [show k ≠ j by omega]

@[simp]
theorem natDegree_constrThreeDualGenPoly (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeDualGenPoly F hq_odd hξ).natDegree = Fintype.card F - 3 := by
  have := three_le_card_of_odd_card hq_odd
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · simp [show ¬ k < Fintype.card F - 2 by omega]
  · simp [show Fintype.card F - 3 < Fintype.card F - 2 by omega]

@[simp]
theorem reverse_constrThreeDualGenPoly (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeDualGenPoly F hq_odd hξ).reverse = constrThreeDualGenPoly F hq_odd hξ := by
  have := three_le_card_of_odd_card hq_odd
  ext k; rw [coeff_reverse, natDegree_constrThreeDualGenPoly]
  rcases le_or_gt k (Fintype.card F - 3) with hk | hk
  · rw [revAt_le hk, coeff_constrThreeDualGenPoly, coeff_constrThreeDualGenPoly]
    simp only [show Fintype.card F - 3 - k < Fintype.card F - 2 by omega,
      show k < Fintype.card F - 2 by omega, ↓reduceIte]
    exact constrThreeDualCoeff_sub_symm hq_odd hξ hk
  · exact congrArg _ (revAt_eq_self_of_lt hk)

/-- Factorization `b(X) * (X ^ 4 - C β * X ^ 2 + 1) = X ^ (q + 1) + 1` (Eq. (10),
`MDS_symbol-pair_codes.tex:745`). -/
theorem constrThreeDualGenPoly_mul_constrThreeGenPolyTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeDualGenPoly F hq_odd hξ * constrThreeGenPolyTwo F hq_odd hξ =
      X ^ (Fintype.card F + 1) + 1 := by
  have hq3 : 3 ≤ Fintype.card F := three_le_card_of_odd_card hq_odd
  have hb_ext : ∀ k : ℕ, k ≤ Fintype.card F →
      (constrThreeDualGenPoly F hq_odd hξ).coeff k = constrThreeDualCoeff F hq_odd hξ k := by
    intro k hk; rw [coeff_constrThreeDualGenPoly]
    split_ifs with hlt; · rfl
    rcases (by omega : k = Fintype.card F - 2 ∨ k = Fintype.card F - 1 ∨ k = Fintype.card F) with
      rfl | rfl | rfl
    · exact (constrThreeDualCoeff_card_sub_two hq_odd hξ).symm
    · exact (constrThreeDualCoeff_card_sub_one hq_odd hξ).symm
    · exact (constrThreeDualCoeff_of_odd hq_odd hξ hq_odd).symm
  rw [mul_comm, constrThreeGenPolyTwo_eq_quartic hq_odd hξ]
  ext m
  rw [add_mul, sub_mul, one_mul, mul_assoc]
  simp only [coeff_add, coeff_sub, coeff_X_pow_mul', coeff_C_mul, coeff_X_pow, coeff_one]
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ (4 ≤ m ∧ m ≤ Fintype.card F) ∨
      m = Fintype.card F + 1 ∨ Fintype.card F + 2 ≤ m) with
    rfl | rfl | rfl | rfl | ⟨hm4, hmq⟩ | rfl | hm_ge
  · simp [hb_ext 0 (by omega)]
  · rw [hb_ext 1 (by omega), constrThreeDualCoeff_one]
    split_ifs <;> first | contradiction | omega | ring
  · rw [hb_ext 0 (by omega), hb_ext 2 (by omega), constrThreeDualCoeff_zero,
      constrThreeDualCoeff_two hq_odd hξ]
    split_ifs <;> first | contradiction | omega | ring
  · rw [hb_ext 1 (by omega), hb_ext 3 (by omega), constrThreeDualCoeff_one,
      constrThreeDualCoeff_three]
    split_ifs <;> first | contradiction | omega | ring
  · simp only [hm4, show 2 ≤ m by omega, show m ≠ Fintype.card F + 1 by omega,
      show m ≠ 0 by omega, ↓reduceIte, hb_ext (m - 4) (by omega), hb_ext (m - 2) (by omega),
      hb_ext m hmq, add_zero]
    have hrec := constrThreeDualCoeff_add_four hq_odd hξ (m - 4)
    rw [show m - 4 + 4 = m by omega, show m - 4 + 2 = m - 2 by omega] at hrec
    linear_combination hrec
  · simp only [show 4 ≤ Fintype.card F + 1 by omega, show 2 ≤ Fintype.card F + 1 by omega,
      show Fintype.card F + 1 ≠ 0 by omega, ↓reduceIte,
      show Fintype.card F + 1 - 4 = Fintype.card F - 3 by omega,
      show Fintype.card F + 1 - 2 = Fintype.card F - 1 by omega,
      hb_ext (Fintype.card F - 3) (by omega), constrThreeDualCoeff_card_sub_three hq_odd hξ,
      hb_ext (Fintype.card F - 1) (by omega), constrThreeDualCoeff_card_sub_one hq_odd hξ,
      coeff_constrThreeDualGenPoly]
    split_ifs <;> first | omega | ring
  · simp only [show 4 ≤ m by omega, show 2 ≤ m by omega, show m ≠ Fintype.card F + 1 by omega,
      show m ≠ 0 by omega, ↓reduceIte, coeff_constrThreeDualGenPoly]
    split_ifs <;> first | omega | ring

/-- **Lemma 14**: the Euclidean dual of `constrThreeSubcodeTwo` equals
`TauCeti.cyclicCodeOfGenPoly (q + 1) (constrThreeDualGenPoly F hq_odd hξ)`. -/
theorem euclideanDual_constrThreeSubcodeTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    Submodule.euclideanDual (constrThreeSubcodeTwo F hq_odd hξ) =
      TauCeti.cyclicCodeOfGenPoly (Fintype.card F + 1) (constrThreeDualGenPoly F hq_odd hξ) := by
  rw [constrThreeSubcodeTwo_def]
  have hmul : constrThreeDualGenPoly F hq_odd hξ * constrThreeGenPolyTwo F hq_odd hξ =
      X ^ (Fintype.card F + 1) - C ((-1 : Fˣ) : F) := by
    simpa only [Units.val_neg, Units.val_one, C_neg, C_1, sub_neg_eq_add] using
      constrThreeDualGenPoly_mul_constrThreeGenPolyTwo hq_odd hξ
  rw [InformationTheory.euclideanDual_constacyclicCodeOfGenPoly_of_mul_eq hmul,
    reverse_constrThreeDualGenPoly]

/-- Defining equation for `dualTestWordOne`. -/
theorem dualTestWordOne_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    dualTestWordOne F hq_odd hξ =
      ((TauCeti.constacyclicShiftEquiv F (Fintype.card F + 1) (-1 : Fˣ)) ^ 4)
        (TauCeti.polyToCodeword (Fintype.card F + 1) (constrThreeDualGenPoly F hq_odd hξ)) := by
  rfl

/-- `dualTestWordOne` belongs to `Submodule.euclideanDual C₂`. -/
theorem dualTestWordOne_mem_euclideanDual (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    dualTestWordOne F hq_odd hξ ∈ Submodule.euclideanDual (constrThreeSubcodeTwo F hq_odd hξ) := by
  have hq3 := three_le_card_of_odd_card hq_odd
  have hconsta : TauCeti.IsConstacyclicCode (-1 : Fˣ)
      (Submodule.euclideanDual (constrThreeSubcodeTwo F hq_odd hξ)) := by
    simpa only [inv_neg, inv_one] using
      InformationTheory.isConstacyclicCode_euclideanDual
        (isConstacyclicCode_constrThreeSubcodeTwo hq_odd hξ)
  rw [dualTestWordOne_def]
  refine hconsta.isQuasiTwistedCode 4 _ ?_
  rw [euclideanDual_constrThreeSubcodeTwo hq_odd hξ]
  have hlt : (constrThreeDualGenPoly F hq_odd hξ).natDegree < Fintype.card F + 1 := by
    rw [natDegree_constrThreeDualGenPoly]; omega
  exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)) dvd_rfl

/-- Orthogonality `v ⬝ᵥ dualTestWordOne = 0` for every `v ∈ constrThreeSubcodeTwo`. -/
theorem dotProduct_dualTestWordOne_eq_zero (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {v : Fin (Fintype.card F + 1) → F}
    (hv : v ∈ constrThreeSubcodeTwo F hq_odd hξ) :
    v ⬝ᵥ dualTestWordOne F hq_odd hξ = 0 :=
  Submodule.mem_euclideanDual.mp (dualTestWordOne_mem_euclideanDual hq_odd hξ) v hv

/-- Coordinate evaluation of `dualTestWordOne = (-1, 0, 0, 0, b_0, b_1, …, b_{q-4})`. -/
@[simp]
theorem dualTestWordOne_apply (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (i : Fin (Fintype.card F + 1)) :
    dualTestWordOne F hq_odd hξ i =
      if i.1 = 0 then -1 else if i.1 < 4 then 0
      else constrThreeDualCoeff F hq_odd hξ (i.1 - 4) := by
  have hq3 := three_le_card_of_odd_card hq_odd
  rw [dualTestWordOne_def, negacyclicShiftEquiv_pow_apply (by omega)]
  split_ifs with hi4 hi0
  · simp [TauCeti.polyToCodeword_apply, coeff_constrThreeDualGenPoly, hi0,
      show Fintype.card F + 1 - 4 = Fintype.card F - 3 by omega,
      show Fintype.card F - 3 < Fintype.card F - 2 by omega]
  · rw [TauCeti.polyToCodeword_apply]; dsimp only; rw [coeff_constrThreeDualGenPoly]
    split_ifs <;> first | omega | exact neg_zero
  · omega
  · rw [TauCeti.polyToCodeword_apply]; dsimp only; rw [coeff_constrThreeDualGenPoly]
    split_ifs <;> first | omega | rfl

/-- Defining equation for `dualTestWordTwo`. -/
theorem dualTestWordTwo_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    dualTestWordTwo F hq_odd hξ =
      ((TauCeti.constacyclicShiftEquiv F (Fintype.card F + 1) (-1 : Fˣ)) ^ 2)
        (TauCeti.polyToCodeword (Fintype.card F + 1) (constrThreeDualGenPoly F hq_odd hξ)) := by
  rfl

/-- `dualTestWordTwo` belongs to `Submodule.euclideanDual C₂`. -/
theorem dualTestWordTwo_mem_euclideanDual (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    dualTestWordTwo F hq_odd hξ ∈ Submodule.euclideanDual (constrThreeSubcodeTwo F hq_odd hξ) := by
  have hq3 := three_le_card_of_odd_card hq_odd
  have hconsta : TauCeti.IsConstacyclicCode (-1 : Fˣ)
      (Submodule.euclideanDual (constrThreeSubcodeTwo F hq_odd hξ)) := by
    simpa only [inv_neg, inv_one] using
      InformationTheory.isConstacyclicCode_euclideanDual
        (isConstacyclicCode_constrThreeSubcodeTwo hq_odd hξ)
  rw [dualTestWordTwo_def]
  refine hconsta.isQuasiTwistedCode 2 _ ?_
  rw [euclideanDual_constrThreeSubcodeTwo hq_odd hξ]
  have hlt : (constrThreeDualGenPoly F hq_odd hξ).natDegree < Fintype.card F + 1 := by
    rw [natDegree_constrThreeDualGenPoly]; omega
  exact TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)) dvd_rfl

/-- Orthogonality `v ⬝ᵥ dualTestWordTwo = 0` for every `v ∈ constrThreeSubcodeTwo`. -/
theorem dotProduct_dualTestWordTwo_eq_zero (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {v : Fin (Fintype.card F + 1) → F}
    (hv : v ∈ constrThreeSubcodeTwo F hq_odd hξ) :
    v ⬝ᵥ dualTestWordTwo F hq_odd hξ = 0 :=
  Submodule.mem_euclideanDual.mp (dualTestWordTwo_mem_euclideanDual hq_odd hξ) v hv

/-- Coordinate evaluation of `dualTestWordTwo = (0, 0, b_0, b_1, …, b_{q-3}, 0)`. -/
@[simp]
theorem dualTestWordTwo_apply (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (i : Fin (Fintype.card F + 1)) :
    dualTestWordTwo F hq_odd hξ i =
      if i.1 < 2 then 0 else if i.1 = Fintype.card F then 0
      else constrThreeDualCoeff F hq_odd hξ (i.1 - 2) := by
  have hq3 := three_le_card_of_odd_card hq_odd
  rw [dualTestWordTwo_def, negacyclicShiftEquiv_pow_apply (by omega)]
  split_ifs with hi2 hiq
  · rw [TauCeti.polyToCodeword_apply]; dsimp only; rw [coeff_constrThreeDualGenPoly]
    split_ifs <;> first | omega | exact neg_zero
  · rw [TauCeti.polyToCodeword_apply]; dsimp only; rw [coeff_constrThreeDualGenPoly]
    split_ifs <;> first | omega | rfl
  · rw [TauCeti.polyToCodeword_apply]; dsimp only; rw [coeff_constrThreeDualGenPoly]
    split_ifs <;> first | omega | rfl

end DualCodeAPI

/-! ### 2. Nonexistence of `(5, r, 1)` two-run codewords in `C` (Lemma 15) -/

/-- Recovery of `2 * u i` and `2 * v i` from the Plotkin-difference `(u + v | u - v)` coordinates
of `c`. -/
theorem plotkin_two_mul_uv {F : Type*} [CommRing F] [Fintype F]
    {c : Fin (2 * Fintype.card F + 2) → F} {u v : Fin (Fintype.card F + 1) → F}
    (hleft : ∀ i : Fin (Fintype.card F + 1), c ⟨i.1, by omega⟩ = u i + v i)
    (hright : ∀ i : Fin (Fintype.card F + 1),
      c ⟨(Fintype.card F + 1) + i.1, by omega⟩ = u i - v i)
    (i : Fin (Fintype.card F + 1)) :
    (2 : F) * u i = c ⟨i.1, by omega⟩ + c ⟨(Fintype.card F + 1) + i.1, by omega⟩ ∧
      (2 : F) * v i = c ⟨i.1, by omega⟩ - c ⟨(Fintype.card F + 1) + i.1, by omega⟩ := by
  rw [hleft i, hright i]; constructor <;> ring

private lemma aeval_codewordToPoly_of_five_one_supp {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {k : ℕ} (hk5 : 5 ≤ k) (hkm : k < Fintype.card F + 1)
    {w : Fin (Fintype.card F + 1) → F}
    (hw : ∀ i : Fin (Fintype.card F + 1), w i ≠ 0 ↔ i.1 < 5 ∨ i.1 = k) (x : E) :
    aeval x (TauCeti.codewordToPoly w) =
      algebraMap F E (w ⟨0, by omega⟩) + algebraMap F E (w ⟨1, by omega⟩) * x +
        algebraMap F E (w ⟨2, by omega⟩) * x ^ 2 + algebraMap F E (w ⟨3, by omega⟩) * x ^ 3 +
        algebraMap F E (w ⟨4, by omega⟩) * x ^ 4 + algebraMap F E (w ⟨k, hkm⟩) * x ^ k := by
  have hrun : IsTwoRunForm 5 (k - 5) 1 w :=
    isTwoRunForm_iff.mpr ⟨by omega, fun i ↦ by rw [hw i]; omega⟩
  rw [hrun.aeval_codewordToPoly x, Fin.sum_univ_five, Fin.sum_univ_one]
  have h0 : (⟨(0 : Fin 5).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨0, by omega⟩ := rfl
  have h1 : (⟨(1 : Fin 5).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨1, by omega⟩ := rfl
  have h2 : (⟨(2 : Fin 5).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨2, by omega⟩ := rfl
  have h3 : (⟨(3 : Fin 5).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨3, by omega⟩ := rfl
  have h4 : (⟨(4 : Fin 5).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨4, by omega⟩ := rfl
  have hk' : (⟨5 + (k - 5) + (0 : Fin 1).1, by have := hrun.le; omega⟩ :
      Fin (Fintype.card F + 1)) = ⟨k, hkm⟩ := Fin.ext (by dsimp; omega)
  have hpow : 5 + (k - 5) + (0 : Fin 1).1 = k := by dsimp; omega
  rw [h0, h1, h2, h3, h4, hk', hpow]
  change _ * x ^ 0 + _ * x ^ 1 + _ * x ^ 2 + _ * x ^ 3 + _ * x ^ 4 + _ = _
  ring

private lemma constr3_five_one_outer_false {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq5 : 5 ≤ Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk5 : 5 ≤ k)
    (hkq : k ≤ Fintype.card F) {u₁ u₂ u₃ u₄ w : F} (hu₁ : u₁ ≠ 0) {ε : E} (hε : ε = 1 ∨ ε = -1)
    (he1 : 1 + algebraMap F E u₁ + algebraMap F E u₂ + algebraMap F E u₃ +
      algebraMap F E u₄ + algebraMap F E w = 0)
    (he2 : 1 + algebraMap F E u₁ * ξ ^ 2 + algebraMap F E u₂ * (ξ ^ 2) ^ 2 +
      algebraMap F E u₃ * (ξ ^ 2) ^ 3 + algebraMap F E u₄ * (ξ ^ 2) ^ 4 +
      algebraMap F E w * (ξ ^ 2) ^ k = 0)
    (he3 : 1 + algebraMap F E u₁ * ξ + algebraMap F E u₂ * ξ ^ 2 +
      algebraMap F E u₃ * ξ ^ 3 + algebraMap F E u₄ * ξ ^ 4 + ε * algebraMap F E w * ξ ^ k = 0)
    (he4 : 1 + algebraMap F E u₁ * (-ξ) + algebraMap F E u₂ * (-ξ) ^ 2 +
      algebraMap F E u₃ * (-ξ) ^ 3 + algebraMap F E u₄ * (-ξ) ^ 4 +
      ε * algebraMap F E w * (-ξ) ^ k = 0) : False := by
  have h2_ne : (2 : E) ≠ 0 := constrThree_two_ne_zero_ext hq_odd
  have hξ0 : ξ ≠ 0 := constrThree_root_ne_zero hξ
  have hξ2_nfix : (ξ ^ 2) ^ Fintype.card F ≠ ξ ^ 2 :=
    constrThree_root_pow_even_pow_card_ne_self hξ even_two (by omega) (by omega)
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · have hdiff : (2 : E) * ξ * (algebraMap F E u₁ + algebraMap F E u₃ * ξ ^ 2) = 0 := by
      rw [hk_ev.neg_pow] at he4; linear_combination he3 - he4
    have hlin := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2_ne hξ0)
    exact hu₁ (eq_zero_of_add_mul_eq_zero_of_pow_card_ne hξ2_nfix hlin).1
  · have hk_neg : (-ξ) ^ k = -ξ ^ k := hk_od.neg_pow ξ
    have hev2 : (2 : E) * (1 + algebraMap F E u₂ * ξ ^ 2 + algebraMap F E u₄ * ξ ^ 4) = 0 := by
      rw [hk_neg] at he4; linear_combination he3 + he4
    have hev := (mul_eq_zero.mp hev2).resolve_left h2_ne
    have hβ : ξ ^ 4 + 1 = algebraMap F E (constrThreeBeta F hq_odd hξ) * ξ ^ 2 := by
      rw [algebraMap_constrThreeBeta hq_odd hξ, add_mul, inv_mul_cancel₀ (pow_ne_zero 2 hξ0)]; ring
    have hu4_lin : algebraMap F E (1 - u₄) +
        algebraMap F E (u₂ + u₄ * constrThreeBeta F hq_odd hξ) * ξ ^ 2 = 0 := by
      simp only [map_sub, map_one, map_add, map_mul]
      linear_combination hev - algebraMap F E u₄ * hβ
    have hu4 : algebraMap F E u₄ = 1 := by
      rw [(sub_eq_zero.mp (eq_zero_of_add_mul_eq_zero_of_pow_card_ne hξ2_nfix hu4_lin).1).symm]
      exact map_one _
    let t : ℕ := k - 3
    let Z : E := ξ ^ t
    have ht_ev : Even t := by obtain ⟨m₀, hm₀⟩ := hk_od; exact ⟨m₀ - 1, by dsimp [t]; omega⟩
    have hZk : ξ ^ k = Z * ξ ^ 3 := by dsimp only [Z]; rw [← pow_add, show t + 3 = k by omega]
    have hZ2k : (ξ ^ 2) ^ k = Z ^ 2 * ξ ^ 6 := by
      dsimp only [Z]; rw [← pow_mul, ← pow_mul, ← pow_add, show 2 * k = t * 2 + 6 by omega]
    have hod2 : (2 : E) * ξ * (algebraMap F E u₁ + algebraMap F E u₃ * ξ ^ 2 +
        ε * algebraMap F E w * (Z * ξ ^ 2)) = 0 := by
      rw [hk_neg] at he4; rw [hZk] at he3 he4; linear_combination he3 - he4
    have hod := (mul_eq_zero.mp hod2).resolve_left (mul_ne_zero h2_ne hξ0)
    have he1' : 1 + algebraMap F E u₁ + algebraMap F E u₂ + algebraMap F E u₃ + 1 +
        algebraMap F E w = 0 := by rwa [hu4] at he1
    have hev' : 1 + algebraMap F E u₂ * ξ ^ 2 + ξ ^ 4 = 0 := by rw [hu4, one_mul] at hev; exact hev
    have he2' : 1 + algebraMap F E u₁ * ξ ^ 2 + algebraMap F E u₂ * ξ ^ 4 +
        algebraMap F E u₃ * ξ ^ 6 + ξ ^ 8 + algebraMap F E w * (Z ^ 2 * ξ ^ 6) = 0 := by
      rw [hu4, hZ2k] at he2; linear_combination he2
    have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
    let W : E := algebraMap F E w
    let R : E := -(ξ ^ 2 - 1) ^ 2 * (ξ ^ 4 + 1)
    have hW : W * ξ ^ 4 * (ε * Z * ξ ^ 2 - 1) * (ε * Z - 1) = R := by
      dsimp only [W, R]
      linear_combination W * Z ^ 2 * ξ ^ 6 * hε_sq + he2' - (ξ ^ 2 + ξ ^ 4) * hod +
        ξ ^ 4 * he1' - 2 * ξ ^ 2 * hev'
    have hWq : W ^ Fintype.card F = W := algebraMap_pow_card w
    have hεq : ε ^ Fintype.card F = ε := by
      rcases hε with rfl | rfl
      · exact one_pow _
      · exact hq_odd.neg_one_pow
    have hZq : Z ^ Fintype.card F = Z⁻¹ := constrThree_root_pow_even_pow_card hξ ht_ev
    have hξ2q : (ξ ^ 2) ^ Fintype.card F = (ξ ^ 2)⁻¹ :=
      constrThree_root_pow_even_pow_card hξ even_two
    have hξ4q : (ξ ^ 4) ^ Fintype.card F = (ξ ^ 4)⁻¹ :=
      constrThree_root_pow_even_pow_card hξ (by decide : Even 4)
    have hi2 : (ξ ^ 2)⁻¹ * ξ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hξ0)
    have hi4 : (ξ ^ 4)⁻¹ * ξ ^ 4 = 1 := inv_mul_cancel₀ (pow_ne_zero 4 hξ0)
    have hiZ : Z⁻¹ * Z = 1 := inv_mul_cancel₀ (pow_ne_zero t hξ0)
    have hRq : R ^ Fintype.card F * ξ ^ 8 = R := by
      dsimp only [R]
      rw [mul_pow, neg_pow_card, ← pow_mul, mul_comm 2, pow_mul, sub_pow_card, add_pow_card,
        hξ2q, hξ4q, one_pow]
      calc (-(((ξ ^ 2)⁻¹ - 1) ^ 2) * ((ξ ^ 4)⁻¹ + 1)) * ξ ^ 8
          = -((((ξ ^ 2)⁻¹ - 1) * ξ ^ 2) ^ 2 * (((ξ ^ 4)⁻¹ + 1) * ξ ^ 4)) := by ring
        _ = -(1 - ξ ^ 2) ^ 2 * (1 + ξ ^ 4) := by
              rw [sub_mul, one_mul, hi2, add_mul, one_mul, hi4]; ring
        _ = -(ξ ^ 2 - 1) ^ 2 * (ξ ^ 4 + 1) := by ring
    have hLq : (W * ξ ^ 4 * (ε * Z * ξ ^ 2 - 1) * (ε * Z - 1)) ^ Fintype.card F *
        (ξ ^ 10 * Z ^ 2) = W * ξ ^ 4 * (ε * Z * ξ ^ 2 - 1) * (ε * Z - 1) := by
      simp only [mul_pow, sub_pow_card, hWq, hξ4q, hεq, hZq, hξ2q, one_pow]
      calc W * (ξ ^ 4)⁻¹ * (ε * Z⁻¹ * (ξ ^ 2)⁻¹ - 1) * (ε * Z⁻¹ - 1) * (ξ ^ 10 * Z ^ 2)
          = W * ((ξ ^ 4)⁻¹ * ξ ^ 4) * ξ ^ 4 *
              ((ε * (Z⁻¹ * Z) * ((ξ ^ 2)⁻¹ * ξ ^ 2) - Z * ξ ^ 2) * (ε * (Z⁻¹ * Z) - Z)) := by ring
        _ = W * 1 * ξ ^ 4 * ((ε * 1 * 1 - Z * ξ ^ 2) * (ε * 1 - Z)) := by rw [hi4, hiZ, hi2]
        _ = W * ξ ^ 4 * (ε * Z * ξ ^ 2 - 1) * (ε * Z - 1) := by
              linear_combination W * ξ ^ 4 * (1 - Z ^ 2 * ξ ^ 2) * hε_sq
    have hR_eq : R = R * (ξ ^ 2 * Z ^ 2) := by
      calc R = (W * ξ ^ 4 * (ε * Z * ξ ^ 2 - 1) * (ε * Z - 1)) ^ Fintype.card F *
            (ξ ^ 10 * Z ^ 2) := by rw [hLq, hW]
        _ = (R ^ Fintype.card F * ξ ^ 8) * (ξ ^ 2 * Z ^ 2) := by rw [hW]; ring
        _ = R * (ξ ^ 2 * Z ^ 2) := by rw [hRq]
    have hR_ne : R ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2
      (constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega))))
      (constrThree_root_pow_add_one_ne_zero hξ (by omega) (by omega))
    have hpow1 : ξ ^ (2 * k - 4) = 1 := by
      have hZ1 : ξ ^ 2 * Z ^ 2 = 1 := mul_left_cancel₀ hR_ne (by rw [← hR_eq, mul_one])
      rwa [show ξ ^ 2 * Z ^ 2 = ξ ^ (2 * k - 4) by
        dsimp only [Z]; rw [← pow_mul, ← pow_add, show 2 + t * 2 = 2 * k - 4 by omega]] at hZ1
    exact constrThree_root_pow_ne_one hξ (by omega) (by omega) hpow1

/-- **Lemma 15**: `constrThreeCode` contains no codeword of `(5, r, 1)` two-run
form for any `1 ≤ r ≤ 2 * Fintype.card F + 2 - 7`. -/
theorem constr3_no_five_one_run {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {r : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ 2 * Fintype.card F + 2 - 7) {c : Fin (2 * Fintype.card F + 2) → F}
    (hc : c ∈ constrThreeCode F hq_odd hξ) : ¬ IsTwoRunForm 5 r 1 c := fun hrun ↦ by
  classical
  rcases eq_or_lt_of_le (three_le_card_of_odd_card hq_odd) with hq3 | hq3
  · have hd := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hc (hrun.ne_zero (by omega))
    rw [constr3_hammingDistance_eq_eight hq_odd hq3.symm hξ, hrun.hammingNorm_eq] at hd; omega
  · have hq5 := five_le_card_of_odd_of_three_lt hq_odd hq3
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hq_odd
    have hc0 : c ⟨0, by omega⟩ ≠ 0 :=
      (hrun.ne_zero_iff ⟨0, by omega⟩).mpr (Or.inl (by dsimp only; omega))
    let c' : Fin (2 * Fintype.card F + 2) → F := ((2 : F) * (c ⟨0, by omega⟩)⁻¹) • c
    have hc' : c' ∈ constrThreeCode F hq_odd hξ := Submodule.smul_mem _ _ hc
    have hrun' : IsTwoRunForm 5 r 1 c' :=
      hrun.smul_of_ne_zero (mul_ne_zero h2 (inv_ne_zero hc0))
    have hc'0 : c' ⟨0, by omega⟩ = 2 := by
      dsimp only [c', Pi.smul_apply, smul_eq_mul]; rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    let m : ℕ := Fintype.card F + 1
    let ℓ : ℕ := 5 + r
    have hc'_mk : ∀ (s : ℕ) (hs : s < 2 * Fintype.card F + 2),
        c' ⟨s, hs⟩ ≠ 0 ↔ s < 5 ∨ s = ℓ := fun s hs ↦ by
      rw [hrun'.ne_zero_iff]; dsimp [ℓ]; omega
    obtain ⟨u, hu, v, hv, hleft, hright⟩ :=
      (mem_constrThreeCode_iff_exists_subcodes hq_odd hξ).mp hc'
    rcases (by dsimp [m, ℓ]; omega :
        (6 ≤ ℓ ∧ ℓ < m) ∨ (m ≤ ℓ ∧ ℓ ≤ m + 4) ∨ (m + 5 ≤ ℓ ∧ ℓ ≤ 2 * m - 2)) with
      ⟨hℓ6, hℓm⟩ | ⟨hmℓ, hℓm4⟩ | ⟨hm5ℓ, hℓ2m⟩
    · have hc'_r0 : ∀ j : Fin m, c' ⟨m + j.1, by omega⟩ = 0 := fun j ↦
        not_not.mp fun hne ↦ by have := (hc'_mk _ _).mp hne; omega
      have huv_eq : ∀ j : Fin m, (2 : F) * u j = c' ⟨j.1, by omega⟩ ∧ v j = u j := fun j ↦ by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright j
        rw [hc'_r0 j, add_zero] at hu2; rw [hc'_r0 j, sub_zero] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (hv2.trans hu2.symm)⟩
      have hvu : v = u := funext fun j ↦ (huv_eq j).2
      have hu0 : u ⟨0, by omega⟩ = 1 :=
        mul_left_cancel₀ h2 (by rw [(huv_eq ⟨0, by omega⟩).1, hc'0, mul_one])
      have hu_supp : ∀ j : Fin m, u j ≠ 0 ↔ j.1 < 5 ∨ j.1 = ℓ := fun j ↦ by
        rw [← mul_ne_zero_iff_right h2, mul_comm, (huv_eq j).1, hc'_mk]
      have hu1_ne : u ⟨1, by omega⟩ ≠ 0 :=
        (hu_supp ⟨1, by omega⟩).mpr (Or.inl (by dsimp only; omega))
      obtain ⟨hu_1, hu_2, -⟩ := aeval_eq_zero_of_mem_constrThreeSubcodeOne hq_odd hξ hu
      obtain ⟨hv_1, hv_m1, -⟩ := aeval_eq_zero_of_mem_constrThreeSubcodeTwo hq_odd hξ (hvu ▸ hv)
      rw [aeval_codewordToPoly_of_five_one_supp (by omega) hℓm hu_supp, hu0, map_one]
        at hu_1 hu_2 hv_1 hv_m1
      exact constr3_five_one_outer_false hq_odd hq5 hξ (k := ℓ) (by omega)
        (by dsimp [m] at hℓm; omega) hu1_ne (ε := 1) (Or.inl rfl)
        (by simpa only [one_pow, mul_one] using hu_1) hu_2
        (by simpa only [one_mul] using hv_1) (by simpa only [one_mul] using hv_m1)
    · have hv_supp : ∀ j : Fin m, 5 ≤ j.1 → v j = 0 := fun j hj5 ↦ by
        have hcj1 : c' ⟨j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hcj2 : c' ⟨m + j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright j).2
        rw [hcj1, hcj2, sub_zero] at hv2
        exact (mul_eq_zero.mp hv2).resolve_left h2
      obtain ⟨hv1, hv3⟩ :=
        coord_one_and_three_eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_five hq_odd hξ hv
          hv_supp
      by_cases hℓ1 : ℓ = m + 1
      · have hc3 : c' ⟨3, by omega⟩ ≠ 0 := (hc'_mk 3 (by omega)).mpr (Or.inl (by omega))
        have hcm3 : c' ⟨m + 3, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright ⟨3, by omega⟩).2
        dsimp only at hv2; rw [hv3, mul_zero, hcm3, sub_zero] at hv2; exact hc3 hv2.symm
      · have hc1 : c' ⟨1, by omega⟩ ≠ 0 := (hc'_mk 1 (by omega)).mpr (Or.inl (by omega))
        have hcm1 : c' ⟨m + 1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright ⟨1, by omega⟩).2
        dsimp only at hv2; rw [hv1, mul_zero, hcm1, sub_zero] at hv2; exact hc1 hv2.symm
    · let k : ℕ := ℓ - m
      have hk5 : 5 ≤ k := by dsimp [k]; omega
      have hkm : k < m := by dsimp [k, m]; omega
      have hc'_l5 : ∀ j : Fin m, 5 ≤ j.1 → c' ⟨j.1, by omega⟩ = 0 := fun j hj5 ↦
        not_not.mp fun hne ↦ by have := (hc'_mk _ _).mp hne; omega
      have hc'_r_ne : ∀ j : Fin m, j.1 ≠ k → c' ⟨m + j.1, by omega⟩ = 0 := fun j hjk ↦
        not_not.mp fun hne ↦ by have := (hc'_mk _ _).mp hne; dsimp [k] at hjk; omega
      have huv_lt5 : ∀ j : Fin m, j.1 < 5 →
          (2 : F) * u j = c' ⟨j.1, by omega⟩ ∧ v j = u j := fun j hj5 ↦ by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright j
        have hr0 := hc'_r_ne j (by omega)
        rw [hr0, add_zero] at hu2; rw [hr0, sub_zero] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (hv2.trans hu2.symm)⟩
      have huv_k : (2 : F) * u ⟨k, hkm⟩ = c' ⟨m + k, by omega⟩ ∧
          v ⟨k, hkm⟩ = -u ⟨k, hkm⟩ := by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright ⟨k, hkm⟩
        dsimp only at hu2 hv2
        rw [hc'_l5 ⟨k, hkm⟩ hk5, zero_add] at hu2
        rw [hc'_l5 ⟨k, hkm⟩ hk5, zero_sub] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (by linear_combination hv2 + hu2)⟩
      have hu_supp : ∀ j : Fin m, u j ≠ 0 ↔ j.1 < 5 ∨ j.1 = k := fun j ↦ by
        rcases lt_or_ge j.1 5 with hj5 | hj5
        · rw [← mul_ne_zero_iff_right h2, mul_comm, (huv_lt5 j hj5).1, hc'_mk]
          exact ⟨fun _ ↦ Or.inl hj5, fun _ ↦ Or.inl hj5⟩
        · rcases eq_or_ne j.1 k with hjk | hjk
          · have hfin : j = ⟨k, hkm⟩ := Fin.ext hjk
            rw [hfin, ← mul_ne_zero_iff_right h2, mul_comm, huv_k.1, hc'_mk]
            dsimp [k]; omega
          · obtain ⟨hu2, -⟩ := plotkin_two_mul_uv hleft hright j
            rw [hc'_l5 j hj5, hc'_r_ne j hjk, add_zero] at hu2
            simp [(mul_eq_zero.mp hu2).resolve_left h2, show ¬ j.1 < 5 by omega, hjk]
      have hv_supp : ∀ j : Fin m, v j ≠ 0 ↔ j.1 < 5 ∨ j.1 = k := fun j ↦ by
        rcases lt_or_ge j.1 5 with hj5 | hj5
        · rw [(huv_lt5 j hj5).2, hu_supp]
        · rcases eq_or_ne j.1 k with hjk | hjk
          · have hfin : j = ⟨k, hkm⟩ := Fin.ext hjk
            rw [hfin, huv_k.2, neg_ne_zero, hu_supp]
          · obtain ⟨-, hv2⟩ := plotkin_two_mul_uv hleft hright j
            rw [hc'_l5 j hj5, hc'_r_ne j hjk, sub_zero] at hv2
            simp [(mul_eq_zero.mp hv2).resolve_left h2, show ¬ j.1 < 5 by omega, hjk]
      have hu0 : u ⟨0, by omega⟩ = 1 :=
        mul_left_cancel₀ h2
          (by rw [(huv_lt5 ⟨0, by omega⟩ (by dsimp only; omega)).1, hc'0, mul_one])
      have hu1_ne : u ⟨1, by omega⟩ ≠ 0 :=
        (hu_supp ⟨1, by omega⟩).mpr (Or.inl (by dsimp only; omega))
      obtain ⟨hu_1, hu_2, -⟩ := aeval_eq_zero_of_mem_constrThreeSubcodeOne hq_odd hξ hu
      obtain ⟨hv_1, hv_m1, -⟩ := aeval_eq_zero_of_mem_constrThreeSubcodeTwo hq_odd hξ hv
      rw [aeval_codewordToPoly_of_five_one_supp hk5 hkm hu_supp, hu0, map_one] at hu_1 hu_2
      rw [aeval_codewordToPoly_of_five_one_supp hk5 hkm hv_supp,
        (huv_lt5 ⟨0, by omega⟩ (by dsimp only; omega)).2,
        (huv_lt5 ⟨1, by omega⟩ (by dsimp only; omega)).2,
        (huv_lt5 ⟨2, by omega⟩ (by dsimp only; omega)).2,
        (huv_lt5 ⟨3, by omega⟩ (by dsimp only; omega)).2,
        (huv_lt5 ⟨4, by omega⟩ (by dsimp only; omega)).2,
        huv_k.2, hu0, map_one, map_neg] at hv_1 hv_m1
      exact constr3_five_one_outer_false hq_odd hq5 hξ (k := k) hk5 (by dsimp [k, m]; omega)
        hu1_ne (ε := -1) (Or.inr rfl)
        (by simpa only [one_pow, mul_one] using hu_1) hu_2
        (by linear_combination hv_1) (by linear_combination hv_m1)

end Papers.arxiv_2503_20137
