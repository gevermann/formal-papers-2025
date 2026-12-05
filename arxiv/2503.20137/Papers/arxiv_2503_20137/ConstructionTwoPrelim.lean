module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxing Qiu, Weijun Fang, "New
   constructions of MDS symbol-pair codes via simple-root cyclic codes", arXiv:2503.20137 (v1),
   https://arxiv.org/abs/2503.20137v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20137/README.md.
-/

public import Papers.arxiv_2503_20137.Defs
public import Papers.arxiv_2503_20137.RunClassification

import Mathlib.Tactic.LinearCombination

/-!
# Construction Two Setup: Primitive-Root Identities, Generator Polynomials, and Hamming Distance

Setup, primitive-root identities, generator polynomials `constrTwoAuxGenPoly` ($g'(x)$) and
`constrTwoGenPoly` ($g(x)$), codes `constrTwoAuxCode` and `constrTwoCode`, and Lemma 8 (minimum
Hamming distance `6` for `q = 3` and `4` for `q ≠ 3`) for Section 3.2 of Rongxing Qiu and Weijun
Fang, *"New constructions of MDS symbol-pair codes via simple-root cyclic codes"*
(`arXiv:2503.20137v1`).

## Main declarations

* `Papers.arxiv_2503_20137.card_ge_three_of_mod_four`,
  `Papers.arxiv_2503_20137.eight_le_len_of_mod_four`,
  `Papers.arxiv_2503_20137.neg_sq_pow_even`,
  `Papers.arxiv_2503_20137.neg_sq_pow_odd`,
  `Papers.arxiv_2503_20137.constr2_len_dvd_card_sq_sub_one`,
  `Papers.arxiv_2503_20137.constr2_pow_half_eq_neg_one`,
  `Papers.arxiv_2503_20137.constr2_pow_two_mul_card`,
  `Papers.arxiv_2503_20137.constr2_pow_four_mem_range_algebraMap`,
  `Papers.arxiv_2503_20137.constr2_pow_card_add_one_mem_range_algebraMap`,
  `Papers.arxiv_2503_20137.constr2_sq_notMem_range_algebraMap`,
  `Papers.arxiv_2503_20137.constr2_sq_pow_card_sq`.
* `Papers.arxiv_2503_20137.constrTwoAuxGenPoly`, `Papers.arxiv_2503_20137.constrTwoGenPoly`,
  `Papers.arxiv_2503_20137.constrTwoAuxCode`, `Papers.arxiv_2503_20137.constrTwoCode`.
* `Papers.arxiv_2503_20137.constr2_hammingDistance_eq_six`,
  `Papers.arxiv_2503_20137.constr2_hammingDistance_eq_four`.

## Source correspondence

* `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`, Section 3.2,
  lines `511–529`): setup and Lemma 8 (unlabelled).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20137


open Finset Polynomial

universe u

/-! ### 1. Arithmetic, primitive-root identities, generator polynomials, and codes -/

/-- When `q % 4 = 3`, `4 * q - 4 ≥ 3` (in fact `≥ 8`). -/
theorem card_ge_three_of_mod_four {F : Type*} [Fintype F] (hq : Fintype.card F % 4 = 3) :
    3 ≤ Fintype.card F := by omega

/-- When `q % 4 = 3`, code length `4 * q - 4` is at least `8`. -/
theorem eight_le_len_of_mod_four {F : Type*} [Fintype F] (hq : Fintype.card F % 4 = 3) :
    8 ≤ 4 * Fintype.card F - 4 := by omega

/-- `(2 : E) ≠ 0` when `Fintype.card F % 4 = 3`. -/
theorem two_ne_zero_ext {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq : Fintype.card F % 4 = 3) : (2 : E) ≠ 0 := by
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd_card (odd_card_of_mod_four_eq_three hq).1
  simpa only [map_ofNat] using
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h2F

/-- If `2 ≠ 0` in `E` and `a + b = 0` and `a - b = 0`, then `a = 0 ∧ b = 0`. -/
theorem even_odd_eq_zero {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) {a b : E}
    (hadd : a + b = 0) (hsub : a - b = 0) : a = 0 ∧ b = 0 :=
  ⟨mul_left_cancel₀ h2 (by linear_combination hadd + hsub),
    mul_left_cancel₀ h2 (by linear_combination hadd - hsub)⟩

/-- For even `k`, `(-(ξ ^ 2)) ^ k = ξ ^ (2 * k)`. -/
theorem neg_sq_pow_even {E : Type*} [Ring E] {k : ℕ} (hk : Even k) (ξ : E) :
    (-(ξ ^ 2)) ^ k = ξ ^ (2 * k) := by
  rw [neg_pow, hk.neg_one_pow, one_mul, ← pow_mul]

/-- For odd `k`, `(-(ξ ^ 2)) ^ k = -(ξ ^ (2 * k))`. -/
theorem neg_sq_pow_odd {E : Type*} [Ring E] {k : ℕ} (hk : Odd k) (ξ : E) :
    (-(ξ ^ 2)) ^ k = -(ξ ^ (2 * k)) := by
  rw [neg_pow, hk.neg_one_pow, neg_one_mul, ← pow_mul]

/-- If `n ∣ k` and `0 < k < 2 * n`, then `k = n`. -/
theorem eq_of_dvd_of_pos_of_lt_two_mul {n k : ℕ} (hk0 : 0 < k) (hkn : k < 2 * n)
    (hdvd : n ∣ k) : k = n := by
  obtain ⟨m, rfl⟩ := hdvd
  rcases m with _ | _ | m
  · simp at hk0
  · exact mul_one n
  · exfalso; nlinarith

/-- Cyclic codes are invariant under powers of `TauCeti.cyclicShiftEquiv`. -/
theorem cyclicShiftEquiv_pow_mem_of_isCyclicCode {F : Type*} [Semiring F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hcyc : TauCeti.IsCyclicCode C) (k : ℕ) {v : Fin n → F}
    (hv : v ∈ C) : ((TauCeti.cyclicShiftEquiv F n) ^ k) v ∈ C := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have heq : TauCeti.cyclicShiftEquiv F n (((TauCeti.cyclicShiftEquiv F n) ^ k) v) =
        TauCeti.cyclicShift F n (((TauCeti.cyclicShiftEquiv F n) ^ k) v) :=
      DFunLike.congr_fun (TauCeti.cyclicShift_def F n).symm _
    rw [heq]; exact TauCeti.isCyclicCode_iff.mp hcyc _ ih

/-- Scale a `IsTwoRunForm` codeword in a linear code so coordinate `0` equals `1`. -/
theorem scale_twoRunForm {F : Type*} [Field F] {n a r b : ℕ} (ha : 1 ≤ a)
    {C : TauCeti.LinearCode F (Fin n)} {c : Fin n → F} (hc : c ∈ C) (hrun : IsTwoRunForm a r b c) :
    ∃ u ∈ C, IsTwoRunForm a r b u ∧ u ⟨0, by have := hrun.le; omega⟩ = 1 := by
  have hn0 : 0 < n := by have := hrun.le; omega
  have hc0 : c ⟨0, hn0⟩ ≠ 0 := (hrun.ne_zero_iff ⟨0, hn0⟩).mpr (Or.inl ha)
  exact ⟨(c ⟨0, hn0⟩)⁻¹ • c, C.smul_mem _ hc, hrun.smul_of_ne_zero (inv_ne_zero hc0),
    by simp [inv_mul_cancel₀ hc0]⟩

/-- Scale a `IsThreeRunForm` codeword in a linear code so coordinate `0` equals `1`. -/
theorem scale_threeRunForm {F : Type*} [Field F] {n a r b s d : ℕ} (ha : 1 ≤ a)
    {C : TauCeti.LinearCode F (Fin n)} {c : Fin n → F} (hc : c ∈ C)
    (hrun : IsThreeRunForm a r b s d c) :
    ∃ u ∈ C, IsThreeRunForm a r b s d u ∧ u ⟨0, by have := hrun.le; omega⟩ = 1 := by
  have hn0 : 0 < n := by have := hrun.le; omega
  have hc0 : c ⟨0, hn0⟩ ≠ 0 := (hrun.ne_zero_iff ⟨0, hn0⟩).mpr (Or.inl ha)
  exact ⟨(c ⟨0, hn0⟩)⁻¹ • c, C.smul_mem _ hc, hrun.smul_of_ne_zero (inv_ne_zero hc0),
    by simp [inv_mul_cancel₀ hc0]⟩

/-- Construct a sparse nonzero codeword of exact Hamming weight `T.card` from a polynomial `P`
supported on `T` divisible by `g`. -/
theorem polyToCodeword_sparse {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (hn : 0 < n) (T : Finset (Fin n)) (hT : T.Nonempty) (f : Fin n → F) (hf : ∀ i ∈ T, f i ≠ 0)
    {g P : F[X]} (hg : g ∣ P) (hP : P = ∑ i ∈ T, C (f i) * X ^ i.1) :
    ∃ w ∈ TauCeti.cyclicCodeOfGenPoly n g, w ≠ 0 ∧ hammingNorm w = T.card := by
  have hcoeff : ∀ k : ℕ, P.coeff k = ∑ i ∈ T, if k = i.1 then f i else 0 := fun k ↦ by
    rw [hP]
    change (Polynomial.lcoeff F k) (∑ i ∈ T, C (f i) * X ^ i.1) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hcoeff_fin : ∀ i : Fin n, P.coeff i.1 = if i ∈ T then f i else 0 := fun i ↦ by
    rw [hcoeff i.1]
    split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        split_ifs with hv
        · exact absurd (Fin.ext hv.symm) hji
        · rfl
      · intro hni; exact absurd hi hni
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      split_ifs with hv
      · exact absurd (Fin.ext hv ▸ hj) hi
      · rfl
  have hdeg_lt : P.degree < (n : WithBot ℕ) := by
    by_cases hP0 : P = 0
    · rw [hP0, degree_zero]; exact WithBot.bot_lt_coe n
    · have hle : P.natDegree ≤ n - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hcoeff k]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hv
        · have := i.2; omega
        · rfl
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
  let w : Fin n → F := TauCeti.polyToCodeword n P
  obtain ⟨i₀, hi₀⟩ := hT
  have hw_ne : w ≠ 0 := fun h0 ↦ hf i₀ hi₀ (by
    have h := congrFun h0 i₀
    dsimp only [w] at h
    rw [TauCeti.polyToCodeword_apply, hcoeff_fin i₀] at h
    split_ifs at h
    exact h)
  have hsupp : (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0) = T := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w,
      TauCeti.polyToCodeword_apply, hcoeff_fin i]
    refine ⟨fun h ↦ ?_, fun hi ↦ ?_⟩
    · split_ifs at h with hi; exacts [hi, absurd rfl h]
    · split_ifs; exact hf i hi
  exact ⟨w, TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg_lt hg, hw_ne,
    by rw [hammingNorm, hsupp]⟩

/-- Whenever `Fintype.card F % 4 = 3`, `4 * Fintype.card F - 4` divides `Fintype.card F ^ 2 - 1`. -/
theorem constr2_len_dvd_card_sq_sub_one {F : Type*} [Fintype F]
    (hq : Fintype.card F % 4 = 3) :
    4 * Fintype.card F - 4 ∣ Fintype.card F ^ 2 - 1 := by
  set q := Fintype.card F
  have hq3 : 3 ≤ q := by omega
  let m : ℕ := (q + 1) / 4
  have hm : 4 * m = q + 1 := by omega
  refine ⟨m, ?_⟩
  zify [show 1 ≤ q ^ 2 by nlinarith, show 4 ≤ 4 * q by omega] at hm ⊢
  linear_combination ((q : ℤ) - 1) * hm.symm

/-- For `Fintype.card F % 4 = 3` and `IsPrimitiveRoot ξ (4 * Fintype.card F - 4)`,
`ξ ^ (2 * Fintype.card F - 2) = -1`. -/
theorem constr2_pow_half_eq_neg_one {F E : Type*} [Fintype F] [Field E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    ξ ^ (2 * Fintype.card F - 2) = -1 := by
  have hsq : (ξ ^ (2 * Fintype.card F - 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (2 * Fintype.card F - 2) * 2 = 4 * Fintype.card F - 4 by omega]
    exact hξ.pow_eq_one
  exact (sq_eq_one_iff.mp hsq).resolve_left
    (hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega))

/-- For `Fintype.card F % 4 = 3` and `IsPrimitiveRoot ξ (4 * Fintype.card F - 4)`,
`ξ ^ (2 * Fintype.card F) = -(ξ ^ 2)`. -/
theorem constr2_pow_two_mul_card {F E : Type*} [Fintype F] [Field E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    ξ ^ (2 * Fintype.card F) = -(ξ ^ 2) := by
  rw [show 2 * Fintype.card F = (2 * Fintype.card F - 2) + 2 by omega, pow_add,
    constr2_pow_half_eq_neg_one hq hξ, neg_one_mul]

/-- For `Fintype.card F % 4 = 3` and `IsPrimitiveRoot ξ (4 * Fintype.card F - 4)`,
`(ξ ^ 4) ^ Fintype.card F = ξ ^ 4`. -/
theorem constr2_pow_four_pow_card {F E : Type*} [Fintype F] [CommMonoid E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (ξ ^ 4) ^ Fintype.card F = ξ ^ 4 := by
  rw [← pow_mul, show 4 * Fintype.card F = (4 * Fintype.card F - 4) + 4 by omega, pow_add,
    hξ.pow_eq_one, one_mul]

/-- `ξ ^ 4` belongs to `Set.range (algebraMap F E)`. -/
theorem constr2_pow_four_mem_range_algebraMap {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    ξ ^ 4 ∈ Set.range (algebraMap F E) :=
  (mem_range_algebraMap_iff_pow_card _).mpr (constr2_pow_four_pow_card hq hξ)

/-- `(ξ ^ (Fintype.card F + 1)) ^ Fintype.card F = ξ ^ (Fintype.card F + 1)`. -/
theorem constr2_pow_card_add_one_pow_card {F E : Type*} [Fintype F] [CommMonoid E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (ξ ^ (Fintype.card F + 1)) ^ Fintype.card F = ξ ^ (Fintype.card F + 1) := by
  obtain ⟨m, hm⟩ := constr2_len_dvd_card_sq_sub_one hq
  have hq3 : 3 ≤ Fintype.card F := card_ge_three_of_mod_four hq
  have hsplit : (Fintype.card F + 1) * Fintype.card F =
      (Fintype.card F ^ 2 - 1) + (Fintype.card F + 1) := by
    zify [show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
  rw [← pow_mul, hsplit, pow_add, hm, pow_mul, hξ.pow_eq_one, one_pow, one_mul]

/-- `ξ ^ (Fintype.card F + 1)` belongs to `Set.range (algebraMap F E)`. -/
theorem constr2_pow_card_add_one_mem_range_algebraMap {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    ξ ^ (Fintype.card F + 1) ∈ Set.range (algebraMap F E) :=
  (mem_range_algebraMap_iff_pow_card _).mpr (constr2_pow_card_add_one_pow_card hq hξ)

/-- `(ξ ^ 2) ^ Fintype.card F ≠ ξ ^ 2`. -/
theorem constr2_sq_pow_card_ne {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (ξ ^ 2) ^ Fintype.card F ≠ ξ ^ 2 := by
  rw [← pow_mul, constr2_pow_two_mul_card hq hξ]
  intro heq
  have h0 : (2 : E) * ξ ^ 2 = 0 := by linear_combination -heq
  exact mul_ne_zero (two_ne_zero_ext hq)
    (pow_ne_zero 2 (hξ.ne_zero (by have := eight_le_len_of_mod_four hq; omega))) h0

/-- `ξ ^ 2` does not lie in `Set.range (algebraMap F E)`. -/
theorem constr2_sq_notMem_range_algebraMap {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    ξ ^ 2 ∉ Set.range (algebraMap F E) :=
  (mem_range_algebraMap_iff_pow_card _).not.mpr (constr2_sq_pow_card_ne hq hξ)

/-- `ξ ^ (Fintype.card F ^ 2) = ξ`. -/
theorem constr2_pow_card_sq {F E : Type*} [Fintype F] [CommMonoid E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    ξ ^ (Fintype.card F ^ 2) = ξ := by
  obtain ⟨m, hm⟩ := constr2_len_dvd_card_sq_sub_one hq
  have hq3 : 3 ≤ Fintype.card F := card_ge_three_of_mod_four hq
  have hsplit : Fintype.card F ^ 2 = (Fintype.card F ^ 2 - 1) + 1 := by
    have : 1 ≤ Fintype.card F ^ 2 := by nlinarith
    omega
  rw [hsplit, pow_add, pow_one, hm, pow_mul, hξ.pow_eq_one, one_pow, one_mul]

/-- `(ξ ^ 2) ^ (Fintype.card F ^ 2) = ξ ^ 2`. -/
theorem constr2_sq_pow_card_sq {F E : Type*} [Fintype F] [CommMonoid E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (ξ ^ 2) ^ (Fintype.card F ^ 2) = ξ ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul, constr2_pow_card_sq hq hξ]

/-- Auxiliary degree-`5` generator polynomial
$g'(x) = (x - 1)(x - \xi)(x - \xi^q)(x - \xi^2)(x - \xi^{2q})$ in `F[X]`. -/
noncomputable def constrTwoAuxGenPoly (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) : F[X] :=
  (X - 1) * quadConjFactorOverBase F (constr2_pow_card_sq hq hξ) *
    quadConjFactorOverBase F (constr2_sq_pow_card_sq hq hξ)

/-- Degree-`6` generator polynomial $g(x) = (x + 1) g'(x)$ in `F[X]` for Construction Two. -/
noncomputable def constrTwoGenPoly (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) : F[X] :=
  (X + 1) * constrTwoAuxGenPoly F hq hξ

/-- Auxiliary cyclic code $\mathcal{C}' = \langle g'(x) \rangle$ of length
`4 * Fintype.card F - 4`. -/
noncomputable def constrTwoAuxCode (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    TauCeti.LinearCode F (Fin (4 * Fintype.card F - 4)) :=
  TauCeti.cyclicCodeOfGenPoly (4 * Fintype.card F - 4) (constrTwoAuxGenPoly F hq hξ)

/-- Main cyclic code $\mathcal{C} = \langle g(x) \rangle$ of length `4 * Fintype.card F - 4` for
Construction Two. -/
noncomputable def constrTwoCode (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    TauCeti.LinearCode F (Fin (4 * Fintype.card F - 4)) :=
  TauCeti.cyclicCodeOfGenPoly (4 * Fintype.card F - 4) (constrTwoGenPoly F hq hξ)

section GenPolyAndCodeAPI

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Definitional expansion of `constrTwoAuxGenPoly`. -/
theorem constrTwoAuxGenPoly_def (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoAuxGenPoly F hq hξ =
      (X - 1) * quadConjFactorOverBase F (constr2_pow_card_sq hq hξ) *
        quadConjFactorOverBase F (constr2_sq_pow_card_sq hq hξ) := by rfl

/-- Definitional expansion of `constrTwoGenPoly`. -/
theorem constrTwoGenPoly_def (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoGenPoly F hq hξ = (X + 1) * constrTwoAuxGenPoly F hq hξ := by rfl

/-- `constrTwoAuxGenPoly` divides `constrTwoGenPoly`. -/
theorem constrTwoAuxGenPoly_dvd_constrTwoGenPoly (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoAuxGenPoly F hq hξ ∣ constrTwoGenPoly F hq hξ := dvd_mul_left _ _

@[simp]
theorem map_constrTwoAuxGenPoly (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (constrTwoAuxGenPoly F hq hξ).map (algebraMap F E) =
      (X - 1) * (X - C ξ) * (X - C (ξ ^ Fintype.card F)) * (X - C (ξ ^ 2)) *
        (X - C (ξ ^ (2 * Fintype.card F))) := by
  rw [constrTwoAuxGenPoly_def, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one, map_quadConjFactorOverBase, map_quadConjFactorOverBase,
    ← pow_mul]
  ring

@[simp]
theorem map_constrTwoGenPoly (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (constrTwoGenPoly F hq hξ).map (algebraMap F E) =
      (X - 1) * (X + 1) * (X - C ξ) * (X - C (ξ ^ Fintype.card F)) * (X - C (ξ ^ 2)) *
        (X - C (ξ ^ (2 * Fintype.card F))) := by
  rw [constrTwoGenPoly_def, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one, map_constrTwoAuxGenPoly]
  ring

@[simp]
theorem monic_constrTwoAuxGenPoly (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (constrTwoAuxGenPoly F hq hξ).Monic := by
  rw [constrTwoAuxGenPoly_def, ← C_1]
  exact ((monic_X_sub_C 1).mul (monic_quadConjFactorOverBase _)).mul
    (monic_quadConjFactorOverBase _)

@[simp]
theorem natDegree_constrTwoAuxGenPoly (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (constrTwoAuxGenPoly F hq hξ).natDegree = 5 := by
  rw [constrTwoAuxGenPoly_def, ← C_1,
    ((monic_X_sub_C (1 : F)).mul (monic_quadConjFactorOverBase _)).natDegree_mul
      (monic_quadConjFactorOverBase _),
    (monic_X_sub_C (1 : F)).natDegree_mul (monic_quadConjFactorOverBase _),
    natDegree_X_sub_C, natDegree_quadConjFactorOverBase, natDegree_quadConjFactorOverBase]

@[simp]
theorem aeval_constrTwoAuxGenPoly_eq_zero_iff (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) (x : E) :
    aeval x (constrTwoAuxGenPoly F hq hξ) = 0 ↔
      x = 1 ∨ x = ξ ∨ x = ξ ^ Fintype.card F ∨ x = ξ ^ 2 ∨ x = ξ ^ (2 * Fintype.card F) := by
  rw [← eval_map_algebraMap, map_constrTwoAuxGenPoly]
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, mul_eq_zero, sub_eq_zero]
  tauto

@[simp]
theorem monic_constrTwoGenPoly (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (constrTwoGenPoly F hq hξ).Monic := by
  rw [constrTwoGenPoly_def, show (X + 1 : F[X]) = X - C (-1) by rw [map_neg, C_1, sub_neg_eq_add]]
  exact (monic_X_sub_C (-1)).mul (monic_constrTwoAuxGenPoly hq hξ)

@[simp]
theorem natDegree_constrTwoGenPoly (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    (constrTwoGenPoly F hq hξ).natDegree = 6 := by
  have hX : (X + 1 : F[X]) = X - C (-1) := by rw [map_neg, C_1, sub_neg_eq_add]
  rw [constrTwoGenPoly_def, hX,
    (monic_X_sub_C (-1 : F)).natDegree_mul (monic_constrTwoAuxGenPoly hq hξ),
    natDegree_X_sub_C, natDegree_constrTwoAuxGenPoly]

@[simp]
theorem aeval_constrTwoGenPoly_eq_zero_iff (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) (x : E) :
    aeval x (constrTwoGenPoly F hq hξ) = 0 ↔
      x = 1 ∨ x = -1 ∨ x = ξ ∨ x = ξ ^ Fintype.card F ∨ x = ξ ^ 2 ∨
        x = ξ ^ (2 * Fintype.card F) := by
  rw [constrTwoGenPoly_def, map_mul, map_add, aeval_X, map_one, mul_eq_zero,
    add_eq_zero_iff_eq_neg, aeval_constrTwoAuxGenPoly_eq_zero_iff]
  tauto

private lemma constrTwoGenPoly_dvd_of_aeval_eq_zero (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) {P : F[X]}
    (h0 : ∀ k ∈ ({0, 1, 2, Fintype.card F, 2 * Fintype.card F - 2, 2 * Fintype.card F} :
        Set ℕ), aeval (ξ ^ k) P = 0) :
    constrTwoGenPoly F hq hξ ∣ P := by
  classical
  apply (Polynomial.map_dvd_map' (algebraMap F E)).mp
  have hq3 : 3 ≤ Fintype.card F := card_ge_three_of_mod_four hq
  let S : Finset ℕ := {0, 1, 2, Fintype.card F, 2 * Fintype.card F - 2, 2 * Fintype.card F}
  have hinj : Set.InjOn (fun k : ℕ ↦ ξ ^ k) (S : Set ℕ) := by
    intro a ha b hb hab
    simp only [S, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have ha_lt : a < 4 * Fintype.card F - 4 := by
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hb_lt : b < 4 * Fintype.card F - 4 := by
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact hξ.pow_inj ha_lt hb_lt hab
  have hmap : (constrTwoGenPoly F hq hξ).map (algebraMap F E) =
      ∏ r ∈ S.image (fun k : ℕ ↦ ξ ^ k), (X - C r) := by
    rw [Finset.prod_image hinj]; simp only [S]
    rw [prod_insert (by simp; omega), prod_insert (by simp; omega),
      prod_insert (by simp; omega), prod_insert (by simp; omega),
      prod_insert (by simp; omega), prod_singleton,
      pow_zero, pow_one, constr2_pow_half_eq_neg_one hq hξ, map_neg, C_1, sub_neg_eq_add,
      map_constrTwoGenPoly]
    ring
  rw [hmap]
  refine Finset.prod_dvd_of_coprime (fun r₁ _ r₂ _ hne ↦ ?_) fun r hr ↦ ?_
  · have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨C (r₂ - r₁)⁻¹, -C (r₂ - r₁)⁻¹, ?_⟩
    have hid : C (r₂ - r₁)⁻¹ * (X - C r₁) + -C (r₂ - r₁)⁻¹ * (X - C r₂) =
        C ((r₂ - r₁)⁻¹ * (r₂ - r₁)) := by rw [C_mul, C_sub]; ring
    rw [hid, inv_mul_cancel₀ hsub, C_1]
  · rw [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap]
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    exact h0 k (by simpa only [S, coe_insert, coe_singleton] using Finset.mem_coe.mpr hk)

/-- `constrTwoGenPoly F hq hξ` divides `X ^ (4 * Fintype.card F - 4) - 1`. -/
theorem dvd_constrTwoGenPoly (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoGenPoly F hq hξ ∣ X ^ (4 * Fintype.card F - 4) - 1 :=
  constrTwoGenPoly_dvd_of_aeval_eq_zero hq hξ fun _ _ ↦ by
    rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow,
      sub_self]

/-- `constrTwoAuxGenPoly F hq hξ` divides `X ^ (4 * Fintype.card F - 4) - 1`. -/
theorem dvd_constrTwoAuxGenPoly (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoAuxGenPoly F hq hξ ∣ X ^ (4 * Fintype.card F - 4) - 1 :=
  (constrTwoAuxGenPoly_dvd_constrTwoGenPoly hq hξ).trans (dvd_constrTwoGenPoly hq hξ)

/-- Definitional expansion of `constrTwoAuxCode`. -/
theorem constrTwoAuxCode_def (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoAuxCode F hq hξ =
      TauCeti.cyclicCodeOfGenPoly (4 * Fintype.card F - 4) (constrTwoAuxGenPoly F hq hξ) := by rfl

/-- Definitional expansion of `constrTwoCode`. -/
theorem constrTwoCode_def (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoCode F hq hξ =
      TauCeti.cyclicCodeOfGenPoly (4 * Fintype.card F - 4) (constrTwoGenPoly F hq hξ) := by rfl

@[simp]
theorem mem_constrTwoAuxCode (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4))
    {v : Fin (4 * Fintype.card F - 4) → F} :
    v ∈ constrTwoAuxCode F hq hξ ↔ constrTwoAuxGenPoly F hq hξ ∣ TauCeti.codewordToPoly v := by
  rw [constrTwoAuxCode_def, TauCeti.mem_cyclicCodeOfGenPoly]

@[simp]
theorem mem_constrTwoCode (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4))
    {v : Fin (4 * Fintype.card F - 4) → F} :
    v ∈ constrTwoCode F hq hξ ↔ constrTwoGenPoly F hq hξ ∣ TauCeti.codewordToPoly v := by
  rw [constrTwoCode_def, TauCeti.mem_cyclicCodeOfGenPoly]

/-- `constrTwoCode` is a subcode of `constrTwoAuxCode`. -/
theorem constrTwoCode_le_constrTwoAuxCode (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoCode F hq hξ ≤ constrTwoAuxCode F hq hξ := by
  rw [constrTwoCode_def, constrTwoAuxCode_def]
  exact TauCeti.cyclicCodeOfGenPoly_antitone (constrTwoAuxGenPoly_dvd_constrTwoGenPoly hq hξ)

/-- `constrTwoAuxCode` is a cyclic code. -/
theorem isCyclicCode_constrTwoAuxCode (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    TauCeti.IsCyclicCode (constrTwoAuxCode F hq hξ) := by
  have hne : NeZero (4 * Fintype.card F - 4) := ⟨by have := eight_le_len_of_mod_four hq; omega⟩
  rw [constrTwoAuxCode_def]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (dvd_constrTwoAuxGenPoly hq hξ)

/-- `constrTwoCode` is a cyclic code. -/
theorem isCyclicCode_constrTwoCode (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    TauCeti.IsCyclicCode (constrTwoCode F hq hξ) := by
  have hne : NeZero (4 * Fintype.card F - 4) := ⟨by have := eight_le_len_of_mod_four hq; omega⟩
  rw [constrTwoCode_def]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (dvd_constrTwoGenPoly hq hξ)

@[simp]
theorem finrank_constrTwoAuxCode (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    Module.finrank F (constrTwoAuxCode F hq hξ) = 4 * Fintype.card F - 9 := by
  have hne : NeZero (4 * Fintype.card F - 4) := ⟨by have := eight_le_len_of_mod_four hq; omega⟩
  rw [constrTwoAuxCode_def, TauCeti.finrank_cyclicCodeOfGenPoly (dvd_constrTwoAuxGenPoly hq hξ),
    natDegree_constrTwoAuxGenPoly]
  omega

@[simp]
theorem finrank_constrTwoCode (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    Module.finrank F (constrTwoCode F hq hξ) = 4 * Fintype.card F - 10 := by
  have hne : NeZero (4 * Fintype.card F - 4) := ⟨by have := eight_le_len_of_mod_four hq; omega⟩
  rw [constrTwoCode_def, TauCeti.finrank_cyclicCodeOfGenPoly (dvd_constrTwoGenPoly hq hξ),
    natDegree_constrTwoGenPoly]
  omega

/-- `constrTwoAuxCode` is nonzero (`≠ ⊥`). -/
theorem constrTwoAuxCode_ne_bot (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoAuxCode F hq hξ ≠ ⊥ := fun hbot ↦ by
  have hdim := finrank_constrTwoAuxCode hq hξ
  rw [hbot, finrank_bot] at hdim; omega

/-- `constrTwoCode` is nonzero (`≠ ⊥`). -/
theorem constrTwoCode_ne_bot (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    constrTwoCode F hq hξ ≠ ⊥ := fun hbot ↦ by
  have hdim := finrank_constrTwoCode hq hξ
  rw [hbot, finrank_bot] at hdim; omega

/-- Any codeword in `constrTwoAuxCode` vanishes at `1, ξ, ξ^q, ξ^2, -ξ^2`. -/
theorem aeval_codeword_aux_eq_zero (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4))
    {c : Fin (4 * Fintype.card F - 4) → F} (hc : c ∈ constrTwoAuxCode F hq hξ) {x : E}
    (hx : x = 1 ∨ x = ξ ∨ x = ξ ^ Fintype.card F ∨ x = ξ ^ 2 ∨ x = -(ξ ^ 2)) :
    aeval x (TauCeti.codewordToPoly c) = 0 := by
  obtain ⟨p, hp⟩ := (mem_constrTwoAuxCode hq hξ).mp hc
  have hroot : aeval x (constrTwoAuxGenPoly F hq hξ) = 0 := by
    rwa [aeval_constrTwoAuxGenPoly_eq_zero_iff, constr2_pow_two_mul_card hq hξ]
  rw [hp, map_mul, hroot, zero_mul]

/-- Any codeword in `constrTwoCode` vanishes at `1, -1, ξ, ξ^q, ξ^2, -ξ^2`. -/
theorem aeval_codeword_main_eq_zero (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4))
    {c : Fin (4 * Fintype.card F - 4) → F} (hc : c ∈ constrTwoCode F hq hξ) {x : E}
    (hx : x = 1 ∨ x = -1 ∨ x = ξ ∨ x = ξ ^ Fintype.card F ∨ x = ξ ^ 2 ∨ x = -(ξ ^ 2)) :
    aeval x (TauCeti.codewordToPoly c) = 0 := by
  obtain ⟨p, hp⟩ := (mem_constrTwoCode hq hξ).mp hc
  have hroot : aeval x (constrTwoGenPoly F hq hξ) = 0 := by
    rwa [aeval_constrTwoGenPoly_eq_zero_iff, constr2_pow_two_mul_card hq hξ]
  rw [hp, map_mul, hroot, zero_mul]

end GenPolyAndCodeAPI

/-! ### 2. Minimum Hamming distance of `constrTwoCode` (Lemma 8) -/

/-- Explicit expanded polynomials `g'` and `g` when `Fintype.card F = 3`. -/
theorem card_three_genPoly_forms {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) (hq3 : Fintype.card F = 3) :
    ∃ a : F, (a = 1 ∨ a = -1) ∧
      constrTwoAuxGenPoly F hq hξ =
        X ^ 5 - C (a + 1) * X ^ 4 + C a * X ^ 3 - C a * X ^ 2 + C (a - 1) * X + 1 ∧
      constrTwoGenPoly F hq hξ =
        X ^ 6 - C a * X ^ 5 - X ^ 4 - X ^ 2 + C a * X + 1 := by
  have hξ4 : ξ ^ 4 = -1 := by simpa [hq3] using constr2_pow_half_eq_neg_one hq hξ
  have hξ6 : ξ ^ 6 = -(ξ ^ 2) := by simpa [hq3] using constr2_pow_two_mul_card hq hξ
  obtain ⟨a, ha⟩ :=
    (mem_range_algebraMap_iff_pow_card (ξ + ξ ^ Fintype.card F)).mpr
      (add_pow_card_eq_self (constr2_pow_card_sq hq hξ))
  rw [hq3] at ha
  have hchar3E : (3 : E) = 0 := by
    have hc := FiniteField.cast_card_eq_zero (K := F)
    rw [hq3, Nat.cast_ofNat] at hc
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap F E) hc
  have ha_sq : a ^ 2 = 1 := (algebraMap F E).injective (by
    rw [map_pow, map_one, ha, show (ξ + ξ ^ 3) ^ 2 = ξ ^ 2 + 2 * ξ ^ 4 + ξ ^ 6 by ring, hξ4, hξ6]
    linear_combination -hchar3E)
  have haux : constrTwoAuxGenPoly F hq hξ =
      X ^ 5 - C (a + 1) * X ^ 4 + C a * X ^ 3 - C a * X ^ 2 + C (a - 1) * X + 1 := by
    apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
    rw [map_constrTwoAuxGenPoly, hq3, show 2 * 3 = 6 by rfl]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, ha, C_add, C_sub, C_1]
    have hq1 : (X - C ξ) * (X - C (ξ ^ 3)) = X ^ 2 - (C ξ + C (ξ ^ 3)) * X - 1 := by
      have hmul : C ξ * C (ξ ^ 3) = (-1 : E[X]) := by
        rw [← C_mul, ← pow_succ', show 3 + 1 = 4 by rfl, hξ4, map_neg, C_1]
      linear_combination hmul
    have hq2 : (X - C (ξ ^ 2)) * (X - C (ξ ^ 6)) = X ^ 2 + 1 := by
      rw [hξ6, map_neg]
      have hmul : C (ξ ^ 2) * C (ξ ^ 2) = (-1 : E[X]) := by
        rw [← C_mul, ← pow_add, show 2 + 2 = 4 by rfl, hξ4, map_neg, C_1]
      linear_combination -hmul
    calc (X - 1) * (X - C ξ) * (X - C (ξ ^ 3)) * (X - C (ξ ^ 2)) * (X - C (ξ ^ 6))
        = (X - 1) * ((X - C ξ) * (X - C (ξ ^ 3))) * ((X - C (ξ ^ 2)) * (X - C (ξ ^ 6))) := by
          ring
      _ = (X - 1) * (X ^ 2 - (C ξ + C (ξ ^ 3)) * X - 1) * (X ^ 2 + 1) := by rw [hq1, hq2]
      _ = X ^ 5 - (C ξ + C (ξ ^ 3) + 1) * X ^ 4 + (C ξ + C (ξ ^ 3)) * X ^ 3 -
            (C ξ + C (ξ ^ 3)) * X ^ 2 + (C ξ + C (ξ ^ 3) - 1) * X + 1 := by ring
  refine ⟨a, sq_eq_one_iff.mp ha_sq, haux, ?_⟩
  rw [constrTwoGenPoly_def, haux, C_add, C_sub, C_1]; ring

/-- When `Fintype.card F = 3` (`n = 8`), `constrTwoCode F hq hξ` has minimum Hamming distance
`6`. -/
theorem constr2_hammingDistance_eq_six {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) (hq3 : Fintype.card F = 3) :
    (constrTwoCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)).hammingMinDist = 6 := by
  have hn8 : 4 * Fintype.card F - 4 = 8 := by omega
  have hne_n : NeZero (4 * Fintype.card F - 4) := ⟨by omega⟩
  have hne_bot := constrTwoCode_ne_bot hq hξ
  have hge6 :
      6 ≤ (constrTwoCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)).hammingMinDist := by
    rw [constrTwoCode_def]
    refine TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero hξ (b := 0)
      (by omega : 2 ≤ 6) (by rwa [← constrTwoCode_def]) fun j hj ↦ ?_
    rw [zero_add, aeval_constrTwoGenPoly_eq_zero_iff]
    have hj5 : j < 5 := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (pow_zero ξ)
    · exact Or.inr (Or.inr (Or.inl (pow_one ξ)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [hq3]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl (by simpa [hq3] using constr2_pow_half_eq_neg_one hq hξ))
  obtain ⟨a, ha_pm, -, hg_eq⟩ := card_three_genPoly_forms hq hξ hq3
  have ha0 : a ≠ 0 := by rcases ha_pm with rfl | rfl <;> simp
  let T : Finset (Fin (4 * Fintype.card F - 4)) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩}
  let f : Fin (4 * Fintype.card F - 4) → F := fun i ↦
    if i.1 = 0 then 1 else if i.1 = 1 then a else if i.1 = 2 then -1 else
      if i.1 = 4 then -1 else if i.1 = 5 then -a else 1
  have hT_card : T.card = 6 := by
    simp only [T]
    rw [card_insert_of_notMem (by simp [Fin.ext_iff]),
      card_insert_of_notMem (by simp [Fin.ext_iff]),
      card_insert_of_notMem (by simp [Fin.ext_iff]),
      card_insert_of_notMem (by simp [Fin.ext_iff]),
      card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]
  obtain ⟨w, hw_mem, hw_ne, hw_wt⟩ :=
    polyToCodeword_sparse (by omega) T ⟨⟨0, by omega⟩, by simp [T]⟩ f (fun i hi ↦ by
      simp only [T, mem_insert, mem_singleton, Fin.ext_iff] at hi
      dsimp only [f]
      rcases hi with h | h | h | h | h | h <;> simp only [h] <;> split_ifs <;>
        first | omega | exact one_ne_zero | exact neg_ne_zero.mpr one_ne_zero |
          exact neg_ne_zero.mpr ha0)
    (dvd_refl (constrTwoGenPoly F hq hξ)) (by
      simp only [T]
      rw [sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
        sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
        sum_insert (by simp [Fin.ext_iff]), sum_singleton, hg_eq]
      dsimp only [f]
      simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 0 by decide,
        show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 4 by decide,
        show (6 : ℕ) ≠ 5 by decide, map_neg, C_1, pow_zero, pow_one, mul_one]
      ring)
  rw [← constrTwoCode_def hq hξ] at hw_mem
  exact le_antisymm
    ((Set.hammingMinDist_le_hammingNorm (constrTwoCode F hq hξ).zero_mem hw_mem hw_ne).trans
      (hw_wt.trans hT_card).le) hge6

/-- BCH lower bound `4 ≤ d_H(C')` on `constrTwoAuxCode`. -/
theorem bch_four_le_auxCode {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    4 ≤ (constrTwoAuxCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)).hammingMinDist := by
  have hne_n : NeZero (4 * Fintype.card F - 4) := ⟨by have := eight_le_len_of_mod_four hq; omega⟩
  rw [constrTwoAuxCode_def]
  refine TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero hξ (b := 0)
    (by omega : 2 ≤ 4) (by rw [← constrTwoAuxCode_def]; exact constrTwoAuxCode_ne_bot hq hξ)
    fun j hj ↦ ?_
  rw [zero_add, aeval_constrTwoAuxGenPoly_eq_zero_iff]
  have hj3 : j < 3 := Finset.mem_range.mp hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · exact Or.inl (pow_zero ξ)
  · exact Or.inr (Or.inl (pow_one ξ))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- Explicit Hamming-weight-`4` codeword in `constrTwoCode` when `q ≠ 3`. -/
theorem exists_weight_four_codeword_of_ne_three {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) (hq3 : Fintype.card F ≠ 3) :
    ∃ w ∈ constrTwoCode F hq hξ, w ≠ 0 ∧ hammingNorm w = 4 := by
  have hq7 : 7 ≤ Fintype.card F := (odd_card_of_mod_four_eq_three hq).2.resolve_left hq3
  obtain ⟨a, ha⟩ := constr2_pow_card_add_one_mem_range_algebraMap hq hξ
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
  have ha0 : a ≠ 0 := fun h0 ↦ pow_ne_zero (Fintype.card F + 1) hξ0
    (by rw [h0, map_zero] at ha; exact ha.symm)
  let P : F[X] :=
    (X ^ (2 * Fintype.card F - 2) - 1) * (C a * X ^ (Fintype.card F - 3) + 1)
  have hdvd : constrTwoGenPoly F hq hξ ∣ P := by
    refine constrTwoGenPoly_dvd_of_aeval_eq_zero hq hξ fun k hk ↦ ?_
    dsimp only [P]
    rw [map_mul, map_sub, map_add, map_mul, map_pow, map_pow, aeval_X, aeval_C, map_one, ha]
    have heven : Even (2 * Fintype.card F - 2) := ⟨Fintype.card F - 1, by omega⟩
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [pow_zero, one_pow, sub_self, zero_mul]
    · rw [pow_one, ← pow_add,
        show (Fintype.card F + 1) + (Fintype.card F - 3) = 2 * Fintype.card F - 2 by omega,
        constr2_pow_half_eq_neg_one hq hξ, neg_add_cancel, mul_zero]
    · rw [← pow_mul, show 2 * (2 * Fintype.card F - 2) = 4 * Fintype.card F - 4 by omega,
        hξ.pow_eq_one, sub_self, zero_mul]
    · let t : ℕ := (Fintype.card F - 3) / 4
      have hexp : (Fintype.card F + 1) + Fintype.card F * (Fintype.card F - 3) =
          (4 * Fintype.card F - 4) * t + (2 * Fintype.card F - 2) := by
        have ht : 4 * t = Fintype.card F - 3 := by omega
        zify [show 3 ≤ Fintype.card F by omega, show 4 ≤ 4 * Fintype.card F by omega,
          show 2 ≤ 2 * Fintype.card F by omega] at ht ⊢
        linear_combination ((Fintype.card F : ℤ) - 1) * ht.symm
      have h2nd :
          ξ ^ (Fintype.card F + 1) * (ξ ^ Fintype.card F) ^ (Fintype.card F - 3) + 1 = 0 := by
        rw [← pow_mul, ← pow_add, hexp, pow_add, pow_mul, hξ.pow_eq_one, one_pow, one_mul,
          constr2_pow_half_eq_neg_one hq hξ, neg_add_cancel]
      rw [h2nd, mul_zero]
    · rw [constr2_pow_half_eq_neg_one hq hξ, heven.neg_one_pow, sub_self, zero_mul]
    · rw [constr2_pow_two_mul_card hq hξ, neg_pow, heven.neg_one_pow, one_mul, ← pow_mul,
        show 2 * (2 * Fintype.card F - 2) = 4 * Fintype.card F - 4 by omega, hξ.pow_eq_one,
        sub_self, zero_mul]
  let T : Finset (Fin (4 * Fintype.card F - 4)) :=
    {⟨0, by omega⟩, ⟨Fintype.card F - 3, by omega⟩, ⟨2 * Fintype.card F - 2, by omega⟩,
      ⟨3 * Fintype.card F - 5, by omega⟩}
  let f : Fin (4 * Fintype.card F - 4) → F := fun i ↦
    if i.1 = 0 then -1 else if i.1 = Fintype.card F - 3 then -a else
      if i.1 = 2 * Fintype.card F - 2 then 1 else a
  have hT_card : T.card = 4 := by
    simp only [T]
    rw [card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      card_insert_of_notMem (by simp [Fin.ext_iff]; omega), card_singleton]
  obtain ⟨w, hw_mem, hw_ne, hw_wt⟩ :=
    polyToCodeword_sparse (by omega) T ⟨⟨0, by omega⟩, by simp [T]⟩ f (fun i hi ↦ by
      simp only [T, mem_insert, mem_singleton, Fin.ext_iff] at hi
      dsimp only [f]
      rcases hi with h | h | h | h <;> simp only [h] <;> split_ifs <;>
        first | omega | exact neg_ne_zero.mpr one_ne_zero | exact neg_ne_zero.mpr ha0 |
          exact one_ne_zero)
    hdvd (by
      simp only [T]
      rw [sum_insert (by simp [Fin.ext_iff]; omega), sum_insert (by simp [Fin.ext_iff]; omega),
        sum_insert (by simp [Fin.ext_iff]; omega), sum_singleton]
      simp only [f, ↓reduceIte, show ¬ (Fintype.card F - 3 = 0) by omega,
        show ¬ (2 * Fintype.card F - 2 = 0) by omega,
        show ¬ (2 * Fintype.card F - 2 = Fintype.card F - 3) by omega,
        show ¬ (3 * Fintype.card F - 5 = 0) by omega,
        show ¬ (3 * Fintype.card F - 5 = Fintype.card F - 3) by omega,
        show ¬ (3 * Fintype.card F - 5 = 2 * Fintype.card F - 2) by omega,
        map_neg, C_1, pow_zero]
      have hmul : X ^ (2 * Fintype.card F - 2) * X ^ (Fintype.card F - 3) =
          (X ^ (3 * Fintype.card F - 5) : F[X]) := by rw [← pow_add]; congr 1; omega
      dsimp only [P]; linear_combination C a * hmul)
  rw [← constrTwoCode_def hq hξ] at hw_mem
  exact ⟨w, hw_mem, hw_ne, hw_wt.trans hT_card⟩

/-- When `Fintype.card F ≠ 3` (`7 ≤ Fintype.card F`), `constrTwoCode F hq hξ` has minimum Hamming
distance `4`. -/
theorem constr2_hammingDistance_eq_four {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) (hq3 : Fintype.card F ≠ 3) :
    (constrTwoCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)).hammingMinDist = 4 := by
  obtain ⟨w, hw_mem, hw_ne, hw_wt⟩ := exists_weight_four_codeword_of_ne_three hq hξ hq3
  refine le_antisymm
    ((Set.hammingMinDist_le_hammingNorm (constrTwoCode F hq hξ).zero_mem hw_mem hw_ne).trans
      hw_wt.le) ?_
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (constrTwoCode_ne_bot hq hξ)
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist
    ⟨0, (constrTwoCode F hq hξ).zero_mem, z, hz, hz0.symm⟩
  have hsub := constrTwoCode_le_constrTwoAuxCode hq hξ
  exact (bch_four_le_auxCode hq hξ).trans
    ((Set.hammingMinDist_le (hsub hx) (hsub hy) hxy).trans_eq hdist)

end Papers.arxiv_2503_20137

end

