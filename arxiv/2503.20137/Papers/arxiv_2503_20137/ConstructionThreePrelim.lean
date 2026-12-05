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

/-!
# Section 3.3 Preliminaries: Generator Polynomials, CRT Decomposition, and Hamming Distance

Setup, Plotkin-difference decomposition, and minimum Hamming distance for the length-`(2q + 2)`
cyclic symbol-pair codes over a finite field `F` of odd cardinality `q` in Rongxing Qiu and Weijun
Fang, *"New constructions of MDS symbol-pair codes via simple-root cyclic codes"*
(`arXiv:2503.20137v1`, Section 3.3):

1. **Primitive `(2q + 2)`-th root identities and generator polynomials**: Frobenius power formulas
   for `ξ`, base-field trace `constrThreeBeta` (`β = ξ² + ξ⁻²`), component generator polynomials
   `constrThreeGenPolyOne` (`g₁ = m_{ξ⁰} m_{ξ²}`) and `constrThreeGenPolyTwo`
   (`g₂ = m_{ξ⁻¹} m_{ξ¹} = X⁴ - β X² + 1`), full generator `constrThreeGenPoly` (`g = g₁ g₂`),
   codes `constrThreeSubcodeOne` (`C₁`), `constrThreeSubcodeTwo` (`C₂`), `constrThreeCode` (`C`),
   and CRT decomposition `constrThreeCode_eq_plotkinDiffJoin`.
2. **Lemma 13**: exact minimum Hamming distance `8` when
   `q = 3` (`constr3_hammingDistance_eq_eight`) and `6` when `q > 3`
   (`constr3_hammingDistance_eq_six`).

## Main declarations

* `Papers.arxiv_2503_20137.constrThreeBeta`, `constrThreeGenPolyOne`, `constrThreeGenPolyTwo`,
  `constrThreeGenPoly`, `constrThreeSubcodeOne`, `constrThreeSubcodeTwo`, `constrThreeCode`,
  `constrThreeCode_eq_plotkinDiffJoin`, `mem_constrThreeCode_iff_exists_subcodes`.
* Frobenius primitive-root identities: `constrThree_root_sq_pow_card_sq`,
  `constrThree_root_inv_pow_card_sq`, `constrThree_root_pow_even_pow_card`,
  `constrThree_root_pow_odd_pow_card`.
* `Papers.arxiv_2503_20137.constr3_hammingDistance_eq_eight`, `constr3_hammingDistance_eq_six`.

## Source correspondence

* `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`, Section 3.3,
  lines `710–735`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20137

open Polynomial Finset

/-! ### 1. Primitive `(2q + 2)`-th root identities and Frobenius helpers -/

/-- For any type `F` of odd cardinality `q`, `2 * q + 2` divides `q ^ 2 - 1`. -/
theorem two_mul_card_add_two_dvd_card_sq_sub_one {F : Type*} [Fintype F]
    (hq_odd : Odd (Fintype.card F)) : 2 * Fintype.card F + 2 ∣ Fintype.card F ^ 2 - 1 := by
  obtain ⟨t, ht⟩ := hq_odd
  have h1 : (2 * t + 1) ^ 2 = (2 * (2 * t + 1) + 2) * t + 1 := by ring
  exact ⟨t, by rw [ht, h1]; omega⟩

/-- Any finite type `F` of odd cardinality `q > 3` satisfies `5 ≤ q`. -/
theorem five_le_card_of_odd_of_three_lt {F : Type*} [Fintype F]
    (hq_odd : Odd (Fintype.card F)) (hq3 : 3 < Fintype.card F) : 5 ≤ Fintype.card F := by
  have := Nat.odd_iff.mp hq_odd; omega

/-- Addition commutes with the `Fintype.card F`-th power map on any `F`-algebra `E`. -/
theorem add_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x y : E) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F :=
  map_add (FiniteField.frobeniusAlgHom F E) x y

/-- Subtraction commutes with the `Fintype.card F`-th power map on any `F`-algebra `E`. -/
theorem sub_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x y : E) :
    (x - y) ^ Fintype.card F = x ^ Fintype.card F - y ^ Fintype.card F :=
  map_sub (FiniteField.frobeniusAlgHom F E) x y

/-- Negation commutes with the `Fintype.card F`-th power map on any `F`-algebra `E`. -/
theorem neg_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x : E) :
    (-x) ^ Fintype.card F = -(x ^ Fintype.card F) :=
  map_neg (FiniteField.frobeniusAlgHom F E) x

/-- Over a finite field `F` of odd cardinality, `(2 : E) ≠ 0` in any field extension `E`. -/
theorem constrThree_two_ne_zero_ext {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq_odd : Odd (Fintype.card F)) : (2 : E) ≠ 0 := by
  simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr
    (two_ne_zero_of_odd_card hq_odd)

/-- Any primitive `(2q + 2)`-th root of unity `ξ` is nonzero. -/
theorem constrThree_root_ne_zero {F E : Type*} [Fintype F] [Field E] {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : ξ ≠ 0 := hξ.ne_zero (by omega)

/-- For a primitive `(2q + 2)`-th root of unity `ξ`, `ξ ^ (2q + 2) = 1`. -/
theorem constrThree_root_pow_len {F E : Type*} [Fintype F] [Field E] {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : ξ ^ (2 * Fintype.card F + 2) = 1 :=
  hξ.pow_eq_one

/-- For `0 < k < 2q + 2`, `ξ ^ k ≠ 1`. -/
theorem constrThree_root_pow_ne_one {F E : Type*} [Fintype F] [Field E] {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk0 : 0 < k)
    (hkn : k < 2 * Fintype.card F + 2) : ξ ^ k ≠ 1 := fun h1 ↦ by
  have := Nat.le_of_dvd hk0 (hξ.dvd_of_pow_eq_one k h1); omega

/-- For `0 < k < 2q + 2`, `ξ ^ k - 1 ≠ 0`. -/
theorem constrThree_root_pow_sub_one_ne_zero {F E : Type*} [Fintype F] [Field E] {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk0 : 0 < k)
    (hkn : k < 2 * Fintype.card F + 2) : ξ ^ k - 1 ≠ 0 :=
  sub_ne_zero.mpr (constrThree_root_pow_ne_one hξ hk0 hkn)

/-- Every primitive `(2q + 2)`-th root of unity (`q` odd) satisfies `ξ ^ (q ^ 2) = ξ`. -/
theorem constrThree_root_pow_card_sq {F E : Type*} [Field F] [Fintype F] [Field E]
    (hq_odd : Odd (Fintype.card F)) {ξ : E} (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    ξ ^ (Fintype.card F ^ 2) = ξ := by
  have hq_pos : 1 ≤ Fintype.card F ^ 2 := by have := three_le_card_of_odd_card hq_odd; nlinarith
  obtain ⟨t, ht⟩ := two_mul_card_add_two_dvd_card_sq_sub_one hq_odd
  rw [show Fintype.card F ^ 2 = (2 * Fintype.card F + 2) * t + 1 by omega,
    pow_add, pow_mul, hξ.pow_eq_one, one_pow, one_mul, pow_one]

/-- Every primitive `(2q + 2)`-th root of unity (`q` odd) satisfies `(ξ ^ 2) ^ (q ^ 2) = ξ ^ 2`. -/
theorem constrThree_root_sq_pow_card_sq {F E : Type*} [Field F] [Fintype F] [Field E]
    (hq_odd : Odd (Fintype.card F)) {ξ : E} (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (ξ ^ 2) ^ (Fintype.card F ^ 2) = ξ ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul, constrThree_root_pow_card_sq hq_odd hξ]

/-- Every primitive `(2q + 2)`-th root of unity (`q` odd) satisfies `(ξ⁻¹) ^ (q ^ 2) = ξ⁻¹`. -/
theorem constrThree_root_inv_pow_card_sq {F E : Type*} [Field F] [Fintype F] [Field E]
    (hq_odd : Odd (Fintype.card F)) {ξ : E} (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (ξ⁻¹) ^ (Fintype.card F ^ 2) = ξ⁻¹ := by
  rw [inv_pow, constrThree_root_pow_card_sq hq_odd hξ]

section PrimitiveRootPowers

variable {F E : Type*} [Fintype F] [Field E]

/-- For a primitive `(2q + 2)`-th root of unity `ξ`, `ξ ^ (q + 1) = -1`. -/
theorem constrThree_root_pow_half {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : ξ ^ (Fintype.card F + 1) = -1 := by
  have hsq : (ξ ^ (Fintype.card F + 1)) ^ 2 = 1 := by
    rw [← pow_mul, show (Fintype.card F + 1) * 2 = 2 * Fintype.card F + 2 by omega]
    exact hξ.pow_eq_one
  refine (sq_eq_one_iff.mp hsq).resolve_left fun h1 ↦ ?_
  have := Nat.le_of_dvd (by omega) (hξ.dvd_of_pow_eq_one _ h1); omega

/-- For a primitive `(2q + 2)`-th root of unity `ξ`, `ξ ^ q = -ξ⁻¹`. -/
theorem constrThree_root_pow_card {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : ξ ^ Fintype.card F = -ξ⁻¹ := by
  have h0 := constrThree_root_ne_zero hξ
  have hhalf := constrThree_root_pow_half hξ
  rw [pow_succ] at hhalf
  calc ξ ^ Fintype.card F = (ξ ^ Fintype.card F * ξ) * ξ⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
    _ = -ξ⁻¹ := by rw [hhalf, neg_mul, one_mul]

/-- General `q`-th power formula on powers of `ξ`: `(ξ ^ k) ^ q = (-1) ^ k * (ξ ^ k)⁻¹`. -/
theorem constrThree_root_pow_pow_card {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (k : ℕ) :
    (ξ ^ k) ^ Fintype.card F = (-1 : E) ^ k * (ξ ^ k)⁻¹ := by
  rw [← pow_mul, mul_comm, pow_mul, constrThree_root_pow_card hξ,
    show (-ξ⁻¹ : E) = (-1 : E) * ξ⁻¹ by ring, mul_pow, inv_pow]

/-- For even `k`, `(ξ ^ k) ^ q = (ξ ^ k)⁻¹`. -/
theorem constrThree_root_pow_even_pow_card {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk : Even k) :
    (ξ ^ k) ^ Fintype.card F = (ξ ^ k)⁻¹ := by
  rw [constrThree_root_pow_pow_card hξ, hk.neg_one_pow, one_mul]

/-- For odd `k`, `(ξ ^ k) ^ q = -(ξ ^ k)⁻¹`. -/
theorem constrThree_root_pow_odd_pow_card {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk : Odd k) :
    (ξ ^ k) ^ Fintype.card F = -(ξ ^ k)⁻¹ := by
  rw [constrThree_root_pow_pow_card hξ, hk.neg_one_pow, neg_one_mul]

/-- For `k < 2q + 2` with `k ≠ q + 1`, `ξ ^ k ≠ -1`. -/
theorem constrThree_root_pow_ne_neg_one {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hkm : k ≠ Fintype.card F + 1)
    (hkn : k < 2 * Fintype.card F + 2) : ξ ^ k ≠ -1 := fun hm1 ↦
  hkm (hξ.pow_inj hkn (by omega) (hm1.trans (constrThree_root_pow_half hξ).symm))

/-- For `k < 2q + 2` with `k ≠ q + 1`, `ξ ^ k + 1 ≠ 0`. -/
theorem constrThree_root_pow_add_one_ne_zero {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hkm : k ≠ Fintype.card F + 1)
    (hkn : k < 2 * Fintype.card F + 2) : ξ ^ k + 1 ≠ 0 := fun h0 ↦
  constrThree_root_pow_ne_neg_one hξ hkm hkn (eq_neg_of_add_eq_zero_left h0)

/-- Every even power `ξ ^ k` with `0 < k < q + 1` satisfies `(ξ ^ k) ^ q ≠ ξ ^ k`. -/
theorem constrThree_root_pow_even_pow_card_ne_self {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk_even : Even k)
    (hk0 : 0 < k) (hkm : k < Fintype.card F + 1) : (ξ ^ k) ^ Fintype.card F ≠ ξ ^ k := fun heq ↦ by
  rw [constrThree_root_pow_even_pow_card hξ hk_even] at heq
  have h2k : ξ ^ (2 * k) = 1 := by
    calc ξ ^ (2 * k) = ξ ^ k * ξ ^ k := by rw [two_mul, pow_add]
      _ = (ξ ^ k)⁻¹ * ξ ^ k := by nth_rw 1 [← heq]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero k (constrThree_root_ne_zero hξ))
  exact constrThree_root_pow_ne_one hξ (by omega) (by omega) h2k

end PrimitiveRootPowers

/-- Frobenius invariance of `ξ ^ 2 + (ξ ^ 2)⁻¹`. -/
theorem constrThree_beta_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (ξ ^ 2 + (ξ ^ 2)⁻¹) ^ Fintype.card F = ξ ^ 2 + (ξ ^ 2)⁻¹ := by
  have h := add_pow_card_eq_self (F := F) (constrThree_root_sq_pow_card_sq hq_odd hξ)
  rwa [constrThree_root_pow_even_pow_card hξ even_two] at h

/-! ### 2. Generator polynomials `g₁`, `g₂`, `g` and codes `C₁`, `C₂`, `C` -/

/-- The base-field trace element `β ∈ F` mapping in `E` to `ξ ^ 2 + (ξ ^ 2)⁻¹`. -/
noncomputable def constrThreeBeta (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : F :=
  ((mem_range_algebraMap_iff_pow_card _).mpr (constrThree_beta_pow_card hq_odd hξ)).choose

/-- First factor `g₁(x) = m_{ξ⁰}(x) m_{ξ²}(x) = (X - 1)(X² - β X + 1) ∈ F[X]`. -/
noncomputable def constrThreeGenPolyOne (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : F[X] :=
  (X - 1) * quadConjFactorOverBase F (constrThree_root_sq_pow_card_sq hq_odd hξ)

/-- Second factor `g₂(x) = m_{ξ⁻¹}(x) m_{ξ¹}(x) = X⁴ - β X² + 1 ∈ F[X]`. -/
noncomputable def constrThreeGenPolyTwo (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : F[X] :=
  quadConjFactorOverBase F (constrThree_root_inv_pow_card_sq hq_odd hξ) *
    quadConjFactorOverBase F (constrThree_root_pow_card_sq hq_odd hξ)

/-- Full Section 3.3 generator polynomial `g(x) = g₁(x) g₂(x) ∈ F[X]`. -/
noncomputable def constrThreeGenPoly (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : F[X] :=
  constrThreeGenPolyOne F hq_odd hξ * constrThreeGenPolyTwo F hq_odd hξ

/-- Cyclic component code `C₁ = ⟨g₁(x)⟩` of length `q + 1` over `F`. -/
noncomputable def constrThreeSubcodeOne (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    TauCeti.LinearCode F (Fin (Fintype.card F + 1)) :=
  TauCeti.cyclicCodeOfGenPoly (Fintype.card F + 1) (constrThreeGenPolyOne F hq_odd hξ)

/-- Negacyclic component code `C₂ = ⟨g₂(x)⟩` of length `q + 1` over `F`. -/
noncomputable def constrThreeSubcodeTwo (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    TauCeti.LinearCode F (Fin (Fintype.card F + 1)) :=
  TauCeti.cyclicCodeOfGenPoly (Fintype.card F + 1) (constrThreeGenPolyTwo F hq_odd hξ)

/-- Ambient cyclic code `C = ⟨g(x)⟩` of length `2q + 2` over `F` in Section 3.3. -/
noncomputable def constrThreeCode (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    TauCeti.LinearCode F (Fin (2 * Fintype.card F + 2)) :=
  TauCeti.cyclicCodeOfGenPoly (2 * Fintype.card F + 2) (constrThreeGenPoly F hq_odd hξ)

section GenPolyAndCodeAPI

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Defining equation for `constrThreeBeta`. -/
theorem constrThreeBeta_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeBeta F hq_odd hξ =
      ((mem_range_algebraMap_iff_pow_card _).mpr
        (constrThree_beta_pow_card hq_odd hξ)).choose := by rfl

/-- Image of `constrThreeBeta` in `E` equals `ξ ^ 2 + (ξ ^ 2)⁻¹`. -/
@[simp]
theorem algebraMap_constrThreeBeta (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    algebraMap F E (constrThreeBeta F hq_odd hξ) = ξ ^ 2 + (ξ ^ 2)⁻¹ := by
  rw [constrThreeBeta_def]
  exact ((mem_range_algebraMap_iff_pow_card _).mpr
    (constrThree_beta_pow_card hq_odd hξ)).choose_spec

/-- When `3 < q` (`q` odd), `constrThreeBeta F hq_odd hξ ≠ 0`. -/
theorem constrThreeBeta_ne_zero (hq_odd : Odd (Fintype.card F)) (hq3 : 3 < Fintype.card F)
    {ξ : E} (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeBeta F hq_odd hξ ≠ 0 := fun h0 ↦ by
  have hq5 := five_le_card_of_odd_of_three_lt hq_odd hq3
  have heq : ξ ^ 2 + (ξ ^ 2)⁻¹ = 0 := by rw [← algebraMap_constrThreeBeta hq_odd hξ, h0, map_zero]
  have h4 : ξ ^ 4 + 1 = 0 := by
    calc ξ ^ 4 + 1 = ξ ^ 2 * (ξ ^ 2 + (ξ ^ 2)⁻¹) := by
          rw [mul_add, mul_inv_cancel₀ (pow_ne_zero 2 (constrThree_root_ne_zero hξ))]; ring
      _ = 0 := by rw [heq, mul_zero]
  exact constrThree_root_pow_add_one_ne_zero hξ (by omega) (by omega) h4

/-- Defining equation for `constrThreeGenPolyOne`. -/
theorem constrThreeGenPolyOne_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeGenPolyOne F hq_odd hξ =
      (X - 1) * quadConjFactorOverBase F (constrThree_root_sq_pow_card_sq hq_odd hξ) := by rfl

/-- Factorization of `constrThreeGenPolyOne` over `E`. -/
@[simp]
theorem map_constrThreeGenPolyOne (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyOne F hq_odd hξ).map (algebraMap F E) =
      (X - 1) * (X - C (ξ ^ 2)) * (X - C (ξ ^ 2)⁻¹) := by
  rw [constrThreeGenPolyOne_def, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, map_quadConjFactorOverBase,
    constrThree_root_pow_even_pow_card hξ even_two, mul_assoc]

/-- Evaluation of `constrThreeGenPolyOne` in `E`. -/
@[simp]
theorem aeval_constrThreeGenPolyOne (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (x : E) :
    aeval x (constrThreeGenPolyOne F hq_odd hξ) = (x - 1) * (x - ξ ^ 2) * (x - (ξ ^ 2)⁻¹) := by
  rw [← eval_map_algebraMap, map_constrThreeGenPolyOne]; simp

private lemma constrThreeGenPolyOne_roots_props (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyOne F hq_odd hξ ∣ X ^ (Fintype.card F + 1) - 1) ∧
      (constrThreeGenPolyOne F hq_odd hξ).Monic ∧
      (constrThreeGenPolyOne F hq_odd hξ).natDegree = 3 := by
  classical
  have hq3 := three_le_card_of_odd_card hq_odd
  have hξ0 := constrThree_root_ne_zero hξ
  have hne12 : (1 : E) ≠ ξ ^ 2 := (constrThree_root_pow_ne_one hξ (by omega) (by omega)).symm
  have hne1i : (1 : E) ≠ (ξ ^ 2)⁻¹ := fun h ↦ hne12 (inv_eq_one.mp h.symm).symm
  have hne2i : ξ ^ 2 ≠ (ξ ^ 2)⁻¹ := fun h ↦ constrThree_root_pow_ne_one hξ (k := 4) (by omega)
    (by omega) (by calc ξ ^ 4 = ξ ^ 2 * ξ ^ 2 := by ring
      _ = ξ ^ 2 * (ξ ^ 2)⁻¹ := by nth_rw 2 [h]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hξ0))
  let R : Finset E := {1, ξ ^ 2, (ξ ^ 2)⁻¹}
  have h1_not : (1 : E) ∉ ({ξ ^ 2, (ξ ^ 2)⁻¹} : Finset E) := by simp [hne12, hne1i]
  have h2_not : ξ ^ 2 ∉ ({(ξ ^ 2)⁻¹} : Finset E) := by simp [hne2i]
  have hcard : R.card = 3 := by
    dsimp only [R]; rw [card_insert_of_notMem h1_not, card_insert_of_notMem h2_not, card_singleton]
  have hmap : (constrThreeGenPolyOne F hq_odd hξ).map (algebraMap F E) = ∏ r ∈ R, (X - C r) := by
    dsimp only [R]; rw [prod_insert h1_not, prod_insert h2_not, prod_singleton,
      map_constrThreeGenPolyOne, C_1, mul_assoc]
  have hpow2 : (ξ ^ 2) ^ (Fintype.card F + 1) = 1 := by
    rw [← pow_mul, show 2 * (Fintype.card F + 1) = 2 * Fintype.card F + 2 by omega]
    exact hξ.pow_eq_one
  obtain ⟨hdvd, hmon, hdeg, -⟩ := dvd_X_pow_sub_one_of_map_eq_prod (n := Fintype.card F + 1) hmap
    fun r hr ↦ by
      simp only [R, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact one_pow _
      · exact hpow2
      · rw [inv_pow, hpow2, inv_one]
  exact ⟨hdvd, hmon, hdeg.trans hcard⟩

/-- `constrThreeGenPolyOne` divides `X ^ (q + 1) - 1`. -/
theorem constrThreeGenPolyOne_dvd (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeGenPolyOne F hq_odd hξ ∣ X ^ (Fintype.card F + 1) - 1 :=
  (constrThreeGenPolyOne_roots_props hq_odd hξ).1

/-- `constrThreeGenPolyOne` is monic. -/
@[simp]
theorem monic_constrThreeGenPolyOne (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyOne F hq_odd hξ).Monic :=
  (constrThreeGenPolyOne_roots_props hq_odd hξ).2.1

/-- `constrThreeGenPolyOne` has degree `3`. -/
@[simp]
theorem natDegree_constrThreeGenPolyOne (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyOne F hq_odd hξ).natDegree = 3 :=
  (constrThreeGenPolyOne_roots_props hq_odd hξ).2.2

/-- Explicit base-field expansion `g₁(x) = (X - 1)(X² - β X + 1)`. -/
theorem constrThreeGenPolyOne_eq (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeGenPolyOne F hq_odd hξ =
      (X - 1) * (X ^ 2 - C (constrThreeBeta F hq_odd hξ) * X + 1) := by
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  rw [map_constrThreeGenPolyOne]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, algebraMap_constrThreeBeta, C_add]
  have hinv : C (ξ ^ 2) * C (ξ ^ 2)⁻¹ = (1 : E[X]) := by
    rw [← C_mul, mul_inv_cancel₀ (pow_ne_zero 2 (constrThree_root_ne_zero hξ)), C_1]
  calc (X - 1) * (X - C (ξ ^ 2)) * (X - C (ξ ^ 2)⁻¹)
      = (X - 1) * (X ^ 2 - (C (ξ ^ 2) + C (ξ ^ 2)⁻¹) * X + C (ξ ^ 2) * C (ξ ^ 2)⁻¹) := by ring
    _ = (X - 1) * (X ^ 2 - (C (ξ ^ 2) + C (ξ ^ 2)⁻¹) * X + 1) := by rw [hinv]

/-- Defining equation for `constrThreeGenPolyTwo`. -/
theorem constrThreeGenPolyTwo_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeGenPolyTwo F hq_odd hξ =
      quadConjFactorOverBase F (constrThree_root_inv_pow_card_sq hq_odd hξ) *
        quadConjFactorOverBase F (constrThree_root_pow_card_sq hq_odd hξ) := by rfl

/-- Factorization of `constrThreeGenPolyTwo` over `E` into four linear factors. -/
@[simp]
theorem map_constrThreeGenPolyTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ).map (algebraMap F E) =
      (X - C ξ⁻¹) * (X + C ξ) * (X - C ξ) * (X + C ξ⁻¹) := by
  have hinv_q : (ξ⁻¹) ^ Fintype.card F = -ξ := by
    rw [inv_pow, constrThree_root_pow_card hξ, neg_inv, inv_inv]
  rw [constrThreeGenPolyTwo_def, Polynomial.map_mul, map_quadConjFactorOverBase,
    map_quadConjFactorOverBase, hinv_q, constrThree_root_pow_card hξ, C_neg, C_neg,
    sub_neg_eq_add, sub_neg_eq_add]; ring

/-- Evaluation of `constrThreeGenPolyTwo` in `E`. -/
@[simp]
theorem aeval_constrThreeGenPolyTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (x : E) :
    aeval x (constrThreeGenPolyTwo F hq_odd hξ) = (x - ξ⁻¹) * (x + ξ) * (x - ξ) * (x + ξ⁻¹) := by
  rw [← eval_map_algebraMap, map_constrThreeGenPolyTwo]; simp

private lemma constrThreeGenPolyTwo_roots_props (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ ∣ X ^ (Fintype.card F + 1) + 1) ∧
      (constrThreeGenPolyTwo F hq_odd hξ).Monic ∧
      (constrThreeGenPolyTwo F hq_odd hξ).natDegree = 4 := by
  classical
  have hq3 := three_le_card_of_odd_card hq_odd
  have h2 := constrThree_two_ne_zero_ext (E := E) hq_odd
  have hξ0 := constrThree_root_ne_zero hξ
  have hsq1 : ξ ^ 2 ≠ 1 := constrThree_root_pow_ne_one hξ (by omega) (by omega)
  have hsqm1 : ξ ^ 2 ≠ -1 := constrThree_root_pow_ne_neg_one hξ (by omega) (by omega)
  have h1 : ξ⁻¹ ≠ -ξ := fun h ↦ hsqm1 (by calc ξ ^ 2 = -(ξ * -ξ) := by ring
    _ = -(ξ * ξ⁻¹) := by rw [← h]
    _ = -1 := by rw [mul_inv_cancel₀ hξ0])
  have h2' : ξ⁻¹ ≠ ξ := fun h ↦ hsq1 (by calc ξ ^ 2 = ξ * ξ := sq ξ
    _ = ξ * ξ⁻¹ := by nth_rw 2 [← h]
    _ = 1 := mul_inv_cancel₀ hξ0)
  have h3 : ξ⁻¹ ≠ -ξ⁻¹ := fun h ↦ h2 (mul_right_cancel₀ (inv_ne_zero hξ0) (by linear_combination h))
  have h4 : -ξ ≠ ξ := fun h ↦ h2 (mul_right_cancel₀ hξ0 (by linear_combination -h))
  have h5 : -ξ ≠ -ξ⁻¹ := fun h ↦ h2' (neg_inj.mp h).symm
  have h6 : ξ ≠ -ξ⁻¹ := fun h ↦ h1 (neg_eq_iff_eq_neg.mpr h).symm
  let R : Finset E := {ξ⁻¹, -ξ, ξ, -ξ⁻¹}
  have hm1 : ξ⁻¹ ∉ ({-ξ, ξ, -ξ⁻¹} : Finset E) := by simp [h1, h2', h3]
  have hm2 : -ξ ∉ ({ξ, -ξ⁻¹} : Finset E) := by simp [h4, h5]
  have hm3 : ξ ∉ ({-ξ⁻¹} : Finset E) := by simp [h6]
  have hcard : R.card = 4 := by
    dsimp only [R]; rw [card_insert_of_notMem hm1, card_insert_of_notMem hm2,
      card_insert_of_notMem hm3, card_singleton]
  have hmap : (constrThreeGenPolyTwo F hq_odd hξ).map (algebraMap F E) = ∏ r ∈ R, (X - C r) := by
    dsimp only [R]; rw [prod_insert hm1, prod_insert hm2, prod_insert hm3, prod_singleton,
      map_constrThreeGenPolyTwo, C_neg, C_neg, sub_neg_eq_add, sub_neg_eq_add]; ring
  have hhalf := constrThree_root_pow_half hξ
  have hm_even : Even (Fintype.card F + 1) := hq_odd.add_odd odd_one
  obtain ⟨hdvd, hmon, hdeg, -⟩ := dvd_X_pow_add_one_of_map_eq_prod (n := Fintype.card F + 1) hmap
    fun r hr ↦ by
      simp only [R, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [inv_pow, hhalf, inv_neg, inv_one]
      · rw [hm_even.neg_pow, hhalf]
      · exact hhalf
      · rw [hm_even.neg_pow, inv_pow, hhalf, inv_neg, inv_one]
  exact ⟨hdvd, hmon, hdeg.trans hcard⟩

/-- `constrThreeGenPolyTwo` divides `X ^ (q + 1) + 1`. -/
theorem constrThreeGenPolyTwo_dvd (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeGenPolyTwo F hq_odd hξ ∣ X ^ (Fintype.card F + 1) + 1 :=
  (constrThreeGenPolyTwo_roots_props hq_odd hξ).1

/-- `constrThreeGenPolyTwo` is monic. -/
@[simp]
theorem monic_constrThreeGenPolyTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ).Monic :=
  (constrThreeGenPolyTwo_roots_props hq_odd hξ).2.1

/-- `constrThreeGenPolyTwo` has degree `4`. -/
@[simp]
theorem natDegree_constrThreeGenPolyTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ).natDegree = 4 :=
  (constrThreeGenPolyTwo_roots_props hq_odd hξ).2.2

/-- Explicit biquadratic base-field form `g₂(x) = X⁴ - β X² + 1`. -/
theorem constrThreeGenPolyTwo_eq_quartic (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeGenPolyTwo F hq_odd hξ =
      X ^ 4 - C (constrThreeBeta F hq_odd hξ) * X ^ 2 + 1 := by
  apply Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  rw [map_constrThreeGenPolyTwo]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, algebraMap_constrThreeBeta, C_add]
  have hξ0 := constrThree_root_ne_zero hξ
  have hc1 : C ξ * C ξ = C (ξ ^ 2) := by rw [← C_mul, sq]
  have hc2 : C ξ⁻¹ * C ξ⁻¹ = C (ξ ^ 2)⁻¹ := by rw [← C_mul, ← inv_pow, sq]
  have hinv : C (ξ ^ 2) * C (ξ ^ 2)⁻¹ = (1 : E[X]) := by
    rw [← C_mul, mul_inv_cancel₀ (pow_ne_zero 2 hξ0), C_1]
  calc (X - C ξ⁻¹) * (X + C ξ) * (X - C ξ) * (X + C ξ⁻¹)
      = (X ^ 2 - C ξ * C ξ) * (X ^ 2 - C ξ⁻¹ * C ξ⁻¹) := by ring
    _ = (X ^ 2 - C (ξ ^ 2)) * (X ^ 2 - C (ξ ^ 2)⁻¹) := by rw [hc1, hc2]
    _ = X ^ 4 - (C (ξ ^ 2) + C (ξ ^ 2)⁻¹) * X ^ 2 + C (ξ ^ 2) * C (ξ ^ 2)⁻¹ := by ring
    _ = X ^ 4 - (C (ξ ^ 2) + C (ξ ^ 2)⁻¹) * X ^ 2 + 1 := by rw [hinv]

/-- Explicit coefficient formula for `constrThreeGenPolyTwo`. -/
theorem coeff_constrThreeGenPolyTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (k : ℕ) :
    (constrThreeGenPolyTwo F hq_odd hξ).coeff k =
      if k = 0 then 1 else if k = 2 then -constrThreeBeta F hq_odd hξ
      else if k = 4 then 1 else 0 := by
  rw [constrThreeGenPolyTwo_eq_quartic hq_odd hξ]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_one]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

@[simp]
theorem coeff_constrThreeGenPolyTwo_zero (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ).coeff 0 = 1 := by rw [coeff_constrThreeGenPolyTwo]; simp

@[simp]
theorem coeff_constrThreeGenPolyTwo_one (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ).coeff 1 = 0 := by rw [coeff_constrThreeGenPolyTwo]; simp

@[simp]
theorem coeff_constrThreeGenPolyTwo_two (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ).coeff 2 = -constrThreeBeta F hq_odd hξ := by
  rw [coeff_constrThreeGenPolyTwo]; simp

@[simp]
theorem coeff_constrThreeGenPolyTwo_three (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ).coeff 3 = 0 := by rw [coeff_constrThreeGenPolyTwo]; simp

@[simp]
theorem coeff_constrThreeGenPolyTwo_four (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ).coeff 4 = 1 := by rw [coeff_constrThreeGenPolyTwo]; simp

/-- `constrThreeGenPolyTwo` is self-reciprocal: `g₂.reverse = g₂`. -/
@[simp]
theorem reverse_constrThreeGenPolyTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPolyTwo F hq_odd hξ).reverse = constrThreeGenPolyTwo F hq_odd hξ := by
  ext k; rw [coeff_reverse, natDegree_constrThreeGenPolyTwo hq_odd hξ]
  rcases le_or_gt k 4 with hk | hk
  · rw [revAt_le hk]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp
  · exact congrArg _ (revAt_eq_self_of_lt hk)

/-- Defining equation for `constrThreeGenPoly`. -/
theorem constrThreeGenPoly_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeGenPoly F hq_odd hξ =
      constrThreeGenPolyOne F hq_odd hξ * constrThreeGenPolyTwo F hq_odd hξ := by rfl

/-- `constrThreeGenPoly` is monic. -/
@[simp]
theorem monic_constrThreeGenPoly (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) : (constrThreeGenPoly F hq_odd hξ).Monic :=
  (monic_constrThreeGenPolyOne hq_odd hξ).mul (monic_constrThreeGenPolyTwo hq_odd hξ)

/-- `constrThreeGenPoly` has degree `7`. -/
@[simp]
theorem natDegree_constrThreeGenPoly (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeGenPoly F hq_odd hξ).natDegree = 7 := by
  rw [constrThreeGenPoly_def, (monic_constrThreeGenPolyOne hq_odd hξ).natDegree_mul
    (monic_constrThreeGenPolyTwo hq_odd hξ), natDegree_constrThreeGenPolyOne,
    natDegree_constrThreeGenPolyTwo]

/-- Evaluation of `constrThreeGenPoly` in `E`. -/
@[simp]
theorem aeval_constrThreeGenPoly (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) (x : E) :
    aeval x (constrThreeGenPoly F hq_odd hξ) =
      (x - 1) * (x - ξ ^ 2) * (x - (ξ ^ 2)⁻¹) *
        ((x - ξ⁻¹) * (x + ξ) * (x - ξ) * (x + ξ⁻¹)) := by
  rw [constrThreeGenPoly_def, map_mul, aeval_constrThreeGenPolyOne, aeval_constrThreeGenPolyTwo]

/-- `constrThreeGenPoly` divides `X ^ (2q + 2) - 1`. -/
theorem constrThreeGenPoly_dvd (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeGenPoly F hq_odd hξ ∣ X ^ (2 * Fintype.card F + 2) - 1 := by
  have hprod : (X ^ (2 * Fintype.card F + 2) - 1 : F[X]) =
      (X ^ (Fintype.card F + 1) - 1) * (X ^ (Fintype.card F + 1) + 1) := by
    rw [show 2 * Fintype.card F + 2 = 2 * (Fintype.card F + 1) by omega, pow_mul]; ring
  rw [constrThreeGenPoly_def, hprod]
  exact mul_dvd_mul (constrThreeGenPolyOne_dvd hq_odd hξ) (constrThreeGenPolyTwo_dvd hq_odd hξ)

/-- Defining equation for `constrThreeSubcodeOne`. -/
theorem constrThreeSubcodeOne_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeSubcodeOne F hq_odd hξ =
      TauCeti.cyclicCodeOfGenPoly (Fintype.card F + 1) (constrThreeGenPolyOne F hq_odd hξ) := by rfl

@[simp]
theorem mem_constrThreeSubcodeOne_iff (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {u : Fin (Fintype.card F + 1) → F} :
    u ∈ constrThreeSubcodeOne F hq_odd hξ ↔
      constrThreeGenPolyOne F hq_odd hξ ∣ TauCeti.codewordToPoly u := by
  rw [constrThreeSubcodeOne_def, TauCeti.mem_cyclicCodeOfGenPoly]

/-- Every codeword `u ∈ C₁` vanishes at `1`, `ξ²`, and `(ξ²)⁻¹`. -/
theorem aeval_eq_zero_of_mem_constrThreeSubcodeOne (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {u : Fin (Fintype.card F + 1) → F}
    (hu : u ∈ constrThreeSubcodeOne F hq_odd hξ) :
    aeval (1 : E) (TauCeti.codewordToPoly u) = 0 ∧
      aeval (ξ ^ 2) (TauCeti.codewordToPoly u) = 0 ∧
      aeval (ξ ^ 2)⁻¹ (TauCeti.codewordToPoly u) = 0 := by
  obtain ⟨q₁, hq₁⟩ := (mem_constrThreeSubcodeOne_iff hq_odd hξ).mp hu; rw [hq₁]; simp

/-- `constrThreeSubcodeOne` is a cyclic code of length `q + 1`. -/
theorem isCyclicCode_constrThreeSubcodeOne (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    TauCeti.IsCyclicCode (constrThreeSubcodeOne F hq_odd hξ) := by
  rw [constrThreeSubcodeOne_def]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (constrThreeGenPolyOne_dvd hq_odd hξ)

/-- `constrThreeSubcodeOne` has dimension `q - 2`. -/
@[simp]
theorem finrank_constrThreeSubcodeOne (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    Module.finrank F (constrThreeSubcodeOne F hq_odd hξ) = Fintype.card F - 2 := by
  have := three_le_card_of_odd_card hq_odd
  rw [constrThreeSubcodeOne_def, TauCeti.finrank_cyclicCodeOfGenPoly
    (constrThreeGenPolyOne_dvd hq_odd hξ), natDegree_constrThreeGenPolyOne]; omega

/-- Degree-`< 3` exclusion for `constrThreeSubcodeOne`: any `u ∈ C₁` with support inside `{0,1,2}`
is `0`. -/
theorem eq_zero_of_mem_constrThreeSubcodeOne_of_support_lt_three (hq_odd : Odd (Fintype.card F))
    {ξ : E} (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2))
    {u : Fin (Fintype.card F + 1) → F} (hu : u ∈ constrThreeSubcodeOne F hq_odd hξ)
    (hsupp : ∀ i : Fin (Fintype.card F + 1), 3 ≤ i.1 → u i = 0) : u = 0 := by
  by_contra hu0
  have hp0 := (map_ne_zero_iff _ TauCeti.codewordToPoly_injective).mpr hu0
  have hle : (TauCeti.codewordToPoly u).natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      by_cases hkm : k < Fintype.card F + 1
      · rw [TauCeti.coeff_codewordToPoly u ⟨k, hkm⟩]; exact hsupp ⟨k, hkm⟩ (show 3 ≤ k by omega)
      · exact TauCeti.coeff_codewordToPoly_of_ge u (by omega)
  have hge := Polynomial.natDegree_le_of_dvd ((mem_constrThreeSubcodeOne_iff hq_odd hξ).mp hu) hp0
  rw [natDegree_constrThreeGenPolyOne] at hge; omega

/-- Defining equation for `constrThreeSubcodeTwo`. -/
theorem constrThreeSubcodeTwo_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeSubcodeTwo F hq_odd hξ =
      TauCeti.cyclicCodeOfGenPoly (Fintype.card F + 1) (constrThreeGenPolyTwo F hq_odd hξ) := by rfl

@[simp]
theorem mem_constrThreeSubcodeTwo_iff (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {v : Fin (Fintype.card F + 1) → F} :
    v ∈ constrThreeSubcodeTwo F hq_odd hξ ↔
      constrThreeGenPolyTwo F hq_odd hξ ∣ TauCeti.codewordToPoly v := by
  rw [constrThreeSubcodeTwo_def, TauCeti.mem_cyclicCodeOfGenPoly]

/-- Every codeword `v ∈ C₂` vanishes at `ξ`, `-ξ`, `ξ⁻¹`, and `-ξ⁻¹`. -/
theorem aeval_eq_zero_of_mem_constrThreeSubcodeTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {v : Fin (Fintype.card F + 1) → F}
    (hv : v ∈ constrThreeSubcodeTwo F hq_odd hξ) :
    aeval ξ (TauCeti.codewordToPoly v) = 0 ∧ aeval (-ξ) (TauCeti.codewordToPoly v) = 0 ∧
      aeval ξ⁻¹ (TauCeti.codewordToPoly v) = 0 ∧ aeval (-ξ⁻¹) (TauCeti.codewordToPoly v) = 0 := by
  obtain ⟨q₂, hq₂⟩ := (mem_constrThreeSubcodeTwo_iff hq_odd hξ).mp hv; rw [hq₂]; simp

/-- `constrThreeSubcodeTwo` is a negacyclic (`(-1)`-constacyclic) code of length `q + 1`. -/
theorem isConstacyclicCode_constrThreeSubcodeTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    TauCeti.IsConstacyclicCode (-1 : Fˣ) (constrThreeSubcodeTwo F hq_odd hξ) := by
  rw [constrThreeSubcodeTwo_def]
  exact TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly
    (by simpa only [Units.val_neg, Units.val_one, C_neg, C_1, sub_neg_eq_add] using
      constrThreeGenPolyTwo_dvd hq_odd hξ)

/-- `constrThreeSubcodeTwo` has dimension `q - 3`. -/
@[simp]
theorem finrank_constrThreeSubcodeTwo (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    Module.finrank F (constrThreeSubcodeTwo F hq_odd hξ) = Fintype.card F - 3 := by
  have := three_le_card_of_odd_card hq_odd
  have hdvd : constrThreeGenPolyTwo F hq_odd hξ ∣ X ^ (Fintype.card F + 1) - C (-1 : F) := by
    simpa only [C_neg, C_1, sub_neg_eq_add] using constrThreeGenPolyTwo_dvd hq_odd hξ
  rw [constrThreeSubcodeTwo_def, TauCeti.finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hdvd,
    natDegree_constrThreeGenPolyTwo]; omega

/-- Degree-`< 4` exclusion for `constrThreeSubcodeTwo`: any `v ∈ C₂` with support inside `{0,1,2,3}`
is `0`. -/
theorem eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_four (hq_odd : Odd (Fintype.card F))
    {ξ : E} (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2))
    {v : Fin (Fintype.card F + 1) → F} (hv : v ∈ constrThreeSubcodeTwo F hq_odd hξ)
    (hsupp : ∀ i : Fin (Fintype.card F + 1), 4 ≤ i.1 → v i = 0) : v = 0 := by
  by_contra hv0
  have hp0 := (map_ne_zero_iff _ TauCeti.codewordToPoly_injective).mpr hv0
  have hle : (TauCeti.codewordToPoly v).natDegree ≤ 3 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      by_cases hkm : k < Fintype.card F + 1
      · rw [TauCeti.coeff_codewordToPoly v ⟨k, hkm⟩]; exact hsupp ⟨k, hkm⟩ (show 4 ≤ k by omega)
      · exact TauCeti.coeff_codewordToPoly_of_ge v (by omega)
  have hge := Polynomial.natDegree_le_of_dvd ((mem_constrThreeSubcodeTwo_iff hq_odd hξ).mp hv) hp0
  rw [natDegree_constrThreeGenPolyTwo] at hge; omega

/-- Degree-`≤ 4` structure for `constrThreeSubcodeTwo`: any `v ∈ C₂` with support inside
`{0,1,2,3,4}` satisfies `v 1 = 0` and `v 3 = 0`. -/
theorem coord_one_and_three_eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_five
    (hq_odd : Odd (Fintype.card F)) {ξ : E} (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2))
    {v : Fin (Fintype.card F + 1) → F} (hv : v ∈ constrThreeSubcodeTwo F hq_odd hξ)
    (hsupp : ∀ i : Fin (Fintype.card F + 1), 5 ≤ i.1 → v i = 0) :
    v ⟨1, by have := three_le_card_of_odd_card hq_odd; omega⟩ = 0 ∧
      v ⟨3, by have := three_le_card_of_odd_card hq_odd; omega⟩ = 0 := by
  have hq3 := three_le_card_of_odd_card hq_odd
  obtain ⟨q₂, hq₂⟩ := (mem_constrThreeSubcodeTwo_iff hq_odd hξ).mp hv
  by_cases hq₂0 : q₂ = 0
  · subst hq₂0; rw [mul_zero] at hq₂
    simp [show v = 0 from TauCeti.codewordToPoly_injective (hq₂.trans (map_zero _).symm)]
  · have hdeg_le : (TauCeti.codewordToPoly v).natDegree ≤ 4 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        by_cases hkm : k < Fintype.card F + 1
        · rw [TauCeti.coeff_codewordToPoly v ⟨k, hkm⟩]; exact hsupp ⟨k, hkm⟩ (show 5 ≤ k by omega)
        · exact TauCeti.coeff_codewordToPoly_of_ge v (by omega)
    have hmul := Polynomial.natDegree_mul (monic_constrThreeGenPolyTwo hq_odd hξ).ne_zero hq₂0
    rw [← hq₂, natDegree_constrThreeGenPolyTwo] at hmul
    rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : q₂.natDegree = 0), mul_comm] at hq₂
    have h1 := TauCeti.coeff_codewordToPoly v ⟨1, by omega⟩
    have h3 := TauCeti.coeff_codewordToPoly v ⟨3, by omega⟩
    rw [hq₂, coeff_C_mul, coeff_constrThreeGenPolyTwo_one, mul_zero] at h1
    rw [hq₂, coeff_C_mul, coeff_constrThreeGenPolyTwo_three, mul_zero] at h3
    exact ⟨h1.symm, h3.symm⟩

/-- Defining equation for `constrThreeCode`. -/
theorem constrThreeCode_def (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeCode F hq_odd hξ =
      TauCeti.cyclicCodeOfGenPoly (2 * Fintype.card F + 2) (constrThreeGenPoly F hq_odd hξ) := by
  rfl

@[simp]
theorem mem_constrThreeCode_iff (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2))
    {c : Fin (2 * Fintype.card F + 2) → F} :
    c ∈ constrThreeCode F hq_odd hξ ↔
      constrThreeGenPoly F hq_odd hξ ∣ TauCeti.codewordToPoly c := by
  rw [constrThreeCode_def, TauCeti.mem_cyclicCodeOfGenPoly]

/-- `constrThreeCode` is a cyclic code of length `2q + 2`. -/
theorem isCyclicCode_constrThreeCode (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    TauCeti.IsCyclicCode (constrThreeCode F hq_odd hξ) := by
  rw [constrThreeCode_def]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (constrThreeGenPoly_dvd hq_odd hξ)

/-- `constrThreeCode` has dimension `2q - 5`. -/
@[simp]
theorem finrank_constrThreeCode (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    Module.finrank F (constrThreeCode F hq_odd hξ) = 2 * Fintype.card F - 5 := by
  have := three_le_card_of_odd_card hq_odd
  rw [constrThreeCode_def, TauCeti.finrank_cyclicCodeOfGenPoly (constrThreeGenPoly_dvd hq_odd hξ),
    natDegree_constrThreeGenPoly]; omega

/-- `constrThreeCode` is nonzero for every odd prime power `q`. -/
theorem constrThreeCode_ne_bot (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeCode F hq_odd hξ ≠ ⊥ := fun hbot ↦ by
  have := three_le_card_of_odd_card hq_odd
  have hfr := finrank_constrThreeCode hq_odd hξ; rw [hbot, finrank_bot] at hfr; omega

/-- **Plotkin-difference (`u + v | u - v`) decomposition of `constrThreeCode`**. -/
theorem constrThreeCode_eq_plotkinDiffJoin (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    constrThreeCode F hq_odd hξ =
      InformationTheory.plotkinDiffJoin (constrThreeSubcodeOne F hq_odd hξ)
        (constrThreeSubcodeTwo F hq_odd hξ) := by
  rw [constrThreeCode_def, constrThreeGenPoly_def, constrThreeSubcodeOne_def,
    constrThreeSubcodeTwo_def]
  exact lem_decomposition_two (two_ne_zero_of_odd_card hq_odd)
    (constrThreeGenPolyOne_dvd hq_odd hξ) (constrThreeGenPolyTwo_dvd hq_odd hξ)

/-- Coordinate `(u + v | u - v)` characterization of membership in `constrThreeCode`. -/
theorem mem_constrThreeCode_iff_exists_subcodes (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2))
    {c : Fin (2 * Fintype.card F + 2) → F} :
    c ∈ constrThreeCode F hq_odd hξ ↔
      ∃ u ∈ constrThreeSubcodeOne F hq_odd hξ, ∃ v ∈ constrThreeSubcodeTwo F hq_odd hξ,
        (∀ i : Fin (Fintype.card F + 1), c ⟨i.1, by omega⟩ = u i + v i) ∧
          (∀ i : Fin (Fintype.card F + 1),
            c ⟨(Fintype.card F + 1) + i.1, by omega⟩ = u i - v i) := by
  rw [constrThreeCode_eq_plotkinDiffJoin hq_odd hξ, InformationTheory.mem_plotkinDiffJoin]

end GenPolyAndCodeAPI

/-! ### 3. Minimum Hamming distance of `C` (Lemma 13) -/

/-- **Lemma 13(1)**: when `q = 3` (`n = 8`),
`constrThreeCode` has minimum Hamming distance `8`. -/
theorem constr3_hammingDistance_eq_eight {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq3 : Fintype.card F = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)).hammingMinDist = 8 := by
  have hξ0 := constrThree_root_ne_zero hξ
  have h8 : ξ ^ 8 = 1 := by simpa only [hq3] using constrThree_root_pow_len hξ
  have h4 : ξ ^ 4 = -1 := by simpa only [hq3] using constrThree_root_pow_half hξ
  refine le_antisymm (Set.hammingMinDist_le_card.trans_eq (by rw [Fintype.card_fin, hq3])) ?_
  rw [constrThreeCode_def]
  refine TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero (b := 5) hξ
    (by omega) (constrThreeGenPoly_dvd hq_odd hξ) (by rw [natDegree_constrThreeGenPoly]; omega)
    fun j hj ↦ ?_
  rcases (by rw [mem_range] at hj; omega :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [show ξ ^ 5 = -ξ by calc ξ ^ 5 = ξ ^ 4 * ξ := by ring
      _ = -ξ := by rw [h4]; ring]
  · simp [show ξ ^ 6 = (ξ ^ 2)⁻¹ from mul_right_cancel₀ (pow_ne_zero 2 hξ0)
      (by rw [inv_mul_cancel₀ (pow_ne_zero 2 hξ0), show ξ ^ 6 * ξ ^ 2 = ξ ^ 8 by ring, h8])]
  · simp [show ξ ^ 7 = ξ⁻¹ from mul_right_cancel₀ hξ0
      (by rw [inv_mul_cancel₀ hξ0, show ξ ^ 7 * ξ = ξ ^ 8 by ring, h8])]
  · simp [h8]
  · simp [show ξ ^ 9 = ξ by calc ξ ^ 9 = ξ ^ 8 * ξ := by ring
      _ = ξ := by rw [h8, one_mul]]
  · simp [show ξ ^ 10 = ξ ^ 2 by calc ξ ^ 10 = ξ ^ 8 * ξ ^ 2 := by ring
      _ = ξ ^ 2 := by rw [h8, one_mul]]
  · simp [show ξ ^ 11 = -ξ⁻¹ from mul_right_cancel₀ hξ0 (by rw [neg_mul, inv_mul_cancel₀ hξ0,
      show ξ ^ 11 * ξ = ξ ^ 8 * ξ ^ 4 by ring, h8, h4, one_mul])]

/-- **Lemma 13(2)**: when `q > 3` (`q ≥ 5` odd),
`constrThreeCode` has minimum Hamming distance `6`. -/
theorem constr3_hammingDistance_eq_six {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq3 : 3 < Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)).hammingMinDist = 6 := by
  set q := Fintype.card F
  have hq5 := five_le_card_of_odd_of_three_lt hq_odd hq3
  have hξ0 := constrThree_root_ne_zero hξ
  have hlen := constrThree_root_pow_len hξ
  have hge : 6 ≤ (constrThreeCode F hq_odd hξ : Set (Fin (2 * q + 2) → F)).hammingMinDist := by
    rw [constrThreeCode_def]
    refine TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero (b := 2 * q)
      hξ (by omega) (constrThreeGenPoly_dvd hq_odd hξ)
      (by rw [natDegree_constrThreeGenPoly]; omega) fun j hj ↦ ?_
    rcases (by rw [mem_range] at hj; omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl
    · rw [add_zero, show ξ ^ (2 * q) = (ξ ^ 2)⁻¹ from mul_right_cancel₀ (pow_ne_zero 2 hξ0)
        (by rw [inv_mul_cancel₀ (pow_ne_zero 2 hξ0), ← pow_add, hlen])]; simp
    · rw [show ξ ^ (2 * q + 1) = ξ⁻¹ from mul_right_cancel₀ hξ0
        (by rw [inv_mul_cancel₀ hξ0, ← pow_succ, hlen])]; simp
    · rw [hlen]; simp
    · rw [show 2 * q + 3 = (2 * q + 2) + 1 by omega, pow_add, hlen, one_mul, pow_one]; simp
    · rw [show 2 * q + 4 = (2 * q + 2) + 2 by omega, pow_add, hlen, one_mul]; simp
  let P : F[X] := (X ^ (q + 1) - 1) * constrThreeGenPolyTwo F hq_odd hξ
  have hXm_mon : (X ^ (q + 1) - 1 : F[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (by omega : q + 1 ≠ 0)
  have hP_deg : P.natDegree < 2 * q + 2 := by
    rw [hXm_mon.natDegree_mul (monic_constrThreeGenPolyTwo hq_odd hξ),
      show (X ^ (q + 1) - 1 : F[X]).natDegree = q + 1 by
        rw [← C_1]; exact natDegree_X_pow_sub_C (a := (1 : F)),
      natDegree_constrThreeGenPolyTwo]; omega
  let w : Fin (2 * q + 2) → F := TauCeti.polyToCodeword (2 * q + 2) P
  have hw_mem : w ∈ constrThreeCode F hq_odd hξ := by
    rw [mem_constrThreeCode_iff, TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hP_deg,
      constrThreeGenPoly_def]
    exact mul_dvd_mul (constrThreeGenPolyOne_dvd hq_odd hξ) dvd_rfl
  have hP_exp : P = X ^ (q + 5) - C (constrThreeBeta F hq_odd hξ) * X ^ (q + 3) + X ^ (q + 1) -
      X ^ 4 + C (constrThreeBeta F hq_odd hξ) * X ^ 2 - 1 := by
    dsimp only [P]; rw [constrThreeGenPolyTwo_eq_quartic hq_odd hξ]
    have hp5 : (X : F[X]) ^ (q + 1) * X ^ 4 = X ^ (q + 5) := by rw [← pow_add]
    have hp3 : (X : F[X]) ^ (q + 1) * X ^ 2 = X ^ (q + 3) := by rw [← pow_add]
    linear_combination hp5 - C (constrThreeBeta F hq_odd hξ) * hp3
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have hc0 : w ⟨0, by omega⟩ = -1 := by
      rw [show w ⟨0, by omega⟩ = P.coeff 0 from TauCeti.polyToCodeword_apply _ _ _, hP_exp]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_one]
      split_ifs <;> first | contradiction | omega | ring
    exact one_ne_zero (neg_eq_zero.mp (hc0.symm.trans (congrFun h0 ⟨0, by omega⟩)))
  let S : Finset (Fin (2 * q + 2)) := {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
    ⟨q + 1, by omega⟩, ⟨q + 3, by omega⟩, ⟨q + 5, by omega⟩}
  have hS_card : S.card ≤ 6 := by
    dsimp only [S]
    iterate 5 refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact le_of_eq (card_singleton _)
  have hw_norm : hammingNorm w ≤ 6 := (card_le_card fun i hi ↦ by
    have hwi := (mem_filter.mp hi).2
    rw [show w i = P.coeff i.1 from TauCeti.polyToCodeword_apply _ _ _, hP_exp] at hwi
    by_contra hnot
    simp only [S, mem_insert, mem_singleton, Fin.ext_iff, not_or] at hnot
    obtain ⟨h0', h2', h4', hq1', hq3', hq5'⟩ := hnot
    exact hwi (by
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_one]
      split_ifs; ring)).trans hS_card
  exact le_antisymm
    ((Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hw_mem hw0).trans hw_norm) hge


end Papers.arxiv_2503_20137
