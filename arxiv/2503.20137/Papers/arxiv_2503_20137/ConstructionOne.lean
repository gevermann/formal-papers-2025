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
# MDS Symbol-Pair Codes with Minimum Pair Distance `7` and Length `4q + 4`

This module formalizes Section 3.1 of Rongxing Qiu and Weijun Fang, *"New constructions of MDS
symbol-pair codes via simple-root cyclic codes"* (`arXiv:2503.20137v1`), constructing simple-root
cyclic Maximum Distance Separable (MDS) symbol-pair codes of length `n = 4q + 4`, dimension
`4q - 1`, minimum Hamming distance `4`, and minimum symbol-pair distance `d_P = 7` over any finite
field `F` of cardinality `q ≡ 1 (mod 4)`:

1. **Primitive root arithmetic and code construction (`constrOneGenPoly`, `constrOneCode`)**:
   divisibility `4q + 4 ∣ q ^ 2 - 1`, Frobenius/order identities and pairwise distinctness of the
   five roots `1, -1, ξ, ξ ^ q, ξ ^ (q + 1)` of a primitive `(4q + 4)`-th root of unity `ξ : E`,
   and the degree-`5` generator polynomial `constrOneGenPoly` and cyclic code `constrOneCode`.
2. **Minimum Hamming distance `4` (`constr1_hammingDistance`)**: Hartmann–Tzeng lower bound on
   `{1, ξ, ξ ^ q, ξ ^ (q + 1)}` matched by `(X ^ 4 - 1) * (X ^ (2q + 2) + 1)`.
3. **Two-run exclusions and MDS optimality (`constr1_no_three_one_run`, `constr1_no_two_two_run`,
   `thm_constrOne_mds`, `exists_constrOne_mds`, `exists_constrOne_mds_zmod_five`)**: exclusion of
   `IsTwoRunForm 3 r 1` and `IsTwoRunForm 2 r 2` (`1 ≤ r ≤ n - 5`), exact pair distance `7`, linear
   and nonlinear MDS symbol-pair optimality, unconditional existence, and a `ZMod 5` witness.

## Main declarations

* `Papers.arxiv_2503_20137.four_mul_card_add_four_dvd_card_sq_sub_one`,
  `Papers.arxiv_2503_20137.constrOne_pow_card_sq`,
  `Papers.arxiv_2503_20137.constrOne_pow_card_add_one_pow_card`,
  `Papers.arxiv_2503_20137.constrOne_pow_card_add_one_pow_four`,
  `Papers.arxiv_2503_20137.constrOne_pow_two_mul_card_add_two`,
  `Papers.arxiv_2503_20137.constrOne_roots_nodup`.
* `Papers.arxiv_2503_20137.constrOneGenPoly`, `Papers.arxiv_2503_20137.map_constrOneGenPoly`,
  `Papers.arxiv_2503_20137.constrOneGenPoly_dvd_X_pow_sub_one`,
  `Papers.arxiv_2503_20137.constrOneCode`, `Papers.arxiv_2503_20137.isCyclicCode_constrOneCode`,
  `Papers.arxiv_2503_20137.finrank_constrOneCode`.
* `Papers.arxiv_2503_20137.constr1_hammingDistance`,
  `Papers.arxiv_2503_20137.constr1_no_three_one_run`,
  `Papers.arxiv_2503_20137.constr1_no_two_two_run`.
* `Papers.arxiv_2503_20137.not_isMDS_constrOneCode`,
  `Papers.arxiv_2503_20137.bSymbolMinDist_constrOneCode`,
  `Papers.arxiv_2503_20137.isLinearBSymbolMDS_constrOneCode`,
  `Papers.arxiv_2503_20137.isBSymbolMDS_constrOneCode`,
  `Papers.arxiv_2503_20137.thm_constrOne_mds`, `Papers.arxiv_2503_20137.exists_constrOne_mds`,
  `Papers.arxiv_2503_20137.exists_constrOne_mds_zmod_five`.

## Source correspondence

* `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`, Section 3.1):
  * Lines `376–378`: `four_mul_card_add_four_dvd_card_sq_sub_one`, `constrOneGenPoly`,
    `constrOneCode`, `isCyclicCode_constrOneCode`, `finrank_constrOneCode`.
  * `\label{constr1::hammingdistance}`: `constr1_hammingDistance`.
  * `\label{lemma6}`: `constr1_no_three_one_run`.
  * `\label{lemma7}`: `constr1_no_two_two_run`.
  * `\label{Thm:theorem1}`: `bSymbolMinDist_constrOneCode`, `isLinearBSymbolMDS_constrOneCode`,
    `isBSymbolMDS_constrOneCode`, `thm_constrOne_mds`, `exists_constrOne_mds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20137

open Polynomial Finset

/-! ### 1. Primitive root arithmetic, generator polynomial, and cyclic code -/

/-- For any finite type `F` with `Fintype.card F % 4 = 1`, `4 * Fintype.card F + 4` divides
`Fintype.card F ^ 2 - 1`. -/
theorem four_mul_card_add_four_dvd_card_sq_sub_one {F : Type*} [Fintype F]
    (hq : Fintype.card F % 4 = 1) :
    4 * Fintype.card F + 4 ∣ Fintype.card F ^ 2 - 1 := by
  let k : ℕ := Fintype.card F / 4
  have hq_eq : Fintype.card F = 4 * k + 1 := by omega
  refine ⟨k, ?_⟩
  rw [hq_eq]
  have hid : (4 * k + 1) ^ 2 = (4 * (4 * k + 1) + 4) * k + 1 := by ring
  omega

/-- Over a finite field `F` with `Fintype.card F % 4 = 1`, any primitive
`(4 * Fintype.card F + 4)`-th root of unity `ξ` in a field `E` satisfies
`ξ ^ (Fintype.card F ^ 2) = ξ`. -/
theorem constrOne_pow_card_sq {F E : Type*} [Field F] [Fintype F] [Field E]
    (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    ξ ^ (Fintype.card F ^ 2) = ξ := by
  let q := Fintype.card F
  obtain ⟨_, hq5⟩ : Odd q ∧ 5 ≤ q := odd_card_of_mod_four_eq_one hq
  obtain ⟨k, hk⟩ : 4 * q + 4 ∣ q ^ 2 - 1 := four_mul_card_add_four_dvd_card_sq_sub_one hq
  have h1 : 1 ≤ q ^ 2 := by nlinarith
  have hsq : q ^ 2 = (4 * q + 4) * k + 1 := by omega
  rw [hsq, pow_add, pow_mul, hξ.pow_eq_one, one_pow, one_mul, pow_one]

/-- Over a finite field `F` with `Fintype.card F % 4 = 1`, if `ξ : E` is a primitive
`(4 * Fintype.card F + 4)`-th root of unity, then `ξ ^ (Fintype.card F + 1)` is fixed by raising to
the `Fintype.card F`-th power. -/
theorem constrOne_pow_card_add_one_pow_card {F E : Type*} [Field F] [Fintype F] [Field E]
    (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    (ξ ^ (Fintype.card F + 1)) ^ Fintype.card F = ξ ^ (Fintype.card F + 1) := by
  let q := Fintype.card F
  obtain ⟨_, hq5⟩ : Odd q ∧ 5 ≤ q := odd_card_of_mod_four_eq_one hq
  obtain ⟨k, hk⟩ : 4 * q + 4 ∣ q ^ 2 - 1 := four_mul_card_add_four_dvd_card_sq_sub_one hq
  have h1 : 1 ≤ q ^ 2 := by nlinarith
  have hexp : (q + 1) * q = (q + 1) + (4 * q + 4) * k := by
    rw [show (q + 1) * q = (q + 1) + (q ^ 2 - 1) by zify [h1]; ring, hk]
  rw [← pow_mul, hexp, pow_add, pow_mul, hξ.pow_eq_one, one_pow, mul_one]

/-- For any primitive `(4 * Fintype.card F + 4)`-th root of unity `ξ` in a commutative monoid `E`,
`(ξ ^ (Fintype.card F + 1)) ^ 4 = 1`. -/
theorem constrOne_pow_card_add_one_pow_four (F : Type*) [Fintype F] {E : Type*} [CommMonoid E]
    {ξ : E} (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    (ξ ^ (Fintype.card F + 1)) ^ 4 = 1 := by
  rw [← pow_mul, show (Fintype.card F + 1) * 4 = 4 * Fintype.card F + 4 by ring, hξ.pow_eq_one]

/-- For any primitive `(4 * Fintype.card F + 4)`-th root of unity `ξ` in a field `E`,
`ξ ^ (2 * Fintype.card F + 2) = -1`. -/
theorem constrOne_pow_two_mul_card_add_two (F : Type*) [Fintype F] {E : Type*} [Field E] {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    ξ ^ (2 * Fintype.card F + 2) = -1 := by
  let q := Fintype.card F
  have hsq : (ξ ^ (2 * q + 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (2 * q + 2) * 2 = 4 * q + 4 by ring, hξ.pow_eq_one]
  refine (sq_eq_one_iff.mp hsq).resolve_left fun h1 ↦ ?_
  have hle := Nat.le_of_dvd (by omega) (hξ.dvd_of_pow_eq_one (2 * q + 2) h1)
  omega

private lemma pow_card_pow_two_mul_card_add_two {F E : Type*} [Fintype F] [Field E]
    (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    (ξ ^ Fintype.card F) ^ (2 * Fintype.card F + 2) = -1 := by
  let k : ℕ := Fintype.card F / 4
  have hq_eq : Fintype.card F = 4 * k + 1 := by omega
  have hexp : Fintype.card F * (2 * Fintype.card F + 2) =
      (2 * Fintype.card F + 2) + (4 * Fintype.card F + 4) * (2 * k) := by rw [hq_eq]; ring
  rw [← pow_mul, hexp, pow_add, pow_mul, hξ.pow_eq_one, one_pow, mul_one]
  exact constrOne_pow_two_mul_card_add_two F hξ

/-- Over a finite field `F` with `Fintype.card F % 4 = 1`, if `ξ` is a primitive
`(4 * Fintype.card F + 4)`-th root of unity in a field `E`, then
`1, -1, ξ, ξ ^ Fintype.card F, ξ ^ (Fintype.card F + 1)` are pairwise distinct
`(4 * Fintype.card F + 4)`-th roots of unity. -/
theorem constrOne_roots_nodup {F E : Type*} [Field F] [Fintype F] [Field E]
    (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    ([1, -1, ξ, ξ ^ Fintype.card F, ξ ^ (Fintype.card F + 1)] : List E).Nodup ∧
      ∀ r ∈ ([1, -1, ξ, ξ ^ Fintype.card F, ξ ^ (Fintype.card F + 1)] : List E),
        r ^ (4 * Fintype.card F + 4) = 1 := by
  let q := Fintype.card F
  let n := 4 * q + 4
  obtain ⟨_, hq5⟩ : Odd q ∧ 5 ≤ q := odd_card_of_mod_four_eq_one hq
  have hp_ne : ∀ i j : ℕ, i < n → j < n → i ≠ j → ξ ^ i ≠ ξ ^ j :=
    fun i j hi hj hne hpow ↦ hne (hξ.pow_inj hi hj hpow)
  have h0 : (1 : E) = ξ ^ 0 := (pow_zero ξ).symm
  have h1 : ξ = ξ ^ 1 := (pow_one ξ).symm
  have hneg1 : (-1 : E) = ξ ^ (2 * q + 2) := (constrOne_pow_two_mul_card_add_two F hξ).symm
  refine ⟨?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_singleton, and_true]
    exact ⟨⟨fun h ↦ hp_ne 0 (2 * q + 2) (by omega) (by omega) (by omega)
          (h0.symm.trans (h.trans hneg1)),
        fun h ↦ hp_ne 0 1 (by omega) (by omega) (by omega) (h0.symm.trans (h.trans h1)),
        fun h ↦ hp_ne 0 q (by omega) (by omega) (by omega) (h0.symm.trans h),
        fun h ↦ hp_ne 0 (q + 1) (by omega) (by omega) (by omega) (h0.symm.trans h)⟩,
      ⟨fun h ↦ hp_ne (2 * q + 2) 1 (by omega) (by omega) (by omega)
          (hneg1.symm.trans (h.trans h1)),
        fun h ↦ hp_ne (2 * q + 2) q (by omega) (by omega) (by omega) (hneg1.symm.trans h),
        fun h ↦ hp_ne (2 * q + 2) (q + 1) (by omega) (by omega) (by omega)
          (hneg1.symm.trans h)⟩,
      ⟨fun h ↦ hp_ne 1 q (by omega) (by omega) (by omega) (h1.symm.trans h),
        fun h ↦ hp_ne 1 (q + 1) (by omega) (by omega) (by omega) (h1.symm.trans h)⟩,
      hp_ne q (q + 1) (by omega) (by omega) (by omega)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl | rfl)
    · exact one_pow n
    · exact Even.neg_one_pow ⟨2 * q + 2, by omega⟩
    · exact hξ.pow_eq_one
    · rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
    · rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]

/-- The degree-`5` monic generator polynomial in `F[X]` whose extension to `E[X]` factors as
`(X - 1) * (X + 1) * (X - C ξ) * (X - C (ξ ^ q)) * (X - C (ξ ^ (q + 1)))` for `q = Fintype.card F`
with `q % 4 = 1` and a primitive `(4q + 4)`-th root of unity `ξ : E`. -/
noncomputable def constrOneGenPoly (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) : F[X] :=
  (X - 1) * (X + 1) * quadConjFactorOverBase F (constrOne_pow_card_sq hq hξ) *
    linearFactorOverBase F (constrOne_pow_card_add_one_pow_card hq hξ)

/-- The cyclic code over `F` of length `4 * Fintype.card F + 4` generated by
`constrOneGenPoly F hq hξ`. -/
noncomputable def constrOneCode (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    TauCeti.LinearCode F (Fin (4 * Fintype.card F + 4)) :=
  TauCeti.cyclicCodeOfGenPoly (4 * Fintype.card F + 4) (constrOneGenPoly F hq hξ)

section GenPolyAndCodeAPI

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Definitional expansion of `constrOneGenPoly`. -/
theorem constrOneGenPoly_def (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    constrOneGenPoly F hq hξ =
      (X - 1) * (X + 1) * quadConjFactorOverBase F (constrOne_pow_card_sq hq hξ) *
        linearFactorOverBase F (constrOne_pow_card_add_one_pow_card hq hξ) := by rfl

/-- Mapping `constrOneGenPoly F hq hξ` to `E[X]` splits it into five linear factors. -/
@[simp]
theorem map_constrOneGenPoly (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    (constrOneGenPoly F hq hξ).map (algebraMap F E) =
      (X - 1) * (X + 1) * (X - C ξ) * (X - C (ξ ^ Fintype.card F)) *
        (X - C (ξ ^ (Fintype.card F + 1))) := by
  rw [constrOneGenPoly_def, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
    map_quadConjFactorOverBase, map_linearFactorOverBase]
  ring

private lemma constrOneGenPoly_props (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    (constrOneGenPoly F hq hξ ∣ X ^ (4 * Fintype.card F + 4) - 1) ∧
      (constrOneGenPoly F hq hξ).Monic ∧
      (constrOneGenPoly F hq hξ).natDegree = 5 ∧
      ∀ x : E, aeval x (constrOneGenPoly F hq hξ) = 0 ↔
        x = 1 ∨ x = -1 ∨ x = ξ ∨ x = ξ ^ Fintype.card F ∨ x = ξ ^ (Fintype.card F + 1) := by
  classical
  obtain ⟨hnodup, hpowL⟩ := constrOne_roots_nodup hq hξ
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnodup
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_singleton,
    and_true] at hnodup
  obtain ⟨⟨h1_n1, h1_ξ, h1_ξq, h1_ξq1⟩, ⟨hn1_ξ, hn1_ξq, hn1_ξq1⟩, ⟨hξ_ξq, hξ_ξq1⟩,
    hξq_ξq1⟩ := hnodup
  let R : Finset E := {1, -1, ξ, ξ ^ Fintype.card F, ξ ^ (Fintype.card F + 1)}
  have hm1 : (1 : E) ∉ ({-1, ξ, ξ ^ Fintype.card F, ξ ^ (Fintype.card F + 1)} : Finset E) := by
    simp [h1_n1, h1_ξ, h1_ξq, h1_ξq1]
  have hm2 : (-1 : E) ∉ ({ξ, ξ ^ Fintype.card F, ξ ^ (Fintype.card F + 1)} : Finset E) := by
    simp [hn1_ξ, hn1_ξq, hn1_ξq1]
  have hm3 : ξ ∉ ({ξ ^ Fintype.card F, ξ ^ (Fintype.card F + 1)} : Finset E) := by
    simp [hξ_ξq, hξ_ξq1]
  have hm4 : ξ ^ Fintype.card F ∉ ({ξ ^ (Fintype.card F + 1)} : Finset E) := by simp [hξq_ξq1]
  have hcard : R.card = 5 := by
    dsimp only [R]
    rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
      Finset.card_insert_of_notMem hm3, Finset.card_insert_of_notMem hm4, Finset.card_singleton]
  have hmap_prod : (constrOneGenPoly F hq hξ).map (algebraMap F E) = ∏ r ∈ R, (X - C r) := by
    dsimp only [R]
    rw [Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_insert hm3,
      Finset.prod_insert hm4, Finset.prod_singleton, C_neg, C_1, sub_neg_eq_add,
      map_constrOneGenPoly]
    ring
  have hpow : ∀ r ∈ R, r ^ (4 * Fintype.card F + 4) = 1 := fun r hr ↦
    hpowL r (by simpa only [R, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false] using hr)
  obtain ⟨hdvd, hmonic, hdeg, haeval⟩ := dvd_X_pow_sub_one_of_map_eq_prod hmap_prod hpow
  refine ⟨hdvd, hmonic, hdeg.trans hcard, fun x ↦ (haeval x).trans ?_⟩
  simp only [R, Finset.mem_insert, Finset.mem_singleton]

/-- `constrOneGenPoly F hq hξ` divides `X ^ (4 * Fintype.card F + 4) - 1` in `F[X]`. -/
theorem constrOneGenPoly_dvd_X_pow_sub_one (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    constrOneGenPoly F hq hξ ∣ X ^ (4 * Fintype.card F + 4) - 1 :=
  (constrOneGenPoly_props hq hξ).1

/-- `constrOneGenPoly F hq hξ` is monic. -/
@[simp]
theorem monic_constrOneGenPoly (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    (constrOneGenPoly F hq hξ).Monic :=
  (constrOneGenPoly_props hq hξ).2.1

/-- `constrOneGenPoly F hq hξ` has degree `5`. -/
@[simp]
theorem natDegree_constrOneGenPoly (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    (constrOneGenPoly F hq hξ).natDegree = 5 :=
  (constrOneGenPoly_props hq hξ).2.2.1

/-- Evaluation of `constrOneGenPoly F hq hξ` at `x : E`. -/
@[simp]
theorem aeval_constrOneGenPoly (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) (x : E) :
    aeval x (constrOneGenPoly F hq hξ) =
      (x - 1) * (x + 1) * (x - ξ) * (x - ξ ^ Fintype.card F) *
        (x - ξ ^ (Fintype.card F + 1)) := by
  rw [← eval_map_algebraMap, map_constrOneGenPoly]
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_one, eval_C]

/-- Root characterization of `constrOneGenPoly F hq hξ` in `E`. -/
theorem aeval_constrOneGenPoly_eq_zero_iff (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) (x : E) :
    aeval x (constrOneGenPoly F hq hξ) = 0 ↔
      x = 1 ∨ x = -1 ∨ x = ξ ∨ x = ξ ^ Fintype.card F ∨ x = ξ ^ (Fintype.card F + 1) :=
  (constrOneGenPoly_props hq hξ).2.2.2 x

/-- Definitional expansion of `constrOneCode`. -/
theorem constrOneCode_def (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    constrOneCode F hq hξ =
      TauCeti.cyclicCodeOfGenPoly (4 * Fintype.card F + 4) (constrOneGenPoly F hq hξ) := by rfl

/-- Membership in `constrOneCode F hq hξ` via divisibility by `constrOneGenPoly F hq hξ`. -/
@[simp]
theorem mem_constrOneCode (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4))
    {c : Fin (4 * Fintype.card F + 4) → F} :
    c ∈ constrOneCode F hq hξ ↔ constrOneGenPoly F hq hξ ∣ TauCeti.codewordToPoly c := by
  rw [constrOneCode_def, TauCeti.mem_cyclicCodeOfGenPoly]

/-- `constrOneCode F hq hξ` is a cyclic linear code over `F`. -/
theorem isCyclicCode_constrOneCode (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    TauCeti.IsCyclicCode (constrOneCode F hq hξ) := by
  have : NeZero (4 * Fintype.card F + 4) := ⟨by omega⟩
  rw [constrOneCode_def]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (constrOneGenPoly_dvd_X_pow_sub_one hq hξ)

/-- `constrOneCode F hq hξ` has `F`-dimension `4 * Fintype.card F - 1`. -/
@[simp]
theorem finrank_constrOneCode (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    Module.finrank F (constrOneCode F hq hξ) = 4 * Fintype.card F - 1 := by
  obtain ⟨_, hq5⟩ := odd_card_of_mod_four_eq_one hq
  have : NeZero (4 * Fintype.card F + 4) := ⟨by omega⟩
  rw [constrOneCode_def,
    TauCeti.finrank_cyclicCodeOfGenPoly (constrOneGenPoly_dvd_X_pow_sub_one hq hξ),
    natDegree_constrOneGenPoly hq hξ]
  omega

/-- `constrOneCode F hq hξ` is a nonzero linear code. -/
theorem constrOneCode_ne_bot (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    constrOneCode F hq hξ ≠ ⊥ := by
  obtain ⟨_, hq5⟩ := odd_card_of_mod_four_eq_one hq
  intro hbot
  have hfr := finrank_constrOneCode hq hξ
  rw [hbot, finrank_bot] at hfr
  omega

end GenPolyAndCodeAPI

/-! ### 2. Minimum Hamming distance `4` -/

private lemma constrOneGenPoly_dvd_weight_four_witness {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    constrOneGenPoly F hq hξ ∣
      (X ^ 4 - 1 : F[X]) * (X ^ (2 * Fintype.card F + 2) + 1) := by
  classical
  obtain ⟨hnodup, _⟩ := constrOne_roots_nodup hq hξ
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnodup
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_singleton,
    and_true] at hnodup
  obtain ⟨⟨h1_n1, _, _, h1_ξq1⟩, ⟨_, _, hn1_ξq1⟩, ⟨hξ_ξq, _⟩, _⟩ := hnodup
  let f₁ : F[X] := (X - 1) * (X + 1) *
    linearFactorOverBase F (constrOne_pow_card_add_one_pow_card hq hξ)
  let R₁ : Finset E := {1, -1, ξ ^ (Fintype.card F + 1)}
  have hm1 : (1 : E) ∉ ({-1, ξ ^ (Fintype.card F + 1)} : Finset E) := by simp [h1_n1, h1_ξq1]
  have hm2 : (-1 : E) ∉ ({ξ ^ (Fintype.card F + 1)} : Finset E) := by simp [hn1_ξq1]
  have hf₁_map : f₁.map (algebraMap F E) = ∏ r ∈ R₁, (X - C r) := by
    dsimp only [f₁, R₁]
    rw [Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_singleton, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, map_linearFactorOverBase, C_neg, C_1, sub_neg_eq_add]
    ring
  have hf₁_dvd : f₁ ∣ X ^ 4 - 1 :=
    (dvd_X_pow_sub_one_of_map_eq_prod hf₁_map fun r hr ↦ by
      simp only [R₁, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact one_pow 4
      · norm_num
      · exact constrOne_pow_card_add_one_pow_four F hξ).1
  let f₂ : F[X] := quadConjFactorOverBase F (constrOne_pow_card_sq hq hξ)
  let R₂ : Finset E := {ξ, ξ ^ Fintype.card F}
  have hm3 : ξ ∉ ({ξ ^ Fintype.card F} : Finset E) := by simp [hξ_ξq]
  have hf₂_map : f₂.map (algebraMap F E) = ∏ r ∈ R₂, (X - C r) := by
    dsimp only [f₂, R₂]
    rw [Finset.prod_insert hm3, Finset.prod_singleton, map_quadConjFactorOverBase]
  have hf₂_dvd : f₂ ∣ X ^ (2 * Fintype.card F + 2) + 1 :=
    (dvd_X_pow_add_one_of_map_eq_prod hf₂_map fun r hr ↦ by
      simp only [R₂, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact constrOne_pow_two_mul_card_add_two F hξ
      · exact pow_card_pow_two_mul_card_add_two hq hξ).1
  rw [show constrOneGenPoly F hq hξ = f₁ * f₂ by rw [constrOneGenPoly_def]; ring]
  exact mul_dvd_mul hf₁_dvd hf₂_dvd

/-- The cyclic code `constrOneCode F hq hξ` has minimum Hamming distance `4`. -/
theorem constr1_hammingDistance {F : Type*} [Field F] [Fintype F] [DecidableEq F] {E : Type*}
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    (constrOneCode F hq hξ : Set (Fin (4 * Fintype.card F + 4) → F)).hammingMinDist = 4 := by
  let q := Fintype.card F
  let n := 4 * q + 4
  obtain ⟨_, hq5⟩ : Odd q ∧ 5 ≤ q := odd_card_of_mod_four_eq_one hq
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · let wPoly : F[X] := (X ^ 4 - 1) * (X ^ (2 * q + 2) + 1)
    have hw_exp : wPoly = X ^ (2 * q + 6) - X ^ (2 * q + 2) + X ^ 4 - 1 := by
      have hmul : (X : F[X]) ^ 4 * X ^ (2 * q + 2) = X ^ (2 * q + 6) := by
        rw [← pow_add, show 4 + (2 * q + 2) = 2 * q + 6 by omega]
      dsimp only [wPoly]; linear_combination hmul
    have hw_coeff : ∀ k : ℕ, wPoly.coeff k =
        (if k = 2 * q + 6 then 1 else 0) - (if k = 2 * q + 2 then 1 else 0) +
          (if k = 4 then 1 else 0) - (if k = 0 then 1 else 0) := fun k ↦ by
      rw [hw_exp, coeff_sub, coeff_add, coeff_sub, coeff_X_pow, coeff_X_pow, coeff_X_pow, coeff_one]
    have hw_deg : wPoly.natDegree < n := by
      refine lt_of_le_of_lt (b := 2 * q + 6)
        (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) (by omega)
      rw [hw_coeff k]
      simp [show k ≠ 2 * q + 6 by omega, show k ≠ 2 * q + 2 by omega, show k ≠ 4 by omega,
        show k ≠ 0 by omega]
    let w : Fin n → F := TauCeti.polyToCodeword n wPoly
    have hw_mem : w ∈ constrOneCode F hq hξ := by
      rw [mem_constrOneCode, TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt hw_deg]
      exact constrOneGenPoly_dvd_weight_four_witness hq hξ
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₄ : Fin n := ⟨4, by omega⟩
    let i₂ : Fin n := ⟨2 * q + 2, by omega⟩
    let i₆ : Fin n := ⟨2 * q + 6, by omega⟩
    have hsupp : (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0) = {i₀, i₄, i₂, i₆} := by
      ext i
      simp only [w, TauCeti.polyToCodeword_apply, hw_coeff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      change _ ≠ (0 : F) ↔ i.1 = 0 ∨ i.1 = 4 ∨ i.1 = 2 * q + 2 ∨ i.1 = 2 * q + 6
      rcases eq_or_ne i.1 0 with h0 | h0
      · simp [h0]
      rcases eq_or_ne i.1 4 with h4 | h4
      · simp [h4, show (4 : ℕ) ≠ 2 * q + 2 by omega]
      rcases eq_or_ne i.1 (2 * q + 2) with h2 | h2
      · simp [h2, show 2 * q + 2 ≠ 4 by omega]
      rcases eq_or_ne i.1 (2 * q + 6) with h6 | h6
      · simp [h6, show 2 * q + 6 ≠ 4 by omega]
      simp [h0, h4, h2, h6]
    have hw_wt : hammingNorm w = 4 := by
      rw [hammingNorm, hsupp, Finset.card_insert_of_notMem (by simp [i₀, i₄, i₂, i₆, Fin.ext_iff]),
        Finset.card_insert_of_notMem
          (by simp [i₄, i₂, i₆, Fin.ext_iff, show 4 ≠ 2 * q + 2 by omega]),
        Finset.card_insert_of_notMem (by simp [i₂, i₆, Fin.ext_iff]), Finset.card_singleton]
    exact (Set.hammingMinDist_le_hammingNorm (constrOneCode F hq hξ).zero_mem hw_mem
      (hammingNorm_pos_iff.mp (by omega))).trans_eq hw_wt
  · have hcop4 : Nat.Coprime q 4 := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec 4 q, hq]; decide
    have hgcd : Nat.gcd q n < 3 := by
      have hcop := hcop4.mul_right (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q))
      rw [show n = 4 * (q + 1) by dsimp only [n]; ring, hcop.gcd_eq_one]; omega
    rw [constrOneCode_def]
    refine lem_ht_bound hξ (a := 0) (b := q) (δ := 3) (s := 1) (by omega) hgcd
      (constrOneCode_ne_bot hq hξ) fun k hk j hj ↦ ?_
    rw [aeval_constrOneGenPoly_eq_zero_iff]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp
    · right; right; right; left; rw [show 0 + 0 + 1 * q = Fintype.card F by omega]
    · simp
    · right; right; right; right; rw [show 0 + 1 + 1 * q = Fintype.card F + 1 by omega]

/-! ### 3. Nonexistence of `(3, 1)` and `(2, 2)` two-run codewords -/

private lemma aeval_eq_zero_of_mem_constrOneCode {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4))
    {c : Fin (4 * Fintype.card F + 4) → F} (hc : c ∈ constrOneCode F hq hξ) {x : E}
    (hx : x = 1 ∨ x = -1 ∨ x = ξ ∨ x = ξ ^ Fintype.card F ∨ x = ξ ^ (Fintype.card F + 1)) :
    aeval x (TauCeti.codewordToPoly c) = 0 := by
  obtain ⟨p, hp⟩ := (mem_constrOneCode hq hξ).mp hc
  rw [hp, map_mul, (aeval_constrOneGenPoly_eq_zero_iff hq hξ x).mpr hx, zero_mul]

private lemma solve_four_term_sign_system {F : Type*} [CommRing F] [NoZeroDivisors F]
    (h2 : (2 : F) ≠ 0) {c₁ u v : F} (h1 : 1 + c₁ + u + v = 0) (h2eq : 1 - c₁ + u - v = 0) :
    u = -1 ∧ v = -c₁ := by
  have hu : u = -1 := by
    have h : (2 : F) * (1 + u) = 0 := by linear_combination h1 + h2eq
    have h0 : 1 + u = 0 := mul_left_cancel₀ h2 (h.trans (mul_zero 2).symm)
    linear_combination h0
  have hv : v = -c₁ := by
    have h : (2 : F) * (c₁ + v) = 0 := by linear_combination h1 - h2eq
    have h0 : c₁ + v = 0 := mul_left_cancel₀ h2 (h.trans (mul_zero 2).symm)
    linear_combination h0
  exact ⟨hu, hv⟩

private lemma pow_card_add_one_pow_even_mod_four (F : Type*) [Fintype F] {E : Type*} [Field E]
    {ξ : E} (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    ∀ {m : ℕ},
      (m % 4 = 0 → (ξ ^ (Fintype.card F + 1)) ^ m = 1) ∧
        (m % 4 = 2 → (ξ ^ (Fintype.card F + 1)) ^ m = -1) := fun {m} ↦
  ⟨fun _ ↦ by
      rw [show m = 4 * (m / 4) by omega, pow_mul, constrOne_pow_card_add_one_pow_four F hξ,
        one_pow],
    fun _ ↦ by
      rw [show m = 4 * (m / 4) + 2 by omega, pow_add, pow_mul,
        constrOne_pow_card_add_one_pow_four F hξ, one_pow, one_mul, ← pow_mul,
        show (Fintype.card F + 1) * 2 = 2 * Fintype.card F + 2 by ring,
        constrOne_pow_two_mul_card_add_two F hξ]⟩

private lemma constr1_three_one_mod_three_false {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) {ℓ : ℕ} (hℓ_gt : 1 < ℓ)
    (hℓ_lt : ℓ < 4 * Fintype.card F + 4) (hmod3 : ℓ % 4 = 3) {c₁ : F}
    (heqξ : 1 - ξ ^ 2 + algebraMap F E c₁ * (ξ - ξ ^ ℓ) = 0)
    (heqξq1 : 1 - ξ ^ (2 * Fintype.card F + 2) +
      algebraMap F E c₁ * ξ ^ (Fintype.card F + 1) *
        (1 - (ξ ^ (Fintype.card F + 1)) ^ (ℓ - 1)) = 0) :
    False := by
  let q := Fintype.card F
  obtain ⟨hodd, hq5⟩ : Odd q ∧ 5 ≤ q := odd_card_of_mod_four_eq_one hq
  have h2E : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr
        (two_ne_zero_of_odd_card hodd)
  let a₁ : E := algebraMap F E c₁
  have hp3 : (ξ ^ (q + 1)) ^ (ℓ - 1) = -1 :=
    (pow_card_add_one_pow_even_mod_four F hξ).2 (by omega)
  have hξ2q2 : ξ ^ (2 * q + 2) = -1 := constrOne_pow_two_mul_card_add_two F hξ
  have hξ_ne : ξ ≠ 0 := hξ.ne_zero (by omega)
  have hξq1_ne : ξ ^ (q + 1) ≠ 0 := pow_ne_zero _ hξ_ne
  have hξℓ_sub_ne : ξ ^ ℓ - ξ ≠ 0 := sub_ne_zero.mpr fun h ↦
    absurd (hξ.pow_inj hℓ_lt (by omega) (h.trans (pow_one ξ).symm)) (Nat.ne_of_gt hℓ_gt)
  have ha₁_prod : a₁ * ξ ^ (q + 1) = -1 := by
    rw [hp3, hξ2q2] at heqξq1
    have h2mul : (2 : E) * (1 + a₁ * ξ ^ (q + 1)) = 0 := by
      dsimp only [a₁]; linear_combination heqξq1
    have h0 : 1 + a₁ * ξ ^ (q + 1) = 0 := mul_left_cancel₀ h2E (h2mul.trans (mul_zero 2).symm)
    linear_combination h0
  have ha₁_div1 : a₁ = (1 - ξ ^ 2) / (ξ ^ ℓ - ξ) := by
    rw [eq_div_iff hξℓ_sub_ne]; dsimp only [a₁]; linear_combination -heqξ
  have ha₁_div2 : a₁ = -1 / ξ ^ (q + 1) := (eq_div_iff hξq1_ne).mpr ha₁_prod
  have hfrac_eq : (ξ ^ 2 - 1) / (ξ ^ ℓ - ξ) = 1 / ξ ^ (q + 1) := by
    calc (ξ ^ 2 - 1) / (ξ ^ ℓ - ξ) = -((1 - ξ ^ 2) / (ξ ^ ℓ - ξ)) := by ring
      _ = -(-1 / ξ ^ (q + 1)) := congrArg Neg.neg (ha₁_div1.symm.trans ha₁_div2)
      _ = 1 / ξ ^ (q + 1) := by ring
  have heq3 : ξ ^ ℓ = ξ ^ (q + 1) * (ξ ^ 2 - 1) + ξ := by
    have hcross := (div_eq_div_iff hξℓ_sub_ne hξq1_ne).mp hfrac_eq
    linear_combination -hcross
  have hFrob := congrArg (FiniteField.frobeniusAlgHom F E) heqξ
  simp only [map_add, map_sub, map_mul, map_one, map_pow, AlgHom.commutes, map_zero] at hFrob
  change 1 - (ξ ^ q) ^ 2 + a₁ * (ξ ^ q - (ξ ^ q) ^ ℓ) = 0 at hFrob
  have hξ2q_mul : (1 - (ξ ^ q) ^ 2) * ξ ^ 2 = 1 + ξ ^ 2 := by
    have hp : (ξ ^ q) ^ 2 * ξ ^ 2 = -1 := by
      rw [← pow_mul, ← pow_add, show q * 2 + 2 = 2 * q + 2 by ring, hξ2q2]
    linear_combination -hp
  have hξqℓ_mul : (ξ ^ q - (ξ ^ q) ^ ℓ) * ξ ^ (ℓ - 1) = ξ ^ q * (1 + ξ ^ (ℓ - 1)) := by
    have hp_split : (ξ ^ q) ^ ℓ = ξ ^ q * (ξ ^ q) ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega]
      rw [pow_add, pow_one]
    have hp_prod : (ξ ^ q) ^ (ℓ - 1) * ξ ^ (ℓ - 1) = -1 := by
      rw [← pow_mul, ← pow_add, show q * (ℓ - 1) + (ℓ - 1) = (q + 1) * (ℓ - 1) by ring, pow_mul,
        hp3]
    rw [hp_split]; linear_combination -ξ ^ q * hp_prod
  have hℓ_split : ξ ^ (ℓ - 1) * ξ = ξ ^ ℓ := by rw [← pow_succ, show ℓ - 1 + 1 = ℓ by omega]
  have heq4 : (1 + ξ ^ 2) * ξ ^ ℓ = (1 + ξ ^ (ℓ - 1)) * ξ ^ 2 := by
    have hmul := congrArg (fun z : E ↦ z * (ξ ^ 2 * ξ ^ (ℓ - 1) * ξ)) hFrob
    rw [zero_mul, add_mul] at hmul
    have ht1 : (1 - (ξ ^ q) ^ 2) * (ξ ^ 2 * ξ ^ (ℓ - 1) * ξ) = (1 + ξ ^ 2) * ξ ^ ℓ := by
      calc (1 - (ξ ^ q) ^ 2) * (ξ ^ 2 * ξ ^ (ℓ - 1) * ξ)
          = ((1 - (ξ ^ q) ^ 2) * ξ ^ 2) * (ξ ^ (ℓ - 1) * ξ) := by ring
        _ = (1 + ξ ^ 2) * ξ ^ ℓ := by rw [hξ2q_mul, hℓ_split]
    have ht2 : a₁ * (ξ ^ q - (ξ ^ q) ^ ℓ) * (ξ ^ 2 * ξ ^ (ℓ - 1) * ξ) =
        -(1 + ξ ^ (ℓ - 1)) * ξ ^ 2 := by
      calc a₁ * (ξ ^ q - (ξ ^ q) ^ ℓ) * (ξ ^ 2 * ξ ^ (ℓ - 1) * ξ)
          = a₁ * ξ * ((ξ ^ q - (ξ ^ q) ^ ℓ) * ξ ^ (ℓ - 1)) * ξ ^ 2 := by ring
        _ = (a₁ * (ξ ^ q * ξ)) * (1 + ξ ^ (ℓ - 1)) * ξ ^ 2 := by rw [hξqℓ_mul]; ring
        _ = (a₁ * ξ ^ (q + 1)) * (1 + ξ ^ (ℓ - 1)) * ξ ^ 2 := by rw [← pow_succ ξ q]
        _ = -(1 + ξ ^ (ℓ - 1)) * ξ ^ 2 := by rw [ha₁_prod]; ring
    rw [ht1, ht2] at hmul
    linear_combination hmul
  have heq4_ξ : (1 + ξ ^ 2) * ξ ^ ℓ * ξ = (ξ + ξ ^ ℓ) * ξ ^ 2 := by
    calc (1 + ξ ^ 2) * ξ ^ ℓ * ξ = (1 + ξ ^ (ℓ - 1)) * ξ ^ 2 * ξ := by rw [heq4]
      _ = (ξ + ξ ^ (ℓ - 1) * ξ) * ξ ^ 2 := by ring
      _ = (ξ + ξ ^ ℓ) * ξ ^ 2 := by rw [hℓ_split]
  have hfactor : ξ ^ 2 * (ξ - 1) * (ξ ^ q * (ξ ^ 3 + 1) + (ξ - 1)) = 0 := by
    rw [heq3, pow_succ] at heq4_ξ; linear_combination heq4_ξ
  have hlin_q : ξ ^ q * (ξ ^ 3 + 1) + (ξ - 1) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hξ_ne) (sub_ne_zero.mpr (hξ.ne_one (by omega))))
  have hq1_rel : ξ ^ (q + 1) * (ξ ^ 3 + 1) = ξ - ξ ^ 2 := by
    rw [pow_succ]; linear_combination ξ * hlin_q
  have hsq_rel : (ξ ^ 2 + 1) * (ξ ^ 4 + 1) = 0 := by
    have hsq := congrArg (fun z : E ↦ z ^ 2) hq1_rel
    rw [mul_pow, ← pow_mul, show (q + 1) * 2 = 2 * q + 2 by ring, hξ2q2] at hsq
    linear_combination -hsq
  have hξ8 : ξ ^ 8 = 1 := sub_eq_zero.mp (by
    rw [show ξ ^ 8 - 1 = (ξ ^ 2 - 1) * ((ξ ^ 2 + 1) * (ξ ^ 4 + 1)) by ring, hsq_rel, mul_zero])
  have hle8 := Nat.le_of_dvd (by omega) (hξ.dvd_of_pow_eq_one 8 hξ8)
  omega

/-- For every `1 ≤ r ≤ 4 * Fintype.card F + 4 - 5`, `constrOneCode F hq hξ` contains no codeword of
canonical 2-run block form `(⋆, ⋆, ⋆, 0_r, ⋆, 0_{n-r-4})` (`IsTwoRunForm 3 r 1`). -/
theorem constr1_no_three_one_run {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 4 * Fintype.card F + 4 - 5) {c : Fin (4 * Fintype.card F + 4) → F}
    (hc : c ∈ constrOneCode F hq hξ) :
    ¬ IsTwoRunForm 3 r 1 c := by
  intro hrun
  let q := Fintype.card F
  let n := 4 * q + 4
  obtain ⟨hodd, hq5⟩ : Odd q ∧ 5 ≤ q := odd_card_of_mod_four_eq_one hq
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  have hc0_ne : c ⟨0, by omega⟩ ≠ 0 := (hrun.ne_zero_iff ⟨0, by omega⟩).mpr (Or.inl (by simp))
  let c' : Fin n → F := (c ⟨0, by omega⟩)⁻¹ • c
  have hc'_mem : c' ∈ constrOneCode F hq hξ := (constrOneCode F hq hξ).smul_mem _ hc
  have hrun' : IsTwoRunForm 3 r 1 c' := hrun.smul_of_ne_zero (inv_ne_zero hc0_ne)
  have hc'0 : c' ⟨0, by omega⟩ = 1 := inv_mul_cancel₀ hc0_ne
  let ℓ : ℕ := 3 + r
  have hℓ_gt : 1 < ℓ := Nat.lt_of_lt_of_le (by decide : 1 < 4) (Nat.add_le_add_left hr1 3)
  have hℓ_lt : ℓ < n := Nat.lt_of_le_of_lt (Nat.add_le_add_left hr2 3) (by omega)
  let c₁ : F := c' ⟨1, by omega⟩
  let c₂ : F := c' ⟨2, by omega⟩
  let cℓ : F := c' ⟨ℓ, hℓ_lt⟩
  have hc₁_ne : c₁ ≠ 0 := (hrun'.ne_zero_iff ⟨1, by omega⟩).mpr (Or.inl (by simp))
  have haeval : ∀ x : E, aeval x (TauCeti.codewordToPoly c') =
      1 + algebraMap F E c₁ * x + algebraMap F E c₂ * x ^ 2 + algebraMap F E cℓ * x ^ ℓ :=
    fun x ↦ by
      rw [hrun'.aeval_codewordToPoly x, Fin.sum_univ_three, Fin.sum_univ_one]
      change algebraMap F E (c' ⟨0, _⟩) * x ^ 0 + algebraMap F E c₁ * x ^ 1 +
        algebraMap F E c₂ * x ^ 2 + algebraMap F E cℓ * x ^ ℓ = _
      rw [hc'0, map_one, pow_zero, mul_one, pow_one]
  have heq1 : 1 + c₁ + c₂ + cℓ = 0 := (algebraMap F E).injective <| by
    simpa only [haeval 1, one_pow, mul_one, map_add, map_one, map_zero] using
      aeval_eq_zero_of_mem_constrOneCode hq hξ hc'_mem (Or.inl rfl)
  have heq2 : 1 - c₁ + c₂ + (-1 : F) ^ ℓ * cℓ = 0 := (algebraMap F E).injective <| by
    have h := aeval_eq_zero_of_mem_constrOneCode hq hξ hc'_mem (Or.inr (Or.inl rfl))
    rw [haeval (-1), neg_one_sq] at h
    simpa only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, mul_neg, mul_one,
      ← sub_eq_add_neg, mul_comm _ ((-1 : E) ^ ℓ)] using h
  rcases Nat.even_or_odd ℓ with hℓ_even | hℓ_odd
  · rw [Even.neg_one_pow hℓ_even, one_mul] at heq2
    exact hc₁_ne (mul_left_cancel₀ h2F (by linear_combination heq1 - heq2))
  · rw [Odd.neg_one_pow hℓ_odd, neg_one_mul, ← sub_eq_add_neg] at heq2
    obtain ⟨hc₂_eq, hcℓ_eq⟩ := solve_four_term_sign_system h2F heq1 heq2
    have heqξ : 1 - ξ ^ 2 + algebraMap F E c₁ * (ξ - ξ ^ ℓ) = 0 := by
      have h := aeval_eq_zero_of_mem_constrOneCode hq hξ hc'_mem (Or.inr (Or.inr (Or.inl rfl)))
      rw [haeval ξ, hc₂_eq, hcℓ_eq] at h; simp only [map_neg, map_one] at h; linear_combination h
    have heqξq1 : 1 - ξ ^ (2 * q + 2) +
        algebraMap F E c₁ * ξ ^ (q + 1) * (1 - (ξ ^ (q + 1)) ^ (ℓ - 1)) = 0 := by
      have h := aeval_eq_zero_of_mem_constrOneCode hq hξ hc'_mem
        (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rw [haeval (ξ ^ (q + 1)), hc₂_eq, hcℓ_eq, ← pow_mul,
        show (q + 1) * 2 = 2 * q + 2 by ring] at h
      simp only [map_neg, map_one] at h
      have hpowℓ : (ξ ^ (q + 1)) ^ ℓ = ξ ^ (q + 1) * (ξ ^ (q + 1)) ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega]
        rw [pow_add, pow_one]
      rw [hpowℓ] at h; linear_combination h
    rcases (by have := Nat.odd_iff.mp hℓ_odd; omega : ℓ % 4 = 1 ∨ ℓ % 4 = 3) with hmod1 | hmod3
    · rw [(pow_card_add_one_pow_even_mod_four F hξ).1 (by omega), sub_self, mul_zero, add_zero,
        sub_eq_zero] at heqξq1
      have hle := Nat.le_of_dvd (by omega) (hξ.dvd_of_pow_eq_one (2 * q + 2) heqξq1.symm)
      omega
    · exact constr1_three_one_mod_three_false hq hξ hℓ_gt hℓ_lt hmod3 heqξ heqξq1

/-- For every `1 ≤ r ≤ 4 * Fintype.card F + 4 - 5`, `constrOneCode F hq hξ` contains no codeword of
canonical 2-run block form `(⋆, ⋆, 0_r, ⋆, ⋆, 0_{n-r-4})` (`IsTwoRunForm 2 r 2`). -/
theorem constr1_no_two_two_run {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 4 * Fintype.card F + 4 - 5) {c : Fin (4 * Fintype.card F + 4) → F}
    (hc : c ∈ constrOneCode F hq hξ) :
    ¬ IsTwoRunForm 2 r 2 c := by
  intro hrun
  let q := Fintype.card F
  let n := 4 * q + 4
  obtain ⟨hodd, hq5⟩ : Odd q ∧ 5 ≤ q := odd_card_of_mod_four_eq_one hq
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  have h2E : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr h2F
  have hc0_ne : c ⟨0, by omega⟩ ≠ 0 := (hrun.ne_zero_iff ⟨0, by omega⟩).mpr (Or.inl (by simp))
  let c' : Fin n → F := (c ⟨0, by omega⟩)⁻¹ • c
  have hc'_mem : c' ∈ constrOneCode F hq hξ := (constrOneCode F hq hξ).smul_mem _ hc
  have hrun' : IsTwoRunForm 2 r 2 c' := hrun.smul_of_ne_zero (inv_ne_zero hc0_ne)
  have hc'0 : c' ⟨0, by omega⟩ = 1 := inv_mul_cancel₀ hc0_ne
  let ℓ : ℕ := 2 + r
  have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.add_le_add_left hr1 2)
  have hℓ1_lt : ℓ + 1 < n := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.add_le_add_left hr2 2) 1) (by omega)
  let c₁ : F := c' ⟨1, by omega⟩
  let cℓ : F := c' ⟨ℓ, Nat.lt_succ_self ℓ |>.trans hℓ1_lt⟩
  let cℓ₁ : F := c' ⟨ℓ + 1, hℓ1_lt⟩
  have hc₁_ne : c₁ ≠ 0 := (hrun'.ne_zero_iff ⟨1, by omega⟩).mpr (Or.inl (by simp))
  have haeval : ∀ x : E, aeval x (TauCeti.codewordToPoly c') =
      1 + algebraMap F E c₁ * x + algebraMap F E cℓ * x ^ ℓ +
        algebraMap F E cℓ₁ * x ^ (ℓ + 1) := fun x ↦ by
    rw [hrun'.aeval_codewordToPoly x, Fin.sum_univ_two, Fin.sum_univ_two]
    change (algebraMap F E (c' ⟨0, _⟩) * x ^ 0 + algebraMap F E c₁ * x ^ 1) +
      (algebraMap F E cℓ * x ^ ℓ + algebraMap F E cℓ₁ * x ^ (ℓ + 1)) = _
    rw [hc'0, map_one, pow_zero, mul_one, pow_one]; ring
  have heq1 : 1 + c₁ + cℓ + cℓ₁ = 0 := (algebraMap F E).injective <| by
    simpa only [haeval 1, one_pow, mul_one, map_add, map_one, map_zero, ← add_assoc] using
      aeval_eq_zero_of_mem_constrOneCode hq hξ hc'_mem (Or.inl rfl)
  have heq2 : 1 - c₁ + (-1 : F) ^ ℓ * cℓ + (-1 : F) ^ (ℓ + 1) * cℓ₁ = 0 :=
    (algebraMap F E).injective <| by
      have h := aeval_eq_zero_of_mem_constrOneCode hq hξ hc'_mem (Or.inr (Or.inl rfl))
      rw [haeval (-1)] at h
      simpa only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, mul_neg, mul_one,
        ← sub_eq_add_neg, mul_comm _ ((-1 : E) ^ ℓ), mul_comm _ ((-1 : E) ^ (ℓ + 1)),
        ← add_assoc] using h
  rcases Nat.even_or_odd ℓ with hℓ_even | hℓ_odd
  · rw [Even.neg_one_pow hℓ_even, Odd.neg_one_pow (hℓ_even.add_one), one_mul, neg_one_mul,
      ← sub_eq_add_neg] at heq2
    obtain ⟨hcℓ_eq, hcℓ₁_eq⟩ := solve_four_term_sign_system h2F heq1 heq2
    have heqξ : (1 - ξ ^ ℓ) * (1 + algebraMap F E c₁ * ξ) = 0 := by
      have h := aeval_eq_zero_of_mem_constrOneCode hq hξ hc'_mem (Or.inr (Or.inr (Or.inl rfl)))
      rw [haeval ξ, hcℓ_eq, hcℓ₁_eq, pow_succ] at h; simp only [map_neg, map_one] at h
      linear_combination h
    have h1_sub_ne : 1 - ξ ^ ℓ ≠ 0 := sub_ne_zero.mpr fun h ↦
      absurd (hξ.pow_inj (by omega : 0 < n) (Nat.lt_succ_self ℓ |>.trans hℓ1_lt)
        ((pow_zero ξ).trans h)) (Nat.ne_of_lt hℓ_pos)
    have hlin : 1 + algebraMap F E c₁ * ξ = 0 := (mul_eq_zero.mp heqξ).resolve_left h1_sub_ne
    have hinv : algebraMap F E (-c₁⁻¹) * algebraMap F E c₁ = -1 := by
      rw [← map_mul, neg_mul, inv_mul_cancel₀ hc₁_ne, map_neg, map_one]
    have hmap_eq : algebraMap F E (-c₁⁻¹) = ξ := by
      linear_combination algebraMap F E (-c₁⁻¹) * hlin - ξ * hinv
    have hpow_ne : ξ ^ Fintype.card F ≠ ξ := fun h ↦
      absurd (hξ.pow_inj (by omega : q < n) (by omega : 1 < n) (h.trans (pow_one ξ).symm))
        (by omega)
    exact algebraMap_ne_of_pow_card_ne hpow_ne (-c₁⁻¹) hmap_eq
  · rw [Odd.neg_one_pow hℓ_odd, Even.neg_one_pow (hℓ_odd.add_one), neg_one_mul, one_mul] at heq2
    obtain ⟨hcℓ₁_eq, hcℓ_eq⟩ := solve_four_term_sign_system h2F
      (by linear_combination heq1 : 1 + c₁ + cℓ₁ + cℓ = 0)
      (by linear_combination heq2 : 1 - c₁ + cℓ₁ - cℓ = 0)
    let a₁ : E := algebraMap F E c₁
    have heq6 :
        1 - (ξ ^ (q + 1)) ^ (ℓ + 1) + a₁ * ξ ^ (q + 1) * (1 - (ξ ^ (q + 1)) ^ (ℓ - 1)) = 0 := by
      have h := aeval_eq_zero_of_mem_constrOneCode hq hξ hc'_mem
        (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rw [haeval (ξ ^ (q + 1)), hcℓ_eq, hcℓ₁_eq] at h; simp only [map_neg, map_one] at h
      have hpowℓ : (ξ ^ (q + 1)) ^ ℓ = ξ ^ (q + 1) * (ξ ^ (q + 1)) ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega]
        rw [pow_add, pow_one]
      rw [hpowℓ] at h; dsimp only [a₁]; linear_combination h
    rcases (by have := Nat.odd_iff.mp hℓ_odd; omega : ℓ % 4 = 1 ∨ ℓ % 4 = 3) with hmod1 | hmod3
    · rw [(pow_card_add_one_pow_even_mod_four F hξ).2 (by omega),
        (pow_card_add_one_pow_even_mod_four F hξ).1 (by omega)] at heq6
      exact h2E (by linear_combination heq6)
    · rw [(pow_card_add_one_pow_even_mod_four F hξ).1 (by omega),
        (pow_card_add_one_pow_even_mod_four F hξ).2 (by omega)] at heq6
      have hprod0 : (2 : E) * a₁ * ξ ^ (q + 1) = 0 := by linear_combination heq6
      have hξq1_ne : ξ ^ (q + 1) ≠ 0 := pow_ne_zero _ (hξ.ne_zero (by omega))
      have ha₁0 : a₁ = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hξq1_ne)).resolve_left h2E
      exact hc₁_ne ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp ha₁0)

/-! ### 4. Minimum symbol-pair distance `7`, MDS optimality, and unconditional existence -/

private lemma cyclicShiftEquiv_pow_mem_of_isCyclicCode {F : Type*} [Semiring F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hcyc : TauCeti.IsCyclicCode C) (k : ℕ) {c : Fin n → F}
    (hc : c ∈ C) :
    ((TauCeti.cyclicShiftEquiv F n) ^ k) c ∈ C := by
  induction k with
  | zero => exact hc
  | succ k ih => rw [pow_succ']; exact hcyc _ ih

/-- `constrOneCode F hq hξ` is not Maximum Distance Separable in the Hamming metric. -/
theorem not_isMDS_constrOneCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {E : Type*}
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    ¬ TauCeti.IsMDS (constrOneCode F hq hξ) := by
  obtain ⟨_, hq5⟩ := odd_card_of_mod_four_eq_one hq
  intro hmds
  have hsum := ((TauCeti.isMDS_def (constrOneCode F hq hξ)).mp hmds).2
  rw [finrank_constrOneCode hq hξ, constr1_hammingDistance hq hξ, Fintype.card_fin] at hsum
  omega

/-- The cyclic code `constrOneCode F hq hξ` has minimum symbol-pair distance `7`. -/
theorem bSymbolMinDist_constrOneCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : Type*} [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    TauCeti.bSymbolMinDist 2
      (constrOneCode F hq hξ : Set (Fin (4 * Fintype.card F + 4) → F)) = 7 := by
  let q := Fintype.card F
  let n := 4 * q + 4
  let C := constrOneCode F hq hξ
  change TauCeti.bSymbolMinDist 2 (C : Set (Fin n → F)) = 7
  obtain ⟨_, hq5⟩ : Odd q ∧ 5 ≤ q := odd_card_of_mod_four_eq_one hq
  have hC_ne : C ≠ ⊥ := constrOneCode_ne_bot hq hξ
  have hcyc : TauCeti.IsCyclicCode C := isCyclicCode_constrOneCode hq hξ
  have hconsta : TauCeti.IsConstacyclicCode (1 : Fˣ) C :=
    TauCeti.isConstacyclicCode_one_iff_isCyclicCode.mpr hcyc
  have hdH : (C : Set (Fin n → F)).hammingMinDist = 4 := constr1_hammingDistance hq hξ
  have hge6 : 6 ≤ TauCeti.bSymbolMinDist 2 (C : Set (Fin n → F)) := by
    have h := (lem_chen2017 hconsta hC_ne (by omega)).mpr (not_isMDS_constrOneCode hq hξ); omega
  have hle7 : TauCeti.bSymbolMinDist 2 (C : Set (Fin n → F)) ≤ 7 := by
    have h := singleton_type_bound_finrank (C := C) (by omega) hC_ne
    rw [finrank_constrOneCode hq hξ] at h; omega
  suffices hne6 : TauCeti.bSymbolMinDist 2 (C : Set (Fin n → F)) ≠ 6 by omega
  intro hdP6
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := TauCeti.exists_bSymbolDist_eq_bSymbolMinDist (b := 2)
    ⟨0, C.zero_mem, c₀, hc₀, hc₀_ne.symm⟩
  rw [hdP6, TauCeti.bSymbolDist_eq_bSymbolWeight_sub] at hdist
  have hc_mem : x - y ∈ C := C.sub_mem hx hy
  have hw4 : 4 ≤ hammingNorm (x - y) :=
    hdH.symm.le.trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hc_mem (sub_ne_zero.mpr hxy))
  obtain ⟨k, hcases⟩ := pairWeight_eq_six_shift_cases (by omega : 6 < n) hw4 hdist
  have hc'_mem : ((TauCeti.cyclicShiftEquiv F n) ^ k) (x - y) ∈ C :=
    cyclicShiftEquiv_pow_mem_of_isCyclicCode hcyc k hc_mem
  rcases hcases with h1 | ⟨r, hr1, hr2, h31⟩ | ⟨r, hr1, hr2, h22⟩
  · exact not_isOneRunForm_of_mem_cyclicCodeOfGenPoly (by omega : 1 ≤ 5)
      (by rw [natDegree_constrOneGenPoly hq hξ]) (by rwa [← constrOneCode_def hq hξ]) h1
  · exact constr1_no_three_one_run hq hξ hr1 hr2 hc'_mem h31
  · exact constr1_no_two_two_run hq hξ hr1 hr2 hc'_mem h22

/-- `constrOneCode F hq hξ` is a linear MDS symbol-pair code
(`InformationTheory.IsBSymbolMDS 2`). -/
theorem isLinearBSymbolMDS_constrOneCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {E : Type*} [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    InformationTheory.IsBSymbolMDS 2 (constrOneCode F hq hξ) := by
  obtain ⟨_, hq5⟩ := odd_card_of_mod_four_eq_one hq
  rw [InformationTheory.isBSymbolMDS_iff_of_ne_bot (constrOneCode_ne_bot hq hξ),
    finrank_constrOneCode hq hξ, bSymbolMinDist_constrOneCode hq hξ]
  omega

/-- `constrOneCode F hq hξ` is an MDS symbol-pair code (`IsNonlinearBSymbolMDS 2`). -/
theorem isBSymbolMDS_constrOneCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {E : Type*}
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    IsNonlinearBSymbolMDS 2 (constrOneCode F hq hξ : Set (Fin (4 * Fintype.card F + 4) → F)) :=
  (isBSymbolMDS_two_iff_isNonlinearBSymbolMDS (by omega) (constrOneCode F hq hξ)).mp
    (isLinearBSymbolMDS_constrOneCode hq hξ)

/-- For any finite field `F` with `Fintype.card F % 4 = 1` and primitive
`(4 * Fintype.card F + 4)`-th root of unity `ξ` in an extension field `E` of `F`,
`constrOneCode F hq hξ` is both a nonlinear and linear MDS symbol-pair code of length
`4 * Fintype.card F + 4` and minimum symbol-pair distance `7`. -/
theorem thm_constrOne_mds {F : Type*} [Field F] [Fintype F] [DecidableEq F] {E : Type*} [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 1) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F + 4)) :
    IsNonlinearBSymbolMDS 2 (constrOneCode F hq hξ : Set (Fin (4 * Fintype.card F + 4) → F)) ∧
      InformationTheory.IsBSymbolMDS 2 (constrOneCode F hq hξ) ∧
      TauCeti.bSymbolMinDist 2
        (constrOneCode F hq hξ : Set (Fin (4 * Fintype.card F + 4) → F)) = 7 :=
  ⟨isBSymbolMDS_constrOneCode hq hξ, isLinearBSymbolMDS_constrOneCode hq hξ,
    bSymbolMinDist_constrOneCode hq hξ⟩

/-- For every finite field `F` with `Fintype.card F % 4 = 1`, there exists a cyclic linear code `C`
over `F` of length `4 * Fintype.card F + 4` and dimension `4 * Fintype.card F - 1` with minimum
symbol-pair distance `7` that is an MDS symbol-pair code. -/
theorem exists_constrOne_mds (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    ∃ C : TauCeti.LinearCode F (Fin (4 * Fintype.card F + 4)),
      TauCeti.IsCyclicCode C ∧
        Module.finrank F C = 4 * Fintype.card F - 1 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin (4 * Fintype.card F + 4) → F)) = 7 ∧
        IsNonlinearBSymbolMDS 2 (C : Set (Fin (4 * Fintype.card F + 4) → F)) := by
  obtain ⟨E, fField, fAlg, _, ξ, _, _, hξ⟩ :=
    exists_quadratic_primitiveRoot (F := F) (by omega)
      (four_mul_card_add_four_dvd_card_sq_sub_one hq)
  exact ⟨constrOneCode F hq hξ, isCyclicCode_constrOneCode hq hξ, finrank_constrOneCode hq hξ,
    bSymbolMinDist_constrOneCode hq hξ, isBSymbolMDS_constrOneCode hq hξ⟩

/-- Concrete instantiation over `ZMod 5`: there exists a cyclic linear code `C` over `ZMod 5` of
length `24` and dimension `19` with minimum symbol-pair distance `7` that is an MDS symbol-pair
code. -/
theorem exists_constrOne_mds_zmod_five :
    ∃ C : TauCeti.LinearCode (ZMod 5) (Fin 24),
      TauCeti.IsCyclicCode C ∧
        Module.finrank (ZMod 5) C = 19 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin 24 → ZMod 5)) = 7 ∧
        IsNonlinearBSymbolMDS 2 (C : Set (Fin 24 → ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := exists_constrOne_mds (ZMod 5) (by decide)
  rwa [show 4 * Fintype.card (ZMod 5) + 4 = 24 by decide,
    show 4 * Fintype.card (ZMod 5) - 1 = 19 by decide] at h

end Papers.arxiv_2503_20137
