module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354, https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12354.PairwiseGeneratingFunctions

/-!
# Lower-Bounded Carlitz--Arndt Generating Functions and Recurrences

Formalizes the generating functions and linear recurrences for lower-bounded generalized
Carlitz--Arndt compositions `CA_{\ge k}(n)` (`1 ≤ k`) and the Section 3 remark variant
`IsLowerCarlitzArndtLastGe k` from Brian Hopkins and Aram Tangboonduangjit,
*"Arndt and Carlitz Compositions"* (`ArndtCarlitz.tex`,
`arXiv:2512.12354`, Sections 2–3), built on
`Papers.arxiv_2512_12354.PairwiseGeneratingFunctions`:

- **Pair generating function (`1 ≤ k`)**: `Papers.arxiv_2512_12354.posPairCount_diffGe`,
  `Papers.arxiv_2512_12354.gflower_pair_prefix_coeff`,
  `Papers.arxiv_2512_12354.one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffGe`
  (`\eqref{gflowerpair}`), `Papers.arxiv_2512_12354.mk_posPairCount_diffGe_eq_mul_invOfUnit`, and
  `Papers.arxiv_2512_12354.mk_posPairCount_diffGe_eq_mul_inv`.
- **Generating functions (`\label{gflower}` and `\label{k=1}`)**:
  `Papers.arxiv_2512_12354.caLowerDenomPoly`,
  `Papers.arxiv_2512_12354.coe_caLowerDenomPoly_mul_mk_caLowerEvenCount`,
  `Papers.arxiv_2512_12354.coe_caLowerDenomPoly_mul_mk_caLowerCount`,
  `Papers.arxiv_2512_12354.coe_caLowerDenomPoly_mul_mk_caLowerOddCount`,
  `Papers.arxiv_2512_12354.mk_caLowerCount_eq_mul_invOfUnit`,
  `Papers.arxiv_2512_12354.mk_caLowerCount_eq_mul_inv`,
  `Papers.arxiv_2512_12354.caCount_gf_mul`, and
  `Papers.arxiv_2512_12354.mk_caCount_eq_mul_inv`.
- **Linear recurrences**: `Papers.arxiv_2512_12354.caLowerRecurrence`,
  `Papers.arxiv_2512_12354.isSolution_caLowerRecurrence_caLowerCount`,
  `Papers.arxiv_2512_12354.caLowerCount_rec_gf_int`,
  `Papers.arxiv_2512_12354.caLowerCount_rec_gf`,
  `Papers.arxiv_2512_12354.caLowerCount_rec_gf_of_le`,
  `Papers.arxiv_2512_12354.caCount_rec_gf`, and
  `Papers.arxiv_2512_12354.caCount_rec_gf_of_le`.
- **Section 3 closing remark (`IsLowerCarlitzArndtLastGe k`)**:
  `Papers.arxiv_2512_12354.caLowerLastGeOddCount_eq_sum_range`,
  `Papers.arxiv_2512_12354.caLowerLastGeOddCount_eq_zero_of_lt`,
  `Papers.arxiv_2512_12354.one_sub_X_mul_mk_caLowerLastGeOddCount`,
  `Papers.arxiv_2512_12354.coe_caLowerDenomPoly_mul_mk_caLowerLastGeCount`,
  `Papers.arxiv_2512_12354.coe_caLowerDenomPoly_mul_mk_caLowerLastGeCount_shift`,
  `Papers.arxiv_2512_12354.isSolution_caLowerRecurrence_caLowerLastGeCount_shift`,
  `Papers.arxiv_2512_12354.caLowerLastGeCount_rec_of_le`, and
  `Papers.arxiv_2512_12354.caLowerLastGeCount_two_initial_discrepancy`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`): Section 2
(`\label{k=1}` follow-up formula) and Section 3 (`\label{gek}`,
`\eqref{gflowerpair}`, closing Remark).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open Combinatorics
open scoped Finset PowerSeries

/-! ### Lower-bounded generalized Carlitz--Arndt generating functions and recurrences -/

section LowerGF

/-- Closed form `posPairCount (diffGe k) m = 2 * ((m - k) / 2)` for `1 ≤ k`. -/
theorem posPairCount_diffGe {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    posPairCount (diffGe k) m = 2 * ((m - k) / 2) := by
  rw [posPairCount_def]
  let A := (Finset.Ico 1 m).filter fun a ↦ a + k ≤ m - a
  let B := (Finset.Ico 1 m).filter fun a ↦ (m - a) + k ≤ a
  have hsplit : (Finset.Ico 1 m).filter (fun a ↦ diffGe k a (m - a)) = A ∪ B := by
    ext a; simp only [A, B, Finset.mem_filter, Finset.mem_union, diffGe_def]; tauto
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a hA hB ↦ by
    simp only [A, B, Finset.mem_filter] at hA hB; omega
  have hAB : B.card = A.card := by
    refine Finset.card_bij (fun a _ ↦ m - a) (fun a ha ↦ ?_)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by simp only [B, Finset.mem_filter, Finset.mem_Ico] at ha₁ ha₂; omega)
      (fun b hb ↦ ?_)
    · simp only [A, B, Finset.mem_filter, Finset.mem_Ico] at ha ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [A, B, Finset.mem_filter, Finset.mem_Ico] at hb ⊢
      exact ⟨m - b, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have hAIcc : A = Finset.Icc 1 ((m - k) / 2) := by
    ext a; simp only [A, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    refine ⟨fun ⟨⟨ha1, _⟩, hle⟩ ↦ ⟨ha1, (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)⟩,
      fun ⟨ha1, hale⟩ ↦ ?_⟩
    have h2 : a * 2 ≤ m - k := (Nat.le_div_iff_mul_le (by decide)).mp hale
    exact ⟨⟨ha1, by omega⟩, by omega⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hAB, hAIcc, Nat.card_Icc, two_mul]; omega

/-- Finite-prefix polynomial truncation of the `diffGe k` pair generating function agreeing with
`posPairCount (diffGe k) m` for all `m ≤ N + 1` (`1 ≤ k`). -/
theorem gflower_pair_prefix_coeff {R : Type*} [CommRing R] {k N m : ℕ} (hk : 1 ≤ k)
    (hm : m ≤ N + 1) :
    PowerSeries.coeff m
        (∑ j ∈ Finset.Icc (k + 1) N,
          (2 : R⟦X⟧) * PowerSeries.X ^ j * ∑ l ∈ Finset.Icc 1 (j - k), PowerSeries.X ^ l) =
      (posPairCount (diffGe k) m : R) := by
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.Icc (k + 1) N,
      PowerSeries.coeff m
          ((2 : R⟦X⟧) * PowerSeries.X ^ j * ∑ l ∈ Finset.Icc 1 (j - k), PowerSeries.X ^ l) =
        if j < m ∧ 1 ≤ m - j ∧ m - j ≤ j - k then (2 : R) else 0 := by
    intro j _
    simp_rw [mul_assoc, Finset.mul_sum, map_sum, show (2 : R⟦X⟧) = PowerSeries.C (2 : R) from rfl,
      PowerSeries.coeff_C_mul, ← pow_add, PowerSeries.coeff_X_pow]
    split_ifs with hcond
    · rw [Finset.sum_eq_single (m - j)]
      · simp [show j + (m - j) = m by omega]
      · intro l _ hl; rw [ite_eq_right (by omega), mul_zero]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨hcond.2.1, hcond.2.2⟩)).elim
    · exact Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.mem_Icc] at hl; rw [ite_eq_right (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc (k + 1) N).filter fun j ↦ j < m ∧ 1 ≤ m - j ∧ m - j ≤ j - k).card =
      (Finset.Icc 1 ((m - k) / 2)).card := by
    refine Finset.card_bij (fun j _ ↦ m - j) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_filter] at hj₁ hj₂; omega) (fun a ha ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨hj.2.2.1, (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)⟩
    · simp only [Finset.mem_Icc, Finset.mem_filter] at ha ⊢
      have h2 : a * 2 ≤ m - k := (Nat.le_div_iff_mul_le (by decide)).mp ha.2
      exact ⟨m - a, ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩, by omega⟩
  rw [hcard, Nat.card_Icc, posPairCount_diffGe hk m, mul_comm]; push_cast; simp

/-- Pair generating function identity `((1 - X) * (1 - X^2)) * P_{diffGe k} = 2 * X^(k + 2)`
for `1 ≤ k`. -/
theorem one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffGe {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) : R⟦X⟧) *
        PowerSeries.mk (fun m ↦ (posPairCount (diffGe k) m : R)) =
      2 * PowerSeries.X ^ (k + 2) := by
  have hstep1 :
      (1 - PowerSeries.X ^ 2 : R⟦X⟧) *
          PowerSeries.mk (fun m ↦ (posPairCount (diffGe k) m : R)) =
        PowerSeries.mk fun m ↦ if k + 2 ≤ m then (2 : R) else 0 := by
    ext m; rw [coeff_one_sub_X_sq_mul_mk, PowerSeries.coeff_mk]
    split_ifs with hm hmk
    · omega
    · simp [posPairCount_diffGe hk m, show (m - k) / 2 = 0 by omega]
    · rw [posPairCount_diffGe hk m, posPairCount_diffGe hk (m - 2),
        show (m - k) / 2 = (m - 2 - k) / 2 + 1 by
          rw [show m - k = (m - 2 - k) + 2 by omega, Nat.add_div_right _ (by decide)]]
      push_cast; ring
    · simp [posPairCount_diffGe hk m, posPairCount_diffGe hk (m - 2),
        show (m - k) / 2 = 0 by omega, show (m - 2 - k) / 2 = 0 by omega]
  rw [mul_assoc, hstep1]; ext m
  rw [coeff_one_sub_X_mul_mk, show (2 : R⟦X⟧) = PowerSeries.C (2 : R) from rfl,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  cases m with
  | zero => simp [show ¬(k + 2 ≤ 0) by omega]
  | succ j =>
    by_cases hj : j + 1 = k + 2
    · simp [hj]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hj, mul_zero]
      by_cases hlt : j + 1 < k + 2 <;>
        simp [show (k + 2 ≤ j + 1) ↔ ¬j + 1 < k + 2 by omega,
          show (k + 2 ≤ j) ↔ ¬j + 1 < k + 2 by omega, hlt]

/-- `invOfUnit` form of the pair generating function for `diffGe k` (`1 ≤ k`). -/
theorem mk_posPairCount_diffGe_eq_mul_invOfUnit {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun m ↦ (posPairCount (diffGe k) m : R)) =
      (2 * PowerSeries.X ^ (k + 2)) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) : R⟦X⟧) 1 :=
  eq_mul_invOfUnit_of_mul_eq (by simp)
    (one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffGe hk)

/-- Field rational generating function for `posPairCount (diffGe k)` (`1 ≤ k`). -/
theorem mk_posPairCount_diffGe_eq_mul_inv {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun m ↦ (posPairCount (diffGe k) m : K)) =
      (2 * PowerSeries.X ^ (k + 2)) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) : K⟦X⟧)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr
    (by rw [mul_comm, one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffGe hk])

/-- Reciprocal characteristic polynomial `1 - X - X^2 + X^3 - 2 * X^(k + 2)` for
`caLowerCount k`. -/
noncomputable def caLowerDenomPoly {R : Type*} [CommRing R] (k : ℕ) : Polynomial R :=
  1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 -
    Polynomial.C (2 : R) * Polynomial.X ^ (k + 2)

/-- Definitional unfolding lemma for `caLowerDenomPoly`. -/
theorem caLowerDenomPoly_def {R : Type*} [CommRing R] (k : ℕ) :
    (caLowerDenomPoly k : Polynomial R) =
      1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 -
        Polynomial.C (2 : R) * Polynomial.X ^ (k + 2) := rfl

/-- Constant coefficient `(caLowerDenomPoly k).coeff 0 = 1`. -/
@[simp, grind =] theorem caLowerDenomPoly_coeff_zero {R : Type*} [CommRing R] (k : ℕ) :
    (caLowerDenomPoly k : Polynomial R).coeff 0 = 1 := by
  simp [caLowerDenomPoly_def, Polynomial.coeff_X]

/-- Degree bound `(caLowerDenomPoly k).natDegree ≤ k + 2` for `1 ≤ k`. -/
theorem caLowerDenomPoly_natDegree_le {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (caLowerDenomPoly k : Polynomial R).natDegree ≤ k + 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
  simp only [caLowerDenomPoly_def, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- Specialization `caLowerDenomPoly 1 = 1 - X - X^2 - X^3`. -/
theorem caLowerDenomPoly_one_eq {R : Type*} [CommRing R] :
    (caLowerDenomPoly 1 : Polynomial R) =
      1 - Polynomial.X - Polynomial.X ^ 2 - Polynomial.X ^ 3 := by
  rw [caLowerDenomPoly_def]; simp only [Nat.reduceAdd, map_ofNat]; ring

private theorem coe_caLowerDenomPoly_eq {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    ((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) =
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) -
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) *
          PowerSeries.mk (fun m ↦ (posPairCount (diffGe k) m : R)) := by
  rw [one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffGe hk, caLowerDenomPoly_def]
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_pow, Polynomial.coe_mul, coe_C_two]
  rw [show PowerSeries.X ^ (k + 2) = PowerSeries.X ^ 2 * PowerSeries.X ^ k by
    rw [← pow_add, add_comm]]; ring

/-- Even-length generating function for `CA_{\ge k}` (`1 ≤ k`). -/
theorem coe_caLowerDenomPoly_mul_mk_caLowerEvenCount {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    ((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caLowerEvenCount k n : R)) =
      ((1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial R) : R⟦X⟧) := by
  simpa only [caLowerEvenCount_eq_evenPairwiseCount] using
    coe_mul_mk_even_of_pair (diffGe k) (coe_caLowerDenomPoly_eq hk)

/-- Polynomial-clearing generating function identity for `caLowerCount k` (`1 ≤ k`). -/
theorem coe_caLowerDenomPoly_mul_mk_caLowerCount {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    ((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caLowerCount k n : R)) =
      ((1 - Polynomial.X ^ 2 : Polynomial R) : R⟦X⟧) := by
  simpa only [caLowerCount_eq_pairwiseCount] using
    coe_mul_mk_total_of_pair (diffGe k) (coe_caLowerDenomPoly_eq hk)

/-- Odd-length generating function for `CA_{\ge k}` (`1 ≤ k`). -/
theorem coe_caLowerDenomPoly_mul_mk_caLowerOddCount {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    ((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caLowerOddCount k n : R)) =
      ((Polynomial.X - Polynomial.X ^ 3 : Polynomial R) : R⟦X⟧) := by
  simpa only [caLowerOddCount_eq_oddPairwiseCount] using
    coe_mul_mk_odd_of_pair (diffGe k) (coe_caLowerDenomPoly_eq hk)

/-- `invOfUnit` rational generating function for `caLowerCount k` (`1 ≤ k`). -/
theorem mk_caLowerCount_eq_mul_invOfUnit {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun n ↦ (caLowerCount k n : R)) =
      (1 - PowerSeries.X ^ 2 : R⟦X⟧) *
        PowerSeries.invOfUnit ((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) 1 := by
  simpa using eq_mul_invOfUnit_of_mul_eq
    (by rw [Polynomial.constantCoeff_coe, caLowerDenomPoly_coeff_zero]; rfl)
    (coe_caLowerDenomPoly_mul_mk_caLowerCount (R := R) hk)

/-- Field rational generating function for `caLowerCount k` (`1 ≤ k`). -/
theorem mk_caLowerCount_eq_mul_inv {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.mk (fun n ↦ (caLowerCount k n : K)) =
      (1 - PowerSeries.X ^ 2 : K⟦X⟧) * ((caLowerDenomPoly k : Polynomial K) : K⟦X⟧)⁻¹ := by
  simpa using mk_eq_coe_mul_inv_of_mul_eq (caLowerDenomPoly_coeff_zero k)
    (coe_caLowerDenomPoly_mul_mk_caLowerCount hk)

/-- Polynomial-clearing generating function for `caCount` (`k = 1` specialization). -/
theorem caCount_gf_mul {R : Type*} [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caCount n : R)) = 1 - PowerSeries.X ^ 2 := by
  have h := coe_caLowerDenomPoly_mul_mk_caLowerCount (R := R) (k := 1) le_rfl
  rw [caLowerDenomPoly_one_eq] at h; simp only [← caLowerCount_one_eq]; simpa using h

/-- Field rational generating function for `caCount` (`k = 1` specialization). -/
theorem mk_caCount_eq_mul_inv {K : Type*} [Field K] :
    PowerSeries.mk (fun n ↦ (caCount n : K)) =
      (1 - PowerSeries.X ^ 2 : K⟦X⟧) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : K⟦X⟧)⁻¹ := by
  have h := mk_caLowerCount_eq_mul_inv (K := K) (k := 1) le_rfl
  rw [caLowerDenomPoly_one_eq] at h; simp only [← caLowerCount_one_eq]; simpa using h

/-- Explicit order-`(k + 2)` linear recurrence over `ℤ` for `caLowerCount k`. -/
def caLowerRecurrence (k : ℕ) : LinearRecurrence ℤ where
  order := k + 2
  coeffs i :=
    (if (i : ℕ) = k + 1 then 1 else 0) + (if (i : ℕ) = k then 1 else 0) +
      (if (i : ℕ) + 1 = k then -1 else 0) + (if (i : ℕ) = 0 then 2 else 0)

private theorem caLowerCoeff_eq_neg_coeff (k : ℕ) (i : Fin (k + 2)) :
    ((if (i : ℕ) = k + 1 then (1 : ℤ) else 0) + (if (i : ℕ) = k then 1 else 0) +
        (if (i : ℕ) + 1 = k then -1 else 0) + (if (i : ℕ) = 0 then 2 else 0)) =
      -(caLowerDenomPoly k : Polynomial ℤ).coeff (k + 2 - i) := by
  have hi := i.isLt
  rw [caLowerDenomPoly_def, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero, show k + 2 - (i : ℕ) ≠ 0 by omega, ↓reduceIte,
    show (1 = k + 2 - (i : ℕ)) ↔ (i : ℕ) = k + 1 by omega,
    show (k + 2 - (i : ℕ) = 2) ↔ (i : ℕ) = k by omega,
    show (k + 2 - (i : ℕ) = 3) ↔ (i : ℕ) + 1 = k by omega,
    show (k + 2 - (i : ℕ) = k + 2) ↔ (i : ℕ) = 0 by omega]
  split_ifs <;> omega

/-- Coefficient identification
`(caLowerRecurrence k).coeffs i = -(caLowerDenomPoly k).coeff (k + 2 - i)`. -/
theorem caLowerRecurrence_coeffs_eq (k : ℕ) (i : Fin (k + 2)) :
    (caLowerRecurrence k).coeffs i =
      -(caLowerDenomPoly k : Polynomial ℤ).coeff (k + 2 - i) :=
  caLowerCoeff_eq_neg_coeff k i

/-- Identifies `(caLowerRecurrence k).denomPoly` with `caLowerDenomPoly k` for `1 ≤ k`. -/
theorem caLowerRecurrence_denomPoly {k : ℕ} (hk : 1 ≤ k) :
    (caLowerRecurrence k).denomPoly = caLowerDenomPoly k :=
  denomPoly_eq_of_coeffs_eq (caLowerRecurrence_coeffs_eq k) (caLowerDenomPoly_coeff_zero k)
    (caLowerDenomPoly_natDegree_le hk)

/-- Algebraic proof via `LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq`
that `caLowerCount k` solves `caLowerRecurrence k` for `1 ≤ k`. -/
theorem isSolution_caLowerRecurrence_caLowerCount {k : ℕ} (hk : 1 ≤ k) :
    (caLowerRecurrence k).IsSolution (fun n ↦ (caLowerCount k n : ℤ)) := by
  rw [LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq,
    caLowerRecurrence_denomPoly hk]
  exact ⟨1 - Polynomial.X ^ 2, degree_sub_X_sq_lt ℤ (show 2 < (caLowerRecurrence k).order from by
    change 2 < k + 2; omega), coe_caLowerDenomPoly_mul_mk_caLowerCount hk⟩

private theorem caLowerCoeffs_sum_eq {k : ℕ} (hk : 1 ≤ k) (u : ℕ → ℤ) (n : ℕ) :
    (∑ i : Fin (k + 2),
        ((if (i : ℕ) = k + 1 then (1 : ℤ) else 0) + (if (i : ℕ) = k then 1 else 0) +
          (if (i : ℕ) + 1 = k then -1 else 0) + (if (i : ℕ) = 0 then 2 else 0)) * u (n + i)) =
      u (n + k + 1) + u (n + k) - u (n + k - 1) + 2 * u n := by
  simp only [add_mul, Finset.sum_add_distrib]
  have h1 := sum_fin_ite_mul (d := k + 2) (j := k + 1) (by omega) 1 (fun i ↦ u (n + i))
  have h2 := sum_fin_ite_mul (d := k + 2) (j := k) (by omega) 1 (fun i ↦ u (n + i))
  have h4 := sum_fin_ite_mul (d := k + 2) (j := 0) (by omega) 2 (fun i ↦ u (n + i))
  have hiff : ∀ i : Fin (k + 2), ((i : ℕ) + 1 = k) ↔ (i : ℕ) = k - 1 := fun i ↦ by omega
  have h3 : (∑ i : Fin (k + 2), (if (i : ℕ) + 1 = k then (-1 : ℤ) else 0) * u (n + i)) =
      -u (n + k - 1) := by
    rw [show (fun i : Fin (k + 2) ↦ (if (i : ℕ) + 1 = k then (-1 : ℤ) else 0) * u (n + i)) =
        fun i : Fin (k + 2) ↦ (if (i : ℕ) = k - 1 then -1 else 0) * u (n + i) from
      funext fun i ↦ by simp [hiff i],
      sum_fin_ite_mul (d := k + 2) (j := k - 1) (by omega) (-1) (fun i ↦ u (n + i)),
      show n + (k - 1) = n + k - 1 by omega]; ring
  rw [h1, h2, h3, h4]; simp only [one_mul, ← add_assoc, add_zero]; ring

/-- Integer recurrence for `caLowerCount k` (`1 ≤ k`), proved from its generating function. -/
theorem caLowerCount_rec_gf_int {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (caLowerCount k (n + k + 2) : ℤ) =
      caLowerCount k (n + k + 1) + caLowerCount k (n + k) - caLowerCount k (n + k - 1) +
        2 * caLowerCount k n := by
  have h := isSolution_explicit (caLowerCoeff_eq_neg_coeff k)
    (caLowerDenomPoly_coeff_zero (R := ℤ) k) (caLowerDenomPoly_natDegree_le hk)
    (degree_sub_X_sq_lt ℤ (by omega)) (coe_caLowerDenomPoly_mul_mk_caLowerCount (R := ℤ) hk) n
  rw [← add_assoc] at h
  exact h.trans (caLowerCoeffs_sum_eq hk (fun t ↦ (caLowerCount k t : ℤ)) n)

/-- Natural-number recurrence for `caLowerCount k` (`1 ≤ k`), proved from its generating
function. -/
theorem caLowerCount_rec_gf {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    caLowerCount k (n + k + 2) + caLowerCount k (n + k - 1) =
      caLowerCount k (n + k + 1) + caLowerCount k (n + k) + 2 * caLowerCount k n := by
  have h := caLowerCount_rec_gf_int hk n; omega

/-- Index-shifted integer recurrence for `caLowerCount k` (`1 ≤ k`, `m ≥ k + 2`). -/
theorem caLowerCount_rec_gf_of_le {k m : ℕ} (hk : 1 ≤ k) (hm : k + 2 ≤ m) :
    (caLowerCount k m : ℤ) =
      caLowerCount k (m - 1) + caLowerCount k (m - 2) - caLowerCount k (m - 3) +
        2 * caLowerCount k (m - k - 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show n + (k + 2) = n + k + 2 by omega, show n + k + 2 - 1 = n + k + 1 by omega,
    show n + k + 2 - 2 = n + k by omega, show n + k + 2 - 3 = n + k - 1 by omega,
    show n + k + 2 - k - 2 = n by omega]; exact caLowerCount_rec_gf_int hk n

/-- Tribonacci recurrence `ca(n + 3) = ca(n + 2) + ca(n + 1) + ca(n)` proved from the `k = 1`
generating function. -/
theorem caCount_rec_gf (n : ℕ) :
    caCount (n + 3) = caCount (n + 2) + caCount (n + 1) + caCount n := by
  have h := caLowerCount_rec_gf (k := 1) le_rfl n
  simp only [caLowerCount_one_eq, Nat.add_sub_cancel] at h
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h; omega

/-- Index-shifted tribonacci recurrence `ca(m) = ca(m - 1) + ca(m - 2) + ca(m - 3)` (`m ≥ 3`). -/
theorem caCount_rec_gf_of_le {m : ℕ} (hm : 3 ≤ m) :
    caCount m = caCount (m - 1) + caCount (m - 2) + caCount (m - 3) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega]; exact caCount_rec_gf n

/-! #### Remark at Section 3 (`IsLowerCarlitzArndtLastGe k`) -/

private theorem caLowerLastGeOddCount_eq_card_posCompositions_filter (k n : ℕ) :
    caLowerLastGeOddCount k n =
      ((posCompositions n).filter fun K ↦
        PairwiseEvenRel (diffGe k) K ∧ K.length % 2 = 1 ∧
          (∀ x, K.getLast? = some x → k ≤ x)).card := by
  let e : LowerCarlitzArndtLastGeOdd k n ≃
      { K : List ℕ // K ∈ (posCompositions n).filter fun K ↦
        PairwiseEvenRel (diffGe k) K ∧ K.length % 2 = 1 ∧
          (∀ x, K.getLast? = some x → k ≤ x) } :=
    { toFun c := ⟨c.1.1.blocks, Finset.mem_filter.mpr ⟨(compositionEquivPosCompositions n c.1.1).2,
        (isLowerCarlitzArndtLastGe_iff k).mp c.1.2 |>.1, c.2,
        (isLowerCarlitzArndtLastGe_iff k).mp c.1.2 |>.2 c.2⟩⟩
      invFun K :=
        let hK := (Finset.mem_filter.mp K.2).2
        ⟨⟨(compositionEquivPosCompositions n).symm ⟨K.1, (Finset.mem_filter.mp K.2).1⟩,
          (isLowerCarlitzArndtLastGe_iff k).mpr ⟨hK.1, fun _ ↦ hK.2.2⟩⟩, hK.2.1⟩
      left_inv _ := Subtype.ext (Subtype.ext (Composition.ext rfl))
      right_inv _ := Subtype.ext rfl }
  rw [caLowerLastGeOddCount_def, Fintype.card_congr e, Fintype.card_coe]

/-- Exact sum formula `caLowerLastGeOddCount k n = ∑ i ∈ range (n + 1 - k), caLowerEvenCount k i`
(`1 ≤ k`, equal to `0` when `n < k`). -/
theorem caLowerLastGeOddCount_eq_sum_range {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    caLowerLastGeOddCount k n = ∑ i ∈ Finset.range (n + 1 - k), caLowerEvenCount k i := by
  let evenSet : ℕ → Finset (List ℕ) := fun m ↦
    (posCompositions m).filter fun K ↦ PairwiseEvenRel (diffGe k) K ∧ K.length % 2 = 0
  have hpart : ((posCompositions n).filter fun K ↦ PairwiseEvenRel (diffGe k) K ∧
        K.length % 2 = 1 ∧ (∀ x, K.getLast? = some x → k ≤ x)) =
      (Finset.range (n + 1 - k)).biUnion fun i ↦ (evenSet i).image fun L ↦ L.concat (n - i) := by
    ext K; simp only [evenSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, mem_posCompositions_iff]
    constructor
    · rintro ⟨⟨hpos, hsum⟩, hrel, hodd, hlast⟩
      rcases List.eq_nil_or_concat K with rfl | ⟨L, b, rfl⟩
      · simp at hodd
      · have hkb : k ≤ b := hlast b (by simp [List.concat_eq_append])
        simp only [List.concat_eq_append, List.sum_append, List.sum_singleton,
          List.length_append, List.length_singleton] at hsum hodd
        have hLeven : L.length % 2 = 0 := by omega
        rw [pairwiseEvenRel_concat_of_even hLeven b] at hrel
        exact ⟨L.sum, by omega, L, ⟨⟨fun x hx ↦ hpos x (by simp [hx]), rfl⟩, hrel, hLeven⟩,
          by simp [show n - L.sum = b by omega]⟩
    · rintro ⟨i, hi, L, ⟨⟨hLpos, hLsum⟩, hLrel, hLeven⟩, rfl⟩
      refine ⟨⟨fun x hx ↦ ?_, by simp [List.concat_eq_append, hLsum]; omega⟩,
        (pairwiseEvenRel_concat_of_even hLeven (n - i)).mpr hLrel,
        by simp [List.concat_eq_append]; omega, fun x hx ↦ ?_⟩
      · simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl <;> [exact hLpos x hx; omega]
      · simp only [List.concat_eq_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hx; omega
  rw [caLowerLastGeOddCount_eq_card_posCompositions_filter, hpart,
    card_biUnion_image_concat (Finset.range (n + 1 - k)) (fun i hi ↦ by
      rw [Finset.mem_range] at hi; omega)]
  exact Finset.sum_congr rfl fun i _ ↦ (caLowerEvenCount_eq_card_posCompositions_filter k i).symm

/-- Vanishing `caLowerLastGeOddCount k n = 0` for `n < k` (`1 ≤ k`). -/
theorem caLowerLastGeOddCount_eq_zero_of_lt {k n : ℕ} (hk : 1 ≤ k) (hn : n < k) :
    caLowerLastGeOddCount k n = 0 := by
  rw [caLowerLastGeOddCount_eq_sum_range hk n, show n + 1 - k = 0 by omega, Finset.range_zero,
    Finset.sum_empty]

/-- Generating function relation `(1 - X) * O_last = X^k * E` for `IsLowerCarlitzArndtLastGe k`
(`1 ≤ k`). -/
theorem one_sub_X_mul_mk_caLowerLastGeOddCount {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - PowerSeries.X : R⟦X⟧) * PowerSeries.mk (fun n ↦ (caLowerLastGeOddCount k n : R)) =
      PowerSeries.X ^ k * PowerSeries.mk (fun n ↦ (caLowerEvenCount k n : R)) := by
  ext n; rw [coeff_one_sub_X_mul_mk, PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp [caLowerLastGeOddCount_eq_zero_of_lt hk hk, show ¬(k ≤ 0) by omega]
  | succ m =>
    by_cases hkm : k ≤ m + 1
    · simp [hkm, caLowerLastGeOddCount_eq_sum_range hk,
        show m + 1 + 1 - k = (m + 1 - k) + 1 by omega, Finset.sum_range_succ]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hkm]
      rw [caLowerLastGeOddCount_eq_zero_of_lt hk (by omega),
        caLowerLastGeOddCount_eq_zero_of_lt hk (by omega), Nat.cast_zero, sub_self]

/-- Polynomial-clearing generating function for `caLowerLastGeCount k` (`1 ≤ k`). -/
theorem coe_caLowerDenomPoly_mul_mk_caLowerLastGeCount {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    ((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caLowerLastGeCount k n : R)) =
      ((1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 +
          Polynomial.X ^ k - Polynomial.X ^ (k + 2) : Polynomial R) : R⟦X⟧) := by
  have hsplit : PowerSeries.mk (fun n ↦ (caLowerLastGeCount k n : R)) =
      PowerSeries.mk (fun n ↦ (caLowerLastGeOddCount k n : R)) +
        PowerSeries.mk (fun n ↦ (caLowerEvenCount k n : R)) := by
    ext n; simp [caLowerLastGeCount_eq_odd_add_even, caLowerLastGeEvenCount_eq_caLowerEvenCount]
  have hmul : (1 - PowerSeries.X : R⟦X⟧) * (((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caLowerLastGeCount k n : R))) =
      (1 - PowerSeries.X : R⟦X⟧) * (1 - PowerSeries.X - PowerSeries.X ^ 2 +
        PowerSeries.X ^ 3 + PowerSeries.X ^ k - PowerSeries.X ^ (k + 2) : R⟦X⟧) := by
    calc (1 - PowerSeries.X : R⟦X⟧) * (((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) *
          PowerSeries.mk (fun n ↦ (caLowerLastGeCount k n : R)))
        = ((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) *
            ((1 - PowerSeries.X) * PowerSeries.mk (fun n ↦ (caLowerLastGeOddCount k n : R)) +
              (1 - PowerSeries.X) * PowerSeries.mk (fun n ↦ (caLowerEvenCount k n : R))) := by
          rw [hsplit, mul_add]; ring
      _ = (PowerSeries.X ^ k + (1 - PowerSeries.X)) *
            (((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) *
              PowerSeries.mk (fun n ↦ (caLowerEvenCount k n : R))) := by
          rw [one_sub_X_mul_mk_caLowerLastGeOddCount hk, ← add_mul]; ring
      _ = (PowerSeries.X ^ k + (1 - PowerSeries.X)) *
            ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) := by
          rw [coe_caLowerDenomPoly_mul_mk_caLowerEvenCount hk]
          simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
            Polynomial.coe_pow]; ring
      _ = _ := by rw [add_mul, mul_left_comm (PowerSeries.X ^ k), ← mul_add, pow_add]; ring_nf
  rw [cancel_one_sub_X_of_mul_eq hmul]
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_pow]

private theorem caLowerLastGeCount_zero (k : ℕ) : caLowerLastGeCount k 0 = 1 := by
  rw [caLowerLastGeCount_eq_card_posCompositions_filter, posCompositions_zero]
  simp [Finset.filter_singleton]

/-- Shifted polynomial-clearing generating function for `n ↦ caLowerLastGeCount k (n + 1)`
(`1 ≤ k`), showing the numerator polynomial has degree `k + 1 < k + 2`. -/
theorem coe_caLowerDenomPoly_mul_mk_caLowerLastGeCount_shift {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    ((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caLowerLastGeCount k (n + 1) : R)) =
      ((Polynomial.X ^ (k - 1) + Polynomial.X ^ (k + 1) : Polynomial R) : R⟦X⟧) := by
  have hdecomp : PowerSeries.mk (fun n ↦ (caLowerLastGeCount k n : R)) =
      1 + PowerSeries.X * PowerSeries.mk (fun n ↦ (caLowerLastGeCount k (n + 1) : R)) := by
    ext n; cases n with
    | zero => simp [caLowerLastGeCount_zero]
    | succ m =>
      rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
        ← pow_one (PowerSeries.X : R⟦X⟧), PowerSeries.coeff_X_pow_mul']; simp
  have hgf := coe_caLowerDenomPoly_mul_mk_caLowerLastGeCount (R := R) hk
  rw [hdecomp, mul_add, mul_one, mul_left_comm] at hgf
  have hdiff : ((caLowerDenomPoly k : Polynomial R) : R⟦X⟧) +
      PowerSeries.X * (PowerSeries.X ^ (k - 1) + PowerSeries.X ^ (k + 1) : R⟦X⟧) =
      ((1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 +
        Polynomial.X ^ k - Polynomial.X ^ (k + 2) : Polynomial R) : R⟦X⟧) := by
    rw [caLowerDenomPoly_def]
    simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_pow, Polynomial.coe_mul, coe_C_two]
    rw [mul_add, ← pow_succ', Nat.sub_add_cancel hk, ← pow_succ', show k + 1 + 1 = k + 2 by omega]
    ring
  rw [← hdiff] at hgf
  have hX := add_left_cancel hgf
  ext n; have hn := congrArg (PowerSeries.coeff (n + 1)) hX
  rw [← pow_one (PowerSeries.X : R⟦X⟧), PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul'] at hn
  simpa using hn

private theorem degree_shift_num_lt {k d : ℕ} (hd : k + 1 < d) :
    (Polynomial.X ^ (k - 1) + Polynomial.X ^ (k + 1) : Polynomial ℤ).degree < (d : ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- For `1 ≤ k`, the shifted sequence `n ↦ caLowerLastGeCount k (n + 1)` solves
`caLowerRecurrence k`. -/
theorem isSolution_caLowerRecurrence_caLowerLastGeCount_shift {k : ℕ} (hk : 1 ≤ k) :
    (caLowerRecurrence k).IsSolution (fun n ↦ (caLowerLastGeCount k (n + 1) : ℤ)) := by
  rw [LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq,
    caLowerRecurrence_denomPoly hk]
  exact ⟨Polynomial.X ^ (k - 1) + Polynomial.X ^ (k + 1),
    degree_shift_num_lt (show k + 1 < (caLowerRecurrence k).order from by
      change k + 1 < k + 2; omega),
    coe_caLowerDenomPoly_mul_mk_caLowerLastGeCount_shift hk⟩

/-- For `1 ≤ k` and `m ≥ k + 3`, `caLowerLastGeCount k` satisfies the same recurrence as
`caLowerCount k`. -/
theorem caLowerLastGeCount_rec_of_le {k m : ℕ} (hk : 1 ≤ k) (hm : k + 3 ≤ m) :
    (caLowerLastGeCount k m : ℤ) =
      caLowerLastGeCount k (m - 1) + caLowerLastGeCount k (m - 2) -
        caLowerLastGeCount k (m - 3) + 2 * caLowerLastGeCount k (m - k - 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := (isSolution_explicit (caLowerCoeff_eq_neg_coeff k)
    (caLowerDenomPoly_coeff_zero (R := ℤ) k) (caLowerDenomPoly_natDegree_le hk)
    (degree_shift_num_lt (Nat.lt_succ_self (k + 1)))
    (coe_caLowerDenomPoly_mul_mk_caLowerLastGeCount_shift (R := ℤ) hk) n).trans
    (caLowerCoeffs_sum_eq hk (fun t ↦ (caLowerLastGeCount k (t + 1) : ℤ)) n)
  rw [show n + (k + 3) = n + (k + 2) + 1 by omega,
    show n + (k + 2) + 1 - 1 = n + k + 1 + 1 by omega,
    show n + (k + 2) + 1 - 2 = n + k + 1 by omega,
    show n + (k + 2) + 1 - 3 = n + k - 1 + 1 by omega,
    show n + (k + 2) + 1 - k - 2 = n + 1 by omega]
  exact h

/-- Initial-value discrepancy at `k = 2, m = 4` for `caLowerLastGeCount`: `caLowerLastGeCount 2`
takes values `(1, 0, 1, 1, 3)` on `n = 0..4`, so `3 ≠ 1 + 1 - 0 + 2 * 1 = 4`. -/
theorem caLowerLastGeCount_two_initial_discrepancy :
    caLowerLastGeCount 2 0 = 1 ∧ caLowerLastGeCount 2 1 = 0 ∧
      caLowerLastGeCount 2 2 = 1 ∧ caLowerLastGeCount 2 3 = 1 ∧
      caLowerLastGeCount 2 4 = 3 ∧
      (caLowerLastGeCount 2 4 : ℤ) ≠
        caLowerLastGeCount 2 3 + caLowerLastGeCount 2 2 - caLowerLastGeCount 2 1 +
          2 * caLowerLastGeCount 2 0 := by
  have hp : ∀ m ≤ 3, posPairCount (diffGe 2) m = 0 := fun m hm ↦ by
    rw [posPairCount_diffGe (by decide)]; omega
  have he0 : caLowerEvenCount 2 0 = 1 := by simp [caLowerEvenCount_eq_evenPairwiseCount]
  have he_le : ∀ m, 1 ≤ m → m ≤ 3 → caLowerEvenCount 2 m = 0 := fun m hm1 hm3 ↦ by
    rw [caLowerEvenCount_eq_evenPairwiseCount, evenPairwiseCount_of_pos _ hm1]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [hp j (by omega), zero_mul]
  have he1 := he_le 1 (by decide) (by decide)
  have he2 := he_le 2 (by decide) (by decide); have he3 := he_le 3 (by decide) (by decide)
  have he4 : caLowerEvenCount 2 4 = 2 := by
    rw [caLowerEvenCount_eq_evenPairwiseCount, evenPairwiseCount_of_pos _ (by decide)]
    have hIcc : Finset.Icc 1 4 = insert 4 (Finset.Icc 1 3) := by decide
    rw [hIcc, Finset.sum_insert (by decide), show posPairCount (diffGe 2) 4 = 2 by
        simp [posPairCount_diffGe], Nat.sub_self, ← caLowerEvenCount_eq_evenPairwiseCount, he0,
      Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [hp j (by omega), zero_mul],
      add_zero, mul_one]
  have hstep : ∀ n, caLowerLastGeCount 2 n =
      (∑ i ∈ Finset.range (n + 1 - 2), caLowerEvenCount 2 i) + caLowerEvenCount 2 n := fun n ↦ by
    rw [caLowerLastGeCount_eq_odd_add_even, caLowerLastGeEvenCount_eq_caLowerEvenCount,
      caLowerLastGeOddCount_eq_sum_range (by decide)]
  exact ⟨by simp [hstep 0, he0], by simp [hstep 1, he1], by simp [hstep 2, he0, he2],
    by simp [hstep 3, Finset.sum_range_succ, he0, he1, he3],
    by simp [hstep 4, Finset.sum_range_succ, he0, he1, he2, he4], by
      simp [hstep 0, hstep 1, hstep 2, hstep 3, hstep 4, Finset.sum_range_succ, he0, he1, he2,
        he3, he4]⟩

end LowerGF

end Papers.arxiv_2512_12354
