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
public import Papers.arxiv_2512_12354.LowerGeneratingFunctions

/-!
# Upper-Bounded Carlitz--Arndt Generating Functions, Recurrences, and Tables

Formalizes the generating functions and linear recurrences for upper-bounded generalized
Carlitz--Arndt compositions `CA_{\le k}(n)` together with the algebraic enumeration tables
`\label{tabgek}` and `\label{tablek}` from Brian Hopkins and Aram Tangboonduangjit,
*"Arndt and Carlitz Compositions"* (`ArndtCarlitz.tex`,
`arXiv:2512.12354`, Sections 3–4), re-exporting
`Papers.arxiv_2512_12354.PairwiseGeneratingFunctions` and
`Papers.arxiv_2512_12354.LowerGeneratingFunctions`:

- **Pair generating function**: `Papers.arxiv_2512_12354.posPairCount_diffLe`,
  `Papers.arxiv_2512_12354.one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffLe`,
  `Papers.arxiv_2512_12354.mk_posPairCount_diffLe_eq_mul_invOfUnit`, and
  `Papers.arxiv_2512_12354.mk_posPairCount_diffLe_eq_mul_inv`.
- **Generating functions**: `Papers.arxiv_2512_12354.caUpperDenomPoly`,
  `Papers.arxiv_2512_12354.caUpperSumDenomPoly`,
  `Papers.arxiv_2512_12354.one_sub_X_mul_caUpperSumDenomPoly`,
  `Papers.arxiv_2512_12354.coe_caUpperDenomPoly_mul_mk_caUpperEvenCount`,
  `Papers.arxiv_2512_12354.coe_caUpperDenomPoly_mul_mk_caUpperCount`,
  `Papers.arxiv_2512_12354.coe_caUpperDenomPoly_mul_mk_caUpperOddCount`,
  `Papers.arxiv_2512_12354.coe_caUpperSumDenomPoly_mul_mk_caUpperCount`,
  `Papers.arxiv_2512_12354.mk_caUpperCount_eq_one_sub_X_sq_mul_invOfUnit`,
  `Papers.arxiv_2512_12354.mk_caUpperCount_eq_one_add_X_mul_invOfUnit`,
  `Papers.arxiv_2512_12354.mk_caUpperCount_eq_one_sub_X_sq_mul_inv`, and
  `Papers.arxiv_2512_12354.mk_caUpperCount_eq_one_add_X_mul_inv`.
- **Linear recurrences**: `Papers.arxiv_2512_12354.caUpperRecurrenceCompact`,
  `Papers.arxiv_2512_12354.isSolution_caUpperRecurrenceCompact`,
  `Papers.arxiv_2512_12354.caUpperCount_rec_compact_int`,
  `Papers.arxiv_2512_12354.caUpperCount_rec_compact`,
  `Papers.arxiv_2512_12354.caUpperCount_rec_compact_of_le`,
  `Papers.arxiv_2512_12354.caUpperRecurrenceSum`,
  `Papers.arxiv_2512_12354.isSolution_caUpperRecurrenceSum`,
  `Papers.arxiv_2512_12354.caUpperCount_rec_sum`, and
  `Papers.arxiv_2512_12354.caUpperCount_rec_sum_of_le`.
- **Tables**: `Papers.arxiv_2512_12354.caLowerCount_tabgek` and
  `Papers.arxiv_2512_12354.caUpperCount_tablek`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`): Section 3
(Table `\label{tabgek}`) and Section 4 (`\label{lek}`, Table `\label{tablek}`,
closing recurrence Remark).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open Combinatorics
open scoped Finset PowerSeries

/-! ### Upper-bounded generalized Carlitz--Arndt generating functions and recurrences -/

section UpperGF

/-- Complement formula `posPairCount (diffLe k) m = (m - 1) - posPairCount (diffGe (k + 1)) m`. -/
theorem posPairCount_diffLe (k m : ℕ) :
    posPairCount (diffLe k) m = (m - 1) - posPairCount (diffGe (k + 1)) m := by
  rw [posPairCount_def, posPairCount_def]
  have hfilter : (Finset.Ico 1 m).filter (fun a ↦ ¬diffLe k a (m - a)) =
      (Finset.Ico 1 m).filter (fun a ↦ diffGe (k + 1) a (m - a)) := by
    refine Finset.filter_congr fun a _ ↦ ?_
    rw [not_diffLe_iff, diffGe_def]; omega
  have hsum := Finset.card_filter_add_card_filter_not (fun a ↦ diffLe k a (m - a))
    (s := Finset.Ico 1 m)
  rw [hfilter, Nat.card_Ico] at hsum; omega

/-- Pair generating function identity for `diffLe k`:
`((1 - X) * (1 - X^2)) * ∑_{m ≥ 0} posPairCount (diffLe k) m * X^m = X^2 + X^3 - 2 * X^(k + 3)`. -/
theorem one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffLe {R : Type*} [CommRing R] (k : ℕ) :
    ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) : R⟦X⟧) *
        PowerSeries.mk (fun m ↦ (posPairCount (diffLe k) m : R)) =
      PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ (k + 3) := by
  have hsplit : PowerSeries.mk (fun m ↦ (posPairCount (diffLe k) m : R)) =
      PowerSeries.mk (fun m ↦ ((m - 1 : ℕ) : R)) -
        PowerSeries.mk (fun m ↦ (posPairCount (diffGe (k + 1)) m : R)) := by
    ext m
    have hle : posPairCount (diffGe (k + 1)) m ≤ m - 1 := by
      rw [posPairCount_def]; exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      posPairCount_diffLe k m, Nat.cast_sub hle]
  have hlin : ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) : R⟦X⟧) *
        PowerSeries.mk (fun m ↦ ((m - 1 : ℕ) : R)) = PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    have hstep1 : (1 - PowerSeries.X : R⟦X⟧) * PowerSeries.mk (fun m ↦ ((m - 1 : ℕ) : R)) =
        PowerSeries.mk fun m ↦ if 2 ≤ m then (1 : R) else 0 := by
      ext m; rw [coeff_one_sub_X_mul_mk, PowerSeries.coeff_mk]
      rcases m with _ | _ | i
      · simp
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, show 2 ≤ i + 2 by omega]
        push_cast; ring
    rw [mul_comm (1 - PowerSeries.X : R⟦X⟧), mul_assoc, hstep1]
    ext m; rw [coeff_one_sub_X_sq_mul_mk, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    rcases lt_or_ge m 2 with hm | hm
    · simp [hm, show m ≠ 2 by omega, show m ≠ 3 by omega, show ¬(2 ≤ m) by omega]
    · rcases eq_or_ne m 2 with rfl | hm2
      · simp
      · rcases eq_or_ne m 3 with rfl | hm3
        · simp
        · simp [show ¬(m < 2) by omega, hm, show 2 ≤ m - 2 by omega, hm2, hm3]
  rw [hsplit, mul_sub, hlin,
    one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffGe (k := k + 1) (by omega),
    show k + 1 + 2 = k + 3 by omega]

/-- `invOfUnit` form of the pair generating function for `diffLe k`. -/
theorem mk_posPairCount_diffLe_eq_mul_invOfUnit {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun m ↦ (posPairCount (diffLe k) m : R)) =
      (PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ (k + 3)) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) : R⟦X⟧) 1 :=
  eq_mul_invOfUnit_of_mul_eq (by simp)
    (one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffLe k)

/-- Field rational form of the pair generating function for `diffLe k`. -/
theorem mk_posPairCount_diffLe_eq_mul_inv {K : Type*} [Field K] (k : ℕ) :
    PowerSeries.mk (fun m ↦ (posPairCount (diffLe k) m : K)) =
      (PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ (k + 3)) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) : K⟦X⟧)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr
    (by rw [mul_comm, one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffLe])

/-- Compact reciprocal characteristic polynomial `1 - X - 2 * X^2 + 2 * X^(k + 3)` for
`caUpperCount k`. -/
noncomputable def caUpperDenomPoly {R : Type*} [CommRing R] (k : ℕ) : Polynomial R :=
  1 - Polynomial.X - Polynomial.C (2 : R) * Polynomial.X ^ 2 +
    Polynomial.C (2 : R) * Polynomial.X ^ (k + 3)

/-- Definitional unfolding lemma for `caUpperDenomPoly`. -/
theorem caUpperDenomPoly_def {R : Type*} [CommRing R] (k : ℕ) :
    (caUpperDenomPoly k : Polynomial R) =
      1 - Polynomial.X - Polynomial.C (2 : R) * Polynomial.X ^ 2 +
        Polynomial.C (2 : R) * Polynomial.X ^ (k + 3) := rfl

/-- Constant coefficient `(caUpperDenomPoly k).coeff 0 = 1`. -/
@[simp, grind =] theorem caUpperDenomPoly_coeff_zero {R : Type*} [CommRing R] (k : ℕ) :
    (caUpperDenomPoly k : Polynomial R).coeff 0 = 1 := by
  simp [caUpperDenomPoly_def, Polynomial.coeff_X]

/-- Degree bound `(caUpperDenomPoly k).natDegree ≤ k + 3`. -/
theorem caUpperDenomPoly_natDegree_le {R : Type*} [CommRing R] (k : ℕ) :
    (caUpperDenomPoly k : Polynomial R).natDegree ≤ k + 3 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
  simp only [caUpperDenomPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]; simp

/-- Reduced reciprocal characteristic polynomial `1 - 2 * ∑ i ∈ Icc 2 (k + 2), X^i` for
`caUpperCount k`. -/
noncomputable def caUpperSumDenomPoly {R : Type*} [CommRing R] (k : ℕ) : Polynomial R :=
  1 - Polynomial.C (2 : R) * ∑ i ∈ Finset.Icc 2 (k + 2), Polynomial.X ^ i

/-- Definitional unfolding lemma for `caUpperSumDenomPoly`. -/
theorem caUpperSumDenomPoly_def {R : Type*} [CommRing R] (k : ℕ) :
    (caUpperSumDenomPoly k : Polynomial R) =
      1 - Polynomial.C (2 : R) * ∑ i ∈ Finset.Icc 2 (k + 2), Polynomial.X ^ i := rfl

/-- Constant coefficient `(caUpperSumDenomPoly k).coeff 0 = 1`. -/
@[simp, grind =] theorem caUpperSumDenomPoly_coeff_zero {R : Type*} [CommRing R] (k : ℕ) :
    (caUpperSumDenomPoly k : Polynomial R).coeff 0 = 1 := by
  rw [caUpperSumDenomPoly_def, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
    Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)],
    mul_zero, sub_zero]

/-- Degree bound `(caUpperSumDenomPoly k).natDegree ≤ k + 2`. -/
theorem caUpperSumDenomPoly_natDegree_le {R : Type*} [CommRing R] (k : ℕ) :
    (caUpperSumDenomPoly k : Polynomial R).natDegree ≤ k + 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm
  rw [caUpperSumDenomPoly_def, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, ite_eq_right (by omega),
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)],
    mul_zero, sub_zero]

/-- Polynomial factorization `(1 - X) * caUpperSumDenomPoly k = caUpperDenomPoly k`. -/
theorem one_sub_X_mul_caUpperSumDenomPoly {R : Type*} [CommRing R] (k : ℕ) :
    (1 - Polynomial.X : Polynomial R) * caUpperSumDenomPoly k = caUpperDenomPoly k := by
  have htel : (1 - Polynomial.X : Polynomial R) * ∑ i ∈ Finset.Icc 2 (k + 2), Polynomial.X ^ i =
      Polynomial.X ^ 2 - Polynomial.X ^ (k + 3) := by
    induction k with
    | zero => simp [Finset.Icc_self]; ring
    | succ k ih =>
      rw [show Finset.Icc 2 (k + 1 + 2) = insert (k + 3) (Finset.Icc 2 (k + 2)) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), mul_add, ih]; ring
  rw [caUpperSumDenomPoly_def, caUpperDenomPoly_def, mul_sub, mul_one, mul_left_comm, htel]
  simp only [map_ofNat]; ring

private theorem coe_caUpperDenomPoly_eq {R : Type*} [CommRing R] (k : ℕ) :
    ((caUpperDenomPoly k : Polynomial R) : R⟦X⟧) =
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) -
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) *
          PowerSeries.mk (fun m ↦ (posPairCount (diffLe k) m : R)) := by
  rw [one_sub_X_mul_one_sub_X_sq_mul_mk_posPairCount_diffLe, caUpperDenomPoly_def]
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_pow, Polynomial.coe_mul, coe_C_two]
  rw [show PowerSeries.X ^ (k + 3) = PowerSeries.X ^ 3 * PowerSeries.X ^ k by
    rw [← pow_add, add_comm]]; ring

/-- Even-length generating function for `CA_{\le k}`. -/
theorem coe_caUpperDenomPoly_mul_mk_caUpperEvenCount {R : Type*} [CommRing R] (k : ℕ) :
    ((caUpperDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caUpperEvenCount k n : R)) =
      ((1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial R) : R⟦X⟧) := by
  simpa only [caUpperEvenCount_eq_evenPairwiseCount] using
    coe_mul_mk_even_of_pair (diffLe k) (coe_caUpperDenomPoly_eq k)

/-- Compact polynomial-clearing generating function for `caUpperCount k`. -/
theorem coe_caUpperDenomPoly_mul_mk_caUpperCount {R : Type*} [CommRing R] (k : ℕ) :
    ((caUpperDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caUpperCount k n : R)) =
      ((1 - Polynomial.X ^ 2 : Polynomial R) : R⟦X⟧) := by
  simpa only [caUpperCount_eq_pairwiseCount] using
    coe_mul_mk_total_of_pair (diffLe k) (coe_caUpperDenomPoly_eq k)

/-- Odd-length generating function for `CA_{\le k}`. -/
theorem coe_caUpperDenomPoly_mul_mk_caUpperOddCount {R : Type*} [CommRing R] (k : ℕ) :
    ((caUpperDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caUpperOddCount k n : R)) =
      ((Polynomial.X - Polynomial.X ^ 3 : Polynomial R) : R⟦X⟧) := by
  simpa only [caUpperOddCount_eq_oddPairwiseCount] using
    coe_mul_mk_odd_of_pair (diffLe k) (coe_caUpperDenomPoly_eq k)

/-- Reduced polynomial-clearing generating function for `caUpperCount k`, obtained after
cancelling `(1 - X)`. -/
theorem coe_caUpperSumDenomPoly_mul_mk_caUpperCount {R : Type*} [CommRing R] (k : ℕ) :
    ((caUpperSumDenomPoly k : Polynomial R) : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (caUpperCount k n : R)) =
      ((1 + Polynomial.X : Polynomial R) : R⟦X⟧) := by
  refine cancel_one_sub_X_of_mul_eq ?_
  calc (1 - PowerSeries.X : R⟦X⟧) * (((caUpperSumDenomPoly k : Polynomial R) : R⟦X⟧) *
          PowerSeries.mk (fun n ↦ (caUpperCount k n : R)))
      = (((1 - Polynomial.X : Polynomial R) * caUpperSumDenomPoly k : Polynomial R) : R⟦X⟧) *
          PowerSeries.mk (fun n ↦ (caUpperCount k n : R)) := by simp [mul_assoc]
    _ = ((1 - Polynomial.X ^ 2 : Polynomial R) : R⟦X⟧) := by
        rw [one_sub_X_mul_caUpperSumDenomPoly, coe_caUpperDenomPoly_mul_mk_caUpperCount]
    _ = (1 - PowerSeries.X : R⟦X⟧) * ((1 + Polynomial.X : Polynomial R) : R⟦X⟧) := by
        simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
          Polynomial.coe_pow]; ring

/-- `invOfUnit` compact rational generating function for `caUpperCount k`. -/
theorem mk_caUpperCount_eq_one_sub_X_sq_mul_invOfUnit {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (caUpperCount k n : R)) =
      (1 - PowerSeries.X ^ 2 : R⟦X⟧) *
        PowerSeries.invOfUnit ((caUpperDenomPoly k : Polynomial R) : R⟦X⟧) 1 := by
  simpa using eq_mul_invOfUnit_of_mul_eq
    (by rw [Polynomial.constantCoeff_coe, caUpperDenomPoly_coeff_zero]; rfl)
    (coe_caUpperDenomPoly_mul_mk_caUpperCount (R := R) k)

/-- `invOfUnit` reduced rational generating function for `caUpperCount k`. -/
theorem mk_caUpperCount_eq_one_add_X_mul_invOfUnit {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (caUpperCount k n : R)) =
      (1 + PowerSeries.X : R⟦X⟧) *
        PowerSeries.invOfUnit ((caUpperSumDenomPoly k : Polynomial R) : R⟦X⟧) 1 := by
  simpa using eq_mul_invOfUnit_of_mul_eq
    (by rw [Polynomial.constantCoeff_coe, caUpperSumDenomPoly_coeff_zero]; rfl)
    (coe_caUpperSumDenomPoly_mul_mk_caUpperCount (R := R) k)

/-- Field compact rational generating function for `caUpperCount k`. -/
theorem mk_caUpperCount_eq_one_sub_X_sq_mul_inv {K : Type*} [Field K] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (caUpperCount k n : K)) =
      (1 - PowerSeries.X ^ 2 : K⟦X⟧) * ((caUpperDenomPoly k : Polynomial K) : K⟦X⟧)⁻¹ := by
  simpa using mk_eq_coe_mul_inv_of_mul_eq (caUpperDenomPoly_coeff_zero k)
    (coe_caUpperDenomPoly_mul_mk_caUpperCount k)

/-- Field reduced rational generating function for `caUpperCount k`. -/
theorem mk_caUpperCount_eq_one_add_X_mul_inv {K : Type*} [Field K] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (caUpperCount k n : K)) =
      (1 + PowerSeries.X : K⟦X⟧) * ((caUpperSumDenomPoly k : Polynomial K) : K⟦X⟧)⁻¹ := by
  simpa using mk_eq_coe_mul_inv_of_mul_eq (caUpperSumDenomPoly_coeff_zero k)
    (coe_caUpperSumDenomPoly_mul_mk_caUpperCount k)

/-- Compact linear recurrence over `ℤ` of order `k + 3` for `caUpperCount k`. -/
def caUpperRecurrenceCompact (k : ℕ) : LinearRecurrence ℤ where
  order := k + 3
  coeffs i :=
    (if (i : ℕ) = k + 2 then 1 else 0) + (if (i : ℕ) = k + 1 then 2 else 0) +
      (if (i : ℕ) = 0 then -2 else 0)

private theorem caUpperCompactCoeff_eq_neg_coeff (k : ℕ) (i : Fin (k + 3)) :
    ((if (i : ℕ) = k + 2 then (1 : ℤ) else 0) + (if (i : ℕ) = k + 1 then 2 else 0) +
        (if (i : ℕ) = 0 then -2 else 0)) =
      -(caUpperDenomPoly k : Polynomial ℤ).coeff (k + 3 - i) := by
  have hi := i.isLt
  rw [caUpperDenomPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero, show k + 3 - (i : ℕ) ≠ 0 by omega, ↓reduceIte,
    show (1 = k + 3 - (i : ℕ)) ↔ (i : ℕ) = k + 2 by omega,
    show (k + 3 - (i : ℕ) = 2) ↔ (i : ℕ) = k + 1 by omega,
    show (k + 3 - (i : ℕ) = k + 3) ↔ (i : ℕ) = 0 by omega]
  split_ifs <;> omega

/-- Coefficient identification
`(caUpperRecurrenceCompact k).coeffs i = -(caUpperDenomPoly k).coeff (k + 3 - i)`. -/
theorem caUpperRecurrenceCompact_coeffs_eq (k : ℕ) (i : Fin (k + 3)) :
    (caUpperRecurrenceCompact k).coeffs i =
      -(caUpperDenomPoly k : Polynomial ℤ).coeff (k + 3 - i) :=
  caUpperCompactCoeff_eq_neg_coeff k i

/-- Identifies `(caUpperRecurrenceCompact k).denomPoly` with `caUpperDenomPoly k`. -/
theorem caUpperRecurrenceCompact_denomPoly (k : ℕ) :
    (caUpperRecurrenceCompact k).denomPoly = caUpperDenomPoly k :=
  denomPoly_eq_of_coeffs_eq (caUpperRecurrenceCompact_coeffs_eq k) (caUpperDenomPoly_coeff_zero k)
    (caUpperDenomPoly_natDegree_le k)

/-- Algebraic proof via `LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq`
that `caUpperCount k` solves `caUpperRecurrenceCompact k`. -/
theorem isSolution_caUpperRecurrenceCompact (k : ℕ) :
    (caUpperRecurrenceCompact k).IsSolution (fun n ↦ (caUpperCount k n : ℤ)) := by
  rw [LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq,
    caUpperRecurrenceCompact_denomPoly]
  exact ⟨1 - Polynomial.X ^ 2, degree_sub_X_sq_lt ℤ (show 2 < (caUpperRecurrenceCompact k).order
    from by change 2 < k + 3; omega), coe_caUpperDenomPoly_mul_mk_caUpperCount k⟩

/-- Compact integer recurrence for `caUpperCount k`, proved from its generating function. -/
theorem caUpperCount_rec_compact_int (k n : ℕ) :
    (caUpperCount k (n + k + 3) : ℤ) =
      caUpperCount k (n + k + 2) + 2 * caUpperCount k (n + k + 1) - 2 * caUpperCount k n := by
  have h := isSolution_explicit (caUpperCompactCoeff_eq_neg_coeff k)
    (caUpperDenomPoly_coeff_zero (R := ℤ) k) (caUpperDenomPoly_natDegree_le k)
    (degree_sub_X_sq_lt ℤ (by omega)) (coe_caUpperDenomPoly_mul_mk_caUpperCount (R := ℤ) k) n
  simp only [add_mul, Finset.sum_add_distrib] at h
  rw [sum_fin_ite_mul (d := k + 3) (j := k + 2) (by omega) 1
      (fun i ↦ (caUpperCount k (n + i) : ℤ)),
    sum_fin_ite_mul (d := k + 3) (j := k + 1) (by omega) 2
      (fun i ↦ (caUpperCount k (n + i) : ℤ)),
    sum_fin_ite_mul (d := k + 3) (j := 0) (by omega) (-2)
      (fun i ↦ (caUpperCount k (n + i) : ℤ)),
    ← add_assoc] at h; rw [h]; simp only [one_mul, ← add_assoc, add_zero]; ring

/-- Compact natural-number recurrence for `caUpperCount k`. -/
theorem caUpperCount_rec_compact (k n : ℕ) :
    caUpperCount k (n + k + 3) + 2 * caUpperCount k n =
      caUpperCount k (n + k + 2) + 2 * caUpperCount k (n + k + 1) := by
  have h := caUpperCount_rec_compact_int k n; omega

/-- Index-shifted compact integer recurrence for `caUpperCount k` (`m ≥ k + 3`). -/
theorem caUpperCount_rec_compact_of_le {k m : ℕ} (hm : k + 3 ≤ m) :
    (caUpperCount k m : ℤ) =
      caUpperCount k (m - 1) + 2 * caUpperCount k (m - 2) - 2 * caUpperCount k (m - k - 3) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show n + (k + 3) = n + k + 3 by omega, show n + k + 3 - 1 = n + k + 2 by omega,
    show n + k + 3 - 2 = n + k + 1 by omega, show n + k + 3 - k - 3 = n by omega]
  exact caUpperCount_rec_compact_int k n

/-- Summation linear recurrence over `ℤ` of order `k + 2` for `caUpperCount k`. -/
def caUpperRecurrenceSum (k : ℕ) : LinearRecurrence ℤ where
  order := k + 2
  coeffs i := if (i : ℕ) ≤ k then 2 else 0

private theorem caUpperSumCoeff_eq_neg_coeff (k : ℕ) (i : Fin (k + 2)) :
    (if (i : ℕ) ≤ k then (2 : ℤ) else 0) =
      -(caUpperSumDenomPoly k : Polynomial ℤ).coeff (k + 2 - i) := by
  have hi := i.isLt
  rw [caUpperSumDenomPoly_def, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [show k + 2 - (i : ℕ) ≠ 0 by omega, ↓reduceIte, zero_sub, neg_neg,
    Polynomial.coeff_X_pow]
  by_cases hik : (i : ℕ) ≤ k
  · simp only [hik, ↓reduceIte]
    rw [Finset.sum_eq_single (k + 2 - i)]
    · simp
    · intro j _ hj; rw [ite_eq_right (by omega)]
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  · simp only [hik, ↓reduceIte]
    rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [ite_eq_right (by omega)], mul_zero]

/-- Coefficient identification
`(caUpperRecurrenceSum k).coeffs i = -(caUpperSumDenomPoly k).coeff (k + 2 - i)`. -/
theorem caUpperRecurrenceSum_coeffs_eq (k : ℕ) (i : Fin (k + 2)) :
    (caUpperRecurrenceSum k).coeffs i =
      -(caUpperSumDenomPoly k : Polynomial ℤ).coeff (k + 2 - i) :=
  caUpperSumCoeff_eq_neg_coeff k i

/-- Identifies `(caUpperRecurrenceSum k).denomPoly` with `caUpperSumDenomPoly k`. -/
theorem caUpperRecurrenceSum_denomPoly (k : ℕ) :
    (caUpperRecurrenceSum k).denomPoly = caUpperSumDenomPoly k :=
  denomPoly_eq_of_coeffs_eq (caUpperRecurrenceSum_coeffs_eq k) (caUpperSumDenomPoly_coeff_zero k)
    (caUpperSumDenomPoly_natDegree_le k)

private theorem degree_one_add_X_lt (k : ℕ) :
    (1 + Polynomial.X : Polynomial ℤ).degree < (k + 2 : ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- Algebraic proof via `LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq`
that `caUpperCount k` solves `caUpperRecurrenceSum k`. -/
theorem isSolution_caUpperRecurrenceSum (k : ℕ) :
    (caUpperRecurrenceSum k).IsSolution (fun n ↦ (caUpperCount k n : ℤ)) := by
  rw [LinearRecurrence.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq,
    caUpperRecurrenceSum_denomPoly]
  exact ⟨1 + Polynomial.X, show (1 + Polynomial.X : Polynomial ℤ).degree <
      ((caUpperRecurrenceSum k).order : ℕ) from degree_one_add_X_lt k,
    coe_caUpperSumDenomPoly_mul_mk_caUpperCount k⟩

/-- Summation recurrence `ca_{\le k}(n + k + 2) = 2 * ∑ i ∈ range (k + 1), ca_{\le k}(n + i)`
proved algebraically from the reduced generating function. -/
theorem caUpperCount_rec_sum (k n : ℕ) :
    caUpperCount k (n + k + 2) =
      2 * ∑ i ∈ Finset.range (k + 1), caUpperCount k (n + i) := by
  have h := isSolution_explicit (caUpperSumCoeff_eq_neg_coeff k)
    (caUpperSumDenomPoly_coeff_zero (R := ℤ) k) (caUpperSumDenomPoly_natDegree_le k)
    (degree_one_add_X_lt k) (coe_caUpperSumDenomPoly_mul_mk_caUpperCount (R := ℤ) k) n
  rw [Fin.sum_univ_castSucc] at h
  have hlast : (if ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) ≤ k then (2 : ℤ) else 0) = 0 := by
    simp
  have hhead :
      (∑ i : Fin (k + 1),
          (if ((i.castSucc : Fin (k + 2)) : ℕ) ≤ k then (2 : ℤ) else 0) *
            (caUpperCount k (n + i.castSucc) : ℤ)) =
        2 * ∑ i ∈ Finset.range (k + 1), (caUpperCount k (n + i) : ℤ) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ (2 : ℤ) * caUpperCount k (n + i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
    simp [Fin.val_castSucc, hle]
  rw [hlast, zero_mul, add_zero, hhead] at h
  exact Int.ofNat.inj (by simpa [add_assoc] using h)

/-- Index-shifted summation recurrence for `caUpperCount k` (`m ≥ k + 2`). -/
theorem caUpperCount_rec_sum_of_le {k m : ℕ} (hm : k + 2 ≤ m) :
    caUpperCount k m =
      2 * ∑ i ∈ Finset.range (k + 1), caUpperCount k (m - k - 2 + i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show n + (k + 2) = n + k + 2 by omega, show n + k + 2 - k - 2 = n by omega]
  exact caUpperCount_rec_sum k n

end UpperGF

/-! ### Enumeration tables for `caLowerCount` and `caUpperCount` (`k = 1..4`, `n = 1..10`) -/

section EnumerationTables

private theorem caLowerStep (k m : ℕ) (hk : 1 ≤ k) (hm : k + 2 ≤ m) {a b c d e : ℕ}
    (ha : caLowerCount k (m - 1) = a) (hb : caLowerCount k (m - 2) = b)
    (hc : caLowerCount k (m - 3) = c) (hd : caLowerCount k (m - k - 2) = d)
    (he : (e : ℤ) = a + b - c + 2 * d) : caLowerCount k m = e := by
  have h := caLowerCount_rec_gf_of_le hk hm; omega

private theorem caUpperStep (k m : ℕ) (hm : k + 3 ≤ m) {a b c e : ℕ}
    (ha : caUpperCount k (m - 1) = a) (hb : caUpperCount k (m - 2) = b)
    (hc : caUpperCount k (m - k - 3) = c) (he : (e : ℤ) = a + 2 * b - 2 * c) :
    caUpperCount k m = e := by
  have h := caUpperCount_rec_compact_of_le hm; omega

private theorem caUpperPow (k n e : ℕ) (h : n ≤ k + 2) (he : 2 ^ (n - 1) = e) :
    caUpperCount k n = e := by
  rw [caUpperCount_eq_two_pow_of_le h, he]

private theorem caUpperAdd3 (k e : ℕ) (he : 2 ^ (k + 2) - 2 = e) :
    caUpperCount k (k + 3) = e := by
  rw [caUpperCount_add_three k, he]

private theorem caLowerOne3 (k : ℕ) (hk : 2 ≤ k) :
    caLowerCount k 1 = 1 ∧ caLowerCount k 2 = 1 ∧ caLowerCount k 3 = 1 :=
  ⟨caLowerCount_eq_one_of_le (by omega), caLowerCount_eq_one_of_le (by omega),
    caLowerCount_eq_one_of_le (by omega)⟩

private theorem caLowerStep2 (k m : ℕ) (hk : 1 ≤ k) (hm : k + 2 ≤ m) {a b c d e : ℕ} (f g : ℕ)
    (ha : caLowerCount k (m - 1) = a) (hb : caLowerCount k (m - 2) = b)
    (hc : caLowerCount k (m - 3) = c) (hd : caLowerCount k (m - k - 2) = d)
    (he : caLowerCount k (m - k - 1) = e)
    (hf : (f : ℤ) = a + b - c + 2 * d) (hg : (g : ℤ) = f + a - b + 2 * e) :
    caLowerCount k m = f ∧ caLowerCount k (m + 1) = g :=
  have h1 := caLowerStep k m hk hm ha hb hc hd hf
  ⟨h1, caLowerStep k (m + 1) hk (by omega) (by simpa using h1) (by simpa using ha)
    (by simpa using hb) (by rw [show m + 1 - k - 2 = m - k - 1 by omega]; exact he) hg⟩

private theorem caUpperStep2 (k m : ℕ) (hm : k + 3 ≤ m) {a b c d : ℕ} (e f : ℕ)
    (ha : caUpperCount k (m - 1) = a) (hb : caUpperCount k (m - 2) = b)
    (hc : caUpperCount k (m - k - 3) = c) (hd : caUpperCount k (m - k - 2) = d)
    (he : (e : ℤ) = a + 2 * b - 2 * c) (hf : (f : ℤ) = e + 2 * a - 2 * d) :
    caUpperCount k m = e ∧ caUpperCount k (m + 1) = f :=
  have h1 := caUpperStep k m hm ha hb hc he
  ⟨h1, caUpperStep k (m + 1) (by omega) (by simpa using h1) (by simpa using ha)
    (by rw [show m + 1 - k - 3 = m - k - 2 by omega]; exact hd) hf⟩

private theorem caUpperPow3 (k : ℕ) (hk : 1 ≤ k) :
    caUpperCount k 1 = 1 ∧ caUpperCount k 2 = 2 ∧ caUpperCount k 3 = 4 :=
  ⟨caUpperPow k 1 1 (by omega) rfl, caUpperPow k 2 2 (by omega) rfl,
    caUpperPow k 3 4 (by omega) rfl⟩

/-- Enumeration table of `caLowerCount k n` for `k = 1..4` and `n = 1..10`, verified
algebraically from the initial values and `caLowerCount_rec_gf_of_le`. -/
theorem caLowerCount_tabgek :
    (caLowerCount 1 1 = 1 ∧ caLowerCount 1 2 = 1 ∧ caLowerCount 1 3 = 3 ∧
      caLowerCount 1 4 = 5 ∧ caLowerCount 1 5 = 9 ∧ caLowerCount 1 6 = 17 ∧
      caLowerCount 1 7 = 31 ∧ caLowerCount 1 8 = 57 ∧ caLowerCount 1 9 = 105 ∧
      caLowerCount 1 10 = 193) ∧
    (caLowerCount 2 1 = 1 ∧ caLowerCount 2 2 = 1 ∧ caLowerCount 2 3 = 1 ∧
      caLowerCount 2 4 = 3 ∧ caLowerCount 2 5 = 5 ∧ caLowerCount 2 6 = 9 ∧
      caLowerCount 2 7 = 13 ∧ caLowerCount 2 8 = 23 ∧ caLowerCount 2 9 = 37 ∧
      caLowerCount 2 10 = 65) ∧
    (caLowerCount 3 1 = 1 ∧ caLowerCount 3 2 = 1 ∧ caLowerCount 3 3 = 1 ∧
      caLowerCount 3 4 = 1 ∧ caLowerCount 3 5 = 3 ∧ caLowerCount 3 6 = 5 ∧
      caLowerCount 3 7 = 9 ∧ caLowerCount 3 8 = 13 ∧ caLowerCount 3 9 = 19 ∧
      caLowerCount 3 10 = 29) ∧
    (caLowerCount 4 1 = 1 ∧ caLowerCount 4 2 = 1 ∧ caLowerCount 4 3 = 1 ∧
      caLowerCount 4 4 = 1 ∧ caLowerCount 4 5 = 1 ∧ caLowerCount 4 6 = 3 ∧
      caLowerCount 4 7 = 5 ∧ caLowerCount 4 8 = 9 ∧ caLowerCount 4 9 = 13 ∧
      caLowerCount 4 10 = 19) := by
  have a1 := caLowerCount_eq_one_of_le (k := 1) (n := 1) (by decide)
  have a2 := caLowerCount_eq_one_of_le (k := 1) (n := 2) (by decide)
  have a3 := caLowerCount_add_two (k := 1) le_rfl
  obtain ⟨a4, a5⟩ := caLowerStep2 1 4 le_rfl (by decide) 5 9 a3 a2 a1 a1 a2 (by decide) (by decide)
  obtain ⟨a6, a7⟩ := caLowerStep2 1 6 le_rfl (by decide) 17 31 a5 a4 a3 a3 a4
    (by decide) (by decide)
  obtain ⟨a8, a9⟩ := caLowerStep2 1 8 le_rfl (by decide) 57 105 a7 a6 a5 a5 a6
    (by decide) (by decide)
  have a10 := caLowerStep 1 10 le_rfl (by decide) a9 a8 a7 a7 (e := 193) (by decide)
  obtain ⟨b1, b2, b3⟩ := caLowerOne3 2 (by decide)
  have b4 := caLowerCount_add_two (k := 2) (by decide)
  obtain ⟨b5, b6⟩ := caLowerStep2 2 5 (by decide) (by decide) 5 9 b4 b3 b2 b1 b2
    (by decide) (by decide)
  obtain ⟨b7, b8⟩ := caLowerStep2 2 7 (by decide) (by decide) 13 23 b6 b5 b4 b3 b4
    (by decide) (by decide)
  obtain ⟨b9, b10⟩ := caLowerStep2 2 9 (by decide) (by decide) 37 65 b8 b7 b6 b5 b6
    (by decide) (by decide)
  obtain ⟨c1, c2, c3⟩ := caLowerOne3 3 (by decide)
  have c4 := caLowerCount_eq_one_of_le (k := 3) (n := 4) (by decide)
  have c5 := caLowerCount_add_two (k := 3) (by decide)
  obtain ⟨c6, c7⟩ := caLowerStep2 3 6 (by decide) (by decide) 5 9 c5 c4 c3 c1 c2
    (by decide) (by decide)
  obtain ⟨c8, c9⟩ := caLowerStep2 3 8 (by decide) (by decide) 13 19 c7 c6 c5 c3 c4
    (by decide) (by decide)
  have c10 := caLowerStep 3 10 (by decide) (by decide) c9 c8 c7 c5 (e := 29) (by decide)
  obtain ⟨d1, d2, d3⟩ := caLowerOne3 4 (by decide)
  have d4 := caLowerCount_eq_one_of_le (k := 4) (n := 4) (by decide)
  have d5 := caLowerCount_eq_one_of_le (k := 4) (n := 5) (by decide)
  have d6 := caLowerCount_add_two (k := 4) (by decide)
  obtain ⟨d7, d8⟩ := caLowerStep2 4 7 (by decide) (by decide) 5 9 d6 d5 d4 d1 d2
    (by decide) (by decide)
  obtain ⟨d9, d10⟩ := caLowerStep2 4 9 (by decide) (by decide) 13 19 d8 d7 d6 d3 d4
    (by decide) (by decide)
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩⟩

/-- Enumeration table of `caUpperCount k n` for `k = 1..4` and `n = 1..10`, verified
algebraically from the initial values and `caUpperCount_rec_compact_of_le`. -/
theorem caUpperCount_tablek :
    (caUpperCount 1 1 = 1 ∧ caUpperCount 1 2 = 2 ∧ caUpperCount 1 3 = 4 ∧
      caUpperCount 1 4 = 6 ∧ caUpperCount 1 5 = 12 ∧ caUpperCount 1 6 = 20 ∧
      caUpperCount 1 7 = 36 ∧ caUpperCount 1 8 = 64 ∧ caUpperCount 1 9 = 112 ∧
      caUpperCount 1 10 = 200) ∧
    (caUpperCount 2 1 = 1 ∧ caUpperCount 2 2 = 2 ∧ caUpperCount 2 3 = 4 ∧
      caUpperCount 2 4 = 8 ∧ caUpperCount 2 5 = 14 ∧ caUpperCount 2 6 = 28 ∧
      caUpperCount 2 7 = 52 ∧ caUpperCount 2 8 = 100 ∧ caUpperCount 2 9 = 188 ∧
      caUpperCount 2 10 = 360) ∧
    (caUpperCount 3 1 = 1 ∧ caUpperCount 3 2 = 2 ∧ caUpperCount 3 3 = 4 ∧
      caUpperCount 3 4 = 8 ∧ caUpperCount 3 5 = 16 ∧ caUpperCount 3 6 = 30 ∧
      caUpperCount 3 7 = 60 ∧ caUpperCount 3 8 = 116 ∧ caUpperCount 3 9 = 228 ∧
      caUpperCount 3 10 = 444) ∧
    (caUpperCount 4 1 = 1 ∧ caUpperCount 4 2 = 2 ∧ caUpperCount 4 3 = 4 ∧
      caUpperCount 4 4 = 8 ∧ caUpperCount 4 5 = 16 ∧ caUpperCount 4 6 = 32 ∧
      caUpperCount 4 7 = 62 ∧ caUpperCount 4 8 = 124 ∧ caUpperCount 4 9 = 244 ∧
      caUpperCount 4 10 = 484) := by
  obtain ⟨a1, a2, a3⟩ := caUpperPow3 1 le_rfl; have a4 := caUpperAdd3 1 6 rfl
  obtain ⟨a5, a6⟩ := caUpperStep2 1 5 (by decide) 12 20 a4 a3 a1 a2 (by decide) (by decide)
  obtain ⟨a7, a8⟩ := caUpperStep2 1 7 (by decide) 36 64 a6 a5 a3 a4 (by decide) (by decide)
  obtain ⟨a9, a10⟩ := caUpperStep2 1 9 (by decide) 112 200 a8 a7 a5 a6 (by decide) (by decide)
  obtain ⟨b1, b2, b3⟩ := caUpperPow3 2 (by decide)
  have b4 := caUpperPow 2 4 8 (by decide) rfl; have b5 := caUpperAdd3 2 14 rfl
  obtain ⟨b6, b7⟩ := caUpperStep2 2 6 (by decide) 28 52 b5 b4 b1 b2 (by decide) (by decide)
  obtain ⟨b8, b9⟩ := caUpperStep2 2 8 (by decide) 100 188 b7 b6 b3 b4 (by decide) (by decide)
  have b10 := caUpperStep 2 10 (by decide) b9 b8 b5 (e := 360) (by decide)
  obtain ⟨c1, c2, c3⟩ := caUpperPow3 3 (by decide)
  have c4 := caUpperPow 3 4 8 (by decide) rfl; have c5 := caUpperPow 3 5 16 (by decide) rfl
  have c6 := caUpperAdd3 3 30 rfl
  obtain ⟨c7, c8⟩ := caUpperStep2 3 7 (by decide) 60 116 c6 c5 c1 c2 (by decide) (by decide)
  obtain ⟨c9, c10⟩ := caUpperStep2 3 9 (by decide) 228 444 c8 c7 c3 c4 (by decide) (by decide)
  obtain ⟨d1, d2, d3⟩ := caUpperPow3 4 (by decide)
  have d4 := caUpperPow 4 4 8 (by decide) rfl; have d5 := caUpperPow 4 5 16 (by decide) rfl
  have d6 := caUpperPow 4 6 32 (by decide) rfl; have d7 := caUpperAdd3 4 62 rfl
  obtain ⟨d8, d9⟩ := caUpperStep2 4 8 (by decide) 124 244 d7 d6 d1 d2 (by decide) (by decide)
  have d10 := caUpperStep 4 10 (by decide) d9 d8 d3 (e := 484) (by decide)
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩⟩

end EnumerationTables

end Papers.arxiv_2512_12354
