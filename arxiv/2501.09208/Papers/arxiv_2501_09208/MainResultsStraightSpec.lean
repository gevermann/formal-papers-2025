module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.AdmissibleGeneratingFunctions
public import Papers.arxiv_2501_09208.CoeffStraight
public import Papers.arxiv_2501_09208.CoeffStraightSpec

/-!
# Cumulative Straight-Shape Enumeration & Expected Second-Row Length (Corollary 4, Theorem 5)

This file formalizes Corollary 4 (`\TD`, Eq. `(1.4)`) and Theorem 5 (`\TE`, Eq. `(1.5)`) in
Sections 1 and 10 of Christian Krattenthaler's *Refined enumeration of two-rowed set-valued
standard tableaux via two-coloured Motzkin paths* (`arXiv:2501.09208v2`, lines 2121–2156 and
5326–5366), together with their printed-form specializations and genuine-carrier counterexamples.

## Main declarations

* `Papers.arxiv_2501_09208.corollary4_straight_tableaux_total`,
  `Papers.arxiv_2501_09208.corollary4_straight_tableaux_total_printed`,
  `Papers.arxiv_2501_09208.corollary4_printed_counterexample`,
  `Papers.arxiv_2501_09208.corollary4_total_pos`: cumulative straight-shape tableau count
  (repaired and printed Corollary 4, Eq. `(1.4)`), counterexample at `(n, t) = (1, 0)`, and
  strict positivity on the nonempty domain.
* `Papers.arxiv_2501_09208.theorem5_sum_secondRow_length`,
  `Papers.arxiv_2501_09208.expectedSecondRowLength`,
  `Papers.arxiv_2501_09208.expectedSecondRowLength_def`,
  `Papers.arxiv_2501_09208.theorem5_expected_secondRow_length`,
  `Papers.arxiv_2501_09208.theorem5_expected_secondRow_length_printed`,
  `Papers.arxiv_2501_09208.theorem5_printed_counterexample`: cumulative second-row length and
  expected second-row length (repaired and printed Theorem 5, Eq. `(1.5)`), together with a
  counterexample to printed `(1.5)` at `(n, t) = (2, 0)`.

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`):
* Corollary 4 (`\TD`, Eq. `(1.4)`, lines 2121–2131, 5326–5339):
  `corollary4_straight_tableaux_total`, `corollary4_straight_tableaux_total_printed`,
  `corollary4_printed_counterexample`, `corollary4_total_pos`.
* Theorem 5 (`\TE`, Eq. `(1.5)`, lines 2141–2156, 5341–5366): `theorem5_sum_secondRow_length`,
  `expectedSecondRowLength`, `theorem5_expected_secondRow_length`,
  `theorem5_expected_secondRow_length_printed`, `theorem5_printed_counterexample`.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Corollary 4 (Eq. `(1.4)`) -/

/-- **Corollary 4 (`\TD`, repaired Eq. `(1.4)`, all `n ≥ 1`)**: total number of straight-shape
set-valued standard tableaux with `n` entries and row-length difference `t`. The third term is
`zchoose (n - 2) (n - t)` (valid for all `n ≥ 1`, including `n = 1, t = 0`). -/
theorem corollary4_straight_tableaux_total {n t : ℕ} (hn : 1 ≤ n) :
    (∑ e ∈ Finset.range (n + 1),
        Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℤ) =
      zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 1) -
        zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 2) +
        zchoose ((n : ℤ) - 2) ((n : ℤ) - t) := by
  apply Int.cast_injective (α := ℚ)
  have hlhs :
      ((∑ e ∈ Finset.range (n + 1),
          Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℤ) : ℚ) =
        ((admissibleMotzkinGF 0 t (1 : ℚ) 1 1 : ℚ⸨X⸩)).coeff (n : ℤ) := by
    rw [PowerSeries.coeff_coe, ite_eq_right_iff.mpr (by omega), Int.natAbs_natCast,
      admissibleMotzkinGF_zero_coeff_one_eq_sum_straightTableaux]
    push_cast; rfl
  rw [hlhs, admissibleMotzkinGF_zero_spec_one (K := ℚ) t,
    HahnSeries.coeff_add, HahnSeries.coeff_add]
  have h1 : (((single 1 (1 : ℚ) / (1 - single 1 1)) ^ t : ℚ⸨X⸩)).coeff (n : ℤ) =
      (zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) : ℚ) := by
    simpa only [HahnSeries.C_one, one_mul, one_pow, mul_one] using
      coeff_U0_pow (K := ℚ) hn t 1
  rw [h1, coeff_straight_spec_term2 (K := ℚ) n t, coeff_straight_spec_term3 (K := ℚ) n t]
  have hp1 : zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 1) =
      zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 2) +
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 1) := by
    simpa [show 2 * (n : ℤ) - 3 + 1 = 2 * (n : ℤ) - 2 by omega,
      show (n : ℤ) - t - 2 + 1 = (n : ℤ) - t - 1 by omega] using
      zchoose_succ_succ (2 * (n : ℤ) - 3) ((n : ℤ) - t - 2)
  have hp2 : zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 2) =
      zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 3) +
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 2) := by
    simpa [show 2 * (n : ℤ) - 3 + 1 = 2 * (n : ℤ) - 2 by omega,
      show (n : ℤ) - t - 3 + 1 = (n : ℤ) - t - 2 by omega] using
      zchoose_succ_succ (2 * (n : ℤ) - 3) ((n : ℤ) - t - 3)
  have hp3 : zchoose ((n : ℤ) - 1) ((t : ℤ) - 1) =
      zchoose ((n : ℤ) - 2) ((n : ℤ) - t - 1) + zchoose ((n : ℤ) - 2) ((n : ℤ) - t) := by
    rw [zchoose_symm_of_nonneg (by omega : 0 ≤ (n : ℤ) - 1),
      show (n : ℤ) - 1 - ((t : ℤ) - 1) = (n : ℤ) - t by omega]
    simpa [show (n : ℤ) - 2 + 1 = (n : ℤ) - 1 by omega,
      show (n : ℤ) - t - 1 + 1 = (n : ℤ) - t by omega] using
      zchoose_succ_succ ((n : ℤ) - 2) ((n : ℤ) - t - 1)
  have hq1 := congrArg (Int.cast (R := ℚ)) hp1
  have hq2 := congrArg (Int.cast (R := ℚ)) hp2
  have hq3 := congrArg (Int.cast (R := ℚ)) hp3
  push_cast at hq1 hq2 hq3 ⊢
  linarith

/-- **Corollary 4 (`\TD`, printed Eq. `(1.4)`, `2 ≤ n`)**: for `2 ≤ n`, symmetry converts
`zchoose (n - 2) (n - t)` to `zchoose (n - 2) (t - 2)`, matching the printed formula verbatim. -/
theorem corollary4_straight_tableaux_total_printed {n t : ℕ} (hn : 2 ≤ n) :
    (∑ e ∈ Finset.range (n + 1),
        Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℤ) =
      zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 1) -
        zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 2) +
        zchoose ((n : ℤ) - 2) ((t : ℤ) - 2) := by
  rw [corollary4_straight_tableaux_total (by omega),
    zchoose_symm_of_nonneg (by omega : 0 ≤ (n : ℤ) - 2),
    show (n : ℤ) - 2 - ((n : ℤ) - t) = (t : ℤ) - 2 by omega]

/-- Genuine-carrier counterexample to printed Corollary 4 `(1.4)` at `n = 1, t = 0`: the actual
total number of straight-shape tableaux with `1` entry and `t = 0` is `0`, while printed `(1.4)`
gives `1 ≠ 0`. -/
theorem corollary4_printed_counterexample :
    (∑ e ∈ Finset.range (1 + 1),
        Fintype.card (SetValuedStandardTableau (twoRowShape e 0) 1) : ℤ) = 0 ∧
    (zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - (0 : ℕ) - 1) -
      zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - (0 : ℕ) - 2) +
      zchoose ((1 : ℤ) - 2) (((0 : ℕ) : ℤ) - 2)) = 1 ∧
    (∑ e ∈ Finset.range (1 + 1),
        Fintype.card (SetValuedStandardTableau (twoRowShape e 0) 1) : ℤ) ≠
    (zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - (0 : ℕ) - 1) -
      zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - (0 : ℕ) - 2) +
      zchoose ((1 : ℤ) - 2) (((0 : ℕ) : ℤ) - 2)) := by
  have hactual :
      (∑ e ∈ Finset.range (1 + 1),
          Fintype.card (SetValuedStandardTableau (twoRowShape e 0) 1) : ℤ) = 0 := by
    rw [corollary4_straight_tableaux_total (n := 1) (t := 0) (by omega)]
    norm_num [zchoose_def]
  have hprinted :
      (zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - (0 : ℕ) - 1) -
        zchoose (2 * (1 : ℤ) - 2) ((1 : ℤ) - (0 : ℕ) - 2) +
        zchoose ((1 : ℤ) - 2) (((0 : ℕ) : ℤ) - 2)) = 1 := by
    norm_num [zchoose_def]
  exact ⟨hactual, hprinted, by omega⟩

/-- Strict positivity of the total number of straight-shape set-valued standard tableaux with `n`
entries and row-length difference `t` on the nonempty domain `1 ≤ n`, `t ≤ n`,
`¬(n = 1 ∧ t = 0)`. -/
theorem corollary4_total_pos {n t : ℕ} (hn : 1 ≤ n) (htn : t ≤ n) (hnt : ¬(n = 1 ∧ t = 0)) :
    0 < ∑ e ∈ Finset.range (n + 1),
      Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) := by
  rw [sum_card_setValuedStandardTableau_eq_card_admissibleMotzkinPath, Fintype.card_pos_iff]
  rcases eq_or_ne t 0 with rfl | ht0
  · have hn2 : 2 ≤ n := by omega
    let s : Fin n → TwoColMotzkinStep := fun i ↦
      if i.1 = 0 then .up else if i.1 + 1 = n then .down else .umber
    have hht : ∀ k ≤ n, motzkinHeight s 0 k =
        if k = 0 then 0 else if k = n then 0 else 1 := by
      intro k hk
      rw [motzkinHeight_def, Nat.cast_zero, zero_add, Finset.sum_filter]
      have hterm : ∀ i : Fin n,
          (if i.1 < k then (s i).delta else 0) =
            (if i.1 = 0 ∧ 0 < k then (1 : ℤ) else 0) +
              (if i.1 + 1 = n ∧ n ≤ k then (-1 : ℤ) else 0) := by
        intro i
        dsimp only [s]
        split_ifs <;> simp [TwoColMotzkinStep.delta_def] <;> omega
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, if i.1 = 0 ∧ 0 < k then (1 : ℤ) else 0) =
          if k = 0 then 0 else 1 := by
        by_cases hk0 : k = 0
        · simp [hk0]
        · rw [ite_eq_right hk0, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
          · simp [show 0 < k by omega]
          · intro i _ hi
            rw [ite_eq_right]; intro h; exact hi (Fin.ext h.1)
          · simp
      have h2 : (∑ i : Fin n, if i.1 + 1 = n ∧ n ≤ k then (-1 : ℤ) else 0) =
          if k = n then -1 else 0 := by
        by_cases hkn : k = n
        · rw [ite_eq_left hkn, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
          · simp [show n - 1 + 1 = n by omega, hkn]
          · intro i _ hi
            rw [ite_eq_right]; intro h; exact hi (Fin.ext (show i.1 = n - 1 by omega))
          · simp
        · rw [ite_eq_right hkn]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [ite_eq_right]; omega
      rw [h1, h2]
      split_ifs <;> omega
    let P : TwoColMotzkinPath 0 0 n :=
      ⟨s, fun k hk ↦ by rw [hht k hk]; split_ifs <;> omega,
        by rw [hht n le_rfl]; simp [show n ≠ 0 by omega]⟩
    refine ⟨⟨P, ?_⟩⟩
    rw [TwoColMotzkinPath.isAdmissible_def]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi0 : i.1 ≠ 0 := by
        intro h0; simp [P, s, h0] at hi
      exact ⟨⟨0, by omega⟩, by simp [Fin.lt_def]; omega, by simp [P, s]⟩
    · have hi0 : i.1 ≠ 0 := by intro h0; simp [P, s, h0] at hi
      rw [TwoColMotzkinPath.height_def, ← motzkinHeight_def, hht i.1 i.2.le]
      simp [hi0, ne_of_lt i.2]
    · simp only [P, s] at hi
      split_ifs at hi
  · let s : Fin n → TwoColMotzkinStep := fun i ↦ if i.1 < t then .up else .umber
    have hht : ∀ k ≤ n, motzkinHeight s 0 k = (min k t : ℤ) := by
      intro k hk
      rw [motzkinHeight_def, Nat.cast_zero, zero_add, Finset.sum_filter]
      have hterm : ∀ i : Fin n,
          (if i.1 < k then (s i).delta else 0) =
            if i.1 < min k t then (1 : ℤ) else 0 := by
        intro i
        dsimp only [s]
        split_ifs <;> simp [TwoColMotzkinStep.delta_def] <;> omega
      simp_rw [hterm]
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 < min k t).card = min k t := by
        have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < min k t).card =
            (Finset.range (min k t)).card := by
          refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨⟨j, by omega⟩, by simp; omega, rfl⟩
        rw [hbij, Finset.card_range]
      rw [hcard]; simp
    let P : TwoColMotzkinPath 0 t n :=
      ⟨s, fun k hk ↦ by rw [hht k hk]; omega,
        by rw [hht n le_rfl]; omega⟩
    refine ⟨⟨P, ?_⟩⟩
    rw [TwoColMotzkinPath.isAdmissible_def]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hit : t ≤ i.1 := by
        by_contra hlt; push Not at hlt; simp [P, s, hlt] at hi
      exact ⟨⟨0, by omega⟩, by simp [Fin.lt_def]; omega, by simp [P, s, show 0 < t by omega]⟩
    · have hit : t ≤ i.1 := by
        by_contra hlt; push Not at hlt; simp [P, s, hlt] at hi
      rw [TwoColMotzkinPath.height_def, ← motzkinHeight_def, hht i.1 i.2.le]
      omega
    · simp only [P, s] at hi
      split_ifs at hi

/-! ### Theorem 5 (Eq. `(1.5)`) -/

/-- Numerator of Theorem 5: sum of second-row lengths `e` over all straight-shape set-valued
standard tableaux of shape `(e + t, e)` with `n` entries. -/
theorem theorem5_sum_secondRow_length (n t : ℕ) :
    (∑ e ∈ Finset.range (n + 1),
        (e : ℤ) * Fintype.card (SetValuedStandardTableau (twoRowShape e t) n)) =
      zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 1) +
        ((n : ℤ) - 2) * zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 3) -
        ((n : ℤ) + 1) * zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 4) -
        zchoose ((n : ℤ) - 3) ((n : ℤ) - t - 1) := by
  apply Int.cast_injective (α := ℝ)
  have hlhs :
      ((∑ e ∈ Finset.range (n + 1),
          (e : ℤ) * Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℤ) : ℝ) =
        ∑ P : AdmissibleMotzkinPath 0 t n, (P.1.downCount : ℝ) := by
    have hsum_nat :
        (∑ e ∈ Finset.range (n + 1),
            e * Fintype.card (SetValuedStandardTableau (twoRowShape e t) n)) =
          ∑ P : AdmissibleMotzkinPath 0 t n, P.1.downCount := by
      calc ∑ e ∈ Finset.range (n + 1),
              e * Fintype.card (SetValuedStandardTableau (twoRowShape e t) n)
          = ∑ e ∈ Finset.range (n + 1),
              ∑ P ∈ Finset.univ.filter (fun P : AdmissibleMotzkinPath 0 t n ↦
                P.1.downCount = e), P.1.downCount := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hcard : Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) =
                (Finset.univ.filter fun P : AdmissibleMotzkinPath 0 t n ↦
                  P.1.downCount = e).card := by
              rw [← Fintype.card_subtype,
                ← card_skewTableau_eq_card_admissibleMotzkinPath_downCount 0 t e n,
                firstRowShape_zero]
            rw [hcard, Finset.sum_congr rfl fun P hP ↦ (Finset.mem_filter.mp hP).2,
              Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ P : AdmissibleMotzkinPath 0 t n, P.1.downCount :=
            Finset.sum_fiberwise_of_maps_to
              (fun P _ ↦ Finset.mem_range.mpr
                (Nat.lt_succ_of_le (secondRow_le_entries (motzkinToTableau P))))
              (fun P : AdmissibleMotzkinPath 0 t n ↦ P.1.downCount)
    exact_mod_cast hsum_nat
  rw [hlhs, ← deriv_admissibleMotzkinGF_zero_coeff_eq_sum_downCount t n,
    deriv_admissibleMotzkinGF_zero_coeff_eq_add t n,
    deriv_coeff_straight_term2 n t, deriv_coeff_straight_term3 n t]
  have hp1 : zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 1) =
      zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 2) +
        zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 1) := by
    simpa [show 2 * (n : ℤ) - 5 + 1 = 2 * (n : ℤ) - 4 by omega,
      show (n : ℤ) - t - 2 + 1 = (n : ℤ) - t - 1 by omega] using
      zchoose_succ_succ (2 * (n : ℤ) - 5) ((n : ℤ) - t - 2)
  have hp2 : zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 3) =
      zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 4) +
        zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 3) := by
    simpa [show 2 * (n : ℤ) - 5 + 1 = 2 * (n : ℤ) - 4 by omega,
      show (n : ℤ) - t - 4 + 1 = (n : ℤ) - t - 3 by omega] using
      zchoose_succ_succ (2 * (n : ℤ) - 5) ((n : ℤ) - t - 4)
  have hp3 : zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 4) =
      zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 5) +
        zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 4) := by
    simpa [show 2 * (n : ℤ) - 5 + 1 = 2 * (n : ℤ) - 4 by omega,
      show (n : ℤ) - t - 5 + 1 = (n : ℤ) - t - 4 by omega] using
      zchoose_succ_succ (2 * (n : ℤ) - 5) ((n : ℤ) - t - 5)
  have hr1 := congrArg (Int.cast (R := ℝ)) hp1
  have hr2 := congrArg (Int.cast (R := ℝ)) hp2
  have hr3 := congrArg (Int.cast (R := ℝ)) hp3
  push_cast at hr1 hr2 hr3 ⊢
  rw [hr1, hr2, hr3]
  ring

/-- Expected length of the second row among all straight-shape two-rowed set-valued standard
tableaux with `n` entries and row-length difference `t`. -/
noncomputable def expectedSecondRowLength (t n : ℕ) : ℚ :=
  (∑ e ∈ Finset.range (n + 1),
      (e : ℚ) * Fintype.card (SetValuedStandardTableau (twoRowShape e t) n)) /
    (∑ e ∈ Finset.range (n + 1),
      (Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℚ))

/-- Definitional unfolding of `expectedSecondRowLength`. -/
theorem expectedSecondRowLength_def (t n : ℕ) :
    expectedSecondRowLength t n =
      (∑ e ∈ Finset.range (n + 1),
          (e : ℚ) * Fintype.card (SetValuedStandardTableau (twoRowShape e t) n)) /
        (∑ e ∈ Finset.range (n + 1),
          (Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℚ)) := by
  rfl

/-- **Theorem 5 (`\TE`, repaired Eq. `(1.5)`, all nonempty `(n, t)`)**: expected second-row length
of straight-shape set-valued standard tableaux with `n` entries and row-length difference `t`,
together with non-vanishing of the denominator. -/
theorem theorem5_expected_secondRow_length {n t : ℕ} (hn : 1 ≤ n) (htn : t ≤ n)
    (hnt : ¬(n = 1 ∧ t = 0)) :
    expectedSecondRowLength t n =
      ((zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 1) +
          ((n : ℤ) - 2) * zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 3) -
          ((n : ℤ) + 1) * zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 4) -
          zchoose ((n : ℤ) - 3) ((n : ℤ) - t - 1) : ℤ) : ℚ) /
        ((zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 1) -
          zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 2) +
          zchoose ((n : ℤ) - 2) ((n : ℤ) - t) : ℤ) : ℚ) ∧
      ((zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 1) -
        zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 2) +
        zchoose ((n : ℤ) - 2) ((n : ℤ) - t) : ℤ) : ℚ) ≠ 0 := by
  have hnum :
      (∑ e ∈ Finset.range (n + 1),
          (e : ℚ) * Fintype.card (SetValuedStandardTableau (twoRowShape e t) n)) =
        ((zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 1) +
            ((n : ℤ) - 2) * zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 3) -
            ((n : ℤ) + 1) * zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 4) -
            zchoose ((n : ℤ) - 3) ((n : ℤ) - t - 1) : ℤ) : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (theorem5_sum_secondRow_length n t)
    push_cast at h ⊢
    exact h
  have hden :
      (∑ e ∈ Finset.range (n + 1),
          (Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℚ)) =
        ((zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 1) -
            zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 2) +
            zchoose ((n : ℤ) - 2) ((n : ℤ) - t) : ℤ) : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (corollary4_straight_tableaux_total (t := t) hn)
    push_cast at h ⊢
    exact h
  have hpos : (0 : ℚ) <
      ∑ e ∈ Finset.range (n + 1),
        (Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) : ℚ) := by
    exact_mod_cast corollary4_total_pos hn htn hnt
  rw [expectedSecondRowLength_def, hnum, hden]
  exact ⟨rfl, ne_of_gt (hden ▸ hpos)⟩

/-- **Theorem 5 (`\TE`, printed Eq. `(1.5)`, `3 ≤ n`, `t ≤ n`)**: for `3 ≤ n`, binomial symmetry
recovers the exact printed formula `(1.5)` with non-vanishing denominator. -/
theorem theorem5_expected_secondRow_length_printed {n t : ℕ} (hn : 3 ≤ n) (htn : t ≤ n) :
    expectedSecondRowLength t n =
      ((zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 1) +
          ((n : ℤ) - 2) * zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 3) -
          ((n : ℤ) + 1) * zchoose (2 * (n : ℤ) - 4) ((n : ℤ) - t - 4) -
          zchoose ((n : ℤ) - 3) ((t : ℤ) - 2) : ℤ) : ℚ) /
        ((zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 1) -
          zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 2) +
          zchoose ((n : ℤ) - 2) ((t : ℤ) - 2) : ℤ) : ℚ) ∧
      ((zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 1) -
        zchoose (2 * (n : ℤ) - 2) ((n : ℤ) - t - 2) +
        zchoose ((n : ℤ) - 2) ((t : ℤ) - 2) : ℤ) : ℚ) ≠ 0 := by
  have h := theorem5_expected_secondRow_length (n := n) (t := t) (by omega) htn (by omega)
  have hs1 : zchoose ((n : ℤ) - 3) ((n : ℤ) - t - 1) =
      zchoose ((n : ℤ) - 3) ((t : ℤ) - 2) := by
    rw [zchoose_symm_of_nonneg (by omega : 0 ≤ (n : ℤ) - 3),
      show (n : ℤ) - 3 - ((n : ℤ) - t - 1) = (t : ℤ) - 2 by omega]
  have hs2 : zchoose ((n : ℤ) - 2) ((n : ℤ) - t) =
      zchoose ((n : ℤ) - 2) ((t : ℤ) - 2) := by
    rw [zchoose_symm_of_nonneg (by omega : 0 ≤ (n : ℤ) - 2),
      show (n : ℤ) - 2 - ((n : ℤ) - t) = (t : ℤ) - 2 by omega]
  rwa [hs1, hs2] at h

/-- Genuine-carrier counterexample to printed Theorem 5 `(1.5)` at `n = 2, t = 0`: the actual
expected second-row length is `1` (the unique tableau has shape `(1, 1)`), while printed `(1.5)`
evaluates to `0 ≠ 1`. -/
theorem theorem5_printed_counterexample :
    expectedSecondRowLength 0 2 = 1 ∧
    (((zchoose (2 * (2 : ℤ) - 4) ((2 : ℤ) - (0 : ℕ) - 1) +
        ((2 : ℤ) - 2) * zchoose (2 * (2 : ℤ) - 4) ((2 : ℤ) - (0 : ℕ) - 3) -
        ((2 : ℤ) + 1) * zchoose (2 * (2 : ℤ) - 4) ((2 : ℤ) - (0 : ℕ) - 4) -
        zchoose ((2 : ℤ) - 3) (((0 : ℕ) : ℤ) - 2) : ℤ) : ℚ) /
      ((zchoose (2 * (2 : ℤ) - 2) ((2 : ℤ) - (0 : ℕ) - 1) -
        zchoose (2 * (2 : ℤ) - 2) ((2 : ℤ) - (0 : ℕ) - 2) +
        zchoose ((2 : ℤ) - 2) (((0 : ℕ) : ℤ) - 2) : ℤ) : ℚ)) = 0 ∧
    expectedSecondRowLength 0 2 ≠
    (((zchoose (2 * (2 : ℤ) - 4) ((2 : ℤ) - (0 : ℕ) - 1) +
        ((2 : ℤ) - 2) * zchoose (2 * (2 : ℤ) - 4) ((2 : ℤ) - (0 : ℕ) - 3) -
        ((2 : ℤ) + 1) * zchoose (2 * (2 : ℤ) - 4) ((2 : ℤ) - (0 : ℕ) - 4) -
        zchoose ((2 : ℤ) - 3) (((0 : ℕ) : ℤ) - 2) : ℤ) : ℚ) /
      ((zchoose (2 * (2 : ℤ) - 2) ((2 : ℤ) - (0 : ℕ) - 1) -
        zchoose (2 * (2 : ℤ) - 2) ((2 : ℤ) - (0 : ℕ) - 2) +
        zchoose ((2 : ℤ) - 2) (((0 : ℕ) : ℤ) - 2) : ℤ) : ℚ)) := by
  have hactual : expectedSecondRowLength 0 2 = 1 := by
    rw [(theorem5_expected_secondRow_length (n := 2) (t := 0) (by omega) (by omega) (by omega)).1]
    norm_num [zchoose_def]
  have hprinted :
      (((zchoose (2 * (2 : ℤ) - 4) ((2 : ℤ) - (0 : ℕ) - 1) +
          ((2 : ℤ) - 2) * zchoose (2 * (2 : ℤ) - 4) ((2 : ℤ) - (0 : ℕ) - 3) -
          ((2 : ℤ) + 1) * zchoose (2 * (2 : ℤ) - 4) ((2 : ℤ) - (0 : ℕ) - 4) -
          zchoose ((2 : ℤ) - 3) (((0 : ℕ) : ℤ) - 2) : ℤ) : ℚ) /
        ((zchoose (2 * (2 : ℤ) - 2) ((2 : ℤ) - (0 : ℕ) - 1) -
          zchoose (2 * (2 : ℤ) - 2) ((2 : ℤ) - (0 : ℕ) - 2) +
          zchoose ((2 : ℤ) - 2) (((0 : ℕ) : ℤ) - 2) : ℤ) : ℚ)) = 0 := by
    norm_num [zchoose_def]
  exact ⟨hactual, hprinted, by rw [hactual, hprinted]; norm_num⟩

end Papers.arxiv_2501_09208
