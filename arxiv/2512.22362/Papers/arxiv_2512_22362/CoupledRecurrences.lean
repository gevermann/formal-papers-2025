module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_22362.TrinomialIdentities
public import Papers.arxiv_2512_22362.WordCounts

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Coupled Recurrence Relations for Remainder-Mod-3 Word Counts (`3 ∣ N`)

This module formalizes Section 2.1 (`\label{erpa}`–`\label{erpd}`, lines 276–295 of
`SERRA-three_letters_alphabet.tex`) of Pablo Serra's paper *On the Number of Words of Length $N$
over a Three-Letter Alphabet* (`arXiv:2512.22362v3`), deriving the coupled first-order recurrence
relations for $C_{000}, C_{111}, C_{222}, C_{210}$ (`countA`–`countD`) from the symmetrized
three-step trinomial expansion `sum_finAntidiagonal_intTrinomial_add_three`.

## Main declarations

* `Papers.arxiv_2512_22362.countA_succ`, `Papers.arxiv_2512_22362.countB_succ`,
  `Papers.arxiv_2512_22362.countC_succ`, `Papers.arxiv_2512_22362.countD_succ`:
  coupled recurrence relations for $C_{000}(n+1), C_{111}(n+1), C_{222}(n+1), C_{210}(n+1)$
  (`\label{erpa}`–`\label{erpd}`) for all `n ≥ 0`.

## Source correspondence

* Section 2.1 (`\label{erpa}`–`\label{erpd}`, lines 276–295):
  `Papers.arxiv_2512_22362.countA_succ`, `Papers.arxiv_2512_22362.countB_succ`,
  `Papers.arxiv_2512_22362.countC_succ`, `Papers.arxiv_2512_22362.countD_succ`.
-/

namespace Papers.arxiv_2512_22362

open scoped Nat
open PaperLib

public section

/-! ### Helper summation identities for coupled recurrences -/

private lemma sum_finAntidiagonal_ite_shift (M : ℕ) (d : Fin 3 → ℕ)
    (f : (Fin 3 → ℕ) → ℕ) :
    (∑ k ∈ Finset.finAntidiagonal 3 M,
        (if ∀ i : Fin 3, d i ≤ k i then f (fun i ↦ k i - d i) else 0)) =
      if ∑ i : Fin 3, d i ≤ M then
        ∑ k ∈ Finset.finAntidiagonal 3 (M - ∑ i : Fin 3, d i), f k
      else 0 := by
  by_cases hle : ∑ i : Fin 3, d i ≤ M
  · rw [ite_eq_left hle]
    let S := (Finset.finAntidiagonal 3 M).filter (fun k ↦ ∀ i : Fin 3, d i ≤ k i)
    have hfilt :
        (∑ k ∈ Finset.finAntidiagonal 3 M,
            (if ∀ i : Fin 3, d i ≤ k i then f (fun i ↦ k i - d i) else 0)) =
          ∑ k ∈ S, f (fun i ↦ k i - d i) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.finAntidiagonal 3 M)
        (fun k ↦ ∀ i : Fin 3, d i ≤ k i)]
      have hpos :
          (∑ k ∈ S, if ∀ i : Fin 3, d i ≤ k i then f (fun i ↦ k i - d i) else 0) =
            ∑ k ∈ S, f (fun i ↦ k i - d i) :=
        Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_filter.mp hk).2
      have hneg :
          (∑ k ∈ (Finset.finAntidiagonal 3 M).filter (fun k ↦ ¬ ∀ i : Fin 3, d i ≤ k i),
            if ∀ i : Fin 3, d i ≤ k i then f (fun i ↦ k i - d i) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ ite_eq_right (Finset.mem_filter.mp hk).2
      rw [hpos, hneg, add_zero]
    rw [hfilt]
    refine Finset.sum_bij (fun k _ i ↦ k i - d i) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk_sum, hk_ge⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk_sum ⊢
      have h0 := hk_ge 0; have h1 := hk_ge 1; have h2 := hk_ge 2
      rw [Fin.sum_univ_three] at hle ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      have hge1 := (Finset.mem_filter.mp hk₁).2
      have hge2 := (Finset.mem_filter.mp hk₂).2
      ext i
      have hi : k₁ i - d i = k₂ i - d i := congrFun h i
      have h1i : d i ≤ k₁ i := hge1 i
      have h2i : d i ≤ k₂ i := hge2 i
      omega
    · intro k hk
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
      rw [Fin.sum_univ_three] at hle
      refine ⟨fun i ↦ k i + d i, Finset.mem_filter.mpr ⟨Finset.mem_finAntidiagonal.mpr ?_,
        fun i ↦ Nat.le_add_left (d i) (k i)⟩, ?_⟩
      · rw [Fin.sum_univ_three]
        change (k 0 + d 0) + (k 1 + d 1) + (k 2 + d 2) = M
        rw [Fin.sum_univ_three] at hk
        have hsumd : d 0 + d 1 + d 2 ≤ M := hle
        omega
      · ext i; change k i + d i - d i = k i; omega
    · intro _ _; rfl
  · rw [ite_eq_right hle]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    rw [Fin.sum_univ_three] at hle
    refine ite_eq_right fun hge ↦ ?_
    have h0 := hge 0; have h1 := hge 1; have h2 := hge 2
    omega

private lemma sum_shift_intTrinomial (M n : ℕ) (r s : Fin 3 → ℕ)
    (hr : ∀ i : Fin 3, r i < 3) (hs : ∀ i : Fin 3, s i ≤ 3)
    (hbal : M * 3 + (r 0 + r 1 + r 2) = 3 * n + (s 0 + s 1 + s 2)) :
    (∑ k ∈ Finset.finAntidiagonal 3 M,
      intTrinomial (3 * n) (3 * k 0 + r 0 - s 0) (3 * k 1 + r 1 - s 1) (3 * k 2 + r 2 - s 2)) =
    if ∑ i : Fin 3, (if s i ≤ r i then 0 else 1) ≤ M then
      ∑ k ∈ Finset.finAntidiagonal 3
          (M - ∑ i : Fin 3, (if s i ≤ r i then 0 else 1)),
        Nat.trinomial (3 * n)
          (3 * k 0 + (if s 0 ≤ r 0 then r 0 - s 0 else 3 + r 0 - s 0))
          (3 * k 1 + (if s 1 ≤ r 1 then r 1 - s 1 else 3 + r 1 - s 1))
    else 0 := by
  let d : Fin 3 → ℕ := fun i ↦ if s i ≤ r i then 0 else 1
  let r' : Fin 3 → ℕ := fun i ↦ if s i ≤ r i then r i - s i else 3 + r i - s i
  have hrewrite :
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial (3 * n) (3 * k 0 + r 0 - s 0) (3 * k 1 + r 1 - s 1)
          (3 * k 2 + r 2 - s 2)) =
      ∑ k ∈ Finset.finAntidiagonal 3 M,
        if ∀ i : Fin 3, d i ≤ k i then
          Nat.trinomial (3 * n) (3 * (k 0 - d 0) + r' 0) (3 * (k 1 - d 1) + r' 1)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    have hcoord : ∀ i : Fin 3,
        0 ≤ 3 * (k i : ℤ) + r i - s i ↔ d i ≤ k i := fun i ↦ by
      have hs3 := hs i
      have hr3 := hr i
      dsimp only [d]
      by_cases hsr : s i ≤ r i
      · rw [ite_eq_left hsr]; constructor <;> intro <;> omega
      · rw [ite_eq_right hsr]; constructor <;> intro <;> omega
    have hval : ∀ i : Fin 3, d i ≤ k i →
        3 * (k i : ℤ) + r i - s i = ((3 * (k i - d i) + r' i : ℕ) : ℤ) := fun i hi ↦ by
      have hs3 := hs i
      have hr3 := hr i
      by_cases hsr : s i ≤ r i
      · have hd0 : d i = 0 := ite_eq_left hsr
        have hr'0 : r' i = r i - s i := ite_eq_left hsr
        rw [hd0, hr'0, Nat.sub_zero]
        omega
      · have hd1 : d i = 1 := ite_eq_right hsr
        have hr'1 : r' i = 3 + r i - s i := ite_eq_right hsr
        rw [hd1, hr'1]
        have hi1 : 1 ≤ k i := by dsimp only [d] at hi; rw [ite_eq_right hsr] at hi; exact hi
        omega
    by_cases hall : ∀ i : Fin 3, d i ≤ k i
    · rw [ite_eq_left hall]
      rw [hval 0 (hall 0), hval 1 (hall 1), hval 2 (hall 2)]
      apply intTrinomial_natCast
      have hd0 := hall 0; have hd1 := hall 1; have hd2 := hall 2
      have h0 := hval 0 hd0; have h1 := hval 1 hd1; have h2 := hval 2 hd2
      omega
    · rw [ite_eq_right hall]
      have hnot : ∃ i : Fin 3, 3 * (k i : ℤ) + r i - s i < 0 := by
        by_contra hnone
        push Not at hnone
        exact hall fun i ↦ (hcoord i).mp (hnone i)
      rcases hnot with ⟨i, hi⟩
      fin_cases i
      · exact intTrinomial_of_neg_left (3 * n) hi
      · exact intTrinomial_of_neg_mid (3 * n) hi
      · exact intTrinomial_of_neg_right (3 * n) hi
  rw [hrewrite]
  exact sum_finAntidiagonal_ite_shift M d (fun k ↦ Nat.trinomial (3 * n) (3 * k 0 + r' 0)
    (3 * k 1 + r' 1))

private lemma sum_swap_antidiag_01 (m : ℕ) (P : ℕ) (a b : ℕ → ℕ) :
    (∑ k ∈ Finset.finAntidiagonal 3 m, Nat.trinomial P (a (k 0)) (b (k 1))) =
    ∑ k ∈ Finset.finAntidiagonal 3 m, Nat.trinomial P (b (k 0)) (a (k 1)) := by
  refine Finset.sum_bij (fun k _ j ↦ ![k 1, k 0, k 2] j) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk ⊢
    dsimp; omega
  · intro k₁ _ k₂ _ h
    ext i
    fin_cases i
    · exact congrFun h 1
    · exact congrFun h 0
    · exact congrFun h 2
  · intro k hk
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    refine ⟨![k 1, k 0, k 2],
      Finset.mem_finAntidiagonal.mpr (by rw [Fin.sum_univ_three]; dsimp; omega), ?_⟩
    ext i; fin_cases i <;> rfl
  · intro k _
    dsimp
    exact Nat.trinomial_comm _ _ _

private lemma sum_swap_antidiag_12 (m : ℕ) (P : ℕ) (a b c : ℕ → ℕ)
    (hsum : ∀ k ∈ Finset.finAntidiagonal 3 m, a (k 0) + b (k 1) + c (k 2) = P) :
    (∑ k ∈ Finset.finAntidiagonal 3 m, Nat.trinomial P (a (k 0)) (b (k 1))) =
    ∑ k ∈ Finset.finAntidiagonal 3 m, Nat.trinomial P (a (k 0)) (c (k 1)) := by
  refine Finset.sum_bij (fun k _ j ↦ ![k 0, k 2, k 1] j) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk ⊢
    dsimp; omega
  · intro k₁ _ k₂ _ h
    ext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 2
    · exact congrFun h 1
  · intro k hk
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    refine ⟨![k 0, k 2, k 1],
      Finset.mem_finAntidiagonal.mpr (by rw [Fin.sum_univ_three]; dsimp; omega), ?_⟩
    ext i; fin_cases i <;> rfl
  · intro k hk
    have hkP := hsum k hk
    have hle : a (k 0) + b (k 1) ≤ P := by omega
    have hsub : P - a (k 0) - b (k 1) = c (k 2) := by omega
    dsimp
    rw [← Nat.trinomial_symm_sub hle, hsub]

private lemma sum_swap_antidiag_02 (m : ℕ) (P : ℕ) (a b c : ℕ → ℕ)
    (hsum : ∀ k ∈ Finset.finAntidiagonal 3 m, a (k 0) + b (k 1) + c (k 2) = P) :
    (∑ k ∈ Finset.finAntidiagonal 3 m, Nat.trinomial P (a (k 0)) (b (k 1))) =
    ∑ k ∈ Finset.finAntidiagonal 3 m, Nat.trinomial P (c (k 0)) (b (k 1)) := by
  refine Finset.sum_bij (fun k _ j ↦ ![k 2, k 1, k 0] j) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk ⊢
    dsimp; omega
  · intro k₁ _ k₂ _ h
    ext i
    fin_cases i
    · exact congrFun h 2
    · exact congrFun h 1
    · exact congrFun h 0
  · intro k hk
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    refine ⟨![k 2, k 1, k 0],
      Finset.mem_finAntidiagonal.mpr (by rw [Fin.sum_univ_three]; dsimp; omega), ?_⟩
    ext i; fin_cases i <;> rfl
  · intro k hk
    have hkP := hsum k hk
    have hle : a (k 0) + b (k 1) ≤ P := by omega
    have hsub : P - a (k 0) - b (k 1) = c (k 2) := by omega
    dsimp
    rw [← Nat.trinomial_symm_sub_left hle, hsub]

private lemma sum_baseD_eq (n : ℕ) :
    6 * (∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
      Nat.trinomial (3 * n) (3 * k 0) (3 * k 1 + 1)) = countD n := by
  rcases n with _ | m
  · simp [countD_zero]
  · rw [countD_def, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]

private lemma trinomial_perm_012 {m : ℕ} (a b c : ℕ)
    (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (∑ k ∈ Finset.finAntidiagonal 3 m,
      Nat.trinomial (3 * (m + 1)) (3 * k 0 + a) (3 * k 1 + b)) =
    ∑ k ∈ Finset.finAntidiagonal 3 m,
      Nat.trinomial (3 * (m + 1)) (3 * k 0) (3 * k 1 + 1) := by
  have hsum_012 : ∀ u v w : ℕ, u + v + w = 3 →
      ∀ k ∈ Finset.finAntidiagonal 3 m,
        (3 * k 0 + u) + (3 * k 1 + v) + (3 * k 2 + w) = 3 * (m + 1) := by
    intro u v w huvw k hk
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> try omega
  · simp
  · rw [sum_swap_antidiag_12 m (3 * (m + 1)) (fun x ↦ 3 * x + 0) (fun x ↦ 3 * x + 2)
      (fun x ↦ 3 * x + 1) (hsum_012 0 2 1 (by decide))]
    simp
  · rw [sum_swap_antidiag_01 m (3 * (m + 1)) (fun x ↦ 3 * x + 1) (fun x ↦ 3 * x + 0)]
    simp
  · rw [sum_swap_antidiag_01 m (3 * (m + 1)) (fun x ↦ 3 * x + 1) (fun x ↦ 3 * x + 2)]
    rw [sum_swap_antidiag_02 m (3 * (m + 1)) (fun x ↦ 3 * x + 2) (fun x ↦ 3 * x + 1)
      (fun x ↦ 3 * x + 0) (hsum_012 2 1 0 (by decide))]
    simp
  · rw [sum_swap_antidiag_01 m (3 * (m + 1)) (fun x ↦ 3 * x + 2) (fun x ↦ 3 * x + 0)]
    rw [sum_swap_antidiag_12 m (3 * (m + 1)) (fun x ↦ 3 * x + 0) (fun x ↦ 3 * x + 2)
      (fun x ↦ 3 * x + 1) (hsum_012 0 2 1 (by decide))]
    simp
  · rw [sum_swap_antidiag_02 m (3 * (m + 1)) (fun x ↦ 3 * x + 2) (fun x ↦ 3 * x + 1)
      (fun x ↦ 3 * x + 0) (hsum_012 2 1 0 (by decide))]
    simp

/-! ### Coupled recurrence relations (`\label{erpa}`–`\label{erpd}`) -/

private lemma sum_shift_0_012 (n : ℕ) :
    6 * (∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
      intTrinomial (3 * n) (3 * (k 0 : ℤ)) (3 * k 1 - 1) (3 * k 2 - 2)) = countD n := by
  have hs := sum_shift_intTrinomial (n + 1) n ![0, 0, 0] ![0, 1, 2]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (by change (n + 1) * 3 + (0 + 0 + 0) = 3 * n + (0 + 1 + 2); omega)
  have hlhs :
      (∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
        intTrinomial (3 * n) (3 * (k 0 : ℤ)) (3 * k 1 - 1) (3 * k 2 - 2)) =
      ∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
        intTrinomial (3 * n) (3 * k 0 + (![0, 0, 0] : Fin 3 → ℕ) 0 - (![0, 1, 2] : Fin 3 → ℕ) 0)
          (3 * k 1 + (![0, 0, 0] : Fin 3 → ℕ) 1 - (![0, 1, 2] : Fin 3 → ℕ) 1)
          (3 * k 2 + (![0, 0, 0] : Fin 3 → ℕ) 2 - (![0, 1, 2] : Fin 3 → ℕ) 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hlhs, hs]
  have hsum_d :
      ∑ i : Fin 3, (if (![0, 1, 2] : Fin 3 → ℕ) i ≤ ![0, 0, 0] i then 0 else 1) = 2 := by
    decide
  rw [hsum_d]
  rcases n with _ | m
  · simp [countD_zero]
  · rw [ite_eq_left (by omega), show m + 1 + 1 - 2 = m by omega]
    have hr0 : (if (![0, 1, 2] : Fin 3 → ℕ) 0 ≤ ![0, 0, 0] 0 then
        ![0, 0, 0] 0 - ![0, 1, 2] 0 else 3 + ![0, 0, 0] 0 - ![0, 1, 2] 0) = 0 := by decide
    have hr1 : (if (![0, 1, 2] : Fin 3 → ℕ) 1 ≤ ![0, 0, 0] 1 then
        ![0, 0, 0] 1 - ![0, 1, 2] 1 else 3 + ![0, 0, 0] 1 - ![0, 1, 2] 1) = 2 := by decide
    rw [hr0, hr1]
    have hswap := trinomial_perm_012 (m := m) 0 2 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp only [add_zero] at hswap ⊢
    rw [hswap]
    have hb := sum_baseD_eq (m + 1)
    simpa using hb

private lemma sum_shift_0_111 (n : ℕ) :
    (∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
      intTrinomial (3 * n) (3 * (k 0 : ℤ) - 1) (3 * k 1 - 1) (3 * k 2 - 1)) = countC n := by
  have hs := sum_shift_intTrinomial (n + 1) n ![0, 0, 0] ![1, 1, 1]
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (by change (n + 1) * 3 + (0 + 0 + 0) = 3 * n + (1 + 1 + 1); omega)
  have hlhs :
      (∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
        intTrinomial (3 * n) (3 * (k 0 : ℤ) - 1) (3 * k 1 - 1) (3 * k 2 - 1)) =
      ∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
        intTrinomial (3 * n) (3 * k 0 + (![0, 0, 0] : Fin 3 → ℕ) 0 - (![1, 1, 1] : Fin 3 → ℕ) 0)
          (3 * k 1 + (![0, 0, 0] : Fin 3 → ℕ) 1 - (![1, 1, 1] : Fin 3 → ℕ) 1)
          (3 * k 2 + (![0, 0, 0] : Fin 3 → ℕ) 2 - (![1, 1, 1] : Fin 3 → ℕ) 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hlhs, hs]
  have hsum_d :
      ∑ i : Fin 3, (if (![1, 1, 1] : Fin 3 → ℕ) i ≤ ![0, 0, 0] i then 0 else 1) = 3 := by
    decide
  rw [hsum_d]
  by_cases hn2 : n < 2
  · have hfalse : ¬ (3 ≤ n + 1) := by omega
    rw [ite_eq_right hfalse, countC_def, ite_eq_left hn2]
  · have htrue : 3 ≤ n + 1 := by omega
    rw [ite_eq_left htrue, countC_def, ite_eq_right hn2, show n + 1 - 3 = n - 2 by omega]
    simp

/-- Coupled recurrence relation for $C_A$:
$C_A(n + 1) = 3 C_A(n) + 6 C_C(n) + 3 C_D(n)$ for all $n \in \mathbb{N}_0$. -/
theorem countA_succ (n : ℕ) :
    countA (n + 1) = 3 * countA n + 6 * countC n + 3 * countD n := by
  have h1 : countA (n + 1) =
      ∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
        intTrinomial (3 * n + 3) (3 * k 0 + (0 : ℕ)) (3 * k 1 + (0 : ℕ))
          (3 * k 2 + (0 : ℕ)) := by
    rw [countA_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    simp only [Nat.cast_zero, add_zero]
    exact (intTrinomial_natCast (P := 3 * n + 3) (a := 3 * k 0) (b := 3 * k 1)
      (c := 3 * k 2) (by omega)).symm
  rw [h1, sum_finAntidiagonal_intTrinomial_add_three (n + 1) 0 (3 * n) (by omega)]
  simp only [Nat.cast_zero, add_zero]
  have t1 :
      (∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
        intTrinomial (3 * n) (3 * (k 0 : ℤ) - 3) (3 * k 1) (3 * k 2)) = countA n := by
    have hs := sum_shift_intTrinomial (n + 1) n ![0, 0, 0] ![3, 0, 0]
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
      (by change (n + 1) * 3 + (0 + 0 + 0) = 3 * n + (3 + 0 + 0); omega)
    have hlhs :
        (∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
          intTrinomial (3 * n) (3 * (k 0 : ℤ) - 3) (3 * k 1) (3 * k 2)) =
        ∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
          intTrinomial (3 * n) (3 * k 0 + (![0, 0, 0] : Fin 3 → ℕ) 0 - (![3, 0, 0] : Fin 3 → ℕ) 0)
            (3 * k 1 + (![0, 0, 0] : Fin 3 → ℕ) 1 - (![3, 0, 0] : Fin 3 → ℕ) 1)
            (3 * k 2 + (![0, 0, 0] : Fin 3 → ℕ) 2 - (![3, 0, 0] : Fin 3 → ℕ) 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [hlhs, hs]
    have hsum_d :
        ∑ i : Fin 3, (if (![3, 0, 0] : Fin 3 → ℕ) i ≤ ![0, 0, 0] i then 0 else 1) = 1 := by
      decide
    rw [hsum_d, ite_eq_left (by omega), Nat.add_sub_cancel, countA_def]
    simp
  rw [t1, sum_shift_0_111 n, show 18 * ∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
      intTrinomial (3 * n) (3 * (k 0 : ℤ)) (3 * k 1 - 1) (3 * k 2 - 2) =
    3 * (6 * ∑ k ∈ Finset.finAntidiagonal 3 (n + 1),
      intTrinomial (3 * n) (3 * (k 0 : ℤ)) (3 * k 1 - 1) (3 * k 2 - 2)) by ring,
    sum_shift_0_012 n]
  ring

/-- Coupled recurrence relation for $C_B$:
$C_B(n + 1) = 3 C_B(n) + 6 C_A(n) + 3 C_D(n)$ for all $n \in \mathbb{N}_0$. -/
theorem countB_succ (n : ℕ) :
    countB (n + 1) = 3 * countB n + 6 * countA n + 3 * countD n := by
  have h1 : countB (n + 1) =
      ∑ k ∈ Finset.finAntidiagonal 3 n,
        intTrinomial (3 * n + 3) (3 * k 0 + (1 : ℕ)) (3 * k 1 + (1 : ℕ))
          (3 * k 2 + (1 : ℕ)) := by
    rw [countB_def, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    exact (intTrinomial_natCast (P := 3 * n + 3) (a := 3 * k 0 + 1) (b := 3 * k 1 + 1)
      (c := 3 * k 2 + 1) (by omega)).symm
  rw [h1, sum_finAntidiagonal_intTrinomial_add_three n 1 (3 * n) (by omega)]
  simp only [Nat.cast_one]
  have t1 :
      (∑ k ∈ Finset.finAntidiagonal 3 n,
        intTrinomial (3 * n) (3 * (k 0 : ℤ) + 1 - 3) (3 * k 1 + 1) (3 * k 2 + 1)) =
      countB n := by
    have hs := sum_shift_intTrinomial n n ![1, 1, 1] ![3, 0, 0]
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
      (by change n * 3 + (1 + 1 + 1) = 3 * n + (3 + 0 + 0); omega)
    have hlhs :
        (∑ k ∈ Finset.finAntidiagonal 3 n,
          intTrinomial (3 * n) (3 * (k 0 : ℤ) + 1 - 3) (3 * k 1 + 1) (3 * k 2 + 1)) =
        ∑ k ∈ Finset.finAntidiagonal 3 n,
          intTrinomial (3 * n) (3 * k 0 + (![1, 1, 1] : Fin 3 → ℕ) 0 - (![3, 0, 0] : Fin 3 → ℕ) 0)
            (3 * k 1 + (![1, 1, 1] : Fin 3 → ℕ) 1 - (![3, 0, 0] : Fin 3 → ℕ) 1)
            (3 * k 2 + (![1, 1, 1] : Fin 3 → ℕ) 2 - (![3, 0, 0] : Fin 3 → ℕ) 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [hlhs, hs]
    have hsum_d :
        ∑ i : Fin 3, (if (![3, 0, 0] : Fin 3 → ℕ) i ≤ ![1, 1, 1] i then 0 else 1) = 1 := by
      decide
    rw [hsum_d]
    rcases n with _ | m
    · simp [countB_zero]
    · have hle1 : 1 ≤ m + 1 := by omega
      rw [ite_eq_left hle1, show m + 1 - 1 = m by omega, countB_def,
        ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      have hr0 : (if (![3, 0, 0] : Fin 3 → ℕ) 0 ≤ ![1, 1, 1] 0 then
          ![1, 1, 1] 0 - ![3, 0, 0] 0 else 3 + ![1, 1, 1] 0 - ![3, 0, 0] 0) = 1 := by decide
      have hr1 : (if (![3, 0, 0] : Fin 3 → ℕ) 1 ≤ ![1, 1, 1] 1 then
          ![1, 1, 1] 1 - ![3, 0, 0] 1 else 3 + ![1, 1, 1] 1 - ![3, 0, 0] 1) = 1 := by decide
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hstep :
          Nat.trinomial (3 * (m + 1))
            (3 * k 0 + (if ![3, 0, 0] 0 ≤ ![1, 1, 1] 0 then ![1, 1, 1] 0 - ![3, 0, 0] 0
              else 3 + ![1, 1, 1] 0 - ![3, 0, 0] 0))
            (3 * k 1 + (if ![3, 0, 0] 1 ≤ ![1, 1, 1] 1 then ![1, 1, 1] 1 - ![3, 0, 0] 1
              else 3 + ![1, 1, 1] 1 - ![3, 0, 0] 1)) =
          Nat.trinomial (3 * (m + 1)) (3 * k 0 + 1) (3 * k 1 + 1) := by
        rw [hr0, hr1]
      exact hstep
  have t2 :
      6 * (∑ k ∈ Finset.finAntidiagonal 3 n,
        intTrinomial (3 * n) (3 * (k 0 : ℤ) + 1) (3 * k 1 + 1 - 1) (3 * k 2 + 1 - 2)) =
      countD n := by
    have hs := sum_shift_intTrinomial n n ![1, 1, 1] ![0, 1, 2]
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
      (by change n * 3 + (1 + 1 + 1) = 3 * n + (0 + 1 + 2); omega)
    have hlhs :
        (∑ k ∈ Finset.finAntidiagonal 3 n,
          intTrinomial (3 * n) (3 * (k 0 : ℤ) + 1) (3 * k 1 + 1 - 1) (3 * k 2 + 1 - 2)) =
        ∑ k ∈ Finset.finAntidiagonal 3 n,
          intTrinomial (3 * n) (3 * k 0 + (![1, 1, 1] : Fin 3 → ℕ) 0 - (![0, 1, 2] : Fin 3 → ℕ) 0)
            (3 * k 1 + (![1, 1, 1] : Fin 3 → ℕ) 1 - (![0, 1, 2] : Fin 3 → ℕ) 1)
            (3 * k 2 + (![1, 1, 1] : Fin 3 → ℕ) 2 - (![0, 1, 2] : Fin 3 → ℕ) 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [hlhs, hs]
    have hsum_d :
        ∑ i : Fin 3, (if (![0, 1, 2] : Fin 3 → ℕ) i ≤ ![1, 1, 1] i then 0 else 1) = 1 := by
      decide
    rw [hsum_d]
    rcases n with _ | m
    · simp [countD_zero]
    · rw [ite_eq_left (by omega), Nat.add_sub_cancel]
      have hr0 : (if (![0, 1, 2] : Fin 3 → ℕ) 0 ≤ ![1, 1, 1] 0 then
          ![1, 1, 1] 0 - ![0, 1, 2] 0 else 3 + ![1, 1, 1] 0 - ![0, 1, 2] 0) = 1 := by decide
      have hr1 : (if (![0, 1, 2] : Fin 3 → ℕ) 1 ≤ ![1, 1, 1] 1 then
          ![1, 1, 1] 1 - ![0, 1, 2] 1 else 3 + ![1, 1, 1] 1 - ![0, 1, 2] 1) = 0 := by decide
      have hr :
          (∑ k ∈ Finset.finAntidiagonal 3 m,
            Nat.trinomial (3 * (m + 1))
              (3 * k 0 + if ![0, 1, 2] 0 ≤ ![1, 1, 1] 0 then ![1, 1, 1] 0 - ![0, 1, 2] 0
                else 3 + ![1, 1, 1] 0 - ![0, 1, 2] 0)
              (3 * k 1 + if ![0, 1, 2] 1 ≤ ![1, 1, 1] 1 then ![1, 1, 1] 1 - ![0, 1, 2] 1
                else 3 + ![1, 1, 1] 1 - ![0, 1, 2] 1)) =
          ∑ k ∈ Finset.finAntidiagonal 3 m,
            Nat.trinomial (3 * (m + 1)) (3 * k 0 + 1) (3 * k 1 + 0) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hr0, hr1]
      rw [hr]
      have hswap := trinomial_perm_012 (m := m) 1 0 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      simp only [add_zero] at hswap ⊢
      rw [hswap]
      have hb := sum_baseD_eq (m + 1)
      simpa using hb
  have t3 :
      (∑ k ∈ Finset.finAntidiagonal 3 n,
        intTrinomial (3 * n) (3 * (k 0 : ℤ) + 1 - 1) (3 * k 1 + 1 - 1) (3 * k 2 + 1 - 1)) =
      countA n := by
    rw [countA_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    simp only [add_sub_cancel_right]
    rw [show (3 * (k 0 : ℤ)) = ((3 * k 0 : ℕ) : ℤ) by omega,
        show (3 * (k 1 : ℤ)) = ((3 * k 1 : ℕ) : ℤ) by omega,
        show (3 * (k 2 : ℤ)) = ((3 * k 2 : ℕ) : ℤ) by omega]
    exact intTrinomial_natCast (by omega)
  rw [t1, t3, show 18 * ∑ k ∈ Finset.finAntidiagonal 3 n,
      intTrinomial (3 * n) (3 * (k 0 : ℤ) + 1) (3 * k 1 + 1 - 1) (3 * k 2 + 1 - 2) =
    3 * (6 * ∑ k ∈ Finset.finAntidiagonal 3 n,
      intTrinomial (3 * n) (3 * (k 0 : ℤ) + 1) (3 * k 1 + 1 - 1) (3 * k 2 + 1 - 2)) by ring, t2]
  ring

/-- Coupled recurrence relation for $C_C$:
$C_C(n + 1) = 3 C_C(n) + 6 C_B(n) + 3 C_D(n)$ for all $n \in \mathbb{N}_0$. -/
theorem countC_succ (n : ℕ) :
    countC (n + 1) = 3 * countC n + 6 * countB n + 3 * countD n := by
  rcases n with _ | m
  · simp [countC_one, countC_zero, countB_zero, countD_zero]
  · have h1 : countC (m + 2) =
        ∑ k ∈ Finset.finAntidiagonal 3 m,
          intTrinomial (3 * (m + 1) + 3) (3 * k 0 + (2 : ℕ)) (3 * k 1 + (2 : ℕ))
            (3 * k 2 + (2 : ℕ)) := by
      rw [countC_def, ite_eq_right (by omega), show m + 2 - 2 = m by omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
      exact (intTrinomial_natCast (P := 3 * (m + 1) + 3) (a := 3 * k 0 + 2) (b := 3 * k 1 + 2)
        (c := 3 * k 2 + 2) (by omega)).symm
    rw [h1, sum_finAntidiagonal_intTrinomial_add_three m 2 (3 * (m + 1)) (by omega)]
    simp only [Nat.cast_ofNat]
    have t1 :
        (∑ k ∈ Finset.finAntidiagonal 3 m,
          intTrinomial (3 * (m + 1)) (3 * (k 0 : ℤ) + 2 - 3) (3 * k 1 + 2) (3 * k 2 + 2)) =
        countC (m + 1) := by
      have hs := sum_shift_intTrinomial m (m + 1) ![2, 2, 2] ![3, 0, 0]
        (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
        (by change m * 3 + (2 + 2 + 2) = 3 * (m + 1) + (3 + 0 + 0); omega)
      have hlhs :
          (∑ k ∈ Finset.finAntidiagonal 3 m,
            intTrinomial (3 * (m + 1)) (3 * (k 0 : ℤ) + 2 - 3) (3 * k 1 + 2) (3 * k 2 + 2)) =
          ∑ k ∈ Finset.finAntidiagonal 3 m,
            intTrinomial (3 * (m + 1))
              (3 * k 0 + (![2, 2, 2] : Fin 3 → ℕ) 0 - (![3, 0, 0] : Fin 3 → ℕ) 0)
              (3 * k 1 + (![2, 2, 2] : Fin 3 → ℕ) 1 - (![3, 0, 0] : Fin 3 → ℕ) 1)
              (3 * k 2 + (![2, 2, 2] : Fin 3 → ℕ) 2 - (![3, 0, 0] : Fin 3 → ℕ) 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [hlhs, hs]
      have hsum_d :
          ∑ i : Fin 3, (if (![3, 0, 0] : Fin 3 → ℕ) i ≤ ![2, 2, 2] i then 0 else 1) = 1 := by
        decide
      rw [hsum_d]
      rcases m with _ | m'
      · simp [countC_one]
      · have hle1 : 1 ≤ m' + 1 := by omega
        have hnotlt : ¬ (m' + 1 + 1 < 2) := by omega
        rw [ite_eq_left hle1, countC_def, ite_eq_right hnotlt,
          show m' + 1 - 1 = m' by omega, show m' + 1 + 1 - 2 = m' by omega]
        have hr0 : (if (![3, 0, 0] : Fin 3 → ℕ) 0 ≤ ![2, 2, 2] 0 then
            ![2, 2, 2] 0 - ![3, 0, 0] 0 else 3 + ![2, 2, 2] 0 - ![3, 0, 0] 0) = 2 := by decide
        have hr1 : (if (![3, 0, 0] : Fin 3 → ℕ) 1 ≤ ![2, 2, 2] 1 then
            ![2, 2, 2] 1 - ![3, 0, 0] 1 else 3 + ![2, 2, 2] 1 - ![3, 0, 0] 1) = 2 := by decide
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hstep :
            Nat.trinomial (3 * (m' + 1 + 1))
              (3 * k 0 + (if ![3, 0, 0] 0 ≤ ![2, 2, 2] 0 then ![2, 2, 2] 0 - ![3, 0, 0] 0
                else 3 + ![2, 2, 2] 0 - ![3, 0, 0] 0))
              (3 * k 1 + (if ![3, 0, 0] 1 ≤ ![2, 2, 2] 1 then ![2, 2, 2] 1 - ![3, 0, 0] 1
                else 3 + ![2, 2, 2] 1 - ![3, 0, 0] 1)) =
            Nat.trinomial (3 * (m' + 1 + 1)) (3 * k 0 + 2) (3 * k 1 + 2) := by
          rw [hr0, hr1]
        exact hstep
    have t2 :
        6 * (∑ k ∈ Finset.finAntidiagonal 3 m,
          intTrinomial (3 * (m + 1)) (3 * (k 0 : ℤ) + 2) (3 * k 1 + 2 - 1) (3 * k 2 + 2 - 2)) =
        countD (m + 1) := by
      have hrewrite :
          (∑ k ∈ Finset.finAntidiagonal 3 m,
            intTrinomial (3 * (m + 1)) (3 * (k 0 : ℤ) + 2) (3 * k 1 + 2 - 1) (3 * k 2 + 2 - 2)) =
          ∑ k ∈ Finset.finAntidiagonal 3 m,
            Nat.trinomial (3 * (m + 1)) (3 * k 0 + 2) (3 * k 1 + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
        rw [show (3 * (k 1 : ℤ) + 2 - 1) = ((3 * k 1 + 1 : ℕ) : ℤ) by omega,
            show (3 * (k 2 : ℤ) + 2 - 2) = ((3 * k 2 : ℕ) : ℤ) by omega,
            show (3 * (k 0 : ℤ) + 2) = ((3 * k 0 + 2 : ℕ) : ℤ) by omega]
        exact intTrinomial_natCast (by omega)
      rw [hrewrite]
      have hswap := trinomial_perm_012 (m := m) 2 1 0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      rw [hswap]
      have hb := sum_baseD_eq (m + 1)
      simpa using hb
    have t3 :
        (∑ k ∈ Finset.finAntidiagonal 3 m,
          intTrinomial (3 * (m + 1)) (3 * (k 0 : ℤ) + 2 - 1) (3 * k 1 + 2 - 1)
            (3 * k 2 + 2 - 1)) =
        countB (m + 1) := by
      rw [countB_def, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
      rw [show (3 * (k 0 : ℤ) + 2 - 1) = ((3 * k 0 + 1 : ℕ) : ℤ) by omega,
          show (3 * (k 1 : ℤ) + 2 - 1) = ((3 * k 1 + 1 : ℕ) : ℤ) by omega,
          show (3 * (k 2 : ℤ) + 2 - 1) = ((3 * k 2 + 1 : ℕ) : ℤ) by omega]
      exact intTrinomial_natCast (by omega)
    rw [t1, t3, show 18 * ∑ k ∈ Finset.finAntidiagonal 3 m,
        intTrinomial (3 * (m + 1)) (3 * (k 0 : ℤ) + 2) (3 * k 1 + 2 - 1) (3 * k 2 + 2 - 2) =
      3 * (6 * ∑ k ∈ Finset.finAntidiagonal 3 m,
        intTrinomial (3 * (m + 1)) (3 * (k 0 : ℤ) + 2) (3 * k 1 + 2 - 1) (3 * k 2 + 2 - 2))
        by ring, t2]
    ring

/-- Coupled recurrence relation for $C_D$:
$C_D(n + 1) = 18 \,(C_D(n) + C_A(n) + C_B(n) + C_C(n))$ for all $n \in \mathbb{N}_0$. -/
theorem countD_succ (n : ℕ) :
    countD (n + 1) = 18 * (countD n + countA n + countB n + countC n) := by
  have htot1 := countA_add_countB_add_countC_add_countD (n + 1)
  have htot0 := countA_add_countB_add_countC_add_countD n
  have hpow : 3 ^ (3 * (n + 1)) = 27 * 3 ^ (3 * n) := by
    rw [show 3 * (n + 1) = 3 * n + 3 by omega, pow_add]
    ring
  rw [countA_succ, countB_succ, countC_succ] at htot1
  rw [hpow, ← htot0] at htot1
  omega

end

end Papers.arxiv_2512_22362
