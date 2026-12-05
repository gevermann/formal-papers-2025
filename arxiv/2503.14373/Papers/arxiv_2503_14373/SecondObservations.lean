module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbora Batíková, Tomáš J. Kepka,
   Petr C. Němec, "Size-minimal combinatorial designs of staircase type", arXiv:2503.14373,
   https://arxiv.org/abs/2503.14373. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_14373/README.md.
-/

public import Papers.arxiv_2503_14373.FirstObservations

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Section 4: Second Bunch of Observations on `delta(n)`

This module formalizes Section 4 (Proposition 4.1 and Lemma 4.2) of Barbora Batíková, Tomáš J.
Kepka, and Petr C. Němec, *Size-minimal combinatorial designs of staircase type*
(`arXiv:2503.14373`, Math. Slovaca 76 (2026), 291–301).

## Main declarations

- `Papers.arxiv_2503_14373.prop4_1_counterexample`,
  `Papers.arxiv_2503_14373.prop4_1_literal_false`,
  `Papers.arxiv_2503_14373.four_mul_delta_lt_add_twelve_iff`,
  `Papers.arxiv_2503_14373.delta_lt_add_twelve_div_four_iff`,
  `Papers.arxiv_2503_14373.delta_eq_add_twelve_div_four_iff`: Proposition 4.1 (`n = 32`
  disproof, sharp repair, and equality case).
- `Papers.arxiv_2503_14373.lemma4_2_i` through `Papers.arxiv_2503_14373.lemma4_2_xviii`,
  `Papers.arxiv_2503_14373.lemma4_2_xi_counterexample`,
  `Papers.arxiv_2503_14373.lemma4_2_xi_literal_false`: Lemma 4.2 (all 18 clauses, plus
  disproof and repair of the `\ne` → `\le` typo in `(xi)`).

## Source correspondence

- `main.tex`, Section 4 (`main.tex:240-275`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14373

/-! ### 1. Proposition 4.1 (`main.tex:240-250`) -/

/-- Explicit counterexample witness at `n = 32` for the literal statement of Proposition 4.1(i)
(`main.tex:241-243`), which omits `32` from condition `(b)` although `32` appears in the proof
(`main.tex:247, 249`). -/
theorem prop4_1_counterexample :
    ∃ n : ℕ, 0 < n ∧
      (∀ p : ℕ, p.Prime → Odd p → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p) ∧
      n ∉ ({4, 6, 8, 16, 18, 24, 25, 27, 30, 35, 36, 40} : Finset ℕ) ∧
      ¬ ((delta n : ℝ) < ((n : ℝ) + 12) / 4) := by
  refine ⟨32, by norm_num, ?_, by decide, ?_⟩
  · intro p hp hodd
    rcases hodd with ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      have h2 := hp.two_le
      omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro h4
    omega
  · have hd32 : delta 32 = 12 :=
      (eps_and_delta_of_checkEpsCert (n := 32) (e := 4) (by decide)).2
    rw [hd32]
    norm_num

/-- Disproof of the literal biconditional in Proposition 4.1(i) (`main.tex:241-243`). -/
theorem prop4_1_literal_false :
    ¬ (∀ n : ℕ, 0 < n →
      (((delta n : ℝ) < ((n : ℝ) + 12) / 4) ↔
        (∀ p : ℕ, p.Prime → Odd p → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p) ∧
        n ∉ ({4, 6, 8, 16, 18, 24, 25, 27, 30, 35, 36, 40} : Finset ℕ))) := by
  intro h
  obtain ⟨n, hn, ha, hb, hnot⟩ := prop4_1_counterexample
  exact hnot ((h n hn).mpr ⟨ha, hb⟩)

private def primesUpTo95 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private lemma primesUpTo95_eq_filter :
    (List.range' 2 94).filter isPrimeFast = primesUpTo95 := by
  decide

private lemma mem_primesUpTo95_iff {p : ℕ} (hp95 : p ≤ 95) :
    p ∈ primesUpTo95 ↔ p.Prime := by
  rw [← primesUpTo95_eq_filter, List.mem_filter, List.mem_range', isPrimeFast_iff]
  constructor
  · exact fun ⟨_, hp⟩ ↦ hp
  · intro hp
    have hp2 := hp.two_le
    exact ⟨⟨p - 2, by omega, by omega⟩, hp⟩

private def prop4_1_exList : List ℕ :=
  [4, 6, 8, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40]

private lemma mem_prop4_1_exList_iff {n : ℕ} :
    n ∈ prop4_1_exList ↔
      n ∈ ({4, 6, 8, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40} : Finset ℕ) := by
  simp [prop4_1_exList]

private def checkProp4_1Small (m : ℕ) : Bool :=
  let lhs := decide (4 * deltaFast m < m + 12)
  let rhs :=
    (primesUpTo95.all (fun p ↦
      (p == 2) ||
        ((m != p) && (m != 2 * p) && (m != 3 * p) && (m != 4 * p)))) &&
    decide (m ∉ prop4_1_exList)
  lhs == rhs

private lemma checkProp4_1Small_1_48 :
    (List.range' 1 48).all checkProp4_1Small = true := by
  decide

private lemma checkProp4_1Small_49_95 :
    (List.range' 49 47).all checkProp4_1Small = true := by
  decide

private lemma not_mem_prop3_10_ex_of_gt_95 {n : ℕ} (hgt95 : 95 < n) :
    n ∉ ({1, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50,
      54, 55, 56, 60, 63, 64, 65, 66, 75, 85, 95} : Finset ℕ) := by
  intro hmem
  have hmax : ∀ m ∈ ({1, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50,
      54, 55, 56, 60, 63, 64, 65, 66, 75, 85, 95} : Finset ℕ), m ≤ 95 := by decide
  have hle := hmax n hmem
  omega

/-- Repaired Proposition 4.1(i) integer form (`main.tex:241-243`, including `32` per
`main.tex:247, 249`): `4 * delta n < n + 12` iff `n ≠ p, 2p, 3p, 4p` for every odd prime `p` and
`n ∉ {4, 6, 8, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40}`. -/
theorem four_mul_delta_lt_add_twelve_iff {n : ℕ} (hn : 0 < n) :
    4 * delta n < n + 12 ↔
      (∀ p : ℕ, p.Prime → Odd p → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p) ∧
      n ∉ ({4, 6, 8, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40} : Finset ℕ) := by
  rcases le_or_gt n 95 with hle95 | hgt95
  · obtain ⟨_, hd⟩ := eps_eq_epsFast_of_le_256 hn (by omega)
    rw [hd, ← mem_prop4_1_exList_iff]
    have hall : checkProp4_1Small n = true := by
      rcases le_or_gt n 48 with h48 | h48
      · exact List.all_eq_true.mp checkProp4_1Small_1_48 n
          (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
      · exact List.all_eq_true.mp checkProp4_1Small_49_95 n
          (List.mem_range'.mpr ⟨n - 49, by omega, by omega⟩)
    unfold checkProp4_1Small at hall
    have hbeq := beq_iff_eq.mp hall
    have hiff : (decide (4 * deltaFast n < n + 12) = true) ↔
        ((primesUpTo95.all (fun p ↦
            (p == 2) || ((n != p) && (n != 2 * p) && (n != 3 * p) && (n != 4 * p))) &&
          decide (n ∉ prop4_1_exList)) = true) := by
      rw [hbeq]
    simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at hiff
    rw [hiff]
    refine and_congr_left fun _ ↦ ⟨fun h p hp hodd ↦ ?_, fun h p hp_mem ↦ ?_⟩
    · rcases le_or_gt p 95 with hp_le | hp_gt
      · rcases h p ((mem_primesUpTo95_iff hp_le).mpr hp) with rfl | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        · rcases hodd with ⟨k, hk⟩
          omega
        · exact ⟨h1, h2, h3, h4⟩
      · omega
    · have hp_le : p ≤ 95 := by
        have hmax : ∀ q ∈ primesUpTo95, q ≤ 95 := by decide
        exact hmax p hp_mem
      have hp : p.Prime := (mem_primesUpTo95_iff hp_le).mp hp_mem
      rcases hp.eq_two_or_odd' with rfl | hodd
      · exact Or.inl rfl
      · obtain ⟨h1, h2, h3, h4⟩ := h p hp hodd
        exact Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · have hnotin_310 := not_mem_prop3_10_ex_of_gt_95 hgt95
    have hnotin_41 :
        n ∉ ({4, 6, 8, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40} : Finset ℕ) := by
      rw [← mem_prop4_1_exList_iff]
      intro hmem
      have hmax : ∀ m ∈ prop4_1_exList, m ≤ 40 := by decide
      have hle := hmax n hmem
      omega
    constructor
    · intro hlt
      refine ⟨fun p hp hodd ↦ ?_, hnotin_41⟩
      have hp3 : 3 ≤ p := by
        rcases hodd with ⟨k, rfl⟩
        have h2 := hp.two_le
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        have hd := (obs3_9_i hp).1
        omega
      · rintro rfl
        have hd := (obs3_9_ii hp).1
        omega
      · rintro rfl
        have hd := (obs3_9_iii hp).1
        omega
      · rintro rfl
        have hd := (obs3_9_iv hp).1
        omega
    · rintro ⟨ha, _⟩
      have ha_all : ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p := by
        intro p hp
        rcases hp.eq_two_or_odd' with rfl | hodd
        · omega
        · exact ha p hp hodd
      have hlt_n : 4 * delta n < n := (four_mul_delta_lt_iff hn).mpr ⟨ha_all, hnotin_310⟩
      omega

/-- Repaired Proposition 4.1(i) (`main.tex:241-243`, including `32` per `main.tex:247, 249`):
`(delta n : ℝ) < ((n : ℝ) + 12) / 4` iff `n ≠ p, 2p, 3p, 4p` for every odd prime `p` and
`n ∉ {4, 6, 8, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40}`. -/
theorem delta_lt_add_twelve_div_four_iff {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) < ((n : ℝ) + 12) / 4 ↔
      (∀ p : ℕ, p.Prime → Odd p → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p) ∧
      n ∉ ({4, 6, 8, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40} : Finset ℕ) := by
  have hiff : ((delta n : ℝ) < ((n : ℝ) + 12) / 4) ↔ 4 * delta n < n + 12 := by
    constructor
    · intro h
      have h4 : (4 * delta n : ℝ) < (n + 12 : ℕ) := by
        push_cast
        linarith
      exact_mod_cast h4
    · intro h
      have h4 : ((4 * delta n : ℕ) : ℝ) < ((n + 12 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h4
      linarith
  rw [hiff]
  exact four_mul_delta_lt_add_twelve_iff hn

private lemma prop4_1_ii_fast :
    (List.range' 1 95).all (fun m ↦
      decide (4 * deltaFast m = m + 12 ↔ m ∈ ({4, 36, 40} : Finset ℕ))) = true := by
  decide

/-- Proposition 4.1(ii) integer form (`main.tex:244`): `4 * delta n = n + 12` iff
`n ∈ {4, 36, 40}`. -/
theorem four_mul_delta_eq_add_twelve_iff {n : ℕ} (hn : 0 < n) :
    4 * delta n = n + 12 ↔ n ∈ ({4, 36, 40} : Finset ℕ) := by
  rcases le_or_gt n 95 with hle95 | hgt95
  · obtain ⟨_, hd⟩ := eps_eq_epsFast_of_le_256 hn (by omega)
    rw [hd]
    have hall := List.all_eq_true.mp prop4_1_ii_fast n
      (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
    exact of_decide_eq_true hall
  · constructor
    · intro heq
      have hnot_n : ¬ (4 * delta n < n) := by omega
      have hnotin_310 := not_mem_prop3_10_ex_of_gt_95 hgt95
      exfalso
      apply hnot_n
      refine (four_mul_delta_lt_iff hn).mpr ⟨fun p hp ↦ ?_, hnotin_310⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        have hd := (obs3_9_i hp).1
        omega
      · rintro rfl
        have hd := (obs3_9_ii hp).1
        omega
      · rintro rfl
        have hd := (obs3_9_iii hp).1
        omega
      · rintro rfl
        have hd := (obs3_9_iv hp).1
        omega
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

/-- Proposition 4.1(ii) (`main.tex:244`): `(delta n : ℝ) = ((n : ℝ) + 12) / 4` iff
`n ∈ {4, 36, 40}`. -/
theorem delta_eq_add_twelve_div_four_iff {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = ((n : ℝ) + 12) / 4 ↔ n ∈ ({4, 36, 40} : Finset ℕ) := by
  have hiff : ((delta n : ℝ) = ((n : ℝ) + 12) / 4) ↔ 4 * delta n = n + 12 := by
    constructor
    · intro h
      have h4 : (4 * delta n : ℝ) = (n + 12 : ℕ) := by
        push_cast
        linarith
      exact_mod_cast h4
    · intro h
      have h4 : ((4 * delta n : ℕ) : ℝ) = ((n + 12 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h4
      linarith
  rw [hiff]
  exact four_mul_delta_eq_add_twelve_iff hn

/-! ### 2. Lemma 4.2 (`main.tex:251-275`) -/

private lemma lemma4_2_gt_95 {n : ℕ} (hgt : 95 < n) :
    (n.Prime ∧ 2 * delta n = 2 * n + 2) ∨
    ((∃ p : ℕ, p.Prime ∧ 48 ≤ p ∧ n = 2 * p) ∧ 2 * delta n = n + 4) ∨
    ((∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p) ∧ 2 * delta n + 4 < n) := by
  by_cases hnp : n.Prime
  · refine Or.inl ⟨hnp, ?_⟩
    rw [(obs3_9_i hnp).1]
    omega
  by_cases h2p : ∃ p : ℕ, p.Prime ∧ n = 2 * p
  · obtain ⟨p, hp, rfl⟩ := h2p
    refine Or.inr (Or.inl ⟨⟨p, hp, by omega, rfl⟩, ?_⟩)
    rw [(obs3_9_ii hp).1]
    omega
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · intro p hp
    exact ⟨fun heq ↦ hnp (heq ▸ hp), fun heq ↦ h2p ⟨p, hp, heq⟩⟩
  · by_cases h34 : ∃ p : ℕ, p.Prime ∧ (n = 3 * p ∨ n = 4 * p)
    · rcases h34 with ⟨p, hp, rfl | rfl⟩
      · rw [(obs3_9_iii hp).1]
        omega
      · rw [(obs3_9_iv hp).1]
        omega
    · have hnotin_310 := not_mem_prop3_10_ex_of_gt_95 hgt
      have ha : ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p := by
        intro p hp
        exact ⟨fun heq ↦ hnp (heq ▸ hp), fun heq ↦ h2p ⟨p, hp, heq⟩,
          fun heq ↦ h34 ⟨p, hp, Or.inl heq⟩, fun heq ↦ h34 ⟨p, hp, Or.inr heq⟩⟩
      have h4 : 4 * delta n < n := (four_mul_delta_lt_iff (by omega)).mpr ⟨ha, hnotin_310⟩
      omega

private lemma real_le_half_add_iff {d n c : ℕ} :
    ((d : ℝ) ≤ ((n : ℝ) + c) / 2) ↔ 2 * d ≤ n + c := by
  constructor
  · intro h
    have h2 : (2 * d : ℝ) ≤ (n + c : ℕ) := by
      push_cast
      linarith
    exact_mod_cast h2
  · intro h
    have h2 : ((2 * d : ℕ) : ℝ) ≤ ((n + c : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith

private lemma real_eq_half_add_iff {d n c : ℕ} :
    ((d : ℝ) = ((n : ℝ) + c) / 2) ↔ 2 * d = n + c := by
  constructor
  · intro h
    have h2 : (2 * d : ℝ) = (n + c : ℕ) := by
      push_cast
      linarith
    exact_mod_cast h2
  · intro h
    have h2 : ((2 * d : ℕ) : ℝ) = ((n + c : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith

private lemma real_le_half_sub_iff {d n c : ℕ} :
    ((d : ℝ) ≤ ((n : ℝ) - c) / 2) ↔ 2 * d + c ≤ n := by
  constructor
  · intro h
    have h2 : (2 * d + c : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  · intro h
    have h2 : ((2 * d + c : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith

private lemma real_eq_half_sub_iff {d n c : ℕ} :
    ((d : ℝ) = ((n : ℝ) - c) / 2) ↔ 2 * d + c = n := by
  constructor
  · intro h
    have h2 : (2 * d + c : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast h2
  · intro h
    have h2 : ((2 * d + c : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith

private def noPrimeOrTwiceFrom (lo m : ℕ) : Bool :=
  primesUpTo95.all (fun p ↦ decide (p < lo) || ((m != p) && (m != 2 * p)))

private lemma noPrimeOrTwiceFrom_iff {lo m : ℕ} (_hlo : 2 ≤ lo) (_hlo95 : lo ≤ 95) (hm : m ≤ 95) :
    noPrimeOrTwiceFrom lo m = true ↔
      ∀ p : ℕ, p.Prime → lo ≤ p → m ≠ p ∧ m ≠ 2 * p := by
  unfold noPrimeOrTwiceFrom
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  constructor
  · intro h p hp hge
    rcases le_or_gt p 95 with hp95 | hpgt
    · rcases h p ((mem_primesUpTo95_iff hp95).mpr hp) with hlt | hne
      · omega
      · exact hne
    · omega
  · intro h p hp_mem
    have hp_le : p ≤ 95 := by
      have hmax : ∀ q ∈ primesUpTo95, q ≤ 95 := by decide
      exact hmax p hp_mem
    rcases lt_or_ge p lo with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (h p ((mem_primesUpTo95_iff hp_le).mp hp_mem) hge)

private def checkLemma4_2Small (m : ℕ) : Bool :=
  (decide (2 * deltaFast m ≤ m + 4) == !((m ∈ primesUpTo95) && decide (3 ≤ m))) &&
  (decide (2 * deltaFast m = m + 4) ==
    (decide (m ∈ ([2, 4, 6, 8, 10, 14] : List ℕ)) ||
      (decide (m % 2 = 0 ∧ 22 ≤ m) && decide ((m / 2) ∈ primesUpTo95)))) &&
  (decide (2 * deltaFast m ≤ m + 3) == (decide (m ≠ 8) && noPrimeOrTwiceFrom 2 m)) &&
  (decide (2 * deltaFast m = m + 3) == decide (m = 1 ∨ m = 9)) &&
  (decide (2 * deltaFast m ≤ m + 2) ==
    (decide (m ≠ 1 ∧ m ≠ 8 ∧ m ≠ 9) && noPrimeOrTwiceFrom 2 m)) &&
  (decide (2 * deltaFast m = m + 2) == decide (m = 12)) &&
  (decide (2 * deltaFast m ≤ m + 1) ==
    (decide (m ≠ 1 ∧ m ≠ 8 ∧ m ≠ 9 ∧ m ≠ 12) && noPrimeOrTwiceFrom 2 m)) &&
  (decide (2 * deltaFast m = m + 1) == decide (m = 15)) &&
  (decide (2 * deltaFast m ≤ m) ==
    (decide (m ≠ 1 ∧ m ≠ 8 ∧ m ≠ 9 ∧ m ≠ 12 ∧ m ≠ 15) && noPrimeOrTwiceFrom 2 m)) &&
  (decide (2 * deltaFast m = m) == decide (m = 16 ∨ m = 18)) &&
  (decide (2 * deltaFast m + 1 ≤ m) ==
    (decide (20 ≤ m) && noPrimeOrTwiceFrom 11 m)) &&
  (decide (2 * deltaFast m + 1 = m) == decide (m = 21)) &&
  (decide (2 * deltaFast m + 2 ≤ m) ==
    (decide (20 ≤ m ∧ m ≠ 21) && noPrimeOrTwiceFrom 11 m)) &&
  (decide (2 * deltaFast m + 2 = m) == decide (m = 20)) &&
  (decide (2 * deltaFast m + 3 ≤ m) ==
    (decide (24 ≤ m) && noPrimeOrTwiceFrom 13 m)) &&
  (decide (2 * deltaFast m + 3 = m) == decide (m = 27)) &&
  (decide (2 * deltaFast m + 4 ≤ m) ==
    (decide (24 ≤ m ∧ m ≠ 27) && noPrimeOrTwiceFrom 13 m)) &&
  (decide (2 * deltaFast m + 4 = m) == decide (m = 24))

private lemma lemma4_2_small_table_1_48 :
    (List.range' 1 48).all checkLemma4_2Small = true := by
  decide

private lemma lemma4_2_small_table_49_95 :
    (List.range' 49 47).all checkLemma4_2Small = true := by
  decide

private lemma eq_iff_of_beq_true {a b : Bool} (h : (a == b) = true) :
    (a = true) ↔ (b = true) := by
  rw [beq_iff_eq.mp h]

private lemma lemma4_2_small_row {n : ℕ} (hn1 : 1 ≤ n) (hn95 : n ≤ 95) :
    ((2 * delta n ≤ n + 4) ↔ ¬ (n.Prime ∧ Odd n)) ∧
    ((2 * delta n = n + 4) ↔
      n ∈ ({2, 4, 6, 8, 10, 14} : Finset ℕ) ∨ ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ n = 2 * p) ∧
    ((2 * delta n ≤ n + 3) ↔ n ≠ 8 ∧ ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p) ∧
    ((2 * delta n = n + 3) ↔ n = 1 ∨ n = 9) ∧
    ((2 * delta n ≤ n + 2) ↔
      n ≠ 1 ∧ n ≠ 8 ∧ n ≠ 9 ∧ ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p) ∧
    ((2 * delta n = n + 2) ↔ n = 12) ∧
    ((2 * delta n ≤ n + 1) ↔
      n ≠ 1 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 12 ∧ ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p) ∧
    ((2 * delta n = n + 1) ↔ n = 15) ∧
    ((2 * delta n ≤ n) ↔
      n ≠ 1 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 12 ∧ n ≠ 15 ∧ ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p) ∧
    ((2 * delta n = n) ↔ n = 16 ∨ n = 18) ∧
    ((2 * delta n + 1 ≤ n) ↔
      20 ≤ n ∧ ∀ p : ℕ, p.Prime → 11 ≤ p → n ≠ p ∧ n ≠ 2 * p) ∧
    ((2 * delta n + 1 = n) ↔ n = 21) ∧
    ((2 * delta n + 2 ≤ n) ↔
      20 ≤ n ∧ n ≠ 21 ∧ ∀ p : ℕ, p.Prime → 11 ≤ p → n ≠ p ∧ n ≠ 2 * p) ∧
    ((2 * delta n + 2 = n) ↔ n = 20) ∧
    ((2 * delta n + 3 ≤ n) ↔
      24 ≤ n ∧ ∀ p : ℕ, p.Prime → 13 ≤ p → n ≠ p ∧ n ≠ 2 * p) ∧
    ((2 * delta n + 3 = n) ↔ n = 27) ∧
    ((2 * delta n + 4 ≤ n) ↔
      24 ≤ n ∧ n ≠ 27 ∧ ∀ p : ℕ, p.Prime → 13 ≤ p → n ≠ p ∧ n ≠ 2 * p) ∧
    ((2 * delta n + 4 = n) ↔ n = 24) := by
  obtain ⟨_, hd⟩ := eps_eq_epsFast_of_le_256 hn1 (by omega)
  rw [hd]
  have hrow : checkLemma4_2Small n = true := by
    rcases le_or_gt n 48 with h48 | h48
    · exact List.all_eq_true.mp lemma4_2_small_table_1_48 n
        (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
    · exact List.all_eq_true.mp lemma4_2_small_table_49_95 n
        (List.mem_range'.mpr ⟨n - 49, by omega, by omega⟩)
  unfold checkLemma4_2Small at hrow
  simp only [Bool.and_eq_true] at hrow
  rcases hrow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩,
    c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩, c17⟩, c18⟩
  have e1 := eq_iff_of_beq_true c1
  have e2 := eq_iff_of_beq_true c2
  have e3 := eq_iff_of_beq_true c3
  have e4 := eq_iff_of_beq_true c4
  have e5 := eq_iff_of_beq_true c5
  have e6 := eq_iff_of_beq_true c6
  have e7 := eq_iff_of_beq_true c7
  have e8 := eq_iff_of_beq_true c8
  have e9 := eq_iff_of_beq_true c9
  have e10 := eq_iff_of_beq_true c10
  have e11 := eq_iff_of_beq_true c11
  have e12 := eq_iff_of_beq_true c12
  have e13 := eq_iff_of_beq_true c13
  have e14 := eq_iff_of_beq_true c14
  have e15 := eq_iff_of_beq_true c15
  have e16 := eq_iff_of_beq_true c16
  have e17 := eq_iff_of_beq_true c17
  have e18 := eq_iff_of_beq_true c18
  simp only [decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_true, Bool.or_eq_true]
    at e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [decide_eq_true_eq, Bool.and_eq_true]
    at e10 e11 e12 e13 e14 e15 e16 e17 e18
  have hno2 := noPrimeOrTwiceFrom_iff (lo := 2) le_rfl (by norm_num) hn95
  have hno11 := noPrimeOrTwiceFrom_iff (lo := 11) (by norm_num) (by norm_num) hn95
  have hno13 := noPrimeOrTwiceFrom_iff (lo := 13) (by norm_num) (by norm_num) hn95
  refine ⟨?_, ?_, ?_, e4, ?_, e6, ?_, e8, ?_, e10, ?_, e12, ?_, e14, ?_, e16, ?_, e18⟩
  · rw [e1]
    constructor
    · rintro hfalse ⟨hp, hodd⟩
      have h3 : 3 ≤ n := by
        rcases hodd with ⟨k, rfl⟩
        have h2 := hp.two_le
        omega
      have hmem : n ∈ primesUpTo95 := (mem_primesUpTo95_iff hn95).mpr hp
      simp [hmem, h3] at hfalse
    · intro hnot
      by_contra htr
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at htr
      have hp : n.Prime := (mem_primesUpTo95_iff hn95).mp htr.1
      rcases hp.eq_two_or_odd' with rfl | hodd
      · omega
      · exact hnot ⟨hp, hodd⟩
  · rw [e2]
    constructor
    · rintro (hlist | ⟨⟨heven, h22⟩, hmem⟩)
      · refine Or.inl ?_
        simpa using hlist
      · exact Or.inr ⟨n / 2, (mem_primesUpTo95_iff (by omega)).mp hmem, by omega, by omega⟩
    · rintro (hfin | ⟨p, hp, hp11, rfl⟩)
      · refine Or.inl ?_
        simpa using hfin
      · refine Or.inr ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.mul_div_cancel_left p (by norm_num)]
        exact (mem_primesUpTo95_iff (by omega)).mpr hp
  · rw [e3, hno2]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun p hp ↦ h2 p hp hp.two_le⟩,
           fun ⟨h1, h2⟩ ↦ ⟨h1, fun p hp _ ↦ h2 p hp⟩⟩
  · rw [e5, hno2]
    exact ⟨fun ⟨⟨h1, h8, h9⟩, hp⟩ ↦ ⟨h1, h8, h9, fun p hpr ↦ hp p hpr hpr.two_le⟩,
           fun ⟨h1, h8, h9, hp⟩ ↦ ⟨⟨h1, h8, h9⟩, fun p hpr _ ↦ hp p hpr⟩⟩
  · rw [e7, hno2]
    exact ⟨fun ⟨⟨h1, h8, h9, h12⟩, hp⟩ ↦ ⟨h1, h8, h9, h12, fun p hpr ↦ hp p hpr hpr.two_le⟩,
           fun ⟨h1, h8, h9, h12, hp⟩ ↦ ⟨⟨h1, h8, h9, h12⟩, fun p hpr _ ↦ hp p hpr⟩⟩
  · rw [e9, hno2]
    exact ⟨fun ⟨⟨h1, h8, h9, h12, h15⟩, hp⟩ ↦
             ⟨h1, h8, h9, h12, h15, fun p hpr ↦ hp p hpr hpr.two_le⟩,
           fun ⟨h1, h8, h9, h12, h15, hp⟩ ↦
             ⟨⟨h1, h8, h9, h12, h15⟩, fun p hpr _ ↦ hp p hpr⟩⟩
  · rw [e11, hno11]
  · rw [e13, hno11]
    exact and_assoc
  · rw [e15, hno13]
  · rw [e17, hno13]
    exact and_assoc

/-- Lemma 4.2(i) (`main.tex:253`): `(delta n : ℝ) ≤ (n + 4) / 2` iff `n` is not an odd prime. -/
theorem lemma4_2_i {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) ≤ ((n : ℝ) + 4) / 2 ↔ ¬ (n.Prime ∧ Odd n) := by
  have hiff : ((delta n : ℝ) ≤ ((n : ℝ) + 4) / 2) ↔ 2 * delta n ≤ n + 4 := by
    simpa using real_le_half_add_iff (d := delta n) (n := n) (c := 4)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, _, _, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · have hodd : Odd n := by
        rcases hp.eq_two_or_odd' with rfl | ho
        · omega
        · exact ho
      exact ⟨fun h ↦ by omega, fun h ↦ absurd ⟨hp, hodd⟩ h⟩
    · refine ⟨fun _ ⟨_, hodd⟩ ↦ ?_, fun _ ↦ by omega⟩
      rcases hodd with ⟨k, hk⟩
      omega
    · exact ⟨fun _ ⟨hp, _⟩ ↦ (hno n hp).1 rfl, fun _ ↦ by omega⟩

/-- Lemma 4.2(ii) (`main.tex:254`): `(delta n : ℝ) = (n + 4) / 2` iff
`n ∈ {2, 4, 6, 8, 10, 14}` or `n = 2 * p` for a prime `p ≥ 11`. -/
theorem lemma4_2_ii {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = ((n : ℝ) + 4) / 2 ↔
      n ∈ ({2, 4, 6, 8, 10, 14} : Finset ℕ) ∨ ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ n = 2 * p := by
  have hiff : ((delta n : ℝ) = ((n : ℝ) + 4) / 2) ↔ 2 * delta n = n + 4 := by
    simpa using real_eq_half_add_iff (d := delta n) (n := n) (c := 4)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, hp, hp48, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · constructor
      · intro heq
        omega
      · rintro (hfin | ⟨p, _, _, rfl⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hfin
          omega
        · rcases hp.eq_two_or_odd' with h2eq | ⟨k, hk⟩
          · omega
          · omega
    · exact ⟨fun _ ↦ Or.inr ⟨p, hp, by omega, rfl⟩, fun _ ↦ hd⟩
    · constructor
      · intro heq
        omega
      · rintro (hfin | ⟨p, hp, _, rfl⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hfin
          omega
        · exact absurd rfl (hno p hp).2

/-- Lemma 4.2(iii) (`main.tex:255`): `(delta n : ℝ) ≤ (n + 3) / 2` iff `n ≠ 8` and
`n ≠ p, 2p` for every prime `p`. -/
theorem lemma4_2_iii {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) ≤ ((n : ℝ) + 3) / 2 ↔
      n ≠ 8 ∧ ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p := by
  have hiff : ((delta n : ℝ) ≤ ((n : ℝ) + 3) / 2) ↔ 2 * delta n ≤ n + 3 := by
    simpa using real_le_half_add_iff (d := delta n) (n := n) (c := 3)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, hp, _, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, ha⟩ ↦ absurd rfl (ha n hp).1⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, ha⟩ ↦ absurd rfl (ha p hp).2⟩
    · exact ⟨fun _ ↦ ⟨by omega, hno⟩, fun _ ↦ by omega⟩

/-- Lemma 4.2(iv) (`main.tex:256`): `(delta n : ℝ) = (n + 3) / 2` iff `n = 1` or `n = 9`. -/
theorem lemma4_2_iv {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = ((n : ℝ) + 3) / 2 ↔ n = 1 ∨ n = 9 := by
  have hiff : ((delta n : ℝ) = ((n : ℝ) + 3) / 2) ↔ 2 * delta n = n + 3 := by
    simpa using real_eq_half_add_iff (d := delta n) (n := n) (c := 3)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hlt⟩
    · omega
    · omega
    · omega

/-- Lemma 4.2(v) (`main.tex:257`, labeled `(b)` in TeX): `(delta n : ℝ) ≤ (n + 2) / 2` iff
`n ≠ 1, 8, 9, p, 2p` for every prime `p`. -/
theorem lemma4_2_v {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) ≤ ((n : ℝ) + 2) / 2 ↔
      n ≠ 1 ∧ n ≠ 8 ∧ n ≠ 9 ∧ ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p := by
  have hiff : ((delta n : ℝ) ≤ ((n : ℝ) + 2) / 2) ↔ 2 * delta n ≤ n + 2 := by
    simpa using real_le_half_add_iff (d := delta n) (n := n) (c := 2)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, hp, _, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, _, ha⟩ ↦ absurd rfl (ha n hp).1⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, _, ha⟩ ↦ absurd rfl (ha p hp).2⟩
    · exact ⟨fun _ ↦ ⟨by omega, by omega, by omega, hno⟩, fun _ ↦ by omega⟩

/-- Lemma 4.2(vi) (`main.tex:258`): `(delta n : ℝ) = (n + 2) / 2` iff `n = 12`. -/
theorem lemma4_2_vi {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = ((n : ℝ) + 2) / 2 ↔ n = 12 := by
  have hiff : ((delta n : ℝ) = ((n : ℝ) + 2) / 2) ↔ 2 * delta n = n + 2 := by
    simpa using real_eq_half_add_iff (d := delta n) (n := n) (c := 2)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hlt⟩
    · omega
    · omega
    · omega

/-- Lemma 4.2(vii) (`main.tex:259`): `(delta n : ℝ) ≤ (n + 1) / 2` iff
`n ≠ 1, 8, 9, 12, p, 2p` for every prime `p`. -/
theorem lemma4_2_vii {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) ≤ ((n : ℝ) + 1) / 2 ↔
      n ≠ 1 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 12 ∧ ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p := by
  have hiff : ((delta n : ℝ) ≤ ((n : ℝ) + 1) / 2) ↔ 2 * delta n ≤ n + 1 := by
    simpa using real_le_half_add_iff (d := delta n) (n := n) (c := 1)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, hp, _, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, _, _, ha⟩ ↦ absurd rfl (ha n hp).1⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, _, _, ha⟩ ↦ absurd rfl (ha p hp).2⟩
    · exact ⟨fun _ ↦ ⟨by omega, by omega, by omega, by omega, hno⟩, fun _ ↦ by omega⟩

/-- Lemma 4.2(viii) (`main.tex:260`): `(delta n : ℝ) = (n + 1) / 2` iff `n = 15`. -/
theorem lemma4_2_viii {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = ((n : ℝ) + 1) / 2 ↔ n = 15 := by
  have hiff : ((delta n : ℝ) = ((n : ℝ) + 1) / 2) ↔ 2 * delta n = n + 1 := by
    simpa using real_eq_half_add_iff (d := delta n) (n := n) (c := 1)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hlt⟩
    · omega
    · omega
    · omega

/-- Lemma 4.2(ix) (`main.tex:261`): `(delta n : ℝ) ≤ n / 2` iff
`n ≠ 1, 8, 9, 12, 15, p, 2p` for every prime `p`. -/
theorem lemma4_2_ix {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) ≤ (n : ℝ) / 2 ↔
      n ≠ 1 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 12 ∧ n ≠ 15 ∧ ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p := by
  have hiff : ((delta n : ℝ) ≤ (n : ℝ) / 2) ↔ 2 * delta n ≤ n := by
    simpa using real_le_half_add_iff (d := delta n) (n := n) (c := 0)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, hp, _, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, _, _, _, ha⟩ ↦ absurd rfl (ha n hp).1⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, _, _, _, ha⟩ ↦ absurd rfl (ha p hp).2⟩
    · exact ⟨fun _ ↦ ⟨by omega, by omega, by omega, by omega, by omega, hno⟩, fun _ ↦ by omega⟩

/-- Lemma 4.2(x) (`main.tex:262`): `(delta n : ℝ) = n / 2` iff `n = 16` or `n = 18`. -/
theorem lemma4_2_x {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = (n : ℝ) / 2 ↔ n = 16 ∨ n = 18 := by
  have hiff : ((delta n : ℝ) = (n : ℝ) / 2) ↔ 2 * delta n = n := by
    simpa using real_eq_half_add_iff (d := delta n) (n := n) (c := 0)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hlt⟩
    · omega
    · omega
    · omega

/-- Explicit counterexample witness at `n = 1` for the literal `\ne` typo in Lemma 4.2(xi)
(`main.tex:263`): `delta 1 = 2 ≠ (1 - 1) / 2`, yet `¬ (20 ≤ 1)`. -/
theorem lemma4_2_xi_counterexample :
    ∃ n : ℕ, 0 < n ∧ (delta n : ℝ) ≠ ((n : ℝ) - 1) / 2 ∧ ¬ (20 ≤ n) := by
  refine ⟨1, by norm_num, ?_, by omega⟩
  have hd1 : delta 1 = 2 := (delta_eq_add_one_iff (by norm_num)).mpr (Or.inl rfl)
  rw [hd1]
  norm_num

/-- Disproof of the literal `\ne` statement in Lemma 4.2(xi) (`main.tex:263`). -/
theorem lemma4_2_xi_literal_false :
    ¬ (∀ n : ℕ, 0 < n →
      (((delta n : ℝ) ≠ ((n : ℝ) - 1) / 2) ↔
        20 ≤ n ∧ ∀ p : ℕ, p.Prime → 11 ≤ p → n ≠ p ∧ n ≠ 2 * p)) := by
  intro h
  obtain ⟨n, hn, hne, hnot20⟩ := lemma4_2_xi_counterexample
  exact hnot20 ((h n hn).mp hne).1

/-- Repaired Lemma 4.2(xi) (`main.tex:263`, correcting `\ne` to `\le`):
`(delta n : ℝ) ≤ (n - 1) / 2` iff `20 ≤ n` and `n ≠ p, 2p` for every prime `p ≥ 11`. -/
theorem lemma4_2_xi {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) ≤ ((n : ℝ) - 1) / 2 ↔
      20 ≤ n ∧ ∀ p : ℕ, p.Prime → 11 ≤ p → n ≠ p ∧ n ≠ 2 * p := by
  have hiff : ((delta n : ℝ) ≤ ((n : ℝ) - 1) / 2) ↔ 2 * delta n + 1 ≤ n := by
    simpa using real_le_half_sub_iff (d := delta n) (n := n) (c := 1)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, hp, hp48, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, ha⟩ ↦ absurd rfl (ha n hp (by omega)).1⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, ha⟩ ↦ absurd rfl (ha p hp (by omega)).2⟩
    · exact ⟨fun _ ↦ ⟨by omega, fun p hp _ ↦ hno p hp⟩, fun _ ↦ by omega⟩

/-- Lemma 4.2(xii) (`main.tex:264`): `(delta n : ℝ) = (n - 1) / 2` iff `n = 21`. -/
theorem lemma4_2_xii {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = ((n : ℝ) - 1) / 2 ↔ n = 21 := by
  have hiff : ((delta n : ℝ) = ((n : ℝ) - 1) / 2) ↔ 2 * delta n + 1 = n := by
    simpa using real_eq_half_sub_iff (d := delta n) (n := n) (c := 1)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hlt⟩
    · omega
    · omega
    · omega

/-- Lemma 4.2(xiii) (`main.tex:265`): `(delta n : ℝ) ≤ (n - 2) / 2` iff
`20 ≤ n`, `n ≠ 21`, and `n ≠ p, 2p` for every prime `p ≥ 11`. -/
theorem lemma4_2_xiii {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) ≤ ((n : ℝ) - 2) / 2 ↔
      20 ≤ n ∧ n ≠ 21 ∧ ∀ p : ℕ, p.Prime → 11 ≤ p → n ≠ p ∧ n ≠ 2 * p := by
  have hiff : ((delta n : ℝ) ≤ ((n : ℝ) - 2) / 2) ↔ 2 * delta n + 2 ≤ n := by
    simpa using real_le_half_sub_iff (d := delta n) (n := n) (c := 2)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, hp, hp48, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, ha⟩ ↦ absurd rfl (ha n hp (by omega)).1⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, ha⟩ ↦ absurd rfl (ha p hp (by omega)).2⟩
    · exact ⟨fun _ ↦ ⟨by omega, by omega, fun p hp _ ↦ hno p hp⟩, fun _ ↦ by omega⟩

/-- Lemma 4.2(xiv) (`main.tex:266`): `(delta n : ℝ) = (n - 2) / 2` iff `n = 20`. -/
theorem lemma4_2_xiv {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = ((n : ℝ) - 2) / 2 ↔ n = 20 := by
  have hiff : ((delta n : ℝ) = ((n : ℝ) - 2) / 2) ↔ 2 * delta n + 2 = n := by
    simpa using real_eq_half_sub_iff (d := delta n) (n := n) (c := 2)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hlt⟩
    · omega
    · omega
    · omega

/-- Lemma 4.2(xv) (`main.tex:267`): `(delta n : ℝ) ≤ (n - 3) / 2` iff
`24 ≤ n` and `n ≠ p, 2p` for every prime `p ≥ 13`. -/
theorem lemma4_2_xv {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) ≤ ((n : ℝ) - 3) / 2 ↔
      24 ≤ n ∧ ∀ p : ℕ, p.Prime → 13 ≤ p → n ≠ p ∧ n ≠ 2 * p := by
  have hiff : ((delta n : ℝ) ≤ ((n : ℝ) - 3) / 2) ↔ 2 * delta n + 3 ≤ n := by
    simpa using real_le_half_sub_iff (d := delta n) (n := n) (c := 3)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, hp, hp48, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, ha⟩ ↦ absurd rfl (ha n hp (by omega)).1⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, ha⟩ ↦ absurd rfl (ha p hp (by omega)).2⟩
    · exact ⟨fun _ ↦ ⟨by omega, fun p hp _ ↦ hno p hp⟩, fun _ ↦ by omega⟩

/-- Lemma 4.2(xvi) (`main.tex:268`): `(delta n : ℝ) = (n - 3) / 2` iff `n = 27`. -/
theorem lemma4_2_xvi {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = ((n : ℝ) - 3) / 2 ↔ n = 27 := by
  have hiff : ((delta n : ℝ) = ((n : ℝ) - 3) / 2) ↔ 2 * delta n + 3 = n := by
    simpa using real_eq_half_sub_iff (d := delta n) (n := n) (c := 3)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hlt⟩
    · omega
    · omega
    · omega

/-- Lemma 4.2(xvii) (`main.tex:269`): `(delta n : ℝ) ≤ (n - 4) / 2` iff
`24 ≤ n`, `n ≠ 27`, and `n ≠ p, 2p` for every prime `p ≥ 13`. -/
theorem lemma4_2_xvii {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) ≤ ((n : ℝ) - 4) / 2 ↔
      24 ≤ n ∧ n ≠ 27 ∧ ∀ p : ℕ, p.Prime → 13 ≤ p → n ≠ p ∧ n ≠ 2 * p := by
  have hiff : ((delta n : ℝ) ≤ ((n : ℝ) - 4) / 2) ↔ 2 * delta n + 4 ≤ n := by
    simpa using real_le_half_sub_iff (d := delta n) (n := n) (c := 4)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases lemma4_2_gt_95 hgt with ⟨hp, hd⟩ | ⟨⟨p, hp, hp48, rfl⟩, hd⟩ | ⟨hno, hlt⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, ha⟩ ↦ absurd rfl (ha n hp (by omega)).1⟩
    · exact ⟨fun h ↦ by omega, fun ⟨_, _, ha⟩ ↦ absurd rfl (ha p hp (by omega)).2⟩
    · exact ⟨fun _ ↦ ⟨by omega, by omega, fun p hp _ ↦ hno p hp⟩, fun _ ↦ by omega⟩

/-- Lemma 4.2(xviii) (`main.tex:270`): `(delta n : ℝ) = (n - 4) / 2` iff `n = 24`. -/
theorem lemma4_2_xviii {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = ((n : ℝ) - 4) / 2 ↔ n = 24 := by
  have hiff : ((delta n : ℝ) = ((n : ℝ) - 4) / 2) ↔ 2 * delta n + 4 = n := by
    simpa using real_eq_half_sub_iff (d := delta n) (n := n) (c := 4)
  rw [hiff]
  rcases le_or_gt n 95 with hle | hgt
  · exact (lemma4_2_small_row hn hle).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · rcases lemma4_2_gt_95 hgt with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hlt⟩
    · omega
    · omega
    · omega

end Papers.arxiv_2503_14373
