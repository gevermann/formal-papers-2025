module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2504_00314.GreedyBounds
import Papers.arxiv_2504_00314.Recurrence

/-!
# Constructive Greedy Chung–Graham Expansion

This module formalizes the greedy algorithm and existence proof from Section 4.1 of Sungkon Chang,
*"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`).

For every positive even interval `d` and natural number `n`, we recursively construct
`greedySeq d n : ℕ →₀ ℕ`, prove that it satisfies `IsChungGraham d` and evaluates to `n`
against `fibStepSeq d`, and deduce existence of generalized Chung–Graham expansions.

## Main declarations

* `greedySeq`: constructive greedy Chung–Graham expansion sequence of `n` for interval `d`, with
  `greedySeq_def`, `greedySeq_zero`, `greedySeq_spec`, `isChungGraham_greedySeq`, and
  `evalSeq_greedySeq`.
* `exists_isChungGraham_evalSeq_eq`: existence of an expansion satisfying `IsChungGraham d` for
  every `n : ℕ`.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`):
  * Section 4.1 (`\label{eq:m}`, lines 429–478) — `greedySeq`, `greedySeq_spec`,
    `isChungGraham_greedySeq`, `evalSeq_greedySeq`, `exists_isChungGraham_evalSeq_eq`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2504_00314

private theorem two_le_of_pos_of_even {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) : 2 ≤ d := by
  rcases hd_even with ⟨k, rfl⟩
  omega

private theorem isChungGraham_single_zero {d n : ℕ} (hd : 2 ≤ d) (hn : n ≤ paramB d) :
    IsChungGraham d (Finsupp.single 0 n) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  rw [isChungGraham_iff]
  refine ⟨⟨by simp [hn], fun k hk ↦ ?_⟩, fun m hm1 hm _ ↦ ?_, fun k _ hk1 _ hk _ ↦ ?_⟩
  · rw [Finsupp.single_eq_of_ne (by omega)]
    exact Nat.zero_le _
  · rw [Finsupp.single_eq_of_ne (by omega)] at hm
    omega
  · rw [Finsupp.single_eq_of_ne (by omega)] at hk
    omega

private theorem isChungGraham_pair_one {d n' : ℕ} (hd : 2 ≤ d) (hn' : n' < paramB d) :
    IsChungGraham d (Finsupp.single 0 n' + Finsupp.single 1 (paramA d)) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  let ε : ℕ →₀ ℕ := Finsupp.single 0 n' + Finsupp.single 1 (paramA d)
  have happly : ∀ k, ε k = if k = 0 then n' else if k = 1 then paramA d else 0 := by
    intro k
    simp only [ε, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  change IsChungGraham d ε
  rw [isChungGraham_iff]
  refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun m hm1 hm _ ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
  · rw [happly 0]
    simp [hn'.le]
  · rw [happly k]
    split_ifs <;> omega
  · rw [happly 0]
    simp [hn']
  · rw [happly k] at hk
    rw [happly j] at hj
    split_ifs at hk <;> split_ifs at hj <;> omega

private theorem sum_Ico_single_apply_of_mem {a b k c : ℕ} (hk : a ≤ k) (hkb : k < b) :
    (∑ i ∈ Finset.Ico a b, Finsupp.single i c : ℕ →₀ ℕ) k = c := by
  rw [Finsupp.finsetSum_apply]
  have hmem : k ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨hk, hkb⟩
  rw [Finset.sum_eq_single k
    (fun i _ hik ↦ Finsupp.single_eq_of_ne (Ne.symm hik))
    (fun hnot ↦ absurd hmem hnot), Finsupp.single_eq_same]

private theorem sum_Ico_single_apply_of_not_mem {a b k c : ℕ} (hk : k < a ∨ b ≤ k) :
    (∑ i ∈ Finset.Ico a b, Finsupp.single i c : ℕ →₀ ℕ) k = 0 := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    exact Finsupp.single_eq_of_ne (by omega)

private theorem isChungGraham_full_tail {d rem l : ℕ} (hd : 2 ≤ d) (hl : 2 ≤ l)
    (hrem : rem < paramB d) :
    IsChungGraham d
      (Finsupp.single 0 rem +
        (∑ k ∈ Finset.Ico 1 l, Finsupp.single k (paramA d - 1)) +
        Finsupp.single l (paramA d)) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  let ε : ℕ →₀ ℕ :=
    Finsupp.single 0 rem + (∑ k ∈ Finset.Ico 1 l, Finsupp.single k (paramA d - 1)) +
      Finsupp.single l (paramA d)
  have happly : ∀ k, ε k =
      if k = 0 then rem else if k < l then paramA d - 1 else if k = l then paramA d else 0 := by
    intro k
    simp only [ε, Finsupp.add_apply]
    by_cases h0 : k = 0
    · subst h0
      rw [sum_Ico_single_apply_of_not_mem (Or.inl (by omega)), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by omega)]
      simp
    · by_cases hkl : k < l
      · rw [sum_Ico_single_apply_of_mem (by omega) hkl, Finsupp.single_eq_of_ne h0,
          Finsupp.single_eq_of_ne (by omega)]
        simp [h0, hkl]
      · rw [sum_Ico_single_apply_of_not_mem (Or.inr (Nat.le_of_not_lt hkl)),
          Finsupp.single_eq_of_ne h0]
        by_cases heql : k = l
        · subst heql
          simp [h0]
        · simp [h0, hkl, heql, Finsupp.single_eq_of_ne heql]
  change IsChungGraham d ε
  rw [isChungGraham_iff]
  refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun m hm1 hm _ ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
  · rw [happly 0]
    simp [hrem.le]
  · rw [happly k]
    split_ifs <;> omega
  · rw [happly 0]
    simp [hrem]
  · rw [happly k] at hk
    rw [happly j] at hj
    split_ifs at hk <;> split_ifs at hj <;> omega

private theorem isChungGraham_gap_tail {d : ℕ} (hd : 2 ≤ d) {ε' : ℕ →₀ ℕ}
    (hε' : IsChungGraham d ε') {idx b l : ℕ} (hidx1 : 1 ≤ idx) (hidxl : idx < l)
    (hord : seqOrd ε' ≤ idx) (hb : b ≤ paramA d - 2) :
    IsChungGraham d
      (ε' + Finsupp.single idx b +
        (∑ k ∈ Finset.Ico (idx + 1) l, Finsupp.single k (paramA d - 1)) +
        Finsupp.single l (paramA d)) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  let ε : ℕ →₀ ℕ :=
    ε' + Finsupp.single idx b +
      (∑ k ∈ Finset.Ico (idx + 1) l, Finsupp.single k (paramA d - 1)) +
      Finsupp.single l (paramA d)
  have happly : ∀ k, ε k =
      if k < idx then ε' k
      else if k = idx then b
      else if k < l then paramA d - 1
      else if k = l then paramA d
      else 0 := by
    intro k
    simp only [ε, Finsupp.add_apply]
    by_cases hlt : k < idx
    · rw [sum_Ico_single_apply_of_not_mem (Or.inl (by omega)),
        Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega)]
      simp [hlt]
    · have hε0 : ε' k = 0 := apply_eq_zero_of_seqOrd_le (hord.trans (Nat.le_of_not_lt hlt))
      by_cases heqi : k = idx
      · subst heqi
        rw [sum_Ico_single_apply_of_not_mem (Or.inl (by omega)),
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega), hε0]
        simp
      · by_cases hkl : k < l
        · rw [sum_Ico_single_apply_of_mem (by omega) hkl,
            Finsupp.single_eq_of_ne heqi, Finsupp.single_eq_of_ne (by omega), hε0]
          simp [hlt, heqi, hkl]
        · rw [sum_Ico_single_apply_of_not_mem (Or.inr (Nat.le_of_not_lt hkl)),
            Finsupp.single_eq_of_ne heqi, hε0]
          by_cases heql : k = l
          · subst heql
            simp [hlt, heqi]
          · simp [hlt, heqi, hkl, heql, Finsupp.single_eq_of_ne heql]
  change IsChungGraham d ε
  rw [isChungGraham_iff] at hε' ⊢
  refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun m hm1 hm hmid ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
  · rw [happly 0]
    simp only [show 0 < idx by omega, ↓reduceIte]
    exact hε'.1.1
  · rw [happly k]
    split_ifs
    · exact hε'.1.2 k hk
    · omega
    · omega
    · omega
    · exact Nat.zero_le _
  · rw [happly m] at hm
    split_ifs at hm with hmlt hmeq hml hmeql
    · rw [happly 0]
      simp only [show 0 < idx by omega, ↓reduceIte]
      refine hε'.2.1 m hm1 hm fun i hi1 him ↦ ?_
      have himid := hmid i hi1 him
      rw [happly i] at himid
      simpa only [show i < idx by omega, ↓reduceIte] using himid
    · omega
    · omega
    · have hidx_mid := hmid idx hidx1 (by omega)
      rw [happly idx] at hidx_mid
      simp only [lt_irrefl, ↓reduceIte] at hidx_mid
      omega
    · omega
  · rw [happly k] at hk
    rw [happly j] at hj
    split_ifs at hk with hklt hkeq hkl hkeql <;> split_ifs at hj with hjlt hjeq hjl hjeql <;>
      try omega
    · obtain ⟨c, hkc, hcj, hc⟩ := hε'.2.2 k j hk1 hkj hk hj
      refine ⟨c, hkc, hcj, ?_⟩
      rw [happly c]
      simpa only [show c < idx by omega, ↓reduceIte] using hc
    · refine ⟨idx, hklt, by omega, ?_⟩
      rw [happly idx]
      simpa only [lt_irrefl, ↓reduceIte] using hb

private noncomputable def greedyTailSum (d l t : ℕ) : ℕ :=
  (∑ k ∈ Finset.Ico (l - t) l, (paramA d - 1) * fibStepSeq d k) + paramA d * fibStepSeq d l

private theorem greedyTailSum_zero (d l : ℕ) :
    greedyTailSum d l 0 = paramA d * fibStepSeq d l := by
  simp [greedyTailSum]

private theorem greedyTailSum_succ {d l t : ℕ} (ht : t < l) :
    greedyTailSum d l (t + 1) =
      (paramA d - 1) * fibStepSeq d (l - t - 1) + greedyTailSum d l t := by
  simp only [greedyTailSum]
  have hsub : l - (t + 1) < l := by omega
  rw [Finset.sum_eq_sum_Ico_succ_bot hsub,
    show l - (t + 1) + 1 = l - t by omega,
    show l - (t + 1) = l - t - 1 by omega]
  ring

private theorem evalSeq_greedy_tail (d a b : ℕ) :
    evalSeq (fibStepSeq d) (∑ k ∈ Finset.Ico a b, Finsupp.single k (paramA d - 1)) =
      ∑ k ∈ Finset.Ico a b, (paramA d - 1) * fibStepSeq d k := by
  rw [evalSeq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evalSeq_single]

private theorem evalSeq_maximalSeq_eq_greedyTailSum {d l : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (hl : 2 ≤ l) :
    1 + evalSeq (fibStepSeq d) (maximalSeq d (l + 1)) =
      paramB d + greedyTailSum d l (l - 1) := by
  have hd2 : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hB2 : 2 ≤ paramB d := two_le_paramB hd2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [show m + 2 + 1 = (m + 1) + 2 by omega, maximalSeq_def d ((m + 1) + 2)]
  dsimp only
  simp only [evalSeq_add, evalSeq_single, fibStepSeq_zero, mul_one, evalSeq_greedy_tail]
  rw [greedyTailSum, show m + 2 - (m + 2 - 1) = 1 by omega, show m + 1 + 1 = m + 2 by omega]
  omega

/-- Constructive greedy Chung–Graham expansion sequence of `n` for positive even interval `d`
(returning `0` when `n = 0` or `¬ (0 < d ∧ Even d)`). -/
noncomputable def greedySeq (d n : ℕ) : ℕ →₀ ℕ :=
  if h : 0 < d ∧ Even d then
    if hn : n = 0 then 0
    else if hB : n ≤ paramB d then Finsupp.single 0 n
    else
      let l := maxFibStepIndex d n
      let a := n / fibStepSeq d l
      let n' := n - a * fibStepSeq d l
      if ha : a < paramA d then
        greedySeq d n' + Finsupp.single l a
      else if hl : l = 1 then
        Finsupp.single 0 n' + Finsupp.single 1 (paramA d)
      else
        let m := (l - 1).findGreatest
          (fun t ↦ (∑ k ∈ Finset.Ico (l - t) l, (paramA d - 1) * fibStepSeq d k) +
            paramA d * fibStepSeq d l ≤ n)
        if hm : m = l - 1 then
          Finsupp.single 0
              (n - ((∑ k ∈ Finset.Ico 1 l, (paramA d - 1) * fibStepSeq d k) +
                paramA d * fibStepSeq d l)) +
            (∑ k ∈ Finset.Ico 1 l, Finsupp.single k (paramA d - 1)) +
            Finsupp.single l (paramA d)
        else
          let idx := l - m - 1
          let rem1 := n - ((∑ k ∈ Finset.Ico (l - m) l, (paramA d - 1) * fibStepSeq d k) +
            paramA d * fibStepSeq d l)
          let b := rem1 / fibStepSeq d idx
          let rem2 := rem1 - b * fibStepSeq d idx
          greedySeq d rem2 + Finsupp.single idx b +
            (∑ k ∈ Finset.Ico (l - m) l, Finsupp.single k (paramA d - 1)) +
            Finsupp.single l (paramA d)
  else 0
termination_by n
decreasing_by
  · have hle : fibStepSeq d (maxFibStepIndex d n) ≤ n :=
      fibStepSeq_maxFibStepIndex_le (Nat.pos_of_ne_zero hn)
    have ha1 : 1 ≤ n / fibStepSeq d (maxFibStepIndex d n) :=
      Nat.div_pos hle (fibStepSeq_pos d _)
    have hmul_pos : 0 < (n / fibStepSeq d (maxFibStepIndex d n)) *
        fibStepSeq d (maxFibStepIndex d n) :=
      Nat.mul_pos ha1 (fibStepSeq_pos d _)
    have hmul_le : (n / fibStepSeq d (maxFibStepIndex d n)) *
        fibStepSeq d (maxFibStepIndex d n) ≤ n :=
      Nat.div_mul_le_self n _
    omega
  · have hd2 : 2 ≤ d := two_le_of_pos_of_even h.1 h.2
    have hA2 : 2 ≤ paramA d := two_le_paramA hd2
    have hts0 : greedyTailSum d (maxFibStepIndex d n) 0 ≤ n := by
      rw [greedyTailSum_zero]
      have ha_le : paramA d ≤ n / fibStepSeq d (maxFibStepIndex d n) := Nat.le_of_not_lt ha
      exact (Nat.mul_le_mul_right _ ha_le).trans (Nat.div_mul_le_self n _)
    have hts_m : greedyTailSum d (maxFibStepIndex d n)
        ((maxFibStepIndex d n - 1).findGreatest
          (fun t ↦ greedyTailSum d (maxFibStepIndex d n) t ≤ n)) ≤ n :=
      Nat.findGreatest_spec (P := fun t ↦ greedyTailSum d (maxFibStepIndex d n) t ≤ n)
        (Nat.zero_le _) hts0
    have hts_pos : 0 < greedyTailSum d (maxFibStepIndex d n)
        ((maxFibStepIndex d n - 1).findGreatest
          (fun t ↦ greedyTailSum d (maxFibStepIndex d n) t ≤ n)) := by
      rw [greedyTailSum]
      exact Nat.add_pos_right _ (Nat.mul_pos (by omega) (fibStepSeq_pos d _))
    dsimp only [greedyTailSum] at hts_m hts_pos
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (hts_pos.trans_le hts_m) hts_pos)

/-- Explicit recursive equation for `greedySeq`. -/
theorem greedySeq_def (d n : ℕ) :
    greedySeq d n =
      if 0 < d ∧ Even d then
        if n = 0 then 0
        else if n ≤ paramB d then Finsupp.single 0 n
        else
          let l := maxFibStepIndex d n
          let a := n / fibStepSeq d l
          let n' := n - a * fibStepSeq d l
          if a < paramA d then
            greedySeq d n' + Finsupp.single l a
          else if l = 1 then
            Finsupp.single 0 n' + Finsupp.single 1 (paramA d)
          else
            let m := (l - 1).findGreatest
              (fun t ↦ (∑ k ∈ Finset.Ico (l - t) l, (paramA d - 1) * fibStepSeq d k) +
                paramA d * fibStepSeq d l ≤ n)
            if m = l - 1 then
              Finsupp.single 0
                  (n - ((∑ k ∈ Finset.Ico 1 l, (paramA d - 1) * fibStepSeq d k) +
                    paramA d * fibStepSeq d l)) +
                (∑ k ∈ Finset.Ico 1 l, Finsupp.single k (paramA d - 1)) +
                Finsupp.single l (paramA d)
            else
              let idx := l - m - 1
              let rem1 := n - ((∑ k ∈ Finset.Ico (l - m) l, (paramA d - 1) * fibStepSeq d k) +
                paramA d * fibStepSeq d l)
              let b := rem1 / fibStepSeq d idx
              let rem2 := rem1 - b * fibStepSeq d idx
              greedySeq d rem2 + Finsupp.single idx b +
                (∑ k ∈ Finset.Ico (l - m) l, Finsupp.single k (paramA d - 1)) +
                Finsupp.single l (paramA d)
      else 0 := by
  rw [greedySeq]
  rfl

/-- Base case `greedySeq d 0 = 0`. -/
@[simp]
theorem greedySeq_zero (d : ℕ) : greedySeq d 0 = 0 := by
  rw [greedySeq_def]
  by_cases h : 0 < d ∧ Even d
  · simp [h]
  · simp [h]

private theorem greedySeq_spec_tail_step {d n l : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (hl2 : 2 ≤ l) (ha_eq : n / fibStepSeq d l = paramA d)
    (hlt_succ : n < fibStepSeq d (l + 1))
    (ih : ∀ m < n, IsChungGraham d (greedySeq d m) ∧ evalSeq (fibStepSeq d) (greedySeq d m) = m) :
    let m := (l - 1).findGreatest (fun t ↦ greedyTailSum d l t ≤ n)
    let tail : ℕ →₀ ℕ :=
      if m = l - 1 then
        Finsupp.single 0 (n - greedyTailSum d l (l - 1)) +
          (∑ k ∈ Finset.Ico 1 l, Finsupp.single k (paramA d - 1)) +
          Finsupp.single l (paramA d)
      else
        let idx := l - m - 1
        let rem1 := n - greedyTailSum d l m
        let b := rem1 / fibStepSeq d idx
        let rem2 := rem1 - b * fibStepSeq d idx
        greedySeq d rem2 + Finsupp.single idx b +
          (∑ k ∈ Finset.Ico (l - m) l, Finsupp.single k (paramA d - 1)) +
          Finsupp.single l (paramA d)
    IsChungGraham d tail ∧ evalSeq (fibStepSeq d) tail = n := by
  have hd2 : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hA2 : 2 ≤ paramA d := two_le_paramA hd2
  have hB2 : 2 ≤ paramB d := two_le_paramB hd2
  set m := (l - 1).findGreatest (fun t ↦ greedyTailSum d l t ≤ n)
  have hm_le : m ≤ l - 1 := Nat.findGreatest_le _
  have hts0 : greedyTailSum d l 0 ≤ n := by
    rw [greedyTailSum_zero, ← ha_eq]
    exact Nat.div_mul_le_self n _
  have hts_m : greedyTailSum d l m ≤ n :=
    Nat.findGreatest_spec (P := fun t ↦ greedyTailSum d l t ≤ n) (Nat.zero_le _) hts0
  by_cases hm : m = l - 1
  · simp only [show m = l - 1 from hm, ↓reduceIte]
    have hrem_lt : n - greedyTailSum d l (l - 1) < paramB d := by
      by_contra hge
      have hcarry := one_add_evalSeq_maximalSeq hd_pos hd_even (by omega : 1 ≤ l + 1)
      rw [evalSeq_maximalSeq_eq_greedyTailSum hd_pos hd_even hl2] at hcarry
      have hle_tail : greedyTailSum d l (l - 1) ≤ n := hm ▸ hts_m
      omega
    refine ⟨isChungGraham_full_tail hd2 hl2 hrem_lt, ?_⟩
    simp only [evalSeq_add, evalSeq_single, fibStepSeq_zero, mul_one, evalSeq_greedy_tail]
    have hle_tail : greedyTailSum d l (l - 1) ≤ n := hm ▸ hts_m
    have hts_eq : (∑ k ∈ Finset.Ico 1 l, (paramA d - 1) * fibStepSeq d k) +
        paramA d * fibStepSeq d l = greedyTailSum d l (l - 1) := by
      rw [greedyTailSum, show l - (l - 1) = 1 by omega]
    omega
  · simp only [show m ≠ l - 1 from hm, ↓reduceIte]
    have hm_lt : m < l - 1 := Nat.lt_of_le_of_ne hm_le hm
    have hnot_succ : ¬ greedyTailSum d l (m + 1) ≤ n := by
      intro hle_succ
      have hge := Nat.le_findGreatest (P := fun t ↦ greedyTailSum d l t ≤ n)
        (by omega : m + 1 ≤ l - 1) hle_succ
      omega
    have hlt_succ_m : n < greedyTailSum d l (m + 1) := Nat.lt_of_not_le hnot_succ
    rw [greedyTailSum_succ (by omega : m < l)] at hlt_succ_m
    set idx := l - m - 1
    set rem1 := n - greedyTailSum d l m
    set b := rem1 / fibStepSeq d idx
    set rem2 := rem1 - b * fibStepSeq d idx
    have hidx1 : 1 ≤ idx := by omega
    have hidxl : idx < l := by omega
    have hrem1_lt : rem1 < (paramA d - 1) * fibStepSeq d idx := by omega
    have hb_le : b ≤ paramA d - 2 := by
      by_contra hgt
      have hmul_le : (paramA d - 1) * fibStepSeq d idx ≤ b * fibStepSeq d idx :=
        Nat.mul_le_mul_right _ (by omega)
      have hdiv_le : b * fibStepSeq d idx ≤ rem1 := Nat.div_mul_le_self rem1 _
      omega
    have hrem2_add : b * fibStepSeq d idx + rem2 = rem1 := by
      have hdiv_le : b * fibStepSeq d idx ≤ rem1 := Nat.div_mul_le_self rem1 _
      omega
    have hrem2_lt_fib : rem2 < fibStepSeq d idx := by
      have hmod : rem2 = rem1 % fibStepSeq d idx := by
        have hdm := Nat.div_add_mod rem1 (fibStepSeq d idx)
        change fibStepSeq d idx * b + rem1 % fibStepSeq d idx = rem1 at hdm
        rw [mul_comm] at hdm
        omega
      rw [hmod]
      exact Nat.mod_lt rem1 (fibStepSeq_pos d idx)
    have hts_pos : 0 < greedyTailSum d l m := by
      rw [greedyTailSum]
      exact Nat.add_pos_right _ (Nat.mul_pos (by omega) (fibStepSeq_pos d l))
    have hrem2_lt_n : rem2 < n := by omega
    obtain ⟨hCG', heval'⟩ := ih rem2 hrem2_lt_n
    have hord : seqOrd (greedySeq d rem2) ≤ idx :=
      seqOrd_le_of_evalSeq_lt hd_pos hidx1 (heval'.symm ▸ hrem2_lt_fib)
    have hico : l - m = idx + 1 := by omega
    refine ⟨?_, ?_⟩
    · rw [hico]
      exact isChungGraham_gap_tail hd2 hCG' hidx1 hidxl hord hb_le
    · simp only [evalSeq_add, evalSeq_single, evalSeq_greedy_tail]
      have hts_eq : (∑ k ∈ Finset.Ico (l - m) l, (paramA d - 1) * fibStepSeq d k) +
          paramA d * fibStepSeq d l = greedyTailSum d l m := rfl
      rw [heval', add_assoc, hts_eq]
      omega

/-- Joint specification of `greedySeq`: for positive even `d` and all `n`, `greedySeq d n`
satisfies `IsChungGraham d` and evaluates to `n`. -/
theorem greedySeq_spec {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (n : ℕ) :
    IsChungGraham d (greedySeq d n) ∧ evalSeq (fibStepSeq d) (greedySeq d n) = n := by
  have hd2 : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hA2 : 2 ≤ paramA d := two_le_paramA hd2
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [greedySeq_def]
    simp only [hd_pos, hd_even, and_self, ↓reduceIte]
    by_cases hn : n = 0
    · subst hn
      simp [isChungGraham_zero hd2]
    · simp only [hn, ↓reduceIte]
      by_cases hB : n ≤ paramB d
      · simp only [hB, ↓reduceIte]
        exact ⟨isChungGraham_single_zero hd2 hB, by simp⟩
      · simp only [hB, ↓reduceIte]
        have hltB : paramB d < n := Nat.lt_of_not_le hB
        set l := maxFibStepIndex d n
        set a := n / fibStepSeq d l
        set n' := n - a * fibStepSeq d l
        have hl1 : 1 ≤ l := one_le_maxFibStepIndex_of_paramB_lt hltB
        have hle : fibStepSeq d l ≤ n := fibStepSeq_maxFibStepIndex_le (Nat.pos_of_ne_zero hn)
        have hlt_succ : n < fibStepSeq d (l + 1) :=
          lt_fibStepSeq_maxFibStepIndex_succ hd_pos (Nat.pos_of_ne_zero hn)
        have hlt_mul : n < (paramA d + 1) * fibStepSeq d l :=
          lt_paramA_add_one_mul_fibStepSeq_maxFibStepIndex hd_pos hd_even hltB
        have ha1 : 1 ≤ a := Nat.div_pos hle (fibStepSeq_pos d l)
        have ha_le : a ≤ paramA d := by
          by_contra hgt
          have hmul_le : (paramA d + 1) * fibStepSeq d l ≤ a * fibStepSeq d l :=
            Nat.mul_le_mul_right _ (by omega)
          have hadiv : a * fibStepSeq d l ≤ n := Nat.div_mul_le_self n _
          omega
        have hn'_add : a * fibStepSeq d l + n' = n := by
          have hadiv : a * fibStepSeq d l ≤ n := Nat.div_mul_le_self n _
          omega
        have hn'_lt_fib : n' < fibStepSeq d l := by
          have hmod : n' = n % fibStepSeq d l := by
            have hdm := Nat.div_add_mod n (fibStepSeq d l)
            change fibStepSeq d l * a + n % fibStepSeq d l = n at hdm
            rw [mul_comm] at hdm
            omega
          rw [hmod]
          exact Nat.mod_lt n (fibStepSeq_pos d l)
        have hn'_lt : n' < n := by
          have hpos : 0 < a * fibStepSeq d l := Nat.mul_pos ha1 (fibStepSeq_pos d l)
          omega
        by_cases ha : a < paramA d
        · simp only [show a < paramA d from ha, ↓reduceIte]
          obtain ⟨hCG', heval'⟩ := ih n' hn'_lt
          have hord : seqOrd (greedySeq d n') ≤ l :=
            seqOrd_le_of_evalSeq_lt hd_pos hl1 (heval'.symm ▸ hn'_lt_fib)
          change IsChungGraham d (greedySeq d n' + Finsupp.single l a) ∧
            evalSeq (fibStepSeq d) (greedySeq d n' + Finsupp.single l a) = n
          refine ⟨isChungGraham_add_single_of_le hd2 hCG' hord (by omega), ?_⟩
          rw [evalSeq_add, evalSeq_single, heval', add_comm, hn'_add]
        · simp only [show ¬ a < paramA d from ha, ↓reduceIte]
          have ha_eq : a = paramA d := by omega
          by_cases hl : l = 1
          · simp only [show l = 1 from hl, ↓reduceIte]
            have hn'B : n' < paramB d := by
              by_contra hge
              have hB2 : 2 ≤ paramB d := two_le_paramB hd2
              have h12 : 1 + evalSeq (fibStepSeq d) (maximalSeq d 2) = fibStepSeq d 2 :=
                one_add_evalSeq_maximalSeq hd_pos hd_even (by decide : 1 ≤ 2)
              rw [maximalSeq_two, evalSeq_add, evalSeq_single, evalSeq_single, fibStepSeq_zero,
                mul_one] at h12
              have hle2 : fibStepSeq d 2 ≤ n := by
                rw [← hn'_add, ha_eq, hl]
                omega
              rw [hl, show (1 : ℕ) + 1 = 2 by rfl] at hlt_succ
              omega
            change IsChungGraham d (Finsupp.single 0 n' + Finsupp.single 1 (paramA d)) ∧
              evalSeq (fibStepSeq d) (Finsupp.single 0 n' + Finsupp.single 1 (paramA d)) = n
            refine ⟨isChungGraham_pair_one hd2 hn'B, ?_⟩
            rw [evalSeq_add, evalSeq_single, evalSeq_single, fibStepSeq_zero, mul_one, ← hl,
              ← ha_eq, add_comm, hn'_add]
          · simp only [show l ≠ 1 from hl, ↓reduceIte]
            have htail := greedySeq_spec_tail_step hd_pos hd_even (by omega : 2 ≤ l)
              ha_eq hlt_succ ih
            dsimp only [greedyTailSum] at htail
            rwa [show l - (l - 1) = 1 by omega] at htail

/-- For positive even `d`, `greedySeq d n` satisfies `IsChungGraham d`. -/
theorem isChungGraham_greedySeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (n : ℕ) :
    IsChungGraham d (greedySeq d n) :=
  (greedySeq_spec hd_pos hd_even n).1

/-- For positive even `d`, `greedySeq d n` evaluates to `n` against `fibStepSeq d`. -/
theorem evalSeq_greedySeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (n : ℕ) :
    evalSeq (fibStepSeq d) (greedySeq d n) = n :=
  (greedySeq_spec hd_pos hd_even n).2

/-- Existence of a generalized Chung–Graham expansion for every `n : ℕ` when `d` is positive
and even. -/
theorem exists_isChungGraham_evalSeq_eq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (n : ℕ) :
    ∃ ε : ℕ →₀ ℕ, IsChungGraham d ε ∧ evalSeq (fibStepSeq d) ε = n :=
  ⟨greedySeq d n, isChungGraham_greedySeq hd_pos hd_even n, evalSeq_greedySeq hd_pos hd_even n⟩

end Papers.arxiv_2504_00314

end
