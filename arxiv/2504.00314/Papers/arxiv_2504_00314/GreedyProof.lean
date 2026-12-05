module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2504_00314.Classical
public import Papers.arxiv_2504_00314.GreedySeq
import Papers.arxiv_2504_00314.Recurrence
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Greedy Uniqueness, First Proof of Theorem 2.2, and Base-Sequence Uniqueness

This module formalizes Section 4.2, the first proof of Theorem 2.2, and the Section 2 uniqueness
of the increasing base sequence from Sungkon Chang, *"The Chung-Graham Expansion"*
(`arXiv:2504.00314v1`).

## Main declarations

* `evalSeq_lt_fibStepSeq_seqOrd`: strict bound `evalSeq (fibStepSeq d) ε < fibStepSeq d
  (seqOrd ε)` for every `IsChungGraham d ε`.
* `eq_of_isChungGraham_of_evalSeq_eq`: uniqueness of generalized Chung–Graham expansions.
* `existsUnique_chungGraham_greedy`, `existsUnique_chungGraham_greedy_nat`,
  `existsUnique_classicalChungGraham_greedy`, `literalRuleCG_not_unique_greedySeq`,
  `chungGrahamEquiv`, `greedySeq_evalSeq`: unique representation theorems and the canonical
  bijection with `ℕ`.
* `eq_fibStepSeq_of_monotone_unique`: direct proof that `fibStepSeq d` is the unique positive
  monotone base sequence for `IsChungGraham d`.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`):
  * Section 1 — `literalRuleCG_not_unique_greedySeq`.
  * Section 2 (increasing base-sequence uniqueness, lines 213–227) —
    `eq_fibStepSeq_of_monotone_unique`.
  * Section 4.2, Lemma 4.3 (`\label{lem:n<H}`, lines 488–525), `\label{eq:ep=delta}` (lines
    528–547), and Theorem 2.2 (`\label{thm:main}`, lines 202–210) —
    `evalSeq_lt_fibStepSeq_seqOrd`, `eq_of_isChungGraham_of_evalSeq_eq`,
    `existsUnique_chungGraham_greedy`, `existsUnique_chungGraham_greedy_nat`,
    `existsUnique_classicalChungGraham_greedy`, `chungGrahamEquiv`, `greedySeq_evalSeq`.
-/

public section

namespace Papers.arxiv_2504_00314

private theorem two_le_of_pos_of_even {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) : 2 ≤ d := by
  rcases hd_even with ⟨k, rfl⟩
  omega

private theorem evalSeq_lt_fibStepSeq_of_eq_paramA {d l : ℕ} (hd_pos : 0 < d)
    (hd_even : Even d) {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε)
    (hl1 : 1 ≤ l) (hord_eq : seqOrd ε = l + 1) (hεl : ε l = paramA d)
    (ih : ∀ m < l + 1, ∀ τ : ℕ →₀ ℕ, seqOrd τ ≤ m → IsChungGraham d τ →
      evalSeq (fibStepSeq d) τ < fibStepSeq d (seqOrd τ)) :
    evalSeq (fibStepSeq d) ε < fibStepSeq d (l + 1) := by
  have hd2 : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hA2 : 2 ≤ paramA d := two_le_paramA hd2
  have hB2 : 2 ≤ paramB d := two_le_paramB hd2
  have hε_iff := isChungGraham_iff.mp hε
  set m := (l - 1).findGreatest (fun t ↦ ∀ k, l - t ≤ k → k < l → ε k = paramA d - 1)
  have hm_le : m ≤ l - 1 := Nat.findGreatest_le _
  have hm_prop : ∀ k, l - m ≤ k → k < l → ε k = paramA d - 1 :=
    Nat.findGreatest_spec
      (P := fun t ↦ ∀ k, l - t ≤ k → k < l → ε k = paramA d - 1)
      (Nat.zero_le _) fun _ h1 h2 ↦ by omega
  by_cases hm : m = l - 1
  · have h0lt : ε 0 < paramB d :=
      hε_iff.2.1 l hl1 hεl fun k hk1 hkl ↦ hm_prop k (by omega) hkl
    have hmax_pred : maximalSeq d (l + 1) l = paramA d := by
      have h := maximalSeq_apply_pred_of_two_le (d := d) (by omega : 2 ≤ l + 1)
      rwa [Nat.add_sub_cancel] at h
    have hpt : ∀ k, ε k ≤ maximalSeq d (l + 1) k := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [maximalSeq_apply_zero_of_two_le (by omega : 2 ≤ l + 1)]
        omega
      · rcases lt_trichotomy k l with hkl | rfl | hkl
        · rw [maximalSeq_apply_of_one_le_lt hk1 (by omega : k < l + 1 - 1),
            hm_prop k (by omega) hkl]
        · rw [hmax_pred, hεl]
        · rw [apply_eq_zero_of_seqOrd_le (by omega : seqOrd ε ≤ k)]
          exact Nat.zero_le _
    exact (evalSeq_mono_of_le (fibStepSeq d) hpt).trans_lt
      (evalSeq_maximalSeq_lt hd_pos hd_even (by omega))
  · have hm_lt : m < l - 1 := Nat.lt_of_le_of_ne hm_le hm
    have hl2 : 2 ≤ l := by omega
    set idx := l - m - 1
    have hidx1 : 1 ≤ idx := by omega
    have hidxl : idx < l := by omega
    have hnot_succ : ¬ ∀ k, l - (m + 1) ≤ k → k < l → ε k = paramA d - 1 := by
      intro hsucc
      have hge := Nat.le_findGreatest
        (P := fun t ↦ ∀ k, l - t ≤ k → k < l → ε k = paramA d - 1)
        (by omega : m + 1 ≤ l - 1) hsucc
      omega
    push Not at hnot_succ
    obtain ⟨k₀, hk₀_ge, hk₀_lt, hk₀_ne⟩ := hnot_succ
    have hk₀_eq : k₀ = idx := by
      by_contra hne
      exact hk₀_ne (hm_prop k₀ (by omega) hk₀_lt)
    subst hk₀_eq
    have hidx_ne_A : ε idx ≠ paramA d := by
      intro hidx_A
      obtain ⟨c, hic, hcl, hc⟩ := hε_iff.2.2 idx l hidx1 hidxl hidx_A hεl
      have hc_eq := hm_prop c (by omega) hcl
      omega
    have hidx_le : ε idx ≤ paramA d - 2 := by
      have hle := hε.apply_le_paramA hidx1
      omega
    have hε' : IsChungGraham d (cutoffSeq ε idx) := isChungGraham_cutoffSeq hε idx
    have hord' : seqOrd (cutoffSeq ε idx) ≤ idx := seqOrd_cutoffSeq_le ε hidx1
    have hlt_fib : evalSeq (fibStepSeq d) (cutoffSeq ε idx) < fibStepSeq d idx :=
      (ih idx (by omega) (cutoffSeq ε idx) hord' hε').trans_le (fibStepSeq_mono d hord')
    have heval_eq : evalSeq (fibStepSeq d) ε =
        evalSeq (fibStepSeq d) (cutoffSeq ε idx) +
          ∑ k ∈ Finset.Ico idx (l + 1), ε k * fibStepSeq d k := by
      rw [evalSeq_eq_sum_range_seqOrd, hord_eq, evalSeq_cutoffSeq,
        ← Finset.sum_range_add_sum_Ico _ (by omega : idx ≤ l + 1)]
    have hico_split : ∑ k ∈ Finset.Ico idx (l + 1), ε k * fibStepSeq d k =
        ε idx * fibStepSeq d idx +
          (∑ k ∈ Finset.Ico (idx + 1) l, (paramA d - 1) * fibStepSeq d k) +
          paramA d * fibStepSeq d l := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : idx < l + 1),
        Finset.sum_Ico_succ_top (by omega : idx + 1 ≤ l), hεl, ← add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [hm_prop k (by omega) hk.2]
    have hlt_sum : evalSeq (fibStepSeq d) ε <
        (∑ k ∈ Finset.Ico idx l, (paramA d - 1) * fibStepSeq d k) +
          paramA d * fibStepSeq d l := by
      rw [heval_eq, hico_split, Finset.sum_eq_sum_Ico_succ_bot hidxl]
      have hmul : (ε idx + 1) * fibStepSeq d idx ≤ (paramA d - 1) * fibStepSeq d idx :=
        Nat.mul_le_mul_right _ (by omega)
      have h1 : evalSeq (fibStepSeq d) (cutoffSeq ε idx) +
          (ε idx * fibStepSeq d idx +
            ((∑ k ∈ Finset.Ico (idx + 1) l, (paramA d - 1) * fibStepSeq d k) +
              paramA d * fibStepSeq d l)) <
          (ε idx + 1) * fibStepSeq d idx +
            ((∑ k ∈ Finset.Ico (idx + 1) l, (paramA d - 1) * fibStepSeq d k) +
              paramA d * fibStepSeq d l) := by
        nlinarith
      omega
    have hsub_sum :
        (∑ k ∈ Finset.Ico idx l, (paramA d - 1) * fibStepSeq d k) ≤
          ∑ k ∈ Finset.Ico 1 l, (paramA d - 1) * fibStepSeq d k :=
      Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hidx1)
    have hmax_val : evalSeq (fibStepSeq d) (maximalSeq d (l + 1)) =
        (paramB d - 1) +
          ((∑ k ∈ Finset.Ico 1 l, (paramA d - 1) * fibStepSeq d k) +
            paramA d * fibStepSeq d l) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hl2
      rw [show r + 2 + 1 = (r + 1) + 2 by omega, maximalSeq_def d ((r + 1) + 2)]
      dsimp only
      simp only [evalSeq_add, evalSeq_single, fibStepSeq_zero, mul_one, evalSeq_sum,
        show r + 1 + 1 = r + 2 by omega]
      ring
    have hlt_max : evalSeq (fibStepSeq d) ε <
        evalSeq (fibStepSeq d) (maximalSeq d (l + 1)) := by
      omega
    exact hlt_max.trans (evalSeq_maximalSeq_lt hd_pos hd_even (by omega))

/-- Strict upper bound `evalSeq (fibStepSeq d) ε < fibStepSeq d (seqOrd ε)` for every
sequence `ε` satisfying `IsChungGraham d` when `d` is positive and even. -/
theorem evalSeq_lt_fibStepSeq_seqOrd {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) :
    evalSeq (fibStepSeq d) ε < fibStepSeq d (seqOrd ε) := by
  have hd2 : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hA2 : 2 ≤ paramA d := two_le_paramA hd2
  suffices h : ∀ N, ∀ ε : ℕ →₀ ℕ, seqOrd ε ≤ N → IsChungGraham d ε →
      evalSeq (fibStepSeq d) ε < fibStepSeq d (seqOrd ε) from
    h (seqOrd ε) ε le_rfl hε
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro ε hN hε
    rcases eq_or_lt_of_le (one_le_seqOrd ε) with hord1 | hord2
    · rw [← hord1, evalSeq_eq_sum_range_seqOrd, ← hord1, Finset.range_one, Finset.sum_singleton,
        fibStepSeq_zero, mul_one, fibStepSeq_one_eq_paramB_add_one]
      exact Nat.lt_succ_of_le hε.apply_zero_le
    · set l := seqOrd ε - 1
      have hl1 : 1 ≤ l := by omega
      have hord_eq : seqOrd ε = l + 1 := by omega
      have hle_A : ε l ≤ paramA d := hε.apply_le_paramA hl1
      rw [hord_eq]
      by_cases hla : ε l ≤ paramA d - 1
      · have hε' : IsChungGraham d (cutoffSeq ε l) := isChungGraham_cutoffSeq hε l
        have hord' : seqOrd (cutoffSeq ε l) ≤ l := seqOrd_cutoffSeq_le ε hl1
        have hlt_fib : evalSeq (fibStepSeq d) (cutoffSeq ε l) < fibStepSeq d l :=
          (ih l (by omega) (cutoffSeq ε l) hord' hε').trans_le (fibStepSeq_mono d hord')
        have heval_split : evalSeq (fibStepSeq d) ε =
            evalSeq (fibStepSeq d) (cutoffSeq ε l) + ε l * fibStepSeq d l := by
          rw [evalSeq_eq_sum_range_seqOrd, hord_eq, Finset.sum_range_succ, evalSeq_cutoffSeq]
        have hlt_mul : evalSeq (fibStepSeq d) ε < paramA d * fibStepSeq d l := by
          have hmul : (ε l + 1) * fibStepSeq d l ≤ paramA d * fibStepSeq d l :=
            Nat.mul_le_mul_right _ (by omega)
          have h1 : evalSeq (fibStepSeq d) ε < fibStepSeq d l + ε l * fibStepSeq d l := by
            omega
          calc
            evalSeq (fibStepSeq d) ε < fibStepSeq d l + ε l * fibStepSeq d l := h1
            _ = (ε l + 1) * fibStepSeq d l := by ring
            _ ≤ paramA d * fibStepSeq d l := hmul
        have hmax_pred : maximalSeq d (l + 1) l = paramA d := by
          have h := maximalSeq_apply_pred_of_two_le (d := d) (by omega : 2 ≤ l + 1)
          rwa [Nat.add_sub_cancel] at h
        have hmax_le : paramA d * fibStepSeq d l ≤
            evalSeq (fibStepSeq d) (maximalSeq d (l + 1)) := by
          rw [← hmax_pred]
          exact apply_mul_le_evalSeq (fibStepSeq d) (maximalSeq d (l + 1)) l
        exact hlt_mul.trans (hmax_le.trans_lt (evalSeq_maximalSeq_lt hd_pos hd_even (by omega)))
      · have hεl : ε l = paramA d := by omega
        exact evalSeq_lt_fibStepSeq_of_eq_paramA hd_pos hd_even hε hl1 hord_eq hεl
          fun m hm ↦ ih m (by omega)

private theorem eq_of_isChungGraham_aux {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε δ : ℕ →₀ ℕ} (hε : IsChungGraham d ε)
    (heval : evalSeq (fibStepSeq d) ε = evalSeq (fibStepSeq d) δ)
    {q : ℕ} (hlt : ε q < δ q) (htail : ∀ k, q < k → ε k = δ k) : False := by
  have hM : q + 1 ≤ max (seqOrd ε) (seqOrd δ) := by
    by_contra hltM
    have hgeM : max (seqOrd ε) (seqOrd δ) ≤ q := Nat.le_of_not_lt hltM
    have hε0 : ε q = 0 := apply_eq_zero_of_seqOrd_le ((le_max_left _ _).trans hgeM)
    have hδ0 : δ q = 0 := apply_eq_zero_of_seqOrd_le ((le_max_right _ _).trans hgeM)
    omega
  let M := max (seqOrd ε) (seqOrd δ)
  have hε_eq : evalSeq (fibStepSeq d) ε =
      evalSeq (fibStepSeq d) (cutoffSeq ε q) + ε q * fibStepSeq d q +
        ∑ k ∈ Finset.Ico (q + 1) M, ε k * fibStepSeq d k := by
    rw [evalSeq_eq_sum_range (fibStepSeq d)
        (fun k hk ↦ apply_eq_zero_of_seqOrd_le ((le_max_left (seqOrd ε) (seqOrd δ)).trans hk)),
      ← Finset.sum_range_add_sum_Ico _ hM, Finset.sum_range_succ, evalSeq_cutoffSeq]
  have hδ_eq : evalSeq (fibStepSeq d) δ =
      evalSeq (fibStepSeq d) (cutoffSeq δ q) + δ q * fibStepSeq d q +
        ∑ k ∈ Finset.Ico (q + 1) M, δ k * fibStepSeq d k := by
    rw [evalSeq_eq_sum_range (fibStepSeq d)
        (fun k hk ↦ apply_eq_zero_of_seqOrd_le ((le_max_right (seqOrd ε) (seqOrd δ)).trans hk)),
      ← Finset.sum_range_add_sum_Ico _ hM, Finset.sum_range_succ, evalSeq_cutoffSeq]
  have htail_sum :
      ∑ k ∈ Finset.Ico (q + 1) M, ε k * fibStepSeq d k =
        ∑ k ∈ Finset.Ico (q + 1) M, δ k * fibStepSeq d k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [htail k hk.1]
  have hcut_eq : evalSeq (fibStepSeq d) (cutoffSeq ε q) + ε q * fibStepSeq d q =
      evalSeq (fibStepSeq d) (cutoffSeq δ q) + δ q * fibStepSeq d q := by
    omega
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · have h0ε : evalSeq (fibStepSeq d) (cutoffSeq ε 0) = 0 := by
      rw [evalSeq_cutoffSeq, Finset.range_zero, Finset.sum_empty]
    have h0δ : evalSeq (fibStepSeq d) (cutoffSeq δ 0) = 0 := by
      rw [evalSeq_cutoffSeq, Finset.range_zero, Finset.sum_empty]
    rw [h0ε, h0δ, zero_add, zero_add, fibStepSeq_zero, mul_one, mul_one] at hcut_eq
    omega
  · have hle_fib : fibStepSeq d q ≤ evalSeq (fibStepSeq d) (cutoffSeq ε q) := by
      have h1 : fibStepSeq d q ≤ (δ q - ε q) * fibStepSeq d q :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h2 : (δ q - ε q) * fibStepSeq d q + ε q * fibStepSeq d q = δ q * fibStepSeq d q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
      omega
    have hlt_fib : evalSeq (fibStepSeq d) (cutoffSeq ε q) < fibStepSeq d q :=
      (evalSeq_lt_fibStepSeq_seqOrd hd_pos hd_even (isChungGraham_cutoffSeq hε q)).trans_le
        (fibStepSeq_mono d (seqOrd_cutoffSeq_le ε hq1))
    omega

/-- Uniqueness of generalized Chung–Graham expansions: if `ε` and `δ` satisfy `IsChungGraham d`
for positive even `d` and have equal evaluations against `fibStepSeq d`, then `ε = δ`. -/
theorem eq_of_isChungGraham_of_evalSeq_eq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε δ : ℕ →₀ ℕ} (hε : IsChungGraham d ε) (hδ : IsChungGraham d δ)
    (heq : evalSeq (fibStepSeq d) ε = evalSeq (fibStepSeq d) δ) : ε = δ := by
  classical
  by_contra hne
  let M := max (seqOrd ε) (seqOrd δ)
  let S : Finset ℕ := (Finset.range M).filter (fun k ↦ ε k ≠ δ k)
  have hS : S.Nonempty := by
    have hex : ∃ k, ε k ≠ δ k := by
      by_contra hall
      push Not at hall
      exact hne (Finsupp.ext hall)
    obtain ⟨k, hk⟩ := hex
    have hkM : k < M := by
      by_contra hge
      have hgeM : M ≤ k := Nat.le_of_not_lt hge
      have hε0 : ε k = 0 := apply_eq_zero_of_seqOrd_le ((le_max_left _ _).trans hgeM)
      have hδ0 : δ k = 0 := apply_eq_zero_of_seqOrd_le ((le_max_right _ _).trans hgeM)
      exact hk (hε0.trans hδ0.symm)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkM, hk⟩⟩
  let q := S.max' hS
  have hqS := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hq_ne : ε q ≠ δ q := hqS.2
  have htail : ∀ k, q < k → ε k = δ k := by
    intro k hqk
    by_contra hk_ne
    by_cases hkM : k < M
    · have hle_q := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkM, hk_ne⟩)
      omega
    · have hgeM : M ≤ k := Nat.le_of_not_lt hkM
      have hε0 : ε k = 0 := apply_eq_zero_of_seqOrd_le ((le_max_left _ _).trans hgeM)
      have hδ0 : δ k = 0 := apply_eq_zero_of_seqOrd_le ((le_max_right _ _).trans hgeM)
      exact hk_ne (hε0.trans hδ0.symm)
  rcases lt_trichotomy (ε q) (δ q) with hlt | heq_q | hgt
  · exact eq_of_isChungGraham_aux hd_pos hd_even hε heq hlt htail
  · exact hq_ne heq_q
  · exact eq_of_isChungGraham_aux hd_pos hd_even hδ heq.symm hgt fun k hk ↦ (htail k hk).symm

/-- For positive even `d`, every positive integer `n` has a unique expansion `ε` satisfying
`IsChungGraham d ε` and `evalSeq (fibStepSeq d) ε = n`. -/
theorem existsUnique_chungGraham_greedy {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {n : ℕ} (hn : 0 < n) :
    ∃! ε : ℕ →₀ ℕ, IsChungGraham d ε ∧ evalSeq (fibStepSeq d) ε = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨greedySeq d (m + 1),
    ⟨isChungGraham_greedySeq hd_pos hd_even (m + 1), evalSeq_greedySeq hd_pos hd_even (m + 1)⟩,
    fun _ ⟨hε, heval⟩ ↦
      eq_of_isChungGraham_of_evalSeq_eq hd_pos hd_even hε
        (isChungGraham_greedySeq hd_pos hd_even (m + 1))
        (heval.trans (evalSeq_greedySeq hd_pos hd_even (m + 1)).symm)⟩

/-- For positive even `d`, every natural number `n : ℕ` has a unique expansion `ε` satisfying
`IsChungGraham d ε` and `evalSeq (fibStepSeq d) ε = n`. -/
theorem existsUnique_chungGraham_greedy_nat {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (n : ℕ) :
    ∃! ε : ℕ →₀ ℕ, IsChungGraham d ε ∧ evalSeq (fibStepSeq d) ε = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, ⟨isChungGraham_zero (two_le_of_pos_of_even hd_pos hd_even), evalSeq_zero _⟩,
      fun _ ⟨_, heval⟩ ↦ (evalSeq_eq_zero_iff (fibStepSeq_pos d)).mp heval⟩
  · exact existsUnique_chungGraham_greedy hd_pos hd_even hn

/-- Classical Chung–Graham unique expansion theorem (`d = 2`) proved via the greedy algorithm. -/
theorem existsUnique_classicalChungGraham_greedy {n : ℕ} (hn : 0 < n) :
    ∃! ε : ℕ →₀ ℕ, IsClassicalChungGraham ε ∧ evalSeq (fibStepSeq 2) ε = n := by
  simpa only [isClassicalChungGraham_iff_isChungGraham_two] using
    existsUnique_chungGraham_greedy (by decide) ⟨1, rfl⟩ hn

/-- Non-uniqueness counterexample for the literal wording `IsLiteralRuleCG` instantiated on the
greedy sequence family `greedySeq 2`. -/
theorem literalRuleCG_not_unique_greedySeq :
    ∃ ε₁ ε₂ : ℕ →₀ ℕ, ε₁ ≠ ε₂ ∧
      IsLiteralRuleCG (greedySeq 2) ε₁ ∧ IsLiteralRuleCG (greedySeq 2) ε₂ ∧
      evalSeq (fibStepSeq 2) ε₁ = 21 ∧ evalSeq (fibStepSeq 2) ε₂ = 21 :=
  literalRuleCG_not_unique (greedySeq 2) fun m _ ↦
    evalSeq_greedySeq (by decide) ⟨1, rfl⟩ m

/-- Canonical equivalence between `ℕ` and `{ε : ℕ →₀ ℕ // IsChungGraham d ε}` for positive
even `d`, mapping `n` to `greedySeq d n` and `ε` to `evalSeq (fibStepSeq d) ε`. -/
@[expose] noncomputable def chungGrahamEquiv {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) :
    ℕ ≃ {ε : ℕ →₀ ℕ // IsChungGraham d ε} where
  toFun n := ⟨greedySeq d n, isChungGraham_greedySeq hd_pos hd_even n⟩
  invFun ε := evalSeq (fibStepSeq d) ε.1
  left_inv n := evalSeq_greedySeq hd_pos hd_even n
  right_inv ε := Subtype.ext
    (eq_of_isChungGraham_of_evalSeq_eq hd_pos hd_even
      (isChungGraham_greedySeq hd_pos hd_even (evalSeq (fibStepSeq d) ε.1))
      ε.2 (evalSeq_greedySeq hd_pos hd_even _))

/-- Evaluation of the forward map of `chungGrahamEquiv`. -/
@[simp]
theorem chungGrahamEquiv_apply {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (n : ℕ) :
    (chungGrahamEquiv hd_pos hd_even n : ℕ →₀ ℕ) = greedySeq d n := by
  rfl

/-- Evaluation of the inverse map of `chungGrahamEquiv`. -/
@[simp]
theorem chungGrahamEquiv_symm_apply {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    (ε : {ε : ℕ →₀ ℕ // IsChungGraham d ε}) :
    (chungGrahamEquiv hd_pos hd_even).symm ε = evalSeq (fibStepSeq d) ε.1 := by
  rfl

/-- Applying `greedySeq d` to the evaluation of any `IsChungGraham d` sequence recovers it. -/
theorem greedySeq_evalSeq {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) :
    greedySeq d (evalSeq (fibStepSeq d) ε) = ε :=
  eq_of_isChungGraham_of_evalSeq_eq hd_pos hd_even
    (isChungGraham_greedySeq hd_pos hd_even _) hε (evalSeq_greedySeq hd_pos hd_even _)

/-- Uniqueness of the increasing base sequence for `IsChungGraham d`: for positive even `d`, if
`G : ℕ → ℕ` is a positive monotone sequence under which every positive integer has a unique
expansion satisfying `IsChungGraham d`, then `G = fibStepSeq d`. -/
theorem eq_fibStepSeq_of_monotone_unique {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d)
    {G : ℕ → ℕ} (hG_pos : ∀ k, 0 < G k) (hG_mono : Monotone G)
    (huniq : ∀ n, 1 ≤ n → ∃! ε : ℕ →₀ ℕ, IsChungGraham d ε ∧ evalSeq G ε = n) :
    G = fibStepSeq d := by
  have hd : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hisSingle : ∀ k, IsChungGraham d (Finsupp.single k 1) := by
    intro k
    have hA2 : 2 ≤ paramA d := two_le_paramA hd
    have hB2 : 2 ≤ paramB d := two_le_paramB hd
    rw [isChungGraham_iff]
    refine ⟨⟨?_, fun i _ ↦ ?_⟩, fun m _ hm _ ↦ ?_, fun i j _ _ hi _ ↦ ?_⟩
    · simp only [Finsupp.single_apply]
      split_ifs <;> omega
    · simp only [Finsupp.single_apply]
      split_ifs <;> omega
    · simp only [Finsupp.single_apply] at hm
      split_ifs at hm <;> omega
    · simp only [Finsupp.single_apply] at hi
      split_ifs at hi <;> omega
  have heval_eq_of_lt : ∀ {k : ℕ}, (∀ j < k, G j = fibStepSeq d j) → ∀ {ε : ℕ →₀ ℕ},
      seqOrd ε ≤ k → evalSeq G ε = evalSeq (fibStepSeq d) ε := by
    intro k ih ε hord
    rw [evalSeq_eq_sum_range_seqOrd, evalSeq_eq_sum_range_seqOrd]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [ih j (hj.trans_le hord)]
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hG0_ge : 1 ≤ G 0 := hG_pos 0
      obtain ⟨δ, ⟨_, hδ_eval⟩, _⟩ := huniq 1 le_rfl
      have hδ_ne : δ ≠ 0 := by
        intro h0
        rw [h0, evalSeq_zero] at hδ_eval
        omega
      let j := seqOrd δ - 1
      have hj_pos : 1 ≤ δ j := Nat.pos_of_ne_zero (apply_seqOrd_sub_one_ne_zero hδ_ne)
      have hle1 : G 0 ≤ G j := hG_mono (Nat.zero_le j)
      have hle2 : G j ≤ δ j * G j := Nat.le_mul_of_pos_left _ hj_pos
      have hle3 : δ j * G j ≤ evalSeq G δ := apply_mul_le_evalSeq G δ j
      rw [fibStepSeq_zero]
      omega
    · have hG_le : G k ≤ fibStepSeq d k := by
        obtain ⟨δ, ⟨hδ_cg, hδ_eval⟩, _⟩ := huniq (fibStepSeq d k) (fibStepSeq_pos d k)
        have hk_lt_ord : k < seqOrd δ := by
          by_contra hnot
          have hord : seqOrd δ ≤ k := Nat.le_of_not_lt hnot
          have heq_eval := heval_eq_of_lt ih hord
          have hlt := (evalSeq_lt_fibStepSeq_seqOrd hd_pos hd_even hδ_cg).trans_le
            (fibStepSeq_mono d hord)
          omega
        have hj_pos : 1 ≤ δ (seqOrd δ - 1) := by
          have hne : δ ≠ 0 := by
            intro h0
            rw [h0, evalSeq_zero] at hδ_eval
            have := fibStepSeq_pos d k
            omega
          exact Nat.pos_of_ne_zero (apply_seqOrd_sub_one_ne_zero hne)
        have hle1 : G k ≤ G (seqOrd δ - 1) := hG_mono (by omega)
        have hle2 : G (seqOrd δ - 1) ≤ δ (seqOrd δ - 1) * G (seqOrd δ - 1) :=
          Nat.le_mul_of_pos_left _ hj_pos
        have hle3 : δ (seqOrd δ - 1) * G (seqOrd δ - 1) ≤ evalSeq G δ :=
          apply_mul_le_evalSeq G δ (seqOrd δ - 1)
        omega
      have hG_ge : fibStepSeq d k ≤ G k := by
        by_contra hnot
        have hlt : G k < fibStepSeq d k := Nat.lt_of_not_le hnot
        let ε := greedySeq d (G k)
        have hε_cg : IsChungGraham d ε := isChungGraham_greedySeq hd_pos hd_even (G k)
        have hε_eval : evalSeq (fibStepSeq d) ε = G k := evalSeq_greedySeq hd_pos hd_even (G k)
        have hord : seqOrd ε ≤ k := seqOrd_le_of_evalSeq_lt hd_pos hk_pos (hε_eval.symm ▸ hlt)
        have hε_G : evalSeq G ε = G k := (heval_eq_of_lt ih hord).trans hε_eval
        have hs_G : evalSeq G (Finsupp.single k 1) = G k := by simp
        obtain ⟨_, _, h_only⟩ := huniq (G k) (hG_pos k)
        have h1 := h_only ε ⟨hε_cg, hε_G⟩
        have h2 := h_only (Finsupp.single k 1) ⟨hisSingle k, hs_G⟩
        have heq_seq : ε = Finsupp.single k 1 := h1.trans h2.symm
        have hzero : ε k = 0 := apply_eq_zero_of_seqOrd_le hord
        have hone := congrArg (fun f : ℕ →₀ ℕ ↦ f k) heq_seq
        simp [hzero] at hone
      exact le_antisymm hG_le hG_ge

end Papers.arxiv_2504_00314

end
