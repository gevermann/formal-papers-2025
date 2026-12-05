module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2504_00314.Defs
import Papers.arxiv_2504_00314.Recurrence
import Mathlib.Tactic.Linarith

/-!
# Prefix Cut-Off, Appending, and Maximal Base Indices

This module formalizes Lemmas 4.1 and 4.2 of Section 4 of Sungkon Chang,
*"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`).

We establish closure of the generalized Chung–Graham rule `IsChungGraham d` under prefix
truncation (`cutoffSeq`) and appending bounded entries (`appendSeq`), together with properties
of the maximal `0`-based index `maxFibStepIndex d n` satisfying `fibStepSeq d l ≤ n`.

## Main declarations

* `cutoffSeq`: prefix truncation `ε.filter (· < m)` with `cutoffSeq_def`, `cutoffSeq_apply`,
  `cutoffSeq_apply_lt`, `cutoffSeq_apply_ge`, `evalSeq_cutoffSeq`, `seqOrd_cutoffSeq_le`,
  `seqOrd_cutoffSeq_le_seqOrd`, and `isChungGraham_cutoffSeq`.
* `appendSeq`: appending a coefficient at index `seqOrd ε` with `appendSeq_def`,
  `appendSeq_apply`, `seqOrd_appendSeq`, `evalSeq_appendSeq`, `isChungGraham_add_single_of_le`,
  and `isChungGraham_appendSeq`.
* `maxFibStepIndex`: maximal index `l` with `fibStepSeq d l ≤ n`, with `maxFibStepIndex_def`,
  `le_maxFibStepIndex_of_fibStepSeq_le`, `fibStepSeq_maxFibStepIndex_le`,
  `lt_fibStepSeq_maxFibStepIndex_succ`, `one_le_maxFibStepIndex_of_paramB_lt`,
  `lt_paramA_add_one_mul_fibStepSeq_maxFibStepIndex`, and `exists_max_fibStepSeq_le`.
* `seqOrd_le_of_evalSeq_lt`: order bound from `evalSeq (fibStepSeq d) ε < fibStepSeq d k`.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`), Section 4:
  * Lemma 4.1 (`\label{lem:cut-off}`, lines 393–406) — `cutoffSeq`, `seqOrd_cutoffSeq_le`,
    `isChungGraham_cutoffSeq`, `appendSeq`, `isChungGraham_add_single_of_le`,
    `isChungGraham_appendSeq`.
  * Section 4.1, Lemma 4.2 (`\label{lem:max-a}`, lines 411–422) — `maxFibStepIndex`,
    `fibStepSeq_maxFibStepIndex_le`, `lt_fibStepSeq_maxFibStepIndex_succ`,
    `one_le_maxFibStepIndex_of_paramB_lt`, `lt_paramA_add_one_mul_fibStepSeq_maxFibStepIndex`,
    `exists_max_fibStepSeq_le`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2504_00314

private theorem two_le_of_pos_of_even {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) : 2 ≤ d := by
  rcases hd_even with ⟨k, rfl⟩
  omega

/-! ### Prefix cut-off and appending -/

/-- Prefix cut-off of a coefficient sequence `ε` to `0`-based indices strictly below `m`. -/
def cutoffSeq (ε : ℕ →₀ ℕ) (m : ℕ) : ℕ →₀ ℕ :=
  ε.filter (· < m)

/-- Explicit unfolding equation for `cutoffSeq`. -/
theorem cutoffSeq_def (ε : ℕ →₀ ℕ) (m : ℕ) :
    cutoffSeq ε m = ε.filter (· < m) := by
  rfl

/-- Evaluation of `cutoffSeq ε m` at index `k`. -/
@[simp]
theorem cutoffSeq_apply (ε : ℕ →₀ ℕ) (m k : ℕ) :
    cutoffSeq ε m k = if k < m then ε k else 0 := by
  rw [cutoffSeq_def]
  split_ifs with hkm
  · exact Finsupp.filter_apply_pos (· < m) ε hkm
  · exact Finsupp.filter_apply_neg (· < m) ε hkm

/-- For `k < m`, `cutoffSeq ε m k = ε k`. -/
theorem cutoffSeq_apply_lt {ε : ℕ →₀ ℕ} {m k : ℕ} (hk : k < m) :
    cutoffSeq ε m k = ε k := by
  simp [hk]

/-- For `m ≤ k`, `cutoffSeq ε m k = 0`. -/
theorem cutoffSeq_apply_ge {ε : ℕ →₀ ℕ} {m k : ℕ} (hk : m ≤ k) :
    cutoffSeq ε m k = 0 := by
  simp [Nat.not_lt_of_ge hk]

/-- Evaluation of `cutoffSeq ε m` against a base sequence `G` as a range sum. -/
theorem evalSeq_cutoffSeq (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) (m : ℕ) :
    evalSeq G (cutoffSeq ε m) = ∑ k ∈ Finset.range m, ε k * G k := by
  rw [cutoffSeq_def, evalSeq_filter_lt]

/-- For `1 ≤ m`, `cutoffSeq ε m` has order at most `m`. -/
theorem seqOrd_cutoffSeq_le (ε : ℕ →₀ ℕ) {m : ℕ} (hm : 1 ≤ m) :
    seqOrd (cutoffSeq ε m) ≤ m := by
  rw [cutoffSeq_def]
  exact seqOrd_filter_lt_le ε hm

/-- The order of `cutoffSeq ε m` is at most `seqOrd ε`. -/
theorem seqOrd_cutoffSeq_le_seqOrd (ε : ℕ →₀ ℕ) (m : ℕ) :
    seqOrd (cutoffSeq ε m) ≤ seqOrd ε := by
  refine seqOrd_mono_of_le fun k ↦ ?_
  by_cases hk : k < m
  · rw [cutoffSeq_apply_lt hk]
  · rw [cutoffSeq_apply_ge (Nat.le_of_not_lt hk)]
    exact Nat.zero_le _

private theorem one_le_paramA_of_isChungGraham {d : ℕ} {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) :
    1 ≤ paramA d := by
  by_contra hlt
  have hA0 : paramA d = 0 := by omega
  rw [isChungGraham_iff] at hε
  let k := max 1 (seqOrd ε)
  have hk : ε k = paramA d := by
    rw [hA0]
    exact apply_eq_zero_of_seqOrd_le (le_max_right 1 (seqOrd ε))
  have hj : ε (k + 1) = paramA d := by
    rw [hA0]
    exact apply_eq_zero_of_seqOrd_le ((le_max_right 1 (seqOrd ε)).trans (Nat.le_succ _))
  obtain ⟨c, hkc, hcj, _⟩ :=
    hε.2.2 k (k + 1) (le_max_left 1 (seqOrd ε)) (Nat.lt_succ_self k) hk hj
  omega

/-- Closure of `IsChungGraham d` under prefix truncation `cutoffSeq`. -/
theorem isChungGraham_cutoffSeq {d : ℕ} {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) (m : ℕ) :
    IsChungGraham d (cutoffSeq ε m) := by
  have hA1 : 1 ≤ paramA d := one_le_paramA_of_isChungGraham hε
  rw [isChungGraham_iff] at hε ⊢
  refine ⟨⟨?_, fun k hk ↦ ?_⟩, fun r hr1 hr hmid ↦ ?_, fun k j hk1 hkj hk hj ↦ ?_⟩
  · by_cases h0 : 0 < m
    · rw [cutoffSeq_apply_lt h0]
      exact hε.1.1
    · rw [cutoffSeq_apply_ge (Nat.le_of_not_lt h0)]
      exact Nat.zero_le _
  · by_cases hkm : k < m
    · rw [cutoffSeq_apply_lt hkm]
      exact hε.1.2 k hk
    · rw [cutoffSeq_apply_ge (Nat.le_of_not_lt hkm)]
      exact Nat.zero_le _
  · have hrm : r < m := by
      by_contra hge
      rw [cutoffSeq_apply_ge (Nat.le_of_not_lt hge)] at hr
      omega
    rw [cutoffSeq_apply_lt hrm] at hr
    have h0m : 0 < m := by omega
    rw [cutoffSeq_apply_lt h0m]
    refine hε.2.1 r hr1 hr fun k hk1 hkr ↦ ?_
    rw [← cutoffSeq_apply_lt (hkr.trans hrm)]
    exact hmid k hk1 hkr
  · have hjm : j < m := by
      by_contra hge
      rw [cutoffSeq_apply_ge (Nat.le_of_not_lt hge)] at hj
      omega
    have hkm : k < m := hkj.trans hjm
    rw [cutoffSeq_apply_lt hkm] at hk
    rw [cutoffSeq_apply_lt hjm] at hj
    obtain ⟨c, hkc, hcj, hc⟩ := hε.2.2 k j hk1 hkj hk hj
    exact ⟨c, hkc, hcj, by rwa [cutoffSeq_apply_lt (hcj.trans hjm)]⟩

/-- Appending coefficient `a` right after the `1`-based order `seqOrd ε` of `ε`. -/
noncomputable def appendSeq (ε : ℕ →₀ ℕ) (a : ℕ) : ℕ →₀ ℕ :=
  ε + Finsupp.single (seqOrd ε) a

/-- Explicit unfolding equation for `appendSeq`. -/
theorem appendSeq_def (ε : ℕ →₀ ℕ) (a : ℕ) :
    appendSeq ε a = ε + Finsupp.single (seqOrd ε) a := by
  rfl

/-- Evaluation of `appendSeq ε a` at index `k`. -/
theorem appendSeq_apply (ε : ℕ →₀ ℕ) (a k : ℕ) :
    appendSeq ε a k = if k = seqOrd ε then a else ε k := by
  rw [appendSeq_def, Finsupp.add_apply]
  split_ifs with hk
  · subst hk
    rw [apply_eq_zero_of_seqOrd_le le_rfl, Finsupp.single_eq_same, zero_add]
  · rw [Finsupp.single_eq_of_ne hk, add_zero]

/-- For `a ≠ 0`, appending `a` to `ε` increases the order to `seqOrd ε + 1`. -/
theorem seqOrd_appendSeq (ε : ℕ →₀ ℕ) {a : ℕ} (ha : a ≠ 0) :
    seqOrd (appendSeq ε a) = seqOrd ε + 1 := by
  rw [appendSeq_def]
  exact seqOrd_add_single_of_le le_rfl ha

/-- Evaluating `appendSeq ε a` adds `a * G (seqOrd ε)` to `evalSeq G ε`. -/
theorem evalSeq_appendSeq (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) (a : ℕ) :
    evalSeq G (appendSeq ε a) = evalSeq G ε + a * G (seqOrd ε) := by
  rw [appendSeq_def, evalSeq_add, evalSeq_single]

/-- Appending a single entry `a ≤ paramA d - 1` at any index `k ≥ seqOrd ε` preserves
`IsChungGraham d` when `2 ≤ d`. -/
theorem isChungGraham_add_single_of_le {d : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ}
    (hε : IsChungGraham d ε) {k a : ℕ} (hk : seqOrd ε ≤ k) (ha : a ≤ paramA d - 1) :
    IsChungGraham d (ε + Finsupp.single k a) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hk1 : 1 ≤ k := (one_le_seqOrd ε).trans hk
  have happly : ∀ i, (ε + Finsupp.single k a) i = if i = k then a else ε i := by
    intro i
    rw [Finsupp.add_apply]
    split_ifs with hik
    · subst hik
      rw [apply_eq_zero_of_seqOrd_le hk, Finsupp.single_eq_same, zero_add]
    · rw [Finsupp.single_eq_of_ne hik, add_zero]
  rw [isChungGraham_iff] at hε ⊢
  refine ⟨⟨?_, fun i hi ↦ ?_⟩, fun m hm1 hm hmid ↦ ?_, fun i j hi1 hij hi hj ↦ ?_⟩
  · rw [happly 0, ite_eq_right_iff.mpr (by omega)]
    exact hε.1.1
  · rw [happly i]
    split_ifs
    · omega
    · exact hε.1.2 i hi
  · rw [happly m] at hm
    split_ifs at hm with hmk
    · omega
    · have hmlt : m < seqOrd ε := lt_seqOrd_of_ne_zero (by omega)
      have h0 : (ε + Finsupp.single k a) 0 = ε 0 := by
        rw [happly 0, ite_eq_right_iff.mpr (by omega)]
      rw [h0]
      refine hε.2.1 m hm1 hm fun i hi1 him ↦ ?_
      have himid := hmid i hi1 him
      rwa [happly i, ite_eq_right_iff.mpr (by omega)] at himid
  · rw [happly i] at hi
    rw [happly j] at hj
    split_ifs at hi with hik
    · omega
    split_ifs at hj with hjk
    · omega
    have hjlt : j < seqOrd ε := lt_seqOrd_of_ne_zero (by omega)
    obtain ⟨c, hic, hcj, hc⟩ := hε.2.2 i j hi1 hij hi hj
    refine ⟨c, hic, hcj, ?_⟩
    rwa [happly c, ite_eq_right_iff.mpr (by omega)]

/-- Appending `a ≤ paramA d - 1` via `appendSeq` preserves `IsChungGraham d` when `2 ≤ d`. -/
theorem isChungGraham_appendSeq {d : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ}
    (hε : IsChungGraham d ε) {a : ℕ} (ha : a ≤ paramA d - 1) :
    IsChungGraham d (appendSeq ε a) := by
  rw [appendSeq_def]
  exact isChungGraham_add_single_of_le hd hε le_rfl ha

/-! ### Maximal base index and evaluation order bound -/

private theorem lt_fibStepSeq {d : ℕ} (hd : 1 ≤ d) (l : ℕ) : l < fibStepSeq d l := by
  have hfib : ∀ k, k < Nat.fib (k + 2) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k ih0 ih1 =>
      rw [show k + 1 + 2 = k + 2 + 1 by omega] at ih1
      rw [show k + 2 + 2 = (k + 2) + 2 by omega, Nat.fib_add_two]
      omega
  rw [fibStepSeq_def]
  exact lt_of_lt_of_le (hfib l) (Nat.fib_mono (by nlinarith))

/-- Maximal `0`-based index `l` with `fibStepSeq d l ≤ n` (returning `0` when `n = 0`). -/
def maxFibStepIndex (d n : ℕ) : ℕ :=
  n.findGreatest (fun l ↦ fibStepSeq d l ≤ n)

/-- Explicit unfolding equation for `maxFibStepIndex`. -/
theorem maxFibStepIndex_def (d n : ℕ) :
    maxFibStepIndex d n = n.findGreatest (fun l ↦ fibStepSeq d l ≤ n) := by
  rfl

/-- Every index `k` with `fibStepSeq d k ≤ n` satisfies `k ≤ maxFibStepIndex d n` when
`1 ≤ d`. -/
theorem le_maxFibStepIndex_of_fibStepSeq_le {d n k : ℕ} (hd : 1 ≤ d)
    (hk : fibStepSeq d k ≤ n) : k ≤ maxFibStepIndex d n := by
  rw [maxFibStepIndex_def]
  exact Nat.le_findGreatest ((lt_fibStepSeq hd k).le.trans hk) hk

/-- For `1 ≤ n`, `fibStepSeq d (maxFibStepIndex d n) ≤ n`. -/
theorem fibStepSeq_maxFibStepIndex_le {d n : ℕ} (hn : 1 ≤ n) :
    fibStepSeq d (maxFibStepIndex d n) ≤ n := by
  rw [maxFibStepIndex_def]
  have h0 : fibStepSeq d 0 ≤ n := by
    rw [fibStepSeq_zero]
    exact hn
  exact Nat.findGreatest_spec (P := fun l ↦ fibStepSeq d l ≤ n) (Nat.zero_le n) h0

/-- For `1 ≤ d` and `1 ≤ n`, `n < fibStepSeq d (maxFibStepIndex d n + 1)`. -/
theorem lt_fibStepSeq_maxFibStepIndex_succ {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    n < fibStepSeq d (maxFibStepIndex d n + 1) := by
  have hle_n : maxFibStepIndex d n + 1 ≤ n := by
    have hle0 : fibStepSeq d (maxFibStepIndex d n) ≤ n := fibStepSeq_maxFibStepIndex_le hn
    have hlt0 : maxFibStepIndex d n < fibStepSeq d (maxFibStepIndex d n) :=
      lt_fibStepSeq hd (maxFibStepIndex d n)
    omega
  by_contra hle
  have hle' : fibStepSeq d (maxFibStepIndex d n + 1) ≤ n := Nat.le_of_not_lt hle
  have hge : maxFibStepIndex d n + 1 ≤ n.findGreatest (fun l ↦ fibStepSeq d l ≤ n) :=
    Nat.le_findGreatest hle_n hle'
  rw [← maxFibStepIndex_def] at hge
  omega

/-- If `paramB d < n`, then `1 ≤ maxFibStepIndex d n`. -/
theorem one_le_maxFibStepIndex_of_paramB_lt {d n : ℕ} (hn : paramB d < n) :
    1 ≤ maxFibStepIndex d n := by
  rw [maxFibStepIndex_def]
  have h1 : fibStepSeq d 1 ≤ n := by
    rw [fibStepSeq_one_eq_paramB_add_one]
    exact hn
  exact Nat.le_findGreatest (by omega : 1 ≤ n) h1

/-- For positive even `d` and `paramB d < n`, `n < (paramA d + 1) * fibStepSeq d
(maxFibStepIndex d n)`. -/
theorem lt_paramA_add_one_mul_fibStepSeq_maxFibStepIndex {d n : ℕ} (hd_pos : 0 < d)
    (hd_even : Even d) (hn : paramB d < n) :
    n < (paramA d + 1) * fibStepSeq d (maxFibStepIndex d n) := by
  have hl1 : 1 ≤ maxFibStepIndex d n := one_le_maxFibStepIndex_of_paramB_lt hn
  have hn1 : 1 ≤ n := by omega
  have hlt : n < fibStepSeq d (maxFibStepIndex d n + 1) :=
    lt_fibStepSeq_maxFibStepIndex_succ hd_pos hn1
  obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le' hl1
  have hrec := fibStepSeq_lt_lucas_mul hd_even l'
  rw [lucas_eq_paramA_add_one hd_pos, show l' + 1 = maxFibStepIndex d n by omega,
    show l' + 2 = maxFibStepIndex d n + 1 by omega] at hrec
  exact hlt.trans hrec

/-- For `1 ≤ d` and `1 ≤ n`, there exists a maximal index `l` with `fibStepSeq d l ≤ n`. -/
theorem exists_max_fibStepSeq_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ l, fibStepSeq d l ≤ n ∧ ∀ k, fibStepSeq d k ≤ n → k ≤ l :=
  ⟨maxFibStepIndex d n, fibStepSeq_maxFibStepIndex_le hn,
    fun _ hk ↦ le_maxFibStepIndex_of_fibStepSeq_le hd hk⟩

/-- If `evalSeq (fibStepSeq d) ε < fibStepSeq d k` for `1 ≤ k` and `0 < d`, then
`seqOrd ε ≤ k`. -/
theorem seqOrd_le_of_evalSeq_lt {d : ℕ} (hd : 0 < d) {ε : ℕ →₀ ℕ} {k : ℕ}
    (hk : 1 ≤ k) (hlt : evalSeq (fibStepSeq d) ε < fibStepSeq d k) :
    seqOrd ε ≤ k := by
  by_cases h0 : ε = 0
  · subst h0
    simpa using hk
  · have hne : ε (seqOrd ε - 1) ≠ 0 := apply_seqOrd_sub_one_ne_zero h0
    have hmul : fibStepSeq d (seqOrd ε - 1) ≤ evalSeq (fibStepSeq d) ε := by
      have h1 : fibStepSeq d (seqOrd ε - 1) ≤ ε (seqOrd ε - 1) * fibStepSeq d (seqOrd ε - 1) :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      exact h1.trans (apply_mul_le_evalSeq (fibStepSeq d) ε (seqOrd ε - 1))
    have hlt_fib : fibStepSeq d (seqOrd ε - 1) < fibStepSeq d k := hmul.trans_lt hlt
    have hsub : seqOrd ε - 1 < k := (fibStepSeq_lt_iff hd).mp hlt_fib
    have h1 : 1 ≤ seqOrd ε := one_le_seqOrd ε
    omega

end Papers.arxiv_2504_00314

end
