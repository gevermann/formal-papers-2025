module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Xu Wei, "New Sorting Algorithm Wave
   Sort (W-Sort)", arXiv:2505.13552, https://arxiv.org/abs/2505.13552. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13552.BasicWaveSort
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Exact Sorted-Input Formulas, Summation Identities, and Counterexamples

This module establishes the exact sorted-input comparison and call-stack depth formulas for Basic
Wave Sort on power-of-two arrays (Section 2, `main.tex:333-342`; Table 3, `main.tex:378-389`),
verifies the algebraic summation identities for `C_b` and `C_w` (`main.tex:319-338`; Table 1,
`main.tex:348-359`), and proves constructive `sorry`-free counterexamples on standard Lean axioms
to three imprecise claims in `arXiv:2505.13552`:

1. **Sorted inputs are not the worst case for comparisons** (`main.tex:333, 376`):
   `#[3, 2, 1, 0]` (`n = 4`) performs `6 > 4 = C_w(4)` comparisons (`sorted_not_worst_case_4`),
   and `#[1, 2, 3, 4, 5, 0, 6]` (`n = 7`) performs `21 > C_w(7)` comparisons
   (`stack_depth_exceeds_paper_bound_7`).
2. **Worst-case stack depth exceeds `(log₂² n + log₂ n) / 2`** (`main.tex:339-342`):
   `#[1, 2, 3, 4, 5, 0, 6]` (`n = 7`) attains `maxDownwaveDepth = 6 > (log₂² 7 + log₂ 7) / 2`
   and `maxDepth = 13` (`stack_depth_exceeds_paper_bound_7`).
3. **Worst-case stack depth is `Θ((log n)²)`, not `O(log n)`** (Abstract, `main.tex:41`):
   even on sorted inputs of length `2^k`, `maxDownwaveDepth = 1 + k(k - 1)/2` and
   `maxDepth = 2 + k(k + 1)/2` grow quadratically in `k = log₂ n`
   (`stack_depth_not_logarithmic`).

## Main definitions

* `Papers.arxiv_2505_13552.sortedWaveComp`: Exact comparison count on weakly sorted arrays of
  length `2^k`.

## Main results

* `Papers.arxiv_2505_13552.waveSort_sorted_pow2_exact` and
  `Papers.arxiv_2505_13552.waveSort_sorted_pow2_real_formula`: Exact comparison count
  `2^(k - 2) * (k^2 - k + 2) = (n / 4) * ((log₂ n)^2 - log₂ (n / 4))`, zero swaps/block-swaps,
  and exact call-stack depths on weakly sorted arrays of length `2^k` (`k ≥ 2`).
* `Papers.arxiv_2505_13552.table3_exact_values` and
  `Papers.arxiv_2505_13552.table1_Cb_exact_values`: Exact verification of Tables 1 and 3.
* `Papers.arxiv_2505_13552.sum_best_case_exact`,
  `Papers.arxiv_2505_13552.sum_best_case_literal`, and
  `Papers.arxiv_2505_13552.sum_worst_case_intermediate`: Algebraic summation identities.
* `Papers.arxiv_2505_13552.sorted_not_worst_case_4`,
  `Papers.arxiv_2505_13552.stack_depth_exceeds_paper_bound_7`, and
  `Papers.arxiv_2505_13552.stack_depth_not_logarithmic`: Constructive refutations.
-/

public section

namespace Papers.arxiv_2505_13552

universe u

/-! ### Exact sorted-input formula on power-of-two arrays (`main.tex:337`, Table 3) -/

/-- Exact number of comparisons made by Basic Wave Sort on a weakly sorted array of length `2^k`:
`0` for `k = 0`, `1` for `k = 1`, and `2^(k - 2) * (k^2 - k + 2)` for `k ≥ 2`. -/
@[expose] def sortedWaveComp : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 ^ k * ((k + 2) ^ 2 - (k + 2) + 2)

theorem sortedWaveComp_recurrence (k : ℕ) (hk : 1 ≤ k) :
    sortedWaveComp (k + 1) = 2 * sortedWaveComp k + 2 ^ k * k := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero => decide
    | succ r =>
      simp only [sortedWaveComp]
      have h1 : (r + 3) ^ 2 - (r + 3) + 2 = (r + 2) ^ 2 - (r + 2) + 2 + 2 * (r + 2) := by
        zify [show r + 2 ≤ (r + 2) ^ 2 by nlinarith,
          show r + 3 ≤ (r + 3) ^ 2 by nlinarith]
        ring
      have hr1 : r + 1 + 2 = r + 3 := by omega
      have hr2 : r + 1 + 1 = r + 2 := by omega
      rw [hr1, hr2, h1, pow_succ, pow_succ]
      ring

theorem sortedWaveComp_mono : Monotone sortedWaveComp := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m h ih =>
    cases m with
    | zero =>
      have ha : a = 0 := Nat.le_zero.1 h
      subst ha; decide
    | succ r =>
      rw [sortedWaveComp_recurrence (r + 1) (by omega)]
      omega

private theorem upwave_eq_single' {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) (hEq : start = endIdx) :
    upwave lt s start endIdx h1 h2 = ⟨s, WaveStats.zero.enterUpwave⟩ := by
  subst hEq; exact upwave_eq_single lt s start h2

private theorem downwave_congr_arr {α : Type u} {lt : α → α → Bool} {s₁ s₂ : Array α}
    (hs : s₁ = s₂) {start sortedStart endIdx : ℕ}
    {h1 : start ≤ sortedStart} {h2 : sortedStart ≤ endIdx}
    {h3 : endIdx < s₁.size} {h3' : endIdx < s₂.size} :
    downwave lt s₁ start sortedStart endIdx h1 h2 h3 =
      downwave lt s₂ start sortedStart endIdx h1 h2 h3' := by
  subst hs; rfl

private theorem upwave_congr_arr {α : Type u} {lt : α → α → Bool} {s₁ s₂ : Array α}
    (hs : s₁ = s₂) {start endIdx : ℕ}
    {h1 : start ≤ endIdx} {h2 : endIdx < s₁.size} {h2' : endIdx < s₂.size} :
    upwave lt s₁ start endIdx h1 h2 = upwave lt s₂ start endIdx h1 h2' := by
  subst hs; rfl

private theorem upwaveLoop_congr_arr {α : Type u} {lt : α → α → Bool} {s₁ s₂ : Array α}
    (hs : s₁ = s₂) {start endIdx sortedStart leftBound : ℕ}
    {hStart : start ≤ leftBound} {hLb : leftBound < sortedStart}
    {hSort : sortedStart ≤ endIdx} {hEnd : endIdx < s₁.size} {hEnd' : endIdx < s₂.size} :
    upwaveLoop lt s₁ start endIdx sortedStart leftBound hStart hLb hSort hEnd =
      upwaveLoop lt s₂ start endIdx sortedStart leftBound hStart hLb hSort hEnd' := by
  subst hs; rfl

/-- On a weakly sorted slice (no inversions `lt s[j] s[i]` for `i < j`), `downwave` with
`s_len = 2^m - 1` (`m ≥ 1`) performs `m` halvings (each comparing all `u` unsorted elements),
leaves `s` unchanged, and recurses to `upwave` on `[start, sortedStart - 1]`. -/
private theorem downwave_sorted_mersenne {α : Type u} (lt : α → α → Bool) :
    ∀ m (s : Array α) (start sortedStart endIdx : ℕ)
      (h1 : start < sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
      1 ≤ m →
      endIdx - sortedStart + 1 = 2 ^ m - 1 →
      (∀ i j (hi : i < s.size) (hj : j < s.size),
        start ≤ i → i < j → j ≤ endIdx → lt (s[j]'hj) (s[i]'hi) = false) →
      let sub := upwave lt s start (sortedStart - 1) (by omega) (by omega)
      let res := downwave lt s start sortedStart endIdx (le_of_lt h1) h2 h3
      res.arr = sub.arr ∧
      res.stats.comparisons = (sortedStart - start) * m + sub.stats.comparisons ∧
      res.stats.swaps = sub.stats.swaps ∧
      res.stats.blockSwaps = sub.stats.blockSwaps ∧
      res.stats.maxDownwaveDepth = m + sub.stats.maxDownwaveDepth ∧
      res.stats.maxDepth = m + sub.stats.maxDepth := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ hm; omega
  | succ m ih =>
    intro s start sortedStart endIdx h1 h2 h3 _ hsLen hord
    dsimp only
    have hpart : ∀ hp hr, partition lt s start sortedStart
        (sortedStart + (endIdx - sortedStart) / 2) hp hr =
        ⟨s, sortedStart, sortedStart - start, 0⟩ := fun hp hr =>
      partition_of_all_not_lt lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        hp hr (le_of_lt h1)
        (fun k hk1 hk2 => hord k (sortedStart + (endIdx - sortedStart) / 2)
          (by omega) (by omega) hk1 (by omega) (by omega))
    have hsplit : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)).split = sortedStart := by rw [hpart]
    cases m with
    | zero =>
      have hp_eq : sortedStart + (endIdx - sortedStart) / 2 = sortedStart := by omega
      rw [downwave_eq_right_upwave h1 hsplit hp_eq]
      dsimp only
      rw [upwave_congr_arr (by rw [hpart] : (partition lt s start sortedStart
        (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega)).arr = s)
        (h2' := by omega)]
      simp only [hpart, WaveStats.enterDownwave_comparisons,
        WaveStats.seq_comparisons, WaveStats.enterDownwave_swaps, WaveStats.seq_swaps,
        WaveStats.enterDownwave_blockSwaps, WaveStats.seq_blockSwaps,
        WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
        WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.zero_add, Nat.zero_max]
      exact ⟨trivial, by ring, trivial, trivial, by omega, by omega⟩
    | succ r =>
      have hpow_ge : 4 ≤ 2 ^ (r + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp_ne : sortedStart + (endIdx - sortedStart) / 2 ≠ sortedStart := by
        have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
        omega
      have hsL_eq : sortedStart + (endIdx - sortedStart) / 2 - 1 - sortedStart + 1 =
          2 ^ (r + 1) - 1 := by
        have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
        omega
      rw [downwave_eq_right_downwave h1 hsplit hp_ne]
      dsimp only
      rw [downwave_congr_arr (by rw [hpart] : (partition lt s start sortedStart
        (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega)).arr = s)
        (h3' := by omega)]
      simp only [hpart, WaveStats.enterDownwave_comparisons,
        WaveStats.seq_comparisons, WaveStats.enterDownwave_swaps, WaveStats.seq_swaps,
        WaveStats.enterDownwave_blockSwaps, WaveStats.seq_blockSwaps,
        WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
        WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.zero_add, Nat.zero_max]
      have hrec := ih s start sortedStart (sortedStart + (endIdx - sortedStart) / 2 - 1)
        h1 (by omega) (by omega) (by omega) hsL_eq
        (fun i j hi hj hi1 hij hj2 => hord i j hi hj hi1 hij (by omega))
      dsimp only at hrec
      refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2.1, ?_, ?_⟩
      · rw [hrec.2.1]; ring
      · rw [hrec.2.2.2.2.1]; omega
      · rw [hrec.2.2.2.2.2]; omega

/-- On a weakly sorted slice, `downwave` with `s_len = 2^j` (`j ≥ 1`) performs `j` halvings
(each comparing all `u` unsorted elements), leaves `s` unchanged, and recurses to `upwave`. -/
private theorem downwave_sorted_pow2 {α : Type u} (lt : α → α → Bool)
    (j : ℕ) (s : Array α) (start sortedStart endIdx : ℕ)
    (h1 : start < sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size)
    (hj : 1 ≤ j) (hsLen : endIdx - sortedStart + 1 = 2 ^ j)
    (hord : ∀ i j' (hi : i < s.size) (hj' : j' < s.size),
      start ≤ i → i < j' → j' ≤ endIdx → lt (s[j']'hj') (s[i]'hi) = false) :
    let sub := upwave lt s start (sortedStart - 1) (by omega) (by omega)
    let res := downwave lt s start sortedStart endIdx (le_of_lt h1) h2 h3
    res.arr = sub.arr ∧
    res.stats.comparisons = (sortedStart - start) * j + sub.stats.comparisons ∧
    res.stats.swaps = sub.stats.swaps ∧
    res.stats.blockSwaps = sub.stats.blockSwaps ∧
    res.stats.maxDownwaveDepth = j + sub.stats.maxDownwaveDepth ∧
    res.stats.maxDepth = j + sub.stats.maxDepth := by
  dsimp only
  have hpart : ∀ hp hr, partition lt s start sortedStart
      (sortedStart + (endIdx - sortedStart) / 2) hp hr =
      ⟨s, sortedStart, sortedStart - start, 0⟩ := fun hp hr =>
    partition_of_all_not_lt lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
      hp hr (le_of_lt h1)
      (fun k hk1 hk2 => hord k (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega) hk1 (by omega) (by omega))
  have hsplit : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
      (by omega) (by omega)).split = sortedStart := by rw [hpart]
  cases j with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      have hp_eq : sortedStart + (endIdx - sortedStart) / 2 = sortedStart := by omega
      rw [downwave_eq_right_upwave h1 hsplit hp_eq]
      dsimp only
      rw [upwave_congr_arr (by rw [hpart] : (partition lt s start sortedStart
        (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega)).arr = s)
        (h2' := by omega)]
      simp only [hpart, WaveStats.enterDownwave_comparisons,
        WaveStats.seq_comparisons, WaveStats.enterDownwave_swaps, WaveStats.seq_swaps,
        WaveStats.enterDownwave_blockSwaps, WaveStats.seq_blockSwaps,
        WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
        WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.zero_add, Nat.zero_max]
      exact ⟨trivial, by ring, trivial, trivial, by omega, by omega⟩
    | succ r =>
      have hpow_ge : 4 ≤ 2 ^ (r + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp_ne : sortedStart + (endIdx - sortedStart) / 2 ≠ sortedStart := by
        have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
        omega
      have hsL_eq : sortedStart + (endIdx - sortedStart) / 2 - 1 - sortedStart + 1 =
          2 ^ (r + 1) - 1 := by
        have : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
        omega
      rw [downwave_eq_right_downwave h1 hsplit hp_ne]
      dsimp only
      rw [downwave_congr_arr (by rw [hpart] : (partition lt s start sortedStart
        (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega)).arr = s)
        (h3' := by omega)]
      simp only [hpart, WaveStats.enterDownwave_comparisons,
        WaveStats.seq_comparisons, WaveStats.enterDownwave_swaps, WaveStats.seq_swaps,
        WaveStats.enterDownwave_blockSwaps, WaveStats.seq_blockSwaps,
        WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
        WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.zero_add, Nat.zero_max]
      have hrec := downwave_sorted_mersenne lt (r + 1) s start sortedStart
        (sortedStart + (endIdx - sortedStart) / 2 - 1)
        h1 (by omega) (by omega) (by omega) hsL_eq
        (fun i j' hi hj' hi1 hij hj2 => hord i j' hi hj' hi1 hij (by omega))
      dsimp only at hrec
      refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2.1, ?_, ?_⟩
      · rw [hrec.2.1]; ring
      · rw [hrec.2.2.2.2.1]; omega
      · rw [hrec.2.2.2.2.2]; omega

/-- Exact behavior of `upwave` on any weakly sorted slice of length `2^k` (`k ≥ 1`). -/
private theorem upwave_sorted_pow2 {α : Type u} (lt : α → α → Bool) :
    ∀ k (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
      1 ≤ k →
      endIdx - start + 1 = 2 ^ k →
      (∀ i j (hi : i < s.size) (hj : j < s.size),
        start ≤ i → i < j → j ≤ endIdx → lt (s[j]'hj) (s[i]'hi) = false) →
      let res := upwave lt s start endIdx h1 h2
      res.arr = s ∧
      res.stats.comparisons = sortedWaveComp k ∧
      res.stats.swaps = 0 ∧
      res.stats.blockSwaps = 0 ∧
      res.stats.maxDownwaveDepth = 1 + k * (k - 1) / 2 ∧
      res.stats.maxDepth = 2 + k * (k + 1) / 2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s start endIdx h1 h2 hk hspan hord
    dsimp only
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        have hlt : start < endIdx := by omega
        have hdone : endIdx - 1 = start := by omega
        rw [upwave_eq_step lt s start endIdx hlt h2]
        dsimp only
        rw [upwaveLoop_eq_done lt s start endIdx endIdx (endIdx - 1)
          (by omega) (by omega) (le_refl endIdx) h2 hdone]
        have hd := downwave_sorted_mersenne lt 1 s start endIdx endIdx
          hlt (le_refl endIdx) h2 (le_refl 1) (by omega) hord
        dsimp only at hd
        have hsub : upwave lt s start (endIdx - 1) (by omega) (by omega) =
            ⟨s, WaveStats.zero.enterUpwave⟩ :=
          upwave_eq_single' lt s start (endIdx - 1) (by omega) (by omega) (by omega)
        simp only [WaveStats.enterUpwave_comparisons, WaveStats.enterUpwave_swaps,
          WaveStats.enterUpwave_blockSwaps, WaveStats.enterUpwave_maxDownwaveDepth,
          WaveStats.enterUpwave_maxDepth]
        rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, hsub]
        simp [sortedWaveComp]
        omega
      | succ r =>
        set k' := r + 2
        have hpow_ge : 4 ≤ 2 ^ k' := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt : start < endIdx := by omega
        rw [upwave_eq_step lt s start endIdx hlt h2]
        dsimp only
        have hstep_dw : ∀ (t : ℕ) (a b : ℕ) (ha : start ≤ a) (hab : a < b)
            (hb : b ≤ endIdx), t < k' →
            b - a = 2 ^ t → endIdx - b + 1 = 2 ^ t →
            let res := downwave lt s a b endIdx (le_of_lt hab) hb h2
            res.arr = s ∧
            res.stats.comparisons = sortedWaveComp (t + 1) - sortedWaveComp t ∧
            res.stats.swaps = 0 ∧
            res.stats.blockSwaps = 0 ∧
            res.stats.maxDownwaveDepth = 1 + (t + 1) * t / 2 ∧
            res.stats.maxDepth = 1 + (t + 1) * (t + 2) / 2 := by
          intro t a b ha hab hb ht hu hs_len
          dsimp only
          cases t with
          | zero =>
            have hd := downwave_sorted_mersenne lt 1 s a b endIdx hab hb h2 (le_refl 1)
              (by omega) (fun i j hi hj hi1 hij hj2 => hord i j hi hj (by omega) hij hj2)
            dsimp only at hd
            have hsub : upwave lt s a (b - 1) (by omega) (by omega) =
                ⟨s, WaveStats.zero.enterUpwave⟩ :=
              upwave_eq_single' lt s a (b - 1) (by omega) (by omega) (by omega)
            rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, hsub]
            simp [sortedWaveComp]; omega
          | succ t' =>
            have hd := downwave_sorted_pow2 lt (t' + 1) s a b endIdx hab hb h2 (by omega)
              hs_len (fun i j hi hj hi1 hij hj2 => hord i j hi hj (by omega) hij hj2)
            dsimp only at hd
            have hsub := ih (t' + 1) (by omega) s a (b - 1) (by omega) (by omega) (by omega)
              (by omega) (fun i j hi hj hi1 hij hj2 => hord i j hi hj (by omega) hij (by omega))
            dsimp only at hsub
            have hrec_eq := sortedWaveComp_recurrence (t' + 1) (by omega)
            have hd_tri : (t' + 1) + (1 + (t' + 1) * t' / 2) =
                1 + (t' + 2) * (t' + 1) / 2 := by
              have hev : Even ((t' + 1) * t') := by
                rcases Nat.even_or_odd t' with ⟨c, hc⟩ | ⟨c, hc⟩
                · exact ⟨(t' + 1) * c, by rw [hc]; ring⟩
                · exact ⟨(c + 1) * t', by rw [hc]; ring⟩
              obtain ⟨q, hq⟩ := hev
              have hq' : (t' + 2) * (t' + 1) = 2 * (q + (t' + 1)) := by linarith
              omega
            have hm_tri : (t' + 1) + (2 + (t' + 1) * (t' + 2) / 2) =
                1 + (t' + 2) * (t' + 3) / 2 := by
              have hev : Even ((t' + 1) * (t' + 2)) := by
                rcases Nat.even_or_odd t' with ⟨c, hc⟩ | ⟨c, hc⟩
                · exact ⟨(t' + 1) * (c + 1), by rw [hc]; ring⟩
                · exact ⟨(c + 1) * (t' + 2), by rw [hc]; ring⟩
              obtain ⟨q, hq⟩ := hev
              have hq' : (t' + 2) * (t' + 3) = 2 * (q + (t' + 2)) := by linarith
              omega
            refine ⟨hd.1.trans hsub.1, ?_, by rw [hd.2.2.1, hsub.2.2.1],
              by rw [hd.2.2.2.1, hsub.2.2.2.1], ?_, ?_⟩
            · rw [hd.2.1, hsub.2.1, hu, hrec_eq]; omega
            · rw [hd.2.2.2.2.1, hsub.2.2.2.2.1]; exact hd_tri
            · rw [hd.2.2.2.2.2, hsub.2.2.2.2.2]; exact hm_tri
        have hloop_exact : ∀ d step (sortedStart leftBound : ℕ)
            (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
            (hSort : sortedStart ≤ endIdx),
            1 ≤ step → step + d = k' - 1 →
            endIdx - sortedStart + 1 = 2 ^ (step - 1) →
            endIdx - leftBound + 1 = 2 ^ step →
            let res := upwaveLoop lt s start endIdx sortedStart leftBound hStart hLb hSort h2
            res.arr = s ∧
            res.stats.comparisons = sortedWaveComp k' - sortedWaveComp (step - 1) ∧
            res.stats.swaps = 0 ∧
            res.stats.blockSwaps = 0 ∧
            res.stats.maxDownwaveDepth = 1 + k' * (k' - 1) / 2 ∧
            res.stats.maxDepth = 1 + k' * (k' + 1) / 2 := by
          intro d
          induction d with
          | zero =>
            intro step sortedStart leftBound hStart hLb hSort hstep hsd hs_len hlb_len
            dsimp only
            have hstep_eq : step = k' - 1 := by omega
            have hpow_step : 2 ^ step < 2 ^ k' := Nat.pow_lt_pow_right (by decide) (by omega)
            have hLoop : start < leftBound := by omega
            have hBreak : endIdx - start + 1 < (endIdx - leftBound + 1) * 4 := by
              have : 2 ^ k' = 2 * 2 ^ step := by
                have hk' : k' = step + 1 := by omega
                conv_lhs => rw [hk', pow_succ, mul_comm]
              omega
            rw [upwaveLoop_eq_break lt s start endIdx sortedStart leftBound
              hStart hLb hSort h2 hLoop hBreak]
            dsimp only
            have hpow_s : 2 ^ step = 2 * 2 ^ (step - 1) := by
              have hs' : step = (step - 1) + 1 := by omega
              conv_lhs => rw [hs', pow_succ, mul_comm]
            have hpow_k : 2 ^ k' = 2 * 2 ^ step := by
              have hk' : k' = step + 1 := by omega
              conv_lhs => rw [hk', pow_succ, mul_comm]
            have hd1 := hstep_dw (step - 1) leftBound sortedStart hStart hLb hSort (by omega)
              (by omega) hs_len
            dsimp only at hd1
            rw [downwave_congr_arr hd1.1 (h3' := h2)]
            have hd2 := hstep_dw step start leftBound (le_refl start) hLoop (by omega) (by omega)
              (by omega) hlb_len
            dsimp only at hd2
            have hmono1 : sortedWaveComp (step - 1) ≤ sortedWaveComp step :=
              sortedWaveComp_mono (by omega)
            have hmono2 : sortedWaveComp step ≤ sortedWaveComp k' :=
              sortedWaveComp_mono (by omega)
            have hstep_add : step + 1 = k' := by omega
            have hstep_sub : step - 1 + 1 = step := by omega
            simp only [WaveStats.seq_comparisons, WaveStats.seq_swaps,
              WaveStats.seq_blockSwaps, WaveStats.seq_maxDownwaveDepth, WaveStats.seq_maxDepth]
            refine ⟨hd2.1, ?_, by rw [hd1.2.2.1, hd2.2.2.1], by rw [hd1.2.2.2.1, hd2.2.2.2.1],
              ?_, ?_⟩
            · rw [hd1.2.1, hd2.2.1, hstep_sub, hstep_add]; omega
            · rw [hd1.2.2.2.2.1, hd2.2.2.2.2.1, hstep_sub, hstep_add,
                show step = k' - 1 by omega]
              have hle : step * (step - 1) / 2 ≤ k' * (k' - 1) / 2 :=
                Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
              rw [show k' - 1 = step by omega] at hle ⊢
              exact Nat.max_eq_right (Nat.add_le_add_left hle 1)
            · rw [hd1.2.2.2.2.2, hd2.2.2.2.2.2, hstep_sub, hstep_add,
                show step - 1 + 2 = step + 1 by omega, show step + 2 = k' + 1 by omega]
              have hle : step * (step + 1) / 2 ≤ k' * (k' + 1) / 2 :=
                Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
              exact Nat.max_eq_right (Nat.add_le_add_left hle 1)
          | succ d ihd =>
            intro step sortedStart leftBound hStart hLb hSort hstep hsd hs_len hlb_len
            dsimp only
            have hpow_step : 2 ^ step < 2 ^ k' := Nat.pow_lt_pow_right (by decide) (by omega)
            have hLoop : start < leftBound := by omega
            have hCont : (endIdx - leftBound + 1) * 4 ≤ endIdx - start + 1 := by
              have hle : 2 ^ (step + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) (by omega)
              have hexp : 2 ^ (step + 2) = 2 ^ step * 4 := by ring
              omega
            rw [upwaveLoop_eq_cont lt s start endIdx sortedStart leftBound
              hStart hLb hSort h2 hLoop hCont]
            dsimp only
            have hpow_s : 2 ^ step = 2 * 2 ^ (step - 1) := by
              have hs' : step = (step - 1) + 1 := by omega
              conv_lhs => rw [hs', pow_succ, mul_comm]
            have hd1 := hstep_dw (step - 1) leftBound sortedStart hStart hLb hSort (by omega)
              (by omega) hs_len
            dsimp only at hd1
            set lb' := endIdx + 1 - (endIdx - leftBound + 1) * 2
            rw [upwaveLoop_congr_arr hd1.1 (hEnd' := h2)]
            have hlb'_len : endIdx - lb' + 1 = 2 ^ (step + 1) := by
              have : 2 ^ (step + 1) = 2 ^ step * 2 := by rw [pow_succ]
              have : 2 ^ (step + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hrec := ihd (step + 1) leftBound lb' (by omega) (by omega) (by omega)
              (by omega) (by omega) (by simpa using hlb_len) hlb'_len
            dsimp only at hrec
            have hmono1 : sortedWaveComp (step - 1) ≤ sortedWaveComp step :=
              sortedWaveComp_mono (by omega)
            have hmono2 : sortedWaveComp step ≤ sortedWaveComp k' :=
              sortedWaveComp_mono (by omega)
            have hstep_sub : step - 1 + 1 = step := by omega
            simp only [WaveStats.seq_comparisons, WaveStats.seq_swaps,
              WaveStats.seq_blockSwaps, WaveStats.seq_maxDownwaveDepth, WaveStats.seq_maxDepth]
            refine ⟨hrec.1, ?_, by rw [hd1.2.2.1, hrec.2.2.1], by rw [hd1.2.2.2.1, hrec.2.2.2.1],
              ?_, ?_⟩
            · rw [hd1.2.1, hrec.2.1, hstep_sub]; simp only [Nat.add_sub_cancel]; omega
            · rw [hd1.2.2.2.2.1, hrec.2.2.2.2.1, hstep_sub]
              have hle : step * (step - 1) / 2 ≤ k' * (k' - 1) / 2 :=
                Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
              exact Nat.max_eq_right (by omega)
            · rw [hd1.2.2.2.2.2, hrec.2.2.2.2.2, hstep_sub,
                show step - 1 + 2 = step + 1 by omega]
              have hle : step * (step + 1) / 2 ≤ k' * (k' + 1) / 2 :=
                Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
              exact Nat.max_eq_right (Nat.add_le_add_left hle 1)
        have hfinal := hloop_exact (k' - 2) 1 endIdx (endIdx - 1)
          (by omega) (by omega) (le_refl endIdx) (le_refl 1) (by omega) (by omega) (by omega)
        dsimp only at hfinal
        simp only [WaveStats.enterUpwave_comparisons, WaveStats.enterUpwave_swaps,
          WaveStats.enterUpwave_blockSwaps, WaveStats.enterUpwave_maxDownwaveDepth,
          WaveStats.enterUpwave_maxDepth, hfinal.1, hfinal.2.1, hfinal.2.2.1, hfinal.2.2.2.1,
          hfinal.2.2.2.2.1, hfinal.2.2.2.2.2, Nat.sub_self, sortedWaveComp, Nat.sub_zero,
          true_and]
        omega

/-- Exact comparison count, zero swaps/block-swaps, and exact stack depths of Basic Wave Sort on
any weakly sorted array of length `2^k` (`k ≥ 2`), verifying `main.tex:337` and Table 3
(`main.tex:382-385`). -/
theorem waveSort_sorted_pow2_exact {α : Type u} (lt : α → α → Bool) (s : Array α) (k : ℕ)
    (hk : 2 ≤ k) (hsize : s.size = 2 ^ k)
    (hord : ∀ i j (hi : i < s.size) (hj : j < s.size), i < j → lt (s[j]'hj) (s[i]'hi) = false) :
    let res := waveSort lt s
    res.arr = s ∧
    res.stats.comparisons = 2 ^ (k - 2) * (k ^ 2 - k + 2) ∧
    res.stats.swaps = 0 ∧
    res.stats.blockSwaps = 0 ∧
    res.stats.maxDownwaveDepth = 1 + k * (k - 1) / 2 ∧
    res.stats.maxDepth = 2 + k * (k + 1) / 2 := by
  have hge2 : 2 ≤ s.size := by
    rw [hsize]
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [waveSort_of_two_le_size lt s hge2]
  have h := upwave_sorted_pow2 lt k s 0 (s.size - 1) (Nat.zero_le _) (by omega) (by omega)
    (by omega) (fun i j hi hj _ hij _ => hord i j hi hj hij)
  have hcomp : sortedWaveComp k = 2 ^ (k - 2) * (k ^ 2 - k + 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  simpa [hcomp] using h

/-- Closed-form real-logarithm identity matching `main.tex:337`:
on weakly sorted arrays of size `n = 2^k` (`k ≥ 2`),
`C_w = (n / 4) * ((log₂ n)^2 - log₂ (n / 4))`. -/
theorem waveSort_sorted_pow2_real_formula {α : Type u} (lt : α → α → Bool) (s : Array α) (k : ℕ)
    (hk : 2 ≤ k) (hsize : s.size = 2 ^ k)
    (hord : ∀ i j (hi : i < s.size) (hj : j < s.size), i < j → lt (s[j]'hj) (s[i]'hi) = false) :
    ((waveSort lt s).stats.comparisons : ℝ) =
      ((s.size : ℝ) / 4) * ((Real.logb 2 (s.size : ℝ)) ^ 2 -
        Real.logb 2 ((s.size : ℝ) / 4)) := by
  have hnat := (waveSort_sorted_pow2_exact lt s k hk hsize hord).2.1
  rw [hnat, hsize]
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hpow_div : ((2 ^ k : ℕ) : ℝ) / 4 = (2 : ℝ) ^ (k - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    push_cast
    rw [pow_add]
    norm_num
  have hlogn : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    rw [Real.logb_pow, hlog2, mul_one]
  have hlogn4 : Real.logb 2 (((2 ^ k : ℕ) : ℝ) / 4) = ((k - 2 : ℕ) : ℝ) := by
    rw [hpow_div, Real.logb_pow, hlog2, mul_one]
  rw [hlogn, hlogn4, hpow_div]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : m + 2 ≤ (m + 2) ^ 2 := by nlinarith
  push_cast [hsub]
  ring

/-- Verification of Table 3 (`main.tex:382-385`): exact `C_w(2^k)` values for
`k = 20, 21, 22, 23`. -/
theorem table3_exact_values :
    sortedWaveComp 20 = 100139008 ∧
    sortedWaveComp 21 = 221249536 ∧
    sortedWaveComp 22 = 486539264 ∧
    sortedWaveComp 23 = 1065353216 := by
  decide

/-! ### Best-case and worst-case algebraic summation identities (`main.tex:319-338`, Table 1) -/

/-- Exact summation underlying `main.tex:328`:
`∑ r ∈ Icc 1 k, r * 2^(r - 1) = (k - 1) * 2^k + 1 = n log₂ n - (n - 1)` for `n = 2^k` (`k ≥ 1`). -/
theorem sum_best_case_exact (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Icc 1 k, r * 2 ^ (r - 1) = (k - 1) * 2 ^ k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert hmem, ih]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, hpow]
    cases m with
    | zero => omega
    | succ r =>
      have : r + 1 - 1 = r := by omega
      rw [this]
      ring

/-- Exact summation of the geometric series `C_0 + C_1 + ...` literally written in `main.tex:319`
(`∑ r ∈ Icc 1 (k - 1), r * 2^r = (k - 2) * 2^k + 2` for `k ≥ 2`). Compared against `main.tex:328`
(`(k - 1) * 2^k + 1`), this series differs by `2^k - 1 = n - 1` (each term has factor `2^r` rather
than `2^(r - 1)` and stops at `r = k - 1`). -/
theorem sum_best_case_literal (k : ℕ) (hk : 2 ≤ k) :
    ∑ r ∈ Finset.Icc 1 (k - 1), r * 2 ^ r = (k - 2) * 2 ^ k + 2 := by
  have h1 := sum_best_case_exact (k - 1) (by omega)
  have hmul : ∑ r ∈ Finset.Icc 1 (k - 1), r * 2 ^ r =
      2 * ∑ r ∈ Finset.Icc 1 (k - 1), r * 2 ^ (r - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    rw [this]; ring
  rw [hmul, h1]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow, show k - 1 - 1 = k - 2 by omega]
  ring

/-- Verification of Table 1 (`main.tex:352-355`): `C_b(2^k) = n log₂ n - 5n/4 + 1` for
`k = 20, 21, 22, 23`. -/
theorem table1_Cb_exact_values :
    2 ^ 20 * 20 - 5 * 2 ^ 18 + 1 = 19660801 ∧
    2 ^ 21 * 21 - 5 * 2 ^ 19 + 1 = 41418753 ∧
    2 ^ 22 * 22 - 5 * 2 ^ 20 + 1 = 87031809 ∧
    2 ^ 23 * 23 - 5 * 2 ^ 21 + 1 = 182452225 := by
  decide

/-- Exact value of the intermediate sum written on `main.tex:336`:
`∑ j ∈ Icc 1 (k - 1), 2^(k - 1) * j = 2^(k - 2) * (k^2 - k)`, which is `2^(k - 1) = n / 2` less
than the closed form `sortedWaveComp k = 2^(k - 2) * (k^2 - k + 2)` on `main.tex:337` (the missing
`n / 2` term accounts for the `n / 2` base-case size-2 comparisons). -/
theorem sum_worst_case_intermediate (k : ℕ) (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (k - 1), 2 ^ (k - 1) * j = 2 ^ (k - 2) * (k ^ 2 - k) ∧
    (∑ j ∈ Finset.Icc 1 (k - 1), 2 ^ (k - 1) * j) + 2 ^ (k - 1) = sortedWaveComp k := by
  have hsum_j : 2 * ∑ j ∈ Finset.Icc 1 (k - 1), j = (k - 1) * k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hmem : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]; omega
      have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show m + 1 - 1 = m by omega, hsplit, Finset.sum_insert hmem, mul_add, ih]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [show r + 2 - 1 = r + 1 by omega]
      ring
  have h1 : ∑ j ∈ Finset.Icc 1 (k - 1), 2 ^ (k - 1) * j = 2 ^ (k - 2) * (k ^ 2 - k) := by
    rw [← Finset.mul_sum]
    have hpow : 2 ^ (k - 1) = 2 ^ (k - 2) * 2 := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    rw [hpow, mul_assoc, hsum_j]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show m + 2 - 1 = m + 1 by omega]
    zify [show m + 2 ≤ (m + 2) ^ 2 by nlinarith]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow : 2 ^ (m + 2 - 1) = 2 ^ m * 2 := by
    rw [show m + 2 - 1 = m + 1 by omega, pow_succ]
  rw [hpow, show m + 2 - 2 = m by omega]
  simp only [sortedWaveComp]
  have hle : m + 2 ≤ (m + 2) ^ 2 := by nlinarith
  zify [hle]
  ring

/-! ### Constructive refutations of three imprecise complexity claims in `arXiv:2505.13552` -/

private theorem blockSwap_eq_swap_arr {α : Type u} (s : Array α) (m p : ℕ)
    (hmp : m < p) (hp : p < s.size) :
    (blockSwap s m p p (le_of_lt hmp) (le_refl p) hp).arr = s.swap m p (by omega) hp := by
  apply Array.ext
  · rw [blockSwap_size, Array.size_swap]
  · intro k hk1 hk2
    rw [Array.size_swap] at hk2
    rw [blockSwap_get s m p p (le_of_lt hmp) (le_refl p) hp k hk2]
    have hne : p ≠ m := by omega
    simp [hne]

/-- Exact evaluation helper: `downwave` with `s = 1` when `s[endIdx]` is strictly less than every
element in `[start, endIdx)`. -/
private theorem downwave_single_min_right (s : Array ℕ) (start endIdx : ℕ)
    (h1 : start < endIdx) (h2 : endIdx < s.size)
    (hgt : ∀ k, start ≤ k → (hk : k < endIdx) → s[endIdx]'h2 < s[k]'(by omega)) :
    let s' := s.swap start endIdx (by omega) h2
    let sub := upwave (StrictLtOf (· ≤ ·)) s' (start + 1) endIdx (by omega)
      (by rw [Array.size_swap]; exact h2)
    let res := downwave (StrictLtOf (· ≤ ·)) s start endIdx endIdx (le_of_lt h1) (le_refl endIdx) h2
    res.arr = sub.arr ∧
    res.stats.comparisons = (endIdx - start) + sub.stats.comparisons ∧
    res.stats.maxDownwaveDepth = sub.stats.maxDownwaveDepth + 1 ∧
    res.stats.maxDepth = sub.stats.maxDepth + 1 := by
  dsimp only
  have hp : endIdx + (endIdx - endIdx) / 2 = endIdx := by omega
  have hpart : partition (StrictLtOf (· ≤ ·)) s start endIdx endIdx h2 (by omega) =
      ⟨s, start, endIdx - start, 0⟩ := by
    refine partition_of_all_gt (StrictLtOf (· ≤ ·)) s start endIdx endIdx h2 (by omega)
      (le_of_lt h1) ?_ ?_
    · intro k hk1 hk2
      rw [strictLtOf_eq_true_iff]
      exact Nat.not_le_of_gt (hgt k hk1 hk2)
    · intro k hk1 hk2
      rw [Bool.eq_false_iff, ne_eq, strictLtOf_eq_true_iff, not_not]
      exact le_of_lt (hgt k hk1 hk2)
  have hm_l : (partition (StrictLtOf (· ≤ ·)) s start endIdx
      (endIdx + (endIdx - endIdx) / 2) (by omega) (by omega)).split = start := by
    simp only [hp, hpart]
  rw [downwave_eq_left_upwave h1 hm_l hp]
  dsimp only
  have hbs_arr : (blockSwap (partition (StrictLtOf (· ≤ ·)) s start endIdx
      (endIdx + (endIdx - endIdx) / 2) (by omega) (by omega)).arr
      (partition (StrictLtOf (· ≤ ·)) s start endIdx
        (endIdx + (endIdx - endIdx) / 2) (by omega) (by omega)).split
      endIdx (endIdx + (endIdx - endIdx) / 2) (by omega) (by omega)
      (by rw [partition_size]; omega)).arr = s.swap start endIdx (by omega) h2 := by
    simp only [hp, hpart]
    exact blockSwap_eq_swap_arr s start endIdx h1 h2
  have hsub_eq : upwave (StrictLtOf (· ≤ ·))
      (blockSwap (partition (StrictLtOf (· ≤ ·)) s start endIdx
        (endIdx + (endIdx - endIdx) / 2) (by omega) (by omega)).arr
        (partition (StrictLtOf (· ≤ ·)) s start endIdx
          (endIdx + (endIdx - endIdx) / 2) (by omega) (by omega)).split
        endIdx (endIdx + (endIdx - endIdx) / 2) (by omega) (by omega)
        (by rw [partition_size]; omega)).arr
      ((partition (StrictLtOf (· ≤ ·)) s start endIdx
        (endIdx + (endIdx - endIdx) / 2) (by omega) (by omega)).split + 1)
      endIdx (by omega) (by rw [blockSwap_size, partition_size]; exact h2) =
      upwave (StrictLtOf (· ≤ ·)) (s.swap start endIdx (by omega) h2) (start + 1) endIdx
        (by omega) (by rw [Array.size_swap]; exact h2) := by
    conv_lhs =>
      rw [upwave_congr_arr hbs_arr (h2' := by rw [Array.size_swap]; exact h2)]
    congr 1
    exact congrArg (· + 1) hm_l
  have hpc : (partition (StrictLtOf (· ≤ ·)) s start endIdx
      (endIdx + (endIdx - endIdx) / 2) (by omega) (by omega)).comparisons = endIdx - start := by
    simp only [hp, hpart]
  simp only [hsub_eq, hpc, WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
    WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
    WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.add_zero, Nat.zero_max,
    and_self]

/-- Exact evaluation helper: `downwave` with `s = 2` (`endIdx = sortedStart + 1`, so
`p = sortedStart`) when `s[sortedStart]` is strictly less than every element in
`[start, sortedStart)`. -/
private theorem downwave_pair_min_left (s : Array ℕ) (start sortedStart : ℕ)
    (h1 : start < sortedStart) (h2 : sortedStart + 1 < s.size)
    (hgt : ∀ k, start ≤ k → (hk : k < sortedStart) → s[sortedStart]'(by omega) < s[k]'(by omega)) :
    let s' := s.swap start sortedStart (by omega) (by omega)
    let sub := upwave (StrictLtOf (· ≤ ·)) s' (start + 1) (sortedStart + 1) (by omega)
      (by rw [Array.size_swap]; exact h2)
    let res := downwave (StrictLtOf (· ≤ ·)) s start sortedStart (sortedStart + 1)
      (le_of_lt h1) (by omega) h2
    res.arr = sub.arr ∧
    res.stats.comparisons = (sortedStart - start) + sub.stats.comparisons ∧
    res.stats.maxDownwaveDepth = sub.stats.maxDownwaveDepth + 1 ∧
    res.stats.maxDepth = sub.stats.maxDepth + 1 := by
  dsimp only
  have hp : sortedStart + (sortedStart + 1 - sortedStart) / 2 = sortedStart := by omega
  have hpart : partition (StrictLtOf (· ≤ ·)) s start sortedStart sortedStart
      (by omega) (by omega) = ⟨s, start, sortedStart - start, 0⟩ := by
    refine partition_of_all_gt (StrictLtOf (· ≤ ·)) s start sortedStart sortedStart
      (by omega) (by omega) (le_of_lt h1) ?_ ?_
    · intro k hk1 hk2
      rw [strictLtOf_eq_true_iff]
      exact Nat.not_le_of_gt (hgt k hk1 hk2)
    · intro k hk1 hk2
      rw [Bool.eq_false_iff, ne_eq, strictLtOf_eq_true_iff, not_not]
      exact le_of_lt (hgt k hk1 hk2)
  have hm_l : (partition (StrictLtOf (· ≤ ·)) s start sortedStart
      (sortedStart + (sortedStart + 1 - sortedStart) / 2)
      (by omega) (by omega)).split = start := by
    simp only [hp, hpart]
  rw [downwave_eq_left_upwave h1 hm_l hp]
  dsimp only
  have hbs_arr : (blockSwap (partition (StrictLtOf (· ≤ ·)) s start sortedStart
      (sortedStart + (sortedStart + 1 - sortedStart) / 2) (by omega) (by omega)).arr
      (partition (StrictLtOf (· ≤ ·)) s start sortedStart
        (sortedStart + (sortedStart + 1 - sortedStart) / 2) (by omega) (by omega)).split
      sortedStart (sortedStart + (sortedStart + 1 - sortedStart) / 2) (by omega) (by omega)
      (by rw [partition_size]; omega)).arr = s.swap start sortedStart (by omega) (by omega) := by
    simp only [hp, hpart]
    exact blockSwap_eq_swap_arr s start sortedStart h1 (by omega)
  have hsub_eq : upwave (StrictLtOf (· ≤ ·))
      (blockSwap (partition (StrictLtOf (· ≤ ·)) s start sortedStart
        (sortedStart + (sortedStart + 1 - sortedStart) / 2) (by omega) (by omega)).arr
        (partition (StrictLtOf (· ≤ ·)) s start sortedStart
          (sortedStart + (sortedStart + 1 - sortedStart) / 2) (by omega) (by omega)).split
        sortedStart (sortedStart + (sortedStart + 1 - sortedStart) / 2) (by omega) (by omega)
        (by rw [partition_size]; omega)).arr
      ((partition (StrictLtOf (· ≤ ·)) s start sortedStart
        (sortedStart + (sortedStart + 1 - sortedStart) / 2) (by omega) (by omega)).split + 1)
      (sortedStart + 1) (by omega) (by rw [blockSwap_size, partition_size]; exact h2) =
      upwave (StrictLtOf (· ≤ ·)) (s.swap start sortedStart (by omega) (by omega))
        (start + 1) (sortedStart + 1) (by omega) (by rw [Array.size_swap]; exact h2) := by
    conv_lhs =>
      rw [upwave_congr_arr hbs_arr (h2' := by rw [Array.size_swap]; exact h2)]
    congr 1
    exact congrArg (· + 1) hm_l
  have hpc : (partition (StrictLtOf (· ≤ ·)) s start sortedStart
      (sortedStart + (sortedStart + 1 - sortedStart) / 2) (by omega) (by omega)).comparisons =
      sortedStart - start := by
    simp only [hp, hpart]
  simp only [hsub_eq, hpc, WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
    WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
    WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.add_zero, Nat.zero_max,
    and_self]

/-- Constructive refutation of the claim that sorted inputs maximize Basic Wave Sort's comparisons
(`main.tex:333, 376`): on the reversed length-`4` array `#[3, 2, 1, 0]` (`n = 2^2`), Basic Wave
Sort performs `6` comparisons, strictly exceeding `C_w(4) = 4`. -/
theorem sorted_not_worst_case_4 :
    let s : Array ℕ := #[3, 2, 1, 0]
    let res := waveSort (StrictLtOf (· ≤ ·)) s
    res.stats.comparisons = 6 ∧
    sortedWaveComp 2 = 4 ∧
    sortedWaveComp 2 < res.stats.comparisons ∧
    res.stats.maxDownwaveDepth = 3 ∧
    res.stats.maxDepth = 7 := by
  have hws : waveSort (StrictLtOf (· ≤ ·)) (#[3, 2, 1, 0] : Array ℕ) =
      upwave (StrictLtOf (· ≤ ·)) #[3, 2, 1, 0] 0 3 (by omega) (by decide) :=
    waveSort_of_two_le_size (StrictLtOf (· ≤ ·)) (#[3, 2, 1, 0] : Array ℕ) (by decide)
  have hd1 := downwave_single_min_right #[3, 2, 1, 0] 2 3 (by omega) (by decide)
    (fun k hk1 hk2 => by interval_cases k; simp)
  dsimp only at hd1
  have hsw1 : (#[3, 2, 1, 0] : Array ℕ).swap 2 3 (by decide) (by decide) = #[3, 2, 0, 1] := by
    decide
  have hu_s1 : upwave (StrictLtOf (· ≤ ·))
      ((#[3, 2, 1, 0] : Array ℕ).swap 2 3 (by decide) (by decide))
      3 3 (by omega) (by decide) = ⟨#[3, 2, 0, 1], WaveStats.zero.enterUpwave⟩ := by
    rw [upwave_congr_arr hsw1 (h2' := by decide)]
    exact upwave_eq_single ..
  have hu2 := upwave_sorted_pow2 (StrictLtOf (· ≤ ·)) 1 #[0, 1, 2, 3] 2 3
    (by omega) (by decide) (le_refl 1) (by decide)
    (fun i j hi hj hi1 hij hj2 => by
      rw [Bool.eq_false_iff, ne_eq, strictLtOf_eq_true_iff, not_not]
      have hi2 : i = 2 := by omega
      have hj3 : j = 3 := by omega
      subst hi2 hj3
      simp)
  dsimp only at hu2
  have hd3 := downwave_single_min_right #[0, 2, 3, 1] 2 3 (by omega) (by decide)
    (fun k hk1 hk2 => by interval_cases k; simp)
  dsimp only at hd3
  have hsw3 : (#[0, 2, 3, 1] : Array ℕ).swap 2 3 (by decide) (by decide) = #[0, 2, 1, 3] := by
    decide
  have hu_s3 : upwave (StrictLtOf (· ≤ ·))
      ((#[0, 2, 3, 1] : Array ℕ).swap 2 3 (by decide) (by decide))
      3 3 (by omega) (by decide) = ⟨#[0, 2, 1, 3], WaveStats.zero.enterUpwave⟩ := by
    rw [upwave_congr_arr hsw3 (h2' := by decide)]
    exact upwave_eq_single ..
  have hd4 := downwave_pair_min_left #[0, 2, 1, 3] 1 2 (by omega) (by decide)
    (fun k hk1 hk2 => by interval_cases k; simp)
  dsimp only at hd4
  have hsw4 : (#[0, 2, 1, 3] : Array ℕ).swap 1 2 (by decide) (by decide) = #[0, 1, 2, 3] := by
    decide
  have hcongr4 : upwave (StrictLtOf (· ≤ ·))
      ((#[0, 2, 1, 3] : Array ℕ).swap 1 2 (by decide) (by decide)) 2 3 (by omega) (by decide) =
      upwave (StrictLtOf (· ≤ ·)) #[0, 1, 2, 3] 2 3 (by omega) (by decide) :=
    upwave_congr_arr hsw4
  have hu1_unfold : upwave (StrictLtOf (· ≤ ·)) #[0, 2, 3, 1] 1 3 (by omega) (by decide) =
      let r1 := downwave (StrictLtOf (· ≤ ·)) #[0, 2, 3, 1] 2 3 3 (by omega) (by omega) (by decide)
      let r2 := downwave (StrictLtOf (· ≤ ·)) r1.arr 1 2 3 (by omega) (by omega)
        (by rw [downwave_size]; decide)
      ⟨r2.arr, (r1.stats.seq r2.stats).enterUpwave⟩ := by
    rw [upwave_eq_step _ _ 1 3 (by omega) (by decide)]
    rw [upwaveLoop_eq_break _ _ 1 3 3 2 (by omega) (by omega) (by omega) (by decide)
      (by omega) (by omega)]
  have hr3_arr : (downwave (StrictLtOf (· ≤ ·)) #[0, 2, 3, 1] 2 3 3
      (by omega) (by omega) (by decide)).arr = #[0, 2, 1, 3] := by
    rw [hd3.1, hu_s3]
  have hu1_stats :
      let r := upwave (StrictLtOf (· ≤ ·)) #[0, 2, 3, 1] 1 3 (by omega) (by decide)
      r.stats.comparisons = 3 ∧ r.stats.maxDownwaveDepth = 2 ∧ r.stats.maxDepth = 5 := by
    dsimp only
    rw [hu1_unfold]; dsimp only
    rw [downwave_congr_arr hr3_arr (h3' := by decide)]
    simp only [WaveStats.enterUpwave_comparisons, WaveStats.seq_comparisons,
      WaveStats.enterUpwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
      WaveStats.enterUpwave_maxDepth, WaveStats.seq_maxDepth]
    rw [hd3.2.1, hd3.2.2.1, hd3.2.2.2, hu_s3, hd4.2.1, hd4.2.2.1, hd4.2.2.2, hcongr4,
      hu2.2.1, hu2.2.2.2.2.1, hu2.2.2.2.2.2]
    decide
  have hd2 := downwave_pair_min_left #[3, 2, 0, 1] 0 2 (by omega) (by decide)
    (fun k hk1 hk2 => by interval_cases k <;> simp)
  dsimp only at hd2
  have hsw2 : (#[3, 2, 0, 1] : Array ℕ).swap 0 2 (by decide) (by decide) = #[0, 2, 3, 1] := by
    decide
  have hcongr2 : upwave (StrictLtOf (· ≤ ·))
      ((#[3, 2, 0, 1] : Array ℕ).swap 0 2 (by decide) (by decide)) 1 3 (by omega) (by decide) =
      upwave (StrictLtOf (· ≤ ·)) #[0, 2, 3, 1] 1 3 (by omega) (by decide) :=
    upwave_congr_arr hsw2
  have hu0_unfold : upwave (StrictLtOf (· ≤ ·)) #[3, 2, 1, 0] 0 3 (by omega) (by decide) =
      let r1 := downwave (StrictLtOf (· ≤ ·)) #[3, 2, 1, 0] 2 3 3 (by omega) (by omega) (by decide)
      let r2 := downwave (StrictLtOf (· ≤ ·)) r1.arr 0 2 3 (by omega) (by omega)
        (by rw [downwave_size]; decide)
      ⟨r2.arr, (r1.stats.seq r2.stats).enterUpwave⟩ := by
    rw [upwave_eq_step _ _ 0 3 (by omega) (by decide)]
    rw [upwaveLoop_eq_break _ _ 0 3 3 2 (by omega) (by omega) (by omega) (by decide)
      (by omega) (by omega)]
  have hr1_arr : (downwave (StrictLtOf (· ≤ ·)) #[3, 2, 1, 0] 2 3 3
      (by omega) (by omega) (by decide)).arr = #[3, 2, 0, 1] := by
    rw [hd1.1, hu_s1]
  dsimp only
  rw [hws, hu0_unfold]; dsimp only
  rw [downwave_congr_arr hr1_arr (h3' := by decide)]
  simp only [WaveStats.enterUpwave_comparisons, WaveStats.seq_comparisons,
    WaveStats.enterUpwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
    WaveStats.enterUpwave_maxDepth, WaveStats.seq_maxDepth]
  rw [hd1.2.1, hd1.2.2.1, hd1.2.2.2, hu_s1, hd2.2.1, hd2.2.2.1, hd2.2.2.2, hcongr2,
    hu1_stats.1, hu1_stats.2.1, hu1_stats.2.2]
  decide

/-- Parametric family `#[0, ..., i - 1, i + 1, ..., 5, i, 6]` (`n = 7`): starting at `start = i`
(`i ≤ 4`), `upwave` swaps `i` into position `i` via `downwave(i, 5, 6)` and recurses to
`upwave(i + 1, 6)`, adding `+1` to `maxDownwaveDepth` and `+2` to `maxDepth` at each of the `5`
steps. -/
private def depthWitnessArr (i : ℕ) : Array ℕ :=
  Array.ofFn fun k : Fin 7 =>
    if k.val < i then k.val
    else if k.val < 5 then k.val + 1
    else if k.val = 5 then i
    else 6

private theorem depthWitnessArr_size (i : ℕ) : (depthWitnessArr i).size = 7 := by
  simp [depthWitnessArr]

private theorem depthWitnessArr_swap (i : ℕ) (hi : i ≤ 4) :
    (depthWitnessArr i).swap i 5 (by rw [depthWitnessArr_size]; omega)
      (by rw [depthWitnessArr_size]; omega) = depthWitnessArr (i + 1) := by
  apply Array.ext
  · simp [depthWitnessArr_size]
  · intro k hk1 hk2
    rw [depthWitnessArr_size] at hk2
    have h1 : k < 7 := hk2
    rw [Array.getElem_swap]
    simp only [depthWitnessArr, Array.getElem_ofFn]
    split_ifs <;> omega

private theorem upwave_depthWitnessArr : ∀ d i, (hi : i + d = 5) →
    let res := upwave (StrictLtOf (· ≤ ·)) (depthWitnessArr i) i 6 (by omega)
      (by rw [depthWitnessArr_size]; omega)
    res.arr = depthWitnessArr 5 ∧
    res.stats.comparisons = (d + 1) * (d + 2) / 2 ∧
    res.stats.maxDownwaveDepth = d + 1 ∧
    res.stats.maxDepth = 2 * d + 3 := by
  intro d
  induction d with
  | zero =>
    intro i hi
    dsimp only
    have hi5 : i = 5 := by omega
    subst hi5
    have h := upwave_sorted_pow2 (StrictLtOf (· ≤ ·)) 1 (depthWitnessArr 5) 5 6
      (by omega) (by rw [depthWitnessArr_size]; omega) (le_refl 1) (by decide)
      (fun a b ha hb ha1 hab hb2 => by
        rw [Bool.eq_false_iff, ne_eq, strictLtOf_eq_true_iff, not_not]
        have ha' : a = 5 := by omega
        have hb' : b = 6 := by omega
        subst ha' hb'
        simp only [depthWitnessArr, Array.getElem_ofFn]
        simp)
    dsimp only at h
    exact ⟨h.1, by rw [h.2.1]; decide, h.2.2.2.2.1, h.2.2.2.2.2⟩
  | succ d ih =>
    intro i hi
    dsimp only
    have hi4 : i ≤ 4 := by omega
    have hlt : i < 6 := by omega
    rw [upwave_eq_step _ _ i 6 hlt (by rw [depthWitnessArr_size]; omega)]
    dsimp only
    rw [upwaveLoop_eq_break _ _ i 6 6 5 (by omega) (by omega) (le_refl 6)
      (by rw [depthWitnessArr_size]; omega) (by omega) (by omega)]
    dsimp only
    have hd1 := downwave_sorted_mersenne (StrictLtOf (· ≤ ·)) 1 (depthWitnessArr i) 5 6 6
      (by omega) (le_refl 6) (by rw [depthWitnessArr_size]; omega) (le_refl 1) (by decide)
      (fun a b ha hb ha1 hab hb2 => by
        rw [Bool.eq_false_iff, ne_eq, strictLtOf_eq_true_iff, not_not]
        have ha' : a = 5 := by omega
        have hb' : b = 6 := by omega
        subst ha' hb'
        simp only [depthWitnessArr, Array.getElem_ofFn]
        split_ifs <;> omega)
    dsimp only at hd1
    have hsub1 : ∀ h1' h2', upwave (StrictLtOf (· ≤ ·)) (depthWitnessArr i) 5 (6 - 1) h1' h2' =
        ⟨depthWitnessArr i, WaveStats.zero.enterUpwave⟩ := fun h1' h2' =>
      upwave_eq_single' _ _ 5 (6 - 1) h1' h2' (by omega)
    have hr1_arr : (downwave (StrictLtOf (· ≤ ·)) (depthWitnessArr i) 5 6 6
        (by omega) (le_refl 6) (by rw [depthWitnessArr_size]; omega)).arr = depthWitnessArr i := by
      rw [hd1.1, hsub1]
    rw [downwave_congr_arr hr1_arr (h3' := by rw [depthWitnessArr_size]; omega)]
    have hd2 := downwave_pair_min_left (depthWitnessArr i) i 5 (by omega)
      (by rw [depthWitnessArr_size]; omega)
      (fun k hk1 hk2 => by
        simp only [depthWitnessArr, Array.getElem_ofFn]
        split_ifs <;> omega)
    dsimp only at hd2
    have hsw := depthWitnessArr_swap i hi4
    have hcongr2 : ∀ h1' h2' h1'' h2'', upwave (StrictLtOf (· ≤ ·))
        ((depthWitnessArr i).swap i 5 h1' h2') (i + 1) (5 + 1) h1'' h2'' =
        upwave (StrictLtOf (· ≤ ·)) (depthWitnessArr (i + 1)) (i + 1) 6 (by omega)
          (by rw [depthWitnessArr_size]; omega) := fun _ _ _ _ =>
      upwave_congr_arr hsw
    have hrec := ih (i + 1) (by omega)
    dsimp only at hrec
    simp only [WaveStats.enterUpwave_comparisons, WaveStats.seq_comparisons,
      WaveStats.enterUpwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
      WaveStats.enterUpwave_maxDepth, WaveStats.seq_maxDepth]
    rw [hd1.2.1, hd1.2.2.2.2.1, hd1.2.2.2.2.2, hsub1, hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2,
      hcongr2, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2]
    refine ⟨rfl, ?_, by simp, by simp; omega⟩
    have hev : Even ((d + 1) * (d + 2)) := by
      rcases Nat.even_or_odd d with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨(d + 1) * (c + 1), by rw [hc]; ring⟩
      · exact ⟨(c + 1) * (d + 2), by rw [hc]; ring⟩
    obtain ⟨q, hq⟩ := hev
    have hq1 : (d + 1) * (d + 2) = 2 * q := by linarith
    have hq2 : (d + 1 + 1) * (d + 1 + 2) = 2 * (q + (d + 2)) := by linarith
    simp only [WaveStats.enterUpwave_comparisons, WaveStats.zero_comparisons]
    rw [hq1, hq2]
    omega

/-- Constructive refutation of the worst-case stack-depth bound `(< (log₂² n + log₂ n) / 2)` on
`main.tex:339-342` (and a second refutation of sorted-is-worst-case comparisons): on
`#[1, 2, 3, 4, 5, 0, 6]` (`n = 7`), Basic Wave Sort reaches `maxDownwaveDepth = 6` and
`maxDepth = 13`, both strictly exceeding `(log₂² 7 + log₂ 7) / 2 < 6`, and performs `21`
comparisons, strictly exceeding `C_w(7) = (7 / 4) * ((log₂ 7)² - log₂ (7 / 4))`. -/
theorem stack_depth_exceeds_paper_bound_7 :
    let s : Array ℕ := #[1, 2, 3, 4, 5, 0, 6]
    let res := waveSort (StrictLtOf (· ≤ ·)) s
    res.stats.maxDownwaveDepth = 6 ∧
    res.stats.maxDepth = 13 ∧
    res.stats.comparisons = 21 ∧
    ((Real.logb 2 7) ^ 2 + Real.logb 2 7) / 2 < (res.stats.maxDownwaveDepth : ℝ) ∧
    (7 / 4 : ℝ) * ((Real.logb 2 7) ^ 2 - Real.logb 2 (7 / 4)) < (res.stats.comparisons : ℝ) := by
  have hs_eq : (#[1, 2, 3, 4, 5, 0, 6] : Array ℕ) = depthWitnessArr 0 := by decide
  have hup : waveSort (StrictLtOf (· ≤ ·)) (#[1, 2, 3, 4, 5, 0, 6] : Array ℕ) =
      upwave (StrictLtOf (· ≤ ·)) (depthWitnessArr 0) 0 6 (by omega)
        (by rw [depthWitnessArr_size]; omega) := by
    rw [waveSort_of_two_le_size (StrictLtOf (· ≤ ·)) _ (by decide)]
    exact upwave_congr_arr hs_eq
  have h := upwave_depthWitnessArr 5 0 rfl
  dsimp only at h
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog7_lt : Real.logb 2 (7 : ℝ) < 3 := by
    have hlt : Real.logb 2 (7 : ℝ) < Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_pow, hlog2, mul_one] at hlt
    simpa using hlt
  have hlog7_nn : 0 ≤ Real.logb 2 (7 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
  have hlog74_nn : 0 ≤ Real.logb 2 (7 / 4 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
  dsimp only
  rw [hup, h.2.1, h.2.2.1, h.2.2.2]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · push_cast
    nlinarith
  · push_cast
    nlinarith

/-- Constructive refutation of the Abstract's `O(log n)` space-complexity claim (`main.tex:41`):
for every linear bound `C * k + D`, there exists a sorted array of length `2^k` on which Basic
Wave Sort's `downwave` call-stack depth (hence total call-stack depth) strictly exceeds
`C * k + D`. -/
theorem stack_depth_not_logarithmic (C D : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧
      ∃ s : Array ℕ, s.size = 2 ^ k ∧
        C * k + D < (waveSort (StrictLtOf (· ≤ ·)) s).stats.maxDownwaveDepth ∧
        C * k + D < (waveSort (StrictLtOf (· ≤ ·)) s).stats.maxDepth := by
  set k := 2 * C + 2 * D + 3
  refine ⟨k, by omega, Array.ofFn (fun i : Fin (2 ^ k) => i.val), by simp, ?_⟩
  have hord : ∀ i j (hi : i < (Array.ofFn (fun t : Fin (2 ^ k) => t.val)).size)
      (hj : j < (Array.ofFn (fun t : Fin (2 ^ k) => t.val)).size),
      i < j → StrictLtOf (· ≤ ·)
        ((Array.ofFn (fun t : Fin (2 ^ k) => t.val))[j]'hj)
        ((Array.ofFn (fun t : Fin (2 ^ k) => t.val))[i]'hi) = false := by
    intro i j hi hj hij
    rw [Bool.eq_false_iff, ne_eq, strictLtOf_eq_true_iff, not_not]
    simp only [Array.getElem_ofFn]
    omega
  have h := waveSort_sorted_pow2_exact (StrictLtOf (· ≤ ·))
    (Array.ofFn (fun t : Fin (2 ^ k) => t.val)) k (by omega) (by simp) hord
  rw [h.2.2.2.2.1, h.2.2.2.2.2]
  have hquad : 2 * (C * k + D) < k * (k - 1) := by
    have hk_def : k = 2 * C + 2 * D + 3 := rfl
    have hk_eq : k - 1 = 2 * C + 2 * D + 2 := by omega
    rw [hk_eq]
    nlinarith
  have hquad2 : k * (k - 1) ≤ k * (k + 1) := Nat.mul_le_mul_left k (by omega)
  omega

end Papers.arxiv_2505_13552
