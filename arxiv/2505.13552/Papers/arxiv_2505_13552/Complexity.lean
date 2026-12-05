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
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Worst-Case Complexity Bounds for Basic Wave Sort

This module establishes the rigorous worst-case comparison and call-stack depth upper bounds for
Basic Wave Sort (Section 2, `main.tex:317-342`) for arbitrary inputs and arbitrary comparators:

* Comparisons: `≤ 3 * (n - 1) * Nat.log 2 n * Nat.clog 2 n` (`O(n (log₂ n)²)`), packaged both as
  a direct integer bound, an asymptotic `Asymptotics.IsBigO` theorem, and a
  `Cslib.Query.UpperBound` certificate on `waveSortQuery`.
* Call-stack depth: `maxDownwaveDepth ≤ 3 * Nat.log 2 n * Nat.clog 2 n` and
  `maxDepth ≤ 3 * Nat.log 2 n * (Nat.clog 2 n + 1) + 1` (`O((log₂ n)²)`).

Exact power-of-two sorted-input formulas, Table 1/3 summation identities, and constructive
refutations of the paper's imprecise worst-case and `O(log n)` stack-depth claims live in
`Papers.arxiv_2505_13552.ExactAnalysis`.

## Main definitions

* `Papers.arxiv_2505_13552.waveStep`: Worst-case subproblem-size reduction `(3 * n + 3) / 4`.
* `Papers.arxiv_2505_13552.dwDepthBound`: Halving depth bound for `downwave`.
* `Papers.arxiv_2505_13552.waveLeafCap`: Maximum leaf `upwave` size spawned by `downwave`.
* `Papers.arxiv_2505_13552.waveRank`: Recursive rank counting `waveStep` iterations down to `≤ 3`.

## Main results

* `Papers.arxiv_2505_13552.waveSort_comparisons_le`: Universal `O(n log² n)` comparison bound.
* `Papers.arxiv_2505_13552.waveSort_maxDownwaveDepth_le` and
  `Papers.arxiv_2505_13552.waveSort_maxDepth_le`: Universal `O(log² n)` call-stack depth bounds.
* `Papers.arxiv_2505_13552.waveSortQuery_upperBound`: `Cslib.Query.UpperBound` certificate for
  `waveSortQuery`.
* `Papers.arxiv_2505_13552.waveSort_comparisons_isBigO` and
  `Papers.arxiv_2505_13552.waveSort_maxDepth_isBigO`: Asymptotic `Asymptotics.IsBigO` bounds.
-/

public section

namespace Papers.arxiv_2505_13552

open Cslib.Query

universe u

/-! ### Arithmetic bounding functions for universal `O(n log² n)` / `O(log² n)` complexity -/

/-- One-step reduction of maximum subproblem size in `upwave` (`N ↦ (3N + 3) / 4`). -/
@[expose] def waveStep (n : ℕ) : ℕ := (3 * n + 3) / 4

/-- Halving depth bound for `downwave` on a sorted tail of length `s`. -/
@[expose] def dwDepthBound (s : ℕ) : ℕ :=
  if s ≤ 1 then 1 else Nat.clog 2 s

/-- Maximum leaf `upwave` size spawned by `downwave` with `u` unsorted and `s` sorted elements. -/
@[expose] def waveLeafCap (s u : ℕ) : ℕ :=
  if s ≤ 1 then u else u + 1

/-- Number of recursive `upwave` levels bounded via `waveStep`. -/
@[expose] def waveRank (n : ℕ) : ℕ :=
  if n < 2 then 0
  else if n = 2 then 1
  else if n = 3 then 2
  else 1 + waveRank (waveStep n)
termination_by n
decreasing_by
  unfold waveStep
  omega

theorem waveStep_mono : Monotone waveStep := by
  intro a b h
  unfold waveStep
  omega

theorem waveStep_lt {n : ℕ} (hn : 4 ≤ n) : waveStep n < n := by
  unfold waveStep; omega

theorem waveStep_iter3_le_half {n : ℕ} (hn : 12 ≤ n) :
    waveStep (waveStep (waveStep n)) ≤ n / 2 := by
  by_cases h29 : n < 29
  · interval_cases n <;> decide
  · unfold waveStep; omega

private theorem one_le_clog_two {b : ℕ} (hb : 2 ≤ b) : 1 ≤ Nat.clog 2 b := by
  by_contra h
  have h0 : Nat.clog 2 b = 0 := by omega
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) b
  rw [h0] at hpow
  simp at hpow
  omega

private theorem two_le_clog_two {b : ℕ} (hb : 3 ≤ b) : 2 ≤ Nat.clog 2 b := by
  by_contra h
  have h1 : Nat.clog 2 b ≤ 1 := by omega
  have hpow := (Nat.le_pow_clog (by decide : 1 < 2) b).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) h1)
  simp at hpow
  omega

theorem dwDepthBound_mono : Monotone dwDepthBound := by
  intro a b h
  unfold dwDepthBound
  split_ifs with h1 h2
  · exact le_rfl
  · exact one_le_clog_two (by omega)
  · omega
  · exact Nat.clog_mono_right 2 h

theorem dwDepthBound_pos (s : ℕ) : 1 ≤ dwDepthBound s := by
  unfold dwDepthBound
  split_ifs with h
  · exact le_rfl
  · exact one_le_clog_two (by omega)

theorem dwDepthBound_le_two_of_le_two {s : ℕ} (hs : s ≤ 2) : dwDepthBound s = 1 := by
  unfold dwDepthBound
  split_ifs with h
  · rfl
  · have hs2 : s = 2 := by omega
    subst hs2
    decide

theorem dwDepthBound_half_add_one {s : ℕ} (hs : 3 ≤ s) :
    dwDepthBound (s / 2) + 1 ≤ dwDepthBound s := by
  have hclog_ge : 2 ≤ Nat.clog 2 s := two_le_clog_two hs
  have h1 : ¬ (s ≤ 1) := by omega
  unfold dwDepthBound
  simp only [h1, ↓reduceIte]
  split_ifs with hhalf
  · omega
  · have hpow : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by decide) s
    have hsplit : 2 ^ Nat.clog 2 s = 2 * 2 ^ (Nat.clog 2 s - 1) := by
      have : Nat.clog 2 s = (Nat.clog 2 s - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hdiv : s / 2 ≤ 2 ^ (Nat.clog 2 s - 1) := by omega
    have hclog_half : Nat.clog 2 (s / 2) ≤ Nat.clog 2 s - 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).2 hdiv
    omega

theorem waveRank_lt_two {n : ℕ} (hn : n < 2) : waveRank n = 0 := by
  rw [waveRank]; simp [hn]

theorem waveRank_two : waveRank 2 = 1 := by
  rw [waveRank]; simp

theorem waveRank_three : waveRank 3 = 2 := by
  rw [waveRank]; simp

theorem waveRank_step_ge {n : ℕ} (hn : 4 ≤ n) :
    1 + waveRank (waveStep n) = waveRank n := by
  conv_rhs => rw [waveRank]
  split_ifs <;> omega

theorem waveRank_mono : Monotone waveRank := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha2 : a < 2
    · rw [waveRank_lt_two ha2]; exact Nat.zero_le _
    · by_cases ha_eq2 : a = 2
      · subst ha_eq2
        rw [waveRank_two]
        by_cases hb2 : b = 2
        · subst hb2; rw [waveRank_two]
        · by_cases hb3 : b = 3
          · subst hb3; rw [waveRank_three]; omega
          · rw [← waveRank_step_ge (by omega : 4 ≤ b)]; omega
      · by_cases ha_eq3 : a = 3
        · subst ha_eq3
          rw [waveRank_three]
          by_cases hb3 : b = 3
          · subst hb3; rw [waveRank_three]
          · rw [← waveRank_step_ge (by omega : 4 ≤ b)]
            have hstep : 2 ≤ waveStep b := by unfold waveStep; omega
            have h1 : 1 ≤ waveRank (waveStep b) := by
              have := ih 2 (by omega) hstep
              rwa [waveRank_two] at this
            omega
        · have ha4 : 4 ≤ a := by omega
          have hb4 : 4 ≤ b := by omega
          rw [← waveRank_step_ge ha4, ← waveRank_step_ge hb4]
          exact Nat.add_le_add_left (ih (waveStep a) (waveStep_lt ha4) (waveStep_mono hab)) 1

theorem waveRank_le_three_log {n : ℕ} (hn : 2 ≤ n) :
    waveRank n ≤ 3 * Nat.log 2 n := by
  have h4 : waveRank 4 = 3 := by
    rw [← waveRank_step_ge (by omega : 4 ≤ 4)]
    have : waveStep 4 = 3 := rfl
    rw [this, waveRank_three]
  have h5 : waveRank 5 = 4 := by
    rw [← waveRank_step_ge (by omega : 4 ≤ 5)]
    have : waveStep 5 = 4 := rfl
    rw [this, h4]
  have h6 : waveRank 6 = 5 := by
    rw [← waveRank_step_ge (by omega : 4 ≤ 6)]
    have : waveStep 6 = 5 := rfl
    rw [this, h5]
  have h7 : waveRank 7 = 6 := by
    rw [← waveRank_step_ge (by omega : 4 ≤ 7)]
    have : waveStep 7 = 6 := rfl
    rw [this, h6]
  have h8 : waveRank 8 = 6 := by
    rw [← waveRank_step_ge (by omega : 4 ≤ 8)]
    have : waveStep 8 = 6 := rfl
    rw [this, h6]
  have h9 : waveRank 9 = 7 := by
    rw [← waveRank_step_ge (by omega : 4 ≤ 9)]
    have : waveStep 9 = 7 := rfl
    rw [this, h7]
  have h10 : waveRank 10 = 7 := by
    rw [← waveRank_step_ge (by omega : 4 ≤ 10)]
    have : waveStep 10 = 8 := rfl
    rw [this, h8]
  have h11 : waveRank 11 = 8 := by
    rw [← waveRank_step_ge (by omega : 4 ≤ 11)]
    have : waveStep 11 = 9 := rfl
    rw [this, h9]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h12 : n < 12
    · interval_cases n
      · rw [waveRank_two]; decide
      · rw [waveRank_three]; decide
      · rw [h4]; decide
      · rw [h5]; decide
      · rw [h6]; decide
      · rw [h7]; decide
      · rw [h8]; decide
      · rw [h9]; decide
      · rw [h10]; decide
      · rw [h11]; decide
    · have hn12 : 12 ≤ n := by omega
      have hs1 : 4 ≤ waveStep n := by unfold waveStep; omega
      have hs2 : 4 ≤ waveStep (waveStep n) := by unfold waveStep; omega
      have heq : waveRank n = 3 + waveRank (waveStep (waveStep (waveStep n))) := by
        rw [← waveRank_step_ge (by omega : 4 ≤ n),
          ← waveRank_step_ge hs1, ← waveRank_step_ge hs2]
        omega
      have hle_half : waveRank (waveStep (waveStep (waveStep n))) ≤ waveRank (n / 2) :=
        waveRank_mono (waveStep_iter3_le_half hn12)
      have hih : waveRank (n / 2) ≤ 3 * Nat.log 2 (n / 2) := ih (n / 2) (by omega) (by omega)
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
        rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]
      omega

/-! ### Universal worst-case comparison and stack-depth bounds -/

/-- Joint strong-induction proof of the universal comparison, `maxDownwaveDepth`, and `maxDepth`
upper bounds for `downwave` and `upwave`. -/
private theorem basicWave_bounds_aux {α : Type u} (lt : α → α → Bool) :
    ∀ n,
      (∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        let u := sortedStart - start
        let sLen := endIdx - sortedStart + 1
        let w := waveLeafCap sLen u
        let st := (downwave lt s start sortedStart endIdx h1 h2 h3).stats
        st.comparisons ≤ u * (dwDepthBound sLen + waveRank w * dwDepthBound w) ∧
        st.maxDownwaveDepth ≤ dwDepthBound sLen + waveRank w * dwDepthBound w ∧
        st.maxDepth ≤ dwDepthBound sLen + waveRank w * (dwDepthBound w + 1) + 1) ∧
      (∀ (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
        endIdx - start + 1 = n →
        let st := (upwave lt s start endIdx h1 h2).stats
        st.comparisons ≤ (n - 1) * (waveRank n * dwDepthBound n) ∧
        st.maxDownwaveDepth ≤ waveRank n * dwDepthBound n ∧
        st.maxDepth ≤ waveRank n * (dwDepthBound n + 1) + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdown : ∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        let u := sortedStart - start
        let sLen := endIdx - sortedStart + 1
        let w := waveLeafCap sLen u
        let st := (downwave lt s start sortedStart endIdx h1 h2 h3).stats
        st.comparisons ≤ u * (dwDepthBound sLen + waveRank w * dwDepthBound w) ∧
        st.maxDownwaveDepth ≤ dwDepthBound sLen + waveRank w * dwDepthBound w ∧
        st.maxDepth ≤ dwDepthBound sLen + waveRank w * (dwDepthBound w + 1) + 1 := by
      intro s start sortedStart endIdx h1 h2 h3 hspan
      dsimp only
      by_cases hEmpty : sortedStart = start
      · rw [downwave_eq_empty hEmpty]
        have hpos := dwDepthBound_pos (endIdx - sortedStart + 1)
        simp only [WaveStats.enterDownwave_comparisons, WaveStats.zero_comparisons,
          WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.zero_maxDownwaveDepth,
          WaveStats.enterDownwave_maxDepth, WaveStats.zero_maxDepth]
        exact ⟨Nat.zero_le _, by omega, by omega⟩
      · have hne : start < sortedStart := by omega
        set u := sortedStart - start
        set sLen := endIdx - sortedStart + 1
        set w := waveLeafCap sLen u
        have hdw_pos : 1 ≤ dwDepthBound sLen := dwDepthBound_pos sLen
        by_cases hm_r : (partition lt s start sortedStart
            (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega)).split =
            sortedStart
        · by_cases hp_r : sortedStart + (endIdx - sortedStart) / 2 = sortedStart
          · rw [downwave_eq_right_upwave hne hm_r hp_r]
            dsimp only
            set part := partition lt s start sortedStart
              (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega)
            have hpc : part.comparisons = u := partition_comparisons ..
            have hpsz : part.arr.size = s.size := partition_size ..
            have hu_le_w : u ≤ w := by unfold w waveLeafCap; split_ifs <;> omega
            have hsub := (ih u (by omega)).2 part.arr start (sortedStart - 1)
              (by omega) (by rw [hpsz]; omega) (by omega)
            dsimp only at hsub
            have hwr : waveRank u * dwDepthBound u ≤ waveRank w * dwDepthBound w :=
              Nat.mul_le_mul (waveRank_mono hu_le_w) (dwDepthBound_mono hu_le_w)
            have hwr2 : waveRank u * (dwDepthBound u + 1) ≤ waveRank w * (dwDepthBound w + 1) :=
              Nat.mul_le_mul (waveRank_mono hu_le_w)
                (Nat.add_le_add_right (dwDepthBound_mono hu_le_w) 1)
            simp only [WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
              WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
              WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.zero_max]
            refine ⟨?_, ?_, ?_⟩
            · calc part.comparisons + (upwave lt part.arr start (sortedStart - 1)
                    (by omega) (by rw [hpsz]; omega)).stats.comparisons
                  ≤ u + (u - 1) * (waveRank u * dwDepthBound u) := by
                    rw [hpc]; exact Nat.add_le_add_left hsub.1 u
                _ ≤ u * 1 + u * (waveRank w * dwDepthBound w) := by
                    rw [Nat.mul_one]
                    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) hwr) u
                _ ≤ u * (dwDepthBound sLen + waveRank w * dwDepthBound w) := by
                    rw [← Nat.mul_add]
                    exact Nat.mul_le_mul_left u (Nat.add_le_add_right hdw_pos _)
            · calc _ ≤ (upwave lt part.arr start (sortedStart - 1)
                    (by omega) (by rw [hpsz]; omega)).stats.maxDownwaveDepth + 1 := le_rfl
                _ ≤ waveRank u * dwDepthBound u + 1 := Nat.add_le_add_right hsub.2.1 1
                _ ≤ dwDepthBound sLen + waveRank w * dwDepthBound w := by omega
            · calc _ ≤ (upwave lt part.arr start (sortedStart - 1)
                    (by omega) (by rw [hpsz]; omega)).stats.maxDepth + 1 := le_rfl
                _ ≤ waveRank u * (dwDepthBound u + 1) + 1 + 1 := Nat.add_le_add_right hsub.2.2 1
                _ ≤ dwDepthBound sLen + waveRank w * (dwDepthBound w + 1) + 1 := by omega
          · rw [downwave_eq_right_downwave hne hm_r hp_r]
            dsimp only
            set p := sortedStart + (endIdx - sortedStart) / 2
            set part := partition lt s start sortedStart p (by omega) (by omega)
            have hpc : part.comparisons = u := partition_comparisons ..
            have hpsz : part.arr.size = s.size := partition_size ..
            have hsLen3 : 3 ≤ sLen := by omega
            set sL := p - sortedStart
            have hsL_le : sL ≤ sLen / 2 := by omega
            have hdwL : dwDepthBound sL + 1 ≤ dwDepthBound sLen :=
              (Nat.add_le_add_right (dwDepthBound_mono hsL_le) 1).trans
                (dwDepthBound_half_add_one hsLen3)
            have hwL : waveLeafCap sL u ≤ w := by
              unfold w waveLeafCap; split_ifs <;> omega
            have hsub := (ih (p - start) (by omega)).1 part.arr start sortedStart (p - 1)
              h1 (by omega) (by rw [hpsz]; omega) (by omega)
            dsimp only at hsub
            have hwr : waveRank (waveLeafCap sL u) * dwDepthBound (waveLeafCap sL u) ≤
                waveRank w * dwDepthBound w :=
              Nat.mul_le_mul (waveRank_mono hwL) (dwDepthBound_mono hwL)
            have hwr2 : waveRank (waveLeafCap sL u) * (dwDepthBound (waveLeafCap sL u) + 1) ≤
                waveRank w * (dwDepthBound w + 1) :=
              Nat.mul_le_mul (waveRank_mono hwL) (Nat.add_le_add_right (dwDepthBound_mono hwL) 1)
            have hsL_eq : p - 1 - sortedStart + 1 = sL := by omega
            rw [hsL_eq] at hsub
            simp only [WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
              WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
              WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.zero_max]
            refine ⟨?_, ?_, ?_⟩
            · calc part.comparisons + (downwave lt part.arr start sortedStart (p - 1)
                    h1 (by omega) (by rw [hpsz]; omega)).stats.comparisons
                  ≤ u + u * (dwDepthBound sL + waveRank (waveLeafCap sL u) *
                      dwDepthBound (waveLeafCap sL u)) := by
                    rw [hpc]; exact Nat.add_le_add_left hsub.1 u
                _ = u * (1 + dwDepthBound sL + waveRank (waveLeafCap sL u) *
                      dwDepthBound (waveLeafCap sL u)) := by ring
                _ ≤ u * (dwDepthBound sLen + waveRank w * dwDepthBound w) := by
                    exact Nat.mul_le_mul_left u (by omega)
            · calc _ ≤ (downwave lt part.arr start sortedStart (p - 1)
                    h1 (by omega) (by rw [hpsz]; omega)).stats.maxDownwaveDepth + 1 := le_rfl
                _ ≤ (dwDepthBound sL + waveRank (waveLeafCap sL u) *
                      dwDepthBound (waveLeafCap sL u)) + 1 := Nat.add_le_add_right hsub.2.1 1
                _ ≤ dwDepthBound sLen + waveRank w * dwDepthBound w := by omega
            · calc _ ≤ (downwave lt part.arr start sortedStart (p - 1)
                    h1 (by omega) (by rw [hpsz]; omega)).stats.maxDepth + 1 := le_rfl
                _ ≤ (dwDepthBound sL + waveRank (waveLeafCap sL u) *
                      (dwDepthBound (waveLeafCap sL u) + 1) + 1) + 1 :=
                    Nat.add_le_add_right hsub.2.2 1
                _ ≤ dwDepthBound sLen + waveRank w * (dwDepthBound w + 1) + 1 := by omega
        · by_cases hm_l : (partition lt s start sortedStart
              (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega)).split = start
          · by_cases hp_r : sortedStart + (endIdx - sortedStart) / 2 = sortedStart
            · rw [downwave_eq_left_upwave hne hm_l hp_r]
              dsimp only
              set p := sortedStart + (endIdx - sortedStart) / 2
              set part := partition lt s start sortedStart p (by omega) (by omega)
              have hpc : part.comparisons = u := partition_comparisons ..
              have hpsz : part.arr.size = s.size := partition_size ..
              have hpb := partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1
              set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
                (by rw [hpsz]; omega)
              have hbsz : bs.arr.size = s.size := by rw [blockSwap_size, hpsz]
              set nSub := endIdx - (part.split + 1) + 1
              have hnSub_le_w : nSub ≤ w := by
                unfold w waveLeafCap
                have : sLen ≤ 2 := by omega
                split_ifs <;> omega
              have hnSub_pred : nSub - 1 ≤ u := by omega
              have hsub := (ih nSub (by omega)).2 bs.arr (part.split + 1) endIdx
                (by omega) (by rw [hbsz]; exact h3) rfl
              dsimp only at hsub
              have hwr : waveRank nSub * dwDepthBound nSub ≤ waveRank w * dwDepthBound w :=
                Nat.mul_le_mul (waveRank_mono hnSub_le_w) (dwDepthBound_mono hnSub_le_w)
              have hwr2 : waveRank nSub * (dwDepthBound nSub + 1) ≤
                  waveRank w * (dwDepthBound w + 1) :=
                Nat.mul_le_mul (waveRank_mono hnSub_le_w)
                  (Nat.add_le_add_right (dwDepthBound_mono hnSub_le_w) 1)
              simp only [WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
                WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
                WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.add_zero,
                Nat.zero_max]
              refine ⟨?_, ?_, ?_⟩
              · calc part.comparisons + (upwave lt bs.arr (part.split + 1) endIdx
                      (by omega) (by rw [hbsz]; exact h3)).stats.comparisons
                    ≤ u + (nSub - 1) * (waveRank nSub * dwDepthBound nSub) := by
                      rw [hpc]; exact Nat.add_le_add_left hsub.1 u
                  _ ≤ u * 1 + u * (waveRank w * dwDepthBound w) := by
                      rw [Nat.mul_one]
                      exact Nat.add_le_add_left (Nat.mul_le_mul hnSub_pred hwr) u
                  _ ≤ u * (dwDepthBound sLen + waveRank w * dwDepthBound w) := by
                      rw [← Nat.mul_add]
                      exact Nat.mul_le_mul_left u (Nat.add_le_add_right hdw_pos _)
              · calc _ ≤ (upwave lt bs.arr (part.split + 1) endIdx
                      (by omega) (by rw [hbsz]; exact h3)).stats.maxDownwaveDepth + 1 := le_rfl
                  _ ≤ waveRank nSub * dwDepthBound nSub + 1 := Nat.add_le_add_right hsub.2.1 1
                  _ ≤ dwDepthBound sLen + waveRank w * dwDepthBound w := by omega
              · calc _ ≤ (upwave lt bs.arr (part.split + 1) endIdx
                      (by omega) (by rw [hbsz]; exact h3)).stats.maxDepth + 1 := le_rfl
                  _ ≤ waveRank nSub * (dwDepthBound nSub + 1) + 1 + 1 :=
                      Nat.add_le_add_right hsub.2.2 1
                  _ ≤ dwDepthBound sLen + waveRank w * (dwDepthBound w + 1) + 1 := by omega
            · rw [downwave_eq_left_downwave hne hm_l hp_r]
              dsimp only
              set p := sortedStart + (endIdx - sortedStart) / 2
              set part := partition lt s start sortedStart p (by omega) (by omega)
              have hpc : part.comparisons = u := partition_comparisons ..
              have hpsz : part.arr.size = s.size := partition_size ..
              have hpb := partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1
              set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
                (by rw [hpsz]; omega)
              have hbsz : bs.arr.size = s.size := by rw [blockSwap_size, hpsz]
              have hsLen3 : 3 ≤ sLen := by omega
              set sR := endIdx - p
              have hsR_le : sR ≤ sLen / 2 := by omega
              have hdwR : dwDepthBound sR + 1 ≤ dwDepthBound sLen :=
                (Nat.add_le_add_right (dwDepthBound_mono hsR_le) 1).trans
                  (dwDepthBound_half_add_one hsLen3)
              have hwR : waveLeafCap sR u ≤ w := by
                unfold w waveLeafCap; split_ifs <;> omega
              have hsub := (ih (endIdx - (part.split + p - sortedStart + 1) + 1) (by omega)).1
                bs.arr (part.split + p - sortedStart + 1) (p + 1) endIdx
                (by omega) (by omega) (by rw [hbsz]; exact h3) rfl
              dsimp only at hsub
              have huR_eq : p + 1 - (part.split + p - sortedStart + 1) = u := by omega
              have hsR_eq : endIdx - (p + 1) + 1 = sR := by omega
              rw [huR_eq, hsR_eq] at hsub
              have hwr : waveRank (waveLeafCap sR u) * dwDepthBound (waveLeafCap sR u) ≤
                  waveRank w * dwDepthBound w :=
                Nat.mul_le_mul (waveRank_mono hwR) (dwDepthBound_mono hwR)
              have hwr2 : waveRank (waveLeafCap sR u) * (dwDepthBound (waveLeafCap sR u) + 1) ≤
                  waveRank w * (dwDepthBound w + 1) :=
                Nat.mul_le_mul (waveRank_mono hwR) (Nat.add_le_add_right (dwDepthBound_mono hwR) 1)
              simp only [WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
                WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
                WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.add_zero,
                Nat.zero_max]
              refine ⟨?_, ?_, ?_⟩
              · calc part.comparisons + (downwave lt bs.arr (part.split + p - sortedStart + 1)
                      (p + 1) endIdx (by omega) (by omega)
                      (by rw [hbsz]; exact h3)).stats.comparisons
                    ≤ u + u * (dwDepthBound sR + waveRank (waveLeafCap sR u) *
                        dwDepthBound (waveLeafCap sR u)) := by
                      rw [hpc]; exact Nat.add_le_add_left hsub.1 u
                  _ = u * (1 + dwDepthBound sR + waveRank (waveLeafCap sR u) *
                        dwDepthBound (waveLeafCap sR u)) := by ring
                  _ ≤ u * (dwDepthBound sLen + waveRank w * dwDepthBound w) := by
                      exact Nat.mul_le_mul_left u (by omega)
              · calc _ ≤ (downwave lt bs.arr (part.split + p - sortedStart + 1)
                      (p + 1) endIdx (by omega) (by omega)
                      (by rw [hbsz]; exact h3)).stats.maxDownwaveDepth + 1 := le_rfl
                  _ ≤ (dwDepthBound sR + waveRank (waveLeafCap sR u) *
                        dwDepthBound (waveLeafCap sR u)) + 1 := Nat.add_le_add_right hsub.2.1 1
                  _ ≤ dwDepthBound sLen + waveRank w * dwDepthBound w := by omega
              · calc _ ≤ (downwave lt bs.arr (part.split + p - sortedStart + 1)
                      (p + 1) endIdx (by omega) (by omega)
                      (by rw [hbsz]; exact h3)).stats.maxDepth + 1 := le_rfl
                  _ ≤ (dwDepthBound sR + waveRank (waveLeafCap sR u) *
                        (dwDepthBound (waveLeafCap sR u) + 1) + 1) + 1 :=
                      Nat.add_le_add_right hsub.2.2 1
                  _ ≤ dwDepthBound sLen + waveRank w * (dwDepthBound w + 1) + 1 := by omega
          · by_cases hp_r : sortedStart + (endIdx - sortedStart) / 2 = sortedStart
            · rw [downwave_eq_mid_upwave hne hm_r hm_l hp_r]
              dsimp only
              set p := sortedStart + (endIdx - sortedStart) / 2
              set part := partition lt s start sortedStart p (by omega) (by omega)
              have hpc : part.comparisons = u := partition_comparisons ..
              have hpsz : part.arr.size = s.size := partition_size ..
              have hpb := partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1
              have hpm_ge : start ≤ part.split := hpb.1
              have hpm_le : part.split ≤ sortedStart := hpb.2
              have hpm_ne_r : part.split ≠ sortedStart := hm_r
              have hpm_ne_l : part.split ≠ start := hm_l
              have hpm_lt : part.split < sortedStart := by omega
              have hpm_gt : start < part.split := by omega
              set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
                (by rw [hpsz]; omega)
              have hbsz : bs.arr.size = s.size := by rw [blockSwap_size, hpsz]
              set n1 := part.split - start
              set n2 := endIdx - part.split
              have hn1_le_w : n1 ≤ w := by unfold w waveLeafCap; split_ifs <;> omega
              have hn2_le_w : n2 ≤ w := by
                unfold w waveLeafCap
                have : sLen ≤ 2 := by omega
                split_ifs <;> omega
              have hsub1 := (ih n1 (by omega)).2 bs.arr start (part.split - 1)
                (by omega) (by rw [hbsz]; omega) (by omega)
              dsimp only at hsub1
              set r1 := upwave lt bs.arr start (part.split - 1)
                (by omega) (by rw [hbsz]; omega)
              have hr1sz : r1.arr.size = s.size := by rw [upwave_size, hbsz]
              have hsub2 := (ih n2 (by omega)).2 r1.arr (part.split + 1) endIdx
                (by omega) (by rw [hr1sz]; exact h3) (by omega)
              dsimp only at hsub2
              have hwr1 : waveRank n1 * dwDepthBound n1 ≤ waveRank w * dwDepthBound w :=
                Nat.mul_le_mul (waveRank_mono hn1_le_w) (dwDepthBound_mono hn1_le_w)
              have hwr2 : waveRank n2 * dwDepthBound n2 ≤ waveRank w * dwDepthBound w :=
                Nat.mul_le_mul (waveRank_mono hn2_le_w) (dwDepthBound_mono hn2_le_w)
              have hwr1' : waveRank n1 * (dwDepthBound n1 + 1) ≤
                  waveRank w * (dwDepthBound w + 1) :=
                Nat.mul_le_mul (waveRank_mono hn1_le_w)
                  (Nat.add_le_add_right (dwDepthBound_mono hn1_le_w) 1)
              have hwr2' : waveRank n2 * (dwDepthBound n2 + 1) ≤
                  waveRank w * (dwDepthBound w + 1) :=
                Nat.mul_le_mul (waveRank_mono hn2_le_w)
                  (Nat.add_le_add_right (dwDepthBound_mono hn2_le_w) 1)
              have hsum_pred : (n1 - 1) + (n2 - 1) ≤ u := by omega
              simp only [WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
                WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
                WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.add_zero,
                Nat.zero_max]
              refine ⟨?_, ?_, ?_⟩
              · set F := waveRank w * dwDepthBound w
                calc part.comparisons + r1.stats.comparisons +
                      (upwave lt r1.arr (part.split + 1) endIdx
                        (by omega) (by rw [hr1sz]; exact h3)).stats.comparisons
                    ≤ u + (n1 - 1) * F + (n2 - 1) * F := by
                      rw [hpc]
                      have hc1 : r1.stats.comparisons ≤ (n1 - 1) * F :=
                        hsub1.1.trans (Nat.mul_le_mul_left _ hwr1)
                      have hc2 : (upwave lt r1.arr (part.split + 1) endIdx
                          (by omega) (by rw [hr1sz]; exact h3)).stats.comparisons ≤
                          (n2 - 1) * F :=
                        hsub2.1.trans (Nat.mul_le_mul_left _ hwr2)
                      omega
                  _ = u + ((n1 - 1) + (n2 - 1)) * F := by ring
                  _ ≤ u * 1 + u * F := by
                      rw [Nat.mul_one]
                      exact Nat.add_le_add_left (Nat.mul_le_mul_right F hsum_pred) u
                  _ ≤ u * (dwDepthBound sLen + F) := by
                      rw [← Nat.mul_add]
                      exact Nat.mul_le_mul_left u (Nat.add_le_add_right hdw_pos F)
              · calc _ ≤ max r1.stats.maxDownwaveDepth (upwave lt r1.arr (part.split + 1) endIdx
                      (by omega) (by rw [hr1sz]; exact h3)).stats.maxDownwaveDepth + 1 := le_rfl
                  _ ≤ waveRank w * dwDepthBound w + 1 :=
                      Nat.add_le_add_right
                        (max_le (hsub1.2.1.trans hwr1) (hsub2.2.1.trans hwr2)) 1
                  _ ≤ dwDepthBound sLen + waveRank w * dwDepthBound w := by omega
              · calc _ ≤ max r1.stats.maxDepth (upwave lt r1.arr (part.split + 1) endIdx
                      (by omega) (by rw [hr1sz]; exact h3)).stats.maxDepth + 1 := le_rfl
                  _ ≤ (waveRank w * (dwDepthBound w + 1) + 1) + 1 :=
                      Nat.add_le_add_right
                        (max_le (hsub1.2.2.trans (Nat.add_le_add_right hwr1' 1))
                          (hsub2.2.2.trans (Nat.add_le_add_right hwr2' 1))) 1
                  _ ≤ dwDepthBound sLen + waveRank w * (dwDepthBound w + 1) + 1 := by omega
            · rw [downwave_eq_mid_downwave hne hm_r hm_l hp_r]
              dsimp only
              set p := sortedStart + (endIdx - sortedStart) / 2
              set part := partition lt s start sortedStart p (by omega) (by omega)
              have hpc : part.comparisons = u := partition_comparisons ..
              have hpsz : part.arr.size = s.size := partition_size ..
              have hpb := partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1
              have hpm_ge : start ≤ part.split := hpb.1
              have hpm_le : part.split ≤ sortedStart := hpb.2
              have hpm_ne_r : part.split ≠ sortedStart := hm_r
              have hpm_ne_l : part.split ≠ start := hm_l
              have hpm_lt : part.split < sortedStart := by omega
              have hpm_gt : start < part.split := by omega
              set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
                (by rw [hpsz]; omega)
              have hbsz : bs.arr.size = s.size := by rw [blockSwap_size, hpsz]
              have hsLen3 : 3 ≤ sLen := by omega
              set u1 := part.split - start
              set u2 := sortedStart - part.split
              set sL := p - sortedStart
              set sR := endIdx - p
              have hu12 : u1 + u2 = u := by omega
              have hsL_le : sL ≤ sLen / 2 := by omega
              have hsR_le : sR ≤ sLen / 2 := by omega
              have hdwL : dwDepthBound sL + 1 ≤ dwDepthBound sLen :=
                (Nat.add_le_add_right (dwDepthBound_mono hsL_le) 1).trans
                  (dwDepthBound_half_add_one hsLen3)
              have hdwR : dwDepthBound sR + 1 ≤ dwDepthBound sLen :=
                (Nat.add_le_add_right (dwDepthBound_mono hsR_le) 1).trans
                  (dwDepthBound_half_add_one hsLen3)
              have hw1 : waveLeafCap sL u1 ≤ w := by
                unfold w waveLeafCap; split_ifs <;> omega
              have hw2 : waveLeafCap sR u2 ≤ w := by
                unfold w waveLeafCap; split_ifs <;> omega
              have hsub1 := (ih (part.split + p - sortedStart - start) (by omega)).1 bs.arr
                start part.split (part.split + p - sortedStart - 1)
                (by omega) (by omega) (by rw [hbsz]; omega) (by omega)
              dsimp only at hsub1
              set r1 := downwave lt bs.arr start part.split (part.split + p - sortedStart - 1)
                (by omega) (by omega) (by rw [hbsz]; omega)
              have hr1sz : r1.arr.size = s.size := by rw [downwave_size, hbsz]
              have hsub2 := (ih (endIdx - (part.split + p - sortedStart + 1) + 1) (by omega)).1
                r1.arr (part.split + p - sortedStart + 1) (p + 1) endIdx
                (by omega) (by omega) (by rw [hr1sz]; exact h3) rfl
              dsimp only at hsub2
              have hsL_eq : part.split + p - sortedStart - 1 - part.split + 1 = sL := by omega
              have hu1_eq : part.split - start = u1 := rfl
              have hu2_eq : p + 1 - (part.split + p - sortedStart + 1) = u2 := by omega
              have hsR_eq : endIdx - (p + 1) + 1 = sR := by omega
              rw [hu1_eq, hsL_eq] at hsub1
              rw [hu2_eq, hsR_eq] at hsub2
              have hwr1 : waveRank (waveLeafCap sL u1) * dwDepthBound (waveLeafCap sL u1) ≤
                  waveRank w * dwDepthBound w :=
                Nat.mul_le_mul (waveRank_mono hw1) (dwDepthBound_mono hw1)
              have hwr2 : waveRank (waveLeafCap sR u2) * dwDepthBound (waveLeafCap sR u2) ≤
                  waveRank w * dwDepthBound w :=
                Nat.mul_le_mul (waveRank_mono hw2) (dwDepthBound_mono hw2)
              have hwr1' : waveRank (waveLeafCap sL u1) * (dwDepthBound (waveLeafCap sL u1) + 1) ≤
                  waveRank w * (dwDepthBound w + 1) :=
                Nat.mul_le_mul (waveRank_mono hw1) (Nat.add_le_add_right (dwDepthBound_mono hw1) 1)
              have hwr2' : waveRank (waveLeafCap sR u2) * (dwDepthBound (waveLeafCap sR u2) + 1) ≤
                  waveRank w * (dwDepthBound w + 1) :=
                Nat.mul_le_mul (waveRank_mono hw2) (Nat.add_le_add_right (dwDepthBound_mono hw2) 1)
              simp only [WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
                WaveStats.enterDownwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
                WaveStats.enterDownwave_maxDepth, WaveStats.seq_maxDepth, Nat.add_zero,
                Nat.zero_max]
              refine ⟨?_, ?_, ?_⟩
              · set F := waveRank w * dwDepthBound w
                have hc1 : r1.stats.comparisons ≤ u1 * (dwDepthBound sLen - 1 + F) :=
                  hsub1.1.trans (Nat.mul_le_mul_left u1 (by omega))
                have hc2 : (downwave lt r1.arr (part.split + p - sortedStart + 1) (p + 1) endIdx
                    (by omega) (by omega) (by rw [hr1sz]; exact h3)).stats.comparisons ≤
                    u2 * (dwDepthBound sLen - 1 + F) :=
                  hsub2.1.trans (Nat.mul_le_mul_left u2 (by omega))
                calc part.comparisons + r1.stats.comparisons +
                      (downwave lt r1.arr (part.split + p - sortedStart + 1) (p + 1) endIdx
                        (by omega) (by omega) (by rw [hr1sz]; exact h3)).stats.comparisons
                    ≤ u + u1 * (dwDepthBound sLen - 1 + F) +
                        u2 * (dwDepthBound sLen - 1 + F) := by rw [hpc]; omega
                  _ = u + (u1 + u2) * (dwDepthBound sLen - 1 + F) := by ring
                  _ = u * (1 + (dwDepthBound sLen - 1 + F)) := by rw [hu12]; ring
                  _ = u * (dwDepthBound sLen + F) := by congr 1; omega
              · calc _ ≤ max r1.stats.maxDownwaveDepth
                      (downwave lt r1.arr (part.split + p - sortedStart + 1) (p + 1) endIdx
                        (by omega) (by omega)
                        (by rw [hr1sz]; exact h3)).stats.maxDownwaveDepth + 1 :=
                    le_rfl
                  _ ≤ (dwDepthBound sLen - 1 + waveRank w * dwDepthBound w) + 1 := by
                    refine Nat.add_le_add_right (max_le ?_ ?_) 1
                    · exact hsub1.2.1.trans (Nat.add_le_add (by omega) hwr1)
                    · exact hsub2.2.1.trans (Nat.add_le_add (by omega) hwr2)
                  _ ≤ dwDepthBound sLen + waveRank w * dwDepthBound w := by omega
              · calc _ ≤ max r1.stats.maxDepth
                      (downwave lt r1.arr (part.split + p - sortedStart + 1) (p + 1) endIdx
                        (by omega) (by omega) (by rw [hr1sz]; exact h3)).stats.maxDepth + 1 :=
                    le_rfl
                  _ ≤ (dwDepthBound sLen - 1 + waveRank w * (dwDepthBound w + 1) + 1) + 1 := by
                    refine Nat.add_le_add_right (max_le ?_ ?_) 1
                    · exact hsub1.2.2.trans
                        (Nat.add_le_add_right (Nat.add_le_add (by omega) hwr1') 1)
                    · exact hsub2.2.2.trans
                        (Nat.add_le_add_right (Nat.add_le_add (by omega) hwr2') 1)
                  _ ≤ dwDepthBound sLen + waveRank w * (dwDepthBound w + 1) + 1 := by omega
    refine ⟨hdown, ?_⟩
    intro s start endIdx h1 h2 hspan
    dsimp only
    by_cases hEq : start = endIdx
    · subst hEq
      have hn1 : n = 1 := by omega
      subst hn1
      rw [upwave_eq_single]
      simp [waveRank_lt_two (by omega : 1 < 2)]
    · have hlt : start < endIdx := by omega
      rw [upwave_eq_step lt s start endIdx hlt h2]
      dsimp only
      by_cases hn2 : n = 2
      · have hdone : endIdx - 1 = start := by omega
        rw [upwaveLoop_eq_done lt s start endIdx endIdx (endIdx - 1)
          (by omega) (by omega) (le_refl endIdx) h2 hdone]
        have hd := hdown s start endIdx endIdx (by omega) (le_refl endIdx) h2 hspan
        dsimp only at hd
        have hwr2 : waveRank 2 = 1 := waveRank_two
        have hdw2 : dwDepthBound 2 = 1 := dwDepthBound_le_two_of_le_two (le_refl 2)
        have hdw1 : dwDepthBound 1 = 1 := dwDepthBound_le_two_of_le_two (by omega)
        have hw1 : waveLeafCap 1 1 = 1 := by decide
        have hwr1 : waveRank 1 = 0 := waveRank_lt_two (by omega)
        have hu1 : endIdx - start = 1 := by omega
        have hs1 : endIdx - endIdx + 1 = 1 := by omega
        rw [hu1, hs1, hw1, hwr1, hdw1] at hd
        simp only [WaveStats.enterUpwave_comparisons, WaveStats.enterUpwave_maxDownwaveDepth,
          WaveStats.enterUpwave_maxDepth, hn2, hwr2, hdw2]
        omega
      · by_cases hn3 : n = 3
        · have hloop : start < endIdx - 1 := by omega
          have hbrk : endIdx - start + 1 < (endIdx - (endIdx - 1) + 1) * 4 := by omega
          rw [upwaveLoop_eq_break lt s start endIdx endIdx (endIdx - 1)
            (by omega) (by omega) (le_refl endIdx) h2 hloop hbrk]
          dsimp only
          set r1 := downwave lt s (endIdx - 1) endIdx endIdx (by omega) (le_refl endIdx) h2
          have hd1 := (ih 2 (by omega)).1 s (endIdx - 1) endIdx endIdx
            (by omega) (le_refl endIdx) h2 (by omega)
          dsimp only at hd1
          have hr1sz : r1.arr.size = s.size := downwave_size ..
          have hd2 := hdown r1.arr start (endIdx - 1) endIdx
            (by omega) (by omega) (by rw [hr1sz]; exact h2) hspan
          dsimp only at hd2
          have hwr3 : waveRank 3 = 2 := waveRank_three
          have hdw3 : dwDepthBound 3 = 2 := by decide
          have hdw2 : dwDepthBound 2 = 1 := dwDepthBound_le_two_of_le_two (le_refl 2)
          have hdw1 : dwDepthBound 1 = 1 := dwDepthBound_le_two_of_le_two (by omega)
          have hwr2 : waveRank 2 = 1 := waveRank_two
          have hwr1 : waveRank 1 = 0 := waveRank_lt_two (by omega)
          have hw11 : waveLeafCap 1 1 = 1 := by decide
          have hw21 : waveLeafCap 2 1 = 2 := by decide
          have hu1 : endIdx - (endIdx - 1) = 1 := by omega
          have hs1 : endIdx - endIdx + 1 = 1 := by omega
          have hu2 : endIdx - 1 - start = 1 := by omega
          have hs2 : endIdx - (endIdx - 1) + 1 = 2 := by omega
          rw [hu1, hs1, hw11, hwr1, hdw1] at hd1
          rw [hu2, hs2, hw21, hwr2, hdw2] at hd2
          simp only [WaveStats.enterUpwave_comparisons, WaveStats.seq_comparisons,
            WaveStats.enterUpwave_maxDownwaveDepth, WaveStats.seq_maxDownwaveDepth,
            WaveStats.enterUpwave_maxDepth, WaveStats.seq_maxDepth, hn3, hwr3, hdw3]
          refine ⟨?_, ?_, ?_⟩
          · calc _ ≤ 1 * (1 + 0 * 1) + 1 * (1 + 1 * 1) := Nat.add_le_add hd1.1 hd2.1
              _ ≤ (3 - 1) * (2 * 2) := by omega
          · calc _ ≤ max (1 + 0 * 1) (1 + 1 * 1) := max_le_max hd1.2.1 hd2.2.1
              _ ≤ 2 * 2 := by omega
          · calc _ ≤ max (1 + 0 * (1 + 1) + 1) (1 + 1 * (1 + 1) + 1) + 1 :=
                Nat.add_le_add_right (max_le_max hd1.2.2 hd2.2.2) 1
              _ ≤ 2 * (2 + 1) + 1 := by omega
        · have hn4 : 4 ≤ n := by omega
          have hstep_le : waveStep n ≤ n := le_of_lt (waveStep_lt hn4)
          have hrank_eq : 1 + waveRank (waveStep n) = waveRank n := waveRank_step_ge hn4
          have hdw_step : dwDepthBound (waveStep n) ≤ dwDepthBound n := dwDepthBound_mono hstep_le
          have hB1 : dwDepthBound n + waveRank (waveStep n) * dwDepthBound (waveStep n) ≤
              waveRank n * dwDepthBound n := by
            calc dwDepthBound n + waveRank (waveStep n) * dwDepthBound (waveStep n)
                ≤ dwDepthBound n + waveRank (waveStep n) * dwDepthBound n :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left _ hdw_step) _
              _ = (1 + waveRank (waveStep n)) * dwDepthBound n := by ring
              _ = waveRank n * dwDepthBound n := by rw [hrank_eq]
          have hB2 : dwDepthBound n + waveRank (waveStep n) * (dwDepthBound (waveStep n) + 1) + 1 ≤
              waveRank n * (dwDepthBound n + 1) := by
            calc dwDepthBound n + waveRank (waveStep n) * (dwDepthBound (waveStep n) + 1) + 1
                ≤ (dwDepthBound n + 1) + waveRank (waveStep n) * (dwDepthBound n + 1) := by
                  have := Nat.mul_le_mul_left (waveRank (waveStep n))
                    (Nat.add_le_add_right hdw_step 1)
                  omega
              _ = (1 + waveRank (waveStep n)) * (dwDepthBound n + 1) := by ring
              _ = waveRank n * (dwDepthBound n + 1) := by rw [hrank_eq]
          have hloop_inv : ∀ (leftBound : ℕ) (arr : Array α) (sortedStart : ℕ)
              (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
              (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < arr.size),
              sortedStart - leftBound ≤ endIdx - sortedStart + 1 →
              endIdx - leftBound + 1 ≤ n / 2 →
              let st := (upwaveLoop lt arr start endIdx sortedStart leftBound
                hStart hLb hSort hEnd).stats
              st.comparisons ≤ (sortedStart - start) * (waveRank n * dwDepthBound n) ∧
              st.maxDownwaveDepth ≤ waveRank n * dwDepthBound n ∧
              st.maxDepth ≤ waveRank n * (dwDepthBound n + 1) := by
            intro leftBound
            induction leftBound using Nat.strongRecOn with
            | ind lb ihlb =>
              intro arr sortedStart hStart hLb hSort hEnd hu_le_s hhalf
              dsimp only
              have hLoop : start < lb := by omega
              have hd1 := (ih (endIdx - lb + 1) (by omega)).1 arr lb sortedStart endIdx
                (le_of_lt hLb) hSort hEnd rfl
              dsimp only at hd1
              set u1 := sortedStart - lb
              set s1 := endIdx - sortedStart + 1
              have hs1_le : s1 ≤ n := by omega
              have hw1_le : waveLeafCap s1 u1 ≤ waveStep n := by
                unfold waveLeafCap waveStep; split_ifs <;> omega
              have hd1_B : dwDepthBound s1 + waveRank (waveLeafCap s1 u1) *
                  dwDepthBound (waveLeafCap s1 u1) ≤ waveRank n * dwDepthBound n := by
                have h1' := dwDepthBound_mono hs1_le
                have h2' := Nat.mul_le_mul (waveRank_mono hw1_le) (dwDepthBound_mono hw1_le)
                omega
              have hd1_D : dwDepthBound s1 + waveRank (waveLeafCap s1 u1) *
                  (dwDepthBound (waveLeafCap s1 u1) + 1) + 1 ≤
                  waveRank n * (dwDepthBound n + 1) := by
                have h1' := dwDepthBound_mono hs1_le
                have h2' := Nat.mul_le_mul (waveRank_mono hw1_le)
                  (Nat.add_le_add_right (dwDepthBound_mono hw1_le) 1)
                omega
              by_cases hBreak : endIdx - start + 1 < (endIdx - lb + 1) * 4
              · rw [upwaveLoop_eq_break lt arr start endIdx sortedStart lb
                  hStart hLb hSort hEnd hLoop hBreak]
                dsimp only
                set r1 := downwave lt arr lb sortedStart endIdx (le_of_lt hLb) hSort hEnd
                have hr1sz : r1.arr.size = arr.size := downwave_size ..
                have hr1_c : r1.stats.comparisons ≤ u1 * (waveRank n * dwDepthBound n) :=
                  hd1.1.trans (Nat.mul_le_mul_left u1 hd1_B)
                have hr1_dw : r1.stats.maxDownwaveDepth ≤ waveRank n * dwDepthBound n :=
                  hd1.2.1.trans hd1_B
                have hr1_d : r1.stats.maxDepth ≤ waveRank n * (dwDepthBound n + 1) :=
                  hd1.2.2.trans hd1_D
                have hd2 := hdown r1.arr start lb endIdx hStart (by omega)
                  (by rw [hr1sz]; exact hEnd) hspan
                dsimp only at hd2
                set u2 := lb - start
                set s2 := endIdx - lb + 1
                have hs2_le : s2 ≤ n := by omega
                have hw2_le : waveLeafCap s2 u2 ≤ waveStep n := by
                  unfold waveLeafCap waveStep; split_ifs <;> omega
                have hd2_B : dwDepthBound s2 + waveRank (waveLeafCap s2 u2) *
                    dwDepthBound (waveLeafCap s2 u2) ≤ waveRank n * dwDepthBound n := by
                  have h1' := dwDepthBound_mono hs2_le
                  have h2' := Nat.mul_le_mul (waveRank_mono hw2_le) (dwDepthBound_mono hw2_le)
                  omega
                have hd2_D : dwDepthBound s2 + waveRank (waveLeafCap s2 u2) *
                    (dwDepthBound (waveLeafCap s2 u2) + 1) + 1 ≤
                    waveRank n * (dwDepthBound n + 1) := by
                  have h1' := dwDepthBound_mono hs2_le
                  have h2' := Nat.mul_le_mul (waveRank_mono hw2_le)
                    (Nat.add_le_add_right (dwDepthBound_mono hw2_le) 1)
                  omega
                have hr2_c : (downwave lt r1.arr start lb endIdx hStart (by omega)
                    (by rw [hr1sz]; exact hEnd)).stats.comparisons ≤
                    u2 * (waveRank n * dwDepthBound n) :=
                  hd2.1.trans (Nat.mul_le_mul_left u2 hd2_B)
                have hr2_dw : (downwave lt r1.arr start lb endIdx hStart (by omega)
                    (by rw [hr1sz]; exact hEnd)).stats.maxDownwaveDepth ≤
                    waveRank n * dwDepthBound n := hd2.2.1.trans hd2_B
                have hr2_d : (downwave lt r1.arr start lb endIdx hStart (by omega)
                    (by rw [hr1sz]; exact hEnd)).stats.maxDepth ≤
                    waveRank n * (dwDepthBound n + 1) := hd2.2.2.trans hd2_D
                simp only [WaveStats.seq_comparisons, WaveStats.seq_maxDownwaveDepth,
                  WaveStats.seq_maxDepth]
                refine ⟨?_, max_le hr1_dw hr2_dw, max_le hr1_d hr2_d⟩
                have hsum : u1 + u2 = sortedStart - start := by omega
                calc r1.stats.comparisons + (downwave lt r1.arr start lb endIdx hStart (by omega)
                      (by rw [hr1sz]; exact hEnd)).stats.comparisons
                    ≤ u1 * (waveRank n * dwDepthBound n) +
                        u2 * (waveRank n * dwDepthBound n) := Nat.add_le_add hr1_c hr2_c
                  _ = (u1 + u2) * (waveRank n * dwDepthBound n) := (Nat.add_mul ..).symm
                  _ = (sortedStart - start) * (waveRank n * dwDepthBound n) := by rw [hsum]
              · have hCont : (endIdx - lb + 1) * 4 ≤ endIdx - start + 1 := by omega
                rw [upwaveLoop_eq_cont lt arr start endIdx sortedStart lb
                  hStart hLb hSort hEnd hLoop hCont]
                dsimp only
                set r1 := downwave lt arr lb sortedStart endIdx (le_of_lt hLb) hSort hEnd
                have hr1sz : r1.arr.size = arr.size := downwave_size ..
                have hr1_c : r1.stats.comparisons ≤ u1 * (waveRank n * dwDepthBound n) :=
                  hd1.1.trans (Nat.mul_le_mul_left u1 hd1_B)
                have hr1_dw : r1.stats.maxDownwaveDepth ≤ waveRank n * dwDepthBound n :=
                  hd1.2.1.trans hd1_B
                have hr1_d : r1.stats.maxDepth ≤ waveRank n * (dwDepthBound n + 1) :=
                  hd1.2.2.trans hd1_D
                set lb' := endIdx + 1 - (endIdx - lb + 1) * 2
                have hrec := ihlb lb' (by omega) r1.arr lb
                  (by omega) (by omega) (by omega) (by rw [hr1sz]; exact hEnd)
                  (by omega) (by omega)
                dsimp only at hrec
                simp only [WaveStats.seq_comparisons, WaveStats.seq_maxDownwaveDepth,
                  WaveStats.seq_maxDepth]
                refine ⟨?_, max_le hr1_dw hrec.2.1, max_le hr1_d hrec.2.2⟩
                have hsum : u1 + (lb - start) = sortedStart - start := by omega
                calc r1.stats.comparisons + (upwaveLoop lt r1.arr start endIdx lb lb'
                      (by omega) (by omega) (by omega)
                      (by rw [hr1sz]; exact hEnd)).stats.comparisons
                    ≤ u1 * (waveRank n * dwDepthBound n) +
                        (lb - start) * (waveRank n * dwDepthBound n) := Nat.add_le_add hr1_c hrec.1
                  _ = (u1 + (lb - start)) * (waveRank n * dwDepthBound n) := (Nat.add_mul ..).symm
                  _ = (sortedStart - start) * (waveRank n * dwDepthBound n) := by rw [hsum]
          have hres := hloop_inv (endIdx - 1) s endIdx (by omega) (by omega) (le_refl endIdx) h2
            (by omega) (by omega)
          dsimp only at hres
          have hsub_eq : endIdx - start = n - 1 := by omega
          simp only [WaveStats.enterUpwave_comparisons, WaveStats.enterUpwave_maxDownwaveDepth,
            WaveStats.enterUpwave_maxDepth]
          exact ⟨by rw [← hsub_eq]; exact hres.1, hres.2.1, Nat.add_le_add_right hres.2.2 1⟩

private theorem waveSort_stats_bounds {α : Type u} (lt : α → α → Bool) (s : Array α) :
    (waveSort lt s).stats.comparisons ≤
      3 * (s.size - 1) * Nat.log 2 s.size * Nat.clog 2 s.size ∧
    (waveSort lt s).stats.maxDownwaveDepth ≤
      3 * Nat.log 2 s.size * Nat.clog 2 s.size ∧
    (waveSort lt s).stats.maxDepth ≤
      3 * Nat.log 2 s.size * (Nat.clog 2 s.size + 1) + 1 := by
  by_cases h : s.size < 2
  · rw [waveSort_of_size_lt_two lt s h]; simp
  · have hn : 2 ≤ s.size := by omega
    rw [waveSort_of_two_le_size lt s hn]
    have hb := (basicWave_bounds_aux lt s.size).2 s 0 (s.size - 1)
      (Nat.zero_le _) (by omega) (by omega)
    dsimp only at hb
    have hwr : waveRank s.size ≤ 3 * Nat.log 2 s.size := waveRank_le_three_log hn
    have hdw : dwDepthBound s.size = Nat.clog 2 s.size := by
      unfold dwDepthBound; simp [show ¬ (s.size ≤ 1) by omega]
    rw [hdw] at hb
    refine ⟨?_, ?_, ?_⟩
    · calc (upwave lt s 0 (s.size - 1) (Nat.zero_le _) (by omega)).stats.comparisons
          ≤ (s.size - 1) * (waveRank s.size * Nat.clog 2 s.size) := hb.1
        _ ≤ (s.size - 1) * ((3 * Nat.log 2 s.size) * Nat.clog 2 s.size) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hwr)
        _ = 3 * (s.size - 1) * Nat.log 2 s.size * Nat.clog 2 s.size := by ring
    · calc (upwave lt s 0 (s.size - 1) (Nat.zero_le _) (by omega)).stats.maxDownwaveDepth
          ≤ waveRank s.size * Nat.clog 2 s.size := hb.2.1
        _ ≤ (3 * Nat.log 2 s.size) * Nat.clog 2 s.size := Nat.mul_le_mul_right _ hwr
    · calc (upwave lt s 0 (s.size - 1) (Nat.zero_le _) (by omega)).stats.maxDepth
          ≤ waveRank s.size * (Nat.clog 2 s.size + 1) + 1 := hb.2.2
        _ ≤ (3 * Nat.log 2 s.size) * (Nat.clog 2 s.size + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hwr) 1

/-- Universal worst-case comparison upper bound for Basic Wave Sort on **arbitrary** inputs and
**arbitrary** comparators: `≤ 3 * (n - 1) * Nat.log 2 n * Nat.clog 2 n` (`O(n log² n)`). -/
theorem waveSort_comparisons_le {α : Type u} (lt : α → α → Bool) (s : Array α) :
    (waveSort lt s).stats.comparisons ≤
      3 * (s.size - 1) * Nat.log 2 s.size * Nat.clog 2 s.size :=
  (waveSort_stats_bounds lt s).1

/-- Universal worst-case `downwave` call-stack depth bound:
`≤ 3 * Nat.log 2 n * Nat.clog 2 n` (`O(log² n)`). -/
theorem waveSort_maxDownwaveDepth_le {α : Type u} (lt : α → α → Bool) (s : Array α) :
    (waveSort lt s).stats.maxDownwaveDepth ≤
      3 * Nat.log 2 s.size * Nat.clog 2 s.size :=
  (waveSort_stats_bounds lt s).2.1

/-- Universal worst-case total call-stack depth bound (counting both `upwave` and `downwave`
frames): `≤ 3 * Nat.log 2 n * (Nat.clog 2 n + 1) + 1` (`O(log² n)`). -/
theorem waveSort_maxDepth_le {α : Type u} (lt : α → α → Bool) (s : Array α) :
    (waveSort lt s).stats.maxDepth ≤
      3 * Nat.log 2 s.size * (Nat.clog 2 s.size + 1) + 1 :=
  (waveSort_stats_bounds lt s).2.2

/-- `Cslib.Query.UpperBound` certificate for Basic Wave Sort (`waveSortQuery`). -/
theorem waveSortQuery_upperBound {α : Type} :
    UpperBound (waveSortQuery (α := α)) List.length
      (fun n => 3 * (n - 1) * Nat.log 2 n * Nat.clog 2 n) := by
  refine UpperBound.of_pointwise ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.sub_le_sub_right hab 1))
        (Nat.log_mono_right hab))
      (Nat.clog_mono_right 2 hab)
  · intro oracle xs
    rw [waveSortQuery_countQueries]
    simpa [List.size_toArray] using waveSort_comparisons_le (ltOfOracle oracle) xs.toArray

private theorem natLog_le_realLogb {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact hlog

private theorem natClog_le_two_natLog {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n ≤ 2 * Nat.log 2 n := by
  have h1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).2 (le_of_lt hlt)
  omega

/-- Asymptotic worst-case comparison complexity of Basic Wave Sort: `O(n (log₂ n)²)`
(rigorous form of `main.tex:337`). -/
theorem waveSort_comparisons_isBigO {α : Type u} (lt : α → α → Bool)
    (family : ℕ → Array α) (hsize : ∀ n, (family n).size = n) :
    (fun n : ℕ => ((waveSort lt (family n)).stats.comparisons : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hnat : (waveSort lt (family n)).stats.comparisons ≤ 6 * n * (Nat.log 2 n) ^ 2 := by
    have hb := waveSort_comparisons_le lt (family n)
    rw [hsize n] at hb
    have hcl := natClog_le_two_natLog hn
    calc (waveSort lt (family n)).stats.comparisons
        ≤ 3 * (n - 1) * Nat.log 2 n * Nat.clog 2 n := hb
      _ ≤ 3 * n * Nat.log 2 n * (2 * Nat.log 2 n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.sub_le n 1))) hcl
      _ = 6 * n * (Nat.log 2 n) ^ 2 := by ring
  have hcast : ((waveSort lt (family n)).stats.comparisons : ℝ) ≤
      6 * (n : ℝ) * (Nat.log 2 n : ℝ) ^ 2 := by exact_mod_cast hnat
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := natLog_le_realLogb hn
  have hsq : (Nat.log 2 n : ℝ) ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]) hlog
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Asymptotic worst-case total call-stack depth of Basic Wave Sort: `O((log₂ n)²)`. -/
theorem waveSort_maxDepth_isBigO {α : Type u} (lt : α → α → Bool)
    (family : ℕ → Array α) (hsize : ∀ n, (family n).size = n) :
    (fun n : ℕ => ((waveSort lt (family n)).stats.maxDepth : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.logb 2 (n : ℝ)) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
  have hcl := natClog_le_two_natLog hn
  have hnat : (waveSort lt (family n)).stats.maxDepth ≤ 10 * (Nat.log 2 n) ^ 2 := by
    have hb := waveSort_maxDepth_le lt (family n)
    rw [hsize n] at hb
    have h1sq : 1 ≤ (Nat.log 2 n) ^ 2 := by nlinarith
    have h3 : 3 * Nat.log 2 n * (Nat.clog 2 n + 1) ≤ 3 * Nat.log 2 n * (3 * Nat.log 2 n) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hcast : ((waveSort lt (family n)).stats.maxDepth : ℝ) ≤
      10 * (Nat.log 2 n : ℝ) ^ 2 := by exact_mod_cast hnat
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := natLog_le_realLogb hn
  have hsq : (Nat.log 2 n : ℝ) ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]) hlog
  nlinarith

end Papers.arxiv_2505_13552
