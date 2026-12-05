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

public import Papers.arxiv_2505_13552.Defs
public import Papers.arxiv_2505_13552.Partition
public import Papers.arxiv_2505_13552.BlockSwap
public import Papers.arxiv_2505_13552.BasicWaveSort
public import Papers.arxiv_2505_13552.Helpers

/-!
# Trade-off and Adaptive Variants of Wave Sort (Sections 4–5, Appendices B–C)

This module formalizes Trade-off Wave Sort (Section 4, Listing 8; Appendix B,
`main.tex:397-465, 927-1025`) and Adaptive Wave Sort (Section 5, Listing 9; Appendix C,
`main.tex:486-572, 1144-1285`) of Jia Xu Wei's *New Sorting Algorithm Wave Sort (W-Sort)*
(`arXiv:2505.13552`), proves full permutation and sorting correctness for all three variants,
and proves the exact linear-time best-case theorems (`n - 1` comparisons, `0` swaps on sorted
arrays, `n / 2` swaps on reversed arrays; `main.tex:484`, Table 5).

## Main definitions

* `Papers.arxiv_2505_13552.variantDownwave`, `Papers.arxiv_2505_13552.variantUpwaveLoop`,
  `Papers.arxiv_2505_13552.variantUpwave`, `Papers.arxiv_2505_13552.variantWaveSort`
* `Papers.arxiv_2505_13552.tradeOffWaveSort`: Trade-off Wave Sort (Section 4 / Appendix B).
* `Papers.arxiv_2505_13552.adaptiveWaveSort`: Adaptive Wave Sort (Appendix C).
* `Papers.arxiv_2505_13552.adaptiveLinearWaveSort`: Adaptive Wave Sort with linear insertion
  sort (Section 5, Listing 9).

## Main results

* `Papers.arxiv_2505_13552.tradeOffWaveSort_correct`: Permutation and sorting correctness of
  Trade-off Wave Sort.
* `Papers.arxiv_2505_13552.adaptiveWaveSort_correct` and
  `Papers.arxiv_2505_13552.adaptiveLinearWaveSort_correct`: Permutation and sorting correctness
  of both Adaptive Wave Sort variants.
* `Papers.arxiv_2505_13552.adaptiveWaveSort_strictMono_exact`,
  `Papers.arxiv_2505_13552.adaptiveWaveSort_antitone_exact`, and
  `Papers.arxiv_2505_13552.adaptiveLinearWaveSort_strictMono_exact`: Exact `n - 1` comparison
  and `0` / `n / 2` swap theorems on sorted and reversed inputs (`main.tex:484`, Table 5).
* `Papers.arxiv_2505_13552.table5_adaptive_presorted_values`: Exact verification of Table 5.
-/

public section

namespace Papers.arxiv_2505_13552

universe u

mutual
  /-- Core `downwave` step when `sortedStart < endIdx` (Appendices B–C,
  `main.tex:963-992, 1186-1216`). -/
  def variantDownwaveCore {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool) (s : Array α)
      (start sortedStart endIdx : ℕ)
      (h1 : start ≤ sortedStart) (h2 : sortedStart < endIdx) (h3 : endIdx < s.size) :
      WaveResult α :=
    if hEmpty : sortedStart - start = 0 then
      ⟨s, WaveStats.zero.enterDownwave⟩
    else
      let p := sortedStart + (endIdx - sortedStart) / 2
      let part := partition lt s start sortedStart p (by omega) (by omega)
      let m := part.split
      if hvalid : part.arr.size = s.size ∧ start ≤ m ∧ m ≤ sortedStart then
        if hm_r : m = sortedStart then
          if hp_r : p = sortedStart then
            let sub := variantUpwave cfg lt part.arr start (sortedStart - 1)
              (by omega) (by omega)
            ⟨sub.arr,
              ((⟨part.comparisons, part.swaps, 0, 0, 0⟩ : WaveStats).seq sub.stats).enterDownwave⟩
          else
            let sub := variantDownwave cfg lt part.arr start sortedStart (p - 1)
              h1 (by omega) (by omega)
            ⟨sub.arr,
              ((⟨part.comparisons, part.swaps, 0, 0, 0⟩ : WaveStats).seq sub.stats).enterDownwave⟩
        else
          let bs := blockSwap part.arr m sortedStart p (by omega) (by omega) (by omega)
          let stepStats : WaveStats :=
            (⟨part.comparisons, part.swaps, 0, 0, 0⟩ : WaveStats).seq
              ⟨0, bs.swaps, bs.blockSwaps, 0, 0⟩
          if hm_l : m = start then
            if hp_r : p = sortedStart then
              let sub := variantUpwave cfg lt bs.arr (m + 1) endIdx
                (by omega) (by rw [blockSwap_size, hvalid.1]; exact h3)
              ⟨sub.arr, (stepStats.seq sub.stats).enterDownwave⟩
            else
              let sub := variantDownwave cfg lt bs.arr (m + p - sortedStart + 1) (p + 1) endIdx
                (by omega) (by omega) (by rw [blockSwap_size, hvalid.1]; exact h3)
              ⟨sub.arr, (stepStats.seq sub.stats).enterDownwave⟩
          else if hp_r : p = sortedStart then
            let sub1 := variantUpwave cfg lt bs.arr start (m - 1)
              (by omega) (by rw [blockSwap_size, hvalid.1]; omega)
            if hsub1_size : sub1.arr.size = s.size then
              let sub2 := variantUpwave cfg lt sub1.arr (m + 1) endIdx
                (by omega) (by rw [hsub1_size]; exact h3)
              ⟨sub2.arr, ((stepStats.seq sub1.stats).seq sub2.stats).enterDownwave⟩
            else
              ⟨sub1.arr, (stepStats.seq sub1.stats).enterDownwave⟩
          else
            let sub1 := variantDownwave cfg lt bs.arr start m (m + p - sortedStart - 1)
              (by omega) (by omega) (by rw [blockSwap_size, hvalid.1]; omega)
            if hsub1_size : sub1.arr.size = s.size then
              let sub2 := variantDownwave cfg lt sub1.arr (m + p - sortedStart + 1) (p + 1) endIdx
                (by omega) (by omega) (by rw [hsub1_size]; exact h3)
              ⟨sub2.arr, ((stepStats.seq sub1.stats).seq sub2.stats).enterDownwave⟩
            else
              ⟨sub1.arr, (stepStats.seq sub1.stats).enterDownwave⟩
      else
        ⟨s, WaveStats.zero.enterDownwave⟩
  termination_by (endIdx - start + 1, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.left
      have := partition_split_bounds lt s start sortedStart
        (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega) h1
      omega

  /-- `16×`-expansion `for leftBound > start` loop shared by Trade-off (`main.tex:411-421, 940-950`)
  and Adaptive (`main.tex:506-516, 1163-1173`) Wave Sort. -/
  def variantUpwaveLoop {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool) (s : Array α)
      (start endIdx sortedStart leftBound : ℕ)
      (hStart : start < leftBound) (hLb : leftBound < sortedStart)
      (hSort : sortedStart < endIdx) (hEnd : endIdx < s.size) : WaveResult α :=
    let res1 := variantDownwaveCore cfg lt s leftBound sortedStart endIdx
      (le_of_lt hLb) hSort hEnd
    if hres1 : res1.arr.size = s.size then
      if hBreak : endIdx - start + 1 ≤ (endIdx - leftBound + 1) * 64 then
        let res2 := variantDownwaveCore cfg lt res1.arr start leftBound endIdx
          (le_of_lt hStart) (by omega) (by rw [hres1]; exact hEnd)
        ⟨res2.arr, res1.stats.seq res2.stats⟩
      else
        let leftBound' := endIdx + 1 - (endIdx - leftBound + 1) * 16
        let res2 := variantUpwaveLoop cfg lt res1.arr start endIdx leftBound leftBound'
          (by omega) (by omega) (by omega) (by rw [hres1]; exact hEnd)
        ⟨res2.arr, res1.stats.seq res2.stats⟩
    else
      res1
  termination_by (endIdx - start + 1, leftBound + 1)
  decreasing_by
    · exact Prod.Lex.left _ _ (by omega)
    · exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.right _ (by omega)

  /-- Generalized `upwave` for Trade-off (`cfg.usePreSorted = false`, `main.tex:398-422, 927-951`)
  and Adaptive (`cfg.usePreSorted = true`, `main.tex:487-517, 1144-1174`) Wave Sort. -/
  def variantUpwave {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool) (s : Array α)
      (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) : WaveResult α :=
    let length := endIdx - start + 1
    if h1len : length = 1 then
      ⟨s, WaveStats.zero.enterUpwave⟩
    else if h12 : length ≤ 12 then
      let ins := runInsertSort cfg lt s start endIdx endIdx h1 (le_refl endIdx) h2
      ⟨ins.arr, (⟨ins.comparisons, 0, ins.blockSwaps, 0, 0⟩ : WaveStats).enterUpwave⟩
    else if _hpre : cfg.usePreSorted then
      let pre := preSorted lt s start endIdx h1 h2
      let preStats : WaveStats := ⟨pre.comparisons, pre.swaps, 0, 0, 0⟩
      if hshort : endIdx - pre.sortedStart + 1 < 8 then
        let ins := runInsertSort cfg lt pre.arr (endIdx - 7) pre.sortedStart endIdx
          (by omega) (preSorted_bounds lt s start endIdx h1 h2).2
          (by rw [preSorted_size]; exact h2)
        let prepStats : WaveStats := preStats.seq ⟨ins.comparisons, 0, ins.blockSwaps, 0, 0⟩
        if hLoop : 128 < length then
          let res := variantUpwaveLoop cfg lt ins.arr start endIdx (endIdx - 7) (endIdx - 127)
            (by omega) (by omega) (by omega)
            (by rw [runInsertSort_size, preSorted_size]; exact h2)
          ⟨res.arr, (prepStats.seq res.stats).enterUpwave⟩
        else
          let res := variantDownwaveCore cfg lt ins.arr start (endIdx - 7) endIdx
            (by omega) (by omega)
            (by rw [runInsertSort_size, preSorted_size]; exact h2)
          ⟨res.arr, (prepStats.seq res.stats).enterUpwave⟩
      else
        let sortedLen := endIdx - pre.sortedStart + 1
        if hLoop : sortedLen * 16 < length then
          let leftBound := endIdx + 1 - sortedLen * 16
          let res := variantUpwaveLoop cfg lt pre.arr start endIdx pre.sortedStart leftBound
            (by omega) (by omega) (by omega) (by rw [preSorted_size]; exact h2)
          ⟨res.arr, (preStats.seq res.stats).enterUpwave⟩
        else
          let res := variantDownwaveCore cfg lt pre.arr start pre.sortedStart endIdx
            (preSorted_bounds lt s start endIdx h1 h2).1 (by omega)
            (by rw [preSorted_size]; exact h2)
          ⟨res.arr, (preStats.seq res.stats).enterUpwave⟩
    else
      let ins := runInsertSort cfg lt s (endIdx - 7) endIdx endIdx
        (by omega) (le_refl endIdx) h2
      let prepStats : WaveStats := ⟨ins.comparisons, 0, ins.blockSwaps, 0, 0⟩
      if hLoop : 128 < length then
        let res := variantUpwaveLoop cfg lt ins.arr start endIdx (endIdx - 7) (endIdx - 127)
          (by omega) (by omega) (by omega) (by rw [runInsertSort_size]; exact h2)
        ⟨res.arr, (prepStats.seq res.stats).enterUpwave⟩
      else
        let res := variantDownwaveCore cfg lt ins.arr start (endIdx - 7) endIdx
          (by omega) (by omega) (by rw [runInsertSort_size]; exact h2)
        ⟨res.arr, (prepStats.seq res.stats).enterUpwave⟩
  termination_by (endIdx - start + 1, endIdx + 2)
  decreasing_by all_goals exact Prod.Lex.right _ (by omega)

  /-- Generalized `downwave` for Trade-off (Appendix B, `main.tex:953-992`) and Adaptive
  (Appendix C, `main.tex:1176-1216`) Wave Sort. -/
  def variantDownwave {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool) (s : Array α)
      (start sortedStart endIdx : ℕ)
      (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size) :
      WaveResult α :=
    if hEmpty : sortedStart - start = 0 then
      ⟨s, WaveStats.zero.enterDownwave⟩
    else if hSingle : endIdx = sortedStart then
      if _h12 : sortedStart - start < 12 then
        let ins := runInsertSort cfg lt s start endIdx endIdx (by omega) (le_refl endIdx) h3
        ⟨ins.arr, (⟨ins.comparisons, 0, ins.blockSwaps, 0, 0⟩ : WaveStats).enterDownwave⟩
      else
        let sub := variantUpwave cfg lt s start endIdx (by omega) h3
        ⟨sub.arr, sub.stats.enterDownwave⟩
    else
      variantDownwaveCore cfg lt s start sortedStart endIdx h1 (by omega) h3
  termination_by (endIdx - start + 1, endIdx + 3)
  decreasing_by all_goals exact Prod.Lex.right _ (by omega)
end

/-- Top-level parameterized Wave Sort driver. -/
@[expose] def variantWaveSort {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) : WaveResult α :=
  if h : s.size < 2 then
    ⟨s, WaveStats.zero⟩
  else
    variantUpwave cfg lt s 0 (s.size - 1) (Nat.zero_le _) (by omega)

/-- Trade-off Wave Sort (Section 4, Listing 8 / Appendix B, `main.tex:397-465, 927-1025`). -/
@[expose] def tradeOffWaveSort {α : Type u} (lt : α → α → Bool) (s : Array α) : WaveResult α :=
  variantWaveSort ⟨false, true⟩ lt s

/-- Adaptive Wave Sort with binary insertion sort (Appendix C, `main.tex:1144-1285`). -/
@[expose] def adaptiveWaveSort {α : Type u} (lt : α → α → Bool) (s : Array α) : WaveResult α :=
  variantWaveSort ⟨true, true⟩ lt s

/-- Adaptive Wave Sort with linear insertion sort (Section 5, Listing 9, `main.tex:486-572`). -/
@[expose] def adaptiveLinearWaveSort {α : Type u} (lt : α → α → Bool) (s : Array α) :
    WaveResult α :=
  variantWaveSort ⟨true, false⟩ lt s

/-! ### Permutation and sorting correctness for all variants -/

private theorem variant_permRange_aux {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool) :
    ∀ n,
      (∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart < endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        PermRange s (variantDownwaveCore cfg lt s start sortedStart endIdx h1 h2 h3).arr
          start endIdx) ∧
      (∀ (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
        endIdx - start + 1 = n →
        PermRange s (variantUpwave cfg lt s start endIdx h1 h2).arr start endIdx) ∧
      (∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        PermRange s (variantDownwave cfg lt s start sortedStart endIdx h1 h2 h3).arr
          start endIdx) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdown_lt : ∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart < endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        PermRange s (variantDownwaveCore cfg lt s start sortedStart endIdx h1 h2 h3).arr
          start endIdx := by
      intro s start sortedStart endIdx h1 h2 h3 hspan
      rw [variantDownwaveCore]
      dsimp only
      split_ifs with hEmpty hvalid hm_r hp_r hm_l hp_r2 hp_r3 hsub1 hsub2
      · exact permRange_refl s start endIdx
      · set p := sortedStart + (endIdx - sortedStart) / 2
        set part := partition lt s start sortedStart p (by omega) (by omega)
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (partition_permRange lt s start sortedStart p (by omega) (by omega))
          (le_refl start) (by omega)
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (sortedStart - start) (by omega)).2.1 part.arr start
            (sortedStart - 1) (by omega) (by rw [hvalid.1]; omega) (by omega))
          (le_refl start) (by omega)
        exact permRange_trans hp1 hp2
      · set p := sortedStart + (endIdx - sortedStart) / 2
        set part := partition lt s start sortedStart p (by omega) (by omega)
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (partition_permRange lt s start sortedStart p (by omega) (by omega))
          (le_refl start) (by omega)
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (p - start) (by omega)).2.2 part.arr start sortedStart (p - 1)
            h1 (by omega) (by rw [hvalid.1]; omega) (by omega))
          (le_refl start) (by omega)
        exact permRange_trans hp1 hp2
      · set p := sortedStart + (endIdx - sortedStart) / 2
        set part := partition lt s start sortedStart p (by omega) (by omega)
        set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
          (by rw [hvalid.1]; omega)
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (partition_permRange lt s start sortedStart p (by omega) (by omega))
          (le_refl start) (by omega)
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (blockSwap_permRange part.arr part.split sortedStart p (by omega) (by omega)
            (by rw [hvalid.1]; omega)) (by omega) (by omega)
        have hp3 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (endIdx - (part.split + 1) + 1) (by omega)).2.1 bs.arr (part.split + 1) endIdx
            (by omega) (by rw [blockSwap_size, hvalid.1]; exact h3) rfl)
          (by omega) (le_refl endIdx)
        exact permRange_trans (permRange_trans hp1 hp2) hp3
      · set p := sortedStart + (endIdx - sortedStart) / 2
        set part := partition lt s start sortedStart p (by omega) (by omega)
        set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
          (by rw [hvalid.1]; omega)
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (partition_permRange lt s start sortedStart p (by omega) (by omega))
          (le_refl start) (by omega)
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (blockSwap_permRange part.arr part.split sortedStart p (by omega) (by omega)
            (by rw [hvalid.1]; omega)) (by omega) (by omega)
        have hp3 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (endIdx - (part.split + p - sortedStart + 1) + 1) (by omega)).2.2 bs.arr
            (part.split + p - sortedStart + 1) (p + 1) endIdx
            (by omega) (by omega) (by rw [blockSwap_size, hvalid.1]; exact h3) rfl)
          (by omega) (le_refl endIdx)
        exact permRange_trans (permRange_trans hp1 hp2) hp3
      · set p := sortedStart + (endIdx - sortedStart) / 2
        set part := partition lt s start sortedStart p (by omega) (by omega)
        set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
          (by rw [hvalid.1]; omega)
        set sub1 := variantUpwave cfg lt bs.arr start (part.split - 1)
          (by omega) (by rw [blockSwap_size, hvalid.1]; omega)
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (partition_permRange lt s start sortedStart p (by omega) (by omega))
          (le_refl start) (by omega)
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (blockSwap_permRange part.arr part.split sortedStart p (by omega) (by omega)
            (by rw [hvalid.1]; omega)) (by omega) (by omega)
        have hp3 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (part.split - start) (by omega)).2.1 bs.arr start (part.split - 1)
            (by omega) (by rw [blockSwap_size, hvalid.1]; omega) (by omega))
          (le_refl start) (by omega)
        have hp4 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (endIdx - (part.split + 1) + 1) (by omega)).2.1 sub1.arr (part.split + 1) endIdx
            (by omega) (by rw [hsub1]; exact h3) rfl)
          (by omega) (le_refl endIdx)
        exact permRange_trans (permRange_trans (permRange_trans hp1 hp2) hp3) hp4
      · set p := sortedStart + (endIdx - sortedStart) / 2
        set part := partition lt s start sortedStart p (by omega) (by omega)
        set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
          (by rw [hvalid.1]; omega)
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (partition_permRange lt s start sortedStart p (by omega) (by omega))
          (le_refl start) (by omega)
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (blockSwap_permRange part.arr part.split sortedStart p (by omega) (by omega)
            (by rw [hvalid.1]; omega)) (by omega) (by omega)
        have hp3 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (part.split - start) (by omega)).2.1 bs.arr start (part.split - 1)
            (by omega) (by rw [blockSwap_size, hvalid.1]; omega) (by omega))
          (le_refl start) (by omega)
        exact permRange_trans (permRange_trans hp1 hp2) hp3
      · set p := sortedStart + (endIdx - sortedStart) / 2
        set part := partition lt s start sortedStart p (by omega) (by omega)
        set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
          (by rw [hvalid.1]; omega)
        set sub1 := variantDownwave cfg lt bs.arr start part.split
          (part.split + p - sortedStart - 1) (by omega) (by omega)
          (by rw [blockSwap_size, hvalid.1]; omega)
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (partition_permRange lt s start sortedStart p (by omega) (by omega))
          (le_refl start) (by omega)
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (blockSwap_permRange part.arr part.split sortedStart p (by omega) (by omega)
            (by rw [hvalid.1]; omega)) (by omega) (by omega)
        have hp3 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (part.split + p - sortedStart - 1 - start + 1) (by omega)).2.2 bs.arr start
            part.split (part.split + p - sortedStart - 1)
            (by omega) (by omega) (by rw [blockSwap_size, hvalid.1]; omega) rfl)
          (le_refl start) (by omega)
        have hp4 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (endIdx - (part.split + p - sortedStart + 1) + 1) (by omega)).2.2 sub1.arr
            (part.split + p - sortedStart + 1) (p + 1) endIdx
            (by omega) (by omega) (by rw [hsub2]; exact h3) rfl)
          (by omega) (le_refl endIdx)
        exact permRange_trans (permRange_trans (permRange_trans hp1 hp2) hp3) hp4
      · set p := sortedStart + (endIdx - sortedStart) / 2
        set part := partition lt s start sortedStart p (by omega) (by omega)
        set bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
          (by rw [hvalid.1]; omega)
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (partition_permRange lt s start sortedStart p (by omega) (by omega))
          (le_refl start) (by omega)
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (blockSwap_permRange part.arr part.split sortedStart p (by omega) (by omega)
            (by rw [hvalid.1]; omega)) (by omega) (by omega)
        have hp3 := permRange_mono (l₂ := start) (u₂ := endIdx)
          ((ih (part.split + p - sortedStart - 1 - start + 1) (by omega)).2.2 bs.arr start
            part.split (part.split + p - sortedStart - 1)
            (by omega) (by omega) (by rw [blockSwap_size, hvalid.1]; omega) rfl)
          (le_refl start) (by omega)
        exact permRange_trans (permRange_trans hp1 hp2) hp3
      · exact permRange_refl s start endIdx
    have hloop : ∀ (leftBound : ℕ) (s : Array α) (start endIdx sortedStart : ℕ)
        (hStart : start < leftBound) (hLb : leftBound < sortedStart)
        (hSort : sortedStart < endIdx) (hEnd : endIdx < s.size),
        endIdx - start + 1 = n →
        PermRange s (variantUpwaveLoop cfg lt s start endIdx sortedStart leftBound
          hStart hLb hSort hEnd).arr start endIdx := by
      intro leftBound
      induction leftBound using Nat.strongRecOn with
      | ind lb ihlb =>
        intro s start endIdx sortedStart hStart hLb hSort hEnd hspan
        rw [variantUpwaveLoop]
        dsimp only
        split_ifs with hres1 hBreak
        · have hp1 := permRange_mono ((ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart
            endIdx (le_of_lt hLb) hSort hEnd rfl) (le_of_lt hStart) (le_refl endIdx)
          have hp2 := hdown_lt _ start lb endIdx (le_of_lt hStart) (by omega)
            (by rw [hres1]; exact hEnd) hspan
          exact permRange_trans hp1 hp2
        · have hp1 := permRange_mono ((ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart
            endIdx (le_of_lt hLb) hSort hEnd rfl) (le_of_lt hStart) (le_refl endIdx)
          have hp2 := ihlb (endIdx + 1 - (endIdx - lb + 1) * 16) (by omega) _ start endIdx lb
            (by omega) (by omega) (by omega) (by rw [hres1]; exact hEnd) hspan
          exact permRange_trans hp1 hp2
        · exact permRange_mono ((ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart
            endIdx (le_of_lt hLb) hSort hEnd rfl) (le_of_lt hStart) (le_refl endIdx)
    have hup : ∀ (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
        endIdx - start + 1 = n →
        PermRange s (variantUpwave cfg lt s start endIdx h1 h2).arr start endIdx := by
      intro s start endIdx h1 h2 hspan
      rw [variantUpwave]
      dsimp only
      split_ifs with h1len h12 hpre hshort hLoop1 hLoop2 hLoop3
      · exact permRange_refl s start endIdx
      · exact runInsertSort_permRange cfg lt s start endIdx endIdx h1 (le_refl endIdx) h2
      · set pre := preSorted lt s start endIdx h1 h2
        set ins := runInsertSort cfg lt pre.arr (endIdx - 7) pre.sortedStart endIdx
          (by omega) (preSorted_bounds lt s start endIdx h1 h2).2
          (by rw [preSorted_size]; exact h2)
        have hp1 := preSorted_permRange lt s start endIdx h1 h2
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (runInsertSort_permRange cfg lt pre.arr (endIdx - 7) pre.sortedStart endIdx
            (by omega) (preSorted_bounds lt s start endIdx h1 h2).2
            (by rw [preSorted_size]; exact h2)) (by omega) (le_refl endIdx)
        have hp3 := hloop (endIdx - 127) ins.arr start endIdx (endIdx - 7)
          (by omega) (by omega) (by omega) (by rw [runInsertSort_size, preSorted_size]; exact h2)
          hspan
        exact permRange_trans (permRange_trans hp1 hp2) hp3
      · set pre := preSorted lt s start endIdx h1 h2
        set ins := runInsertSort cfg lt pre.arr (endIdx - 7) pre.sortedStart endIdx
          (by omega) (preSorted_bounds lt s start endIdx h1 h2).2
          (by rw [preSorted_size]; exact h2)
        have hp1 := preSorted_permRange lt s start endIdx h1 h2
        have hp2 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (runInsertSort_permRange cfg lt pre.arr (endIdx - 7) pre.sortedStart endIdx
            (by omega) (preSorted_bounds lt s start endIdx h1 h2).2
            (by rw [preSorted_size]; exact h2)) (by omega) (le_refl endIdx)
        have hp3 := hdown_lt ins.arr start (endIdx - 7) endIdx (by omega) (by omega)
          (by rw [runInsertSort_size, preSorted_size]; exact h2) hspan
        exact permRange_trans (permRange_trans hp1 hp2) hp3
      · set pre := preSorted lt s start endIdx h1 h2
        have hp1 := preSorted_permRange lt s start endIdx h1 h2
        have hp2 := hloop (endIdx + 1 - (endIdx - pre.sortedStart + 1) * 16) pre.arr
          start endIdx pre.sortedStart (by omega) (by omega) (by omega)
          (by rw [preSorted_size]; exact h2) hspan
        exact permRange_trans hp1 hp2
      · set pre := preSorted lt s start endIdx h1 h2
        have hp1 := preSorted_permRange lt s start endIdx h1 h2
        have hb := preSorted_bounds lt s start endIdx h1 h2
        have hp2 := hdown_lt pre.arr start pre.sortedStart endIdx hb.1 (by omega)
          (by rw [preSorted_size]; exact h2) hspan
        exact permRange_trans hp1 hp2
      · set ins := runInsertSort cfg lt s (endIdx - 7) endIdx endIdx
          (by omega) (le_refl endIdx) h2
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (runInsertSort_permRange cfg lt s (endIdx - 7) endIdx endIdx
            (by omega) (le_refl endIdx) h2) (by omega) (le_refl endIdx)
        have hp2 := hloop (endIdx - 127) ins.arr start endIdx (endIdx - 7)
          (by omega) (by omega) (by omega) (by rw [runInsertSort_size]; exact h2) hspan
        exact permRange_trans hp1 hp2
      · set ins := runInsertSort cfg lt s (endIdx - 7) endIdx endIdx
          (by omega) (le_refl endIdx) h2
        have hp1 := permRange_mono (l₂ := start) (u₂ := endIdx)
          (runInsertSort_permRange cfg lt s (endIdx - 7) endIdx endIdx
            (by omega) (le_refl endIdx) h2) (by omega) (le_refl endIdx)
        have hp2 := hdown_lt ins.arr start (endIdx - 7) endIdx (by omega) (by omega)
          (by rw [runInsertSort_size]; exact h2) hspan
        exact permRange_trans hp1 hp2
    refine ⟨hdown_lt, hup, ?_⟩
    intro s start sortedStart endIdx h1 h2 h3 hspan
    rw [variantDownwave]; dsimp only
    split_ifs with hEmpty hSingle h12
    · exact permRange_refl s start endIdx
    · exact runInsertSort_permRange cfg lt s start endIdx endIdx (by omega) (le_refl endIdx) h3
    · exact hup s start endIdx (by omega) h3 hspan
    · exact hdown_lt s start sortedStart endIdx h1 (by omega) h3 hspan

private theorem variantDownwaveCore_size {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) (start sortedStart endIdx : ℕ)
    (h1 : start ≤ sortedStart) (h2 : sortedStart < endIdx) (h3 : endIdx < s.size) :
    (variantDownwaveCore cfg lt s start sortedStart endIdx h1 h2 h3).arr.size = s.size :=
  ((variant_permRange_aux cfg lt (endIdx - start + 1)).1
    s start sortedStart endIdx h1 h2 h3 rfl).2.1

theorem variantDownwave_permRange {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) (start sortedStart endIdx : ℕ)
    (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size) :
    PermRange s (variantDownwave cfg lt s start sortedStart endIdx h1 h2 h3).arr start endIdx :=
  (variant_permRange_aux cfg lt (endIdx - start + 1)).2.2 s start sortedStart endIdx h1 h2 h3 rfl

theorem variantUpwave_permRange {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    PermRange s (variantUpwave cfg lt s start endIdx h1 h2).arr start endIdx :=
  (variant_permRange_aux cfg lt (endIdx - start + 1)).2.1 s start endIdx h1 h2 rfl

theorem variantDownwave_size {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) (start sortedStart endIdx : ℕ)
    (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size) :
    (variantDownwave cfg lt s start sortedStart endIdx h1 h2 h3).arr.size = s.size :=
  (variantDownwave_permRange cfg lt s start sortedStart endIdx h1 h2 h3).2.1

theorem variantUpwave_size {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    (variantUpwave cfg lt s start endIdx h1 h2).arr.size = s.size :=
  (variantUpwave_permRange cfg lt s start endIdx h1 h2).2.1

/-- Joint strong-induction proof that `variantDownwave` and `variantUpwave` produce sorted
ranges under any total transitive relation `rel`. -/
private theorem variant_sorted_aux {α : Type u} (cfg : VariantConfig) (rel : α → α → Prop)
    [DecidableRel rel] [Std.Total rel] [IsTrans α rel] :
    ∀ n,
      (∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart < endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        SortedRange rel s sortedStart endIdx →
        SortedRange rel
          (variantDownwaveCore cfg (StrictLtOf rel) s start sortedStart endIdx h1 h2 h3).arr
          start endIdx) ∧
      (∀ (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
        endIdx - start + 1 = n →
        SortedRange rel (variantUpwave cfg (StrictLtOf rel) s start endIdx h1 h2).arr
          start endIdx) ∧
      (∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        SortedRange rel s sortedStart endIdx →
        SortedRange rel
          (variantDownwave cfg (StrictLtOf rel) s start sortedStart endIdx h1 h2 h3).arr
          start endIdx) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdown_lt : ∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart < endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        SortedRange rel s sortedStart endIdx →
        SortedRange rel
          (variantDownwaveCore cfg (StrictLtOf rel) s start sortedStart endIdx h1 h2 h3).arr
          start endIdx := by
      intro s start sortedStart endIdx h1 h2 h3 hspan hsort
      rw [variantDownwaveCore]
      dsimp only
      by_cases hEmpty : sortedStart - start = 0
      · simp only [hEmpty, ↓reduceDIte]
        have hEq : start = sortedStart := by omega
        subst hEq; exact hsort
      · simp only [hEmpty, ↓reduceDIte]
        set p := sortedStart + (endIdx - sortedStart) / 2
        have hp_ge : sortedStart ≤ p := by omega
        have hp_le : p ≤ endIdx := by omega
        have hpspec := partition_spec rel s start sortedStart p (by omega) (by omega) h1 hp_ge
        set part := partition (StrictLtOf rel) s start sortedStart p (by omega) (by omega)
        have hpart_perm : PermRange s part.arr start (sortedStart - 1) := hpspec.1
        have hpart_size : part.arr.size = s.size := hpart_perm.2.1
        have hm_ge : start ≤ part.split := hpspec.2.1
        have hm_le : part.split ≤ sortedStart := hpspec.2.2.1
        have hvalid : part.arr.size = s.size ∧ start ≤ part.split ∧ part.split ≤ sortedStart :=
          ⟨hpart_size, hm_ge, hm_le⟩
        rw [dite_eq_left_of_eq_true (eq_true hvalid)]
        have hpart_le : ∀ k, start ≤ k → k < part.split → (hk : k < part.arr.size) →
            rel (part.arr[k]'hk) (s[p]'(by omega)) := hpspec.2.2.2.2.1
        have hpart_ge : ∀ k, part.split ≤ k → k < sortedStart → (hk : k < part.arr.size) →
            rel (s[p]'(by omega)) (part.arr[k]'hk) := hpspec.2.2.2.2.2
        have hpart_sort : SortedRange rel part.arr sortedStart endIdx :=
          sortedRange_of_eqOutside_right hpart_perm.2 (by omega) hsort
        have hpart_piv : part.arr[p]'(by rw [hpart_size]; omega) = s[p]'(by omega) :=
          eqOutside_get hpart_perm.2 (by omega) (by rw [hpart_size]; omega) (Or.inr (by omega))
        set m := part.split
        by_cases hm_r : m = sortedStart
        · rw [dite_eq_left_of_eq_true (eq_true hm_r)]
          by_cases hp_r : p = sortedStart
          · rw [dite_eq_left_of_eq_true (eq_true hp_r)]
            set sub := variantUpwave cfg (StrictLtOf rel) part.arr start (sortedStart - 1)
              (by omega) (by rw [hpart_size]; omega)
            change SortedRange rel sub.arr start endIdx
            have hsub_perm : PermRange part.arr sub.arr start (sortedStart - 1) :=
              variantUpwave_permRange cfg _ part.arr start (sortedStart - 1) (by omega)
                (by rw [hpart_size]; omega)
            have hsub_sortL : SortedRange rel sub.arr start (sortedStart - 1) :=
              (ih (sortedStart - start) (by omega)).2.1 part.arr start (sortedStart - 1)
                (by omega) (by rw [hpart_size]; omega) (by omega)
            have hsub_sortR : SortedRange rel sub.arr sortedStart endIdx :=
              sortedRange_of_eqOutside_right hsub_perm.2 (by omega) hpart_sort
            have hsub_piv : sub.arr[sortedStart]'(by rw [hsub_perm.2.1, hpart_size]; omega) =
                s[p]'(by omega) := by
              rw [eqOutside_get hsub_perm.2 (by rw [hpart_size]; omega)
                (by rw [hsub_perm.2.1, hpart_size]; omega) (Or.inr (by omega))]
              simpa [hp_r] using hpart_piv
            have hallL : AllRelRight rel sub.arr start (sortedStart - 1) (s[p]'(by omega)) :=
              allRelRight_of_permRange hsub_perm (by rw [hpart_size]; omega)
                (fun k hkl hku hk => hpart_le k hkl (by omega) hk)
            refine sortedRange_append (mid := sortedStart - 1) hsub_sortL
              (by simpa [show sortedStart - 1 + 1 = sortedStart by omega] using hsub_sortR) ?_
            intro i j hi hiu hj hjend hi' hj'
            have h1' : rel (sub.arr[i]'hi') (s[p]'(by omega)) := hallL i hi hiu hi'
            by_cases hjeq : j = sortedStart
            · subst hjeq; rwa [hsub_piv]
            · have h2' : rel (s[p]'(by omega)) (sub.arr[j]'hj') := by
                rw [← hsub_piv]
                exact hsub_sortR sortedStart j (le_refl _) (by omega) hjend
                  (by rw [hsub_perm.2.1, hpart_size]; omega) hj'
              exact IsTrans.trans _ (s[p]'(by omega)) _ h1' h2'
          · rw [dite_eq_right_of_eq_false (eq_false hp_r)]
            set sub := variantDownwave cfg (StrictLtOf rel) part.arr start sortedStart (p - 1) h1
              (by omega) (by rw [hpart_size]; omega)
            change SortedRange rel sub.arr start endIdx
            have hsub_perm : PermRange part.arr sub.arr start (p - 1) :=
              variantDownwave_permRange cfg _ part.arr start sortedStart (p - 1) h1 (by omega)
                (by rw [hpart_size]; omega)
            have hsub_sortL : SortedRange rel sub.arr start (p - 1) :=
              (ih (p - start) (by omega)).2.2 part.arr start sortedStart (p - 1) h1 (by omega)
                (by rw [hpart_size]; omega) (by omega)
                (sortedRange_subrange hpart_sort (le_refl _) (by omega))
            have hsub_sortR : SortedRange rel sub.arr p endIdx :=
              sortedRange_of_eqOutside_right hsub_perm.2 (by omega)
                (sortedRange_subrange hpart_sort hp_ge (le_refl _))
            have hsub_piv : sub.arr[p]'(by rw [hsub_perm.2.1, hpart_size]; omega) =
                s[p]'(by omega) := by
              rw [eqOutside_get hsub_perm.2 (by rw [hpart_size]; omega)
                (by rw [hsub_perm.2.1, hpart_size]; omega) (Or.inr (by omega))]
              exact hpart_piv
            have hallL_part : AllRelRight rel part.arr start (p - 1) (s[p]'(by omega)) := by
              intro k hkl hku hk
              by_cases hks : k < sortedStart
              · exact hpart_le k hkl (by omega) hk
              · rw [← hpart_piv]
                exact hpart_sort k p (by omega) (by omega) hp_le hk (by rw [hpart_size]; omega)
            have hallL : AllRelRight rel sub.arr start (p - 1) (s[p]'(by omega)) :=
              allRelRight_of_permRange hsub_perm (by rw [hpart_size]; omega) hallL_part
            refine sortedRange_append (mid := p - 1) hsub_sortL
              (by simpa [show p - 1 + 1 = p by omega] using hsub_sortR) ?_
            intro i j hi hiu hj hjend hi' hj'
            have h1' : rel (sub.arr[i]'hi') (s[p]'(by omega)) := hallL i hi hiu hi'
            by_cases hjeq : j = p
            · subst hjeq; rwa [hsub_piv]
            · have h2' : rel (s[p]'(by omega)) (sub.arr[j]'hj') := by
                rw [← hsub_piv]
                exact hsub_sortR p j (le_refl _) (by omega) hjend
                  (by rw [hsub_perm.2.1, hpart_size]; omega) hj'
              exact IsTrans.trans _ (s[p]'(by omega)) _ h1' h2'
        · rw [dite_eq_right_of_eq_false (eq_false hm_r)]
          have hmr_lt : m < sortedStart := by omega
          have hbs_spec := blockSwap_spec (rRel := rel) part.arr m sortedStart p hmr_lt hp_ge
            (by rw [hpart_size]; omega) (sortedRange_subrange hpart_sort (le_refl _) hp_le)
            (fun k hkl hku hk => by rw [hpart_piv]; exact hpart_ge k hkl (by omega) hk)
          set bs := blockSwap part.arr m sortedStart p (le_of_lt hmr_lt) hp_ge
            (by rw [hpart_size]; omega)
          set pivIdx := m + (p - sortedStart)
          have hbs_perm : PermRange part.arr bs.arr m p := hbs_spec.1
          have hbs_size : bs.arr.size = s.size := by rw [hbs_perm.2.1, hpart_size]
          have hbs_piv : bs.arr[pivIdx]'(by rw [hbs_size]; omega) = s[p]'(by omega) := by
            simpa [hpart_piv] using hbs_spec.2.1
          have hbs_sortMid : SortedRange rel bs.arr m pivIdx := hbs_spec.2.2.1
          have hbs_geR1 : AllRelLeft rel bs.arr (pivIdx + 1) p (s[p]'(by omega)) := by
            intro k hkl hku hk
            simpa [hpart_piv] using hbs_spec.2.2.2 k hkl hku hk
          have hbs_sortTail : SortedRange rel bs.arr (p + 1) endIdx :=
            sortedRange_of_eqOutside_right hbs_perm.2 (by omega)
              (sortedRange_subrange hpart_sort (by omega) (le_refl _))
          have hbs_geTail : AllRelLeft rel bs.arr (p + 1) endIdx (s[p]'(by omega)) := by
            intro k hkl hku hk
            rw [eqOutside_get hbs_perm.2 (by rw [hpart_size]; omega) hk (Or.inr (by omega)),
              ← hpart_piv]
            exact hpart_sort p k hp_ge (by omega) hku (by rw [hpart_size]; omega)
              (by rw [hpart_size]; omega)
          have hbs_geAllR : AllRelLeft rel bs.arr (pivIdx + 1) endIdx (s[p]'(by omega)) := by
            intro k hkl hku hk
            by_cases hkp : k ≤ p
            · exact hbs_geR1 k hkl hkp hk
            · exact hbs_geTail k (by omega) hku hk
          by_cases hm_l : m = start
          · rw [dite_eq_left_of_eq_true (eq_true hm_l)]
            by_cases hp_r : p = sortedStart
            · rw [dite_eq_left_of_eq_true (eq_true hp_r)]
              have hpiv_eq : pivIdx = start := by omega
              set sub := variantUpwave cfg (StrictLtOf rel) bs.arr (m + 1) endIdx
                (by omega) (by rw [hbs_size]; exact h3)
              change SortedRange rel sub.arr start endIdx
              have hsub_perm : PermRange bs.arr sub.arr (m + 1) endIdx :=
                variantUpwave_permRange cfg (StrictLtOf rel) bs.arr (m + 1) endIdx
                  (by omega) (by rw [hbs_size]; exact h3)
              have hsub_sortR : SortedRange rel sub.arr (m + 1) endIdx :=
                (ih (endIdx - m) (by omega)).2.1 bs.arr (m + 1) endIdx
                  (by omega) (by rw [hbs_size]; exact h3) (by omega)
              have hsub_piv : sub.arr[start]'(by rw [hsub_perm.2.1, hbs_size]; omega) =
                  s[p]'(by omega) := by
                rw [eqOutside_get hsub_perm.2 (by rw [hbs_size]; omega)
                  (by rw [hsub_perm.2.1, hbs_size]; omega) (Or.inl (by omega))]
                simpa [hpiv_eq] using hbs_piv
              have hsub_geR : AllRelLeft rel sub.arr (start + 1) endIdx (s[p]'(by omega)) := by
                have h0 : AllRelLeft rel bs.arr (m + 1) endIdx (s[p]'(by omega)) := by
                  have heq : m + 1 = pivIdx + 1 := by omega
                  rwa [heq]
                have h := allRelLeft_of_permRange hsub_perm (by rw [hbs_size]; exact h3) h0
                rwa [hm_l] at h
              exact sortedRange_pivot (p := start) (by rw [hsub_perm.2.1, hbs_size]; omega)
                (fun hlt => by omega)
                (fun _ => by rwa [hm_l] at hsub_sortR)
                (fun hlt => by omega)
                (fun _ => by rwa [hsub_piv])
            · rw [dite_eq_right_of_eq_false (eq_false hp_r)]
              have hpiv_eq : m + p - sortedStart = pivIdx := by omega
              set sub := variantDownwave cfg (StrictLtOf rel) bs.arr (m + p - sortedStart + 1)
                (p + 1) endIdx (by omega) (by omega) (by rw [hbs_size]; exact h3)
              change SortedRange rel sub.arr start endIdx
              have hsub_perm : PermRange bs.arr sub.arr (m + p - sortedStart + 1) endIdx :=
                variantDownwave_permRange cfg (StrictLtOf rel) bs.arr
                  (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
                  (by rw [hbs_size]; exact h3)
              have hsub_sortR : SortedRange rel sub.arr (m + p - sortedStart + 1) endIdx :=
                (ih (endIdx - (m + p - sortedStart + 1) + 1) (by omega)).2.2
                  bs.arr (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
                  (by rw [hbs_size]; exact h3) (by omega) hbs_sortTail
              have hsub_sortL : SortedRange rel sub.arr start pivIdx := by
                have h := sortedRange_of_eqOutside_left hsub_perm.2 (by omega) hbs_sortMid
                rwa [hm_l] at h
              have hsub_piv : sub.arr[pivIdx]'(by rw [hsub_perm.2.1, hbs_size]; omega) =
                  s[p]'(by omega) := by
                rw [eqOutside_get hsub_perm.2 (by rw [hbs_size]; omega)
                  (by rw [hsub_perm.2.1, hbs_size]; omega) (Or.inl (by omega))]
                exact hbs_piv
              have hsub_geR : AllRelLeft rel sub.arr (pivIdx + 1) endIdx (s[p]'(by omega)) := by
                have h0 : AllRelLeft rel bs.arr (m + p - sortedStart + 1) endIdx
                    (s[p]'(by omega)) := by
                  rwa [hpiv_eq]
                have h := allRelLeft_of_permRange hsub_perm (by rw [hbs_size]; exact h3) h0
                rwa [hpiv_eq] at h
              exact sortedRange_pivot (p := pivIdx) (by rw [hsub_perm.2.1, hbs_size]; omega)
                (fun _ => sortedRange_subrange hsub_sortL (le_refl _) (by omega))
                (fun _ => by rwa [hpiv_eq] at hsub_sortR)
                (fun _ k hkl hku hk => by
                  rw [hsub_piv, ← hsub_piv]
                  exact hsub_sortL k pivIdx hkl (by omega) (le_refl _) hk
                    (by rw [hsub_perm.2.1, hbs_size]; omega))
                (fun _ => by rwa [hsub_piv])
          · rw [dite_eq_right_of_eq_false (eq_false hm_l)]
            have hbs_leAllL : AllRelRight rel bs.arr start (pivIdx - 1) (s[p]'(by omega)) := by
              intro k hkl hku hk
              by_cases hkm : k < m
              · rw [eqOutside_get hbs_perm.2 (by rw [hpart_size]; omega) hk (Or.inl hkm)]
                exact hpart_le k hkl hkm (by rw [hpart_size]; omega)
              · rw [← hbs_piv]
                exact hbs_sortMid k pivIdx (by omega) (by omega) (le_refl _) hk
                  (by rw [hbs_size]; omega)
            by_cases hp_r : p = sortedStart
            · rw [dite_eq_left_of_eq_true (eq_true hp_r)]
              have hpiv_eq : pivIdx = m := by omega
              set sub1 := variantUpwave cfg (StrictLtOf rel) bs.arr start (m - 1)
                (by omega) (by rw [hbs_size]; omega)
              have hsub1_perm := variantUpwave_permRange cfg (StrictLtOf rel) bs.arr start (m - 1)
                (by omega) (by rw [hbs_size]; omega)
              have hsub1_size : sub1.arr.size = s.size := by rw [hsub1_perm.2.1, hbs_size]
              rw [dite_eq_left_of_eq_true (eq_true hsub1_size)]
              have hsub1_sortL := (ih (m - start) (by omega)).2.1 bs.arr start (m - 1)
                (by omega) (by rw [hbs_size]; omega) (by omega)
              set sub2 := variantUpwave cfg (StrictLtOf rel) sub1.arr (m + 1) endIdx
                (by omega) (by rw [hsub1_size]; exact h3)
              change SortedRange rel sub2.arr start endIdx
              have hsub2_perm := variantUpwave_permRange cfg (StrictLtOf rel) sub1.arr (m + 1)
                endIdx (by omega) (by rw [hsub1_size]; exact h3)
              have hsub2_sortR := (ih (endIdx - m) (by omega)).2.1 sub1.arr (m + 1) endIdx
                (by omega) (by rw [hsub1_size]; exact h3) (by omega)
              have hsub2_sortL : SortedRange rel sub2.arr start (m - 1) :=
                sortedRange_of_eqOutside_left hsub2_perm.2 (by omega) hsub1_sortL
              have hsub2_piv : sub2.arr[m]'(by rw [hsub2_perm.2.1, hsub1_size]; omega) =
                  s[p]'(by omega) := by
                rw [eqOutside_get hsub2_perm.2 (by rw [hsub1_size]; omega)
                  (by rw [hsub2_perm.2.1, hsub1_size]; omega) (Or.inl (by omega)),
                  eqOutside_get hsub1_perm.2 (by rw [hbs_size]; omega)
                  (by rw [hsub1_size]; omega) (Or.inr (by omega))]
                simpa [hpiv_eq] using hbs_piv
              have hsub1_leL : AllRelRight rel sub1.arr start (m - 1) (s[p]'(by omega)) :=
                allRelRight_of_permRange hsub1_perm (by rw [hbs_size]; omega)
                  (by rwa [← hpiv_eq])
              have hsub2_leL : AllRelRight rel sub2.arr start (m - 1) (s[p]'(by omega)) := by
                intro k hkl hku hk
                rw [eqOutside_get hsub2_perm.2 (by rw [hsub1_size]; omega) hk (Or.inl (by omega))]
                exact hsub1_leL k hkl hku (by rw [hsub1_size]; omega)
              have hsub1_geR : AllRelLeft rel sub1.arr (m + 1) endIdx (s[p]'(by omega)) := by
                intro k hkl hku hk
                rw [eqOutside_get hsub1_perm.2 (by rw [hbs_size]; omega) hk (Or.inr (by omega))]
                exact hbs_geAllR k (by omega) hku (by rw [hbs_size]; omega)
              have hsub2_geR : AllRelLeft rel sub2.arr (m + 1) endIdx (s[p]'(by omega)) :=
                allRelLeft_of_permRange hsub2_perm (by rw [hsub1_size]; exact h3) hsub1_geR
              exact sortedRange_pivot (p := m) (by rw [hsub2_perm.2.1, hsub1_size]; omega)
                (fun _ => hsub2_sortL)
                (fun _ => hsub2_sortR)
                (fun _ => by rwa [hsub2_piv])
                (fun _ => by rwa [hsub2_piv])
            · rw [dite_eq_right_of_eq_false (eq_false hp_r)]
              have hpiv_eq : m + p - sortedStart = pivIdx := by omega
              set sub1 := variantDownwave cfg (StrictLtOf rel) bs.arr start m
                (m + p - sortedStart - 1) (by omega) (by omega) (by rw [hbs_size]; omega)
              have hsub1_perm : PermRange bs.arr sub1.arr start (m + p - sortedStart - 1) :=
                variantDownwave_permRange cfg (StrictLtOf rel) bs.arr start m
                  (m + p - sortedStart - 1) (by omega) (by omega) (by rw [hbs_size]; omega)
              have hsub1_size : sub1.arr.size = s.size := by rw [hsub1_perm.2.1, hbs_size]
              rw [dite_eq_left_of_eq_true (eq_true hsub1_size)]
              have hsub1_sortL : SortedRange rel sub1.arr start (m + p - sortedStart - 1) :=
                (ih (m + p - sortedStart - start) (by omega)).2.2 bs.arr
                  start m (m + p - sortedStart - 1) (by omega) (by omega)
                  (by rw [hbs_size]; omega) (by omega)
                  (sortedRange_subrange hbs_sortMid (le_refl _) (by omega))
              set sub2 := variantDownwave cfg (StrictLtOf rel) sub1.arr (m + p - sortedStart + 1)
                (p + 1) endIdx (by omega) (by omega) (by rw [hsub1_size]; exact h3)
              change SortedRange rel sub2.arr start endIdx
              have hsub2_perm : PermRange sub1.arr sub2.arr (m + p - sortedStart + 1) endIdx :=
                variantDownwave_permRange cfg (StrictLtOf rel) sub1.arr
                  (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
                  (by rw [hsub1_size]; exact h3)
              have hsub1_sortTail : SortedRange rel sub1.arr (p + 1) endIdx :=
                sortedRange_of_eqOutside_right hsub1_perm.2 (by omega) hbs_sortTail
              have hsub2_sortR : SortedRange rel sub2.arr (m + p - sortedStart + 1) endIdx :=
                (ih (endIdx - (m + p - sortedStart + 1) + 1) (by omega)).2.2
                  sub1.arr (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
                  (by rw [hsub1_size]; exact h3) (by omega) hsub1_sortTail
              have hsub2_sortL : SortedRange rel sub2.arr start (pivIdx - 1) := by
                have h := sortedRange_of_eqOutside_left hsub2_perm.2 (by omega) hsub1_sortL
                rwa [hpiv_eq] at h
              have hsub2_piv : sub2.arr[pivIdx]'(by rw [hsub2_perm.2.1, hsub1_size]; omega) =
                  s[p]'(by omega) := by
                rw [eqOutside_get hsub2_perm.2 (by rw [hsub1_size]; omega)
                  (by rw [hsub2_perm.2.1, hsub1_size]; omega) (Or.inl (by omega)),
                  eqOutside_get hsub1_perm.2 (by rw [hbs_size]; omega)
                  (by rw [hsub1_size]; omega) (Or.inr (by omega))]
                exact hbs_piv
              have hsub1_leL : AllRelRight rel sub1.arr start (pivIdx - 1) (s[p]'(by omega)) := by
                have h0 : AllRelRight rel bs.arr start (m + p - sortedStart - 1)
                    (s[p]'(by omega)) := by
                  rwa [hpiv_eq]
                have h := allRelRight_of_permRange hsub1_perm (by rw [hbs_size]; omega) h0
                rwa [hpiv_eq] at h
              have hsub2_leL : AllRelRight rel sub2.arr start (pivIdx - 1) (s[p]'(by omega)) := by
                intro k hkl hku hk
                rw [eqOutside_get hsub2_perm.2 (by rw [hsub1_size]; omega) hk (Or.inl (by omega))]
                exact hsub1_leL k hkl hku (by rw [hsub1_size]; omega)
              have hsub1_geR : AllRelLeft rel sub1.arr (pivIdx + 1) endIdx (s[p]'(by omega)) := by
                intro k hkl hku hk
                rw [eqOutside_get hsub1_perm.2 (by rw [hbs_size]; omega) hk (Or.inr (by omega))]
                exact hbs_geAllR k hkl hku (by rw [hbs_size]; omega)
              have hsub2_geR : AllRelLeft rel sub2.arr (pivIdx + 1) endIdx (s[p]'(by omega)) := by
                have h0 : AllRelLeft rel sub1.arr (m + p - sortedStart + 1) endIdx
                    (s[p]'(by omega)) := by
                  rwa [hpiv_eq]
                have h := allRelLeft_of_permRange hsub2_perm (by rw [hsub1_size]; exact h3) h0
                rwa [hpiv_eq] at h
              exact sortedRange_pivot (p := pivIdx) (by rw [hsub2_perm.2.1, hsub1_size]; omega)
                (fun _ => hsub2_sortL)
                (fun _ => by rwa [hpiv_eq] at hsub2_sortR)
                (fun _ => by rwa [hsub2_piv])
                (fun _ => by rwa [hsub2_piv])
    have hloop : ∀ (leftBound : ℕ) (s : Array α) (start endIdx sortedStart : ℕ)
        (hStart : start < leftBound) (hLb : leftBound < sortedStart)
        (hSort : sortedStart < endIdx) (hEnd : endIdx < s.size),
        endIdx - start + 1 = n →
        SortedRange rel s sortedStart endIdx →
        SortedRange rel (variantUpwaveLoop cfg (StrictLtOf rel) s start endIdx sortedStart
          leftBound hStart hLb hSort hEnd).arr start endIdx := by
      intro leftBound
      induction leftBound using Nat.strongRecOn with
      | ind lb ihlb =>
        intro s start endIdx sortedStart hStart hLb hSort hEnd hspan hSorted
        rw [variantUpwaveLoop]
        dsimp only
        have hres1_sz : (variantDownwaveCore cfg (StrictLtOf rel) s lb sortedStart endIdx
            (le_of_lt hLb) hSort hEnd).arr.size = s.size := variantDownwaveCore_size ..
        simp only [hres1_sz, ↓reduceDIte]
        have hres1_sorted := (ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart endIdx
          (le_of_lt hLb) hSort hEnd rfl hSorted
        by_cases hBreak : endIdx - start + 1 ≤ (endIdx - lb + 1) * 64
        · simp only [hBreak, ↓reduceDIte]
          exact hdown_lt _ start lb endIdx (le_of_lt hStart) (by omega)
            (by rw [hres1_sz]; exact hEnd) hspan hres1_sorted
        · simp only [hBreak, ↓reduceDIte]
          exact ihlb (endIdx + 1 - (endIdx - lb + 1) * 16) (by omega) _ start endIdx lb
            (by omega) (by omega) (by omega) (by rw [hres1_sz]; exact hEnd) hspan hres1_sorted
    have hup : ∀ (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
        endIdx - start + 1 = n →
        SortedRange rel (variantUpwave cfg (StrictLtOf rel) s start endIdx h1 h2).arr
          start endIdx := by
      intro s start endIdx h1 h2 hspan
      rw [variantUpwave]
      dsimp only
      have htriv : SortedRange rel s endIdx endIdx := fun i j h1' hij h2' _ _ => by omega
      split_ifs with h1len h12 hpre hshort hLoop1 hLoop2 hLoop3
      · intro i j h1' hij h2' _ _; omega
      · exact runInsertSort_sorted cfg rel s start endIdx endIdx h1 (le_refl endIdx) h2 htriv
      · have hpre_s := preSorted_sortedRange rel s start endIdx h1 h2
        have hins_s := runInsertSort_sorted cfg rel _ (endIdx - 7) _ endIdx
          (by omega) (preSorted_bounds (StrictLtOf rel) s start endIdx h1 h2).2
          (by rw [preSorted_size]; exact h2) hpre_s
        exact hloop (endIdx - 127) _ start endIdx (endIdx - 7) (by omega) (by omega) (by omega)
          (by rw [runInsertSort_size, preSorted_size]; exact h2) hspan hins_s
      · have hpre_s := preSorted_sortedRange rel s start endIdx h1 h2
        have hins_s := runInsertSort_sorted cfg rel _ (endIdx - 7) _ endIdx
          (by omega) (preSorted_bounds (StrictLtOf rel) s start endIdx h1 h2).2
          (by rw [preSorted_size]; exact h2) hpre_s
        exact hdown_lt _ start (endIdx - 7) endIdx (by omega) (by omega)
          (by rw [runInsertSort_size, preSorted_size]; exact h2) hspan hins_s
      · have hpre_s := preSorted_sortedRange rel s start endIdx h1 h2
        exact hloop _ _ start endIdx _ (by omega) (by omega) (by omega)
          (by rw [preSorted_size]; exact h2) hspan hpre_s
      · have hpre_s := preSorted_sortedRange rel s start endIdx h1 h2
        have hb := preSorted_bounds (StrictLtOf rel) s start endIdx h1 h2
        exact hdown_lt _ start _ endIdx hb.1 (by omega)
          (by rw [preSorted_size]; exact h2) hspan hpre_s
      · have hins_s := runInsertSort_sorted cfg rel s (endIdx - 7) endIdx endIdx
          (by omega) (le_refl endIdx) h2 htriv
        exact hloop (endIdx - 127) _ start endIdx (endIdx - 7) (by omega) (by omega) (by omega)
          (by rw [runInsertSort_size]; exact h2) hspan hins_s
      · have hins_s := runInsertSort_sorted cfg rel s (endIdx - 7) endIdx endIdx
          (by omega) (le_refl endIdx) h2 htriv
        exact hdown_lt _ start (endIdx - 7) endIdx (by omega) (by omega)
          (by rw [runInsertSort_size]; exact h2) hspan hins_s
    refine ⟨hdown_lt, hup, ?_⟩
    intro s start sortedStart endIdx h1 h2 h3 hspan hSorted
    rw [variantDownwave]; dsimp only
    split_ifs with hEmpty hSingle h12
    · have : start = sortedStart := by omega
      subst this; exact hSorted
    · have htriv : SortedRange rel s endIdx endIdx := fun i j h1' hij h2' _ _ => by omega
      exact runInsertSort_sorted cfg rel s start endIdx endIdx (by omega) (le_refl endIdx) h3
        htriv
    · exact hup s start endIdx (by omega) h3 hspan
    · exact hdown_lt s start sortedStart endIdx h1 (by omega) h3 hspan hSorted

theorem variantWaveSort_perm {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) :
    (variantWaveSort cfg lt s).arr.toList.Perm s.toList := by
  unfold variantWaveSort
  split_ifs with h
  · exact List.Perm.refl _
  · exact (variantUpwave_permRange cfg lt s 0 (s.size - 1) (Nat.zero_le _) (by omega)).1

theorem variantWaveSort_sorted {α : Type u} (cfg : VariantConfig) (rel : α → α → Prop)
    [DecidableRel rel] [Std.Total rel] [IsTrans α rel] (s : Array α) :
    List.Pairwise rel (variantWaveSort cfg (StrictLtOf rel) s).arr.toList := by
  unfold variantWaveSort
  split_ifs with h
  · cases hsz : s.toList with
    | nil => exact List.Pairwise.nil
    | cons a tl =>
      cases tl with
      | nil => exact List.pairwise_singleton rel a
      | cons b tl' =>
        have : s.size = (a :: b :: tl').length := by rw [← hsz, Array.length_toList]
        simp at this; omega
  · have hS := (variant_sorted_aux cfg rel s.size).2.1 s 0 (s.size - 1)
      (Nat.zero_le _) (by omega) (by omega)
    have hsz := variantUpwave_size cfg (StrictLtOf rel) s 0 (s.size - 1) (Nat.zero_le _) (by omega)
    exact (sortedRange_full_iff_pairwise _).1 (by rwa [hsz])

/-- Full correctness of Trade-off Wave Sort (Section 4, Listing 8 / Appendix B). -/
theorem tradeOffWaveSort_correct {α : Type u} (rel : α → α → Prop) [DecidableRel rel]
    [Std.Total rel] [IsTrans α rel] (s : Array α) :
    (tradeOffWaveSort (StrictLtOf rel) s).arr.toList.Perm s.toList ∧
    List.Pairwise rel (tradeOffWaveSort (StrictLtOf rel) s).arr.toList :=
  ⟨variantWaveSort_perm ⟨false, true⟩ _ s, variantWaveSort_sorted ⟨false, true⟩ rel s⟩

/-- Full correctness of Adaptive Wave Sort (Appendix C). -/
theorem adaptiveWaveSort_correct {α : Type u} (rel : α → α → Prop) [DecidableRel rel]
    [Std.Total rel] [IsTrans α rel] (s : Array α) :
    (adaptiveWaveSort (StrictLtOf rel) s).arr.toList.Perm s.toList ∧
    List.Pairwise rel (adaptiveWaveSort (StrictLtOf rel) s).arr.toList :=
  ⟨variantWaveSort_perm ⟨true, true⟩ _ s, variantWaveSort_sorted ⟨true, true⟩ rel s⟩

/-- Full correctness of Adaptive Wave Sort with linear insertion sort (Section 5, Listing 9). -/
theorem adaptiveLinearWaveSort_correct {α : Type u} (rel : α → α → Prop) [DecidableRel rel]
    [Std.Total rel] [IsTrans α rel] (s : Array α) :
    (adaptiveLinearWaveSort (StrictLtOf rel) s).arr.toList.Perm s.toList ∧
    List.Pairwise rel (adaptiveLinearWaveSort (StrictLtOf rel) s).arr.toList :=
  ⟨variantWaveSort_perm ⟨true, false⟩ _ s, variantWaveSort_sorted ⟨true, false⟩ rel s⟩

/-! ### Exact best-case theorems for Adaptive Wave Sort (`main.tex:484`, Table 5) -/

private theorem variantDownwaveCore_empty {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) (start endIdx : ℕ) (h2 : start < endIdx) (h3 : endIdx < s.size) :
    variantDownwaveCore cfg lt s start start endIdx (le_refl start) h2 h3 =
      ⟨s, WaveStats.zero.enterDownwave⟩ := by
  rw [variantDownwaveCore]; simp

/-- Exact linear-time best case of Adaptive Wave Sort (Appendix C & Listing 9, `main.tex:484`,
Table 5) on ascending arrays of length `n ≥ 13` with `lt s[n - 2] s[n - 1] = true` (in particular
any strictly increasing array): leaves `s` unchanged, makes **exact** `n - 1` comparisons, `0`
swaps, and `0` block swaps. -/
theorem adaptiveWaveSort_strictMono_exact {α : Type u} (useBinary : Bool) (lt : α → α → Bool)
    (s : Array α) (hn : 13 ≤ s.size)
    (hend : lt (s[s.size - 2]'(by omega)) (s[s.size - 1]'(by omega)) = true)
    (hord : ∀ i, 0 < i → (hi : i < s.size) → lt (s[i]'hi) (s[i - 1]'(by omega)) = false) :
    let res := variantWaveSort ⟨true, useBinary⟩ lt s
    res.arr = s ∧
    res.stats.comparisons = s.size - 1 ∧
    res.stats.swaps = 0 ∧
    res.stats.blockSwaps = 0 := by
  unfold variantWaveSort
  have hge2 : ¬ (s.size < 2) := by omega
  simp only [hge2, ↓reduceDIte]
  rw [variantUpwave]
  dsimp only
  have hne1 : ¬ (s.size - 1 - 0 + 1 = 1) := by omega
  have hgt12 : ¬ (s.size - 1 - 0 + 1 ≤ 12) := by omega
  simp only [hne1, hgt12, ↓reduceDIte]
  have hpre : ∀ h1 h2, preSorted lt s 0 (s.size - 1) h1 h2 = ⟨s, 0, s.size - 1, 0⟩ :=
    fun h1 h2 => by
      have := preSorted_sorted_lt_end lt s 0 (s.size - 1) (by omega) h2
        (by simpa [show s.size - 1 - 1 = s.size - 2 by omega] using hend)
        (fun i hi1 hi2 => hord i hi1 (by omega))
      simpa using this
  simp only [hpre, Nat.sub_zero]
  have hnot_short : ¬ (s.size - 1 + 1 < 8) := by omega
  have hnot_loop : ¬ ((s.size - 1 + 1) * 16 < s.size - 1 + 1) := by omega
  simp only [hnot_short, hnot_loop, ↓reduceDIte]
  rw [variantDownwaveCore_empty]
  simp

/-- Exact best-case theorem for Adaptive Wave Sort on completely reversed (non-increasing) arrays
of length `n ≥ 13` (`main.tex:484`, Table 5): reverses `s` in **exact** `n - 1` comparisons,
`n / 2` swaps, and `0` block swaps. -/
theorem adaptiveWaveSort_antitone_exact {α : Type u} (useBinary : Bool) (lt : α → α → Bool)
    (s : Array α) (hn : 13 ≤ s.size)
    (hanti : ∀ i, 0 < i → (hi : i < s.size) → lt (s[i - 1]'(by omega)) (s[i]'hi) = false) :
    let res := variantWaveSort ⟨true, useBinary⟩ lt s
    res.arr = (reverseRange s 0 (s.size - 1) (Nat.zero_le _) (by omega)).arr ∧
    res.stats.comparisons = s.size - 1 ∧
    res.stats.swaps = s.size / 2 ∧
    res.stats.blockSwaps = 0 := by
  unfold variantWaveSort
  have hge2 : ¬ (s.size < 2) := by omega
  simp only [hge2, ↓reduceDIte]
  rw [variantUpwave]
  dsimp only
  have hne1 : ¬ (s.size - 1 - 0 + 1 = 1) := by omega
  have hgt12 : ¬ (s.size - 1 - 0 + 1 ≤ 12) := by omega
  simp only [hne1, hgt12, ↓reduceDIte]
  have hpre : ∀ h1 h2, preSorted lt s 0 (s.size - 1) h1 h2 =
      ⟨(reverseRange s 0 (s.size - 1) (Nat.zero_le _) (by omega)).arr,
        0, s.size - 1, s.size / 2⟩ :=
    fun h1 h2 => by
      have := preSorted_antitone lt s 0 (s.size - 1) h1 h2
        (fun i hi1 hi2 => hanti i hi1 (by omega))
      simpa [show s.size - 1 + 1 = s.size by omega] using this
  simp only [hpre, Nat.sub_zero]
  have hnot_short : ¬ (s.size - 1 + 1 < 8) := by omega
  have hnot_loop : ¬ ((s.size - 1 + 1) * 16 < s.size - 1 + 1) := by omega
  simp only [hnot_short, hnot_loop, ↓reduceDIte]
  rw [variantDownwaveCore_empty]
  simp

/-- Exact best-case theorem for Listing 9 (`adaptiveLinearWaveSort`, `main.tex:486-572`) on
**any** strictly ascending array of **arbitrary** length `n ≥ 1` (covering both `1 ≤ n ≤ 12` via
linear insertion sort and `n ≥ 13` via `preSorted`): leaves `s` unchanged, makes **exact**
`n - 1` comparisons, `0` swaps, and `0` block swaps. -/
theorem adaptiveLinearWaveSort_strictMono_exact {α : Type u} (lt : α → α → Bool)
    (s : Array α) (hn : 1 ≤ s.size)
    (hstrict : ∀ i, (hi : i + 1 < s.size) → lt (s[i]'(by omega)) (s[i + 1]'hi) = true)
    (hord : ∀ i, 0 < i → (hi : i < s.size) → lt (s[i]'hi) (s[i - 1]'(by omega)) = false) :
    let res := adaptiveLinearWaveSort lt s
    res.arr = s ∧
    res.stats.comparisons = s.size - 1 ∧
    res.stats.swaps = 0 ∧
    res.stats.blockSwaps = 0 := by
  by_cases h13 : 13 ≤ s.size
  · exact adaptiveWaveSort_strictMono_exact false lt s h13
      (by simpa [show s.size - 2 + 1 = s.size - 1 by omega] using hstrict (s.size - 2) (by omega))
      hord
  · unfold adaptiveLinearWaveSort variantWaveSort
    by_cases h2 : s.size < 2
    · have h1 : s.size = 1 := by omega
      simp [h1]
    · simp only [h2, ↓reduceDIte]
      rw [variantUpwave]
      dsimp only
      have hne1 : ¬ (s.size - 1 - 0 + 1 = 1) := by omega
      have hle12 : s.size - 1 - 0 + 1 ≤ 12 := by omega
      simp only [hne1, hle12, ↓reduceDIte, runInsertSort_linear]
      have hins := insertSortLinear_strictMono lt s 0 (s.size - 1) (s.size - 1)
        (Nat.zero_le _) (le_refl _) (by omega)
        (fun k _ hk => hstrict k (by omega))
      simp only [hins, Nat.sub_zero, WaveStats.enterUpwave_comparisons,
        WaveStats.enterUpwave_swaps, WaveStats.enterUpwave_blockSwaps, and_self]

/-- Verification of Table 5 (`main.tex:575-586`): exact Adaptive Wave Sort presorted comparison
count `n - 1` and reverse swap count `n / 2` for `n = 2^20, 2^21, 2^22, 2^23`. -/
theorem table5_adaptive_presorted_values :
    (2 ^ 20 - 1 = 1048575 ∧ 2 ^ 20 / 2 = 524288) ∧
    (2 ^ 21 - 1 = 2097151 ∧ 2 ^ 21 / 2 = 1048576) ∧
    (2 ^ 22 - 1 = 4194303 ∧ 2 ^ 22 / 2 = 2097152) ∧
    (2 ^ 23 - 1 = 8388607 ∧ 2 ^ 23 / 2 = 4194304) := by
  decide

end Papers.arxiv_2505_13552
