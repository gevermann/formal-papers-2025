module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Barrese, Jennifer Elder, Pamela E.
   Harris, Anthony Simpson, "Enumerating Flat Fubini Rankings", arXiv:2504.06466,
   https://arxiv.org/abs/2504.06466. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06466.WeakFlatInsertionGaps
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Insertion Enumeration for Weakly Flattened Weak-Ascent Fubini Rankings

Enumeration of weakly flattened Fubini rankings with runs of weak ascents by reduced content via
iterative insertion of larger ranks (`arXiv:2504.06466`, Section 3.1), building on the gap-insertion
and valid weak-gap machinery in `Papers.«arxiv-2504.06466».WeakFlatInsertionGaps`:

- **Enumerative recurrence (`wwEnumCount`)**: nested binomial sum counting insertions of each
  positive block of `a = a₁ :: bs` into valid gaps and the trailing position, together with its
  `Nat.multichoose` and `Ring.choose` forms (`wwEnumCount_step_eq_multichoose`,
  `wwEnumCount_step_eq_ringChoose`).
- **Reduced-content enumeration (`card_weakFlatWeakRunsFR_reducedContent`,
  `card_weakFlatWeakRunsFR_reducedContent_of_mem`)**: Theorem `\ref{wwenum}` proving
  `|\wflatwruns(\FR_n; \mathbf{a})| = \mathrm{wwEnumCount}(a_1, \mathbf{b})`.
- **Rankings ending in `1` (`card_weakFlatWeakRunsFR_reducedContent_ends_in_one`)**:
  Corollary `\ref{cor:ends_in_1}` proving the product formula
  `\prod_{i=2}^k \binom{a_1 + a_i - 2}{a_i}`, together with the all-ones vanishing remark
  (`card_weakFlatWeakRunsFR_ones_ends_in_one`) and tail-permutation invariance
  (`card_weakFlatWeakRunsFR_ends_in_one_perm`).

## Main declarations

- `Papers.«arxiv-2504.06466».wwEnumCount`,
  `Papers.«arxiv-2504.06466».wwEnumCount_step_eq_multichoose`,
  `Papers.«arxiv-2504.06466».wwEnumCount_step_eq_ringChoose`.
- `Papers.«arxiv-2504.06466».card_weakFlatWeakRunsFR_reducedContent`,
  `Papers.«arxiv-2504.06466».card_weakFlatWeakRunsFR_reducedContent_of_mem`.
- `Papers.«arxiv-2504.06466».card_weakFlatWeakRunsFR_reducedContent_ends_in_one`,
  `Papers.«arxiv-2504.06466».card_weakFlatWeakRunsFR_reducedContent_ends_in_one_getLast`,
  `Papers.«arxiv-2504.06466».card_weakFlatWeakRunsFR_ones_ends_in_one`,
  `Papers.«arxiv-2504.06466».card_weakFlatWeakRunsFR_ends_in_one_perm`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 3:
Theorem `\ref{wwenum}`, Corollary `\ref{cor:ends_in_1}`, and the two remarks following
Corollary `\ref{cor:ends_in_1}`).

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Nested binomial formula and step identities -/

section WeakWeakFormula

/-- Recursive enumerator for weakly flattened Fubini rankings with runs of weak ascents of reduced
content `a₁ :: bs`, parameterized by the number `t` of available insertion positions (`t = a₁`
initially, increasing by `j` trailing copies at each step). -/
def wwEnumCount : ℕ → List ℕ → ℕ
  | _, [] => 1
  | t, b :: bs =>
    ∑ j ∈ Finset.range (b + 1),
      Nat.choose (t + b - j - 2) (b - j) * wwEnumCount (t + j) bs

@[simp]
theorem wwEnumCount_nil (t : ℕ) : wwEnumCount t [] = 1 := by
  unfold wwEnumCount; rfl

/-- Step recurrence for `wwEnumCount` on a nonempty tail `b :: bs`. -/
theorem wwEnumCount_cons (t b : ℕ) (bs : List ℕ) :
    wwEnumCount t (b :: bs) =
      ∑ j ∈ Finset.range (b + 1),
        Nat.choose (t + b - j - 2) (b - j) * wwEnumCount (t + j) bs := by
  conv_lhs => unfold wwEnumCount

/-- Each binomial step coefficient equals `Nat.multichoose (t - 1) (b - j)` for all `1 ≤ t` and
`j ≤ b`, including the `t = 1, j = b` boundary case. -/
theorem wwEnumCount_step_eq_multichoose {t b j : ℕ} (ht : 1 ≤ t) (hj : j ≤ b) :
    Nat.choose (t + b - j - 2) (b - j) = Nat.multichoose (t - 1) (b - j) := by
  by_cases hjb : j = b
  · subst hjb
    simp [Nat.multichoose_zero_right]
  · have hpos : 1 ≤ b - j := by omega
    by_cases ht1 : t = 1
    · subst ht1
      have hlt : 1 + b - j - 2 < b - j := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b - j ≠ 0)
      rw [Nat.sub_self, hd, Nat.multichoose_zero_succ]
    · have ht2 : 2 ≤ t := by omega
      rw [Nat.multichoose_eq]
      congr 1
      omega

/-- Integer `Ring.choose` form of the step coefficient, agreeing with the `ℕ` formula for all
`1 ≤ t` and `j ≤ b` (in particular giving `Ring.choose (-1 : ℤ) 0 = 1` when `t = 1, j = b`). -/
theorem wwEnumCount_step_eq_ringChoose {t b j : ℕ} (ht : 1 ≤ t) (hj : j ≤ b) :
    (Nat.choose (t + b - j - 2) (b - j) : ℤ) =
      Ring.choose ((t : ℤ) + (b : ℤ) - (j : ℤ) - 2) (b - j) := by
  by_cases hjb : j = b
  · subst hjb
    simp
  · have hpos : 1 ≤ b - j := by omega
    have heq : (t : ℤ) + (b : ℤ) - (j : ℤ) - 2 = ((t + b - j - 2 : ℕ) : ℤ) := by omega
    rw [heq, Ring.choose_natCast]

end WeakWeakFormula

/-! ### Extended-word finsets and iterative insertion invariants -/

section IterativeInsertion

private def extWordsFinset (w₀ : List ℕ) (offset : ℕ) : List ℕ → Finset (List ℕ)
  | [] => if IsWeaklyFlattenedWeakAscent w₀ then {w₀} else ∅
  | b :: bs =>
    ((insertCopiesSet w₀ (offset + 1) b).filter IsWeaklyFlattenedWeakAscent).biUnion
      fun w₁ ↦ extWordsFinset w₁ (offset + b) bs

private theorem extWordsFinset_mem_props {w₀ : List ℕ} {offset : ℕ} {bs : List ℕ}
    (hwne : w₀ ≠ []) (hwbounds : ∀ x ∈ w₀, 1 ≤ x ∧ x ≤ offset) (hwlen : w₀.length = offset)
    (hbs : ∀ b ∈ bs, 1 ≤ b) {w : List ℕ} (hw : w ∈ extWordsFinset w₀ offset bs) :
    IsWeaklyFlattenedWeakAscent w ∧ w.filter (· ≤ offset) = w₀ ∧
      w.length = offset + bs.sum ∧ (∀ x ∈ w, 1 ≤ x ∧ x ≤ offset + bs.sum) ∧
      wordContent (offset + bs.sum) w = wordContent offset w₀ ++ expandReducedContent bs := by
  induction bs generalizing w₀ offset with
  | nil =>
    unfold extWordsFinset at hw
    split_ifs at hw with hflat
    · rw [Finset.mem_singleton] at hw
      rw [hw]
      have hfilt : w₀.filter (· ≤ offset) = w₀ := by
        rw [List.filter_eq_self]; intro x hx; simp [(hwbounds x hx).2]
      refine ⟨hflat, hfilt, by simp [hwlen], fun x hx ↦ by simpa using hwbounds x hx,
        by simp [expandReducedContent_nil]⟩
    · simp at hw
  | cons b bs' ih =>
    unfold extWordsFinset at hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨w₁, hw₁_mem, hw_mem⟩ := hw
    rw [Finset.mem_filter] at hw₁_mem
    obtain ⟨hw₁_ins, hw₁_flat⟩ := hw₁_mem
    have hb : 1 ≤ b := hbs b (List.mem_cons_self ..)
    have hbs' : ∀ x ∈ bs', 1 ≤ x := fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)
    have hw₀_lt : ∀ x ∈ w₀, x < offset + 1 := fun x hx ↦ by have := (hwbounds x hx).2; omega
    have hw₀_ne : ∀ x ∈ w₀, x ≠ offset + 1 := fun x hx ↦ ne_of_lt (hw₀_lt x hx)
    have hw₁_ins' := hw₁_ins
    rw [mem_insertCopiesSet_iff hw₀_ne] at hw₁_ins
    obtain ⟨hw₁_filt, hw₁_cnt⟩ := hw₁_ins
    have hw₁_bounds : ∀ x ∈ w₁, 1 ≤ x ∧ x ≤ offset + b := fun x hx ↦ by
      have := mem_insertCopiesSet_bounds (fun z hz ↦ ⟨(hwbounds z hz).1, hw₀_lt z hz⟩)
        (by omega) hw₁_ins' x hx
      omega
    have hw₁_len : w₁.length = offset + b := by
      rw [insertCopiesSet_def] at hw₁_ins'
      obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp hw₁_ins'
      rw [Combinatorics.mem_weakCompositions_iff] at hcs
      rw [length_insertAtGaps hcs.1, hwlen, hcs.2]
    have hw₁_ne : w₁ ≠ [] := by
      intro h; rw [h, List.length_nil] at hw₁_len; omega
    obtain ⟨hflat, hfilt, hlen, hbounds, hwc⟩ := ih hw₁_ne hw₁_bounds hw₁_len hbs' hw_mem
    have hfilt0 : w.filter (· ≤ offset) = w₀ := by
      have hsub : (w.filter (· ≤ offset + b)).filter (· ≤ offset) = w.filter (· ≤ offset) := by
        rw [List.filter_filter]; congr 1; funext z
        simp only [Bool.and_eq_left_iff_imp, decide_eq_true_eq]; omega
      rw [← hsub, hfilt]
      have hfilt1 : w₁.filter (· ≤ offset) = w₁.filter (· ≠ offset + 1) := by
        apply List.filter_congr
        intro x hx
        have hxb := hw₁_bounds x hx
        have hnot : ∀ z, offset + 1 < z → z ≤ offset + b → z ∉ w₁ := by
          intro z hz1 hz2 hmem
          have hmem_filt : z ∈ w₁.filter (· ≠ offset + 1) :=
            List.mem_filter.mpr ⟨hmem, decide_eq_true (by omega)⟩
          rw [hw₁_filt] at hmem_filt
          have := (hwbounds z hmem_filt).2
          omega
        by_cases hx_le : x ≤ offset
        · simp [hx_le, show x ≠ offset + 1 by omega]
        · have hx_eq : x = offset + 1 := by
            by_contra hne
            exact hnot x (by omega) hxb.2 hx
          simp [hx_eq]
      rw [hfilt1, hw₁_filt]
    have hwc1 : wordContent (offset + b) w₁ =
        wordContent offset w₀ ++ b :: List.replicate (b - 1) 0 := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        rw [length_wordContent] at hi1
        rw [getElem_wordContent _ _ i hi1]
        by_cases hi_off : i < offset
        · rw [List.getElem_append_left (by simp [hi_off]), getElem_wordContent _ _ i hi_off]
          have heq_cnt : w₁.count (i + 1) = (w₁.filter (· ≠ offset + 1)).count (i + 1) :=
            (List.count_filter (p := fun x ↦ decide (x ≠ offset + 1))
              (decide_eq_true (by omega))).symm
          rw [heq_cnt, hw₁_filt]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [length_wordContent]
          by_cases hi_eq : i = offset
          · subst hi_eq; simp [hw₁_cnt]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i - offset)
            have hsub1 : i - offset = k + 1 := by omega
            simp only [hsub1, List.getElem_cons_succ, List.getElem_replicate]
            rw [List.count_eq_zero]
            intro hmem
            have hmem_filt : i + 1 ∈ w₁.filter (· ≠ offset + 1) :=
              List.mem_filter.mpr ⟨hmem, decide_eq_true (by omega)⟩
            rw [hw₁_filt] at hmem_filt
            have := (hwbounds (i + 1) hmem_filt).2
            omega
    have hwc' : wordContent (offset + (b :: bs').sum) w =
        wordContent offset w₀ ++ expandReducedContent (b :: bs') := by
      have hsum : offset + (b :: bs').sum = offset + b + bs'.sum := by simp [add_assoc]
      rw [hsum, hwc, hwc1, expandReducedContent_cons, List.append_assoc]
    exact ⟨hflat, hfilt0, by simpa [add_assoc] using hlen,
      fun x hx ↦ by simpa [add_assoc] using hbounds x hx, hwc'⟩

private theorem card_extWordsFinset {w₀ : List ℕ} {offset : ℕ} {bs : List ℕ}
    (hwne : w₀ ≠ []) (hwflat : IsWeaklyFlattenedWeakAscent w₀)
    (hwbounds : ∀ x ∈ w₀, 1 ≤ x ∧ x ≤ offset) (hwlen : w₀.length = offset)
    (hbs : ∀ b ∈ bs, 1 ≤ b) :
    (extWordsFinset w₀ offset bs).card = wwEnumCount ((validWeakGaps w₀).card + 1) bs := by
  induction bs generalizing w₀ offset with
  | nil => simp [extWordsFinset, hwflat]
  | cons b bs' ih =>
    unfold extWordsFinset
    have hb : 1 ≤ b := hbs b (List.mem_cons_self ..)
    have hbs' : ∀ x ∈ bs', 1 ≤ x := fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)
    have hw₀_lt : ∀ x ∈ w₀, x < offset + 1 := fun x hx ↦ by have := (hwbounds x hx).2; omega
    have hw₀_ne : ∀ x ∈ w₀, x ≠ offset + 1 := fun x hx ↦ ne_of_lt (hw₀_lt x hx)
    rw [Finset.card_biUnion]
    · rw [validInsertCopies_eq_biUnion hwne hw₀_lt hwflat, Finset.sum_biUnion]
      · rw [wwEnumCount_cons]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have himg : ∑ w₁ ∈ (gapComps w₀.length (validWeakGaps w₀) (b - j)).image
            (fun d ↦ insertAtGaps w₀ (offset + 1) (d ++ [j])),
            (extWordsFinset w₁ (offset + b) bs').card =
            ∑ d ∈ gapComps w₀.length (validWeakGaps w₀) (b - j),
              (extWordsFinset (insertAtGaps w₀ (offset + 1) (d ++ [j])) (offset + b) bs').card :=
          Finset.sum_image fun d₁ h₁ d₂ h₂ heq ↦ by
            simp only [Finset.mem_coe, mem_gapComps_iff] at h₁ h₂
            have hinj := insertAtGaps_injective hw₀_ne (by simp [h₁.1]) (by simp [h₂.1]) heq
            exact (List.append_cancel_right_eq _ _ _).mp hinj
        rw [himg]
        have hconst : ∀ d ∈ gapComps w₀.length (validWeakGaps w₀) (b - j),
            (extWordsFinset (insertAtGaps w₀ (offset + 1) (d ++ [j])) (offset + b) bs').card =
              wwEnumCount ((validWeakGaps w₀).card + 1 + j) bs' := by
          intro d hd
          rw [mem_gapComps_iff] at hd
          have hlen_cs : (d ++ [j]).length = w₀.length + 1 := by simp [hd.1]
          have hsum_cs : (d ++ [j]).sum = b := by simp [hd.2.1]; omega
          have hw₁_ins : insertAtGaps w₀ (offset + 1) (d ++ [j]) ∈
              insertCopiesSet w₀ (offset + 1) b := by
            rw [insertCopiesSet_def]
            exact Finset.mem_image.mpr ⟨d ++ [j],
              Combinatorics.mem_weakCompositions_iff.mpr ⟨hlen_cs, hsum_cs⟩, rfl⟩
          have hc0 : (d ++ [j])[0]'(by omega) = 0 := by
            have h0_lt : 0 < d.length := by rw [hd.1]; exact List.length_pos_iff.mpr hwne
            rw [List.getElem_append_left h0_lt]
            by_contra hne0
            have h0g := hd.2.2 0 h0_lt (Nat.pos_of_ne_zero hne0)
            rw [mem_validWeakGaps_iff] at h0g; omega
          have hgaps : ∀ p, 1 ≤ p → ∀ (hp : p < w₀.length),
              0 < (d ++ [j])[p]'(by rw [hlen_cs]; omega) → validWeakGap w₀ p := by
            intro p hp1 hp2 hpos
            rw [List.getElem_append_left (by omega)] at hpos
            exact (mem_validWeakGaps_iff.mp (hd.2.2 p (by omega) hpos)).2.2
          have hw₁_flat : IsWeaklyFlattenedWeakAscent (insertAtGaps w₀ (offset + 1) (d ++ [j])) :=
            (isWeaklyFlattenedWeakAscent_insertAtGaps_iff hwne hw₀_lt hlen_cs).mpr
              ⟨hwflat, hc0, hgaps⟩
          have hw₁_len : (insertAtGaps w₀ (offset + 1) (d ++ [j])).length = offset + b := by
            rw [length_insertAtGaps hlen_cs, hwlen, hsum_cs]
          have hw₁_ne : insertAtGaps w₀ (offset + 1) (d ++ [j]) ≠ [] := by
            intro h; rw [h, List.length_nil] at hw₁_len; omega
          have hw₁_bounds : ∀ x ∈ insertAtGaps w₀ (offset + 1) (d ++ [j]),
              1 ≤ x ∧ x ≤ offset + b := fun x hx ↦ by
            have := mem_insertCopiesSet_bounds (fun z hz ↦ ⟨(hwbounds z hz).1, hw₀_lt z hz⟩)
              (by omega) hw₁_ins x hx
            omega
          have hcard_gaps := validWeakGaps_insertAtGaps_card hwne hw₀_lt hlen_cs hc0 hgaps
          have hlast_j : (d ++ [j])[w₀.length]'(by omega) = j := by
            rw [List.getElem_append_right (by omega)]; simp [hd.1]
          rw [hlast_j] at hcard_gaps
          rw [ih hw₁_ne hw₁_flat hw₁_bounds hw₁_len hbs', hcard_gaps]
          congr 1; omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hsub : validWeakGaps w₀ ⊆ Finset.range w₀.length := fun p hp ↦ by
          rw [mem_validWeakGaps_iff] at hp; exact Finset.mem_range.mpr hp.2.1
        have hstep := wwEnumCount_step_eq_multichoose (t := (validWeakGaps w₀).card + 1)
          (b := b) (j := j) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        rw [card_gapComps hsub (b - j), ← hstep]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w₁ h1 h2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨d₁, hd₁, rfl⟩ := h1
        obtain ⟨d₂, hd₂, heq⟩ := h2
        rw [mem_gapComps_iff] at hd₁ hd₂
        have hinj := insertAtGaps_injective hw₀_ne (by simp [hd₂.1]) (by simp [hd₁.1]) heq
        have hget := congrArg (fun l : List ℕ ↦ l[w₀.length]?) hinj
        rw [List.getElem?_eq_getElem (by simp [hd₂.1]),
          List.getElem?_eq_getElem (by simp [hd₁.1]),
          List.getElem_append_right hd₂.1.le, List.getElem_append_right hd₁.1.le] at hget
        simp only [hd₁.1, hd₂.1, Nat.sub_self, List.getElem_cons_zero, Option.some.injEq] at hget
        exact hne hget.symm
    · intro w₁ h₁ w₂ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      have hw₁_bounds : ∀ x ∈ w₁, 1 ≤ x ∧ x ≤ offset + b := fun x hx ↦ by
        have := mem_insertCopiesSet_bounds (fun z hz ↦ ⟨(hwbounds z hz).1, hw₀_lt z hz⟩)
          (by omega) h₁.1 x hx
        omega
      have hw₂_bounds : ∀ x ∈ w₂, 1 ≤ x ∧ x ≤ offset + b := fun x hx ↦ by
        have := mem_insertCopiesSet_bounds (fun z hz ↦ ⟨(hwbounds z hz).1, hw₀_lt z hz⟩)
          (by omega) h₂.1 x hx
        omega
      have hw₁_len : w₁.length = offset + b := by
        rw [insertCopiesSet_def] at h₁
        obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp h₁.1
        rw [Combinatorics.mem_weakCompositions_iff] at hcs
        rw [length_insertAtGaps hcs.1, hwlen, hcs.2]
      have hw₂_len : w₂.length = offset + b := by
        rw [insertCopiesSet_def] at h₂
        obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp h₂.1
        rw [Combinatorics.mem_weakCompositions_iff] at hcs
        rw [length_insertAtGaps hcs.1, hwlen, hcs.2]
      have hw₁_ne : w₁ ≠ [] := by
        intro h; rw [h, List.length_nil] at hw₁_len; omega
      have hw₂_ne : w₂ ≠ [] := by
        intro h; rw [h, List.length_nil] at hw₂_len; omega
      have hp1 := (extWordsFinset_mem_props hw₁_ne hw₁_bounds hw₁_len hbs' hw₁).2.1
      have hp2 := (extWordsFinset_mem_props hw₂_ne hw₂_bounds hw₂_len hbs' hw₂).2.1
      exact hne (hp1.symm.trans hp2)

private theorem mem_extWordsFinset_of_props {w₀ : List ℕ} {offset : ℕ} {bs : List ℕ}
    (hbs : ∀ b ∈ bs, 1 ≤ b) {w : List ℕ}
    (hwflat : IsWeaklyFlattenedWeakAscent w)
    (hwbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ offset + bs.sum)
    (hfilt : w.filter (· ≤ offset) = w₀)
    (hwc : wordContent (offset + bs.sum) w = wordContent offset w₀ ++ expandReducedContent bs) :
    w ∈ extWordsFinset w₀ offset bs := by
  induction bs generalizing w₀ offset with
  | nil =>
    unfold extWordsFinset
    have hself : w.filter (· ≤ offset) = w := by
      rw [List.filter_eq_self]; intro x hx; simpa using (hwbounds x hx).2
    have hweq : w = w₀ := hself.symm.trans hfilt
    subst hweq
    simp [hwflat]
  | cons b bs' ih =>
    unfold extWordsFinset
    rw [Finset.mem_biUnion]
    have hb : 1 ≤ b := hbs b (List.mem_cons_self ..)
    have hbs' : ∀ x ∈ bs', 1 ≤ x := fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)
    let w₁ := w.filter (· ≤ offset + b)
    have hw₁_flat : IsWeaklyFlattenedWeakAscent w₁ :=
      isWeaklyFlattenedWeakAscent_filter_le (offset + b) hwflat
    have hwc' : wordContent (offset + b + bs'.sum) w =
        wordContent offset w₀ ++ expandReducedContent (b :: bs') := by
      simpa [add_assoc] using hwc
    have hw_cnt_M : w.count (offset + 1) = b := by
      have hget := congrArg (fun l : List ℕ ↦ l[offset]?) hwc'
      have hlen1 : offset < (wordContent (offset + b + bs'.sum) w).length := by
        rw [length_wordContent]; omega
      have hlen2 : offset < (wordContent offset w₀ ++ expandReducedContent (b :: bs')).length := by
        simp [length_expandReducedContent (by
          intro k hk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact hb
          · exact hbs' k hk')]; omega
      rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
        getElem_wordContent _ _ offset (by omega),
        List.getElem_append_right (by simp)] at hget
      simp only [length_wordContent, Nat.sub_self, expandReducedContent_cons,
        Option.some.injEq] at hget
      exact hget
    have hw_cnt_zero : ∀ z, offset + 1 < z → z ≤ offset + b → w.count z = 0 := by
      intro z hz1 hz2
      have hget := congrArg (fun l : List ℕ ↦ l[z - 1]?) hwc'
      have hlen1 : z - 1 < (wordContent (offset + b + bs'.sum) w).length := by
        rw [length_wordContent]; omega
      have hlen2 : z - 1 < (wordContent offset w₀ ++ expandReducedContent (b :: bs')).length := by
        simp [length_expandReducedContent (by
          intro k hk; rcases List.mem_cons.mp hk with rfl | hk'
          · exact hb
          · exact hbs' k hk')]; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ z - offset)
      have hsub1 : z - 1 - offset = k + 1 := by omega
      rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
        getElem_wordContent _ _ (z - 1) (by omega),
        List.getElem_append_right (by simp; omega)] at hget
      simp only [length_wordContent, expandReducedContent_cons, List.cons_append, hsub1,
        List.getElem_cons_succ, Nat.sub_add_cancel (by omega : 1 ≤ z)] at hget
      rw [List.getElem_append_left (by simp; omega)] at hget
      simp only [List.getElem_replicate, Option.some.injEq] at hget
      exact hget
    have hw₀_ne : ∀ x ∈ w₀, x ≠ offset + 1 := by
      intro x hx heq
      rw [← hfilt, List.mem_filter] at hx
      have := of_decide_eq_true hx.2
      omega
    have hw₁_cnt : w₁.count (offset + 1) = b := by
      dsimp [w₁]
      rw [List.count_filter (p := fun x ↦ decide (x ≤ offset + b)) (decide_eq_true (by omega)),
        hw_cnt_M]
    have hw₁_filt : w₁.filter (· ≠ offset + 1) = w₀ := by
      dsimp [w₁]
      rw [← hfilt, List.filter_filter]
      apply List.filter_congr
      intro x hx
      by_cases hx1 : x ≤ offset + b
      · by_cases hx0 : x ≤ offset
        · simp [hx1, hx0, show x ≠ offset + 1 by omega]
        · by_cases hxeq : x = offset + 1
          · simp [hxeq]
          · exfalso
            have hz := hw_cnt_zero x (by omega) hx1
            rw [List.count_eq_zero] at hz
            exact hz hx
      · simp [hx1, show ¬ (x ≤ offset) by omega]
    have hw₁_mem : w₁ ∈ (insertCopiesSet w₀ (offset + 1) b).filter IsWeaklyFlattenedWeakAscent :=
      Finset.mem_filter.mpr ⟨(mem_insertCopiesSet_iff hw₀_ne).mpr ⟨hw₁_filt, hw₁_cnt⟩, hw₁_flat⟩
    have hwc_rec : wordContent (offset + b + bs'.sum) w =
        wordContent (offset + b) w₁ ++ expandReducedContent bs' := by
      apply List.ext_getElem
      · simp [length_expandReducedContent hbs']
      · intro i hi1 hi2
        rw [length_wordContent] at hi1
        rw [getElem_wordContent _ _ i hi1]
        by_cases hib : i < offset + b
        · rw [List.getElem_append_left (by simp [hib]), getElem_wordContent _ _ i hib]
          dsimp [w₁]
          rw [List.count_filter]
          simp [show i + 1 ≤ offset + b by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [length_wordContent]
          have hget := congrArg (fun l : List ℕ ↦ l[i]?) hwc'
          have hlen2 : i < (wordContent offset w₀ ++ expandReducedContent (b :: bs')).length := by
            simp [length_expandReducedContent (by
              intro k hk; rcases List.mem_cons.mp hk with rfl | hk'
              · exact hb
              · exact hbs' k hk')]; omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i - offset)
          have hsub : i - offset = k + 1 := by omega
          have hidx_eq : k - (b - 1) = i - (offset + b) := by omega
          rw [List.getElem?_eq_getElem (by rw [length_wordContent]; omega),
            List.getElem?_eq_getElem hlen2,
            getElem_wordContent _ _ i (by omega),
            List.getElem_append_right (by simp; omega)] at hget
          simp only [length_wordContent, expandReducedContent_cons, List.cons_append, hsub,
            List.getElem_cons_succ] at hget
          rw [List.getElem_append_right (by simp; omega)] at hget
          simp only [List.length_replicate, hidx_eq, Option.some.injEq] at hget
          exact hget
    exact ⟨w₁, hw₁_mem, ih hbs' (fun x hx ↦ by simpa [add_assoc] using hwbounds x hx)
      rfl hwc_rec⟩

end IterativeInsertion

/-! ### Main enumeration theorems and corollaries -/

section MainTheorems

/-- **Theorem `\ref{wwenum}`**: the number of weakly flattened Fubini rankings with runs of weak
ascents on `n` competitors having reduced content `a₁ :: bs` equals `wwEnumCount a₁ bs`. -/
theorem card_weakFlatWeakRunsFR_reducedContent {n a₁ : ℕ} {bs : List ℕ}
    (ha : a₁ :: bs ∈ Combinatorics.posCompositions n) :
    ((weakFlatWeakRunsFR n).filter fun r ↦ reducedContent r = a₁ :: bs).card =
      wwEnumCount a₁ bs := by
  rw [Combinatorics.mem_posCompositions_iff] at ha
  obtain ⟨hpos, hsum⟩ := ha
  have ha1 : 1 ≤ a₁ := hpos a₁ (List.mem_cons_self ..)
  have hbs : ∀ b ∈ bs, 1 ≤ b := fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
  have hsum' : a₁ + bs.sum = n := by simpa [List.sum_cons] using hsum
  let w₀ := List.replicate a₁ 1
  have hw₀_ne : w₀ ≠ [] := by simp [w₀]; omega
  have hw₀_flat : IsWeaklyFlattenedWeakAscent w₀ :=
    (isFlattenedWeakAscent_of_weakAscentRunCount_le_one
      ((weakAscentRunCount_le_one_iff_pairwise_le w₀).mpr
        (List.pairwise_replicate.mpr (Or.inr le_rfl)))).isWeaklyFlattenedWeakAscent
  have hw₀_bounds : ∀ x ∈ w₀, 1 ≤ x ∧ x ≤ a₁ := fun x hx ↦ by
    rw [List.mem_replicate.mp hx |>.2]; exact ⟨le_rfl, ha1⟩
  have hw₀_len : w₀.length = a₁ := List.length_replicate
  have himg : ((weakFlatWeakRunsFR n).filter fun r ↦ reducedContent r = a₁ :: bs).image toWord =
      extWordsFinset w₀ a₁ bs := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, mem_weakFlatWeakRunsFR]
    constructor
    · rintro ⟨r, ⟨⟨hr_fub, hr_flat⟩, hred⟩, rfl⟩
      have hwc_eq : wordContent n (toWord r) = expandReducedContent (a₁ :: bs) := by
        rw [← content_eq_wordContent, ← hred, expandReducedContent_reducedContent hr_fub]
      have hfilt : (toWord r).filter (· ≤ a₁) = w₀ := by
        have hlen_w : ((toWord r).filter (· ≤ a₁)).length = a₁ := by
          have hsub : ∀ x ∈ toWord r, x ≤ a₁ → x = 1 := by
            intro x hx hxle
            by_contra hx1
            have hx_ge1 : 1 ≤ x := by
              rw [mem_toWord_iff] at hx; obtain ⟨p, rfl⟩ := hx; omega
            have hget := congrArg (fun l : List ℕ ↦ l[x - 1]?) hwc_eq
            have hlen1 : x - 1 < (wordContent n (toWord r)).length := by
              rw [length_wordContent]; omega
            have hlen2 : x - 1 < (expandReducedContent (a₁ :: bs)).length := by
              rw [length_expandReducedContent hpos, hsum]; omega
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ x)
            have hsub_x : x - 1 = k + 1 := by omega
            rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
              getElem_wordContent _ _ (x - 1) (by omega), Nat.sub_add_cancel hx_ge1] at hget
            simp only [expandReducedContent_cons, List.cons_append, hsub_x,
              List.getElem_cons_succ] at hget
            rw [List.getElem_append_left (by simp; omega)] at hget
            simp only [List.getElem_replicate, Option.some.injEq] at hget
            exact (List.count_eq_zero.mp hget) hx
          have hall1 : (toWord r).filter (· ≤ a₁) =
              List.replicate ((toWord r).filter (· ≤ a₁)).length 1 :=
            List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
              hsub x (List.mem_filter.mp hx).1 (of_decide_eq_true (List.mem_filter.mp hx).2)⟩
          have hcnt1 : (toWord r).count 1 = a₁ := by
            have hget := congrArg (fun l : List ℕ ↦ l[0]?) hwc_eq
            have hlen1 : 0 < (wordContent n (toWord r)).length := by
              rw [length_wordContent]; omega
            have hlen2 : 0 < (expandReducedContent (a₁ :: bs)).length := by
              rw [length_expandReducedContent hpos, hsum]; omega
            rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
              getElem_wordContent _ _ 0 (by omega)] at hget
            simp only [Nat.zero_add, expandReducedContent_cons, Option.some.injEq] at hget
            exact hget
          have hfilt_cnt : ((toWord r).filter (· ≤ a₁)).length = (toWord r).count 1 := by
            have h1 : (toWord r).count 1 = ((toWord r).filter (· ≤ a₁)).count 1 :=
              (List.count_filter (p := fun x ↦ decide (x ≤ a₁)) (decide_eq_true ha1)).symm
            rw [h1]
            conv_rhs => rw [hall1]
            simp
          rw [hfilt_cnt, hcnt1]
        exact List.eq_replicate_iff.mpr ⟨hlen_w, fun x hx ↦ by
          by_contra hx1
          have hx_ge1 : 1 ≤ x := by
            have hx' := (List.mem_filter.mp hx).1
            rw [mem_toWord_iff] at hx'; obtain ⟨p, rfl⟩ := hx'; omega
          have hx_le := of_decide_eq_true (List.mem_filter.mp hx).2
          have hget := congrArg (fun l : List ℕ ↦ l[x - 1]?) hwc_eq
          have hlen1 : x - 1 < (wordContent n (toWord r)).length := by
            rw [length_wordContent]; omega
          have hlen2 : x - 1 < (expandReducedContent (a₁ :: bs)).length := by
            rw [length_expandReducedContent hpos, hsum]; omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ x)
          have hsub_x : x - 1 = k + 1 := by omega
          rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
            getElem_wordContent _ _ (x - 1) (by omega), Nat.sub_add_cancel hx_ge1] at hget
          simp only [expandReducedContent_cons, List.cons_append, hsub_x,
            List.getElem_cons_succ] at hget
          rw [List.getElem_append_left (by simp; omega)] at hget
          simp only [List.getElem_replicate, Option.some.injEq] at hget
          exact (List.count_eq_zero.mp hget) (List.mem_filter.mp hx).1⟩
      have hwc_split : wordContent (a₁ + bs.sum) (toWord r) =
          wordContent a₁ w₀ ++ expandReducedContent bs := by
        rw [hsum', hwc_eq, expandReducedContent_cons]
        have hwc0 : wordContent a₁ w₀ = a₁ :: List.replicate (a₁ - 1) 0 := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 _
            rw [length_wordContent] at hi1
            rw [getElem_wordContent _ _ i hi1]
            cases i with
            | zero => simp [w₀]
            | succ i' => simp [w₀, List.count_replicate]
        rw [hwc0]
      refine mem_extWordsFinset_of_props hbs hr_flat ?_ hfilt hwc_split
      intro x hx
      rw [mem_toWord_iff] at hx
      obtain ⟨p, rfl⟩ := hx
      omega
    · intro hw
      obtain ⟨hflat, _, hlen, hbounds, hwc⟩ :=
        extWordsFinset_mem_props hw₀_ne hw₀_bounds hw₀_len hbs hw
      have hlen_n : w.length = n := by rw [hlen, hsum']
      have hbounds_n : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦ by
        have := hbounds x hx; omega
      let r₀ := ofWord w hbounds_n
      let r : Fin n → Fin n := Fin.cast hlen_n ∘ r₀ ∘ Fin.cast hlen_n.symm
      have hto : toWord r = w := by
        apply List.ext_getElem
        · rw [length_toWord]; exact hlen_n.symm
        · intro i _ hi2
          rw [getElem_toWord]
          have hmem := hbounds_n w[i] (List.getElem_mem hi2)
          simp only [r, r₀, Function.comp_apply, Fin.val_cast, ofWord_apply]
          omega
      have hwc_n : wordContent n w = expandReducedContent (a₁ :: bs) := by
        have hwc0 : wordContent a₁ w₀ = a₁ :: List.replicate (a₁ - 1) 0 := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 _
            rw [length_wordContent] at hi1
            rw [getElem_wordContent _ _ i hi1]
            cases i with
            | zero => simp [w₀]
            | succ i' => simp [w₀, List.count_replicate]
        rw [← hsum', hwc, hwc0, expandReducedContent_cons]
      have hr_cont : content r = expandReducedContent (a₁ :: bs) := by
        rw [content_eq_wordContent, hto, hwc_n]
      have hr_fub : IsFubiniRanking r := by
        rw [isFubiniRanking_iff_isFubiniContent, hr_cont]
        exact isFubiniContent_expandReducedContent hpos
      have hr_red : reducedContent r = a₁ :: bs := by
        rw [reducedContent_def, hr_cont]
        exact filter_expandReducedContent hpos
      exact ⟨r, ⟨⟨hr_fub, by rwa [hto]⟩, hr_red⟩, hto⟩
  rw [← Finset.card_image_of_injective _ (toWord_injective n), himg,
    card_extWordsFinset hw₀_ne hw₀_flat hw₀_bounds hw₀_len hbs, validWeakGaps_replicate,
    Nat.card_Ico, Nat.sub_add_cancel ha1]

/-- Composition-list version of **Theorem `\ref{wwenum}`** for any `a ∈ posCompositions n`
when `1 ≤ n`. -/
theorem card_weakFlatWeakRunsFR_reducedContent_of_mem {n : ℕ} (hn : 1 ≤ n) {a : List ℕ}
    (ha : a ∈ Combinatorics.posCompositions n) :
    ((weakFlatWeakRunsFR n).filter fun r ↦ reducedContent r = a).card =
      wwEnumCount a.head! a.tail := by
  cases a with
  | nil =>
    rw [Combinatorics.mem_posCompositions_iff] at ha
    simp at ha; omega
  | cons a₁ bs =>
    simpa using card_weakFlatWeakRunsFR_reducedContent ha

private theorem card_extWordsFinset_getLast {w₀ : List ℕ} {offset : ℕ} {bs : List ℕ}
    (hwne : w₀ ≠ []) (hwflat : IsWeaklyFlattenedWeakAscent w₀)
    (hwbounds : ∀ x ∈ w₀, 1 ≤ x ∧ x ≤ offset) (hwlen : w₀.length = offset)
    (hlast₀ : w₀.getLast? = some 1) (hbs : ∀ b ∈ bs, 1 ≤ b) :
    ((extWordsFinset w₀ offset bs).filter fun w ↦ w.getLast? = some 1).card =
      (bs.map fun b ↦ ((validWeakGaps w₀).card + 1 + b - 2).choose b).prod := by
  induction bs generalizing w₀ offset with
  | nil =>
    rw [extWordsFinset, ite_eq_left_iff.mpr (fun h ↦ absurd hwflat h)]
    simp only [List.map_nil, List.prod_nil]
    have heq : ({w₀} : Finset (List ℕ)).filter (fun w ↦ w.getLast? = some 1) = {w₀} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact hlast₀
    rw [heq, Finset.card_singleton]
  | cons b bs' ih =>
    unfold extWordsFinset
    have hb : 1 ≤ b := hbs b (List.mem_cons_self ..)
    have hbs' : ∀ x ∈ bs', 1 ≤ x := fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)
    have hw₀_lt : ∀ x ∈ w₀, x < offset + 1 := fun x hx ↦ by have := (hwbounds x hx).2; omega
    have hw₀_ne : ∀ x ∈ w₀, x ≠ offset + 1 := fun x hx ↦ ne_of_lt (hw₀_lt x hx)
    have hoffset1 : 1 ≤ offset := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil w₀ hwne
      exact le_trans (hwbounds x hx).1 (hwbounds x hx).2
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · rw [validInsertCopies_eq_biUnion hwne hw₀_lt hwflat, Finset.sum_biUnion]
      · have hsplit : Finset.range (b + 1) = insert 0 ((Finset.range (b + 1)).erase 0) :=
          (Finset.insert_erase (Finset.mem_range.mpr (Nat.succ_pos b))).symm
        rw [Finset.sum_eq_single 0]
        · have himg : ∑ w₁ ∈ (gapComps w₀.length (validWeakGaps w₀) (b - 0)).image
              (fun d ↦ insertAtGaps w₀ (offset + 1) (d ++ [0])),
              ((extWordsFinset w₁ (offset + b) bs').filter fun w ↦ w.getLast? = some 1).card =
              ∑ d ∈ gapComps w₀.length (validWeakGaps w₀) b,
                ((extWordsFinset (insertAtGaps w₀ (offset + 1) (d ++ [0]))
                  (offset + b) bs').filter fun w ↦ w.getLast? = some 1).card := by
            simp only [Nat.sub_zero]
            exact Finset.sum_image fun d₁ h₁ d₂ h₂ heq ↦ by
              simp only [Finset.mem_coe, mem_gapComps_iff] at h₁ h₂
              have hinj := insertAtGaps_injective hw₀_ne (by simp [h₁.1]) (by simp [h₂.1]) heq
              exact (List.append_cancel_right_eq _ _ _).mp hinj
          rw [himg]
          have hconst : ∀ d ∈ gapComps w₀.length (validWeakGaps w₀) b,
              ((extWordsFinset (insertAtGaps w₀ (offset + 1) (d ++ [0]))
                (offset + b) bs').filter fun w ↦ w.getLast? = some 1).card =
                (bs'.map fun b' ↦ ((validWeakGaps w₀).card + 1 + b' - 2).choose b').prod := by
            intro d hd
            rw [mem_gapComps_iff] at hd
            have hlen_cs : (d ++ [0]).length = w₀.length + 1 := by simp [hd.1]
            have hsum_cs : (d ++ [0]).sum = b := by simp [hd.2.1]
            have hw₁_ins : insertAtGaps w₀ (offset + 1) (d ++ [0]) ∈
                insertCopiesSet w₀ (offset + 1) b := by
              rw [insertCopiesSet_def]
              exact Finset.mem_image.mpr ⟨d ++ [0],
                Combinatorics.mem_weakCompositions_iff.mpr ⟨hlen_cs, hsum_cs⟩, rfl⟩
            have hc0 : (d ++ [0])[0]'(by omega) = 0 := by
              have h0_lt : 0 < d.length := by rw [hd.1]; exact List.length_pos_iff.mpr hwne
              rw [List.getElem_append_left h0_lt]
              by_contra hne0
              have h0g := hd.2.2 0 h0_lt (Nat.pos_of_ne_zero hne0)
              rw [mem_validWeakGaps_iff] at h0g; omega
            have hgaps : ∀ p, 1 ≤ p → ∀ (hp : p < w₀.length),
                0 < (d ++ [0])[p]'(by rw [hlen_cs]; omega) → validWeakGap w₀ p := by
              intro p hp1 hp2 hpos
              rw [List.getElem_append_left (by omega)] at hpos
              exact (mem_validWeakGaps_iff.mp (hd.2.2 p (by omega) hpos)).2.2
            have hw₁_flat : IsWeaklyFlattenedWeakAscent (insertAtGaps w₀ (offset + 1) (d ++ [0])) :=
              (isWeaklyFlattenedWeakAscent_insertAtGaps_iff hwne hw₀_lt hlen_cs).mpr
                ⟨hwflat, hc0, hgaps⟩
            have hw₁_len : (insertAtGaps w₀ (offset + 1) (d ++ [0])).length = offset + b := by
              rw [length_insertAtGaps hlen_cs, hwlen, hsum_cs]
            have hw₁_ne : insertAtGaps w₀ (offset + 1) (d ++ [0]) ≠ [] := by
              intro h; rw [h, List.length_nil] at hw₁_len; omega
            have hw₁_bounds : ∀ x ∈ insertAtGaps w₀ (offset + 1) (d ++ [0]),
                1 ≤ x ∧ x ≤ offset + b := fun x hx ↦ by
              have := mem_insertCopiesSet_bounds (fun z hz ↦ ⟨(hwbounds z hz).1, hw₀_lt z hz⟩)
                (by omega) hw₁_ins x hx
              omega
            have hlast_0 : (d ++ [0])[w₀.length]'(by omega) = 0 := by
              rw [List.getElem_append_right (by omega)]; simp [hd.1]
            have hw₁_last : (insertAtGaps w₀ (offset + 1) (d ++ [0])).getLast? = some 1 := by
              rw [getLast?_insertAtGaps hwne hlen_cs,
                ite_eq_left_iff.mpr (fun h ↦ absurd hlast_0 h), hlast₀]
            have hcard_gaps := validWeakGaps_insertAtGaps_card hwne hw₀_lt hlen_cs hc0 hgaps
            rw [hlast_0, add_zero] at hcard_gaps
            rw [ih hw₁_ne hw₁_flat hw₁_bounds hw₁_len hw₁_last hbs', hcard_gaps]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
          have hsub : validWeakGaps w₀ ⊆ Finset.range w₀.length := fun p hp ↦ by
            rw [mem_validWeakGaps_iff] at hp; exact Finset.mem_range.mpr hp.2.1
          have hstep := wwEnumCount_step_eq_multichoose (t := (validWeakGaps w₀).card + 1)
            (b := b) (j := 0) (by omega) (Nat.zero_le b)
          simp only [Nat.add_sub_cancel, Nat.sub_zero] at hstep
          rw [card_gapComps hsub b, ← hstep, List.map_cons, List.prod_cons]
        · intro j hj hj0
          rw [Finset.mem_range] at hj
          apply Finset.sum_eq_zero
          intro w₁ hw₁
          rw [Finset.mem_image] at hw₁
          obtain ⟨d, hd, rfl⟩ := hw₁
          rw [mem_gapComps_iff] at hd
          have hlen_cs : (d ++ [j]).length = w₀.length + 1 := by simp [hd.1]
          have hsum_cs : (d ++ [j]).sum = b := by simp [hd.2.1]; omega
          have hw₁_ins : insertAtGaps w₀ (offset + 1) (d ++ [j]) ∈
              insertCopiesSet w₀ (offset + 1) b := by
            rw [insertCopiesSet_def]
            exact Finset.mem_image.mpr ⟨d ++ [j],
              Combinatorics.mem_weakCompositions_iff.mpr ⟨hlen_cs, hsum_cs⟩, rfl⟩
          have hw₁_len : (insertAtGaps w₀ (offset + 1) (d ++ [j])).length = offset + b := by
            rw [length_insertAtGaps hlen_cs, hwlen, hsum_cs]
          have hw₁_ne : insertAtGaps w₀ (offset + 1) (d ++ [j]) ≠ [] := by
            intro h; rw [h, List.length_nil] at hw₁_len; omega
          have hw₁_bounds : ∀ x ∈ insertAtGaps w₀ (offset + 1) (d ++ [j]),
              1 ≤ x ∧ x ≤ offset + b := fun x hx ↦ by
            have := mem_insertCopiesSet_bounds (fun z hz ↦ ⟨(hwbounds z hz).1, hw₀_lt z hz⟩)
              (by omega) hw₁_ins x hx
            omega
          have hlast_j : (d ++ [j])[w₀.length]'(by omega) = j := by
            rw [List.getElem_append_right (by omega)]; simp [hd.1]
          have hw₁_last : (insertAtGaps w₀ (offset + 1) (d ++ [j])).getLast? =
              some (offset + 1) := by
            have hne0 : (d ++ [j])[w₀.length]'(by omega) ≠ 0 := by rw [hlast_j]; exact hj0
            rw [getLast?_insertAtGaps hwne hlen_cs, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw hlast1
          have hfilt := (extWordsFinset_mem_props hw₁_ne hw₁_bounds hw₁_len hbs' hw).2.1
          have hne_w : w ≠ [] := by
            intro h; rw [h] at hlast1; simp at hlast1
          have hw_end : w.getLast hne_w = 1 := by
            have := List.getLast?_eq_some_getLast hne_w
            rw [hlast1] at this
            exact Option.some.inj this.symm
          have hsub1 : ∀ x ∈ w, x = w.getLast hne_w → x ≤ offset + b := fun x _ hx ↦ by
            rw [hx, hw_end]; omega
          have hfilt_last : (w.filter (· ≤ offset + b)).getLast? = w.getLast? := by
            rcases List.eq_nil_or_concat w with rfl | ⟨u, y, rfl⟩
            · exact absurd rfl hne_w
            · simp only [List.concat_eq_append] at hlast1 ⊢
              have hy : y = 1 := by
                rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast1
                simpa using hlast1
              subst hy
              rw [List.filter_append, List.filter_cons]
              simp only [decide_eq_true (by omega : 1 ≤ offset + b), ↓reduceIte,
                List.filter_nil]
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rw [hfilt, hw₁_last] at hfilt_last
          rw [hlast1] at hfilt_last
          have heq1 : offset + 1 = 1 := Option.some.inj hfilt_last
          omega
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos b)) hnot
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w₁ h1 h2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨d₁, hd₁, rfl⟩ := h1
        obtain ⟨d₂, hd₂, heq⟩ := h2
        rw [mem_gapComps_iff] at hd₁ hd₂
        have hinj := insertAtGaps_injective hw₀_ne (by simp [hd₂.1]) (by simp [hd₁.1]) heq
        have hget := congrArg (fun l : List ℕ ↦ l[w₀.length]?) hinj
        rw [List.getElem?_eq_getElem (by simp [hd₂.1]),
          List.getElem?_eq_getElem (by simp [hd₁.1]),
          List.getElem_append_right hd₂.1.le, List.getElem_append_right hd₁.1.le] at hget
        simp only [hd₁.1, hd₂.1, Nat.sub_self, List.getElem_cons_zero, Option.some.injEq] at hget
        exact hne hget.symm
    · intro w₁ h₁ w₂ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      have hw₁_bounds : ∀ x ∈ w₁, 1 ≤ x ∧ x ≤ offset + b := fun x hx ↦ by
        have := mem_insertCopiesSet_bounds (fun z hz ↦ ⟨(hwbounds z hz).1, hw₀_lt z hz⟩)
          (by omega) h₁.1 x hx
        omega
      have hw₂_bounds : ∀ x ∈ w₂, 1 ≤ x ∧ x ≤ offset + b := fun x hx ↦ by
        have := mem_insertCopiesSet_bounds (fun z hz ↦ ⟨(hwbounds z hz).1, hw₀_lt z hz⟩)
          (by omega) h₂.1 x hx
        omega
      have hw₁_len : w₁.length = offset + b := by
        rw [insertCopiesSet_def] at h₁
        obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp h₁.1
        rw [Combinatorics.mem_weakCompositions_iff] at hcs
        rw [length_insertAtGaps hcs.1, hwlen, hcs.2]
      have hw₂_len : w₂.length = offset + b := by
        rw [insertCopiesSet_def] at h₂
        obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp h₂.1
        rw [Combinatorics.mem_weakCompositions_iff] at hcs
        rw [length_insertAtGaps hcs.1, hwlen, hcs.2]
      have hw₁_ne : w₁ ≠ [] := by
        intro h; rw [h, List.length_nil] at hw₁_len; omega
      have hw₂_ne : w₂ ≠ [] := by
        intro h; rw [h, List.length_nil] at hw₂_len; omega
      rw [Finset.mem_filter] at hw₁ hw₂
      have hp1 := (extWordsFinset_mem_props hw₁_ne hw₁_bounds hw₁_len hbs' hw₁.1).2.1
      have hp2 := (extWordsFinset_mem_props hw₂_ne hw₂_bounds hw₂_len hbs' hw₂.1).2.1
      exact hne (hp1.symm.trans hp2)

/-- **Corollary `\ref{cor:ends_in_1}`** (word-last form): the number of weakly flattened Fubini
rankings with runs of weak ascents on `n` competitors having reduced content `a₁ :: bs` and
ending in `1` (`(toWord r).getLast? = some 1`) equals `∏ b ∈ bs, Nat.choose (a₁ + b - 2) b`. -/
theorem card_weakFlatWeakRunsFR_reducedContent_ends_in_one_getLast {n a₁ : ℕ} {bs : List ℕ}
    (ha : a₁ :: bs ∈ Combinatorics.posCompositions n) :
    ((weakFlatWeakRunsFR n).filter fun r ↦
        reducedContent r = a₁ :: bs ∧ (toWord r).getLast? = some 1).card =
      (bs.map fun b ↦ (a₁ + b - 2).choose b).prod := by
  rw [Combinatorics.mem_posCompositions_iff] at ha
  obtain ⟨hpos, hsum⟩ := ha
  have ha1 : 1 ≤ a₁ := hpos a₁ (List.mem_cons_self ..)
  have hbs : ∀ b ∈ bs, 1 ≤ b := fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
  have hsum' : a₁ + bs.sum = n := by simpa [List.sum_cons] using hsum
  let w₀ := List.replicate a₁ 1
  have hw₀_ne : w₀ ≠ [] := by simp [w₀]; omega
  have hw₀_flat : IsWeaklyFlattenedWeakAscent w₀ :=
    (isFlattenedWeakAscent_of_weakAscentRunCount_le_one
      ((weakAscentRunCount_le_one_iff_pairwise_le w₀).mpr
        (List.pairwise_replicate.mpr (Or.inr le_rfl)))).isWeaklyFlattenedWeakAscent
  have hw₀_bounds : ∀ x ∈ w₀, 1 ≤ x ∧ x ≤ a₁ := fun x hx ↦ by
    rw [(List.mem_replicate.mp hx).2]; exact ⟨le_rfl, ha1⟩
  have hw₀_len : w₀.length = a₁ := List.length_replicate
  have hlast₀ : w₀.getLast? = some 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ha1
    rw [show w₀ = List.replicate (k + 1) 1 by simp [w₀, hk], List.getLast?_replicate]
    simp
  have himg : ((weakFlatWeakRunsFR n).filter fun r ↦
      reducedContent r = a₁ :: bs ∧ (toWord r).getLast? = some 1).image toWord =
      (extWordsFinset w₀ a₁ bs).filter fun w ↦ w.getLast? = some 1 := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, mem_weakFlatWeakRunsFR]
    constructor
    · rintro ⟨r, ⟨⟨hr_fub, hr_flat⟩, hred, hlast⟩, rfl⟩
      refine ⟨?_, hlast⟩
      have hsub : toWord r ∈ ((weakFlatWeakRunsFR n).filter fun r ↦
          reducedContent r = a₁ :: bs).image toWord :=
        Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
          ⟨mem_weakFlatWeakRunsFR.mpr ⟨hr_fub, hr_flat⟩, hred⟩, rfl⟩
      have hwc_eq : wordContent n (toWord r) = expandReducedContent (a₁ :: bs) := by
        rw [← content_eq_wordContent, ← hred, expandReducedContent_reducedContent hr_fub]
      have hfilt : (toWord r).filter (· ≤ a₁) = w₀ := by
        have hcnt1 : (toWord r).count 1 = a₁ := by
          have hget := congrArg (fun l : List ℕ ↦ l[0]?) hwc_eq
          have hlen1 : 0 < (wordContent n (toWord r)).length := by
            rw [length_wordContent]; omega
          have hlen2 : 0 < (expandReducedContent (a₁ :: bs)).length := by
            rw [length_expandReducedContent hpos, hsum]; omega
          rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
            getElem_wordContent _ _ 0 (by omega)] at hget
          simp only [Nat.zero_add, expandReducedContent_cons, Option.some.injEq] at hget
          exact hget
        have hsub1 : ∀ x ∈ toWord r, x ≤ a₁ → x = 1 := by
          intro x hx hxle
          by_contra hx1
          have hx_ge1 : 1 ≤ x := by
            rw [mem_toWord_iff] at hx; obtain ⟨p, rfl⟩ := hx; omega
          have hget := congrArg (fun l : List ℕ ↦ l[x - 1]?) hwc_eq
          have hlen1 : x - 1 < (wordContent n (toWord r)).length := by
            rw [length_wordContent]; omega
          have hlen2 : x - 1 < (expandReducedContent (a₁ :: bs)).length := by
            rw [length_expandReducedContent hpos, hsum]; omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ x)
          have hsub_x : x - 1 = k + 1 := by omega
          rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
            getElem_wordContent _ _ (x - 1) (by omega), Nat.sub_add_cancel hx_ge1] at hget
          simp only [expandReducedContent_cons, List.cons_append, hsub_x,
            List.getElem_cons_succ] at hget
          rw [List.getElem_append_left (by simp; omega)] at hget
          simp only [List.getElem_replicate, Option.some.injEq] at hget
          exact (List.count_eq_zero.mp hget) hx
        have hall1 : (toWord r).filter (· ≤ a₁) =
            List.replicate ((toWord r).filter (· ≤ a₁)).length 1 :=
          List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
            hsub1 x (List.mem_filter.mp hx).1 (of_decide_eq_true (List.mem_filter.mp hx).2)⟩
        have hlen_w : ((toWord r).filter (· ≤ a₁)).length = a₁ := by
          have h1 : (toWord r).count 1 = ((toWord r).filter (· ≤ a₁)).count 1 :=
            (List.count_filter (p := fun x ↦ decide (x ≤ a₁)) (decide_eq_true ha1)).symm
          have h2 : ((toWord r).filter (· ≤ a₁)).count 1 =
              ((toWord r).filter (· ≤ a₁)).length := by
            conv_lhs => rw [hall1]
            simp
          omega
        rw [hall1, hlen_w]
      have hwc_split : wordContent (a₁ + bs.sum) (toWord r) =
          wordContent a₁ w₀ ++ expandReducedContent bs := by
        rw [hsum', hwc_eq, expandReducedContent_cons]
        have hwc0 : wordContent a₁ w₀ = a₁ :: List.replicate (a₁ - 1) 0 := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 _
            rw [length_wordContent] at hi1; rw [getElem_wordContent _ _ i hi1]
            cases i with | zero => simp [w₀] | succ _ => simp [w₀, List.count_replicate]
        rw [hwc0]
      refine mem_extWordsFinset_of_props hbs hr_flat ?_ hfilt hwc_split
      intro x hx; rw [mem_toWord_iff] at hx; obtain ⟨p, rfl⟩ := hx; omega
    · rintro ⟨hw, hlast⟩
      obtain ⟨hflat, _, hlen, hbounds, hwc⟩ :=
        extWordsFinset_mem_props hw₀_ne hw₀_bounds hw₀_len hbs hw
      have hlen_n : w.length = n := by rw [hlen, hsum']
      have hbounds_n : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦ by
        have := hbounds x hx; omega
      let r₀ := ofWord w hbounds_n
      let r : Fin n → Fin n := Fin.cast hlen_n ∘ r₀ ∘ Fin.cast hlen_n.symm
      have hto : toWord r = w := by
        apply List.ext_getElem
        · rw [length_toWord]; exact hlen_n.symm
        · intro i _ hi2
          rw [getElem_toWord]
          have hmem := hbounds_n w[i] (List.getElem_mem hi2)
          simp only [r, r₀, Function.comp_apply, Fin.val_cast, ofWord_apply]
          omega
      have hwc_n : wordContent n w = expandReducedContent (a₁ :: bs) := by
        have hwc0 : wordContent a₁ w₀ = a₁ :: List.replicate (a₁ - 1) 0 := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 _
            rw [length_wordContent] at hi1; rw [getElem_wordContent _ _ i hi1]
            cases i with | zero => simp [w₀] | succ _ => simp [w₀, List.count_replicate]
        rw [← hsum', hwc, hwc0, expandReducedContent_cons]
      have hr_cont : content r = expandReducedContent (a₁ :: bs) := by
        rw [content_eq_wordContent, hto, hwc_n]
      have hr_fub : IsFubiniRanking r := by
        rw [isFubiniRanking_iff_isFubiniContent, hr_cont]
        exact isFubiniContent_expandReducedContent hpos
      have hr_red : reducedContent r = a₁ :: bs := by
        rw [reducedContent_def, hr_cont]; exact filter_expandReducedContent hpos
      exact ⟨r, ⟨⟨hr_fub, by rwa [hto]⟩, hr_red, by rwa [hto]⟩, hto⟩
  rw [← Finset.card_image_of_injective _ (toWord_injective n), himg,
    card_extWordsFinset_getLast hw₀_ne hw₀_flat hw₀_bounds hw₀_len hlast₀ hbs,
    validWeakGaps_replicate, Nat.card_Ico, Nat.sub_add_cancel ha1]

/-- **Corollary `\ref{cor:ends_in_1}`** (ranking-entry form): the number of weakly flattened Fubini
rankings with runs of weak ascents on `n` competitors having reduced content `a₁ :: bs` and
ending in rank `1` (`(r ⟨n - 1, _⟩ : ℕ) = 0`) equals `∏ b ∈ bs, Nat.choose (a₁ + b - 2) b`. -/
theorem card_weakFlatWeakRunsFR_reducedContent_ends_in_one {n a₁ : ℕ} {bs : List ℕ}
    (ha : a₁ :: bs ∈ Combinatorics.posCompositions n) :
    ((weakFlatWeakRunsFR n).filter fun r ↦
        reducedContent r = a₁ :: bs ∧
          (r ⟨n - 1, by
            have h1 := (Combinatorics.mem_posCompositions_iff.mp ha).1 a₁ (List.mem_cons_self ..)
            have h2 := (Combinatorics.mem_posCompositions_iff.mp ha).2
            simp only [List.sum_cons] at h2; omega⟩ : ℕ) = 0).card =
      (bs.map fun b ↦ (a₁ + b - 2).choose b).prod := by
  have hn : 1 ≤ n := by
    have h1 := (Combinatorics.mem_posCompositions_iff.mp ha).1 a₁ (List.mem_cons_self ..)
    have h2 := (Combinatorics.mem_posCompositions_iff.mp ha).2
    simp only [List.sum_cons] at h2; omega
  have heq : (weakFlatWeakRunsFR n).filter (fun r ↦
      reducedContent r = a₁ :: bs ∧ (r ⟨n - 1, by omega⟩ : ℕ) = 0) =
      (weakFlatWeakRunsFR n).filter (fun r ↦
        reducedContent r = a₁ :: bs ∧ (toWord r).getLast? = some 1) := by
    ext r
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _ _
    have hne : toWord r ≠ [] := by
      intro h; have hlen := congrArg List.length h; simp [length_toWord] at hlen; omega
    have hlast : (toWord r).getLast? = some ((toWord r)[n - 1]'(by rw [length_toWord]; omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      simp [length_toWord]
    rw [hlast, getElem_toWord]
    simp only [Option.some.injEq]
    constructor <;> intro h <;> omega
  rw [heq]
  exact card_weakFlatWeakRunsFR_reducedContent_ends_in_one_getLast ha

/-- First remark following Corollary `\ref{cor:ends_in_1}`: for `n ≥ 2`, no weakly flattened
Fubini ranking with runs of weak ascents of reduced content `(1, 1, ..., 1)` ends in `1`. -/
theorem card_weakFlatWeakRunsFR_ones_ends_in_one {n : ℕ} (hn : 2 ≤ n) :
    ((weakFlatWeakRunsFR n).filter fun r ↦
        reducedContent r = List.replicate n 1 ∧ (toWord r).getLast? = some 1).card = 0 := by
  have hrep : List.replicate n 1 = 1 :: List.replicate (n - 1) 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [List.replicate_succ]
  have ha : 1 :: List.replicate (n - 1) 1 ∈ Combinatorics.posCompositions n := by
    rw [Combinatorics.mem_posCompositions_iff]
    refine ⟨fun k hk ↦ ?_, by simp; omega⟩
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact le_rfl
    · rw [(List.mem_replicate.mp hk').2]
  rw [hrep, card_weakFlatWeakRunsFR_reducedContent_ends_in_one_getLast ha]
  refine List.prod_eq_zero (List.mem_map.mpr ⟨1, List.mem_replicate.mpr ⟨by omega, rfl⟩, ?_⟩)
  simp

/-- Second remark following Corollary `\ref{cor:ends_in_1}`: the count of weakly flattened
Fubini rankings with runs of weak ascents ending in `1` is invariant under permuting the tail
entries `bs` of the reduced content `a₁ :: bs`. -/
theorem card_weakFlatWeakRunsFR_ends_in_one_perm {n a₁ : ℕ} {bs bs' : List ℕ}
    (ha : a₁ :: bs ∈ Combinatorics.posCompositions n) (hperm : bs.Perm bs') :
    ((weakFlatWeakRunsFR n).filter fun r ↦
        reducedContent r = a₁ :: bs ∧ (toWord r).getLast? = some 1).card =
      ((weakFlatWeakRunsFR n).filter fun r ↦
        reducedContent r = a₁ :: bs' ∧ (toWord r).getLast? = some 1).card := by
  have ha' : a₁ :: bs' ∈ Combinatorics.posCompositions n := by
    rw [Combinatorics.mem_posCompositions_iff] at ha ⊢
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk'
      · exact ha.1 k (List.mem_cons_self ..)
      · exact ha.1 k (List.mem_cons_of_mem _ (hperm.mem_iff.mpr hk'))
    · simpa [List.sum_cons, hperm.sum_eq] using ha.2
  rw [card_weakFlatWeakRunsFR_reducedContent_ends_in_one_getLast ha,
    card_weakFlatWeakRunsFR_reducedContent_ends_in_one_getLast ha']
  exact (hperm.map (fun b ↦ (a₁ + b - 2).choose b)).prod_eq

end MainTheorems

end Papers.arxiv_2504_06466
