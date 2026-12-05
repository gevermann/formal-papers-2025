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

public import Papers.arxiv_2504_06466.MixedAscentGaps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Mixed Conditions: Weakly Flattened Fubini Rankings with Runs of Strict Ascents

Enumeration and run-count bounds for weakly flattened Fubini rankings with runs of strict ascents
(`arXiv:2504.06466`, Section 5.1), building on the strict-ascent gap insertion and subset
composition machinery in `Papers.«arxiv-2504.06466».MixedAscentGaps` and verified under standard
Lean axioms:

- **Reduced-content enumeration (`card_weakFlatRunsFR_reducedContent`,
  `card_weakFlatRunsFR_reducedContent_of_mem`)**: Theorem `\ref{wsenum}` proving
  `|\wflatruns(\FR_n; \mathbf{a})| = \mathrm{wsEnumCount}(a_1, \mathbf{b})`.
- **Content-maximum lower bound (`max_content_le_ascentRunCount_of_mem_weakFlatRunsFRk`,
  `foldl_max_content_le_ascentRunCount`, `maximum?_content_le_ascentRunCount`)**: every entry of
  the content of `r ∈ \wflatruns_k(\FR_n)` is at most `k`.
- **Attainment of the lower bound (`exists_weakFlatRunsFRk_max_content`)**: for every valid
  Fubini content `a` of length `n ≥ 1`, constructing a ranking `r ∈ \wflatruns_{\max a}(\FR_n)`
  with content `a` by `a.foldl max 0` strictly increasing rounds.

## Main declarations

- `Papers.«arxiv-2504.06466».card_weakFlatRunsFR_reducedContent`,
  `Papers.«arxiv-2504.06466».card_weakFlatRunsFR_reducedContent_of_mem`.
- `Papers.«arxiv-2504.06466».max_content_le_ascentRunCount_of_mem_weakFlatRunsFRk`,
  `Papers.«arxiv-2504.06466».foldl_max_content_le_ascentRunCount`,
  `Papers.«arxiv-2504.06466».maximum?_content_le_ascentRunCount`,
  `Papers.«arxiv-2504.06466».exists_weakFlatRunsFRk_max_content`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 5.1:
Theorem `\ref{wsenum}` and the content-maximum lower-bound and attainment lemma).

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Recursive word-extension set and `wsEnumCount` equality -/

section StrictExtendedWords

private def strictExtWordsFinset (w₀ : List ℕ) (offset : ℕ) : List ℕ → Finset (List ℕ)
  | [] => if IsWeaklyFlattenedAscent w₀ then {w₀} else ∅
  | b :: bs =>
    ((insertCopiesSet w₀ (offset + 1) b).filter IsWeaklyFlattenedAscent).biUnion
      fun w₁ ↦ strictExtWordsFinset w₁ (offset + b) bs

private theorem strictExtWordsFinset_mem_props {w₀ : List ℕ} {offset : ℕ} {bs : List ℕ}
    (hwne : w₀ ≠ []) (hwbounds : ∀ x ∈ w₀, 1 ≤ x ∧ x ≤ offset) (hwlen : w₀.length = offset)
    (hbs : ∀ b ∈ bs, 1 ≤ b) {w : List ℕ} (hw : w ∈ strictExtWordsFinset w₀ offset bs) :
    IsWeaklyFlattenedAscent w ∧ w.filter (· ≤ offset) = w₀ ∧
      w.length = offset + bs.sum ∧ (∀ x ∈ w, 1 ≤ x ∧ x ≤ offset + bs.sum) ∧
      wordContent (offset + bs.sum) w = wordContent offset w₀ ++ expandReducedContent bs := by
  induction bs generalizing w₀ offset with
  | nil =>
    unfold strictExtWordsFinset at hw
    split_ifs at hw with hflat
    · rw [Finset.mem_singleton] at hw
      rw [hw]
      have hfilt : w₀.filter (· ≤ offset) = w₀ := by
        rw [List.filter_eq_self]; intro x hx; simp [(hwbounds x hx).2]
      refine ⟨hflat, hfilt, by simp [hwlen], fun x hx ↦ by simpa using hwbounds x hx,
        by simp [expandReducedContent_nil]⟩
    · simp at hw
  | cons b bs' ih =>
    unfold strictExtWordsFinset at hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨w₁, hw₁_mem, hw_mem⟩ := hw
    rw [Finset.mem_filter] at hw₁_mem
    obtain ⟨hw₁_ins, _⟩ := hw₁_mem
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
        by_cases hz : z ≤ offset
        · simp [hz, show z ≤ offset + b by omega]
        · simp [hz]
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
          have := (hwbounds z hmem_filt).2; omega
        by_cases hx_le : x ≤ offset
        · simp [hx_le, show x ≠ offset + 1 by omega]
        · have hx_eq : x = offset + 1 := by by_contra hne; exact hnot x (by omega) hxb.2 hx
          simp [hx_eq]
      rw [hfilt1, hw₁_filt]
    have hwc1 : wordContent (offset + b) w₁ =
        wordContent offset w₀ ++ b :: List.replicate (b - 1) 0 := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 _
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
            have := (hwbounds (i + 1) hmem_filt).2; omega
    have hwc' : wordContent (offset + (b :: bs').sum) w =
        wordContent offset w₀ ++ expandReducedContent (b :: bs') := by
      have hsum : offset + (b :: bs').sum = offset + b + bs'.sum := by simp [add_assoc]
      rw [hsum, hwc, hwc1, expandReducedContent_cons, List.append_assoc]
    exact ⟨hflat, hfilt0, by simpa [add_assoc] using hlen,
      fun x hx ↦ by simpa [add_assoc] using hbounds x hx, hwc'⟩

private theorem card_strictExtWordsFinset {w₀ : List ℕ} {offset : ℕ} {bs : List ℕ}
    (hwne : w₀ ≠ []) (hwflat : IsWeaklyFlattenedAscent w₀)
    (hwbounds : ∀ x ∈ w₀, 1 ≤ x ∧ x ≤ offset) (hwlen : w₀.length = offset)
    (hbs : ∀ b ∈ bs, 1 ≤ b) :
    (strictExtWordsFinset w₀ offset bs).card = wsEnumCount ((validAscentGaps w₀).card + 1) bs := by
  induction bs generalizing w₀ offset with
  | nil => simp [strictExtWordsFinset, hwflat]
  | cons b bs' ih =>
    unfold strictExtWordsFinset
    have hb : 1 ≤ b := hbs b (List.mem_cons_self ..)
    have hbs' : ∀ x ∈ bs', 1 ≤ x := fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)
    have hw₀_lt : ∀ x ∈ w₀, x < offset + 1 := fun x hx ↦ by have := (hwbounds x hx).2; omega
    have hw₀_ne : ∀ x ∈ w₀, x ≠ offset + 1 := fun x hx ↦ ne_of_lt (hw₀_lt x hx)
    have hsub : validAscentGaps w₀ ⊆ Finset.range w₀.length := fun p hp ↦ by
      rw [mem_validAscentGaps_iff] at hp; exact Finset.mem_range.mpr hp.2.1
    rw [Finset.card_biUnion]
    · rw [validInsertCopies_strict_eq_biUnion hwne hw₀_lt hwflat, Finset.sum_biUnion]
      · rw [wsEnumCount_cons]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have himg : ∑ w₁ ∈ (subsetComps w₀.length (validAscentGaps w₀) (b - j)).image
            (fun d ↦ insertAtGaps w₀ (offset + 1) (d ++ [j])),
            (strictExtWordsFinset w₁ (offset + b) bs').card =
            ∑ d ∈ subsetComps w₀.length (validAscentGaps w₀) (b - j),
              (strictExtWordsFinset (insertAtGaps w₀ (offset + 1) (d ++ [j]))
                (offset + b) bs').card :=
          Finset.sum_image fun d₁ h₁ d₂ h₂ heq ↦ by
            simp only [Finset.mem_coe, mem_subsetComps_iff hsub] at h₁ h₂
            have hinj := insertAtGaps_injective hw₀_ne (by simp [h₁.1]) (by simp [h₂.1]) heq
            exact (List.append_cancel_right_eq _ _ _).mp hinj
        rw [himg]
        have hconst : ∀ d ∈ subsetComps w₀.length (validAscentGaps w₀) (b - j),
            (strictExtWordsFinset (insertAtGaps w₀ (offset + 1) (d ++ [j]))
              (offset + b) bs').card =
              wsEnumCount ((validAscentGaps w₀).card + 1 + j) bs' := by
          intro d hd
          rw [mem_subsetComps_iff hsub] at hd
          have hlen_cs : (d ++ [j]).length = w₀.length + 1 := by simp [hd.1]
          have hsum_cs : (d ++ [j]).sum = b := by simp [hd.2.1]; omega
          have hw₁_ins : insertAtGaps w₀ (offset + 1) (d ++ [j]) ∈
              insertCopiesSet w₀ (offset + 1) b := by
            rw [insertCopiesSet_def]
            exact Finset.mem_image.mpr ⟨d ++ [j],
              Combinatorics.mem_weakCompositions_iff.mpr ⟨hlen_cs, hsum_cs⟩, rfl⟩
          have hc0 : (d ++ [j])[0]'(by rw [hlen_cs]; omega) = 0 := by
            have h0_lt : 0 < d.length := by rw [hd.1]; exact List.length_pos_iff.mpr hwne
            rw [List.getElem_append_left h0_lt]
            by_contra hne0
            have h0g := hd.2.2.2 0 h0_lt (Nat.pos_of_ne_zero hne0)
            rw [mem_validAscentGaps_iff] at h0g; omega
          have hcle : ∀ p, 1 ≤ p → ∀ (hp : p < w₀.length),
              (d ++ [j])[p]'(by rw [hlen_cs]; omega) ≤ 1 := by
            intro p hp1 hp2
            rw [List.getElem_append_left (by omega)]
            exact hd.2.2.1 p (by omega)
          have hgaps : ∀ p, 1 ≤ p → ∀ (hp : p < w₀.length),
              0 < (d ++ [j])[p]'(by rw [hlen_cs]; omega) → validAscentGap w₀ p := by
            intro p hp1 hp2 hpos
            rw [List.getElem_append_left (by omega)] at hpos
            exact (mem_validAscentGaps_iff.mp (hd.2.2.2 p (by omega) hpos)).2.2
          have hw₁_flat : IsWeaklyFlattenedAscent (insertAtGaps w₀ (offset + 1) (d ++ [j])) :=
            (isWeaklyFlattenedAscent_insertAtGaps_iff hwne hw₀_lt hlen_cs).mpr
              ⟨hwflat, hc0, hcle, hgaps⟩
          have hw₁_len : (insertAtGaps w₀ (offset + 1) (d ++ [j])).length = offset + b := by
            rw [length_insertAtGaps hlen_cs, hwlen, hsum_cs]
          have hw₁_ne : insertAtGaps w₀ (offset + 1) (d ++ [j]) ≠ [] := by
            intro h; rw [h, List.length_nil] at hw₁_len; omega
          have hw₁_bounds : ∀ x ∈ insertAtGaps w₀ (offset + 1) (d ++ [j]),
              1 ≤ x ∧ x ≤ offset + b := fun x hx ↦ by
            have := mem_insertCopiesSet_bounds (fun z hz ↦ ⟨(hwbounds z hz).1, hw₀_lt z hz⟩)
              (by omega) hw₁_ins x hx
            omega
          have hcard_gaps :=
            validAscentGaps_insertAtGaps_card hwne hw₀_lt hlen_cs hc0 hcle hgaps
          have hlast_j : (d ++ [j])[w₀.length]'(by rw [hlen_cs]; omega) = j := by
            rw [List.getElem_append_right hd.1.le]; simp [hd.1]
          rw [hlast_j] at hcard_gaps
          rw [ih hw₁_ne hw₁_flat hw₁_bounds hw₁_len hbs', hcard_gaps]
          congr 1; omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
          card_subsetComps hsub (b - j), Nat.add_sub_cancel]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w₁ h1 h2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨d₁, hd₁, rfl⟩ := h1
        obtain ⟨d₂, hd₂, heq⟩ := h2
        rw [mem_subsetComps_iff hsub] at hd₁ hd₂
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
      have hp1 := (strictExtWordsFinset_mem_props hw₁_ne hw₁_bounds hw₁_len hbs' hw₁).2.1
      have hp2 := (strictExtWordsFinset_mem_props hw₂_ne hw₂_bounds hw₂_len hbs' hw₂).2.1
      exact hne (hp1.symm.trans hp2)

private theorem mem_strictExtWordsFinset_of_props {w₀ : List ℕ} {offset : ℕ} {bs : List ℕ}
    (hbs : ∀ b ∈ bs, 1 ≤ b) {w : List ℕ}
    (hwflat : IsWeaklyFlattenedAscent w)
    (hwbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ offset + bs.sum)
    (hfilt : w.filter (· ≤ offset) = w₀)
    (hwc : wordContent (offset + bs.sum) w = wordContent offset w₀ ++ expandReducedContent bs) :
    w ∈ strictExtWordsFinset w₀ offset bs := by
  induction bs generalizing w₀ offset with
  | nil =>
    unfold strictExtWordsFinset
    have hself : w.filter (· ≤ offset) = w := by
      rw [List.filter_eq_self]; intro x hx; simpa using (hwbounds x hx).2
    have hweq : w = w₀ := hself.symm.trans hfilt
    subst hweq; simp [hwflat]
  | cons b bs' ih =>
    unfold strictExtWordsFinset
    rw [Finset.mem_biUnion]
    have hb : 1 ≤ b := hbs b (List.mem_cons_self ..)
    have hbs' : ∀ x ∈ bs', 1 ≤ x := fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx)
    let w₁ := w.filter (· ≤ offset + b)
    have hw₁_flat : IsWeaklyFlattenedAscent w₁ :=
      isWeaklyFlattenedAscent_filter_le (offset + b) hwflat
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
      have hlen2 :
          z - 1 < (wordContent offset w₀ ++ expandReducedContent (b :: bs')).length := by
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
      have := of_decide_eq_true hx.2; omega
    have hw₁_cnt : w₁.count (offset + 1) = b := by
      dsimp [w₁]
      rw [List.count_filter (p := fun x ↦ decide (x ≤ offset + b))
        (decide_eq_true (by omega)), hw_cnt_M]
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
            rw [List.count_eq_zero] at hz; exact hz hx
      · simp [hx1, show ¬ (x ≤ offset) by omega]
    have hw₁_mem : w₁ ∈ (insertCopiesSet w₀ (offset + 1) b).filter IsWeaklyFlattenedAscent :=
      Finset.mem_filter.mpr ⟨(mem_insertCopiesSet_iff hw₀_ne).mpr ⟨hw₁_filt, hw₁_cnt⟩, hw₁_flat⟩
    have hwc_rec : wordContent (offset + b + bs'.sum) w =
        wordContent (offset + b) w₁ ++ expandReducedContent bs' := by
      apply List.ext_getElem
      · simp [length_expandReducedContent hbs']
      · intro i hi1 _
        rw [length_wordContent] at hi1; rw [getElem_wordContent _ _ i hi1]
        by_cases hib : i < offset + b
        · rw [List.getElem_append_left (by simp [hib]), getElem_wordContent _ _ i hib]
          dsimp [w₁]
          exact (List.count_filter (p := fun x ↦ decide (x ≤ offset + b))
            (decide_eq_true (by omega))).symm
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

end StrictExtendedWords

/-! ### Theorem `\ref{wsenum}` and content-maximum run-count bounds -/

section MainTheorems

/-- **Theorem `\ref{wsenum}`**: the number of weakly flattened Fubini rankings with runs of strict
ascents on `n` competitors having reduced content `a₁ :: bs` equals `wsEnumCount a₁ bs`. -/
theorem card_weakFlatRunsFR_reducedContent {n a₁ : ℕ} {bs : List ℕ}
    (ha : a₁ :: bs ∈ Combinatorics.posCompositions n) :
    ((weakFlatRunsFR n).filter fun r ↦ reducedContent r = a₁ :: bs).card =
      wsEnumCount a₁ bs := by
  rw [Combinatorics.mem_posCompositions_iff] at ha
  obtain ⟨hpos, hsum⟩ := ha
  have ha1 : 1 ≤ a₁ := hpos a₁ (List.mem_cons_self ..)
  have hbs : ∀ b ∈ bs, 1 ≤ b := fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
  have hsum' : a₁ + bs.sum = n := by simpa [List.sum_cons] using hsum
  let w₀ := List.replicate a₁ 1
  have hw₀_ne : w₀ ≠ [] := by simp [w₀]; omega
  have hw₀_flat : IsWeaklyFlattenedAscent w₀ := by
    rw [isWeaklyFlattenedAscent_iff, ascentLeadingTerms_def]
    have hrep : ∀ m : ℕ, leadingTermsByRel (· < ·) (List.replicate m 1) = List.replicate m 1 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
          rw [List.replicate_succ, List.replicate_succ, leadingTermsByRel_cons_cons,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 1))]
          simpa [List.replicate_succ] using ih
    rw [hrep a₁]
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hw₀_bounds : ∀ x ∈ w₀, 1 ≤ x ∧ x ≤ a₁ := fun x hx ↦ by
    rw [(List.mem_replicate.mp hx).2]; exact ⟨le_rfl, ha1⟩
  have hw₀_len : w₀.length = a₁ := List.length_replicate
  have himg : ((weakFlatRunsFR n).filter fun r ↦ reducedContent r = a₁ :: bs).image toWord =
      strictExtWordsFinset w₀ a₁ bs := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, mem_weakFlatRunsFR]
    constructor
    · rintro ⟨r, ⟨⟨hr_fub, hr_flat⟩, hred⟩, rfl⟩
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
        have hlen_w : ((toWord r).filter (· ≤ a₁)).length = a₁ := by
          have h1 : (toWord r).count 1 = ((toWord r).filter (· ≤ a₁)).count 1 :=
            (List.count_filter (p := fun x ↦ decide (x ≤ a₁))
              (decide_eq_true ha1)).symm
          have hrep : (List.replicate ((toWord r).filter (· ≤ a₁)).length 1).count 1 =
              ((toWord r).filter (· ≤ a₁)).length := by simp
          rw [← hall1, ← h1, hcnt1] at hrep
          exact hrep.symm
        rw [hall1, hlen_w]
      have hwc_split : wordContent (a₁ + bs.sum) (toWord r) =
          wordContent a₁ w₀ ++ expandReducedContent bs := by
        rw [hsum', hwc_eq, expandReducedContent_cons]
        have hwc0 : wordContent a₁ w₀ = a₁ :: List.replicate (a₁ - 1) 0 := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 _
            rw [length_wordContent] at hi1; rw [getElem_wordContent _ _ i hi1]
            cases i with
            | zero => simp [w₀]
            | succ _ => simp [w₀, List.count_replicate]
        rw [hwc0]
      refine mem_strictExtWordsFinset_of_props hbs hr_flat ?_ hfilt hwc_split
      intro x hx; rw [mem_toWord_iff] at hx; obtain ⟨p, rfl⟩ := hx; omega
    · intro hw
      obtain ⟨hflat, _, hlen, hbounds, hwc⟩ :=
        strictExtWordsFinset_mem_props hw₀_ne hw₀_bounds hw₀_len hbs hw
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
            cases i with
            | zero => simp [w₀]
            | succ _ => simp [w₀, List.count_replicate]
        rw [← hsum', hwc, hwc0, expandReducedContent_cons]
      have hr_cont : content r = expandReducedContent (a₁ :: bs) := by
        rw [content_eq_wordContent, hto, hwc_n]
      have hr_fub : IsFubiniRanking r := by
        rw [isFubiniRanking_iff_isFubiniContent, hr_cont]
        exact isFubiniContent_expandReducedContent hpos
      have hr_red : reducedContent r = a₁ :: bs := by
        rw [reducedContent_def, hr_cont]; exact filter_expandReducedContent hpos
      exact ⟨r, ⟨⟨hr_fub, by rwa [hto]⟩, hr_red⟩, hto⟩
  rw [← Finset.card_image_of_injective _ (toWord_injective n), himg,
    card_strictExtWordsFinset hw₀_ne hw₀_flat hw₀_bounds hw₀_len hbs,
    validAscentGaps_replicate, Nat.card_Ico, Nat.sub_add_cancel ha1]

/-- Composition-list version of **Theorem `\ref{wsenum}`** for any `a ∈ posCompositions n`
when `1 ≤ n`. -/
theorem card_weakFlatRunsFR_reducedContent_of_mem {n : ℕ} (hn : 1 ≤ n) {a : List ℕ}
    (ha : a ∈ Combinatorics.posCompositions n) :
    ((weakFlatRunsFR n).filter fun r ↦ reducedContent r = a).card =
      wsEnumCount a.head! a.tail := by
  cases a with
  | nil =>
    rw [Combinatorics.mem_posCompositions_iff] at ha; simp at ha; omega
  | cons a₁ bs => simpa using card_weakFlatRunsFR_reducedContent ha

private theorem count_le_ascentRunCount (w : List ℕ) (y : ℕ) :
    w.count y ≤ ascentRunCount w := by
  have hflat : (ascentRuns w).flatten = w := by
    rw [ascentRuns_def, flatten_splitByRel]
  have hsum : w.count y = ((ascentRuns w).map fun u ↦ u.count y).sum := by
    conv_lhs => rw [← hflat]
    induction ascentRuns w with
    | nil => simp
    | cons u us ih => simp [List.count_append, ih]
  rw [hsum, ascentRunCount_def]
  have hle : ∀ u ∈ ascentRuns w, u.count y ≤ 1 := by
    intro u hu
    rw [ascentRuns_def] at hu
    have hch : u.IsChain (· < ·) := isChain_of_mem_splitByRel (· < ·) hu
    have hpw : u.Pairwise (· < ·) :=
      List.isChain_iff_pairwise.mp hch
    have hnd : u.Nodup := hpw.nodup
    exact List.nodup_iff_count_le_one.mp hnd y
  calc
    ((ascentRuns w).map fun u ↦ u.count y).sum
      ≤ ((ascentRuns w).map fun _ ↦ 1).sum := List.sum_le_sum (by
          intro u hu; exact hle u hu)
    _ = (ascentRuns w).length := by simp

/-- **Content-maximum lower bound (`article.tex:914-916`)**: if `r ∈ \wflatruns_k(\FR_n)` has
content `a`, then every entry of `a` is at most `k`. -/
theorem max_content_le_ascentRunCount_of_mem_weakFlatRunsFRk {n k : ℕ} {a : List ℕ}
    {r : Fin n → Fin n} (hr : r ∈ weakFlatRunsFRk n k) (hcont : content r = a) :
    ∀ x ∈ a, x ≤ k := by
  rw [mem_weakFlatRunsFRk] at hr
  obtain ⟨_, _, hcnt⟩ := hr
  intro x hx
  rw [← hcont, content_eq_wordContent, wordContent_def] at hx
  obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx
  exact hcnt ▸ count_le_ascentRunCount (toWord r) (i.1 + 1)

/-- Fold-max form of the content-maximum lower bound: if `r ∈ \wflatruns_k(\FR_n)` has content
`a`, then `a.foldl max 0 ≤ k`. -/
theorem foldl_max_content_le_ascentRunCount {n k : ℕ} {a : List ℕ} {r : Fin n → Fin n}
    (hr : r ∈ weakFlatRunsFRk n k) (hcont : content r = a) :
    a.foldl max 0 ≤ k := by
  have hall := max_content_le_ascentRunCount_of_mem_weakFlatRunsFRk hr hcont
  suffices h : ∀ (l : List ℕ) (m : ℕ), m ≤ k → (∀ x ∈ l, x ≤ k) → l.foldl max m ≤ k from
    h a 0 (Nat.zero_le k) hall
  intro l
  induction l with
  | nil => intro m hm _; simpa using hm
  | cons x xs ih =>
    intro m hm hxs
    simp only [List.foldl_cons]
    exact ih (max m x) (max_le hm (hxs x (List.mem_cons_self ..)))
      fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)

/-- `max?` form of the content-maximum lower bound: if `r ∈ \wflatruns_k(\FR_n)` has content
`a`, then `a.max?.getD 0 ≤ k`. -/
theorem maximum?_content_le_ascentRunCount {n k : ℕ} {a : List ℕ} {r : Fin n → Fin n}
    (hr : r ∈ weakFlatRunsFRk n k) (hcont : content r = a) :
    a.max?.getD 0 ≤ k := by
  have hall := max_content_le_ascentRunCount_of_mem_weakFlatRunsFRk hr hcont
  cases h : a.max? with
  | none => simp
  | some m =>
    have hm_mem : m ∈ a := List.max?_mem h
    simpa using hall m hm_mem

private def roundWord (a : List ℕ) (t : ℕ) : List ℕ :=
  ((List.finRange a.length).filter fun i : Fin a.length ↦ decide (t < a[i.1])).map
    fun i ↦ i.1 + 1

private theorem le_foldl_max (l : List ℕ) (m : ℕ) :
    m ≤ l.foldl max m ∧ ∀ x ∈ l, x ≤ l.foldl max m := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max m x)
    refine ⟨le_trans (le_max_left m x) h1, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_trans (le_max_right m y) h1
    · exact h2 y hy'

private theorem foldl_max_mem_of_ne_nil {l : List ℕ} (hne : l ≠ []) :
    l.foldl max 0 ∈ l := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  suffices h : ∀ (u : List ℕ) (m : ℕ), u.foldl max m = m ∨ u.foldl max m ∈ u by
    have h0 := h xs x
    simp only [List.foldl_cons, Nat.zero_max]
    rcases h0 with heq | hmem
    · rw [heq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ hmem
  intro u
  induction u with
  | nil => intro m; left; rfl
  | cons y ys ih =>
    intro m
    simp only [List.foldl_cons]
    rcases ih (max m y) with heq | hmem
    · rw [heq]
      rcases max_choice m y with hmax | hmax <;> simp [hmax]
    · right; exact List.mem_cons_of_mem _ hmem

private theorem roundWord_ne_nil {a : List ℕ} (ha_ne : a ≠ []) {t : ℕ}
    (ht : t < a.foldl max 0) :
    roundWord a t ≠ [] := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (foldl_max_mem_of_ne_nil ha_ne)
  unfold roundWord
  exact List.ne_nil_of_mem (List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_filter.mpr
    ⟨List.mem_finRange _, decide_eq_true (by dsimp; rw [heq]; exact ht)⟩, rfl⟩)

private theorem roundWord_pairwise_lt (a : List ℕ) (t : ℕ) :
    (roundWord a t).Pairwise (· < ·) := by
  unfold roundWord
  rw [List.pairwise_map]
  have hpw : (List.finRange a.length).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simpa using hij
  exact (hpw.filter _).imp fun hij ↦ Nat.add_lt_add_right (Fin.lt_def.mp hij) 1

private theorem roundWord_head_le_of_le {a : List ℕ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (hne₁ : roundWord a t₁ ≠ []) (hne₂ : roundWord a t₂ ≠ []) :
    (roundWord a t₁).head hne₁ ≤ (roundWord a t₂).head hne₂ := by
  have hmem₂ : (roundWord a t₂).head hne₂ ∈ roundWord a t₂ := List.head_mem hne₂
  unfold roundWord at hmem₂
  rw [List.mem_map] at hmem₂
  obtain ⟨i, hi, heq⟩ := hmem₂
  rw [List.mem_filter] at hi
  have hmem₁ : (roundWord a t₂).head hne₂ ∈ roundWord a t₁ := by
    unfold roundWord
    rw [List.mem_map]
    refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩, heq⟩
    have := of_decide_eq_true hi.2
    omega
  have hpw := roundWord_pairwise_lt a t₁
  obtain ⟨h₀, t, ht_eq⟩ := List.exists_cons_of_ne_nil hne₁
  have h0_eq : (roundWord a t₁).head hne₁ = h₀ := by simp [ht_eq]
  rw [ht_eq, List.pairwise_cons] at hpw
  rw [ht_eq, List.mem_cons] at hmem₁
  rcases hmem₁ with rfl | htail
  · rw [h0_eq]
  · rw [h0_eq]; exact le_of_lt (hpw.1 _ htail)

private theorem roundWord_not_lt_boundary {a : List ℕ} (t : ℕ)
    (hne₁ : roundWord a t ≠ []) (hne₂ : roundWord a (t + 1) ≠ []) :
    ¬ ((roundWord a t).getLast hne₁ < (roundWord a (t + 1)).head hne₂) := by
  have hmem₂ : (roundWord a (t + 1)).head hne₂ ∈ roundWord a (t + 1) := List.head_mem hne₂
  unfold roundWord at hmem₂
  rw [List.mem_map] at hmem₂
  obtain ⟨i, hi, heq⟩ := hmem₂
  rw [List.mem_filter] at hi
  have hmem₁ : (roundWord a (t + 1)).head hne₂ ∈ roundWord a t := by
    unfold roundWord
    rw [List.mem_map]
    refine ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩, heq⟩
    have := of_decide_eq_true hi.2
    omega
  have hpw := roundWord_pairwise_lt a t
  obtain ⟨init, l₀, h_eq⟩ := List.eq_nil_or_concat (roundWord a t) |>.resolve_left hne₁
  have hlast_eq : (roundWord a t).getLast hne₁ = l₀ := by simp [h_eq]
  rw [h_eq, List.concat_eq_append, List.pairwise_append] at hpw
  rw [h_eq, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem₁
  rcases hmem₁ with hinit | rfl
  · rw [hlast_eq]; have := hpw.2.2 _ hinit l₀ (List.mem_singleton.mpr rfl); omega
  · rw [hlast_eq]; exact lt_irrefl _

private theorem roundWord_count (a : List ℕ) (t : ℕ) (i : Fin a.length) :
    (roundWord a t).count (i.1 + 1) = if t < a[i.1] then 1 else 0 := by
  unfold roundWord
  have hpw : (roundWord a t).Pairwise (· < ·) := roundWord_pairwise_lt a t
  have hnd : (roundWord a t).Nodup := hpw.nodup
  by_cases hmem : i.1 + 1 ∈ ((List.finRange a.length).filter fun j : Fin a.length ↦
      decide (t < a[j.1])).map (fun j ↦ j.1 + 1)
  · have hlt : t < a[i.1] := by
      rw [List.mem_map] at hmem
      obtain ⟨j, hj, heq⟩ := hmem
      have hij : j = i := Fin.ext (by omega)
      subst hij
      rw [List.mem_filter] at hj
      exact of_decide_eq_true hj.2
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    exact List.count_eq_one_of_mem hnd hmem
  · have hnlt : ¬ (t < a[i.1]) := by
      intro hlt
      exact hmem (List.mem_map.mpr ⟨i, List.mem_filter.mpr
        ⟨List.mem_finRange i, decide_eq_true hlt⟩, rfl⟩)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt), List.count_eq_zero]
    exact hmem

private theorem sum_wordContent_eq_length (n : ℕ) (w : List ℕ)
    (hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n) :
    (wordContent n w).sum = w.length := by
  induction w with
  | nil => rw [wordContent_def]; simp
  | cons x xs ih =>
    have hx := hw x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 1 ≤ y ∧ y ≤ n := fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)
    have ih' := ih hxs
    rw [wordContent_def, List.sum_ofFn] at ih' ⊢
    have hsplit : (∑ i : Fin n, (x :: xs).count (i.1 + 1)) =
        (∑ i : Fin n, xs.count (i.1 + 1)) +
          ∑ i : Fin n, if x = i.1 + 1 then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.count_cons]
      by_cases h : i.1 + 1 = x
      · simp [h]
      · simp [Ne.symm h]
    have h1 : (∑ i : Fin n, if x = i.1 + 1 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨x - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hx.1]
      · intro i _ hne
        have hne' : x ≠ i.1 + 1 := fun heq ↦ hne (Fin.ext (by dsimp; omega))
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsplit, h1, ih', List.length_cons]

/-- **Attainment of the content-maximum lower bound (`article.tex:924-930`)**: for every valid
Fubini content `a` of length `n ≥ 1`, letting `M := a.foldl max 0`, there exists a weakly
flattened Fubini ranking `r ∈ \wflatruns_M(\FR_n)` with `content r = a`. -/
theorem exists_weakFlatRunsFRk_max_content {n : ℕ} (hn : 1 ≤ n) {a : List ℕ}
    (ha : IsFubiniContent a) (hlen : a.length = n) :
    ∃ r ∈ weakFlatRunsFRk n (a.foldl max 0), content r = a := by
  let M := a.foldl max 0
  have ha_ne : a ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  let rs := (List.range M).map (roundWord a)
  let w := rs.flatten
  have hrs_eq : rs = ascentRuns w := by
    rw [ascentRuns_def, eq_splitByRel_iff]
    refine ⟨rfl, fun u hu ↦ ?_, ?_⟩
    · rw [List.mem_map] at hu
      obtain ⟨t, ht, rfl⟩ := hu
      rw [List.mem_range] at ht
      exact ⟨roundWord_ne_nil ha_ne ht,
        List.isChain_iff_pairwise.mpr (roundWord_pairwise_lt a t)⟩
    · rw [List.isChain_iff_getElem]
      intro k hk
      simp only [rs, List.length_map, List.length_range] at hk
      have hk1 : k < M := by omega
      have hk2 : k + 1 < M := hk
      have hget1 : rs[k]'(by simp only [rs, List.length_map, List.length_range]; omega) =
          roundWord a k := by simp [rs]
      have hget2 : rs[k + 1]'(by simp only [rs, List.length_map, List.length_range]; exact hk2) =
          roundWord a (k + 1) := by simp [rs]
      rw [hget1, hget2]
      exact ⟨roundWord_ne_nil ha_ne hk1, roundWord_ne_nil ha_ne hk2,
        roundWord_not_lt_boundary k _ _⟩
  have hrc : ascentRunCount w = M := by
    rw [ascentRunCount_def, ← hrs_eq]
    simp [rs]
  have hflat : IsWeaklyFlattenedAscent w := by
    rw [isWeaklyFlattenedAscent_iff, ascentLeadingTerms_def, leadingTermsByRel_def,
      ← ascentRuns_def, ← hrs_eq]
    rw [List.pairwise_iff_getElem]
    have hfm : ∀ (t : ℕ) (ht : t < M),
        ∃ hm : t < (rs.filterMap List.head?).length,
          (rs.filterMap List.head?)[t]'hm =
            (roundWord a t).head (roundWord_ne_nil ha_ne ht) := by
      have hgen : ∀ (m : ℕ) (l : List (List ℕ)) (hne : ∀ u ∈ l, u ≠ []) (hm : m < l.length),
          ∃ hm' : m < (l.filterMap List.head?).length,
            (l.filterMap List.head?)[m]'hm' = (l[m]'hm).head (hne _ (List.getElem_mem hm)) := by
        intro m l
        induction l generalizing m with
        | nil => intro _ hm; simp at hm
        | cons u us ih =>
          intro hne hm
          obtain ⟨a₀, as₀, rfl⟩ := List.exists_cons_of_ne_nil (hne u (List.mem_cons_self ..))
          cases m with
          | zero => exact ⟨by simp, by simp⟩
          | succ m' =>
            obtain ⟨hm', heq⟩ := ih m' (fun v hv ↦ hne v (List.mem_cons_of_mem _ hv))
              (by simpa using hm)
            exact ⟨by simpa using hm', by simpa using heq⟩
      intro t ht
      have hne_rs : ∀ u ∈ rs, u ≠ [] := fun u hu ↦ by
        rw [List.mem_map] at hu
        obtain ⟨k, hk, rfl⟩ := hu
        exact roundWord_ne_nil ha_ne (List.mem_range.mp hk)
      obtain ⟨hm', heq⟩ := hgen t rs hne_rs (by simp [rs, ht])
      have hget : rs[t]'(by simp [rs, ht]) = roundWord a t := by simp [rs]
      refine ⟨hm', ?_⟩
      simpa [hget] using heq
    intro i j hi hj hij
    have hi' : i < M := by
      have hlen_fm : (rs.filterMap List.head?).length ≤ M :=
        (List.length_filterMap_le List.head? rs).trans_eq (by simp [rs])
      omega
    have hj' : j < M := by
      have hlen_fm : (rs.filterMap List.head?).length ≤ M :=
        (List.length_filterMap_le List.head? rs).trans_eq (by simp [rs])
      omega
    obtain ⟨_, heqi⟩ := hfm i hi'
    obtain ⟨_, heqj⟩ := hfm j hj'
    rw [heqi, heqj]
    exact roundWord_head_le_of_le (le_of_lt hij) _ _
  have hwc_w : wordContent n w = a := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [length_wordContent] at hi1
      rw [getElem_wordContent _ _ i hi1]
      have hcnt_sum : w.count (i + 1) =
          ((List.range M).map fun t ↦ (roundWord a t).count (i + 1)).sum := by
        dsimp [w, rs]
        clear hflat hrs_eq hrc
        induction List.range M with
        | nil => simp
        | cons t ts ih => simp [List.count_append, ih]
      have ha_le : a[i] ≤ M := (le_foldl_max a 0).2 _ (List.getElem_mem hi2)
      have hmap_eq : ∀ m : ℕ,
          ((List.range m).map fun t ↦ (roundWord a t).count (i + 1)).sum =
            ∑ t ∈ Finset.range m, if t < a[i] then 1 else 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, Finset.sum_range_succ, ih, roundWord_count a m ⟨i, hi2⟩]
      have hsum_min : ∀ m : ℕ,
          (∑ t ∈ Finset.range m, if t < a[i] then 1 else 0) = min a[i] m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          split_ifs <;> omega
      rw [hcnt_sum, hmap_eq M, hsum_min M, Nat.min_eq_left ha_le]
  have hw_bounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ n := by
    intro x hx
    dsimp [w, rs] at hx
    rw [List.mem_flatten] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    rw [List.mem_map] at hu
    obtain ⟨t, _, rfl⟩ := hu
    dsimp [roundWord] at hxu
    rw [List.mem_map] at hxu
    obtain ⟨j, _, rfl⟩ := hxu
    exact ⟨by omega, by have hj := j.isLt; omega⟩
  have ha_sum : a.sum = n := ((isFubiniContent_def a).mp ha).1.trans hlen
  have hw_len : w.length = n := by
    rw [← ha_sum, ← hwc_w, sum_wordContent_eq_length n w hw_bounds]
  have hw_bounds' : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦ by
    have := hw_bounds x hx; omega
  let r₀ := ofWord w hw_bounds'
  let r : Fin n → Fin n := Fin.cast hw_len ∘ r₀ ∘ Fin.cast hw_len.symm
  have hto : toWord r = w := by
    apply List.ext_getElem
    · rw [length_toWord]; exact hw_len.symm
    · intro i _ hi2
      rw [getElem_toWord]
      have hmem := hw_bounds' w[i] (List.getElem_mem hi2)
      simp only [r, r₀, Function.comp_apply, Fin.val_cast, ofWord_apply]
      omega
  have hr_cont : content r = a := by
    rw [content_eq_wordContent, hto, hwc_w]
  have hr_fub : IsFubiniRanking r := by
    rw [isFubiniRanking_iff_isFubiniContent, hr_cont]
    exact ha
  refine ⟨r, mem_weakFlatRunsFRk.mpr ⟨hr_fub, ?_, ?_⟩, hr_cont⟩
  · rwa [hto]
  · rw [hto, hrc]

end MainTheorems

end Papers.arxiv_2504_06466
