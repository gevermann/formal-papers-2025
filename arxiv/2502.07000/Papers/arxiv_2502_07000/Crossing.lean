module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales Ponce, "Multimodal Search on a Line",
   arXiv:2502.07000, https://arxiv.org/abs/2502.07000. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2502_07000.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D Crossing Parity and Banach-Indicatrix Lower Bounds

Elementary crossing-count, parity, and interval-overlap machinery for finite lists of `Segment p`
and time slices of `DiscreteSearch p`, powering all physical lower bounds in Section 3 of
`arXiv:2502.07000`.

## Main definitions

- `segCross`, `crossingCount`, `modeCrossingCount`: strict crossing indicators and counts.
- `segEndpoints`: finite set of segment endpoints.
- `segOverlap`, `listOverlap`: overlap length of segments with closed intervals `[a, b]`.
- `DiscreteSearch.slice`, `DiscreteSearch.multiSlice`: finite segment slices over time intervals.

## Main results

- `odd_crossingCount_iff`: 1D crossing parity for any contiguous segment chain.
- `sum_weighted_intervals_le_totalDuration`: Banach-indicatrix lower bound on elapsed duration
  from pointwise crossing lower bounds on ordered disjoint intervals.
- `DiscreteSearch.p_le_crossingCount_multiSlice_of_explored`: any explored point with `|x| ≥ 1`
  outside the endpoint set is crossed at least `p` times across a partitioned prefix slice.
-/

public section

namespace Papers.arxiv_2502_07000

section Crossing

variable {p : ℕ}

/-- Indicator (`0` or `1`) that segment `s` strictly crosses `x`. -/
noncomputable def segCross (s : Segment p) (x : ℝ) : ℕ := by
  classical
  exact if min s.startPos s.endPos < x ∧ x < max s.startPos s.endPos then 1 else 0

/-- Number of segments in `L` that strictly cross `x`. -/
noncomputable def crossingCount (L : List (Segment p)) (x : ℝ) : ℕ :=
  (L.map fun s ↦ segCross s x).sum

/-- Number of segments in `L` using mode `m` that strictly cross `x`. -/
noncomputable def modeCrossingCount (L : List (Segment p)) (m : Fin p) (x : ℝ) : ℕ :=
  (L.map fun s ↦ if s.mode = m then segCross s x else 0).sum

/-- Crossing count of `s :: rest` is `segCross s x + crossingCount rest x`. -/
@[simp]
lemma crossingCount_cons (s : Segment p) (rest : List (Segment p)) (x : ℝ) :
    crossingCount (s :: rest) x = segCross s x + crossingCount rest x := by
  simp [crossingCount]

/-- Crossing count is additive under list concatenation. -/
@[simp]
lemma crossingCount_append (L₁ L₂ : List (Segment p)) (x : ℝ) :
    crossingCount (L₁ ++ L₂) x = crossingCount L₁ x + crossingCount L₂ x := by
  simp [crossingCount]

/-- Mode crossing count is additive under list concatenation. -/
@[simp]
lemma modeCrossingCount_append (L₁ L₂ : List (Segment p)) (m : Fin p) (x : ℝ) :
    modeCrossingCount (L₁ ++ L₂) m x =
      modeCrossingCount L₁ m x + modeCrossingCount L₂ m x := by
  simp [modeCrossingCount]

/-- Total crossing count is the sum of per-mode crossing counts. -/
lemma crossingCount_eq_sum_modes (L : List (Segment p)) (x : ℝ) :
    crossingCount L x = ∑ m : Fin p, modeCrossingCount L m x := by
  induction L with
  | nil => simp [crossingCount, modeCrossingCount]
  | cons s rest ih =>
    simp only [crossingCount, modeCrossingCount, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq Finset.univ s.mode (fun _ ↦ segCross s x)]
    simp

/-- Finite set of all segment endpoints occurring in `L`. -/
noncomputable def segEndpoints (L : List (Segment p)) : Finset ℝ := by
  classical
  exact (L.map Segment.startPos).toFinset ∪ (L.map Segment.endPos).toFinset

/-- Membership characterization for `segEndpoints`. -/
lemma mem_segEndpoints_iff {L : List (Segment p)} {x : ℝ} :
    x ∈ segEndpoints L ↔ ∃ s ∈ L, s.startPos = x ∨ s.endPos = x := by
  classical
  simp only [segEndpoints, Finset.mem_union, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, hs, Or.inl h⟩
    · exact ⟨s, hs, Or.inr h⟩
  · rintro ⟨s, hs, h | h⟩
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩

/-- Endpoints of a concatenated list are the union of endpoints. -/
lemma segEndpoints_append (L₁ L₂ : List (Segment p)) :
    segEndpoints (L₁ ++ L₂) = segEndpoints L₁ ∪ segEndpoints L₂ := by
  classical
  ext x
  simp only [mem_segEndpoints_iff, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨s, hs | hs, h⟩
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, Or.inl hs, h⟩
    · exact ⟨s, Or.inr hs, h⟩

/-- If `s ∈ L`, `s.mode = m`, `x ∈ Set.uIcc s.startPos s.endPos`, and `x ∉ segEndpoints L`, then
`1 ≤ modeCrossingCount L m x`. -/
lemma one_le_modeCrossingCount_of_mem {L : List (Segment p)} {s : Segment p} {m : Fin p} {x : ℝ}
    (hs : s ∈ L) (hm : s.mode = m) (hx_in : x ∈ Set.uIcc s.startPos s.endPos)
    (hx_out : x ∉ segEndpoints L) :
    1 ≤ modeCrossingCount L m x := by
  classical
  have hne1 : s.startPos ≠ x := fun h ↦ hx_out (mem_segEndpoints_iff.mpr ⟨s, hs, Or.inl h⟩)
  have hne2 : s.endPos ≠ x := fun h ↦ hx_out (mem_segEndpoints_iff.mpr ⟨s, hs, Or.inr h⟩)
  have hstrict : min s.startPos s.endPos < x ∧ x < max s.startPos s.endPos := by
    rw [Set.mem_uIcc] at hx_in
    rcases hx_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt1 : s.startPos < x := lt_of_le_of_ne h1 hne1
      have hlt2 : x < s.endPos := lt_of_le_of_ne h2 hne2.symm
      rw [min_eq_left (le_trans h1 h2), max_eq_right (le_trans h1 h2)]
      exact ⟨hlt1, hlt2⟩
    · have hlt1 : s.endPos < x := lt_of_le_of_ne h1 hne2
      have hlt2 : x < s.startPos := lt_of_le_of_ne h2 hne1.symm
      rw [min_eq_right (le_trans h1 h2), max_eq_left (le_trans h1 h2)]
      exact ⟨hlt1, hlt2⟩
  have hterm : (if s.mode = m then segCross s x else 0) = 1 := by
    simp only [hm, ↓reduceIte, segCross, hstrict, and_self]
  unfold modeCrossingCount
  have hmem : (1 : ℕ) ∈ L.map (fun t ↦ if t.mode = m then segCross t x else 0) :=
    List.mem_map.mpr ⟨s, hs, hterm⟩
  exact List.le_sum_of_mem hmem

/-- 1D crossing parity: for a chain `L` from `u` to `v` and any point `x ∉ segEndpoints L`,
`crossingCount L x` is odd iff `x` lies strictly between `u` and `v`. -/
lemma odd_crossingCount_iff {L : List (Segment p)} {u v x : ℝ}
    (hchain : IsChain L u v) (hx : x ∉ segEndpoints L) :
    Odd (crossingCount L x) ↔ min u v < x ∧ x < max u v := by
  have haux : Odd (crossingCount L x) ↔ ((u < x) ≠ (v < x)) := by
    induction L generalizing u with
    | nil =>
      rw [isChain_nil] at hchain
      subst hchain
      simp [crossingCount]
    | cons s rest ih =>
      rw [isChain_cons] at hchain
      have hx_s : x ≠ s.startPos ∧ x ≠ s.endPos := by
        constructor <;> intro heq <;> apply hx <;> rw [mem_segEndpoints_iff]
        · exact ⟨s, by simp, Or.inl heq.symm⟩
        · exact ⟨s, by simp, Or.inr heq.symm⟩
      have hx_rest : x ∉ segEndpoints rest := by
        intro hmem
        apply hx
        rw [mem_segEndpoints_iff] at hmem ⊢
        rcases hmem with ⟨t, ht, h⟩
        exact ⟨t, List.mem_cons_of_mem s ht, h⟩
      have hih := ih hchain.2 hx_rest
      have hcross : segCross s x = if (u < x) ≠ (s.endPos < x) then 1 else 0 := by
        classical
        unfold segCross
        rw [hchain.1]
        have h1 : u ≠ x := by rw [← hchain.1]; exact hx_s.1.symm
        have h2 : s.endPos ≠ x := hx_s.2.symm
        have hiff : (min u s.endPos < x ∧ x < max u s.endPos) ↔ ((u < x) ≠ (s.endPos < x)) := by
          rcases lt_or_gt_of_ne h1 with hu | hu <;>
            rcases lt_or_gt_of_ne h2 with hv | hv <;>
            simp [hu, hv, lt_asymm hu, lt_asymm hv, min_lt_iff, lt_max_iff]
        rw [if_congr hiff rfl rfl]
      rw [crossingCount_cons, hcross]
      split_ifs with hstep
      · rw [add_comm, Nat.odd_add_one, hih]
        tauto
      · rw [zero_add, hih, not_ne_iff.mp hstep]
  rw [haux]
  by_cases hL : L = []
  · subst hL
    rw [isChain_nil] at hchain
    subst hchain
    simp only [ne_eq, not_true_eq_false, min_self, max_self, false_iff, not_and, not_lt]
    exact fun h ↦ h.le
  · have hux : u ≠ x := by
      intro heq
      apply hx
      rw [mem_segEndpoints_iff]
      exact ⟨L.head hL, List.head_mem hL, Or.inl ((hchain.head_startPos hL).trans heq)⟩
    have hvx : v ≠ x := by
      intro heq
      apply hx
      rw [mem_segEndpoints_iff]
      exact ⟨L.getLast hL, List.getLast_mem hL, Or.inr ((hchain.getLast_endPos hL).trans heq)⟩
    rcases lt_or_gt_of_ne hux with hu | hu <;>
      rcases lt_or_gt_of_ne hvx with hv | hv <;>
      simp [hu, hv, lt_asymm hu, lt_asymm hv, min_lt_iff, lt_max_iff]

/-- Length of the overlap between segment `s` and the closed interval `[a, b]`. -/
def segOverlap (s : Segment p) (a b : ℝ) : ℝ :=
  max 0 (min b (max s.startPos s.endPos) - max a (min s.startPos s.endPos))

/-- Overlap length is nonnegative. -/
lemma segOverlap_nonneg (s : Segment p) (a b : ℝ) : 0 ≤ segOverlap s a b :=
  le_max_left _ _

/-- Overlap length is bounded by the segment's geometric length. -/
lemma segOverlap_le_length (s : Segment p) (a b : ℝ) :
    segOverlap s a b ≤ |s.endPos - s.startPos| := by
  unfold segOverlap
  have habs : |s.endPos - s.startPos| = max s.startPos s.endPos - min s.startPos s.endPos := by
    rcases le_total s.startPos s.endPos with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  rw [habs]
  refine max_le (sub_nonneg.mpr min_le_max) ?_
  have h1 : min b (max s.startPos s.endPos) ≤ max s.startPos s.endPos := min_le_right _ _
  have h2 : min s.startPos s.endPos ≤ max a (min s.startPos s.endPos) := le_max_right _ _
  linarith

/-- Overlap length is additive over a split point `c ∈ [a, b]`. -/
lemma segOverlap_add (s : Segment p) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    segOverlap s a c + segOverlap s c b = segOverlap s a b := by
  unfold segOverlap
  set m := min s.startPos s.endPos
  set M := max s.startPos s.endPos
  rcases le_total c m with hcm | hmc
  · have h1 : min c M ≤ max a m := le_trans (min_le_left _ _) (le_trans hcm (le_max_right _ _))
    have h2 : max c m = m := max_eq_right hcm
    have h3 : max a m = m := max_eq_right (le_trans hac hcm)
    rw [max_eq_left (sub_nonpos.mpr h1), zero_add, h2, h3]
  · rcases le_total M c with hMc | hcM
    · have h1 : min b M ≤ max c m :=
        le_trans (min_le_right _ _) (le_trans hMc (le_max_left _ _))
      have h2 : min c M = M := min_eq_right hMc
      have h3 : min b M = M := min_eq_right (le_trans hMc hcb)
      rw [max_eq_left (sub_nonpos.mpr h1), add_zero, h2, h3]
    · have h1 : min c M = c := min_eq_left hcM
      have h2 : max c m = c := max_eq_left hmc
      have h3 : max a m ≤ c := max_le hac hmc
      have h4 : c ≤ min b M := le_min hcb hcM
      rw [h1, h2, max_eq_right (sub_nonneg.mpr h3), max_eq_right (sub_nonneg.mpr h4),
        max_eq_right (sub_nonneg.mpr (le_trans h3 h4))]
      ring

/-- If a segment crosses `mid ∈ (a, b)` and has neither endpoint in `(a, b)`, its overlap with
`[a, b]` is the full length `b - a`. -/
lemma segOverlap_eq_of_crosses_free {s : Segment p} {a b mid : ℝ}
    (hmid1 : a < mid) (hmid2 : mid < b)
    (hfree1 : ¬ (a < s.startPos ∧ s.startPos < b))
    (hfree2 : ¬ (a < s.endPos ∧ s.endPos < b))
    (hcross : segCross s mid = 1) :
    segOverlap s a b = b - a := by
  classical
  unfold segCross at hcross
  split_ifs at hcross with h
  · have hm_le : min s.startPos s.endPos ≤ a := by
      rcases le_total s.startPos s.endPos with hle | hle
      · rw [min_eq_left hle] at h ⊢
        by_contra hgt
        push Not at hgt
        exact hfree1 ⟨hgt, lt_trans h.1 hmid2⟩
      · rw [min_eq_right hle] at h ⊢
        by_contra hgt
        push Not at hgt
        exact hfree2 ⟨hgt, lt_trans h.1 hmid2⟩
    have hb_le : b ≤ max s.startPos s.endPos := by
      rcases le_total s.startPos s.endPos with hle | hle
      · rw [max_eq_right hle] at h ⊢
        by_contra hlt
        push Not at hlt
        exact hfree2 ⟨lt_trans hmid1 h.2, hlt⟩
      · rw [max_eq_left hle] at h ⊢
        by_contra hlt
        push Not at hlt
        exact hfree1 ⟨lt_trans hmid1 h.2, hlt⟩
    unfold segOverlap
    rw [min_eq_left hb_le, max_eq_left hm_le, max_eq_right (by linarith)]

/-- Sum of overlap lengths of all segments in `L` over `[a, b]`. -/
def listOverlap (L : List (Segment p)) (a b : ℝ) : ℝ :=
  (L.map fun s ↦ segOverlap s a b).sum

/-- `listOverlap` of `s :: rest` splits as `segOverlap s + listOverlap rest`. -/
@[simp]
lemma listOverlap_cons (s : Segment p) (rest : List (Segment p)) (a b : ℝ) :
    listOverlap (s :: rest) a b = segOverlap s a b + listOverlap rest a b := by
  simp [listOverlap]

/-- `listOverlap` is nonnegative. -/
lemma listOverlap_nonneg (L : List (Segment p)) (a b : ℝ) : 0 ≤ listOverlap L a b := by
  induction L with
  | nil => simp [listOverlap]
  | cons s rest ih =>
    rw [listOverlap_cons]
    exact add_nonneg (segOverlap_nonneg s a b) ih

/-- `listOverlap` is additive over a split point `c ∈ [a, b]`. -/
lemma listOverlap_add (L : List (Segment p)) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    listOverlap L a c + listOverlap L c b = listOverlap L a b := by
  induction L with
  | nil => simp [listOverlap]
  | cons s rest ih =>
    simp only [listOverlap, List.map_cons, List.sum_cons] at ih ⊢
    rw [← segOverlap_add s hac hcb]
    linarith

/-- Single-interval Banach-indicatrix bound: if `crossingCount L x ≥ w` for all
`x ∈ (a, b) \ F` where `segEndpoints L ⊆ F`, then `w * (b - a) ≤ listOverlap L a b`. -/
lemma mul_sub_le_listOverlap (L : List (Segment p)) (F : Finset ℝ)
    (hsub : segEndpoints L ⊆ F) (w : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ x, a < x → x < b → x ∉ F → w ≤ crossingCount L x) :
    (w : ℝ) * (b - a) ≤ listOverlap L a b := by
  classical
  suffices h : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (F.filter fun c ↦ a < c ∧ c < b).card = n →
      (∀ x, a < x → x < b → x ∉ F → w ≤ crossingCount L x) →
      (w : ℝ) * (b - a) ≤ listOverlap L a b from
    h _ a b hab rfl hbound
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hab hcard hbnd
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp only [sub_self, mul_zero]
      exact listOverlap_nonneg L a a
    · by_cases hempty : (F.filter fun c ↦ a < c ∧ c < b).Nonempty
      · obtain ⟨c, hc⟩ := hempty
        rw [Finset.mem_filter] at hc
        obtain ⟨hcF, hac, hcb⟩ := hc
        have hlt1 : (F.filter fun z ↦ a < z ∧ z < c).card < n := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨c, Finset.mem_filter.mpr ⟨hcF, hac, hcb⟩, ?_⟩
            simp
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, hz.2.1, lt_trans hz.2.2 hcb⟩
        have hlt2 : (F.filter fun z ↦ c < z ∧ z < b).card < n := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨c, Finset.mem_filter.mpr ⟨hcF, hac, hcb⟩, ?_⟩
            simp
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans hac hz.2.1, hz.2.2⟩
        have h1 := ih _ hlt1 a c hac.le rfl
          (fun x hx1 hx2 hxF ↦ hbnd x hx1 (lt_trans hx2 hcb) hxF)
        have h2 := ih _ hlt2 c b hcb.le rfl
          (fun x hx1 hx2 hxF ↦ hbnd x (lt_trans hac hx1) hx2 hxF)
        rw [← listOverlap_add L hac.le hcb.le]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        set mid : ℝ := (a + b) / 2
        have hmid1 : a < mid := by dsimp only [mid]; linarith
        have hmid2 : mid < b := by dsimp only [mid]; linarith
        have hmidF : mid ∉ F := by
          intro hmem
          have h1 : mid ∈ F.filter fun c ↦ a < c ∧ c < b :=
            Finset.mem_filter.mpr ⟨hmem, hmid1, hmid2⟩
          rw [hempty] at h1
          exact Finset.notMem_empty _ h1
        have hw : (w : ℝ) ≤ (crossingCount L mid : ℝ) := by
          exact_mod_cast hbnd mid hmid1 hmid2 hmidF
        have hstep : (crossingCount L mid : ℝ) * (b - a) ≤ listOverlap L a b := by
          have hfree : ∀ s ∈ L, ¬ (a < s.startPos ∧ s.startPos < b) ∧
              ¬ (a < s.endPos ∧ s.endPos < b) := by
            intro s hs
            constructor
            · intro h
              have hmem : s.startPos ∈ F :=
                hsub (mem_segEndpoints_iff.mpr ⟨s, hs, Or.inl rfl⟩)
              have hfilt : s.startPos ∈ F.filter fun c ↦ a < c ∧ c < b :=
                Finset.mem_filter.mpr ⟨hmem, h.1, h.2⟩
              rw [hempty] at hfilt
              exact Finset.notMem_empty _ hfilt
            · intro h
              have hmem : s.endPos ∈ F :=
                hsub (mem_segEndpoints_iff.mpr ⟨s, hs, Or.inr rfl⟩)
              have hfilt : s.endPos ∈ F.filter fun c ↦ a < c ∧ c < b :=
                Finset.mem_filter.mpr ⟨hmem, h.1, h.2⟩
              rw [hempty] at hfilt
              exact Finset.notMem_empty _ hfilt
          clear ih hbound hsub hcard hempty hw hbnd hmidF
          induction L with
          | nil => simp [crossingCount, listOverlap]
          | cons s rest ihL =>
            rw [crossingCount_cons, listOverlap_cons, Nat.cast_add, add_mul]
            have hrest := ihL (fun t ht ↦ hfree t (List.mem_cons_of_mem s ht))
            have hs_free := hfree s (by simp)
            have hseg : (segCross s mid : ℝ) * (b - a) ≤ segOverlap s a b := by
              by_cases hcr : min s.startPos s.endPos < mid ∧ mid < max s.startPos s.endPos
              · have hc1 : segCross s mid = 1 := by
                  unfold segCross
                  simp [hcr]
                rw [hc1, Nat.cast_one, one_mul,
                  segOverlap_eq_of_crosses_free hmid1 hmid2 hs_free.1 hs_free.2 hc1]
              · have hc0 : segCross s mid = 0 := by
                  unfold segCross
                  simp only [hcr, ↓reduceIte]
                rw [hc0, Nat.cast_zero, zero_mul]
                exact segOverlap_nonneg s a b
            exact add_le_add hseg hrest
        calc
          (w : ℝ) * (b - a) ≤ (crossingCount L mid : ℝ) * (b - a) :=
            mul_le_mul_of_nonneg_right hw (by linarith)
          _ ≤ listOverlap L a b := hstep

/-- Sum of `segOverlap` over `n` ordered disjoint intervals `[a k, b k]` is at most
`|s.endPos - s.startPos|`. -/
lemma sum_segOverlap_ordered_le_length (s : Segment p) (n : ℕ) (a b : ℕ → ℝ)
    (hab : ∀ k < n, a k ≤ b k) (hord : ∀ k, k + 1 < n → b k ≤ a (k + 1)) :
    ∑ k ∈ Finset.range n, segOverlap s (a k) (b k) ≤ |s.endPos - s.startPos| := by
  have haux : ∀ m : ℕ, m ≤ n → ∀ hi : ℝ, (∀ k < m, b k ≤ hi) →
      (m = 0 ∨ a 0 ≤ hi) →
      ∑ k ∈ Finset.range m, segOverlap s (a k) (b k) ≤ segOverlap s (a 0) hi := by
    intro m
    induction m with
    | zero =>
      intro _ hi _ _
      simp [segOverlap_nonneg]
    | succ m ih =>
      intro hm hi hhi _
      rw [Finset.sum_range_succ]
      cases m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        have h0 : a 0 ≤ b 0 := hab 0 (by omega)
        have h1 : b 0 ≤ hi := hhi 0 (by omega)
        calc
          segOverlap s (a 0) (b 0) ≤ segOverlap s (a 0) (b 0) + segOverlap s (b 0) hi := by
            linarith [segOverlap_nonneg s (b 0) hi]
          _ = segOverlap s (a 0) hi := segOverlap_add s h0 h1
      | succ m' =>
        have hstep : b m' ≤ a (m' + 1) := hord m' (by omega)
        have ha0_le_bm' : a 0 ≤ b m' := by
          clear ih hhi
          have hchain : ∀ j ≤ m', a 0 ≤ b j := by
            intro j
            induction j with
            | zero => intro _; exact hab 0 (by omega)
            | succ j ihj =>
              intro hj
              exact le_trans (ihj (by omega))
                (le_trans (hord j (by omega)) (hab (j + 1) (by omega)))
          exact hchain m' le_rfl
        have hbm'_le_am : ∀ k < m' + 1, b k ≤ a (m' + 1) := by
          intro k hk
          have hchain : ∀ j, k ≤ j → j ≤ m' → b k ≤ b j := by
            intro j hkj hjm
            induction j with
            | zero =>
              have hk0 : k = 0 := by omega
              subst hk0
              exact le_rfl
            | succ j ihj =>
              rcases eq_or_lt_of_le hkj with rfl | hlt
              · exact le_rfl
              · exact le_trans (ihj (by omega) (by omega))
                  (le_trans (hord j (by omega)) (hab (j + 1) (by omega)))
          exact le_trans (hchain m' (by omega) le_rfl) hstep
        have hprev := ih (by omega) (a (m' + 1)) hbm'_le_am
          (Or.inr (le_trans ha0_le_bm' hstep))
        have hab_last : a (m' + 1) ≤ b (m' + 1) := hab (m' + 1) (by omega)
        have hb_last_hi : b (m' + 1) ≤ hi := hhi (m' + 1) (by omega)
        calc
          ∑ k ∈ Finset.range (m' + 1), segOverlap s (a k) (b k) +
              segOverlap s (a (m' + 1)) (b (m' + 1))
              ≤ segOverlap s (a 0) (a (m' + 1)) + segOverlap s (a (m' + 1)) (b (m' + 1)) := by
                linarith
          _ = segOverlap s (a 0) (b (m' + 1)) :=
                segOverlap_add s (le_trans ha0_le_bm' hstep) hab_last
          _ ≤ segOverlap s (a 0) (b (m' + 1)) + segOverlap s (b (m' + 1)) hi := by
                linarith [segOverlap_nonneg s (b (m' + 1)) hi]
          _ = segOverlap s (a 0) hi :=
                segOverlap_add s (le_trans (le_trans ha0_le_bm' hstep) hab_last) hb_last_hi
  cases n with
  | zero => simp
  | succ m =>
    have hhi : ∀ k < m + 1, b k ≤ b m := by
      intro k hk
      have hchain : ∀ j, k ≤ j → j ≤ m → b k ≤ b j := by
        intro j hkj hjm
        induction j with
        | zero =>
          have hk0 : k = 0 := by omega
          subst hk0
          exact le_rfl
        | succ j ihj =>
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · exact le_rfl
          · exact le_trans (ihj (by omega) (by omega))
              (le_trans (hord j (by omega)) (hab (j + 1) (by omega)))
      exact hchain m (by omega) le_rfl
    have ha0 : a 0 ≤ b m := le_trans (hab 0 (by omega)) (hhi 0 (by omega))
    exact le_trans (haux (m + 1) le_rfl (b m) hhi (Or.inr ha0)) (segOverlap_le_length s _ _)

/-- Elementary Banach-indicatrix lower bound on `totalDuration L`: for `n` ordered disjoint
intervals `[a k, b k]` with crossing multiplicity at least `w k` off a finite set
`F ⊇ segEndpoints L`, we have `∑ k < n, w k * (b k - a k) ≤ totalDuration L`. -/
lemma sum_weighted_intervals_le_totalDuration (L : List (Segment p)) (F : Finset ℝ)
    (hsub : segEndpoints L ⊆ F) (n : ℕ) (a b : ℕ → ℝ) (w : ℕ → ℕ)
    (hab : ∀ k < n, a k ≤ b k) (hord : ∀ k, k + 1 < n → b k ≤ a (k + 1))
    (hbound : ∀ k < n, ∀ x, a k < x → x < b k → x ∉ F → w k ≤ crossingCount L x) :
    ∑ k ∈ Finset.range n, (w k : ℝ) * (b k - a k) ≤ totalDuration L := by
  have h1 :
      ∑ k ∈ Finset.range n, (w k : ℝ) * (b k - a k) ≤
        ∑ k ∈ Finset.range n, listOverlap L (a k) (b k) := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    exact mul_sub_le_listOverlap L F hsub (w k) (hab k hk) (hbound k hk)
  have h2 : ∑ k ∈ Finset.range n, listOverlap L (a k) (b k) ≤ totalLength L := by
    clear h1 hbound hsub
    induction L with
    | nil => simp [listOverlap]
    | cons s rest ih =>
      simp only [listOverlap, List.map_cons, List.sum_cons, totalLength_cons] at ih ⊢
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_segOverlap_ordered_le_length s n a b hab hord) ih
  exact le_trans (le_trans h1 h2) (totalLength_le_totalDuration L)

end Crossing

/-! ### Time Slicing of `DiscreteSearch` -/

namespace DiscreteSearch

variable {p : ℕ}

/-- Slice of discrete trajectory `D` over the closed time interval `[a, b]` (`0 ≤ a ≤ b`). -/
noncomputable def slice (D : DiscreteSearch p) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    List (Segment p) :=
  let ka := D.segIndex a
  let kb := D.segIndex b
  if hEq : ka = kb then
    [(D.seg ka).subseg (a - D.cumTime ka) (b - D.cumTime ka) (by linarith)]
  else
    have h1 : a - D.cumTime ka ≤ (D.seg ka).duration := by
      have := (D.lt_cumTime_segIndex_succ a).le
      rw [D.cumTime_succ ka] at this
      linarith
    have h2 : 0 ≤ b - D.cumTime kb := sub_nonneg.mpr (D.cumTime_segIndex_le (le_trans ha hab))
    [(D.seg ka).subseg (a - D.cumTime ka) (D.seg ka).duration h1] ++
      ((List.range' (ka + 1) (kb - (ka + 1))).map D.seg) ++
      [(D.seg kb).subseg 0 (b - D.cumTime kb) h2]

/-- `D.slice a b` is always nonempty. -/
lemma slice_ne_nil (D : DiscreteSearch p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    D.slice a b ha hab ≠ [] := by
  unfold slice
  dsimp only
  split_ifs <;> simp

/-- Middle `List.range'` segments form a continuous chain between `cumTime` endpoints. -/
private lemma isChain_map_range' (D : DiscreteSearch p) (start len : ℕ) :
    IsChain ((List.range' start len).map D.seg)
      (D.seg start).startPos (D.seg (start + len)).startPos := by
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, isChain_cons]
    refine ⟨rfl, ?_⟩
    rw [← D.continuous_seg start]
    have h := ih (start + 1)
    rwa [show start + 1 + len = start + (len + 1) by omega] at h

/-- Total duration of `List.range' start len` segments equals `cumTime` difference. -/
private lemma totalDuration_map_range' (D : DiscreteSearch p) (start len : ℕ) :
    totalDuration ((List.range' start len).map D.seg) =
      D.cumTime (start + len) - D.cumTime start := by
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, totalDuration_cons]
    have h := ih (start + 1)
    rw [show start + 1 + len = start + (len + 1) by omega] at h
    rw [h, D.cumTime_succ start]
    ring

/-- `D.slice a b` is a contiguous chain from `D.pos a` to `D.pos b`. -/
lemma isChain_slice (D : DiscreteSearch p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IsChain (D.slice a b ha hab) (D.pos a) (D.pos b) := by
  unfold slice
  dsimp only
  split_ifs with hEq
  · rw [isChain_singleton]
    refine ⟨?_, ?_⟩
    · simp only [Segment.subseg_startPos]
      exact (D.pos_eq_eval_of_mem (D.cumTime_segIndex_le ha)
        (D.lt_cumTime_segIndex_succ a).le).symm
    · simp only [Segment.subseg_endPos]
      have hb : 0 ≤ b := le_trans ha hab
      rw [hEq]
      exact (D.pos_eq_eval_of_mem (D.cumTime_segIndex_le hb)
        (D.lt_cumTime_segIndex_succ b).le).symm
  · have hlt : D.segIndex a < D.segIndex b := lt_of_le_of_ne (D.segIndex_mono hab) hEq
    have hb : 0 ≤ b := le_trans ha hab
    have h1 : a - D.cumTime (D.segIndex a) ≤ (D.seg (D.segIndex a)).duration := by
      have := (D.lt_cumTime_segIndex_succ a).le
      rw [D.cumTime_succ (D.segIndex a)] at this
      linarith
    have h2 : 0 ≤ b - D.cumTime (D.segIndex b) := sub_nonneg.mpr (D.cumTime_segIndex_le hb)
    have hc1 : IsChain [(D.seg (D.segIndex a)).subseg (a - D.cumTime (D.segIndex a))
        (D.seg (D.segIndex a)).duration h1] (D.pos a) (D.seg (D.segIndex a + 1)).startPos := by
      rw [isChain_singleton]
      refine ⟨?_, ?_⟩
      · simp only [Segment.subseg_startPos]
        exact (D.pos_eq_eval_of_mem (D.cumTime_segIndex_le ha)
          (D.lt_cumTime_segIndex_succ a).le).symm
      · simp only [Segment.subseg_endPos, Segment.eval_duration]
        exact (D.continuous_seg (D.segIndex a)).symm
    have hc2 : IsChain ((List.range' (D.segIndex a + 1)
        (D.segIndex b - (D.segIndex a + 1))).map D.seg)
        (D.seg (D.segIndex a + 1)).startPos (D.seg (D.segIndex b)).startPos := by
      have h := D.isChain_map_range' (D.segIndex a + 1) (D.segIndex b - (D.segIndex a + 1))
      rwa [show D.segIndex a + 1 + (D.segIndex b - (D.segIndex a + 1)) = D.segIndex b by omega] at h
    have hc3 : IsChain [(D.seg (D.segIndex b)).subseg 0 (b - D.cumTime (D.segIndex b)) h2]
        (D.seg (D.segIndex b)).startPos (D.pos b) := by
      rw [isChain_singleton]
      refine ⟨?_, ?_⟩
      · simp
      · simp only [Segment.subseg_endPos]
        exact (D.pos_eq_eval_of_mem (D.cumTime_segIndex_le hb)
          (D.lt_cumTime_segIndex_succ b).le).symm
    exact (hc1.append hc2).append hc3

/-- Total duration of `D.slice a b` equals `b - a`. -/
lemma totalDuration_slice (D : DiscreteSearch p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    totalDuration (D.slice a b ha hab) = b - a := by
  unfold slice
  dsimp only
  split_ifs with hEq
  · simp
  · have hlt : D.segIndex a < D.segIndex b := lt_of_le_of_ne (D.segIndex_mono hab) hEq
    rw [totalDuration_append, totalDuration_append, D.totalDuration_map_range']
    rw [show D.segIndex a + 1 + (D.segIndex b - (D.segIndex a + 1)) = D.segIndex b by omega]
    simp only [totalDuration_cons, totalDuration_nil, Segment.subseg_duration, add_zero]
    rw [D.cumTime_succ (D.segIndex a)]
    ring

/-- If `D` visits `x` in mode `m` at `s = D.cumTime k + u ∈ [a, b]` and `x ∉ segEndpoints`, then
`D.slice a b` crosses `x` in mode `m` at least once. -/
lemma one_le_modeCrossingCount_slice_of_visit (D : DiscreteSearch p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {m : Fin p} {k : ℕ} {u x : ℝ}
    (hmode : (D.seg k).mode = m) (hu0 : 0 ≤ u) (hud : u ≤ (D.seg k).duration)
    (hs1 : a ≤ D.cumTime k + u) (hs2 : D.cumTime k + u ≤ b)
    (hval : (D.seg k).eval u = x) (hx_out : x ∉ segEndpoints (D.slice a b ha hab)) :
    1 ≤ modeCrossingCount (D.slice a b ha hab) m x := by
  have hka_le_k : D.segIndex a ≤ k := by
    by_contra hlt
    have hlt' : k < D.segIndex a := Nat.lt_of_not_ge hlt
    have hle1 : D.cumTime (k + 1) ≤ D.cumTime (D.segIndex a) :=
      D.cumTime_mono (Nat.succ_le_of_lt hlt')
    have hle2 : D.cumTime (D.segIndex a) ≤ a := D.cumTime_segIndex_le ha
    have hle3 : D.cumTime k + u ≤ D.cumTime (k + 1) := by rw [D.cumTime_succ k]; linarith
    have hs_eq : D.cumTime k + u = a := by linarith
    have hx_eq : D.pos a = x := by
      rw [← hs_eq, D.pos_eq_eval_of_mem (by linarith) hle3, add_sub_cancel_left, hval]
    have hne := D.slice_ne_nil ha hab
    have hhead := (D.isChain_slice ha hab).head_startPos hne
    exact hx_out (mem_segEndpoints_iff.mpr
      ⟨(D.slice a b ha hab).head hne, List.head_mem hne, Or.inl (hhead.trans hx_eq)⟩)
  have hk_le_kb : k ≤ D.segIndex b := by
    by_contra hgt
    have hgt' : D.segIndex b < k := Nat.lt_of_not_ge hgt
    have hle1 : D.cumTime (D.segIndex b + 1) ≤ D.cumTime k :=
      D.cumTime_mono (Nat.succ_le_of_lt hgt')
    have hlt2 : b < D.cumTime (D.segIndex b + 1) := D.lt_cumTime_segIndex_succ b
    linarith
  have hmem_seg : ∃ s ∈ D.slice a b ha hab, s.mode = m ∧ x ∈ Set.uIcc s.startPos s.endPos := by
    unfold slice
    dsimp only
    split_ifs with hEq
    · have hk_eq : k = D.segIndex a := by omega
      refine ⟨(D.seg (D.segIndex a)).subseg (a - D.cumTime (D.segIndex a))
        (b - D.cumTime (D.segIndex a)) (by linarith), by simp, ?_, ?_⟩
      · simp [← hk_eq, hmode]
      · simp only [Segment.subseg_startPos, Segment.subseg_endPos]
        have hval' : (D.seg (D.segIndex a)).eval u = x := hk_eq ▸ hval
        rw [← hval']
        exact (D.seg (D.segIndex a)).eval_mem_uIcc_of_between
          (by rw [← hk_eq]; linarith) (by rw [← hk_eq]; linarith)
    · have hlt : D.segIndex a < D.segIndex b := lt_of_le_of_ne (D.segIndex_mono hab) hEq
      have h1 : a - D.cumTime (D.segIndex a) ≤ (D.seg (D.segIndex a)).duration := by
        have := (D.lt_cumTime_segIndex_succ a).le
        rw [D.cumTime_succ (D.segIndex a)] at this
        linarith
      have h2 : 0 ≤ b - D.cumTime (D.segIndex b) :=
        sub_nonneg.mpr (D.cumTime_segIndex_le (le_trans ha hab))
      by_cases hka : k = D.segIndex a
      · refine ⟨(D.seg (D.segIndex a)).subseg (a - D.cumTime (D.segIndex a))
          (D.seg (D.segIndex a)).duration h1, by simp, ?_, ?_⟩
        · simp [← hka, hmode]
        · simp only [Segment.subseg_startPos, Segment.subseg_endPos]
          have hval' : (D.seg (D.segIndex a)).eval u = x := hka ▸ hval
          rw [← hval']
          exact (D.seg (D.segIndex a)).eval_mem_uIcc_of_between
            (by rw [← hka]; linarith) (hka ▸ hud)
      · by_cases hkb : k = D.segIndex b
        · refine ⟨(D.seg (D.segIndex b)).subseg 0 (b - D.cumTime (D.segIndex b)) h2,
            by simp, ?_, ?_⟩
          · simp [← hkb, hmode]
          · simp only [Segment.subseg_startPos, Segment.subseg_endPos]
            have hval' : (D.seg (D.segIndex b)).eval u = x := hkb ▸ hval
            rw [← hval']
            exact (D.seg (D.segIndex b)).eval_mem_uIcc_of_between hu0 (by rw [← hkb]; linarith)
        · refine ⟨D.seg k, ?_, hmode, hval ▸ (D.seg k).eval_mem_uIcc hu0 hud⟩
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          refine List.mem_map.mpr ⟨k, ?_, rfl⟩
          rw [List.mem_range'_1]
          exact ⟨by omega, by omega⟩
  obtain ⟨s, hs, hsm, hsx⟩ := hmem_seg
  exact one_le_modeCrossingCount_of_mem hs hsm hsx hx_out

/-- Partitioned slice of `D` over a monotone milestone sequence `0 = τ 0 ≤ τ 1 ≤ ... ≤ τ r`. -/
noncomputable def multiSlice (D : DiscreteSearch p) (τ : ℕ → ℝ)
    (hτ0 : 0 ≤ τ 0) (hmono : ∀ j, τ j ≤ τ (j + 1)) : ℕ → List (Segment p)
  | 0 => []
  | r + 1 =>
    have hr : 0 ≤ τ r := le_trans hτ0 (monotone_nat_of_le_succ hmono (Nat.zero_le r))
    D.multiSlice τ hτ0 hmono r ++ D.slice (τ r) (τ (r + 1)) hr (hmono r)

/-- `D.multiSlice τ hτ0 hmono r` is a chain from `D.pos (τ 0)` to `D.pos (τ r)`. -/
lemma isChain_multiSlice (D : DiscreteSearch p) (τ : ℕ → ℝ)
    (hτ0 : 0 ≤ τ 0) (hmono : ∀ j, τ j ≤ τ (j + 1)) (r : ℕ) :
    IsChain (D.multiSlice τ hτ0 hmono r) (D.pos (τ 0)) (D.pos (τ r)) := by
  induction r with
  | zero => simp [multiSlice]
  | succ r ih =>
    simp only [multiSlice]
    have hr : 0 ≤ τ r := le_trans hτ0 (monotone_nat_of_le_succ hmono (Nat.zero_le r))
    exact ih.append (D.isChain_slice hr (hmono r))

/-- Total duration of `D.multiSlice τ hτ0 hmono r` equals `τ r - τ 0`. -/
lemma totalDuration_multiSlice (D : DiscreteSearch p) (τ : ℕ → ℝ)
    (hτ0 : 0 ≤ τ 0) (hmono : ∀ j, τ j ≤ τ (j + 1)) (r : ℕ) :
    totalDuration (D.multiSlice τ hτ0 hmono r) = τ r - τ 0 := by
  induction r with
  | zero => simp [multiSlice]
  | succ r ih =>
    simp only [multiSlice, totalDuration_append]
    have hr : 0 ≤ τ r := le_trans hτ0 (monotone_nat_of_le_succ hmono (Nat.zero_le r))
    rw [ih, D.totalDuration_slice hr (hmono r)]
    ring

/-- Monotonicity of `segEndpoints` for `multiSlice`. -/
lemma segEndpoints_multiSlice_mono (D : DiscreteSearch p) (τ : ℕ → ℝ)
    (hτ0 : 0 ≤ τ 0) (hmono : ∀ j, τ j ≤ τ (j + 1)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    segEndpoints (D.multiSlice τ hτ0 hmono r₁) ⊆ segEndpoints (D.multiSlice τ hτ0 hmono r₂) := by
  induction r₂ with
  | zero =>
    have hr : r₁ = 0 := by omega
    subst hr
    exact Finset.Subset.refl _
  | succ r₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact Finset.Subset.refl _
    · simp only [multiSlice, segEndpoints_append]
      exact Finset.Subset.trans (ih (Nat.le_of_lt_succ hlt)) Finset.subset_union_left

/-- Endpoints of the `k`-th slice are contained in `segEndpoints (D.multiSlice τ hτ0 hmono r)`
whenever `k < r`. -/
lemma segEndpoints_slice_subset_multiSlice (D : DiscreteSearch p) (τ : ℕ → ℝ)
    (hτ0 : 0 ≤ τ 0) (hmono : ∀ j, τ j ≤ τ (j + 1)) {k r : ℕ} (hkr : k < r) :
    segEndpoints (D.slice (τ k) (τ (k + 1))
      (le_trans hτ0 (monotone_nat_of_le_succ hmono (Nat.zero_le k))) (hmono k)) ⊆
      segEndpoints (D.multiSlice τ hτ0 hmono r) := by
  have h1 : segEndpoints (D.slice (τ k) (τ (k + 1))
      (le_trans hτ0 (monotone_nat_of_le_succ hmono (Nat.zero_le k))) (hmono k)) ⊆
      segEndpoints (D.multiSlice τ hτ0 hmono (k + 1)) := by
    simp only [multiSlice, segEndpoints_append]
    exact Finset.subset_union_right
  exact Finset.Subset.trans h1 (D.segEndpoints_multiSlice_mono τ hτ0 hmono hkr)

/-- Crossing count of `multiSlice` decomposes cleanly into prefix + suffix slices. -/
lemma crossingCount_multiSlice_ge_prefix_add_sum (D : DiscreteSearch p) (τ : ℕ → ℝ)
    (hτ0 : 0 ≤ τ 0) (hmono : ∀ j, τ j ≤ τ (j + 1)) {j r : ℕ} (hjr : j ≤ r) (x : ℝ) :
    crossingCount (D.multiSlice τ hτ0 hmono r) x =
      crossingCount (D.multiSlice τ hτ0 hmono j) x +
        ∑ k ∈ Finset.Ico j r,
          crossingCount (D.slice (τ k) (τ (k + 1))
            (le_trans hτ0 (monotone_nat_of_le_succ hmono (Nat.zero_le k))) (hmono k)) x := by
  induction r with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    simp
  | succ r ih =>
    rcases eq_or_lt_of_le hjr with rfl | hlt
    · simp
    · have hjr' : j ≤ r := Nat.le_of_lt_succ hlt
      simp only [multiSlice, crossingCount_append]
      rw [ih hjr', Finset.sum_Ico_succ_top hjr', add_assoc]

/-- Every point `x` with `1 ≤ |x|` explored by `D` at time `τ r` (with `τ 0 = 0`) and avoiding
`segEndpoints` is crossed at least `p` times by `D.multiSlice τ hτ0 hmono r`. -/
lemma p_le_crossingCount_multiSlice_of_explored (D : DiscreteSearch p) (τ : ℕ → ℝ)
    (hτ0 : τ 0 = 0) (hmono : ∀ j, τ j ≤ τ (j + 1)) (r : ℕ) {x : ℝ}
    (hx : 1 ≤ |x|) (hexp : D.explored x (τ r))
    (hx_out : x ∉ segEndpoints (D.multiSlice τ hτ0.ge hmono r)) :
    p ≤ crossingCount (D.multiSlice τ hτ0.ge hmono r) x := by
  rw [crossingCount_eq_sum_modes]
  calc
    p = ∑ _m : Fin p, 1 := by simp
    _ ≤ ∑ m : Fin p, modeCrossingCount (D.multiSlice τ hτ0.ge hmono r) m x := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hm := (D.exploredInMode_iff m x (τ r)).mp ((D.explored_iff x (τ r)).mp hexp m)
      rcases hm with hlt | ⟨k, hmode, u, hu0, hud, hut, hval⟩
      · linarith
      · set s := D.cumTime k + u
        have hs0 : τ 0 ≤ s := by
          rw [hτ0]
          exact add_nonneg (D.cumTime_nonneg k) hu0
        have hfind : ∀ n : ℕ, τ 0 ≤ s → s ≤ τ n →
            x ∉ segEndpoints (D.multiSlice τ hτ0.ge hmono n) →
            1 ≤ modeCrossingCount (D.multiSlice τ hτ0.ge hmono n) m x := by
          intro n
          induction n with
          | zero =>
            intro h1 h2 _
            have hs_eq : s = 0 := by linarith
            have hx0 : x = 0 := by
              have hpos : D.pos s = x := by
                have ha1 : D.cumTime k ≤ s := by linarith
                have ha2 : s ≤ D.cumTime (k + 1) := by rw [D.cumTime_succ k]; linarith
                rw [D.pos_eq_eval_of_mem ha1 ha2, add_sub_cancel_left, hval]
              rw [hs_eq, D.pos_zero] at hpos
              exact hpos.symm
            rw [hx0, abs_zero] at hx
            linarith
          | succ n ihn =>
            intro h1 h2 hout
            simp only [multiSlice, segEndpoints_append, Finset.mem_union, not_or] at hout
            simp only [multiSlice, modeCrossingCount_append]
            by_cases hsn : s ≤ τ n
            · exact le_trans (ihn h1 hsn hout.1) (Nat.le_add_right _ _)
            · have hns : τ n ≤ s := (not_le.mp hsn).le
              have hr : 0 ≤ τ n := le_trans hτ0.ge (monotone_nat_of_le_succ hmono (Nat.zero_le n))
              have hslice := D.one_le_modeCrossingCount_slice_of_visit hr (hmono n)
                hmode hu0 hud hns h2 hval hout.2
              exact le_trans hslice (Nat.le_add_left _ _)
        exact hfind r hs0 hut hx_out

end DiscreteSearch

end Papers.arxiv_2502_07000
