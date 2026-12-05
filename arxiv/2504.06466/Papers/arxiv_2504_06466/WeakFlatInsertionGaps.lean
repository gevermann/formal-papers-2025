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

public import Papers.arxiv_2504_06466.Content

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Gap Insertion and Valid Weak Gaps for Weakly Flattened Rankings

Generic list-gap insertion machinery and valid weak-gap invariants supporting iterative insertion
enumeration of weakly flattened Fubini rankings (`arXiv:2504.06466`, Section 3):

- **Generic list-gap insertion (`insertAtGaps`, `insertCopiesSet`)**: inserting copies of `M` into
  word gaps, with length, filter, count, permutation, injectivity, reconstruction, `getLast?`,
  and `leadingTermsByRel` filter/sublist lemmas.
- **Gap-supported weak compositions (`gapComps`, `card_gapComps`)**: weak compositions of `m`
  supported on `G ⊆ Finset.range L`, counted by `Nat.multichoose G.card m`.
- **Valid weak gaps (`validWeakGap`, `validWeakGaps`)**: characterization of internal positions
  preserving `IsWeaklyFlattenedWeakAscent`, gap-count preservation, and the disjoint insertion
  biUnion (`validInsertCopies_eq_biUnion`).

## Main declarations

- `Papers.«arxiv-2504.06466».insertAtGaps`, `Papers.«arxiv-2504.06466».insertCopiesSet`,
  `Papers.«arxiv-2504.06466».insertCopiesSet_def`,
  `Papers.«arxiv-2504.06466».mem_insertCopiesSet_iff`,
  `Papers.«arxiv-2504.06466».mem_insertCopiesSet_bounds`.
- `Papers.«arxiv-2504.06466».leadingTermsByRel_eq_map_filter`,
  `Papers.«arxiv-2504.06466».pairwise_map_filter_finRange`,
  `Papers.«arxiv-2504.06466».leadingTermsByRel_filter_sublist_aux`.
- `Papers.«arxiv-2504.06466».gapComps`, `Papers.«arxiv-2504.06466».mem_gapComps_iff`,
  `Papers.«arxiv-2504.06466».card_gapComps`.
- `Papers.«arxiv-2504.06466».validWeakGap`, `Papers.«arxiv-2504.06466».validWeakGaps`,
  `Papers.«arxiv-2504.06466».isWeaklyFlattenedWeakAscent_filter_le`,
  `Papers.«arxiv-2504.06466».isWeaklyFlattenedWeakAscent_insertAtGaps_iff`,
  `Papers.«arxiv-2504.06466».validWeakGaps_insertAtGaps_card`,
  `Papers.«arxiv-2504.06466».validInsertCopies_eq_biUnion`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 3:
gap-insertion machinery supporting Theorem `\ref{wwenum}` and Corollary `\ref{cor:ends_in_1}`).

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Generic list-gap insertion and leading-term filters -/

section GenericGapInsertion

/-- Insert `cs[i]` copies of `M` before the `i`-th element of `w` (`0 ≤ i < w.length`) and
`cs[w.length]` copies after the end of `w`, assuming `cs.length = w.length + 1`. -/
def insertAtGaps : List ℕ → ℕ → List ℕ → List ℕ
  | [], M, [c] => List.replicate c M
  | [], _, _ => []
  | x :: xs, M, c :: cs => List.replicate c M ++ x :: insertAtGaps xs M cs
  | _ :: _, _, [] => []

/-- Base equation for `insertAtGaps` on the empty word with a singleton gap-count list `[c]`. -/
theorem insertAtGaps_nil (M c : ℕ) :
    insertAtGaps [] M [c] = List.replicate c M := by
  unfold insertAtGaps; rfl

/-- Cons equation for `insertAtGaps` on `x :: xs` and `c :: cs`. -/
theorem insertAtGaps_cons (x : ℕ) (xs : List ℕ) (M c : ℕ) (cs : List ℕ) :
    insertAtGaps (x :: xs) M (c :: cs) = List.replicate c M ++ x :: insertAtGaps xs M cs := by
  conv_lhs => unfold insertAtGaps

/-- Length of `insertAtGaps w M cs` when `cs.length = w.length + 1`. -/
theorem length_insertAtGaps {w : List ℕ} {M : ℕ} {cs : List ℕ}
    (hlen : cs.length = w.length + 1) :
    (insertAtGaps w M cs).length = w.length + cs.sum := by
  induction w generalizing cs with
  | nil => rcases List.length_eq_one_iff.mp hlen with ⟨c, rfl⟩; simp [insertAtGaps_nil]
  | cons x xs ih =>
    rcases cs with _ | ⟨c, cs'⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [insertAtGaps_cons, List.length_append, List.length_cons, List.length_replicate,
        ih hlen, List.sum_cons, List.length_cons]
      omega

/-- Filtering out the inserted value `M` recovers `w` when `M` does not appear in `w`. -/
theorem filter_ne_insertAtGaps {w : List ℕ} {M : ℕ} {cs : List ℕ}
    (hw : ∀ x ∈ w, x ≠ M) (hlen : cs.length = w.length + 1) :
    (insertAtGaps w M cs).filter (· ≠ M) = w := by
  induction w generalizing cs with
  | nil =>
    rcases List.length_eq_one_iff.mp hlen with ⟨c, rfl⟩
    rw [insertAtGaps_nil, List.filter_eq_nil_iff]
    intro y hy; simp [List.mem_replicate.mp hy]
  | cons x xs ih =>
    rcases cs with _ | ⟨c, cs'⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hrep : (List.replicate c M).filter (· ≠ M) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy; simp [List.mem_replicate.mp hy]
      rw [insertAtGaps_cons, List.filter_append, hrep, List.nil_append, List.filter_cons,
        decide_eq_true (hw x (List.mem_cons_self ..)),
        ih (fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)) hlen]
      simp

/-- Number of occurrences of `M` in `insertAtGaps w M cs` when `M` does not appear in `w`. -/
theorem count_insertAtGaps {w : List ℕ} {M : ℕ} {cs : List ℕ}
    (hw : ∀ x ∈ w, x ≠ M) (hlen : cs.length = w.length + 1) :
    (insertAtGaps w M cs).count M = cs.sum := by
  induction w generalizing cs with
  | nil => rcases List.length_eq_one_iff.mp hlen with ⟨c, rfl⟩; simp [insertAtGaps_nil]
  | cons x xs ih =>
    rcases cs with _ | ⟨c, cs'⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [insertAtGaps_cons, List.count_append, List.count_replicate,
        List.count_cons_of_ne (hw x (List.mem_cons_self ..)),
        ih (fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)) hlen, List.sum_cons]
      simp

/-- Permutation relation between `insertAtGaps w M cs` and `w ++ List.replicate cs.sum M`. -/
theorem perm_insertAtGaps {w : List ℕ} {M : ℕ} {cs : List ℕ}
    (hlen : cs.length = w.length + 1) :
    (insertAtGaps w M cs).Perm (w ++ List.replicate cs.sum M) := by
  induction w generalizing cs with
  | nil => rcases List.length_eq_one_iff.mp hlen with ⟨c, rfl⟩; simp [insertAtGaps_nil]
  | cons x xs ih =>
    rcases cs with _ | ⟨c, cs'⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [insertAtGaps_cons, List.sum_cons, List.replicate_add]
      refine (List.perm_middle (a := x) (l₁ := List.replicate c M)
        (l₂ := insertAtGaps xs M cs')).trans (List.Perm.cons x ?_)
      have h2 := (List.Perm.append_left (List.replicate c M) (ih hlen)).trans List.perm_append_comm
      exact h2.trans (by
        rw [List.append_assoc]; exact List.Perm.append_left xs List.perm_append_comm)

/-- Injectivity of `insertAtGaps w M` on gap-count lists of length `w.length + 1` when `M ∉ w`. -/
theorem insertAtGaps_injective {w : List ℕ} {M : ℕ} (hw : ∀ x ∈ w, x ≠ M) :
    ∀ {cs₁ cs₂ : List ℕ}, cs₁.length = w.length + 1 → cs₂.length = w.length + 1 →
      insertAtGaps w M cs₁ = insertAtGaps w M cs₂ → cs₁ = cs₂ := by
  induction w with
  | nil =>
    intro cs₁ cs₂ h1 h2 heq
    rcases List.length_eq_one_iff.mp h1 with ⟨c₁, rfl⟩
    rcases List.length_eq_one_iff.mp h2 with ⟨c₂, rfl⟩
    have hlen := congrArg List.length heq
    simp only [insertAtGaps_nil, List.length_replicate] at hlen; simp [hlen]
  | cons x xs ih =>
    intro cs₁ cs₂ h1 h2 heq
    rcases cs₁ with _ | ⟨c₁, cs₁'⟩
    · simp at h1
    rcases cs₂ with _ | ⟨c₂, cs₂'⟩
    · simp at h2
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    have hx : x ≠ M := hw x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y ≠ M := fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)
    rw [insertAtGaps_cons, insertAtGaps_cons] at heq
    have hlt_absurd : ∀ (a₁ a₂ : ℕ) (ds₁ ds₂ : List ℕ), a₁ < a₂ →
        List.replicate a₁ M ++ x :: insertAtGaps xs M ds₁ =
          List.replicate a₂ M ++ x :: insertAtGaps xs M ds₂ → False := by
      intro a₁ a₂ ds₁ ds₂ hlt heq'
      have hget := congrArg (fun l : List ℕ ↦ l[a₁]?) heq'
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_append_left (by simp [hlt]),
        List.getElem_replicate] at hget
      simp only [List.length_replicate, Nat.sub_self, List.getElem_cons_zero,
        Option.some.injEq] at hget
      exact hx hget
    have hc : c₁ = c₂ := by
      rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
      · exact absurd heq (hlt_absurd c₁ c₂ cs₁' cs₂' hlt)
      · rfl
      · exact absurd heq.symm (hlt_absurd c₂ c₁ cs₂' cs₁' hgt)
    subst hc
    rw [ih hxs h1 h2 (List.cons.inj (List.append_cancel_left heq)).2]

/-- Every list `u` filtering (`· ≠ M`) to `w` arises from a unique gap-count list of sum
`u.count M`. -/
theorem exists_insertAtGaps_of_filter {w u : List ℕ} {M : ℕ}
    (hw : ∀ x ∈ w, x ≠ M) (hfilt : u.filter (· ≠ M) = w) :
    ∃ cs : List ℕ, cs.length = w.length + 1 ∧ cs.sum = u.count M ∧ insertAtGaps w M cs = u := by
  induction u generalizing w with
  | nil =>
    simp only [List.filter_nil] at hfilt; subst hfilt
    exact ⟨[0], rfl, by simp, rfl⟩
  | cons y ys ih =>
    by_cases hy : y = M
    · subst hy
      obtain ⟨cs, hlen, hsum, hins⟩ := ih hw (by simpa using hfilt)
      rcases cs with _ | ⟨c, cs'⟩
      · simp at hlen
      · refine ⟨(c + 1) :: cs', by simpa using hlen,
          by simp only [List.sum_cons, List.count_cons_self] at hsum ⊢; omega, ?_⟩
        cases w with
        | nil =>
          rcases cs' with _ | ⟨_, _⟩
          · rw [insertAtGaps_nil] at hins
            rw [insertAtGaps_nil, List.replicate_succ, hins]
          · simp at hlen
        | cons x xs =>
          rw [insertAtGaps_cons] at hins ⊢; rw [List.replicate_succ, List.cons_append, hins]
    · have hfilt' : y :: ys.filter (· ≠ M) = w := by simpa [List.filter_cons, hy] using hfilt
      cases w with
      | nil => simp at hfilt'
      | cons x xs =>
        obtain ⟨rfl, hxs_filt⟩ := List.cons.inj hfilt'
        obtain ⟨cs, hlen, hsum, hins⟩ := ih (fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)) hxs_filt
        exact ⟨0 :: cs, by simpa using hlen,
          by simp [List.count_cons_of_ne hy, hsum],
          by simp [insertAtGaps_cons, hins]⟩

/-- Last element of `insertAtGaps w M cs` for nonempty `w`: `w.getLast?` when the trailing count
`cs[w.length]` is zero, and `some M` otherwise. -/
theorem getLast?_insertAtGaps {w : List ℕ} (hwne : w ≠ []) {M : ℕ} {cs : List ℕ}
    (hlen : cs.length = w.length + 1) :
    (insertAtGaps w M cs).getLast? =
      if cs[w.length]'(by omega) = 0 then w.getLast? else some M := by
  induction w generalizing cs with
  | nil => exact absurd rfl hwne
  | cons x xs ih =>
    rcases cs with _ | ⟨c, cs'⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [insertAtGaps_cons]
      cases xs with
      | nil =>
        rcases List.length_eq_one_iff.mp hlen with ⟨j, rfl⟩
        rw [insertAtGaps_nil]
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.length_singleton, List.getElem_cons_succ, List.getElem_cons_zero,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons]
          simp [List.getLast?_eq_some_getLast (by simp : List.replicate (j + 1) M ≠ [])]
      | cons y ys =>
        have ih' := ih (by simp) hlen
        have hne_ins : insertAtGaps (y :: ys) M cs' ≠ [] := by
          intro h; have := congrArg List.length h
          rw [length_insertAtGaps hlen] at this; simp at this
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne_ins, ih',
          List.getLast?_cons_of_ne_nil (List.cons_ne_nil y ys)]
        simp only [List.length_cons, List.getElem_cons_succ]

private theorem map_filter_finRange_cons {α : Type*} (x : α) (xs : List α)
    (p : Fin (x :: xs).length → Bool) :
    ((List.finRange (x :: xs).length).filter p).map (fun i ↦ (x :: xs)[i.1]) =
      (if p 0 then [x] else []) ++
        ((List.finRange xs.length).filter (fun i ↦ p i.succ)).map (fun i ↦ xs[i.1]) := by
  change ((List.finRange (xs.length + 1)).filter p).map (fun i ↦ (x :: xs)[i.1]) = _
  rw [List.finRange_succ, List.filter_cons]
  split_ifs <;> simp [List.filter_map, Function.comp_def, List.map_map]

/-- Explicit index-filter representation of `leadingTermsByRel r w`. -/
theorem leadingTermsByRel_eq_map_filter {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (w : List α) :
    leadingTermsByRel r w =
      ((List.finRange w.length).filter fun i : Fin w.length ↦
        decide (i.1 = 0 ∨ ∀ h : 0 < i.1, ¬ r (w[i.1 - 1]'(by omega)) w[i.1])).map
        fun i ↦ w[i.1] := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [leadingTermsByRel_cons_cons, ih]
      split_ifs with hxy <;>
        (conv_lhs => rw [map_filter_finRange_cons]) <;>
        (conv_rhs => rw [map_filter_finRange_cons, map_filter_finRange_cons]) <;>
        simp [hxy, Fin.val_succ]

/-- Pairwise `(· ≤ ·)` on filtered index elements `((List.finRange w.length).filter p).map ...`
expressed directly on pairs of indices `i < j`. -/
theorem pairwise_map_filter_finRange {w : List ℕ} (p : Fin w.length → Bool) :
    (((List.finRange w.length).filter p).map fun i ↦ w[i.1]).Pairwise (· ≤ ·) ↔
      ∀ i j : Fin w.length, i < j → p i = true → p j = true → w[i.1] ≤ w[j.1] := by
  rw [List.pairwise_map, List.pairwise_filter, List.pairwise_iff_getElem]
  simp only [List.length_finRange, List.getElem_finRange]
  constructor
  · intro h i j hij; exact h i.1 j.1 i.2 j.2 (Fin.lt_def.mp hij)
  · intro h a b ha hb hab; exact h ⟨a, ha⟩ ⟨b, hb⟩ (Fin.lt_def.mpr hab)

/-- Sublist monotonicity of `leadingTermsByRel r` under downward-closed filters `p`. -/
theorem leadingTermsByRel_filter_sublist_aux {α : Type*} (r : α → α → Prop)
    [DecidableRel r] (p : α → Bool) (hp : ∀ a b, p b = true → p a = false → ¬ r a b)
    (w : List α) :
    List.Sublist (leadingTermsByRel r (w.filter (fun x ↦ p x))) (leadingTermsByRel r w) ∧
      List.Sublist (leadingTermsByRel r (w.filter (fun x ↦ p x))).tail
        (leadingTermsByRel r w).tail ∧
      (∀ x xs, w = x :: xs → p x = false →
        List.Sublist (leadingTermsByRel r (w.filter (fun x ↦ p x)))
          (leadingTermsByRel r w).tail) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => cases hpx : p x <;> simp [hpx]
    | cons y ys =>
      obtain ⟨ihA, ihB, ihC⟩ := ih
      have hsub_tail : List.Sublist (leadingTermsByRel r (y :: ys)).tail
          (leadingTermsByRel r (x :: y :: ys)).tail := by
        rw [leadingTermsByRel_cons_cons]
        split_ifs <;> [exact List.Sublist.refl _; exact List.tail_sublist _]
      cases hpx : p x <;> cases hpy : p y
      · have hfilt : (x :: y :: ys).filter p = (y :: ys).filter p := by simp [hpx, hpy]
        have hC : List.Sublist (leadingTermsByRel r ((x :: y :: ys).filter p))
            (leadingTermsByRel r (x :: y :: ys)).tail := by
          rw [hfilt]; exact (ihC y ys rfl hpy).trans hsub_tail
        exact ⟨hC.trans (List.tail_sublist _), (List.tail_sublist _).trans hC, fun _ _ _ _ ↦ hC⟩
      · have hlt_eq : leadingTermsByRel r (x :: y :: ys) = x :: leadingTermsByRel r (y :: ys) := by
          rw [leadingTermsByRel_cons_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h (hp x y hpy hpx))]
        have hfilt : (x :: y :: ys).filter p = (y :: ys).filter p := by simp [hpx, hpy]
        have hC : List.Sublist (leadingTermsByRel r ((x :: y :: ys).filter p))
            (leadingTermsByRel r (x :: y :: ys)).tail := by
          rw [hfilt, hlt_eq, List.tail_cons]; exact ihA
        exact ⟨hC.trans (List.tail_sublist _), (List.tail_sublist _).trans hC, fun _ _ _ _ ↦ hC⟩
      · have hzs_filt : (x :: y :: ys).filter p = x :: ys.filter p := by simp [hpx, hpy]
        have hzs_sub : List.Sublist (leadingTermsByRel r (ys.filter p))
            (leadingTermsByRel r (x :: y :: ys)).tail := by
          have hy_filt : (y :: ys).filter p = ys.filter p := by simp [hpy]
          rw [← hy_filt]; exact (ihC y ys rfl hpy).trans hsub_tail
        have hB : List.Sublist (leadingTermsByRel r ((x :: y :: ys).filter p)).tail
            (leadingTermsByRel r (x :: y :: ys)).tail := by
          rw [hzs_filt]
          cases hzs : ys.filter p with
          | nil => simp
          | cons z zs =>
            rw [leadingTermsByRel_cons_cons, ← hzs]
            split_ifs <;> dsimp only [List.tail_cons] <;>
              [exact (List.tail_sublist _).trans hzs_sub; exact hzs_sub]
        have hA : List.Sublist (leadingTermsByRel r ((x :: y :: ys).filter p))
            (leadingTermsByRel r (x :: y :: ys)) := by
          rw [hzs_filt]
          obtain ⟨t₁, ht₁⟩ := leadingTermsByRel_cons_eq r x (ys.filter p)
          obtain ⟨t₂, ht₂⟩ := leadingTermsByRel_cons_eq r x (y :: ys)
          rw [ht₁, ht₂]; rw [hzs_filt, ht₁] at hB; rw [ht₂] at hB
          exact List.Sublist.cons_cons x hB
        exact ⟨hA, hB, fun _ _ h hfalse ↦ by
          obtain ⟨rfl, _⟩ := List.cons.inj h; exact absurd hpx (by simp [hfalse])⟩
      · have hfilt : (x :: y :: ys).filter p = x :: y :: ys.filter p := by simp [hpx, hpy]
        have hy_filt : (y :: ys).filter p = y :: ys.filter p := by simp [hpy]
        rw [hfilt, leadingTermsByRel_cons_cons, leadingTermsByRel_cons_cons, ← hy_filt]
        split_ifs
        · exact ⟨List.Sublist.cons_cons x ihB, ihB, fun _ _ h hfalse ↦ by
            obtain ⟨rfl, _⟩ := List.cons.inj h; exact absurd hpx (by simp [hfalse])⟩
        · exact ⟨List.Sublist.cons_cons x ihA, ihA, fun _ _ h hfalse ↦ by
            obtain ⟨rfl, _⟩ := List.cons.inj h; exact absurd hpx (by simp [hfalse])⟩

/-- The `Finset` of all words obtained by inserting `b` copies of `M` into the `w.length + 1`
gaps of `w`. -/
def insertCopiesSet (w : List ℕ) (M b : ℕ) : Finset (List ℕ) :=
  (Combinatorics.weakCompositions (w.length + 1) b).image (insertAtGaps w M)

/-- Definitional image formula for `insertCopiesSet`. -/
theorem insertCopiesSet_def (w : List ℕ) (M b : ℕ) :
    insertCopiesSet w M b =
      (Combinatorics.weakCompositions (w.length + 1) b).image (insertAtGaps w M) := by
  unfold insertCopiesSet; rfl

theorem mem_insertCopiesSet_iff {w : List ℕ} {M b : ℕ} (hw : ∀ x ∈ w, x ≠ M)
    {w' : List ℕ} :
    w' ∈ insertCopiesSet w M b ↔ w'.filter (· ≠ M) = w ∧ w'.count M = b := by
  rw [insertCopiesSet_def, Finset.mem_image]
  constructor
  · rintro ⟨cs, hcs, rfl⟩
    rw [Combinatorics.mem_weakCompositions_iff] at hcs
    exact ⟨filter_ne_insertAtGaps hw hcs.1, by rw [count_insertAtGaps hw hcs.1, hcs.2]⟩
  · rintro ⟨hfilt, hcnt⟩
    obtain ⟨cs, hlen, hsum, hins⟩ := exists_insertAtGaps_of_filter hw hfilt
    exact ⟨cs, Combinatorics.mem_weakCompositions_iff.mpr ⟨hlen, by rw [hsum, hcnt]⟩, hins⟩

/-- Elements of words in `insertCopiesSet w M b` stay within `[1, M]` when `1 ≤ M` and `w` stays
within `[1, M - 1]`. -/
theorem mem_insertCopiesSet_bounds {w : List ℕ} {M b : ℕ} (hw : ∀ x ∈ w, 1 ≤ x ∧ x < M)
    (hM : 1 ≤ M) {w' : List ℕ} (hw' : w' ∈ insertCopiesSet w M b) :
    ∀ x ∈ w', 1 ≤ x ∧ x ≤ M := by
  rw [insertCopiesSet_def, Finset.mem_image] at hw'
  obtain ⟨cs, hcs, rfl⟩ := hw'
  rw [Combinatorics.mem_weakCompositions_iff] at hcs
  intro x hx
  rcases List.mem_append.mp ((perm_insertAtGaps hcs.1).mem_iff.mp hx) with h1 | h2
  · have := hw x h1; omega
  · rw [List.mem_replicate] at h2; omega

end GenericGapInsertion

/-! ### Counting gap-supported weak compositions -/

section GapComps

/-- The `Finset` of weak compositions of `m` of length `L` whose positive entries occur only at
indices in `G`. -/
def gapComps (L : ℕ) (G : Finset ℕ) (m : ℕ) : Finset (List ℕ) :=
  (Combinatorics.weakCompositions L m).filter fun cs ↦
    ∀ p : ℕ, p < L → 0 < cs[p]?.getD 0 → p ∈ G

theorem mem_gapComps_iff {L : ℕ} {G : Finset ℕ} {m : ℕ} {cs : List ℕ} :
    cs ∈ gapComps L G m ↔
      cs.length = L ∧ cs.sum = m ∧ ∀ p : ℕ, (hp : p < cs.length) → 0 < cs[p] → p ∈ G := by
  unfold gapComps
  rw [Finset.mem_filter, Combinatorics.mem_weakCompositions_iff]
  constructor
  · rintro ⟨⟨hlen, hsum⟩, hG⟩
    refine ⟨hlen, hsum, fun p hp hpos ↦ hG p (by omega)
      (by simpa [List.getElem?_eq_getElem hp] using hpos)⟩
  · rintro ⟨hlen, hsum, hG⟩
    refine ⟨⟨hlen, hsum⟩, fun p hp hpos ↦ ?_⟩
    have hp' : p < cs.length := by omega
    rw [List.getElem?_eq_getElem hp'] at hpos
    exact hG p hp' (by simpa using hpos)

private theorem sum_set_nat (l : List ℕ) (a : ℕ) (ha : a < l.length) (k : ℕ) :
    (l.set a k).sum + l[a] = l.sum + k := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    cases a with
    | zero => simp [List.set_cons_zero]; omega
    | succ a' =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih a' (by simpa using ha)
      omega

private theorem sum_range_multichoose (n m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), Nat.multichoose n (m - k) = Nat.multichoose (n + 1) m := by
  rw [show ∑ k ∈ Finset.range (m + 1), Nat.multichoose n (m - k) =
      ∑ k ∈ Finset.range (m + 1), Nat.multichoose n k from by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (Nat.multichoose n) (m + 1)]
  induction m with
  | zero => simp [Nat.multichoose_zero_right]
  | succ m ih => rw [Finset.sum_range_succ, ih, add_comm, Nat.multichoose_succ_succ]

/-- Number of gap-supported weak compositions `gapComps L G m` when `G ⊆ Finset.range L`. -/
theorem card_gapComps {L : ℕ} {G : Finset ℕ} (hG : G ⊆ Finset.range L) (m : ℕ) :
    (gapComps L G m).card = Nat.multichoose G.card m := by
  induction G using Finset.induction generalizing m with
  | empty =>
    simp only [Finset.card_empty]
    cases m with
    | zero =>
      have heq : gapComps L ∅ 0 = {List.replicate L 0} := by
        ext cs; simp only [mem_gapComps_iff, Finset.mem_singleton, Finset.notMem_empty]
        refine ⟨fun ⟨hlen, hsum, _⟩ ↦ List.eq_replicate_iff.mpr ⟨hlen, fun k hk ↦ by
          have := List.le_sum_of_mem hk; omega⟩, fun h ↦ by subst h; simp⟩
      rw [heq, Finset.card_singleton, Nat.multichoose_zero_right]
    | succ m' =>
      have heq : gapComps L ∅ (m' + 1) = ∅ := by
        ext cs; simp only [Finset.notMem_empty, iff_false]; intro hmem
        obtain ⟨hlen, hsum, hall⟩ := mem_gapComps_iff.mp hmem
        have hz : cs = List.replicate L 0 := List.eq_replicate_iff.mpr ⟨hlen, fun k hk ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hk
          by_contra hne; exact Finset.notMem_empty p (hall p hp (Nat.pos_of_ne_zero hne))⟩
        rw [hz] at hsum; simp at hsum
      rw [heq, Finset.card_empty, Nat.multichoose_zero_succ]
  | @insert a G haG ih =>
    have haL : a < L := Finset.mem_range.mp (hG (Finset.mem_insert_self a G))
    have hGsub : G ⊆ Finset.range L := fun x hx ↦ hG (Finset.mem_insert_of_mem hx)
    have hpart : gapComps L (insert a G) m =
        (Finset.range (m + 1)).biUnion fun k ↦
          (gapComps L G (m - k)).image fun cs ↦ cs.set a k := by
      ext cs; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_gapComps_iff]
      constructor
      · rintro ⟨hlen, hsum, hmem⟩
        have hka : cs[a]'(by omega) ≤ m := by
          rw [← hsum]; exact List.le_sum_of_mem (List.getElem_mem (by omega))
        refine ⟨cs[a]'(by omega), by omega, cs.set a 0, ⟨by simp [hlen],
          by have := sum_set_nat cs a (by omega) 0; omega, fun p hp hpos ↦ ?_⟩, ?_⟩
        · rw [List.length_set] at hp
          by_cases hpa : p = a
          · subst hpa; simp at hpos
          · rw [List.getElem_set_ne (Ne.symm hpa)] at hpos
            exact (Finset.mem_insert.mp (hmem p (by omega) hpos)).resolve_left hpa
        · apply List.ext_getElem (by simp); intro p hp1 _
          by_cases hpa : p = a
          · subst hpa; simp
          · rw [List.getElem_set_ne (Ne.symm hpa), List.getElem_set_ne (Ne.symm hpa)]
      · rintro ⟨k, hk, cs', ⟨hlen, hsum, hmem⟩, rfl⟩
        have hca0 : cs'[a]'(by omega) = 0 := by
          by_contra hne; exact haG (hmem a (by omega) (Nat.pos_of_ne_zero hne))
        have := sum_set_nat cs' a (by omega) k
        refine ⟨by simp [hlen], by omega, fun p hp hpos ↦ ?_⟩
        rw [List.length_set] at hp
        by_cases hpa : p = a
        · subst hpa; exact Finset.mem_insert_self p G
        · rw [List.getElem_set_ne (Ne.symm hpa)] at hpos
          exact Finset.mem_insert_of_mem (hmem p (by omega) hpos)
    rw [hpart, Finset.card_biUnion]
    · have himg : ∀ k ∈ Finset.range (m + 1),
          ((gapComps L G (m - k)).image fun cs ↦ cs.set a k).card =
            (gapComps L G (m - k)).card := by
        intro k _; refine Finset.card_image_of_injOn fun cs₁ h1 cs₂ h2 heq ↦ ?_
        simp only [Finset.mem_coe, mem_gapComps_iff] at h1 h2
        have h1a : cs₁[a]'(by omega) = 0 := by
          by_contra hne; exact haG (h1.2.2 a (by omega) (Nat.pos_of_ne_zero hne))
        have h2a : cs₂[a]'(by omega) = 0 := by
          by_contra hne; exact haG (h2.2.2 a (by omega) (Nat.pos_of_ne_zero hne))
        apply List.ext_getElem (by omega); intro p hp1 hp2
        by_cases hpa : p = a
        · subst hpa; omega
        · have hget := congrArg (fun l : List ℕ ↦ l[p]?) heq
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
            List.getElem_set_ne (Ne.symm hpa), List.getElem_set_ne (Ne.symm hpa)] at hget
          exact Option.some.inj hget
      rw [Finset.sum_congr rfl himg]; simp_rw [ih hGsub]
      rw [sum_range_multichoose, Finset.card_insert_of_notMem haG]
    · intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro cs h1 h2
      obtain ⟨cs₁, h1mem, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨cs₂, h2mem, heq⟩ := Finset.mem_image.mp h2
      rw [mem_gapComps_iff] at h1mem h2mem
      have hget := congrArg (fun l : List ℕ ↦ l[a]?) heq
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
        List.getElem_set_self, List.getElem_set_self] at hget
      exact hne (Option.some.inj hget.symm)

end GapComps

/-! ### Valid weak gaps and preservation of weak-ascent weak flatness -/

section WeakGapInsertion

/-- An internal index `p` (`1 ≤ p < w.length`) is a *valid weak gap* of `w` if inserting a fresh
strictly larger letter immediately before `w[p]` either preserves an existing run boundary
(`w[p] < w[p - 1]`) or creates a new leading term `w[p]` bounded by all subsequent letters. -/
def validWeakGap (w : List ℕ) (p : ℕ) : Prop :=
  if h : 1 ≤ p ∧ p < w.length then
    w[p]'(h.2) < w[p - 1]'(by omega) ∨
      ∀ q : Fin w.length, p ≤ q.1 → w[p]'(h.2) ≤ w[q.1]
  else False

/-- Definitional characterization of `validWeakGap`. -/
theorem validWeakGap_def (w : List ℕ) (p : ℕ) :
    validWeakGap w p ↔
      if h : 1 ≤ p ∧ p < w.length then
        w[p]'(h.2) < w[p - 1]'(by omega) ∨
          ∀ q : Fin w.length, p ≤ q.1 → w[p]'(h.2) ≤ w[q.1]
      else False := by
  unfold validWeakGap; rfl

theorem validWeakGap_iff {w : List ℕ} {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < w.length) :
    validWeakGap w p ↔
      w[p] < w[p - 1] ∨ ∀ q (hq : q < w.length), p ≤ q → w[p] ≤ w[q] := by
  rw [validWeakGap_def]
  split_ifs with h
  · exact ⟨fun h' ↦ h'.elim Or.inl fun hq ↦ Or.inr fun q hql hpq ↦ hq ⟨q, hql⟩ hpq,
      fun h' ↦ h'.elim Or.inl fun hq ↦ Or.inr fun q hpq ↦ hq q.1 q.2 hpq⟩
  · exact absurd ⟨hp1, hp2⟩ h

instance instDecidablePredValidWeakGap (w : List ℕ) : DecidablePred (validWeakGap w) :=
  fun p ↦ decidable_of_iff _ (validWeakGap_def w p).symm

/-- The `Finset` of valid internal gap positions `p ∈ {1, ..., w.length - 1}` of `w`. -/
def validWeakGaps (w : List ℕ) : Finset ℕ :=
  (Finset.Ico 1 w.length).filter (validWeakGap w)

theorem mem_validWeakGaps_iff {w : List ℕ} {p : ℕ} :
    p ∈ validWeakGaps w ↔ 1 ≤ p ∧ p < w.length ∧ validWeakGap w p := by
  unfold validWeakGaps
  simp [Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- Every internal index of a constant word `List.replicate a x` is a valid weak gap. -/
theorem validWeakGaps_replicate (a x : ℕ) :
    validWeakGaps (List.replicate a x) = Finset.Ico 1 a := by
  ext p; simp only [mem_validWeakGaps_iff, Finset.mem_Ico, List.length_replicate]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  rw [validWeakGap_iff h1 (by simp [h2])]; exact Or.inr fun q hq _ ↦ by simp

/-- Recurrence for `(validWeakGaps (x :: xs)).card` when `xs ≠ []`. -/
theorem validWeakGaps_cons_card (x : ℕ) {xs : List ℕ} (hne : xs ≠ []) :
    (validWeakGaps (x :: xs)).card =
      (validWeakGaps xs).card + if validWeakGap (x :: xs) 1 then 1 else 0 := by
  have heq : validWeakGaps (x :: xs) =
      (if validWeakGap (x :: xs) 1 then {1} else ∅) ∪ (validWeakGaps xs).image (· + 1) := by
    ext p; simp only [Finset.mem_union, Finset.mem_image, mem_validWeakGaps_iff, List.length_cons]
    constructor
    · rintro ⟨hp1, hp2, hgap⟩
      rcases p with _ | _ | p'
      · omega
      · left; simp [hgap]
      · right; refine ⟨p' + 1, ⟨by omega, by omega, ?_⟩, rfl⟩
        rw [validWeakGap_iff (by omega) (by omega)] at hgap ⊢
        rcases hgap with hlt | hall
        · exact Or.inl hlt
        · exact Or.inr fun q hq hpq ↦ hall (q + 1) (by simp; omega) (by omega)
    · intro h
      rcases h with h1 | ⟨q, ⟨hq1, hq2, hgap⟩, rfl⟩
      · split_ifs at h1 with hg
        · simp only [Finset.mem_singleton] at h1; subst h1
          exact ⟨le_rfl, by simp [List.length_pos_iff.mpr hne], hg⟩
        · simp at h1
      · refine ⟨by omega, by omega, ?_⟩
        rcases q with _ | q'
        · omega
        · rw [validWeakGap_iff hq1 hq2] at hgap; rw [validWeakGap_iff (by omega) (by simp; omega)]
          rcases hgap with hlt | hall
          · exact Or.inl hlt
          · refine Or.inr fun r hr hqr ↦ ?_
            rcases r with _ | r'
            · omega
            · exact hall r' (by simp at hr; omega) (by omega)
  rw [heq, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  · split_ifs <;> simp [add_comm]
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp2; rw [mem_validWeakGaps_iff] at hq
    split_ifs at hp1
    · simp only [Finset.mem_singleton] at hp1; omega
    · simp at hp1

/-- Downward truncation `w.filter (· ≤ K)` preserves `IsWeaklyFlattenedWeakAscent`. -/
theorem isWeaklyFlattenedWeakAscent_filter_le {w : List ℕ} (K : ℕ)
    (hw : IsWeaklyFlattenedWeakAscent w) :
    IsWeaklyFlattenedWeakAscent (w.filter (· ≤ K)) := by
  rw [isWeaklyFlattenedWeakAscent_iff, weakAscentLeadingTerms_def] at hw ⊢
  exact hw.sublist (leadingTermsByRel_filter_sublist_aux (· ≤ ·) (fun x ↦ decide (x ≤ K))
    (fun a b hb ha ↦ by
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hb ha; omega) w).1

private theorem isWeaklyFlattenedWeakAscent_iff_indices (w : List ℕ) :
    IsWeaklyFlattenedWeakAscent w ↔
      ∀ i j : Fin w.length, i < j →
        (i.1 = 0 ∨ ∀ h : 0 < i.1, w[i.1] < w[i.1 - 1]'(by omega)) →
        (j.1 = 0 ∨ ∀ h : 0 < j.1, w[j.1] < w[j.1 - 1]'(by omega)) →
          w[i.1] ≤ w[j.1] := by
  rw [isWeaklyFlattenedWeakAscent_iff, weakAscentLeadingTerms_def,
    leadingTermsByRel_eq_map_filter, pairwise_map_filter_finRange]
  simp only [decide_eq_true_eq, not_le]

private theorem pairwise_le_segment_of_no_descent {w : List ℕ} {r j : ℕ} (hrj : r ≤ j)
    (hj : j < w.length)
    (hno : ∀ s, r < s → (_ : s ≤ j) → ¬ (w[s]'(by omega) < w[s - 1]'(by omega))) :
    w[r]'(by omega) ≤ w[j]'hj := by
  induction j with
  | zero => rcases Nat.eq_zero_of_le_zero hrj with rfl; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hrj with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega) fun s hs1 hs2 ↦ hno s hs1 (by omega)
      have h2 := hno (k + 1) (by omega) le_rfl
      simp only [Nat.add_sub_cancel] at h2
      omega

private theorem le_of_max_start {w : List ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b < w.length)
    (P : ℕ → Prop) (haP : P a)
    (hwr : ∀ r, a ≤ r → (_ : r ≤ b) → P r → w[a]'(by omega) ≤ w[r]'(by omega))
    (hins : ∀ s, a < s → (_ : s ≤ b) → (_ : 0 < s) →
      w[s]'(by omega) < w[s - 1]'(by omega) → P s) :
    w[a]'(by omega) ≤ w[b]'hb := by
  classical
  let S := (Finset.Icc a b).filter P
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, haP⟩
  let r := S.max' ⟨a, haS⟩
  have hrS := Finset.mem_filter.mp (Finset.max'_mem S ⟨a, haS⟩)
  obtain ⟨har, hrb⟩ := Finset.mem_Icc.mp hrS.1
  have hno : ∀ s, r < s → (_ : s ≤ b) → ¬ (w[s]'(by omega) < w[s - 1]'(by omega)) := by
    intro s hrs hsb hdesc
    have hsS : s ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hsb⟩, hins s (by omega) hsb (by omega) hdesc⟩
    have := Finset.le_max' S s hsS; omega
  exact le_trans (hwr r har hrb hrS.2) (pairwise_le_segment_of_no_descent hrb hb hno)

private theorem leadingTermsByRel_replicate_M_cons {M y : ℕ} (k : ℕ) (hy : y < M)
    (tail : List ℕ) :
    leadingTermsByRel (· ≤ ·) (List.replicate (k + 1) M ++ y :: tail) =
      M :: leadingTermsByRel (· ≤ ·) (y :: tail) := by
  induction k with
  | zero =>
    rw [List.replicate_one, List.singleton_append, leadingTermsByRel_cons_cons,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append,
      leadingTermsByRel_cons_cons, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      ← List.cons_append, ← List.replicate_succ, ih, List.tail_cons]

private def expectedWeakLeadingTerms : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | [x], _ => [x]
  | x :: y :: xs, c₁ :: cs =>
    if 0 < c₁ then x :: expectedWeakLeadingTerms (y :: xs) cs
    else if x ≤ y then x :: (expectedWeakLeadingTerms (y :: xs) cs).tail
    else x :: expectedWeakLeadingTerms (y :: xs) cs
  | _ :: _ :: _, [] => []

private theorem leadingTerms_insertAtGaps_zero {w : List ℕ} {M : ℕ} {cs' : List ℕ}
    (hw : ∀ x ∈ w, x < M) (hlen : cs'.length = w.length) :
    leadingTermsByRel (· ≤ ·) (insertAtGaps w M (0 :: cs')) =
      expectedWeakLeadingTerms w cs' := by
  induction w generalizing cs' with
  | nil => cases cs' <;> simp_all [insertAtGaps, expectedWeakLeadingTerms]
  | cons x xs ih =>
    cases xs with
    | nil =>
      rcases List.length_eq_one_iff.mp hlen with ⟨j, rfl⟩
      rw [insertAtGaps_cons, List.replicate_zero, List.nil_append, insertAtGaps_nil]
      have hxM : x < M := hw x (List.mem_cons_self ..)
      have hpw : (x :: List.replicate j M).Pairwise (· ≤ ·) :=
        List.pairwise_cons.mpr ⟨fun z hz ↦ by simp [List.mem_replicate.mp hz]; omega,
          List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
      have hlen1 : (leadingTermsByRel (· ≤ ·) (x :: List.replicate j M)).length ≤ 1 := by
        simpa [weakAscentRunCount_def, weakAscentRuns_def] using
          (weakAscentRunCount_le_one_iff_pairwise_le (x :: List.replicate j M)).mpr hpw
      obtain ⟨t, ht⟩ := leadingTermsByRel_cons_eq (· ≤ ·) x (List.replicate j M)
      change leadingTermsByRel (· ≤ ·) (x :: List.replicate j M) = [x]
      rw [ht] at hlen1 ⊢
      cases t with | nil => rfl | cons _ _ => simp at hlen1
    | cons y ys =>
      rcases cs' with _ | ⟨c₁, cs''⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hyM : y < M := hw y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hxs : ∀ z ∈ y :: ys, z < M := fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)
        rw [insertAtGaps_cons, List.replicate_zero, List.nil_append, insertAtGaps_cons]
        dsimp only [expectedWeakLeadingTerms]
        have ih' := ih hxs hlen
        rw [insertAtGaps_cons, List.replicate_zero, List.nil_append] at ih'
        cases c₁ with
        | zero =>
          rw [List.replicate_zero, List.nil_append, leadingTermsByRel_cons_cons, ih']
          simp only [Nat.lt_irrefl, ↓reduceIte]
        | succ k =>
          rw [List.replicate_succ, List.cons_append, leadingTermsByRel_cons_cons,
            ← List.cons_append, ← List.replicate_succ,
            leadingTermsByRel_replicate_M_cons k hyM]
          simp [le_of_lt (hw x (List.mem_cons_self ..)), ih']

private theorem expectedWeakLeadingTerms_eq_map_filter (w cs' : List ℕ)
    (hlen : cs'.length = w.length) :
    expectedWeakLeadingTerms w cs' =
      ((List.finRange w.length).filter fun i : Fin w.length ↦
        decide (i.1 = 0 ∨ ∀ h : 0 < i.1,
          w[i.1] < w[i.1 - 1]'(by omega) ∨ 0 < cs'[i.1 - 1]'(by omega))).map
        fun i ↦ w[i.1] := by
  induction w generalizing cs' with
  | nil => simp [expectedWeakLeadingTerms]
  | cons x xs ih =>
    cases xs with
    | nil => rcases List.length_eq_one_iff.mp hlen with ⟨j, rfl⟩; simp [expectedWeakLeadingTerms]
    | cons y ys =>
      rcases cs' with _ | ⟨c₁, cs''⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have ih' := ih cs'' hlen
        conv_rhs => rw [map_filter_finRange_cons, map_filter_finRange_cons]
        conv_lhs => dsimp only [expectedWeakLeadingTerms]; rw [ih', map_filter_finRange_cons]
        simp only [Fin.val_zero, true_or, decide_true, ↓reduceIte, List.singleton_append,
          Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
          false_or, Nat.succ_pos, true_implies, List.getElem_cons_succ, List.getElem_cons_zero]
        by_cases hc₁ : 0 < c₁ <;> by_cases hxy : x ≤ y
        · simp [hc₁]
        · simp [hc₁]
        · simp [hc₁, hxy]
        · simp [hc₁, show y < x by omega]

/-- Characterization of when inserting `cs` copies of `M > max w` into a nonempty word `w`
preserves `IsWeaklyFlattenedWeakAscent`. -/
theorem isWeaklyFlattenedWeakAscent_insertAtGaps_iff {w : List ℕ} (hwne : w ≠ [])
    {M : ℕ} (hw : ∀ x ∈ w, x < M) {cs : List ℕ} (hlen : cs.length = w.length + 1) :
    IsWeaklyFlattenedWeakAscent (insertAtGaps w M cs) ↔
      IsWeaklyFlattenedWeakAscent w ∧ cs[0]'(by omega) = 0 ∧
        ∀ p, 1 ≤ p → (_ : p < w.length) → 0 < cs[p]'(by omega) → validWeakGap w p := by
  rcases cs with _ | ⟨c₀, cs'⟩
  · simp at hlen
  · have hlen' : cs'.length = w.length := by simpa using hlen
    by_cases hc₀ : c₀ = 0
    · subst hc₀
      simp only [List.getElem_cons_zero, true_and]
      rw [isWeaklyFlattenedWeakAscent_iff, weakAscentLeadingTerms_def,
        leadingTerms_insertAtGaps_zero hw hlen',
        expectedWeakLeadingTerms_eq_map_filter w cs' hlen',
        pairwise_map_filter_finRange, isWeaklyFlattenedWeakAscent_iff_indices]
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨fun i j hij hi hj ↦ h i j hij
          (hi.elim Or.inl fun h1 ↦ Or.inr fun hh ↦ Or.inl (h1 hh))
          (hj.elim Or.inl fun h1 ↦ Or.inr fun hh ↦ Or.inl (h1 hh)), ?_⟩
        intro p hp1 hp2 hcpos
        rw [validWeakGap_iff hp1 hp2]
        right
        intro q hq hpq
        have hget_cons : ∀ k, 1 ≤ k → (hk : k < (0 :: cs').length) →
            (0 :: cs')[k]'hk = cs'[k - 1]'(by simp at hk; omega) := fun k hk _ ↦ by
          cases k with | zero => omega | succ _ => rfl
        refine le_of_max_start hpq hq
          (fun s ↦ ∃ hs : s < w.length, s = p ∨ ∃ _ : 0 < s, w[s]'hs < w[s - 1]'(by omega))
          ⟨hp2, Or.inl rfl⟩
          (fun r hpr hrq hrP ↦ ?_)
          (fun s hps hsq hs0 hdesc ↦ ⟨by omega, Or.inr ⟨hs0, hdesc⟩⟩)
        obtain ⟨hr_lt, hrP'⟩ := hrP
        rcases eq_or_lt_of_le hpr with rfl | hpr_lt
        · exact le_rfl
        · have hcpos' : 0 < cs'[p - 1]'(by omega) := by
            simpa only [hget_cons p hp1 (by omega)] using hcpos
          exact h ⟨p, hp2⟩ ⟨r, hr_lt⟩ hpr_lt (Or.inr fun _ ↦ Or.inr hcpos')
            (Or.inr fun _ ↦ Or.inl
              (hrP'.elim (fun heq ↦ absurd heq (ne_of_gt hpr_lt)) (fun ⟨_, hlt⟩ ↦ hlt)))
      · rintro ⟨hw_flat, hgaps⟩ i j hij hi _
        have hget_cons : ∀ k, 1 ≤ k → (hk : k < (0 :: cs').length) →
            (0 :: cs')[k]'hk = cs'[k - 1]'(by simp at hk; omega) := fun k hk _ ↦ by
          cases k with | zero => omega | succ _ => rfl
        have hstart_le : ∀ a : Fin w.length,
            (a.1 = 0 ∨ ∀ h : 0 < a.1, w[a.1] < w[a.1 - 1]'(by omega)) →
            a ≤ j → w[a.1] ≤ w[j.1] := by
          intro a ha haj
          refine le_of_max_start (Fin.le_def.mp haj) j.2
            (fun s ↦ ∃ hs : s < w.length, s = 0 ∨ ∃ _ : 0 < s, w[s]'hs < w[s - 1]'(by omega))
            ⟨a.2, by
              by_cases ha0 : a.1 = 0
              · exact Or.inl ha0
              · exact Or.inr ⟨Nat.pos_of_ne_zero ha0,
                  (ha.resolve_left ha0) (Nat.pos_of_ne_zero ha0)⟩⟩
            (fun r har hrj hrP ↦ ?_)
            (fun s has hsj hs0 hdesc ↦ ⟨by omega, Or.inr ⟨hs0, hdesc⟩⟩)
          obtain ⟨hr_lt, hrP'⟩ := hrP
          rcases eq_or_lt_of_le har with heq | har_lt
          · simp [heq]
          · exact hw_flat a ⟨r, hr_lt⟩ har_lt ha (hrP'.elim Or.inl fun ⟨_, h⟩ ↦ Or.inr fun _ ↦ h)
        by_cases hi0 : i.1 = 0
        · exact hstart_le i (Or.inl hi0) (le_of_lt hij)
        · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
          rcases (hi.resolve_left hi0) hi_pos with hdesc | hcpos
          · exact hstart_le i (Or.inr fun _ ↦ hdesc) (le_of_lt hij)
          · have hcpos' : 0 < (0 :: cs')[i.1]'(by omega) := by
              rw [hget_cons i.1 hi_pos (by omega)]; exact hcpos
            have hgp := hgaps i.1 hi_pos i.2 hcpos'
            rw [validWeakGap_iff hi_pos i.2] at hgp
            rcases hgp with hdesc | hall
            · exact hstart_le i (Or.inr fun _ ↦ hdesc) (le_of_lt hij)
            · exact hall j.1 j.2 (le_of_lt hij)
    · constructor
      · intro hflat; exfalso
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc₀
        obtain ⟨x₀, xs₀, rfl⟩ := List.exists_cons_of_ne_nil hwne
        rw [insertAtGaps_cons] at hflat
        have hlt_eq := leadingTermsByRel_replicate_M_cons k (hw x₀ (List.mem_cons_self ..))
          (insertAtGaps xs₀ M cs')
        obtain ⟨ltTail, hltTail⟩ := leadingTermsByRel_cons_eq (· ≤ ·) x₀
          (insertAtGaps xs₀ M cs')
        rw [isWeaklyFlattenedWeakAscent_iff, weakAscentLeadingTerms_def, hlt_eq, hltTail,
          List.pairwise_cons] at hflat
        have := hflat.1 x₀ (List.mem_cons_self ..)
        have := hw x₀ (List.mem_cons_self ..); omega
      · rintro ⟨_, hc₀_eq, _⟩; simp only [List.getElem_cons_zero] at hc₀_eq; exact absurd hc₀_eq hc₀

private theorem validWeakGaps_replicate_append_card {M : ℕ} {u : List ℕ} (hune : u ≠ [])
    (hu0 : u[0]'(List.length_pos_iff.mpr hune) < M) (r : ℕ) (hr : 1 ≤ r) :
    (validWeakGaps (List.replicate r M ++ u)).card = (validWeakGaps u).card + 1 ∧
      ∀ x < M, ¬ validWeakGap (x :: (List.replicate r M ++ u)) 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  have hu_pos : 0 < u.length := List.length_pos_iff.mpr hune
  induction k with
  | zero =>
    simp only [Nat.zero_add, List.replicate_one, List.singleton_append]
    have hg1 : validWeakGap (M :: u) 1 := by
      rw [validWeakGap_iff le_rfl (by simp; omega)]; left; simpa using hu0
    refine ⟨by rw [validWeakGaps_cons_card M hune, ite_eq_left_iff.mpr (fun h ↦ absurd hg1 h)],
      fun x hx ↦ ?_⟩
    rw [validWeakGap_iff le_rfl (by simp)]; push Not
    exact ⟨by simpa using le_of_lt hx, 2, by simp; omega, by omega, by simpa using hu0⟩
  | succ k ih =>
    have hsplit : List.replicate (k + 1 + 1) M ++ u = M :: (List.replicate (k + 1) M ++ u) := rfl
    have hne' : List.replicate (k + 1) M ++ u ≠ [] := by simp
    have hnot1 : ¬ validWeakGap (M :: (List.replicate (k + 1) M ++ u)) 1 := by
      rw [validWeakGap_iff le_rfl (by simp)]; push Not
      refine ⟨by simp, k + 2, by simp; omega, by omega, ?_⟩
      have hl : (M :: (List.replicate (k + 1) M ++ u))[k + 2]'(by simp; omega) = u[0] := by
        rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]; simp
      have hr : (M :: (List.replicate (k + 1) M ++ u))[1]'(by simp) = M := by
        rw [List.getElem_cons_succ, List.getElem_append_left (by simp)]; simp
      rw [hl, hr]; exact hu0
    refine ⟨by rw [hsplit, validWeakGaps_cons_card M hne',
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), add_zero]; exact ih.1, fun x hx ↦ ?_⟩
    rw [hsplit, validWeakGap_iff le_rfl (by simp)]; push Not
    refine ⟨by simpa using le_of_lt hx, k + 3, by simp; omega, by omega, ?_⟩
    have hl : (x :: M :: (List.replicate (k + 1) M ++ u))[k + 3]'(by simp; omega) = u[0] := by
      rw [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_append_right (by simp)]
      simp
    have hr : (x :: M :: (List.replicate (k + 1) M ++ u))[1]'(by simp) = M := by simp
    rw [hl, hr]; exact hu0

/-- Valid gap-insertion adds exactly `cs[w.length]` new valid weak gaps (the trailing copies of
`M`). -/
theorem validWeakGaps_insertAtGaps_card {w : List ℕ} (hwne : w ≠ []) {M : ℕ}
    (hw : ∀ x ∈ w, x < M) {cs : List ℕ} (hlen : cs.length = w.length + 1)
    (hc0 : cs[0]'(by omega) = 0)
    (hgaps : ∀ p, 1 ≤ p → (_ : p < w.length) → 0 < cs[p]'(by omega) → validWeakGap w p) :
    (validWeakGaps (insertAtGaps w M cs)).card =
      (validWeakGaps w).card + cs[w.length]'(by omega) := by
  induction w generalizing cs with
  | nil => exact absurd rfl hwne
  | cons x xs ih =>
    rcases cs with _ | ⟨c₀, cs'⟩
    · simp at hlen
    · simp only [List.getElem_cons_zero] at hc0; subst hc0
      cases xs with
      | nil =>
        rcases List.length_eq_one_iff.mp (by simpa using hlen : cs'.length = 1) with ⟨j, rfl⟩
        rw [insertAtGaps_cons, List.replicate_zero, List.nil_append, insertAtGaps_nil]
        have hw0 : validWeakGaps [x] = ∅ := by ext p; simp [mem_validWeakGaps_iff]; omega
        have hw1 : validWeakGaps (x :: List.replicate j M) = Finset.Ico 1 (1 + j) := by
          ext p
          simp only [mem_validWeakGaps_iff, Finset.mem_Ico, List.length_cons,
            List.length_replicate, Nat.add_comm j 1]
          refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
          rw [validWeakGap_iff h1 (by simp [List.length_replicate]; omega)]
          exact Or.inr fun q _ _ ↦ by
            cases p with | zero => omega | succ _ => cases q with | zero => omega | succ _ => simp
        rw [hw0, hw1]; simp
      | cons y ys =>
        rcases cs' with _ | ⟨c₁, cs''⟩
        · simp at hlen
        · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          let u := insertAtGaps (y :: ys) M (0 :: cs'')
          have hu_eq : u = y :: insertAtGaps ys M cs'' := by
            dsimp [u]; rw [insertAtGaps_cons, List.replicate_zero, List.nil_append]
          have hu_ne : u ≠ [] := by simp [hu_eq]
          have hu_head : u[0]'(List.length_pos_iff.mpr hu_ne) = y := by simp [hu_eq]
          have hu_perm : u.Perm ((y :: ys) ++ List.replicate (0 :: cs'').sum M) :=
            perm_insertAtGaps (by simp [hlen])
          have hyM : y < M := hw y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hxs : ∀ z ∈ y :: ys, z < M := fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)
          have ih' := ih (cs := 0 :: cs'') (by simp) hxs (by simp [hlen]) rfl (fun p hp1 hp2 hc ↦ by
            rcases p with _ | p'
            · omega
            · simp only [List.length_cons] at hp2
              have hg := hgaps (p' + 2) (by omega) (by simp; omega) (by simpa using hc)
              rw [validWeakGap_iff (by omega) (by simp; omega)] at hg
              rw [validWeakGap_iff hp1 (by simp; omega)]
              rcases hg with hlt | hall
              · exact Or.inl (by simpa using hlt)
              · refine Or.inr fun q hq hpq ↦ ?_
                simp only [List.length_cons] at hq
                have hhall := hall (q + 1) (by simp; omega) (by omega)
                simp only [List.getElem_cons_succ] at hhall; exact hhall)
          have h1_iff : validWeakGap (x :: u) 1 ↔ validWeakGap (x :: y :: ys) 1 := by
            rw [validWeakGap_iff le_rfl (by simp [hu_eq]), validWeakGap_iff le_rfl (by simp)]
            simp only [Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ, hu_head]
            constructor <;> rintro (hlt | hall)
            · exact Or.inl hlt
            · right; intro q hq hpq
              rcases q with _ | q'
              · omega
              · simp only [List.length_cons] at hq
                have hq' : q' < (y :: ys).length := by simp; omega
                have hmem : (y :: ys)[q']'hq' ∈ u := hu_perm.mem_iff.mpr
                  (List.mem_append_left _ (List.getElem_mem hq'))
                obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
                have hhall := hall (k + 1) (by simp; omega) (by omega)
                simp only [List.getElem_cons_succ] at hhall
                simpa [heq, hu_head] using hhall
            · exact Or.inl hlt
            · right; intro q hq hpq
              rcases q with _ | q'
              · omega
              · simp only [List.length_cons] at hq
                have hq'' : q' < u.length := by omega
                rcases List.mem_append.mp (hu_perm.mem_iff.mp (List.getElem_mem hq'')) with
                  h1 | h2
                · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp h1
                  simp only [List.length_cons] at hk
                  have hhall := hall (k + 1) (by simp; omega) (by omega)
                  simp only [List.getElem_cons_succ] at hhall
                  simpa [heq, hu_head] using hhall
                · rw [List.mem_replicate] at h2; simpa [hu_head, h2.2] using le_of_lt hyM
          have hgoal : insertAtGaps (x :: y :: ys) M (0 :: c₁ :: cs'') =
              x :: (List.replicate c₁ M ++ u) := by
            rw [insertAtGaps_cons, List.replicate_zero, List.nil_append, insertAtGaps_cons]; rfl
          have hlast_eq : (0 :: c₁ :: cs'')[(x :: y :: ys).length]'(by simp [hlen]) =
              (0 :: cs'')[(y :: ys).length]'(by simp [hlen]) := by simp [List.getElem_cons_succ]
          rw [hgoal, validWeakGaps_cons_card x (by simp [hu_ne]), hlast_eq]
          cases c₁ with
          | zero =>
            rw [List.replicate_zero, List.nil_append, ih', validWeakGaps_cons_card x (by simp)]
            simp only [h1_iff]; omega
          | succ k =>
            have hrep := validWeakGaps_replicate_append_card hu_ne
              (by simpa [hu_head] using hyM) (k + 1) (by omega)
            have hgap1 : validWeakGap (x :: y :: ys) 1 := hgaps 1 le_rfl (by simp) (by simp)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hrep.2 x (hw x (List.mem_cons_self ..)))),
              add_zero, hrep.1, ih', validWeakGaps_cons_card x (by simp),
              ite_eq_left_iff.mpr (fun h ↦ absurd hgap1 h)]; omega

/-- BiUnion decomposition of `(insertCopiesSet w M b).filter IsWeaklyFlattenedWeakAscent`
indexed by the trailing multiplicity `j ∈ {0, ..., b}` and `gapComps w.length (validWeakGaps w)
(b - j)`. -/
theorem validInsertCopies_eq_biUnion {w : List ℕ} (hwne : w ≠ []) {M b : ℕ}
    (hw : ∀ x ∈ w, x < M) (hwflat : IsWeaklyFlattenedWeakAscent w) :
    (insertCopiesSet w M b).filter IsWeaklyFlattenedWeakAscent =
      (Finset.range (b + 1)).biUnion fun j ↦
        (gapComps w.length (validWeakGaps w) (b - j)).image
          fun d ↦ insertAtGaps w M (d ++ [j]) := by
  ext w'
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    mem_gapComps_iff, insertCopiesSet_def, Combinatorics.mem_weakCompositions_iff]
  constructor
  · rintro ⟨⟨cs, ⟨hlen, hsum⟩, rfl⟩, hflat⟩
    rw [isWeaklyFlattenedWeakAscent_insertAtGaps_iff hwne hw hlen] at hflat
    obtain ⟨_, hc0, hgaps⟩ := hflat
    let j := cs[w.length]'(by omega); let d := cs.take w.length
    have hj_le : j ≤ b := by rw [← hsum]; exact List.le_sum_of_mem (List.getElem_mem (by omega))
    have hcs_eq : d ++ [j] = cs := by
      apply List.ext_getElem (by simp [d, hlen])
      intro p hp1 _
      by_cases hpl : p < w.length
      · rw [List.getElem_append_left (by simp [d]; omega), List.getElem_take]
      · have hpeq : p = w.length := by simp [d] at hp1; omega
        subst hpeq; rw [List.getElem_append_right (by simp [d])]; simp [d, j, hlen]
    have hd_len : d.length = w.length := by simp [d, hlen]
    have hd_sum : d.sum = b - j := by
      have := congrArg List.sum hcs_eq
      simp only [List.sum_append, List.sum_singleton] at this; omega
    refine ⟨j, by omega, d, ⟨hd_len, hd_sum, fun p hp hpos ↦ ?_⟩,
      congrArg (insertAtGaps w M) hcs_eq⟩
    rw [hd_len] at hp
    have hdp : cs[p]'(by omega) = d[p] := by simp [d]
    rw [← hdp] at hpos
    by_cases hp0 : p = 0
    · subst hp0; omega
    · exact mem_validWeakGaps_iff.mpr ⟨by omega, hp, hgaps p (by omega) hp hpos⟩
  · rintro ⟨j, hj, d, ⟨hd_len, hd_sum, hmem⟩, rfl⟩
    have hlen : (d ++ [j]).length = w.length + 1 := by simp [hd_len]
    have hsum : (d ++ [j]).sum = b := by simp [hd_sum]; omega
    refine ⟨⟨d ++ [j], ⟨hlen, hsum⟩, rfl⟩, ?_⟩
    rw [isWeaklyFlattenedWeakAscent_insertAtGaps_iff hwne hw hlen]
    have hc0 : (d ++ [j])[0]'(by omega) = 0 := by
      have h0_lt : 0 < d.length := by rw [hd_len]; exact List.length_pos_iff.mpr hwne
      rw [List.getElem_append_left h0_lt]; by_contra hne0
      have h0g := hmem 0 h0_lt (Nat.pos_of_ne_zero hne0); rw [mem_validWeakGaps_iff] at h0g; omega
    refine ⟨hwflat, hc0, fun p hp1 hp2 hpos ↦ ?_⟩
    rw [List.getElem_append_left (by omega)] at hpos
    exact (mem_validWeakGaps_iff.mp (hmem p (by omega) hpos)).2.2

end WeakGapInsertion

end Papers.arxiv_2504_06466
