module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12347.PfaffianSimple

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Cancellation of Non-Simple Clow Sequences and Correctness of Rote's Pfaffian DP

This module constructs the characteristic-free, fixed-point-free sign-reversing involution on
non-simple off-diagonal valid alternating clow sequences (Rote 2001 / Mahajan–Subramanya–Vinay
2004), proving:
- `sum_nonsimple_clowSeq_eq_zero`: non-simple valid clow sequences cancel over every commutative
  ring `R` and every alternating matrix `A`.
- `clowPfaffianEven_eq_pfaffianEven` and `clowPfaffian_eq_pfaffian`: Rote's division-free dynamic
  programming algorithm computes the exact canonical Pfaffian `pfaffian A`.
-/

public section

namespace Papers.arxiv_2509_12347

open Finset

/-! ### List decomposition helpers (`splitAt`, `splitBad`, `findColl`, `insertByHead`) -/

/-- Split a list at the first element satisfying predicate `p`. -/
private def splitAt {α : Type*} (p : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | x :: xs =>
    if p x then some ([], x, xs)
    else
      match splitAt p xs with
      | some (a, y, b) => some (x :: a, y, b)
      | none => none

private lemma splitAt_eq_none_iff {α : Type*} (p : α → Bool) :
    ∀ l : List α, splitAt p l = none ↔ ∀ x ∈ l, p x = false
  | [] => by simp [splitAt]
  | x :: xs => by
    dsimp only [splitAt]
    cases hx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp, hx, true_and]
      cases hrec : splitAt p xs with
      | none => exact iff_of_true rfl ((splitAt_eq_none_iff p xs).mp hrec)
      | some val =>
        simp only [reduceCtorEq, false_iff, not_forall]
        have hne : splitAt p xs ≠ none := by rw [hrec]; simp
        have hnot := mt (splitAt_eq_none_iff p xs).mpr hne
        simpa only [not_forall] using hnot
    · simp [hx]

private lemma splitAt_spec {α : Type*} (p : α → Bool) :
    ∀ {l a b : List α} {y : α}, splitAt p l = some (a, y, b) →
      l = a ++ y :: b ∧ p y = true ∧ ∀ x ∈ a, p x = false
  | [], _, _, _, h => by simp [splitAt] at h
  | x :: xs, a, b, y, h => by
    dsimp only [splitAt] at h
    cases hx : p x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : splitAt p xs with
      | none => simp [hrec] at h
      | some val =>
        rcases val with ⟨a', y', b'⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hl, hy, ha⟩ := splitAt_spec p hrec
        refine ⟨by simp [hl], hy, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact ha z hz'
    · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hx, by simp⟩

private lemma splitAt_of_parts {α : Type*} (p : α → Bool) :
    ∀ {a b : List α} {y : α}, (∀ x ∈ a, p x = false) → p y = true →
      splitAt p (a ++ y :: b) = some (a, y, b)
  | [], b, y, _, hy => by simp [splitAt, hy]
  | x :: a, b, y, ha, hy => by
    have hx : p x = false := ha x List.mem_cons_self
    have ha' : ∀ z ∈ a, p z = false := fun z hz => ha z (List.mem_cons_of_mem _ hz)
    simp only [List.cons_append, splitAt, hx, Bool.false_eq_true, ↓reduceIte,
      splitAt_of_parts p ha' hy]

/-- Split a non-simple clow sequence from the right into `pre ++ c :: suf` where `suf` is simple
and `c :: suf` is not simple. -/
private def splitBad {m : ℕ} : List (Clow m) → Option (List (Clow m) × Clow m × List (Clow m))
  | [] => none
  | c :: cs =>
    match splitBad cs with
    | some (pre, b, suf) => some (c :: pre, b, suf)
    | none => if IsSimpleClowSeq (c :: cs) then none else some ([], c, cs)

private lemma splitBad_eq_none_iff {m : ℕ} :
    ∀ cs : List (Clow m), splitBad cs = none ↔ IsSimpleClowSeq cs
  | [] => by simp [splitBad, isSimpleClowSeq_iff]
  | c :: cs => by
    dsimp only [splitBad]
    cases hrec : splitBad cs with
    | none =>
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    | some val =>
      have hnot_cs : ¬ IsSimpleClowSeq cs := by
        intro hs
        rw [(splitBad_eq_none_iff cs).mpr hs] at hrec
        simp at hrec
      have hnot_cons : ¬ IsSimpleClowSeq (c :: cs) := by
        intro hcons
        rw [isSimpleClowSeq_iff, List.flatMap_cons, List.map_append] at hcons
        exact hnot_cs (List.nodup_append.mp hcons).2.1
      exact iff_of_false (by simp) hnot_cons

private lemma splitBad_spec {m : ℕ} :
    ∀ {cs pre suf : List (Clow m)} {b : Clow m}, splitBad cs = some (pre, b, suf) →
      cs = pre ++ b :: suf ∧ IsSimpleClowSeq suf ∧ ¬ IsSimpleClowSeq (b :: suf)
  | [], _, _, _, h => by simp [splitBad] at h
  | c :: cs, pre, suf, b, h => by
    dsimp only [splitBad] at h
    cases hrec : splitBad cs with
    | none =>
      simp only [hrec] at h
      split_ifs at h with hsimp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, (splitBad_eq_none_iff cs).mp hrec, hsimp⟩
    | some val =>
      rcases val with ⟨pre', b', suf'⟩
      simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨hcs, hsuf, hns⟩ := splitBad_spec hrec
      exact ⟨by simp [hcs], hsuf, hns⟩

private lemma splitBad_of_parts {m : ℕ} :
    ∀ (pre : List (Clow m)) {b : Clow m} {suf : List (Clow m)},
      IsSimpleClowSeq suf → ¬ IsSimpleClowSeq (b :: suf) →
        splitBad (pre ++ b :: suf) = some (pre, b, suf)
  | [], b, suf, hsuf, hns => by
    simp only [List.nil_append, splitBad, (splitBad_eq_none_iff suf).mpr hsuf, ite_eq_right hns]
  | c :: pre, b, suf, hsuf, hns => by
    simp only [List.cons_append, splitBad, splitBad_of_parts pre hsuf hns]

/-- Predicate expressing that `pref` has pairwise distinct pair indices and is pair-disjoint from
both `sufPairs` and `seen`. -/
private def NoColl {m : ℕ} (sufPairs seen : List (Fin m)) (pref : List (Fin (2 * m))) : Prop :=
  (pref.map pairIdx).Nodup ∧
  (∀ p ∈ pref.map pairIdx, p ∉ sufPairs) ∧
  (∀ p ∈ pref.map pairIdx, p ∉ seen)

/-- Scan `steps` left-to-right to locate the first vertex `w` whose pair index collides with either
`sufPairs` or an earlier vertex in `seen`. -/
private def findColl {m : ℕ} (sufPairs seen : List (Fin m)) :
    List (Fin (2 * m)) → Option (List (Fin (2 * m)) × Fin (2 * m) × List (Fin (2 * m)))
  | [] => none
  | w :: ws =>
    if pairIdx w ∈ sufPairs ∨ pairIdx w ∈ seen then
      some ([], w, ws)
    else
      match findColl sufPairs (pairIdx w :: seen) ws with
      | some (pref, w', post) => some (w :: pref, w', post)
      | none => none

private lemma findColl_eq_none_iff {m : ℕ} :
    ∀ (sufPairs seen : List (Fin m)) (steps : List (Fin (2 * m))),
      findColl sufPairs seen steps = none ↔ NoColl sufPairs seen steps
  | _, _, [] => by simp [findColl, NoColl]
  | sufPairs, seen, w :: ws => by
    dsimp only [findColl]
    split_ifs with h
    · constructor
      · intro hnone; simp at hnone
      · rintro ⟨_, hsuf, hseen⟩
        rcases h with hs | hs
        · exact absurd hs (hsuf (pairIdx w) (List.mem_map.mpr ⟨w, List.mem_cons_self, rfl⟩))
        · exact absurd hs (hseen (pairIdx w) (List.mem_map.mpr ⟨w, List.mem_cons_self, rfl⟩))
    · push Not at h
      cases hrec : findColl sufPairs (pairIdx w :: seen) ws with
      | none =>
        have hnc := (findColl_eq_none_iff sufPairs (pairIdx w :: seen) ws).mp hrec
        refine iff_of_true rfl ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨fun hmem => hnc.2.2 (pairIdx w) hmem List.mem_cons_self, hnc.1⟩
        · intro p hp
          rw [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact h.1
          · exact hnc.2.1 p hp'
        · intro p hp
          rw [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact h.2
          · exact fun hmem => hnc.2.2 p hp' (List.mem_cons_of_mem _ hmem)
      | some val =>
        refine iff_of_false (by simp) fun hnc => ?_
        have hnc' : NoColl sufPairs (pairIdx w :: seen) ws := by
          simp only [NoColl, List.map_cons, List.nodup_cons] at hnc
          refine ⟨hnc.1.2, fun p hp => hnc.2.1 p (List.mem_cons_of_mem _ hp), fun p hp hmem => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hnc.1.1 hp
          · exact hnc.2.2 p (List.mem_cons_of_mem _ hp) hmem'
        rw [(findColl_eq_none_iff sufPairs (pairIdx w :: seen) ws).mpr hnc'] at hrec
        simp at hrec

private lemma findColl_spec {m : ℕ} :
    ∀ {sufPairs seen : List (Fin m)} {steps pref post : List (Fin (2 * m))} {w : Fin (2 * m)},
      findColl sufPairs seen steps = some (pref, w, post) →
        steps = pref ++ w :: post ∧ NoColl sufPairs seen pref ∧
        (pairIdx w ∈ sufPairs ∨ pairIdx w ∈ seen ∨ pairIdx w ∈ pref.map pairIdx)
  | _, _, [], _, _, _, h => by simp [findColl] at h
  | sufPairs, seen, x :: xs, pref, post, w, h => by
    dsimp only [findColl] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, ⟨by simp, by simp, by simp⟩, hx.imp_right Or.inl⟩
    · push Not at hx
      cases hrec : findColl sufPairs (pairIdx x :: seen) xs with
      | none => simp [hrec] at h
      | some val =>
        rcases val with ⟨pref', w', post'⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hxs, hnc, hcol⟩ := findColl_spec hrec
        refine ⟨by simp [hxs], ⟨?_, ?_, ?_⟩, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨fun hmem => hnc.2.2 (pairIdx x) hmem List.mem_cons_self, hnc.1⟩
        · intro p hp
          rw [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hx.1
          · exact hnc.2.1 p hp'
        · intro p hp
          rw [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hx.2
          · exact fun hmem => hnc.2.2 p hp' (List.mem_cons_of_mem _ hmem)
        · rcases hcol with h1 | h2 | h3
          · exact Or.inl h1
          · rcases List.mem_cons.mp h2 with hxw | hseen
            · exact Or.inr (Or.inr (by simp [hxw]))
            · exact Or.inr (Or.inl hseen)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))

private lemma findColl_of_parts {m : ℕ} :
    ∀ {sufPairs seen : List (Fin m)} (pref : List (Fin (2 * m)))
      {w : Fin (2 * m)} {post : List (Fin (2 * m))},
      NoColl sufPairs seen pref →
      (pairIdx w ∈ sufPairs ∨ pairIdx w ∈ seen ∨ pairIdx w ∈ pref.map pairIdx) →
        findColl sufPairs seen (pref ++ w :: post) = some (pref, w, post)
  | sufPairs, seen, [], w, post, _, hcol => by
    have hcol' : pairIdx w ∈ sufPairs ∨ pairIdx w ∈ seen := by
      rcases hcol with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp at h
    simp [findColl, hcol']
  | sufPairs, seen, x :: pref, w, post, hnc, hcol => by
    have hx_not : ¬ (pairIdx x ∈ sufPairs ∨ pairIdx x ∈ seen) := by
      rintro (h | h)
      · exact hnc.2.1 (pairIdx x) (by simp) h
      · exact hnc.2.2 (pairIdx x) (by simp) h
    have hnc' : NoColl sufPairs (pairIdx x :: seen) pref := by
      simp only [NoColl, List.map_cons, List.nodup_cons] at hnc
      refine ⟨hnc.1.2, fun p hp => hnc.2.1 p (List.mem_cons_of_mem _ hp), fun p hp hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnc.1.1 hp
      · exact hnc.2.2 p (List.mem_cons_of_mem _ hp) hmem'
    have hcol' : pairIdx w ∈ sufPairs ∨ pairIdx w ∈ pairIdx x :: seen ∨
        pairIdx w ∈ pref.map pairIdx := by
      rcases hcol with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · rw [List.map_cons, List.mem_cons] at h
        rcases h with hxw | hmem
        · exact Or.inr (Or.inl (by simp [hxw]))
        · exact Or.inr (Or.inr hmem)
    simp only [List.cons_append, findColl, ite_eq_right hx_not,
      findColl_of_parts pref hnc' hcol']

/-- Insert a clow `d` into a head-sorted list `l` preserving strictly increasing heads. -/
private def insertByHead {m : ℕ} (d : Clow m) : List (Clow m) → List (Clow m)
  | [] => [d]
  | c :: cs => if d.head < c.head then d :: c :: cs else c :: insertByHead d cs

private lemma insertByHead_perm {m : ℕ} (d : Clow m) :
    ∀ l : List (Clow m), (insertByHead d l).Perm (d :: l)
  | [] => List.Perm.refl _
  | c :: cs => by
    dsimp only [insertByHead]
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertByHead_perm d cs).cons c).trans (List.Perm.swap d c cs)

private lemma insertByHead_pairwise {m : ℕ} (d : Clow m) :
    ∀ {l : List (Clow m)}, l.Pairwise (fun c₁ c₂ => c₁.head < c₂.head) →
      (∀ c ∈ l, c.head ≠ d.head) →
        (insertByHead d l).Pairwise (fun c₁ c₂ => c₁.head < c₂.head)
  | [], _, _ => List.pairwise_singleton _ _
  | c :: cs, hpw, hne => by
    rw [List.pairwise_cons] at hpw
    dsimp only [insertByHead]
    split_ifs with hlt
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt
      · exact lt_trans hlt (hpw.1 x hx')
    · rw [List.pairwise_cons]
      have hcd : c.head < d.head :=
        lt_of_le_of_ne (le_of_not_gt hlt) (hne c List.mem_cons_self)
      refine ⟨fun x hx => ?_,
        insertByHead_pairwise d hpw.2 (fun z hz => hne z (List.mem_cons_of_mem _ hz))⟩
      have hx' := (insertByHead_perm d cs).subset hx
      rcases List.mem_cons.mp hx' with rfl | hx''
      · exact hcd
      · exact hpw.1 x hx''

private lemma insertByHead_remove {m : ℕ} (d : Clow m) :
    ∀ {l₁ l₂ : List (Clow m)},
      (l₁ ++ d :: l₂).Pairwise (fun c₁ c₂ => c₁.head < c₂.head) →
        insertByHead d (l₁ ++ l₂) = l₁ ++ d :: l₂
  | [], [], _ => rfl
  | [], c :: l₂, hpw => by
    rw [List.nil_append, List.pairwise_cons] at hpw
    simp only [List.nil_append, insertByHead, ite_eq_left (hpw.1 c List.mem_cons_self)]
  | a :: l₁, l₂, hpw => by
    rw [List.cons_append, List.pairwise_cons] at hpw
    have had : a.head < d.head := hpw.1 d (by simp)
    have hnot : ¬ (d.head < a.head) := not_lt_of_gt had
    simp only [List.cons_append, insertByHead, ite_eq_right hnot, insertByHead_remove d hpw.2]

private lemma insertByHead_split {m : ℕ} (d : Clow m) :
    ∀ (l : List (Clow m)), ∃ l₁ l₂, l = l₁ ++ l₂ ∧ insertByHead d l = l₁ ++ d :: l₂
  | [] => ⟨[], [], rfl, rfl⟩
  | c :: cs => by
    dsimp only [insertByHead]
    split_ifs
    · exact ⟨[], c :: cs, rfl, rfl⟩
    · obtain ⟨l₁, l₂, h1, h2⟩ := insertByHead_split d cs
      exact ⟨c :: l₁, l₂, by simp [h1], by simp [h2]⟩

/-! ### Pairwise and head-order lemmas for valid clow sequences -/

private lemma head_lt_sufPairs {m : ℕ} {pre suf : List (Clow m)} {c : Clow m}
    (hvalid : ValidClowSeq m (pre ++ c :: suf)) :
    ∀ p ∈ (suf.flatMap Clow.verts).map pairIdx, c.head < p := by
  intro p hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.mp hv
  have hpw := (List.pairwise_append.mp hvalid.1).2.1
  have hcd : c.head < d.head := (List.pairwise_cons.mp hpw).1 d hd
  exact lt_of_lt_of_le hcd (d.head_le_pairIdx_of_mem_verts hvd)

private lemma nodup_flatMap_pairIdx_cons_iff {m : ℕ} {c : Clow m} {suf : List (Clow m)}
    (hsuf : IsSimpleClowSeq suf)
    (hhead_lt : ∀ p ∈ (suf.flatMap Clow.verts).map pairIdx, c.head < p) :
    IsSimpleClowSeq (c :: suf) ↔ NoColl ((suf.flatMap Clow.verts).map pairIdx) [] c.steps := by
  rw [isSimpleClowSeq_iff] at hsuf
  rw [isSimpleClowSeq_iff, List.flatMap_cons, List.map_append, Clow.verts_eq_cons, List.map_cons,
    pairIdx_evenVert, List.cons_append, List.nodup_cons, List.nodup_append]
  have hhead_not : c.head ∉ c.steps.map pairIdx ++ (suf.flatMap Clow.verts).map pairIdx := by
    rw [List.mem_append]
    rintro (h1 | h2)
    · obtain ⟨w, hw, hwp⟩ := List.mem_map.mp h1
      exact lt_irrefl _ (hwp ▸ c.head_lt w hw)
    · exact lt_irrefl _ (hhead_lt c.head h2)
  simp only [hhead_not, not_false_eq_true, true_and, hsuf, NoColl, List.not_mem_nil,
    implies_true, and_true]
  constructor
  · rintro ⟨hnd, hdisj⟩
    exact ⟨hnd, fun p hp hmem => hdisj p hp p hmem rfl⟩
  · rintro ⟨hnd, hdisj⟩
    exact ⟨hnd, fun p hp q hq heq => hdisj p hp (heq ▸ hq)⟩

private lemma list_perm_flatMap_verts_map_pairIdx {m : ℕ} {l₁ l₂ : List (Clow m)}
    (hperm : l₁.Perm l₂) :
    ((l₁.flatMap Clow.verts).map pairIdx).Perm ((l₂.flatMap Clow.verts).map pairIdx) :=
  (hperm.flatMap (fun _ _ => List.Perm.refl _)).map pairIdx

private lemma isSimple_of_perm {m : ℕ} {l₁ l₂ : List (Clow m)} (hperm : l₁.Perm l₂) :
    IsSimpleClowSeq l₁ ↔ IsSimpleClowSeq l₂ :=
  (list_perm_flatMap_verts_map_pairIdx hperm).nodup_iff

private lemma sum_len_of_perm {m : ℕ} {l₁ l₂ : List (Clow m)} (hperm : l₁.Perm l₂) :
    (l₁.map Clow.len).sum = (l₂.map Clow.len).sum :=
  (hperm.map Clow.len).sum_eq

private lemma clowSeqWeight_of_perm {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) {l₁ l₂ : List (Clow m)} (hperm : l₁.Perm l₂) :
    clowSeqWeight A l₁ = clowSeqWeight A l₂ :=
  (hperm.map (Clow.weight A)).prod_eq

private lemma pairwise_replace_tail {m : ℕ} {pre suf₁ suf₂ : List (Clow m)} {c c' : Clow m}
    (hpw : (pre ++ c :: suf₁).Pairwise (fun c₁ c₂ => c₁.head < c₂.head))
    (hc : c'.head = c.head)
    (hsuf₂ : suf₂.Pairwise (fun c₁ c₂ => c₁.head < c₂.head))
    (hgt : ∀ d ∈ suf₂, c.head < d.head) :
    (pre ++ c' :: suf₂).Pairwise (fun c₁ c₂ => c₁.head < c₂.head) := by
  rw [List.pairwise_append] at hpw ⊢
  refine ⟨hpw.1, List.pairwise_cons.mpr ⟨fun d hd => hc ▸ hgt d hd, hsuf₂⟩, ?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · rw [hc]; exact hpw.2.2 x hx c List.mem_cons_self
  · exact lt_trans (hpw.2.2 x hx c List.mem_cons_self) (hgt y hy')

/-! ### The 3-case sign-reversing involution (`clowInv`) -/

/-- Compute the minimum pair index of a nonempty list `w :: ds` and construct the canonical clow
obtained by dihedrally orienting `w :: ds` at `evenVert h*`. -/
private def clowOfCycle {m : ℕ} (w : Fin (2 * m)) (ds : List (Fin (2 * m)))
    (hnd : ((w :: ds).map pairIdx).Nodup) : Clow m :=
  let cyc := w :: ds
  let S : Finset (Fin m) := (cyc.map pairIdx).toFinset
  have hSne : S.Nonempty := ⟨pairIdx w, List.mem_toFinset.mpr (by simp [cyc])⟩
  let h := S.min' hSne
  have hh_mem : h ∈ cyc.map pairIdx := List.mem_toFinset.mp (Finset.min'_mem S hSne)
  let oriented := orientAt cyc (evenVert h)
  { head := h
    steps := oriented.tail
    head_lt := fun u hu => by
      obtain ⟨rest, hrot⟩ := orientAt_head (l := cyc) (w := evenVert h) (by simpa using hh_mem)
      have hu' : u ∈ rest := by simpa [oriented, hrot] using hu
      have hperm := orientAt_pairs_perm cyc (evenVert h)
      have hnd_or : (oriented.map pairIdx).Nodup := hperm.nodup_iff.mpr hnd
      have hup_mem : pairIdx u ∈ cyc.map pairIdx :=
        hperm.subset (List.mem_map.mpr ⟨u, by simp [hrot, hu'], rfl⟩)
      have hle : h ≤ pairIdx u := Finset.min'_le S (pairIdx u) (List.mem_toFinset.mpr hup_mem)
      have hne : pairIdx u ≠ h := by
        intro hEq
        simp only [oriented, hrot, List.map_cons, pairIdx_evenVert, List.nodup_cons] at hnd_or
        exact hnd_or.1 (List.mem_map.mpr ⟨u, hu', hEq⟩)
      exact lt_of_le_of_ne hle hne.symm }

private lemma clowOfCycle_head_mem {m : ℕ} (w : Fin (2 * m)) (ds : List (Fin (2 * m)))
    (hnd : ((w :: ds).map pairIdx).Nodup) :
    (clowOfCycle w ds hnd).head ∈ (w :: ds).map pairIdx := by
  dsimp only [clowOfCycle]
  exact List.mem_toFinset.mp (Finset.min'_mem _ _)

private lemma clowOfCycle_verts {m : ℕ} (w : Fin (2 * m)) (ds : List (Fin (2 * m)))
    (hnd : ((w :: ds).map pairIdx).Nodup) :
    (clowOfCycle w ds hnd).verts = orientAt (w :: ds) (evenVert (clowOfCycle w ds hnd).head) := by
  have hh_mem : (clowOfCycle w ds hnd).head ∈ (w :: ds).map pairIdx :=
    clowOfCycle_head_mem w ds hnd
  obtain ⟨rest, hrot⟩ := orientAt_head (l := w :: ds) (w := evenVert (clowOfCycle w ds hnd).head)
    (by simpa using hh_mem)
  change evenVert (clowOfCycle w ds hnd).head ::
    (orientAt (w :: ds) (evenVert (clowOfCycle w ds hnd).head)).tail =
    orientAt (w :: ds) (evenVert (clowOfCycle w ds hnd).head)
  rw [hrot]; rfl

private lemma clowOfCycle_head_eq_of_perm {m : ℕ} (w : Fin (2 * m)) (ds : List (Fin (2 * m)))
    (hnd : ((w :: ds).map pairIdx).Nodup) (d : Clow m)
    (hperm : ((w :: ds).map pairIdx).Perm (d.verts.map pairIdx)) :
    (clowOfCycle w ds hnd).head = d.head := by
  have hmem1 : (clowOfCycle w ds hnd).head ∈ d.verts.map pairIdx :=
    hperm.subset (clowOfCycle_head_mem w ds hnd)
  have hle1 : d.head ≤ (clowOfCycle w ds hnd).head := by
    obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hmem1
    exact hvp ▸ d.head_le_pairIdx_of_mem_verts hv
  have hmem2 : d.head ∈ (w :: ds).map pairIdx :=
    hperm.symm.subset (List.mem_map.mpr ⟨evenVert d.head, d.head_mem_verts, pairIdx_evenVert _⟩)
  have hle2 : (clowOfCycle w ds hnd).head ≤ d.head :=
    Finset.min'_le _ d.head (List.mem_toFinset.mpr hmem2)
  exact le_antisymm hle2 hle1

/-- Case A helper: splice `d ∈ suf` into `c` at `w`. -/
private def stepCaseA {m : ℕ} (pre suf₁ suf₂ : List (Clow m)) (c d : Clow m)
    (pref post : List (Fin (2 * m))) (w : Fin (2 * m))
    (hvalid : ValidClowSeq m (pre ++ c :: (suf₁ ++ d :: suf₂)))
    (hsteps : c.steps = pref ++ w :: post) : List (Clow m) :=
  let oriented := orientAt d.verts w
  let c' : Clow m :=
    { head := c.head
      steps := pref ++ oriented ++ w :: post
      head_lt := fun u hu => by
        simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with (h1 | h2) | (huw | h3)
        · exact c.head_lt u (by rw [hsteps]; simp [h1])
        · have hup : pairIdx u ∈ d.verts.map pairIdx :=
            (orientAt_pairs_perm d.verts w).subset (List.mem_map.mpr ⟨u, h2, rfl⟩)
          exact head_lt_sufPairs hvalid (pairIdx u)
            (List.mem_map.mpr (by
              obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hup
              exact ⟨v, List.mem_flatMap.mpr ⟨d, by simp, hv⟩, hvp⟩))
        · rw [huw]; exact c.head_lt w (by rw [hsteps]; simp)
        · exact c.head_lt u (by rw [hsteps]; simp [h3]) }
  pre ++ c' :: (suf₁ ++ suf₂)

/-- Case B1 helper: extract cycle `w :: ds` from `pref = pref₁ ++ w :: ds` into `suf`. -/
private def stepCaseB1 {m : ℕ} (pre suf : List (Clow m)) (c : Clow m)
    (pref₁ ds post : List (Fin (2 * m))) (w : Fin (2 * m))
    (hsteps : c.steps = (pref₁ ++ w :: ds) ++ w :: post)
    (hnd_cyc : ((w :: ds).map pairIdx).Nodup) : List (Clow m) :=
  let d' := clowOfCycle w ds hnd_cyc
  let c' : Clow m :=
    { head := c.head
      steps := pref₁ ++ w :: post
      head_lt := fun u hu => by
        refine c.head_lt u ?_
        rw [hsteps]
        simp only [List.mem_append, List.mem_cons] at hu ⊢
        rcases hu with h1 | rfl | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h2) }
  pre ++ c' :: insertByHead d' suf

/-- Case B2 helper: reverse-and-mate `mid` between `pairMate w` and `w`. -/
private def stepCaseB2 {m : ℕ} (pre suf : List (Clow m)) (c : Clow m)
    (pref₁ mid post : List (Fin (2 * m))) (w : Fin (2 * m))
    (hsteps : c.steps = (pref₁ ++ pairMate w :: mid) ++ w :: post) : List (Clow m) :=
  let c' : Clow m :=
    { head := c.head
      steps := (pref₁ ++ pairMate w :: mid.reverse.map pairMate) ++ w :: post
      head_lt := fun u hu => by
        simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with (h1 | hupm | h2) | (huw | h3)
        · exact c.head_lt u (by rw [hsteps]; simp [h1])
        · rw [hupm]; exact c.head_lt (pairMate w) (by rw [hsteps]; simp)
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2
          rw [pairIdx_pairMate]
          exact c.head_lt v (by rw [hsteps]; simp [List.mem_reverse.mp hv])
        · rw [huw]; exact c.head_lt w (by rw [hsteps]; simp)
        · exact c.head_lt u (by rw [hsteps]; simp [h3]) }
  pre ++ c' :: suf

/-- Full specification bundle for one step of the alternating-clow involution. -/
private lemma stepCaseA_spec {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A)
    {pre suf₁ suf₂ : List (Clow m)} {c d : Clow m}
    {pref post : List (Fin (2 * m))} {w : Fin (2 * m)}
    (hvalid : ValidClowSeq m (pre ++ c :: (suf₁ ++ d :: suf₂)))
    (hsuf : IsSimpleClowSeq (suf₁ ++ d :: suf₂))
    (hoff : ClowSeqOffDiag (pre ++ c :: (suf₁ ++ d :: suf₂)))
    (hsteps : c.steps = pref ++ w :: post)
    (hnc : NoColl (((suf₁ ++ d :: suf₂).flatMap Clow.verts).map pairIdx) [] pref)
    (hw_in_d : pairIdx w ∈ d.verts.map pairIdx) :
    let cs' := stepCaseA pre suf₁ suf₂ c d pref post w hvalid hsteps
    ValidClowSeq m cs' ∧ ¬ IsSimpleClowSeq cs' ∧ ClowSeqOffDiag cs' ∧
    cs' ≠ pre ++ c :: (suf₁ ++ d :: suf₂) ∧
    clowSeqWeight A cs' = -clowSeqWeight A (pre ++ c :: (suf₁ ++ d :: suf₂)) ∧
    ∃ c' : Clow m, cs' = pre ++ c' :: (suf₁ ++ suf₂) ∧
      IsSimpleClowSeq (suf₁ ++ suf₂) ∧ ¬ IsSimpleClowSeq (c' :: (suf₁ ++ suf₂)) ∧
      findColl (((suf₁ ++ suf₂).flatMap Clow.verts).map pairIdx) [] c'.steps =
        some (pref ++ orientAt d.verts w, w, post) ∧
      w ∈ pref ++ orientAt d.verts w ∧
      splitAt (fun u => decide (u = w)) (pref ++ orientAt d.verts w) =
        some (pref, w, (orientAt d.verts w).tail) := by
  intro cs'
  set suf := suf₁ ++ d :: suf₂
  set suf' := suf₁ ++ suf₂
  set oriented := orientAt d.verts w
  obtain ⟨ds, hor⟩ := orientAt_head hw_in_d
  have htail : oriented.tail = ds := by simp [oriented, hor]
  have hperm_d : (oriented.map pairIdx).Perm (d.verts.map pairIdx) := orientAt_pairs_perm d.verts w
  have hlen_or : oriented.length = d.len := orientAt_length d.verts w
  have hperm_suf : suf.Perm (d :: suf') := List.perm_middle
  have hsuf_nodup_split :
      (d.verts.map pairIdx).Nodup ∧
      ((suf'.flatMap Clow.verts).map pairIdx).Nodup ∧
      ∀ p ∈ d.verts.map pairIdx, p ∉ (suf'.flatMap Clow.verts).map pairIdx := by
    have hs' := (isSimple_of_perm hperm_suf).mp hsuf
    rw [isSimpleClowSeq_iff, List.flatMap_cons, List.map_append, List.nodup_append] at hs'
    exact ⟨hs'.1, hs'.2.1, fun p hp hm => hs'.2.2 p hp p hm rfl⟩
  have hsuf'_simp : IsSimpleClowSeq suf' := hsuf_nodup_split.2.1
  -- Extract `c'` from `stepCaseA`
  set c' : Clow m :=
    { head := c.head
      steps := pref ++ oriented ++ w :: post
      head_lt := fun u hu => by
        simp only [List.mem_append, List.mem_cons] at hu
        rcases hu with (h1 | h2) | (huw | h3)
        · exact c.head_lt u (by rw [hsteps]; simp [h1])
        · have hup : pairIdx u ∈ d.verts.map pairIdx :=
            hperm_d.subset (List.mem_map.mpr ⟨u, h2, rfl⟩)
          exact head_lt_sufPairs hvalid (pairIdx u)
            (List.mem_map.mpr (by
              obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hup
              exact ⟨v, List.mem_flatMap.mpr ⟨d, by simp [suf], hv⟩, hvp⟩))
        · rw [huw]; exact c.head_lt w (by rw [hsteps]; simp)
        · exact c.head_lt u (by rw [hsteps]; simp [h3]) }
  have hcs'_eq : cs' = pre ++ c' :: suf' := rfl
  have hvalid' : ValidClowSeq m cs' := by
    refine ⟨?_, ?_⟩
    · have hpw_suf : suf.Pairwise (fun c₁ c₂ => c₁.head < c₂.head) :=
        (List.pairwise_cons.mp (List.pairwise_append.mp hvalid.1).2.1).2
      have hpw_suf' : suf'.Pairwise (fun c₁ c₂ => c₁.head < c₂.head) :=
        hpw_suf.sublist
          (List.Sublist.append (List.Sublist.refl suf₁) (List.sublist_cons_self d suf₂))
      have hgt : ∀ e ∈ suf', c.head < e.head := fun e he =>
        (List.pairwise_cons.mp (List.pairwise_append.mp hvalid.1).2.1).1 e
          (hperm_suf.symm.subset (List.mem_cons_of_mem _ he))
      exact pairwise_replace_tail hvalid.1 rfl hpw_suf' hgt
    · have hsum_suf : (suf.map Clow.len).sum = d.len + (suf'.map Clow.len).sum :=
        sum_len_of_perm hperm_suf
      have hlen_c' : c'.len = c.len + d.len := by
        simp only [Clow.len_eq_succ, c', hsteps, List.length_append, List.length_cons, hlen_or]
        omega
      have hsum_orig := hvalid.2
      rw [hcs'_eq]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsum_orig ⊢
      have hsum_suf' : (suf₁.map Clow.len).sum + (d.len + (suf₂.map Clow.len).sum) =
          d.len + ((suf₁.map Clow.len).sum + (suf₂.map Clow.len).sum) := by omega
      omega
  have hns_c' : ¬ IsSimpleClowSeq (c' :: suf') := by
    intro hs
    rw [isSimpleClowSeq_iff, List.flatMap_cons, List.map_append, Clow.verts_eq_cons,
      List.map_cons] at hs
    have hnd_steps : (c'.steps.map pairIdx).Nodup :=
      (List.nodup_cons.mp (List.nodup_append.mp hs).1).2
    have hsteps' : c'.steps = pref ++ (w :: ds) ++ (w :: post) := by simp [c', oriented, hor]
    rw [hsteps', List.map_append, List.map_append, List.map_cons, List.map_cons,
      List.nodup_append] at hnd_steps
    exact hnd_steps.2.2 (pairIdx w) (by simp) (pairIdx w) (by simp) rfl
  have hns' : ¬ IsSimpleClowSeq cs' := by
    intro hs
    rw [hcs'_eq, isSimpleClowSeq_iff, List.flatMap_append, List.map_append] at hs
    exact hns_c' (List.nodup_append.mp hs).2.1
  have hc_off : c.OffDiag := hoff c (by simp)
  have hd_off : d.OffDiag := hoff d (by simp [suf])
  have hc_off_parts :
      WalkOffDiag (oddVert c.head) pref w ∧
      WalkOffDiag (pairMate w) post (evenVert c.head) := by
    rw [Clow.offDiag_iff, hsteps, walkOffDiag_append] at hc_off
    exact hc_off
  have hd_off_or : WalkOffDiag (pairMate w) ds w := by
    have h1 : CycleOffDiag oriented :=
      (cycleOffDiag_orientAt d.verts w).mpr ((Clow.offDiag_iff_cycleOffDiag d).mp hd_off)
    simpa [oriented, hor, cycleOffDiag_cons] using h1
  have hoff' : ClowSeqOffDiag cs' := by
    intro e he
    rw [hcs'_eq, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    · exact hoff e (by simp [he])
    · rw [Clow.offDiag_iff]
      have hst : c'.steps = pref ++ w :: (ds ++ w :: post) := by simp [c', oriented, hor]
      rw [hst, walkOffDiag_append, walkOffDiag_append]
      exact ⟨hc_off_parts.1, hd_off_or, hc_off_parts.2⟩
    · exact hoff e (by
        have : e ∈ suf := hperm_suf.symm.subset (List.mem_cons_of_mem _ he)
        simp [this])
  have hne : cs' ≠ pre ++ c :: suf := by
    intro hEq
    have hlen := congrArg List.length hEq
    simp only [hcs'_eq, suf', suf, List.length_append, List.length_cons] at hlen
    omega
  have hwt : clowSeqWeight A cs' = -clowSeqWeight A (pre ++ c :: suf) := by
    have hwt_c' : c'.weight A = -(c.weight A * d.weight A) := by
      rw [Clow.weight_eq_neg_walkWeight, Clow.weight_eq_neg_walkWeight,
        Clow.weight_eq_neg_cycleWeight]
      have hst : c'.steps = pref ++ w :: (ds ++ w :: post) := by simp [c', oriented, hor]
      rw [hst, walkWeight_append, walkWeight_append, hsteps, walkWeight_append]
      have hcyc : cycleWeight A d.verts = pairSign R w * walkWeight A (pairMate w) ds w := by
        rw [← cycleWeight_orientAt hA d.verts w]
        simp [hor, cycleWeight_cons]
      rw [hcyc]
      ring
    rw [hcs'_eq, clowSeqWeight_append A pre (c' :: suf'), clowSeqWeight_cons A c' suf',
      clowSeqWeight_append A pre (c :: suf), clowSeqWeight_cons A c suf,
      clowSeqWeight_of_perm A hperm_suf, clowSeqWeight_cons A d suf', hwt_c']
    ring
  -- Show `findColl` on `c'` lands at `(pref ++ oriented, w, post)`
  have hnc_new : NoColl ((suf'.flatMap Clow.verts).map pairIdx) [] (pref ++ oriented) := by
    have hpref_disj_d : ∀ p ∈ pref.map pairIdx, p ∉ d.verts.map pairIdx := fun p hp hmd =>
      hnc.2.1 p hp (List.mem_map.mpr (by
        obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hmd
        exact ⟨v, List.mem_flatMap.mpr ⟨d, by simp [suf], hv⟩, hvp⟩))
    have hpref_disj_suf' : ∀ p ∈ pref.map pairIdx, p ∉ (suf'.flatMap Clow.verts).map pairIdx :=
      fun p hp hms =>
        hnc.2.1 p hp ((list_perm_flatMap_verts_map_pairIdx hperm_suf).symm.subset
          (by rw [List.flatMap_cons, List.map_append]; exact List.mem_append_right _ hms))
    refine ⟨?_, ?_, by simp⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnc.1, hperm_d.nodup_iff.mpr hsuf_nodup_split.1, fun p hp q hq heq => ?_⟩
      exact hpref_disj_d p hp (hperm_d.subset (heq ▸ hq))
    · intro p hp
      rw [List.map_append, List.mem_append] at hp
      rcases hp with hp | hp
      · exact hpref_disj_suf' p hp
      · exact hsuf_nodup_split.2.2 p (hperm_d.subset hp)
  have hw_not_pref : ∀ u ∈ pref, decide (u = w) = false := by
    intro u hu
    simp only [decide_eq_false_iff_not]
    intro huw
    rw [huw] at hu
    exact hnc.2.1 (pairIdx w) (List.mem_map.mpr ⟨w, hu, rfl⟩)
      (List.mem_map.mpr (by
        obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hw_in_d
        exact ⟨v, List.mem_flatMap.mpr ⟨d, by simp [suf], hv⟩, hvp⟩))
  have hfc_new : findColl ((suf'.flatMap Clow.verts).map pairIdx) [] c'.steps =
      some (pref ++ oriented, w, post) := by
    refine findColl_of_parts (pref ++ oriented) hnc_new ?_
    exact Or.inr (Or.inr
      (List.mem_map.mpr ⟨w, List.mem_append_right _ (by simp [oriented, hor]), rfl⟩))
  have hsplit_w : splitAt (fun u => decide (u = w)) (pref ++ oriented) =
      some (pref, w, oriented.tail) := by
    rw [htail]
    simpa [oriented, hor] using splitAt_of_parts (fun u => decide (u = w)) hw_not_pref (by simp)
  exact ⟨hvalid', hns', hoff', hne, hwt, c', hcs'_eq, hsuf'_simp, hns_c', hfc_new,
    List.mem_append_right _ (by simp [oriented, hor]), hsplit_w⟩

/-- Full specification bundle for Case B1. -/
private lemma stepCaseB1_spec {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A)
    {pre suf : List (Clow m)} {c : Clow m}
    {pref₁ ds post : List (Fin (2 * m))} {w : Fin (2 * m)}
    (hvalid : ValidClowSeq m (pre ++ c :: suf))
    (hsuf : IsSimpleClowSeq suf)
    (hoff : ClowSeqOffDiag (pre ++ c :: suf))
    (hsteps : c.steps = (pref₁ ++ w :: ds) ++ w :: post)
    (hnc : NoColl ((suf.flatMap Clow.verts).map pairIdx) [] (pref₁ ++ w :: ds))
    (hnd_cyc : ((w :: ds).map pairIdx).Nodup) :
    let cs' := stepCaseB1 pre suf c pref₁ ds post w hsteps hnd_cyc
    let d' := clowOfCycle w ds hnd_cyc
    ValidClowSeq m cs' ∧ ¬ IsSimpleClowSeq cs' ∧ ClowSeqOffDiag cs' ∧
    cs' ≠ pre ++ c :: suf ∧
    clowSeqWeight A cs' = -clowSeqWeight A (pre ++ c :: suf) ∧
    ∃ c' : Clow m, cs' = pre ++ c' :: insertByHead d' suf ∧
      IsSimpleClowSeq (insertByHead d' suf) ∧ ¬ IsSimpleClowSeq (c' :: insertByHead d' suf) ∧
      findColl (((insertByHead d' suf).flatMap Clow.verts).map pairIdx) [] c'.steps =
        some (pref₁, w, post) ∧
      pairIdx w ∈ ((insertByHead d' suf).flatMap Clow.verts).map pairIdx ∧
      ∃ suf₁ suf₂, suf = suf₁ ++ suf₂ ∧ insertByHead d' suf = suf₁ ++ d' :: suf₂ ∧
        splitAt (fun e : Clow m => decide (pairIdx w ∈ e.verts.map pairIdx))
          (insertByHead d' suf) = some (suf₁, d', suf₂) := by
  intro cs' d'
  set suf' := insertByHead d' suf
  have hperm_suf' : suf'.Perm (d' :: suf) := insertByHead_perm d' suf
  have hd'_verts : d'.verts = orientAt (w :: ds) (evenVert d'.head) :=
    clowOfCycle_verts w ds hnd_cyc
  have hd'_perm : (d'.verts.map pairIdx).Perm ((w :: ds).map pairIdx) := by
    rw [hd'_verts]; exact orientAt_pairs_perm (w :: ds) (evenVert d'.head)
  have hd'_len : d'.len = (w :: ds).length := by
    change d'.verts.length = _; rw [hd'_verts, orientAt_length]
  have hd'_head_in_cyc : d'.head ∈ (w :: ds).map pairIdx := clowOfCycle_head_mem w ds hnd_cyc
  have hd'_head_not_suf : ∀ e ∈ suf, e.head ≠ d'.head := by
    intro e he hEq
    have hmem_suf : d'.head ∈ (suf.flatMap Clow.verts).map pairIdx :=
      List.mem_map.mpr ⟨evenVert e.head, List.mem_flatMap.mpr ⟨e, he, e.head_mem_verts⟩,
        by simp [hEq]⟩
    have hmem_pref : d'.head ∈ (pref₁ ++ w :: ds).map pairIdx := by
      rw [List.map_append]; exact List.mem_append_right _ hd'_head_in_cyc
    exact hnc.2.1 d'.head hmem_pref hmem_suf
  have hch_lt_d' : c.head < d'.head := by
    obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hd'_head_in_cyc
    rw [← hvp]
    refine c.head_lt v ?_
    rw [hsteps]
    rcases List.mem_cons.mp hv with rfl | hv'
    · simp
    · simp [hv']
  set c' : Clow m :=
    { head := c.head
      steps := pref₁ ++ w :: post
      head_lt := fun u hu => by
        refine c.head_lt u ?_
        rw [hsteps]
        simp only [List.mem_append, List.mem_cons] at hu ⊢
        rcases hu with h1 | rfl | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h2) }
  have hcs'_eq : cs' = pre ++ c' :: suf' := rfl
  have hvalid' : ValidClowSeq m cs' := by
    refine ⟨?_, ?_⟩
    · have hpw_suf : suf.Pairwise (fun c₁ c₂ => c₁.head < c₂.head) :=
        (List.pairwise_cons.mp (List.pairwise_append.mp hvalid.1).2.1).2
      have hpw_suf' : suf'.Pairwise (fun c₁ c₂ => c₁.head < c₂.head) :=
        insertByHead_pairwise d' hpw_suf hd'_head_not_suf
      have hgt : ∀ e ∈ suf', c.head < e.head := by
        intro e he
        rcases List.mem_cons.mp (hperm_suf'.subset he) with rfl | he'
        · exact hch_lt_d'
        · exact (List.pairwise_cons.mp (List.pairwise_append.mp hvalid.1).2.1).1 e he'
      exact pairwise_replace_tail hvalid.1 rfl hpw_suf' hgt
    · have hsum_suf' : (suf'.map Clow.len).sum = d'.len + (suf.map Clow.len).sum :=
        sum_len_of_perm hperm_suf'
      have hlen_c : c.len = c'.len + d'.len := by
        rw [hd'_len]
        simp only [Clow.len_eq_succ, c', hsteps, List.length_append, List.length_cons]
        omega
      have hsum_orig := hvalid.2
      rw [hcs'_eq]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsum_orig ⊢
      omega
  have hcyc_disj_suf : ∀ p ∈ (w :: ds).map pairIdx, p ∉ (suf.flatMap Clow.verts).map pairIdx :=
    fun p hp => hnc.2.1 p (by rw [List.map_append]; exact List.mem_append_right _ hp)
  have hsuf'_simp : IsSimpleClowSeq suf' := by
    rw [isSimple_of_perm hperm_suf', isSimpleClowSeq_iff, List.flatMap_cons, List.map_append,
      List.nodup_append]
    exact ⟨hd'_perm.nodup_iff.mpr hnd_cyc, hsuf,
      fun p hp q hq heq => hcyc_disj_suf p (hd'_perm.subset hp) (heq ▸ hq)⟩
  have hw_in_d' : pairIdx w ∈ d'.verts.map pairIdx :=
    hd'_perm.symm.subset (List.mem_map.mpr ⟨w, List.mem_cons_self, rfl⟩)
  have hw_in_suf' : pairIdx w ∈ (suf'.flatMap Clow.verts).map pairIdx :=
    (list_perm_flatMap_verts_map_pairIdx hperm_suf').symm.subset
      (by rw [List.flatMap_cons, List.map_append]; exact List.mem_append_left _ hw_in_d')
  have hns_c' : ¬ IsSimpleClowSeq (c' :: suf') := by
    intro hs
    rw [isSimpleClowSeq_iff, List.flatMap_cons, List.map_append, List.nodup_append] at hs
    exact hs.2.2 (pairIdx w)
      (List.mem_map.mpr ⟨w, by simp [Clow.verts_eq_cons, c'], rfl⟩)
      (pairIdx w) hw_in_suf' rfl
  have hns' : ¬ IsSimpleClowSeq cs' := by
    intro hs
    rw [hcs'_eq, isSimpleClowSeq_iff, List.flatMap_append, List.map_append] at hs
    exact hns_c' (List.nodup_append.mp hs).2.1
  have hc_off : c.OffDiag := hoff c (by simp)
  have hc_off_parts :
      WalkOffDiag (oddVert c.head) pref₁ w ∧
      WalkOffDiag (pairMate w) ds w ∧
      WalkOffDiag (pairMate w) post (evenVert c.head) := by
    rw [Clow.offDiag_iff, hsteps, List.append_assoc, List.cons_append, walkOffDiag_append,
      walkOffDiag_append] at hc_off
    exact ⟨hc_off.1, hc_off.2.1, hc_off.2.2⟩
  have hd'_off : d'.OffDiag := by
    rw [Clow.offDiag_iff_cycleOffDiag, hd'_verts, cycleOffDiag_orientAt]
    exact hc_off_parts.2.1
  have hoff' : ClowSeqOffDiag cs' := by
    intro e he
    rw [hcs'_eq, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    · exact hoff e (by simp [he])
    · rw [Clow.offDiag_iff]
      change WalkOffDiag (oddVert c.head) (pref₁ ++ w :: post) (evenVert c.head)
      rw [walkOffDiag_append]
      exact ⟨hc_off_parts.1, hc_off_parts.2.2⟩
    · rcases List.mem_cons.mp (hperm_suf'.subset he) with rfl | he'
      · exact hd'_off
      · exact hoff e (by simp [he'])
  have hne : cs' ≠ pre ++ c :: suf := by
    intro hEq
    have hlen := congrArg List.length hEq
    have hlen_suf' : suf'.length = suf.length + 1 := by
      simpa using hperm_suf'.length_eq
    simp only [hcs'_eq, List.length_append, List.length_cons, hlen_suf'] at hlen
    omega
  have hwt : clowSeqWeight A cs' = -clowSeqWeight A (pre ++ c :: suf) := by
    have hwt_c : c.weight A = -(c'.weight A * d'.weight A) := by
      rw [Clow.weight_eq_neg_walkWeight, Clow.weight_eq_neg_walkWeight,
        Clow.weight_eq_neg_cycleWeight]
      rw [hsteps, List.append_assoc, List.cons_append, walkWeight_append, walkWeight_append]
      change -(walkWeight A (oddVert c.head) pref₁ w * pairSign R w *
        (walkWeight A (pairMate w) ds w * pairSign R w *
          walkWeight A (pairMate w) post (evenVert c.head))) =
        -(-walkWeight A (oddVert c.head) (pref₁ ++ w :: post) (evenVert c.head) *
          -cycleWeight A d'.verts)
      rw [walkWeight_append, hd'_verts, cycleWeight_orientAt hA]
      simp only [cycleWeight_cons]
      ring
    rw [hcs'_eq, clowSeqWeight_append, clowSeqWeight_cons, clowSeqWeight_of_perm A hperm_suf',
      clowSeqWeight_cons, clowSeqWeight_append, clowSeqWeight_cons, hwt_c]
    ring
  -- Check `findColl` on `c'` lands at `(pref₁, w, post)` in Case A
  have hpref₁_parts : (pref₁.map pairIdx).Nodup ∧
      ∀ p ∈ pref₁.map pairIdx, p ∉ (w :: ds).map pairIdx := by
    have h := hnc.1
    rw [List.map_append, List.nodup_append] at h
    exact ⟨h.1, fun p hp hm => h.2.2 p hp p hm rfl⟩
  have hnc_new : NoColl ((suf'.flatMap Clow.verts).map pairIdx) [] pref₁ := by
    refine ⟨hpref₁_parts.1, fun p hp hmem => ?_, by simp⟩
    have hmem' := (list_perm_flatMap_verts_map_pairIdx hperm_suf').subset hmem
    rw [List.flatMap_cons, List.map_append, List.mem_append] at hmem'
    rcases hmem' with hm1 | hm2
    · exact hpref₁_parts.2 p hp (hd'_perm.subset hm1)
    · exact hnc.2.1 p (by rw [List.map_append]; exact List.mem_append_left _ hp) hm2
  have hfc_new : findColl ((suf'.flatMap Clow.verts).map pairIdx) [] c'.steps =
      some (pref₁, w, post) :=
    findColl_of_parts pref₁ hnc_new (Or.inl hw_in_suf')
  obtain ⟨suf₁, suf₂, hsuf_eq, hsuf'_eq⟩ := insertByHead_split d' suf
  have hsplit_d' : splitAt (fun e : Clow m => decide (pairIdx w ∈ e.verts.map pairIdx)) suf' =
      some (suf₁, d', suf₂) := by
    change splitAt _ (insertByHead d' suf) = _
    rw [hsuf'_eq]
    refine splitAt_of_parts _ (fun e he => ?_) (by simp [hw_in_d'])
    simp only [decide_eq_false_iff_not]
    intro hmem
    have hmem_suf : pairIdx w ∈ (suf.flatMap Clow.verts).map pairIdx := by
      obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨v, List.mem_flatMap.mpr ⟨e, by rw [hsuf_eq]; simp [he], hv⟩, hvp⟩
    exact hcyc_disj_suf (pairIdx w) (by simp) hmem_suf
  exact ⟨hvalid', hns', hoff', hne, hwt, c', hcs'_eq, hsuf'_simp, hns_c', hfc_new, hw_in_suf',
    suf₁, suf₂, hsuf_eq, hsuf'_eq, hsplit_d'⟩

/-- Full specification bundle for Case B2. -/
private lemma stepCaseB2_spec {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A)
    {pre suf : List (Clow m)} {c : Clow m}
    {pref₁ mid post : List (Fin (2 * m))} {w : Fin (2 * m)}
    (hvalid : ValidClowSeq m (pre ++ c :: suf))
    (hoff : ClowSeqOffDiag (pre ++ c :: suf))
    (hsteps : c.steps = (pref₁ ++ pairMate w :: mid) ++ w :: post)
    (hnc : NoColl ((suf.flatMap Clow.verts).map pairIdx) [] (pref₁ ++ pairMate w :: mid)) :
    let cs' := stepCaseB2 pre suf c pref₁ mid post w hsteps
    ValidClowSeq m cs' ∧ ¬ IsSimpleClowSeq cs' ∧ ClowSeqOffDiag cs' ∧
    cs' ≠ pre ++ c :: suf ∧
    clowSeqWeight A cs' = -clowSeqWeight A (pre ++ c :: suf) ∧
    ∃ c' : Clow m, cs' = pre ++ c' :: suf ∧ ¬ IsSimpleClowSeq (c' :: suf) ∧
      findColl ((suf.flatMap Clow.verts).map pairIdx) [] c'.steps =
        some (pref₁ ++ pairMate w :: mid.reverse.map pairMate, w, post) ∧
      pairIdx w ∉ (suf.flatMap Clow.verts).map pairIdx ∧
      w ∉ pref₁ ++ pairMate w :: mid.reverse.map pairMate ∧
      splitAt (fun u => decide (u = pairMate w))
        (pref₁ ++ pairMate w :: mid.reverse.map pairMate) =
        some (pref₁, pairMate w, mid.reverse.map pairMate) := by
  intro cs'
  set mid' := mid.reverse.map pairMate
  set pref' := pref₁ ++ pairMate w :: mid'
  set c' : Clow m :=
    { head := c.head
      steps := pref' ++ w :: post
      head_lt := fun u hu => by
        simp only [pref', mid', List.mem_append, List.mem_cons] at hu
        rcases hu with (h1 | hupm | h2) | (huw | h3)
        · exact c.head_lt u (by rw [hsteps]; simp [h1])
        · rw [hupm]; exact c.head_lt (pairMate w) (by rw [hsteps]; simp)
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2
          rw [pairIdx_pairMate]
          exact c.head_lt v (by rw [hsteps]; simp [List.mem_reverse.mp hv])
        · rw [huw]; exact c.head_lt w (by rw [hsteps]; simp)
        · exact c.head_lt u (by rw [hsteps]; simp [h3]) }
  have hcs'_eq : cs' = pre ++ c' :: suf := rfl
  have hperm_mid : (mid'.map pairIdx).Perm (mid.map pairIdx) := by
    dsimp only [mid']
    rw [List.map_map, show pairIdx ∘ pairMate = pairIdx from funext pairIdx_pairMate,
      List.map_reverse]
    exact List.reverse_perm _
  have hperm_pref : (pref'.map pairIdx).Perm ((pref₁ ++ pairMate w :: mid).map pairIdx) := by
    simp only [pref', List.map_append, List.map_cons]
    exact List.Perm.append_left _ (hperm_mid.cons _)
  have hvalid' : ValidClowSeq m cs' := by
    refine ⟨?_, ?_⟩
    · have hpw_suf : suf.Pairwise (fun c₁ c₂ => c₁.head < c₂.head) :=
        (List.pairwise_cons.mp (List.pairwise_append.mp hvalid.1).2.1).2
      have hgt : ∀ e ∈ suf, c.head < e.head :=
        (List.pairwise_cons.mp (List.pairwise_append.mp hvalid.1).2.1).1
      exact pairwise_replace_tail hvalid.1 rfl hpw_suf hgt
    · have hlen_c' : c'.len = c.len := by
        simp [Clow.len_eq_succ, c', pref', mid', hsteps]
      have hsum_orig := hvalid.2
      rw [hcs'_eq]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsum_orig ⊢
      omega
  have hns_c' : ¬ IsSimpleClowSeq (c' :: suf) := by
    intro hs
    rw [isSimpleClowSeq_iff, List.flatMap_cons, List.map_append, Clow.verts_eq_cons,
      List.map_cons] at hs
    have hnd_steps : (c'.steps.map pairIdx).Nodup :=
      (List.nodup_cons.mp (List.nodup_append.mp hs).1).2
    rw [show c'.steps = pref' ++ w :: post from rfl, List.map_append, List.map_cons,
      List.nodup_append] at hnd_steps
    exact hnd_steps.2.2 (pairIdx w)
      (List.mem_map.mpr ⟨pairMate w, by simp [pref'], pairIdx_pairMate w⟩)
      (pairIdx w) List.mem_cons_self rfl
  have hns' : ¬ IsSimpleClowSeq cs' := by
    intro hs
    rw [hcs'_eq, isSimpleClowSeq_iff, List.flatMap_append, List.map_append] at hs
    exact hns_c' (List.nodup_append.mp hs).2.1
  have hc_off : c.OffDiag := hoff c (by simp)
  have hc_off_parts :
      WalkOffDiag (oddVert c.head) pref₁ (pairMate w) ∧
      WalkOffDiag w mid w ∧
      WalkOffDiag (pairMate w) post (evenVert c.head) := by
    rw [Clow.offDiag_iff, hsteps, List.append_assoc, List.cons_append, walkOffDiag_append,
      pairMate_pairMate, walkOffDiag_append] at hc_off
    exact ⟨hc_off.1, hc_off.2.1, hc_off.2.2⟩
  have hoff' : ClowSeqOffDiag cs' := by
    intro e he
    rw [hcs'_eq, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    · exact hoff e (by simp [he])
    · rw [Clow.offDiag_iff]
      change WalkOffDiag (oddVert c.head)
        ((pref₁ ++ pairMate w :: mid') ++ w :: post) (evenVert c.head)
      rw [List.append_assoc, List.cons_append, walkOffDiag_append, pairMate_pairMate,
        walkOffDiag_append]
      exact ⟨hc_off_parts.1, (walkOffDiag_reverse w w mid).mpr hc_off_parts.2.1, hc_off_parts.2.2⟩
    · exact hoff e (by simp [he])
  have hne : cs' ≠ pre ++ c :: suf := by
    intro hEq
    have hc_eq : c' = c := by
      have h1 := List.append_cancel_left hEq
      exact (List.cons.inj h1).1
    have hst_eq : c'.steps = c.steps := congrArg Clow.steps hc_eq
    rw [hsteps] at hst_eq
    change (pref₁ ++ pairMate w :: mid') ++ w :: post =
      (pref₁ ++ pairMate w :: mid) ++ w :: post at hst_eq
    have hpref_eq := List.append_cancel_right hst_eq
    have hmid_eq : mid' = mid := (List.cons.inj (List.append_cancel_left hpref_eq)).2
    exact reverse_map_pairMate_ne_of_walkOffDiag mid.length w mid le_rfl hc_off_parts.2.1 hmid_eq
  have hwt : clowSeqWeight A cs' = -clowSeqWeight A (pre ++ c :: suf) := by
    have hwt_c' : c'.weight A = -c.weight A := by
      rw [Clow.weight_eq_neg_walkWeight, Clow.weight_eq_neg_walkWeight, hsteps]
      change -walkWeight A (oddVert c.head)
        ((pref₁ ++ pairMate w :: mid') ++ w :: post) (evenVert c.head) =
        -(-walkWeight A (oddVert c.head)
          ((pref₁ ++ pairMate w :: mid) ++ w :: post) (evenVert c.head))
      rw [List.append_assoc, List.cons_append, List.append_assoc, List.cons_append,
        walkWeight_append, walkWeight_append, pairMate_pairMate,
        walkWeight_append, walkWeight_append, pairMate_pairMate,
        walkWeight_reverse hA w w mid]
      ring
    rw [hcs'_eq, clowSeqWeight_append, clowSeqWeight_cons, clowSeqWeight_append,
      clowSeqWeight_cons, hwt_c']
    ring
  have hnc_new : NoColl ((suf.flatMap Clow.verts).map pairIdx) [] pref' :=
    ⟨hperm_pref.nodup_iff.mpr hnc.1, fun p hp => hnc.2.1 p (hperm_pref.subset hp), by simp⟩
  have hw_not_suf : pairIdx w ∉ (suf.flatMap Clow.verts).map pairIdx :=
    hnc.2.1 (pairIdx w) (List.mem_map.mpr ⟨pairMate w, by simp, pairIdx_pairMate w⟩)
  have hfc_new : findColl ((suf.flatMap Clow.verts).map pairIdx) [] c'.steps =
      some (pref', w, post) :=
    findColl_of_parts pref' hnc_new
      (Or.inr (Or.inr (List.mem_map.mpr ⟨pairMate w, by simp [pref'], pairIdx_pairMate w⟩)))
  have hw_not_pref' : w ∉ pref' := by
    intro hmem
    have hnd := hnc_new.1
    rw [show pref' = pref₁ ++ pairMate w :: mid' from rfl, List.map_append, List.map_cons,
      pairIdx_pairMate, List.nodup_append, List.nodup_cons] at hnd
    simp only [pref', List.mem_append, List.mem_cons] at hmem
    rcases hmem with h1 | h2 | h3
    · exact hnd.2.2 (pairIdx w) (List.mem_map.mpr ⟨w, h1, rfl⟩) (pairIdx w) List.mem_cons_self rfl
    · exact pairMate_ne w h2.symm
    · exact hnd.2.1.1 (List.mem_map.mpr ⟨w, h3, rfl⟩)
  have hpm_not_pref₁ : ∀ u ∈ pref₁, decide (u = pairMate w) = false := by
    intro u hu
    simp only [decide_eq_false_iff_not]
    rintro rfl
    have hnd := hnc.1
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    exact hnd.2.2 (pairIdx (pairMate w)) (List.mem_map.mpr ⟨pairMate w, hu, rfl⟩)
      (pairIdx (pairMate w)) List.mem_cons_self rfl
  have hsplit_pm : splitAt (fun u => decide (u = pairMate w)) pref' =
      some (pref₁, pairMate w, mid') :=
    splitAt_of_parts (fun u => decide (u = pairMate w)) hpm_not_pref₁ (by simp)
  exact ⟨hvalid', hns', hoff', hne, hwt, c', hcs'_eq, hns_c', hfc_new, hw_not_suf,
    hw_not_pref', hsplit_pm⟩

/-- Branch dispatcher for `clowInv` once the bad clow and first collision are isolated. -/
private def clowInvBranch {m : ℕ} (pre suf : List (Clow m)) (c : Clow m)
    (pref post : List (Fin (2 * m))) (w : Fin (2 * m))
    (hvalid_p : ValidClowSeq m (pre ++ c :: suf))
    (hsteps : c.steps = pref ++ w :: post)
    (hnc : NoColl ((suf.flatMap Clow.verts).map pairIdx) [] pref)
    (hcol : pairIdx w ∈ (suf.flatMap Clow.verts).map pairIdx ∨
      pairIdx w ∈ ([] : List (Fin m)) ∨ pairIdx w ∈ pref.map pairIdx) : List (Clow m) :=
  if hw_suf : pairIdx w ∈ (suf.flatMap Clow.verts).map pairIdx then
    match hsp_d : splitAt (fun e : Clow m => decide (pairIdx w ∈ e.verts.map pairIdx)) suf with
    | none =>
      False.elim (by
        have hall := (splitAt_eq_none_iff _ suf).mp hsp_d
        obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hw_suf
        obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.mp hv
        have := hall d hd
        simp only [decide_eq_false_iff_not] at this
        exact this (List.mem_map.mpr ⟨v, hvd, hvp⟩))
    | some (suf₁, d, suf₂) =>
      have hds := splitAt_spec _ hsp_d
      stepCaseA pre suf₁ suf₂ c d pref post w (hds.1 ▸ hvalid_p) hsteps
  else if hw_pref : w ∈ pref then
    match hsp_w : splitAt (fun u => decide (u = w)) pref with
    | none =>
      False.elim (by
        have := (splitAt_eq_none_iff _ pref).mp hsp_w w hw_pref
        simp at this)
    | some (pref₁, u, ds) =>
      have hws := splitAt_spec _ hsp_w
      have huw : u = w := of_decide_eq_true hws.2.1
      have hpref_eq : pref = pref₁ ++ w :: ds := huw ▸ hws.1
      have hnd_cyc : ((w :: ds).map pairIdx).Nodup := by
        have hnd := hnc.1
        rw [hpref_eq, List.map_append, List.nodup_append] at hnd
        exact hnd.2.1
      stepCaseB1 pre suf c pref₁ ds post w (hpref_eq ▸ hsteps) hnd_cyc
  else
    match hsp_pm : splitAt (fun u => decide (u = pairMate w)) pref with
    | none =>
      False.elim (by
        have hw_in_pref : pairIdx w ∈ pref.map pairIdx := by
          rcases hcol with h1 | h2 | h3
          · exact absurd h1 hw_suf
          · simp at h2
          · exact h3
        obtain ⟨u, hu, hup⟩ := List.mem_map.mp hw_in_pref
        rcases (pairIdx_eq_iff u w).mp hup with rfl | hum
        · exact hw_pref hu
        · have := (splitAt_eq_none_iff _ pref).mp hsp_pm u hu
          simp only [decide_eq_false_iff_not] at this
          exact this hum)
    | some (pref₁, u, mid) =>
      have hpms := splitAt_spec _ hsp_pm
      have hupm : u = pairMate w := of_decide_eq_true hpms.2.1
      have hpref_eq : pref = pref₁ ++ pairMate w :: mid := hupm ▸ hpms.1
      stepCaseB2 pre suf c pref₁ mid post w (hpref_eq ▸ hsteps)

/-- The alternating-clow involution on valid non-simple clow sequences. -/
private def clowInv {m : ℕ} (cs : List (Clow m)) (hvalid : ValidClowSeq m cs)
    (hns : ¬ IsSimpleClowSeq cs) : List (Clow m) :=
  match hsb : splitBad cs with
  | none => absurd ((splitBad_eq_none_iff cs).mp hsb) hns
  | some (pre, c, suf) =>
    have hsp := splitBad_spec hsb
    have hvalid_p : ValidClowSeq m (pre ++ c :: suf) := hsp.1 ▸ hvalid
    match hfc : findColl ((suf.flatMap Clow.verts).map pairIdx) [] c.steps with
    | none =>
      absurd ((nodup_flatMap_pairIdx_cons_iff hsp.2.1 (head_lt_sufPairs hvalid_p)).mpr
        ((findColl_eq_none_iff _ _ _).mp hfc)) hsp.2.2
    | some (pref, w, post) =>
      have hfs := findColl_spec hfc
      clowInvBranch pre suf c pref post w hvalid_p hfs.1 hfs.2.1 hfs.2.2

private lemma clowInv_eq_branch {m : ℕ} {cs pre suf : List (Clow m)} {c : Clow m}
    {pref post : List (Fin (2 * m))} {w : Fin (2 * m)}
    (hvalid : ValidClowSeq m cs) (hns : ¬ IsSimpleClowSeq cs)
    (hsb : splitBad cs = some (pre, c, suf))
    (hfc : findColl ((suf.flatMap Clow.verts).map pairIdx) [] c.steps = some (pref, w, post)) :
    clowInv cs hvalid hns = clowInvBranch pre suf c pref post w
      ((splitBad_spec hsb).1 ▸ hvalid) (findColl_spec hfc).1
      (findColl_spec hfc).2.1 (findColl_spec hfc).2.2 := by
  unfold clowInv
  split
  · rename_i h; rw [hsb] at h; simp at h
  · rename_i pre' c' suf' h
    rw [hsb] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    split
    · rename_i h2; rw [hfc] at h2; simp at h2
    · rename_i pref' w' post' h2
      rw [hfc] at h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl, rfl⟩
      rfl

private lemma clowInv_eq_caseA {m : ℕ} {cs pre suf₁ suf₂ : List (Clow m)} {c d : Clow m}
    {pref post : List (Fin (2 * m))} {w : Fin (2 * m)}
    (hvalid : ValidClowSeq m cs) (hns : ¬ IsSimpleClowSeq cs)
    (hsb : splitBad cs = some (pre, c, suf₁ ++ d :: suf₂))
    (hfc : findColl (((suf₁ ++ d :: suf₂).flatMap Clow.verts).map pairIdx) [] c.steps =
      some (pref, w, post))
    (hw_suf : pairIdx w ∈ ((suf₁ ++ d :: suf₂).flatMap Clow.verts).map pairIdx)
    (hsp_d : splitAt (fun e : Clow m => decide (pairIdx w ∈ e.verts.map pairIdx))
      (suf₁ ++ d :: suf₂) = some (suf₁, d, suf₂))
    (hvalid' : ValidClowSeq m (pre ++ c :: (suf₁ ++ d :: suf₂)))
    (hsteps : c.steps = pref ++ w :: post) :
    clowInv cs hvalid hns = stepCaseA pre suf₁ suf₂ c d pref post w hvalid' hsteps := by
  rw [clowInv_eq_branch hvalid hns hsb hfc]
  unfold clowInvBranch
  rw [dite_eq_left hw_suf]
  split
  · next h => rw [hsp_d] at h; simp at h
  · next suf₁' d' suf₂' h =>
    rw [hsp_d] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma clowInv_eq_caseB1 {m : ℕ} {cs pre suf : List (Clow m)} {c : Clow m}
    {pref₁ ds post : List (Fin (2 * m))} {w : Fin (2 * m)}
    (hvalid : ValidClowSeq m cs) (hns : ¬ IsSimpleClowSeq cs)
    (hsb : splitBad cs = some (pre, c, suf))
    (hfc : findColl ((suf.flatMap Clow.verts).map pairIdx) [] c.steps =
      some (pref₁ ++ w :: ds, w, post))
    (hw_suf : pairIdx w ∉ (suf.flatMap Clow.verts).map pairIdx)
    (hw_pref : w ∈ pref₁ ++ w :: ds)
    (hsp_w : splitAt (fun u => decide (u = w)) (pref₁ ++ w :: ds) = some (pref₁, w, ds))
    (hsteps : c.steps = (pref₁ ++ w :: ds) ++ w :: post)
    (hnd_cyc : ((w :: ds).map pairIdx).Nodup) :
    clowInv cs hvalid hns = stepCaseB1 pre suf c pref₁ ds post w hsteps hnd_cyc := by
  rw [clowInv_eq_branch hvalid hns hsb hfc]
  unfold clowInvBranch
  rw [dite_eq_right hw_suf, dite_eq_left hw_pref]
  split
  · next h => rw [hsp_w] at h; simp at h
  · next pref₁' u' ds' h =>
    rw [hsp_w] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma clowInv_eq_caseB2 {m : ℕ} {cs pre suf : List (Clow m)} {c : Clow m}
    {pref₁ mid post : List (Fin (2 * m))} {w : Fin (2 * m)}
    (hvalid : ValidClowSeq m cs) (hns : ¬ IsSimpleClowSeq cs)
    (hsb : splitBad cs = some (pre, c, suf))
    (hfc : findColl ((suf.flatMap Clow.verts).map pairIdx) [] c.steps =
      some (pref₁ ++ pairMate w :: mid, w, post))
    (hw_suf : pairIdx w ∉ (suf.flatMap Clow.verts).map pairIdx)
    (hw_pref : w ∉ pref₁ ++ pairMate w :: mid)
    (hsp_pm : splitAt (fun u => decide (u = pairMate w)) (pref₁ ++ pairMate w :: mid) =
      some (pref₁, pairMate w, mid))
    (hsteps : c.steps = (pref₁ ++ pairMate w :: mid) ++ w :: post) :
    clowInv cs hvalid hns = stepCaseB2 pre suf c pref₁ mid post w hsteps := by
  rw [clowInv_eq_branch hvalid hns hsb hfc]
  unfold clowInvBranch
  rw [dite_eq_right hw_suf, dite_eq_right hw_pref]
  split
  · next h => rw [hsp_pm] at h; simp at h
  · next pref₁' u' mid' h =>
    rw [hsp_pm] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma clowInv_properties {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A)
    (cs : List (Clow m)) (hvalid : ValidClowSeq m cs) (hns : ¬ IsSimpleClowSeq cs)
    (hoff : ClowSeqOffDiag cs) :
    let cs' := clowInv cs hvalid hns
    ∃ (hvalid' : ValidClowSeq m cs') (hns' : ¬ IsSimpleClowSeq cs'),
      ClowSeqOffDiag cs' ∧ cs' ≠ cs ∧ clowSeqWeight A cs' = -clowSeqWeight A cs ∧
      clowInv cs' hvalid' hns' = cs := by
  cases hsb : splitBad cs with
  | none => exact absurd ((splitBad_eq_none_iff cs).mp hsb) hns
  | some val =>
    rcases val with ⟨pre, c, suf⟩
    have hsp := splitBad_spec hsb
    rcases hsp with ⟨rfl, hsuf, hns_c⟩
    cases hfc : findColl ((suf.flatMap Clow.verts).map pairIdx) [] c.steps with
    | none =>
      exact absurd ((nodup_flatMap_pairIdx_cons_iff hsuf (head_lt_sufPairs hvalid)).mpr
        ((findColl_eq_none_iff _ _ _).mp hfc)) hns_c
    | some val2 =>
      rcases val2 with ⟨pref, w, post⟩
      have hfs := findColl_spec hfc
      by_cases hw_suf : pairIdx w ∈ (suf.flatMap Clow.verts).map pairIdx
      · -- Case A
        cases hsp_d :
            splitAt (fun e : Clow m => decide (pairIdx w ∈ e.verts.map pairIdx)) suf with
        | none =>
          exfalso
          have hall := (splitAt_eq_none_iff _ suf).mp hsp_d
          obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hw_suf
          obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.mp hv
          have := hall d hd
          simp only [decide_eq_false_iff_not] at this
          exact this (List.mem_map.mpr ⟨v, hvd, hvp⟩)
        | some val3 =>
          rcases val3 with ⟨suf₁, d, suf₂⟩
          have hds := splitAt_spec _ hsp_d
          rcases hds with ⟨rfl, hwd_b, _⟩
          have hwd : pairIdx w ∈ d.verts.map pairIdx := of_decide_eq_true hwd_b
          have hinv_eq : clowInv (pre ++ c :: (suf₁ ++ d :: suf₂)) hvalid hns =
              stepCaseA pre suf₁ suf₂ c d pref post w hvalid hfs.1 :=
            clowInv_eq_caseA hvalid hns hsb hfc hw_suf hsp_d hvalid hfs.1
          have hspec := stepCaseA_spec hA hvalid hsuf hoff hfs.1 hfs.2.1 hwd
          rcases hspec with ⟨hvalid', hns', hoff', hne, hwt, c', hcs'_eq, hsuf'_simp, hns_c',
            hfc', hw_in_pref', hsplit_w⟩
          dsimp only
          rw [hinv_eq]
          refine ⟨hvalid', hns', hoff', hne, hwt, ?_⟩
          have hsb' : splitBad (stepCaseA pre suf₁ suf₂ c d pref post w hvalid hfs.1) =
              some (pre, c', suf₁ ++ suf₂) := by
            rw [hcs'_eq]; exact splitBad_of_parts pre hsuf'_simp hns_c'
          have hw_not_suf' : pairIdx w ∉ ((suf₁ ++ suf₂).flatMap Clow.verts).map pairIdx := by
            have hs' :=
              (isSimple_of_perm (List.perm_middle (l₁ := suf₁) (a := d) (l₂ := suf₂))).mp hsuf
            rw [isSimpleClowSeq_iff, List.flatMap_cons, List.map_append, List.nodup_append] at hs'
            intro hm
            exact hs'.2.2 (pairIdx w) hwd (pairIdx w) hm rfl
          obtain ⟨ds, hor⟩ := orientAt_head hwd
          have hcyc_eq : w :: (orientAt d.verts w).tail = orientAt d.verts w := by simp [hor]
          have hnd_d : (d.verts.map pairIdx).Nodup := by
            have hs' := (isSimple_of_perm
              (List.perm_middle (l₁ := suf₁) (a := d) (l₂ := suf₂))).mp hsuf
            rw [isSimpleClowSeq_iff, List.flatMap_cons, List.map_append, List.nodup_append] at hs'
            exact hs'.1
          have hnd_cyc : ((w :: (orientAt d.verts w).tail).map pairIdx).Nodup := by
            rw [hcyc_eq]; exact (orientAt_pairs_perm d.verts w).nodup_iff.mpr hnd_d
          have hsteps_c' : c'.steps = (pref ++ w :: (orientAt d.verts w).tail) ++ w :: post := by
            have h1 : c'.steps = pref ++ orientAt d.verts w ++ w :: post := (findColl_spec hfc').1
            rw [h1, hcyc_eq]
          rw [clowInv_eq_caseB1 hvalid' hns' hsb' (by simpa [hcyc_eq] using hfc') hw_not_suf'
            (by simpa [hcyc_eq] using hw_in_pref') (by simpa [hcyc_eq] using hsplit_w)
            hsteps_c' hnd_cyc]
          dsimp only [stepCaseB1]
          congr 1
          have hperm_cyc : ((w :: (orientAt d.verts w).tail).map pairIdx).Perm
              (d.verts.map pairIdx) := by
            rw [hcyc_eq]; exact orientAt_pairs_perm d.verts w
          have hhead_eq : (clowOfCycle w (orientAt d.verts w).tail hnd_cyc).head = d.head :=
            clowOfCycle_head_eq_of_perm _ _ hnd_cyc d hperm_cyc
          have hd_rec : clowOfCycle w (orientAt d.verts w).tail hnd_cyc = d := by
            have hverts_eq : (clowOfCycle w (orientAt d.verts w).tail hnd_cyc).verts =
                d.verts := by
              rw [clowOfCycle_verts, hhead_eq, hcyc_eq,
                orientAt_orientAt hnd_d
                  (List.mem_map.mpr ⟨evenVert d.head, d.head_mem_verts, rfl⟩),
                show d.verts = evenVert d.head :: d.steps from rfl, orientAt_self_head]
            apply Clow.ext hhead_eq
            exact (List.cons.inj hverts_eq).2
          have hc'_head : c'.head = c.head := by
            dsimp only [stepCaseA] at hcs'_eq
            have h1 := congrArg Clow.head (List.cons.inj (List.append_cancel_left hcs'_eq)).1.symm
            exact h1
          have hsuf_pw : (suf₁ ++ d :: suf₂).Pairwise (fun c₁ c₂ => c₁.head < c₂.head) :=
            (List.pairwise_cons.mp (List.pairwise_append.mp hvalid.1).2.1).2
          rw [hd_rec, insertByHead_remove d hsuf_pw]
          congr 1
          refine Clow.ext ?_ ?_
          · exact hc'_head
          · exact hfs.1.symm
      · by_cases hw_pref : w ∈ pref
        · -- Case B1
          cases hsp_w : splitAt (fun u => decide (u = w)) pref with
          | none =>
            exfalso
            have := (splitAt_eq_none_iff _ pref).mp hsp_w w hw_pref
            simp at this
          | some val3 =>
            rcases val3 with ⟨pref₁, u, ds⟩
            have hws := splitAt_spec _ hsp_w
            have huw : u = w := of_decide_eq_true hws.2.1
            subst huw
            rcases hws with ⟨rfl, -, _⟩
            have hnd_cyc : ((u :: ds).map pairIdx).Nodup := by
              have hnd := hfs.2.1.1
              rw [List.map_append, List.nodup_append] at hnd
              exact hnd.2.1
            have hinv_eq : clowInv (pre ++ c :: suf) hvalid hns =
                stepCaseB1 pre suf c pref₁ ds post u hfs.1 hnd_cyc :=
              clowInv_eq_caseB1 hvalid hns hsb hfc hw_suf hw_pref hsp_w hfs.1 hnd_cyc
            have hspec := stepCaseB1_spec hA hvalid hsuf hoff hfs.1 hfs.2.1 hnd_cyc
            rcases hspec with ⟨hvalid', hns', hoff', hne, hwt, c', hcs'_eq, hsuf'_simp, hns_c',
              hfc', hw_in_suf', suf₁, suf₂, hsuf_eq, hsuf'_eq, hsplit_d'⟩
            dsimp only
            rw [hinv_eq]
            refine ⟨hvalid', hns', hoff', hne, hwt, ?_⟩
            set d' := clowOfCycle u ds hnd_cyc
            have hsb' : splitBad (stepCaseB1 pre suf c pref₁ ds post u hfs.1 hnd_cyc) =
                some (pre, c', suf₁ ++ d' :: suf₂) := by
              rw [hcs'_eq, hsuf'_eq]; exact splitBad_of_parts pre
                (hsuf'_eq ▸ hsuf'_simp) (hsuf'_eq ▸ hns_c')
            have hsteps_c' : c'.steps = pref₁ ++ u :: post := (findColl_spec hfc').1
            rw [clowInv_eq_caseA hvalid' hns' hsb' (hsuf'_eq ▸ hfc') (hsuf'_eq ▸ hw_in_suf')
              (hsuf'_eq ▸ hsplit_d') (hsuf'_eq ▸ hcs'_eq ▸ hvalid') hsteps_c']
            dsimp only [stepCaseA]
            congr 1
            rw [← hsuf_eq]
            congr 1
            have hc'_head : c'.head = c.head := by
              dsimp only [stepCaseB1] at hcs'_eq
              have h1 := congrArg Clow.head (List.cons.inj (List.append_cancel_left hcs'_eq)).1.symm
              exact h1
            refine Clow.ext ?_ ?_
            · exact hc'_head
            · change pref₁ ++ orientAt d'.verts u ++ u :: post = c.steps
              have hor : orientAt d'.verts u = u :: ds := by
                rw [clowOfCycle_verts u ds hnd_cyc,
                  orientAt_orientAt hnd_cyc (by simp), orientAt_self_head]
              rw [hor, hfs.1]
        · -- Case B2
          cases hsp_pm : splitAt (fun u => decide (u = pairMate w)) pref with
          | none =>
            exfalso
            have hw_in_pref : pairIdx w ∈ pref.map pairIdx := by
              rcases hfs.2.2 with h1 | h2 | h3
              · exact absurd h1 hw_suf
              · simp at h2
              · exact h3
            obtain ⟨u, hu, hup⟩ := List.mem_map.mp hw_in_pref
            rcases (pairIdx_eq_iff u w).mp hup with rfl | hum
            · exact hw_pref hu
            · have := (splitAt_eq_none_iff _ pref).mp hsp_pm u hu
              simp only [decide_eq_false_iff_not] at this
              exact this hum
          | some val3 =>
            rcases val3 with ⟨pref₁, u, mid⟩
            have hpms := splitAt_spec _ hsp_pm
            have hupm : u = pairMate w := of_decide_eq_true hpms.2.1
            subst hupm
            rcases hpms with ⟨rfl, -, _⟩
            have hinv_eq : clowInv (pre ++ c :: suf) hvalid hns =
                stepCaseB2 pre suf c pref₁ mid post w hfs.1 :=
              clowInv_eq_caseB2 hvalid hns hsb hfc hw_suf hw_pref hsp_pm hfs.1
            have hspec := stepCaseB2_spec hA hvalid hoff hfs.1 hfs.2.1
            rcases hspec with ⟨hvalid', hns', hoff', hne, hwt, c', hcs'_eq, hns_c', hfc',
              hw_not_suf', hw_not_pref', hsplit_pm⟩
            dsimp only
            rw [hinv_eq]
            refine ⟨hvalid', hns', hoff', hne, hwt, ?_⟩
            have hsb' : splitBad (stepCaseB2 pre suf c pref₁ mid post w hfs.1) =
                some (pre, c', suf) := by
              rw [hcs'_eq]; exact splitBad_of_parts pre hsuf hns_c'
            have hsteps_c' : c'.steps =
                (pref₁ ++ pairMate w :: mid.reverse.map pairMate) ++ w :: post :=
              (findColl_spec hfc').1
            rw [clowInv_eq_caseB2 hvalid' hns' hsb' hfc' hw_not_suf' hw_not_pref' hsplit_pm
              hsteps_c']
            dsimp only [stepCaseB2]
            congr 1
            congr 1
            have hc'_head : c'.head = c.head := by
              dsimp only [stepCaseB2] at hcs'_eq
              have h1 := congrArg Clow.head (List.cons.inj (List.append_cancel_left hcs'_eq)).1.symm
              exact h1
            refine Clow.ext ?_ ?_
            · exact hc'_head
            · change (pref₁ ++ pairMate w :: (mid.reverse.map pairMate).reverse.map pairMate) ++
                w :: post = c.steps
              have hrev : (mid.reverse.map pairMate).reverse.map pairMate = mid := by
                rw [← List.map_reverse, List.reverse_reverse, List.map_map]
                simp [Function.comp_def]
              rw [hrev, hfs.1]

/-! ### Cancellation theorem and correctness of Rote's division-free Pfaffian DP -/

/-- **Cancellation of non-simple alternating clow sequences**: over any commutative ring `R` and
any alternating matrix `A`, the sum of `clowSeqWeight A` over all non-simple valid clow sequences
vanishes. -/
theorem sum_nonsimple_clowSeq_eq_zero {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A) :
    ∑ cs ∈ (clowSeqsFinset m).filter (fun cs => ¬ IsSimpleClowSeq cs), clowSeqWeight A cs = 0 := by
  let bad : Finset (List (Clow m)) :=
    (clowSeqsFinset m).filter (fun cs => ¬ IsSimpleClowSeq cs ∧ ClowSeqOffDiag cs)
  have hsub :
      ∑ cs ∈ (clowSeqsFinset m).filter (fun cs => ¬ IsSimpleClowSeq cs), clowSeqWeight A cs =
      ∑ cs ∈ bad, clowSeqWeight A cs := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro cs hcs
      simp only [bad, Finset.mem_filter] at hcs ⊢
      exact ⟨hcs.1, hcs.2.1⟩
    · intro cs hcs hnot
      simp only [Finset.mem_filter] at hcs
      simp only [bad, Finset.mem_filter, not_and] at hnot
      exact clowSeqWeight_eq_zero_of_not_offDiag hA (hnot hcs.1 hcs.2)
  rw [hsub]
  refine Finset.sum_involution
    (fun cs hcs =>
      clowInv cs ((mem_clowSeqsFinset_iff m cs).mp (Finset.mem_filter.mp hcs).1)
        (Finset.mem_filter.mp hcs).2.1)
    (fun cs hcs => by
      have hm := Finset.mem_filter.mp hcs
      obtain ⟨_, _, _, _, hwt, _⟩ :=
        clowInv_properties hA cs ((mem_clowSeqsFinset_iff m cs).mp hm.1) hm.2.1 hm.2.2
      rw [hwt, add_neg_cancel])
    (fun cs hcs _ => by
      have hm := Finset.mem_filter.mp hcs
      obtain ⟨_, _, _, hne, _, _⟩ :=
        clowInv_properties hA cs ((mem_clowSeqsFinset_iff m cs).mp hm.1) hm.2.1 hm.2.2
      exact hne)
    (fun cs hcs => by
      have hm := Finset.mem_filter.mp hcs
      obtain ⟨hv', hns', hoff', _, _, _⟩ :=
        clowInv_properties hA cs ((mem_clowSeqsFinset_iff m cs).mp hm.1) hm.2.1 hm.2.2
      exact Finset.mem_filter.mpr ⟨(mem_clowSeqsFinset_iff m _).mpr hv', hns', hoff'⟩)
    (fun cs hcs => by
      have hm := Finset.mem_filter.mp hcs
      obtain ⟨_, _, _, _, _, hinv⟩ :=
        clowInv_properties hA cs ((mem_clowSeqsFinset_iff m cs).mp hm.1) hm.2.1 hm.2.2
      exact hinv)

/-- **Correctness of Rote's Pfaffian DP (even dimension)**: over any commutative ring `R` and any
alternating matrix `A : Matrix (Fin (2 * m)) (Fin (2 * m)) R`, `clowPfaffianEven A` equals
`pfaffianEven A`. -/
theorem clowPfaffianEven_eq_pfaffianEven {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A) :
    clowPfaffianEven A = pfaffianEven A := by
  rw [clowPfaffianEven_eq_sum_clowSeqsFinset,
    ← Finset.sum_filter_add_sum_filter_not (clowSeqsFinset m) IsSimpleClowSeq,
    sum_simple_clowSeq_eq_pfaffianEven hA,
    sum_nonsimple_clowSeq_eq_zero hA, add_zero]

/-- **Correctness of Rote's division-free Pfaffian algorithm (all dimensions)**: over any
commutative ring `R` and any alternating matrix `A : Matrix (Fin n) (Fin n) R`,
`clowPfaffian A = pfaffian A`. -/
theorem clowPfaffian_eq_pfaffian {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) :
    clowPfaffian A = pfaffian A := by
  by_cases h : n % 2 = 0
  · rw [clowPfaffian_of_even _ h, pfaffian_of_even _ h]
    exact clowPfaffianEven_eq_pfaffianEven ⟨fun i => hA.1 _, fun i j => hA.2 _ _⟩
  · rw [clowPfaffian_of_odd _ h, pfaffian_of_odd _ h]

end Papers.arxiv_2509_12347
