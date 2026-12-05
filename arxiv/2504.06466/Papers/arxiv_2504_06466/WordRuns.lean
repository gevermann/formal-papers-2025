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

public import Mathlib.Data.List.Basic
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Maximal Ascent Runs and Flatness on Words

Word-level foundations for *Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`, Section 2):

- **Maximal contiguous runs (`splitByRel`, `leadingTermsByRel`)**: decomposition of a word into
  maximal contiguous chains for a decidable binary relation `r`, leading terms, run counts, the
  uniqueness characterization `eq_splitByRel_iff`, and transport under relation-preserving maps
  (`splitByRel_map`).
- **Ascent and weak-ascent runs (`ascentRuns`, `weakAscentRuns`, `ascentLeadingTerms`,
  `weakAscentLeadingTerms`, `ascentRunCount`, `weakAscentRunCount`)**: maximal runs for `<` and
  `≤` on any linearly ordered alphabet.
- **Flatness predicates (`IsFlattenedAscent`, `IsWeaklyFlattenedAscent`, `IsFlattenedWeakAscent`,
  `IsWeaklyFlattenedWeakAscent`)**: strictly and weakly increasing leading-term conditions for both
  notions of runs.

## Main declarations

- `Papers.«arxiv-2504.06466».splitByRel`, `Papers.«arxiv-2504.06466».leadingTermsByRel`,
  `Papers.«arxiv-2504.06466».eq_splitByRel_iff`, `Papers.«arxiv-2504.06466».splitByRel_map`.
- `Papers.«arxiv-2504.06466».ascentRuns`, `Papers.«arxiv-2504.06466».weakAscentRuns`,
  `Papers.«arxiv-2504.06466».ascentLeadingTerms`,
  `Papers.«arxiv-2504.06466».weakAscentLeadingTerms`,
  `Papers.«arxiv-2504.06466».ascentRunCount`, `Papers.«arxiv-2504.06466».weakAscentRunCount`.
- `Papers.«arxiv-2504.06466».IsFlattenedAscent`,
  `Papers.«arxiv-2504.06466».IsWeaklyFlattenedAscent`,
  `Papers.«arxiv-2504.06466».IsFlattenedWeakAscent`,
  `Papers.«arxiv-2504.06466».IsWeaklyFlattenedWeakAscent`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 2,
`\label{sec:prelim}`): runs of ascents, runs of weak ascents, flattened words, and weakly flattened
words.

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Maximal runs and flatness on words -/

section WordRuns

variable {α : Type*}

/-- Split a word into maximal contiguous runs whose adjacent steps satisfy `r`. -/
def splitByRel (r : α → α → Prop) [DecidableRel r] : List α → List (List α)
  | [] => []
  | [x] => [[x]]
  | x :: y :: xs =>
    match splitByRel r (y :: xs) with
    | [] => [[x]]
    | run :: runs => if r x y then (x :: run) :: runs else [x] :: run :: runs

@[simp]
theorem splitByRel_nil (r : α → α → Prop) [DecidableRel r] :
    splitByRel r [] = [] := by
  unfold splitByRel; rfl

@[simp]
theorem splitByRel_singleton (r : α → α → Prop) [DecidableRel r] (x : α) :
    splitByRel r [x] = [[x]] := by
  unfold splitByRel; rfl

theorem splitByRel_cons_cons (r : α → α → Prop) [DecidableRel r] (x y : α) (xs : List α) :
    splitByRel r (x :: y :: xs) =
      match splitByRel r (y :: xs) with
      | [] => [[x]]
      | run :: runs => if r x y then (x :: run) :: runs else [x] :: run :: runs := by
  conv_lhs => unfold splitByRel
  rfl

/-- For any nonempty word `x :: xs`, `splitByRel r (x :: xs)` begins with a run whose head is
`x`. -/
theorem splitByRel_cons_eq (r : α → α → Prop) [DecidableRel r] (x : α) (xs : List α) :
    ∃ tail runs, splitByRel r (x :: xs) = (x :: tail) :: runs := by
  induction xs generalizing x with
  | nil => exact ⟨[], [], splitByRel_singleton r x⟩
  | cons y ys ih =>
    obtain ⟨tail, runs, h⟩ := ih y
    rw [splitByRel_cons_cons, h]
    split_ifs
    · exact ⟨y :: tail, runs, rfl⟩
    · exact ⟨[], (y :: tail) :: runs, rfl⟩

/-- `splitByRel r w` is empty if and only if `w` is empty. -/
@[simp]
theorem splitByRel_eq_nil_iff (r : α → α → Prop) [DecidableRel r] (w : List α) :
    splitByRel r w = [] ↔ w = [] := by
  cases w with
  | nil => simp
  | cons x xs =>
    obtain ⟨tail, runs, h⟩ := splitByRel_cons_eq r x xs
    simp [h]

/-- Concatenating all runs of `splitByRel r w` recovers `w`. -/
@[simp]
theorem flatten_splitByRel (r : α → α → Prop) [DecidableRel r] (w : List α) :
    (splitByRel r w).flatten = w := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨tail, runs, h⟩ := splitByRel_cons_eq r y ys
      have ih' : (y :: tail) ++ runs.flatten = y :: ys := by
        simpa [h] using ih
      rw [splitByRel_cons_cons, h]
      split_ifs <;> simp [ih']

/-- Every run produced by `splitByRel r w` is nonempty. -/
theorem ne_nil_of_mem_splitByRel (r : α → α → Prop) [DecidableRel r] {w u : List α}
    (hu : u ∈ splitByRel r w) : u ≠ [] := by
  induction w generalizing u with
  | nil => simp at hu
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [splitByRel_singleton, List.mem_singleton] at hu
      simp [hu]
    | cons y ys =>
      obtain ⟨tail, runs, h⟩ := splitByRel_cons_eq r y ys
      rw [splitByRel_cons_cons, h] at hu
      split_ifs at hu
      · simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · simp
        · exact ih (by simp [h, hu])
      · simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hu
        · simp
        · simp
        · exact ih (by simp [h, hu])

/-- Every run produced by `splitByRel r w` is an `r`-chain (`List.IsChain r`). -/
theorem isChain_of_mem_splitByRel (r : α → α → Prop) [DecidableRel r] {w u : List α}
    (hu : u ∈ splitByRel r w) : u.IsChain r := by
  induction w generalizing u with
  | nil => simp at hu
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [splitByRel_singleton, List.mem_singleton] at hu
      simp [hu]
    | cons y ys =>
      obtain ⟨tail, runs, h⟩ := splitByRel_cons_eq r y ys
      have hy : (y :: tail).IsChain r := ih (by simp [h])
      rw [splitByRel_cons_cons, h] at hu
      split_ifs at hu with hxy
      · simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact List.isChain_cons_cons.mpr ⟨hxy, hy⟩
        · exact ih (by simp [h, hu])
      · simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hu
        · simp
        · exact hy
        · exact ih (by simp [h, hu])

/-- Adjacent runs in `splitByRel r w` fail `r` at their boundary. -/
theorem isChain_adj_not_rel_splitByRel (r : α → α → Prop) [DecidableRel r] (w : List α) :
    (splitByRel r w).IsChain
      (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ r (u.getLast hu) (v.head hv)) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨tail, runs, h⟩ := splitByRel_cons_eq r y ys
      rw [h] at ih
      rw [splitByRel_cons_cons, h]
      split_ifs with hxy
      · cases runs with
        | nil => simp
        | cons r2 rs =>
          rw [List.isChain_cons_cons] at ih ⊢
          obtain ⟨⟨hu, hv, hnot⟩, htail⟩ := ih
          refine ⟨⟨by simp, hv, ?_⟩, htail⟩
          simpa [List.getLast_cons (List.cons_ne_nil y tail)] using hnot
      · refine List.isChain_cons_cons.mpr ⟨⟨by simp, by simp, ?_⟩, ih⟩
        simpa using hxy

/-- Leading terms of the runs in `splitByRel r w`. -/
def leadingTermsByRel (r : α → α → Prop) [DecidableRel r] (w : List α) : List α :=
  (splitByRel r w).filterMap List.head?

theorem leadingTermsByRel_def (r : α → α → Prop) [DecidableRel r] (w : List α) :
    leadingTermsByRel r w = (splitByRel r w).filterMap List.head? := by
  unfold leadingTermsByRel; rfl

@[simp]
theorem leadingTermsByRel_nil (r : α → α → Prop) [DecidableRel r] :
    leadingTermsByRel r [] = [] := by
  simp [leadingTermsByRel_def]

@[simp]
theorem leadingTermsByRel_singleton (r : α → α → Prop) [DecidableRel r] (x : α) :
    leadingTermsByRel r [x] = [x] := by
  simp [leadingTermsByRel_def]

theorem leadingTermsByRel_cons_cons (r : α → α → Prop) [DecidableRel r] (x y : α) (xs : List α) :
    leadingTermsByRel r (x :: y :: xs) =
      if r x y then x :: (leadingTermsByRel r (y :: xs)).tail
      else x :: leadingTermsByRel r (y :: xs) := by
  obtain ⟨tail, runs, h⟩ := splitByRel_cons_eq r y xs
  simp only [leadingTermsByRel_def, splitByRel_cons_cons, h]
  split_ifs <;> rfl

/-- The leading terms of a nonempty word `x :: xs` always begin with `x`. -/
theorem leadingTermsByRel_cons_eq (r : α → α → Prop) [DecidableRel r] (x : α) (xs : List α) :
    ∃ ltTail, leadingTermsByRel r (x :: xs) = x :: ltTail := by
  obtain ⟨tail, runs, h⟩ := splitByRel_cons_eq r x xs
  exact ⟨runs.filterMap List.head?, by simp [leadingTermsByRel_def, h]⟩

private theorem length_filterMap_head?_of_ne_nil (rs : List (List α))
    (hrs : ∀ u ∈ rs, u ≠ []) : (rs.filterMap List.head?).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons u us ih =>
    have hu : u ≠ [] := hrs u (List.mem_cons_self ..)
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hu
    simp [ih fun v hv ↦ hrs v (List.mem_cons_of_mem _ hv)]

/-- The number of leading terms equals the number of runs. -/
@[simp]
theorem length_leadingTermsByRel (r : α → α → Prop) [DecidableRel r] (w : List α) :
    (leadingTermsByRel r w).length = (splitByRel r w).length := by
  rw [leadingTermsByRel_def]
  exact length_filterMap_head?_of_ne_nil (splitByRel r w)
    (fun _ hu ↦ ne_nil_of_mem_splitByRel r hu)

/-- Number of runs in `splitByRel r (x :: y :: xs)` counts boundaries where `¬ r` holds. -/
theorem length_splitByRel_cons_cons (r : α → α → Prop) [DecidableRel r] (x y : α) (xs : List α) :
    (splitByRel r (x :: y :: xs)).length =
      (splitByRel r (y :: xs)).length + if r x y then 0 else 1 := by
  obtain ⟨tail, runs, h⟩ := splitByRel_cons_eq r y xs
  simp only [splitByRel_cons_cons, h]
  split_ifs <;> simp

/-- The number of runs in `splitByRel r w` never exceeds `w.length`. -/
theorem length_splitByRel_le (r : α → α → Prop) [DecidableRel r] (w : List α) :
    (splitByRel r w).length ≤ w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [length_splitByRel_cons_cons]
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

private theorem splitByRel_cons_flatten_of_spec (r : α → α → Prop) [DecidableRel r]
    (u : List α) (us : List (List α))
    (hu : u ≠ []) (hcu : u.IsChain r)
    (hhead : us = [] ∨ ∃ (v : List α) (vs : List (List α)) (hv : v ≠ []),
      us = v :: vs ∧ ¬ r (u.getLast hu) (v.head hv))
    (ih : splitByRel r us.flatten = us) :
    splitByRel r (u ++ us.flatten) = u :: us := by
  induction u with
  | nil => exact absurd rfl hu
  | cons a as iha =>
    cases as with
    | nil =>
      rcases hhead with rfl | ⟨v, vs, hv, rfl, hnot⟩
      · simp at ih ⊢
      · obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hv
        change splitByRel r (a :: (b :: (bs ++ vs.flatten))) = [a] :: (b :: bs) :: vs
        have ih' : splitByRel r (b :: (bs ++ vs.flatten)) = (b :: bs) :: vs := by
          simpa using ih
        rw [splitByRel_cons_cons, ih']
        have hna : ¬ r a b := by simpa using hnot
        simp [hna]
    | cons b bs =>
      have hab : r a b := (List.isChain_cons_cons.mp hcu).1
      have hcb : (b :: bs).IsChain r := (List.isChain_cons_cons.mp hcu).2
      have hhead' : us = [] ∨ ∃ (v : List α) (vs : List (List α)) (hv : v ≠ []),
          us = v :: vs ∧ ¬ r ((b :: bs).getLast (by simp)) (v.head hv) := by
        rcases hhead with rfl | ⟨v, vs, hv, rfl, hnot⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨v, vs, hv, rfl, ?_⟩
          simpa [List.getLast_cons (List.cons_ne_nil b bs)] using hnot
      have ihb := iha (by simp) hcb hhead'
      change splitByRel r (a :: (b :: bs ++ us.flatten)) = (a :: b :: bs) :: us
      change splitByRel r (b :: (bs ++ us.flatten)) = (b :: bs) :: us at ihb
      rw [List.cons_append, splitByRel_cons_cons, ihb]
      simp [hab]

/-- Any decomposition of `w` into nonempty `r`-chains separated by `¬ r` boundaries equals
`splitByRel r w`. -/
theorem eq_splitByRel_of_spec (r : α → α → Prop) [DecidableRel r] (rs : List (List α))
    (hne : ∀ u ∈ rs, u ≠ [])
    (hchain : ∀ u ∈ rs, u.IsChain r)
    (hsep : rs.IsChain (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ r (u.getLast hu) (v.head hv))) :
    splitByRel r rs.flatten = rs := by
  induction rs with
  | nil => simp
  | cons u us ih =>
    have hu : u ≠ [] := hne u (List.mem_cons_self ..)
    have hcu : u.IsChain r := hchain u (List.mem_cons_self ..)
    have hsep_us : us.IsChain
        (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ r (u.getLast hu) (v.head hv)) := by
      cases us with
      | nil => exact List.IsChain.nil
      | cons v vs => exact (List.isChain_cons_cons.mp hsep).2
    have ih' := ih (fun v hv ↦ hne v (List.mem_cons_of_mem _ hv))
      (fun v hv ↦ hchain v (List.mem_cons_of_mem _ hv)) hsep_us
    have hhead : us = [] ∨ ∃ (v : List α) (vs : List (List α)) (hv : v ≠ []),
        us = v :: vs ∧ ¬ r (u.getLast hu) (v.head hv) := by
      cases us with
      | nil => exact Or.inl rfl
      | cons v vs =>
        rw [List.isChain_cons_cons] at hsep
        obtain ⟨⟨_, hv, hnot⟩, _⟩ := hsep
        exact Or.inr ⟨v, vs, hv, rfl, hnot⟩
    rw [List.flatten_cons]
    exact splitByRel_cons_flatten_of_spec r u us hu hcu hhead ih'

/-- Characterization of `rs = splitByRel r w` by flattening, nonempty `r`-chains, and
boundary failures of `r`. -/
theorem eq_splitByRel_iff (r : α → α → Prop) [DecidableRel r] (w : List α)
    (rs : List (List α)) :
    rs = splitByRel r w ↔
      rs.flatten = w ∧ (∀ u ∈ rs, u ≠ [] ∧ u.IsChain r) ∧
        rs.IsChain
          (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ r (u.getLast hu) (v.head hv)) := by
  constructor
  · rintro rfl
    exact ⟨flatten_splitByRel r w,
      fun u hu ↦ ⟨ne_nil_of_mem_splitByRel r hu, isChain_of_mem_splitByRel r hu⟩,
      isChain_adj_not_rel_splitByRel r w⟩
  · rintro ⟨rfl, h1, h2⟩
    exact (eq_splitByRel_of_spec r rs (fun u hu ↦ (h1 u hu).1) (fun u hu ↦ (h1 u hu).2) h2).symm

private theorem isChain_map_of_rel {β : Type*} (r₁ : α → α → Prop) (r₂ : β → β → Prop)
    (f : α → β) (u : List α) (hch : u.IsChain r₁)
    (hf : ∀ x ∈ u, ∀ y ∈ u, r₁ x y → r₂ (f x) (f y)) :
    (u.map f).IsChain r₂ := by
  induction u with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      rw [List.isChain_cons_cons] at hch
      refine ⟨hf a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        hch.1, ih hch.2 (fun x hx y hy hxy ↦ hf x (List.mem_cons_of_mem _ hx)
          y (List.mem_cons_of_mem _ hy) hxy)⟩

/-- Mapping a word by a function preserving and reflecting `r` maps the runs componentwise. -/
theorem splitByRel_map {β : Type*} (r₁ : α → α → Prop) (r₂ : β → β → Prop)
    [DecidableRel r₁] [DecidableRel r₂] {f : α → β} {w : List α}
    (hf : ∀ x ∈ w, ∀ y ∈ w, (r₂ (f x) (f y) ↔ r₁ x y)) :
    splitByRel r₂ (w.map f) = (splitByRel r₁ w).map (List.map f) := by
  symm
  rw [eq_splitByRel_iff]
  have hsub : ∀ u ∈ splitByRel r₁ w, ∀ z ∈ u, z ∈ w := by
    intro u hu z hz
    rw [← flatten_splitByRel r₁ w]
    exact List.mem_flatten.mpr ⟨u, hu, hz⟩
  refine ⟨by rw [← List.map_flatten, flatten_splitByRel], ?_, ?_⟩
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨u₀, hu₀, rfl⟩ := hu
    refine ⟨by simp [ne_nil_of_mem_splitByRel r₁ hu₀],
      isChain_map_of_rel r₁ r₂ f u₀ (isChain_of_mem_splitByRel r₁ hu₀) fun x hx y hy hxy ↦ ?_⟩
    exact (hf x (hsub u₀ hu₀ x hx) y (hsub u₀ hu₀ y hy)).mpr hxy
  · have hsep := isChain_adj_not_rel_splitByRel r₁ w
    suffices hgen : ∀ rs : List (List α),
        (∀ u ∈ rs, ∀ z ∈ u, z ∈ w) →
        rs.IsChain (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ r₁ (u.getLast hu) (v.head hv)) →
        (rs.map (List.map f)).IsChain
          (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ r₂ (u.getLast hu) (v.head hv)) from
      hgen (splitByRel r₁ w) hsub hsep
    intro rs hrs hch
    induction rs with
    | nil => simp
    | cons u us ihu =>
      cases us with
      | nil => simp
      | cons v vs =>
        rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
        rw [List.isChain_cons_cons] at hch
        obtain ⟨⟨hu, hv, hnot⟩, htail⟩ := hch
        have hum : u.map f ≠ [] := by simp [hu]
        have hvm : v.map f ≠ [] := by simp [hv]
        refine ⟨⟨hum, hvm, ?_⟩, ihu (fun x hx ↦ hrs x (List.mem_cons_of_mem _ hx)) htail⟩
        rw [List.getLast_map hum, List.head_map hvm]
        have hlu : u.getLast hu ∈ w := hrs u (List.mem_cons_self ..) _ (List.getLast_mem hu)
        have hhv : v.head hv ∈ w :=
          hrs v (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (List.head_mem hv)
        rwa [hf _ hlu _ hhv]

/-- Mapping a word by a function preserving and reflecting `r` commutes with `leadingTermsByRel`.
-/
theorem leadingTermsByRel_map {β : Type*} (r₁ : α → α → Prop) (r₂ : β → β → Prop)
    [DecidableRel r₁] [DecidableRel r₂] {f : α → β} {w : List α}
    (hf : ∀ x ∈ w, ∀ y ∈ w, (r₂ (f x) (f y) ↔ r₁ x y)) :
    leadingTermsByRel r₂ (w.map f) = (leadingTermsByRel r₁ w).map f := by
  rw [leadingTermsByRel_def, leadingTermsByRel_def, splitByRel_map r₁ r₂ hf]
  suffices hgen : ∀ rs : List (List α), (∀ u ∈ rs, u ≠ []) →
      (rs.map (List.map f)).filterMap List.head? = (rs.filterMap List.head?).map f from
    hgen (splitByRel r₁ w) (fun _ hu ↦ ne_nil_of_mem_splitByRel r₁ hu)
  intro rs hne
  induction rs with
  | nil => simp
  | cons u us ih =>
    have hu : u ≠ [] := hne u (List.mem_cons_self ..)
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hu
    simp [ih fun v hv ↦ hne v (List.mem_cons_of_mem _ hv)]

/-- Every element of `leadingTermsByRel r w` belongs to `w`. -/
theorem mem_of_mem_leadingTermsByRel (r : α → α → Prop) [DecidableRel r] {w : List α} {x : α}
    (hx : x ∈ leadingTermsByRel r w) : x ∈ w := by
  rw [leadingTermsByRel_def, List.mem_filterMap] at hx
  obtain ⟨u, hu, hhead⟩ := hx
  have hne := ne_nil_of_mem_splitByRel r hu
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.head?_cons, Option.some.injEq] at hhead
  rw [← hhead, ← flatten_splitByRel r w]
  exact List.mem_flatten.mpr ⟨a :: as, hu, List.mem_cons_self ..⟩

section LinearOrderWords

variable [LinearOrder α]

/-- Maximal contiguous runs of strict ascents (`<`) in a word `w`. -/
def ascentRuns (w : List α) : List (List α) :=
  splitByRel (· < ·) w

theorem ascentRuns_def (w : List α) : ascentRuns w = splitByRel (· < ·) w := by
  unfold ascentRuns; rfl

/-- Maximal contiguous runs of weak ascents (`≤`) in a word `w`. -/
def weakAscentRuns (w : List α) : List (List α) :=
  splitByRel (· ≤ ·) w

theorem weakAscentRuns_def (w : List α) : weakAscentRuns w = splitByRel (· ≤ ·) w := by
  unfold weakAscentRuns; rfl

/-- Leading terms of the maximal runs of strict ascents of `w`. -/
def ascentLeadingTerms (w : List α) : List α :=
  leadingTermsByRel (· < ·) w

theorem ascentLeadingTerms_def (w : List α) :
    ascentLeadingTerms w = leadingTermsByRel (· < ·) w := by
  unfold ascentLeadingTerms; rfl

/-- Leading terms of the maximal runs of weak ascents of `w`. -/
def weakAscentLeadingTerms (w : List α) : List α :=
  leadingTermsByRel (· ≤ ·) w

theorem weakAscentLeadingTerms_def (w : List α) :
    weakAscentLeadingTerms w = leadingTermsByRel (· ≤ ·) w := by
  unfold weakAscentLeadingTerms; rfl

/-- Number of maximal runs of strict ascents of `w`. -/
def ascentRunCount (w : List α) : ℕ :=
  (ascentRuns w).length

theorem ascentRunCount_def (w : List α) : ascentRunCount w = (ascentRuns w).length := by
  unfold ascentRunCount; rfl

/-- Number of maximal runs of weak ascents of `w`. -/
def weakAscentRunCount (w : List α) : ℕ :=
  (weakAscentRuns w).length

theorem weakAscentRunCount_def (w : List α) :
    weakAscentRunCount w = (weakAscentRuns w).length := by
  unfold weakAscentRunCount; rfl

/-- A word is *flattened* (with runs of strict ascents) if the leading terms of its runs of
strict ascents are strictly increasing. -/
def IsFlattenedAscent (w : List α) : Prop :=
  (ascentLeadingTerms w).Pairwise (· < ·)

theorem isFlattenedAscent_iff (w : List α) :
    IsFlattenedAscent w ↔ (ascentLeadingTerms w).Pairwise (· < ·) := by
  unfold IsFlattenedAscent; rfl

instance instDecidablePredIsFlattenedAscent : DecidablePred (IsFlattenedAscent (α := α)) :=
  fun w ↦ decidable_of_iff ((ascentLeadingTerms w).Pairwise (· < ·)) (isFlattenedAscent_iff w).symm

/-- A word is *weakly flattened* with runs of strict ascents if the leading terms of its runs of
strict ascents are weakly increasing. -/
def IsWeaklyFlattenedAscent (w : List α) : Prop :=
  (ascentLeadingTerms w).Pairwise (· ≤ ·)

theorem isWeaklyFlattenedAscent_iff (w : List α) :
    IsWeaklyFlattenedAscent w ↔ (ascentLeadingTerms w).Pairwise (· ≤ ·) := by
  unfold IsWeaklyFlattenedAscent; rfl

instance instDecidablePredIsWeaklyFlattenedAscent :
    DecidablePred (IsWeaklyFlattenedAscent (α := α)) :=
  fun w ↦ decidable_of_iff ((ascentLeadingTerms w).Pairwise (· ≤ ·))
    (isWeaklyFlattenedAscent_iff w).symm

/-- A word is *flattened* with runs of weak ascents if the leading terms of its runs of weak
ascents are strictly increasing. -/
def IsFlattenedWeakAscent (w : List α) : Prop :=
  (weakAscentLeadingTerms w).Pairwise (· < ·)

theorem isFlattenedWeakAscent_iff (w : List α) :
    IsFlattenedWeakAscent w ↔ (weakAscentLeadingTerms w).Pairwise (· < ·) := by
  unfold IsFlattenedWeakAscent; rfl

instance instDecidablePredIsFlattenedWeakAscent :
    DecidablePred (IsFlattenedWeakAscent (α := α)) :=
  fun w ↦ decidable_of_iff ((weakAscentLeadingTerms w).Pairwise (· < ·))
    (isFlattenedWeakAscent_iff w).symm

/-- A word is *weakly flattened* with runs of weak ascents if the leading terms of its runs of
weak ascents are weakly increasing. -/
def IsWeaklyFlattenedWeakAscent (w : List α) : Prop :=
  (weakAscentLeadingTerms w).Pairwise (· ≤ ·)

theorem isWeaklyFlattenedWeakAscent_iff (w : List α) :
    IsWeaklyFlattenedWeakAscent w ↔ (weakAscentLeadingTerms w).Pairwise (· ≤ ·) := by
  unfold IsWeaklyFlattenedWeakAscent; rfl

instance instDecidablePredIsWeaklyFlattenedWeakAscent :
    DecidablePred (IsWeaklyFlattenedWeakAscent (α := α)) :=
  fun w ↦ decidable_of_iff ((weakAscentLeadingTerms w).Pairwise (· ≤ ·))
    (isWeaklyFlattenedWeakAscent_iff w).symm

/-- Every strictly flattened word with runs of strict ascents is weakly flattened. -/
theorem IsFlattenedAscent.isWeaklyFlattenedAscent {w : List α} (hw : IsFlattenedAscent w) :
    IsWeaklyFlattenedAscent w := by
  rw [isFlattenedAscent_iff] at hw
  rw [isWeaklyFlattenedAscent_iff]
  exact hw.imp fun h ↦ le_of_lt h

/-- Every strictly flattened word with runs of weak ascents is weakly flattened. -/
theorem IsFlattenedWeakAscent.isWeaklyFlattenedWeakAscent {w : List α}
    (hw : IsFlattenedWeakAscent w) : IsWeaklyFlattenedWeakAscent w := by
  rw [isFlattenedWeakAscent_iff] at hw
  rw [isWeaklyFlattenedWeakAscent_iff]
  exact hw.imp fun h ↦ le_of_lt h

/-- A word with at most one run of strict ascents is both strictly and weakly flattened. -/
theorem isFlattenedAscent_of_ascentRunCount_le_one {w : List α}
    (hw : ascentRunCount w ≤ 1) : IsFlattenedAscent w := by
  rw [isFlattenedAscent_iff]
  have hlen : (ascentLeadingTerms w).length ≤ 1 := by
    simpa [ascentLeadingTerms_def, ascentRunCount_def, ascentRuns_def] using hw
  cases h : ascentLeadingTerms w with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [h] at hlen
      simp at hlen

/-- A word with at most one run of weak ascents is both strictly and weakly flattened. -/
theorem isFlattenedWeakAscent_of_weakAscentRunCount_le_one {w : List α}
    (hw : weakAscentRunCount w ≤ 1) : IsFlattenedWeakAscent w := by
  rw [isFlattenedWeakAscent_iff]
  have hlen : (weakAscentLeadingTerms w).length ≤ 1 := by
    simpa [weakAscentLeadingTerms_def, weakAscentRunCount_def, weakAscentRuns_def] using hw
  cases h : weakAscentLeadingTerms w with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [h] at hlen
      simp at hlen

/-- A word has at most one run of weak ascents if and only if it is weakly increasing (`≤`). -/
theorem weakAscentRunCount_le_one_iff_pairwise_le (w : List α) :
    weakAscentRunCount w ≤ 1 ↔ w.Pairwise (· ≤ ·) := by
  induction w with
  | nil => simp [weakAscentRunCount_def, weakAscentRuns_def]
  | cons x xs ih =>
    cases xs with
    | nil => simp [weakAscentRunCount_def, weakAscentRuns_def]
    | cons y ys =>
      have hlen := length_splitByRel_cons_cons (· ≤ ·) x y ys
      rw [List.pairwise_cons]
      constructor
      · intro h
        have hxy : x ≤ y := by
          by_contra hnot
          have hpos : 1 ≤ (splitByRel (· ≤ ·) (y :: ys)).length := by
            have hne : splitByRel (· ≤ ·) (y :: ys) ≠ [] := by simp
            exact Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
          simp only [weakAscentRunCount_def, weakAscentRuns_def, hlen, hnot, ↓reduceIte] at h
          omega
        have hsub : weakAscentRunCount (y :: ys) ≤ 1 := by
          simpa [weakAscentRunCount_def, weakAscentRuns_def, hlen, hxy] using h
        have hpw := ih.mp hsub
        refine ⟨fun z hz ↦ ?_, hpw⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact le_trans hxy (List.rel_of_pairwise_cons hpw hz)
      · rintro ⟨hxyAll, hpw⟩
        have hxy : x ≤ y := hxyAll y (List.mem_cons_self ..)
        have hsub := ih.mpr hpw
        simpa [weakAscentRunCount_def, weakAscentRuns_def, hlen, hxy] using hsub

/-- A nonempty word has `weakAscentRunCount w = 1` iff it is weakly increasing
(`w.Pairwise (· ≤ ·)`). -/
theorem weakAscentRunCount_eq_one_iff_pairwise_le {w : List α} (hw : w ≠ []) :
    weakAscentRunCount w = 1 ↔ w.Pairwise (· ≤ ·) := by
  have hpos : 1 ≤ weakAscentRunCount w := by
    have hne : weakAscentRuns w ≠ [] := by simp [weakAscentRuns_def, hw]
    exact Nat.succ_le_of_lt (by simpa [weakAscentRunCount_def] using List.length_pos_iff.mpr hne)
  rw [← weakAscentRunCount_le_one_iff_pairwise_le]
  omega

end LinearOrderWords

end WordRuns

end Papers.arxiv_2504_06466
