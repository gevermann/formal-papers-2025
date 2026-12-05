module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.ShuffleSquare
public import Mathlib.Data.List.Chain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.Sublists

/-!
# Words, Blocks, Avoidability, Unique Run Decomposition, and Dull Words

This module formalizes the word-combinatorial preliminaries of *Shuffle squares and ordered
nest-free graphs* (`arXiv:2503.22043`) under standard Lean axioms on top of the canonical
shuffle-square and twin carriers in `PaperLib.Combinatorics.Words.ShuffleSquare`, covering
concatenation powers, contiguous index blocks, $k$-avoidability, unique maximal constant-run
decomposition, run supports and inverse run indexing, and dull words.

## Main declarations

- `wordPow`, `IsBlock`, `IsAvoidable`: concatenation powers, contiguous index blocks, and
  $k$-avoidability of word families.
- `runs`, `eq_runs_of_flatten_eq`, `runStart`, `runLen`, `runLetter`, `runSupport`, `runIndexOf`,
  `IsDullWord`, `IsDullWord.isShuffleSquare`: unique maximal constant-run decomposition, contiguous
  run supports and inverse run indexing, and dull words (all runs of even length).

## Source correspondence

- `Shuffle_Squares_final.tex` (`arXiv:2503.22043`):
  - Section 1.1 (Definitions): concatenation powers, contiguous blocks, runs, and unique run
    decomposition (building on `Combinatorics.subword`, `Combinatorics.IsSquareWord`,
    `Combinatorics.IsEvenWord`, `Combinatorics.IsTwins`, `Combinatorics.twinGaps`,
    `Combinatorics.IsPerfectTwins`, and `Combinatorics.IsShuffleSquare`).
  - Section 1.2: $k$-avoidability (`IsAvoidable`), alongside `Combinatorics.maxTwinLen`,
    `Combinatorics.shuffleDeletionDist`, and `Combinatorics.maxShuffleDeletionDist`.
  - Section 3: dull words (`IsDullWord`) and proof that every dull word is a shuffle square.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Concatenation powers, contiguous blocks, and avoidability -/

/-- Concatenation power $w^n$ of a finite word $w$, repeating $w$ $n$ times. -/
def wordPow {α : Type*} (w : List α) (n : ℕ) : List α :=
  (List.replicate n w).flatten

theorem wordPow_def {α : Type*} (w : List α) (n : ℕ) :
    wordPow w n = (List.replicate n w).flatten := by rfl

@[simp, grind =]
theorem wordPow_zero {α : Type*} (w : List α) : wordPow w 0 = [] := by rfl

@[simp, grind =]
theorem wordPow_succ {α : Type*} (w : List α) (n : ℕ) :
    wordPow w (n + 1) = w ++ wordPow w n := by
  simp [wordPow, List.replicate_succ]

/-- Raising a word to power $1$ yields the word itself. -/
@[grind =]
theorem wordPow_one {α : Type*} (w : List α) : wordPow w 1 = w := by
  simp

theorem wordPow_add {α : Type*} (w : List α) (m n : ℕ) :
    wordPow w (m + n) = wordPow w m ++ wordPow w n := by
  rw [wordPow, wordPow, wordPow, List.replicate_add, List.flatten_append]

@[simp, grind =]
theorem length_wordPow {α : Type*} (w : List α) (n : ℕ) :
    (wordPow w n).length = n * w.length := by
  simp [wordPow]

/-- Order-convexity of an index finset $I \subseteq \mathrm{Fin}\,n$, representing a contiguous
block of positions in a word of length $n$. -/
def IsBlock {n : ℕ} (I : Finset (Fin n)) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i ∈ I → k ∈ I → i ≤ j → j ≤ k → j ∈ I

theorem isBlock_def {n : ℕ} (I : Finset (Fin n)) :
    IsBlock I ↔ ∀ ⦃i j k : Fin n⦄, i ∈ I → k ∈ I → i ≤ j → j ≤ k → j ∈ I := by rfl

@[simp, grind =]
theorem isBlock_iff {n : ℕ} (I : Finset (Fin n)) :
    IsBlock I ↔ ∀ ⦃i j k : Fin n⦄, i ∈ I → k ∈ I → i ≤ j → j ≤ k → j ∈ I := by rfl

/-- A family of $k$-ary words $F$ is $k$-avoidable if there exist arbitrarily long $k$-ary words
containing no contiguous block (infix) in $F$. -/
def IsAvoidable {k : ℕ} (F : Set (List (Fin k))) : Prop :=
  ∀ N : ℕ, ∃ w : List (Fin k), N ≤ w.length ∧ ∀ u ∈ F, ¬ u.IsInfix w

theorem isAvoidable_def {k : ℕ} (F : Set (List (Fin k))) :
    IsAvoidable F ↔ ∀ N : ℕ, ∃ w : List (Fin k), N ≤ w.length ∧ ∀ u ∈ F, ¬ u.IsInfix w := by rfl

@[simp, grind =]
theorem isAvoidable_iff {k : ℕ} (F : Set (List (Fin k))) :
    IsAvoidable F ↔ ∀ N : ℕ, ∃ w : List (Fin k), N ≤ w.length ∧ ∀ u ∈ F, ¬ u.IsInfix w := by rfl

/-! ### Runs, unique run decomposition, run supports, and dull words -/

/-- Decomposition of a word $w$ into its maximal nonempty constant blocks (runs). -/
def runs {α : Type*} [DecidableEq α] (w : List α) : List (List α) :=
  w.splitBy (· == ·)

theorem runs_def {α : Type*} [DecidableEq α] (w : List α) :
    runs w = w.splitBy (· == ·) := by rfl

@[simp, grind =]
theorem runs_nil {α : Type*} [DecidableEq α] : runs ([] : List α) = [] := by rfl

@[simp, grind =]
theorem runs_singleton {α : Type*} [DecidableEq α] (a : α) : runs [a] = [[a]] := by rfl

@[simp, grind =]
theorem flatten_runs {α : Type*} [DecidableEq α] (w : List α) :
    (runs w).flatten = w :=
  List.flatten_splitBy (· == ·) w

theorem ne_nil_of_mem_runs {α : Type*} [DecidableEq α] {w : List α} {u : List α}
    (hu : u ∈ runs w) : u ≠ [] :=
  List.ne_nil_of_mem_splitBy hu

@[simp, grind =]
theorem runs_eq_nil_iff {α : Type*} [DecidableEq α] {w : List α} :
    runs w = [] ↔ w = [] :=
  List.splitBy_eq_nil

private theorem isChain_eq_iff_replicate {α : Type*} {u : List α} (hu : u ≠ []) :
    u.IsChain (· = ·) ↔ u = List.replicate u.length (u.head hu) := by
  induction u with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b t =>
      rw [List.isChain_cons_cons]
      refine ⟨fun ⟨hab, hbt⟩ ↦ ?_, fun heq ↦ ?_⟩
      · subst hab
        have hl := (ih (List.cons_ne_nil a t)).mp hbt
        simp only [List.length_cons, List.head_cons, List.replicate_succ] at hl ⊢
        exact congrArg (a :: ·) hl
      · simp only [List.length_cons, List.head_cons, List.replicate_succ, List.cons.injEq] at heq
        obtain ⟨_, hab, hbt_eq⟩ := heq
        subst hab
        exact ⟨rfl, (ih (List.cons_ne_nil b t)).mpr (by simpa [List.replicate_succ] using hbt_eq)⟩

theorem exists_replicate_of_mem_runs {α : Type*} [DecidableEq α] {w : List α} {u : List α}
    (hu : u ∈ runs w) : ∃ a : α, ∃ r : ℕ, 1 ≤ r ∧ u = List.replicate r a := by
  have hne : u ≠ [] := ne_nil_of_mem_runs hu
  exact ⟨u.head hne, u.length, List.length_pos_iff_ne_nil.mpr hne,
    (isChain_eq_iff_replicate hne).mp ((List.isChain_of_mem_splitBy hu).imp fun _ _ h ↦
      beq_iff_eq.mp h)⟩

theorem runs_replicate_of_pos {α : Type*} [DecidableEq α] (a : α) {r : ℕ} (hr : 1 ≤ r) :
    runs (List.replicate r a) = [List.replicate r a] := by
  have hne : List.replicate r a ≠ [] := by simp; omega
  refine List.splitBy_of_isChain hne (((isChain_eq_iff_replicate hne).mpr ?_).imp
    fun _ _ h ↦ beq_iff_eq.mpr h)
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp

theorem runs_append_of_last_ne_head {α : Type*} [DecidableEq α] {u v : List α}
    (h : ∀ x ∈ u.getLast?, ∀ y ∈ v.head?, x ≠ y) :
    runs (u ++ v) = runs u ++ runs v :=
  List.splitBy_append fun x hx y hy ↦ beq_eq_false_iff_ne.mpr (h x hx y hy)

theorem isChain_runs {α : Type*} [DecidableEq α] (w : List α) :
    (runs w).IsChain (fun u₁ u₂ ↦ u₁.head? ≠ u₂.head?) := by
  have hc : (runs w).IsChain fun a b ↦ ∃ ha hb, (a.getLast ha == b.head hb) = false :=
    List.isChain_getLast_head_splitBy (· == ·) w
  rw [List.isChain_iff_getElem] at hc ⊢
  intro i hi
  obtain ⟨ha, hb, hneq⟩ := hc i hi
  obtain ⟨a₁, r₁, hr₁, heq₁⟩ := exists_replicate_of_mem_runs (List.getElem_mem (by omega) :
    (runs w)[i]'(by omega) ∈ runs w)
  obtain ⟨k₁, rfl⟩ : ∃ k, r₁ = k + 1 := ⟨r₁ - 1, by omega⟩
  have hlast : ((runs w)[i]'(by omega)).getLast ha = a₁ := by simp [heq₁]
  have hhead₁ : ((runs w)[i]'(by omega)).head? = some a₁ := by simp [heq₁, List.replicate_succ]
  rw [hhead₁, List.head?_eq_some_head hb]
  intro hopt
  rw [hlast, Option.some.inj hopt] at hneq
  simp at hneq

theorem eq_runs_of_flatten_eq {α : Type*} [DecidableEq α] {w : List α} {us : List (List α)}
    (hflat : us.flatten = w)
    (hrep : ∀ u ∈ us, ∃ a : α, ∃ r : ℕ, 1 ≤ r ∧ u = List.replicate r a)
    (hchain : us.IsChain (fun u₁ u₂ ↦ u₁.head? ≠ u₂.head?)) :
    us = runs w := by
  symm
  rw [runs_def, List.splitBy_eq_iff]
  refine ⟨hflat.symm, fun hempty ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · obtain ⟨a, r, hr, heq⟩ := hrep [] hempty
    have := congrArg List.length heq; simp at this; omega
  · obtain ⟨a, r, hr, rfl⟩ := hrep u hu
    have hne : List.replicate r a ≠ [] := by simp; omega
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact ((isChain_eq_iff_replicate hne).mpr (by simp)).imp fun _ _ h ↦ beq_iff_eq.mpr h
  · rw [List.isChain_iff_getElem] at hchain ⊢
    intro i hi
    obtain ⟨a₁, r₁, hr₁, heq₁⟩ := hrep (us[i]'(by omega)) (List.getElem_mem (by omega))
    obtain ⟨a₂, r₂, hr₂, heq₂⟩ := hrep (us[i + 1]'hi) (List.getElem_mem hi)
    have ha : us[i]'(by omega) ≠ [] := by rw [heq₁]; simp; omega
    have hb : us[i + 1]'hi ≠ [] := by rw [heq₂]; simp; omega
    obtain ⟨k₁, rfl⟩ : ∃ k, r₁ = k + 1 := ⟨r₁ - 1, by omega⟩
    obtain ⟨k₂, rfl⟩ : ∃ k, r₂ = k + 1 := ⟨r₂ - 1, by omega⟩
    refine ⟨ha, hb, beq_eq_false_iff_ne.mpr ?_⟩
    have hlast : (us[i]'(by omega)).getLast ha = a₁ := by simp [heq₁]
    have hhd : (us[i + 1]'hi).head hb = a₂ := by simp [heq₂, List.replicate_succ]
    rw [hlast, hhd]
    exact fun haeq ↦ hchain i hi (by simp [heq₁, heq₂, haeq, List.replicate_succ])

/-- Starting index in $w$ of the $h$-th run of $w$. -/
def runStart {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) : ℕ :=
  (((runs w).take h.1).map List.length).sum

theorem runStart_def {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) :
    runStart w h = (((runs w).take h.1).map List.length).sum := by rfl

/-- Length of the $h$-th run of $w$. -/
def runLen {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) : ℕ :=
  (runs w)[h.1].length

theorem runLen_def {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) :
    runLen w h = (runs w)[h.1].length := by rfl

theorem one_le_runLen {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) :
    1 ≤ runLen w h :=
  List.length_pos_iff_ne_nil.mpr (ne_nil_of_mem_runs (List.getElem_mem h.2))

theorem runStart_zero {α : Type*} [DecidableEq α] (w : List α) (h0 : 0 < (runs w).length) :
    runStart w ⟨0, h0⟩ = 0 := by simp [runStart]

theorem runStart_succ {α : Type*} [DecidableEq α] (w : List α) (k : ℕ)
    (hk : k + 1 < (runs w).length) :
    runStart w ⟨k + 1, hk⟩ = runStart w ⟨k, by omega⟩ + runLen w ⟨k, by omega⟩ := by
  rw [runStart_def, runStart_def, runLen_def]
  change (((runs w).take (k + 1)).map List.length).sum =
    (((runs w).take k).map List.length).sum + ((runs w)[k]'(by omega)).length
  rw [List.take_succ_eq_append_getElem (by omega : k < (runs w).length),
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem runStart_add_runLen_le_length {α : Type*} [DecidableEq α] (w : List α)
    (h : Fin (runs w).length) : runStart w h + runLen w h ≤ w.length := by
  have hsum : (((runs w).take (h.1 + 1)).map List.length).sum ≤ ((runs w).map List.length).sum := by
    conv_rhs => rw [← List.take_append_drop (h.1 + 1) (runs w), List.map_append, List.sum_append]
    omega
  rw [List.take_succ_eq_append_getElem h.2, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton] at hsum
  have hflat : ((runs w).map List.length).sum = w.length := by
    rw [← List.length_flatten, flatten_runs]
  rw [runStart_def, runLen_def]; omega

theorem runStart_add_runLen_le_runStart_of_lt {α : Type*} [DecidableEq α] (w : List α)
    {h₁ h₂ : Fin (runs w).length} (hlt : h₁ < h₂) :
    runStart w h₁ + runLen w h₁ ≤ runStart w h₂ := by
  have hle : ∀ m (hm : m < (runs w).length), h₁.1 + 1 ≤ m →
      runStart w h₁ + runLen w h₁ ≤ runStart w ⟨m, hm⟩ := by
    intro m hm hstep
    induction m, hstep using Nat.le_induction with
    | base => rw [runStart_succ w h₁.1 hm]
    | succ k hk ih =>
      have h1 := ih (by omega); have h2 := runStart_succ w k hm; omega
  exact hle h₂.1 h₂.2 (by change h₁.1 < h₂.1 at hlt; omega)

private theorem sum_fin_getElem {l : List ℕ} : ∑ i : Fin l.length, l[i.1] = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change ∑ i : Fin (t.length + 1), (a :: t)[i.1] = (a :: t).sum
    rw [Fin.sum_univ_succ, List.sum_cons, ← ih]; rfl

theorem sum_runLen {α : Type*} [DecidableEq α] (w : List α) :
    ∑ h : Fin (runs w).length, runLen w h = w.length := by
  have hmap : ((runs w).map List.length).length = (runs w).length := List.length_map _
  have hsum : ∑ h : Fin (runs w).length, runLen w h = ((runs w).map List.length).sum := by
    rw [← sum_fin_getElem (l := (runs w).map List.length)]
    exact Fintype.sum_equiv (Fin.castOrderIso hmap.symm).toEquiv _ _ fun h ↦ by simp [runLen_def]
  rw [hsum, ← List.length_flatten, flatten_runs]

/-- The common letter of the $h$-th run of $w$. -/
def runLetter {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) : α :=
  (runs w)[h.1].head (ne_nil_of_mem_runs (List.getElem_mem h.2))

theorem runLetter_def {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) :
    runLetter w h = (runs w)[h.1].head (ne_nil_of_mem_runs (List.getElem_mem h.2)) := by rfl

theorem getElem_runs_eq_replicate {α : Type*} [DecidableEq α] (w : List α)
    (h : Fin (runs w).length) :
    (runs w)[h.1] = List.replicate (runLen w h) (runLetter w h) := by
  obtain ⟨a, r, hr, heq⟩ := exists_replicate_of_mem_runs (List.getElem_mem h.2)
  have hlet : runLetter w h = a := by
    rw [runLetter_def]; obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩; simp [heq]
  simp [runLen, heq, hlet]

theorem runLetter_ne_succ {α : Type*} [DecidableEq α] (w : List α) (k : ℕ)
    (hk : k + 1 < (runs w).length) :
    runLetter w ⟨k, by omega⟩ ≠ runLetter w ⟨k + 1, hk⟩ := by
  intro heq
  apply List.isChain_iff_getElem.mp (isChain_runs w) k hk
  have h1 := getElem_runs_eq_replicate w ⟨k, by omega⟩
  have h2 := getElem_runs_eq_replicate w ⟨k + 1, hk⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r, runLen w ⟨k, by omega⟩ = r + 1 :=
    ⟨runLen w ⟨k, by omega⟩ - 1, by have := one_le_runLen w ⟨k, by omega⟩; omega⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, runLen w ⟨k + 1, hk⟩ = r + 1 :=
    ⟨runLen w ⟨k + 1, hk⟩ - 1, by have := one_le_runLen w ⟨k + 1, hk⟩; omega⟩
  change ((runs w)[k]'(by omega)).head? = ((runs w)[k + 1]'hk).head?
  rw [h1, h2, hr₁, hr₂, heq]; simp [List.replicate_succ]

/-- Contiguous support in $\mathrm{Fin}\,|w|$ of the $h$-th run of $w$. -/
def runSupport {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) :
    Finset (Fin w.length) :=
  Finset.univ.filter (fun i : Fin w.length ↦ runStart w h ≤ i.1 ∧ i.1 < runStart w h + runLen w h)

theorem runSupport_def {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) :
    runSupport w h = Finset.univ.filter
      (fun i : Fin w.length ↦ runStart w h ≤ i.1 ∧ i.1 < runStart w h + runLen w h) := by rfl

@[simp, grind =]
theorem mem_runSupport_iff {α : Type*} [DecidableEq α] {w : List α} {h : Fin (runs w).length}
    {i : Fin w.length} :
    i ∈ runSupport w h ↔ runStart w h ≤ i.1 ∧ i.1 < runStart w h + runLen w h := by
  simp [runSupport]

@[simp, grind =]
theorem card_runSupport {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) :
    (runSupport w h).card = runLen w h := by
  have hbound := runStart_add_runLen_le_length w h
  symm; rw [← Fintype.card_fin (runLen w h), ← Finset.card_univ]
  refine Finset.card_bij (fun k _ ↦ (⟨runStart w h + k.1, by omega⟩ : Fin w.length))
    (fun k _ ↦ by simp)
    (fun k₁ _ k₂ _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; ext; omega)
    fun i hi ↦ ⟨⟨i.1 - runStart w h, by rw [mem_runSupport_iff] at hi; omega⟩, Finset.mem_univ _,
      by rw [mem_runSupport_iff] at hi; ext; dsimp; omega⟩

theorem isBlock_runSupport {α : Type*} [DecidableEq α] (w : List α) (h : Fin (runs w).length) :
    IsBlock (runSupport w h) := fun i j k hi hk hij hjk ↦ by
  rw [mem_runSupport_iff] at hi hk ⊢
  change i.1 ≤ j.1 at hij; change j.1 ≤ k.1 at hjk; omega

theorem disjoint_runSupport {α : Type*} [DecidableEq α] (w : List α)
    {h₁ h₂ : Fin (runs w).length} (hne : h₁ ≠ h₂) :
    Disjoint (runSupport w h₁) (runSupport w h₂) := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂; rw [mem_runSupport_iff] at hi₁ hi₂
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · have := runStart_add_runLen_le_runStart_of_lt w hlt; omega
  · exact hne rfl
  · have := runStart_add_runLen_le_runStart_of_lt w hgt; omega

theorem biUnion_runSupport {α : Type*} [DecidableEq α] (w : List α) :
    Finset.univ.biUnion (runSupport w) = Finset.univ := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_biUnion (fun h₁ _ h₂ _ hne ↦ disjoint_runSupport w hne)]
  simp only [card_runSupport, sum_runLen, Finset.card_univ, Fintype.card_fin, le_refl]

theorem getElem_eq_runLetter_of_mem_runSupport {α : Type*} [DecidableEq α] {w : List α}
    {h : Fin (runs w).length} {i : Fin w.length} (hi : i ∈ runSupport w h) :
    w[i.1] = runLetter w h := by
  rw [mem_runSupport_iff] at hi
  have hsplit : runs w = (runs w).take h.1 ++ (runs w)[h.1] :: (runs w).drop (h.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop h.1 (runs w), List.drop_eq_getElem_cons h.2]
  have hw : w = ((runs w).take h.1).flatten ++
      ((runs w)[h.1] ++ ((runs w).drop (h.1 + 1)).flatten) := by
    have hf := (flatten_runs w).symm; rw [hsplit, List.flatten_append, List.flatten_cons] at hf
    exact hf
  have hlen_pre : ((runs w).take h.1).flatten.length = runStart w h := by
    rw [List.length_flatten, runStart_def]
  have hget : w[i.1] = (runs w)[h.1][i.1 - runStart w h]'(by rw [← runLen_def]; omega) := by
    have h1 : w[i.1] = (((runs w).take h.1).flatten ++
        ((runs w)[h.1] ++ ((runs w).drop (h.1 + 1)).flatten))[i.1]'(by rw [← hw]; exact i.2) := by
      congr 1
    rw [h1, List.getElem_append_right (by omega),
      List.getElem_append_left (by rw [hlen_pre, ← runLen_def]; omega)]
    congr 1; omega
  rw [hget]; simp [getElem_runs_eq_replicate w h]

theorem exists_unique_mem_runSupport {α : Type*} [DecidableEq α] (w : List α)
    (i : Fin w.length) : ∃! h : Fin (runs w).length, i ∈ runSupport w h := by
  have hmem : i ∈ Finset.univ.biUnion (runSupport w) := by
    rw [biUnion_runSupport]; exact Finset.mem_univ i
  obtain ⟨h, _, hi⟩ := Finset.mem_biUnion.mp hmem
  exact ⟨h, hi, fun h' hi' ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (disjoint_runSupport w hne) hi' hi⟩

/-- Index of the unique run of $w$ containing position $i \in \mathrm{Fin}\,|w|$. -/
def runIndexOf {α : Type*} [DecidableEq α] (w : List α) (i : Fin w.length) :
    Fin (runs w).length :=
  Finset.choose (fun h ↦ i ∈ runSupport w h) Finset.univ
    (by simpa using exists_unique_mem_runSupport w i)

theorem runIndexOf_def {α : Type*} [DecidableEq α] (w : List α) (i : Fin w.length) :
    runIndexOf w i = Finset.choose (fun h ↦ i ∈ runSupport w h) Finset.univ
      (by simpa using exists_unique_mem_runSupport w i) := by rfl

theorem mem_runSupport_runIndexOf {α : Type*} [DecidableEq α] (w : List α) (i : Fin w.length) :
    i ∈ runSupport w (runIndexOf w i) :=
  (Finset.choose_spec (fun h ↦ i ∈ runSupport w h) Finset.univ
    (by simpa using exists_unique_mem_runSupport w i)).2

/-- Position $i$ lies in the support of run $h$ if and only if $h$ is the run index of $i$. -/
@[grind =]
theorem mem_runSupport_iff_runIndexOf_eq {α : Type*} [DecidableEq α] {w : List α}
    {h : Fin (runs w).length} {i : Fin w.length} :
    i ∈ runSupport w h ↔ runIndexOf w i = h :=
  ⟨(exists_unique_mem_runSupport w i).unique (mem_runSupport_runIndexOf w i),
    fun heq ↦ heq ▸ mem_runSupport_runIndexOf w i⟩

theorem monotone_runIndexOf {α : Type*} [DecidableEq α] (w : List α) :
    Monotone (runIndexOf w) := fun i j hij ↦ by
  by_contra hnot
  have hi := mem_runSupport_iff.mp (mem_runSupport_runIndexOf w i)
  have hj := mem_runSupport_iff.mp (mem_runSupport_runIndexOf w j)
  have := runStart_add_runLen_le_runStart_of_lt w (lt_of_not_ge hnot)
  change i.1 ≤ j.1 at hij; omega

theorem surjective_runIndexOf {α : Type*} [DecidableEq α] (w : List α) :
    Function.Surjective (runIndexOf w) := fun h ↦ by
  have hpos : 0 < (runSupport w h).card := by rw [card_runSupport]; exact one_le_runLen w h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, mem_runSupport_iff_runIndexOf_eq.mp hi⟩

@[simp, grind =]
theorem getElem_eq_runLetter_runIndexOf {α : Type*} [DecidableEq α] (w : List α)
    (i : Fin w.length) : w[i.1] = runLetter w (runIndexOf w i) :=
  getElem_eq_runLetter_of_mem_runSupport (mem_runSupport_runIndexOf w i)

theorem runIndexOf_eq_iff_of_succ {α : Type*} [DecidableEq α] (w : List α)
    {i j : Fin w.length} (hij : j.1 = i.1 + 1) :
    runIndexOf w i = runIndexOf w j ↔ w[i.1] = w[j.1] := by
  refine ⟨fun heq ↦ by rw [getElem_eq_runLetter_runIndexOf, getElem_eq_runLetter_runIndexOf, heq],
    fun hw ↦ ?_⟩
  rcases eq_or_lt_of_le (monotone_runIndexOf w (by change i.1 ≤ j.1; omega)) with heq | hlt
  · exact heq
  · have hi := mem_runSupport_iff.mp (mem_runSupport_runIndexOf w i)
    have hj := mem_runSupport_iff.mp (mem_runSupport_runIndexOf w j)
    have hstep := runStart_add_runLen_le_runStart_of_lt w hlt
    have hsucc : (runIndexOf w j).1 = (runIndexOf w i).1 + 1 := by
      by_contra hne
      have hlt2 : (⟨(runIndexOf w i).1 + 1, by omega⟩ : Fin (runs w).length) < runIndexOf w j := by
        change (runIndexOf w i).1 + 1 < (runIndexOf w j).1
        have : (runIndexOf w i).1 < (runIndexOf w j).1 := hlt; omega
      have hs1 : runStart w ⟨(runIndexOf w i).1 + 1, by omega⟩ =
          runStart w (runIndexOf w i) + runLen w (runIndexOf w i) :=
        runStart_succ w (runIndexOf w i).1 (by omega)
      have hs2 := runStart_add_runLen_le_runStart_of_lt w hlt2
      have hpos := one_le_runLen w ⟨(runIndexOf w i).1 + 1, by omega⟩; omega
    have hne_let := runLetter_ne_succ w (runIndexOf w i).1 (by have := (runIndexOf w j).2; omega)
    have hlet_eq : runLetter w ⟨(runIndexOf w i).1 + 1, by have := (runIndexOf w j).2; omega⟩ =
        runLetter w (runIndexOf w j) := by congr 1; ext; exact hsucc.symm
    rw [hlet_eq] at hne_let
    rw [getElem_eq_runLetter_runIndexOf, getElem_eq_runLetter_runIndexOf] at hw
    exact absurd hw hne_let

/-- A word $w$ is dull if every run of $w$ has even length. -/
def IsDullWord {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∀ u ∈ runs w, Even u.length

theorem isDullWord_def {α : Type*} [DecidableEq α] (w : List α) :
    IsDullWord w ↔ ∀ u ∈ runs w, Even u.length := by rfl

@[simp, grind =]
theorem isDullWord_iff {α : Type*} [DecidableEq α] (w : List α) :
    IsDullWord w ↔ ∀ u ∈ runs w, Even u.length := by rfl

theorem IsDullWord.isShuffleSquare {α : Type*} [DecidableEq α] {w : List α}
    (h : IsDullWord w) : IsShuffleSquare w := by
  have hsuff : ∀ us : List (List α),
      (∀ u ∈ us, (∃ a r, 1 ≤ r ∧ u = List.replicate r a) ∧ Even u.length) →
      IsShuffleSquare us.flatten := fun us hus ↦ by
    induction us with
    | nil => exact isShuffleSquare_nil
    | cons u rest ih =>
      rw [List.flatten_cons]
      refine IsShuffleSquare.append ?_ (ih fun v hv ↦ hus v (List.mem_cons_of_mem u hv))
      obtain ⟨⟨a, r, hr, rfl⟩, heven⟩ := hus u List.mem_cons_self
      simp only [List.length_replicate] at heven; obtain ⟨m, rfl⟩ := heven
      exact IsSquareWord.isShuffleSquare
        ((isSquareWord_def _).mpr ⟨List.replicate m a, by simp; omega, List.replicate_add m m a⟩)
  rw [← flatten_runs w]
  exact hsuff (runs w) fun u hu ↦ ⟨exists_replicate_of_mem_runs hu, h u hu⟩

theorem IsDullWord.isEvenWord {α : Type*} [DecidableEq α] {w : List α} (h : IsDullWord w) :
    IsEvenWord w := h.isShuffleSquare.isEvenWord

end Papers.arxiv_2503_22043
