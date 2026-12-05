module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly Lynch, Michael Weselcouch,
   "Generalized Hockey Stick Theorem", arXiv:2506.16463 (v1), https://arxiv.org/abs/2506.16463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import PaperLib.Combinatorics.Young.ImmaculateTableau
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort

/-!
# Core Definitions for the Generalized Hockey Stick Theorem

This module defines the combinatorial objects for Molly Lynch and Michael Weselcouch,
*Generalized Hockey Stick Theorem* (`arXiv:2506.16463`): sign-reversing involutions, composition
signs and surgical operations, bounded-part compositions `c(k, r)` and `\mathcal{C}(k, r)`,
labeled tableaux `\Lambda(\alpha, r)`, lattice sequences `\mathcal{L}(m, n)` with statistics
`\omega_\eta`, `\gamma_\eta`, `\mu_\eta`, and labeled lattice sequences.
-/

public section

namespace Papers.arxiv_2506_16463

/-- A map `τ : α → α` is a sign-reversing involution on `S : Finset α` with weight `wt : α → ℤ`
if `τ` preserves `S`, is involutive on `S`, and negates `wt` on non-fixed points in `S`. -/
@[expose] def IsSignReversingInvolution {α : Type*} (S : Finset α) (wt : α → ℤ) (τ : α → α) :
    Prop :=
  (∀ x ∈ S, τ x ∈ S) ∧ (∀ x ∈ S, τ (τ x) = x) ∧ (∀ x ∈ S, τ x ≠ x → wt (τ x) = -wt x)

/-- The sign `(-1) ^ (|α| - ℓ(α))` of a composition represented as a `List ℕ`. -/
@[expose] def compSign (α : List ℕ) : ℤ := (-1 : ℤ) ^ (α.sum - α.length)

/-- Adding `1` to the first part of a nonempty composition (`α^→`), returning `[]` on `[]`. -/
@[expose] def compRight : List ℕ → List ℕ
  | [] => []
  | a :: as => (a + 1) :: as

/-- Prepending a new first part equal to `2` (`α^↑`). -/
@[expose] def compUp (α : List ℕ) : List ℕ := 2 :: α

/-- Decreasing the first part by `1` if `α₁ > 2`, or dropping it if `α₁ ≤ 2` (`α^↙`). -/
@[expose] def compDiagDown : List ℕ → List ℕ
  | [] => []
  | a :: as => if 2 < a then (a - 1) :: as else as

/-- The finite set `c(k, r)` of compositions of `k` whose parts all lie in `{2, ..., r + 1}`. -/
@[expose] def boundedPartCompositions (k r : ℕ) : Finset (List ℕ) :=
  (Combinatorics.posCompositions k).filter fun α ↦ ∀ a ∈ α, 2 ≤ a ∧ a ≤ r + 1

/-- The finite set `C(k, r)` of compositions of size at most `k` with parts in `{2, ..., r + 1}`. -/
@[expose] def boundedCompositions (k r : ℕ) : Finset (List ℕ) :=
  (Finset.range (k + 1)).biUnion fun j ↦ boundedPartCompositions j r

/-- A labeled tableau, represented by the finite sets of labels in each row (excluding the empty
first box of each row). -/
@[ext]
structure LabeledTableau where
  /-- The finite set of labels in each row, excluding the empty first box. -/
  rows : List (Finset ℕ)
  deriving DecidableEq

namespace LabeledTableau

/-- The composition shape `α` of `t`, where row `i` has `s.card + 1` boxes. -/
@[expose] def shape (t : LabeledTableau) : List ℕ := t.rows.map fun s ↦ s.card + 1
/-- The sign `compSign t.shape` of a labeled tableau `t`. -/
@[expose] def sign (t : LabeledTableau) : ℤ := compSign t.shape
/-- The set of integer labels in `0`-indexed row `i` of `t` (`∅` if out of bounds). -/
@[expose] def rowSet (t : LabeledTableau) (i : ℕ) : Finset ℕ := t.rows.getD i ∅
/-- The number of boxes in `0`-indexed row `i` of `t` (`0` if out of bounds). -/
@[expose] def rowSize (t : LabeledTableau) (i : ℕ) : ℕ := t.shape.getD i 0
/-- The first (smallest) label in row `0` of `t` (`0` when row `0` has no labels),
corresponding to `\lambda_{1,1}`. -/
@[expose] def firstLabel (t : LabeledTableau) : ℕ :=
  match t.rows with
  | [] => 0
  | s :: _ => if h : s.Nonempty then s.min' h else 0
/-- The strictly increasing list of labels in row `i` of `t`. -/
@[expose] def rowSorted (t : LabeledTableau) (i : ℕ) : List ℕ := (t.rowSet i).sort (· ≤ ·)
/-- Box-wise filling value of `t` at `(i, j)`: `none` in column `0` or outside the diagram, and
`some ((t.rowSorted i)[j - 1])` for `1 ≤ j` inside row `i`. -/
@[expose] def diagramCellLabel (t : LabeledTableau) (p : ℕ × ℕ) : Option ℕ :=
  if p.2 = 0 then none else (t.rowSorted p.1)[p.2 - 1]?

end LabeledTableau

/-- Characterization of diagram box labelings of shape `α` with labels in `{0, ..., r - 1}`:
empty column `0`, `none` outside the diagram, labels `< r` inside non-first columns, and strictly
increasing entries along each row. -/
@[expose] def IsLabeledDiagramFilling (α : List ℕ) (r : ℕ) (f : ℕ × ℕ → Option ℕ) : Prop :=
  (∀ i, f (i, 0) = none) ∧
    (∀ i j, ¬ (i < α.length ∧ j < α.getD i 0) → f (i, j) = none) ∧
    (∀ i j, i < α.length → 1 ≤ j → j < α.getD i 0 → ∃ x < r, f (i, j) = some x) ∧
    (∀ i j₁ j₂ x₁ x₂, i < α.length → 1 ≤ j₁ → j₁ < j₂ → j₂ < α.getD i 0 →
      f (i, j₁) = some x₁ → f (i, j₂) = some x₂ → x₁ < x₂)

/-- Box-labeling predicate directly on the canonical composition Young diagram `c.compDiagram`. -/
@[expose] def IsCompDiagramFilling {k : ℕ} (c : Composition k) (r : ℕ)
    (f : c.compDiagram → Option ℕ) : Prop :=
  (∀ (i : ℕ) (h : (i, 0) ∈ c.compDiagram), f ⟨(i, 0), h⟩ = none) ∧
    (∀ (i j : ℕ) (h : (i, j) ∈ c.compDiagram), 1 ≤ j → ∃ x < r, f ⟨(i, j), h⟩ = some x) ∧
    (∀ (i j₁ j₂ x₁ x₂ : ℕ) (h₁ : (i, j₁) ∈ c.compDiagram) (h₂ : (i, j₂) ∈ c.compDiagram),
      1 ≤ j₁ → j₁ < j₂ → f ⟨(i, j₁), h₁⟩ = some x₁ → f ⟨(i, j₂), h₂⟩ = some x₂ → x₁ < x₂)

/-- The finite set `\Lambda(\alpha, r)` of labeled tableaux of shape `α` with labels `< r`. -/
@[expose] def labeledTableaux : List ℕ → ℕ → Finset LabeledTableau
  | [], _ => {⟨[]⟩}
  | a :: as, r =>
    if 1 ≤ a then
      ((Finset.range r).powersetCard (a - 1)).biUnion fun s ↦
        (labeledTableaux as r).image fun t ↦ ⟨s :: t.rows⟩
    else ∅

/-- Prepending a new first row `{a}` (`\lambda \oplus a`). -/
@[expose] def tableauCons (t : LabeledTableau) (a : ℕ) : LabeledTableau := ⟨{a} :: t.rows⟩

/-- Inserting `a` into row `0` of `t` (`\lambda + a`), returning `⟨[]⟩` when `t` has no rows. -/
@[expose] def tableauInsertFirst (t : LabeledTableau) (a : ℕ) : LabeledTableau :=
  match t.rows with | [] => ⟨[]⟩ | s :: rest => ⟨insert a s :: rest⟩

/-- Removing the smallest label of row `0` if `t.rowSize 0 > 2`, or dropping row `0`
(`\lambda^↙`). -/
@[expose] def tableauDiagDown (t : LabeledTableau) : LabeledTableau :=
  match t.rows with
  | [] => ⟨[]⟩
  | s :: rest =>
    if h : 1 < s.card then ⟨s.erase (s.min' (Finset.card_pos.mp (by omega))) :: rest⟩
    else ⟨rest⟩

/-- A lattice sequence of width `m` is a weakly increasing finite sequence of natural numbers
`(L_0, L_1, ..., L_{m+1})` of length `m + 2 >= 2` starting at `L_0 = 0`. -/
@[ext]
structure LatticeSequence where
  /-- The underlying sequence of natural numbers. -/
  entries : List ℕ
  /-- A lattice sequence has at least two entries (representing width `>= 0`). -/
  two_le_length : 2 ≤ entries.length
  /-- The initial entry `L_0` is `0`. -/
  head_eq_zero : entries.head (by intro h; simp [h] at two_le_length) = 0
  /-- Entries are weakly increasing. -/
  monotone : entries.Pairwise (· ≤ ·)
  deriving DecidableEq

namespace LatticeSequence

/-- The width of a lattice sequence `L`, defined as `L.entries.length - 2`. -/
@[expose] def width (L : LatticeSequence) : ℕ := L.entries.length - 2

/-- The height of a lattice sequence `L`, defined as its final entry `L_{m+1}`. -/
@[expose] def height (L : LatticeSequence) : ℕ :=
  L.entries.getLast (by intro h; have := L.two_le_length; simp [h] at this)

/-- The `i`-th entry `L_i` of a lattice sequence `L`, defaulting to `0` out of bounds. -/
@[expose] def entry (L : LatticeSequence) (i : ℕ) : ℕ := L.entries.getD i 0

/-- The contiguous slice `L_{[i, j]} = (L_i, L_{i+1}, ..., L_j)`. -/
@[expose] def subseq (L : LatticeSequence) (i j : ℕ) : List ℕ :=
  (L.entries.drop i).take (j + 1 - i)

/-- The suffix `L_{[i, ...]} = (L_i, L_{i+1}, ..., L_{m+1})`. -/
@[expose] def suffix (L : LatticeSequence) (i : ℕ) : List ℕ := L.entries.drop i

end LatticeSequence

/-- Shift every entry of a sequence upward by `a`. -/
@[expose] def shiftAdd (s : List ℕ) (a : ℕ) : List ℕ := s.map (· + a)

/-- Shift every entry of a sequence downward by `a` (truncated at `0`). -/
@[expose] def shiftSub (s : List ℕ) (a : ℕ) : List ℕ := s.map (· - a)

private theorem mem_entries_le_height_aux (L : LatticeSequence) {x : ℕ} (hx : x ∈ L.entries) :
    x ≤ L.height := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hne : L.entries ≠ [] := by intro h; have := L.two_le_length; simp [h] at this
  rw [LatticeSequence.height, List.getLast_eq_getElem]
  rcases Nat.eq_or_lt_of_le (show i ≤ L.entries.length - 1 by omega) with h | h
  · simp [h]
  · exact List.pairwise_iff_getElem.mp L.monotone i (L.entries.length - 1) hi (by omega) h

/-- Append a final entry `max L.height n` to a lattice sequence `L`. -/
@[expose] def LatticeSequence.snocClamp (L : LatticeSequence) (n : ℕ) : LatticeSequence where
  entries := L.entries ++ [max L.height n]
  two_le_length := by
    have := L.two_le_length; simp only [List.length_append, List.length_singleton]; omega
  head_eq_zero := by
    have hpos : 0 < L.entries.length := by have := L.two_le_length; omega
    have hne : L.entries ≠ [] := by intro h; simp [h] at hpos
    rw [List.head_eq_getElem, List.getElem_append_left hpos, ← List.head_eq_getElem hne]
    exact L.head_eq_zero
  monotone := by
    rw [List.pairwise_append]
    refine ⟨L.monotone, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    exact le_trans (mem_entries_le_height_aux L hx) (le_max_left _ _)

/-- Auxiliary recursive builder for `\mathcal{L}(m, n)`. -/
@[expose] def latticeSequencesAux : ℕ → ℕ → Finset LatticeSequence
  | 0, n => {⟨[0, n], by simp, by simp, by simp⟩}
  | m + 1, n =>
    (Finset.range (n + 1)).biUnion fun a ↦
      (latticeSequencesAux m a).image fun L ↦ L.snocClamp n

/-- The finite set `\mathcal{L}(m, n)` of lattice sequences of width `m` and height `n`. -/
irreducible_def latticeSequences (m n : ℕ) : Finset LatticeSequence :=
  latticeSequencesAux m n

/-- The ascent set of a raw sequence `s : List ℕ`. -/
@[expose] def ascentSetList (s : List ℕ) : Finset ℕ :=
  (Finset.range (s.length - 1)).filter fun i ↦ s.getD i 0 < s.getD (i + 1) 0

/-- The ascent set `\mathrm{asc}(L)` of a lattice sequence `L`. -/
@[expose] def LatticeSequence.ascentSet (L : LatticeSequence) : Finset ℕ :=
  ascentSetList L.entries

/-- The number `\omega_\eta(L) = L_{\eta+1} - L_\eta` of vertical steps on `x = \eta`. -/
@[expose] def LatticeSequence.omega (η : ℕ) (L : LatticeSequence) : ℕ :=
  L.entry (η + 1) - L.entry η

/-- The horizontal position `\gamma_\eta(L)` of the rightmost vertical step strictly west of
`x = \eta`, or `-1` if no such vertical step exists. -/
@[expose] def LatticeSequence.gamma (η : ℕ) (L : LatticeSequence) : ℤ :=
  let S := ascentSetList (L.subseq 0 η)
  if h : S.Nonempty then (S.max' h : ℤ) else -1

/-- The shelf length `\mu_\eta(L) = \eta - 1 - \gamma_\eta(L)`. -/
@[expose] def LatticeSequence.mu (η : ℕ) (L : LatticeSequence) : ℕ :=
  let S := ascentSetList (L.subseq 0 η)
  if h : S.Nonempty then η - 1 - S.max' h else η

/-- The finite set of labeled lattice sequences of type `(k, n, r)`. -/
@[expose] def labeledLatticeSequences (k n r : ℕ) : Finset (LabeledTableau × LatticeSequence) :=
  (boundedCompositions k r).biUnion fun α ↦
    (labeledTableaux α r) ×ˢ (latticeSequences (r * k + n + 1 + α.length) (k - α.sum))

/-- The pivot index `\nu(\lambda, L) = \eta - 1 - r \omega_\eta(L) - \lambda_{1, 1}`, where
`\eta = r k + n + 1`. -/
@[expose] def nu (k n r : ℕ) (t : LabeledTableau) (L : LatticeSequence) : ℕ :=
  (r * k + n + 1) - 1 - r * L.omega (r * k + n + 1) - t.firstLabel

end Papers.arxiv_2506_16463
