module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Vanderkam, "A Computational Proof of
   the Highest-Scoring Boggle Board", arXiv:2507.02117, https://arxiv.org/abs/2507.02117.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02117.Boggle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith

/-!
# Sum/Choice Trees, Orderly Bounds, Merging, and Branching

This module formalizes the Sum/Choice tree data structure and all tree-level lemmas and theorems
from Dan Vanderkam, *"A Computational Proof of the Highest-Scoring Boggle Board"*
(`arXiv:2507.02117`):

- `SumNode` and `ChoiceNode` alternating tree structures, `ChoicePath`, and board compatibility
  `pathCompat` (`P ∈ B`), together with order-independence (`pathCompat_perm`).
- The Force evaluation `forceSum` / `forceChoice` (`F(T, B)`) and upper bound `upperBoundSum` /
  `upperBoundChoice` (`U(T)`), with `forceSum_le_upperBoundSum` (`F(T, B) ≤ U(T)`).
- `addWord` (Listing 3) and the additive container identity
  `F(add_word(T, P, pts), B) = F(T, B) + (pts if P ∈ B else 0)` (`forceSum_addWord`).
- Canonical cell orderliness (`OrderlyFrom`), insertion sorting of choice paths (`sortChoicePath`),
  and the `4 × 4` canonical cell order from Table 11 (`canonicalOrder4x4`).
- `buildTree` (Listing 4) and `buildTreeDedup` (Section "De-duplicated Multiboggle"), proving:
  - `F(buildTree(C), B) = M(B)` for all `B ∈ C` (hence independent of `C`),
  - `F(buildTreeDedup(C), B) = D(B)` for all `B ∈ C`,
  - `S(B) ≤ U(buildTree(C))` and `S(B) ≤ D(B) ≤ U(buildTreeDedup(C)) ≤ U(buildTree(C))`.
- Deep tree merging `mergeSum` / `mergeChoice` (Listing 5), proving
  `F(merge(T₁, T₂), B) = F(T₁, B) + F(T₂, B)` (`forceSum_mergeSum`), bound subadditivity
  `U(merge(T₁, T₂)) ≤ U(T₁) + U(T₂)`, and orderliness preservation.
- Orderly tree branching `branchOne` / `branch` (Listing 6), proving `F`-preservation on boards
  matching the chosen letter, bound monotonicity `U(branchOne o c l) ≤ U(o)`, orderliness
  advancement from rank `k` to `k + 1`, and collapse to a leaf `SumNode` once all cells are forced.
-/

public section

namespace Papers.arxiv_2507_02117

/-! ### Sum/Choice Tree Data Structure and Path Compatibility -/

universe u v

mutual
  /-- A Sum node in a Sum/Choice tree, storing local `points` and a list of `ChoiceNode`
  children whose evaluations are summed. -/
  inductive SumNode (ι : Type u) (α : Type v) where
    | mk (points : ℕ) (children : List (ChoiceNode ι α)) : SumNode ι α

  /-- A Choice node in a Sum/Choice tree, branching on the letter placed at `cell`. -/
  inductive ChoiceNode (ι : Type u) (α : Type v) where
    | mk (cell : ι) (children : List (α × SumNode ι α)) : ChoiceNode ι α
end

/-- Points directly stored on a `SumNode`. -/
@[expose] def SumNode.points {ι α : Type*} : SumNode ι α → ℕ
  | .mk pts _ => pts

/-- The `ChoiceNode` children of a `SumNode`. -/
@[expose] def SumNode.children {ι α : Type*} : SumNode ι α → List (ChoiceNode ι α)
  | .mk _ ch => ch

/-- Projection lemma for `SumNode.points` on `SumNode.mk`. -/
@[simp]
theorem SumNode.points_mk {ι α : Type*} (pts : ℕ) (ch : List (ChoiceNode ι α)) :
    (SumNode.mk pts ch).points = pts := rfl

/-- Projection lemma for `SumNode.children` on `SumNode.mk`. -/
@[simp]
theorem SumNode.children_mk {ι α : Type*} (pts : ℕ) (ch : List (ChoiceNode ι α)) :
    (SumNode.mk pts ch).children = ch := rfl

/-- The empty `SumNode` with `0` points and no children. -/
@[expose] def SumNode.empty {ι α : Type*} : SumNode ι α :=
  .mk 0 []

/-- The cell inspected by a `ChoiceNode`. -/
@[expose] def ChoiceNode.cell {ι α : Type*} : ChoiceNode ι α → ι
  | .mk c _ => c

/-- The letter-indexed `SumNode` children of a `ChoiceNode`. -/
@[expose] def ChoiceNode.children {ι α : Type*} : ChoiceNode ι α → List (α × SumNode ι α)
  | .mk _ ch => ch

/-- Projection lemma for `ChoiceNode.cell` on `ChoiceNode.mk`. -/
@[simp]
theorem ChoiceNode.cell_mk {ι α : Type*} (c : ι) (ch : List (α × SumNode ι α)) :
    (ChoiceNode.mk c ch).cell = c := rfl

/-- Projection lemma for `ChoiceNode.children` on `ChoiceNode.mk`. -/
@[simp]
theorem ChoiceNode.children_mk {ι α : Type*} (c : ι) (ch : List (α × SumNode ι α)) :
    (ChoiceNode.mk c ch).children = ch := rfl

/-- A choice path is a list of `(cell, letter)` assignments (`Path = list[(int, char)]`). -/
abbrev ChoicePath (ι α : Type*) := List (ι × α)

/-- Path compatibility `P ∈ B`: every `(cell, letter)` in `P` agrees with board `B`. -/
@[expose] def pathCompat {ι α : Type*} (P : ChoicePath ι α) (B : Board ι α) : Prop :=
  ∀ cl ∈ P, B cl.1 = cl.2

instance instDecidablePathCompat {ι α : Type*} [DecidableEq α]
    (P : ChoicePath ι α) (B : Board ι α) : Decidable (pathCompat P B) := by
  unfold pathCompat
  infer_instance

/-- The empty choice path is compatible with every board. -/
@[simp]
theorem pathCompat_nil {ι α : Type*} (B : Board ι α) :
    pathCompat ([] : ChoicePath ι α) B := by
  intro _ h
  simp at h

/-- Cons characterization of `pathCompat`. -/
theorem pathCompat_cons {ι α : Type*} {cell : ι} {letter : α} {rest : ChoicePath ι α}
    {B : Board ι α} :
    pathCompat ((cell, letter) :: rest) B ↔ B cell = letter ∧ pathCompat rest B := by
  simp [pathCompat]

/-- **Lemma (Order independence of `P ∈ B`):** path compatibility is invariant under permutations
of `P`. -/
theorem pathCompat_perm {ι α : Type*} {P₁ P₂ : ChoicePath ι α} (h : P₁.Perm P₂) (B : Board ι α) :
    pathCompat P₁ B ↔ pathCompat P₂ B :=
  ⟨fun h₁ cl hcl => h₁ cl (h.symm.subset hcl), fun h₂ cl hcl => h₂ cl (h.subset hcl)⟩

/-! ### Force Operation `F` and Upper Bound `U` -/

/-- Look up the child `SumNode` associated with letter `a` in a `ChoiceNode`'s child list. -/
@[expose] def lookupChild {ι α : Type*} [DecidableEq α] (a : α) :
    List (α × SumNode ι α) → Option (SumNode ι α)
  | [] => none
  | (k, s) :: rest => if k = a then some s else lookupChild a rest

/-- Looking up any letter in an empty child list returns `none`. -/
@[simp]
theorem lookupChild_nil {ι α : Type*} [DecidableEq α] (a : α) :
    lookupChild a ([] : List (α × SumNode ι α)) = none := rfl

/-- Looking up a letter in a cons child list tests the head key first. -/
theorem lookupChild_cons {ι α : Type*} [DecidableEq α] (a k : α) (s : SumNode ι α)
    (rest : List (α × SumNode ι α)) :
    lookupChild a ((k, s) :: rest) = if k = a then some s else lookupChild a rest := rfl

/-- Look up the first `ChoiceNode` for `cell` in a `SumNode`'s child list. -/
@[expose] def lookupChoice {ι α : Type*} [DecidableEq ι] (cell : ι) :
    List (ChoiceNode ι α) → Option (ChoiceNode ι α)
  | [] => none
  | c :: rest => if c.cell = cell then some c else lookupChoice cell rest

mutual
  /-- Force evaluation `F(n : SumNode, B) = n.points + ∑_{c ∈ n.children} F(c, B)`. -/
  @[expose] def forceSum {ι α : Type*} [DecidableEq α] : SumNode ι α → Board ι α → ℕ
    | .mk pts ch, B => pts + forceChoiceList ch B

  /-- Sum of `forceChoice` across a list of `ChoiceNode`s. -/
  @[expose] def forceChoiceList {ι α : Type*} [DecidableEq α] :
      List (ChoiceNode ι α) → Board ι α → ℕ
    | [], _ => 0
    | c :: cs, B => forceChoice c B + forceChoiceList cs B

  /-- Force evaluation `F(n : ChoiceNode, B)` selecting the child matching `B n.cell` (or `0`). -/
  @[expose] def forceChoice {ι α : Type*} [DecidableEq α] : ChoiceNode ι α → Board ι α → ℕ
    | .mk cell ch, B => forceLetterList (B cell) ch B

  /-- Force evaluation over a letter-child association list for target letter `a`. -/
  @[expose] def forceLetterList {ι α : Type*} [DecidableEq α] (a : α) :
      List (α × SumNode ι α) → Board ι α → ℕ
    | [], _ => 0
    | (k, s) :: rest, B => if k = a then forceSum s B else forceLetterList a rest B
end

/-- `forceLetterList` agrees with `lookupChild` followed by `forceSum`. -/
theorem forceLetterList_eq_lookup {ι α : Type*} [DecidableEq α] (a : α)
    (ch : List (α × SumNode ι α)) (B : Board ι α) :
    forceLetterList a ch B =
      match lookupChild a ch with
      | some s => forceSum s B
      | none => 0 := by
  induction ch with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, s⟩
    by_cases h : k = a
    · subst h; simp [forceLetterList, lookupChild]
    · simp [forceLetterList, lookupChild, h, ih]

/-- `forceChoice` selects the child matching `B c.cell` via `lookupChild`, or returns `0`. -/
theorem forceChoice_eq_lookup {ι α : Type*} [DecidableEq α]
    (cell : ι) (ch : List (α × SumNode ι α)) (B : Board ι α) :
    forceChoice (ChoiceNode.mk cell ch) B =
      match lookupChild (B cell) ch with
      | some s => forceSum s B
      | none => 0 :=
  forceLetterList_eq_lookup (B cell) ch B

/-- `forceChoiceList` equals the list sum of `forceChoice`. -/
theorem forceChoiceList_eq_sum {ι α : Type*} [DecidableEq α]
    (cs : List (ChoiceNode ι α)) (B : Board ι α) :
    forceChoiceList cs B = (cs.map fun c => forceChoice c B).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [forceChoiceList, ih]

/-- `forceChoiceList` distributes over list append. -/
@[simp]
theorem forceChoiceList_append {ι α : Type*} [DecidableEq α]
    (cs₁ cs₂ : List (ChoiceNode ι α)) (B : Board ι α) :
    forceChoiceList (cs₁ ++ cs₂) B = forceChoiceList cs₁ B + forceChoiceList cs₂ B := by
  simp [forceChoiceList_eq_sum]

/-- `forceSum` of the empty `SumNode` is `0`. -/
@[simp]
theorem forceSum_empty {ι α : Type*} [DecidableEq α] (B : Board ι α) :
    forceSum (SumNode.empty : SumNode ι α) B = 0 :=
  rfl

mutual
  /-- Upper bound `U(n : SumNode) = n.points + ∑_{c ∈ n.children} U(c)`. -/
  @[expose] def upperBoundSum {ι α : Type*} : SumNode ι α → ℕ
    | .mk pts ch => pts + upperBoundChoiceList ch

  /-- Sum of `upperBoundChoice` across a list of `ChoiceNode`s. -/
  @[expose] def upperBoundChoiceList {ι α : Type*} : List (ChoiceNode ι α) → ℕ
    | [] => 0
    | c :: cs => upperBoundChoice c + upperBoundChoiceList cs

  /-- Upper bound `U(n : ChoiceNode) = max_{(_, s) ∈ n.children} U(s)`. -/
  @[expose] def upperBoundChoice {ι α : Type*} : ChoiceNode ι α → ℕ
    | .mk _ ch => upperBoundLetterList ch

  /-- Maximum of `upperBoundSum` over a letter-child association list. -/
  @[expose] def upperBoundLetterList {ι α : Type*} : List (α × SumNode ι α) → ℕ
    | [] => 0
    | (_, s) :: rest => max (upperBoundSum s) (upperBoundLetterList rest)
end

/-- `upperBoundChoiceList` equals the list sum of `upperBoundChoice`. -/
theorem upperBoundChoiceList_eq_sum {ι α : Type*} (cs : List (ChoiceNode ι α)) :
    upperBoundChoiceList cs = (cs.map upperBoundChoice).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [upperBoundChoiceList, ih]

/-- `upperBoundChoiceList` distributes over list append. -/
@[simp]
theorem upperBoundChoiceList_append {ι α : Type*} (cs₁ cs₂ : List (ChoiceNode ι α)) :
    upperBoundChoiceList (cs₁ ++ cs₂) = upperBoundChoiceList cs₁ + upperBoundChoiceList cs₂ := by
  simp [upperBoundChoiceList_eq_sum]

/-- `upperBoundSum` of the empty `SumNode` is `0`. -/
@[simp]
theorem upperBoundSum_empty {ι α : Type*} :
    upperBoundSum (SumNode.empty : SumNode ι α) = 0 :=
  rfl

/-- Every entry in a letter-child list has `upperBoundSum` bounded by `upperBoundLetterList`. -/
theorem upperBoundSum_le_upperBoundLetterList {ι α : Type*} {a : α} {s : SumNode ι α}
    {ch : List (α × SumNode ι α)} (h : (a, s) ∈ ch) :
    upperBoundSum s ≤ upperBoundLetterList ch := by
  induction ch with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k, t⟩
    rcases List.mem_cons.1 h with hEq | htl
    · rcases Prod.mk.inj hEq with ⟨_, rfl⟩
      exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- Lookup membership lemma for `lookupChild`. -/
theorem mem_of_lookupChild_eq_some {ι α : Type*} [DecidableEq α] {a : α} {s : SumNode ι α}
    {ch : List (α × SumNode ι α)} (h : lookupChild a ch = some s) :
    (a, s) ∈ ch := by
  induction ch with
  | nil => simp [lookupChild] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, t⟩
    simp only [lookupChild] at h
    split_ifs at h with hka
    · subst hka
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Lookup membership lemma for `lookupChoice`. -/
theorem mem_of_lookupChoice_eq_some {ι α : Type*} [DecidableEq ι] {cell : ι} {c : ChoiceNode ι α}
    {cs : List (ChoiceNode ι α)} (h : lookupChoice cell cs = some c) :
    c ∈ cs ∧ c.cell = cell := by
  induction cs with
  | nil => simp [lookupChoice] at h
  | cons hd tl ih =>
    simp only [lookupChoice] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact ⟨List.mem_cons_self, hc⟩
    · obtain ⟨hm, heq⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, heq⟩

mutual
  /-- **Lemma (`U(T) ≥ F(T, B)`):** the upper bound `U` dominates the Force evaluation `F` on
  every `SumNode` and every board `B`. -/
  theorem forceSum_le_upperBoundSum {ι α : Type*} [DecidableEq α]
      (T : SumNode ι α) (B : Board ι α) :
      forceSum T B ≤ upperBoundSum T := by
    cases T with
    | mk pts ch =>
      simp only [forceSum, upperBoundSum]
      exact Nat.add_le_add_left (forceChoiceList_le_upperBoundChoiceList ch B) pts

  /-- `forceChoiceList` is bounded by `upperBoundChoiceList`. -/
  theorem forceChoiceList_le_upperBoundChoiceList {ι α : Type*} [DecidableEq α]
      (cs : List (ChoiceNode ι α)) (B : Board ι α) :
      forceChoiceList cs B ≤ upperBoundChoiceList cs := by
    cases cs with
    | nil => exact le_rfl
    | cons c cs =>
      simp only [forceChoiceList, upperBoundChoiceList]
      exact Nat.add_le_add (forceChoice_le_upperBoundChoice c B)
        (forceChoiceList_le_upperBoundChoiceList cs B)

  /-- **Lemma (`U(c) ≥ F(c, B)`):** `U` dominates `F` on every `ChoiceNode` and every board `B`. -/
  theorem forceChoice_le_upperBoundChoice {ι α : Type*} [DecidableEq α]
      (c : ChoiceNode ι α) (B : Board ι α) :
      forceChoice c B ≤ upperBoundChoice c := by
    cases c with
    | mk cell ch =>
      exact forceLetterList_le_upperBoundLetterList (B cell) ch B

  /-- `forceLetterList` is bounded by `upperBoundLetterList`. -/
  theorem forceLetterList_le_upperBoundLetterList {ι α : Type*} [DecidableEq α] (a : α)
      (ch : List (α × SumNode ι α)) (B : Board ι α) :
      forceLetterList a ch B ≤ upperBoundLetterList ch := by
    cases ch with
    | nil => exact le_rfl
    | cons hd tl =>
      rcases hd with ⟨k, s⟩
      simp only [forceLetterList, upperBoundLetterList]
      split_ifs
      · exact (forceSum_le_upperBoundSum s B).trans (le_max_left _ _)
      · exact (forceLetterList_le_upperBoundLetterList a tl B).trans (le_max_right _ _)
end

/-! ### Listing 3 (`add_word`) and Additive Container Lemma -/

/-- Update or insert a letter child in a `ChoiceNode`'s child list. -/
@[expose] def updateLetter {ι α : Type*} [DecidableEq α]
    (letter : α) (f : SumNode ι α → SumNode ι α) :
    List (α × SumNode ι α) → List (α × SumNode ι α)
  | [] => [(letter, f SumNode.empty)]
  | (l, s) :: rest =>
    if l = letter then (l, f s) :: rest else (l, s) :: updateLetter letter f rest

/-- Update or insert a cell's `ChoiceNode` in a `SumNode`'s child list. -/
@[expose] def updateChoice {ι α : Type*} [DecidableEq ι]
    (cell : ι) (f : List (α × SumNode ι α) → List (α × SumNode ι α)) :
    List (ChoiceNode ι α) → List (ChoiceNode ι α)
  | [] => [ChoiceNode.mk cell (f [])]
  | .mk c ch :: rest =>
    if c = cell then .mk c (f ch) :: rest else .mk c ch :: updateChoice cell f rest

/-- Listing 3 (`add_word`): insert a choice path `P` with score `pts` into a `SumNode`. -/
@[expose] def addWord {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (node : SumNode ι α) : ChoicePath ι α → ℕ → SumNode ι α
  | [], pts => .mk (node.points + pts) node.children
  | (cell, letter) :: rest, pts =>
    .mk node.points
      (updateChoice cell (updateLetter letter (fun s => addWord s rest pts)) node.children)

private theorem lookupChild_updateLetter_self {ι α : Type*} [DecidableEq α]
    (letter : α) (f : SumNode ι α → SumNode ι α) (ch : List (α × SumNode ι α)) :
    lookupChild letter (updateLetter letter f ch) =
      some (f ((lookupChild letter ch).getD SumNode.empty)) := by
  induction ch with
  | nil => simp [updateLetter, lookupChild]
  | cons hd tl ih =>
    rcases hd with ⟨l, s⟩
    by_cases h : l = letter
    · subst h; simp [updateLetter, lookupChild]
    · simp [updateLetter, lookupChild, h, ih]

private theorem lookupChild_updateLetter_ne {ι α : Type*} [DecidableEq α]
    {a letter : α} (hne : a ≠ letter) (f : SumNode ι α → SumNode ι α)
    (ch : List (α × SumNode ι α)) :
    lookupChild a (updateLetter letter f ch) = lookupChild a ch := by
  induction ch with
  | nil => simp [updateLetter, lookupChild, hne.symm]
  | cons hd tl ih =>
    rcases hd with ⟨l, s⟩
    by_cases hl : l = letter
    · subst hl; simp [updateLetter, lookupChild, hne.symm]
    · by_cases ha : l = a
      · subst ha; simp [updateLetter, lookupChild, hl]
      · simp [updateLetter, lookupChild, hl, ha, ih]

private theorem lookupChoice_updateChoice_self {ι α : Type*} [DecidableEq ι]
    (cell : ι) (f : List (α × SumNode ι α) → List (α × SumNode ι α))
    (cs : List (ChoiceNode ι α)) :
    lookupChoice cell (updateChoice cell f cs) =
      some (ChoiceNode.mk cell
        (f ((lookupChoice cell cs).map ChoiceNode.children |>.getD []))) := by
  induction cs with
  | nil => simp [updateChoice, lookupChoice, ChoiceNode.cell]
  | cons c rest ih =>
    cases c with
    | mk c₀ ch =>
      by_cases h : c₀ = cell
      · subst h; simp [updateChoice, lookupChoice, ChoiceNode.cell, ChoiceNode.children]
      · simp [updateChoice, lookupChoice, ChoiceNode.cell, h, ih]

private theorem lookupChoice_updateChoice_ne {ι α : Type*} [DecidableEq ι]
    {c' cell : ι} (hne : c' ≠ cell)
    (f : List (α × SumNode ι α) → List (α × SumNode ι α))
    (cs : List (ChoiceNode ι α)) :
    lookupChoice c' (updateChoice cell f cs) = lookupChoice c' cs := by
  induction cs with
  | nil => simp [updateChoice, lookupChoice, ChoiceNode.cell, hne.symm]
  | cons c rest ih =>
    cases c with
    | mk c₀ ch =>
      by_cases hc : c₀ = cell
      · subst hc; simp [updateChoice, lookupChoice, ChoiceNode.cell, hne.symm]
      · by_cases hc' : c₀ = c'
        · subst hc'; simp [updateChoice, lookupChoice, ChoiceNode.cell, hc]
        · simp [updateChoice, lookupChoice, ChoiceNode.cell, hc, hc', ih]

private theorem forceChoice_updateLetter {ι α : Type*} [DecidableEq α]
    (cell : ι) (letter : α) (f : SumNode ι α → SumNode ι α) (δ : ℕ) (B : Board ι α)
    (hf : ∀ s, forceSum (f s) B = forceSum s B + δ) (ch : List (α × SumNode ι α)) :
    forceChoice (ChoiceNode.mk cell (updateLetter letter f ch)) B =
      forceChoice (ChoiceNode.mk cell ch) B + if B cell = letter then δ else 0 := by
  rw [forceChoice_eq_lookup, forceChoice_eq_lookup]
  by_cases hEq : B cell = letter
  · simp only [hEq, ↓reduceIte, lookupChild_updateLetter_self]
    cases hlu : lookupChild letter ch with
    | none => simp [hf]
    | some s => simp [hf]
  · simp only [hEq, ↓reduceIte, lookupChild_updateLetter_ne hEq, Nat.add_zero]

private theorem forceChoiceList_updateChoice {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (cell : ι) (f : List (α × SumNode ι α) → List (α × SumNode ι α)) (δ : ℕ) (B : Board ι α)
    (hf : ∀ ch, forceChoice (ChoiceNode.mk cell (f ch)) B =
      forceChoice (ChoiceNode.mk cell ch) B + δ)
    (cs : List (ChoiceNode ι α)) :
    forceChoiceList (updateChoice cell f cs) B = forceChoiceList cs B + δ := by
  induction cs with
  | nil =>
    have h0 : forceChoice (ChoiceNode.mk cell ([] : List (α × SumNode ι α))) B = 0 := rfl
    simp [updateChoice, forceChoiceList, hf [], h0]
  | cons c rest ih =>
    cases c with
    | mk c₀ ch =>
      by_cases h : c₀ = cell
      · subst h
        simp only [updateChoice, ↓reduceIte, forceChoiceList, hf ch]
        omega
      · simp only [updateChoice, h, ↓reduceIte, forceChoiceList, ih]
        omega

/-- **Lemma (`F(add_word(T, P, points), B) = F(T, B) + (points if P ∈ B else 0)`):**
`addWord` increases the Force evaluation on `B` by `pts` if and only if `P` is compatible with `B`.
-/
theorem forceSum_addWord {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (T : SumNode ι α) (P : ChoicePath ι α) (pts : ℕ) (B : Board ι α) :
    forceSum (addWord T P pts) B = forceSum T B + if pathCompat P B then pts else 0 := by
  induction P generalizing T with
  | nil =>
    cases T with
    | mk p ch =>
      simp only [addWord, SumNode.points, SumNode.children, forceSum, pathCompat_nil, ↓reduceIte]
      omega
  | cons hd rest ih =>
    rcases hd with ⟨cell, letter⟩
    cases T with
    | mk p ch =>
      simp only [addWord, SumNode.points, SumNode.children, forceSum]
      have hstep := forceChoiceList_updateChoice cell
        (updateLetter letter (fun s => addWord s rest pts))
        (if B cell = letter then (if pathCompat rest B then pts else 0) else 0) B
        (fun lch => forceChoice_updateLetter cell letter (fun s => addWord s rest pts)
          (if pathCompat rest B then pts else 0) B (fun s => ih s) lch)
        ch
      rw [hstep]
      by_cases h1 : B cell = letter <;> by_cases h2 : pathCompat rest B <;>
        simp [pathCompat_cons, h1, h2]
      omega

/-- Folding `addWord` over a list of `(path, score)` entries sums the scores of all compatible
entries. -/
theorem forceSum_foldl_addWord {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (init : SumNode ι α) (items : List (ChoicePath ι α × ℕ)) (B : Board ι α) :
    forceSum (items.foldl (fun acc x => addWord acc x.1 x.2) init) B =
      forceSum init B +
        (items.map fun x => if pathCompat x.1 B then x.2 else 0).sum := by
  induction items generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, forceSum_addWord, List.map_cons, List.sum_cons]
    omega

/-! ### Well-Formedness, Pointwise Dominance, and Upper-Bound Monotonicity -/

mutual
  /-- A `SumNode` is well-formed if every `SumNode` in it has distinct cell indices among its
  children and every `ChoiceNode` has distinct letter keys among its children. -/
  def WellFormedTree {ι α : Type*} : SumNode ι α → Prop
    | .mk _ ch => (ch.map ChoiceNode.cell).Nodup ∧ ChoiceListWellFormed ch

  /-- Elementwise well-formedness of a list of `ChoiceNode`s. -/
  def ChoiceListWellFormed {ι α : Type*} : List (ChoiceNode ι α) → Prop
    | [] => True
    | c :: cs => ChoiceWellFormed c ∧ ChoiceListWellFormed cs

  /-- Well-formedness of a `ChoiceNode`: distinct letter keys and well-formed subtrees. -/
  def ChoiceWellFormed {ι α : Type*} : ChoiceNode ι α → Prop
    | .mk _ ch => (ch.map Prod.fst).Nodup ∧ LetterListWellFormed ch

  /-- Elementwise well-formedness of a letter-child association list. -/
  def LetterListWellFormed {ι α : Type*} : List (α × SumNode ι α) → Prop
    | [] => True
    | (_, s) :: rest => WellFormedTree s ∧ LetterListWellFormed rest
end

/-- The empty `SumNode` is well-formed. -/
theorem wellFormedTree_empty {ι α : Type*} :
    WellFormedTree (SumNode.empty : SumNode ι α) :=
  ⟨List.nodup_nil, trivial⟩

private theorem lookupChoice_of_mem_nodup {ι α : Type*} [DecidableEq ι]
    {cs : List (ChoiceNode ι α)} (hnodup : (cs.map ChoiceNode.cell).Nodup)
    {c : ChoiceNode ι α} (hc : c ∈ cs) :
    lookupChoice c.cell cs = some c := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.1 hc with rfl | hds
    · simp [lookupChoice]
    · have hne : d.cell ≠ c.cell := fun h =>
        hnodup.1 (List.mem_map.2 ⟨c, hds, h.symm⟩)
      simp [lookupChoice, hne, ih hnodup.2 hds]

private theorem lookupChild_of_mem_nodup {ι α : Type*} [DecidableEq α]
    {ch : List (α × SumNode ι α)} (hnodup : (ch.map Prod.fst).Nodup)
    {a : α} {s : SumNode ι α} (hmem : (a, s) ∈ ch) :
    lookupChild a ch = some s := by
  induction ch with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, t⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.1 hmem with hEq | htl
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp [lookupChild]
    · have hne : k ≠ a := fun h =>
        hnodup.1 (List.mem_map.2 ⟨(a, s), htl, h.symm⟩)
      simp [lookupChild, hne, ih hnodup.2 htl]

private theorem map_fst_updateLetter_subset {ι α : Type*} [DecidableEq α]
    (letter : α) (f : SumNode ι α → SumNode ι α) (ch : List (α × SumNode ι α)) :
    ∀ x ∈ (updateLetter letter f ch).map Prod.fst, x = letter ∨ x ∈ ch.map Prod.fst := by
  induction ch with
  | nil =>
    intro x hx
    simp only [updateLetter, List.map_cons, List.map_nil, List.mem_singleton] at hx
    exact Or.inl hx
  | cons hd tl ih =>
    rcases hd with ⟨l, s⟩
    intro x hx
    by_cases h : l = letter
    · subst h
      simp only [updateLetter, ↓reduceIte, List.map_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr htl)
    · simp only [updateLetter, h, ↓reduceIte, List.map_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | htl
      · exact Or.inr (Or.inl rfl)
      · rcases ih x htl with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

private theorem nodup_map_fst_updateLetter {ι α : Type*} [DecidableEq α]
    (letter : α) (f : SumNode ι α → SumNode ι α)
    {ch : List (α × SumNode ι α)} (hnodup : (ch.map Prod.fst).Nodup) :
    ((updateLetter letter f ch).map Prod.fst).Nodup := by
  induction ch with
  | nil => simp [updateLetter]
  | cons hd tl ih =>
    rcases hd with ⟨l, s⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    by_cases h : l = letter
    · subst h
      simpa [updateLetter] using hnodup
    · simp only [updateLetter, h, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnodup.2⟩
      rcases map_fst_updateLetter_subset letter f tl l hmem with rfl | htl
      · exact h rfl
      · exact hnodup.1 htl

private theorem letterListWellFormed_updateLetter {ι α : Type*} [DecidableEq α]
    {letter : α} {f : SumNode ι α → SumNode ι α}
    (hf : ∀ s, WellFormedTree s → WellFormedTree (f s))
    {ch : List (α × SumNode ι α)} (hch : LetterListWellFormed ch) :
    LetterListWellFormed (updateLetter letter f ch) := by
  induction ch with
  | nil => exact ⟨hf _ wellFormedTree_empty, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨l, s⟩
    rcases hch with ⟨hs, htl⟩
    by_cases h : l = letter
    · subst h; simp only [updateLetter, ↓reduceIte]; exact ⟨hf s hs, htl⟩
    · simp only [updateLetter, h, ↓reduceIte]
      exact ⟨hs, ih htl⟩

private theorem map_cell_updateChoice_subset {ι α : Type*} [DecidableEq ι]
    (cell : ι) (f : List (α × SumNode ι α) → List (α × SumNode ι α))
    (cs : List (ChoiceNode ι α)) :
    ∀ x ∈ (updateChoice cell f cs).map ChoiceNode.cell,
      x = cell ∨ x ∈ cs.map ChoiceNode.cell := by
  induction cs with
  | nil =>
    intro x hx
    simp only [updateChoice, List.map_cons, List.map_nil, ChoiceNode.cell, List.mem_singleton] at hx
    exact Or.inl hx
  | cons c rest ih =>
    cases c with
    | mk c₀ ch =>
      intro x hx
      by_cases h : c₀ = cell
      · subst h
        simp only [updateChoice, ↓reduceIte, List.map_cons, ChoiceNode.cell, List.mem_cons] at hx ⊢
        rcases hx with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hrest)
      · simp only [updateChoice, h, ↓reduceIte, List.map_cons, ChoiceNode.cell, List.mem_cons]
          at hx ⊢
        rcases hx with rfl | hrest
        · exact Or.inr (Or.inl rfl)
        · rcases ih x hrest with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)

private theorem nodup_map_cell_updateChoice {ι α : Type*} [DecidableEq ι]
    (cell : ι) (f : List (α × SumNode ι α) → List (α × SumNode ι α))
    {cs : List (ChoiceNode ι α)} (hnodup : (cs.map ChoiceNode.cell).Nodup) :
    ((updateChoice cell f cs).map ChoiceNode.cell).Nodup := by
  induction cs with
  | nil => simp [updateChoice, ChoiceNode.cell]
  | cons c rest ih =>
    cases c with
    | mk c₀ ch =>
      simp only [List.map_cons, ChoiceNode.cell, List.nodup_cons] at hnodup
      by_cases h : c₀ = cell
      · subst h
        simpa [updateChoice, ChoiceNode.cell] using hnodup
      · simp only [updateChoice, h, ↓reduceIte, List.map_cons, ChoiceNode.cell, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnodup.2⟩
        rcases map_cell_updateChoice_subset cell f rest c₀ hmem with rfl | hrest
        · exact h rfl
        · exact hnodup.1 hrest

private theorem choiceListWellFormed_updateChoice {ι α : Type*} [DecidableEq ι]
    {cell : ι} {f : List (α × SumNode ι α) → List (α × SumNode ι α)}
    (hf : ∀ ch, (ch.map Prod.fst).Nodup → LetterListWellFormed ch →
      ((f ch).map Prod.fst).Nodup ∧ LetterListWellFormed (f ch))
    {cs : List (ChoiceNode ι α)} (hcs : ChoiceListWellFormed cs) :
    ChoiceListWellFormed (updateChoice cell f cs) := by
  induction cs with
  | nil => exact ⟨hf [] List.nodup_nil trivial, trivial⟩
  | cons c rest ih =>
    cases c with
    | mk c₀ ch =>
      rcases hcs with ⟨⟨hnd, hl⟩, hrest⟩
      by_cases h : c₀ = cell
      · subst h; simp only [updateChoice, ↓reduceIte]; exact ⟨hf ch hnd hl, hrest⟩
      · simp only [updateChoice, h, ↓reduceIte]
        exact ⟨⟨hnd, hl⟩, ih hrest⟩

/-- `addWord` preserves `WellFormedTree`. -/
theorem wellFormedTree_addWord {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {T : SumNode ι α} (hT : WellFormedTree T) (P : ChoicePath ι α) (pts : ℕ) :
    WellFormedTree (addWord T P pts) := by
  induction P generalizing T with
  | nil =>
    cases T with
    | mk p ch => exact hT
  | cons hd rest ih =>
    rcases hd with ⟨cell, letter⟩
    cases T with
    | mk p ch =>
      refine ⟨nodup_map_cell_updateChoice cell _ hT.1,
        choiceListWellFormed_updateChoice (fun lch hnd hlch =>
          ⟨nodup_map_fst_updateLetter letter _ hnd,
            letterListWellFormed_updateLetter (fun s hs => ih hs) hlch⟩) hT.2⟩

/-- Pointwise lookup-based dominance `SumDom T₁ T₂`: every points field and every reachable
`(cell, letter)` subtree in `T₁` is dominated by the corresponding node in `T₂`. -/
def SumDom {ι α : Type*} [DecidableEq ι] [DecidableEq α] :
    SumNode ι α → SumNode ι α → Prop
  | .mk p₁ c₁, .mk p₂ c₂ =>
    p₁ ≤ p₂ ∧
      ∀ cell x, lookupChoice cell c₁ = some x →
        ∃ y, lookupChoice cell c₂ = some y ∧
          ∀ a s₁, lookupChild a x.children = some s₁ →
            ∃ s₂, lookupChild a y.children = some s₂ ∧ SumDom s₁ s₂
termination_by T₁ _ => sizeOf T₁
decreasing_by
  have hx := List.sizeOf_lt_of_mem (mem_of_lookupChoice_eq_some ‹lookupChoice cell c₁ = some x›).1
  have hs := List.sizeOf_lt_of_mem (mem_of_lookupChild_eq_some ‹lookupChild a x.children = some s₁›)
  cases x
  simp only [ChoiceNode.children, SumNode.mk.sizeOf_spec, ChoiceNode.mk.sizeOf_spec,
    Prod.mk.sizeOf_spec] at hx hs ⊢
  omega

/-- Pointwise dominance `SumDom` is reflexive. -/
theorem sumDom_refl {ι α : Type*} [DecidableEq ι] [DecidableEq α] (T : SumNode ι α) :
    SumDom T T := by
  cases T with
  | mk p ch =>
    rw [SumDom]
    refine ⟨le_rfl, fun cell x hx => ⟨x, hx, fun a s hs => ⟨s, hs, ?_⟩⟩⟩
    exact sumDom_refl s
termination_by sizeOf T
decreasing_by
  have h1 := List.sizeOf_lt_of_mem (mem_of_lookupChoice_eq_some hx).1
  have h2 := List.sizeOf_lt_of_mem (mem_of_lookupChild_eq_some hs)
  cases x
  simp only [ChoiceNode.children, SumNode.mk.sizeOf_spec, ChoiceNode.mk.sizeOf_spec,
    Prod.mk.sizeOf_spec] at h1 h2 ⊢
  omega

private theorem sumDom_trans {ι α : Type*} [DecidableEq ι] [DecidableEq α] :
    ∀ {T₁ T₂ T₃ : SumNode ι α}, SumDom T₁ T₂ → SumDom T₂ T₃ → SumDom T₁ T₃
  | .mk p₁ c₁, .mk p₂ c₂, .mk p₃ c₃, h₁₂, h₂₃ => by
    rw [SumDom] at h₁₂ h₂₃ ⊢
    refine ⟨h₁₂.1.trans h₂₃.1, fun cell x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h₁₂.2 cell x hx
    obtain ⟨z, hz, hyz⟩ := h₂₃.2 cell y hy
    refine ⟨z, hz, fun a s₁ hs₁ => ?_⟩
    obtain ⟨s₂, hs₂, hd₁₂⟩ := hxy a s₁ hs₁
    obtain ⟨s₃, hs₃, hd₂₃⟩ := hyz a s₂ hs₂
    exact ⟨s₃, hs₃, sumDom_trans hd₁₂ hd₂₃⟩
termination_by T₁ _ _ => sizeOf T₁
decreasing_by
  have h1 := List.sizeOf_lt_of_mem (mem_of_lookupChoice_eq_some hx).1
  have h2 := List.sizeOf_lt_of_mem (mem_of_lookupChild_eq_some hs₁)
  cases x
  simp only [ChoiceNode.children, SumNode.mk.sizeOf_spec, ChoiceNode.mk.sizeOf_spec,
    Prod.mk.sizeOf_spec] at h1 h2 ⊢
  omega

private theorem sumDom_empty_left {ι α : Type*} [DecidableEq ι] [DecidableEq α] (T : SumNode ι α) :
    SumDom SumNode.empty T := by
  cases T with
  | mk p ch =>
    rw [SumNode.empty, SumDom]
    exact ⟨Nat.zero_le p, fun _ _ h => by simp [lookupChoice] at h⟩

private theorem sumDom_addWord_self {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (T : SumNode ι α) (P : ChoicePath ι α) (pts : ℕ) :
    SumDom T (addWord T P pts) := by
  induction P generalizing T with
  | nil =>
    cases T with
    | mk p ch =>
      simp only [addWord, SumNode.points, SumNode.children]
      rw [SumDom]
      exact ⟨Nat.le_add_right p pts, fun _ x hx => ⟨x, hx, fun _ s hs => ⟨s, hs, sumDom_refl s⟩⟩⟩
  | cons hd rest ih =>
    rcases hd with ⟨cell, letter⟩
    cases T with
    | mk p ch =>
      simp only [addWord, SumNode.points, SumNode.children]
      rw [SumDom]
      refine ⟨le_rfl, fun c x hx => ?_⟩
      by_cases hEq : c = cell
      · subst hEq
        rw [lookupChoice_updateChoice_self]
        refine ⟨_, rfl, fun a s₁ hs₁ => ?_⟩
        cases x with
        | mk cx lch =>
          simp only [ChoiceNode.children, hx, Option.map_some, Option.getD_some] at hs₁ ⊢
          by_cases ha : a = letter
          · subst ha
            rw [lookupChild_updateLetter_self, hs₁, Option.getD_some]
            exact ⟨_, rfl, ih s₁⟩
          · rw [lookupChild_updateLetter_ne ha]
            exact ⟨s₁, hs₁, sumDom_refl s₁⟩
      · rw [lookupChoice_updateChoice_ne hEq]
        exact ⟨x, hx, fun _ s hs => ⟨s, hs, sumDom_refl s⟩⟩

private theorem sumDom_addWord_mono {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {T₁ T₂ : SumNode ι α} (hdom : SumDom T₁ T₂) (P : ChoicePath ι α) (pts : ℕ) :
    SumDom (addWord T₁ P pts) (addWord T₂ P pts) := by
  induction P generalizing T₁ T₂ with
  | nil =>
    cases T₁ with
    | mk p₁ c₁ =>
      cases T₂ with
      | mk p₂ c₂ =>
        simp only [addWord, SumNode.points, SumNode.children]
        rw [SumDom] at hdom ⊢
        exact ⟨Nat.add_le_add_right hdom.1 pts, hdom.2⟩
  | cons hd rest ih =>
    rcases hd with ⟨cell, letter⟩
    cases T₁ with
    | mk p₁ c₁ =>
      cases T₂ with
      | mk p₂ c₂ =>
        simp only [addWord, SumNode.points, SumNode.children]
        rw [SumDom] at hdom ⊢
        refine ⟨hdom.1, fun c x hx => ?_⟩
        by_cases hEq : c = cell
        · subst hEq
          rw [lookupChoice_updateChoice_self] at hx ⊢
          obtain rfl := Option.some.inj hx
          refine ⟨_, rfl, fun a s₁ hs₁ => ?_⟩
          simp only [ChoiceNode.children] at hs₁ ⊢
          by_cases ha : a = letter
          · subst ha
            rw [lookupChild_updateLetter_self] at hs₁ ⊢
            obtain rfl := Option.some.inj hs₁
            refine ⟨_, rfl, ih ?_⟩
            cases hx₁ : lookupChoice c c₁ with
            | none => exact sumDom_empty_left _
            | some x₁ =>
              obtain ⟨y₁, hy₁, hxy⟩ := hdom.2 c x₁ hx₁
              simp only [hy₁, Option.map_some, Option.getD_some]
              cases hs₁' : lookupChild a x₁.children with
              | none => exact sumDom_empty_left _
              | some u₁ =>
                obtain ⟨u₂, hu₂, hdu⟩ := hxy a u₁ hs₁'
                simp only [hu₂, Option.getD_some]
                exact hdu
          · rw [lookupChild_updateLetter_ne ha] at hs₁ ⊢
            cases hx₁ : lookupChoice c c₁ with
            | none => simp [hx₁] at hs₁
            | some x₁ =>
              obtain ⟨y₁, hy₁, hxy⟩ := hdom.2 c x₁ hx₁
              simp only [hx₁, hy₁, Option.map_some, Option.getD_some] at hs₁ ⊢
              exact hxy a s₁ hs₁
        · rw [lookupChoice_updateChoice_ne hEq] at hx ⊢
          exact hdom.2 c x hx

/-- Folding `addWord` over a sublist yields a `SumDom`-dominated tree. -/
theorem sumDom_foldl_addWord_of_sublist {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {l₁ l₂ : List (ChoicePath ι α × ℕ)} (hsub : l₁.Sublist l₂) :
    ∀ {T₁ T₂ : SumNode ι α}, SumDom T₁ T₂ →
      SumDom (l₁.foldl (fun acc x => addWord acc x.1 x.2) T₁)
        (l₂.foldl (fun acc x => addWord acc x.1 x.2) T₂) := by
  induction hsub with
  | slnil => intro _ _ h; exact h
  | cons a _ ih =>
    intro T₁ T₂ h
    exact ih (sumDom_trans h (sumDom_addWord_self T₂ a.1 a.2))
  | cons_cons a _ ih =>
    intro T₁ T₂ h
    exact ih (sumDom_addWord_mono h a.1 a.2)

/-- Entrywise domination of letter-child lists bounds `upperBoundLetterList`. -/
theorem upperBoundLetterList_le_of_dom {ι α : Type*}
    {l₁ l₂ : List (α × SumNode ι α)}
    (h : ∀ a s₁, (a, s₁) ∈ l₁ → ∃ s₂, (a, s₂) ∈ l₂ ∧ upperBoundSum s₁ ≤ upperBoundSum s₂) :
    upperBoundLetterList l₁ ≤ upperBoundLetterList l₂ := by
  induction l₁ with
  | nil => exact Nat.zero_le _
  | cons hd tl ih =>
    rcases hd with ⟨a, s₁⟩
    obtain ⟨s₂, hs₂, hle⟩ := h a s₁ List.mem_cons_self
    exact max_le (hle.trans (upperBoundSum_le_upperBoundLetterList hs₂))
      (ih fun b t ht => h b t (List.mem_cons_of_mem _ ht))

private theorem sum_le_sum_of_nodup_cell_dom {ι α : Type*}
    {c₁ c₂ : List (ChoiceNode ι α)}
    (hnodup : (c₁.map ChoiceNode.cell).Nodup)
    (h : ∀ x ∈ c₁, ∃ y ∈ c₂, y.cell = x.cell ∧ upperBoundChoice x ≤ upperBoundChoice y) :
    upperBoundChoiceList c₁ ≤ upperBoundChoiceList c₂ := by
  induction c₁ generalizing c₂ with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨y, hy, hyc, hxy⟩ := h x List.mem_cons_self
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hy
    have hperm : (l₁ ++ y :: l₂).Perm (y :: (l₁ ++ l₂)) := List.perm_middle
    have hsum_eq :
        upperBoundChoiceList (l₁ ++ y :: l₂) =
          upperBoundChoice y + upperBoundChoiceList (l₁ ++ l₂) := by
      rw [upperBoundChoiceList_eq_sum, upperBoundChoiceList_eq_sum,
        (hperm.map upperBoundChoice).sum_eq, List.map_cons, List.sum_cons]
    rw [upperBoundChoiceList, hsum_eq]
    refine Nat.add_le_add hxy (ih hnodup.2 fun z hz => ?_)
    obtain ⟨w, hw, hwc, hzw⟩ := h z (List.mem_cons_of_mem _ hz)
    have hw' : w ∈ y :: (l₁ ++ l₂) := hperm.subset hw
    rcases List.mem_cons.1 hw' with rfl | hwr
    · exfalso
      exact hnodup.1 (List.mem_map.2 ⟨z, hz, hwc.symm.trans hyc⟩)
    · exact ⟨w, hwr, hwc, hzw⟩

/-- Pointwise dominance `SumDom T₁ T₂` implies `U(T₁) ≤ U(T₂)` for well-formed `T₁`. -/
theorem upperBoundSum_le_of_sumDom {ι α : Type*} [DecidableEq ι] [DecidableEq α] :
    ∀ {T₁ T₂ : SumNode ι α}, WellFormedTree T₁ → SumDom T₁ T₂ →
      upperBoundSum T₁ ≤ upperBoundSum T₂
  | .mk p₁ c₁, .mk p₂ c₂, hwf, hdom => by
    rw [SumDom] at hdom
    simp only [upperBoundSum]
    refine Nat.add_le_add hdom.1 (sum_le_sum_of_nodup_cell_dom hwf.1 fun x hx => ?_)
    have hx_lu : lookupChoice x.cell c₁ = some x := lookupChoice_of_mem_nodup hwf.1 hx
    obtain ⟨y, hy_lu, hxy⟩ := hdom.2 x.cell x hx_lu
    obtain ⟨hy_mem, hy_cell⟩ := mem_of_lookupChoice_eq_some hy_lu
    have hxwf : ChoiceWellFormed x := by
      have hmem : ∀ {l : List (ChoiceNode ι α)}, ChoiceListWellFormed l →
          ∀ c ∈ l, ChoiceWellFormed c := by
        intro l hl c hc
        induction l with
        | nil => simp at hc
        | cons d ds ih =>
          rcases List.mem_cons.1 hc with rfl | hds
          · exact hl.1
          · exact ih hl.2 hds
      exact hmem hwf.2 x hx
    refine ⟨y, hy_mem, hy_cell, ?_⟩
    cases x with
    | mk cx lx =>
      cases y with
      | mk cy ly =>
        simp only [upperBoundChoice]
        refine upperBoundLetterList_le_of_dom fun a s₁ hs₁ => ?_
        have hs₁_lu : lookupChild a lx = some s₁ := lookupChild_of_mem_nodup hxwf.1 hs₁
        obtain ⟨s₂, hs₂_lu, hsdom⟩ := hxy a s₁ hs₁_lu
        have hs₁wf : WellFormedTree s₁ := by
          have hmem : ∀ {l : List (α × SumNode ι α)}, LetterListWellFormed l →
              ∀ p ∈ l, WellFormedTree p.2 := by
            intro l hl p hp
            induction l with
            | nil => simp at hp
            | cons d ds ih =>
              rcases List.mem_cons.1 hp with rfl | hds
              · exact hl.1
              · exact ih hl.2 hds
          exact hmem hxwf.2 (a, s₁) hs₁
        exact ⟨s₂, mem_of_lookupChild_eq_some hs₂_lu, upperBoundSum_le_of_sumDom hs₁wf hsdom⟩
termination_by T₁ _ => sizeOf T₁
decreasing_by
  have h1 := List.sizeOf_lt_of_mem hx
  have h2 := List.sizeOf_lt_of_mem hs₁
  simp only [SumNode.mk.sizeOf_spec, ChoiceNode.mk.sizeOf_spec, Prod.mk.sizeOf_spec] at h1 h2 ⊢
  omega

/-! ### Canonical Cell Orderliness (`OrderlyFrom`) and Table 11 -/

mutual
  /-- A `SumNode` is orderly from rank `k` under canonical cell ordering `order : Fin N ≃ ι`
  if every cell appearing in it has rank `≥ k` and ranks strictly increase along every root-to-leaf
  path. -/
  @[expose] def OrderlyFrom {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) (k : ℕ) :
      SumNode ι α → Prop
    | .mk _ ch => ChoiceListOrderlyFrom order k ch

  /-- Elementwise `ChoiceOrderlyFrom` across a list of `ChoiceNode`s. -/
  @[expose] def ChoiceListOrderlyFrom {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) (k : ℕ) :
      List (ChoiceNode ι α) → Prop
    | [] => True
    | c :: cs => ChoiceOrderlyFrom order k c ∧ ChoiceListOrderlyFrom order k cs

  /-- A `ChoiceNode` is orderly from rank `k` if its cell has rank `≥ k` and all its subtrees
  are orderly from rank `(order.symm cell).val + 1`. -/
  @[expose] def ChoiceOrderlyFrom {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) (k : ℕ) :
      ChoiceNode ι α → Prop
    | .mk cell ch =>
      k ≤ (order.symm cell).val ∧ LetterListOrderlyFrom order ((order.symm cell).val + 1) ch

  /-- Elementwise `OrderlyFrom` across a letter-child list. -/
  @[expose] def LetterListOrderlyFrom {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) (k : ℕ) :
      List (α × SumNode ι α) → Prop
    | [] => True
    | (_, s) :: rest => OrderlyFrom order k s ∧ LetterListOrderlyFrom order k rest
end

/-- `ChoiceListOrderlyFrom` is equivalent to holding on every element of the list. -/
theorem choiceListOrderlyFrom_iff {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) (k : ℕ)
    (cs : List (ChoiceNode ι α)) :
    ChoiceListOrderlyFrom order k cs ↔ ∀ c ∈ cs, ChoiceOrderlyFrom order k c := by
  induction cs with
  | nil => simp [ChoiceListOrderlyFrom]
  | cons c cs ih => simp [ChoiceListOrderlyFrom, ih]

/-- `LetterListOrderlyFrom` is equivalent to holding on every subtree in the list. -/
theorem letterListOrderlyFrom_iff {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) (k : ℕ)
    (ch : List (α × SumNode ι α)) :
    LetterListOrderlyFrom order k ch ↔ ∀ p ∈ ch, OrderlyFrom order k p.2 := by
  induction ch with
  | nil => simp [LetterListOrderlyFrom]
  | cons hd tl ih =>
    rcases hd with ⟨a, s⟩
    simp [LetterListOrderlyFrom, ih]

/-- `ChoiceOrderlyFrom` is antitone in the rank threshold `k`. -/
theorem choiceOrderlyFrom_mono {ι α : Type*} {N : ℕ} {order : Fin N ≃ ι} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {c : ChoiceNode ι α} (hc : ChoiceOrderlyFrom order k₂ c) :
    ChoiceOrderlyFrom order k₁ c := by
  cases c with
  | mk cell ch => exact ⟨hk.trans hc.1, hc.2⟩

/-- `OrderlyFrom` is antitone in the rank threshold `k`. -/
theorem orderlyFrom_mono {ι α : Type*} {N : ℕ} {order : Fin N ≃ ι} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {T : SumNode ι α} (hT : OrderlyFrom order k₂ T) :
    OrderlyFrom order k₁ T := by
  cases T with
  | mk pts ch =>
    rw [OrderlyFrom, choiceListOrderlyFrom_iff] at hT ⊢
    exact fun c hc => choiceOrderlyFrom_mono hk (hT c hc)

/-- Once all `N` cells have been forced (`k = N`), an orderly `SumNode` has no children
(it collapses to a single leaf `SumNode`, Section "Orderly Bound Operation"). -/
theorem children_nil_of_orderlyFrom_end {ι α : Type*} {N : ℕ} {order : Fin N ≃ ι}
    {T : SumNode ι α} (hT : OrderlyFrom order N T) :
    T.children = [] := by
  cases T with
  | mk pts ch =>
    cases ch with
    | nil => rfl
    | cons c cs =>
      cases c with
      | mk cell lch =>
        have hlt : (order.symm cell).val < N := (order.symm cell).isLt
        have hge : N ≤ (order.symm cell).val := hT.1.1
        omega

/-- A `ChoicePath` is strictly ordered from rank `k` under `order`. -/
@[expose] def PathOrderlyFrom {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) :
    ℕ → ChoicePath ι α → Prop
  | _, [] => True
  | k, (cell, _) :: rest =>
    k ≤ (order.symm cell).val ∧ PathOrderlyFrom order ((order.symm cell).val + 1) rest

/-- Inserting a strictly ordered choice path preserves `OrderlyFrom`. -/
theorem orderlyFrom_addWord {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
    (order : Fin N ≃ ι) :
    ∀ {k : ℕ} {T : SumNode ι α} {P : ChoicePath ι α} {pts : ℕ},
      OrderlyFrom order k T → PathOrderlyFrom order k P →
      OrderlyFrom order k (addWord T P pts)
  | k, .mk pts ch, [], p, hT, _ => hT
  | k, .mk pts ch, (cell, letter) :: rest, p, hT, ⟨hk, hrest⟩ => by
    simp only [addWord, SumNode.points, SumNode.children, OrderlyFrom] at hT ⊢
    rw [choiceListOrderlyFrom_iff] at hT ⊢
    have hupd_letter : ∀ (lch : List (α × SumNode ι α)),
        LetterListOrderlyFrom order ((order.symm cell).val + 1) lch →
        LetterListOrderlyFrom order ((order.symm cell).val + 1)
          (updateLetter letter (fun s => addWord s rest p) lch) := by
      intro lch hlch
      induction lch with
      | nil =>
        exact ⟨orderlyFrom_addWord order (T := SumNode.empty) trivial hrest, trivial⟩
      | cons hd tl ih =>
        rcases hd with ⟨l, s⟩
        rcases hlch with ⟨hs, htl⟩
        by_cases hl : l = letter
        · subst hl
          simp only [updateLetter, ↓reduceIte]
          exact ⟨orderlyFrom_addWord order hs hrest, htl⟩
        · simp only [updateLetter, hl, ↓reduceIte]
          exact ⟨hs, ih htl⟩
    have hupd_choice : ∀ (cs : List (ChoiceNode ι α)),
        (∀ c ∈ cs, ChoiceOrderlyFrom order k c) →
        ∀ c ∈ updateChoice cell (updateLetter letter (fun s => addWord s rest p)) cs,
          ChoiceOrderlyFrom order k c := by
      intro cs hcs
      induction cs with
      | nil =>
        intro c hc
        simp only [updateChoice, List.mem_singleton] at hc
        subst hc
        exact ⟨hk, hupd_letter [] trivial⟩
      | cons d ds ih =>
        cases d with
        | mk c₀ lch =>
          intro c hc
          by_cases hEq : c₀ = cell
          · subst hEq
            simp only [updateChoice, ↓reduceIte, List.mem_cons] at hc
            rcases hc with rfl | hds
            · have hd := hcs (.mk c₀ lch) List.mem_cons_self
              exact ⟨hd.1, hupd_letter lch hd.2⟩
            · exact hcs c (List.mem_cons_of_mem _ hds)
          · simp only [updateChoice, hEq, ↓reduceIte, List.mem_cons] at hc
            rcases hc with rfl | hds
            · exact hcs _ List.mem_cons_self
            · exact ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) c hds
    exact hupd_choice ch hT

/-- Insert a `(cell, letter)` pair into a choice path sorted by `(order.symm cell).val`. -/
@[expose] def insertChoicePath {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι)
    (cl : ι × α) : ChoicePath ι α → ChoicePath ι α
  | [] => [cl]
  | hd :: tl =>
    if (order.symm cl.1).val ≤ (order.symm hd.1).val then cl :: hd :: tl
    else hd :: insertChoicePath order cl tl

/-- Canonical insertion sort of a choice path by `(order.symm cell).val`. -/
@[expose] def sortChoicePath {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) :
    ChoicePath ι α → ChoicePath ι α
  | [] => []
  | hd :: tl => insertChoicePath order hd (sortChoicePath order tl)

private theorem insertChoicePath_perm {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι)
    (cl : ι × α) (P : ChoicePath ι α) :
    (insertChoicePath order cl P).Perm (cl :: P) := by
  induction P with
  | nil => exact List.Perm.refl _
  | cons hd tl ih =>
    simp only [insertChoicePath]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons hd).trans (List.Perm.swap cl hd tl)

/-- `sortChoicePath order P` is always a permutation of `P`. -/
theorem sortChoicePath_perm {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) (P : ChoicePath ι α) :
    (sortChoicePath order P).Perm P := by
  induction P with
  | nil => exact List.Perm.refl _
  | cons hd tl ih => exact (insertChoicePath_perm order hd _).trans (ih.cons hd)

private theorem pathOrderlyFrom_mono {ι α : Type*} {N : ℕ} {order : Fin N ≃ ι} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {P : ChoicePath ι α} (hP : PathOrderlyFrom order k₂ P) :
    PathOrderlyFrom order k₁ P := by
  cases P with
  | nil => trivial
  | cons hd tl => exact ⟨hk.trans hP.1, hP.2⟩

private theorem pathOrderlyFrom_insertChoicePath {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι)
    (cl : ι × α) (P : ChoicePath ι α) :
    ∀ k, k ≤ (order.symm cl.1).val → cl.1 ∉ P.map Prod.fst → PathOrderlyFrom order k P →
      PathOrderlyFrom order k (insertChoicePath order cl P) := by
  induction P with
  | nil =>
    intro k hk _ _
    exact ⟨hk, trivial⟩
  | cons hd tl ih =>
    intro k hk hnot hP
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rcases hP with ⟨hhd, htl⟩
    simp only [insertChoicePath]
    split_ifs with hle
    · have hne : (order.symm cl.1).val ≠ (order.symm hd.1).val := fun h =>
        hnot.1 (order.symm.injective (Fin.ext h))
      exact ⟨hk, by omega, htl⟩
    · exact ⟨hhd, ih ((order.symm hd.1).val + 1) (by omega) hnot.2 htl⟩

/-- Sorting a choice path with distinct cells produces a `PathOrderlyFrom order 0` path. -/
theorem pathOrderlyFrom_sortChoicePath {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι)
    {P : ChoicePath ι α} (hnodup : (P.map Prod.fst).Nodup) :
    PathOrderlyFrom order 0 (sortChoicePath order P) := by
  induction P with
  | nil => trivial
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    refine pathOrderlyFrom_insertChoicePath order hd (sortChoicePath order tl) 0 (Nat.zero_le _)
      ?_ (ih hnodup.2)
    intro hmem
    exact hnodup.1 (((sortChoicePath_perm order tl).map Prod.fst).subset hmem)

private theorem rank_ge_of_mem_pathOrderlyFrom {ι α : Type*} {N : ℕ} {order : Fin N ≃ ι} :
    ∀ {k : ℕ} {P : ChoicePath ι α}, PathOrderlyFrom order k P →
      ∀ cl ∈ P, k ≤ (order.symm cl.1).val
  | _, [], _, _, h => by simp at h
  | k, hd :: tl, ⟨hhd, htl⟩, cl, hcl => by
    rcases List.mem_cons.1 hcl with rfl | hmem
    · exact hhd
    · exact Nat.le_trans (by omega) (rank_ge_of_mem_pathOrderlyFrom htl cl hmem)

/-- Two `PathOrderlyFrom` choice paths that are permutations of each other are identical. -/
theorem eq_of_pathOrderlyFrom_perm {ι α : Type*} {N : ℕ} {order : Fin N ≃ ι} :
    ∀ {k : ℕ} {P₁ P₂ : ChoicePath ι α},
      PathOrderlyFrom order k P₁ → PathOrderlyFrom order k P₂ → P₁.Perm P₂ → P₁ = P₂
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, _, hperm => absurd hperm.length_eq (by simp)
  | _, _ :: _, [], _, _, hperm => absurd hperm.length_eq (by simp)
  | k, a :: as, b :: bs, ⟨ha, has⟩, ⟨hb, hbs⟩, hperm => by
    have ha_in : a ∈ b :: bs := hperm.subset List.mem_cons_self
    have hb_in : b ∈ a :: as := hperm.symm.subset List.mem_cons_self
    have hEq : a = b := by
      rcases List.mem_cons.1 ha_in with rfl | ha_bs
      · rfl
      · rcases List.mem_cons.1 hb_in with rfl | hb_as
        · rfl
        · have h1 := rank_ge_of_mem_pathOrderlyFrom hbs a ha_bs
          have h2 := rank_ge_of_mem_pathOrderlyFrom has b hb_as
          omega
    subst hEq
    exact congrArg (a :: ·)
      (eq_of_pathOrderlyFrom_perm has hbs (hperm.cons_inv))

/-- Table 11: the canonical `ORDER` cell ranking for `4 × 4` Boggle (rank `0` corresponds to
`ORDER = 15` at center cell `(1, 1)`, down to rank `15` corresponding to `ORDER = 0` at corner
cell `(3, 3)`). -/
@[expose] def canonicalOrder4x4List : List (Fin 4 × Fin 4) :=
  [ (1, 1), (2, 1), (1, 2), (2, 2),
    (1, 0), (1, 3), (2, 0), (2, 3),
    (0, 1), (3, 1), (0, 2), (3, 2),
    (0, 0), (0, 3), (3, 0), (3, 3) ]

/-- Inverse of Table 11 (`15 - ORDER[r, c]`), mapping each `4 × 4` grid cell to its rank
`0, ..., 15`. -/
@[expose] def canonicalOrder4x4Inv : Fin 4 × Fin 4 → Fin 16
  | (⟨0, _⟩, ⟨0, _⟩) => ⟨12, by decide⟩
  | (⟨0, _⟩, ⟨1, _⟩) => ⟨8, by decide⟩
  | (⟨0, _⟩, ⟨2, _⟩) => ⟨10, by decide⟩
  | (⟨0, _⟩, ⟨3, _⟩) => ⟨13, by decide⟩
  | (⟨1, _⟩, ⟨0, _⟩) => ⟨4, by decide⟩
  | (⟨1, _⟩, ⟨1, _⟩) => ⟨0, by decide⟩
  | (⟨1, _⟩, ⟨2, _⟩) => ⟨2, by decide⟩
  | (⟨1, _⟩, ⟨3, _⟩) => ⟨5, by decide⟩
  | (⟨2, _⟩, ⟨0, _⟩) => ⟨6, by decide⟩
  | (⟨2, _⟩, ⟨1, _⟩) => ⟨1, by decide⟩
  | (⟨2, _⟩, ⟨2, _⟩) => ⟨3, by decide⟩
  | (⟨2, _⟩, ⟨3, _⟩) => ⟨7, by decide⟩
  | (⟨3, _⟩, ⟨0, _⟩) => ⟨14, by decide⟩
  | (⟨3, _⟩, ⟨1, _⟩) => ⟨9, by decide⟩
  | (⟨3, _⟩, ⟨2, _⟩) => ⟨11, by decide⟩
  | (⟨3, _⟩, ⟨3, _⟩) => ⟨15, by decide⟩

/-- The Table 11 cell ordering as a computable bijection `Fin 16 ≃ Fin 4 × Fin 4`. -/
@[expose] def canonicalOrder4x4 : Fin 16 ≃ Fin 4 × Fin 4 where
  toFun i := canonicalOrder4x4List.get (Fin.cast (by decide) i)
  invFun := canonicalOrder4x4Inv
  left_inv := by decide
  right_inv := by decide


end Papers.arxiv_2507_02117
