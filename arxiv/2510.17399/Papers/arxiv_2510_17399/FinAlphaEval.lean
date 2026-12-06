module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang He, Jintao Luo, Shuguo Zhang,
   "Ramsey regularity implies no MAD families without uniformization", arXiv:2510.17399v1,
   https://arxiv.org/abs/2510.17399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17399.FubiniIdeal

import Mathlib.Data.Nat.Nth

/-!
# Tree-Indexed Coding Map for Iterated Fubini Ideals `Fin^α`

This module develops the continuous diagonal coding map `evalSet` on `FubiniTree`s needed for
the proof of Theorem 3(4) of `arXiv:2510.17399v1` under standard Lean axioms:

1. **Positive-child selector and subtree sections** (`choosePosChild`, `leafSection`): selects
   `ℐ`-positive children along a sequence `A' : ℕ → Set t.Leaf` using `Nat.nth`.
2. **State-machine evaluator** (`WalkState`, `rootStep`, `childStep`, `walkState`, `evalRoot`,
   `evalSet`): maps every `u : ℕ → ℕ` (in particular `z.enum` for `z : Descriptive.InfSubNat`)
   to a `t.ideal`-positive subset `evalSet rootChildren A' u : Set t.Leaf`.
3. **Continuity and positivity lemmas**: `evalSet_notMem_ideal`, `continuous_evalSetMap`,
   `evalSet_inter_mem_ideal`, and branching positivity (`exists_pos_branch_root`,
   `exists_pos_branch_step`) used in Claims 1 and 2 of `FinAlphaMad.lean`.
-/

public section

namespace Papers.arxiv_2510_17399

/-! ### 1. Positive-child selector and subtree sections -/

/-- Select the `r`-th element of an infinite set `P : Set ℕ` (falling back to `r` otherwise). -/
noncomputable def choosePosChild (P : Set ℕ) (r : ℕ) : ℕ := by
  classical
  exact if _ : P.Infinite then Nat.nth (· ∈ P) r else r

lemma choosePosChild_def (P : Set ℕ) (r : ℕ) :
    choosePosChild P r = (by classical exact if _ : P.Infinite then Nat.nth (· ∈ P) r else r) :=
  (rfl)

theorem choosePosChild_mem {P : Set ℕ} (hP : P.Infinite) (r : ℕ) : choosePosChild P r ∈ P := by
  classical
  rw [choosePosChild_def]
  split_ifs
  exact Nat.nth_mem_of_infinite hP r

theorem le_choosePosChild (P : Set ℕ) (r : ℕ) : r ≤ choosePosChild P r := by
  classical
  rw [choosePosChild_def]
  split_ifs with hP
  · exact (Nat.nth_strictMono hP).id_le r
  · exact le_rfl

/-- Pull back a subset `B : Set t.Leaf` along the subtree embedding at path `p`. -/
@[expose] def leafSection {t : FubiniTree} (B : Set t.Leaf) (p : List ℕ) {sub : FubiniTree}
    (hsub : t.subtree p = some sub) : Set sub.Leaf :=
  {y : sub.Leaf | FubiniTree.prependPath p hsub y ∈ B}

@[simp, grind =]
lemma mem_leafSection_iff {t : FubiniTree} {B : Set t.Leaf} {p : List ℕ} {sub : FubiniTree}
    (hsub : t.subtree p = some sub) {y : sub.Leaf} :
    y ∈ leafSection B p hsub ↔ FubiniTree.prependPath p hsub y ∈ B := by
  rfl

@[simp]
lemma leafSection_nil {t : FubiniTree} (B : Set t.Leaf) (h : t.subtree [] = some t) :
    leafSection B [] h = B := by
  ext y
  simp [leafSection]

lemma subtree_singleton_node (f : ℕ → FubiniTree) (n : ℕ) :
    (FubiniTree.node f).subtree [n] = some (f n) := by
  simp

lemma subtree_append_node {t : FubiniTree} {p : List ℕ} {g : ℕ → FubiniTree}
    (h : t.subtree p = some (.node g)) (n : ℕ) : t.subtree (p ++ [n]) = some (g n) := by
  rw [FubiniTree.subtree_append, h]
  simp

lemma prependPath_singleton_root {f : ℕ → FubiniTree} (n : ℕ)
    (h : (FubiniTree.node f).subtree [n] = some (f n)) (y : (f n).Leaf) :
    FubiniTree.prependPath [n] h y = (⟨n, y⟩ : FubiniTree.Leaf (.node f)) := by
  rw [FubiniTree.prependPath_cons]
  exact congrArg (fun z ↦ (⟨n, z⟩ : FubiniTree.Leaf (.node f))) (FubiniTree.prependPath_nil _ y)

lemma leafSection_append_singleton {t : FubiniTree} (B : Set t.Leaf) (p : List ℕ)
    {g : ℕ → FubiniTree} (h : t.subtree p = some (.node g)) (i : ℕ) :
    leafSection B (p ++ [i]) (subtree_append_node h i) =
      {y : (g i).Leaf | (⟨i, y⟩ : FubiniTree.Leaf (.node g)) ∈ leafSection B p h} := by
  ext y
  rw [mem_leafSection_iff, FubiniTree.prependPath_append_singleton]
  rfl

lemma infinite_posChildren {g : ℕ → FubiniTree} {C : Set (FubiniTree.Leaf (.node g))}
    (hC : C ∉ FubiniTree.ideal (.node g)) :
    {n : ℕ | {y : (g n).Leaf | ⟨n, y⟩ ∈ C} ∉ (g n).ideal}.Infinite := by
  rwa [FubiniTree.mem_ideal_node_iff, Set.not_finite] at hC

lemma infinite_posChildren_leafSection {t : FubiniTree} {B : Set t.Leaf} {p : List ℕ}
    {g : ℕ → FubiniTree} {h : t.subtree p = some (.node g)}
    (hpos : leafSection B p h ∉ FubiniTree.ideal (.node g)) :
    {n : ℕ |
      leafSection B (p ++ [n]) (subtree_append_node h n) ∉ (g n).ideal}.Infinite := by
  have hEq :
      {n : ℕ | leafSection B (p ++ [n]) (subtree_append_node h n) ∉ (g n).ideal} =
      {n : ℕ | {y : (g n).Leaf | ⟨n, y⟩ ∈ leafSection B p h} ∉ (g n).ideal} := by
    ext n
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact (congrArg (· ∉ (g n).ideal) (leafSection_append_singleton B p h n)).to_iff
  exact hEq ▸ infinite_posChildren hpos

/-! ### 2. State-machine evaluator along `FubiniTree` -/

/-- State reached along a non-empty list of branch indices in `FubiniTree.node rootChildren`. -/
structure WalkState (rootChildren : ℕ → FubiniTree) where
  /-- Index `m` selected at depth 1 (fixing the target slice `A' m`). -/
  m : ℕ
  /-- Path of tree coordinates traversed so far. -/
  path : List ℕ
  /-- Subtree reached at `path`. -/
  sub : FubiniTree
  /-- Proof that `path` navigates to `sub` in `FubiniTree.node rootChildren`. -/
  hsub : (FubiniTree.node rootChildren).subtree path = some sub

/-- First-level child selected at the root for `a₀ : ℕ`. -/
noncomputable def rootChild (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (a₀ : ℕ) : ℕ :=
  let k := binCode [a₀]
  let m := u (2 * k)
  let P : Set ℕ := {n : ℕ | {y : (rootChildren n).Leaf | ⟨n, y⟩ ∈ A' m} ∉ (rootChildren n).ideal}
  choosePosChild P (u (2 * k + 1))

/-- Initial step at the root of `FubiniTree.node rootChildren` for first coordinate `a₀`. -/
noncomputable def rootStep (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (a₀ : ℕ) :
    WalkState rootChildren :=
  let n₀ := rootChild rootChildren A' u a₀
  ⟨u (2 * binCode [a₀]), [n₀], rootChildren n₀, subtree_singleton_node rootChildren n₀⟩

/-- Child selected from internal node `st` on updated prefix `pref`. -/
noncomputable def nextChild {rootChildren : ℕ → FubiniTree}
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (pref : List ℕ)
    (m : ℕ) (p : List ℕ) {g : ℕ → FubiniTree}
    (hsub : (FubiniTree.node rootChildren).subtree p = some (.node g)) : ℕ :=
  let P : Set ℕ :=
    {n : ℕ | leafSection (A' m) (p ++ [n]) (subtree_append_node hsub n) ∉ (g n).ideal}
  choosePosChild P (u (2 * binCode pref + 1))

private noncomputable def childStepAt (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren)))
    (st : WalkState rootChildren) (r : ℕ) : Option (WalkState rootChildren) :=
  match st with
  | ⟨_, _, .leaf, _⟩ => none
  | ⟨m, p, .node g, hsub⟩ =>
    let P : Set ℕ :=
      {n : ℕ | leafSection (A' m) (p ++ [n]) (subtree_append_node hsub n) ∉ (g n).ideal}
    let n := choosePosChild P r
    some ⟨m, p ++ [n], g n, subtree_append_node hsub n⟩

/-- Single descending step along a `WalkState`, given the updated prefix `pref`. -/
noncomputable def childStep (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (pref : List ℕ)
    (st : WalkState rootChildren) : Option (WalkState rootChildren) :=
  childStepAt rootChildren A' st (u (2 * binCode pref + 1))

@[simp]
lemma childStep_leaf (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (pref : List ℕ)
    (m : ℕ) (p : List ℕ) (hsub : (FubiniTree.node rootChildren).subtree p = some .leaf) :
    childStep rootChildren A' u pref ⟨m, p, .leaf, hsub⟩ = none :=
  (rfl)

@[simp]
lemma childStep_node (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (pref : List ℕ)
    (m : ℕ) (p : List ℕ) {g : ℕ → FubiniTree}
    (hsub : (FubiniTree.node rootChildren).subtree p = some (.node g)) :
    childStep rootChildren A' u pref ⟨m, p, .node g, hsub⟩ =
      some ⟨m, p ++ [nextChild A' u pref m p hsub], g (nextChild A' u pref m p hsub),
        subtree_append_node hsub (nextChild A' u pref m p hsub)⟩ :=
  (rfl)

lemma le_rootChild (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (a₀ : ℕ) :
    u (2 * binCode [a₀] + 1) ≤ rootChild rootChildren A' u a₀ :=
  le_choosePosChild _ _

@[simp]
lemma rootStep_m (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (a₀ : ℕ) :
    (rootStep rootChildren A' u a₀).m = u (2 * binCode [a₀]) :=
  (rfl)

@[simp]
lemma rootStep_path (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (a₀ : ℕ) :
    (rootStep rootChildren A' u a₀).path = [rootChild rootChildren A' u a₀] :=
  (rfl)

@[simp]
lemma rootStep_sub (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (a₀ : ℕ) :
    (rootStep rootChildren A' u a₀).sub = rootChildren (rootChild rootChildren A' u a₀) :=
  (rfl)

lemma rootStep_eq_mk (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (a₀ : ℕ) :
    rootStep rootChildren A' u a₀ =
      ⟨u (2 * binCode [a₀]), [rootChild rootChildren A' u a₀],
        rootChildren (rootChild rootChildren A' u a₀),
        subtree_singleton_node rootChildren (rootChild rootChildren A' u a₀)⟩ :=
  (rfl)

lemma rootStep_congr_pair (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) {u₁ u₂ : ℕ → ℕ} {a₀ b₀ : ℕ}
    (h0 : u₁ (2 * binCode [a₀]) = u₂ (2 * binCode [b₀]))
    (h1 : u₁ (2 * binCode [a₀] + 1) = u₂ (2 * binCode [b₀] + 1)) :
    rootStep rootChildren A' u₁ a₀ = rootStep rootChildren A' u₂ b₀ := by
  simp only [rootStep, rootChild, h0, h1]

lemma le_nextChild {rootChildren : ℕ → FubiniTree}
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (pref : List ℕ)
    (m : ℕ) (p : List ℕ) {g : ℕ → FubiniTree}
    (hsub : (FubiniTree.node rootChildren).subtree p = some (.node g)) :
    u (2 * binCode pref + 1) ≤ nextChild A' u pref m p hsub :=
  le_choosePosChild _ _

lemma childStep_congr (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) {u₁ u₂ : ℕ → ℕ}
    {pref₁ pref₂ : List ℕ} (st : WalkState rootChildren)
    (h1 : u₁ (2 * binCode pref₁ + 1) = u₂ (2 * binCode pref₂ + 1)) :
    childStep rootChildren A' u₁ pref₁ st = childStep rootChildren A' u₂ pref₂ st := by
  simp only [childStep, h1]

private noncomputable def walkStateAux (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) :
    List ℕ → Option (WalkState rootChildren) → List ℕ → Option (WalkState rootChildren)
  | _, ost, [] => ost
  | _, none, _ :: _ => none
  | pref, some st, b :: rest =>
    walkStateAux rootChildren A' u (pref ++ [b])
      (childStep rootChildren A' u (pref ++ [b]) st) rest

@[simp]
private lemma walkStateAux_none (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ)
    (pref rest : List ℕ) :
    walkStateAux rootChildren A' u pref none rest = none := by
  cases rest <;> simp [walkStateAux]

private lemma walkStateAux_append (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ)
    (pref : List ℕ) (ost : Option (WalkState rootChildren)) (u₁ u₂ : List ℕ) :
    walkStateAux rootChildren A' u pref ost (u₁ ++ u₂) =
      walkStateAux rootChildren A' u (pref ++ u₁)
        (walkStateAux rootChildren A' u pref ost u₁) u₂ := by
  induction u₁ generalizing pref ost with
  | nil => simp [walkStateAux]
  | cons b u₁ ih =>
    cases ost with
    | none => simp [walkStateAux]
    | some st =>
      simp only [List.cons_append, walkStateAux]
      rw [ih (pref ++ [b]) (childStep rootChildren A' u (pref ++ [b]) st), List.append_assoc,
        List.singleton_append]

/-- Walk `FubiniTree.node rootChildren` along a list `s : List ℕ` using guide function `u`. -/
noncomputable def walkState (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) :
    List ℕ → Option (WalkState rootChildren)
  | [] => none
  | a₀ :: rest =>
    walkStateAux rootChildren A' u [a₀] (some (rootStep rootChildren A' u a₀)) rest

@[simp]
lemma walkState_singleton (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (a₀ : ℕ) :
    walkState rootChildren A' u [a₀] = some (rootStep rootChildren A' u a₀) :=
  (rfl)

theorem walkState_append_singleton (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ)
    {prev : List ℕ} (hprev : prev ≠ []) (b : ℕ) :
    walkState rootChildren A' u (prev ++ [b]) =
      (walkState rootChildren A' u prev).bind (childStep rootChildren A' u (prev ++ [b])) := by
  cases prev with
  | nil => exact absurd rfl hprev
  | cons a₀ rest =>
    simp only [List.cons_append, walkState]
    rw [walkStateAux_append]
    have hlen : [a₀] ++ rest = a₀ :: rest := rfl
    cases hst : walkStateAux rootChildren A' u [a₀]
        (some (rootStep rootChildren A' u a₀)) rest with
    | none => simp [walkStateAux]
    | some st =>
      simp only [Option.bind_some, walkStateAux, hlen]
      rfl

theorem walkState_congr_lt (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) {u₁ u₂ : ℕ → ℕ} (s : List ℕ)
    (hu : ∀ i ≤ 2 * binCode s + 1, u₁ i = u₂ i) :
    walkState rootChildren A' u₁ s = walkState rootChildren A' u₂ s := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton prev b ih =>
    by_cases hprev : prev = []
    · subst hprev
      rw [List.nil_append] at hu ⊢
      have h0 := hu (2 * binCode [b]) (by omega)
      have h1 := hu (2 * binCode [b] + 1) (by omega)
      simp only [walkState_singleton, rootStep, rootChild, h0, h1]
    · have hle : binCode prev ≤ binCode (prev ++ [b]) :=
        (binCode_lt_append (u := prev) (v := [b]) (by simp)).le
      have hprevEq := ih fun i hi ↦ hu i (hi.trans (by omega))
      rw [walkState_append_singleton _ _ _ hprev b, walkState_append_singleton _ _ _ hprev b,
        hprevEq]
      cases hst : walkState rootChildren A' u₂ prev with
      | none => rfl
      | some st =>
        simp only [Option.bind_some]
        have h1 := hu (2 * binCode (prev ++ [b]) + 1) le_rfl
        rcases st with ⟨m, p, sub, hsub⟩
        cases sub with
        | leaf => rfl
        | node g => simp only [childStep, h1]

/-- Leaf produced by `walkState` when `s` lands cleanly on a leaf of
`FubiniTree.node rootChildren`. -/
noncomputable def evalRoot (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) (s : List ℕ) :
    Option (FubiniTree.Leaf (.node rootChildren)) :=
  match walkState rootChildren A' u s with
  | some ⟨_, p, .leaf, hsub⟩ => some (FubiniTree.prependPath p hsub ())
  | _ => none

private lemma evalRoot_nil (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) :
    evalRoot rootChildren A' u [] = none :=
  (rfl)

theorem evalRoot_ne_nil_of_eq_some {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} {u : ℕ → ℕ}
    {s : List ℕ} {x : FubiniTree.Leaf (.node rootChildren)}
    (h : evalRoot rootChildren A' u s = some x) : s ≠ [] := by
  rintro rfl
  simp [evalRoot_nil] at h

/-- The set of leaves coded by `u : ℕ → ℕ` in `FubiniTree.node rootChildren`. -/
def evalSet (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ) :
    Set (FubiniTree.Leaf (.node rootChildren)) :=
  {x | ∃ s : List ℕ, evalRoot rootChildren A' u s = some x}

lemma mem_evalSet_iff {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} {u : ℕ → ℕ}
    {x : FubiniTree.Leaf (.node rootChildren)} :
    x ∈ evalSet rootChildren A' u ↔ ∃ s : List ℕ, evalRoot rootChildren A' u s = some x :=
  Iff.rfl

theorem evalRoot_congr_lt {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} {u₁ u₂ : ℕ → ℕ} (s : List ℕ)
    (hu : ∀ i ≤ 2 * binCode s + 1, u₁ i = u₂ i) :
    evalRoot rootChildren A' u₁ s = evalRoot rootChildren A' u₂ s := by
  simp only [evalRoot, walkState_congr_lt rootChildren A' s hu]

lemma evalRoot_eq_of_walkState_eq {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} {u₁ u₂ : ℕ → ℕ} {s₁ s₂ : List ℕ}
    (h : walkState rootChildren A' u₁ s₁ = walkState rootChildren A' u₂ s₂) :
    evalRoot rootChildren A' u₁ s₁ = evalRoot rootChildren A' u₂ s₂ := by
  simp only [evalRoot, h]

lemma evalRoot_eq_some_of_walkState {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} {u : ℕ → ℕ} {s : List ℕ}
    {m : ℕ} {p : List ℕ} {hsub : (FubiniTree.node rootChildren).subtree p = some .leaf}
    (hws : walkState rootChildren A' u s = some ⟨m, p, .leaf, hsub⟩) :
    evalRoot rootChildren A' u s = some (FubiniTree.prependPath p hsub ()) := by
  simp [evalRoot, hws]

lemma evalRoot_eq_some_iff {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} {u : ℕ → ℕ} {s : List ℕ}
    {x : FubiniTree.Leaf (.node rootChildren)} :
    evalRoot rootChildren A' u s = some x ↔
      ∃ (m : ℕ) (p : List ℕ) (hsub : (FubiniTree.node rootChildren).subtree p = some .leaf),
        walkState rootChildren A' u s = some ⟨m, p, .leaf, hsub⟩ ∧
          FubiniTree.prependPath p hsub () = x := by
  let extract : WalkState rootChildren → Option (FubiniTree.Leaf (.node rootChildren))
    | ⟨_, p, .leaf, hsub⟩ => some (FubiniTree.prependPath p hsub ())
    | _ => none
  simp only [evalRoot]
  cases hws : walkState rootChildren A' u s with
  | none => simp
  | some st =>
    rcases st with ⟨m, p, sub, hsub⟩
    cases sub with
    | node _ =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro m' p' hsub' hEq
      have := congrArg WalkState.sub (Option.some.inj hEq)
      cases this
    | leaf =>
      simp only [Option.some.injEq]
      refine ⟨fun hx ↦ ⟨m, p, hsub, rfl, hx⟩, fun ⟨_, _, _, hEq, hx⟩ ↦ ?_⟩
      exact (Option.some.inj (congrArg extract hEq)).trans hx

/-! ### 3. Invariants, bounds, positivity, and continuity -/

theorem walkState_notMem_ideal {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))}
    (hA' : ∀ m : ℕ, A' m ∉ FubiniTree.ideal (.node rootChildren))
    (u : ℕ → ℕ) {s : List ℕ} {st : WalkState rootChildren}
    (hst : walkState rootChildren A' u s = some st) :
    leafSection (A' st.m) st.path st.hsub ∉ st.sub.ideal := by
  induction s using List.reverseRecOn generalizing st with
  | nil => simp [walkState] at hst
  | append_singleton prev b ih =>
    by_cases hprev : prev = []
    · subst hprev
      simp only [List.nil_append, walkState_singleton, Option.some.injEq] at hst
      subst hst
      let k := binCode [b]
      let m := u (2 * k)
      let P : Set ℕ :=
        {n : ℕ | {y : (rootChildren n).Leaf | ⟨n, y⟩ ∈ A' m} ∉ (rootChildren n).ideal}
      have hP : P.Infinite := infinite_posChildren (hA' m)
      have hmem := choosePosChild_mem hP (u (2 * k + 1))
      have hEq :
          leafSection (A' m) [rootChild rootChildren A' u b]
              (subtree_singleton_node rootChildren _) =
            {y : (rootChildren (rootChild rootChildren A' u b)).Leaf |
              ⟨rootChild rootChildren A' u b, y⟩ ∈ A' m} := by
        ext y
        simp only [mem_leafSection_iff, prependPath_singleton_root, Set.mem_ofPred_eq]
      exact hEq ▸ hmem
    · rw [walkState_append_singleton _ _ _ hprev b, Option.bind_eq_some_iff] at hst
      rcases hst with ⟨st₀, hst₀, hstep⟩
      have hpos₀ := ih hst₀
      rcases st₀ with ⟨m₀, p₀, sub₀, hsub_p₀⟩
      cases sub₀ with
      | leaf => simp at hstep
      | node g =>
        have hP :
            {n : ℕ | leafSection (A' m₀) (p₀ ++ [n]) (subtree_append_node hsub_p₀ n) ∉
              (g n).ideal}.Infinite :=
          infinite_posChildren_leafSection hpos₀
        have hmem := choosePosChild_mem hP (u (2 * binCode (prev ++ [b]) + 1))
        simp only [childStep_node, Option.some.injEq] at hstep
        subst hstep
        exact hmem

theorem walkState_prefix_and_m {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} (u : ℕ → ℕ)
    {a₀ : ℕ} {rest : List ℕ} {st : WalkState rootChildren}
    (hst : walkState rootChildren A' u (a₀ :: rest) = some st) :
    st.m = (rootStep rootChildren A' u a₀).m ∧
      (rootStep rootChildren A' u a₀).path <+: st.path := by
  induction rest using List.reverseRecOn generalizing st with
  | nil =>
    simp only [walkState_singleton, Option.some.injEq] at hst
    subst hst
    exact ⟨rfl, List.prefix_rfl⟩
  | append_singleton r b ih =>
    have hprev : a₀ :: r ≠ [] := by simp
    rw [show a₀ :: (r ++ [b]) = (a₀ :: r) ++ [b] from rfl,
      walkState_append_singleton _ _ _ hprev b, Option.bind_eq_some_iff] at hst
    rcases hst with ⟨⟨m₀, p₀, sub₀, hsub₀⟩, hst₀, hstep⟩
    obtain ⟨hm, hpref⟩ := ih hst₀
    cases sub₀ with
    | leaf => simp at hstep
    | node g =>
      simp only [childStep_node, Option.some.injEq] at hstep
      subst hstep
      exact ⟨hm, hpref.trans (List.prefix_append _ _)⟩

theorem evalRoot_mem_slice {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))}
    (hA' : ∀ m : ℕ, A' m ∉ FubiniTree.ideal (.node rootChildren))
    (u : ℕ → ℕ) {a₀ : ℕ} {rest : List ℕ} {x : FubiniTree.Leaf (.node rootChildren)}
    (hx : evalRoot rootChildren A' u (a₀ :: rest) = some x) :
    x ∈ A' (u (2 * binCode [a₀])) ∧ x.1 = rootChild rootChildren A' u a₀ := by
  simp only [evalRoot] at hx
  cases hws : walkState rootChildren A' u (a₀ :: rest) with
  | none => simp [hws] at hx
  | some st =>
    rw [hws] at hx
    have hnot : leafSection (A' st.m) st.path st.hsub ∉ st.sub.ideal :=
      walkState_notMem_ideal hA' u hws
    obtain ⟨hm, hpref⟩ := walkState_prefix_and_m u hws
    rcases st with ⟨m, p, sub, hsub⟩
    cases sub with
    | node _ => simp at hx
    | leaf =>
      simp only [Option.some.injEq] at hx
      change leafSection (A' m) p hsub ∉ FubiniTree.ideal .leaf at hnot
      rw [FubiniTree.mem_ideal_leaf_iff] at hnot
      have hmem : FubiniTree.prependPath p hsub () ∈ A' m := by
        obtain ⟨⟨⟩, hu⟩ := Set.nonempty_iff_ne_empty.mpr hnot
        exact hu
      have h0 : FubiniTree.toList (t := .leaf) () = [] := FubiniTree.toList_leaf _
      have hlist : FubiniTree.toList (FubiniTree.prependPath p hsub ()) = p :=
        (FubiniTree.toList_prependPath p hsub ()).trans (by rw [h0, List.append_nil])
      rcases x with ⟨n₁, x₁⟩
      have hhead :
          (FubiniTree.toList (t := .node rootChildren) ⟨n₁, x₁⟩).head? = some n₁ := by
        rw [FubiniTree.toList_node]
        rfl
      have hp_head : p.head? = some (rootChild rootChildren A' u a₀) := by
        obtain ⟨t', ht'⟩ := hpref
        change (rootStep rootChildren A' u a₀).path ++ t' = p at ht'
        rw [← ht', List.head?_append]
        simp [rootStep]
      have hn : some n₁ = some (rootChild rootChildren A' u a₀) := by
        rw [← hhead, ← hx, hlist, hp_head]
      have hm' : m = u (2 * binCode [a₀]) := hm
      exact ⟨hm' ▸ (hx ▸ hmem), Option.some.inj hn⟩

theorem evalRoot_binCode_le {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))}
    {u : ℕ → ℕ} (hu : ∀ i, i ≤ u i) {s : List ℕ} {x : FubiniTree.Leaf (.node rootChildren)}
    (hx : evalRoot rootChildren A' u s = some x) :
    2 * binCode s + 1 ≤ FubiniTree.leafMaxCoord x := by
  induction s using List.reverseRecOn with
  | nil => simp [evalRoot_nil] at hx
  | append_singleton prev b _ =>
    simp only [evalRoot] at hx
    cases hws : walkState rootChildren A' u (prev ++ [b]) with
    | none => simp [hws] at hx
    | some st =>
      rw [hws] at hx
      rcases st with ⟨m, p, sub, hsub⟩
      cases sub with
      | node _ => simp at hx
      | leaf =>
        simp only [Option.some.injEq] at hx
        subst hx
        have h0 : FubiniTree.toList (t := .leaf) () = [] := FubiniTree.toList_leaf _
        have hlist : FubiniTree.toList (FubiniTree.prependPath p hsub ()) = p :=
          (FubiniTree.toList_prependPath p hsub ()).trans (by rw [h0, List.append_nil])
        by_cases hprev : prev = []
        · subst hprev
          simp only [List.nil_append, walkState_singleton, Option.some.injEq] at hws
          have hp : p = (rootStep rootChildren A' u b).path := congrArg WalkState.path hws.symm
          have hmem : rootChild rootChildren A' u b ∈ p := by
            rw [hp]; simp [rootStep]
          have hle := FubiniTree.mem_toList_le_leafMaxCoord (hlist ▸ hmem)
          exact (hu _).trans ((le_choosePosChild _ _).trans hle)
        · rw [walkState_append_singleton _ _ _ hprev b, Option.bind_eq_some_iff] at hws
          rcases hws with ⟨⟨m₀, p₀, sub₀, hsub₀⟩, _, hstep⟩
          cases sub₀ with
          | leaf => simp at hstep
          | node g =>
            simp only [childStep_node, Option.some.injEq] at hstep
            have hp : p = p₀ ++ [nextChild A' u (prev ++ [b]) m₀ p₀ hsub₀] :=
              congrArg WalkState.path hstep.symm
            have hmem : nextChild A' u (prev ++ [b]) m₀ p₀ hsub₀ ∈ p := by
              rw [hp]; simp
            have hle := FubiniTree.mem_toList_le_leafMaxCoord (hlist ▸ hmem)
            exact (hu _).trans ((le_choosePosChild _ _).trans hle)

theorem continuous_evalSetMap (rootChildren : ℕ → FubiniTree)
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) :
    Continuous (fun z : Descriptive.InfSubNat ↦ setToBool (evalSet rootChildren A' z.enum)) := by
  rw [continuous_pi_iff]
  intro x
  let M := FubiniTree.leafMaxCoord x
  have hclopen : IsClopen {z : Descriptive.InfSubNat | x ∈ evalSet rootChildren A' z.enum} := by
    let S : Finset (List ℕ) := (Finset.range (M + 1)).image binDecode
    have hEq :
        {z : Descriptive.InfSubNat | x ∈ evalSet rootChildren A' z.enum} =
          ⋃ s ∈ S, {z : Descriptive.InfSubNat | evalRoot rootChildren A' z.enum s = some x} := by
      ext z
      simp only [Set.mem_ofPred_eq, mem_evalSet_iff, Set.mem_iUnion, S]
      refine ⟨fun ⟨s, hs⟩ ↦ ⟨s, ?_, hs⟩, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
      have hle := evalRoot_binCode_le (fun i ↦ z.le_enum i) hs
      exact binCode_le_mem_image_range (M := M) (by omega)
    rw [hEq]
    refine S.finite_toSet.isClopen_biUnion fun s hs ↦ ?_
    have hs_le : binCode s ≤ M := by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      have hinv : binCode (binDecode k) = k := by simpa using binListEquiv.right_inv k
      rw [hinv]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let proj : Descriptive.InfSubNat → (Fin (2 * M + 2) → ℕ) := fun z i ↦ z.enum i.1
    have hproj : Continuous proj :=
      continuous_pi fun i ↦ Descriptive.InfSubNat.continuous_enum i.1
    let pad : (Fin (2 * M + 2) → ℕ) → (ℕ → ℕ) := fun v i ↦
      if h : i < 2 * M + 2 then v ⟨i, h⟩ else 0
    have hpre :
        {z : Descriptive.InfSubNat | evalRoot rootChildren A' z.enum s = some x} =
          proj ⁻¹' {v : Fin (2 * M + 2) → ℕ | evalRoot rootChildren A' (pad v) s = some x} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have hcong := evalRoot_congr_lt (rootChildren := rootChildren) (A' := A')
        (u₁ := z.enum) (u₂ := pad (proj z)) s fun i hi ↦ by
        have hlt : i < 2 * M + 2 := by omega
        simp [pad, proj, hlt]
      rw [hcong]
    exact hpre ▸ (isClopen_discrete _).preimage hproj
  rw [continuous_discrete_rng]
  rintro (_ | _)
  · exact (by ext z; simp : (fun z ↦ setToBool (evalSet rootChildren A' z.enum) x) ⁻¹' {false} =
      {z : Descriptive.InfSubNat | x ∈ evalSet rootChildren A' z.enum}ᶜ) ▸
        hclopen.isClosed.isOpen_compl
  · exact (by ext z; simp : (fun z ↦ setToBool (evalSet rootChildren A' z.enum) x) ⁻¹' {true} =
      {z : Descriptive.InfSubNat | x ∈ evalSet rootChildren A' z.enum}) ▸ hclopen.isOpen

private lemma subtree_eval_notMem_ideal {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))}
    (u : ℕ → ℕ) (hu : ∀ i, i ≤ u i) :
    ∀ (sub : FubiniTree) (s : List ℕ) (m : ℕ) (p : List ℕ)
      (hsub : (FubiniTree.node rootChildren).subtree p = some sub),
      s ≠ [] → walkState rootChildren A' u s = some ⟨m, p, sub, hsub⟩ →
      {y : sub.Leaf |
        ∃ rest : List ℕ, evalRoot rootChildren A' u (s ++ rest) =
          some (FubiniTree.prependPath p hsub y)} ∉ sub.ideal
  | .leaf, s, m, p, hsub, _, hws => by
    refine (FubiniTree.mem_ideal_leaf_iff.not).mpr (Set.nonempty_iff_ne_empty.mp ⟨(), ⟨[], ?_⟩⟩)
    simp [evalRoot, hws]
  | .node g, s, m, p, hsub, hs_ne, hws => by
    rw [FubiniTree.mem_ideal_node_iff]
    let stepN (b : ℕ) : ℕ := nextChild A' u (s ++ [b]) m p hsub
    have hle_b : ∀ b : ℕ, b ≤ stepN b := fun b ↦ by
      have h1 : b < binCode (s ++ [b]) := lt_binCode_of_mem (by simp)
      exact (by omega : b ≤ 2 * binCode (s ++ [b]) + 1).trans
        ((hu _).trans (le_choosePosChild _ _))
    have hinf : (Set.range stepN).Infinite :=
      Set.infinite_iff_exists_gt.mpr fun M ↦ ⟨stepN (M + 1), ⟨M + 1, rfl⟩,
        Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (hle_b (M + 1))⟩
    refine fun hfin ↦ hinf (hfin.subset ?_)
    rintro _ ⟨b, rfl⟩
    have hws_b : walkState rootChildren A' u (s ++ [b]) =
        some ⟨m, p ++ [stepN b], g (stepN b), subtree_append_node hsub (stepN b)⟩ := by
      rw [walkState_append_singleton _ _ _ hs_ne b, hws]
      rfl
    have ih := subtree_eval_notMem_ideal u hu (g (stepN b)) (s ++ [b]) m (p ++ [stepN b])
      (subtree_append_node hsub (stepN b)) (by simp) hws_b
    refine fun hmem ↦ ih (FubiniTree.ideal _ |>.subset_mem ?_ hmem)
    rintro y ⟨rest, hrest⟩
    refine ⟨b :: rest, ?_⟩
    rw [show s ++ b :: rest = (s ++ [b]) ++ rest by simp, hrest,
      FubiniTree.prependPath_append_singleton]

/-- For every `u` with `∀ i, i ≤ u i`, any superset of the leaves produced on an infinite set
`S` of root indices is `ideal`-positive. -/
theorem evalSet_subset_notMem_ideal {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))}
    {u : ℕ → ℕ} (hu : ∀ i, i ≤ u i) {S : Set ℕ} (hS : S.Infinite)
    {T : Set (FubiniTree.Leaf (.node rootChildren))}
    (hT : ∀ a₀ ∈ S, ∀ rest : List ℕ, ∀ x,
      evalRoot rootChildren A' u (a₀ :: rest) = some x → x ∈ T) :
    T ∉ FubiniTree.ideal (.node rootChildren) := by
  rw [FubiniTree.mem_ideal_node_iff]
  let n₀ (a₀ : ℕ) : ℕ := rootChild rootChildren A' u a₀
  have hle_a : ∀ a₀ : ℕ, a₀ ≤ n₀ a₀ := fun a₀ ↦ by
    have h1 : a₀ < binCode [a₀] := lt_binCode_of_mem (by simp)
    exact (by omega : a₀ ≤ 2 * binCode [a₀] + 1).trans ((hu _).trans (le_choosePosChild _ _))
  have hinf : (n₀ '' S).Infinite :=
    Set.infinite_iff_exists_gt.mpr fun M ↦ by
      obtain ⟨a₀, ha₀S, ha₀M⟩ := hS.exists_gt M
      exact ⟨n₀ a₀, ⟨a₀, ha₀S, rfl⟩, ha₀M.trans_le (hle_a a₀)⟩
  refine fun hfin ↦ hinf (hfin.subset ?_)
  rintro _ ⟨a₀, ha₀S, rfl⟩
  have hsub := subtree_eval_notMem_ideal u hu (rootChildren (n₀ a₀)) [a₀]
    (u (2 * binCode [a₀])) [n₀ a₀] (subtree_singleton_node rootChildren (n₀ a₀)) (by simp) rfl
  intro hmem
  apply hsub
  refine (FubiniTree.ideal _).subset_mem (B := {y : (rootChildren (n₀ a₀)).Leaf | ⟨n₀ a₀, y⟩ ∈ T})
    ?_ hmem
  rintro y ⟨rest, hrest⟩
  rw [prependPath_singleton_root] at hrest
  exact hT a₀ ha₀S rest ⟨n₀ a₀, y⟩ hrest

theorem evalSet_notMem_ideal {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))}
    {u : ℕ → ℕ} (hu : ∀ i, i ≤ u i) :
    evalSet rootChildren A' u ∉ FubiniTree.ideal (.node rootChildren) :=
  evalSet_subset_notMem_ideal hu Set.infinite_univ fun a₀ _ rest _ hx ↦ ⟨a₀ :: rest, hx⟩

theorem evalSet_inter_mem_ideal {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))}
    (hA' : ∀ m : ℕ, A' m ∉ FubiniTree.ideal (.node rootChildren))
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (A' m₁) (A' m₂))
    {u : ℕ → ℕ} (hu : StrictMono u) (m : ℕ) :
    evalSet rootChildren A' u ∩ A' m ∈ FubiniTree.ideal (.node rootChildren) := by
  rw [FubiniTree.mem_ideal_node_iff]
  let n₀ (a₀ : ℕ) : ℕ := rootChild rootChildren A' u a₀
  have hsub :
      {n : ℕ | {y : (rootChildren n).Leaf | ⟨n, y⟩ ∈ evalSet rootChildren A' u ∩ A' m} ∉
          (rootChildren n).ideal} ⊆
        n₀ '' {a₀ : ℕ | u (2 * binCode [a₀]) = m} := by
    intro n hn
    by_contra hnot
    have hempty : {y : (rootChildren n).Leaf | ⟨n, y⟩ ∈ evalSet rootChildren A' u ∩ A' m} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨s, hs⟩, hym⟩
      cases s with
      | nil => simp [evalRoot_nil] at hs
      | cons a₀ rest =>
        obtain ⟨hxA', hxfst⟩ := evalRoot_mem_slice hA' u hs
        have hm_eq : u (2 * binCode [a₀]) = m := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) hxA' hym
        exact hnot ⟨a₀, hm_eq, hxfst.symm⟩
    exact hn (hempty ▸ (rootChildren n).ideal.empty_mem)
  have hmono_a : StrictMono (fun a₀ : ℕ ↦ u (2 * binCode [a₀])) :=
    hu.comp (strictMono_nat_of_lt_succ fun a₀ ↦ by
      simp only [binCode_singleton]
      have hpos : 0 < 2 ^ a₀ := Nat.two_pow_pos a₀
      rw [pow_succ]
      omega)
  have hsubfin : {a₀ : ℕ | u (2 * binCode [a₀]) = m}.Subsingleton :=
    fun a₁ ha₁ a₂ ha₂ ↦ hmono_a.injective (ha₁.trans ha₂.symm)
  exact (hsubfin.finite.image n₀).subset hsub

/-! ### 4. Branch-target positivity for Claim 1 -/

/-- Set of leaves in `st.sub.Leaf` landing inside `C` under some continuation `s ++ rest`. -/
def branchTarget {rootChildren : ℕ → FubiniTree}
    (A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))) (u : ℕ → ℕ)
    (C : Set (FubiniTree.Leaf (.node rootChildren))) (s : List ℕ)
    (st : WalkState rootChildren) : Set st.sub.Leaf :=
  {y : st.sub.Leaf |
    FubiniTree.prependPath st.path st.hsub y ∈ C ∧
      ∃ rest : List ℕ,
        evalRoot rootChildren A' u (s ++ rest) =
          some (FubiniTree.prependPath st.path st.hsub y)}

@[simp]
lemma mem_branchTarget_iff {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} {u : ℕ → ℕ}
    {C : Set (FubiniTree.Leaf (.node rootChildren))} {s : List ℕ}
    {st : WalkState rootChildren} {y : st.sub.Leaf} :
    y ∈ branchTarget A' u C s st ↔
      FubiniTree.prependPath st.path st.hsub y ∈ C ∧
        ∃ rest : List ℕ,
          evalRoot rootChildren A' u (s ++ rest) =
            some (FubiniTree.prependPath st.path st.hsub y) :=
  Iff.rfl

private lemma walkState_eq_none_append {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} (u : ℕ → ℕ)
    {s : List ℕ} (hs : s ≠ []) (hnone : walkState rootChildren A' u s = none) (rest : List ℕ) :
    walkState rootChildren A' u (s ++ rest) = none := by
  cases s with
  | nil => exact absurd rfl hs
  | cons a₀ r =>
    rw [List.cons_append, walkState, walkStateAux_append]
    change walkStateAux rootChildren A' u ([a₀] ++ r) (walkState rootChildren A' u (a₀ :: r)) rest =
      none
    rw [hnone, walkStateAux_none]

theorem evalRoot_eq_some_prependPath {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} (u : ℕ → ℕ)
    {s : List ℕ} {st : WalkState rootChildren} (hs : s ≠ [])
    (hws : walkState rootChildren A' u s = some st)
    {rest : List ℕ} {x : FubiniTree.Leaf (.node rootChildren)}
    (hx : evalRoot rootChildren A' u (s ++ rest) = some x) :
    ∃ y : st.sub.Leaf, x = FubiniTree.prependPath st.path st.hsub y := by
  induction rest generalizing s st with
  | nil =>
    simp only [List.append_nil, evalRoot, hws] at hx
    rcases st with ⟨m, p, sub, hsub⟩
    cases sub with
    | node _ => simp at hx
    | leaf =>
      simp only [Option.some.injEq] at hx
      exact ⟨(), hx.symm⟩
  | cons b rest ih =>
    have hws_b : walkState rootChildren A' u (s ++ [b]) =
        childStep rootChildren A' u (s ++ [b]) st := by
      rw [walkState_append_singleton _ _ _ hs b, hws, Option.bind_some]
    rcases st with ⟨m, p, sub, hsub⟩
    cases sub with
    | leaf =>
      have hnone : walkState rootChildren A' u (s ++ [b]) = none := by
        rw [hws_b]; rfl
      have hnone' := walkState_eq_none_append u (by simp : s ++ [b] ≠ []) hnone rest
      rw [show s ++ b :: rest = (s ++ [b]) ++ rest by simp] at hx
      simp only [evalRoot, hnone'] at hx
      cases hx
    | node g =>
      let n := nextChild A' u (s ++ [b]) m p hsub
      let st' : WalkState rootChildren := ⟨m, p ++ [n], g n, subtree_append_node hsub n⟩
      have hws' : walkState rootChildren A' u (s ++ [b]) = some st' := hws_b
      rw [show s ++ b :: rest = (s ++ [b]) ++ rest by simp] at hx
      obtain ⟨y', hy'⟩ := ih (s := s ++ [b]) (by simp) hws' hx
      refine ⟨⟨n, y'⟩, ?_⟩
      rw [hy']
      exact FubiniTree.prependPath_append_singleton p hsub n y'

theorem exists_pos_branch_root {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} {u : ℕ → ℕ} (hu : ∀ i, i ≤ u i)
    {C : Set (FubiniTree.Leaf (.node rootChildren))}
    (hC_sub : C ⊆ evalSet rootChildren A' u)
    (hC_pos : C ∉ FubiniTree.ideal (.node rootChildren)) (M : ℕ) :
    ∃ a₀ ≥ M,
      branchTarget A' u C [a₀] (rootStep rootChildren A' u a₀) ∉
        (rootStep rootChildren A' u a₀).sub.ideal := by
  by_contra! hle
  let n₀ (a₀ : ℕ) : ℕ := rootChild rootChildren A' u a₀
  have hle_a : ∀ a₀ : ℕ, a₀ ≤ n₀ a₀ := fun a₀ ↦ by
    have h1 : a₀ < binCode [a₀] := lt_binCode_of_mem (by simp)
    exact (by omega : a₀ ≤ 2 * binCode [a₀] + 1).trans ((hu _).trans (le_choosePosChild _ _))
  let K := (Finset.range M).sup n₀
  rw [FubiniTree.mem_ideal_node_iff] at hC_pos
  apply hC_pos
  refine (Finset.range (K + 1)).finite_toSet.subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hKn
  let B : Finset ℕ := (Finset.range (n + 1)).filter fun a₀ ↦ n₀ a₀ = n
  let piece (a₀ : ℕ) : Set (rootChildren n).Leaf :=
    {y : (rootChildren n).Leaf |
      ∃ h : n₀ a₀ = n,
        (congrArg (fun k ↦ (rootChildren k).Leaf) h.symm).mp y ∈
          (branchTarget A' u C [a₀] (rootStep rootChildren A' u a₀) :
            Set (rootChildren (n₀ a₀)).Leaf)}
  have hpiece_mem : ∀ a₀ ∈ B, piece a₀ ∈ (rootChildren n).ideal := fun a₀ ha₀ ↦ by
    obtain ⟨_, hn₀⟩ := Finset.mem_filter.mp ha₀
    have haM : M ≤ a₀ := by
      by_contra! hlt
      have hleK : n₀ a₀ ≤ K := Finset.le_sup (f := n₀) (Finset.mem_range.mpr hlt)
      omega
    have hmem : branchTarget A' u C [a₀] (rootStep rootChildren A' u a₀) ∈
        (rootStep rootChildren A' u a₀).sub.ideal := hle a₀ haM
    subst hn₀
    have hEq : piece a₀ = branchTarget A' u C [a₀] (rootStep rootChildren A' u a₀) := by
      ext y; simp only [piece, Set.mem_ofPred_eq]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp, h⟩⟩
    exact hEq ▸ hmem
  have hsub_union : {y : (rootChildren n).Leaf | ⟨n, y⟩ ∈ C} ⊆ ⋃ a₀ ∈ B, piece a₀ := by
    intro y hyC
    obtain ⟨s, hs⟩ := hC_sub hyC
    cases s with
    | nil => simp [evalRoot_nil] at hs
    | cons a₀ rest =>
      have hws₀ : walkState rootChildren A' u [a₀] = some (rootStep rootChildren A' u a₀) := rfl
      obtain ⟨y', hy'⟩ :=
        evalRoot_eq_some_prependPath u (s := [a₀]) (by simp) hws₀ (rest := rest) hs
      have hpp : FubiniTree.prependPath (rootStep rootChildren A' u a₀).path
          (rootStep rootChildren A' u a₀).hsub y' =
          (⟨n₀ a₀, y'⟩ : FubiniTree.Leaf (.node rootChildren)) :=
        prependPath_singleton_root (n₀ a₀) _ y'
      rw [hpp] at hy'
      change (⟨n, y⟩ : Σ k, FubiniTree.Leaf (rootChildren k)) = ⟨n₀ a₀, y'⟩ at hy'
      obtain ⟨hn_eq, hy_heq⟩ := Sigma.mk.inj hy'
      subst hn_eq
      obtain rfl : y = y' := eq_of_heq hy_heq
      have haB : a₀ ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_a a₀)), rfl⟩
      refine Set.mem_biUnion haB ⟨rfl, ?_, rest, ?_⟩
      · change FubiniTree.prependPath (rootStep rootChildren A' u a₀).path
            (rootStep rootChildren A' u a₀).hsub y ∈ C
        rw [hpp]
        exact hyC
      · change evalRoot rootChildren A' u ([a₀] ++ rest) =
            some (FubiniTree.prependPath (rootStep rootChildren A' u a₀).path
              (rootStep rootChildren A' u a₀).hsub y)
        rw [hpp]
        exact hs
  exact hn ((rootChildren n).ideal.subset_mem hsub_union
    ((rootChildren n).ideal.biUnion_finset_mem B piece hpiece_mem))

theorem exists_pos_branch_step {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} {u : ℕ → ℕ} (hu : ∀ i, i ≤ u i)
    {C : Set (FubiniTree.Leaf (.node rootChildren))} {s : List ℕ} (hs : s ≠ [])
    {m : ℕ} {p : List ℕ} {g : ℕ → FubiniTree}
    {hsub : (FubiniTree.node rootChildren).subtree p = some (.node g)}
    (hws : walkState rootChildren A' u s = some ⟨m, p, .node g, hsub⟩)
    (hst_pos : branchTarget A' u C s ⟨m, p, .node g, hsub⟩ ∉ FubiniTree.ideal (.node g))
    (M : ℕ) :
    ∃ b ≥ M,
      let n := nextChild A' u (s ++ [b]) m p hsub
      branchTarget A' u C (s ++ [b]) ⟨m, p ++ [n], g n, subtree_append_node hsub n⟩ ∉
        (g n).ideal := by
  let nStep (b : ℕ) : ℕ := nextChild A' u (s ++ [b]) m p hsub
  let stOf (b : ℕ) : WalkState rootChildren :=
    ⟨m, p ++ [nStep b], g (nStep b), subtree_append_node hsub (nStep b)⟩
  by_contra! hle
  have hle_b : ∀ b : ℕ, b ≤ nStep b := fun b ↦ by
    have h1 : b < binCode (s ++ [b]) := lt_binCode_of_mem (by simp)
    exact (by omega : b ≤ 2 * binCode (s ++ [b]) + 1).trans ((hu _).trans (le_choosePosChild _ _))
  let K := (Finset.range M).sup nStep
  rw [FubiniTree.mem_ideal_node_iff] at hst_pos
  apply hst_pos
  refine (Finset.range (K + 1)).finite_toSet.subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hKn
  let B : Finset ℕ := (Finset.range (n + 1)).filter fun b ↦ nStep b = n
  let piece (b : ℕ) : Set (g n).Leaf :=
    {y : (g n).Leaf |
      ∃ h : nStep b = n,
        (congrArg (fun k ↦ (g k).Leaf) h.symm).mp y ∈
          (branchTarget A' u C (s ++ [b]) (stOf b) : Set (g (nStep b)).Leaf)}
  have hpiece_mem : ∀ b ∈ B, piece b ∈ (g n).ideal := fun b hb ↦ by
    obtain ⟨_, hnb⟩ := Finset.mem_filter.mp hb
    have hbM : M ≤ b := by
      by_contra! hlt
      have hleK : nStep b ≤ K := Finset.le_sup (f := nStep) (Finset.mem_range.mpr hlt)
      omega
    have hmem : branchTarget A' u C (s ++ [b]) (stOf b) ∈ (g (nStep b)).ideal :=
      not_not.mp (hle b hbM)
    subst hnb
    have hEq : piece b = branchTarget A' u C (s ++ [b]) (stOf b) := by
      ext y; simp only [piece, Set.mem_ofPred_eq]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp, h⟩⟩
    exact hEq ▸ hmem
  have hsub_union :
      {y : (g n).Leaf | ⟨n, y⟩ ∈ branchTarget A' u C s ⟨m, p, .node g, hsub⟩} ⊆
        ⋃ b ∈ B, piece b := by
    rintro y ⟨hyC, rest, hrest⟩
    cases rest with
    | nil =>
      simp only [List.append_nil, evalRoot, hws] at hrest
      cases hrest
    | cons b rest' =>
      have hws_b : walkState rootChildren A' u (s ++ [b]) = some (stOf b) := by
        rw [walkState_append_singleton _ _ _ hs b, hws]
        rfl
      rw [show s ++ b :: rest' = (s ++ [b]) ++ rest' by simp] at hrest
      obtain ⟨y', hy'⟩ :=
        evalRoot_eq_some_prependPath u (s := s ++ [b]) (by simp) hws_b (rest := rest') hrest
      rw [FubiniTree.prependPath_append_singleton p hsub (nStep b) y'] at hy'
      have hmk := FubiniTree.prependPath_injective hsub hy'
      change (⟨n, y⟩ : Σ k, FubiniTree.Leaf (g k)) = ⟨nStep b, y'⟩ at hmk
      obtain ⟨hn_eq, hy_heq⟩ := Sigma.mk.inj hmk
      subst hn_eq
      obtain rfl : y = y' := eq_of_heq hy_heq
      have hbB : b ∈ B :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_b b)), rfl⟩
      refine Set.mem_biUnion hbB ⟨rfl, ?_, rest', ?_⟩
      · change FubiniTree.prependPath (p ++ [nStep b]) (subtree_append_node hsub (nStep b)) y ∈ C
        rw [FubiniTree.prependPath_append_singleton p hsub (nStep b) y]
        exact hyC
      · change evalRoot rootChildren A' u ((s ++ [b]) ++ rest') =
            some (FubiniTree.prependPath (p ++ [nStep b]) (subtree_append_node hsub (nStep b)) y)
        rw [FubiniTree.prependPath_append_singleton p hsub (nStep b) y]
        exact hrest
  exact hn ((g n).ideal.subset_mem hsub_union
    ((g n).ideal.biUnion_finset_mem B piece hpiece_mem))

attribute [nolint defsWithUnderscore]
  WalkState.m WalkState.path WalkState.sub branchTarget childStep choosePosChild evalRoot evalSet
  leafSection nextChild rootChild rootStep walkState

end Papers.arxiv_2510_17399
