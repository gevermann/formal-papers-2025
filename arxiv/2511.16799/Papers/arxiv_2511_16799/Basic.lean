module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Labeled histories and maximally probable labeled topologies with multifurcation",
   arXiv:2511.16799 (v1), https://arxiv.org/abs/2511.16799v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.LabeledHistory

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card

/-!
# At-Most-$r$-Furcating Trees, Bifurcatability, and Padded Subtree Tuples

This module establishes the foundational definitions and shape-invariance properties for rooted
at-most-$r$-furcating trees, cherry and broomstick nodes, bifurcatability, padded $r$-subtree
decompositions $s(T)$, and the Figure 1 benchmark trees on top of `TauCeti.ReducedPlanarTree`,
`SimpleGraph.CanonTree`, and `PhylogeneticTree` (`PaperLib.Combinatorics.PhylogeneticTree`).

## Main declarations

- `IsAtMostRFurcating`, `IsCherryTree`, `IsBroomstickTree`, `nonLeafChildCount`, `IsBifurcatable`:
  at-most-$r$-furcation, cherry and broomstick subtrees, non-leaf child counts, bifurcatability,
  and invariance under `PhylogeneticTree.toCanonTree`.
- `paddedSubtree`, `optNumLeaves`, `optNumInternal`, `optTreeHeight`, `optNumLabeledHistories`,
  `optEventHistoriesCount`: immediate subtree tuple $s(T) \in A \times A \times (A \cup \emptyset)
  \times \cdots \times (A \cup \emptyset)$ with trailing empty entries and extended statistics.
- `fig1A`, `fig1B`, `fig1C`: concrete bifurcatable and non-bifurcatable tree witnesses.

## Source correspondence

Corresponds to Section 2 and the tree-statistic conventions of
Sections 3.1–3.2 of Emily H. Dickey and Noah A. Rosenberg, *Labeled histories and maximally
probable labeled topologies with multifurcation* (`arXiv:2511.16799v1`, `mainForArxiv.tex`,
lines 66–107, 161–168, 387–416). All results rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-! ### 1. At-Most-$r$-Furcation, Cherries, Broomsticks, and Bifurcatability -/

/-- Predicate asserting that every internal node of `t` has between `2` and `r` children
(an at-most-$r$-furcating rooted tree). -/
def IsAtMostRFurcating (r : ℕ) : ReducedPlanarTree → Prop
  | .leaf => True
  | .node k children => k + 2 ≤ r ∧ ∀ i, IsAtMostRFurcating r (children i)

@[simp, grind =]
theorem isAtMostRFurcating_leaf (r : ℕ) : IsAtMostRFurcating r .leaf ↔ True := by rfl

@[simp, grind =]
theorem isAtMostRFurcating_node (r k : ℕ) (children : Fin (k + 2) → ReducedPlanarTree) :
    IsAtMostRFurcating r (.node k children) ↔
      k + 2 ≤ r ∧ ∀ i, IsAtMostRFurcating r (children i) := by rfl

/-- Decidability of `IsAtMostRFurcating r t`. -/
instance instDecidableIsAtMostRFurcating (r : ℕ) :
    ∀ t : ReducedPlanarTree, Decidable (IsAtMostRFurcating r t)
  | .leaf => decidable_of_iff True (isAtMostRFurcating_leaf r).symm
  | .node k children =>
    let _ := fun i ↦ instDecidableIsAtMostRFurcating r (children i)
    decidable_of_iff (k + 2 ≤ r ∧ ∀ i, IsAtMostRFurcating r (children i))
      (isAtMostRFurcating_node r k children).symm

/-- Monotonicity of `IsAtMostRFurcating` in the maximum branching bound `r`. -/
theorem IsAtMostRFurcating.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    ∀ {t : ReducedPlanarTree}, IsAtMostRFurcating r₁ t → IsAtMostRFurcating r₂ t
  | .leaf, _ => trivial
  | .node _ _, ⟨hk, hc⟩ => ⟨hk.trans hr, fun i ↦ (hc i).mono hr⟩

/-- Every reduced planar tree is at-most-`t.numLeaves`-furcating. -/
theorem isAtMostRFurcating_numLeaves :
    ∀ t : ReducedPlanarTree, IsAtMostRFurcating t.numLeaves t
  | .leaf => trivial
  | .node k children => by
    refine ⟨ReducedPlanarTree.arity_le_numLeaves_node k children, fun i ↦ ?_⟩
    exact (isAtMostRFurcating_numLeaves (children i)).mono
      (ReducedPlanarTree.numLeaves_child_lt k children i).le

/-- Every strictly $r$-furcating tree is at-most-$r$-furcating. -/
theorem isAtMostRFurcating_of_isStrictlyRFurcating {r : ℕ} :
    ∀ {t : ReducedPlanarTree}, IsStrictlyRFurcating r t → IsAtMostRFurcating r t
  | .leaf, _ => trivial
  | .node k children, ht => by
    obtain ⟨hk, hc⟩ := (isStrictlyRFurcating_node r k children).mp ht
    exact ⟨hk.le, fun i ↦ isAtMostRFurcating_of_isStrictlyRFurcating (hc i)⟩

/-- At-most-2-furcating trees coincide with strictly bifurcating trees. -/
theorem isStrictlyBifurcating_iff_isAtMostRFurcating_two :
    ∀ t : ReducedPlanarTree, IsStrictlyBifurcating t ↔ IsAtMostRFurcating 2 t
  | .leaf => by simp
  | .node k children => by
    simp only [IsStrictlyBifurcating, isStrictlyRFurcating_node, isAtMostRFurcating_node]
    refine ⟨fun ⟨hk, hc⟩ ↦ ⟨hk.le, fun i ↦
        (isStrictlyBifurcating_iff_isAtMostRFurcating_two _).mp (hc i)⟩,
      fun ⟨hk, hc⟩ ↦ ⟨by omega, fun i ↦
        (isStrictlyBifurcating_iff_isAtMostRFurcating_two _).mpr (hc i)⟩⟩

/-- `binaryNode l u` is at-most-$r$-furcating (for `2 ≤ r`) iff `l` and `u` are. -/
@[simp, grind =]
theorem isAtMostRFurcating_binaryNode_iff {r : ℕ} (hr : 2 ≤ r) (l u : ReducedPlanarTree) :
    IsAtMostRFurcating r (binaryNode l u) ↔ IsAtMostRFurcating r l ∧ IsAtMostRFurcating r u := by
  rw [binaryNode_def, isAtMostRFurcating_node, Fin.forall_fin_two]
  exact ⟨fun ⟨_, hl, hu⟩ ↦ ⟨hl, hu⟩, fun ⟨hl, hu⟩ ↦ ⟨by omega, hl, hu⟩⟩

/-- A *cherry* subtree is an internal node with exactly two children, both leaves (`corolla 0`). -/
def IsCherryTree (t : ReducedPlanarTree) : Prop :=
  t = .corolla 0

@[simp, grind =]
theorem isCherryTree_iff (t : ReducedPlanarTree) : IsCherryTree t ↔ t = .corolla 0 := Iff.rfl

/-- An $r$-*broomstick* subtree ($r \ge 2$) is an internal node whose $r$ children are all leaves
(`corolla (r - 2)`). -/
def IsBroomstickTree (r : ℕ) (t : ReducedPlanarTree) : Prop :=
  2 ≤ r ∧ t = .corolla (r - 2)

@[simp, grind =]
theorem isBroomstickTree_iff (r : ℕ) (t : ReducedPlanarTree) :
    IsBroomstickTree r t ↔ 2 ≤ r ∧ t = .corolla (r - 2) := Iff.rfl

/-- A 2-broomstick coincides with a cherry. -/
theorem isBroomstickTree_two_iff (t : ReducedPlanarTree) :
    IsBroomstickTree 2 t ↔ IsCherryTree t := by
  simp [IsBroomstickTree, IsCherryTree]

/-- Boolean test checking whether a `ReducedPlanarTree` is an internal node (non-leaf). -/
def isInternalNodeBool : ReducedPlanarTree → Bool
  | .leaf => false
  | .node _ _ => true

@[simp, grind =]
theorem isInternalNodeBool_leaf : isInternalNodeBool .leaf = false := by rfl

@[simp, grind =]
theorem isInternalNodeBool_node (k : ℕ) (children : Fin (k + 2) → ReducedPlanarTree) :
    isInternalNodeBool (.node k children) = true := by rfl

@[simp]
theorem isInternalNodeBool_eq_true_iff (t : ReducedPlanarTree) :
    isInternalNodeBool t = true ↔ t ≠ .leaf := by
  cases t <;> simp

@[simp]
theorem isInternalNodeBool_eq_false_iff (t : ReducedPlanarTree) :
    isInternalNodeBool t = false ↔ t = .leaf := by
  cases t <;> simp

/-- Number of non-leaf (internal) direct children of an internal node with child vector
`children`. -/
def nonLeafChildCount {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree) : ℕ :=
  (List.ofFn children).countP isInternalNodeBool

theorem nonLeafChildCount_def {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree) :
    nonLeafChildCount children = (List.ofFn children).countP isInternalNodeBool := by rfl

/-- `nonLeafChildCount` equals the cardinality of `{i : Fin (k + 2) | children i ≠ .leaf}`. -/
theorem nonLeafChildCount_eq_card_filter {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree)
    [DecidablePred fun i ↦ children i ≠ ReducedPlanarTree.leaf] :
    nonLeafChildCount children =
      (Finset.univ.filter fun i ↦ children i ≠ ReducedPlanarTree.leaf).card := by
  rw [nonLeafChildCount_def, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange (k + 2)).filter _)]
  congr 1
  ext i
  simp [Function.comp_def]

/-- `nonLeafChildCount` is at most the total number of children `k + 2`. -/
theorem nonLeafChildCount_le {k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree) :
    nonLeafChildCount children ≤ k + 2 := by
  simpa [nonLeafChildCount_def] using
    List.countP_le_length (p := isInternalNodeBool) (l := List.ofFn children)

/-- Predicate asserting that `t` is *bifurcatable*: every internal node has at most two
non-leaf children. -/
def IsBifurcatable : ReducedPlanarTree → Prop
  | .leaf => True
  | .node _ children =>
    nonLeafChildCount children ≤ 2 ∧ ∀ i, IsBifurcatable (children i)

@[simp, grind =]
theorem isBifurcatable_leaf : IsBifurcatable .leaf ↔ True := by rfl

@[simp, grind =]
theorem isBifurcatable_node (k : ℕ) (children : Fin (k + 2) → ReducedPlanarTree) :
    IsBifurcatable (.node k children) ↔
      nonLeafChildCount children ≤ 2 ∧ ∀ i, IsBifurcatable (children i) := by rfl

/-- Decidability of `IsBifurcatable t`. -/
instance instDecidableIsBifurcatable : ∀ t : ReducedPlanarTree, Decidable (IsBifurcatable t)
  | .leaf => decidable_of_iff True isBifurcatable_leaf.symm
  | .node k children =>
    let _ := fun i ↦ instDecidableIsBifurcatable (children i)
    decidable_of_iff (nonLeafChildCount children ≤ 2 ∧ ∀ i, IsBifurcatable (children i))
      (isBifurcatable_node k children).symm

/-- Every strictly bifurcating tree is bifurcatable. -/
theorem isBifurcatable_of_isStrictlyBifurcating :
    ∀ {t : ReducedPlanarTree}, IsStrictlyBifurcating t → IsBifurcatable t
  | .leaf, _ => trivial
  | .node k children, ht => by
    obtain ⟨hk, hc⟩ := (isStrictlyRFurcating_node 2 k children).mp ht
    refine ⟨?_, fun i ↦ isBifurcatable_of_isStrictlyBifurcating (hc i)⟩
    have hle := nonLeafChildCount_le children
    omega

/-- Any reduced planar tree with at most `5` leaves is bifurcatable, since three non-leaf
children would contribute at least `6` leaves. -/
theorem IsBifurcatable.of_numLeaves_le_five :
    ∀ {t : ReducedPlanarTree}, t.numLeaves ≤ 5 → IsBifurcatable t
  | .leaf, _ => trivial
  | .node k children, hle => by
    refine ⟨?_, fun i ↦ IsBifurcatable.of_numLeaves_le_five
      ((ReducedPlanarTree.numLeaves_child_lt k children i).le.trans hle)⟩
    have hbound : ∀ l : List ReducedPlanarTree,
        2 * l.countP isInternalNodeBool ≤ (l.map ReducedPlanarTree.numLeaves).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        cases x with
        | leaf =>
          rw [List.countP_cons_of_neg (by simp), List.map_cons,
            ReducedPlanarTree.numLeaves_leaf, List.sum_cons]
          omega
        | node m cs =>
          have hm := ReducedPlanarTree.arity_le_numLeaves_node m cs
          rw [List.countP_cons_of_pos (by simp), List.map_cons, List.sum_cons]
          omega
    have h1 := hbound (List.ofFn children)
    rw [List.map_ofFn, Function.comp_def, List.sum_ofFn, ← ReducedPlanarTree.numLeaves_node] at h1
    rw [← nonLeafChildCount_def] at h1
    omega

private lemma forall_iff_of_equiv {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂) {P : ι₁ → Prop} {Q : ι₂ → Prop}
    (h : ∀ i, P i ↔ Q (σ i)) : (∀ i, P i) ↔ (∀ j, Q j) := by
  refine ⟨fun h₁ j ↦ ?_, fun h₂ i ↦ (h i).mpr (h₂ (σ i))⟩
  simpa using (h (σ.symm j)).mp (h₁ (σ.symm j))

/-- Unlabeled shape invariance of `IsAtMostRFurcating`. -/
theorem isAtMostRFurcating_iff_of_toCanonTree_eq {r : ℕ} :
    ∀ {t₁ t₂ : ReducedPlanarTree}, toCanonTree t₁ = toCanonTree t₂ →
      (IsAtMostRFurcating r t₁ ↔ IsAtMostRFurcating r t₂)
  | .leaf, .leaf, _ => Iff.rfl
  | .leaf, .node k c, h => by
    rw [toCanonTree_leaf] at h
    exact absurd h.symm (toCanonTree_node_ne_leaf k c)
  | .node k c, .leaf, h => by
    rw [toCanonTree_leaf] at h
    exact absurd h (toCanonTree_node_ne_leaf k c)
  | .node k₁ c₁, .node k₂ c₂, h => by
    obtain ⟨hk, σ, hσ⟩ := childEquivOfToCanonTreeEq h
    have ih : ∀ i, IsAtMostRFurcating r (c₁ i) ↔ IsAtMostRFurcating r (c₂ (σ i)) :=
      fun i ↦ isAtMostRFurcating_iff_of_toCanonTree_eq (hσ i).symm
    subst hk
    simp only [isAtMostRFurcating_node, and_congr_right_iff]
    exact fun _ ↦ forall_iff_of_equiv σ ih
termination_by t₁ => t₁.numLeaves
decreasing_by exact ReducedPlanarTree.numLeaves_child_lt _ _ i

private lemma list_ofFn_perm_of_equiv {n : ℕ} {α : Type*} (σ : Fin n ≃ Fin n) (f : Fin n → α) :
    List.Perm (List.ofFn f) (List.ofFn (f ∘ σ)) := by
  have hperm : List.Perm (List.finRange n) ((List.finRange n).map σ) :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      ((List.nodup_finRange n).map σ.injective)).mpr fun x ↦ by
        simp only [List.mem_finRange, List.mem_map, true_iff]
        exact ⟨σ.symm x, trivial, σ.apply_symm_apply x⟩
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  exact hperm.map f

/-- Unlabeled shape invariance of `IsBifurcatable`. -/
theorem isBifurcatable_iff_of_toCanonTree_eq :
    ∀ {t₁ t₂ : ReducedPlanarTree}, toCanonTree t₁ = toCanonTree t₂ →
      (IsBifurcatable t₁ ↔ IsBifurcatable t₂)
  | .leaf, .leaf, _ => Iff.rfl
  | .leaf, .node k c, h => by
    rw [toCanonTree_leaf] at h
    exact absurd h.symm (toCanonTree_node_ne_leaf k c)
  | .node k c, .leaf, h => by
    rw [toCanonTree_leaf] at h
    exact absurd h (toCanonTree_node_ne_leaf k c)
  | .node k₁ c₁, .node k₂ c₂, h => by
    obtain ⟨hk, σ, hσ⟩ := childEquivOfToCanonTreeEq h
    have ih : ∀ i, IsBifurcatable (c₁ i) ↔ IsBifurcatable (c₂ (σ i)) :=
      fun i ↦ isBifurcatable_iff_of_toCanonTree_eq (hσ i).symm
    subst hk
    have hfun : (isInternalNodeBool ∘ c₁ ∘ σ.symm) = (isInternalNodeBool ∘ c₂) := by
      funext j
      simp only [Function.comp_apply]
      have hcan := hσ (σ.symm j)
      simp only [Equiv.apply_symm_apply] at hcan
      cases hc1 : c₁ (σ.symm j) <;> cases hc2 : c₂ j
      · rfl
      · rw [hc1, hc2, toCanonTree_leaf] at hcan
        exact False.elim (toCanonTree_node_ne_leaf _ _ hcan)
      · rw [hc1, hc2, toCanonTree_leaf] at hcan
        exact False.elim (toCanonTree_node_ne_leaf _ _ hcan.symm)
      · rfl
    have hperm : List.Perm
        ((List.ofFn c₁).map isInternalNodeBool)
        ((List.ofFn c₂).map isInternalNodeBool) := by
      refine ((list_ofFn_perm_of_equiv σ.symm c₁).map isInternalNodeBool).trans ?_
      rw [List.map_ofFn, List.map_ofFn, hfun]
    have hcard : nonLeafChildCount c₁ = nonLeafChildCount c₂ := by
      simp only [nonLeafChildCount_def, List.countP_eq_length_filter]
      have hp := hperm.filter (fun b ↦ b = true)
      rw [List.filter_map, List.filter_map] at hp
      simpa [Function.comp_def] using hp.length_eq
    simp only [isBifurcatable_node, hcard, and_congr_right_iff]
    exact fun _ ↦ forall_iff_of_equiv σ ih
termination_by t₁ => t₁.numLeaves
decreasing_by exact ReducedPlanarTree.numLeaves_child_lt _ _ i

/-! ### 2. Padded $r$-Subtree Decomposition $s(T)$ and Extended Tree Statistics -/

/-- Padded $j$-th immediate subtree $s_j(T) \in A \cup \{\emptyset\}$ of `t`, returning
`some (children j)` when `t = .node k children` and `j < k + 2`, and `none` otherwise. -/
def paddedSubtree (r : ℕ) : ReducedPlanarTree → Fin r → Option ReducedPlanarTree
  | .leaf, _ => none
  | .node k children, j =>
    if hj : j.1 < k + 2 then some (children ⟨j.1, hj⟩) else none

@[simp, grind =]
theorem paddedSubtree_leaf (r : ℕ) (j : Fin r) : paddedSubtree r .leaf j = none := by rfl

theorem paddedSubtree_node_of_lt {r k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree)
    (j : Fin r) (hj : j.1 < k + 2) :
    paddedSubtree r (.node k children) j = some (children ⟨j.1, hj⟩) := by
  simp [paddedSubtree, hj]

theorem paddedSubtree_node_of_ge {r k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree)
    (j : Fin r) (hj : k + 2 ≤ j.1) :
    paddedSubtree r (.node k children) j = none := by
  have hnot : ¬ j.1 < k + 2 := by omega
  simp [paddedSubtree, hnot]

/-- Trailing-empty property of $s(T)$: if $s_i(T) = \emptyset$, then $s_j(T) = \emptyset$ for all
$j \ge i$. -/
theorem paddedSubtree_eq_none_of_le {r : ℕ} (t : ReducedPlanarTree) {i j : Fin r} (hij : i ≤ j)
    (hi : paddedSubtree r t i = none) : paddedSubtree r t j = none := by
  cases t with
  | leaf => rfl
  | node k children =>
    simp only [paddedSubtree] at hi ⊢
    split_ifs at hi with hlt
    split_ifs with hlt2
    · exact absurd hlt2 (by have : i.1 ≤ j.1 := hij; omega)
    · rfl

/-- Extended leaf count $m : A \cup \{\emptyset\} \to \mathbb{N}$ with $m(\emptyset) = 0$. -/
def optNumLeaves : Option ReducedPlanarTree → ℕ
  | none => 0
  | some t => t.numLeaves

@[simp, grind =] theorem optNumLeaves_none : optNumLeaves none = 0 := by rfl
@[simp, grind =] theorem optNumLeaves_some (t : ReducedPlanarTree) :
    optNumLeaves (some t) = t.numLeaves := by rfl

/-- Extended internal-node count $w : A \cup \{\emptyset\} \to \mathbb{N}$ with
$w(\emptyset) = 0$. -/
def optNumInternal : Option ReducedPlanarTree → ℕ
  | none => 0
  | some t => t.numInternal

@[simp, grind =] theorem optNumInternal_none : optNumInternal none = 0 := by rfl
@[simp, grind =] theorem optNumInternal_some (t : ReducedPlanarTree) :
    optNumInternal (some t) = t.numInternal := by rfl

/-- Extended tree height $\delta : A \cup \{\emptyset\} \to \mathbb{N}$ with
$\delta(\emptyset) = 0$. -/
def optTreeHeight : Option ReducedPlanarTree → ℕ
  | none => 0
  | some t => treeHeight t

@[simp, grind =] theorem optTreeHeight_none : optTreeHeight none = 0 := by rfl
@[simp, grind =] theorem optTreeHeight_some (t : ReducedPlanarTree) :
    optTreeHeight (some t) = treeHeight t := by rfl

/-- Extended non-simultaneous history count $N : A \cup \{\emptyset\} \to \mathbb{N}$ with
$N(\emptyset) = 1$. -/
noncomputable def optNumLabeledHistories : Option ReducedPlanarTree → ℕ
  | none => 1
  | some t => numLabeledHistories t

@[simp, grind =] theorem optNumLabeledHistories_none : optNumLabeledHistories none = 1 := by rfl
@[simp, grind =] theorem optNumLabeledHistories_some (t : ReducedPlanarTree) :
    optNumLabeledHistories (some t) = numLabeledHistories t := by rfl

/-- Extended $z$-event tie-permitting history count $E : (A \cup \{\emptyset\}) \times \mathbb{N}
\to \mathbb{N}$ with $E(\emptyset, 0) = 1$ and $E(\emptyset, z) = 0$ for $z \ne 0$. -/
noncomputable def optEventHistoriesCount : Option ReducedPlanarTree → ℕ → ℕ
  | none, z => if z = 0 then 1 else 0
  | some t, z => eventHistoriesCount t z

@[simp, grind =] theorem optEventHistoriesCount_none (z : ℕ) :
    optEventHistoriesCount none z = if z = 0 then 1 else 0 := by rfl

@[simp, grind =] theorem optEventHistoriesCount_some (t : ReducedPlanarTree) (z : ℕ) :
    optEventHistoriesCount (some t) z = eventHistoriesCount t z := by rfl

/-! ### 3. Concrete Figure 1 Witnesses (`fig1A`, `fig1B`, `fig1C`) -/

/-- Figure 1(A): a bifurcatable at-most-trifurcating tree with a trifurcating root
(two internal subtrees and one leaf child) and a trifurcating internal node (one cherry and two
leaf children). -/
def fig1A : ReducedPlanarTree :=
  .node 1 fun i ↦ match i with
    | ⟨0, _⟩ => .node 0 fun j ↦ match j with
      | ⟨0, _⟩ => .node 0 fun _ ↦ .leaf
      | ⟨_ + 1, _⟩ => .node 1 fun _ ↦ .leaf
    | ⟨1, _⟩ => .node 1 fun j ↦ match j with
      | ⟨0, _⟩ => .node 0 fun _ ↦ .leaf
      | ⟨_ + 1, _⟩ => .leaf
    | ⟨_ + 2, _⟩ => .leaf

/-- Figure 1(B): a bifurcatable at-most-6-furcating tree. -/
def fig1B : ReducedPlanarTree :=
  .node 4 fun i ↦ match i with
    | ⟨0, _⟩ => .node 3 fun j ↦ match j with
      | ⟨0, _⟩ => .node 0 fun k ↦ match k with
        | ⟨0, _⟩ => .node 0 fun _ ↦ .leaf
        | ⟨_ + 1, _⟩ => .node 0 fun _ ↦ .node 0 fun _ ↦ .leaf
      | ⟨_ + 1, _⟩ => .leaf
    | ⟨_ + 1, _⟩ => .leaf

/-- Figure 1(C): a non-bifurcatable at-most-trifurcating tree whose root has three trifurcating
non-leaf children. -/
def fig1C : ReducedPlanarTree :=
  .node 1 fun _ ↦ .corolla 1

/-- Verification that `fig1A` is at-most-trifurcating, bifurcatable, and not strictly
bifurcating. -/
theorem fig1A_spec :
    IsAtMostRFurcating 3 fig1A ∧ IsBifurcatable fig1A ∧ ¬ IsStrictlyBifurcating fig1A := by
  decide

/-- Verification that `fig1B` is at-most-6-furcating, bifurcatable, and not strictly
bifurcating. -/
theorem fig1B_spec :
    IsAtMostRFurcating 6 fig1B ∧ IsBifurcatable fig1B ∧ ¬ IsStrictlyBifurcating fig1B := by
  decide

/-- Verification that `fig1C` is at-most-trifurcating and non-bifurcatable. -/
theorem fig1C_spec :
    IsAtMostRFurcating 3 fig1C ∧ ¬ IsBifurcatable fig1C := by
  rw [fig1C, ReducedPlanarTree.corolla_def]
  decide

end Papers.arxiv_2511_16799
