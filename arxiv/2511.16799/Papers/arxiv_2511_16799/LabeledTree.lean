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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2511_16799.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Canonical Leaf-Labeled Trees and Finite Phylogenetic Topologies

This module defines planar leaf-labeled trees `LabeledTree α`, the canonical minimum-leaf-label
ordering predicate `LabeledTree.IsCanon`, the label-forgetting projection `LabeledTree.forgetLabels`
onto `TauCeti.ReducedPlanarTree`, order-preserving relabeling and leaf-grafting operations, and the
finite type `LeafLabeledTopology n` of canonical leaf-labeled phylogenetic topologies on `Fin n`.

## Main declarations

- `LabeledTree`, `LabeledTree.map`, `LabeledTree.expandLeaves`, `LabeledTree.leafLabels`,
  `LabeledTree.minLeafOpt`, `LabeledTree.IsCanon`, `LabeledTree.forgetLabels`: canonical
  leaf-labeled trees ordered by minimum leaf label and their unlabeled `ReducedPlanarTree`
  projection.
- `LeafLabeledTopology`, `instFintypeLeafLabeledTopology`, `instDecidableEqLeafLabeledTopology`,
  `card_leafLabeledTopology_one`: canonical leaf-labeled topologies on `Fin n`.

## Source correspondence

Corresponds to the labeled-topology foundations of Section 2 of Emily H. Dickey and Noah A.
Rosenberg, *Labeled histories and maximally probable labeled topologies with multifurcation*
(`arXiv:2511.16799v1`, `mainForArxiv.tex`, lines 70–97). All results rely solely on standard Lean
axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-- Congruence helper for `ReducedPlanarTree.node` across equal arity parameters. -/
theorem planarNode_congr {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {c₁ : Fin (k₁ + 2) → ReducedPlanarTree} {c₂ : Fin (k₂ + 2) → ReducedPlanarTree}
    (hc : ∀ (j : ℕ) (h₁ : j < k₁ + 2) (h₂ : j < k₂ + 2), c₁ ⟨j, h₁⟩ = c₂ ⟨j, h₂⟩) :
    ReducedPlanarTree.node k₁ c₁ = ReducedPlanarTree.node k₂ c₂ := by
  subst hk
  congr 1
  funext i
  exact hc i.1 i.2 i.2

/-! ### 1. Planar Leaf-Labeled Trees and Canonical Minimum-Leaf Ordering -/

/-- A planar leaf-labeled tree with leaf labels in `α`. -/
inductive LabeledTree (α : Type*) : Type _
  | leaf (a : α) : LabeledTree α
  | node (children : List (LabeledTree α)) : LabeledTree α

/-- Depth of a `LabeledTree α`. -/
def labeledTreeDepth {α : Type*} : LabeledTree α → ℕ
  | .leaf _ => 0
  | .node cs => 1 + (cs.map labeledTreeDepth).foldl max 0

@[simp, grind =]
theorem labeledTreeDepth_leaf {α : Type*} (a : α) : labeledTreeDepth (.leaf a) = 0 := by
  rw [labeledTreeDepth]

@[simp, grind =]
theorem labeledTreeDepth_node {α : Type*} (cs : List (LabeledTree α)) :
    labeledTreeDepth (.node cs) = 1 + (cs.map labeledTreeDepth).foldl max 0 := by
  rw [labeledTreeDepth]

private lemma foldl_max_le_of_forall {l : List ℕ} {m k : ℕ} (hm : m ≤ k)
    (hl : ∀ x ∈ l, x ≤ k) : l.foldl max m ≤ k := by
  induction l generalizing m with
  | nil => exact hm
  | cons x xs ih =>
    exact ih (max_le hm (hl x List.mem_cons_self))
      (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- Strict depth decrease for direct children of `LabeledTree.node cs`. -/
theorem labeledTreeDepth_mem_lt {α : Type*} {cs : List (LabeledTree α)} {c : LabeledTree α}
    (hc : c ∈ cs) : labeledTreeDepth c < labeledTreeDepth (.node cs) := by
  have hle : ∀ (l : List ℕ) (m : ℕ), ∀ x ∈ l, x ≤ l.foldl max m := by
    intro l
    induction l with
    | nil => intro _ _ hx; nomatch hx
    | cons y ys ih =>
      intro m x hx
      rcases List.mem_cons.mp hx with rfl | hys
      · have hm : ∀ (l' : List ℕ) (a : ℕ), a ≤ l'.foldl max a := by
          intro l'
          induction l' with
          | nil => intro a; exact le_rfl
          | cons z zs ihz => intro a; exact (le_max_left a z).trans (ihz _)
        exact (le_max_right m x).trans (hm ys (max m x))
      · exact ih (max m y) x hys
  have hmem : labeledTreeDepth c ∈ cs.map labeledTreeDepth := List.mem_map.mpr ⟨c, hc, rfl⟩
  have h1 := hle (cs.map labeledTreeDepth) 0 _ hmem
  rw [labeledTreeDepth_node]
  omega

namespace LabeledTree

/-- Functorial relabeling of leaves in a `LabeledTree`. -/
def map {α β : Type*} (f : α → β) : LabeledTree α → LabeledTree β
  | .leaf a => .leaf (f a)
  | .node cs => .node (cs.map (fun c ↦ c.map f))
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (by assumption)

@[simp, grind =]
theorem map_leaf {α β : Type*} (f : α → β) (a : α) : (leaf a).map f = leaf (f a) := by
  rw [map]

@[simp, grind =]
theorem map_node {α β : Type*} (f : α → β) (cs : List (LabeledTree α)) :
    (node cs).map f = node (cs.map (fun c ↦ c.map f)) := by
  rw [map]

@[simp]
theorem map_id {α : Type*} : ∀ t : LabeledTree α, t.map id = t
  | .leaf _ => by simp
  | .node cs => by
    have ih : ∀ c ∈ cs, c.map id = c := fun c _hc ↦ map_id c
    rw [map_node]
    congr 1
    exact (List.map_congr_left (g := id) ih).trans (List.map_id cs)
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hc

theorem map_map {α β γ : Type*} (f : α → β) (g : β → γ) :
    ∀ t : LabeledTree α, (t.map f).map g = t.map (g ∘ f)
  | .leaf _ => by simp
  | .node cs => by
    have ih : ∀ c ∈ cs, (c.map f).map g = c.map (g ∘ f) := fun c _hc ↦ map_map f g c
    simp only [map_node, List.map_map]
    congr 1
    exact List.map_congr_left ih
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hc

@[simp]
theorem labeledTreeDepth_map {α β : Type*} (f : α → β) :
    ∀ t : LabeledTree α, labeledTreeDepth (t.map f) = labeledTreeDepth t
  | .leaf _ => by simp
  | .node cs => by
    have ih : ∀ c ∈ cs, labeledTreeDepth (c.map f) = labeledTreeDepth c :=
      fun c _hc ↦ labeledTreeDepth_map f c
    simp only [map_node, labeledTreeDepth_node, List.map_map]
    congr 2
    exact List.map_congr_left ih
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hc

/-- Simultaneous grafting that replaces each `.leaf a` in `t` with `g a`. -/
def expandLeaves {α : Type*} (g : α → LabeledTree α) : LabeledTree α → LabeledTree α
  | .leaf a => g a
  | .node cs => .node (cs.map (fun c ↦ c.expandLeaves g))
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (by assumption)

@[simp, grind =]
theorem expandLeaves_leaf {α : Type*} (g : α → LabeledTree α) (a : α) :
    (leaf a).expandLeaves g = g a := by
  rw [expandLeaves]

@[simp, grind =]
theorem expandLeaves_node {α : Type*} (g : α → LabeledTree α) (cs : List (LabeledTree α)) :
    (node cs).expandLeaves g = node (cs.map (fun c ↦ c.expandLeaves g)) := by
  rw [expandLeaves]

/-- Pre-order list of leaf labels of a `LabeledTree α`. -/
def leafLabels {α : Type*} : LabeledTree α → List α
  | .leaf a => [a]
  | .node cs => (cs.map leafLabels).flatten

@[simp, grind =]
theorem leafLabels_leaf {α : Type*} (a : α) : leafLabels (.leaf a) = [a] := by
  rw [leafLabels]

@[simp, grind =]
theorem leafLabels_node {α : Type*} (cs : List (LabeledTree α)) :
    leafLabels (.node cs) = (cs.map leafLabels).flatten := by
  rw [leafLabels]

@[simp]
theorem leafLabels_map {α β : Type*} (f : α → β) :
    ∀ t : LabeledTree α, (t.map f).leafLabels = t.leafLabels.map f
  | .leaf _ => by simp
  | .node cs => by
    have ih : ∀ c ∈ cs, (c.map f).leafLabels = c.leafLabels.map f :=
      fun c _hc ↦ leafLabels_map f c
    simp only [map_node, leafLabels_node, List.map_map, List.map_flatten]
    congr 1
    exact List.map_congr_left ih
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hc

theorem leafLabels_expandLeaves {α : Type*} (g : α → LabeledTree α) :
    ∀ t : LabeledTree α, (t.expandLeaves g).leafLabels =
      (t.leafLabels.map (fun a ↦ (g a).leafLabels)).flatten
  | .leaf a => by simp
  | .node cs => by
    have ih : ∀ c ∈ cs, (c.expandLeaves g).leafLabels =
        (c.leafLabels.map (fun a ↦ (g a).leafLabels)).flatten :=
      fun c _hc ↦ leafLabels_expandLeaves g c
    simp only [expandLeaves_node, leafLabels_node, List.map_map, List.map_flatten,
      List.flatten_flatten]
    congr 1
    exact List.map_congr_left ih
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hc

/-- Optional minimum leaf label in a `LabeledTree α` over a `LinearOrder α`. -/
def minLeafOpt {α : Type*} [LinearOrder α] : LabeledTree α → Option α
  | .leaf a => some a
  | .node [] => none
  | .node (c :: cs) =>
    cs.foldl (fun acc t ↦
      match acc, minLeafOpt t with
      | some x, some y => some (min x y)
      | some x, none => some x
      | none, y => y) (minLeafOpt c)

@[simp, grind =]
theorem minLeafOpt_leaf {α : Type*} [LinearOrder α] (a : α) : minLeafOpt (.leaf a) = some a := by
  rw [minLeafOpt]

@[simp, grind =]
theorem minLeafOpt_node_nil {α : Type*} [LinearOrder α] :
    minLeafOpt (.node ([] : List (LabeledTree α))) = none := by
  rw [minLeafOpt]

private def optMin {α : Type*} [LinearOrder α] : Option α → Option α → Option α
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, y => y

private def IsListMin {α : Type*} [LinearOrder α] (o : Option α) (l : List α) : Prop :=
  (o = none ↔ l = []) ∧ ∀ a, o = some a ↔ a ∈ l ∧ ∀ b ∈ l, a ≤ b

private lemma isListMin_optMin {α : Type*} [LinearOrder α] {o₁ o₂ : Option α} {l₁ l₂ : List α}
    (h₁ : IsListMin o₁ l₁) (h₂ : IsListMin o₂ l₂) :
    IsListMin (optMin o₁ o₂) (l₁ ++ l₂) := by
  rcases o₁ with _ | a₁
  · rw [h₁.1.mp rfl]; simpa [optMin] using h₂
  · rcases o₂ with _ | a₂
    · rw [h₂.1.mp rfl]; simpa [optMin] using h₁
    · obtain ⟨ha₁, hle₁⟩ := (h₁.2 a₁).mp rfl
      obtain ⟨ha₂, hle₂⟩ := (h₂.2 a₂).mp rfl
      refine ⟨by simp [optMin, List.ne_nil_of_mem ha₁], fun a ↦ ?_⟩
      simp only [optMin, Option.some.injEq, List.mem_append]
      refine ⟨?_, fun ⟨hmem, hall⟩ ↦ ?_⟩
      · rintro rfl
        refine ⟨?_, fun b hb ↦ ?_⟩
        · rcases min_choice a₁ a₂ with h | h <;> simp [h, ha₁, ha₂]
        · exact hb.elim (fun hb₁ ↦ (min_le_left _ _).trans (hle₁ b hb₁))
            (fun hb₂ ↦ (min_le_right _ _).trans (hle₂ b hb₂))
      · refine le_antisymm ?_ (le_min (hall a₁ (Or.inl ha₁)) (hall a₂ (Or.inr ha₂)))
        exact hmem.elim (fun h ↦ (min_le_left _ _).trans (hle₁ a h))
          (fun h ↦ (min_le_right _ _).trans (hle₂ a h))

private lemma isListMin_minLeafOpt {α : Type*} [LinearOrder α] :
    ∀ t : LabeledTree α, IsListMin t.minLeafOpt t.leafLabels
  | .leaf a => ⟨by simp, fun x ↦ by
      simp only [minLeafOpt_leaf, Option.some.injEq, leafLabels_leaf, List.mem_singleton]
      exact ⟨fun h ↦ ⟨h.symm, fun b hb ↦ by rw [hb, h]⟩, fun ⟨h, _⟩ ↦ h.symm⟩⟩
  | .node [] => ⟨by simp, by simp⟩
  | .node (c :: cs) => by
    have hfold : ∀ (l : List (LabeledTree α)) (acc : Option α) (accL : List α),
        IsListMin acc accL →
        (∀ u ∈ l, IsListMin u.minLeafOpt u.leafLabels) →
        IsListMin (l.foldl (fun o u ↦ optMin o u.minLeafOpt) acc)
          (accL ++ (l.map leafLabels).flatten) := by
      intro l
      induction l with
      | nil => intro acc accL hacc _; simpa using hacc
      | cons u us ih =>
        intro acc accL hacc hl
        have hstep := ih (optMin acc u.minLeafOpt) (accL ++ u.leafLabels)
          (isListMin_optMin hacc (hl u List.mem_cons_self))
          (fun v hv ↦ hl v (List.mem_cons_of_mem u hv))
        simpa [List.append_assoc] using hstep
    have hc := isListMin_minLeafOpt c
    have hcs : ∀ u ∈ cs, IsListMin u.minLeafOpt u.leafLabels :=
      fun u _hu ↦ isListMin_minLeafOpt u
    have hres := hfold cs c.minLeafOpt c.leafLabels hc hcs
    rw [minLeafOpt]
    simpa [optMin, leafLabels_node] using hres
termination_by t => labeledTreeDepth t
decreasing_by
  · exact labeledTreeDepth_mem_lt List.mem_cons_self
  · exact labeledTreeDepth_mem_lt (List.mem_cons_of_mem c _hu)

@[simp, grind =]
theorem minLeafOpt_eq_none_iff {α : Type*} [LinearOrder α] (t : LabeledTree α) :
    t.minLeafOpt = none ↔ t.leafLabels = [] :=
  (isListMin_minLeafOpt t).1

/-- `minLeafOpt t = some a` if and only if `a` belongs to `t.leafLabels` and is less than or equal
to every leaf label of `t`. -/
theorem minLeafOpt_eq_some_iff {α : Type*} [LinearOrder α] (t : LabeledTree α) (a : α) :
    t.minLeafOpt = some a ↔ a ∈ t.leafLabels ∧ ∀ b ∈ t.leafLabels, a ≤ b :=
  (isListMin_minLeafOpt t).2 a

theorem minLeafOpt_eq_some_min' {α : Type*} [LinearOrder α] {t : LabeledTree α} {S : Finset α}
    (hS : t.leafLabels.toFinset = S) (hne : S.Nonempty) :
    t.minLeafOpt = some (S.min' hne) := by
  rw [minLeafOpt_eq_some_iff]
  refine ⟨List.mem_toFinset.mp (hS ▸ Finset.min'_mem S hne), fun b hb ↦ ?_⟩
  exact Finset.min'_le S b (hS ▸ List.mem_toFinset.mpr hb)

/-- Monotonicity of `minLeafOpt` under leaf relabeling monotonic on `u.leafLabels`. -/
theorem minLeafOpt_map_strictMonoOn {α β : Type*} [LinearOrder α] [LinearOrder β]
    {u : LabeledTree α} {f : α → β} {a : α}
    (ha : u.minLeafOpt = some a)
    (hmono : ∀ x ∈ u.leafLabels, ∀ y ∈ u.leafLabels, x ≤ y → f x ≤ f y) :
    (u.map f).minLeafOpt = some (f a) := by
  obtain ⟨hmem, hall⟩ := (minLeafOpt_eq_some_iff u a).mp ha
  rw [minLeafOpt_eq_some_iff, leafLabels_map]
  refine ⟨List.mem_map.mpr ⟨a, hmem, rfl⟩, fun b hb ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  exact hmono a hmem x hx (hall x hx)

/-- Leaf-grafting preserves `minLeafOpt` whenever each grafted subtree `g x` preserves minimum
leaf label `x`. -/
theorem minLeafOpt_expandLeaves {α : Type*} [LinearOrder α] {g : α → LabeledTree α}
    {t : LabeledTree α} {a : α}
    (ha : t.minLeafOpt = some a)
    (hg : ∀ x ∈ t.leafLabels, (g x).minLeafOpt = some x) :
    (t.expandLeaves g).minLeafOpt = some a := by
  obtain ⟨hmem, hall⟩ := (minLeafOpt_eq_some_iff t a).mp ha
  rw [minLeafOpt_eq_some_iff, leafLabels_expandLeaves]
  obtain ⟨ha_in, _⟩ := (minLeafOpt_eq_some_iff (g a) a).mp (hg a hmem)
  refine ⟨List.mem_flatten.mpr ⟨(g a).leafLabels, List.mem_map.mpr ⟨a, hmem, rfl⟩, ha_in⟩,
    fun b hb ↦ ?_⟩
  obtain ⟨l, hl, hbl⟩ := List.mem_flatten.mp hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  obtain ⟨_, hx_le⟩ := (minLeafOpt_eq_some_iff (g x) x).mp (hg x hx)
  exact (hall x hx).trans (hx_le b hbl)

/-- Every internal node of `t` has at least two children, and children at every node are ordered
strictly by increasing minimum leaf label. -/
inductive IsCanon {α : Type*} [LinearOrder α] : LabeledTree α → Prop
  | leaf (a : α) : IsCanon (.leaf a)
  | node (cs : List (LabeledTree α)) :
      2 ≤ cs.length →
      cs.Pairwise (fun t₁ t₂ ↦ ∃ a b, minLeafOpt t₁ = some a ∧ minLeafOpt t₂ = some b ∧ a < b) →
      (∀ c ∈ cs, IsCanon c) →
      IsCanon (.node cs)

/-- Strict order-preserving relabeling on `t.leafLabels` preserves `IsCanon`. -/
theorem isCanon_map_of_strictMonoOn {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} :
    ∀ {t : LabeledTree α}, t.IsCanon →
      (∀ x ∈ t.leafLabels, ∀ y ∈ t.leafLabels, x < y → f x < f y) →
      (t.map f).IsCanon
  | .leaf a, _, _ => by
    rw [map_leaf]
    exact .leaf (f a)
  | .node cs, .node _ hlen hpair hc, hmono => by
    have hmem_node : ∀ {c : LabeledTree α}, c ∈ cs → ∀ {x : α}, x ∈ c.leafLabels →
        x ∈ (LabeledTree.node cs).leafLabels := fun {c} hcm {x} hx ↦ by
      rw [leafLabels_node]
      exact List.mem_flatten.mpr ⟨c.leafLabels, List.mem_map.mpr ⟨c, hcm, rfl⟩, hx⟩
    have hmono_mem : ∀ c ∈ cs, ∀ x ∈ c.leafLabels, ∀ y ∈ c.leafLabels, x < y → f x < f y :=
      fun _ hcm x hx y hy hxy ↦ hmono x (hmem_node hcm hx) y (hmem_node hcm hy) hxy
    have ih : ∀ c ∈ cs, (c.map f).IsCanon :=
      fun c _hcm ↦ isCanon_map_of_strictMonoOn (hc c _hcm) (hmono_mem c _hcm)
    rw [map_node]
    refine .node _ (by simpa using hlen) ?_ ?_
    · rw [List.pairwise_map]
      refine hpair.imp_of_mem fun {c₁ c₂} hc₁ hc₂ ⟨a, b, ha, hb, hab⟩ ↦ ?_
      have hweak : ∀ c ∈ cs, ∀ x ∈ c.leafLabels, ∀ y ∈ c.leafLabels, x ≤ y → f x ≤ f y := by
        intro c hcm x hx y hy hxy
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact le_rfl
        · exact (hmono_mem c hcm x hx y hy hlt).le
      have ha_mem : a ∈ (LabeledTree.node cs).leafLabels :=
        hmem_node hc₁ ((minLeafOpt_eq_some_iff c₁ a).mp ha).1
      have hb_mem : b ∈ (LabeledTree.node cs).leafLabels :=
        hmem_node hc₂ ((minLeafOpt_eq_some_iff c₂ b).mp hb).1
      exact ⟨f a, f b, minLeafOpt_map_strictMonoOn ha (hweak c₁ hc₁),
        minLeafOpt_map_strictMonoOn hb (hweak c₂ hc₂), hmono a ha_mem b hb_mem hab⟩
    · intro c' hc'
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc'
      exact ih c hcm
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hcm

/-- Leaf-grafting preserves `IsCanon` whenever every grafted subtree `g x` is canonical and has
minimum leaf label `x`. -/
theorem isCanon_expandLeaves {α : Type*} [LinearOrder α] {g : α → LabeledTree α} :
    ∀ {t : LabeledTree α}, t.IsCanon →
      (∀ x ∈ t.leafLabels, (g x).IsCanon ∧ (g x).minLeafOpt = some x) →
      (t.expandLeaves g).IsCanon
  | .leaf a, _, hg => by
    rw [expandLeaves_leaf]
    exact (hg a (by simp)).1
  | .node cs, .node _ hlen hpair hc, hg => by
    have hmem_node : ∀ {c : LabeledTree α}, c ∈ cs → ∀ {x : α}, x ∈ c.leafLabels →
        x ∈ (LabeledTree.node cs).leafLabels := fun {c} hcm {x} hx ↦ by
      rw [leafLabels_node]
      exact List.mem_flatten.mpr ⟨c.leafLabels, List.mem_map.mpr ⟨c, hcm, rfl⟩, hx⟩
    have ih : ∀ c ∈ cs, (c.expandLeaves g).IsCanon :=
      fun c _hcm ↦ isCanon_expandLeaves (hc c _hcm)
        (fun x hx ↦ hg x (hmem_node _hcm hx))
    rw [expandLeaves_node]
    refine .node _ (by simpa using hlen) ?_ ?_
    · rw [List.pairwise_map]
      refine hpair.imp_of_mem fun {c₁ c₂} hc₁ hc₂ ⟨a, b, ha, hb, hab⟩ ↦
        ⟨a, b,
          minLeafOpt_expandLeaves ha (fun x hx ↦ (hg x (hmem_node hc₁ hx)).2),
          minLeafOpt_expandLeaves hb (fun x hx ↦ (hg x (hmem_node hc₂ hx)).2),
          hab⟩
    · intro c' hc'
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc'
      exact ih c hcm
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt _hcm

/-- Forgets leaf labels of a reduced `LabeledTree α` to produce a `ReducedPlanarTree`. -/
def forgetLabels {α : Type*} : LabeledTree α → ReducedPlanarTree
  | .leaf _ => .leaf
  | .node cs =>
    if h : 2 ≤ cs.length then
      .node (cs.length - 2) (fun i ↦ forgetLabels (cs[i.1]'(by omega)))
    else
      .leaf
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem _)

@[simp, grind =]
theorem forgetLabels_leaf {α : Type*} (a : α) : (leaf a).forgetLabels = .leaf := by
  rw [forgetLabels]

theorem forgetLabels_node_of_two_le {α : Type*} {cs : List (LabeledTree α)} (h : 2 ≤ cs.length) :
    (node cs).forgetLabels =
      .node (cs.length - 2) (fun i ↦ (cs[i.1]'(by omega)).forgetLabels) := by
  rw [forgetLabels]; split_ifs; rfl

theorem forgetLabels_node_of_lt_two {α : Type*} {cs : List (LabeledTree α)} (h : cs.length < 2) :
    (node cs).forgetLabels = .leaf := by
  rw [forgetLabels]; split_ifs with hge
  · omega
  · rfl

@[simp]
theorem forgetLabels_map {α β : Type*} (f : α → β) :
    ∀ t : LabeledTree α, (t.map f).forgetLabels = t.forgetLabels
  | .leaf _ => by simp
  | .node cs => by
    by_cases h : 2 ≤ cs.length
    · have ih : ∀ (j : ℕ) (hj : j < cs.length),
          ((cs[j]'hj).map f).forgetLabels = (cs[j]'hj).forgetLabels :=
        fun j hj ↦ forgetLabels_map f (cs[j]'hj)
      have hmap : 2 ≤ (cs.map (fun c ↦ c.map f)).length := by simpa using h
      rw [map_node, forgetLabels_node_of_two_le hmap, forgetLabels_node_of_two_le h]
      refine planarNode_congr (by simp) fun j hj₁ hj₂ ↦ ?_
      have hj : j < cs.length := by omega
      rw [List.getElem_map]
      exact ih j hj
    · have hlt : cs.length < 2 := by omega
      have hlt_map : (cs.map (fun c ↦ c.map f)).length < 2 := by simpa using hlt
      rw [map_node, forgetLabels_node_of_lt_two hlt_map, forgetLabels_node_of_lt_two hlt]
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem _)

/-- For any canonical `LabeledTree α`, the leaf count of `t.forgetLabels` equals
`t.leafLabels.length`. -/
theorem numLeaves_forgetLabels_of_isCanon {α : Type*} [LinearOrder α] :
    ∀ {t : LabeledTree α}, t.IsCanon → t.forgetLabels.numLeaves = t.leafLabels.length
  | .leaf _, .leaf _ => by simp
  | .node cs, .node _ hlen _ hc => by
    have ih : ∀ i : Fin (cs.length - 2 + 2),
        (cs[i.1]'(by omega)).forgetLabels.numLeaves = (cs[i.1]'(by omega)).leafLabels.length :=
      fun i ↦ numLeaves_forgetLabels_of_isCanon (hc _ (List.getElem_mem _))
    rw [forgetLabels_node_of_two_le hlen, ReducedPlanarTree.numLeaves_node]
    simp only [ih, leafLabels_node]
    rw [← List.sum_ofFn]
    have hofFn : (List.ofFn fun i : Fin (cs.length - 2 + 2) ↦
        (cs[i.1]'(by omega)).leafLabels.length) = (cs.map leafLabels).map List.length := by
      refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
      rw [List.getElem_ofFn]
      simp
    rw [hofFn, List.length_flatten]
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt (List.getElem_mem _)

/-- The leaf labels of `LabeledTree.node cs` are duplicate-free if and only if each child's leaf
labels are duplicate-free and distinct children have disjoint leaf-label sets. -/
theorem nodup_leafLabels_node {α : Type*} [DecidableEq α] {cs : List (LabeledTree α)} :
    (node cs).leafLabels.Nodup ↔
      (∀ c ∈ cs, c.leafLabels.Nodup) ∧
        cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.leafLabels.toFinset c₂.leafLabels.toFinset) := by
  simp [leafLabels_node, List.nodup_flatten, List.pairwise_map, List.disjoint_iff_ne,
    Finset.disjoint_iff_ne]

end LabeledTree

/-! ### 2. `LeafLabeledTopology n` and Finiteness -/

/-- A canonical leaf-labeled topology on `Fin n` (representing an unordered phylogenetic tree
with leaves bijectively labeled by `Fin n`). -/
@[expose]
def LeafLabeledTopology (n : ℕ) : Type :=
  {t : LabeledTree (Fin n) // t.IsCanon ∧ t.leafLabels.Perm (List.finRange n)}

private lemma length_le_flatten_of_mem {α : Type*} :
    ∀ {l : List α} {L : List (List α)}, l ∈ L → l.length ≤ L.flatten.length
  | _, [], h => nomatch h
  | l, x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hxs
    · simp
    · simp only [List.flatten_cons, List.length_append]
      exact (length_le_flatten_of_mem hxs).trans (Nat.le_add_left _ _)

/-- Every canonical `LabeledTree α` has at least one leaf label. -/
theorem length_leafLabels_pos_of_isCanon {α : Type*} [LinearOrder α] :
    ∀ {t : LabeledTree α}, t.IsCanon → 0 < t.leafLabels.length
  | .leaf _, .leaf _ => by simp
  | .node [], .node _ hlen _ _ => by simp at hlen
  | .node (c :: cs), .node _ _ _ hc => by
    have hpos := length_leafLabels_pos_of_isCanon (hc c List.mem_cons_self)
    simp only [LabeledTree.leafLabels_node, List.map_cons, List.flatten_cons, List.length_append]
    omega

private lemma length_children_le_length_leafLabels {α : Type*} [LinearOrder α] :
    ∀ {cs : List (LabeledTree α)}, (∀ c ∈ cs, c.IsCanon) →
      cs.length ≤ (cs.map LabeledTree.leafLabels).flatten.length
  | [], _ => le_rfl
  | c :: cs, hc => by
    have hc1 := length_leafLabels_pos_of_isCanon (hc c List.mem_cons_self)
    have hcs := length_children_le_length_leafLabels
      (fun x hx ↦ hc x (List.mem_cons_of_mem c hx))
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append]
    omega

/-- Depth of any canonical `LabeledTree α` is strictly less than its number of leaves. -/
theorem depth_lt_length_leafLabels {α : Type*} [LinearOrder α] :
    ∀ {t : LabeledTree α}, t.IsCanon → labeledTreeDepth t < t.leafLabels.length
  | .leaf _, .leaf _ => by simp
  | .node cs, .node _ hlen _ hc => by
    have htwo : 2 ≤ (cs.map LabeledTree.leafLabels).flatten.length :=
      hlen.trans (length_children_le_length_leafLabels hc)
    have hcl : ∀ c ∈ cs, c.leafLabels.length + 1 ≤
        (cs.map LabeledTree.leafLabels).flatten.length := by
      intro c hmem
      rcases cs with _ | ⟨c₁, _ | ⟨c₂, cs''⟩⟩
      · simp at hlen
      · simp at hlen
      · have hpos1 := length_leafLabels_pos_of_isCanon (hc c₁ List.mem_cons_self)
        have hpos2 := length_leafLabels_pos_of_isCanon
          (hc c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
        · rcases List.mem_cons.mp hmem' with rfl | hmem''
          · simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
          · have hsub : c.leafLabels.length ≤
                (cs''.map LabeledTree.leafLabels).flatten.length :=
              length_le_flatten_of_mem (List.mem_map.mpr ⟨c, hmem'', rfl⟩)
            simp only [List.map_cons, List.flatten_cons, List.length_append]; omega
    have hall : ∀ x ∈ cs.map labeledTreeDepth,
        x ≤ (cs.map LabeledTree.leafLabels).flatten.length - 2 := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨c, hmem, rfl⟩ := hx
      have hcd := depth_lt_length_leafLabels (hc c hmem)
      have hcl' := hcl c hmem
      omega
    have hfold := foldl_max_le_of_forall
      (m := 0) (k := (cs.map LabeledTree.leafLabels).flatten.length - 2)
      (Nat.zero_le _) hall
    rw [labeledTreeDepth_node, LabeledTree.leafLabels_node]
    omega
termination_by t => labeledTreeDepth t
decreasing_by exact labeledTreeDepth_mem_lt hmem

/-- Recursive depth and branching-width bound on `LabeledTree (Fin n)`. -/
def IsBoundedTree (n d : ℕ) : LabeledTree (Fin n) → Prop
  | .leaf _ => True
  | .node cs => 1 ≤ d ∧ cs.length ≤ n ∧ ∀ c ∈ cs, IsBoundedTree n (d - 1) c

@[simp]
theorem isBoundedTree_leaf (n d : ℕ) (a : Fin n) : IsBoundedTree n d (.leaf a) ↔ True := by
  rw [IsBoundedTree]

@[simp]
theorem isBoundedTree_node (n d : ℕ) (cs : List (LabeledTree (Fin n))) :
    IsBoundedTree n d (.node cs) ↔
      1 ≤ d ∧ cs.length ≤ n ∧ ∀ c ∈ cs, IsBoundedTree n (d - 1) c := by
  rw [IsBoundedTree]

/-- Every canonical `LabeledTree (Fin n)` with at most `n` leaves and depth at most `d` satisfies
`IsBoundedTree n d`. -/
theorem isBoundedTree_of_isCanon {n : ℕ} :
    ∀ {t : LabeledTree (Fin n)} {d : ℕ},
      t.IsCanon → t.leafLabels.length ≤ n → labeledTreeDepth t ≤ d → IsBoundedTree n d t
  | .leaf _, _, .leaf _, _, _ => by simp
  | .node _, 0, _, _, hd => by rw [labeledTreeDepth_node] at hd; omega
  | .node cs, d + 1, .node _ _ _ hc, hlen, hd => by
    simp only [LabeledTree.leafLabels_node] at hlen
    rw [isBoundedTree_node]
    refine ⟨by omega, (length_children_le_length_leafLabels hc).trans hlen, fun c hmem ↦ ?_⟩
    have hsub_len : c.leafLabels.length ≤ (cs.map LabeledTree.leafLabels).flatten.length :=
      length_le_flatten_of_mem (List.mem_map.mpr ⟨c, hmem, rfl⟩)
    have hd_c : labeledTreeDepth c ≤ d := by
      have h1 := labeledTreeDepth_mem_lt hmem
      omega
    exact isBoundedTree_of_isCanon (hc c hmem) (hsub_len.trans hlen) hd_c

/-- Finiteness of depth- and width-bounded trees on `Fin n`. -/
@[instance_reducible]
noncomputable def fintypeBoundedSubtype (n : ℕ) :
    ∀ d : ℕ, Fintype {t : LabeledTree (Fin n) // IsBoundedTree n d t}
  | 0 =>
    Fintype.ofEquiv (Fin n)
      { toFun := fun a ↦ ⟨.leaf a, by simp⟩
        invFun := fun t ↦ match h : t.1 with
          | .leaf a => a
          | .node _ => False.elim (by
              have hb := t.2
              rw [h, isBoundedTree_node] at hb
              exact Nat.not_succ_le_zero 0 hb.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨t, hb⟩ ↦ by
          cases t with
          | leaf _ => rfl
          | node _ =>
            rw [isBoundedTree_node] at hb
            exact False.elim (Nat.not_succ_le_zero 0 hb.1) }
  | d + 1 =>
    let _ := fintypeBoundedSubtype n d
    Fintype.ofInjective
      (fun t : {t : LabeledTree (Fin n) // IsBoundedTree n (d + 1) t} ↦
        match h : t.1 with
        | .leaf a => (Sum.inl a : Fin n ⊕ (Σ k : Fin (n + 1),
            Fin k → {u : LabeledTree (Fin n) // IsBoundedTree n d u}))
        | .node cs =>
          have hb : 1 ≤ d + 1 ∧ cs.length ≤ n ∧ ∀ c ∈ cs, IsBoundedTree n d c := by
            have := t.2
            rwa [h, isBoundedTree_node] at this
          .inr ⟨⟨cs.length, Nat.lt_succ_of_le hb.2.1⟩,
            fun i ↦ ⟨cs[i.1], hb.2.2 _ (List.getElem_mem _)⟩⟩)
      (fun ⟨t₁, hb₁⟩ ⟨t₂, hb₂⟩ hinj ↦ by
        cases t₁ with
        | leaf a₁ =>
          cases t₂ with
          | leaf a₂ =>
            simp only [Sum.inl.injEq] at hinj
            subst hinj
            rfl
          | node _ => simp at hinj
        | node cs₁ =>
          cases t₂ with
          | leaf _ => simp at hinj
          | node cs₂ =>
            rw [isBoundedTree_node] at hb₁ hb₂
            simp only [Sum.inr.injEq, Sigma.mk.injEq, Fin.mk.injEq] at hinj
            rcases hinj with ⟨hlen, hfn⟩
            have hlist : cs₁ = cs₂ := List.ext_getElem hlen fun i hi₁ hi₂ ↦ by
              have hfn' : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
                  (f₁ : Fin m₁ → {u : LabeledTree (Fin n) // IsBoundedTree n d u})
                  (f₂ : Fin m₂ → {u : LabeledTree (Fin n) // IsBoundedTree n d u}),
                  HEq f₁ f₂ → ∀ (j : ℕ) (hj₁ : j < m₁) (hj₂ : j < m₂),
                    (f₁ ⟨j, hj₁⟩).1 = (f₂ ⟨j, hj₂⟩).1 := by
                intro m₁ m₂ hm f₁ f₂ hheq j hj₁ hj₂
                subst hm; cases hheq; rfl
              exact hfn' cs₁.length cs₂.length hlen
                (fun idx ↦ ⟨cs₁[idx.1], hb₁.2.2 _ (List.getElem_mem _)⟩)
                (fun idx ↦ ⟨cs₂[idx.1], hb₂.2.2 _ (List.getElem_mem _)⟩)
                hfn i hi₁ hi₂
            subst hlist; rfl)

/-- `Fintype` instance on `LeafLabeledTopology n`. -/
noncomputable instance instFintypeLeafLabeledTopology (n : ℕ) :
    Fintype (LeafLabeledTopology n) :=
  let _ := fintypeBoundedSubtype n n
  Fintype.ofInjective
    (fun t : LeafLabeledTopology n ↦
      (⟨t.1, isBoundedTree_of_isCanon t.2.1
        (by rw [t.2.2.length_eq, List.length_finRange])
        ((depth_lt_length_leafLabels t.2.1).le.trans
          (by rw [t.2.2.length_eq, List.length_finRange]))⟩ :
        {u : LabeledTree (Fin n) // IsBoundedTree n n u}))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- Recursive decision procedure for equality on `LabeledTree α`. -/
@[instance_reducible]
def decEqLabeledTree {α : Type*} [DecidableEq α] : DecidableEq (LabeledTree α)
  | .leaf a, .leaf b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun hq ↦ h (LabeledTree.leaf.inj hq))
  | .leaf _, .node _ => isFalse (by rintro ⟨⟩)
  | .node _, .leaf _ => isFalse (by rintro ⟨⟩)
  | .node cs₁, .node cs₂ => by
    have decList : ∀ (l₁ l₂ : List (LabeledTree α)),
        (∀ x ∈ l₁, ∀ y : LabeledTree α, Decidable (x = y)) → Decidable (l₁ = l₂) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _
        cases l₂ with
        | nil => exact isTrue rfl
        | cons _ _ => exact isFalse (by rintro ⟨⟩)
      | cons x xs ih =>
        intro l₂ hdec
        cases l₂ with
        | nil => exact isFalse (by rintro ⟨⟩)
        | cons y ys =>
          let _ := hdec x List.mem_cons_self y
          let _ := ih ys (fun u hu v ↦ hdec u (List.mem_cons_of_mem x hu) v)
          exact decidable_of_iff (x = y ∧ xs = ys)
            ⟨fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl,
              fun h ↦ ⟨(List.cons.inj h).1, (List.cons.inj h).2⟩⟩
    let _ : Decidable (cs₁ = cs₂) := decList cs₁ cs₂ (fun x _hx y ↦ decEqLabeledTree x y)
    exact decidable_of_iff (cs₁ = cs₂) ⟨fun h ↦ h ▸ rfl, LabeledTree.node.inj⟩
termination_by t₁ => labeledTreeDepth t₁
decreasing_by exact labeledTreeDepth_mem_lt _hx

/-- `DecidableEq` instance on `LabeledTree α`. -/
instance instDecidableEqLabeledTree {α : Type*} [DecidableEq α] : DecidableEq (LabeledTree α) :=
  decEqLabeledTree

/-- `DecidableEq` instance on `LeafLabeledTopology n`. -/
instance instDecidableEqLeafLabeledTopology (n : ℕ) : DecidableEq (LeafLabeledTopology n) :=
  Subtype.instDecidableEq

/-- For every `T : LeafLabeledTopology n`, `T.1.forgetLabels` has `n` leaves. -/
@[simp, grind =]
theorem numLeaves_forgetLabels_leafLabeledTopology {n : ℕ} (T : LeafLabeledTopology n) :
    T.1.forgetLabels.numLeaves = n := by
  rw [LabeledTree.numLeaves_forgetLabels_of_isCanon T.2.1, T.2.2.length_eq, List.length_finRange]

/-- There are no canonical leaf-labeled topologies on `0` leaves. -/
instance instIsEmptyLeafLabeledTopologyZero : IsEmpty (LeafLabeledTopology 0) :=
  ⟨fun T ↦ by
    have hpos := length_leafLabels_pos_of_isCanon T.2.1
    have hlen : T.1.leafLabels.length = 0 := by
      simpa using T.2.2.length_eq
    omega⟩

/-- On `1` leaf, `.leaf 0` is the unique canonical leaf-labeled topology. -/
theorem card_leafLabeledTopology_one : Fintype.card (LeafLabeledTopology 1) = 1 := by
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨.leaf 0, .leaf 0, by simp [List.finRange]⟩, fun ⟨t, hcan, hperm⟩ ↦ Subtype.ext ?_⟩
  cases hcan with
  | leaf a =>
    simp [Subsingleton.elim a 0]
  | node cs hlen _ hc =>
    have hle := length_children_le_length_leafLabels hc
    have hl : (LabeledTree.node cs).leafLabels.length = 1 := by
      simpa using hperm.length_eq
    rw [LabeledTree.leafLabels_node] at hl
    omega

end Papers.arxiv_2511_16799
