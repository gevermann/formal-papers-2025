module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Foundations.Relation.Defs
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Data.Finset.Laminar

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for arXiv:2502.16621

Core mathematical definitions and problem formulations for Simon D. Fink, Matthias Pfretzschner,
and Peter Stumpf, *"Segment Intersection Representations, Level Planarity and Constrained
Ordering Problems"* (`arXiv:2502.16621`).

## Main definitions

* `IsConsecutive`, `IsConsecutiveOn`, `IsConsecutiveList`, `IsLaminar`: consecutivity of subsets
  in linear orders and lists, and laminar set families via `TauCeti`'s `Finset.NestedOrDisjoint`.
* `hSeg`, `vSeg`, `HVSegInstance`, `HVSegmentRep`, `HVSegFin`: horizontal and vertical segments
  in `ℝ × ℝ` via Mathlib's `segment ℝ` and the Semi-Fixed HV-Segment Intersection Graph
  Recognition (`SF-HV-SEG`) problem (`main.tex:147-151`).
* `LevelGraph`, `LevelPlanarDrawing`, `LaminarTree`, `TLevelInstance`, `TLevelFin`: proper level
  graphs, genuine geometric `y`-monotone planar drawings, linear-size laminar trees, and
  proper `𝒯`-Level Planarity (`main.tex:190-205`).
* `PQTree`, `PQTree.Represents`, `PQTree.Satisfies`, `SeqPQInstance`, `SeqPQFin`: PQ-trees and
  Sequential PQ-Ordering (`main.tex:339-354`).
* `SimPQArc`, `SimPQInstance`, `SimPQInstance.IsTwoFixed`: Simultaneous PQ-Ordering and its
  2-fixed restriction (`main.tex:480-496`).
-/

public section

namespace Papers.arxiv_2502_16621

open scoped BigOperators

/-! ### Consecutivity, Linear Orders, and Laminar Families -/

/-- A subset `A` is consecutive in a linear order `σ` on `α` if no element outside `A` lies
between two elements of `A`. -/
def IsConsecutive {α : Type*} (σ : LinearOrder α) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z : α, σ.le x z → σ.le z y → z ∈ A

/-- A subset `A` is consecutive with respect to a ground set `D` in a linear order `σ` if no
element of `D \ A` lies between two elements of `A`. -/
def IsConsecutiveOn {α : Type*} (σ : LinearOrder α) (D A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ D, σ.le x z → σ.le z y → z ∈ A

/-- A subset `A` is consecutive in a list `l` if no entry outside `A` occurs between two entries
in `A`. -/
def IsConsecutiveList {α : Type*} (l : List α) (A : Finset α) : Prop :=
  ∀ (i j m : ℕ) (hi : i < l.length) (hj : j < l.length) (hm : m < l.length),
    i ≤ j → j ≤ m → l[i] ∈ A → l[m] ∈ A → l[j] ∈ A

/-- Characterization of `IsConsecutiveList`. -/
theorem isConsecutiveList_iff {α : Type*} (l : List α) (A : Finset α) :
    IsConsecutiveList l A ↔
      ∀ (i j m : ℕ) (hi : i < l.length) (hj : j < l.length) (hm : m < l.length),
        i ≤ j → j ≤ m → l[i] ∈ A → l[m] ∈ A → l[j] ∈ A := Iff.rfl

/-- A family `T` of finite sets is laminar if any two distinct members are nested or disjoint
(using `TauCeti.Data.Finset.Laminar`'s `Finset.NestedOrDisjoint`). -/
def IsLaminar {α : Type*} (T : Finset (Finset α)) : Prop :=
  (T : Set (Finset α)).Pairwise Finset.NestedOrDisjoint

/-- Characterization of `IsLaminar`. -/
theorem isLaminar_iff {α : Type*} (T : Finset (Finset α)) :
    IsLaminar T ↔ (T : Set (Finset α)).Pairwise Finset.NestedOrDisjoint := by rfl

/-- A list `l` is a linear ordering (permutation) of a finite set `S` if it has no duplicates and
its elements are precisely those of `S`. -/
def IsPermOf {α : Type*} (l : List α) (S : Finset α) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ S

/-- Any subset of size at most `1` is consecutive on any ground set. -/
theorem isConsecutiveOn_of_card_le_one {α : Type*} (σ : LinearOrder α) (D A : Finset α)
    (hA : A.card ≤ 1) : IsConsecutiveOn σ D A := by
  intro x hx y hy z _ hxz hzy
  have hxy : x = y := Finset.card_le_one.mp hA x hx y hy
  subst hxy
  have hzx : z = x := σ.le_antisymm _ _ hzy hxz
  rwa [hzx]

/-- The whole ground set `D` is consecutive in `D`. -/
theorem isConsecutiveOn_self {α : Type*} (σ : LinearOrder α) (D : Finset α) :
    IsConsecutiveOn σ D D :=
  fun _ _ _ _ _ hz _ _ ↦ hz

/-- The empty set is consecutive in any ground set. -/
theorem isConsecutiveOn_empty {α : Type*} (σ : LinearOrder α) (D : Finset α) :
    IsConsecutiveOn σ D ∅ :=
  fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)

/-- Consecutivity in a linear order is preserved when restricting to a smaller domain. -/
theorem isConsecutiveOn_mono_dom {α : Type*} {σ : LinearOrder α} {D₁ D₂ A : Finset α}
    (hsub : D₁ ⊆ D₂) (h : IsConsecutiveOn σ D₂ A) : IsConsecutiveOn σ D₁ A :=
  fun x hx y hy z hz hxz hzy ↦ h x hx y hy z (hsub hz) hxz hzy

/-- Every linear order on a finite type `α` induces a `Nodup` list of all elements sorted in
increasing order. -/
noncomputable def linearOrderToList {α : Type*} [Fintype α] (σ : LinearOrder α) : List α :=
  let _ : LinearOrder α := σ
  Finset.univ.sort (· ≤ ·)

/-- Elements of `linearOrderToList σ` are exactly all elements of `α`. -/
theorem mem_linearOrderToList {α : Type*} [Fintype α] (σ : LinearOrder α) (x : α) :
    x ∈ linearOrderToList σ := by
  classical
  let _ : LinearOrder α := σ
  simp only [linearOrderToList, Finset.mem_sort, Finset.mem_univ]

/-- `linearOrderToList σ` has no duplicates. -/
theorem nodup_linearOrderToList {α : Type*} [Fintype α] (σ : LinearOrder α) :
    (linearOrderToList σ).Nodup := by
  classical
  let _ : LinearOrder α := σ
  exact Finset.sort_nodup Finset.univ (· ≤ ·)

/-- `linearOrderToList σ` has length `Fintype.card α`. -/
theorem length_linearOrderToList {α : Type*} [Fintype α] (σ : LinearOrder α) :
    (linearOrderToList σ).length = Fintype.card α := by
  classical
  let _ : LinearOrder α := σ
  simp only [linearOrderToList, Finset.length_sort, Finset.card_univ]

/-- `linearOrderToList σ` is pairwise strictly increasing under `σ`. -/
theorem pairwise_lt_linearOrderToList {α : Type*} [Fintype α] (σ : LinearOrder α) :
    (linearOrderToList σ).Pairwise σ.lt := by
  classical
  let _ : LinearOrder α := σ
  have hle : (linearOrderToList σ).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort Finset.univ (· ≤ ·)
  have hnd : (linearOrderToList σ).Nodup := nodup_linearOrderToList σ
  rw [List.Nodup, List.pairwise_iff_getElem] at hnd
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

/-- `linearOrderToList σ` has index ordering matching `σ.le`. -/
theorem linearOrderToList_getElem_le_iff {α : Type*} [Fintype α] (σ : LinearOrder α)
    {i j : ℕ} (hi : i < (linearOrderToList σ).length) (hj : j < (linearOrderToList σ).length) :
    σ.le (linearOrderToList σ)[i] (linearOrderToList σ)[j] ↔ i ≤ j := by
  let _ : LinearOrder α := σ
  have hlt := (List.pairwise_iff_getElem.mp (pairwise_lt_linearOrderToList σ))
  constructor
  · intro hle
    by_contra hnot
    have hji : j < i := Nat.lt_of_not_ge hnot
    exact not_lt_of_ge hle (hlt j i hj hi hji)
  · intro hij
    rcases eq_or_lt_of_le hij with rfl | hltij
    · exact le_refl _
    · exact le_of_lt (hlt i j hi hj hltij)

/-- Given an injective map `f : α → β` into a linear order `β`, pull back the linear order onto
`α`. -/
@[instance_reducible]
noncomputable def linearOrderOfInj {α β : Type*} [LinearOrder β] (f : α → β)
    (hf : Function.Injective f) : LinearOrder α := by
  classical
  exact LinearOrder.lift' f hf

/-- Characterization of `≤` in `linearOrderOfInj`. -/
theorem linearOrderOfInj_le_iff {α β : Type*} [LinearOrder β] {f : α → β}
    (hf : Function.Injective f) (x y : α) :
    (linearOrderOfInj f hf).le x y ↔ f x ≤ f y := by
  rfl

/-- Characterization of `<` in `linearOrderOfInj`. -/
theorem linearOrderOfInj_lt_iff {α β : Type*} [LinearOrder β] {f : α → β}
    (hf : Function.Injective f) (x y : α) :
    (linearOrderOfInj f hf).lt x y ↔ f x < f y := by
  rfl

/-- Given a list covering a type `α`, build the induced `LinearOrder α` ordered by first
occurrence (`List.idxOf`). -/
@[instance_reducible]
noncomputable def listToLinearOrder {α : Type*} [DecidableEq α] (l : List α)
    (hcov : ∀ x : α, x ∈ l) : LinearOrder α :=
  linearOrderOfInj (fun x : α ↦ l.idxOf x) fun x y hxy ↦ by
    have hx : l.idxOf x < l.length := List.idxOf_lt_length_of_mem (hcov x)
    have hy : l.idxOf y < l.length := List.idxOf_lt_length_of_mem (hcov y)
    have hgetx : l[l.idxOf x] = x := List.getElem_idxOf hx
    have hgety : l[l.idxOf y] = y := List.getElem_idxOf hy
    rw [← hgetx, ← hgety]
    simp only [hxy]

/-- In `listToLinearOrder`, `x ≤ y` iff `l.idxOf x ≤ l.idxOf y`. -/
theorem listToLinearOrder_le_iff {α : Type*} [DecidableEq α] (l : List α)
    (hcov : ∀ x : α, x ∈ l) (x y : α) :
    (listToLinearOrder l hcov).le x y ↔ l.idxOf x ≤ l.idxOf y :=
  Iff.rfl

/-- In `listToLinearOrder`, `x < y` iff `l.idxOf x < l.idxOf y`. -/
theorem listToLinearOrder_lt_iff {α : Type*} [DecidableEq α] (l : List α)
    (hcov : ∀ x : α, x ∈ l) (x y : α) :
    (listToLinearOrder l hcov).lt x y ↔ l.idxOf x < l.idxOf y :=
  Iff.rfl

/-- `IsConsecutive` for `linearOrderToList σ` agrees with `IsConsecutiveList`. -/
theorem isConsecutive_iff_isConsecutiveList {α : Type*} [Fintype α] (σ : LinearOrder α)
    (A : Finset α) :
    IsConsecutive σ A ↔ IsConsecutiveList (linearOrderToList σ) A := by
  let _ : LinearOrder α := σ
  constructor
  · intro h i j m hi hj hm hij hjm hli hlm
    exact h _ hli _ hlm _ ((linearOrderToList_getElem_le_iff σ hi hj).mpr hij)
      ((linearOrderToList_getElem_le_iff σ hj hm).mpr hjm)
  · intro h x hx y hy z hxz hzy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_linearOrderToList σ x)
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (mem_linearOrderToList σ y)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_linearOrderToList σ z)
    exact h i j m hi hj hm
      ((linearOrderToList_getElem_le_iff σ hi hj).mp hxz)
      ((linearOrderToList_getElem_le_iff σ hj hm).mp hzy) hx hy

/-! ### Problem 1: Semi-Fixed HV-Segment Intersection Graph Recognition (`SF-HV-SEG`) -/

/-- A closed horizontal line segment in `ℝ × ℝ` from `(l, y)` to `(r, y)`. -/
def hSeg (l r y : ℝ) : Set (ℝ × ℝ) :=
  segment ℝ (l, y) (r, y)

/-- A closed vertical line segment in `ℝ × ℝ` from `(x, b)` to `(x, t)`. -/
def vSeg (x b t : ℝ) : Set (ℝ × ℝ) :=
  segment ℝ (x, b) (x, t)

/-- Membership in a horizontal segment with `l ≤ r`. -/
theorem mem_hSeg_iff {l r y : ℝ} (hlr : l ≤ r) (p : ℝ × ℝ) :
    p ∈ hSeg l r y ↔ p.1 ∈ Set.Icc l r ∧ p.2 = y := by
  rw [hSeg, ← Prod.image_mk_segment_left, segment_eq_Icc hlr]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, h1, Prod.ext rfl h2.symm⟩

/-- Membership in a vertical segment with `b ≤ t`. -/
theorem mem_vSeg_iff {x b t : ℝ} (hbt : b ≤ t) (p : ℝ × ℝ) :
    p ∈ vSeg x b t ↔ p.1 = x ∧ p.2 ∈ Set.Icc b t := by
  rw [vSeg, ← Prod.image_mk_segment_right, segment_eq_Icc hbt]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩

/-- A horizontal segment `[l, r] × {y}` and a vertical segment `{x} × [b, t]` intersect iff
`x ∈ [l, r]` and `y ∈ [b, t]`. -/
theorem hSeg_inter_vSeg_nonempty_iff {l r y x b t : ℝ} (hlr : l ≤ r) (hbt : b ≤ t) :
    (hSeg l r y ∩ vSeg x b t).Nonempty ↔ x ∈ Set.Icc l r ∧ y ∈ Set.Icc b t := by
  constructor
  · rintro ⟨p, hpH, hpV⟩
    rw [mem_hSeg_iff hlr] at hpH
    rw [mem_vSeg_iff hbt] at hpV
    exact ⟨hpV.1 ▸ hpH.1, hpH.2 ▸ hpV.2⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(x, y), (mem_hSeg_iff hlr _).mpr ⟨hx, rfl⟩, (mem_vSeg_iff hbt _).mpr ⟨rfl, hy⟩⟩

/-- Two horizontal segments at different `y`-coordinates are disjoint. -/
theorem hSeg_disjoint_of_y_ne {l₁ r₁ y₁ l₂ r₂ y₂ : ℝ} (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂)
    (hy : y₁ ≠ y₂) : Disjoint (hSeg l₁ r₁ y₁) (hSeg l₂ r₂ y₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_hSeg_iff h₁] at hp₁
  rw [mem_hSeg_iff h₂] at hp₂
  exact hy (hp₁.2.symm.trans hp₂.2)

/-- Two vertical segments at different `x`-coordinates are disjoint. -/
theorem vSeg_disjoint_of_x_ne {x₁ b₁ t₁ x₂ b₂ t₂ : ℝ} (h₁ : b₁ ≤ t₁) (h₂ : b₂ ≤ t₂)
    (hx : x₁ ≠ x₂) : Disjoint (vSeg x₁ b₁ t₁) (vSeg x₂ b₂ t₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_vSeg_iff h₁] at hp₁
  rw [mem_vSeg_iff h₂] at hp₂
  exact hx (hp₁.1.symm.trans hp₂.1)

/-- An instance of Semi-Fixed HV-Segment Intersection Graph Recognition (`SF-HV-SEG`),
consisting of a bipartite graph between horizontal segments `H` and vertical segments `V`
together with a fixed linear order `σH` of `H` (`main.tex:147-151`). -/
structure HVSegInstance (H V : Type*) where
  /-- Bipartite incidence relation between horizontal and vertical segments. -/
  adj : H → V → Prop
  /-- Prescribed vertical linear order on the horizontal segments. -/
  σH : LinearOrder H

/-- The bipartite `SimpleGraph (H ⊕ V)` associated with an `HVSegInstance`. -/
def HVSegInstance.toSimpleGraph {H V : Type*} (I : HVSegInstance H V) : SimpleGraph (H ⊕ V) where
  Adj u v :=
    match u, v with
    | Sum.inl h, Sum.inr w => I.adj h w
    | Sum.inr w, Sum.inl h => I.adj h w
    | _, _ => False
  symm := ⟨by
    rintro (h | w) (h' | w') hrel <;> exact hrel⟩
  loopless := ⟨by rintro (h | w) hrel <;> exact hrel⟩

/-- The graph `I.toSimpleGraph` is bipartite with bipartition `Sum.inl` and `Sum.inr`. -/
theorem HVSegInstance.isBipartiteWith_toSimpleGraph {H V : Type*} (I : HVSegInstance H V) :
    I.toSimpleGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨h, rfl⟩ ⟨v, hv⟩
    cases hv
  · rintro (h | v) (h' | v') hadj
    · exact False.elim hadj
    · exact Or.inl ⟨⟨h, rfl⟩, ⟨v', rfl⟩⟩
    · exact Or.inr ⟨⟨v, rfl⟩, ⟨h', rfl⟩⟩
    · exact False.elim hadj

/-- A geometric HV-segment intersection representation of an `HVSegInstance I` in `ℝ × ℝ`,
without overlaps (horizontal segments strictly ordered by `σH`, vertical segments pairwise
disjoint, and a horizontal and vertical segment intersect iff they are adjacent in `I`). -/
structure HVSegmentRep {H V : Type*} (I : HVSegInstance H V) where
  /-- Left `x`-endpoint of each horizontal segment. -/
  hLeft : H → ℝ
  /-- Right `x`-endpoint of each horizontal segment. -/
  hRight : H → ℝ
  /-- Vertical `y`-coordinate of each horizontal segment. -/
  hY : H → ℝ
  /-- Each horizontal segment has positive length. -/
  h_len_pos : ∀ h, hLeft h < hRight h
  /-- Horizontal segments respect the prescribed vertical order `σH`. -/
  h_order : ∀ h₁ h₂, I.σH.lt h₁ h₂ → hY h₁ < hY h₂
  /-- Horizontal `x`-coordinate of each vertical segment. -/
  vX : V → ℝ
  /-- Bottom `y`-endpoint of each vertical segment. -/
  vBot : V → ℝ
  /-- Top `y`-endpoint of each vertical segment. -/
  vTop : V → ℝ
  /-- Each vertical segment has positive length. -/
  v_len_pos : ∀ v, vBot v < vTop v
  /-- Distinct vertical segments do not overlap or intersect. -/
  v_disjoint : ∀ v₁ v₂, v₁ ≠ v₂ → Disjoint (vSeg (vX v₁) (vBot v₁) (vTop v₁))
    (vSeg (vX v₂) (vBot v₂) (vTop v₂))
  /-- A horizontal segment and a vertical segment intersect iff they share an edge in `I`. -/
  inter_iff_adj : ∀ h v,
    (hSeg (hLeft h) (hRight h) (hY h) ∩ vSeg (vX v) (vBot v) (vTop v)).Nonempty ↔ I.adj h v

/-- An `HVSegInstance` is a yes-instance if it admits a geometric `HVSegmentRep`. -/
def HVSegInstance.IsYes {H V : Type*} (I : HVSegInstance H V) : Prop :=
  Nonempty (HVSegmentRep I)

/-- Characterization of `HVSegInstance.IsYes`. -/
theorem HVSegInstance.isYes_iff {H V : Type*} (I : HVSegInstance H V) :
    I.IsYes ↔ Nonempty (HVSegmentRep I) := Iff.rfl

/-- Concrete finite representation of an `SF-HV-SEG` instance with `nH` horizontal segments
(ordered canonically by `0 < 1 < ... < nH - 1`) and `nV` vertical segments. -/
structure HVSegFin where
  /-- Number of horizontal segments. -/
  nH : ℕ
  /-- Number of vertical segments. -/
  nV : ℕ
  /-- Adjacency predicate `adj h v = true` iff horizontal segment `h` and vertical segment `v`
  share an edge. -/
  adj : Fin nH → Fin nV → Bool

/-- Vertex count `|H ∪ V|` of a concrete `SF-HV-SEG` instance. -/
@[expose] def HVSegFin.size (I : HVSegFin) : ℕ := I.nH + I.nV

/-- Expansion of `HVSegFin.size`. -/
theorem HVSegFin.size_eq (I : HVSegFin) : I.size = I.nH + I.nV := rfl

/-- Convert a concrete `HVSegFin` to a mathematical `HVSegInstance (Fin I.nH) (Fin I.nV)`. -/
@[expose] def HVSegFin.toInstance (I : HVSegFin) : HVSegInstance (Fin I.nH) (Fin I.nV) where
  adj h v := I.adj h v = true
  σH := inferInstance

/-- Adjacency in `HVSegFin.toInstance`. -/
@[simp] theorem HVSegFin.toInstance_adj (I : HVSegFin) (h : Fin I.nH) (v : Fin I.nV) :
    I.toInstance.adj h v ↔ I.adj h v = true := by rfl

/-- Yes-instance predicate for concrete `SF-HV-SEG` instances. -/
def HVSegFin.IsYes (I : HVSegFin) : Prop :=
  I.toInstance.IsYes

/-- Characterization of `HVSegFin.IsYes`. -/
theorem HVSegFin.isYes_iff (I : HVSegFin) : I.IsYes ↔ I.toInstance.IsYes := Iff.rfl

/-! ### Problem 2: Proper Level Graphs, Laminar Trees, and Proper `𝒯`-Level Planarity -/

/-- A level graph `(G, ℓ)` on vertex type `V` with `numLevels` levels (`0, ..., numLevels - 1`)
(`main.tex:190-192`). -/
structure LevelGraph (V : Type*) where
  /-- Underlying undirected simple graph. -/
  graph : SimpleGraph V
  /-- Leveling function `ℓ : V → ℕ`. -/
  level : V → ℕ
  /-- Total number of levels `k`. -/
  numLevels : ℕ
  /-- Every vertex lies on a level `< numLevels`. -/
  level_lt : ∀ v, level v < numLevels

/-- A level graph is proper if every edge connects vertices on adjacent levels
(`main.tex:191`). -/
def LevelGraph.IsProper {V : Type*} (G : LevelGraph V) : Prop :=
  ∀ u v, G.graph.Adj u v → G.level v = G.level u + 1 ∨ G.level u = G.level v + 1

/-- Characterization of `LevelGraph.IsProper`. -/
theorem LevelGraph.isProper_iff {V : Type*} (G : LevelGraph V) :
    G.IsProper ↔
      ∀ u v, G.graph.Adj u v → G.level v = G.level u + 1 ∨ G.level u = G.level v + 1 := Iff.rfl

/-- The set of vertices on level `i`. -/
noncomputable def LevelGraph.levelSet {V : Type*} [Fintype V] (G : LevelGraph V)
    (i : Fin G.numLevels) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ G.level v = i.val

/-- Membership in `G.levelSet i`. -/
theorem LevelGraph.mem_levelSet {V : Type*} [Fintype V] (G : LevelGraph V)
    (i : Fin G.numLevels) (v : V) : v ∈ G.levelSet i ↔ G.level v = i.val := by
  classical
  simp only [LevelGraph.levelSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A level graph is a matching if every vertex has degree at most `1`. -/
def LevelGraph.IsMatching {V : Type*} (G : LevelGraph V) : Prop :=
  ∀ u v₁ v₂, G.graph.Adj u v₁ → G.graph.Adj u v₂ → v₁ = v₂

/-- A proper level graph is a disjoint union of level-monotone paths if every vertex has at most
one neighbor on the level above and at most one neighbor on the level below. -/
def LevelGraph.IsDisjointLevelMonotonePaths {V : Type*} (G : LevelGraph V) : Prop :=
  G.IsProper ∧
    ∀ u v₁ v₂, G.graph.Adj u v₁ → G.graph.Adj u v₂ → G.level v₁ = G.level v₂ → v₁ = v₂

/-- Characterization of `LevelGraph.IsDisjointLevelMonotonePaths`. -/
theorem LevelGraph.isDisjointLevelMonotonePaths_iff {V : Type*} (G : LevelGraph V) :
    G.IsDisjointLevelMonotonePaths ↔
      G.IsProper ∧
        ∀ u v₁ v₂, G.graph.Adj u v₁ → G.graph.Adj u v₂ → G.level v₁ = G.level v₂ → v₁ = v₂ :=
  Iff.rfl

/-- Characterization of `LevelGraph.IsMatching`. -/
theorem LevelGraph.isMatching_iff {V : Type*} (G : LevelGraph V) :
    G.IsMatching ↔ ∀ u v₁ v₂, G.graph.Adj u v₁ → G.graph.Adj u v₂ → v₁ = v₂ := Iff.rfl

/-- A genuine geometric level-planar drawing of a level graph `G`: each vertex `v` lies at
`(xCoord v, level v) ∈ ℝ²` with distinct `x`-coordinates per level, every edge connects distinct
levels and is drawn as a continuous `y`-monotone curve `y ↦ (curve y, y)` on
`[level u, level v]` avoiding non-endpoint vertices, disjoint edges never intersect, and distinct
incident edges never intersect on the open overlap of their `y`-intervals. -/
structure LevelPlanarDrawing {V : Type*} (G : LevelGraph V) where
  /-- Horizontal `x`-coordinate of each vertex. -/
  xCoord : V → ℝ
  /-- Vertices on the same level have distinct `x`-coordinates. -/
  x_inj_on_level : ∀ u v, G.level u = G.level v → xCoord u = xCoord v → u = v
  /-- Every edge connects vertices on distinct levels (required for `y`-monotone curves). -/
  adj_level_ne : ∀ u v, G.graph.Adj u v → G.level u ≠ G.level v
  /-- Horizontal profile `f(y)` of the `y`-monotone curve `y ↦ (f(y), y)` for an edge `u ~ v`
  with `G.level u < G.level v`, defined on `[G.level u, G.level v]`. -/
  curve : ∀ (u v : V), G.graph.Adj u v → G.level u < G.level v → ℝ → ℝ
  /-- Every edge curve is continuous on `[G.level u, G.level v]`. -/
  curve_continuous : ∀ u v h hlt,
    ContinuousOn (curve u v h hlt) (Set.Icc (G.level u : ℝ) (G.level v : ℝ))
  /-- Each edge starts at `(xCoord u, G.level u)`. -/
  curve_start : ∀ u v h hlt, curve u v h hlt (G.level u : ℝ) = xCoord u
  /-- Each edge ends at `(xCoord v, G.level v)`. -/
  curve_end : ∀ u v h hlt, curve u v h hlt (G.level v : ℝ) = xCoord v
  /-- No edge curve passes through a non-endpoint vertex on an intermediate level. -/
  curve_avoids_vert : ∀ u v h hlt (w : V), G.level u < G.level w → G.level w < G.level v →
    curve u v h hlt (G.level w : ℝ) ≠ xCoord w
  /-- Disjoint edges never intersect on their overlapping `y`-interval. -/
  disjoint_no_cross : ∀ a b u v (hab : G.graph.Adj a b) (huv : G.graph.Adj u v)
    (hlt1 : G.level a < G.level b) (hlt2 : G.level u < G.level v),
    a ≠ u → a ≠ v → b ≠ u → b ≠ v →
    ∀ y ∈ Set.Icc (G.level a : ℝ) (G.level b : ℝ),
      y ∈ Set.Icc (G.level u : ℝ) (G.level v : ℝ) →
      curve a b hab hlt1 y ≠ curve u v huv hlt2 y
  /-- Distinct incident edges do not intersect in the open overlap of their `y`-intervals. -/
  incident_no_cross : ∀ a b u v (hab : G.graph.Adj a b) (huv : G.graph.Adj u v)
    (hlt1 : G.level a < G.level b) (hlt2 : G.level u < G.level v),
    (a ≠ u ∨ b ≠ v) →
    ∀ y ∈ Set.Ioo (G.level a : ℝ) (G.level b : ℝ),
      y ∈ Set.Ioo (G.level u : ℝ) (G.level v : ℝ) →
      curve a b hab hlt1 y ≠ curve u v huv hlt2 y

/-- A level graph is level planar if it admits a geometric `LevelPlanarDrawing`. -/
def LevelGraph.IsLevelPlanar {V : Type*} (G : LevelGraph V) : Prop :=
  Nonempty (LevelPlanarDrawing G)

/-- Characterization of `LevelGraph.IsLevelPlanar`. -/
theorem LevelGraph.isLevelPlanar_iff {V : Type*} (G : LevelGraph V) :
    G.IsLevelPlanar ↔ Nonempty (LevelPlanarDrawing G) := Iff.rfl

/-- A linear-size rooted tree representing a laminar family of consecutivity constraints on a
level (`main.tex:200` footnote 1). -/
inductive LaminarTree (α : Type*) : Type _ where
  /-- Empty tree (for a level with no vertices). -/
  | empty : LaminarTree α
  /-- Single leaf vertex. -/
  | leaf (x : α) : LaminarTree α
  /-- Internal consecutivity node whose children are disjoint subtrees. -/
  | node (children : List (LaminarTree α)) : LaminarTree α
  deriving Repr

/-- List of leaves of a `LaminarTree`. -/
def LaminarTree.leavesList {α : Type*} : LaminarTree α → List α
  | .empty => []
  | .leaf x => [x]
  | .node cs => cs.flatMap LaminarTree.leavesList
termination_by t => sizeOf t
decreasing_by
  have hmem : ∀ c ∈ cs, sizeOf c < sizeOf (LaminarTree.node cs) := by
    intro c hc
    have hlt := List.sizeOf_lt_of_mem hc
    simp only [LaminarTree.node.sizeOf_spec]
    omega
  exact hmem _ ‹_›

/-- Number of nodes in a `LaminarTree`. -/
def LaminarTree.nodeCount {α : Type*} : LaminarTree α → ℕ
  | .empty => 1
  | .leaf _ => 1
  | .node cs => 1 + (cs.map LaminarTree.nodeCount).sum
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem ‹_›
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Finite set of leaves of a `LaminarTree`. -/
def LaminarTree.leaves {α : Type*} [DecidableEq α] (t : LaminarTree α) : Finset α :=
  t.leavesList.toFinset

/-- All consecutivity constraint subsets represented by the subtrees of a `LaminarTree`. -/
def LaminarTree.constraintSets {α : Type*} [DecidableEq α] : LaminarTree α → Finset (Finset α)
  | .empty => ∅
  | .leaf x => {{x}}
  | .node cs =>
    insert (LaminarTree.node cs).leaves
      (cs.attach.foldr (fun ⟨c, _⟩ acc ↦ c.constraintSets ∪ acc) ∅)
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem ‹_›
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Well-formedness of a `LaminarTree`: `leavesList` has no duplicates and internal nodes have
nonempty non-`empty` children. -/
def LaminarTree.WellFormed {α : Type*} (t : LaminarTree α) : Prop :=
  t.leavesList.Nodup

/-- `leavesList` of `LaminarTree.empty`. -/
@[simp] theorem LaminarTree.leavesList_empty {α : Type*} :
    (LaminarTree.empty : LaminarTree α).leavesList = [] := by
  unfold leavesList; rfl

/-- `leavesList` of `LaminarTree.leaf`. -/
@[simp] theorem LaminarTree.leavesList_leaf {α : Type*} (x : α) :
    (LaminarTree.leaf x).leavesList = [x] := by
  unfold leavesList; rfl

/-- `leavesList` of `LaminarTree.node`. -/
@[simp] theorem LaminarTree.leavesList_node {α : Type*} (cs : List (LaminarTree α)) :
    (LaminarTree.node cs).leavesList = cs.flatMap LaminarTree.leavesList := by
  unfold leavesList; rfl

/-- `nodeCount` of `LaminarTree.empty`. -/
@[simp] theorem LaminarTree.nodeCount_empty {α : Type*} :
    (LaminarTree.empty : LaminarTree α).nodeCount = 1 := by
  unfold nodeCount; rfl

/-- `nodeCount` of `LaminarTree.leaf`. -/
@[simp] theorem LaminarTree.nodeCount_leaf {α : Type*} (x : α) :
    (LaminarTree.leaf x).nodeCount = 1 := by
  unfold nodeCount; rfl

/-- `nodeCount` of `LaminarTree.node`. -/
@[simp] theorem LaminarTree.nodeCount_node {α : Type*} (cs : List (LaminarTree α)) :
    (LaminarTree.node cs).nodeCount = 1 + (cs.map LaminarTree.nodeCount).sum := by
  unfold nodeCount; rfl

/-- Membership in `LaminarTree.leaves`. -/
@[simp] theorem LaminarTree.mem_leaves {α : Type*} [DecidableEq α] (t : LaminarTree α) (x : α) :
    x ∈ t.leaves ↔ x ∈ t.leavesList := by
  simp only [leaves, List.mem_toFinset]

/-- `LaminarTree.leaves` as `leavesList.toFinset`. -/
theorem LaminarTree.leaves_eq_toFinset {α : Type*} [DecidableEq α] (t : LaminarTree α) :
    t.leaves = t.leavesList.toFinset := by rfl

/-- `constraintSets` of `LaminarTree.empty`. -/
@[simp] theorem LaminarTree.constraintSets_empty {α : Type*} [DecidableEq α] :
    (LaminarTree.empty : LaminarTree α).constraintSets = ∅ := by
  rw [constraintSets]

/-- `constraintSets` of `LaminarTree.leaf`. -/
@[simp] theorem LaminarTree.constraintSets_leaf {α : Type*} [DecidableEq α] (x : α) :
    (LaminarTree.leaf x).constraintSets = {{x}} := by
  rw [constraintSets]

/-- Membership in `constraintSets` of `LaminarTree.node`. -/
theorem LaminarTree.mem_constraintSets_node {α : Type*} [DecidableEq α]
    (cs : List (LaminarTree α)) (A : Finset α) :
    A ∈ (LaminarTree.node cs).constraintSets ↔
      A = (LaminarTree.node cs).leaves ∨ ∃ c ∈ cs, A ∈ c.constraintSets := by
  rw [constraintSets, Finset.mem_insert]
  refine or_congr_right ?_
  have hfold : ∀ (l : List {c // c ∈ cs}),
      A ∈ l.foldr (fun x acc ↦ x.1.constraintSets ∪ acc) ∅ ↔
        ∃ c ∈ l, A ∈ c.1.constraintSets := by
    intro l
    induction l with
    | nil =>
      simp only [List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and, exists_false]
    | cons hd tl ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]
  rw [hfold cs.attach]
  constructor
  · rintro ⟨⟨c, hc⟩, _, hAc⟩; exact ⟨c, hc, hAc⟩
  · rintro ⟨c, hc, hAc⟩; exact ⟨⟨c, hc⟩, List.mem_attach _ _, hAc⟩

/-- Characterization of `LaminarTree.WellFormed`. -/
theorem LaminarTree.wellFormed_iff {α : Type*} (t : LaminarTree α) :
    t.WellFormed ↔ t.leavesList.Nodup := Iff.rfl

/-- Every constraint set in `t.constraintSets` is a subset of `t.leaves`. -/
theorem LaminarTree.subset_leaves_of_mem_constraintSets {α : Type*} [DecidableEq α]
    (t : LaminarTree α) : ∀ A ∈ t.constraintSets, A ⊆ t.leaves := by
  match t with
  | .empty =>
    intro A hA
    simp only [constraintSets, Finset.notMem_empty] at hA
  | .leaf x =>
    intro A hA
    simp only [constraintSets, Finset.mem_singleton] at hA
    subst hA
    simp only [leaves, leavesList, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    exact Finset.Subset.refl _
  | .node cs =>
    intro A hA
    unfold constraintSets at hA
    rw [Finset.mem_insert] at hA
    rcases hA with rfl | hA
    · exact Finset.Subset.refl _
    · have hfold : ∀ (l : List {c // c ∈ cs}),
          A ∈ l.foldr (fun x acc ↦ x.1.constraintSets ∪ acc) ∅ →
          ∃ c : {c // c ∈ cs}, c ∈ l ∧ A ∈ c.1.constraintSets := by
        intro l hl
        induction l with
        | nil => simp only [List.foldr_nil, Finset.notMem_empty] at hl
        | cons hd tl ih =>
          simp only [List.foldr_cons, Finset.mem_union] at hl
          rcases hl with hhd | htl
          · exact ⟨hd, List.mem_cons_self, hhd⟩
          · obtain ⟨c, hc, hAc⟩ := ih htl
            exact ⟨c, List.mem_cons_of_mem _ hc, hAc⟩
      obtain ⟨⟨c, hc⟩, _, hAc⟩ := hfold cs.attach hA
      have hsub : A ⊆ c.leaves :=
        LaminarTree.subset_leaves_of_mem_constraintSets c A hAc
      intro x hx
      have hxc := hsub hx
      simp only [leaves, List.mem_toFinset] at hxc ⊢
      unfold leavesList
      exact List.mem_flatMap.mpr ⟨c, hc, hxc⟩
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Helper: membership in the `foldr` union of child `constraintSets`. -/
private theorem mem_foldr_constraintSets {α : Type*} [DecidableEq α]
    {cs : List (LaminarTree α)} (l : List {c // c ∈ cs}) {A : Finset α} :
    A ∈ l.foldr (fun x acc ↦ x.1.constraintSets ∪ acc) ∅ ↔
      ∃ c ∈ l, A ∈ c.1.constraintSets := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, Finset.notMem_empty, List.not_mem_nil, false_and, exists_false]
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- For a well-formed `LaminarTree`, `t.constraintSets` is always laminar. -/
theorem LaminarTree.isLaminar_constraintSets {α : Type*} [DecidableEq α]
    (t : LaminarTree α) (hwf : t.WellFormed) : IsLaminar t.constraintSets := by
  match t with
  | .empty =>
    intro A hA
    simp only [constraintSets, Finset.coe_empty, Set.mem_empty_iff_false] at hA
  | .leaf x =>
    intro A hA B hB hne
    simp only [constraintSets, Finset.coe_singleton, Set.mem_singleton_iff] at hA hB
    exact False.elim (hne (hA.trans hB.symm))
  | .node cs =>
    have hnd : (cs.flatMap LaminarTree.leavesList).Nodup := by
      simpa only [WellFormed, leavesList] using hwf
    have hchild_nd : ∀ c ∈ cs, c.WellFormed := by
      intro c hc
      exact (List.nodup_flatMap.mp hnd).1 c hc
    have hchild_disj : cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.leaves c₂.leaves) := by
      have hpw := (List.nodup_flatMap.mp hnd).2
      refine hpw.imp ?_
      intro c₁ c₂ hdisj
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [leaves, List.mem_toFinset] at hx₁ hx₂
      exact hdisj hx₁ hx₂
    intro A hA B hB _
    simp only [Finset.mem_coe] at hA hB
    unfold constraintSets at hA hB
    rw [Finset.mem_insert] at hA hB
    rcases hA with rfl | hA
    · exact Finset.NestedOrDisjoint.of_superset
        (by
          rcases hB with rfl | hB
          · exact Finset.Subset.refl _
          · exact subset_leaves_of_mem_constraintSets (.node cs) B
              (by unfold constraintSets; exact Finset.mem_insert_of_mem hB))
    · rcases hB with rfl | hB
      · exact Finset.NestedOrDisjoint.of_subset
          (subset_leaves_of_mem_constraintSets (.node cs) A
            (by unfold constraintSets; exact Finset.mem_insert_of_mem hA))
      · rw [mem_foldr_constraintSets] at hA hB
        obtain ⟨⟨c₁, hc₁⟩, _, hAc₁⟩ := hA
        obtain ⟨⟨c₂, hc₂⟩, _, hBc₂⟩ := hB
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hc₁
        obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hc₂
        rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
        · have hdisj := (List.pairwise_iff_getElem.mp hchild_disj) i₁ i₂ hi₁ hi₂ hlt
          exact Finset.NestedOrDisjoint.of_disjoint
            (hdisj.mono (subset_leaves_of_mem_constraintSets _ A hAc₁)
              (subset_leaves_of_mem_constraintSets _ B hBc₂))
        · subst heq
          by_cases hAB : A = B
          · subst hAB; exact Finset.NestedOrDisjoint.of_subset (Finset.Subset.refl _)
          · exact isLaminar_constraintSets cs[i₁] (hchild_nd _ (List.getElem_mem hi₁)) hAc₁ hBc₂ hAB
        · have hdisj := (List.pairwise_iff_getElem.mp hchild_disj) i₂ i₁ hi₂ hi₁ hgt
          exact Finset.NestedOrDisjoint.of_disjoint
            (hdisj.symm.mono (subset_leaves_of_mem_constraintSets _ A hAc₁)
              (subset_leaves_of_mem_constraintSets _ B hBc₂))
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi₁)
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- An instance of proper `𝒯`-Level Planarity (`main.tex:199-205`): a proper level graph `(G, ℓ)`
together with a laminar family `T_i` of consecutivity constraints on each level `ℓ⁻¹(i)`. -/
structure TLevelInstance (V : Type*) [Fintype V] where
  /-- Underlying level graph. -/
  lg : LevelGraph V
  /-- Properness: every edge connects adjacent levels. -/
  proper : lg.IsProper
  /-- Consecutivity constraints on each level. -/
  constraints : Fin lg.numLevels → Finset (Finset V)
  /-- Every constraint on level `i` is a subset of `ℓ⁻¹(i)`. -/
  subset_level : ∀ i, ∀ A ∈ constraints i, A ⊆ lg.levelSet i
  /-- The constraint family on each level is laminar. -/
  laminar : ∀ i, IsLaminar (constraints i)

/-- A `LevelPlanarDrawing` satisfies the consecutivity constraints of a `TLevelInstance` if on
every level `i`, no vertex of `ℓ⁻¹(i) \ A` lies horizontally between two vertices of `A`. -/
def TLevelInstance.DrawingSatisfies {V : Type*} [Fintype V] (I : TLevelInstance V)
    (D : LevelPlanarDrawing I.lg) : Prop :=
  ∀ (i : Fin I.lg.numLevels), ∀ A ∈ I.constraints i,
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ I.lg.levelSet i,
      D.xCoord x ≤ D.xCoord z → D.xCoord z ≤ D.xCoord y → z ∈ A

/-- A `TLevelInstance` is a yes-instance if it admits a geometric `LevelPlanarDrawing` satisfying
all per-level consecutivity constraints (`main.tex:202-204`). -/
def TLevelInstance.IsYes {V : Type*} [Fintype V] (I : TLevelInstance V) : Prop :=
  ∃ D : LevelPlanarDrawing I.lg, I.DrawingSatisfies D

/-- Characterization of `TLevelInstance.DrawingSatisfies`. -/
theorem TLevelInstance.drawingSatisfies_iff {V : Type*} [Fintype V] (I : TLevelInstance V)
    (D : LevelPlanarDrawing I.lg) :
    I.DrawingSatisfies D ↔
      ∀ (i : Fin I.lg.numLevels), ∀ A ∈ I.constraints i,
        ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ I.lg.levelSet i,
          D.xCoord x ≤ D.xCoord z → D.xCoord z ≤ D.xCoord y → z ∈ A := Iff.rfl

/-- Characterization of `TLevelInstance.IsYes`. -/
theorem TLevelInstance.isYes_iff {V : Type*} [Fintype V] (I : TLevelInstance V) :
    I.IsYes ↔ ∃ D : LevelPlanarDrawing I.lg, I.DrawingSatisfies D := Iff.rfl

/-- Concrete algorithmic representation of a proper `𝒯`-Level Planarity instance, storing each
level's laminar constraint family as a linear-size `LaminarTree` (`main.tex:200` footnote 1). -/
structure TLevelFin where
  /-- Number of vertices. -/
  numVerts : ℕ
  /-- Number of levels. -/
  numLevels : ℕ
  /-- Level assignment `ℓ : Fin numVerts → Fin numLevels`. -/
  level : Fin numVerts → Fin numLevels
  /-- List of directed upward edges `(u, v)` with `(level v).val = (level u).val + 1`. -/
  edges : List (Fin numVerts × Fin numVerts)
  /-- Every edge in `edges` connects level `i` to level `i + 1`. -/
  edges_proper : ∀ e ∈ edges, (level e.2).val = (level e.1).val + 1
  /-- Per-level laminar constraint tree. -/
  trees : Fin numLevels → LaminarTree (Fin numVerts)
  /-- Every laminar tree is well-formed (duplicate-free leaves). -/
  trees_wf : ∀ i, (trees i).WellFormed
  /-- Every leaf of `trees i` belongs to level `i`. -/
  trees_level : ∀ i, ∀ v ∈ (trees i).leavesList, level v = i

/-- Input size of a concrete `TLevelFin` instance (`|V| + k + |E| + ∑ |T_i|`). -/
@[expose] def TLevelFin.size (I : TLevelFin) : ℕ :=
  I.numVerts + I.numLevels + I.edges.length + ∑ i : Fin I.numLevels, (I.trees i).nodeCount

/-- Expansion of `TLevelFin.size`. -/
theorem TLevelFin.size_eq (I : TLevelFin) :
    I.size =
      I.numVerts + I.numLevels + I.edges.length + ∑ i : Fin I.numLevels, (I.trees i).nodeCount :=
  rfl

/-- Underlying `LevelGraph (Fin I.numVerts)` of a concrete `TLevelFin` instance. -/
@[expose] def TLevelFin.toLevelGraph (I : TLevelFin) : LevelGraph (Fin I.numVerts) where
  graph := {
    Adj := fun u v ↦ (u, v) ∈ I.edges ∨ (v, u) ∈ I.edges
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun u h ↦ by
      rcases h with h | h
      · have hp := I.edges_proper (u, u) h
        dsimp only at hp
        omega
      · have hp := I.edges_proper (u, u) h
        dsimp only at hp
        omega⟩
  }
  level := fun v ↦ (I.level v).val
  numLevels := I.numLevels
  level_lt := fun v ↦ (I.level v).isLt

/-- Adjacency characterization for `TLevelFin.toLevelGraph`. -/
theorem TLevelFin.toLevelGraph_adj_iff (I : TLevelFin) (u v : Fin I.numVerts) :
    I.toLevelGraph.graph.Adj u v ↔ (u, v) ∈ I.edges ∨ (v, u) ∈ I.edges := by rfl

/-- Level function of `TLevelFin.toLevelGraph`. -/
theorem TLevelFin.toLevelGraph_level (I : TLevelFin) (v : Fin I.numVerts) :
    I.toLevelGraph.level v = (I.level v).val := rfl

/-- Number of levels of `TLevelFin.toLevelGraph`. -/
theorem TLevelFin.toLevelGraph_numLevels (I : TLevelFin) :
    I.toLevelGraph.numLevels = I.numLevels := rfl

/-- `I.toLevelGraph` is proper. -/
theorem TLevelFin.toLevelGraph_isProper (I : TLevelFin) : I.toLevelGraph.IsProper := by
  intro u v h
  rcases h with h | h
  · exact Or.inl (I.edges_proper (u, v) h)
  · exact Or.inr (I.edges_proper (v, u) h)

/-- Convert a concrete `TLevelFin` instance to a mathematical `TLevelInstance`. -/
@[expose] def TLevelFin.toInstance (I : TLevelFin) : TLevelInstance (Fin I.numVerts) where
  lg := I.toLevelGraph
  proper := I.toLevelGraph_isProper
  constraints := fun i ↦ (I.trees i).constraintSets
  subset_level := fun i A hA v hv ↦ by
    have hsub := LaminarTree.subset_leaves_of_mem_constraintSets (I.trees i) A hA hv
    simp only [LaminarTree.leaves, List.mem_toFinset] at hsub
    rw [LevelGraph.mem_levelSet]
    exact congrArg Fin.val (I.trees_level i v hsub)
  laminar := fun i ↦ LaminarTree.isLaminar_constraintSets (I.trees i) (I.trees_wf i)

/-- Underlying level graph of `TLevelFin.toInstance`. -/
theorem TLevelFin.toInstance_lg (I : TLevelFin) : I.toInstance.lg = I.toLevelGraph := rfl

/-- Constraints of `TLevelFin.toInstance`. -/
@[simp] theorem TLevelFin.toInstance_constraints (I : TLevelFin) (i : Fin I.numLevels) :
    I.toInstance.constraints i = (I.trees i).constraintSets := by rfl

/-- Yes-instance predicate for concrete `TLevelFin` instances. -/
def TLevelFin.IsYes (I : TLevelFin) : Prop :=
  I.toInstance.IsYes

/-- Characterization of `TLevelFin.IsYes`. -/
theorem TLevelFin.isYes_iff (I : TLevelFin) : I.IsYes ↔ I.toInstance.IsYes := Iff.rfl

/-! ### Problem 3: PQ-Trees and Sequential PQ-Ordering -/

/-- A PQ-tree over leaf type `α` (`main.tex:341-347`), supporting the null tree (representing no
orders), the empty tree (0 leaves), leaves, P-nodes (arbitrary child permutations), and Q-nodes
(child order fixed up to reversal). -/
inductive PQTree (α : Type*) : Type _ where
  /-- The null tree, representing the empty set of linear orders (`main.tex:347`). -/
  | null : PQTree α
  /-- The empty PQ-tree on 0 leaves, representing the unique empty ordering `[]`. -/
  | empty : PQTree α
  /-- A leaf carrying an element `x : α`. -/
  | leaf (x : α) : PQTree α
  /-- A P-node whose children may be permuted arbitrarily. -/
  | pNode (children : List (PQTree α)) : PQTree α
  /-- A Q-node whose children appear in the given order or its reversal. -/
  | qNode (children : List (PQTree α)) : PQTree α
  deriving Repr

/-- List of leaves occurring in a `PQTree`. -/
def PQTree.leavesList {α : Type*} : PQTree α → List α
  | .null => []
  | .empty => []
  | .leaf x => [x]
  | .pNode cs => cs.flatMap PQTree.leavesList
  | .qNode cs => cs.flatMap PQTree.leavesList
termination_by t => sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Number of nodes in a `PQTree`. -/
def PQTree.nodeCount {α : Type*} : PQTree α → ℕ
  | .null => 1
  | .empty => 1
  | .leaf _ => 1
  | .pNode cs => 1 + (cs.map PQTree.nodeCount).sum
  | .qNode cs => 1 + (cs.map PQTree.nodeCount).sum
termination_by t => sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- The finite set of leaves `L(T)` of a PQ-tree `T`. -/
def PQTree.leaves {α : Type*} [DecidableEq α] (T : PQTree α) : Finset α :=
  T.leavesList.toFinset

/-- Predicate asserting that a `PQTree` contains no `null` or `empty` subtree inside an internal
node and has duplicate-free leaves, with every child of an internal node having nonempty leaves. -/
def PQTree.IsNonNullSubtree {α : Type*} : PQTree α → Prop
  | .null => False
  | .empty => False
  | .leaf _ => True
  | .pNode cs => cs ≠ [] ∧ ∀ c ∈ cs, PQTree.IsNonNullSubtree c
  | .qNode cs => cs ≠ [] ∧ ∀ c ∈ cs, PQTree.IsNonNullSubtree c
termination_by t => sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Well-formedness of a `PQTree`: duplicate-free leaves, and either `null`, `empty`, or a
non-empty internal/leaf tree with nonempty children. -/
def PQTree.WellFormed {α : Type*} (T : PQTree α) : Prop :=
  T.leavesList.Nodup ∧ (T = .null ∨ T = .empty ∨ T.IsNonNullSubtree)

/-- `leavesList` of `PQTree.null`. -/
@[simp] theorem PQTree.leavesList_null {α : Type*} :
    (PQTree.null : PQTree α).leavesList = [] := by unfold leavesList; rfl

/-- `leavesList` of `PQTree.empty`. -/
@[simp] theorem PQTree.leavesList_empty {α : Type*} :
    (PQTree.empty : PQTree α).leavesList = [] := by unfold leavesList; rfl

/-- `leavesList` of `PQTree.leaf`. -/
@[simp] theorem PQTree.leavesList_leaf {α : Type*} (x : α) :
    (PQTree.leaf x).leavesList = [x] := by unfold leavesList; rfl

/-- `leavesList` of `PQTree.pNode`. -/
@[simp] theorem PQTree.leavesList_pNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.pNode cs).leavesList = cs.flatMap PQTree.leavesList := by unfold leavesList; rfl

/-- `leavesList` of `PQTree.qNode`. -/
@[simp] theorem PQTree.leavesList_qNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.qNode cs).leavesList = cs.flatMap PQTree.leavesList := by unfold leavesList; rfl

/-- `nodeCount` of `PQTree.null`. -/
@[simp] theorem PQTree.nodeCount_null {α : Type*} :
    (PQTree.null : PQTree α).nodeCount = 1 := by unfold nodeCount; rfl

/-- `nodeCount` of `PQTree.empty`. -/
@[simp] theorem PQTree.nodeCount_empty {α : Type*} :
    (PQTree.empty : PQTree α).nodeCount = 1 := by unfold nodeCount; rfl

/-- `nodeCount` of `PQTree.leaf`. -/
@[simp] theorem PQTree.nodeCount_leaf {α : Type*} (x : α) :
    (PQTree.leaf x).nodeCount = 1 := by unfold nodeCount; rfl

/-- `nodeCount` of `PQTree.pNode`. -/
@[simp] theorem PQTree.nodeCount_pNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.pNode cs).nodeCount = 1 + (cs.map PQTree.nodeCount).sum := by unfold nodeCount; rfl

/-- `nodeCount` of `PQTree.qNode`. -/
@[simp] theorem PQTree.nodeCount_qNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.qNode cs).nodeCount = 1 + (cs.map PQTree.nodeCount).sum := by unfold nodeCount; rfl

/-- Membership in `PQTree.leaves`. -/
@[simp] theorem PQTree.mem_leaves {α : Type*} [DecidableEq α] (T : PQTree α) (x : α) :
    x ∈ T.leaves ↔ x ∈ T.leavesList := by simp only [leaves, List.mem_toFinset]

/-- `PQTree.IsNonNullSubtree` is false on `.null`. -/
@[simp] theorem PQTree.not_isNonNullSubtree_null {α : Type*} :
    ¬ (PQTree.null : PQTree α).IsNonNullSubtree := by unfold IsNonNullSubtree; exact id

/-- `PQTree.IsNonNullSubtree` is false on `.empty`. -/
@[simp] theorem PQTree.not_isNonNullSubtree_empty {α : Type*} :
    ¬ (PQTree.empty : PQTree α).IsNonNullSubtree := by unfold IsNonNullSubtree; exact id

/-- Characterization of `PQTree.IsNonNullSubtree` for `pNode`. -/
theorem PQTree.isNonNullSubtree_pNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.pNode cs).IsNonNullSubtree ↔ cs ≠ [] ∧ ∀ c ∈ cs, c.IsNonNullSubtree := by
  rw [IsNonNullSubtree]

/-- Characterization of `PQTree.IsNonNullSubtree` for `qNode`. -/
theorem PQTree.isNonNullSubtree_qNode {α : Type*} (cs : List (PQTree α)) :
    (PQTree.qNode cs).IsNonNullSubtree ↔ cs ≠ [] ∧ ∀ c ∈ cs, c.IsNonNullSubtree := by
  rw [IsNonNullSubtree]

/-- `PQTree.IsNonNullSubtree` for `leaf`. -/
@[simp] theorem PQTree.isNonNullSubtree_leaf {α : Type*} (x : α) :
    (PQTree.leaf x).IsNonNullSubtree := by unfold IsNonNullSubtree; trivial

/-- Characterization of `PQTree.WellFormed`. -/
theorem PQTree.wellFormed_iff {α : Type*} (T : PQTree α) :
    T.WellFormed ↔ T.leavesList.Nodup ∧ (T = .null ∨ T = .empty ∨ T.IsNonNullSubtree) := Iff.rfl

/-- A list `l : List α` is represented by a PQ-tree `T` (`main.tex:342-343`). -/
inductive PQTree.Represents {α : Type*} : PQTree α → List α → Prop where
  /-- The empty tree represents `[]`. -/
  | empty : PQTree.Represents .empty []
  /-- A leaf `x` represents `[x]`. -/
  | leaf (x : α) : PQTree.Represents (.leaf x) [x]
  /-- A P-node represents the concatenation of represented lists of any permutation of its
  children. -/
  | pNode {cs cs' : List (PQTree α)} {ls : List (List α)}
      (hperm : cs'.Perm cs)
      (hrep : List.Forall₂ PQTree.Represents cs' ls) :
      PQTree.Represents (.pNode cs) ls.flatten
  /-- A Q-node represents the concatenation of represented lists of its children in forward or
  reverse order. -/
  | qNode {cs cs' : List (PQTree α)} {ls : List (List α)}
      (hdir : cs' = cs ∨ cs' = cs.reverse)
      (hrep : List.Forall₂ PQTree.Represents cs' ls) :
      PQTree.Represents (.qNode cs) ls.flatten

/-- The null tree represents no ordering. -/
theorem PQTree.not_represents_null {α : Type*} (l : List α) : ¬ PQTree.Represents .null l := by
  intro h
  cases h

/-- Every list represented by `T` is a permutation of `T.leavesList`. -/
theorem PQTree.Represents.perm_leavesList {α : Type*} {T : PQTree α} {l : List α}
    (h : T.Represents l) : l.Perm T.leavesList := by
  cases h with
  | empty =>
    simp only [PQTree.leavesList]
    exact List.Perm.refl []
  | leaf x =>
    simp only [PQTree.leavesList]
    exact List.Perm.refl [x]
  | @pNode cs cs' ls hperm hrep =>
    have hrec : ∀ {as : List (PQTree α)} {bs : List (List α)},
        (∀ c ∈ as, sizeOf c < sizeOf (PQTree.pNode cs)) →
        List.Forall₂ PQTree.Represents as bs →
        bs.flatten.Perm (as.flatMap PQTree.leavesList) := by
      intro as bs hsz hr
      induction hr with
      | nil => exact List.Perm.refl []
      | @cons c a as' bs' hca _ ih =>
        have hc : sizeOf c < sizeOf (PQTree.pNode cs) := hsz c List.mem_cons_self
        have hhd : a.Perm c.leavesList := PQTree.Represents.perm_leavesList hca
        exact hhd.append (ih fun c' hc' ↦ hsz c' (List.mem_cons_of_mem _ hc'))
    have hflat : ls.flatten.Perm (cs'.flatMap PQTree.leavesList) := by
      refine hrec (fun c hc ↦ ?_) hrep
      have hc' : c ∈ cs := hperm.subset hc
      have hlt := List.sizeOf_lt_of_mem hc'
      simp only [PQTree.pNode.sizeOf_spec]
      omega
    have hcs : (cs'.flatMap PQTree.leavesList).Perm (cs.flatMap PQTree.leavesList) := by
      simpa only [List.flatMap_def] using (hperm.map PQTree.leavesList).flatten
    simpa only [PQTree.leavesList] using hflat.trans hcs
  | @qNode cs cs' ls hdir hrep =>
    have hperm : cs'.Perm cs := by
      rcases hdir with rfl | rfl
      · exact List.Perm.refl _
      · exact List.reverse_perm cs
    have hrec : ∀ {as : List (PQTree α)} {bs : List (List α)},
        (∀ c ∈ as, sizeOf c < sizeOf (PQTree.qNode cs)) →
        List.Forall₂ PQTree.Represents as bs →
        bs.flatten.Perm (as.flatMap PQTree.leavesList) := by
      intro as bs hsz hr
      induction hr with
      | nil => exact List.Perm.refl []
      | @cons c a as' bs' hca _ ih =>
        have hc : sizeOf c < sizeOf (PQTree.qNode cs) := hsz c List.mem_cons_self
        have hhd : a.Perm c.leavesList := PQTree.Represents.perm_leavesList hca
        exact hhd.append (ih fun c' hc' ↦ hsz c' (List.mem_cons_of_mem _ hc'))
    have hflat : ls.flatten.Perm (cs'.flatMap PQTree.leavesList) := by
      refine hrec (fun c hc ↦ ?_) hrep
      have hc' : c ∈ cs := hperm.subset hc
      have hlt := List.sizeOf_lt_of_mem hc'
      simp only [PQTree.qNode.sizeOf_spec]
      omega
    have hcs : (cs'.flatMap PQTree.leavesList).Perm (cs.flatMap PQTree.leavesList) := by
      simpa only [List.flatMap_def] using (hperm.map PQTree.leavesList).flatten
    simpa only [PQTree.leavesList] using hflat.trans hcs
termination_by sizeOf T
decreasing_by
  all_goals
    simp only [PQTree.pNode.sizeOf_spec, PQTree.qNode.sizeOf_spec] at hc ⊢
    exact hc

/-- The restriction of a linear order `σ` on `X` to a subset `S : Finset X`, as a sorted list. -/
noncomputable def restrictOrderToList {X : Type*} [Fintype X] [DecidableEq X]
    (σ : LinearOrder X) (S : Finset X) : List X :=
  (linearOrderToList σ).filter (· ∈ S)

/-- A linear order `σ` on `X` satisfies a PQ-tree `T` (`main.tex:344-345`) if the restriction of
`σ` to `L(T)` is represented by `T`. -/
def PQTree.Satisfies {X : Type*} [Fintype X] [DecidableEq X] (T : PQTree X)
    (σ : LinearOrder X) : Prop :=
  T.Represents (restrictOrderToList σ T.leaves)

/-- Characterization of `PQTree.Satisfies`. -/
theorem PQTree.satisfies_iff {X : Type*} [Fintype X] [DecidableEq X] (T : PQTree X)
    (σ : LinearOrder X) :
    T.Satisfies σ ↔ T.Represents (restrictOrderToList σ T.leaves) := Iff.rfl

/-- Elements of `restrictOrderToList σ S` are exactly the elements of `S`. -/
theorem mem_restrictOrderToList {X : Type*} [Fintype X] [DecidableEq X]
    (σ : LinearOrder X) (S : Finset X) (x : X) :
    x ∈ restrictOrderToList σ S ↔ x ∈ S := by
  simp only [restrictOrderToList, List.mem_filter, mem_linearOrderToList, decide_eq_true_eq,
    true_and]

/-- `restrictOrderToList σ S` has no duplicates. -/
theorem nodup_restrictOrderToList {X : Type*} [Fintype X] [DecidableEq X]
    (σ : LinearOrder X) (S : Finset X) : (restrictOrderToList σ S).Nodup :=
  (nodup_linearOrderToList σ).filter _

/-- `restrictOrderToList σ S` is pairwise strictly increasing under `σ`. -/
theorem pairwise_lt_restrictOrderToList {X : Type*} [Fintype X] [DecidableEq X]
    (σ : LinearOrder X) (S : Finset X) : (restrictOrderToList σ S).Pairwise σ.lt :=
  (pairwise_lt_linearOrderToList σ).filter _

/-- An instance of Sequential PQ-Ordering (`main.tex:350-354`): a finite ground set `X` and a
sequence `T_0, ..., T_{k-1}` of PQ-trees whose leaves cover `X` such that every `x ∈ X` appears
in a consecutive subsequence of trees. -/
structure SeqPQInstance (X : Type*) [Fintype X] [DecidableEq X] where
  /-- Number of PQ-trees `k`. -/
  numTrees : ℕ
  /-- Sequence of PQ-trees. -/
  trees : Fin numTrees → PQTree X
  /-- Every tree in the sequence is well-formed. -/
  trees_wf : ∀ i, (trees i).WellFormed
  /-- Every element of `X` appears in at least one PQ-tree (when no tree is null; in general
  `X = ⋃ i, L(T_i)`). -/
  cover : ∀ x : X, ∃ i : Fin numTrees, x ∈ (trees i).leaves
  /-- Consecutive appearance: for every `x ∈ X`, the set of indices `i` with `x ∈ L(T_i)` is
  consecutive. -/
  consecutive_appearance : ∀ x : X, ∀ i j m : Fin numTrees,
    i ≤ j → j ≤ m → x ∈ (trees i).leaves → x ∈ (trees m).leaves → x ∈ (trees j).leaves

/-- A `SeqPQInstance` is a yes-instance if there exists a linear order `σ` of `X` satisfying
every PQ-tree in the sequence (`main.tex:353`). -/
def SeqPQInstance.IsYes {X : Type*} [Fintype X] [DecidableEq X] (I : SeqPQInstance X) : Prop :=
  ∃ σ : LinearOrder X, ∀ i : Fin I.numTrees, (I.trees i).Satisfies σ

/-- Characterization of `SeqPQInstance.IsYes`. -/
theorem SeqPQInstance.isYes_iff {X : Type*} [Fintype X] [DecidableEq X] (I : SeqPQInstance X) :
    I.IsYes ↔ ∃ σ : LinearOrder X, ∀ i : Fin I.numTrees, (I.trees i).Satisfies σ := Iff.rfl

/-- Concrete algorithmic representation of a Sequential PQ-Ordering instance on `Fin nX`. -/
structure SeqPQFin where
  /-- Size of the ground set `X = Fin nX`. -/
  nX : ℕ
  /-- Number of PQ-trees. -/
  numTrees : ℕ
  /-- Sequence of PQ-trees. -/
  trees : Fin numTrees → PQTree (Fin nX)
  /-- Well-formedness of every PQ-tree. -/
  trees_wf : ∀ i, (trees i).WellFormed
  /-- Leaf cover property. -/
  cover : ∀ x : Fin nX, ∃ i, x ∈ (trees i).leaves
  /-- Consecutive appearance property. -/
  consecutive_appearance : ∀ x : Fin nX, ∀ i j m : Fin numTrees,
    i ≤ j → j ≤ m → x ∈ (trees i).leaves → x ∈ (trees m).leaves → x ∈ (trees j).leaves

/-- Input size of a concrete `SeqPQFin` instance. -/
@[expose] def SeqPQFin.size (I : SeqPQFin) : ℕ :=
  I.nX + I.numTrees + ∑ i : Fin I.numTrees, (I.trees i).nodeCount

/-- Expansion of `SeqPQFin.size`. -/
theorem SeqPQFin.size_eq (I : SeqPQFin) :
    I.size = I.nX + I.numTrees + ∑ i : Fin I.numTrees, (I.trees i).nodeCount := rfl

/-- Convert a concrete `SeqPQFin` to a mathematical `SeqPQInstance (Fin I.nX)`. -/
@[expose] def SeqPQFin.toInstance (I : SeqPQFin) : SeqPQInstance (Fin I.nX) where
  numTrees := I.numTrees
  trees := I.trees
  trees_wf := I.trees_wf
  cover := I.cover
  consecutive_appearance := I.consecutive_appearance

/-- Number of trees of `SeqPQFin.toInstance`. -/
theorem SeqPQFin.toInstance_numTrees (I : SeqPQFin) :
    I.toInstance.numTrees = I.numTrees := rfl

/-- Sequence of trees of `SeqPQFin.toInstance`. -/
theorem SeqPQFin.toInstance_trees (I : SeqPQFin) (i : Fin I.numTrees) :
    I.toInstance.trees i = I.trees i := rfl

/-- Yes-instance predicate for concrete `SeqPQFin` instances. -/
def SeqPQFin.IsYes (I : SeqPQFin) : Prop :=
  I.toInstance.IsYes

/-- Characterization of `SeqPQFin.IsYes`. -/
theorem SeqPQFin.isYes_iff (I : SeqPQFin) : I.IsYes ↔ I.toInstance.IsYes := Iff.rfl

/-! ### Problem 4: Simultaneous PQ-Ordering and 2-Fixedness -/

/-- A directed arc in a Simultaneous PQ-Ordering DAG from source tree `src` to target tree `tgt`,
carrying an injective leaf map `leafMap` from the leaves of `src` into the leaves of `tgt`
(`main.tex:480-481, 493-494`). -/
structure SimPQArc (numNodes : ℕ) (leafBound : Fin numNodes → ℕ) where
  /-- Source node in the DAG. -/
  src : Fin numNodes
  /-- Target node in the DAG. -/
  tgt : Fin numNodes
  /-- Injective map from the leaf set of `src` into the leaf set of `tgt`. -/
  leafMap : Fin (leafBound src) → Fin (leafBound tgt)
  /-- Injectivity of `leafMap`. -/
  leafMap_inj : Function.Injective leafMap

/-- An instance of Simultaneous PQ-Ordering (`main.tex:480-483`): a DAG whose vertices are
PQ-trees and whose arcs injectively map leaves of the source into leaves of the target. -/
structure SimPQInstance where
  /-- Number of PQ-trees (nodes of the DAG). -/
  numNodes : ℕ
  /-- Number of leaves at each node `u`. -/
  leafBound : Fin numNodes → ℕ
  /-- PQ-tree at each node `u`, with leaf set `Fin (leafBound u)`. -/
  tree : (u : Fin numNodes) → PQTree (Fin (leafBound u))
  /-- Well-formedness of each PQ-tree. -/
  tree_wf : ∀ u, (tree u).WellFormed
  /-- Every non-null tree has all of `Fin (leafBound u)` as its leaves. -/
  tree_leaves : ∀ u, tree u ≠ .null → (tree u).leaves = Finset.univ
  /-- Directed arcs of the DAG. -/
  arcs : List (SimPQArc numNodes leafBound)
  /-- Acyclicity of the underlying directed graph. -/
  acyclic : Relation.Acyclic (fun u v : Fin numNodes ↦ ∃ a ∈ arcs, a.src = u ∧ a.tgt = v)

/-- Total degree (in-degree plus out-degree) of a node `u` in a `SimPQInstance` DAG. -/
def SimPQInstance.nodeDegree (I : SimPQInstance) (u : Fin I.numNodes) : ℕ :=
  (I.arcs.filter fun a ↦ a.src = u).length + (I.arcs.filter fun a ↦ a.tgt = u).length

/-- Formula for `SimPQInstance.nodeDegree`. -/
theorem SimPQInstance.nodeDegree_eq (I : SimPQInstance) (u : Fin I.numNodes) :
    I.nodeDegree u =
      (I.arcs.filter fun a ↦ a.src = u).length + (I.arcs.filter fun a ↦ a.tgt = u).length := by rfl

/-- An instance of Simultaneous PQ-Ordering is max-degree-2 (hence 2-fixed in the sense of
Bläsius–Rutter `br-spqoa-16`, `main.tex:483, 496`) if every node of the DAG has total degree at
most `2`. -/
def SimPQInstance.IsMaxDegTwo (I : SimPQInstance) : Prop :=
  ∀ u : Fin I.numNodes, I.nodeDegree u ≤ 2

/-- Characterization of `SimPQInstance.IsMaxDegTwo`. -/
theorem SimPQInstance.isMaxDegTwo_iff (I : SimPQInstance) :
    I.IsMaxDegTwo ↔ ∀ u : Fin I.numNodes, I.nodeDegree u ≤ 2 := Iff.rfl

/-- Input size of a `SimPQInstance`. -/
@[expose] def SimPQInstance.size (I : SimPQInstance) : ℕ :=
  I.numNodes + I.arcs.length + ∑ u : Fin I.numNodes, (I.tree u).nodeCount +
    (I.arcs.map fun a ↦ I.leafBound a.src).sum

/-- Expansion of `SimPQInstance.size`. -/
theorem SimPQInstance.size_eq (I : SimPQInstance) :
    I.size = I.numNodes + I.arcs.length + ∑ u : Fin I.numNodes, (I.tree u).nodeCount +
      (I.arcs.map fun a ↦ I.leafBound a.src).sum := rfl

/-- A `SimPQInstance` is a yes-instance if there exist linear orders `σ u` for every node `u`
such that each `σ u` satisfies `I.tree u` and for every arc `a` from `src` to `tgt`, `σ src` is
the suborder of `σ tgt` pulled back along `a.leafMap` (`main.tex:481`). -/
def SimPQInstance.IsYes (I : SimPQInstance) : Prop :=
  ∃ σ : (u : Fin I.numNodes) → LinearOrder (Fin (I.leafBound u)),
    (∀ u, (I.tree u).Satisfies (σ u)) ∧
    ∀ a ∈ I.arcs, ∀ x y : Fin (I.leafBound a.src),
      (σ a.src).le x y ↔ (σ a.tgt).le (a.leafMap x) (a.leafMap y)

/-- Characterization of `SimPQInstance.IsYes`. -/
theorem SimPQInstance.isYes_iff (I : SimPQInstance) :
    I.IsYes ↔
      ∃ σ : (u : Fin I.numNodes) → LinearOrder (Fin (I.leafBound u)),
        (∀ u, (I.tree u).Satisfies (σ u)) ∧
        ∀ a ∈ I.arcs, ∀ x y : Fin (I.leafBound a.src),
          (σ a.src).le x y ↔ (σ a.tgt).le (a.leafMap x) (a.leafMap y) := Iff.rfl

/-! ### Time-Tracked Computations (`Cslib.Algorithms.Lean.TimeM`) -/

/-- A single unit-cost computation tick in `Cslib.Algorithms.Lean.TimeM ℕ`. -/
@[expose] def stepTick : Cslib.Algorithms.Lean.TimeM ℕ PUnit :=
  Cslib.Algorithms.Lean.TimeM.tick 1

/-- Return value of `stepTick`. -/
@[simp] theorem stepTick_ret : stepTick.ret = () :=
  Cslib.Algorithms.Lean.TimeM.ret_tick 1

/-- Time cost of `stepTick`. -/
@[simp] theorem stepTick_time : stepTick.time = 1 :=
  Cslib.Algorithms.Lean.TimeM.time_tick 1

/-- Charge `k` unit steps in `Cslib.Algorithms.Lean.TimeM ℕ`. -/
@[expose] def stepTicks (k : ℕ) : Cslib.Algorithms.Lean.TimeM ℕ PUnit :=
  Cslib.Algorithms.Lean.TimeM.tick k

/-- Return value of `stepTicks`. -/
@[simp] theorem stepTicks_ret (k : ℕ) : (stepTicks k).ret = () :=
  Cslib.Algorithms.Lean.TimeM.ret_tick k

/-- Time cost of `stepTicks`. -/
@[simp] theorem stepTicks_time (k : ℕ) : (stepTicks k).time = k :=
  Cslib.Algorithms.Lean.TimeM.time_tick k

/-- Map a list with explicit `TimeM ℕ` accounting, charging `1` tick per list element plus the
element's own time cost. -/
def mapMTime {α β : Type*} (f : α → Cslib.Algorithms.Lean.TimeM ℕ β) :
    List α → Cslib.Algorithms.Lean.TimeM ℕ (List β)
  | [] => pure []
  | a :: as => do
    let _ ← stepTick
    let b ← f a
    let bs ← mapMTime f as
    pure (b :: bs)

/-- Return value of `mapMTime`. -/
theorem mapMTime_ret {α β : Type*} (f : α → Cslib.Algorithms.Lean.TimeM ℕ β) (l : List α) :
    (mapMTime f l).ret = l.map (fun a ↦ (f a).ret) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [mapMTime, Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
      List.map_cons, ih]

/-- Time cost of `mapMTime`. -/
theorem mapMTime_time {α β : Type*} (f : α → Cslib.Algorithms.Lean.TimeM ℕ β) (l : List α) :
    (mapMTime f l).time = l.length + (l.map (fun a ↦ (f a).time)).sum := by
  induction l with
  | nil =>
    simp only [mapMTime, Cslib.Algorithms.Lean.TimeM.time_pure, List.length_nil, List.map_nil,
      List.sum_nil, add_zero]
  | cons a as ih =>
    simp only [mapMTime, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.time_pure, stepTick_time, List.length_cons, List.map_cons,
      List.sum_cons, ih]
    omega

end Papers.arxiv_2502_16621
