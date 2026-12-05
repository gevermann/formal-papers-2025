module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Emily McMillon, JD Nir,
   Amanda Redlich, "Long paths need not minimize $H$-colorings among trees", arXiv:2510.18770v1,
   https://arxiv.org/abs/2510.18770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.HomomorphismPartition
public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Core Definitions for Leontovich Target Graphs and Spherically Symmetric Trees

This module provides the foundational definitions and structural API for `arXiv:2510.18770v1`:
graph homomorphism counts into target digraphs (possibly with loops), Leontovich and strongly
Leontovich target digraphs, the depth-3 spherically symmetric trees $T(x, y, z)$, the root-looped
target $\widehat{T}(x, y, z)$, and the simple graph obtained from two copies of $T(x, y, z)$
joined by an edge between their roots.

## Main declarations

* `Papers.arxiv_2510_18770.homCount`, `Papers.arxiv_2510_18770.pinnedHomCount`: unweighted and
  vertex-pinned graph homomorphism counts into target digraphs.
* `Papers.arxiv_2510_18770.IsLeontovichAt`, `Papers.arxiv_2510_18770.StronglyLeontovich`:
  target digraphs for which a tree admits strictly fewer homomorphisms than the path of the same
  order.
* `Papers.arxiv_2510_18770.Txyz`, `Papers.arxiv_2510_18770.TxyzHat`,
  `Papers.arxiv_2510_18770.doubleTxyz`: the depth-3 spherically symmetric tree $T(x, y, z)$, its
  root-looped modification $\widehat{T}(x, y, z)$, and two copies joined at their roots, together
  with level-wise vertex equivalence and tree structure proofs.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_18770

open SimpleGraph

/-! ### Homomorphism Counts -/

section HomCounts

/-- Number of graph homomorphisms from a simple graph `G` to a target digraph `H` (allowing
self-loops in `H`). -/
noncomputable def homCount {U W : Type*} (G : SimpleGraph U) (H : Digraph W) : ℕ :=
  Nat.card {f : U → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f}

/-- Definitional unfolding of `homCount`. -/
theorem homCount_def {U W : Type*} (G : SimpleGraph U) (H : Digraph W) :
    homCount G H = Nat.card {f : U → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f} := by rfl

/-- `homCount G H` coincides with the cardinality of `G.toDigraph.Hom H`. -/
theorem homCount_eq_card_digraphHom {U W : Type*} (G : SimpleGraph U) (H : Digraph W) :
    homCount G H = Nat.card (G.toDigraph.Hom H) := by
  rw [homCount_def]
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨f.1, fun h ↦ f.2 ((G.toDigraph_adj _ _).mp h)⟩
      invFun := fun φ ↦ ⟨φ, fun _ _ h ↦ φ.map_rel ((G.toDigraph_adj _ _).mpr h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- When the target is a loopless simple graph `H`, `homCount G H.toDigraph` equals
`Nat.card (G →g H)`. -/
theorem homCount_toDigraph_eq_card_simpleHom {U W : Type*} (G : SimpleGraph U)
    (H : SimpleGraph W) : homCount G H.toDigraph = Nat.card (G →g H) := by
  rw [homCount_def]
  refine (Nat.card_congr ?_).trans
    (Nat.card_congr (PaperLib.SimpleGraph.homEquivIsRelHom G H).symm)
  exact
    { toFun := fun f ↦ ⟨f.1, fun _ _ h ↦ (H.toDigraph_adj _ _).mp (f.2 h)⟩
      invFun := fun f ↦ ⟨f.1, fun _ _ h ↦ (H.toDigraph_adj _ _).mpr (f.2 h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- On finite vertex types, `homCount G H` equals the cardinality of the filtered finset of
relational homomorphisms. -/
theorem homCount_eq_card_filter {U W : Type*} [DecidableEq U] [Fintype U] [Fintype W]
    (G : SimpleGraph U) (H : Digraph W)
    [DecidablePred (PaperLib.SimpleGraph.IsRelHom G H.Adj)] :
    homCount G H = (Finset.univ.filter (PaperLib.SimpleGraph.IsRelHom G H.Adj)).card := by
  rw [homCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Isomorphic source graphs admit the same number of homomorphisms into `H`. -/
theorem homCount_congr_left {U₁ U₂ W : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    {H : Digraph W} (e : G₁ ≃g G₂) : homCount G₁ H = homCount G₂ H := by
  rw [homCount_def, homCount_def]
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨f.1 ∘ e.symm, fun _ _ huv ↦ f.2 (e.symm.map_rel_iff.mpr huv)⟩
      invFun := fun g ↦ ⟨g.1 ∘ e, fun _ _ huv ↦ g.2 (e.map_rel_iff.mpr huv)⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by simp)
      right_inv := fun g ↦ Subtype.ext (funext fun y ↦ by simp) }

/-- Isomorphic target digraphs receive the same number of homomorphisms from `G`. -/
theorem homCount_congr_right {U W₁ W₂ : Type*} {G : SimpleGraph U} {H₁ : Digraph W₁}
    {H₂ : Digraph W₂} (e : H₁.Iso H₂) : homCount G H₁ = homCount G H₂ := by
  rw [homCount_def, homCount_def]
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨e ∘ f.1, fun _ _ huv ↦ e.map_rel_iff.mpr (f.2 huv)⟩
      invFun := fun g ↦ ⟨e.symm ∘ g.1, fun _ _ huv ↦ e.symm.map_rel_iff.mpr (g.2 huv)⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by simp)
      right_inv := fun g ↦ Subtype.ext (funext fun x ↦ by simp) }

/-- Number of homomorphisms from `G` to `H` that send a designated vertex `v` to `w`. -/
noncomputable def pinnedHomCount {U W : Type*} (G : SimpleGraph U) (v : U) (H : Digraph W)
    (w : W) : ℕ :=
  Nat.card {f : U → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f ∧ f v = w}

/-- Definitional unfolding of `pinnedHomCount`. -/
theorem pinnedHomCount_def {U W : Type*} (G : SimpleGraph U) (v : U) (H : Digraph W) (w : W) :
    pinnedHomCount G v H w =
      Nat.card {f : U → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f ∧ f v = w} := by rfl

/-- Source graph isomorphisms preserve pinned homomorphism counts by transporting the pinned
source vertex. -/
theorem pinnedHomCount_congr_left {U₁ U₂ W : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    {H : Digraph W} (e : G₁ ≃g G₂) (v : U₁) (w : W) :
    pinnedHomCount G₁ v H w = pinnedHomCount G₂ (e v) H w := by
  rw [pinnedHomCount_def, pinnedHomCount_def]
  refine Nat.card_congr
    { toFun := fun f ↦
        ⟨f.1 ∘ e.symm, ⟨fun _ _ huv ↦ f.2.1 (e.symm.map_rel_iff.mpr huv), by simp [f.2.2]⟩⟩
      invFun := fun g ↦
        ⟨g.1 ∘ e, ⟨fun _ _ huv ↦ g.2.1 (e.map_rel_iff.mpr huv), by simp [g.2.2]⟩⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by simp)
      right_inv := fun g ↦ Subtype.ext (funext fun y ↦ by simp) }

/-- Target digraph isomorphisms preserve pinned homomorphism counts by transporting the pinned
target vertex. -/
theorem pinnedHomCount_congr_right {U W₁ W₂ : Type*} {G : SimpleGraph U} (v : U)
    {H₁ : Digraph W₁} {H₂ : Digraph W₂} (e : H₁.Iso H₂) (w : W₁) :
    pinnedHomCount G v H₁ w = pinnedHomCount G v H₂ (e w) := by
  rw [pinnedHomCount_def, pinnedHomCount_def]
  refine Nat.card_congr
    { toFun := fun f ↦
        ⟨e ∘ f.1, ⟨fun _ _ huv ↦ e.map_rel_iff.mpr (f.2.1 huv), by simp [f.2.2]⟩⟩
      invFun := fun g ↦
        ⟨e.symm ∘ g.1, ⟨fun _ _ huv ↦ e.symm.map_rel_iff.mpr (g.2.1 huv), by simp [g.2.2]⟩⟩
      left_inv := fun f ↦ Subtype.ext (funext fun x ↦ by simp)
      right_inv := fun g ↦ Subtype.ext (funext fun x ↦ by simp) }

/-- On finite vertex types, `homCount G H` decomposes as the sum of `pinnedHomCount G v H w` over
all target vertices `w : W`. -/
theorem homCount_eq_sum_pinnedHomCount {U W : Type*} [Finite U] [Fintype W] (G : SimpleGraph U)
    (v : U) (H : Digraph W) : homCount G H = ∑ w : W, pinnedHomCount G v H w := by
  classical
  have := Fintype.ofFinite U
  rw [homCount_def]
  have e : {f : U → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f} ≃
      Σ w : W, {f : U → W // PaperLib.SimpleGraph.IsRelHom G H.Adj f ∧ f v = w} :=
    { toFun := fun f ↦ ⟨f.1 v, f.1, f.2, rfl⟩, invFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _, _, h⟩ ↦ by subst h; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [pinnedHomCount_def, Nat.card_eq_fintype_card]

end HomCounts

/-! ### Leontovich Target Graphs -/

section Leontovich

/-- A target digraph `H` is Leontovich at `n` if some `n`-vertex tree admits strictly fewer
`H`-homomorphisms than the `n`-vertex path `SimpleGraph.pathGraph n`. -/
def IsLeontovichAt {W : Type*} (H : Digraph W) (n : ℕ) : Prop :=
  ∃ T : SimpleGraph (Fin n), T.IsTree ∧ homCount T H < homCount (SimpleGraph.pathGraph n) H

/-- Definitional unfolding of `IsLeontovichAt`. -/
theorem isLeontovichAt_def {W : Type*} (H : Digraph W) (n : ℕ) :
    IsLeontovichAt H n =
      (∃ T : SimpleGraph (Fin n),
        T.IsTree ∧ homCount T H < homCount (SimpleGraph.pathGraph n) H) := by rfl

/-- Characterization of `IsLeontovichAt`. -/
theorem isLeontovichAt_iff {W : Type*} {H : Digraph W} {n : ℕ} :
    IsLeontovichAt H n ↔
      ∃ T : SimpleGraph (Fin n),
        T.IsTree ∧ homCount T H < homCount (SimpleGraph.pathGraph n) H := by rfl

/-- Bridge between `IsLeontovichAt H n` and trees on any finite vertex type `U` of cardinality
`n`. -/
theorem isLeontovichAt_iff_exists_type {U W : Type*} [Fintype U] {H : Digraph W} {n : ℕ}
    (hc : Fintype.card U = n) :
    IsLeontovichAt H n ↔
      ∃ T : SimpleGraph U, T.IsTree ∧ homCount T H < homCount (SimpleGraph.pathGraph n) H := by
  constructor
  · rintro ⟨T, hT, hlt⟩
    let e : T.comap (Fintype.equivFinOfCardEq hc) ≃g T :=
      SimpleGraph.Iso.comap (Fintype.equivFinOfCardEq hc) T
    exact ⟨T.comap (Fintype.equivFinOfCardEq hc), e.isTree_iff.mpr hT,
      (homCount_congr_left e).symm ▸ hlt⟩
  · rintro ⟨T, hT, hlt⟩
    let e := T.overFinIso hc
    exact ⟨T.overFin hc, e.isTree_iff.mp hT, (homCount_congr_left e).symm ▸ hlt⟩

/-- A target digraph `H` is strongly Leontovich if it is Leontovich at all sufficiently large
`n`. -/
def StronglyLeontovich {W : Type*} (H : Digraph W) : Prop :=
  ∀ᶠ n in Filter.atTop, IsLeontovichAt H n

/-- Definitional unfolding of `StronglyLeontovich`. -/
theorem stronglyLeontovich_def {W : Type*} (H : Digraph W) :
    StronglyLeontovich H = ∀ᶠ n in Filter.atTop, IsLeontovichAt H n := by rfl

/-- Eventual-threshold characterization of `StronglyLeontovich`. -/
theorem stronglyLeontovich_iff {W : Type*} {H : Digraph W} :
    StronglyLeontovich H ↔ ∃ N : ℕ, ∀ n ≥ N, IsLeontovichAt H n :=
  Filter.eventually_atTop

end Leontovich

/-! ### Spherically Symmetric Target Trees $T(x, y, z)$ and $\widehat{T}(x, y, z)$ -/

section TxyzTarget

/-- Level-wise branching degree sequence `(x, y, z, 0, 0, ...)` for the depth-3 spherically
symmetric tree $T(x, y, z)$. -/
def TxyzDeg (x y z : ℕ) : ℕ → ℕ :=
  fun d ↦ if d = 0 then x else if d = 1 then y else if d = 2 then z else 0

/-- Definitional unfolding of `TxyzDeg`. -/
theorem TxyzDeg_def (x y z : ℕ) :
    TxyzDeg x y z = fun d ↦ if d = 0 then x else if d = 1 then y else if d = 2 then z else 0 := by
  rfl

/-- At depth `0`, `TxyzDeg x y z` equals `x`. -/
@[simp] theorem TxyzDeg_zero (x y z : ℕ) : TxyzDeg x y z 0 = x := by rfl

/-- At depth `1`, `TxyzDeg x y z` equals `y`. -/
@[simp] theorem TxyzDeg_one (x y z : ℕ) : TxyzDeg x y z 1 = y := by rfl

/-- At depth `2`, `TxyzDeg x y z` equals `z`. -/
@[simp] theorem TxyzDeg_two (x y z : ℕ) : TxyzDeg x y z 2 = z := by rfl

/-- At any depth `d ≥ 3`, `TxyzDeg x y z` vanishes. -/
@[simp]
theorem TxyzDeg_of_three_le {x y z d : ℕ} (hd : 3 ≤ d) : TxyzDeg x y z d = 0 := by
  have h0 : d ≠ 0 := by omega
  have h1 : d ≠ 1 := by omega
  have h2 : d ≠ 2 := by omega
  simp [TxyzDeg, h0, h1, h2]

/-- Vertex type of the spherically symmetric tree $T(x, y, z)$. -/
abbrev TxyzVertex (x y z : ℕ) :=
  SimpleGraph.SphericallySymmetricVertex (TxyzDeg x y z)

/-- Root vertex of `Txyz x y z`. -/
def txyzRoot (x y z : ℕ) : TxyzVertex x y z :=
  SimpleGraph.SphericallySymmetricVertex.root (TxyzDeg x y z)

/-- Definitional unfolding of `txyzRoot`. -/
theorem txyzRoot_def (x y z : ℕ) :
    txyzRoot x y z = SimpleGraph.SphericallySymmetricVertex.root (TxyzDeg x y z) := by rfl

/-- The underlying path list of `txyzRoot x y z` is `[]`. -/
@[simp]
theorem txyzRoot_val (x y z : ℕ) : (txyzRoot x y z).1 = [] := by simp [txyzRoot]

/-- Characterization of `txyzRoot x y z` by its empty path list. -/
theorem eq_txyzRoot_iff {x y z : ℕ} {v : TxyzVertex x y z} :
    v = txyzRoot x y z ↔ v.1 = [] := by
  rw [Subtype.ext_iff, txyzRoot_val]

/-- The spherically symmetric rooted tree $T(x, y, z)$ where the root has `x` children, each
child has `y` children, and each grandchild has `z` children. -/
def Txyz (x y z : ℕ) : SimpleGraph (TxyzVertex x y z) :=
  SimpleGraph.sphericallySymmetricTree (TxyzDeg x y z)

/-- Definitional unfolding of `Txyz`. -/
theorem Txyz_def (x y z : ℕ) :
    Txyz x y z = SimpleGraph.sphericallySymmetricTree (TxyzDeg x y z) := by rfl

/-- Adjacency characterization of `Txyz x y z`. -/
theorem Txyz_adj {x y z : ℕ} {u v : TxyzVertex x y z} :
    (Txyz x y z).Adj u v ↔
      (∃ (k : ℕ) (hk : k < TxyzDeg x y z u.1.length), v = u.snoc k hk) ∨
        (∃ (k : ℕ) (hk : k < TxyzDeg x y z v.1.length), u = v.snoc k hk) :=
  SimpleGraph.sphericallySymmetricTree_adj

/-- The graph `Txyz x y z` is a tree. -/
theorem isTree_Txyz (x y z : ℕ) : (Txyz x y z).IsTree :=
  SimpleGraph.isTree_sphericallySymmetricTree (TxyzDeg x y z)

/-- Every vertex of `Txyz x y z` has path length strictly less than `4`. -/
theorem txyzVertex_length_lt_four {x y z : ℕ} (v : TxyzVertex x y z) : v.1.length < 4 := by
  by_contra h
  have hv := v.2 3 (by omega)
  simp at hv

/-- Depth of a vertex in `Txyz x y z` as an element of `Fin 4`. -/
def txyzDepth {x y z : ℕ} (v : TxyzVertex x y z) : Fin 4 :=
  ⟨v.1.length, txyzVertex_length_lt_four v⟩

/-- Definitional unfolding of `txyzDepth`. -/
theorem txyzDepth_def {x y z : ℕ} (v : TxyzVertex x y z) :
    txyzDepth v = ⟨v.1.length, txyzVertex_length_lt_four v⟩ := by rfl

/-- The underlying natural number value of `txyzDepth v` is `v.1.length`. -/
@[simp]
theorem txyzDepth_val {x y z : ℕ} (v : TxyzVertex x y z) : (txyzDepth v).1 = v.1.length := by rfl

/-- `txyzRoot x y z` has depth `0`. -/
@[simp]
theorem txyzDepth_txyzRoot (x y z : ℕ) : txyzDepth (txyzRoot x y z) = 0 := by ext; simp

/-- `SphericallySymmetricVertex.root (TxyzDeg x y z)` has depth `0`. -/
@[simp]
theorem txyzDepth_root (x y z : ℕ) :
    txyzDepth (SimpleGraph.SphericallySymmetricVertex.root (TxyzDeg x y z)) = 0 := by ext; simp

private def txyzToSum {x y z : ℕ} :
    TxyzVertex x y z → Unit ⊕ Fin x ⊕ (Fin x × Fin y) ⊕ (Fin x × Fin y × Fin z)
  | ⟨[], _⟩ => Sum.inl ()
  | ⟨[a], hv⟩ => Sum.inr (Sum.inl ⟨a, by simpa using hv 0 (by simp)⟩)
  | ⟨[a, b], hv⟩ =>
    Sum.inr (Sum.inr (Sum.inl
      (⟨a, by simpa using hv 0 (by simp)⟩, ⟨b, by simpa using hv 1 (by simp)⟩)))
  | ⟨[a, b, c], hv⟩ =>
    Sum.inr (Sum.inr (Sum.inr
      (⟨a, by simpa using hv 0 (by simp)⟩,
       ⟨b, by simpa using hv 1 (by simp)⟩,
       ⟨c, by simpa using hv 2 (by simp)⟩)))
  | ⟨_ :: _ :: _ :: _ :: _, hv⟩ => False.elim (by have h := hv 3 (by simp); simp at h)

private def sumToTxyz {x y z : ℕ} :
    Unit ⊕ Fin x ⊕ (Fin x × Fin y) ⊕ (Fin x × Fin y × Fin z) → TxyzVertex x y z
  | Sum.inl () => txyzRoot x y z
  | Sum.inr (Sum.inl a) =>
    ⟨[a.1], fun i hi ↦ by
      obtain rfl : i = 0 := by simp at hi; omega
      simp⟩
  | Sum.inr (Sum.inr (Sum.inl (a, b))) =>
    ⟨[a.1, b.1], fun i hi ↦ by
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · obtain rfl : i = 1 := by simp at hi; omega
        simp⟩
  | Sum.inr (Sum.inr (Sum.inr (a, b, c))) =>
    ⟨[a.1, b.1, c.1], fun i hi ↦ by
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · rcases eq_or_ne i 1 with rfl | hi1
        · simp
        · obtain rfl : i = 2 := by simp at hi; omega
          simp⟩

/-- Explicit bijection between `TxyzVertex x y z` and the 4-level disjoint sum
`Unit ⊕ Fin x ⊕ (Fin x × Fin y) ⊕ (Fin x × Fin y × Fin z)`. -/
def txyzVertexEquiv (x y z : ℕ) :
    TxyzVertex x y z ≃ Unit ⊕ Fin x ⊕ (Fin x × Fin y) ⊕ (Fin x × Fin y × Fin z) where
  toFun := txyzToSum
  invFun := sumToTxyz
  left_inv := fun ⟨l, hv⟩ ↦ by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
    · exact Subtype.ext (by simp [txyzToSum, sumToTxyz])
    · rfl
    · rfl
    · rfl
    · exfalso; have h := hv 3 (by simp); simp at h
  right_inv s := by
    rcases s with ⟨⟩ | a | ⟨a, b⟩ | ⟨a, b, c⟩
    · have hr : txyzRoot x y z = ⟨[], fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩ :=
        Subtype.ext (txyzRoot_val x y z)
      simp [sumToTxyz, hr, txyzToSum]
    · rfl
    · rfl
    · rfl

/-- Image of `txyzRoot x y z` under `txyzVertexEquiv`. -/
@[simp]
theorem txyzVertexEquiv_txyzRoot (x y z : ℕ) :
    txyzVertexEquiv x y z (txyzRoot x y z) = Sum.inl () := by
  have hr : txyzRoot x y z = ⟨[], fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩ :=
    Subtype.ext (txyzRoot_val x y z)
  rw [hr]; rfl

/-- Image of `SphericallySymmetricVertex.root (TxyzDeg x y z)` under `txyzVertexEquiv`. -/
@[simp]
theorem txyzVertexEquiv_root (x y z : ℕ) :
    txyzVertexEquiv x y z (SimpleGraph.SphericallySymmetricVertex.root (TxyzDeg x y z)) =
      Sum.inl () := by
  rw [← txyzRoot_def, txyzVertexEquiv_txyzRoot]

/-- Image of a length-1 vertex under `txyzVertexEquiv`. -/
@[simp]
theorem txyzVertexEquiv_mk_singleton {x y z : ℕ} (a : ℕ) (h) :
    txyzVertexEquiv x y z ⟨[a], h⟩ = Sum.inr (Sum.inl ⟨a, by simpa using h 0 (by simp)⟩) := by rfl

/-- Image of a length-2 vertex under `txyzVertexEquiv`. -/
@[simp]
theorem txyzVertexEquiv_mk_pair {x y z : ℕ} (a b : ℕ) (h) :
    txyzVertexEquiv x y z ⟨[a, b], h⟩ =
      Sum.inr (Sum.inr (Sum.inl
        (⟨a, by simpa using h 0 (by simp)⟩, ⟨b, by simpa using h 1 (by simp)⟩))) := by rfl

/-- Image of a length-3 vertex under `txyzVertexEquiv`. -/
@[simp]
theorem txyzVertexEquiv_mk_triple {x y z : ℕ} (a b c : ℕ) (h) :
    txyzVertexEquiv x y z ⟨[a, b, c], h⟩ =
      Sum.inr (Sum.inr (Sum.inr
        (⟨a, by simpa using h 0 (by simp)⟩,
         ⟨b, by simpa using h 1 (by simp)⟩,
         ⟨c, by simpa using h 2 (by simp)⟩))) := by rfl

/-- Image of `Sum.inl u` under `(txyzVertexEquiv x y z).symm`. -/
@[simp]
theorem txyzVertexEquiv_symm_inl (x y z : ℕ) (u : Unit) :
    (txyzVertexEquiv x y z).symm (Sum.inl u) = txyzRoot x y z := by cases u; rfl

/-- Underlying list of `(txyzVertexEquiv x y z).symm (Sum.inr (Sum.inl a))`. -/
@[simp]
theorem val_txyzVertexEquiv_symm_inr_inl {x y z : ℕ} (a : Fin x) :
    ((txyzVertexEquiv x y z).symm (Sum.inr (Sum.inl a))).1 = [a.1] := by rfl

/-- Underlying list of `(txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inl p)))`. -/
@[simp]
theorem val_txyzVertexEquiv_symm_inr_inr_inl {x y z : ℕ} (p : Fin x × Fin y) :
    ((txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inl p)))).1 = [p.1.1, p.2.1] := by
  rcases p with ⟨a, b⟩; rfl

/-- Underlying list of `(txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inr q)))`. -/
@[simp]
theorem val_txyzVertexEquiv_symm_inr_inr_inr {x y z : ℕ} (q : Fin x × Fin y × Fin z) :
    ((txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inr q)))).1 =
      [q.1.1, q.2.1.1, q.2.2.1] := by
  rcases q with ⟨a, b, c⟩; rfl

/-- Level-0 summand under `(txyzVertexEquiv x y z).symm` has depth `0`. -/
theorem txyzDepth_symm_inl {x y z : ℕ} (u : Unit) :
    txyzDepth ((txyzVertexEquiv x y z).symm (Sum.inl u)) = 0 := by simp

/-- Level-1 summand under `(txyzVertexEquiv x y z).symm` has depth `1`. -/
@[simp]
theorem txyzDepth_symm_inr_inl {x y z : ℕ} (a : Fin x) :
    txyzDepth ((txyzVertexEquiv x y z).symm (Sum.inr (Sum.inl a))) = 1 := by ext; simp

/-- Level-2 summand under `(txyzVertexEquiv x y z).symm` has depth `2`. -/
@[simp]
theorem txyzDepth_symm_inr_inr_inl {x y z : ℕ} (p : Fin x × Fin y) :
    txyzDepth ((txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inl p)))) = 2 := by ext; simp

/-- Level-3 summand under `(txyzVertexEquiv x y z).symm` has depth `3`. -/
@[simp]
theorem txyzDepth_symm_inr_inr_inr {x y z : ℕ} (q : Fin x × Fin y × Fin z) :
    txyzDepth ((txyzVertexEquiv x y z).symm (Sum.inr (Sum.inr (Sum.inr q)))) = 3 := by ext; simp

/-- Scoped `Fintype` instance on `TxyzVertex x y z` via `txyzVertexEquiv`. -/
scoped instance instFintypeTxyzVertex (x y z : ℕ) : Fintype (TxyzVertex x y z) :=
  Fintype.ofEquiv _ (txyzVertexEquiv x y z).symm

/-- `TxyzVertex x y z` is finite. -/
theorem finite_txyzVertex (x y z : ℕ) : Finite (TxyzVertex x y z) :=
  Finite.of_equiv _ (txyzVertexEquiv x y z).symm

/-- Exact vertex count `1 + x + x * y + x * y * z` of `Txyz x y z`. -/
theorem natCard_txyzVertex (x y z : ℕ) :
    Nat.card (TxyzVertex x y z) = 1 + x + x * y + x * y * z := by
  rw [Nat.card_congr (txyzVertexEquiv x y z), Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The digraph $\widehat{T}(x, y, z)$ obtained from $T(x, y, z)$ by adding a self-loop at the
root. -/
def TxyzHat (x y z : ℕ) : Digraph (TxyzVertex x y z) where
  Adj u v := (Txyz x y z).Adj u v ∨ (u = txyzRoot x y z ∧ v = txyzRoot x y z)

/-- Definitional unfolding of `TxyzHat`. -/
theorem TxyzHat_def (x y z : ℕ) :
    TxyzHat x y z =
      ⟨fun u v ↦ (Txyz x y z).Adj u v ∨ (u = txyzRoot x y z ∧ v = txyzRoot x y z)⟩ := by rfl

/-- Adjacency characterization of `TxyzHat x y z`. -/
@[simp]
theorem TxyzHat_adj_iff {x y z : ℕ} {u v : TxyzVertex x y z} :
    (TxyzHat x y z).Adj u v ↔
      (Txyz x y z).Adj u v ∨ (u = txyzRoot x y z ∧ v = txyzRoot x y z) := by rfl

/-- `TxyzHat x y z` is a symmetric digraph. -/
theorem isSymmetric_TxyzHat (x y z : ℕ) : (TxyzHat x y z).IsSymmetric := by
  rintro u v (huv | ⟨hu, hv⟩)
  · exact Or.inl huv.symm
  · exact Or.inr ⟨hv, hu⟩

/-- The root is the unique vertex with a self-loop in `TxyzHat x y z`. -/
theorem TxyzHat_adj_self_iff {x y z : ℕ} {u : TxyzVertex x y z} :
    (TxyzHat x y z).Adj u u ↔ u = txyzRoot x y z := by simp

/-- Two disjoint copies of `Txyz x y z` joined by an edge between their roots. -/
def doubleTxyz (x y z : ℕ) : SimpleGraph (Bool × TxyzVertex x y z) where
  Adj p q :=
    (p.1 = q.1 ∧ (Txyz x y z).Adj p.2 q.2) ∨
      (p.1 ≠ q.1 ∧ p.2 = txyzRoot x y z ∧ q.2 = txyzRoot x y z)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hb, hadj⟩ | ⟨hb, hp, hq⟩
    · exact Or.inl ⟨hb.symm, hadj.symm⟩
    · exact Or.inr ⟨hb.symm, hq, hp⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨_, hadj⟩ | ⟨hb, _, _⟩
    · exact (Txyz x y z).loopless.irrefl p.2 hadj
    · exact hb rfl⟩

/-- Definitional unfolding of `doubleTxyz`. -/
theorem doubleTxyz_def (x y z : ℕ) :
    (doubleTxyz x y z).Adj = fun p q ↦
      (p.1 = q.1 ∧ (Txyz x y z).Adj p.2 q.2) ∨
        (p.1 ≠ q.1 ∧ p.2 = txyzRoot x y z ∧ q.2 = txyzRoot x y z) := by rfl

/-- Adjacency characterization of `doubleTxyz x y z`. -/
@[simp]
theorem doubleTxyz_adj_iff {x y z : ℕ} {p q : Bool × TxyzVertex x y z} :
    (doubleTxyz x y z).Adj p q ↔
      (p.1 = q.1 ∧ (Txyz x y z).Adj p.2 q.2) ∨
        (p.1 ≠ q.1 ∧ p.2 = txyzRoot x y z ∧ q.2 = txyzRoot x y z) := by rfl

private lemma mem_edgeSet_map_snd {x y z : ℕ} {b : Bool} {e : Sym2 (Bool × TxyzVertex x y z)}
    (he : e ∈ (doubleTxyz x y z).edgeSet) (hb : Sym2.map Prod.fst e = s(b, b)) :
    Sym2.map Prod.snd e ∈ (Txyz x y z).edgeSet := by
  induction e using Sym2.ind with
  | _ p q =>
    rcases p with ⟨b₁, u₁⟩; rcases q with ⟨b₂, u₂⟩
    have hb_eq : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> cases b <;> simp at hb <;> rfl
    rw [mem_edgeSet, doubleTxyz_adj_iff] at he
    rcases he with ⟨_, hadj⟩ | ⟨hne, _, _⟩
    · simpa [mem_edgeSet] using hadj
    · exact False.elim (hne hb_eq)

private def doubleTxyzEdgeEquiv (x y z : ℕ) :
    (Bool × (Txyz x y z).edgeSet) ⊕ Unit ≃ (doubleTxyz x y z).edgeSet where
  toFun
    | .inl (b, ⟨e, he⟩) =>
      ⟨Sym2.map (Prod.mk b) e, by
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeSet] at he
          simp [mem_edgeSet, he]⟩
    | .inr () =>
      ⟨s((false, txyzRoot x y z), (true, txyzRoot x y z)), by
        rw [mem_edgeSet, doubleTxyz_adj_iff]
        exact Or.inr ⟨Bool.noConfusion, rfl, rfl⟩⟩
  invFun E :=
    if h0 : Sym2.map Prod.fst E.1 = s(false, false) then
      .inl (false, ⟨Sym2.map Prod.snd E.1, mem_edgeSet_map_snd E.2 h0⟩)
    else if h1 : Sym2.map Prod.fst E.1 = s(true, true) then
      .inl (true, ⟨Sym2.map Prod.snd E.1, mem_edgeSet_map_snd E.2 h1⟩)
    else .inr ()
  left_inv
    | .inl (false, ⟨e, _⟩) => by induction e using Sym2.ind with | _ u v => simp
    | .inl (true, ⟨e, _⟩) => by induction e using Sym2.ind with | _ u v => simp
    | .inr () => by simp
  right_inv := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ p q =>
      rcases p with ⟨b₁, u₁⟩; rcases q with ⟨b₂, u₂⟩
      rw [mem_edgeSet, doubleTxyz_adj_iff] at he
      dsimp only at he
      rcases he with ⟨rfl, _⟩ | ⟨hne, rfl, rfl⟩
      · cases b₁ <;> simp
      · cases b₁ <;> cases b₂
        · exact False.elim (hne rfl)
        · simp
        · simp [Sym2.eq_swap]
        · exact False.elim (hne rfl)

/-- Joining two copies of `Txyz x y z` by an edge between their roots yields a tree. -/
theorem isTree_doubleTxyz (x y z : ℕ) : (doubleTxyz x y z).IsTree := by
  have : Finite (TxyzVertex x y z) := finite_txyzVertex x y z
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hT := SimpleGraph.isTree_iff_connected_and_card.mp (isTree_Txyz x y z)
  refine ⟨?_, ?_⟩
  · have : Nonempty (Bool × TxyzVertex x y z) := ⟨(false, txyzRoot x y z)⟩
    refine Connected.mk fun p q ↦ ?_
    have hreach : ∀ r : Bool × TxyzVertex x y z,
        (doubleTxyz x y z).Reachable r (false, txyzRoot x y z) := by
      rintro ⟨b, u⟩
      let hom : Txyz x y z →g doubleTxyz x y z := ⟨Prod.mk b, fun h ↦ Or.inl ⟨rfl, h⟩⟩
      obtain ⟨w⟩ := hT.1 u (txyzRoot x y z)
      have hw : (doubleTxyz x y z).Reachable (b, u) (b, txyzRoot x y z) := ⟨w.map hom⟩
      cases b
      · exact hw
      · exact hw.trans (Adj.reachable (Or.inr ⟨Bool.noConfusion, rfl, rfl⟩))
    exact (hreach p).trans (hreach q).symm
  · rw [← Nat.card_congr (doubleTxyzEdgeEquiv x y z), Nat.card_sum, Nat.card_prod,
      Nat.card_prod]
    have hb : Nat.card Bool = 2 := by simp
    have hu : Nat.card Unit = 1 := by simp
    rw [hb, hu]
    omega

end TxyzTarget

end Papers.arxiv_2510_18770
