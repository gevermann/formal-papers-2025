module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Finite Multigraphs, Treewidth, and Model Tetrahedron Combinatorics

This module formalizes Section 2.1 (`prelims.tex`) and the model-simplex and
orbit-quotient foundations of Section 2.2 (`prelims.tex`) of Kristóf Huszár and
Clément Maria, *On Sparse Representations of 3-Manifolds* (`arXiv:2512.05779v2`), under standard
Lean axioms:

1. **Finite multigraphs and treewidth (`Combinatorics.Multigraph`)**: reuses the canonical
   `Combinatorics.Multigraph` carrier from `PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic`
   and adds $k$-regularity (`Multigraph.IsRegular`), multigraph tree decompositions, and
   `Multigraph.treewidth_eq_toSimpleGraph`.
2. **Model tetrahedron combinatorics (`ModelEdge`, `DirectedModelEdge`, `TetFlag`)**: $6$ model
   edges, $12$ directed model edges, `modelEdgeToDirected`, `rightHandOutFace` and
   `rightHandInFace` under orientation-reversing permutations (`sign = -1`), cyclic 3-step face
   identities, and $12$ flags `TetFlag`.
3. **Involution orbit quotients and permutation orbit graphs (`OrbitQuot`, `permOrbitGraph`)**:
   2-element orbit quotients (`2 * card = card`), `permOrbitGraph` components of size
   `Function.minimalPeriod`, and decidable finite-orbit component equivalences.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

/-- Decidable equality on connected components of a finite decidable simple graph. -/
scoped instance instDecidableEqConnectedComponent {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableEq G.ConnectedComponent :=
  fun a b ↦ ConnectedComponent.recOn a
    (fun u ↦ ConnectedComponent.recOn b
      (fun v ↦ decidable_of_iff (G.Reachable u v) ConnectedComponent.eq.symm)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _))
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)

/-! ### 1. Finite Multigraphs and Treewidth -/

/-- Alias for the canonical `Combinatorics.Multigraph` carrier from `PaperLib`. -/
abbrev Multigraph := Combinatorics.Multigraph

namespace Multigraph
variable {V E : Type*} (G : Combinatorics.Multigraph V E)

/-- A finite-edge multigraph is $k$-regular if every vertex has degree $k$. -/
def IsRegular [Fintype E] (k : ℕ) : Prop := ∀ v : V, G.vertexDegree v = k
lemma isRegular_def [Fintype E] (k : ℕ) :
    IsRegular G k = ∀ v : V, G.vertexDegree v = k := by unfold IsRegular; rfl
@[simp, grind =] lemma isRegular_iff [Fintype E] {k : ℕ} :
    IsRegular G k ↔ ∀ v : V, G.vertexDegree v = k := by rw [isRegular_def]

/-- `(Tree, B)` is a tree decomposition of a multigraph `G`. -/
def IsTreeDecomposition {I : Type*} (Tree : SimpleGraph I) (B : I → Set V) : Prop :=
  Tree.IsTree ∧ (⋃ i, B i) = Set.univ ∧ (∀ e : E, ∃ i : I, ∀ v ∈ G.ends e, v ∈ B i) ∧
    (∀ v : V, (Tree.induce {i : I | v ∈ B i}).Preconnected)
lemma isTreeDecomposition_def {I : Type*} (Tree : SimpleGraph I) (B : I → Set V) :
    IsTreeDecomposition G Tree B =
      (Tree.IsTree ∧ (⋃ i, B i) = Set.univ ∧ (∀ e : E, ∃ i : I, ∀ v ∈ G.ends e, v ∈ B i) ∧
        (∀ v : V, (Tree.induce {i : I | v ∈ B i}).Preconnected)) := by
  unfold IsTreeDecomposition; rfl
@[simp, grind =] lemma isTreeDecomposition_iff {I : Type*} {Tree : SimpleGraph I} {B : I → Set V} :
    IsTreeDecomposition G Tree B ↔
      Tree.IsTree ∧ (⋃ i, B i) = Set.univ ∧ (∀ e : E, ∃ i : I, ∀ v ∈ G.ends e, v ∈ B i) ∧
        (∀ v : V, (Tree.induce {i : I | v ∈ B i}).Preconnected) := by rw [isTreeDecomposition_def]

/-- `(Tree, B)` is a tree decomposition of `G` iff it is one of `G.toSimpleGraph`. -/
theorem isTreeDecomposition_iff_toSimpleGraph {I : Type*} {Tree : SimpleGraph I} {B : I → Set V} :
    IsTreeDecomposition G Tree B ↔ G.toSimpleGraph.IsTreeDecomposition Tree B := by
  rw [isTreeDecomposition_iff, SimpleGraph.isTreeDecomposition_iff]
  refine ⟨fun ⟨ht, hc, he, hs⟩ ↦ ⟨ht, hc, fun u v hadj ↦ ?_, hs⟩,
    fun ⟨ht, hc, he, hs⟩ ↦ ⟨ht, hc, fun e ↦ ?_, hs⟩⟩
  · rcases G.adj_iff.mp (G.toSimpleGraph_adj.mp hadj) with ⟨_, e, h⟩
    obtain ⟨i, hi⟩ := he e; rw [h] at hi
    exact ⟨i, hi u (Sym2.mem_mk_left u v), hi v (Sym2.mem_mk_right u v)⟩
  · have hex : ∃ u v : V, G.ends e = s(u, v) := by
      cases G.ends e using Sym2.ind; exact ⟨_, _, rfl⟩
    rcases hex with ⟨u, v, h⟩; rw [h]
    by_cases huv : u = v
    · subst huv; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ u)
      exact ⟨i, fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ hi) (· ▸ hi)⟩
    · obtain ⟨i, hu, hv⟩ := he (G.toSimpleGraph_adj.mpr (G.adj_iff.mpr ⟨huv, e, h⟩))
      exact ⟨i, fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ hu) (· ▸ hv)⟩

/-- `(Tree, B)` is a tree decomposition of `G` of width at most `k`. -/
def IsTreeDecompositionOfWidthLe {I : Type*} (Tree : SimpleGraph I) (B : I → Set V)
    (k : ℕ) : Prop :=
  IsTreeDecomposition G Tree B ∧ ∀ i : I, (B i).Finite ∧ (B i).ncard ≤ k + 1
lemma isTreeDecompositionOfWidthLe_def {I : Type*} (Tree : SimpleGraph I) (B : I → Set V)
    (k : ℕ) : IsTreeDecompositionOfWidthLe G Tree B k =
      (IsTreeDecomposition G Tree B ∧ ∀ i : I, (B i).Finite ∧ (B i).ncard ≤ k + 1) := by
  unfold IsTreeDecompositionOfWidthLe; rfl
@[simp, grind =] lemma isTreeDecompositionOfWidthLe_iff {I : Type*} {Tree : SimpleGraph I}
    {B : I → Set V} {k : ℕ} : IsTreeDecompositionOfWidthLe G Tree B k ↔
      IsTreeDecomposition G Tree B ∧ ∀ i : I, (B i).Finite ∧ (B i).ncard ≤ k + 1 := by
  rw [isTreeDecompositionOfWidthLe_def]

theorem isTreeDecompositionOfWidthLe_iff_toSimpleGraph {I : Type*} {Tree : SimpleGraph I}
    {B : I → Set V} {k : ℕ} : IsTreeDecompositionOfWidthLe G Tree B k ↔
      G.toSimpleGraph.IsTreeDecompositionOfWidthLe Tree B k := by
  rw [isTreeDecompositionOfWidthLe_iff, SimpleGraph.isTreeDecompositionOfWidthLe_iff,
    isTreeDecomposition_iff_toSimpleGraph]

/-- `G` has treewidth at most `k` if it admits a width-`≤ k` tree decomposition on `Fin n`. -/
def HasTreewidthLe (k : ℕ) : Prop :=
  ∃ (n : ℕ) (Tree : SimpleGraph (Fin n)) (B : Fin n → Set V),
    IsTreeDecompositionOfWidthLe G Tree B k
lemma hasTreewidthLe_def (k : ℕ) : HasTreewidthLe G k =
    ∃ (n : ℕ) (Tree : SimpleGraph (Fin n)) (B : Fin n → Set V),
      IsTreeDecompositionOfWidthLe G Tree B k := by unfold HasTreewidthLe; rfl
@[simp, grind =] lemma hasTreewidthLe_iff {k : ℕ} : HasTreewidthLe G k ↔
    ∃ (n : ℕ) (Tree : SimpleGraph (Fin n)) (B : Fin n → Set V),
      IsTreeDecompositionOfWidthLe G Tree B k := by rw [hasTreewidthLe_def]
theorem hasTreewidthLe_iff_toSimpleGraph {k : ℕ} :
    HasTreewidthLe G k ↔ G.toSimpleGraph.HasTreewidthLe k := by
  simp_rw [hasTreewidthLe_iff, SimpleGraph.hasTreewidthLe_iff,
    isTreeDecompositionOfWidthLe_iff_toSimpleGraph]

/-- Treewidth $\mathrm{tw}(G)$ of a finite-vertex multigraph `G`. -/
@[nolint unusedArguments] noncomputable def treewidth [Finite V]
    (G : Combinatorics.Multigraph V E) : ℕ :=
  sInf {k : ℕ | HasTreewidthLe G k}
@[nolint unusedArguments] lemma treewidth_def [Finite V] :
    treewidth G = sInf {k : ℕ | HasTreewidthLe G k} := by unfold treewidth; rfl
@[simp]
theorem treewidth_eq_toSimpleGraph [Finite V] : treewidth G = G.toSimpleGraph.treewidth := by
  rw [treewidth_def, SimpleGraph.treewidth_def]
  congr 1; ext k; exact hasTreewidthLe_iff_toSimpleGraph G
theorem treewidth_le_iff [Finite V] {k : ℕ} : treewidth G ≤ k ↔ HasTreewidthLe G k := by
  rw [treewidth_eq_toSimpleGraph, SimpleGraph.treewidth_le_iff,
    hasTreewidthLe_iff_toSimpleGraph]

end Multigraph

/-! ### 2. Model Tetrahedron Combinatorics -/

/-- A model edge of an abstract tetrahedron on `Fin 4` is a 2-element subset of `Fin 4`. -/
abbrev ModelEdge : Type := {e : Finset (Fin 4) // e.card = 2}
/-- An abstract tetrahedron has $6$ model edges. -/
theorem card_modelEdge : Fintype.card ModelEdge = 6 := by decide

/-- A directed model edge `(src, dst)` (`src ≠ dst`) of an abstract tetrahedron on `Fin 4`. -/
@[ext]
structure DirectedModelEdge : Type where
  /-- Source vertex in `Fin 4`. -/
  src : Fin 4
  /-- Destination vertex in `Fin 4`. -/
  dst : Fin 4
  /-- Source and destination vertices are distinct. -/
  src_ne_dst : src ≠ dst

namespace DirectedModelEdge
instance instDecidableEq : DecidableEq DirectedModelEdge :=
  fun a b ↦ decidable_of_iff (a.src = b.src ∧ a.dst = b.dst)
    ⟨fun ⟨h1, h2⟩ ↦ DirectedModelEdge.ext h1 h2, fun h ↦ ⟨congrArg src h, congrArg dst h⟩⟩
/-- Equivalence `DirectedModelEdge ≃ {p : Fin 4 × Fin 4 // p.1 ≠ p.2}`. -/
@[expose] def equivPair : DirectedModelEdge ≃ {p : Fin 4 × Fin 4 // p.1 ≠ p.2} :=
  ⟨fun d ↦ ⟨(d.1, d.2), d.3⟩, fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instFintype : Fintype DirectedModelEdge := Fintype.ofEquiv _ equivPair.symm
@[simp] theorem card : Fintype.card DirectedModelEdge = 12 := by decide

/-- Reversal `(u, v) ↦ (v, u)` of a directed model edge. -/
@[expose] def rev (d : DirectedModelEdge) : DirectedModelEdge := ⟨d.dst, d.src, d.src_ne_dst.symm⟩
@[simp] theorem rev_rev (d : DirectedModelEdge) : d.rev.rev = d := rfl
theorem rev_ne (d : DirectedModelEdge) : d.rev ≠ d := fun h ↦ d.src_ne_dst (congrArg dst h)
@[simp] lemma src_rev (d : DirectedModelEdge) : d.rev.src = d.dst := rfl
@[simp] lemma dst_rev (d : DirectedModelEdge) : d.rev.dst = d.src := rfl

/-- Underlying undirected model edge `{src, dst}` of a directed model edge. -/
@[expose] def toModelEdge (d : DirectedModelEdge) : ModelEdge :=
  ⟨{d.src, d.dst}, Finset.card_pair d.src_ne_dst⟩
@[simp] theorem mem_toModelEdge_iff (d : DirectedModelEdge) (x : Fin 4) :
    x ∈ d.toModelEdge.1 ↔ x = d.src ∨ x = d.dst := by simp [toModelEdge]
@[simp] theorem toModelEdge_rev (d : DirectedModelEdge) : d.rev.toModelEdge = d.toModelEdge := by
  revert d; decide
theorem toModelEdge_eq_iff {d₁ d₂ : DirectedModelEdge} :
    d₁.toModelEdge = d₂.toModelEdge ↔ d₁ = d₂ ∨ d₁ = d₂.rev := by revert d₁ d₂; decide

/-- Image of a directed model edge under `π : Equiv.Perm (Fin 4)`. -/
@[expose] def mapPerm (π : Equiv.Perm (Fin 4)) (d : DirectedModelEdge) : DirectedModelEdge :=
  ⟨π d.src, π d.dst, π.injective.ne d.src_ne_dst⟩
@[simp] lemma src_mapPerm (π : Equiv.Perm (Fin 4)) (d : DirectedModelEdge) :
    (d.mapPerm π).src = π d.src := rfl
@[simp] lemma dst_mapPerm (π : Equiv.Perm (Fin 4)) (d : DirectedModelEdge) :
    (d.mapPerm π).dst = π d.dst := rfl
@[simp] lemma mapPerm_symm_mapPerm (π : Equiv.Perm (Fin 4)) (d : DirectedModelEdge) :
    (d.mapPerm π).mapPerm π.symm = d := by ext <;> simp [mapPerm]
@[simp] lemma mapPerm_rev (π : Equiv.Perm (Fin 4)) (d : DirectedModelEdge) :
    d.rev.mapPerm π = (d.mapPerm π).rev := rfl
@[simp] lemma toModelEdge_mapPerm (π : Equiv.Perm (Fin 4)) (d : DirectedModelEdge) :
    (d.mapPerm π).toModelEdge.1 = d.toModelEdge.1.map π.toEmbedding := by
  simp [toModelEdge, mapPerm]
end DirectedModelEdge

/-- Canonical section `ModelEdge → DirectedModelEdge` orienting each `{u, v}` with `u < v`. -/
@[expose] def modelEdgeToDirected (m : ModelEdge) : DirectedModelEdge :=
  if m.1 = {0, 1} then ⟨0, 1, by decide⟩ else if m.1 = {0, 2} then ⟨0, 2, by decide⟩
  else if m.1 = {0, 3} then ⟨0, 3, by decide⟩ else if m.1 = {1, 2} then ⟨1, 2, by decide⟩
  else if m.1 = {1, 3} then ⟨1, 3, by decide⟩ else ⟨2, 3, by decide⟩
@[simp] theorem toModelEdge_modelEdgeToDirected (m : ModelEdge) :
    (modelEdgeToDirected m).toModelEdge = m := by revert m; decide

/-- Right-hand outgoing face index `f_out ∈ Fin 4 \ {u, v}` around directed edge `(u, v)`. -/
@[expose] def rightHandOutFace (u v : Fin 4) (_h : u ≠ v) : Fin 4 :=
  match u, v with
  | 0, 1 => 3 | 0, 2 => 1 | 0, 3 => 2 | 1, 0 => 2 | 1, 2 => 3 | 1, 3 => 0
  | 2, 0 => 3 | 2, 1 => 0 | 2, 3 => 1 | 3, 0 => 1 | 3, 1 => 2 | _, _ => 0
/-- Right-hand incoming face index `f_in ∈ Fin 4 \ {u, v}` around directed edge `(u, v)`. -/
@[expose] def rightHandInFace (u v : Fin 4) (h : u ≠ v) : Fin 4 := rightHandOutFace v u h.symm

theorem rightHandOutFace_ne_left (u v : Fin 4) (h : u ≠ v) : rightHandOutFace u v h ≠ u := by
  revert u v h; decide
theorem rightHandOutFace_ne_right (u v : Fin 4) (h : u ≠ v) : rightHandOutFace u v h ≠ v := by
  revert u v h; decide
theorem rightHandInFace_ne_left (u v : Fin 4) (h : u ≠ v) : rightHandInFace u v h ≠ u := by
  revert u v h; decide
theorem rightHandInFace_ne_right (u v : Fin 4) (h : u ≠ v) : rightHandInFace u v h ≠ v := by
  revert u v h; decide
theorem rightHandInFace_ne_rightHandOutFace (u v : Fin 4) (h : u ≠ v) :
    rightHandInFace u v h ≠ rightHandOutFace u v h := by revert u v h; decide

theorem fin4_eq_or_rightHand (u v : Fin 4) (h : u ≠ v) (x : Fin 4) :
    x = u ∨ x = v ∨ x = rightHandInFace u v h ∨ x = rightHandOutFace u v h := by
  revert u v h x; decide
@[simp] theorem rightHandOutFace_swap (u v : Fin 4) (h : u ≠ v) :
    rightHandOutFace v u h.symm = rightHandInFace u v h := rfl
@[simp] theorem rightHandInFace_swap (u v : Fin 4) (h : u ≠ v) :
    rightHandInFace v u h.symm = rightHandOutFace u v h := rfl
@[simp] theorem rightHandOutFace_rightHandInFace_left (u v : Fin 4) (huv : u ≠ v)
    (hwu : rightHandInFace u v huv ≠ u := rightHandInFace_ne_left u v huv) :
    rightHandOutFace (rightHandInFace u v huv) u hwu = rightHandOutFace u v huv := by
  revert u v huv hwu; decide
@[simp] theorem rightHandInFace_rightHandInFace_left (u v : Fin 4) (huv : u ≠ v)
    (hwu : rightHandInFace u v huv ≠ u := rightHandInFace_ne_left u v huv) :
    rightHandInFace (rightHandInFace u v huv) u hwu = v := by revert u v huv hwu; decide
@[simp] theorem rightHandOutFace_right_rightHandInFace (u v : Fin 4) (huv : u ≠ v)
    (hvw : v ≠ rightHandInFace u v huv := (rightHandInFace_ne_right u v huv).symm) :
    rightHandOutFace v (rightHandInFace u v huv) hvw = rightHandOutFace u v huv := by
  revert u v huv hvw; decide
@[simp] theorem rightHandInFace_right_rightHandInFace (u v : Fin 4) (huv : u ≠ v)
    (hvw : v ≠ rightHandInFace u v huv := (rightHandInFace_ne_right u v huv).symm) :
    rightHandInFace v (rightHandInFace u v huv) hvw = u := by revert u v huv hvw; decide

/-- Positively-oriented permutation sending `(0, 1, 2, 3)` to `(u, v, f_in, f_out)`. -/
def rightHandPerm (u v : Fin 4) (h : u ≠ v) : Equiv.Perm (Fin 4) where
  toFun := fun | 0 => u | 1 => v | 2 => rightHandInFace u v h | 3 => rightHandOutFace u v h
  invFun w := if w = u then 0 else if w = v then 1 else if w = rightHandInFace u v h then 2 else 3
  left_inv := by intro i; revert u v h i; decide
  right_inv := by intro w; revert u v h w; decide
theorem sign_rightHandPerm (u v : Fin 4) (h : u ≠ v) :
    Equiv.Perm.sign (rightHandPerm u v h) = 1 := by revert u v h; decide

private lemma apply_rightHand_pair_of_sign_eq_neg_one {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = -1) (u v : Fin 4) (h : u ≠ v) :
    π (rightHandInFace u v h) = rightHandOutFace (π u) (π v) (π.injective.ne h) ∧
      π (rightHandOutFace u v h) = rightHandInFace (π u) (π v) (π.injective.ne h) := by
  set h' := π.injective.ne h
  set x := π (rightHandInFace u v h); set y := π (rightHandOutFace u v h)
  have hxu : x ≠ π u := π.injective.ne (rightHandInFace_ne_left u v h)
  have hxv : x ≠ π v := π.injective.ne (rightHandInFace_ne_right u v h)
  have hyu : y ≠ π u := π.injective.ne (rightHandOutFace_ne_left u v h)
  have hyv : y ≠ π v := π.injective.ne (rightHandOutFace_ne_right u v h)
  have hxy : x ≠ y := π.injective.ne (rightHandInFace_ne_rightHandOutFace u v h)
  rcases fin4_eq_or_rightHand (π u) (π v) h' x with h1 | h2 | hxin | hxout
  · exact absurd h1 hxu
  · exact absurd h2 hxv
  · exfalso
    rcases fin4_eq_or_rightHand (π u) (π v) h' y with h1 | h2 | hyin | hyout
    · exact hyu h1
    · exact hyv h2
    · exact hxy (hxin.trans hyin.symm)
    · have hmul : π * rightHandPerm u v h = rightHandPerm (π u) (π v) h' := by
        ext i; fin_cases i; exacts [rfl, rfl, congrArg Fin.val hxin, congrArg Fin.val hyout]
      have hsgn := congrArg Equiv.Perm.sign hmul
      rw [map_mul, hπ, sign_rightHandPerm, sign_rightHandPerm] at hsgn
      exact absurd hsgn (by decide)
  · rcases fin4_eq_or_rightHand (π u) (π v) h' y with h1 | h2 | hyin | hyout
    · exact absurd h1 hyu
    · exact absurd h2 hyv
    · exact ⟨hxout, hyin⟩
    · exact absurd (hxout.trans hyout.symm) hxy

theorem apply_rightHandOutFace_of_sign_eq_neg_one {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = -1) (u v : Fin 4) (h : u ≠ v) :
    π (rightHandOutFace u v h) = rightHandInFace (π u) (π v) (π.injective.ne h) :=
  (apply_rightHand_pair_of_sign_eq_neg_one hπ u v h).2
theorem apply_rightHandInFace_of_sign_eq_neg_one {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = -1) (u v : Fin 4) (h : u ≠ v) :
    π (rightHandInFace u v h) = rightHandOutFace (π u) (π v) (π.injective.ne h) :=
  (apply_rightHand_pair_of_sign_eq_neg_one hπ u v h).1

/-- A face-edge flag `(f, v)` (`f ≠ v`) of an abstract tetrahedron on `Fin 4`. -/
abbrev TetFlag : Type := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
namespace TetFlag
theorem card : Fintype.card TetFlag = 12 := by decide
/-- Triangular face index `f : Fin 4` (opposite vertex) of a tetrahedron flag. -/
@[expose] def face (p : TetFlag) : Fin 4 := p.1.1
/-- Second vertex index `v : Fin 4` (opposite the edge within face `f`) of a flag. -/
@[expose] def opp (p : TetFlag) : Fin 4 := p.1.2
@[simp] lemma face_mk (f v : Fin 4) (h : f ≠ v) : face ⟨(f, v), h⟩ = f := rfl
@[simp] lemma opp_mk (f v : Fin 4) (h : f ≠ v) : opp ⟨(f, v), h⟩ = v := rfl
theorem face_ne_opp (p : TetFlag) : p.face ≠ p.opp := p.2
/-- Edge-partner involution `(f, v) ↦ (v, f)` swapping the two faces sharing `Fin 4 \ {f, v}`. -/
@[expose] def edgeFlip (p : TetFlag) : TetFlag := ⟨(p.1.2, p.1.1), p.2.symm⟩
@[simp] theorem edgeFlip_edgeFlip (p : TetFlag) : p.edgeFlip.edgeFlip = p := by ext <;> rfl
theorem edgeFlip_involutive : Function.Involutive edgeFlip := edgeFlip_edgeFlip
theorem edgeFlip_ne (p : TetFlag) : p.edgeFlip ≠ p :=
  fun h ↦ p.2 (congrArg (fun q : TetFlag ↦ q.1.2) h)
/-- Bundled equivalence for `TetFlag.edgeFlip`. -/
@[expose] def edgeFlipEquiv : TetFlag ≃ TetFlag :=
  ⟨edgeFlip, edgeFlip, edgeFlip_edgeFlip, edgeFlip_edgeFlip⟩
@[simp] lemma edgeFlipEquiv_apply (p : TetFlag) : edgeFlipEquiv p = p.edgeFlip := rfl
@[simp] lemma edgeFlipEquiv_symm_apply (p : TetFlag) : edgeFlipEquiv.symm p = p.edgeFlip := rfl
/-- Model edge `(univ.erase f).erase v` determined by a flag `(f, v)`. -/
@[expose] def toModelEdge (p : TetFlag) : ModelEdge :=
  ⟨(Finset.univ.erase p.1.1).erase p.1.2, by revert p; decide⟩
@[simp] theorem mem_toModelEdge_iff (p : TetFlag) (x : Fin 4) :
    x ∈ p.toModelEdge.1 ↔ x ≠ p.face ∧ x ≠ p.opp := by simp [toModelEdge, face, opp, and_comm]
@[simp] theorem toModelEdge_edgeFlip (p : TetFlag) : p.edgeFlip.toModelEdge = p.toModelEdge := by
  revert p; decide
theorem toModelEdge_eq_iff {p q : TetFlag} :
    p.toModelEdge = q.toModelEdge ↔ p = q ∨ p = q.edgeFlip := by revert p q; decide
@[simp] theorem card_filter_toModelEdge (m : ModelEdge) :
    (Finset.univ.filter (fun p : TetFlag ↦ p.toModelEdge = m)).card = 2 := by revert m; decide
@[simp] theorem card_filter_face (f : Fin 4) :
    (Finset.univ.filter (fun p : TetFlag ↦ p.face = f)).card = 3 := by revert f; decide
end TetFlag

/-! ### 3. Involution Orbit Quotients and Permutation Orbit Graphs -/

section OrbitQuot
variable {α : Type*}

/-- The 2-element orbit relation `x = y ∨ y = φ x` of an involutive equivalence `φ : α ≃ α`. -/
@[expose] def orbitRel (φ : α ≃ α) (x y : α) : Prop := x = y ∨ y = φ x
@[simp, grind =] lemma orbitRel_iff {φ : α ≃ α} {x y : α} : orbitRel φ x y ↔ x = y ∨ y = φ x :=
  Iff.rfl
instance instDecidableOrbitRel [DecidableEq α] (φ : α ≃ α) (x y : α) :
    Decidable (orbitRel φ x y) := inferInstanceAs (Decidable (x = y ∨ y = φ x))

/-- Equivalence relation induced by an involutive equivalence `φ : α ≃ α`. -/
@[expose] def orbitSetoid (φ : α ≃ α) (hinv : Function.Involutive φ) : Setoid α where
  r := orbitRel φ
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    by rintro x y (rfl | rfl); exacts [Or.inl rfl, Or.inr (hinv x).symm],
    by rintro x y z (rfl | rfl) (rfl | rfl)
       exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (hinv x).symm]⟩

/-- Orbit quotient of `α` by an involutive equivalence `φ : α ≃ α`. -/
abbrev OrbitQuot (φ : α ≃ α) (hinv : Function.Involutive φ) : Type _ :=
  Quotient (orbitSetoid φ hinv)
instance instDecidableRelOrbitSetoid [DecidableEq α] (φ : α ≃ α)
    (hinv : Function.Involutive φ) : DecidableRel (orbitSetoid φ hinv).r :=
  fun x y ↦ instDecidableOrbitRel φ x y

/-- Canonical projection `α → OrbitQuot φ hinv`. -/
@[expose] def toOrbitQuot (φ : α ≃ α) (hinv : Function.Involutive φ) (x : α) : OrbitQuot φ hinv :=
  Quotient.mk (orbitSetoid φ hinv) x
lemma toOrbitQuot_def (φ : α ≃ α) (hinv : Function.Involutive φ) (x : α) :
    toOrbitQuot φ hinv x = Quotient.mk (orbitSetoid φ hinv) x := rfl
@[simp, grind =] theorem toOrbitQuot_eq_iff {φ : α ≃ α} {hinv : Function.Involutive φ} {x y : α} :
    toOrbitQuot φ hinv x = toOrbitQuot φ hinv y ↔ x = y ∨ y = φ x := Quotient.eq
@[simp] theorem toOrbitQuot_apply_self (φ : α ≃ α) (hinv : Function.Involutive φ) (x : α) :
    toOrbitQuot φ hinv (φ x) = toOrbitQuot φ hinv x := Quotient.sound (Or.inr (hinv x).symm)

/-- For any fixed-point-free involution `φ` on `[Fintype α]`, `2 * card (OrbitQuot φ) = card α`. -/
theorem two_mul_card_orbitQuot_eq_card [Fintype α] [DecidableEq α] (φ : α ≃ α)
    (hinv : Function.Involutive φ) (hne : ∀ x, φ x ≠ x) :
    2 * Fintype.card (OrbitQuot φ hinv) = Fintype.card α := by
  have hfiber : ∀ q : OrbitQuot φ hinv,
      (Finset.univ.filter (fun x : α ↦ toOrbitQuot φ hinv x = q)).card = 2 := by
    refine Quotient.ind fun x ↦ ?_
    have hset : Finset.univ.filter (fun y : α ↦ toOrbitQuot φ hinv y = toOrbitQuot φ hinv x) =
        {x, φ x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, toOrbitQuot_eq_iff,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | h); exacts [Or.inl rfl, Or.inr (by rw [h, hinv])],
        by rintro (rfl | rfl); exacts [Or.inl rfl, Or.inr (hinv x).symm]⟩
    change (Finset.univ.filter (fun y : α ↦ toOrbitQuot φ hinv y = toOrbitQuot φ hinv x)).card = 2
    rw [hset, Finset.card_pair (hne x).symm]
  have hsum : Fintype.card α = ∑ q : OrbitQuot φ hinv,
      (Finset.univ.filter (fun x : α ↦ toOrbitQuot φ hinv x = q)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := toOrbitQuot φ hinv)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hsum, Finset.sum_congr rfl (fun q _ ↦ hfiber q), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]
end OrbitQuot

/-- Simple graph on `α` connecting each `x` to `φ x` and `φ.symm x` when distinct. -/
@[expose] def permOrbitGraph {α : Type*} (φ : α ≃ α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (y = φ x ∨ x = φ y)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
@[simp, grind =] theorem permOrbitGraph_adj_iff {α : Type*} {φ : α ≃ α} {x y : α} :
    (permOrbitGraph φ).Adj x y ↔ x ≠ y ∧ (y = φ x ∨ x = φ y) := by unfold permOrbitGraph; rfl
instance instDecidableRelPermOrbitGraphAdj {α : Type*} [DecidableEq α] (φ : α ≃ α) :
    DecidableRel (permOrbitGraph φ).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ (y = φ x ∨ x = φ y)) permOrbitGraph_adj_iff.symm

theorem permOrbitGraph_reachable_iterate {α : Type*} (φ : α ≃ α) (x : α) :
    ∀ k : ℕ, (permOrbitGraph φ).Reachable x ((φ^[k]) x)
  | 0 => Reachable.rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    by_cases hEq : (φ^[k]) x = φ ((φ^[k]) x)
    · exact hEq ▸ permOrbitGraph_reachable_iterate φ x k
    · exact (permOrbitGraph_reachable_iterate φ x k).trans
        (Adj.reachable (permOrbitGraph_adj_iff.mpr ⟨hEq, Or.inl rfl⟩))

theorem permOrbitGraph_reachable_iff_exists_iterate {α : Type*} [Finite α] (φ : α ≃ α)
    {x y : α} : (permOrbitGraph φ).Reachable x y ↔ ∃ k : ℕ, (φ^[k]) x = y := by
  refine ⟨?_, fun ⟨k, hk⟩ ↦ hk ▸ permOrbitGraph_reachable_iterate φ x k⟩
  rintro ⟨p⟩; induction p with
  | nil => exact ⟨0, rfl⟩
  | @cons a b _ hadj _ ih =>
    obtain ⟨k, hk⟩ := ih
    rcases (permOrbitGraph_adj_iff.mp hadj).2 with rfl | hrev
    · exact ⟨k + 1, (Function.iterate_succ_apply φ k a).trans hk⟩
    · obtain ⟨n, hn, hper⟩ := φ.injective.mem_periodicPts b
      refine ⟨k + (n - 1), ?_⟩
      rw [Function.iterate_add_apply, hrev, ← Function.iterate_succ_apply φ (n - 1) b,
        show (n - 1).succ = n by omega, hper, hk]

theorem permOrbitGraph_supp_ncard_eq_minimalPeriod {α : Type*} [Finite α] (φ : α ≃ α)
    (x : α) : ((permOrbitGraph φ).connectedComponentMk x).supp.ncard =
      Function.minimalPeriod φ x := by
  classical
  cases nonempty_fintype α
  set p := Function.minimalPeriod φ x
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts x)
  let f : Fin p → α := fun i ↦ (φ^[i.val]) x
  have hsub : Set.range f = ((permOrbitGraph φ).connectedComponentMk x).supp := by
    ext y; simp only [Set.mem_range, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
      SimpleGraph.reachable_comm (G := permOrbitGraph φ) (u := y) (v := x),
      permOrbitGraph_reachable_iff_exists_iterate]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩,
      fun ⟨k, hk⟩ ↦ ⟨⟨k % p, Nat.mod_lt k hp⟩, Function.iterate_mod_minimalPeriod_eq.trans hk⟩⟩
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
  rw [← hsub, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Boolean check whether `dst` appears among the first `k + 1` iterates of `step` from `cur`. -/
@[expose] def reachesIn {X : Type*} [DecidableEq X] (step : X → X) : ℕ → X → X → Bool
  | 0, cur, dst => cur == dst
  | k + 1, cur, dst => (cur == dst) || reachesIn step k (step cur) dst

/-- If `step` moves only along edges of `G` (or stays fixed) and `reachesIn step k cur dst`,
then `cur` and `dst` are reachable in `G`. -/
lemma reachable_of_reachesIn {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {step : X → X} (hstep : ∀ x, x = step x ∨ G.Adj x (step x)) :
    ∀ {k : ℕ} {cur dst : X}, reachesIn step k cur dst = true → G.Reachable cur dst
  | 0, _, _, h => (beq_iff_eq.mp h) ▸ Reachable.rfl
  | _ + 1, cur, _, h => (Bool.or_eq_true_iff.mp h).elim (fun heq ↦ (beq_iff_eq.mp heq) ▸ .rfl)
      (fun hrec ↦ (hstep cur).elim (·.symm ▸ reachable_of_reachesIn hstep hrec)
        (·.reachable.trans (reachable_of_reachesIn hstep hrec)))

/-- Equivalence `G.ConnectedComponent ≃ Q` certified by a finite `step`-reachability witness. -/
@[expose] def connectedComponentEquivOfReaches {X Q : Type*} [DecidableEq X] (G : SimpleGraph X)
    (c : X → Q) (rep : Q → X) (step : X → X) (K : ℕ)
    (hinv : ∀ ⦃x y : X⦄, G.Adj x y → c x = c y) (hrep : ∀ q, c (rep q) = q)
    (hstep : ∀ x, x = step x ∨ G.Adj x (step x))
    (hreach : ∀ x, reachesIn step K x (rep (c x)) = true) : G.ConnectedComponent ≃ Q where
  toFun := ConnectedComponent.lift c fun _ _ p hp ↦ by
    induction p with | nil => rfl | cons hadj _ ih => exact (hinv hadj).trans (ih hp.of_cons)
  invFun q := G.connectedComponentMk (rep q)
  left_inv := ConnectedComponent.ind fun x ↦
    ConnectedComponent.sound (reachable_of_reachesIn hstep (hreach x)).symm
  right_inv := hrep

/-- Lexicographic integer code on `Fin n × DirectedModelEdge` for canonical orbit minima. -/
@[expose] def dirCode {n : ℕ} (y : Fin n × DirectedModelEdge) : ℕ :=
  y.1.val * 16 + y.2.src.val * 4 + y.2.dst.val

/-- Tail-recursive minimum of `dirCode` along `k` steps of `next`. -/
@[expose] def orbitMinAux {n : ℕ}
    (next : Fin n × DirectedModelEdge → Fin n × DirectedModelEdge) :
    ℕ → Fin n × DirectedModelEdge → Fin n × DirectedModelEdge → Fin n × DirectedModelEdge
  | 0, _, best => best
  | k + 1, cur, best =>
    orbitMinAux next k (next cur) (if dirCode cur < dirCode best then cur else best)

/-- Canonical minimum-`dirCode` representative along `K + 1` iterates of `next`. -/
@[expose] def orbitRep {n : ℕ} (K : ℕ)
    (next : Fin n × DirectedModelEdge → Fin n × DirectedModelEdge)
    (y : Fin n × DirectedModelEdge) : Fin n × DirectedModelEdge := orbitMinAux next K (next y) y

/-- Equivalence between `(permOrbitGraph next).ConnectedComponent` and `orbitRep`-fixed points. -/
@[expose] def orbitRepEquiv {n : ℕ} (K : ℕ)
    (next : Fin n × DirectedModelEdge ≃ Fin n × DirectedModelEdge)
    (hoR_idem : ∀ y, orbitRep K next (orbitRep K next y) = orbitRep K next y)
    (hoR_next : ∀ y, orbitRep K next (next y) = orbitRep K next y)
    (hoR_reach : ∀ y, reachesIn next K y (orbitRep K next y) = true) :
    (permOrbitGraph next).ConnectedComponent ≃ {y // orbitRep K next y = y} :=
  connectedComponentEquivOfReaches (permOrbitGraph next) (fun y ↦ ⟨orbitRep K next y, hoR_idem y⟩)
    Subtype.val next K (fun _ _ hadj ↦ Subtype.ext ((permOrbitGraph_adj_iff.mp hadj).2.elim
      (fun h ↦ h ▸ (hoR_next _).symm) (fun h ↦ h.symm ▸ hoR_next _))) (fun r ↦ Subtype.ext r.2)
    (fun y ↦ if h : y = next y then Or.inl h else Or.inr (permOrbitGraph_adj_iff.mpr
      ⟨h, Or.inl rfl⟩)) hoR_reach

/-- Tail-recursive first-return counter along `next`. -/
@[expose] def orbitLenAux {Y : Type*} [DecidableEq Y] (next : Y → Y) : ℕ → ℕ → Y → Y → ℕ
  | 0, acc, _, _ => acc
  | k + 1, acc, cur, start =>
    if cur == start then acc else orbitLenAux next k (acc + 1) (next cur) start

/-- Bounded first-return period of `y` under `next` within `K + 1` steps. -/
@[expose] def orbitLen {Y : Type*} [DecidableEq Y] (K : ℕ) (next : Y → Y) (y : Y) : ℕ :=
  orbitLenAux next K 1 (next y) y

private lemma minimalPeriod_eq_orbitLenAux {Y : Type*} [DecidableEq Y] [Finite Y] (next : Y ≃ Y)
    (y : Y) (k : ℕ) :
    ∀ {acc : ℕ}, 0 < acc → (∀ j, 0 < j → j < acc → (next^[j]) y ≠ y) →
      (next^[orbitLenAux next k acc ((next^[acc]) y) y]) y = y →
      Function.minimalPeriod next y = orbitLenAux next k acc ((next^[acc]) y) y := by
  have hanti : ∀ {a : ℕ}, 0 < a → (∀ j, 0 < j → j < a → (next^[j]) y ≠ y) → (next^[a]) y = y →
      Function.minimalPeriod next y = a := fun ha hl hp ↦
    le_antisymm (Function.IsPeriodicPt.minimalPeriod_le ha hp) (not_lt.mp fun hlt ↦
      hl _ (Function.minimalPeriod_pos_of_mem_periodicPts (next.injective.mem_periodicPts y))
        hlt Function.iterate_minimalPeriod)
  induction k with
  | zero => exact fun hpos hless hper ↦ hanti hpos hless hper
  | succ k ih =>
    intro acc hpos hless hper; dsimp only [orbitLenAux] at hper ⊢
    by_cases hEq : ((next^[acc]) y == y) = true
    · simp only [hEq, ↓reduceIte]; exact hanti hpos hless (beq_iff_eq.mp hEq)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hper ⊢
      rw [← Function.iterate_succ_apply' next acc y] at hper ⊢
      exact ih (Nat.succ_pos _) (fun j hj hjlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hjlt).elim
        (hless j hj) (fun hjEq he ↦ hEq (beq_iff_eq.mpr (hjEq ▸ he)))) hper

/-- When `(next^[orbitLen K next y]) y = y`, `Function.minimalPeriod next y = orbitLen K next y`. -/
theorem minimalPeriod_eq_orbitLen {Y : Type*} [DecidableEq Y] [Finite Y] (next : Y ≃ Y) (K : ℕ)
    (y : Y) (hper : (next^[orbitLen K next y]) y = y) :
    Function.minimalPeriod next y = orbitLen K next y :=
  minimalPeriod_eq_orbitLenAux next y K Nat.one_pos (fun _ _ _ ↦ by omega) hper

end Papers.arxiv_2512_05779
