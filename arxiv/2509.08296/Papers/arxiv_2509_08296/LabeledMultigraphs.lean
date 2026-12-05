module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassahun H. Betre, Nathan Lewis, "Dynamical
   Quantum Multigraphs", arXiv:2509.08296 (v1), https://arxiv.org/abs/2509.08296. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Labeled Quantum Multigraphs and Configuration Spaces

Formalizes Section 2.1–2.3 (foundational spaces) of Kassahun Betre and Nathan Lewis,
*Dynamical Quantum Multigraphs* (`arXiv:2509.08296v1`):

1. Classical multigraph counts, Fig. 1 adjacency-matrix benchmark (`classicalGraphs.pdf`),
   vertex-permutation actions of `Equiv.Perm (Fin N)`, classical automorphism groups `Γ(G)`,
   and the orbit-stabilizer labeling identity `2 ^ N.choose 2 = ∑ G_u, (N! / |Γ(G_u)|)`.
2. Labeled quantum directed multigraph Hilbert space `ℋ_tot` (dimension `D ^ (N ^ 2)`) and
   undirected quantum multigraph Hilbert space `ℋ_MG` (dimension `D ^ (N.choose 2)`), together with
   their tensor-product structure.

## Main declarations

* `DirEdge`, `UndirEdge`, `DirMultigraphConfig`, `UndirMultigraphConfig`: canonical edge and
  configuration index types.
* `fig1DirMultigraphConfig`, `fig1DigraphConfig`, `fig1SimpleGraph`,
  `fig1_classicalGraphs_benchmark`: 4-vertex classical multigraph, digraph, and simple graph.
* `simpleGraphEquivConfig`: bijection between `SimpleGraph (Fin N)` and `UndirMultigraphConfig N 2`.
* `permDirEdge`, `permUndirEdge`, `permDirConfig`, `permUndirConfig`, `permSimpleGraph`:
  vertex-relabeling actions of `Equiv.Perm (Fin N)`.
* `simpleGraphAutSubgroup`, `sum_orbit_card_simpleGraph`: classical graph automorphisms and
  orbit-stabilizer count.
* `SingleEdgeSpace`, `DirQuantumSpace`, `UndirQuantumSpace`, `dirKet`, `undirKet`,
  `edgePiTensorEquiv`: quantum multigraph Hilbert spaces, computational basis kets, and tensor
  product linear equivalence.

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 2.1–2.3
  (`\label{sec:quantumGraphs}`, `\label{sec:definitions}`, `\label{eq:automorphismGroup}`,
  `\label{fig:classicalgraphs}`).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators TensorProduct

/-! ### 1. Classical Multigraph Configurations and Automorphisms (Section 2.1) -/

/-- Ordered pairs `(i, j)` of vertices in `Fin N`, indexing directed edges with self-loops. -/
abbrev DirEdge (N : ℕ) := Fin N × Fin N

/-- Unordered pairs `{i, j}` of distinct vertices in `Fin N`, i.e., edges of the complete graph
`K_N = (⊤ : SimpleGraph (Fin N))`. -/
abbrev UndirEdge (N : ℕ) := (⊤ : SimpleGraph (Fin N)).edgeSet

private def sym2MinMax {N : ℕ} (s : Sym2 (Fin N)) : Fin N × Fin N :=
  Sym2.lift ⟨fun a b ↦ (min a b, max a b),
    fun a b ↦ Prod.ext (min_comm a b) (max_comm a b)⟩ s

@[simp]
private theorem sym2MinMax_mk {N : ℕ} (a b : Fin N) :
    sym2MinMax s(a, b) = (min a b, max a b) :=
  rfl

/-- Equivalence between unordered off-diagonal edges `UndirEdge N` and ordered pairs `i < j`. -/
def undirEdgeEquivOrderedPair (N : ℕ) : UndirEdge N ≃ {p : Fin N × Fin N // p.1 < p.2} where
  toFun e :=
    ⟨sym2MinMax e.1, by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
        exact min_lt_max.mpr hs⟩
  invFun p := ⟨s(p.1.1, p.1.2), by simp [ne_of_lt p.2]⟩
  left_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · ext; simp [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      · exact (hs rfl).elim
      · ext; simp [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), Sym2.eq_swap]
  right_inv p := by
    ext <;> simp [min_eq_left (le_of_lt p.2), max_eq_right (le_of_lt p.2)]

/-- Cardinality of `DirEdge N` is `N ^ 2`. -/
theorem card_dirEdge (N : ℕ) : Fintype.card (DirEdge N) = N ^ 2 := by
  simp [sq]

/-- Cardinality of `UndirEdge N` is `N.choose 2`. -/
theorem card_undirEdge (N : ℕ) : Fintype.card (UndirEdge N) = N.choose 2 := by
  rw [Fintype.card_congr (undirEdgeEquivOrderedPair N)]
  have hcard : Fintype.card {p : Fin N × Fin N // p.1 < p.2} =
      (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card := Fintype.card_subtype _
  rw [hcard]
  have hbij : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card =
      ((Finset.univ : Finset (Fin N)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
      rcases hs with ⟨_, a, b, hab, rfl⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · refine ⟨(a, b), ?_, rfl⟩
        simp [hlt]
      · exact (hab rfl).elim
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp [hgt]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Classical directed multigraph configuration on `N` vertices with edge states in `Fin D`. -/
abbrev DirMultigraphConfig (N D : ℕ) := DirEdge N → Fin D

/-- Classical undirected multigraph configuration (without self-loops) on `N` vertices with edge
states in `Fin D`. -/
abbrev UndirMultigraphConfig (N D : ℕ) := UndirEdge N → Fin D

/-- Total number of labeled directed multigraphs on `N` vertices with maximum edge count `D`
is `D ^ (N ^ 2)`. -/
theorem card_dirMultigraphConfig (N D : ℕ) :
    Fintype.card (DirMultigraphConfig N D) = D ^ (N ^ 2) := by
  rw [Fintype.card_fun, card_dirEdge, Fintype.card_fin]

/-- Total number of labeled undirected multigraphs without self-loops on `N` vertices with maximum
edge count `D` is `D ^ (N.choose 2)`. -/
theorem card_undirMultigraphConfig (N D : ℕ) :
    Fintype.card (UndirMultigraphConfig N D) = D ^ (N.choose 2) := by
  rw [Fintype.card_fun, card_undirEdge, Fintype.card_fin]

/-- Bijection between classical simple graphs `SimpleGraph (Fin N)` and binary configurations
`UndirMultigraphConfig N 2`, sending an edge `e` of `G` to `0` (`|0⟩`) and a non-edge to `1`
(`|1⟩`). -/
noncomputable def simpleGraphEquivConfig (N : ℕ) :
    SimpleGraph (Fin N) ≃ UndirMultigraphConfig N 2 where
  toFun G e := by
    classical
    exact if e.1 ∈ G.edgeSet then 0 else 1
  invFun c :=
    { Adj := fun i j ↦ ∃ hij : i ≠ j, c ⟨s(i, j), by simp [hij]⟩ = 0
      symm := ⟨fun i j ⟨hij, hc⟩ ↦ by
        refine ⟨hij.symm, ?_⟩
        convert hc using 2
        exact Subtype.ext Sym2.eq_swap⟩
      loopless := ⟨fun i ⟨hii, _⟩ ↦ hii rfl⟩ }
  left_inv G := by
    ext i j
    classical
    simp only [SimpleGraph.mem_edgeSet, ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not]
    constructor
    · rintro ⟨_, hadj⟩; exact hadj
    · intro hadj; exact ⟨G.ne_of_adj hadj, hadj⟩
  right_inv c := by
    ext e
    classical
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
      simp only [SimpleGraph.mem_edgeSet]
      have hfin : ∀ x : Fin 2, x ≠ 0 → x = 1 := by omega
      by_cases hc : c ⟨s(i, j), by simp [hs]⟩ = 0
      · simp [hs, hc]
      · simp [hs, hfin _ hc]

@[simp]
theorem simpleGraphEquivConfig_apply_eq_zero_iff {N : ℕ} (G : SimpleGraph (Fin N))
    (e : UndirEdge N) :
    simpleGraphEquivConfig N G e = 0 ↔ e.1 ∈ G.edgeSet := by
  classical
  simp [simpleGraphEquivConfig]

@[simp]
theorem simpleGraphEquivConfig_apply_eq_one_iff {N : ℕ} (G : SimpleGraph (Fin N))
    (e : UndirEdge N) :
    simpleGraphEquivConfig N G e = 1 ↔ e.1 ∉ G.edgeSet := by
  classical
  simp [simpleGraphEquivConfig]

/-- Total number of labeled simple graphs on `N` vertices is `2 ^ (N.choose 2)`. -/
theorem card_simpleGraph (N : ℕ) : Fintype.card (SimpleGraph (Fin N)) = 2 ^ (N.choose 2) := by
  classical
  rw [Fintype.card_congr (simpleGraphEquivConfig N), card_undirMultigraphConfig]

/-- Permutation action of `Equiv.Perm (Fin N)` on `DirEdge N`. -/
def permDirEdge {N : ℕ} (π : Equiv.Perm (Fin N)) (e : DirEdge N) : DirEdge N :=
  (π e.1, π e.2)

/-- Coordinate formula for `permDirEdge`. -/
theorem permDirEdge_def {N : ℕ} (π : Equiv.Perm (Fin N)) (e : DirEdge N) :
    permDirEdge π e = (π e.1, π e.2) := by
  dsimp [permDirEdge]

@[simp]
theorem permDirEdge_one {N : ℕ} (e : DirEdge N) : permDirEdge (1 : Equiv.Perm (Fin N)) e = e := by
  dsimp [permDirEdge]

@[simp]
theorem permDirEdge_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (e : DirEdge N) :
    permDirEdge (π₁ * π₂) e = permDirEdge π₁ (permDirEdge π₂ e) := by
  dsimp [permDirEdge]

/-- Permutation action of `Equiv.Perm (Fin N)` on `UndirEdge N`. -/
def permUndirEdge {N : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) : UndirEdge N :=
  ⟨Sym2.map π e.1, by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs ⊢
      exact π.injective.ne hs⟩

@[simp]
theorem permUndirEdge_one {N : ℕ} (e : UndirEdge N) :
    permUndirEdge (1 : Equiv.Perm (Fin N)) e = e := by
  ext; simp [permUndirEdge]

@[simp]
theorem permUndirEdge_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    permUndirEdge (π₁ * π₂) e = permUndirEdge π₁ (permUndirEdge π₂ e) := by
  ext; simp [permUndirEdge, Sym2.map_map]

@[simp]
theorem permUndirEdge_inv_mul {N : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    permUndirEdge π⁻¹ (permUndirEdge π e) = e := by
  rw [← permUndirEdge_mul, inv_mul_cancel, permUndirEdge_one]

@[simp]
theorem permUndirEdge_mul_inv {N : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    permUndirEdge π (permUndirEdge π⁻¹ e) = e := by
  rw [← permUndirEdge_mul, mul_inv_cancel, permUndirEdge_one]

/-- Permutation action of `Equiv.Perm (Fin N)` on directed multigraph configurations:
`(π • c) (i, j) = c (π⁻¹ i, π⁻¹ j)`. -/
def permDirConfig {N D : ℕ} (π : Equiv.Perm (Fin N)) (c : DirMultigraphConfig N D) :
    DirMultigraphConfig N D :=
  fun e ↦ c (permDirEdge π⁻¹ e)

@[simp]
theorem permDirConfig_apply {N D : ℕ} (π : Equiv.Perm (Fin N)) (c : DirMultigraphConfig N D)
    (e : DirEdge N) : permDirConfig π c e = c (permDirEdge π⁻¹ e) := by
  dsimp [permDirConfig]

@[simp]
theorem permDirConfig_one {N D : ℕ} (c : DirMultigraphConfig N D) :
    permDirConfig (1 : Equiv.Perm (Fin N)) c = c := by
  ext e; simp

@[simp]
theorem permDirConfig_mul {N D : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (c : DirMultigraphConfig N D) :
    permDirConfig (π₁ * π₂) c = permDirConfig π₁ (permDirConfig π₂ c) := by
  ext e; simp [mul_inv_rev]

/-- Permutation action of `Equiv.Perm (Fin N)` on undirected multigraph configurations:
`(π • c) e = c (π⁻¹ • e)`. -/
def permUndirConfig {N D : ℕ} (π : Equiv.Perm (Fin N)) (c : UndirMultigraphConfig N D) :
    UndirMultigraphConfig N D :=
  fun e ↦ c (permUndirEdge π⁻¹ e)

@[simp]
theorem permUndirConfig_apply {N D : ℕ} (π : Equiv.Perm (Fin N)) (c : UndirMultigraphConfig N D)
    (e : UndirEdge N) : permUndirConfig π c e = c (permUndirEdge π⁻¹ e) := by
  dsimp [permUndirConfig]

@[simp]
theorem permUndirConfig_one {N D : ℕ} (c : UndirMultigraphConfig N D) :
    permUndirConfig (1 : Equiv.Perm (Fin N)) c = c := by
  ext e; simp

@[simp]
theorem permUndirConfig_mul {N D : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (c : UndirMultigraphConfig N D) :
    permUndirConfig (π₁ * π₂) c = permUndirConfig π₁ (permUndirConfig π₂ c) := by
  ext e; simp [mul_inv_rev]

/-- Vertex-relabeling action of `Equiv.Perm (Fin N)` on `SimpleGraph (Fin N)`. -/
def permSimpleGraph {N : ℕ} (π : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    SimpleGraph (Fin N) :=
  G.map π.toEmbedding

@[simp]
theorem permSimpleGraph_adj {N : ℕ} (π : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N))
    (i j : Fin N) : (permSimpleGraph π G).Adj i j ↔ G.Adj (π⁻¹ i) (π⁻¹ j) := by
  simp only [permSimpleGraph, SimpleGraph.map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, a, b, hab, rfl, rfl⟩
    simpa using hab
  · intro hab
    exact ⟨fun hij ↦ G.ne_of_adj hab (by simp [hij]),
      π⁻¹ i, π⁻¹ j, hab, by simp, by simp⟩

@[simp]
theorem permSimpleGraph_one {N : ℕ} (G : SimpleGraph (Fin N)) :
    permSimpleGraph (1 : Equiv.Perm (Fin N)) G = G := by
  ext i j; simp

@[simp]
theorem permSimpleGraph_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    permSimpleGraph (π₁ * π₂) G = permSimpleGraph π₁ (permSimpleGraph π₂ G) := by
  ext i j; simp [mul_inv_rev]

/-- `simpleGraphEquivConfig` intertwines the `Equiv.Perm (Fin N)` actions on simple graphs and
binary edge configurations. -/
theorem simpleGraphEquivConfig_perm {N : ℕ} (π : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    simpleGraphEquivConfig N (permSimpleGraph π G) =
      permUndirConfig π (simpleGraphEquivConfig N G) := by
  ext e
  classical
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ i j =>
    simp [simpleGraphEquivConfig, permUndirConfig, permUndirEdge]

/-- Automorphism group `Γ(G) = {P ∈ S_N | P(G) = G}` of a simple graph `G` on `Fin N`. -/
def simpleGraphAutSubgroup {N : ℕ} (G : SimpleGraph (Fin N)) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | permSimpleGraph π G = G}
  mul_mem' {π₁ π₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, permSimpleGraph_mul, h₂, h₁]
  one_mem' := by simp
  inv_mem' {π} h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    calc
      permSimpleGraph π⁻¹ G = permSimpleGraph π⁻¹ (permSimpleGraph π G) := by rw [h]
      _ = G := by rw [← permSimpleGraph_mul, inv_mul_cancel, permSimpleGraph_one]

/-- Multiplicative action of `Equiv.Perm (Fin N)` on `SimpleGraph (Fin N)`. -/
@[expose, instance_reducible]
def simpleGraphMulAction (N : ℕ) : MulAction (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) where
  smul := permSimpleGraph
  one_smul := permSimpleGraph_one
  mul_smul := permSimpleGraph_mul

@[simp]
theorem mem_simpleGraphAutSubgroup {N : ℕ} (G : SimpleGraph (Fin N)) (π : Equiv.Perm (Fin N)) :
    π ∈ simpleGraphAutSubgroup G ↔ permSimpleGraph π G = G := by rfl

/-- A permutation `π` lies in `simpleGraphAutSubgroup G` iff `π` preserves adjacency on `Fin N`. -/
theorem mem_simpleGraphAutSubgroup_iff_adj {N : ℕ} (G : SimpleGraph (Fin N))
    (π : Equiv.Perm (Fin N)) :
    π ∈ simpleGraphAutSubgroup G ↔ ∀ i j : Fin N, G.Adj (π i) (π j) ↔ G.Adj i j := by
  rw [mem_simpleGraphAutSubgroup, SimpleGraph.ext_iff]
  constructor
  · intro h i j
    have h1 := congrFun (congrFun h (π i)) (π j)
    rw [permSimpleGraph_adj] at h1
    simpa using h1.symm
  · intro h
    ext i j
    rw [permSimpleGraph_adj]
    exact (h (π⁻¹ i) (π⁻¹ j)).symm.trans (by simp)

@[simp]
theorem simpleGraphMulAction_smul {N : ℕ} (π : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    let _ : MulAction (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) := simpleGraphMulAction N
    π • G = permSimpleGraph π G := by rfl

/-- Isomorphism classes (unlabeled simple graphs) of `SimpleGraph (Fin N)` modulo the vertex
relabeling action of `Equiv.Perm (Fin N)`. -/
@[expose]
def UnlabeledSimpleGraph (N : ℕ) : Type :=
  @MulAction.orbitRel.Quotient (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) _ (simpleGraphMulAction N)

/-- Finite enumeration of unlabeled simple graphs on `N` vertices. -/
noncomputable instance instFintypeUnlabeledSimpleGraph (N : ℕ) :
    Fintype (UnlabeledSimpleGraph N) := by
  let _ : MulAction (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) := simpleGraphMulAction N
  classical
  exact @Quotient.fintype _ _ (MulAction.orbitRel (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)))
    (fun _ _ ↦ Classical.propDecidable _)

/-- Decidable equality on `UnlabeledSimpleGraph N`. -/
noncomputable instance instDecidableEqUnlabeledSimpleGraph (N : ℕ) :
    DecidableEq (UnlabeledSimpleGraph N) :=
  Classical.decEq _

/-- Quotient map sending a labeled graph `G : SimpleGraph (Fin N)` to its unlabeled isomorphism
class in `UnlabeledSimpleGraph N`. -/
@[expose]
def toUnlabeledSimpleGraph {N : ℕ} (G : SimpleGraph (Fin N)) : UnlabeledSimpleGraph N :=
  @Quotient.mk'' _ (@MulAction.orbitRel (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) _
    (simpleGraphMulAction N)) G

/-- Canonical labeled representative of an unlabeled simple graph `G_u : UnlabeledSimpleGraph N`. -/
@[expose]
noncomputable def UnlabeledSimpleGraph.out {N : ℕ} (G_u : UnlabeledSimpleGraph N) :
    SimpleGraph (Fin N) :=
  @Quotient.out _ (@MulAction.orbitRel (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) _
    (simpleGraphMulAction N)) G_u

@[simp]
theorem toUnlabeledSimpleGraph_out {N : ℕ} (G_u : UnlabeledSimpleGraph N) :
    toUnlabeledSimpleGraph G_u.out = G_u :=
  @Quotient.out_eq' _ (@MulAction.orbitRel (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) _
    (simpleGraphMulAction N)) G_u

/-- Two labeled simple graphs project to the same `UnlabeledSimpleGraph N` iff one is obtained
from the other by a vertex permutation in `Equiv.Perm (Fin N)`. -/
theorem toUnlabeledSimpleGraph_eq_iff {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} :
    toUnlabeledSimpleGraph G₁ = toUnlabeledSimpleGraph G₂ ↔
      ∃ π : Equiv.Perm (Fin N), permSimpleGraph π G₂ = G₁ := by
  let _ : MulAction (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) := simpleGraphMulAction N
  exact @Quotient.eq'' _ (MulAction.orbitRel (Equiv.Perm (Fin N)) (SimpleGraph (Fin N))) G₁ G₂

@[simp]
theorem toUnlabeledSimpleGraph_permSimpleGraph {N : ℕ} (π : Equiv.Perm (Fin N))
    (G : SimpleGraph (Fin N)) :
    toUnlabeledSimpleGraph (permSimpleGraph π G) = toUnlabeledSimpleGraph G :=
  toUnlabeledSimpleGraph_eq_iff.mpr ⟨π, rfl⟩

/-- Orbit-stabilizer counting identity for labeled vs. unlabeled simple graphs on `N` vertices:
`∑_{G_u} (N! / |Γ(G_u)|) = 2 ^ (N.choose 2)`. -/
theorem sum_orbit_card_simpleGraph (N : ℕ) :
    ∑ G_u : UnlabeledSimpleGraph N,
      (N.factorial / Nat.card (simpleGraphAutSubgroup G_u.out)) =
      2 ^ (N.choose 2) := by
  let _ : MulAction (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) := simpleGraphMulAction N
  classical
  have hsum : ∑ G_u : UnlabeledSimpleGraph N,
      Fintype.card (MulAction.orbit (Equiv.Perm (Fin N)) G_u.out) =
      Fintype.card (SimpleGraph (Fin N)) := by
    have hfib := (Finset.card_eq_sum_card_fiberwise
      (f := (toUnlabeledSimpleGraph (N := N)))
      (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
    rw [Finset.card_univ] at hfib
    refine Eq.trans ?_ hfib
    refine Finset.sum_congr rfl fun G_u _ ↦ ?_
    rw [Fintype.card_of_subtype (Finset.univ.filter fun G ↦ toUnlabeledSimpleGraph G = G_u)]
    intro G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_orbit_iff]
    conv_lhs => rw [← toUnlabeledSimpleGraph_out G_u, toUnlabeledSimpleGraph_eq_iff]
    exact ⟨fun ⟨π, hπ⟩ ↦ ⟨π, hπ⟩, fun ⟨π, hπ⟩ ↦ ⟨π, hπ⟩⟩
  rw [card_simpleGraph] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun G_u _ ↦ ?_
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (Equiv.Perm (Fin N)) G_u.out
  rw [Fintype.card_perm, Fintype.card_fin] at horb
  have hstab : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin N)) G_u.out) =
      Nat.card (simpleGraphAutSubgroup G_u.out) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun ⟨π, hπ⟩ ↦ ⟨π, hπ⟩
        invFun := fun ⟨π, hπ⟩ ↦ ⟨π, hπ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hstab] at horb
  have hpos : 0 < Nat.card (simpleGraphAutSubgroup G_u.out) := Nat.card_pos
  exact Nat.div_eq_of_eq_mul_left hpos horb.symm

/-- Exact real form of the orbit-stabilizer counting identity:
`N! * ∑_{G_u} (1 / |Γ(G_u)|) = 2 ^ (N.choose 2)`. -/
theorem sum_inv_card_simpleGraphAut (N : ℕ) :
    (N.factorial : ℝ) *
      ∑ G_u : UnlabeledSimpleGraph N,
        (Nat.card (simpleGraphAutSubgroup G_u.out) : ℝ)⁻¹ =
      (2 : ℝ) ^ (N.choose 2) := by
  let _ : MulAction (Equiv.Perm (Fin N)) (SimpleGraph (Fin N)) := simpleGraphMulAction N
  classical
  rw [Finset.mul_sum]
  have hnat := sum_orbit_card_simpleGraph N
  have hterm :
      ∑ G_u : UnlabeledSimpleGraph N,
        (N.factorial : ℝ) * (Nat.card (simpleGraphAutSubgroup G_u.out) : ℝ)⁻¹ =
      ∑ G_u : UnlabeledSimpleGraph N,
        ((N.factorial / Nat.card (simpleGraphAutSubgroup G_u.out) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun G_u _ ↦ ?_
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (Equiv.Perm (Fin N)) G_u.out
    rw [Fintype.card_perm, Fintype.card_fin] at horb
    have hstab : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin N)) G_u.out) =
        Nat.card (simpleGraphAutSubgroup G_u.out) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        { toFun := fun ⟨π, hπ⟩ ↦ ⟨π, hπ⟩
          invFun := fun ⟨π, hπ⟩ ↦ ⟨π, hπ⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hstab] at horb
    set c := Nat.card (simpleGraphAutSubgroup G_u.out)
    have hc_pos : 0 < c := Nat.card_pos
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc_pos)
    have hdiv : N.factorial / c =
        Fintype.card (MulAction.orbit (Equiv.Perm (Fin N)) G_u.out) :=
      Nat.div_eq_of_eq_mul_left hc_pos horb.symm
    rw [hdiv]
    have horbR : (Fintype.card (MulAction.orbit (Equiv.Perm (Fin N)) G_u.out) : ℝ) *
        (c : ℝ) = (N.factorial : ℝ) := by exact_mod_cast horb
    rw [← horbR, mul_assoc, mul_inv_cancel₀ hc_ne, mul_one]
  rw [hterm, ← Nat.cast_sum, hnat, Nat.cast_pow, Nat.cast_ofNat]

/-! ### 2. Quantum Multigraph Hilbert Spaces and Tensor Product Structure -/

/-- One-particle edge Hilbert space `ℋ = ℂ^D` with computational basis `{|0⟩, ..., |D-1⟩}`. -/
abbrev SingleEdgeSpace (D : ℕ) := EuclideanSpace ℂ (Fin D)

/-- Labeled quantum directed multigraph Hilbert space `ℋ_tot = ⨂_{i,j} ℋ_{ij}` of complex
dimension `D ^ (N ^ 2)`. -/
abbrev DirQuantumSpace (N D : ℕ) := EuclideanSpace ℂ (DirMultigraphConfig N D)

/-- Labeled quantum undirected multigraph Hilbert space `ℋ_MG = ⨂_{i<j} ℋ_{ij}` of complex
dimension `D ^ (N.choose 2)`. -/
abbrev UndirQuantumSpace (N D : ℕ) := EuclideanSpace ℂ (UndirMultigraphConfig N D)

/-- Computational basis ket `|c⟩` in the quantum directed multigraph Hilbert space `ℋ_tot`. -/
noncomputable def dirKet {N D : ℕ} (c : DirMultigraphConfig N D) : DirQuantumSpace N D :=
  EuclideanSpace.single c 1

/-- Computational basis ket `|c⟩` in the quantum undirected multigraph Hilbert space `ℋ_MG`. -/
noncomputable def undirKet {N D : ℕ} (c : UndirMultigraphConfig N D) : UndirQuantumSpace N D :=
  EuclideanSpace.single c 1

/-- Explicit `EuclideanSpace.single` representation of `dirKet`. -/
theorem dirKet_def {N D : ℕ} (c : DirMultigraphConfig N D) :
    dirKet c = EuclideanSpace.single c 1 := by
  rfl

/-- Explicit `EuclideanSpace.single` representation of `undirKet`. -/
theorem undirKet_def {N D : ℕ} (c : UndirMultigraphConfig N D) :
    undirKet c = EuclideanSpace.single c 1 := by
  rfl

@[simp]
theorem dirKet_ofLp {N D : ℕ} (c x : DirMultigraphConfig N D) :
    (dirKet c).ofLp x = if x = c then (1 : ℂ) else 0 := by
  classical
  simp [dirKet]

@[simp]
theorem undirKet_ofLp {N D : ℕ} (c x : UndirMultigraphConfig N D) :
    (undirKet c).ofLp x = if x = c then (1 : ℂ) else 0 := by
  classical
  simp [undirKet]

@[simp]
theorem inner_dirKet {N D : ℕ} (c₁ c₂ : DirMultigraphConfig N D) :
    inner ℂ (dirKet c₁) (dirKet c₂) = if c₁ = c₂ then (1 : ℂ) else 0 := by
  classical
  simp only [dirKet, EuclideanSpace.inner_single_left, PiLp.ofLp_single]
  by_cases h : c₁ = c₂
  · subst h; simp
  · simp [h]

@[simp]
theorem inner_undirKet {N D : ℕ} (c₁ c₂ : UndirMultigraphConfig N D) :
    inner ℂ (undirKet c₁) (undirKet c₂) = if c₁ = c₂ then (1 : ℂ) else 0 := by
  classical
  simp only [undirKet, EuclideanSpace.inner_single_left, PiLp.ofLp_single]
  by_cases h : c₁ = c₂
  · subst h; simp
  · simp [h]

/-- Dimension of the directed quantum multigraph Hilbert space is `D ^ (N ^ 2)`. -/
theorem finrank_dirQuantumSpace (N D : ℕ) :
    Module.finrank ℂ (DirQuantumSpace N D) = D ^ (N ^ 2) := by
  rw [finrank_euclideanSpace, card_dirMultigraphConfig]

/-- Dimension of the undirected quantum multigraph Hilbert space is `D ^ (N.choose 2)`. -/
theorem finrank_undirQuantumSpace (N D : ℕ) :
    Module.finrank ℂ (UndirQuantumSpace N D) = D ^ (N.choose 2) := by
  rw [finrank_euclideanSpace, card_undirMultigraphConfig]

/-- Pure tensor product multilinear map from local edge Hilbert spaces `(e : E) → SingleEdgeSpace D`
into the configuration Hilbert space `EuclideanSpace ℂ (E → Fin D)`. -/
@[expose] noncomputable def edgeTensorMultilinear (E : Type*) [Fintype E] (D : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : E ↦ SingleEdgeSpace D)
      (EuclideanSpace ℂ (E → Fin D)) where
  toFun f := WithLp.toLp 2 (fun c : E → Fin D ↦ ∏ i : E, (f i).ofLp (c i))
  map_update_add' f e x y := by
    ext c
    change (∏ i : E, (Function.update f e (x + y) i).ofLp (c i)) =
      (∏ i : E, (Function.update f e x i).ofLp (c i)) +
        (∏ i : E, (Function.update f e y i).ofLp (c i))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
      Function.update_self, Function.update_self, Function.update_self]
    have hadd : (x + y).ofLp (c e) = x.ofLp (c e) + y.ofLp (c e) := rfl
    have hrest : ∀ z : SingleEdgeSpace D,
        ∏ i ∈ Finset.univ.erase e, (Function.update f e z i).ofLp (c i) =
          ∏ i ∈ Finset.univ.erase e, (f i).ofLp (c i) := fun z ↦
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hadd, hrest (x + y), hrest x, hrest y, add_mul]
  map_update_smul' f e a x := by
    ext c
    change (∏ i : E, (Function.update f e (a • x) i).ofLp (c i)) =
      a * (∏ i : E, (Function.update f e x i).ofLp (c i))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
      Function.update_self, Function.update_self]
    have hsmul : (a • x).ofLp (c e) = a * x.ofLp (c e) := rfl
    have hrest : ∀ z : SingleEdgeSpace D,
        ∏ i ∈ Finset.univ.erase e, (Function.update f e z i).ofLp (c i) =
          ∏ i ∈ Finset.univ.erase e, (f i).ofLp (c i) := fun z ↦
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsmul, hrest (a • x), hrest x, mul_assoc]

/-- Canonical linear equivalence `⨂[ℂ] _ : E, SingleEdgeSpace D ≃ₗ[ℂ] EuclideanSpace ℂ (E → Fin D)`
identifying the multi-edge tensor product of single-particle edge Hilbert spaces with the
configuration Hilbert space (`ℋ_tot` for `E = DirEdge N` and `ℋ_MG` for `E = UndirEdge N`). -/
@[expose] noncomputable def edgePiTensorEquiv (E : Type*) [Fintype E] (D : ℕ) :
    (⨂[ℂ] _ : E, SingleEdgeSpace D) ≃ₗ[ℂ] EuclideanSpace ℂ (E → Fin D) :=
  let _ : DecidableEq E := Classical.decEq E
  let fwd : (⨂[ℂ] _ : E, SingleEdgeSpace D) →ₗ[ℂ] EuclideanSpace ℂ (E → Fin D) :=
    PiTensorProduct.lift (edgeTensorMultilinear E D)
  let bwd : EuclideanSpace ℂ (E → Fin D) →ₗ[ℂ] (⨂[ℂ] _ : E, SingleEdgeSpace D) :=
    { toFun := fun ψ ↦ ∑ c : E → Fin D,
        ψ.ofLp c • PiTensorProduct.tprod ℂ (fun e ↦ EuclideanSpace.single (c e) (1 : ℂ))
      map_add' := fun ψ₁ ψ₂ ↦ by simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a ψ ↦ by
        simp [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] }
  LinearEquiv.ofLinearMap fwd bwd
    (by
      refine LinearMap.ext fun ψ ↦ ?_
      have hterm : ∀ c : E → Fin D,
          fwd (PiTensorProduct.tprod ℂ (fun e ↦ EuclideanSpace.single (c e) (1 : ℂ))) =
            EuclideanSpace.single c (1 : ℂ) := by
        intro c
        ext d
        simp only [fwd, PiTensorProduct.lift.tprod]
        change (∏ i : E, (EuclideanSpace.single (c i) (1 : ℂ)).ofLp (d i)) =
          (EuclideanSpace.single c (1 : ℂ)).ofLp d
        simp only [PiLp.ofLp_single, Pi.single_apply]
        by_cases hdc : d = c
        · subst hdc; simp
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hdc
          rw [ite_eq_right_iff.mpr fun h ↦ (hdc h).elim]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, hterm]
      ext d
      simp [Pi.single_apply])
    (by
      apply PiTensorProduct.ext
      ext f
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply, fwd,
        bwd, LinearMap.coe_mk, AddHom.coe_mk, PiTensorProduct.lift.tprod]
      have hf : f = fun e : E ↦ ∑ n : Fin D, (f e).ofLp n • EuclideanSpace.single n (1 : ℂ) := by
        ext e n
        simp [Pi.single_apply]
      conv_rhs => rw [hf]
      rw [(PiTensorProduct.tprod ℂ).map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [edgeTensorMultilinear, MultilinearMap.map_smul_univ])

@[simp]
theorem edgePiTensorEquiv_tprod {E : Type*} [Fintype E] {D : ℕ}
    (f : E → SingleEdgeSpace D) (c : E → Fin D) :
    (edgePiTensorEquiv E D (PiTensorProduct.tprod ℂ f)).ofLp c =
      ∏ e : E, (f e).ofLp (c e) := by
  classical
  simp [edgePiTensorEquiv, edgeTensorMultilinear, PiTensorProduct.lift.tprod]

private def fig1DirMultigraphRow : Fin 4 → Fin 4 → Fin 4
  | 0 => ![3, 1, 0, 2]
  | 1 => ![3, 0, 1, 3]
  | 2 => ![0, 2, 0, 2]
  | 3 => ![0, 0, 0, 2]

/-- Directed multigraph configuration on `4` vertices (`D = 4`) from Fig. 1 (Left,
`classicalGraphs.pdf`). -/
def fig1DirMultigraphConfig : DirMultigraphConfig 4 4 :=
  fun e ↦ fig1DirMultigraphRow e.1 e.2

private def fig1DigraphRow : Fin 4 → Fin 4 → Fin 2
  | 0 => ![1, 1, 1, 0]
  | 1 => ![1, 0, 1, 0]
  | 2 => ![1, 1, 0, 1]
  | 3 => ![1, 0, 1, 1]

/-- Digraph configuration on `4` vertices (`D = 2`) from Fig. 1 (Middle,
`classicalGraphs.pdf`). -/
def fig1DigraphConfig : DirMultigraphConfig 4 2 :=
  fun e ↦ fig1DigraphRow e.1 e.2

/-- Simple graph on `4` vertices (`K_4` minus `{0, 2}`) from Fig. 1 (Right,
`classicalGraphs.pdf`). -/
def fig1SimpleGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 2)
  symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private def fig1DirMultigraphNatRow : Fin 4 → Fin 4 → ℕ
  | 0 => ![3, 1, 0, 2]
  | 1 => ![3, 0, 1, 3]
  | 2 => ![0, 2, 0, 2]
  | 3 => ![0, 0, 0, 2]

private def fig1DigraphNatRow : Fin 4 → Fin 4 → ℕ
  | 0 => ![1, 1, 1, 0]
  | 1 => ![1, 0, 1, 0]
  | 2 => ![1, 1, 0, 1]
  | 3 => ![1, 0, 1, 1]

private def fig1SimpleNatRow : Fin 4 → Fin 4 → ℕ
  | 0 => ![0, 1, 0, 1]
  | 1 => ![1, 0, 1, 1]
  | 2 => ![0, 1, 0, 1]
  | 3 => ![1, 1, 1, 0]

/-- Explicit `4 × 4` adjacency matrices for the three graphs of Fig. 1 (`classicalGraphs.pdf`). -/
def fig1AdjMatrices :
    Matrix (Fin 4) (Fin 4) ℕ × Matrix (Fin 4) (Fin 4) ℕ × Matrix (Fin 4) (Fin 4) ℕ :=
  (Matrix.of fig1DirMultigraphNatRow, Matrix.of fig1DigraphNatRow, Matrix.of fig1SimpleNatRow)

/-- Fig. 1 adjacency-matrix and simple-graph benchmark (`classicalGraphs.pdf`, line 134):
verifies the `4 × 4` directed-multigraph (`D = 4`), digraph (`D = 2`), and simple-graph adjacency
matrices (`adjMatrix ℕ`), the diamond graph edge count `5`, and `|Γ(fig1SimpleGraph)| = 4`. -/
theorem fig1_classicalGraphs_benchmark :
    Matrix.of (fun i j ↦ (fig1DirMultigraphConfig (i, j) : ℕ)) = fig1AdjMatrices.1 ∧
    Matrix.of (fun i j ↦ (fig1DigraphConfig (i, j) : ℕ)) = fig1AdjMatrices.2.1 ∧
    (let _ : DecidableRel fig1SimpleGraph.Adj :=
      fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s(0, 2)));
      fig1SimpleGraph.adjMatrix ℕ = fig1AdjMatrices.2.2) ∧
    Nat.card {e : UndirEdge 4 // simpleGraphEquivConfig 4 fig1SimpleGraph e = 0} = 5 ∧
    Nat.card (simpleGraphAutSubgroup fig1SimpleGraph) = 4 := by
  let _ : DecidableRel fig1SimpleGraph.Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s(0, 2)))
  have h1 : Matrix.of (fun i j ↦ (fig1DirMultigraphConfig (i, j) : ℕ)) = fig1AdjMatrices.1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : Matrix.of (fun i j ↦ (fig1DigraphConfig (i, j) : ℕ)) = fig1AdjMatrices.2.1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : fig1SimpleGraph.adjMatrix ℕ = fig1AdjMatrices.2.2 := by
    ext i j; simp only [SimpleGraph.adjMatrix_apply]; fin_cases i <;> fin_cases j <;> decide
  have h4 : Nat.card {e : UndirEdge 4 // simpleGraphEquivConfig 4 fig1SimpleGraph e = 0} = 5 := by
    have hcard : Fintype.card {p : Fin 4 × Fin 4 // p.1 < p.2 ∧
        fig1SimpleGraph.Adj p.1 p.2} = 5 := by decide
    refine (Nat.card_congr ?_).trans (Nat.card_eq_fintype_card.trans hcard)
    refine
      { toFun := fun ⟨e, he⟩ ↦
          ⟨(undirEdgeEquivOrderedPair 4 e).1, (undirEdgeEquivOrderedPair 4 e).2, ?_⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨(undirEdgeEquivOrderedPair 4).symm ⟨p, hp.1⟩, ?_⟩
        left_inv := fun ⟨e, _⟩ ↦ Subtype.ext ((undirEdgeEquivOrderedPair 4).left_inv e)
        right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (by simp) }
    · rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
        have huv : u ≠ v := by simpa using hs
        simp only [simpleGraphEquivConfig_apply_eq_zero_iff, SimpleGraph.mem_edgeSet] at he
        simp only [undirEdgeEquivOrderedPair, Equiv.coe_fn_mk, sym2MinMax_mk]
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using he
        · exact (huv rfl).elim
        · simpa [min_eq_right hgt.le, max_eq_left hgt.le, SimpleGraph.adj_comm] using he
    · simp only [simpleGraphEquivConfig_apply_eq_zero_iff, SimpleGraph.mem_edgeSet,
        undirEdgeEquivOrderedPair, Equiv.coe_fn_symm_mk]
      exact hp.2
  have h5 : Nat.card (simpleGraphAutSubgroup fig1SimpleGraph) = 4 := by
    have hcard : Fintype.card {π : Equiv.Perm (Fin 4) //
        ∀ i j : Fin 4, fig1SimpleGraph.Adj (π i) (π j) ↔ fig1SimpleGraph.Adj i j} = 4 := by
      decide
    refine (Nat.card_congr ?_).trans (Nat.card_eq_fintype_card.trans hcard)
    exact
      { toFun := fun ⟨π, hπ⟩ ↦ ⟨π, (mem_simpleGraphAutSubgroup_iff_adj _ _).mp hπ⟩
        invFun := fun ⟨π, hπ⟩ ↦ ⟨π, (mem_simpleGraphAutSubgroup_iff_adj _ _).mpr hπ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact ⟨h1, h2, h3, h4, h5⟩

end Papers.arxiv_2509_08296
