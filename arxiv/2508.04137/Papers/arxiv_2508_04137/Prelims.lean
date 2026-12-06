module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priti Prasanna Mondal, M. Rajesh Kannan,
   Fouzul Atik, "When Are Standard Graph Products Isomorphic?", arXiv:2508.04137v1,
   https://arxiv.org/abs/2508.04137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.LexProductMetric
public import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.ProductMatrix
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 2 Preliminaries: Degrees, Connectivity, Diameter, and Adjacency Spectra of Graph Products

This module formalizes all Section 2 preliminary results from *When Are Standard Graph Products
Isomorphic?* (`arXiv:2508.04137v1`) under standard Lean axioms, assembling degree formulas,
connectivity criteria, diameter formulas, and real adjacency spectra for the four standard graph
products: Cartesian (`boxProd`, `□`), Kronecker/direct (`tensorProd`), strong (`strongProd`, `⊠`),
and lexicographic (`lexProd`).

## Main declarations

- **Product vertex degrees and extremal degrees**: `degree_boxProd_pair`,
  `degree_tensorProd_pair`, `degree_strongProd_pair`, `degree_lexProd_pair`,
  `maxDegree_boxProd_eq`, `minDegree_boxProd_eq`, `maxDegree_tensorProd_eq`,
  `minDegree_tensorProd_eq`, `maxDegree_strongProd_eq`, `minDegree_strongProd_eq`.
- **Connectivity of Cartesian and Kronecker products**: `boxProd_connected_iff`,
  `tensorProd_connected_iff_exists_odd_isCycle`,
  `card_connectedComponent_tensorProd_eq_two_of_isBipartite`,
  `fintype_card_connectedComponent_tensorProd_eq_two_of_isBipartite`.
- **Diameters of Cartesian products, cycles, and Kronecker products**: `ediam_boxProd_eq`,
  `diam_boxProd_eq`, `diam_cycleGraph_eq`, `exists_walk_cycleGraph_length_iff`,
  `exists_walk_of_isBipartite_length_iff`, `diam_tensorProd_cycleGraph_of_isBipartite`,
  `diam_tensorProd_cycleGraph_pathGraph`, `diam_tensorProd_cycleGraph_even`,
  `diam_tensorProd_cycleGraph_odd_self`, `diam_tensorProd_cycleGraph_odd_gt`,
  `diam_tensorProd_cycleGraph_odd_lt`, `diam_tensorProd_cycleGraph_odd`.
- **Adjacency spectra of Cartesian and Kronecker products**:
  `charpoly_eq_prod_of_eigenvectorBasis`, `roots_charpoly_of_eigenvectorBasis`,
  `roots_charpoly_of_orthonormalEigenbasis`, `roots_charpoly_adjMatrix_boxProd`,
  `roots_charpoly_adjMatrix_tensorProd`, `toFinset_roots_charpoly_adjMatrix_boxProd`,
  `toFinset_roots_charpoly_adjMatrix_tensorProd`, `range_adjEigenvalues_boxProd`,
  `range_adjEigenvalues_tensorProd`, `exists_equiv_adjEigenvalues_boxProd`,
  `exists_equiv_adjEigenvalues_tensorProd`.

## Source correspondence

Corresponds to Section 2 (`Some preliminary results`) of `main.tex`:
- Theorem 2.1 (`main.tex:102–111`): `degree_boxProd_pair`, `degree_tensorProd_pair`,
  `degree_strongProd_pair`, `degree_lexProd_pair`, together with `maxDegree_*` and `minDegree_*`
  extremal degree lemmas.
- Lemma 2.1 (`main.tex:114–116`): `boxProd_connected_iff`.
- Theorem 2.2 (`main.tex:119–121`): `tensorProd_connected_iff_exists_odd_isCycle`,
  `card_connectedComponent_tensorProd_eq_two_of_isBipartite`,
  `fintype_card_connectedComponent_tensorProd_eq_two_of_isBipartite`.
- Theorem 2.3 (`main.tex:124–126`): `ediam_boxProd_eq`, `diam_boxProd_eq`, and `diam_cycleGraph_eq`.
- Theorem 2.4 (`main.tex:129–143`): `diam_tensorProd_cycleGraph_of_isBipartite`,
  `diam_tensorProd_cycleGraph_pathGraph`, `diam_tensorProd_cycleGraph_even`,
  `diam_tensorProd_cycleGraph_odd_self`, `diam_tensorProd_cycleGraph_odd_gt`,
  `diam_tensorProd_cycleGraph_odd_lt`, `diam_tensorProd_cycleGraph_odd`.
- Theorem 2.5 (`main.tex:148–155`): `charpoly_eq_prod_of_eigenvectorBasis`,
  `roots_charpoly_of_eigenvectorBasis`, `roots_charpoly_of_orthonormalEigenbasis`,
  `roots_charpoly_adjMatrix_boxProd`, `roots_charpoly_adjMatrix_tensorProd`,
  `toFinset_roots_charpoly_adjMatrix_boxProd`, `toFinset_roots_charpoly_adjMatrix_tensorProd`,
  `range_adjEigenvalues_boxProd`, `range_adjEigenvalues_tensorProd`,
  `exists_equiv_adjEigenvalues_boxProd`, `exists_equiv_adjEigenvalues_tensorProd`.

## Formalization Notes

Theorem 2.2 (`main.tex:119–121`) requires nontrivial vertex sets `[Nontrivial V₁] [Nontrivial V₂]`
(excluding single-vertex `K₁`; see `Errata.lean` and `README.md` §1 under Formalization Notes).
-/

public section

namespace Papers.arxiv_2508_04137

open SimpleGraph
open scoped Matrix Polynomial Kronecker

/-! ### 1. Degrees and Extremal Degrees of Standard Graph Products -/

section Degrees

variable {V W : Type*}

/-- Vertex degree in the Cartesian (box) product `G □ H`:
`(G □ H).degree (x, y) = G.degree x + H.degree y`. -/
theorem degree_boxProd_pair (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W)
    [Fintype (G.neighborSet x)] [Fintype (H.neighborSet y)]
    [Fintype ((G □ H).neighborSet (x, y))] :
    (G □ H).degree (x, y) = G.degree x + H.degree y :=
  SimpleGraph.degree_boxProd (x, y)

/-- Vertex degree in the Kronecker (direct) product `G.tensorProd H`:
`(G.tensorProd H).degree (x, y) = G.degree x * H.degree y`. -/
theorem degree_tensorProd_pair (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W)
    [Fintype ((G.tensorProd H).neighborSet (x, y))]
    [Fintype (G.neighborSet x)] [Fintype (H.neighborSet y)] :
    (G.tensorProd H).degree (x, y) = G.degree x * H.degree y :=
  SimpleGraph.degree_tensorProd G H x y

/-- Vertex degree in the strong product `G ⊠ H`:
`(G ⊠ H).degree (x, y) = (G.degree x + 1) * (H.degree y + 1) - 1`. -/
theorem degree_strongProd_pair (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W)
    [Fintype ((G ⊠ H).neighborSet (x, y))]
    [Fintype (G.neighborSet x)] [Fintype (H.neighborSet y)] :
    (G ⊠ H).degree (x, y) = (G.degree x + 1) * (H.degree y + 1) - 1 := by
  rw [SimpleGraph.degree_strongProd]
  have h : (G.degree x + 1) * (H.degree y + 1) =
      G.degree x * H.degree y + G.degree x + H.degree y + 1 := by ring
  omega

/-- Vertex degree in the lexicographic product `G.lexProd H`:
`(G.lexProd H).degree (x, y) = Fintype.card W * G.degree x + H.degree y`. -/
theorem degree_lexProd_pair (G : SimpleGraph V) (H : SimpleGraph W) (x : V) (y : W)
    [Fintype W] [Fintype (G.neighborSet x)] [Fintype (H.neighborSet y)]
    [Fintype ((G.lexProd H).neighborSet (x, y))] :
    (G.lexProd H).degree (x, y) = Fintype.card W * G.degree x + H.degree y :=
  SimpleGraph.degree_lexProd G H (x, y)

/-- Maximum degree of the Cartesian (box) product `G □ H` on nonempty finite vertex types:
`(G □ H).maxDegree = G.maxDegree + H.maxDegree`. -/
theorem maxDegree_boxProd_eq (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G □ H).Adj] :
    (G □ H).maxDegree = G.maxDegree + H.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun p ↦ ?_
    rw [degree_boxProd_pair]
    exact Nat.add_le_add (G.degree_le_maxDegree p.1) (H.degree_le_maxDegree p.2)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    calc G.maxDegree + H.maxDegree
        = G.degree v + H.degree w := by rw [hv, hw]
      _ = (G □ H).degree (v, w) := (degree_boxProd_pair G H v w).symm
      _ ≤ (G □ H).maxDegree := by convert (G □ H).degree_le_maxDegree (v, w)

/-- Minimum degree of the Cartesian (box) product `G □ H` on nonempty finite vertex types:
`(G □ H).minDegree = G.minDegree + H.minDegree`. -/
theorem minDegree_boxProd_eq (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G □ H).Adj] :
    (G □ H).minDegree = G.minDegree + H.minDegree := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
    calc (G □ H).minDegree
        ≤ (G □ H).degree (v, w) := by convert (G □ H).minDegree_le_degree (v, w)
      _ = G.degree v + H.degree w := degree_boxProd_pair G H v w
      _ = G.minDegree + H.minDegree := by rw [hv, hw]
  · refine le_minDegree_of_forall_le_degree _ _ fun p ↦ ?_
    rw [degree_boxProd_pair]
    exact Nat.add_le_add (G.minDegree_le_degree p.1) (H.minDegree_le_degree p.2)

/-- Maximum degree of the Kronecker (direct) product `G.tensorProd H` on nonempty finite vertex
types: `(G.tensorProd H).maxDegree = G.maxDegree * H.maxDegree`. -/
theorem maxDegree_tensorProd_eq (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.tensorProd H).Adj] :
    (G.tensorProd H).maxDegree = G.maxDegree * H.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun p ↦ ?_
    rw [degree_tensorProd_pair]
    exact Nat.mul_le_mul (G.degree_le_maxDegree p.1) (H.degree_le_maxDegree p.2)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    calc G.maxDegree * H.maxDegree
        = G.degree v * H.degree w := by rw [hv, hw]
      _ = (G.tensorProd H).degree (v, w) := (degree_tensorProd_pair G H v w).symm
      _ ≤ (G.tensorProd H).maxDegree := (G.tensorProd H).degree_le_maxDegree (v, w)

/-- Minimum degree of the Kronecker (direct) product `G.tensorProd H` on nonempty finite vertex
types: `(G.tensorProd H).minDegree = G.minDegree * H.minDegree`. -/
theorem minDegree_tensorProd_eq (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.tensorProd H).Adj] :
    (G.tensorProd H).minDegree = G.minDegree * H.minDegree := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
    calc (G.tensorProd H).minDegree
        ≤ (G.tensorProd H).degree (v, w) := (G.tensorProd H).minDegree_le_degree (v, w)
      _ = G.degree v * H.degree w := degree_tensorProd_pair G H v w
      _ = G.minDegree * H.minDegree := by rw [hv, hw]
  · refine le_minDegree_of_forall_le_degree _ _ fun p ↦ ?_
    rw [degree_tensorProd_pair]
    exact Nat.mul_le_mul (G.minDegree_le_degree p.1) (H.minDegree_le_degree p.2)

/-- Maximum degree of the strong product `G ⊠ H` on nonempty finite vertex types:
`(G ⊠ H).maxDegree = (G.maxDegree + 1) * (H.maxDegree + 1) - 1`. -/
theorem maxDegree_strongProd_eq (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊠ H).Adj] :
    (G ⊠ H).maxDegree = (G.maxDegree + 1) * (H.maxDegree + 1) - 1 := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun p ↦ ?_
    rw [degree_strongProd_pair]
    exact Nat.sub_le_sub_right
      (Nat.mul_le_mul (Nat.add_le_add_right (G.degree_le_maxDegree p.1) 1)
        (Nat.add_le_add_right (H.degree_le_maxDegree p.2) 1)) 1
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    calc (G.maxDegree + 1) * (H.maxDegree + 1) - 1
        = (G.degree v + 1) * (H.degree w + 1) - 1 := by rw [hv, hw]
      _ = (G ⊠ H).degree (v, w) := (degree_strongProd_pair G H v w).symm
      _ ≤ (G ⊠ H).maxDegree := (G ⊠ H).degree_le_maxDegree (v, w)

/-- Minimum degree of the strong product `G ⊠ H` on nonempty finite vertex types:
`(G ⊠ H).minDegree = (G.minDegree + 1) * (H.minDegree + 1) - 1`. -/
theorem minDegree_strongProd_eq (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊠ H).Adj] :
    (G ⊠ H).minDegree = (G.minDegree + 1) * (H.minDegree + 1) - 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
    calc (G ⊠ H).minDegree
        ≤ (G ⊠ H).degree (v, w) := (G ⊠ H).minDegree_le_degree (v, w)
      _ = (G.degree v + 1) * (H.degree w + 1) - 1 := degree_strongProd_pair G H v w
      _ = (G.minDegree + 1) * (H.minDegree + 1) - 1 := by rw [hv, hw]
  · refine le_minDegree_of_forall_le_degree _ _ fun p ↦ ?_
    rw [degree_strongProd_pair]
    exact Nat.sub_le_sub_right
      (Nat.mul_le_mul (Nat.add_le_add_right (G.minDegree_le_degree p.1) 1)
        (Nat.add_le_add_right (H.minDegree_le_degree p.2) 1)) 1

end Degrees

/-! ### 2. Connectivity of Cartesian and Kronecker Products -/

section Connectivity

/-- A Cartesian (box) product `G □ H` is connected if and only if both `G` and `H` are connected.
-/
theorem boxProd_connected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    (G □ H).Connected ↔ G.Connected ∧ H.Connected :=
  SimpleGraph.connected_boxProd

/-- **Weichsel's theorem**: for connected graphs `G₁` and `G₂` on at least two vertices,
`G₁.tensorProd G₂` is connected if and only if at least one of `G₁` or `G₂` contains an odd
simple cycle. -/
theorem tensorProd_connected_iff_exists_odd_isCycle {V₁ V₂ : Type*} [Nontrivial V₁] [Nontrivial V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    (G₁.tensorProd G₂).Connected ↔
      (∃ (u : V₁) (c : G₁.Walk u u), c.IsCycle ∧ Odd c.length) ∨
        (∃ (v : V₂) (c : G₂.Walk v v), c.IsCycle ∧ Odd c.length) := by
  rw [tensorProd_connected_iff h₁ h₂, isBipartite_iff_not_exists_odd_isCycle,
    isBipartite_iff_not_exists_odd_isCycle, not_not, not_not]

/-- If `G₁` and `G₂` are connected bipartite graphs on at least two vertices, then
`G₁.tensorProd G₂` has exactly two connected components (measured via `Nat.card`). -/
theorem card_connectedComponent_tensorProd_eq_two_of_isBipartite {V₁ V₂ : Type*}
    [Nontrivial V₁] [Nontrivial V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (hb₁ : G₁.IsBipartite) (hb₂ : G₂.IsBipartite) :
    Nat.card (G₁.tensorProd G₂).ConnectedComponent = 2 :=
  card_connectedComponent_tensorProd_of_isBipartite h₁ h₂ hb₁ hb₂

/-- Finite-type cardinality version of `card_connectedComponent_tensorProd_eq_two_of_isBipartite`.
-/
theorem fintype_card_connectedComponent_tensorProd_eq_two_of_isBipartite {V₁ V₂ : Type*}
    [Nontrivial V₁] [Nontrivial V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (hb₁ : G₁.IsBipartite) (hb₂ : G₂.IsBipartite)
    [Fintype (G₁.tensorProd G₂).ConnectedComponent] :
    Fintype.card (G₁.tensorProd G₂).ConnectedComponent = 2 := by
  rw [← Nat.card_eq_fintype_card,
    card_connectedComponent_tensorProd_eq_two_of_isBipartite h₁ h₂ hb₁ hb₂]

end Connectivity

/-! ### 3. Diameter of Cartesian Products, Cycles, and Kronecker Products -/

section Diameter

/-- The extended diameter of the Cartesian (box) product of two finite connected graphs equals the
sum of their extended diameters. -/
theorem ediam_boxProd_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G □ H).ediam = G.ediam + H.ediam := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun x y ↦ ?_
    rw [edist_boxProd]
    exact add_le_add edist_le_ediam edist_le_ediam
  · obtain ⟨u₁, u₂, hu⟩ := G.exists_edist_eq_ediam_of_finite
    obtain ⟨v₁, v₂, hv⟩ := H.exists_edist_eq_ediam_of_finite
    calc G.ediam + H.ediam
        = G.edist u₁ u₂ + H.edist v₁ v₂ := by rw [hu, hv]
      _ = (G □ H).edist (u₁, v₁) (u₂, v₂) := (edist_boxProd (u₁, v₁) (u₂, v₂)).symm
      _ ≤ (G □ H).ediam := edist_le_ediam

/-- The diameter of the Cartesian (box) product of two finite connected graphs equals the sum of
their diameters: `(G □ H).diam = G.diam + H.diam`. -/
theorem diam_boxProd_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G □ H).diam = G.diam + H.diam := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  have hGtop : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have hHtop : H.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hH
  rw [diam, ediam_boxProd_eq hG hH, ENat.toNat_add hGtop hHtop]
  rfl

private lemma connected_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

private lemma isBipartite_pathGraph (n : ℕ) : (pathGraph n).IsBipartite := by
  refine ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} hadj hcol ↦ ?_⟩
  have hstep := pathGraph_adj.mp hadj
  have hmod := Fin.mk.inj hcol
  omega

private lemma natAbs_sub_le_walk_length_pathGraph {n : ℕ} {u v : Fin n}
    (w : (pathGraph n).Walk u v) :
    (u.val : ℤ) - v.val ≤ w.length ∧ (v.val : ℤ) - u.val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep := pathGraph_adj.mp hadj
    rw [Walk.length_cons]
    omega

private lemma exists_walk_pathGraph_of_le {n : ℕ} :
    ∀ k : ℕ, ∀ u v : Fin n, u.val ≤ v.val → v.val - u.val = k →
      ∃ w : (pathGraph n).Walk u v, w.length = k
  | 0, u, v, hle, hsub => by
    have huv : u = v := Fin.ext (by omega)
    subst huv
    exact ⟨.nil, rfl⟩
  | k + 1, u, v, hle, hsub => by
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj u u' := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨w', hw'⟩ := exists_walk_pathGraph_of_le k u' v (by simp [u']; omega)
      (by simp [u']; omega)
    exact ⟨Walk.cons hadj w', by simp [hw']⟩

private lemma diam_pathGraph (n : ℕ) : (pathGraph n).diam = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [diam_eq_zero_of_not_connected]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
    have hfin : (pathGraph n).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
    refine le_antisymm ?_ ?_
    · obtain ⟨u, v, huv⟩ := (pathGraph n).exists_dist_eq_diam
      rw [← huv]
      rcases le_total u.val v.val with hle | hle
      · obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_le (v.val - u.val) u v hle rfl
        exact (dist_le w).trans (by omega)
      · obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_le (u.val - v.val) v u hle rfl
        exact (dist_le w.reverse).trans (by simp [hw]; omega)
    · let u₀ : Fin n := ⟨0, hn⟩
      let v₀ : Fin n := ⟨n - 1, by omega⟩
      obtain ⟨w, hw⟩ := (hconn u₀ v₀).exists_walk_length_eq_dist
      have hsub := (natAbs_sub_le_walk_length_pathGraph w).2
      have hlen : n - 1 ≤ w.length := by
        have hu₀ : u₀.val = 0 := rfl
        have hv₀ : v₀.val = n - 1 := rfl
        omega
      exact hlen.trans (hw.symm ▸ dist_le_diam hfin)

/-- Circular shortest-path distance on `Fin n`: `min (j - i).val (i - j).val`. -/
@[expose, nolint defsWithUnderscore]
def cycleDist (n : ℕ) (i j : Fin n) : ℕ := min (j - i).val (i - j).val

lemma cycleDist_def (n : ℕ) (i j : Fin n) :
    cycleDist n i j = min (j - i).val (i - j).val := rfl

@[simp, grind =]
lemma cycleDist_self {n : ℕ} (i : Fin n) : cycleDist n i i = 0 := by
  have : NeZero n := i.neZero
  simp [cycleDist_def]

private lemma cycleDist_le_half {n : ℕ} (i j : Fin n) : cycleDist n i j ≤ n / 2 := by
  rcases eq_or_ne i j with rfl | hne
  · simp
  · rw [cycleDist_def]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Fin.coe_sub_iff_le.mpr hlt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hlt
      omega
    · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hgt
      omega

private lemma cycleDist_zero_step_le {n : ℕ} [NeZero n] (x : Fin n) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 ∧
      min x.val (-x).val ≤ min (x + 1).val (-(x + 1)).val + 1 := by
  have hn : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1; simp [Subsingleton.elim x 0]
  · have h2 : 1 < n := by omega
    have hneg : ∀ y : Fin n, (-y).val = if y.val = 0 then 0 else n - y.val := fun y ↦ by
      rw [Fin.val_neg]; split_ifs with h1 h2' h2'
      · rfl
      · exact (h2' (by simp [h1])).elim
      · exact (h1 (Fin.ext h2')).elim
      · rfl
    have hadd : (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
      rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt h2]
      by_cases h : x.val + 1 < n
      · simp [h, Nat.mod_eq_of_lt h]
      · have hlast : x.val + 1 = n := by omega
        simp [hlast]
    rw [hneg x, hneg (x + 1), hadd]
    by_cases h : x.val + 1 < n
    · have hne : x.val + 1 ≠ 0 := by omega
      simp only [h, hne, ↓reduceIte]
      by_cases hx0 : x.val = 0 <;> simp only [hx0, ↓reduceIte] <;> omega
    · have hlast : x.val + 1 = n := by omega
      have hx0 : x.val ≠ 0 := by omega
      simp only [h, hx0, ↓reduceIte]
      omega

private lemma cycleDist_le_walk_length {n : ℕ} {i j : Fin n} (w : (cycleGraph n).Walk i j) :
    cycleDist n i j ≤ w.length := by
  have : NeZero n := i.neZero
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · have h := (cycleDist_zero_step_le (c - (a + 1))).1
      have hsub : c - (a + 1) + 1 = c - a := by abel
      have hneg1 : -(c - a) = a - c := by abel
      have hneg2 : -(c - (a + 1)) = a + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)
    · have h := (cycleDist_zero_step_le (c - (b + 1))).2
      have hsub : c - (b + 1) + 1 = c - b := by abel
      have hneg1 : -(c - b) = b - c := by abel
      have hneg2 : -(c - (b + 1)) = b + 1 - c := by abel
      rw [hsub, hneg1, hneg2] at h
      exact h.trans (Nat.add_le_add_right ih 1)

private lemma exists_walk_cycleGraph_add_nat {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∀ (k : ℕ) (u : Fin m), ∃ w : (cycleGraph m).Walk u (u + Fin.ofNat m k), w.length = k
  | 0, u => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | k + 1, u => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_add_nat hm k (u + 1)
    have hadj : (cycleGraph m).Adj u (u + 1) := TauCeti.cycleGraph_adj_add_one hm u
    have hEq : u + 1 + Fin.ofNat m k = u + Fin.ofNat m (k + 1) := by
      rw [add_assoc]; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m),
        Nat.add_mod_mod, Nat.add_comm 1 k]
    exact ⟨(Walk.cons hadj w').copy rfl hEq, by simp [hw']⟩

private lemma edist_cycleGraph {n : ℕ} (i j : Fin n) :
    (cycleGraph n).edist i j = cycleDist n i j := by
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (cycleDist_le_walk_length w))
  match n with
  | 0 => exact i.elim0
  | 1 => obtain rfl := Subsingleton.elim i j; simp
  | 2 =>
    rw [cycleGraph_two_eq_top]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · rw [edist_top_of_ne hne, cycleDist_def]; fin_cases i <;> fin_cases j <;> simp_all
  | m + 3 =>
    have : NeZero (m + 3) := ⟨by omega⟩
    have hn : 3 ≤ m + 3 := by omega
    have h1 : (cycleGraph (m + 3)).edist i j ≤ (j - i).val := by
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (j - i).val i
      have hEq : i + Fin.ofNat (m + 3) (j - i).val = j := by
        have hfin : Fin.ofNat (m + 3) (j - i).val = j - i := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq)).trans_eq (by simp [hw])
    have h2 : (cycleGraph (m + 3)).edist i j ≤ (i - j).val := by
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (i - j).val j
      have hEq : j + Fin.ofNat (m + 3) (i - j).val = i := by
        have hfin : Fin.ofNat (m + 3) (i - j).val = i - j := by ext; simp
        rw [hfin, add_sub_cancel]
      exact (edist_le (w.copy rfl hEq).reverse).trans_eq (by simp [hw])
    rw [cycleDist_def]
    exact le_min h1 h2

private lemma dist_cycleGraph {n : ℕ} (i j : Fin n) :
    (cycleGraph n).dist i j = cycleDist n i j := by
  rw [SimpleGraph.dist, edist_cycleGraph, ENat.toNat_natCast]

/-- For `1 ≤ n`, the cycle graph `cycleGraph n` has diameter `n / 2`. -/
theorem diam_cycleGraph_eq {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).diam = n / 2 := by
  have : NeZero n := ⟨by omega⟩
  have hconn := connected_cycleGraph hn
  have hfin : (cycleGraph n).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := (cycleGraph n).exists_dist_eq_diam
    rw [← huv, dist_cycleGraph]
    exact cycleDist_le_half u v
  · let u₀ : Fin n := ⟨0, hn⟩
    let v₀ : Fin n := ⟨n / 2, by omega⟩
    have hu₀ : u₀ = 0 := rfl
    have hv₀ : v₀.val = n / 2 := rfl
    have hdist : (cycleGraph n).dist u₀ v₀ = n / 2 := by
      rw [dist_cycleGraph, cycleDist_def, hu₀, sub_zero, zero_sub, Fin.val_neg]
      simp only [Fin.ext_iff, Fin.val_zero, hv₀]
      split_ifs <;> omega
    exact hdist ▸ dist_le_diam hfin

private def walkOfTensorProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {x y : V × W}, (G.tensorProd H).Walk x y → G.Walk x.1 y.1
  | _, _, .nil => .nil
  | _, _, .cons h w => .cons (tensorProd_adj.mp h).1 (walkOfTensorProdLeft w)

private lemma length_walkOfTensorProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} (w : (G.tensorProd H).Walk x y) :
    (walkOfTensorProdLeft w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [walkOfTensorProdLeft, ih]

private def walkOfTensorProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {x y : V × W}, (G.tensorProd H).Walk x y → H.Walk x.2 y.2
  | _, _, .nil => .nil
  | _, _, .cons h w => .cons (tensorProd_adj.mp h).2 (walkOfTensorProdRight w)

private lemma length_walkOfTensorProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} (w : (G.tensorProd H).Walk x y) :
    (walkOfTensorProdRight w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [walkOfTensorProdRight, ih]

private def walkTensorProdPair {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {u₀ u₁ : V} {w₀ w₁ : W} :
    ∀ (p : G.Walk u₀ u₁) (q : H.Walk w₀ w₁),
      p.length = q.length → {r : (G.tensorProd H).Walk (u₀, w₀) (u₁, w₁) // r.length = p.length}
  | .nil, .nil, _ => ⟨.nil, rfl⟩
  | .nil, .cons _ _, h => by simp at h
  | .cons _ _, .nil, h => by simp at h
  | .cons hp p', .cons hq q', hlen =>
    have hsub : p'.length = q'.length := by simpa [Walk.length_cons] using hlen
    let r' := walkTensorProdPair p' q' hsub
    ⟨Walk.cons (tensorProd_adj.mpr ⟨hp, hq⟩) r'.1, by rw [Walk.length_cons, Walk.length_cons, r'.2]⟩

private lemma exists_walk_tensorProd_length_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (u₁ u₂ : V) (w₁ w₂ : W) (L : ℕ) :
    (∃ r : (G.tensorProd H).Walk (u₁, w₁) (u₂, w₂), r.length = L) ↔
      (∃ p : G.Walk u₁ u₂, p.length = L) ∧ (∃ q : H.Walk w₁ w₂, q.length = L) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨⟨walkOfTensorProdLeft r, by rw [length_walkOfTensorProdLeft, hr]⟩,
      ⟨walkOfTensorProdRight r, by rw [length_walkOfTensorProdRight, hr]⟩⟩,
    fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_⟩
  obtain ⟨r, hr⟩ := walkTensorProdPair p q (hp.trans hq.symm)
  exact ⟨r, hr.trans hp⟩

private def walkTwoStepLoop {V : Type*} {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    (k : ℕ) → {w : G.Walk a a // w.length = 2 * k}
  | 0 => ⟨.nil, rfl⟩
  | k + 1 =>
    let w' := walkTwoStepLoop hab k
    ⟨.cons hab (.cons hab.symm w'.1), by rw [Walk.length_cons, Walk.length_cons, w'.2]; omega⟩

private lemma exists_walk_append_twoStep_of_le_of_mod_eq {V : Type*} {G : SimpleGraph V}
    {u v : V} (w₀ : G.Walk u v) {b : V} (hub : G.Adj u b) {L : ℕ}
    (hle : w₀.length ≤ L) (hpar : L % 2 = w₀.length % 2) :
    ∃ w : G.Walk u v, w.length = L := by
  obtain ⟨loop, hloop⟩ := walkTwoStepLoop hub ((L - w₀.length) / 2)
  refine ⟨loop.append w₀, ?_⟩
  rw [Walk.length_append, hloop]
  omega

private lemma cycleGraph_walk_int_lift {m : ℕ} (hm : 3 ≤ m) {u v : Fin m}
    (p : (cycleGraph m).Walk u v) :
    ∃ z : ℤ, z.natAbs ≤ p.length ∧ (p.length - z.natAbs) % 2 = 0 ∧
      ((u.val : ℤ) + z) % (m : ℤ) = (v.val : ℤ) := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : (0 : ℤ) < m := by omega
  induction p with
  | @nil u₀ =>
    refine ⟨0, by simp, by simp, ?_⟩
    simpa using Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast u₀.isLt)
  | @cons a b c hadj p' ih =>
    obtain ⟨z', hzle, hzpar, hmod⟩ := ih
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with hba | hab
    · refine ⟨z' + 1, ?_, ?_, ?_⟩
      · rw [Walk.length_cons]; omega
      · rw [Walk.length_cons]; omega
      · have hb : (b.val : ℤ) = ((a.val : ℤ) + 1) % (m : ℤ) := by
          have : b.val = (a.val + 1) % m := by
            rw [hba, Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
          exact_mod_cast this
        rw [hb, Int.emod_add_emod] at hmod
        simpa [add_assoc, add_comm (1 : ℤ) z'] using hmod
    · refine ⟨z' - 1, ?_, ?_, ?_⟩
      · rw [Walk.length_cons]; omega
      · rw [Walk.length_cons]; omega
      · have ha : (a.val : ℤ) = ((b.val : ℤ) + 1) % (m : ℤ) := by
          have : a.val = (b.val + 1) % m := by
            rw [hab, Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
          exact_mod_cast this
        rw [ha, Int.emod_add_emod]
        simpa [add_assoc, add_sub_cancel] using hmod

private lemma exists_walk_cycleGraph_arc {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    ∃ p : (cycleGraph m).Walk u v, p.length = cycleDist m u v := by
  have : NeZero m := ⟨by omega⟩
  have hconn := connected_cycleGraph (by omega : 1 ≤ m)
  obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
  exact ⟨p, hp.trans (dist_cycleGraph u v)⟩

private lemma exists_walk_cycleGraph_compl_arc {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    ∃ p : (cycleGraph m).Walk u v, p.length = m - cycleDist m u v := by
  have : NeZero m := ⟨by omega⟩
  rcases eq_or_ne u v with rfl | huv
  · rw [cycleDist_self, Nat.sub_zero]
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hm m u
    have hEq : u + Fin.ofNat m m = u := by
      ext; simp
    exact ⟨w.copy rfl hEq, by simp [hw]⟩
  · have hsum : (v - u).val + (u - v).val = m := by
      have hne : (v - u).val ≠ 0 := fun h ↦ huv (sub_eq_zero.mp (Fin.ext h)).symm
      have hneg : u - v = -(v - u) := by abel
      rw [hneg, Fin.val_neg]
      split_ifs with h0
      · exact absurd (congrArg Fin.val h0) hne
      · have hlt := (v - u).isLt; omega
    rcases le_total (v - u).val (u - v).val with hle | hle
    · have hd : m - cycleDist m u v = (u - v).val := by
        rw [cycleDist_def, min_eq_left hle]; omega
      rw [hd]
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hm (u - v).val v
      have hEq : v + Fin.ofNat m (u - v).val = u := by
        have hfin : Fin.ofNat m (u - v).val = u - v := by ext; simp
        rw [hfin, add_sub_cancel]
      exact ⟨(w.copy rfl hEq).reverse, by simp [hw]⟩
    · have hd : m - cycleDist m u v = (v - u).val := by
        rw [cycleDist_def, min_eq_right hle]; omega
      rw [hd]
      obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hm (v - u).val u
      have hEq : u + Fin.ofNat m (v - u).val = v := by
        have hfin : Fin.ofNat m (v - u).val = v - u := by ext; simp
        rw [hfin, add_sub_cancel]
      exact ⟨w.copy rfl hEq, by simp [hw]⟩

private lemma cycleDist_int_cong {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    ((u.val : ℤ) + (cycleDist m u v : ℤ)) % (m : ℤ) = (v.val : ℤ) ∨
      ((u.val : ℤ) - (cycleDist m u v : ℤ)) % (m : ℤ) = (v.val : ℤ) := by
  have : NeZero m := ⟨by omega⟩
  have hmod_v : (v.val : ℤ) % (m : ℤ) = (v.val : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast v.isLt)
  rcases le_total (v - u).val (u - v).val with hle | hle
  · left
    rw [cycleDist_def, min_eq_left hle, Fin.intCast_val_sub_eq_sub_add_ite]
    split_ifs
    · simpa [add_sub_cancel] using hmod_v
    · have hsum : (u.val : ℤ) + ((v.val : ℤ) - u.val + m) = (v.val : ℤ) + (m : ℤ) := by ring
      rw [hsum, Int.add_emod_right]
      exact hmod_v
  · right
    rw [cycleDist_def, min_eq_right hle, Fin.intCast_val_sub_eq_sub_add_ite]
    split_ifs
    · simpa [sub_sub_cancel] using hmod_v
    · have hsum : (u.val : ℤ) - ((u.val : ℤ) - v.val + m) = (v.val : ℤ) + (-1) * (m : ℤ) := by
        ring
      rw [hsum, Int.add_mul_emod_self_right]
      exact hmod_v

private lemma walk_length_cases_of_int_cong {m L d : ℕ} (hodd : Odd m) (hdle : d ≤ m / 2)
    (z c k : ℤ) (hc : c = (d : ℤ) ∨ c = -(d : ℤ)) (hzle : z.natAbs ≤ L)
    (hzpar : (L - z.natAbs) % 2 = 0) (hzk : z = c + k * m) :
    (d ≤ L ∧ L % 2 = d % 2) ∨ (m - d ≤ L ∧ L % 2 = (m - d) % 2) := by
  have ⟨t, htm⟩ := hodd
  have hdle' : d ≤ t := by omega
  have hz_nat_mod : (z % 2) = ((z.natAbs : ℤ) % 2) := by
    rcases Int.natAbs_eq z with h | h <;> omega
  have hL_mod : (L : ℤ) % 2 = z % 2 := by omega
  rcases eq_or_ne k 0 with rfl | hk0
  · left
    have hmod_z : z % 2 = (d : ℤ) % 2 := by
      rw [hzk]; rcases hc with rfl | rfl <;> omega
    refine ⟨?_, by exact_mod_cast hL_mod.trans hmod_z⟩
    rcases hc with rfl | rfl <;> omega
  · have hzab : m - d ≤ z.natAbs := by
      rcases le_or_gt k (-1) with hkneg | hkpos
      · have hkm : k * (m : ℤ) ≤ -(m : ℤ) := by
          simpa using Int.mul_le_mul_of_nonneg_right hkneg (by positivity : (0 : ℤ) ≤ m)
        rcases hc with rfl | rfl <;> omega
      · have hk1 : 1 ≤ k := by omega
        have hkm : (m : ℤ) ≤ k * (m : ℤ) := by
          simpa using Int.mul_le_mul_of_nonneg_right hk1 (by positivity : (0 : ℤ) ≤ m)
        rcases hc with rfl | rfl <;> omega
    have hm_sub_le : m - d ≤ L := by omega
    have hd_le_L : d ≤ L := by omega
    rcases Int.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
    · left
      have h2 : (s + s) * (m : ℤ) = 2 * (s * m) := by ring
      have hmod_z : z % 2 = (d : ℤ) % 2 := by
        rw [hzk, hs, h2]; rcases hc with rfl | rfl <;> omega
      exact ⟨hd_le_L, by exact_mod_cast hL_mod.trans hmod_z⟩
    · right
      have h2 : (2 * s + 1) * (m : ℤ) = 2 * (s * m) + (2 * t + 1) := by
        rw [htm]; push_cast; ring
      have hmd : ((m - d : ℕ) : ℤ) = 2 * t + 1 - d := by omega
      have hmod_z : z % 2 = ((m - d : ℕ) : ℤ) % 2 := by
        rw [hzk, hs, h2, hmd]; rcases hc with rfl | rfl <;> omega
      exact ⟨hm_sub_le, by exact_mod_cast hL_mod.trans hmod_z⟩

/-- Exact characterization of walk lengths in an odd cycle `cycleGraph m` (`3 ≤ m`, `Odd m`):
a walk from `u` to `v` of length `L` exists if and only if either `d ≤ L` with `L % 2 = d % 2` or
`m - d ≤ L` with `L % 2 = (m - d) % 2`, where `d = cycleDist m u v`. -/
theorem exists_walk_cycleGraph_length_iff {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (u v : Fin m) (L : ℕ) :
    (∃ p : (cycleGraph m).Walk u v, p.length = L) ↔
      (cycleDist m u v ≤ L ∧ L % 2 = cycleDist m u v % 2) ∨
        (m - cycleDist m u v ≤ L ∧ L % 2 = (m - cycleDist m u v) % 2) := by
  have : NeZero m := ⟨by omega⟩
  have hadj : (cycleGraph m).Adj u (u + 1) := TauCeti.cycleGraph_adj_add_one hm u
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨z, hzle, hzpar, hzmod⟩ := cycleGraph_walk_int_lift hm p
    have hdle : cycleDist m u v ≤ m / 2 := cycleDist_le_half u v
    have hzdvd : ∀ c : ℤ, ((u.val : ℤ) + c) % (m : ℤ) = (v.val : ℤ) →
        ∃ k : ℤ, z = c + k * (m : ℤ) := fun c hc ↦ by
      have hdiff : (m : ℤ) ∣ (z - c) := by
        rw [Int.dvd_iff_emod_eq_zero]
        have h1 : (((u.val : ℤ) + z) - ((u.val : ℤ) + c)) % (m : ℤ) = 0 := by
          rw [Int.sub_emod, hzmod, hc, sub_self, Int.zero_emod]
        simpa [add_sub_add_left_eq_sub] using h1
      obtain ⟨k, hk⟩ := hdiff
      exact ⟨k, by linarith⟩
    rcases cycleDist_int_cong hm u v with hplus | hminus
    · obtain ⟨k, hk⟩ := hzdvd (cycleDist m u v : ℤ) hplus
      exact walk_length_cases_of_int_cong hodd hdle z _ k (Or.inl rfl)
        (hp ▸ hzle) (hp ▸ hzpar) hk
    · obtain ⟨k, hk⟩ := hzdvd (-(cycleDist m u v : ℤ))
        (by simpa [sub_eq_add_neg] using hminus)
      exact walk_length_cases_of_int_cong hodd hdle z _ k (Or.inr rfl)
        (hp ▸ hzle) (hp ▸ hzpar) hk
  · rcases h with ⟨hle, hpar⟩ | ⟨hle, hpar⟩
    · obtain ⟨p₀, hp₀⟩ := exists_walk_cycleGraph_arc hm u v
      exact exists_walk_append_twoStep_of_le_of_mod_eq p₀ hadj (hp₀.symm ▸ hle) (hp₀.symm ▸ hpar)
    · obtain ⟨p₀, hp₀⟩ := exists_walk_cycleGraph_compl_arc hm u v
      exact exists_walk_append_twoStep_of_le_of_mod_eq p₀ hadj (hp₀.symm ▸ hle) (hp₀.symm ▸ hpar)

/-- Exact characterization of walk lengths in a connected bipartite graph `H` on at least two
vertices: a walk from `w₁` to `w₂` of length `L` exists if and only if `H.dist w₁ w₂ ≤ L` and
`L % 2 = H.dist w₁ w₂ % 2`. -/
theorem exists_walk_of_isBipartite_length_iff {W : Type*} [Nontrivial W] {H : SimpleGraph W}
    (hH : H.Connected) (hbip : H.IsBipartite) (w₁ w₂ : W) (L : ℕ) :
    (∃ q : H.Walk w₁ w₂, q.length = L) ↔
      H.dist w₁ w₂ ≤ L ∧ L % 2 = H.dist w₁ w₂ % 2 := by
  classical
  obtain ⟨q₀, hq₀⟩ := (hH w₁ w₂).exists_walk_length_eq_dist
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨hq ▸ dist_le q, ?_⟩, fun ⟨hle, hpar⟩ ↦ ?_⟩
  · let c : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv hbip.some
    have hev : Even q.length ↔ Even q₀.length :=
      (c.even_length_iff_congr q).trans (c.even_length_iff_congr q₀).symm
    simp only [Nat.even_iff] at hev
    rw [hq, hq₀] at hev
    omega
  · obtain ⟨w', hw'⟩ := hH.neighborSet_nonempty w₁
    exact exists_walk_append_twoStep_of_le_of_mod_eq q₀ hw' (hq₀.symm ▸ hle) (hq₀.symm ▸ hpar)

/-- For an odd cycle `cycleGraph m` (`3 ≤ m`, `Odd m`) and a finite connected bipartite graph `H`
with `1 ≤ H.diam`, the diameter of `(cycleGraph m).tensorProd H` equals `max m H.diam`. -/
theorem diam_tensorProd_cycleGraph_of_isBipartite {W : Type*} [Finite W] {m : ℕ}
    (hm : 3 ≤ m) (hodd : Odd m) {H : SimpleGraph W} (hH : H.Connected) (hbip : H.IsBipartite)
    (hr : 1 ≤ H.diam) :
    ((cycleGraph m).tensorProd H).diam = max m H.diam := by
  have hdiam_ne : H.diam ≠ 0 := by omega
  have : Nontrivial W := nontrivial_of_diam_ne_zero hdiam_ne
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hCnb : ¬ (cycleGraph m).IsBipartite := by
    rw [isBipartite_cycleGraph_iff hm, Nat.not_even_iff_odd]
    exact hodd
  have hprod_conn : ((cycleGraph m).tensorProd H).Connected :=
    tensorProd_connected_of_not_isBipartite (connected_cycleGraph (by omega)) hH (Or.inl hCnb)
  have hediam_ne : ((cycleGraph m).tensorProd H).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp hprod_conn
  have hH_ediam : H.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hH
  refine le_antisymm ?_ ?_
  · obtain ⟨x, y, hxy⟩ := ((cycleGraph m).tensorProd H).exists_dist_eq_diam
    rw [← hxy]
    let dC := cycleDist m x.1 y.1
    let dH := H.dist x.2 y.2
    have hdC : dC ≤ m / 2 := cycleDist_le_half x.1 y.1
    have hdH : dH ≤ H.diam := dist_le_diam hH_ediam
    by_cases hpar : dC % 2 = dH % 2
    · have hwalk : ∃ r : ((cycleGraph m).tensorProd H).Walk x y, r.length = max dC dH := by
        have h1 : (max dC dH) % 2 = cycleDist m x.1 y.1 % 2 := by
          rcases le_total dC dH with h | h <;> simp [h, dC, dH, hpar]
        have h2 : (max dC dH) % 2 = H.dist x.2 y.2 % 2 := by
          rcases le_total dC dH with h | h <;> simp [h, dC, dH, hpar]
        rw [exists_walk_tensorProd_length_iff, exists_walk_cycleGraph_length_iff hm hodd,
          exists_walk_of_isBipartite_length_iff hH hbip]
        exact ⟨Or.inl ⟨le_max_left dC dH, h1⟩, le_max_right dC dH, h2⟩
      obtain ⟨r, hrlen⟩ := hwalk
      calc ((cycleGraph m).tensorProd H).dist x y
          ≤ r.length := dist_le r
        _ = max dC dH := hrlen
        _ ≤ max m H.diam := max_le_max (by omega) hdH
    · have hpar' : (m - dC) % 2 = dH % 2 := by
        obtain ⟨t, ht⟩ := hodd
        omega
      have hwalk : ∃ r : ((cycleGraph m).tensorProd H).Walk x y, r.length = max (m - dC) dH := by
        have h1 : (max (m - dC) dH) % 2 = (m - cycleDist m x.1 y.1) % 2 := by
          rcases le_total (m - dC) dH with h | h <;> simp [h, dC, dH, hpar']
        have h2 : (max (m - dC) dH) % 2 = H.dist x.2 y.2 % 2 := by
          rcases le_total (m - dC) dH with h | h <;> simp [h, dC, dH, hpar']
        rw [exists_walk_tensorProd_length_iff, exists_walk_cycleGraph_length_iff hm hodd,
          exists_walk_of_isBipartite_length_iff hH hbip]
        exact ⟨Or.inr ⟨le_max_left (m - dC) dH, h1⟩, le_max_right (m - dC) dH, h2⟩
      obtain ⟨r, hrlen⟩ := hwalk
      calc ((cycleGraph m).tensorProd H).dist x y
          ≤ r.length := dist_le r
        _ = max (m - dC) dH := hrlen
        _ ≤ max m H.diam := max_le_max (Nat.sub_le m dC) hdH
  · refine max_le ?_ ?_
    · obtain ⟨w₁⟩ := hH.nonempty
      obtain ⟨w₂, hw₂⟩ := hH.neighborSet_nonempty w₁
      have hwdist : H.dist w₁ w₂ = 1 := (H.dist_eq_one_iff_adj).mpr hw₂
      obtain ⟨r, hrlen⟩ :=
        (hprod_conn (⟨0, by omega⟩, w₁) (⟨0, by omega⟩, w₂)).exists_walk_length_eq_dist
      have hq : ∃ q : H.Walk w₁ w₂, q.length = r.length :=
        ⟨walkOfTensorProdRight r, length_walkOfTensorProdRight r⟩
      rw [exists_walk_of_isBipartite_length_iff hH hbip, hwdist] at hq
      have hp : ∃ p : (cycleGraph m).Walk ⟨0, by omega⟩ ⟨0, by omega⟩, p.length = r.length :=
        ⟨walkOfTensorProdLeft r, length_walkOfTensorProdLeft r⟩
      rw [exists_walk_cycleGraph_length_iff hm hodd, cycleDist_self] at hp
      have hmle : m ≤ r.length := by
        rcases hp with ⟨_, h0⟩ | ⟨hsub, _⟩ <;> omega
      exact hmle.trans (hrlen.symm ▸ dist_le_diam hediam_ne)
    · obtain ⟨w₁, w₂, hw⟩ := H.exists_dist_eq_diam
      obtain ⟨r, hrlen⟩ :=
        (hprod_conn (⟨0, by omega⟩, w₁) (⟨0, by omega⟩, w₂)).exists_walk_length_eq_dist
      have hle : H.dist w₁ w₂ ≤ r.length := by
        simpa [length_walkOfTensorProdRight r] using dist_le (walkOfTensorProdRight r)
      exact (hw ▸ hle).trans (hrlen.symm ▸ dist_le_diam hediam_ne)

/-- For `3 ≤ m` odd and `2 ≤ n`, the diameter of `(cycleGraph m).tensorProd (pathGraph n)` equals
`max m (n - 1)`. -/
theorem diam_tensorProd_cycleGraph_pathGraph {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 2 ≤ n) :
    ((cycleGraph m).tensorProd (pathGraph n)).diam = max m (n - 1) := by
  have hdiam := diam_tensorProd_cycleGraph_of_isBipartite hm hodd
    (connected_pathGraph.mpr (by omega)) (isBipartite_pathGraph n)
    (by rw [diam_pathGraph]; omega)
  rwa [diam_pathGraph] at hdiam

/-- For `3 ≤ m` odd and `2 ≤ n` even, the diameter of `(cycleGraph m).tensorProd (cycleGraph n)`
equals `max m (n / 2)`. -/
theorem diam_tensorProd_cycleGraph_even {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 2 ≤ n) (heven : Even n) :
    ((cycleGraph m).tensorProd (cycleGraph n)).diam = max m (n / 2) := by
  obtain ⟨k, rfl⟩ := heven
  rw [← two_mul] at hn ⊢
  have hdiam := diam_tensorProd_cycleGraph_of_isBipartite hm hodd
    (connected_cycleGraph (by omega)) (isBipartite_cycleGraph_even k)
    (by rw [diam_cycleGraph_eq (by omega)]; omega)
  rwa [diam_cycleGraph_eq (by omega)] at hdiam

private lemma connected_tensorProd_cycleGraph_odd {m n : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m)
    (hn : 3 ≤ n) :
    ((cycleGraph m).tensorProd (cycleGraph n)).Connected := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hCm : ¬ (cycleGraph m).IsBipartite := by
    rw [isBipartite_cycleGraph_iff hm, Nat.not_even_iff_odd]
    exact hodd_m
  exact tensorProd_connected_of_not_isBipartite (connected_cycleGraph (by omega))
    (connected_cycleGraph (by omega)) (Or.inl hCm)

private lemma dist_tensorProd_cycleGraph_odd_same_parity {m n : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m)
    (hn : 3 ≤ n) (hodd_n : Odd n) (u₁ u₂ : Fin m) (v₁ v₂ : Fin n)
    (hpar : cycleDist m u₁ u₂ % 2 = cycleDist n v₁ v₂ % 2) :
    ((cycleGraph m).tensorProd (cycleGraph n)).dist (u₁, v₁) (u₂, v₂) =
      max (cycleDist m u₁ u₂) (cycleDist n v₁ v₂) := by
  have hprod_conn := connected_tensorProd_cycleGraph_odd hm hodd_m hn
  let d₁ := cycleDist m u₁ u₂
  let d₂ := cycleDist n v₁ v₂
  have hd₁ : d₁ ≤ m / 2 := cycleDist_le_half u₁ u₂
  have hd₂ : d₂ ≤ n / 2 := cycleDist_le_half v₁ v₂
  refine le_antisymm ?_ ?_
  · have hwalk : ∃ r : ((cycleGraph m).tensorProd (cycleGraph n)).Walk (u₁, v₁) (u₂, v₂),
        r.length = max d₁ d₂ := by
      have h1 : (max d₁ d₂) % 2 = cycleDist m u₁ u₂ % 2 := by
        rcases le_total d₁ d₂ with h | h <;> simp [h, d₁, d₂, hpar]
      have h2 : (max d₁ d₂) % 2 = cycleDist n v₁ v₂ % 2 := by
        rcases le_total d₁ d₂ with h | h <;> simp [h, d₁, d₂, hpar]
      rw [exists_walk_tensorProd_length_iff, exists_walk_cycleGraph_length_iff hm hodd_m,
        exists_walk_cycleGraph_length_iff hn hodd_n]
      exact ⟨Or.inl ⟨le_max_left d₁ d₂, h1⟩, Or.inl ⟨le_max_right d₁ d₂, h2⟩⟩
    obtain ⟨r, hr⟩ := hwalk
    exact hr ▸ dist_le r
  · obtain ⟨r, hr⟩ := (hprod_conn (u₁, v₁) (u₂, v₂)).exists_walk_length_eq_dist
    have h₁ : d₁ ≤ r.length := by
      have hp : ∃ p : (cycleGraph m).Walk u₁ u₂, p.length = r.length :=
        ⟨walkOfTensorProdLeft r, length_walkOfTensorProdLeft r⟩
      rw [exists_walk_cycleGraph_length_iff hm hodd_m] at hp
      rcases hp with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have h₂ : d₂ ≤ r.length := by
      have hq : ∃ q : (cycleGraph n).Walk v₁ v₂, q.length = r.length :=
        ⟨walkOfTensorProdRight r, length_walkOfTensorProdRight r⟩
      rw [exists_walk_cycleGraph_length_iff hn hodd_n] at hq
      rcases hq with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact hr ▸ max_le h₁ h₂

private lemma dist_tensorProd_cycleGraph_odd_diff_parity {m n : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m)
    (hn : 3 ≤ n) (hodd_n : Odd n) (u₁ u₂ : Fin m) (v₁ v₂ : Fin n)
    (hpar : cycleDist m u₁ u₂ % 2 ≠ cycleDist n v₁ v₂ % 2) :
    ((cycleGraph m).tensorProd (cycleGraph n)).dist (u₁, v₁) (u₂, v₂) =
      min (max (cycleDist m u₁ u₂) (n - cycleDist n v₁ v₂))
        (max (m - cycleDist m u₁ u₂) (cycleDist n v₁ v₂)) := by
  have hprod_conn := connected_tensorProd_cycleGraph_odd hm hodd_m hn
  let d₁ := cycleDist m u₁ u₂
  let d₂ := cycleDist n v₁ v₂
  have hd₁ : d₁ ≤ m / 2 := cycleDist_le_half u₁ u₂
  have hd₂ : d₂ ≤ n / 2 := cycleDist_le_half v₁ v₂
  have ⟨tm, htm⟩ := hodd_m
  have ⟨tn, htn⟩ := hodd_n
  refine le_antisymm (le_min ?_ ?_) ?_
  · have hwalk : ∃ r : ((cycleGraph m).tensorProd (cycleGraph n)).Walk (u₁, v₁) (u₂, v₂),
        r.length = max d₁ (n - d₂) := by
      have hpar' : d₁ % 2 = (n - d₂) % 2 := by
        dsimp [d₁, d₂] at hpar ⊢; omega
      have h1 : (max d₁ (n - d₂)) % 2 = cycleDist m u₁ u₂ % 2 := by
        rcases le_total d₁ (n - d₂) with h | h <;> simp [h, d₁, hpar']
      have h2 : (max d₁ (n - d₂)) % 2 = (n - cycleDist n v₁ v₂) % 2 := by
        rcases le_total d₁ (n - d₂) with h | h <;> simp [h, d₂, hpar']
      rw [exists_walk_tensorProd_length_iff, exists_walk_cycleGraph_length_iff hm hodd_m,
        exists_walk_cycleGraph_length_iff hn hodd_n]
      exact ⟨Or.inl ⟨le_max_left d₁ (n - d₂), h1⟩, Or.inr ⟨le_max_right d₁ (n - d₂), h2⟩⟩
    obtain ⟨r, hr⟩ := hwalk
    exact hr ▸ dist_le r
  · have hwalk : ∃ r : ((cycleGraph m).tensorProd (cycleGraph n)).Walk (u₁, v₁) (u₂, v₂),
        r.length = max (m - d₁) d₂ := by
      have hpar' : (m - d₁) % 2 = d₂ % 2 := by
        dsimp [d₁, d₂] at hpar ⊢; omega
      have h1 : (max (m - d₁) d₂) % 2 = (m - cycleDist m u₁ u₂) % 2 := by
        rcases le_total (m - d₁) d₂ with h | h <;> simp [h, d₁, hpar']
      have h2 : (max (m - d₁) d₂) % 2 = cycleDist n v₁ v₂ % 2 := by
        rcases le_total (m - d₁) d₂ with h | h <;> simp [h, d₂, hpar']
      rw [exists_walk_tensorProd_length_iff, exists_walk_cycleGraph_length_iff hm hodd_m,
        exists_walk_cycleGraph_length_iff hn hodd_n]
      exact ⟨Or.inr ⟨le_max_left (m - d₁) d₂, h1⟩, Or.inl ⟨le_max_right (m - d₁) d₂, h2⟩⟩
    obtain ⟨r, hr⟩ := hwalk
    exact hr ▸ dist_le r
  · obtain ⟨r, hr⟩ := (hprod_conn (u₁, v₁) (u₂, v₂)).exists_walk_length_eq_dist
    have hp : ∃ p : (cycleGraph m).Walk u₁ u₂, p.length = r.length :=
      ⟨walkOfTensorProdLeft r, length_walkOfTensorProdLeft r⟩
    have hq : ∃ q : (cycleGraph n).Walk v₁ v₂, q.length = r.length :=
      ⟨walkOfTensorProdRight r, length_walkOfTensorProdRight r⟩
    rw [exists_walk_cycleGraph_length_iff hm hodd_m] at hp
    rw [exists_walk_cycleGraph_length_iff hn hodd_n] at hq
    rw [← hr]
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;> rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · omega
    · exact min_le_of_left_le (max_le hp1 hq1)
    · exact min_le_of_right_le (max_le hp1 hq1)
    · omega

/-- For `3 ≤ m` odd, `((cycleGraph m).tensorProd (cycleGraph m)).diam = m - 1`. -/
theorem diam_tensorProd_cycleGraph_odd_self {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ((cycleGraph m).tensorProd (cycleGraph m)).diam = m - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hprod_conn := connected_tensorProd_cycleGraph_odd hm hodd hm
  have hediam_ne : ((cycleGraph m).tensorProd (cycleGraph m)).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp hprod_conn
  refine le_antisymm ?_ ?_
  · obtain ⟨x, y, hxy⟩ := ((cycleGraph m).tensorProd (cycleGraph m)).exists_dist_eq_diam
    rw [← hxy]
    set d₁ := cycleDist m x.1 y.1
    set d₂ := cycleDist m x.2 y.2
    have hd₁ : d₁ ≤ m / 2 := cycleDist_le_half x.1 y.1
    have hd₂ : d₂ ≤ m / 2 := cycleDist_le_half x.2 y.2
    by_cases hpar : d₁ % 2 = d₂ % 2
    · rw [dist_tensorProd_cycleGraph_odd_same_parity hm hodd hm hodd x.1 y.1 x.2 y.2 hpar]
      omega
    · rw [dist_tensorProd_cycleGraph_odd_diff_parity hm hodd hm hodd x.1 y.1 x.2 y.2 hpar]
      have ⟨t, ht⟩ := hodd
      by_cases hd10 : d₁ = 0
      · have hd2_pos : 1 ≤ d₂ := by omega
        exact (min_le_left _ _).trans (max_le (by omega) (by omega))
      · exact (min_le_right _ _).trans (max_le (by omega) (by omega))
  · have : NeZero m := ⟨by omega⟩
    let u₀ : Fin m := ⟨0, by omega⟩
    let u₁ : Fin m := ⟨1, by omega⟩
    have hle01 : u₀ ≤ u₁ := Fin.le_def.mpr (by simp [u₀, u₁])
    have hlt01 : u₀ < u₁ := Fin.lt_def.mpr (by simp [u₀, u₁])
    have h1 : (u₁ - u₀).val = 1 := by rw [Fin.coe_sub_iff_le.mpr hle01]; simp [u₀, u₁]
    have h2 : (u₀ - u₁).val = m - 1 := by
      have := Fin.coe_sub_iff_lt.mpr hlt01
      simp only [u₀, u₁] at this ⊢; omega
    have hd0 : cycleDist m u₀ u₀ = 0 := cycleDist_self u₀
    have hd1 : cycleDist m u₀ u₁ = 1 := by
      rw [cycleDist_def, h1, h2]
      omega
    have hpar : cycleDist m u₀ u₀ % 2 ≠ cycleDist m u₀ u₁ % 2 := by rw [hd0, hd1]; omega
    have hdist : ((cycleGraph m).tensorProd (cycleGraph m)).dist (u₀, u₀) (u₀, u₁) = m - 1 := by
      rw [dist_tensorProd_cycleGraph_odd_diff_parity hm hodd hm hodd u₀ u₀ u₀ u₁ hpar, hd0, hd1]
      omega
    exact hdist ▸ dist_le_diam hediam_ne

/-- For `3 ≤ n < m` with `m` and `n` both odd,
`((cycleGraph m).tensorProd (cycleGraph n)).diam = max n ((m - 1) / 2)`. -/
theorem diam_tensorProd_cycleGraph_odd_gt {m n : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m)
    (hn : 3 ≤ n) (hodd_n : Odd n) (hnm : n < m) :
    ((cycleGraph m).tensorProd (cycleGraph n)).diam = max n ((m - 1) / 2) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hprod_conn := connected_tensorProd_cycleGraph_odd hm hodd_m hn
  have hediam_ne : ((cycleGraph m).tensorProd (cycleGraph n)).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp hprod_conn
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have ⟨tm, htm⟩ := hodd_m
  have ⟨tn, htn⟩ := hodd_n
  have hmhalf : m / 2 = (m - 1) / 2 := by omega
  refine le_antisymm ?_ ?_
  · obtain ⟨x, y, hxy⟩ := ((cycleGraph m).tensorProd (cycleGraph n)).exists_dist_eq_diam
    rw [← hxy]
    set d₁ := cycleDist m x.1 y.1
    set d₂ := cycleDist n x.2 y.2
    have hd₁ : d₁ ≤ m / 2 := cycleDist_le_half x.1 y.1
    have hd₂ : d₂ ≤ n / 2 := cycleDist_le_half x.2 y.2
    by_cases hpar : d₁ % 2 = d₂ % 2
    · rw [dist_tensorProd_cycleGraph_odd_same_parity hm hodd_m hn hodd_n x.1 y.1 x.2 y.2 hpar]
      omega
    · rw [dist_tensorProd_cycleGraph_odd_diff_parity hm hodd_m hn hodd_n x.1 y.1 x.2 y.2 hpar]
      exact (min_le_left _ _).trans (max_le (by omega) (by omega))
  · refine max_le ?_ ?_
    · let u₀ : Fin m := ⟨0, by omega⟩
      let u₁ : Fin m := ⟨1, by omega⟩
      let v₀ : Fin n := ⟨0, by omega⟩
      have hle01 : u₀ ≤ u₁ := Fin.le_def.mpr (by simp [u₀, u₁])
      have hlt01 : u₀ < u₁ := Fin.lt_def.mpr (by simp [u₀, u₁])
      have h1 : (u₁ - u₀).val = 1 := by rw [Fin.coe_sub_iff_le.mpr hle01]; simp [u₀, u₁]
      have h2 : (u₀ - u₁).val = m - 1 := by
        have := Fin.coe_sub_iff_lt.mpr hlt01
        simp only [u₀, u₁] at this ⊢; omega
      have hd1 : cycleDist m u₀ u₁ = 1 := by
        rw [cycleDist_def, h1, h2]
        omega
      have hd0 : cycleDist n v₀ v₀ = 0 := cycleDist_self v₀
      have hpar : cycleDist m u₀ u₁ % 2 ≠ cycleDist n v₀ v₀ % 2 := by rw [hd1, hd0]; omega
      have hdist : ((cycleGraph m).tensorProd (cycleGraph n)).dist (u₀, v₀) (u₁, v₀) = n := by
        rw [dist_tensorProd_cycleGraph_odd_diff_parity hm hodd_m hn hodd_n u₀ u₁ v₀ v₀ hpar,
          hd1, hd0]
        omega
      calc n
          = ((cycleGraph m).tensorProd (cycleGraph n)).dist (u₀, v₀) (u₁, v₀) := hdist.symm
        _ ≤ ((cycleGraph m).tensorProd (cycleGraph n)).diam := dist_le_diam hediam_ne
    · let u₀ : Fin m := ⟨0, by omega⟩
      let u₂ : Fin m := ⟨(m - 1) / 2, by omega⟩
      let v₀ : Fin n := ⟨0, by omega⟩
      let v₂ : Fin n := ⟨((m - 1) / 2) % 2, by omega⟩
      have hle02 : u₀ ≤ u₂ := Fin.le_def.mpr (by simp [u₀, u₂])
      have hlt02 : u₀ < u₂ := Fin.lt_def.mpr (by simp [u₀, u₂]; omega)
      have h1 : (u₂ - u₀).val = (m - 1) / 2 := by
        rw [Fin.coe_sub_iff_le.mpr hle02]; simp [u₀, u₂]
      have h2 : (u₀ - u₂).val = m - (m - 1) / 2 := by
        have := Fin.coe_sub_iff_lt.mpr hlt02
        simp only [u₀, u₂] at this ⊢; omega
      have hd1 : cycleDist m u₀ u₂ = (m - 1) / 2 := by
        rw [cycleDist_def, h1, h2]
        omega
      have hd2 : cycleDist n v₀ v₂ = ((m - 1) / 2) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one ((m - 1) / 2) with hmod | hmod
        · have hv : v₂ = v₀ := Fin.ext (by simp [v₀, v₂, hmod])
          rw [hv, cycleDist_self, hmod]
        · have hle : v₀ ≤ v₂ := Fin.le_def.mpr (by simp [v₀, v₂, hmod])
          have hlt : v₀ < v₂ := Fin.lt_def.mpr (by simp [v₀, v₂, hmod])
          have hv1 : (v₂ - v₀).val = 1 := by rw [Fin.coe_sub_iff_le.mpr hle]; simp [v₀, v₂, hmod]
          have hv2 : (v₀ - v₂).val = n - 1 := by
            have := Fin.coe_sub_iff_lt.mpr hlt
            simp only [v₀, v₂, hmod] at this ⊢; omega
          rw [cycleDist_def, hv1, hv2, hmod]
          omega
      have hpar : cycleDist m u₀ u₂ % 2 = cycleDist n v₀ v₂ % 2 := by
        rw [hd1, hd2, Nat.mod_mod]
      have hdist : ((cycleGraph m).tensorProd (cycleGraph n)).dist (u₀, v₀) (u₂, v₂) =
          (m - 1) / 2 := by
        rw [dist_tensorProd_cycleGraph_odd_same_parity hm hodd_m hn hodd_n u₀ u₂ v₀ v₂ hpar,
          hd1, hd2]
        omega
      exact hdist ▸ dist_le_diam hediam_ne

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.diam = G.diam := by
  have hediam : H.ediam = G.ediam := by
    rw [ediam_def, ediam_def]
    refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun p ↦ ?_)
    · calc H.edist p.1 p.2
          = G.edist (e.symm p.1) (e.symm p.2) := (e.symm.edist_eq p.1 p.2).symm
        _ ≤ ⨆ q : V × V, G.edist q.1 q.2 :=
            le_iSup (fun q : V × V ↦ G.edist q.1 q.2) (e.symm p.1, e.symm p.2)
    · calc G.edist p.1 p.2
          = H.edist (e p.1) (e p.2) := (e.edist_eq p.1 p.2).symm
        _ ≤ ⨆ q : W × W, H.edist q.1 q.2 :=
            le_iSup (fun q : W × W ↦ H.edist q.1 q.2) (e p.1, e p.2)
  rw [diam, diam, hediam]

/-- For `3 ≤ m < n` with `m` and `n` both odd,
`((cycleGraph m).tensorProd (cycleGraph n)).diam = max m ((n - 1) / 2)`. -/
theorem diam_tensorProd_cycleGraph_odd_lt {m n : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m)
    (hn : 3 ≤ n) (hodd_n : Odd n) (hmn : m < n) :
    ((cycleGraph m).tensorProd (cycleGraph n)).diam = max m ((n - 1) / 2) := by
  have heq : ((cycleGraph m).tensorProd (cycleGraph n)).diam =
      ((cycleGraph n).tensorProd (cycleGraph m)).diam :=
    (iso_diam_eq (Iso.tensorProdComm :
      (cycleGraph m).tensorProd (cycleGraph n) ≃g
        (cycleGraph n).tensorProd (cycleGraph m))).symm
  rw [heq, diam_tensorProd_cycleGraph_odd_gt hn hodd_n hm hodd_m hmn]

/-- Diameter of the Kronecker product `(cycleGraph m).tensorProd (cycleGraph n)` of two odd cycles
(`3 ≤ m`, `Odd m`, `3 ≤ n`, `Odd n`). -/
theorem diam_tensorProd_cycleGraph_odd {m n : ℕ} (hm : 3 ≤ m) (hodd_m : Odd m)
    (hn : 3 ≤ n) (hodd_n : Odd n) :
    ((cycleGraph m).tensorProd (cycleGraph n)).diam =
      if m = n then m - 1
      else if m > n then max n ((m - 1) / 2)
      else max m ((n - 1) / 2) := by
  split_ifs with h1 h2
  · subst h1
    exact diam_tensorProd_cycleGraph_odd_self hm hodd_m
  · exact diam_tensorProd_cycleGraph_odd_gt hm hodd_m hn hodd_n h2
  · exact diam_tensorProd_cycleGraph_odd_lt hm hodd_m hn hodd_n (by omega)

end Diameter

/-! ### 4. Adjacency Spectra of Cartesian and Kronecker Products -/

section Spectrum

/-- If `B` is a basis of `EuclideanSpace ℝ α` consisting of eigenvectors of `M : Matrix α α ℝ`
with eigenvalues `μ : ι → ℝ`, then `M.charpoly = ∏ k, (X - C (μ k))`. -/
theorem charpoly_eq_prod_of_eigenvectorBasis {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (M : Matrix α α ℝ) (B : Module.Basis ι ℝ (EuclideanSpace ℝ α))
    (μ : ι → ℝ) (heig : ∀ k : ι, M *ᵥ ⇑(B k) = μ k • ⇑(B k)) :
    M.charpoly = ∏ k : ι, (Polynomial.X - Polynomial.C (μ k)) := by
  classical
  have hlin : M.charpoly = (Matrix.toEuclideanLin M).charpoly :=
    (Matrix.charpoly_toLin M (EuclideanSpace.basisFun α ℝ).toBasis).symm
  have hmat : LinearMap.toMatrix B B (Matrix.toEuclideanLin M) = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have happ : (Matrix.toEuclideanLin M) (B j) = μ j • B j := by
      apply PiLp.ext fun a ↦ ?_
      simpa [Matrix.toLpLin_apply] using congrFun (heig j) a
    rw [happ, map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hlin, ← LinearMap.charpoly_toMatrix (Matrix.toEuclideanLin M) B, hmat,
    Matrix.charpoly_diagonal]

/-- If `B` is a basis of `EuclideanSpace ℝ α` consisting of eigenvectors of `M : Matrix α α ℝ`
with eigenvalues `μ : ι → ℝ`, then `M.charpoly.roots = Finset.univ.val.map μ`. -/
theorem roots_charpoly_of_eigenvectorBasis {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (M : Matrix α α ℝ) (B : Module.Basis ι ℝ (EuclideanSpace ℝ α))
    (μ : ι → ℝ) (heig : ∀ k : ι, M *ᵥ ⇑(B k) = μ k • ⇑(B k)) :
    M.charpoly.roots = Finset.univ.val.map μ := by
  rw [charpoly_eq_prod_of_eigenvectorBasis M B μ heig, Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp

/-- Orthonormal-basis specialization of `roots_charpoly_of_eigenvectorBasis`. -/
theorem roots_charpoly_of_orthonormalEigenbasis {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (M : Matrix α α ℝ)
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α))
    (μ : ι → ℝ) (heig : ∀ k : ι, M *ᵥ ⇑(B k) = μ k • ⇑(B k)) :
    M.charpoly.roots = Finset.univ.val.map μ :=
  roots_charpoly_of_eigenvectorBasis M B.toBasis μ heig

private noncomputable def tensorProductEigenbasis {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Module.Basis (Fin (Fintype.card V) × Fin (Fintype.card W)) ℝ (EuclideanSpace ℝ (V × W)) :=
  let eV : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let eW : Fin (Fintype.card W) ≃ W := Fintype.equivOfCardEq (Fintype.card_fin _)
  let bG := G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex eV.symm
  let bH := H.isHermitian_adjMatrix_real.eigenvectorBasis.reindex eW.symm
  let v : Fin (Fintype.card V) × Fin (Fintype.card W) → EuclideanSpace ℝ (V × W) :=
    fun p ↦ WithLp.toLp 2 fun xy : V × W ↦ (bG p.1) xy.1 * (bH p.2) xy.2
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro p q
    have hG := orthonormal_iff_ite.mp bG.orthonormal p.1 q.1
    have hH := orthonormal_iff_ite.mp bH.orthonormal p.2 q.2
    have hGsum : ∑ x : V, bG p.1 x * bG q.1 x = if p.1 = q.1 then 1 else 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hG
    have hHsum : ∑ y : W, bH p.2 y * bH q.2 y = if p.2 = q.2 then 1 else 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hH
    calc inner ℝ (v p) (v q)
        = ∑ xy : V × W, (bG q.1 xy.1 * bH q.2 xy.2) * (bG p.1 xy.1 * bH p.2 xy.2) := by
          simp [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      _ = ∑ x : V, ∑ y : W, (bG p.1 x * bG q.1 x) * (bH p.2 y * bH q.2 y) := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (∑ x : V, bG p.1 x * bG q.1 x) * (∑ y : W, bH p.2 y * bH q.2 y) := by
          rw [Finset.sum_mul_sum]
      _ = (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0) := by
          rw [hGsum, hHsum]
      _ = if p = q then 1 else 0 := by
          by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
          · have hpq : p = q := Prod.ext h1 h2
            simp [hpq]
          · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
            simp [h2, hpq]
          · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
            simp [h1, hpq]
          · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
            simp [h1, hpq]
  basisOfLinearIndependentOfCardEqFinrank' v hon.linearIndependent
    (by simp [finrank_euclideanSpace])

private lemma tensorProductEigenbasis_apply {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (p : Fin (Fintype.card V) × Fin (Fintype.card W)) :
    ⇑(tensorProductEigenbasis G H p) = fun xy : V × W ↦
      (G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex
        (Fintype.equivOfCardEq (Fintype.card_fin _)).symm p.1) xy.1 *
      (H.isHermitian_adjMatrix_real.eigenvectorBasis.reindex
        (Fintype.equivOfCardEq (Fintype.card_fin _)).symm p.2) xy.2 :=
  funext fun _ ↦ by simp [tensorProductEigenbasis, basisOfLinearIndependentOfCardEqFinrank']

private lemma mulVec_eigenvectorBasis_fin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    G.adjMatrix ℝ *ᵥ
        ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex
          (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) =
      G.adjEigenvalues i •
        ⇑(G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex
          (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) := by
  have heig := G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis
    ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)
  have hval : G.isHermitian_adjMatrix_real.eigenvalues
      ((Fintype.equivOfCardEq (Fintype.card_fin _)) i) = G.adjEigenvalues i := by
    simp [Matrix.IsHermitian.eigenvalues, SimpleGraph.adjEigenvalues_def]
  simpa [OrthonormalBasis.reindex_apply, hval] using heig

/-- The multiset of real adjacency eigenvalues (with multiplicities) of the Cartesian product
`G □ H` equals all pairwise sums `G.adjEigenvalues i + H.adjEigenvalues j`. -/
theorem roots_charpoly_adjMatrix_boxProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    ((G □ H).adjMatrix ℝ).charpoly.roots =
      (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).val.map
        fun p ↦ G.adjEigenvalues p.1 + H.adjEigenvalues p.2 := by
  classical
  have hmat : (G □ H).adjMatrix ℝ =
      (G.adjMatrix ℝ).kroneckerSum (H.adjMatrix ℝ) := by
    convert SimpleGraph.adjMatrix_boxProd G H ℝ
  refine roots_charpoly_of_eigenvectorBasis ((G □ H).adjMatrix ℝ)
    (tensorProductEigenbasis G H) (fun p ↦ G.adjEigenvalues p.1 + H.adjEigenvalues p.2) ?_
  intro p
  rw [hmat, tensorProductEigenbasis_apply G H p]
  exact Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
    (mulVec_eigenvectorBasis_fin G p.1) (mulVec_eigenvectorBasis_fin H p.2)

/-- The multiset of real adjacency eigenvalues (with multiplicities) of the Kronecker product
`G.tensorProd H` equals all pairwise products `G.adjEigenvalues i * H.adjEigenvalues j`. -/
theorem roots_charpoly_adjMatrix_tensorProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.tensorProd H).Adj] :
    ((G.tensorProd H).adjMatrix ℝ).charpoly.roots =
      (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).val.map
        fun p ↦ G.adjEigenvalues p.1 * H.adjEigenvalues p.2 := by
  have hmat : (G.tensorProd H).adjMatrix ℝ = (G.adjMatrix ℝ) ⊗ₖ (H.adjMatrix ℝ) := by
    convert SimpleGraph.adjMatrix_tensorProd G H ℝ
  refine roots_charpoly_of_eigenvectorBasis ((G.tensorProd H).adjMatrix ℝ)
    (tensorProductEigenbasis G H) (fun p ↦ G.adjEigenvalues p.1 * H.adjEigenvalues p.2) ?_
  intro p
  rw [hmat, tensorProductEigenbasis_apply G H p]
  exact Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul
    (mulVec_eigenvectorBasis_fin G p.1) (mulVec_eigenvectorBasis_fin H p.2)

/-- Finset of distinct real adjacency eigenvalues of the Cartesian product `G □ H`. -/
theorem toFinset_roots_charpoly_adjMatrix_boxProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    ((G □ H).adjMatrix ℝ).charpoly.roots.toFinset =
      (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).image
        fun p ↦ G.adjEigenvalues p.1 + H.adjEigenvalues p.2 := by
  rw [roots_charpoly_adjMatrix_boxProd]
  ext x
  simp

/-- Finset of distinct real adjacency eigenvalues of the Kronecker product `G.tensorProd H`. -/
theorem toFinset_roots_charpoly_adjMatrix_tensorProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.tensorProd H).Adj] :
    ((G.tensorProd H).adjMatrix ℝ).charpoly.roots.toFinset =
      (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).image
        fun p ↦ G.adjEigenvalues p.1 * H.adjEigenvalues p.2 := by
  rw [roots_charpoly_adjMatrix_tensorProd]
  ext x
  simp

/-- Set of real adjacency eigenvalues of the Cartesian product `G □ H`. -/
theorem range_adjEigenvalues_boxProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    Set.range (G □ H).adjEigenvalues =
      Set.range fun p : Fin (Fintype.card V) × Fin (Fintype.card W) ↦
        G.adjEigenvalues p.1 + H.adjEigenvalues p.2 := by
  have hmem : ∀ x : ℝ, x ∈ ((G □ H).adjMatrix ℝ).charpoly.roots ↔
      x ∈ (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).val.map
        fun p ↦ G.adjEigenvalues p.1 + H.adjEigenvalues p.2 := fun x ↦ by
    rw [roots_charpoly_adjMatrix_boxProd]
  ext x
  have h1 := hmem x
  rw [SimpleGraph.roots_charpoly_adjMatrix_real] at h1
  simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Set.mem_range,
    Prod.exists] using h1

/-- Set of real adjacency eigenvalues of the Kronecker product `G.tensorProd H`. -/
theorem range_adjEigenvalues_tensorProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.tensorProd H).Adj] :
    Set.range (G.tensorProd H).adjEigenvalues =
      Set.range fun p : Fin (Fintype.card V) × Fin (Fintype.card W) ↦
        G.adjEigenvalues p.1 * H.adjEigenvalues p.2 := by
  have hmem : ∀ x : ℝ, x ∈ ((G.tensorProd H).adjMatrix ℝ).charpoly.roots ↔
      x ∈ (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).val.map
        fun p ↦ G.adjEigenvalues p.1 * H.adjEigenvalues p.2 := fun x ↦ by
    rw [roots_charpoly_adjMatrix_tensorProd]
  ext x
  have h1 := hmem x
  rw [SimpleGraph.roots_charpoly_adjMatrix_real] at h1
  simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Set.mem_range,
    Prod.exists] using h1

private lemma exists_equiv_of_multiset_map_eq {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ)
    (hmap : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : α ≃ β, ∀ a : α, g (σ a) = f a := by
  classical
  have hcard : ∀ y : γ, Fintype.card {a : α // f a = y} = Fintype.card {b : β // g b = y} :=
    fun y ↦ by
      have hcnt := congrArg (Multiset.count y) hmap
      simpa [Multiset.count_map, Finset.card_def, Fintype.card_subtype, eq_comm] using hcnt
  let σ : α ≃ β :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun y ↦ Fintype.equivOfCardEq (hcard y)).trans
        (Equiv.sigmaFiberEquiv g))
  refine ⟨σ, fun a ↦ ?_⟩
  exact ((Fintype.equivOfCardEq (hcard (f a))) ⟨a, rfl⟩).2

/-- Indexing bijection matching `(G □ H).adjEigenvalues k` with
`G.adjEigenvalues (σ k).1 + H.adjEigenvalues (σ k).2` for every `k`. -/
theorem exists_equiv_adjEigenvalues_boxProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    ∃ σ : Fin (Fintype.card (V × W)) ≃ Fin (Fintype.card V) × Fin (Fintype.card W),
      ∀ k : Fin (Fintype.card (V × W)),
        (G □ H).adjEigenvalues k = G.adjEigenvalues (σ k).1 + H.adjEigenvalues (σ k).2 := by
  have hmap :
      Finset.univ.val.map (G □ H).adjEigenvalues =
        (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).val.map
          fun p ↦ G.adjEigenvalues p.1 + H.adjEigenvalues p.2 := by
    rw [← SimpleGraph.roots_charpoly_adjMatrix_real, roots_charpoly_adjMatrix_boxProd]
  obtain ⟨σ, hσ⟩ := exists_equiv_of_multiset_map_eq _ _ hmap
  exact ⟨σ, fun k ↦ (hσ k).symm⟩

/-- Indexing bijection matching `(G.tensorProd H).adjEigenvalues k` with
`G.adjEigenvalues (σ k).1 * H.adjEigenvalues (σ k).2` for every `k`. -/
theorem exists_equiv_adjEigenvalues_tensorProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.tensorProd H).Adj] :
    ∃ σ : Fin (Fintype.card (V × W)) ≃ Fin (Fintype.card V) × Fin (Fintype.card W),
      ∀ k : Fin (Fintype.card (V × W)),
        (G.tensorProd H).adjEigenvalues k =
          G.adjEigenvalues (σ k).1 * H.adjEigenvalues (σ k).2 := by
  have hmap :
      Finset.univ.val.map (G.tensorProd H).adjEigenvalues =
        (Finset.univ : Finset (Fin (Fintype.card V) × Fin (Fintype.card W))).val.map
          fun p ↦ G.adjEigenvalues p.1 * H.adjEigenvalues p.2 := by
    rw [← SimpleGraph.roots_charpoly_adjMatrix_real, roots_charpoly_adjMatrix_tensorProd]
  obtain ⟨σ, hσ⟩ := exists_equiv_of_multiset_map_eq _ _ hmap
  exact ⟨σ, fun k ↦ (hσ k).symm⟩

end Spectrum

end Papers.arxiv_2508_04137
