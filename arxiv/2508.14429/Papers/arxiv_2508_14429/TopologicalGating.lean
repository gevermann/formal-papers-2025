module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqiao Ouyang, "Morse-based Modular
   Homology for Evolving Simplicial Complexes", arXiv:2508.14429,
   https://arxiv.org/abs/2508.14429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2508_14429.SimplicialHomology

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Topological Gating: `β_2` Boundary-Edge Criterion, Incremental Edge Counters, and Surface Gates

This module formalizes Section 2.4 (`main.tex:578-617`) and the surface Betti-number formulas of
Sections 3.2 and 3.4 (`main.tex:812-820`, `main.tex:1056-1058`, `main.tex:1136-1138`) of Anqiao
Ouyang, *Morse-based Modular Homology for Evolving Simplicial Complexes* (`arXiv:2508.14429`).

## Main definitions

* `edgeFaceDegree`: the number `deg(e)` of `2`-simplices incident to a `1`-simplex `e`.
* `boundaryEdges`: the set `E_∂ = {e ∈ K_1 | deg(e) = 1}` of boundary edges (`main.tex:589`).
* `dualGraph`: the facet-adjacency graph on `2`-simplices sharing a common `1`-simplex.
* `IsTriangulated2ManifoldGate`: gating preconditions (no `3`-simplices, dual-connected
  `2`-simplices, every edge has `deg(e) ∈ {1, 2}`).
* `EdgeDegreeState`, `insertTriangleDeg`, `deleteTriangleDeg`: incremental `O(1)` edge-incidence
  counter maintenance (`main.tex:602-612`).

## Main results

* `dualGraph_connected_of_vertex_star_connected`: connects connected pure triangulated
  `2`-manifolds (connected vertex stars) to `dualGraph` connectedness.
* `betti_two_gate_zmod2`: exact `β_2` boundary-edge criterion over `ZMod 2`:
  `β_2 = 1` if `|E_∂| = 0` and `β_2 = 0` if `|E_∂| > 0` (`main.tex:586-599`).
* `insertTriangleDeg_boundaryCount`, `deleteTriangleDeg_boundaryCount`: exact `O(1)` incremental
  maintenance of `|E_∂|` under triangle insertion and deletion (`main.tex:602-612`).
* `surface_betti_profile`, `genus_zero_betti_profile`, `closed_surface_betti_profile`,
  `disk_port_open_betti_transition`: exact `(β_0, β_1, β_2)` profiles and single-port toggle laws
  for genus-`g` and genus-`0` surfaces (`main.tex:614-615`, `main.tex:1057`, `main.tex:1136-1138`).
-/

public section

noncomputable section

open Module Finsupp
open scoped BigOperators

namespace Papers.arxiv_2508_14429

universe u

section BetaTwoGate

variable {ι : Type u} [LinearOrder ι]

/-- The number `deg(e)` of `2`-simplices of `K` incident to a `1`-simplex `e`
(`main.tex:591`). -/
def edgeFaceDegree [Finite ι] (K : AbstractSimplicialComplex ι)
    (e : AbstractSimplicialComplex.RealizationCell K 1) : ℕ :=
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
  (Finset.univ.filter fun t : AbstractSimplicialComplex.RealizationCell K 2 => e.1.1 ⊆ t.1.1).card

/-- `edgeFaceDegree K e` counts all `2`-simplices containing `e`. -/
theorem edgeFaceDegree_eq_card [Finite ι] (K : AbstractSimplicialComplex ι)
    (e : AbstractSimplicialComplex.RealizationCell K 1)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    edgeFaceDegree K e =
      (Finset.univ.filter fun t : AbstractSimplicialComplex.RealizationCell K 2 =>
        e.1.1 ⊆ t.1.1).card := by
  unfold edgeFaceDegree
  congr 1
  ext t
  simp

/-- The set `E_∂ = {e ∈ K_1 | deg(e) = 1}` of boundary edges of `K` (`main.tex:589`). -/
def boundaryEdges [Finite ι] (K : AbstractSimplicialComplex ι) :
    Finset (AbstractSimplicialComplex.RealizationCell K 1) :=
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 1) := Fintype.ofFinite _
  Finset.univ.filter fun e => edgeFaceDegree K e = 1

/-- Membership characterization of `boundaryEdges K`: `e ∈ E_∂` iff `edgeFaceDegree K e = 1`. -/
theorem mem_boundaryEdges_iff [Finite ι] (K : AbstractSimplicialComplex ι)
    (e : AbstractSimplicialComplex.RealizationCell K 1) :
    e ∈ boundaryEdges K ↔ edgeFaceDegree K e = 1 := by
  simp [boundaryEdges]

/-- The facet-adjacency (dual) graph on `2`-simplices of `K`: two distinct `2`-simplices are
adjacent iff they share a `1`-simplex edge. -/
def dualGraph (K : AbstractSimplicialComplex ι) :
    SimpleGraph (AbstractSimplicialComplex.RealizationCell K 2) where
  Adj t₁ t₂ :=
    t₁ ≠ t₂ ∧ ∃ e : AbstractSimplicialComplex.RealizationCell K 1,
      e.1.1 ⊆ t₁.1.1 ∧ e.1.1 ⊆ t₂.1.1
  symm := ⟨fun _ _ ⟨hne, e, h1, h2⟩ => ⟨hne.symm, e, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [LinearOrder ι] in
/-- Adjacency characterization of `dualGraph K`: distinct `2`-simplices sharing a `1`-simplex. -/
theorem dualGraph_adj_iff (K : AbstractSimplicialComplex ι)
    (t₁ t₂ : AbstractSimplicialComplex.RealizationCell K 2) :
    (dualGraph K).Adj t₁ t₂ ↔
      t₁ ≠ t₂ ∧ ∃ e : AbstractSimplicialComplex.RealizationCell K 1,
        e.1.1 ⊆ t₁.1.1 ∧ e.1.1 ⊆ t₂.1.1 :=
  Iff.rfl

/-- Manifold edge-degree condition: every `1`-simplex lies in either `1` (boundary) or `2`
(interior) `2`-simplices (`main.tex:592`, `main.tex:600`). -/
abbrev IsManifoldEdgeCondition [Finite ι] (K : AbstractSimplicialComplex ι) : Prop :=
  ∀ e : AbstractSimplicialComplex.RealizationCell K 1,
    edgeFaceDegree K e = 1 ∨ edgeFaceDegree K e = 2

/-- **Gating preconditions for the `β_2` boundary-edge criterion** (`main.tex:585-600`):
`K` is a finite `2`-dimensional complex (`n_3 = 0`) with dual-connected `2`-simplices (hence
nonempty `K_2`) and manifold edge degrees `deg(e) ∈ {1, 2}`. -/
structure IsTriangulated2ManifoldGate [Finite ι] (K : AbstractSimplicialComplex ι) : Prop where
  /-- No `3`-simplices (`dim K ≤ 2`). -/
  no_three_simplices : simplexCount K 3 = 0
  /-- The dual graph on `2`-simplices is connected (and nonempty). -/
  dual_connected : (dualGraph K).Connected
  /-- Every `1`-simplex has incident triangle degree `1` or `2`. -/
  edge_degree : IsManifoldEdgeCondition K

/-- A connected pure `2`-complex whose vertex stars are edge-connected (as holds for every
connected triangulated `2`-manifold with or without boundary) has a connected `dualGraph`. -/
theorem dualGraph_connected_of_vertex_star_connected (K : AbstractSimplicialComplex ι)
    (hne : Nonempty (AbstractSimplicialComplex.RealizationCell K 2))
    (hconn : (oneSkeleton K).Connected)
    (hpure_edge : ∀ u v : ι, (oneSkeleton K).Adj u v →
      ∃ t : AbstractSimplicialComplex.RealizationCell K 2, u ∈ t.1.1 ∧ v ∈ t.1.1)
    (hstar : ∀ (v : ι) (t₁ t₂ : AbstractSimplicialComplex.RealizationCell K 2),
      v ∈ t₁.1.1 → v ∈ t₂.1.1 → (dualGraph K).Reachable t₁ t₂) :
    (dualGraph K).Connected := by
  refine ⟨fun t₁ t₂ => ?_⟩
  obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces t₁.1.2).1
  obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces t₂.1.2).1
  obtain ⟨walk⟩ := hconn u w
  suffices ∀ {a b : ι} (_ : (oneSkeleton K).Walk a b)
      (s₁ s₂ : AbstractSimplicialComplex.RealizationCell K 2),
      a ∈ s₁.1.1 → b ∈ s₂.1.1 → (dualGraph K).Reachable s₁ s₂ from
    this walk t₁ t₂ hu hw
  intro a b p
  induction p with
  | nil =>
    intro s₁ s₂ h1 h2
    exact hstar _ s₁ s₂ h1 h2
  | @cons a b c hab _ ih =>
    intro s₁ s₂ ha hc
    obtain ⟨tmid, hta, htb⟩ := hpure_edge a b hab
    exact (hstar a s₁ tmid ha hta).trans (ih tmid s₂ htb hc)

/-- For `z ∈ C_2(K; ZMod 2)`, the coefficient of a `1`-simplex `e` in `∂_2 z` is the sum of `z t`
over all `2`-simplices `t` containing `e`. -/
private theorem boundary_one_zmod2_apply [Finite ι] (K : AbstractSimplicialComplex ι)
    (z : TauCeti.OrderedSimplicialChain K (ZMod 2) 2)
    (e : AbstractSimplicialComplex.RealizationCell K 1) :
    let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
    TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1 z e =
      ∑ t ∈ Finset.univ.filter (fun t : AbstractSimplicialComplex.RealizationCell K 2 =>
        e.1.1 ⊆ t.1.1), z t := by
  classical
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
  have hdecomp : z = ∑ t : AbstractSimplicialComplex.RealizationCell K 2,
      z t • Finsupp.single t (1 : ZMod 2) := by
    ext t'
    simp
  dsimp only
  conv_lhs => rw [hdecomp]
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
    TauCeti.OrderedSimplicialChain.boundary_single_one]
  by_cases hsub : e.1.1 ⊆ t.1.1
  · simp only [hsub, ↓reduceIte]
    obtain ⟨j, hj⟩ := (t.exists_face_eq_iff_subset e).mpr hsub
    rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    simp [hneg]
  · simp only [hsub, ↓reduceIte]
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset _ t e hsub,
      mul_zero]

/-- If `e` has `edgeFaceDegree K e ≤ 2` and `t₁ ≠ t₂` both contain `e`, then `{t₁, t₂}` is the
exact set of `2`-simplices containing `e`. -/
private theorem filter_incident_eq_pair [Finite ι] {K : AbstractSimplicialComplex ι}
    {e : AbstractSimplicialComplex.RealizationCell K 1}
    {t₁ t₂ : AbstractSimplicialComplex.RealizationCell K 2}
    (hdeg : edgeFaceDegree K e ≤ 2) (hne : t₁ ≠ t₂) (h1 : e.1.1 ⊆ t₁.1.1) (h2 : e.1.1 ⊆ t₂.1.1) :
    let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
    Finset.univ.filter (fun t : AbstractSimplicialComplex.RealizationCell K 2 => e.1.1 ⊆ t.1.1) =
      {t₁, t₂} := by
  classical
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
  let S := Finset.univ.filter
    (fun t : AbstractSimplicialComplex.RealizationCell K 2 => e.1.1 ⊆ t.1.1)
  have hsub : ({t₁, t₂} : Finset (AbstractSimplicialComplex.RealizationCell K 2)) ⊆ S := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · rw [Finset.mem_singleton.mp ht2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  have hcard : ({t₁, t₂} : Finset (AbstractSimplicialComplex.RealizationCell K 2)).card = 2 :=
    Finset.card_pair hne
  have hSle : S.card ≤ ({t₁, t₂} : Finset _).card := by
    rw [hcard]
    simpa [S, edgeFaceDegree] using hdeg
  exact (Finset.eq_of_subset_of_card_le hsub hSle).symm

/-- The fundamental `2`-chain `∑_{t ∈ K_2} t` over `ZMod 2`. -/
def fundamentalTwoChain [Finite ι] (K : AbstractSimplicialComplex ι) :
    TauCeti.OrderedSimplicialChain K (ZMod 2) 2 :=
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
  ∑ t : AbstractSimplicialComplex.RealizationCell K 2, Finsupp.single t (1 : ZMod 2)

private theorem fundamentalTwoChain_apply [Finite ι] (K : AbstractSimplicialComplex ι)
    (t : AbstractSimplicialComplex.RealizationCell K 2) :
    fundamentalTwoChain K t = 1 := by
  classical
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
  simp [fundamentalTwoChain, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Every `2`-cycle over `ZMod 2` on a gated triangulated `2`-manifold is a scalar multiple of
`fundamentalTwoChain K`. -/
private theorem eq_smul_fundamentalTwoChain_of_mem_ker [Finite ι]
    {K : AbstractSimplicialComplex ι} (hgate : IsTriangulated2ManifoldGate K)
    {z : TauCeti.OrderedSimplicialChain K (ZMod 2) 2}
    (hz : z ∈ LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1)) :
    ∃ c : ZMod 2, z = c • fundamentalTwoChain K := by
  classical
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
  have hadj_eq : ∀ t₁ t₂ : AbstractSimplicialComplex.RealizationCell K 2,
      (dualGraph K).Adj t₁ t₂ → z t₁ = z t₂ := by
    rintro t₁ t₂ ⟨hne, e, h1, h2⟩
    have hdeg : edgeFaceDegree K e ≤ 2 := by
      rcases hgate.edge_degree e with h | h <;> omega
    have hbd := congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp hz)) e
    rw [Finsupp.zero_apply, boundary_one_zmod2_apply K z e,
      filter_incident_eq_pair hdeg hne h1 h2, Finset.sum_pair hne] at hbd
    have hneg : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hneg (z t₁) (z t₂) hbd
  have hconst : ∀ t₁ t₂ : AbstractSimplicialComplex.RealizationCell K 2, z t₁ = z t₂ := by
    intro t₁ t₂
    obtain ⟨walk⟩ := hgate.dual_connected t₁ t₂
    induction walk with
    | nil => rfl
    | @cons a b c hab _ ih => exact (hadj_eq a b hab).trans ih
  obtain ⟨t₀⟩ := hgate.dual_connected.nonempty
  refine ⟨z t₀, ?_⟩
  ext t
  rw [Finsupp.smul_apply, fundamentalTwoChain_apply, smul_eq_mul, mul_one]
  exact hconst t t₀

/-- **`β_2` Topological Gate Theorem over `ZMod 2`** (`main.tex:584-600`):
For a finite triangulated `2`-manifold satisfying `IsTriangulated2ManifoldGate K`,
`β_2(K; ZMod 2) = 1` if `|E_∂| = 0` (closed) and `β_2(K; ZMod 2) = 0` if `|E_∂| > 0`
(with boundary). -/
theorem betti_two_gate_zmod2 [Finite ι] (K : AbstractSimplicialComplex ι)
    (hgate : IsTriangulated2ManifoldGate K) :
    simplicialBetti K (ZMod 2) 2 = if (boundaryEdges K).card = 0 then 1 else 0 := by
  classical
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 1) := Fintype.ofFinite _
  let : Fintype (AbstractSimplicialComplex.RealizationCell K 2) := Fintype.ofFinite _
  have : Module.Finite (ZMod 2) (TauCeti.OrderedSimplicialChain K (ZMod 2) 2) :=
    Module.Finite.of_basis Finsupp.basisSingleOne
  have hbetti_ker : simplicialBetti K (ZMod 2) 2 =
      Module.finrank (ZMod 2)
        (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1)) := by
    have htop := simplicialBetti_top K (ZMod 2) 2 hgate.no_three_simplices
    have hrk := LinearMap.finrank_range_add_finrank_ker
      (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1)
    have hr2 : boundaryRank K (ZMod 2) 2 =
        Module.finrank (ZMod 2)
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1)) := by
      rw [boundaryRank_eq_chainComplexDiffRank,
        chainComplexDiffRank_orderedSimplicialChainComplex_succ]
    have hfin := finrank_orderedSimplicialChain K (ZMod 2) 2
    change Module.finrank (ZMod 2)
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1)) +
      Module.finrank (ZMod 2)
        (LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1)) =
      Module.finrank (ZMod 2) (TauCeti.OrderedSimplicialChain K (ZMod 2) 2) at hrk
    rw [← hr2, hfin] at hrk
    omega
  rw [hbetti_ker]
  have hbd_fund : ∀ e : AbstractSimplicialComplex.RealizationCell K 1,
      TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1 (fundamentalTwoChain K) e =
        (edgeFaceDegree K e : ZMod 2) := by
    intro e
    rw [boundary_one_zmod2_apply]
    simp only [fundamentalTwoChain_apply, Finset.sum_const, nsmul_eq_mul, mul_one, edgeFaceDegree]
  split_ifs with hclosed
  · have hmem : fundamentalTwoChain K ∈
        LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1) := by
      rw [LinearMap.mem_ker]
      ext e
      rw [Finsupp.zero_apply, hbd_fund e]
      have hne1 : edgeFaceDegree K e ≠ 1 := by
        intro h1
        have he : e ∈ boundaryEdges K := Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩
        have hpos : 0 < (boundaryEdges K).card := Finset.card_pos.mpr ⟨e, he⟩
        omega
      rcases hgate.edge_degree e with h1 | h2
      · exact (hne1 h1).elim
      · rw [h2]; decide
    have hker : LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1) =
        Submodule.span (ZMod 2) {fundamentalTwoChain K} := by
      apply le_antisymm
      · intro z hz
        obtain ⟨c, rfl⟩ := eq_smul_fundamentalTwoChain_of_mem_ker hgate hz
        exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hmem
    have hnz : fundamentalTwoChain K ≠ 0 := by
      obtain ⟨t₀⟩ := hgate.dual_connected.nonempty
      intro h0
      have := congrFun (congrArg DFunLike.coe h0) t₀
      rw [fundamentalTwoChain_apply, Finsupp.zero_apply] at this
      exact one_ne_zero this
    rw [hker, finrank_span_singleton hnz]
  · have hpos : 0 < (boundaryEdges K).card := Nat.pos_of_ne_zero hclosed
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
    have hdeg1 : edgeFaceDegree K e₀ = 1 := (Finset.mem_filter.mp he₀).2
    have hker : LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) 1) =
        ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot]
      obtain ⟨c, rfl⟩ := eq_smul_fundamentalTwoChain_of_mem_ker hgate hz
      have hbd0 := congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp hz)) e₀
      rw [map_smul, Finsupp.smul_apply, Finsupp.zero_apply, hbd_fund e₀, hdeg1, Nat.cast_one,
        smul_eq_mul, mul_one] at hbd0
      rw [hbd0, zero_smul]
    rw [hker, finrank_bot]

end BetaTwoGate

/-! ### Incremental Edge-Incidence Maintenance (`main.tex:602-612`) -/

section IncrementalEdgeCounter

variable {ι : Type u} [DecidableEq ι]

/-- The three edges of a `2`-simplex `[u, v, w]`. -/
def triangleEdges (u v w : ι) : Finset (Finset ι) :=
  {{u, v}, {v, w}, {u, w}}

private theorem triangleEdges_pairwise_ne {u v w : ι}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ({u, v} : Finset ι) ≠ {v, w} ∧
    ({u, v} : Finset ι) ≠ {u, w} ∧
    ({v, w} : Finset ι) ≠ {u, w} := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hu : u ∈ ({v, w} : Finset ι) := h ▸ Finset.mem_insert_self u {v}
    rcases Finset.mem_insert.mp hu with rfl | huw'
    · exact huv rfl
    · exact huw (Finset.mem_singleton.mp huw')
  · intro h
    have hv : v ∈ ({u, w} : Finset ι) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    rcases Finset.mem_insert.mp hv with rfl | hvw'
    · exact huv rfl
    · exact hvw (Finset.mem_singleton.mp hvw')
  · intro h
    have hv : v ∈ ({u, w} : Finset ι) := h ▸ Finset.mem_insert_self v {w}
    rcases Finset.mem_insert.mp hv with rfl | hvw'
    · exact huv rfl
    · exact hvw (Finset.mem_singleton.mp hvw')

/-- A triangle with three pairwise distinct vertices has exactly `3` distinct edges. -/
theorem card_triangleEdges {u v w : ι} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (triangleEdges u v w).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := triangleEdges_pairwise_ne huv hvw huw
  simp [triangleEdges, Finset.card_insert_of_notMem, h1, h2, h3]

/-- Edge-incidence state tracking all `1`-simplices, their incident `2`-simplex degrees, and the
cached boundary-edge count `|E_∂| = #{e ∈ edges | deg(e) = 1}` (`main.tex:602-612`). -/
structure EdgeDegreeState (ι : Type u) where
  /-- Current set of `1`-simplices `K_1`. -/
  edges : Finset (Finset ι)
  /-- Incident `2`-simplex count per edge (coincides with truncated `δ : K_1 → {0,1,2}` whenever
  the manifold precondition `∀ e, deg e ≤ 2` holds). -/
  deg : Finset ι → ℕ
  /-- Cached boundary-edge count `|E_∂|`. -/
  boundaryCount : ℕ
  /-- Invariant: `boundaryCount` equals the exact number of degree-1 edges in `edges`. -/
  boundaryCount_eq : boundaryCount = (edges.filter fun e => deg e = 1).card
  /-- Invariant: edges outside `edges` have degree `0`. -/
  deg_zero_of_notMem : ∀ e ∉ edges, deg e = 0

/-- Truncated degree map `δ(e) = min(deg(e), 2)` (`main.tex:605-607`), which equals `deg(e)`
whenever the manifold invariant `deg(e) ≤ 2` holds. -/
def EdgeDegreeState.truncatedDeg (st : EdgeDegreeState ι) (e : Finset ι) : ℕ :=
  min (st.deg e) 2

omit [DecidableEq ι] in
theorem EdgeDegreeState.truncatedDeg_eq_of_le_two (st : EdgeDegreeState ι)
    (hmani : ∀ e, st.deg e ≤ 2) (e : Finset ι) :
    st.truncatedDeg e = st.deg e :=
  min_eq_left (hmani e)

/-- Incremental single-edge degree increment by `1`, updating `boundaryCount` in `O(1)`. -/
def incEdgeDeg (st : EdgeDegreeState ι) (e : Finset ι) : EdgeDegreeState ι where
  edges := insert e st.edges
  deg := fun e' => if e' = e then st.deg e + 1 else st.deg e'
  boundaryCount :=
    if st.deg e = 0 then st.boundaryCount + 1
    else if st.deg e = 1 then st.boundaryCount - 1
    else st.boundaryCount
  boundaryCount_eq := by
    have hsplit : (insert e st.edges).filter (fun e' =>
        (if e' = e then st.deg e + 1 else st.deg e') = 1) =
        if st.deg e = 0 then
          insert e (st.edges.filter fun e' => st.deg e' = 1)
        else
          (st.edges.filter fun e' => st.deg e' = 1).erase e := by
      ext e'
      by_cases h0 : st.deg e = 0
      · simp only [h0, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
        by_cases he : e' = e
        · subst he; simp [h0]
        · simp [he]
      · simp only [h0, ↓reduceIte, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases he : e' = e
        · subst he; simp; omega
        · simp [he]
    rw [hsplit, st.boundaryCount_eq]
    by_cases h0 : st.deg e = 0
    · have hnotmem : e ∉ st.edges.filter (fun e' => st.deg e' = 1) := by
        simp [Finset.mem_filter, h0]
      simp [h0, Finset.card_insert_of_notMem hnotmem]
    · by_cases h1 : st.deg e = 1
      · have hmem_edges : e ∈ st.edges := by
          by_contra hnot
          have := st.deg_zero_of_notMem e hnot
          omega
        have hmem : e ∈ st.edges.filter (fun e' => st.deg e' = 1) :=
          Finset.mem_filter.mpr ⟨hmem_edges, h1⟩
        simp [h1, Finset.card_erase_of_mem hmem]
      · simp [h0, h1]
  deg_zero_of_notMem := fun e' he' => by
    have hne : e' ≠ e := fun h => he' (h ▸ Finset.mem_insert_self e st.edges)
    have hnot : e' ∉ st.edges := fun h => he' (Finset.mem_insert_of_mem h)
    simp [hne, st.deg_zero_of_notMem e' hnot]

/-- Incremental single-edge degree decrement by `1`, updating `boundaryCount` in `O(1)`. -/
def decEdgeDeg (st : EdgeDegreeState ι) (e : Finset ι) : EdgeDegreeState ι where
  edges := st.edges
  deg := fun e' => if e' = e then st.deg e - 1 else st.deg e'
  boundaryCount :=
    if st.deg e = 2 then st.boundaryCount + 1
    else if st.deg e = 1 then st.boundaryCount - 1
    else st.boundaryCount
  boundaryCount_eq := by
    have hsplit : st.edges.filter (fun e' =>
        (if e' = e then st.deg e - 1 else st.deg e') = 1) =
        if st.deg e = 2 then
          insert e (st.edges.filter fun e' => st.deg e' = 1)
        else
          (st.edges.filter fun e' => st.deg e' = 1).erase e := by
      ext e'
      by_cases h2 : st.deg e = 2
      · have he_mem : e ∈ st.edges := by
          by_contra hnot
          have := st.deg_zero_of_notMem e hnot
          omega
        simp only [h2, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
        by_cases he : e' = e
        · subst he; simp [he_mem, h2]
        · simp [he]
      · simp only [h2, ↓reduceIte, Finset.mem_filter, Finset.mem_erase]
        by_cases he : e' = e
        · subst he; simp; omega
        · simp [he]
    rw [hsplit, st.boundaryCount_eq]
    by_cases h2 : st.deg e = 2
    · have hnotmem : e ∉ st.edges.filter (fun e' => st.deg e' = 1) := by
        simp [Finset.mem_filter, h2]
      simp [h2, Finset.card_insert_of_notMem hnotmem]
    · by_cases h1 : st.deg e = 1
      · have he_mem : e ∈ st.edges := by
          by_contra hnot
          have := st.deg_zero_of_notMem e hnot
          omega
        have hmem : e ∈ st.edges.filter (fun e' => st.deg e' = 1) :=
          Finset.mem_filter.mpr ⟨he_mem, h1⟩
        simp [h1, Finset.card_erase_of_mem hmem]
      · simp [h2, h1]
  deg_zero_of_notMem := fun e' he' => by
    by_cases he : e' = e
    · subst he
      simp [st.deg_zero_of_notMem e' he']
    · simp [he, st.deg_zero_of_notMem e' he']

/-- Incremental `O(1)` update of `EdgeDegreeState` upon inserting a `2`-simplex `[u, v, w]`
(`main.tex:608-611`). -/
def insertTriangleDeg (st : EdgeDegreeState ι) (u v w : ι) : EdgeDegreeState ι :=
  incEdgeDeg (incEdgeDeg (incEdgeDeg st {u, v}) {v, w}) {u, w}

/-- Incremental `O(1)` update of `EdgeDegreeState` upon deleting a `2`-simplex `[u, v, w]`
(`main.tex:608-611`). -/
def deleteTriangleDeg (st : EdgeDegreeState ι) (u v w : ι) : EdgeDegreeState ι :=
  decEdgeDeg (decEdgeDeg (decEdgeDeg st {u, v}) {v, w}) {u, w}

/-- Inserting a triangle `[u, v, w]` with distinct vertices increments the degree of its three
edges by `1`, leaves all other edges unchanged, and maintains the exact boundary-edge count
`|E_∂|`. -/
theorem insertTriangleDeg_spec (st : EdgeDegreeState ι) {u v w : ι}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    let st' := insertTriangleDeg st u v w
    st'.boundaryCount = (st'.edges.filter fun e => st'.deg e = 1).card ∧
    ∀ e, st'.deg e = st.deg e + if e ∈ triangleEdges u v w then 1 else 0 := by
  refine ⟨(insertTriangleDeg st u v w).boundaryCount_eq, fun e => ?_⟩
  obtain ⟨h1, h2, h3⟩ := triangleEdges_pairwise_ne huv hvw huw
  dsimp only [insertTriangleDeg, incEdgeDeg, triangleEdges]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases he1 : e = {u, v}
  · subst he1
    simp [h1, h2]
  · by_cases he2 : e = {v, w}
    · subst he2
      simp [he1, h3]
    · by_cases he3 : e = {u, w}
      · subst he3
        simp [he1, he2]
      · simp [he1, he2, he3]

/-- Deleting a triangle `[u, v, w]` with distinct vertices decrements the degree of its three
edges by `1`, leaves all other edges unchanged, and maintains the exact boundary-edge count
`|E_∂|`. -/
theorem deleteTriangleDeg_spec (st : EdgeDegreeState ι) {u v w : ι}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    let st' := deleteTriangleDeg st u v w
    st'.boundaryCount = (st'.edges.filter fun e => st'.deg e = 1).card ∧
    ∀ e, st'.deg e = st.deg e - if e ∈ triangleEdges u v w then 1 else 0 := by
  refine ⟨(deleteTriangleDeg st u v w).boundaryCount_eq, fun e => ?_⟩
  obtain ⟨h1, h2, h3⟩ := triangleEdges_pairwise_ne huv hvw huw
  dsimp only [deleteTriangleDeg, decEdgeDeg, triangleEdges]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases he1 : e = {u, v}
  · subst he1
    simp [h1, h2]
  · by_cases he2 : e = {v, w}
    · subst he2
      simp [he1, h3]
    · by_cases he3 : e = {u, w}
      · subst he3
        simp [he1, he2]
      · simp [he1, he2, he3]

end IncrementalEdgeCounter

/-! ### Surface Betti Profiles and Port Toggle Laws
(`main.tex:614-616`, `main.tex:1056-1058`, `main.tex:1136-1138`) -/

section SurfaceBettiGates

variable {ι : Type u} [LinearOrder ι] [Finite ι]

/-- **Surface Betti profile over `ZMod 2`** (`main.tex:615`, `main.tex:1057`, `main.tex:1136`):
for a connected triangulated surface `K` satisfying `IsTriangulated2ManifoldGate K` with Euler
characteristic `χ(K) = 2 - 2g - b` and `b = 0 ↔ |E_∂| = 0`:
* `β_0 = 1`,
* `β_2 = 1` if `b = 0` else `0`,
* `β_1 = 2g + (b - 1)` (equivalently `(β_1 : ℤ) = 2g + max(0, b - 1)`). -/
theorem surface_betti_profile (K : AbstractSimplicialComplex ι)
    (hgate : IsTriangulated2ManifoldGate K) (hconn : (oneSkeleton K).Connected)
    (g b : ℕ) (hchi : eulerCharacteristic K 2 = 2 - 2 * (g : ℤ) - (b : ℤ))
    (hb : b = 0 ↔ (boundaryEdges K).card = 0) :
    simplicialBetti K (ZMod 2) 0 = 1 ∧
    simplicialBetti K (ZMod 2) 2 = (if b = 0 then 1 else 0) ∧
    simplicialBetti K (ZMod 2) 1 = 2 * g + (b - 1) ∧
    (simplicialBetti K (ZMod 2) 1 : ℤ) = 2 * (g : ℤ) + max 0 ((b : ℤ) - 1) := by
  have hb0 : simplicialBetti K (ZMod 2) 0 = 1 :=
    simplicialBetti_zero_eq_one_of_connected K (ZMod 2) hconn
  have hb2 : simplicialBetti K (ZMod 2) 2 = if b = 0 then 1 else 0 := by
    rw [betti_two_gate_zmod2 K hgate]
    by_cases h0 : b = 0
    · simp [h0, hb.mp h0]
    · have hne : (boundaryEdges K).card ≠ 0 := fun hc => h0 (hb.mpr hc)
      simp [h0, hne]
  have hep := eulerCharacteristic_eq_alternating_betti K (ZMod 2) 2 hgate.no_three_simplices
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hep
  simp only [pow_zero, one_mul, pow_one, neg_mul, even_two, Even.neg_pow, one_pow] at hep
  rw [hchi, hb0, hb2] at hep
  refine ⟨hb0, hb2, ?_, ?_⟩
  · cases b with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, ↓reduceIte, Nat.cast_one, Nat.zero_sub, add_zero] at hep ⊢
      omega
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero, add_zero, Nat.add_sub_cancel] at hep ⊢
      omega
  · cases b with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, ↓reduceIte, Nat.cast_one] at hep ⊢
      have hmax : max (0 : ℤ) (0 - 1) = 0 := by decide
      rw [hmax, add_zero]
      omega
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero, add_zero] at hep ⊢
      have hmax : max (0 : ℤ) (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by
        rw [max_eq_right] <;> omega
      rw [hmax]
      omega

/-- **Genus-`0` surface Betti profile** (`main.tex:615`, `main.tex:813-819`, `main.tex:1057`):
for a genus-`0` surface with `b` boundary components (`χ = 2 - b`),
`β_0 = 1`, `β_1 = max(0, b - 1)`, `β_2 = 1[b = 0]`. -/
theorem genus_zero_betti_profile (K : AbstractSimplicialComplex ι)
    (hgate : IsTriangulated2ManifoldGate K) (hconn : (oneSkeleton K).Connected)
    (b : ℕ) (hchi : eulerCharacteristic K 2 = 2 - (b : ℤ))
    (hb : b = 0 ↔ (boundaryEdges K).card = 0) :
    simplicialBetti K (ZMod 2) 0 = 1 ∧
    (simplicialBetti K (ZMod 2) 1 : ℤ) = max 0 ((b : ℤ) - 1) ∧
    simplicialBetti K (ZMod 2) 2 = if b = 0 then 1 else 0 := by
  have h := surface_betti_profile K hgate hconn 0 b (by simpa using hchi) hb
  exact ⟨h.1, by simpa using h.2.2.2, h.2.1⟩

/-- **Closed orientable surface Betti profile** (`main.tex:1136`):
when all ports are sealed (`b = 0`), `β_0 = 1`, `β_1 = 2g`, `β_2 = 1`. -/
theorem closed_surface_betti_profile (K : AbstractSimplicialComplex ι)
    (hgate : IsTriangulated2ManifoldGate K) (hconn : (oneSkeleton K).Connected)
    (g : ℕ) (hchi : eulerCharacteristic K 2 = 2 - 2 * (g : ℤ))
    (hclosed : (boundaryEdges K).card = 0) :
    simplicialBetti K (ZMod 2) 0 = 1 ∧
    simplicialBetti K (ZMod 2) 1 = 2 * g ∧
    simplicialBetti K (ZMod 2) 2 = 1 := by
  have h := surface_betti_profile K hgate hconn g 0 (by simpa using hchi)
    (by simp [hclosed])
  exact ⟨h.1, by simpa using h.2.2.1, by simpa using h.2.1⟩

/-- **Single-port opening transition law** (`main.tex:1138`):
when opening a single membrane disk port on a connected genus-`g` surface decrements `χ` by `1`
and increments the boundary-component count `b ↦ b + 1`:
* if `b = 0` (opening the first port), `β_1` stays `2g` and `β_2` drops `1 → 0`;
* if `b ≥ 1` (opening an additional port), `β_1` increments by `1` and `β_2` stays `0`. -/
theorem disk_port_open_betti_transition
    (K K' : AbstractSimplicialComplex ι)
    (hgate : IsTriangulated2ManifoldGate K) (hconn : (oneSkeleton K).Connected)
    (hgate' : IsTriangulated2ManifoldGate K') (hconn' : (oneSkeleton K').Connected)
    (g b : ℕ)
    (hchi : eulerCharacteristic K 2 = 2 - 2 * (g : ℤ) - (b : ℤ))
    (hchi' : eulerCharacteristic K' 2 = eulerCharacteristic K 2 - 1)
    (hb : b = 0 ↔ (boundaryEdges K).card = 0)
    (hb' : (boundaryEdges K').card ≠ 0) :
    simplicialBetti K' (ZMod 2) 0 = simplicialBetti K (ZMod 2) 0 ∧
    (b = 0 →
      simplicialBetti K' (ZMod 2) 1 = simplicialBetti K (ZMod 2) 1 ∧
      simplicialBetti K (ZMod 2) 2 = 1 ∧
      simplicialBetti K' (ZMod 2) 2 = 0) ∧
    (1 ≤ b →
      simplicialBetti K' (ZMod 2) 1 = simplicialBetti K (ZMod 2) 1 + 1 ∧
      simplicialBetti K (ZMod 2) 2 = 0 ∧
      simplicialBetti K' (ZMod 2) 2 = 0) := by
  have h1 := surface_betti_profile K hgate hconn g b hchi hb
  have hchi_eq : eulerCharacteristic K' 2 = 2 - 2 * (g : ℤ) - ((b + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  have h2 := surface_betti_profile K' hgate' hconn' g (b + 1) hchi_eq
    (by simp [hb'])
  refine ⟨by rw [h1.1, h2.1], fun hb0 => ?_, fun hb1 => ?_⟩
  · subst hb0
    simp only [↓reduceIte, Nat.zero_sub, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel] at h1 h2
    exact ⟨by rw [h1.2.2.1, h2.2.2.1], h1.2.1, h2.2.1⟩
  · have hne : b ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at h1 h2
    refine ⟨?_, h1.2.1, h2.2.1⟩
    rw [h1.2.2.1, h2.2.2.1]
    omega

end SurfaceBettiGates

end Papers.arxiv_2508_14429
