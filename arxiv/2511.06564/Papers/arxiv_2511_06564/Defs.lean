module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the Average-Case Graph Search Problem with Non-Uniform Costs

This module formalizes Section 2 (`main.tex:160-356`, `arXiv:2511.06564`) of Michał Szyfelbein's
*Approximating the Average-Case Graph Search Problem with Non-Uniform Costs*:

## Main definitions

* `setWeight`, `setCost`, `totalWeight`: additive vertex weight and cost sums on subsets of `V`.
* `IsConnectedSubset`: nonempty vertex subsets inducing a connected subgraph of `G`.
* `subgraphNeighbors`: the external neighborhood `N_G(U)` of a vertex subset `U`.
* `componentsAfterDelete`: connected components of `G[U \ S]`, as `Finset V`s.
* `IsWeightBoundedSeparator`, `IsAlphaSeparator`: weighted vertex separators (`main.tex:319-323`).
* `VertexCutOn`, `VertexCut`, `vertexCutRatio`, `optMinRatioVertexCutOn`: the Min-Ratio Vertex
  Cut Problem (`main.tex:326-333`).
-/

public section

namespace Papers.arxiv_2511_06564

section GraphWeights

variable {V : Type*}

/-- Total weight `w(S) = ∑ v ∈ S, w v` of a vertex subset `S`. -/
def setWeight (w : V → ℕ) (S : Finset V) : ℕ :=
  ∑ v ∈ S, w v

/-- Total query cost `c(S) = ∑ v ∈ S, c v` of a vertex subset `S`. -/
def setCost (c : V → ℕ) (S : Finset V) : ℕ :=
  ∑ v ∈ S, c v

/-- Total vertex weight `w(G) = ∑ v, w v` of the entire graph. -/
def totalWeight [Fintype V] (w : V → ℕ) : ℕ :=
  ∑ v : V, w v

/-- Sum expression for `setWeight`. -/
theorem setWeight_eq_sum (w : V → ℕ) (S : Finset V) : setWeight w S = ∑ v ∈ S, w v := by
  rfl

/-- Sum expression for `setCost`. -/
theorem setCost_eq_sum (c : V → ℕ) (S : Finset V) : setCost c S = ∑ v ∈ S, c v := by
  rfl

/-- Sum expression for `totalWeight`. -/
theorem totalWeight_eq_sum [Fintype V] (w : V → ℕ) : totalWeight w = ∑ v : V, w v := by
  rfl

@[simp]
theorem setWeight_empty (w : V → ℕ) : setWeight w ∅ = 0 := by
  simp [setWeight]

@[simp]
theorem setCost_empty (c : V → ℕ) : setCost c ∅ = 0 := by
  simp [setCost]

@[simp]
theorem setWeight_singleton (w : V → ℕ) (v : V) : setWeight w {v} = w v := by
  simp [setWeight]

@[simp]
theorem setCost_singleton (c : V → ℕ) (v : V) : setCost c {v} = c v := by
  simp [setCost]

@[simp]
theorem setWeight_univ [Fintype V] (w : V → ℕ) : setWeight w Finset.univ = totalWeight w := by
  simp [setWeight, totalWeight]

/-- Weight is monotone under subset inclusion. -/
@[gcongr]
theorem setWeight_mono (w : V → ℕ) {S T : Finset V} (h : S ⊆ T) :
    setWeight w S ≤ setWeight w T :=
  Finset.sum_le_sum_of_subset h

/-- Cost is monotone under subset inclusion. -/
@[gcongr]
theorem setCost_mono (c : V → ℕ) {S T : Finset V} (h : S ⊆ T) :
    setCost c S ≤ setCost c T :=
  Finset.sum_le_sum_of_subset h

/-- Weight of any subset is at most the total weight of the graph. -/
theorem setWeight_le_totalWeight [Fintype V] (w : V → ℕ) (S : Finset V) :
    setWeight w S ≤ totalWeight w :=
  setWeight_mono w (Finset.subset_univ S)

/-- Additivity of vertex weight on disjoint subsets. -/
theorem setWeight_union_of_disjoint [DecidableEq V] (w : V → ℕ) {S T : Finset V}
    (h : Disjoint S T) : setWeight w (S ∪ T) = setWeight w S + setWeight w T :=
  Finset.sum_union h

/-- Additivity of query cost on disjoint subsets. -/
theorem setCost_union_of_disjoint [DecidableEq V] (c : V → ℕ) {S T : Finset V}
    (h : Disjoint S T) : setCost c (S ∪ T) = setCost c S + setCost c T :=
  Finset.sum_union h

/-- Weight decomposition into `S` and `U \ S` when `S ⊆ U`. -/
theorem setWeight_sdiff_add [DecidableEq V] (w : V → ℕ) {S U : Finset V} (h : S ⊆ U) :
    setWeight w (U \ S) + setWeight w S = setWeight w U :=
  Finset.sum_sdiff h

/-- Weight additivity over a pairwise disjoint family of vertex sets. -/
theorem setWeight_biUnion {ι : Type*} [DecidableEq V] (w : V → ℕ) {s : Finset ι}
    {f : ι → Finset V} (h : (s : Set ι).PairwiseDisjoint f) :
    setWeight w (s.biUnion f) = ∑ i ∈ s, setWeight w (f i) :=
  Finset.sum_biUnion h

/-- Cost additivity over a pairwise disjoint family of vertex sets. -/
theorem setCost_biUnion {ι : Type*} [DecidableEq V] (c : V → ℕ) {s : Finset ι}
    {f : ι → Finset V} (h : (s : Set ι).PairwiseDisjoint f) :
    setCost c (s.biUnion f) = ∑ i ∈ s, setCost c (f i) :=
  Finset.sum_biUnion h

/-- A subset with positive weight is nonempty. -/
theorem nonempty_of_setWeight_pos {w : V → ℕ} {S : Finset V} (h : 0 < setWeight w S) :
    S.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  simp [hne] at h

/-- Every element of a subset contributes at most the subset weight. -/
theorem weight_le_setWeight (w : V → ℕ) {v : V} {S : Finset V} (hv : v ∈ S) :
    w v ≤ setWeight w S :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv

/-- Every element of a subset contributes at most the subset cost. -/
theorem cost_le_setCost (c : V → ℕ) {v : V} {S : Finset V} (hv : v ∈ S) :
    c v ≤ setCost c S :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv

/-- If `w(S) = 0`, every vertex in `S` has weight `0`. -/
theorem eq_zero_of_setWeight_eq_zero {w : V → ℕ} {S : Finset V} (h : setWeight w S = 0)
    {v : V} (hv : v ∈ S) : w v = 0 :=
  Finset.sum_eq_zero_iff.mp h v hv

end GraphWeights

section Connectivity

variable {V : Type*}

/-- A vertex subset `U ⊆ V` is a connected subgraph carrier when `U` is nonempty and the induced
subgraph `G[U]` is connected. -/
def IsConnectedSubset (G : SimpleGraph V) (U : Finset V) : Prop :=
  U.Nonempty ∧ (G.induce (U : Set V)).Connected

/-- Extracting nonemptiness from `IsConnectedSubset`. -/
theorem IsConnectedSubset.nonempty {G : SimpleGraph V} {U : Finset V}
    (h : IsConnectedSubset G U) : U.Nonempty :=
  h.1

/-- Extracting connectedness of the induced subgraph from `IsConnectedSubset`. -/
theorem IsConnectedSubset.connected {G : SimpleGraph V} {U : Finset V}
    (h : IsConnectedSubset G U) : (G.induce (U : Set V)).Connected :=
  h.2

/-- Characterization of `IsConnectedSubset`. -/
theorem isConnectedSubset_iff {G : SimpleGraph V} {U : Finset V} :
    IsConnectedSubset G U ↔ U.Nonempty ∧ (G.induce (U : Set V)).Connected :=
  Iff.rfl

/-- A connected graph induces a connected subset on `Finset.univ`. -/
theorem isConnectedSubset_univ [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    IsConnectedSubset G Finset.univ := by
  have : Nonempty V := hG.nonempty
  refine ⟨Finset.univ_nonempty, ?_⟩
  rw [Finset.coe_univ]
  have hIso : G.induce (Set.univ : Set V) ≃g G := SimpleGraph.induceUnivIso G
  refine ⟨fun u v => ?_⟩
  have hreach : G.Reachable (hIso u) (hIso v) := hG (hIso u) (hIso v)
  have hback := hreach.map hIso.symm.toHom
  simpa using hback

/-- Every singleton subset induces a connected subgraph. -/
theorem isConnectedSubset_singleton (G : SimpleGraph V) (v : V) :
    IsConnectedSubset G {v} := by
  refine ⟨Finset.singleton_nonempty v, ?_⟩
  have : Nonempty ({v} : Finset V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  have ha' : a = v := Finset.mem_singleton.mp ha
  have hb' : b = v := Finset.mem_singleton.mp hb
  subst ha' hb'
  exact SimpleGraph.Reachable.refl _

/-- Any nonempty proper subset `A ⊆ U` of a connected subset `U` has an edge crossing to a
vertex in `U` outside `A`. -/
theorem IsConnectedSubset.exists_adj_crossing {G : SimpleGraph V} {U A : Finset V}
    (hU : IsConnectedSubset G U) (hAU : A ⊆ U) (hA : A.Nonempty)
    (hUA : ∃ b ∈ U, b ∉ A) :
    ∃ a ∈ A, ∃ b ∈ U, b ∉ A ∧ G.Adj a b := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀U, hb₀A⟩ := hUA
  obtain ⟨p⟩ := hU.connected ⟨a₀, hAU ha₀⟩ ⟨b₀, hb₀U⟩
  have hwalk : ∀ {x y : (U : Set V)} (_ : (G.induce (U : Set V)).Walk x y),
      x.1 ∈ A → y.1 ∉ A → ∃ a ∈ A, ∃ b ∈ U, b ∉ A ∧ G.Adj a b := by
    intro x y q
    induction q with
    | nil =>
      intro hx hy
      exact absurd hx hy
    | @cons u v w hadj rest ih =>
      intro hu hw
      by_cases hv : v.1 ∈ A
      · exact ih hv hw
      · exact ⟨u.1, hu, v.1, v.2, hv, hadj⟩
  exact hwalk p ha₀ hb₀A

/-- The external vertex neighborhood `N_G(H)` within the ambient graph (`main.tex:171`). -/
noncomputable def subgraphNeighbors [Fintype V] (G : SimpleGraph V) (H : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => x ∉ H ∧ ∃ u ∈ H, G.Adj x u

/-- Membership characterization for `subgraphNeighbors`. -/
theorem mem_subgraphNeighbors [Fintype V] {G : SimpleGraph V} {H : Finset V} {x : V} :
    x ∈ subgraphNeighbors G H ↔ x ∉ H ∧ ∃ u ∈ H, G.Adj x u := by
  classical
  simp [subgraphNeighbors]

/-- `subgraphNeighbors G H` is disjoint from `H`. -/
theorem disjoint_subgraphNeighbors [Fintype V] (G : SimpleGraph V) (H : Finset V) :
    Disjoint (subgraphNeighbors G H) H := by
  rw [Finset.disjoint_left]
  intro x hx
  exact (mem_subgraphNeighbors.mp hx).1

/-- A proper nonempty subset of a connected subset has at least one neighbor inside it. -/
theorem subgraphNeighbors_inter_nonempty_of_ssubset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U H : Finset V}
    (hU : IsConnectedSubset G U) (hH : H.Nonempty) (hHU : H ⊂ U) :
    (subgraphNeighbors G H ∩ U).Nonempty := by
  have hex : ∃ b ∈ U, b ∉ H := by
    obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr hHU.not_subset
    exact ⟨b, (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩
  obtain ⟨u, huH, v, hvU, hvH, hadj⟩ := hU.exists_adj_crossing hHU.subset hH hex
  exact ⟨v, Finset.mem_inter.mpr ⟨mem_subgraphNeighbors.mpr ⟨hvH, u, huH, hadj.symm⟩, hvU⟩⟩

/-- Vertex finset of a single connected component of `G[U \ S]`. -/
private noncomputable def compFinset (G : SimpleGraph V) (U S : Finset V)
    (C : (G.induce {v : V | v ∈ U ∧ v ∉ S}).ConnectedComponent) : Finset V := by
  classical
  exact U.filter fun v =>
    ∃ hv : v ∈ U ∧ v ∉ S,
      (G.induce {v : V | v ∈ U ∧ v ∉ S}).connectedComponentMk ⟨v, hv⟩ = C

private theorem mem_compFinset_iff {G : SimpleGraph V} {U S : Finset V}
    {C : (G.induce {v : V | v ∈ U ∧ v ∉ S}).ConnectedComponent} {v : V} :
    v ∈ compFinset G U S C ↔
      ∃ hv : v ∈ U ∧ v ∉ S,
        (G.induce {v : V | v ∈ U ∧ v ∉ S}).connectedComponentMk ⟨v, hv⟩ = C := by
  classical
  simp only [compFinset, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hv, _⟩
  exact hv.1

/-- The finset of connected components of `G[U \ S]`, each represented as its vertex `Finset V`.
This formalizes `G - S` (and `H - S` for a subgraph `H` on `U`) from `main.tex:163-167`. -/
noncomputable def componentsAfterDelete (G : SimpleGraph V) (U S : Finset V) :
    Finset (Finset V) := by
  classical
  exact (U.filter (· ∉ S)).attach.image fun ⟨v, hv⟩ =>
    have hmem : v ∈ U ∧ v ∉ S := by
      simpa [Finset.mem_filter] using hv
    compFinset G U S
      ((G.induce {x : V | x ∈ U ∧ x ∉ S}).connectedComponentMk ⟨v, hmem⟩)

private theorem mem_componentsAfterDelete_iff_exists_comp {G : SimpleGraph V}
    {U S C : Finset V} :
    C ∈ componentsAfterDelete G U S ↔
      ∃ comp : (G.induce {x : V | x ∈ U ∧ x ∉ S}).ConnectedComponent,
        C = compFinset G U S comp := by
  classical
  simp only [componentsAfterDelete, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨comp, rfl⟩
    obtain ⟨⟨v, hv⟩, rfl⟩ := comp.exists_rep
    exact ⟨v, Finset.mem_filter.mpr hv, rfl⟩

/-- Every vertex of a component of `G[U \ S]` belongs to `U` and not to `S`. -/
theorem mem_and_notMem_of_mem_componentsAfterDelete {G : SimpleGraph V} {U S C : Finset V}
    (hC : C ∈ componentsAfterDelete G U S) {v : V} (hv : v ∈ C) : v ∈ U ∧ v ∉ S := by
  obtain ⟨comp, rfl⟩ := mem_componentsAfterDelete_iff_exists_comp.mp hC
  exact (mem_compFinset_iff.mp hv).1

/-- Every component of `G[U \ S]` is a subset of `U \ S`. -/
theorem subset_sdiff_of_mem_componentsAfterDelete [DecidableEq V] {G : SimpleGraph V}
    {U S C : Finset V} (hC : C ∈ componentsAfterDelete G U S) : C ⊆ U \ S := by
  intro v hv
  exact Finset.mem_sdiff.mpr (mem_and_notMem_of_mem_componentsAfterDelete hC hv)

/-- Every component of `G[U \ S]` is a subset of `U`. -/
theorem subset_of_mem_componentsAfterDelete {G : SimpleGraph V} {U S C : Finset V}
    (hC : C ∈ componentsAfterDelete G U S) : C ⊆ U :=
  fun _ hv => (mem_and_notMem_of_mem_componentsAfterDelete hC hv).1

/-- Every component of `G[U \ S]` is disjoint from `S`. -/
theorem disjoint_of_mem_componentsAfterDelete {G : SimpleGraph V} {U S C : Finset V}
    (hC : C ∈ componentsAfterDelete G U S) : Disjoint C S := by
  rw [Finset.disjoint_left]
  intro v hv
  exact (mem_and_notMem_of_mem_componentsAfterDelete hC hv).2

/-- Every component of `G[U \ S]` is a connected subset of `G`. -/
theorem isConnectedSubset_of_mem_componentsAfterDelete {G : SimpleGraph V} {U S C : Finset V}
    (hC : C ∈ componentsAfterDelete G U S) : IsConnectedSubset G C := by
  obtain ⟨comp, rfl⟩ := mem_componentsAfterDelete_iff_exists_comp.mp hC
  obtain ⟨⟨v₀, hv₀⟩, rfl⟩ := comp.exists_rep
  let rem : Set V := {x : V | x ∈ U ∧ x ∉ S}
  let target := (G.induce rem).connectedComponentMk ⟨v₀, hv₀⟩
  have hv₀mem : v₀ ∈ compFinset G U S target := mem_compFinset_iff.mpr ⟨hv₀, rfl⟩
  refine ⟨⟨v₀, hv₀mem⟩, { preconnected := fun ⟨u, hu⟩ ⟨w, hw⟩ => ?_, nonempty := ⟨⟨v₀, hv₀mem⟩⟩ }⟩
  obtain ⟨hu', hEqU⟩ := mem_compFinset_iff.mp hu
  obtain ⟨hw', hEqW⟩ := mem_compFinset_iff.mp hw
  have hReach : (G.induce rem).Reachable ⟨u, hu'⟩ ⟨w, hw'⟩ :=
    SimpleGraph.ConnectedComponent.exact (hEqU.trans hEqW.symm)
  obtain ⟨p⟩ := hReach
  have hLift : ∀ {a b : {x : V // x ∈ rem}} (q : (G.induce rem).Walk a b)
      (ha : a.1 ∈ compFinset G U S target),
      ∃ (hb : b.1 ∈ compFinset G U S target),
        (G.induce (compFinset G U S target : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b q
    induction q with
    | nil =>
      intro ha
      exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons x y z hadj rest ih =>
      intro hx
      obtain ⟨_, hEqX⟩ := mem_compFinset_iff.mp hx
      have hy : y.1 ∈ compFinset G U S target := by
        refine mem_compFinset_iff.mpr ⟨y.2, ?_⟩
        exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj).symm).trans
          hEqX
      obtain ⟨hz, hRest⟩ := ih hy
      exact ⟨hz, (SimpleGraph.Adj.reachable (show (G.induce _).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from
        hadj)).trans hRest⟩
  obtain ⟨_, hRes⟩ := hLift p hu
  exact hRes

/-- Every vertex in `U` outside `S` belongs to a unique component of `G[U \ S]`. -/
theorem existsUnique_mem_componentsAfterDelete {G : SimpleGraph V} {U S : Finset V} {v : V}
    (hvU : v ∈ U) (hvS : v ∉ S) : ∃! C, C ∈ componentsAfterDelete G U S ∧ v ∈ C := by
  let rem : Set V := {x : V | x ∈ U ∧ x ∉ S}
  let comp := (G.induce rem).connectedComponentMk ⟨v, ⟨hvU, hvS⟩⟩
  refine ⟨compFinset G U S comp,
    ⟨mem_componentsAfterDelete_iff_exists_comp.mpr ⟨comp, rfl⟩,
      mem_compFinset_iff.mpr ⟨⟨hvU, hvS⟩, rfl⟩⟩, ?_⟩
  rintro C ⟨hC, hvC⟩
  obtain ⟨comp', rfl⟩ := mem_componentsAfterDelete_iff_exists_comp.mp hC
  obtain ⟨_, hEq⟩ := mem_compFinset_iff.mp hvC
  have hcomp : comp' = comp := hEq.symm
  rw [hcomp]

/-- The components of `G[U \ S]` are pairwise disjoint. -/
theorem pairwiseDisjoint_componentsAfterDelete (G : SimpleGraph V) (U S : Finset V) :
    (componentsAfterDelete G U S : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨hvU, hvS⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC₁ hv₁
  obtain ⟨_, _, huniq⟩ := existsUnique_mem_componentsAfterDelete (G := G) hvU hvS
  have h1 := huniq C₁ ⟨hC₁, hv₁⟩
  have h2 := huniq C₂ ⟨hC₂, hv₂⟩
  exact hne (h1.trans h2.symm)

/-- The union of all components of `G[U \ S]` is `U \ S`. -/
theorem biUnion_componentsAfterDelete [DecidableEq V] (G : SimpleGraph V) (U S : Finset V) :
    (componentsAfterDelete G U S).biUnion id = U \ S := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff]
  constructor
  · rintro ⟨C, hC, hvC⟩
    exact mem_and_notMem_of_mem_componentsAfterDelete hC hvC
  · rintro ⟨hvU, hvS⟩
    obtain ⟨C, ⟨hC, hvC⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G) hvU hvS
    exact ⟨C, hC, hvC⟩

/-- Distinct components of `G[U \ S]` have no edges between them. -/
theorem not_adj_of_mem_componentsAfterDelete_ne {G : SimpleGraph V} {U S C₁ C₂ : Finset V}
    (hC₁ : C₁ ∈ componentsAfterDelete G U S) (hC₂ : C₂ ∈ componentsAfterDelete G U S)
    (hne : C₁ ≠ C₂) {u v : V} (hu : u ∈ C₁) (hv : v ∈ C₂) : ¬G.Adj u v := by
  intro hadj
  obtain ⟨comp₁, rfl⟩ := mem_componentsAfterDelete_iff_exists_comp.mp hC₁
  obtain ⟨comp₂, rfl⟩ := mem_componentsAfterDelete_iff_exists_comp.mp hC₂
  obtain ⟨hu', hEq₁⟩ := mem_compFinset_iff.mp hu
  obtain ⟨hv', hEq₂⟩ := mem_compFinset_iff.mp hv
  have hReach : (G.induce {x : V | x ∈ U ∧ x ∉ S}).Adj ⟨u, hu'⟩ ⟨v, hv'⟩ := hadj
  have hEq : comp₁ = comp₂ := hEq₁.symm.trans
    ((SimpleGraph.ConnectedComponent.sound hReach.reachable).trans hEq₂)
  exact hne (congrArg (compFinset G U S) hEq)

/-- Every connected subset `H ⊆ U` disjoint from `S` is contained in a unique component of
`G[U \ S]`. -/
theorem existsUnique_superset_componentsAfterDelete {G : SimpleGraph V} {U S H : Finset V}
    (hH : IsConnectedSubset G H) (hHU : H ⊆ U) (hHS : Disjoint H S) :
    ∃! C, C ∈ componentsAfterDelete G U S ∧ H ⊆ C := by
  obtain ⟨v₀, hv₀⟩ := hH.nonempty
  obtain ⟨C, ⟨hC, hv₀C⟩, huniq⟩ :=
    existsUnique_mem_componentsAfterDelete (G := G) (hHU hv₀) (Finset.disjoint_left.mp hHS hv₀)
  refine ⟨C, ⟨hC, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨p⟩ := hH.connected ⟨v₀, hv₀⟩ ⟨w, hw⟩
    have hstep : ∀ {a b : {x : V // x ∈ H}} (q : (G.induce (H : Set V)).Walk a b),
        a.1 ∈ C → b.1 ∈ C := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hadj rest ih =>
        intro hxC
        apply ih
        obtain ⟨Cy, ⟨hCy, hyCy⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G)
          (hHU y.2) (Finset.disjoint_left.mp hHS y.2)
        by_cases hEq : C = Cy
        · rwa [hEq]
        · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hC hCy hEq hxC hyCy)
    exact hstep p hv₀C
  · rintro C' ⟨hC', hHC'⟩
    exact huniq C' ⟨hC', hHC' hv₀⟩

/-- A connected subset `H ⊆ U` disjoint from `S` with no edges to `(U \ S) \ H` is itself a
component of `G[U \ S]`. -/
theorem mem_componentsAfterDelete_of_closed {G : SimpleGraph V} {U S H : Finset V}
    (hH : IsConnectedSubset G H) (hHU : H ⊆ U) (hHS : Disjoint H S)
    (hclosed : ∀ u ∈ H, ∀ v ∈ U, v ∉ S → G.Adj u v → v ∈ H) :
    H ∈ componentsAfterDelete G U S := by
  obtain ⟨C, ⟨hC, hHC⟩, _⟩ := existsUnique_superset_componentsAfterDelete hH hHU hHS
  have hCH : C ⊆ H := by
    by_contra hnot
    have hex : ∃ b ∈ C, b ∉ H := by
      rw [Finset.not_subset] at hnot
      exact hnot
    obtain ⟨u, huH, v, hvC, hvH, hadj⟩ :=
      (isConnectedSubset_of_mem_componentsAfterDelete hC).exists_adj_crossing hHC hH.nonempty hex
    obtain ⟨hvU, hvS⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC hvC
    exact hvH (hclosed u huH v hvU hvS hadj)
  have hEq : H = C := Finset.Subset.antisymm hHC hCH
  rwa [hEq]

/-- Deleting a vertex `r ∈ U` strictly decreases the cardinality of every resulting component. -/
theorem card_lt_of_mem_componentsAfterDelete_singleton {G : SimpleGraph V} {U C : Finset V}
    {r : V} (hr : r ∈ U) (hC : C ∈ componentsAfterDelete G U {r}) : C.card < U.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨subset_of_mem_componentsAfterDelete hC, ?_⟩
  intro hEq
  exact (mem_and_notMem_of_mem_componentsAfterDelete hC (hEq ▸ hr)).2 (Finset.mem_singleton_self r)

/-- Deleting a subset `S` intersecting `U` strictly decreases component cardinalities. -/
theorem card_lt_of_mem_componentsAfterDelete_nonempty {G : SimpleGraph V} {U S C : Finset V}
    (hS : ∃ r ∈ S, r ∈ U) (hC : C ∈ componentsAfterDelete G U S) : C.card < U.card := by
  obtain ⟨r, hrS, hrU⟩ := hS
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨subset_of_mem_componentsAfterDelete hC, ?_⟩
  intro hEq
  exact (mem_and_notMem_of_mem_componentsAfterDelete hC (hEq ▸ hrU)).2 hrS

/-- Neighbors of a component `C ∈ G[U \ S]` that lie inside `U` must belong to `S`. -/
theorem subgraphNeighbors_inter_subset_of_mem_componentsAfterDelete [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U S C : Finset V} (hC : C ∈ componentsAfterDelete G U S) :
    subgraphNeighbors G C ∩ U ⊆ S := by
  intro x hx
  obtain ⟨hxN, hxU⟩ := Finset.mem_inter.mp hx
  obtain ⟨hxC, u, huC, hadj⟩ := mem_subgraphNeighbors.mp hxN
  by_contra hxS
  obtain ⟨Cx, ⟨hCx, hxCx⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G) hxU hxS
  have hne : Cx ≠ C := fun hEq => hxC (hEq ▸ hxCx)
  exact not_adj_of_mem_componentsAfterDelete_ne hCx hC hne hxCx huC hadj

/-- Every neighbor of a component `C ∈ G - S` belongs to `S`. -/
theorem subgraphNeighbors_subset_of_mem_componentsAfterDelete_univ [Fintype V]
    {G : SimpleGraph V} {S C : Finset V} (hC : C ∈ componentsAfterDelete G Finset.univ S) :
    subgraphNeighbors G C ⊆ S := by
  classical
  have h := subgraphNeighbors_inter_subset_of_mem_componentsAfterDelete hC
  simpa using h

/-- If `U ⊆ S`, there are no remaining components after deleting `S` from `U`. -/
theorem componentsAfterDelete_eq_empty_of_subset {G : SimpleGraph V} {U S : Finset V}
    (h : U ⊆ S) : componentsAfterDelete G U S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨v, hv⟩ := (isConnectedSubset_of_mem_componentsAfterDelete hC).nonempty
  obtain ⟨hvU, hvS⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC hv
  exact hvS (h hvU)

/-- Deleting `v` from `{v}` leaves no components. -/
@[simp]
theorem componentsAfterDelete_singleton_self (G : SimpleGraph V) (v : V) :
    componentsAfterDelete G {v} {v} = ∅ :=
  componentsAfterDelete_eq_empty_of_subset (Finset.Subset.refl _)

/-- Sum of weights of components of `G[U \ S]` equals `w(U \ S)`. -/
theorem sum_setWeight_componentsAfterDelete [DecidableEq V] (G : SimpleGraph V)
    (U S : Finset V) (w : V → ℕ) :
    ∑ C ∈ componentsAfterDelete G U S, setWeight w C = setWeight w (U \ S) := by
  rw [← biUnion_componentsAfterDelete G U S,
    setWeight_biUnion w (pairwiseDisjoint_componentsAfterDelete G U S)]
  rfl

/-- Sum of component weights plus `w(S)` equals `w(U)` whenever `S ⊆ U`. -/
theorem sum_setWeight_componentsAfterDelete_add (G : SimpleGraph V) {U S : Finset V}
    (hSU : S ⊆ U) (w : V → ℕ) :
    (∑ C ∈ componentsAfterDelete G U S, setWeight w C) + setWeight w S = setWeight w U := by
  classical
  rw [sum_setWeight_componentsAfterDelete, setWeight_sdiff_add w hSU]

/-- Monotonicity of components: if every vertex in `U₁ \ S₁` lies in `U₂ \ S₂`, then every
component of `G[U₁ \ S₁]` is contained in a component of `G[U₂ \ S₂]`. -/
theorem exists_superset_componentsAfterDelete_of_subset {G : SimpleGraph V}
    {U₁ S₁ U₂ S₂ C₁ : Finset V} (hsub : ∀ v ∈ U₁, v ∉ S₁ → v ∈ U₂ ∧ v ∉ S₂)
    (hC₁ : C₁ ∈ componentsAfterDelete G U₁ S₁) :
    ∃ C₂ ∈ componentsAfterDelete G U₂ S₂, C₁ ⊆ C₂ := by
  have hU₂ : C₁ ⊆ U₂ := fun v hv =>
    let ⟨h1, h2⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC₁ hv
    (hsub v h1 h2).1
  have hS₂ : Disjoint C₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv
    let ⟨h1, h2⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC₁ hv
    exact (hsub v h1 h2).2
  obtain ⟨C₂, ⟨hC₂, hle⟩, _⟩ := existsUnique_superset_componentsAfterDelete
    (isConnectedSubset_of_mem_componentsAfterDelete hC₁) hU₂ hS₂
  exact ⟨C₂, hC₂, hle⟩

/-- Deleting `∅` from a connected subset `U` leaves `{U}`. -/
theorem componentsAfterDelete_empty_of_connected {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) : componentsAfterDelete G U ∅ = {U} := by
  have hmem : U ∈ componentsAfterDelete G U ∅ := by
    apply mem_componentsAfterDelete_of_closed hU (Finset.Subset.refl _)
      (Finset.disjoint_empty_right _)
    intro _ _ v hv _ _
    exact hv
  ext C
  simp only [Finset.mem_singleton]
  constructor
  · intro hC
    by_contra hne
    have hdisj := pairwiseDisjoint_componentsAfterDelete G U ∅ hC hmem hne
    obtain ⟨v, hv⟩ := (isConnectedSubset_of_mem_componentsAfterDelete hC).nonempty
    exact Finset.disjoint_left.mp hdisj hv (subset_of_mem_componentsAfterDelete hC hv)
  · rintro rfl
    exact hmem

/-- Component splitting transitivity: a component of `G[C \ S₂]` for `C ∈ G[U \ S₁]` is a
component of `G[U \ (S₁ ∪ S₂)]`. -/
theorem mem_componentsAfterDelete_union_of_mem_component [DecidableEq V] {G : SimpleGraph V}
    {U S₁ S₂ C H : Finset V} (hC : C ∈ componentsAfterDelete G U S₁)
    (hH : H ∈ componentsAfterDelete G C S₂) :
    H ∈ componentsAfterDelete G U (S₁ ∪ S₂) := by
  have hHconn := isConnectedSubset_of_mem_componentsAfterDelete hH
  have hHU : H ⊆ U :=
    (subset_of_mem_componentsAfterDelete hH).trans (subset_of_mem_componentsAfterDelete hC)
  have hHdisj : Disjoint H (S₁ ∪ S₂) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_left (subset_of_mem_componentsAfterDelete hH)
      (disjoint_of_mem_componentsAfterDelete hC), disjoint_of_mem_componentsAfterDelete hH⟩
  apply mem_componentsAfterDelete_of_closed hHconn hHU hHdisj
  intro u hu v hvU hvNotUnion hadj
  have hvNotS₁ : v ∉ S₁ := fun h => hvNotUnion (Finset.mem_union_left S₂ h)
  have hvNotS₂ : v ∉ S₂ := fun h => hvNotUnion (Finset.mem_union_right S₁ h)
  have huC : u ∈ C := subset_of_mem_componentsAfterDelete hH hu
  have hvC : v ∈ C := by
    obtain ⟨Cv, ⟨hCv, hvCv⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G) hvU hvNotS₁
    by_cases hEq : C = Cv
    · rwa [hEq]
    · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hC hCv hEq huC hvCv)
  obtain ⟨Hv, ⟨hHv, hvHv⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G) hvC hvNotS₂
  by_cases hEq : H = Hv
  · rwa [hEq]
  · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hH hHv hEq hu hvHv)

end Connectivity

section SeparatorsAndCuts

variable {V : Type*}

/-- An integer-threshold vertex separator: every connected component `H` of `G - S` has
weight `w(H) ≤ k`. -/
def IsWeightBoundedSeparator [Fintype V] (G : SimpleGraph V) (w : V → ℕ) (k : ℕ)
    (S : Finset V) : Prop :=
  ∀ H ∈ componentsAfterDelete G Finset.univ S, setWeight w H ≤ k

/-- A weighted `α`-separator of `(G, w)` (`main.tex:319-323`): every connected component `H` of
`G - S` satisfies `w(H) ≤ w(G) / α`. -/
def IsAlphaSeparator [Fintype V] (G : SimpleGraph V) (w : V → ℕ) (α : ℝ)
    (S : Finset V) : Prop :=
  ∀ H ∈ componentsAfterDelete G Finset.univ S,
    (setWeight w H : ℝ) ≤ (totalWeight w : ℝ) / α

/-- A weighted `α`-separator on a connected induced subgraph `U ⊆ V`. -/
def IsAlphaSeparatorOn (G : SimpleGraph V) (U : Finset V) (w : V → ℕ) (α : ℝ)
    (S : Finset V) : Prop :=
  S ⊆ U ∧ ∀ H ∈ componentsAfterDelete G U S,
    (setWeight w H : ℝ) ≤ (setWeight w U : ℝ) / α

/-- Characterization of `IsWeightBoundedSeparator`. -/
theorem isWeightBoundedSeparator_iff [Fintype V] {G : SimpleGraph V} {w : V → ℕ} {k : ℕ}
    {S : Finset V} :
    IsWeightBoundedSeparator G w k S ↔
      ∀ H ∈ componentsAfterDelete G Finset.univ S, setWeight w H ≤ k :=
  Iff.rfl

/-- Characterization of `IsAlphaSeparator`. -/
theorem isAlphaSeparator_iff [Fintype V] {G : SimpleGraph V} {w : V → ℕ} {α : ℝ}
    {S : Finset V} :
    IsAlphaSeparator G w α S ↔
      ∀ H ∈ componentsAfterDelete G Finset.univ S,
        (setWeight w H : ℝ) ≤ (totalWeight w : ℝ) / α :=
  Iff.rfl

/-- Characterization of `IsAlphaSeparatorOn`. -/
theorem isAlphaSeparatorOn_iff {G : SimpleGraph V} {U : Finset V} {w : V → ℕ} {α : ℝ}
    {S : Finset V} :
    IsAlphaSeparatorOn G U w α S ↔
      S ⊆ U ∧ ∀ H ∈ componentsAfterDelete G U S,
        (setWeight w H : ℝ) ≤ (setWeight w U : ℝ) / α :=
  Iff.rfl

/-- For positive `α`, an `α`-separator is equivalent to a `⌊w(G)/α⌋`-bounded separator. -/
theorem isAlphaSeparator_iff_isWeightBoundedSeparator [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} {α : ℝ} (hα : 0 < α) {S : Finset V} :
    IsAlphaSeparator G w α S ↔
      IsWeightBoundedSeparator G w ⌊(totalWeight w : ℝ) / α⌋₊ S := by
  constructor
  · intro h H hH
    exact Nat.le_floor (h H hH)
  · intro h H hH
    have hnn : 0 ≤ (totalWeight w : ℝ) / α := by positivity
    exact (Nat.cast_le.mpr (h H hH)).trans (Nat.floor_le hnn)

/-- Taking all vertices `Finset.univ` is always a `k`-bounded separator. -/
theorem isWeightBoundedSeparator_univ [Fintype V] (G : SimpleGraph V) (w : V → ℕ) (k : ℕ) :
    IsWeightBoundedSeparator G w k Finset.univ := by
  intro H hH
  rw [componentsAfterDelete_eq_empty_of_subset (Finset.Subset.refl _)] at hH
  simp at hH

/-- Taking all vertices `Finset.univ` is always an `α`-separator. -/
theorem isAlphaSeparator_univ [Fintype V] (G : SimpleGraph V) (w : V → ℕ) (α : ℝ) :
    IsAlphaSeparator G w α Finset.univ := by
  intro H hH
  rw [componentsAfterDelete_eq_empty_of_subset (Finset.Subset.refl _)] at hH
  simp at hH

/-- Enlarging a weight-bounded separator preserves the bound. -/
theorem IsWeightBoundedSeparator.mono_set [Fintype V] {G : SimpleGraph V} {w : V → ℕ} {k : ℕ}
    {S₁ S₂ : Finset V} (h : IsWeightBoundedSeparator G w k S₁) (hsub : S₁ ⊆ S₂) :
    IsWeightBoundedSeparator G w k S₂ := by
  intro H hH
  obtain ⟨H₁, hH₁, hHH₁⟩ := exists_superset_componentsAfterDelete_of_subset
    (fun v hv hvS₂ => ⟨hv, fun hvS₁ => hvS₂ (hsub hvS₁)⟩) hH
  exact (setWeight_mono w hHH₁).trans (h H₁ hH₁)

/-- A valid vertex cut `(A, S, B)` on a vertex subset `U ⊆ V` for the Min-Ratio Vertex Cut
Problem (`main.tex:326-333`): `(A, S, B)` partitions `U`, no edge crosses between `A` and `B`,
and both `w(A ∪ S)` and `w(B ∪ S)` are positive so the cut ratio denominator is nonzero. -/
@[ext]
structure VertexCutOn [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (w : V → ℕ) where
  /-- Left shore `A`. -/
  sideA : Finset V
  /-- Separator `S`. -/
  sep : Finset V
  /-- Right shore `B`. -/
  sideB : Finset V
  /-- `A` and `B` are disjoint. -/
  disj_AB : Disjoint sideA sideB
  /-- `A` and `S` are disjoint. -/
  disj_AS : Disjoint sideA sep
  /-- `B` and `S` are disjoint. -/
  disj_BS : Disjoint sideB sep
  /-- `A ∪ S ∪ B = U`. -/
  union_eq : sideA ∪ sep ∪ sideB = U
  /-- No edge of `G` connects `A` to `B`. -/
  no_edges : ∀ u ∈ sideA, ∀ v ∈ sideB, ¬G.Adj u v
  /-- Positive weight on `A ∪ S`. -/
  pos_A : 0 < setWeight w (sideA ∪ sep)
  /-- Positive weight on `B ∪ S`. -/
  pos_B : 0 < setWeight w (sideB ∪ sep)

/-- A valid vertex cut of the entire graph `G`. -/
abbrev VertexCut [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → ℕ) :=
  VertexCutOn G Finset.univ w

/-- The ratio `α_{c,w}(A, S, B) = c(S) / (w(A ∪ S) · w(B ∪ S))` (`main.tex:331`). -/
noncomputable def vertexCutRatio [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (c : V → ℕ) (cut : VertexCutOn G U w) : ℝ :=
  (setCost c cut.sep : ℝ) /
    ((setWeight w (cut.sideA ∪ cut.sep) : ℝ) * (setWeight w (cut.sideB ∪ cut.sep) : ℝ))

/-- Unfolding equation for `vertexCutRatio`. -/
theorem vertexCutRatio_eq [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (c : V → ℕ) (cut : VertexCutOn G U w) :
    vertexCutRatio c cut = (setCost c cut.sep : ℝ) /
      ((setWeight w (cut.sideA ∪ cut.sep) : ℝ) * (setWeight w (cut.sideB ∪ cut.sep) : ℝ)) := by
  rfl

/-- Swapping the two shores of a vertex cut preserves validity. -/
def VertexCutOn.swap [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (cut : VertexCutOn G U w) : VertexCutOn G U w where
  sideA := cut.sideB
  sep := cut.sep
  sideB := cut.sideA
  disj_AB := cut.disj_AB.symm
  disj_AS := cut.disj_BS
  disj_BS := cut.disj_AS
  union_eq := by
    calc cut.sideB ∪ cut.sep ∪ cut.sideA
        = cut.sideA ∪ cut.sep ∪ cut.sideB := by ext x; simp [or_assoc, or_comm]
      _ = U := cut.union_eq
  no_edges := fun u hu v hv hadj => cut.no_edges v hv u hu hadj.symm
  pos_A := cut.pos_B
  pos_B := cut.pos_A

/-- Swapping shores leaves the cut ratio invariant. -/
theorem vertexCutRatio_swap [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (c : V → ℕ) (cut : VertexCutOn G U w) : vertexCutRatio c cut.swap = vertexCutRatio c cut := by
  simp [vertexCutRatio, VertexCutOn.swap, mul_comm]

/-- Left shore of `cut.swap` is `cut.sideB`. -/
@[simp]
theorem VertexCutOn.sideA_swap [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (cut : VertexCutOn G U w) : cut.swap.sideA = cut.sideB := by
  rfl

/-- Separator of `cut.swap` is `cut.sep`. -/
@[simp]
theorem VertexCutOn.sep_swap [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (cut : VertexCutOn G U w) : cut.swap.sep = cut.sep := by
  rfl

/-- Right shore of `cut.swap` is `cut.sideA`. -/
@[simp]
theorem VertexCutOn.sideB_swap [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (cut : VertexCutOn G U w) : cut.swap.sideB = cut.sideA := by
  rfl

/-- `sep ⊆ U`. -/
theorem VertexCutOn.sep_subset [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (cut : VertexCutOn G U w) : cut.sep ⊆ U :=
  (Finset.subset_union_right.trans Finset.subset_union_left).trans cut.union_eq.subset

/-- `sideA ⊆ U`. -/
theorem VertexCutOn.sideA_subset [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (cut : VertexCutOn G U w) : cut.sideA ⊆ U :=
  (Finset.subset_union_left.trans Finset.subset_union_left).trans cut.union_eq.subset

/-- `sideB ⊆ U`. -/
theorem VertexCutOn.sideB_subset [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (cut : VertexCutOn G U w) : cut.sideB ⊆ U :=
  Finset.subset_union_right.trans cut.union_eq.subset

/-- Weight partition identity `w(A) + w(B ∪ S) = w(U)`. -/
theorem VertexCutOn.weight_sideA_add_sideB_union_sep [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {w : V → ℕ} (cut : VertexCutOn G U w) :
    setWeight w cut.sideA + setWeight w (cut.sideB ∪ cut.sep) = setWeight w U := by
  have hdisj : Disjoint cut.sideA (cut.sideB ∪ cut.sep) :=
    Finset.disjoint_union_right.mpr ⟨cut.disj_AB, cut.disj_AS⟩
  have hunion : cut.sideA ∪ (cut.sideB ∪ cut.sep) = U :=
    calc cut.sideA ∪ (cut.sideB ∪ cut.sep)
        = cut.sideA ∪ cut.sep ∪ cut.sideB := by ext x; simp [or_comm]
      _ = U := cut.union_eq
  rw [← setWeight_union_of_disjoint w hdisj, hunion]

/-- Weight partition identity `w(B) + w(A ∪ S) = w(U)`. -/
theorem VertexCutOn.weight_sideB_add_sideA_union_sep [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {w : V → ℕ} (cut : VertexCutOn G U w) :
    setWeight w cut.sideB + setWeight w (cut.sideA ∪ cut.sep) = setWeight w U :=
  cut.swap.weight_sideA_add_sideB_union_sep

/-- On a connected subset `U`, every valid vertex cut has a nonempty separator `S`. -/
theorem VertexCutOn.sep_nonempty [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (hU : IsConnectedSubset G U) (cut : VertexCutOn G U w) : cut.sep.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hA : cut.sideA.Nonempty := by
    apply nonempty_of_setWeight_pos (w := w)
    simpa [hne] using cut.pos_A
  have hB : cut.sideB.Nonempty := by
    apply nonempty_of_setWeight_pos (w := w)
    simpa [hne] using cut.pos_B
  obtain ⟨b₀, hb₀B⟩ := hB
  have hex : ∃ b ∈ U, b ∉ cut.sideA :=
    ⟨b₀, cut.sideB_subset hb₀B, Finset.disjoint_right.mp cut.disj_AB hb₀B⟩
  obtain ⟨a, ha, b, hbU, hbNotA, hadj⟩ := hU.exists_adj_crossing cut.sideA_subset hA hex
  rw [← cut.union_eq, hne, Finset.union_empty] at hbU
  have hbB : b ∈ cut.sideB := (Finset.mem_union.mp hbU).resolve_left hbNotA
  exact cut.no_edges a ha b hbB hadj

/-- Every connected component of `U \ S` lies completely in `A` or completely in `B`. -/
theorem VertexCutOn.component_subset_sideA_or_sideB [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {w : V → ℕ} (cut : VertexCutOn G U w) {C : Finset V}
    (hC : C ∈ componentsAfterDelete G U cut.sep) :
    C ⊆ cut.sideA ∨ C ⊆ cut.sideB := by
  have hConn := isConnectedSubset_of_mem_componentsAfterDelete hC
  have hCsub : C ⊆ cut.sideA ∪ cut.sideB := by
    intro x hx
    obtain ⟨hxU, hxS⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC hx
    rw [← cut.union_eq] at hxU
    rcases Finset.mem_union.mp hxU with hxAS | hxB
    · exact Finset.mem_union_left _ ((Finset.mem_union.mp hxAS).resolve_right hxS)
    · exact Finset.mem_union_right _ hxB
  by_cases hA : (C ∩ cut.sideA).Nonempty
  · left
    by_contra hnot
    have hex : ∃ b ∈ C, b ∉ C ∩ cut.sideA := by
      rw [Finset.not_subset] at hnot
      obtain ⟨b, hbC, hbNotA⟩ := hnot
      exact ⟨b, hbC, fun h => hbNotA (Finset.mem_inter.mp h).2⟩
    obtain ⟨a, ha, b, hbC, hbNotCA, hadj⟩ :=
      hConn.exists_adj_crossing Finset.inter_subset_left hA hex
    have haA : a ∈ cut.sideA := (Finset.mem_inter.mp ha).2
    have hbNotA : b ∉ cut.sideA := fun hbA => hbNotCA (Finset.mem_inter.mpr ⟨hbC, hbA⟩)
    have hbB : b ∈ cut.sideB := (Finset.mem_union.mp (hCsub hbC)).resolve_left hbNotA
    exact cut.no_edges a haA b hbB hadj
  · right
    intro x hx
    have hxNotA : x ∉ cut.sideA := fun hxA => hA ⟨x, Finset.mem_inter.mpr ⟨hx, hxA⟩⟩
    exact (Finset.mem_union.mp (hCsub hx)).resolve_left hxNotA

/-- The trivial vertex cut `(∅, U, ∅)` is valid whenever `w(U) > 0`. -/
def VertexCutOn.allSep [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (w : V → ℕ)
    (hw : 0 < setWeight w U) : VertexCutOn G U w where
  sideA := ∅
  sep := U
  sideB := ∅
  disj_AB := Finset.disjoint_empty_left ∅
  disj_AS := Finset.disjoint_empty_left U
  disj_BS := Finset.disjoint_empty_left U
  union_eq := by simp
  no_edges := fun _ h => absurd h (Finset.notMem_empty _)
  pos_A := by simpa using hw
  pos_B := by simpa using hw

/-- `VertexCutOn G U w` is finite since every cut is determined by `(sideA, sep, sideB)`
inside the finite powerset of `U`. -/
noncomputable instance instFiniteVertexCutOn [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (w : V → ℕ) : Finite (VertexCutOn G U w) := by
  let S := U.powerset ×ˢ U.powerset ×ˢ U.powerset
  refine Finite.of_injective
    (fun cut : VertexCutOn G U w =>
      (⟨(cut.sideA, cut.sep, cut.sideB),
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr cut.sideA_subset,
          Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr cut.sep_subset,
            Finset.mem_powerset.mpr cut.sideB_subset⟩⟩⟩ : {p // p ∈ S})) ?_
  intro c₁ c₂ h
  have h' : (c₁.sideA, c₁.sep, c₁.sideB) = (c₂.sideA, c₂.sep, c₂.sideB) := congrArg Subtype.val h
  simp only [Prod.mk.injEq] at h'
  ext1 <;> simp [h']

/-- Optimal Min-Ratio Vertex Cut value `α_{c,w}(U)` on a vertex subset `U` (`main.tex:593`). -/
noncomputable def optMinRatioVertexCutOn [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (c w : V → ℕ) : ℝ :=
  sInf (Set.range (vertexCutRatio c : VertexCutOn G U w → ℝ))

/-- Optimal Min-Ratio Vertex Cut value `α_{c,w}(G)` on the whole graph `G`. -/
noncomputable abbrev optMinRatioVertexCut [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c w : V → ℕ) : ℝ :=
  optMinRatioVertexCutOn G Finset.univ c w

/-- The cut ratio of any valid vertex cut is nonnegative. -/
theorem vertexCutRatio_nonneg [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (c : V → ℕ) (cut : VertexCutOn G U w) : 0 ≤ vertexCutRatio c cut := by
  unfold vertexCutRatio
  positivity

/-- The optimal cut ratio is at most the ratio of any valid vertex cut. -/
theorem optMinRatioVertexCutOn_le [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {w : V → ℕ} (c : V → ℕ) (cut : VertexCutOn G U w) :
    optMinRatioVertexCutOn G U c w ≤ vertexCutRatio c cut := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨x, rfl⟩; exact vertexCutRatio_nonneg c x⟩
  · exact ⟨cut, rfl⟩

/-- When `w(U) > 0`, an optimal vertex cut achieving `optMinRatioVertexCutOn G U c w` exists. -/
theorem exists_optMinRatioVertexCutOn [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {w : V → ℕ} (c : V → ℕ) (hw : 0 < setWeight w U) :
    ∃ cut : VertexCutOn G U w, vertexCutRatio c cut = optMinRatioVertexCutOn G U c w := by
  have hfin : (Set.range (vertexCutRatio c : VertexCutOn G U w → ℝ)).Finite := Set.finite_range _
  have hne : (Set.range (vertexCutRatio c : VertexCutOn G U w → ℝ)).Nonempty :=
    ⟨vertexCutRatio c (VertexCutOn.allSep G U w hw), VertexCutOn.allSep G U w hw, rfl⟩
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  let m := hfin.toFinset.min' hne'
  have hm_mem : m ∈ Set.range (vertexCutRatio c : VertexCutOn G U w → ℝ) :=
    hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset hne')
  have hm_le : ∀ y ∈ Set.range (vertexCutRatio c : VertexCutOn G U w → ℝ), m ≤ y := fun y hy =>
    Finset.min'_le hfin.toFinset y (hfin.mem_toFinset.mpr hy)
  obtain ⟨cut, hcut⟩ := hm_mem
  refine ⟨cut, ?_⟩
  rw [hcut, optMinRatioVertexCutOn]
  exact le_antisymm (le_csInf hne hm_le) (csInf_le ⟨m, hm_le⟩ ⟨cut, hcut⟩)

end SeparatorsAndCuts

end Papers.arxiv_2511_06564
