module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S, "An
   edge labeling of graphs from Rados partition regularity condition", arXiv:2502.11760,
   https://arxiv.org/abs/2502.11760v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2502_11760.BasicResults

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Cubic AR-Graphs and Vertex-Disjoint Cycle Partitions

Formalizes Section 4 ("Cubic AR-graphs") of Manattu and Lakshmanan S (`arXiv:2502.11760v1`) on
canonical `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_11760.two_mul_card_edgeFinset_of_isCubic`,
  `Papers.arxiv_2502_11760.card_edgeFinset_of_isCubic`,
  `Papers.arxiv_2502_11760.even_card_of_isCubic`: Edge count `3n / 2` and even order of cubic
  graphs.
- `Papers.arxiv_2502_11760.exists_isARLabelingWithBound_three_mul_card_sub_one`: Odd-valued
  AR-labeling into `{1, ..., 3n - 1}` for any finite cubic graph.
- `Papers.arxiv_2502_11760.HasCycleVertexPartition`: Partition of `V` into vertex supports of
  pairwise vertex-disjoint cycles (`SimpleGraph.Walk.IsCycle`).
- `Papers.arxiv_2502_11760.isARGraph_of_maxDegree_le_three_of_hasCycleVertexPartition`: Graphs
  with `G.maxDegree ≤ 3` and `HasCycleVertexPartition G` are AR-graphs.
- `Papers.arxiv_2502_11760.isARGraph_of_isCubic_of_hasCycleVertexPartition`,
  `Papers.arxiv_2502_11760.isARGraph_of_isCubic_of_isHamiltonian`: Cycle-partitioned and
  Hamiltonian cubic graphs are AR-graphs.
- `Papers.arxiv_2502_11760.isARGraph_completeGraph_four`,
  `Papers.arxiv_2502_11760.isARGraph_of_isCubic_of_card_le_six`: $K_4$ and cubic graphs of
  order at most `6` are AR-graphs.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:265-281`: Cubic edge count, odd labeling bound `3n - 1`, $K_4$, and
  cubic graphs of order `6`.
- `An_Edge_Labeling_arxiv.tex:284-322`: Theorem 4.1 (`isARGraph_of_isCubic_of_isHamiltonian`),
  Theorem 4.2 (`isARGraph_of_isCubic_of_hasCycleVertexPartition`), and Corollary 4.3
  (`isARGraph_of_maxDegree_le_three_of_hasCycleVertexPartition`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

/-! ### Elementary Properties and Odd-Label Bound for Cubic Graphs -/

/-- A finite cubic (`3`-regular) graph `G` on `n` vertices satisfies
`2 * #G.edgeFinset = 3 * n`. -/
theorem two_mul_card_edgeFinset_of_isCubic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) :
    2 * #G.edgeFinset = 3 * Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hcubic.degree_eq, sum_const, card_univ, smul_eq_mul] at hsum
  omega

/-- A finite cubic (`3`-regular) graph `G` on `n` vertices has `3 * n / 2` edges. -/
theorem card_edgeFinset_of_isCubic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) :
    #G.edgeFinset = 3 * Fintype.card V / 2 := by
  have := two_mul_card_edgeFinset_of_isCubic G hcubic
  omega

/-- Every finite cubic (`3`-regular) graph has an even number of vertices. -/
theorem even_card_of_isCubic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  have := two_mul_card_edgeFinset_of_isCubic G hcubic
  exact even_iff_two_dvd.mpr ⟨#G.edgeFinset - Fintype.card V, by omega⟩

/-- Every nonempty finite cubic (`3`-regular) graph has at least `4` vertices. -/
theorem four_le_card_of_isCubic {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) : 4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hlt := G.degree_lt_card_verts v
  rw [hcubic v] at hlt
  omega

/-- Labeling the `m = 3n / 2` edges of a finite cubic graph `G` with the first `m` odd positive
integers `1, 3, ..., 3n - 1` yields an AR-labeling into `{1, ..., 3n - 1}`. -/
theorem exists_isARLabelingWithBound_three_mul_card_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) :
    ∃ f : G.EdgeLabeling ℕ, IsARLabelingWithBound G f (3 * Fintype.card V - 1) := by
  classical
  have h2m := two_mul_card_edgeFinset_of_isCubic G hcubic
  let φ : G.edgeSet ≃ Fin #G.edgeFinset :=
    (Fintype.equivFin G.edgeSet).trans (finCongr G.card_edgeSet)
  let f : G.EdgeLabeling ℕ := fun e ↦ 2 * (φ e).val + 1
  have hfinj : Function.Injective f := fun e₁ e₂ heq ↦
    φ.injective (Fin.ext (by dsimp only [f] at heq; omega))
  refine ⟨f, ?_⟩
  rw [isARLabelingWithBound_def, isARLabeling_def]
  refine ⟨⟨hfinj, fun v ↦ isARVertex_of_degree_three_of_odd hfinj (hcubic v) fun x hx ↦ ?_⟩,
    fun e ↦ by have := (φ e).isLt; dsimp only [f]; omega⟩
  obtain ⟨w, hw, rfl⟩ := mem_incidentLabelFinset_iff.mp hx
  exact ⟨(φ ⟨s(v, w), hw⟩).val, rfl⟩

/-! ### Vertex-Disjoint Cycle Partitions -/

/-- A simple graph `G` admits a vertex-disjoint cycle partition if its vertex set is the pairwise
disjoint union of the vertex supports of finitely many cycles in `G`. -/
def HasCycleVertexPartition {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (b : ℕ) (u : Fin b → V) (p : ∀ j : Fin b, G.Walk (u j) (u j)),
    (∀ j : Fin b, (p j).IsCycle) ∧
    Pairwise (fun i j ↦ Disjoint {v : V | v ∈ (p i).support} {v : V | v ∈ (p j).support}) ∧
    (⋃ j : Fin b, {v : V | v ∈ (p j).support}) = Set.univ

lemma hasCycleVertexPartition_def {V : Type*} {G : SimpleGraph V} :
    HasCycleVertexPartition G ↔
      ∃ (b : ℕ) (u : Fin b → V) (p : ∀ j : Fin b, G.Walk (u j) (u j)),
        (∀ j : Fin b, (p j).IsCycle) ∧
        Pairwise (fun i j ↦ Disjoint {v : V | v ∈ (p i).support} {v : V | v ∈ (p j).support}) ∧
        (⋃ j : Fin b, {v : V | v ∈ (p j).support}) = Set.univ :=
  Iff.rfl

/-- `HasCycleVertexPartition G` holds if and only if there is a finite family of cycles in `G`
such that every vertex of `G` lies in the support of a unique cycle in the family. -/
theorem hasCycleVertexPartition_iff_existsUnique {V : Type*} {G : SimpleGraph V} :
    HasCycleVertexPartition G ↔
      ∃ (b : ℕ) (u : Fin b → V) (p : ∀ j : Fin b, G.Walk (u j) (u j)),
        (∀ j : Fin b, (p j).IsCycle) ∧ ∀ v : V, ∃! j : Fin b, v ∈ (p j).support := by
  rw [hasCycleVertexPartition_def]
  refine ⟨fun ⟨b, u, p, hcyc, hdisj, huniv⟩ ↦ ⟨b, u, p, hcyc, fun v ↦ ?_⟩,
    fun ⟨b, u, p, hcyc, huniq⟩ ↦ ⟨b, u, p, hcyc,
      fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦ hij ((huniq v).unique hvi hvj),
      Set.eq_univ_iff_forall.mpr fun v ↦ let ⟨j, hj, _⟩ := huniq v; Set.mem_iUnion.mpr ⟨j, hj⟩⟩⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ v)
  exact ⟨j, hj, fun i hi ↦ by by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hi hj⟩

/-- The empty graph on an empty vertex type vacuously admits a `0`-cycle partition. -/
theorem hasCycleVertexPartition_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    HasCycleVertexPartition G :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    Set.eq_univ_iff_forall.mpr fun v ↦ isEmptyElim v⟩

/-- Every Hamiltonian graph on at least `3` vertices admits a `1`-cycle vertex partition. -/
theorem hasCycleVertexPartition_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hham : G.IsHamiltonian) :
    HasCycleVertexPartition G := by
  obtain ⟨u₀, p₀, hp₀⟩ := hham (by omega)
  exact ⟨1, fun _ ↦ u₀, fun _ ↦ p₀, fun _ ↦ hp₀.isCycle,
    fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)),
    Set.eq_univ_iff_forall.mpr fun v ↦ Set.mem_iUnion.mpr ⟨0, hp₀.mem_support v⟩⟩

/-- Every finite Hamiltonian cubic graph admits a vertex-disjoint cycle partition. -/
theorem hasCycleVertexPartition_of_isCubic_of_isHamiltonian {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (hham : G.IsHamiltonian) : HasCycleVertexPartition G := by
  have : Nonempty V := hham.nonempty
  have := four_le_card_of_isCubic G hcubic
  exact hasCycleVertexPartition_of_isHamiltonian (by omega) hham

/-! ### Indexed Cycle Decomposition and Cycle-Edge Matching Reduction -/

private lemma fin_val_one_eq (m : ℕ) : (1 : Fin (m + 3)).val = 1 :=
  (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))

private lemma fin_val_sub_one_cases {m : ℕ} (q : Fin (m + 3)) :
    (q = 0 ∧ (q - 1).val = m + 2) ∨ (q ≠ 0 ∧ (q - 1).val + 1 = q.val) := by
  have h1 : ((q - 1) + 1).val = q.val := congrArg Fin.val (sub_add_cancel q 1)
  rw [Fin.val_add, fin_val_one_eq] at h1
  have hlt := (q - 1).isLt
  rcases Nat.lt_or_eq_of_le (show (q - 1).val + 1 ≤ m + 3 by omega) with h | h
  · rw [Nat.mod_eq_of_lt h] at h1
    exact Or.inr ⟨fun hq0 ↦ by rw [hq0] at h1; simp at h1, h1⟩
  · have hmod : ((q - 1).val + 1) % (m + 3) = 0 := by rw [h, Nat.mod_self]
    exact Or.inl ⟨Fin.ext (by rw [Fin.val_zero]; omega), by omega⟩

private lemma fin_add_one_ne_self {m : ℕ} (r : Fin (m + 3)) : r + 1 ≠ r := fun h ↦ by
  have h0 := congrArg Fin.val (show (1 : Fin (m + 3)) = 0 by simpa using congrArg (· - r) h)
  rw [fin_val_one_eq] at h0; simp at h0

private lemma fin_add_two_ne_self {m : ℕ} (r : Fin (m + 3)) : r + 1 + 1 ≠ r := fun h ↦ by
  have h2 : (1 : Fin (m + 3)) + 1 = 0 := by
    simpa [add_assoc, add_sub_cancel_left] using congrArg (· - r) h
  have hval := congrArg Fin.val h2
  rw [Fin.val_add, fin_val_one_eq, Nat.mod_eq_of_lt (by omega)] at hval; simp at hval

private structure CycleDecomp {V : Type*} (G : SimpleGraph V) where
  b : ℕ
  m : Fin b → ℕ
  vtx : ∀ j : Fin b, Fin (m j + 3) ↪ V
  adj_succ : ∀ (j : Fin b) (r : Fin (m j + 3)), G.Adj (vtx j r) (vtx j (r + 1))
  bijective_sigma : Function.Bijective (fun x : Σ j : Fin b, Fin (m j + 3) ↦ vtx x.1 x.2)

private noncomputable def CycleDecomp.ofPartition {V : Type*} {G : SimpleGraph V}
    (hpart : HasCycleVertexPartition G) : CycleDecomp G := by
  classical
  have hpart' := hasCycleVertexPartition_iff_existsUnique.mp hpart
  let b := hpart'.choose
  let u := hpart'.choose_spec.choose
  let p := hpart'.choose_spec.choose_spec.choose
  have hspec : (∀ j : Fin b, (p j).IsCycle) ∧ ∀ v : V, ∃! j : Fin b, v ∈ (p j).support :=
    hpart'.choose_spec.choose_spec.choose_spec
  obtain ⟨hcyc, huniq⟩ := hspec
  let m : Fin b → ℕ := fun j ↦ (p j).length - 3
  have hlen : ∀ j : Fin b, m j + 3 = (p j).length := fun j ↦ by
    have := (hcyc j).three_le_length; dsimp only [m]; omega
  let vtx : ∀ j : Fin b, Fin (m j + 3) ↪ V := fun j ↦
    { toFun := fun r ↦ (p j).getVert r.val
      inj' := fun r₁ r₂ heq ↦ Fin.ext <| (hcyc j).getVert_injOn'
        (by simp only [Set.mem_ofPred_eq]; have := r₁.isLt; have := hlen j; omega)
        (by simp only [Set.mem_ofPred_eq]; have := r₂.isLt; have := hlen j; omega) heq }
  have hadj : ∀ (j : Fin b) (r : Fin (m j + 3)), G.Adj (vtx j r) (vtx j (r + 1)) := fun j r ↦ by
    have hadj₀ := (p j).adj_getVert_succ (by have := r.isLt; rw [← hlen j]; exact this)
    have hval : (r + 1).val = (r.val + 1) % (m j + 3) := by rw [Fin.val_add, fin_val_one_eq]
    change G.Adj ((p j).getVert r.val) ((p j).getVert (r + 1).val)
    rcases Nat.lt_or_eq_of_le (show r.val + 1 ≤ m j + 3 by omega) with hlt | heq
    · rwa [hval.trans (Nat.mod_eq_of_lt hlt)]
    · rw [show (r + 1).val = 0 by rw [hval, heq, Nat.mod_self], Walk.getVert_zero]
      rwa [heq.trans (hlen j), Walk.getVert_length] at hadj₀
  refine ⟨b, m, vtx, hadj, ⟨?_, fun v ↦ ?_⟩⟩
  · rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
    change vtx j₁ r₁ = vtx j₂ r₂ at heq
    have hm₁ : vtx j₁ r₁ ∈ (p j₁).support := Walk.getVert_mem_support _ _
    have hm₂ : vtx j₂ r₂ ∈ (p j₂).support := Walk.getVert_mem_support _ _
    have hj : j₁ = j₂ := (huniq (vtx j₁ r₁)).unique hm₁ (heq ▸ hm₂)
    subst hj; exact Sigma.ext rfl (heq_of_eq ((vtx j₁).injective heq))
  · obtain ⟨j, hj, _⟩ := huniq v
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hj
    rcases Nat.lt_or_eq_of_le hi_le with hi_lt | rfl
    · exact ⟨⟨j, ⟨i, (hlen j).symm ▸ hi_lt⟩⟩, hi_eq⟩
    · refine ⟨⟨j, 0⟩, ?_⟩
      change (p j).getVert 0 = v; rw [Walk.getVert_zero, ← Walk.getVert_length (p j), hi_eq]

private abbrev CycleDecomp.Idx {V : Type*} {G : SimpleGraph V} (D : CycleDecomp G) :=
  Σ j : Fin D.b, Fin (D.m j + 3)

private noncomputable def CycleDecomp.equivV {V : Type*} {G : SimpleGraph V}
    (D : CycleDecomp G) : D.Idx ≃ V :=
  Equiv.ofBijective (fun x ↦ D.vtx x.1 x.2) D.bijective_sigma

private def CycleDecomp.cycEdge {V : Type*} {G : SimpleGraph V}
    (D : CycleDecomp G) (x : D.Idx) : Sym2 V := s(D.vtx x.1 x.2, D.vtx x.1 (x.2 + 1))

private lemma CycleDecomp.cycEdge_mem_edgeSet {V : Type*} {G : SimpleGraph V}
    (D : CycleDecomp G) (x : D.Idx) : D.cycEdge x ∈ G.edgeSet := D.adj_succ x.1 x.2

private lemma CycleDecomp.cycEdge_injective {V : Type*} {G : SimpleGraph V}
    (D : CycleDecomp G) : Function.Injective D.cycEdge := by
  rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact D.equivV.injective h1
  · have hx1 : (⟨j₁, r₁⟩ : D.Idx) = ⟨j₂, r₂ + 1⟩ := D.equivV.injective h1
    have hx2 : (⟨j₁, r₁ + 1⟩ : D.Idx) = ⟨j₂, r₂⟩ := D.equivV.injective h2
    have hj : j₁ = j₂ := congrArg Sigma.fst hx1; subst hj
    exact False.elim (fin_add_two_ne_self r₂
      ((eq_of_heq (Sigma.mk.inj hx1).2) ▸ eq_of_heq (Sigma.mk.inj hx2).2))

private lemma CycleDecomp.mem_cycEdge_iff {V : Type*} {G : SimpleGraph V}
    (D : CycleDecomp G) (j : Fin D.b) (r : Fin (D.m j + 3)) (x : D.Idx) :
    D.vtx j r ∈ D.cycEdge x ↔ x = ⟨j, r⟩ ∨ x = ⟨j, r - 1⟩ := by
  rcases x with ⟨j', r'⟩; simp only [CycleDecomp.cycEdge, Sym2.mem_iff]
  refine ⟨?_, fun h ↦ by rcases h with h | h <;> cases h <;> simp [sub_add_cancel]⟩
  rintro (h | h)
  · exact Or.inl (D.equivV.injective h).symm
  · have hx : (⟨j, r⟩ : D.Idx) = ⟨j', r' + 1⟩ := D.equivV.injective h
    have hj : j = j' := congrArg Sigma.fst hx; subst hj
    have hr : r = r' + 1 := eq_of_heq (Sigma.mk.inj hx).2
    exact Or.inr (Sigma.ext rfl (heq_of_eq (by rw [hr, add_sub_cancel_right])))

private noncomputable def CycleDecomp.cycEdgeFinset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (D : CycleDecomp G) : Finset (Sym2 V) := univ.image D.cycEdge

private lemma CycleDecomp.cycEdgeFinset_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G) :
    D.cycEdgeFinset ⊆ G.edgeFinset := fun e he ↦ by
  obtain ⟨x, _, rfl⟩ := mem_image.mp he; exact G.mem_edgeFinset.mpr (D.cycEdge_mem_edgeSet x)

private noncomputable def CycleDecomp.matchingFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G) : Finset (Sym2 V) :=
  G.edgeFinset \ D.cycEdgeFinset

private lemma CycleDecomp.card_matchingFinset_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G) :
    Fintype.card V + #D.matchingFinset = #G.edgeFinset := by
  have hc : #D.cycEdgeFinset = Fintype.card V := by
    rw [CycleDecomp.cycEdgeFinset, card_image_of_injective univ D.cycEdge_injective, card_univ,
      Fintype.card_congr D.equivV]
  rw [← hc, CycleDecomp.matchingFinset, add_comm,
    card_sdiff_add_card_eq_card D.cycEdgeFinset_subset]

private lemma mem_inc_of_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) {v : V} (hv : v ∈ e) :
    e ∈ G.incidenceSet v :=
  (G.edge_mem_incidenceSet_iff (e := ⟨e, G.mem_edgeFinset.mp he⟩)).mpr hv

private lemma CycleDecomp.pairwise_disjoint_matchingFinset {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G)
    (hdeg : G.maxDegree ≤ 3) :
    (D.matchingFinset : Set (Sym2 V)).Pairwise
      fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V) := by
  intro e₁ he₁ e₂ he₂ hne; rw [Set.disjoint_left]; intro v hv₁ hv₂
  obtain ⟨he₁G, he₁C⟩ := mem_sdiff.mp he₁; obtain ⟨he₂G, he₂C⟩ := mem_sdiff.mp he₂
  let x := D.equivV.symm v
  have hv_eq : D.vtx x.1 x.2 = v := D.equivV.apply_symm_apply v
  let c₀ := D.cycEdge ⟨x.1, x.2⟩; let c₁ := D.cycEdge ⟨x.1, x.2 - 1⟩
  have hc₀C : c₀ ∈ D.cycEdgeFinset := mem_image_of_mem _ (mem_univ _)
  have hc₁C : c₁ ∈ D.cycEdgeFinset := mem_image_of_mem _ (mem_univ _)
  have hc₀_ne : c₀ ≠ c₁ := fun h ↦ fin_add_one_ne_self (x.2 - 1)
    (by simpa [sub_add_cancel] using (eq_of_heq (Sigma.mk.inj (D.cycEdge_injective h)).2).symm)
  have hc₀v := mem_inc_of_edgeFinset (D.cycEdgeFinset_subset hc₀C)
    (hv_eq ▸ (D.mem_cycEdge_iff x.1 x.2 ⟨x.1, x.2⟩).mpr (Or.inl rfl))
  have hc₁v := mem_inc_of_edgeFinset (D.cycEdgeFinset_subset hc₁C)
    (hv_eq ▸ (D.mem_cycEdge_iff x.1 x.2 ⟨x.1, x.2 - 1⟩).mpr (Or.inr rfl))
  let S4 : Finset {e' // e' ∈ G.incidenceSet v} :=
    {⟨c₀, hc₀v⟩, ⟨c₁, hc₁v⟩, ⟨e₁, mem_inc_of_edgeFinset he₁G hv₁⟩,
      ⟨e₂, mem_inc_of_edgeFinset he₂G hv₂⟩}
  have h4 : 4 ≤ #S4 := by
    dsimp only [S4]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton, Subtype.ext_iff]; exact hne
    · simp only [mem_insert, mem_singleton, Subtype.ext_iff]
      rintro (h | h); exacts [he₁C (h.symm ▸ hc₁C), he₂C (h.symm ▸ hc₁C)]
    · simp only [mem_insert, mem_singleton, Subtype.ext_iff]
      rintro (h | h | h); exacts [hc₀_ne h, he₁C (h.symm ▸ hc₀C), he₂C (h.symm ▸ hc₀C)]
  have hle : #S4 ≤ 3 := (card_le_univ _).trans ((G.card_incidenceSet_eq_degree v).le.trans
    ((G.degree_le_maxDegree v).trans hdeg))
  omega

/-! ### Cycle Edge Labels, Vertex Cycle Sums, and Multiplicity Bounds -/

private def CycleDecomp.zeroShift {V : Type*} {G : SimpleGraph V} (D : CycleDecomp G)
    (j : Fin D.b) : Fin (D.m j + 3) := 0

private def CycleDecomp.offset {V : Type*} {G : SimpleGraph V} (D : CycleDecomp G)
    (j : Fin D.b) : ℕ := ∑ i ∈ univ.filter (· < j), (D.m i + 3)

private lemma CycleDecomp.offset_add_le_offset {V : Type*} {G : SimpleGraph V}
    (D : CycleDecomp G) {j₁ j₂ : Fin D.b} (h : j₁ < j₂) :
    D.offset j₁ + (D.m j₁ + 3) ≤ D.offset j₂ := by
  have hsub : insert j₁ (univ.filter (· < j₁)) ⊆ univ.filter (· < j₂) := fun i hi ↦ by
    rcases mem_insert.mp hi with rfl | hi'
    · simp [h]
    · simp only [mem_filter, mem_univ, true_and] at hi' ⊢; exact hi'.trans h
  have hle := sum_le_sum_of_subset (f := fun i ↦ D.m i + 3) hsub
  rw [sum_insert (by simp)] at hle; dsimp only [CycleDecomp.offset] at hle ⊢; omega

private lemma CycleDecomp.offset_add_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : CycleDecomp G) (j : Fin D.b) : D.offset j + (D.m j + 3) ≤ Fintype.card V := by
  have hsum : (∑ i : Fin D.b, (D.m i + 3)) = Fintype.card V := by
    simpa using Fintype.card_congr D.equivV
  have hle := sum_le_sum_of_subset (f := fun i ↦ D.m i + 3)
    (subset_univ (insert j (univ.filter (· < j))))
  rw [sum_insert (by simp), hsum] at hle; dsimp only [CycleDecomp.offset]; omega

private def CycleDecomp.cycLabel {V : Type*} {G : SimpleGraph V} (D : CycleDecomp G)
    (δ : ∀ j : Fin D.b, Fin (D.m j + 3)) (x : D.Idx) : ℕ :=
  D.offset x.1 + (x.2 - δ x.1).val + 1

private lemma CycleDecomp.cycLabel_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : CycleDecomp G) (δ : ∀ j : Fin D.b, Fin (D.m j + 3)) (x : D.Idx) :
    1 ≤ D.cycLabel δ x ∧ D.cycLabel δ x ≤ Fintype.card V := by
  have := (x.2 - δ x.1).isLt; have := D.offset_add_le_card x.1
  dsimp only [CycleDecomp.cycLabel]; omega

private lemma CycleDecomp.cycLabel_injective {V : Type*} {G : SimpleGraph V} (D : CycleDecomp G)
    (δ : ∀ j : Fin D.b, Fin (D.m j + 3)) : Function.Injective (D.cycLabel δ) := by
  rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq; dsimp only [CycleDecomp.cycLabel] at heq
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := D.offset_add_le_offset hlt; have := (r₁ - δ j₁).isLt; omega
  · have hsub : r₁ - δ j₁ = r₂ - δ j₁ := Fin.ext (by omega)
    exact Sigma.ext rfl (heq_of_eq (by simpa [sub_add_cancel] using congrArg (· + δ j₁) hsub))
  · have := D.offset_add_le_offset hgt; have := (r₂ - δ j₂).isLt; omega

private def localCycleSum (s m : ℕ) (q : Fin (m + 3)) : ℕ :=
  if q = 0 then 2 * s + (m + 3) + 1 else 2 * s + 2 * q.val + 1

private lemma localCycleSum_bounds (s m : ℕ) (q : Fin (m + 3)) :
    2 * s + 3 ≤ localCycleSum s m q ∧ localCycleSum s m q ≤ 2 * (s + (m + 3)) - 1 := by
  dsimp only [localCycleSum]; split_ifs with hq
  · omega
  · have : 0 < q.val := Nat.pos_of_ne_zero fun h ↦ hq (Fin.ext h)
    have := q.isLt; omega

private lemma localCycleSum_eq_of_ne {s m : ℕ} {q₁ q₂ : Fin (m + 3)} (hne : q₁ ≠ q₂)
    (heq : localCycleSum s m q₁ = localCycleSum s m q₂) :
    localCycleSum s m q₁ = 2 * s + (m + 3) + 1 ∧
      ((q₁ = 0 ∧ 2 * q₂.val = m + 3) ∨ (q₂ = 0 ∧ 2 * q₁.val = m + 3)) := by
  dsimp only [localCycleSum] at heq ⊢
  by_cases h1 : q₁ = 0 <;> by_cases h2 : q₂ = 0
  · exact False.elim (hne (h1.trans h2.symm))
  · subst h1; simp only [h2, ↓reduceIte] at heq; exact ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩
  · subst h2; simp only [h1, ↓reduceIte] at heq; exact ⟨by simp [heq], Or.inr ⟨rfl, by omega⟩⟩
  · simp only [h1, h2, ↓reduceIte] at heq; exact False.elim (hne (Fin.ext (by omega)))

private noncomputable def CycleDecomp.cycSum {V : Type*} {G : SimpleGraph V} (D : CycleDecomp G)
    (δ : ∀ j : Fin D.b, Fin (D.m j + 3)) (v : V) : ℕ :=
  let x := D.equivV.symm v
  localCycleSum (D.offset x.1) (D.m x.1) (x.2 - δ x.1)

private lemma CycleDecomp.cycSum_vtx {V : Type*} {G : SimpleGraph V} (D : CycleDecomp G)
    (δ : ∀ j : Fin D.b, Fin (D.m j + 3)) (j : Fin D.b) (r : Fin (D.m j + 3)) :
    D.cycSum δ (D.vtx j r) = localCycleSum (D.offset j) (D.m j) (r - δ j) := by
  have hx : D.equivV.symm (D.vtx j r) = ⟨j, r⟩ := D.equivV.symm_apply_apply ⟨j, r⟩
  dsimp only [CycleDecomp.cycSum]; rw [hx]

private lemma CycleDecomp.exists_vtx_cycSum {V : Type*} {G : SimpleGraph V} (D : CycleDecomp G)
    (δ : ∀ j : Fin D.b, Fin (D.m j + 3)) (v : V) :
    ∃ (j : Fin D.b) (r : Fin (D.m j + 3)),
      D.vtx j r = v ∧ D.cycSum δ v = localCycleSum (D.offset j) (D.m j) (r - δ j) := by
  let x := D.equivV.symm v
  have hx : D.vtx x.1 x.2 = v := D.equivV.apply_symm_apply v
  exact ⟨x.1, x.2, hx, by rw [← hx, D.cycSum_vtx]⟩

private lemma CycleDecomp.eq_cycle_of_interval_close {V : Type*} {G : SimpleGraph V}
    (D : CycleDecomp G) {j₁ j₂ : Fin D.b} {z₁ z₂ : ℕ}
    (hz₁ : 2 * D.offset j₁ + 3 ≤ z₁ ∧ z₁ ≤ 2 * (D.offset j₁ + (D.m j₁ + 3)) - 1)
    (hz₂ : 2 * D.offset j₂ + 3 ≤ z₂ ∧ z₂ ≤ 2 * (D.offset j₂ + (D.m j₂ + 3)) - 1)
    (hclose : z₁ ≤ z₂ + 3 ∧ z₂ ≤ z₁ + 3) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := D.offset_add_le_offset hlt; omega
  · rfl
  · have := D.offset_add_le_offset hgt; omega

private lemma CycleDecomp.exists_ordered_cycleLabels {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : CycleDecomp G) (δ : ∀ j : Fin D.b, Fin (D.m j + 3)) (j : Fin D.b)
    (r : Fin (D.m j + 3)) :
    ∃ x y : ℕ,
      ({D.cycLabel δ ⟨j, r - 1⟩, D.cycLabel δ ⟨j, r⟩} : Finset ℕ) = {x, y} ∧
      0 < x ∧ x < y ∧ y ≤ Fintype.card V ∧ x + y = D.cycSum δ (D.vtx j r) := by
  rw [D.cycSum_vtx]
  let q : Fin (D.m j + 3) := r - δ j
  have hq_sub : r - 1 - δ j = q - 1 := by simp [q, sub_right_comm]
  have hle_n := D.offset_add_le_card j
  change ∃ x y, _ ∧ _ ∧ _ ∧ _ ∧ x + y = localCycleSum (D.offset j) (D.m j) q
  rcases fin_val_sub_one_cases q with ⟨hq0, hqm⟩ | ⟨hqne, hqp⟩
  · refine ⟨D.offset j + 1, D.offset j + (D.m j + 3), ?_, by omega, by omega, by omega, ?_⟩
    · have h1 : D.cycLabel δ ⟨j, r - 1⟩ = D.offset j + (D.m j + 3) := by
        dsimp only [CycleDecomp.cycLabel]; rw [hq_sub, hqm]; omega
      have h2 : D.cycLabel δ ⟨j, r⟩ = D.offset j + 1 := by
        dsimp only [CycleDecomp.cycLabel]; change D.offset j + q.val + 1 = _; rw [hq0]; simp
      rw [h1, h2, pair_comm]
    · simp only [localCycleSum, hq0, ↓reduceIte]; omega
  · have hq_pos : 0 < q.val := Nat.pos_of_ne_zero fun h ↦ hqne (Fin.ext h)
    have := q.isLt
    refine ⟨D.offset j + q.val, D.offset j + q.val + 1, ?_, by omega, by omega, by omega, ?_⟩
    · have h1 : D.cycLabel δ ⟨j, r - 1⟩ = D.offset j + q.val := by
        dsimp only [CycleDecomp.cycLabel]; rw [hq_sub]; omega
      rw [h1]; rfl
    · simp only [localCycleSum, hqne, ↓reduceIte]; omega

private lemma card_localCycleSum_filter_le_two (s m c : ℕ) :
    #(univ.filter fun q : Fin (m + 3) ↦ localCycleSum s m q = c) ≤ 2 := by
  by_contra hgt
  obtain ⟨T, hT, hTcard⟩ := exists_subset_card_eq (Nat.lt_iff_add_one_le.mp (not_le.mp hgt))
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, rfl⟩ := card_eq_three.mp hTcard
  have t1 : localCycleSum s m a₁ = c := (mem_filter.mp (hT (by simp))).2
  have t2 : localCycleSum s m a₂ = c := (mem_filter.mp (hT (by simp))).2
  have t3 : localCycleSum s m a₃ = c := (mem_filter.mp (hT (by simp))).2
  rcases (localCycleSum_eq_of_ne ha12 (t1.trans t2.symm)).2 with ⟨z1, d2⟩ | ⟨z2, d1⟩
  · rcases (localCycleSum_eq_of_ne ha13 (t1.trans t3.symm)).2 with ⟨_, d3⟩ | ⟨z3, _⟩
    · exact ha23 (Fin.ext (by omega))
    · exact ha13 (z1.trans z3.symm)
  · rcases (localCycleSum_eq_of_ne ha23 (t2.trans t3.symm)).2 with ⟨_, d3⟩ | ⟨z3, _⟩
    · exact ha13 (Fin.ext (by omega))
    · exact ha23 (z2.trans z3.symm)

private lemma CycleDecomp.filter_cycSum_subset_map {V : Type*} [Fintype V]
    {G : SimpleGraph V} (D : CycleDecomp G) (δ : ∀ j : Fin D.b, Fin (D.m j + 3))
    {c : ℕ} {v₀ : V} (hv₀ : D.cycSum δ v₀ = c) :
    ∃ j₀ : Fin D.b, (2 * D.offset j₀ + 3 ≤ c ∧ c ≤ 2 * (D.offset j₀ + (D.m j₀ + 3)) - 1) ∧
      ∃ emb : Fin (D.m j₀ + 3) ↪ V,
        (univ.filter fun v : V ↦ D.cycSum δ v = c) ⊆
          (univ.filter fun q ↦ localCycleSum (D.offset j₀) (D.m j₀) q = c).map emb := by
  classical
  obtain ⟨j₀, r₀, _, hs₀⟩ := D.exists_vtx_cycSum δ v₀
  have hc₀ := hs₀.symm.trans hv₀
  refine ⟨j₀, hc₀ ▸ localCycleSum_bounds _ _ _,
    ⟨fun q ↦ D.vtx j₀ (q + δ j₀), fun a b h ↦ add_right_cancel ((D.vtx j₀).injective h)⟩,
    fun v hv ↦ ?_⟩
  obtain ⟨j, r, rfl, hsv⟩ := D.exists_vtx_cycSum δ v
  have hcv := hsv.symm.trans (mem_filter.mp hv).2
  have hj : j = j₀ := D.eq_cycle_of_interval_close
    (hcv ▸ localCycleSum_bounds _ _ _) (hc₀ ▸ localCycleSum_bounds _ _ _) ⟨by omega, by omega⟩
  subst hj
  refine mem_map.mpr ⟨r - δ j, mem_filter.mpr ⟨mem_univ _, hcv⟩, ?_⟩
  change D.vtx j (r - δ j + δ j) = D.vtx j r; rw [sub_add_cancel]

private lemma CycleDecomp.card_filter_cycSum_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : CycleDecomp G) (δ : ∀ j : Fin D.b, Fin (D.m j + 3)) (c : ℕ) :
    #(univ.filter fun v : V ↦ D.cycSum δ v = c) ≤ 2 := by
  classical
  rcases (univ.filter fun v : V ↦ D.cycSum δ v = c).eq_empty_or_nonempty with he | ⟨v₀, hv₀⟩
  · rw [he, card_empty]; omega
  · obtain ⟨j₀, _, emb, hsub⟩ := D.filter_cycSum_subset_map δ (mem_filter.mp hv₀).2
    exact (card_le_card hsub).trans
      ((card_map _).le.trans (card_localCycleSum_filter_le_two _ _ c))

private lemma CycleDecomp.eq_of_two_le_card_filter_close {V : Type*} [Fintype V]
    {G : SimpleGraph V} (D : CycleDecomp G) (δ : ∀ j : Fin D.b, Fin (D.m j + 3))
    {c₁ c₂ : ℕ} (hclose : c₁ ≤ c₂ + 3 ∧ c₂ ≤ c₁ + 3)
    (hc₁ : 2 ≤ #(univ.filter fun v : V ↦ D.cycSum δ v = c₁))
    (hc₂ : 2 ≤ #(univ.filter fun v : V ↦ D.cycSum δ v = c₂)) : c₁ = c₂ := by
  classical
  have hex_j : ∀ c : ℕ, 2 ≤ #(univ.filter fun v : V ↦ D.cycSum δ v = c) →
      ∃ j : Fin D.b, (2 * D.offset j + 3 ≤ c ∧ c ≤ 2 * (D.offset j + (D.m j + 3)) - 1) ∧
        c = 2 * D.offset j + (D.m j + 3) + 1 := fun c hc ↦ by
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hc)
    obtain ⟨j₀, hb₀, emb, hsub⟩ := D.filter_cycSum_subset_map δ (mem_filter.mp hv₀).2
    have h2 : 2 ≤ #(univ.filter fun q ↦ localCycleSum (D.offset j₀) (D.m j₀) q = c) := by
      have := card_le_card hsub; rw [card_map] at this; omega
    obtain ⟨T, hT, hT2⟩ := exists_subset_card_eq h2
    obtain ⟨q₁, q₂, hq12, rfl⟩ := card_eq_two.mp hT2
    have hq₁ := (mem_filter.mp (hT (mem_insert_self q₁ {q₂}))).2
    have hq₂ := (mem_filter.mp (hT (mem_insert_of_mem (mem_singleton_self q₂)))).2
    exact ⟨j₀, hb₀, hq₁.symm.trans (localCycleSum_eq_of_ne hq12 (hq₁.trans hq₂.symm)).1⟩
  obtain ⟨j₁, hb₁, h1⟩ := hex_j c₁ hc₁; obtain ⟨j₂, hb₂, h2⟩ := hex_j c₂ hc₂
  have hj := D.eq_cycle_of_interval_close hb₁ hb₂ hclose; subst hj; exact h1.trans h2.symm

private lemma CycleDecomp.hit_or_disjoint {V : Type*} {G : SimpleGraph V} (D : CycleDecomp G)
    {X : Finset ℕ} (hclose : ∀ z₁ ∈ X, ∀ z₂ ∈ X, z₁ ≤ z₂ + 3) :
    (∀ v : V, ∀ z ∈ X, D.cycSum D.zeroShift v ≠ z) ∨
      ∃ jstar : Fin D.b, ∀ (d : Fin (D.m jstar + 3)) (v : V), ∀ z ∈ X,
        D.cycSum (Function.update D.zeroShift jstar d) v = z →
          ∃ r : Fin (D.m jstar + 3), D.vtx jstar r = v ∧
            localCycleSum (D.offset jstar) (D.m jstar) (r - d) = z := by
  by_cases hhit : ∃ j : Fin D.b,
      ∃ z₀ ∈ X, 2 * D.offset j + 3 ≤ z₀ ∧ z₀ ≤ 2 * (D.offset j + (D.m j + 3)) - 1
  · obtain ⟨jstar, z₀, hz₀X, hlo, hhi⟩ := hhit
    refine Or.inr ⟨jstar, fun d v z hzX hsum ↦ ?_⟩
    obtain ⟨j, r, rfl, hsv⟩ := D.exists_vtx_cycSum (Function.update D.zeroShift jstar d) v
    have hloc := hsv.symm.trans hsum
    have hj : j = jstar := D.eq_cycle_of_interval_close (hloc ▸ localCycleSum_bounds _ _ _)
      ⟨hlo, hhi⟩ ⟨hclose z hzX z₀ hz₀X, hclose z₀ hz₀X z hzX⟩
    subst hj; rw [Function.update_self] at hloc; exact ⟨r, rfl, hloc⟩
  · push Not at hhit
    refine Or.inl fun v z hzX hsum ↦ ?_
    obtain ⟨j, r, _, hsv⟩ := D.exists_vtx_cycSum D.zeroShift v
    have hb := (hsv.symm.trans hsum) ▸
      localCycleSum_bounds (D.offset j) (D.m j) (r - D.zeroShift j)
    exact Nat.not_le.mpr (hhit j z hzX hb.1) hb.2

/-! ### Assembling `IsARGraph G` from Cycle Labels and Hall's Condition -/

private theorem CycleDecomp.isARGraph_of_matchingEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G) (hdeg : G.maxDegree ≤ 3)
    (δ : ∀ j : Fin D.b, Fin (D.m j + 3))
    (g : D.matchingFinset ≃ Icc (Fintype.card V + 1) #G.edgeFinset)
    (hg : ∀ e : D.matchingFinset, ∀ v ∈ e.1, (g e : ℕ) ≠ D.cycSum δ v) :
    IsARGraph G := by
  classical
  let cycInv : ∀ e : Sym2 V, e ∈ D.cycEdgeFinset → D.Idx :=
    fun e he ↦ Classical.choose (mem_image.mp he)
  have hcycInv : ∀ (e : Sym2 V) (he : e ∈ D.cycEdgeFinset), D.cycEdge (cycInv e he) = e :=
    fun e he ↦ (Classical.choose_spec (mem_image.mp he)).2
  let f : G.EdgeLabeling ℕ := fun e ↦
    if he : e.1 ∈ D.cycEdgeFinset then D.cycLabel δ (cycInv e.1 he)
    else (g ⟨e.1, mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr e.2, he⟩⟩ : ℕ)
  have hf_cyc : ∀ x : D.Idx, f ⟨D.cycEdge x, D.cycEdge_mem_edgeSet x⟩ = D.cycLabel δ x := by
    intro x; have hx : D.cycEdge x ∈ D.cycEdgeFinset := mem_image_of_mem _ (mem_univ x)
    simp only [f, hx, ↓reduceDIte]
    exact congrArg (D.cycLabel δ) (D.cycEdge_injective (hcycInv _ hx))
  have hf_match : ∀ (e : G.edgeSet) (he : e.1 ∉ D.cycEdgeFinset),
      f e = (g ⟨e.1, mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr e.2, he⟩⟩ : ℕ) :=
    fun e he ↦ by simp [f, he]
  have hn_le_m : Fintype.card V ≤ #G.edgeFinset := by have := D.card_matchingFinset_add; omega
  have hfinj : Function.Injective f := fun e₁ e₂ heq ↦ by
    by_cases h1 : e₁.1 ∈ D.cycEdgeFinset <;> by_cases h2 : e₂.1 ∈ D.cycEdgeFinset
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      exact Subtype.ext ((hcycInv e₁.1 h1).symm.trans
        (D.cycLabel_injective δ heq ▸ hcycInv e₂.1 h2))
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have := (D.cycLabel_bounds δ (cycInv e₁.1 h1)).2
      have := (mem_Icc.mp (g ⟨e₂.1, mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr e₂.2, h2⟩⟩).2).1; omega
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have := (mem_Icc.mp (g ⟨e₁.1, mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr e₁.2, h1⟩⟩).2).1
      have := (D.cycLabel_bounds δ (cycInv e₂.1 h2)).2; omega
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      exact Subtype.ext (Subtype.mk.inj (g.injective (Subtype.ext heq)))
  rw [isARGraph_def]; refine ⟨f, ?_⟩
  rw [isARLabelingWithBound_def, isARLabeling_def]
  refine ⟨⟨hfinj, fun v ↦ ?_⟩, fun e ↦ ?_⟩
  · rw [isARVertex_iff_incidentLabelFinset hfinj]
    obtain ⟨j, r, rfl, _⟩ := D.exists_vtx_cycSum δ v
    obtain ⟨a, b_lbl, hab_set, ha_pos, hab_lt, _, hab_sum⟩ :=
      D.exists_ordered_cycleLabels δ j r
    let Mv : Finset D.matchingFinset := univ.filter fun e ↦ D.vtx j r ∈ e.1
    have hinc_eq : incidentLabelFinset G f (D.vtx j r) =
        {a, b_lbl} ∪ Mv.image (fun e ↦ (g e : ℕ)) := by
      rw [← hab_set]; ext val
      simp only [incidentLabelFinset_def, Mv, mem_union, mem_insert, mem_singleton, mem_image,
        mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨e, he_inc⟩, rfl⟩
        have hv_e :=
          (G.edge_mem_incidenceSet_iff (e := ⟨e, G.incidenceSet_subset _ he_inc⟩)).mp he_inc
        by_cases heC : e ∈ D.cycEdgeFinset
        · obtain ⟨y, _, rfl⟩ := mem_image.mp heC; rw [hf_cyc y]
          rcases (D.mem_cycEdge_iff j r y).mp hv_e with rfl | rfl
          · exact Or.inl (Or.inr rfl)
          · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨⟨e, mem_sdiff.mpr
            ⟨G.mem_edgeFinset.mpr (G.incidenceSet_subset _ he_inc), heC⟩⟩, hv_e,
            (hf_match ⟨e, G.incidenceSet_subset _ he_inc⟩ heC).symm⟩
      · rintro ((rfl | rfl) | ⟨⟨e, heM⟩, hv_e, rfl⟩)
        · exact ⟨⟨_, mem_inc_of_edgeFinset (G.mem_edgeFinset.mpr (D.cycEdge_mem_edgeSet _))
            ((D.mem_cycEdge_iff j r ⟨j, r - 1⟩).mpr (Or.inr rfl))⟩, hf_cyc _⟩
        · exact ⟨⟨_, mem_inc_of_edgeFinset (G.mem_edgeFinset.mpr (D.cycEdge_mem_edgeSet _))
            ((D.mem_cycEdge_iff j r ⟨j, r⟩).mpr (Or.inl rfl))⟩, hf_cyc _⟩
        · obtain ⟨heG, heC⟩ := mem_sdiff.mp heM
          exact ⟨⟨e, mem_inc_of_edgeFinset heG hv_e⟩,
            hf_match ⟨e, G.mem_edgeFinset.mp heG⟩ heC⟩
    have hMv_le : #Mv ≤ 1 := card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
      by_contra hne
      exact Set.disjoint_left.mp
        (D.pairwise_disjoint_matchingFinset hdeg e₁.2 e₂.2 (Subtype.ext_iff.not.mp hne))
        (mem_filter.mp he₁).2 (mem_filter.mp he₂).2
    rcases eq_or_ne #Mv 0 with hMv0 | hMv_ne0
    · rw [hinc_eq, card_eq_zero.mp hMv0, image_empty, union_empty]
      exact distinctSubsetSums_pair ha_pos (ha_pos.trans hab_lt)
    · obtain ⟨e₀, he₀_eq⟩ := card_eq_one.mp (by omega : #Mv = 1)
      have he₀_mem : e₀ ∈ Mv := by rw [he₀_eq]; exact mem_singleton_self e₀
      have hv_e₀ : D.vtx j r ∈ e₀.1 := (mem_filter.mp he₀_mem).2
      have htri : ({a, b_lbl} : Finset ℕ) ∪ {(g e₀ : ℕ)} = {a, b_lbl, (g e₀ : ℕ)} := by
        ext x; simp
      rw [hinc_eq, he₀_eq, image_singleton, htri]; have := (mem_Icc.mp (g e₀).2).1
      exact (distinctSubsetSums_triple_of_lt ha_pos hab_lt (by omega)).mpr
        (hab_sum.symm ▸ (hg e₀ (D.vtx j r) hv_e₀).symm)
  · by_cases heC : e.1 ∈ D.cycEdgeFinset
    · simp only [f, heC, ↓reduceDIte]
      have hb := D.cycLabel_bounds δ (cycInv e.1 heC); exact ⟨hb.1, hb.2.trans hn_le_m⟩
    · simp only [f, heC, ↓reduceDIte]
      have hb := mem_Icc.mp (g ⟨e.1, mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr e.2, heC⟩⟩).2
      exact ⟨by omega, hb.2⟩

private theorem CycleDecomp.isARGraph_of_hall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G) (hdeg : G.maxDegree ≤ 3)
    (δ : ∀ j : Fin D.b, Fin (D.m j + 3))
    (hHall : ∀ S : Finset D.matchingFinset,
      #S ≤ #(S.biUnion fun e ↦
        (Icc (Fintype.card V + 1) #G.edgeFinset).filter fun c ↦
          ∀ v ∈ e.1, c ≠ D.cycSum δ v)) :
    IsARGraph G := by
  classical
  let X := Icc (Fintype.card V + 1) #G.edgeFinset
  have hX_card : #X = #D.matchingFinset := by
    have := D.card_matchingFinset_add; dsimp only [X]; rw [Nat.card_Icc]; omega
  let t : D.matchingFinset → Finset ℕ := fun e ↦ X.filter fun c ↦ ∀ v ∈ e.1, c ≠ D.cycSum δ v
  obtain ⟨g₀, hg₀_inj, hg₀_mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let g₁ : D.matchingFinset → X := fun e ↦ ⟨g₀ e, (mem_filter.mp (hg₀_mem e)).1⟩
  have hg₁_bij : Function.Bijective g₁ := (Fintype.bijective_iff_injective_and_card g₁).mpr
    ⟨fun _ _ h ↦ hg₀_inj (congrArg Subtype.val h), by simp [hX_card]⟩
  exact D.isARGraph_of_matchingEquiv hdeg δ (Equiv.ofBijective g₁ hg₁_bij)
    fun e v hv ↦ (mem_filter.mp (hg₀_mem e)).2 v hv

/-! ### Hall Matching Verification for Small Non-Cycle Edge Counts (`k ≤ 3`) -/

private lemma sym2_eq_of_two_mem {V : Type*} {e : Sym2 V} {u w : V} (huw : u ≠ w)
    (hu : u ∈ e) (hw : w ∈ e) : e = s(u, w) := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact False.elim (huw rfl)
    · rfl
    · exact Sym2.eq_swap
    · exact False.elim (huw rfl)

private lemma CycleDecomp.not_adj_cycle_of_mem_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G) {e : Sym2 V}
    (he : e ∈ D.matchingFinset) {j : Fin D.b} {r₁ r₂ : Fin (D.m j + 3)}
    (hr₁ : D.vtx j r₁ ∈ e) (hr₂ : D.vtx j r₂ ∈ e) : r₂ ≠ r₁ + 1 ∧ r₁ ≠ r₂ + 1 := by
  have he_notC : e ∉ D.cycEdgeFinset := (mem_sdiff.mp he).2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    have hne : D.vtx j r₁ ≠ D.vtx j (r₁ + 1) :=
      fun heq ↦ fin_add_one_ne_self r₁ ((D.vtx j).injective heq).symm
    have he_eq : e = D.cycEdge ⟨j, r₁⟩ := sym2_eq_of_two_mem hne hr₁ hr₂
    exact he_notC (he_eq ▸ mem_image_of_mem _ (mem_univ _))
  · subst h
    have hne : D.vtx j (r₂ + 1) ≠ D.vtx j r₂ :=
      fun heq ↦ fin_add_one_ne_self r₂ ((D.vtx j).injective heq)
    have he_eq : e = D.cycEdge ⟨j, r₂⟩ := (sym2_eq_of_two_mem hne hr₁ hr₂).trans Sym2.eq_swap
    exact he_notC (he_eq ▸ mem_image_of_mem _ (mem_univ _))

private lemma card_endR_le_two {V : Type*} [DecidableEq V] {m : ℕ} (vtx : Fin (m + 3) ↪ V)
    (e : Sym2 V) : #(univ.filter fun r : Fin (m + 3) ↦ vtx r ∈ e) ≤ 2 := by
  induction e using Sym2.inductionOn with
  | hf u w =>
    have hsub : (univ.filter fun r : Fin (m + 3) ↦ vtx r ∈ s(u, w)) ⊆
        (univ.filter fun r ↦ vtx r = u) ∪ (univ.filter fun r ↦ vtx r = w) := fun r hr ↦ by
      rcases Sym2.mem_iff.mp (mem_filter.mp hr).2 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h1 : ∀ z : V, #(univ.filter fun r : Fin (m + 3) ↦ vtx r = z) ≤ 1 := fun z ↦
      card_le_one.mpr fun a ha b hb ↦
        vtx.injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (h1 u) (h1 w)))

private theorem CycleDecomp.isARGraph_of_card_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G) (hdeg : G.maxDegree ≤ 3)
    (hk : #D.matchingFinset = 3) : IsARGraph G := by
  classical
  let δ := D.zeroShift
  let X := Icc (Fintype.card V + 1) #G.edgeFinset
  have hm_eq : #G.edgeFinset = Fintype.card V + 3 := by have := D.card_matchingFinset_add; omega
  have hX_card : #X = 3 := by dsimp only [X]; rw [hm_eq, Nat.card_Icc]; omega
  refine D.isARGraph_of_hall hdeg δ fun S ↦ ?_
  let t : D.matchingFinset → Finset ℕ := fun e ↦ X.filter fun c ↦ ∀ v ∈ e.1, c ≠ D.cycSum δ v
  change #S ≤ #(S.biUnion t)
  have hmem_of_gt : ∀ c ∈ X, #(univ.filter fun v : V ↦ D.cycSum δ v = c) < #S →
      c ∈ S.biUnion t := fun c hcX hlt ↦ by
    by_contra hnot; rw [mem_biUnion, not_exists] at hnot
    have hdisj := D.pairwise_disjoint_matchingFinset hdeg
    have hex : ∀ e : S, ∃ v ∈ e.1.1, D.cycSum δ v = c := fun e ↦ by
      have hn : ¬ ∀ v ∈ e.1.1, c ≠ D.cycSum δ v :=
        fun h ↦ hnot e.1 ⟨e.2, mem_filter.mpr ⟨hcX, h⟩⟩
      push Not at hn; obtain ⟨v, hv, hcv⟩ := hn; exact ⟨v, hv, hcv.symm⟩
    choose φ hφ_mem hφ_eq using hex
    have hφ_inj : Function.Injective φ := fun e₁ e₂ heq ↦ by
      by_contra hne; exact Set.disjoint_left.mp
        (hdisj e₁.1.2 e₂.1.2 (fun h ↦ hne (Subtype.ext (Subtype.ext h))))
        (hφ_mem e₁) (heq ▸ hφ_mem e₂)
    have hsub : univ.image φ ⊆ univ.filter (fun v : V ↦ D.cycSum δ v = c) := fun v hv ↦ by
      obtain ⟨e, _, rfl⟩ := mem_image.mp hv; exact mem_filter.mpr ⟨mem_univ _, hφ_eq e⟩
    have hle := (Fintype.card_coe S).symm.trans (card_image_of_injective univ hφ_inj).symm
    have := card_le_card hsub; omega
  rcases eq_or_ne #S 0 with h0 | hne0
  · rw [h0]; exact Nat.zero_le _
  · rcases eq_or_ne #S 1 with h1 | hne1
    · obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < #S)
      induction hh : e₀.1 using Sym2.inductionOn with
      | hf u w =>
        have hlt : #({D.cycSum δ u, D.cycSum δ w} : Finset ℕ) < #X :=
          (card_insert_le _ _).trans_lt (by simp [hX_card])
        obtain ⟨c, hcX, hc_not⟩ := exists_mem_notMem_of_card_lt_card hlt
        have hc_mem : c ∈ S.biUnion t := mem_biUnion.mpr ⟨e₀, he₀, mem_filter.mpr ⟨hcX,
          fun v hv hcv ↦ hc_not (by
            rcases Sym2.mem_iff.mp (hh ▸ hv) with rfl | rfl <;> simp [hcv])⟩⟩
        have := card_pos.mpr ⟨c, hc_mem⟩; omega
    · rcases eq_or_ne #S 2 with h2 | hne2
      · let Good := X.filter fun c ↦ #(univ.filter fun v : V ↦ D.cycSum δ v = c) ≤ 1
        have hBad1 : #(X \ Good) ≤ 1 := card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ by
          obtain ⟨h1X, h1g⟩ := mem_sdiff.mp hc₁; obtain ⟨h2X, h2g⟩ := mem_sdiff.mp hc₂
          simp only [Good, mem_filter, h1X, h2X, true_and, not_le] at h1g h2g
          have b1 := mem_Icc.mp h1X; have b2 := mem_Icc.mp h2X
          exact D.eq_of_two_le_card_filter_close δ ⟨by omega, by omega⟩ h1g h2g
        have hX_le : #X ≤ #Good + #(X \ Good) := by
          have := card_union_le Good (X \ Good)
          rwa [union_sdiff_of_subset (filter_subset _ X)] at this
        have hsub : Good ⊆ S.biUnion t := fun c hc ↦
          hmem_of_gt c (mem_filter.mp hc).1 (by have := (mem_filter.mp hc).2; omega)
        have := card_le_card hsub; omega
      · have hSle : #S ≤ 3 := by have := card_le_univ S; rwa [Fintype.card_coe, hk] at this
        have hbi : X ⊆ S.biUnion t := fun c hcX ↦
          hmem_of_gt c hcX (by have := D.card_filter_cycSum_le_two δ c; omega)
        have := card_le_card hbi; omega

private lemma exists_fin_shift_k1_four {V : Type*} {m : ℕ} (hm : m = 1)
    (vtx : Fin (m + 3) ↪ V) {e₀ : Sym2 V}
    (hnadj : ∀ r₁ r₂ : Fin (m + 3), vtx r₁ ∈ e₀ → vtx r₂ ∈ e₀ → r₂ ≠ r₁ + 1 ∧ r₁ ≠ r₂ + 1)
    {EndR BadQ : Finset (Fin (m + 3))}
    (hEndR_def : ∀ r ∈ EndR, vtx r ∈ e₀) (hEnd2 : #EndR = 2)
    (hBad : ∀ q ∈ BadQ, q = 0 ∨ 2 * q.val = m + 3) :
    ∃ d : Fin (m + 3), ∀ r ∈ EndR, r - d ∉ BadQ := by
  subst hm
  obtain ⟨r₁, r₂, _, hEnd_eq⟩ := card_eq_two.mp hEnd2
  have ⟨hn1, hn2⟩ := hnadj r₁ r₂
    (hEndR_def r₁ (hEnd_eq ▸ mem_insert_self r₁ {r₂}))
    (hEndR_def r₂ (hEnd_eq ▸ mem_insert_of_mem (mem_singleton_self r₂)))
  refine ⟨r₁ + 1, fun r hr hbad ↦ ?_⟩
  have hr_mem : r = r₁ ∨ r = r₂ := by simpa [hEnd_eq] using hr
  have hbad02 : r - (r₁ + 1) = 0 ∨ r - (r₁ + 1) = (2 : Fin (1 + 3)) := by
    rcases hBad _ hbad with hz | hd
    · exact Or.inl hz
    · have := (r - (r₁ + 1)).isLt
      exact Or.inr (Fin.ext (by change (r - (r₁ + 1)).val = 2; omega))
  fin_cases r₁ <;> fin_cases r₂ <;> rcases hr_mem with rfl | rfl <;>
    simp_all (config := { decide := true })

private theorem CycleDecomp.isARGraph_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G) (hdeg : G.maxDegree ≤ 3)
    (hk : #D.matchingFinset = 1) : IsARGraph G := by
  classical
  obtain ⟨e₀, he₀_eq⟩ := card_eq_one.mp hk
  have he₀M : e₀ ∈ D.matchingFinset := he₀_eq ▸ mem_singleton_self e₀
  have hm_eq : #G.edgeFinset = Fintype.card V + 1 := by have := D.card_matchingFinset_add; omega
  suffices hex_δ : ∃ δ : ∀ j : Fin D.b, Fin (D.m j + 3),
      ∀ v ∈ e₀, D.cycSum δ v ≠ Fintype.card V + 1 by
    obtain ⟨δ, hδ⟩ := hex_δ
    refine D.isARGraph_of_hall hdeg δ fun S ↦ ?_
    rcases eq_or_ne #S 0 with h0 | hne0
    · rw [h0]; exact Nat.zero_le _
    · have hSle : #S ≤ 1 := by have := card_le_univ S; rwa [Fintype.card_coe, hk] at this
      obtain ⟨e, heS⟩ := card_pos.mp (by omega : 0 < #S)
      have he_eq : e.1 = e₀ := mem_singleton.mp (he₀_eq ▸ e.2)
      have hn1_mem := mem_biUnion (s := S)
        (t := fun e' : D.matchingFinset ↦ (Icc (Fintype.card V + 1) #G.edgeFinset).filter
          fun c ↦ ∀ v ∈ e'.1, c ≠ D.cycSum δ v) |>.mpr
        ⟨e, heS, mem_filter.mpr ⟨by simp [hm_eq], fun v hv ↦ (hδ v (he_eq ▸ hv)).symm⟩⟩
      have := card_pos.mpr ⟨Fintype.card V + 1, hn1_mem⟩; omega
  rcases D.hit_or_disjoint (X := {Fintype.card V + 1}) (by simp) with hnone | ⟨jstar, hlocal⟩
  · exact ⟨D.zeroShift, fun v _ ↦ hnone v _ (mem_singleton_self _)⟩
  · let BadQ : Finset (Fin (D.m jstar + 3)) :=
      univ.filter fun q ↦ localCycleSum (D.offset jstar) (D.m jstar) q = Fintype.card V + 1
    let EndR : Finset (Fin (D.m jstar + 3)) := univ.filter fun r ↦ D.vtx jstar r ∈ e₀
    have hEndR_le : #EndR ≤ 2 := card_endR_le_two (D.vtx jstar) e₀
    have hBadQ_le : #BadQ ≤ 2 :=
      card_localCycleSum_filter_le_two (D.offset jstar) (D.m jstar) (Fintype.card V + 1)
    have hex_d : ∃ d : Fin (D.m jstar + 3), ∀ r ∈ EndR, r - d ∉ BadQ := by
      by_cases hmul : #EndR * #BadQ < D.m jstar + 3
      · let Forb := EndR.biUnion fun r ↦ BadQ.image (r - ·)
        have hForb : #Forb ≤ #EndR * #BadQ :=
          card_biUnion_le.trans ((sum_le_sum fun _ _ ↦ card_image_le).trans (by simp))
        obtain ⟨d, _, hd_not⟩ := exists_mem_notMem_of_card_lt_card
          (s := Forb) (t := univ) (by simp; omega)
        exact ⟨d, fun r hr hbad ↦
          hd_not (mem_biUnion.mpr ⟨r, hr, mem_image.mpr ⟨r - d, hbad, sub_sub_self r d⟩⟩)⟩
      · have hBad2 : #BadQ = 2 := by
          by_contra hne2
          have : #EndR * #BadQ ≤ #EndR * 1 := Nat.mul_le_mul_left _ (by omega)
          omega
        have hEnd2 : #EndR = 2 := by
          by_contra hne2
          have : #EndR * #BadQ ≤ 1 * #BadQ := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨q₁, q₂, hq12, hBad_eq⟩ := card_eq_two.mp hBad2
        have hq₁ := (mem_filter.mp (hBad_eq.symm ▸ mem_insert_self q₁ {q₂})).2
        have hq₂ := (mem_filter.mp (hBad_eq.symm ▸ mem_insert_of_mem (mem_singleton_self q₂))).2
        obtain ⟨hn1_eq, hor_q⟩ := localCycleSum_eq_of_ne hq12 (hq₁.trans hq₂.symm)
        have hm1 : D.m jstar = 1 := by
          have : D.m jstar + 3 ≤ 4 :=
            (Nat.not_lt.mp hmul).trans (Nat.mul_le_mul hEndR_le hBadQ_le)
          rcases hor_q with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
        refine exists_fin_shift_k1_four hm1 (D.vtx jstar)
          (fun r₁ r₂ h1 h2 ↦ D.not_adj_cycle_of_mem_matching he₀M h1 h2)
          (fun r hr ↦ (mem_filter.mp hr).2) hEnd2 fun q hq ↦ ?_
        have hq_val := (mem_filter.mp hq).2
        by_cases hq0 : q = 0
        · exact Or.inl hq0
        · rw [← hq₁, hn1_eq] at hq_val
          simp only [localCycleSum, hq0, ↓reduceIte] at hq_val; exact Or.inr (by omega)
    obtain ⟨d, hd⟩ := hex_d
    refine ⟨Function.update D.zeroShift jstar d, fun v hv hsum ↦ ?_⟩
    obtain ⟨r, rfl, hloc⟩ := hlocal d v (Fintype.card V + 1) (mem_singleton_self _) hsum
    exact hd r (mem_filter.mpr ⟨mem_univ _, hv⟩) (mem_filter.mpr ⟨mem_univ _, hloc⟩)

private lemma not_forall_antipodal_hit_four {V : Type*} {m : ℕ} (hm : m = 1)
    (vtx : Fin (m + 3) ↪ V) {e₁ e₂ : Sym2 V}
    (hnadj : ∀ r₁ r₂ : Fin (m + 3), vtx r₁ ∈ e₁ → vtx r₂ ∈ e₁ → r₂ ≠ r₁ + 1 ∧ r₁ ≠ r₂ + 1)
    (hbad : ∀ d : Fin (m + 3), ∃ r₁ r₂ : Fin (m + 3), vtx r₁ ∈ e₁ ∧ vtx r₂ ∈ e₂ ∧
      ((r₁ - d = 0 ∧ 2 * (r₂ - d).val = m + 3) ∨ (r₂ - d = 0 ∧ 2 * (r₁ - d).val = m + 3))) :
    False := by
  subst hm
  obtain ⟨r₁, _, hr₁_e, _, hc0⟩ := hbad 0; obtain ⟨s₁, _, hs₁_e, _, hc1⟩ := hbad 1
  have hr₁_02 : r₁ = 0 ∨ r₁ = (2 : Fin (1 + 3)) := by
    fin_cases r₁ <;> simp_all (config := { decide := true })
  have hs₁_13 : s₁ = 1 ∨ s₁ = (3 : Fin (1 + 3)) := by
    fin_cases s₁ <;> simp_all (config := { decide := true })
  have ⟨hn1, hn2⟩ := hnadj r₁ s₁ hr₁_e hs₁_e
  rcases hr₁_02 with rfl | rfl <;> rcases hs₁_13 with rfl | rfl <;>
    simp_all (config := { decide := true })

private theorem CycleDecomp.isARGraph_of_card_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : CycleDecomp G) (hdeg : G.maxDegree ≤ 3)
    (hk : #D.matchingFinset = 2) : IsARGraph G := by
  classical
  obtain ⟨e₁, e₂, he12, hM_eq⟩ := card_eq_two.mp hk
  have he₁M : e₁ ∈ D.matchingFinset := hM_eq ▸ mem_insert_self e₁ {e₂}
  have he₂M : e₂ ∈ D.matchingFinset := hM_eq ▸ mem_insert_of_mem (mem_singleton_self e₂)
  have hdisj_e : Disjoint (e₁ : Set V) (e₂ : Set V) :=
    D.pairwise_disjoint_matchingFinset hdeg he₁M he₂M he12
  have hm_eq : #G.edgeFinset = Fintype.card V + 2 := by have := D.card_matchingFinset_add; omega
  let X := Icc (Fintype.card V + 1) #G.edgeFinset
  have hX_pair : X = {Fintype.card V + 1, Fintype.card V + 2} := by
    ext z; simp only [X, hm_eq, mem_Icc, mem_insert, mem_singleton]; omega
  let z_ev : ℕ := if (Fintype.card V + 1) % 2 = 0 then Fintype.card V + 1 else Fintype.card V + 2
  let z_od : ℕ := if (Fintype.card V + 1) % 2 = 0 then Fintype.card V + 2 else Fintype.card V + 1
  have hzev_mod : z_ev % 2 = 0 := by dsimp only [z_ev]; split_ifs <;> omega
  have hzod_mod : z_od % 2 = 1 := by dsimp only [z_od]; split_ifs <;> omega
  have hz_ne : z_ev ≠ z_od := by omega
  have hX_ev_od : X = {z_ev, z_od} := by
    rw [hX_pair]; dsimp only [z_ev, z_od]; split_ifs; exacts [rfl, pair_comm _ _]
  have hzev_X : z_ev ∈ X := hX_ev_od ▸ mem_insert_self z_ev {z_od}
  have hzod_X : z_od ∈ X := hX_ev_od ▸ mem_insert_of_mem (mem_singleton_self z_od)
  suffices hex_δ : ∃ δ : ∀ j : Fin D.b, Fin (D.m j + 3),
      ((∀ v ∈ e₁, z_ev ≠ D.cycSum δ v) ∧ (∀ v ∈ e₂, z_od ≠ D.cycSum δ v)) ∨
        ((∀ v ∈ e₁, z_od ≠ D.cycSum δ v) ∧ (∀ v ∈ e₂, z_ev ≠ D.cycSum δ v)) by
    obtain ⟨δ, hok⟩ := hex_δ
    refine D.isARGraph_of_hall hdeg δ fun S ↦ ?_
    let t : D.matchingFinset → Finset ℕ := fun e ↦ X.filter fun z ↦ ∀ v ∈ e.1, z ≠ D.cycSum δ v
    change #S ≤ #(S.biUnion t)
    rcases eq_or_ne #S 0 with h0 | hne0
    · rw [h0]; exact Nat.zero_le _
    · rcases eq_or_ne #S 1 with hc1 | hne1
      · obtain ⟨e, heS⟩ := card_pos.mp (by omega : 0 < #S)
        have hex_z : ∃ z ∈ X, ∀ v ∈ e.1, z ≠ D.cycSum δ v := by
          have he_mem : e.1 ∈ ({e₁, e₂} : Finset (Sym2 V)) := by rw [← hM_eq]; exact e.2
          rcases mem_insert.mp he_mem with h | h
          · rw [h]; exact hok.elim (fun ⟨h1, _⟩ ↦ ⟨z_ev, hzev_X, h1⟩)
              (fun ⟨h1, _⟩ ↦ ⟨z_od, hzod_X, h1⟩)
          · rw [mem_singleton.mp h]; exact hok.elim (fun ⟨_, h2⟩ ↦ ⟨z_od, hzod_X, h2⟩)
              (fun ⟨_, h2⟩ ↦ ⟨z_ev, hzev_X, h2⟩)
        obtain ⟨z, hzX, hz_ok⟩ := hex_z
        have hz_mem : z ∈ S.biUnion t := mem_biUnion.mpr ⟨e, heS, mem_filter.mpr ⟨hzX, hz_ok⟩⟩
        have := card_pos.mpr ⟨z, hz_mem⟩; omega
      · have hSle : #S ≤ 2 := by have := card_le_univ S; rwa [Fintype.card_coe, hk] at this
        have hS_univ : S = univ := eq_univ_of_card S (by rw [Fintype.card_coe, hk]; omega)
        have hsub : X ⊆ S.biUnion t := fun z hzX ↦ by
          rw [hS_univ, mem_biUnion]
          rcases mem_insert.mp (hX_ev_od ▸ hzX) with rfl | hz'
          · exact hok.elim (fun ⟨h1, _⟩ ↦ ⟨⟨e₁, he₁M⟩, mem_univ _, mem_filter.mpr ⟨hzev_X, h1⟩⟩)
              (fun ⟨_, h2⟩ ↦ ⟨⟨e₂, he₂M⟩, mem_univ _, mem_filter.mpr ⟨hzev_X, h2⟩⟩)
          · rw [mem_singleton.mp hz']
            exact hok.elim (fun ⟨_, h2⟩ ↦ ⟨⟨e₂, he₂M⟩, mem_univ _, mem_filter.mpr ⟨hzod_X, h2⟩⟩)
              (fun ⟨h1, _⟩ ↦ ⟨⟨e₁, he₁M⟩, mem_univ _, mem_filter.mpr ⟨hzod_X, h1⟩⟩)
        have hX2 : #X = 2 := by rw [hX_pair, card_pair (by omega)]
        exact hSle.trans (hX2 ▸ card_le_card hsub)
  have hX_close : ∀ z₁ ∈ X, ∀ z₂ ∈ X, z₁ ≤ z₂ + 3 := fun z₁ hz₁ z₂ hz₂ ↦ by
    have := mem_Icc.mp hz₁; have := mem_Icc.mp hz₂; omega
  rcases D.hit_or_disjoint hX_close with hnone | ⟨jstar, hlocal⟩
  · exact ⟨D.zeroShift, Or.inl ⟨fun v _ ↦ (hnone v z_ev hzev_X).symm,
      fun v _ ↦ (hnone v z_od hzod_X).symm⟩⟩
  · rcases Nat.even_or_odd (D.m jstar + 3) with ⟨h, hh⟩ | ⟨h, hh⟩
    · have hall_odd : ∀ d : Fin (D.m jstar + 3), ∀ v : V,
          z_ev ≠ D.cycSum (Function.update D.zeroShift jstar d) v := fun d v heq ↦ by
        obtain ⟨r, _, hr⟩ := hlocal d v z_ev hzev_X heq.symm
        dsimp only [localCycleSum] at hr; split_ifs at hr <;> omega
      have hbad_imp : ∀ d : Fin (D.m jstar + 3),
          (¬ ∀ v ∈ e₁, z_od ≠ D.cycSum (Function.update D.zeroShift jstar d) v) →
          (¬ ∀ v ∈ e₂, z_od ≠ D.cycSum (Function.update D.zeroShift jstar d) v) →
          ∃ r₁ r₂ : Fin (D.m jstar + 3), D.vtx jstar r₁ ∈ e₁ ∧ D.vtx jstar r₂ ∈ e₂ ∧
            ((r₁ - d = 0 ∧ 2 * (r₂ - d).val = D.m jstar + 3) ∨
              (r₂ - d = 0 ∧ 2 * (r₁ - d).val = D.m jstar + 3)) := by
        intro d hn1 hn2; push Not at hn1 hn2
        obtain ⟨v₁, hv₁, hs₁⟩ := hn1; obtain ⟨v₂, hv₂, hs₂⟩ := hn2
        obtain ⟨r₁, rfl, hl₁⟩ := hlocal d v₁ z_od hzod_X hs₁.symm
        obtain ⟨r₂, rfl, hl₂⟩ := hlocal d v₂ z_od hzod_X hs₂.symm
        have hr_ne : r₁ - d ≠ r₂ - d := fun heq ↦ Set.disjoint_left.mp hdisj_e hv₁
          ((by simpa [sub_add_cancel] using congrArg (· + d) heq : r₁ = r₂) ▸ hv₂)
        exact ⟨r₁, r₂, hv₁, hv₂, (localCycleSum_eq_of_ne hr_ne (hl₁.trans hl₂.symm)).2⟩
      by_cases hm_ge2 : 2 ≤ D.m jstar
      · let E₁ := univ.filter fun r : Fin (D.m jstar + 3) ↦ D.vtx jstar r ∈ e₁
        let E₂ := univ.filter fun r : Fin (D.m jstar + 3) ↦ D.vtx jstar r ∈ e₂
        have hcard_u : #(E₁ ∪ E₂) ≤ 4 := (card_union_le E₁ E₂).trans
          (Nat.add_le_add (card_endR_le_two _ e₁) (card_endR_le_two _ e₂))
        obtain ⟨d, _, hd_not⟩ := exists_mem_notMem_of_card_lt_card
          (s := E₁ ∪ E₂) (t := univ) (by simp; omega)
        refine ⟨Function.update D.zeroShift jstar d, ?_⟩
        by_contra hnot
        obtain ⟨r₁, r₂, hr₁, hr₂, ⟨hz, _⟩ | ⟨hz, _⟩⟩ := hbad_imp d
          (fun hq₁ ↦ hnot (Or.inr ⟨hq₁, fun v _ ↦ hall_odd d v⟩))
          (fun hq₂ ↦ hnot (Or.inl ⟨fun v _ ↦ hall_odd d v, hq₂⟩))
        · exact hd_not ((sub_eq_zero.mp hz).symm ▸
            mem_union_left E₂ (mem_filter.mpr ⟨mem_univ _, hr₁⟩))
        · exact hd_not ((sub_eq_zero.mp hz).symm ▸
            mem_union_right E₁ (mem_filter.mpr ⟨mem_univ _, hr₂⟩))
      · have hm1 : D.m jstar = 1 := by omega
        by_contra hall_bad
        exact not_forall_antipodal_hit_four hm1 (D.vtx jstar)
          (fun r₁ r₂ h1 h2 ↦ D.not_adj_cycle_of_mem_matching he₁M h1 h2) fun d ↦
          hbad_imp d
            (fun hq₁ ↦ hall_bad ⟨Function.update D.zeroShift jstar d,
              Or.inr ⟨hq₁, fun v _ ↦ hall_odd d v⟩⟩)
            (fun hq₂ ↦ hall_bad ⟨Function.update D.zeroShift jstar d,
              Or.inl ⟨fun v _ ↦ hall_odd d v, hq₂⟩⟩)
    · have hval_inj : Function.Injective (localCycleSum (D.offset jstar) (D.m jstar)) := by
        intro q₁ q₂ heq; by_contra hne
        rcases (localCycleSum_eq_of_ne hne heq).2 with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
      have huniq_v : ∀ (d : Fin (D.m jstar + 3)) (z : ℕ), z ∈ X →
          ∀ u w : V, D.cycSum (Function.update D.zeroShift jstar d) u = z →
            D.cycSum (Function.update D.zeroShift jstar d) w = z → u = w := by
        intro d z hzX u w hu hw
        obtain ⟨ru, rfl, hlu⟩ := hlocal d u z hzX hu
        obtain ⟨rw_idx, rfl, hlw⟩ := hlocal d w z hzX hw
        congr 1; simpa [sub_add_cancel] using congrArg (· + d) (hval_inj (hlu.trans hlw.symm))
      have hok_of_not_both : ∀ d : Fin (D.m jstar + 3),
          (∀ e ∈ D.matchingFinset, ∃ z ∈ X,
            ∀ v ∈ e, z ≠ D.cycSum (Function.update D.zeroShift jstar d) v) →
          ((∀ v ∈ e₁, z_ev ≠ D.cycSum (Function.update D.zeroShift jstar d) v) ∧
            (∀ v ∈ e₂, z_od ≠ D.cycSum (Function.update D.zeroShift jstar d) v)) ∨
          ((∀ v ∈ e₁, z_od ≠ D.cycSum (Function.update D.zeroShift jstar d) v) ∧
            (∀ v ∈ e₂, z_ev ≠ D.cycSum (Function.update D.zeroShift jstar d) v)) := by
        intro d h1e
        have hnot_both_e : ∀ z ∈ X,
            (∀ v ∈ e₁, z ≠ D.cycSum (Function.update D.zeroShift jstar d) v) ∨
              (∀ v ∈ e₂, z ≠ D.cycSum (Function.update D.zeroShift jstar d) v) := by
          intro z hzX; by_contra hb; push Not at hb
          obtain ⟨⟨u, hu, hzu⟩, ⟨w, hw, hzw⟩⟩ := hb
          exact Set.disjoint_left.mp hdisj_e hu (huniq_v d z hzX u w hzu.symm hzw.symm ▸ hw)
        have he1_z : (∀ v ∈ e₁, z_ev ≠ D.cycSum (Function.update D.zeroShift jstar d) v) ∨
            (∀ v ∈ e₁, z_od ≠ D.cycSum (Function.update D.zeroShift jstar d) v) := by
          obtain ⟨z, hzX, hzv⟩ := h1e e₁ he₁M
          rcases mem_insert.mp (hX_ev_od ▸ hzX) with rfl | hz'
          · exact Or.inl hzv
          · rw [mem_singleton.mp hz'] at hzv; exact Or.inr hzv
        have he2_z : (∀ v ∈ e₂, z_ev ≠ D.cycSum (Function.update D.zeroShift jstar d) v) ∨
            (∀ v ∈ e₂, z_od ≠ D.cycSum (Function.update D.zeroShift jstar d) v) := by
          obtain ⟨z, hzX, hzv⟩ := h1e e₂ he₂M
          rcases mem_insert.mp (hX_ev_od ▸ hzX) with rfl | hz'
          · exact Or.inl hzv
          · rw [mem_singleton.mp hz'] at hzv; exact Or.inr hzv
        have hb_ev := hnot_both_e z_ev hzev_X; have hb_od := hnot_both_e z_od hzod_X
        tauto
      by_cases hhas_both : localCycleSum (D.offset jstar) (D.m jstar) 0 = z_ev ∧
          ∃ q₀ : Fin (D.m jstar + 3), localCycleSum (D.offset jstar) (D.m jstar) q₀ = z_od
      · obtain ⟨h0_ev, q₀, hq₀_od⟩ := hhas_both
        have hq₀_ne0 : q₀ ≠ 0 := fun h0 ↦ hz_ne (h0_ev.symm.trans (h0 ▸ hq₀_od))
        let pairEdge : Fin (D.m jstar + 3) → Sym2 V :=
          fun d ↦ s(D.vtx jstar d, D.vtx jstar (d + q₀))
        have hpair_inj : Function.Injective pairEdge := fun d₁ d₂ heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact (D.vtx jstar).injective h1
          · have hd1 : d₁ = d₂ + q₀ := (D.vtx jstar).injective h1
            have hd2 : d₁ + q₀ = d₂ := (D.vtx jstar).injective h2
            exfalso
            have hval := congrArg Fin.val (show q₀ + q₀ = 0 by
              rw [hd1] at hd2; simpa [add_assoc] using congrArg (· - d₂) hd2)
            rw [Fin.val_add, Fin.val_zero] at hval
            have := q₀.isLt
            have : 0 < q₀.val := Nat.pos_of_ne_zero fun h0 ↦ hq₀_ne0 (Fin.ext h0)
            rcases Nat.lt_or_ge (q₀.val + q₀.val) (D.m jstar + 3) with hlt2 | hge2
            · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
            · rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)] at hval; omega
        have hlt : #D.matchingFinset < #(univ.image pairEdge) := by
          rw [card_image_of_injective univ hpair_inj, card_univ, Fintype.card_fin, hk]; omega
        obtain ⟨e_img, he_img, he_notM⟩ := exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨d, _, rfl⟩ := mem_image.mp he_img
        refine ⟨Function.update D.zeroShift jstar d, hok_of_not_both d fun e heM ↦ ?_⟩
        by_contra hno_z; push Not at hno_z
        obtain ⟨u, hu, hzu⟩ := hno_z z_ev hzev_X; obtain ⟨w, hw, hzw⟩ := hno_z z_od hzod_X
        have hsum_d0 : D.cycSum (Function.update D.zeroShift jstar d) (D.vtx jstar d) = z_ev := by
          rw [D.cycSum_vtx, Function.update_self, sub_self, h0_ev]
        have hsum_dq : D.cycSum (Function.update D.zeroShift jstar d) (D.vtx jstar (d + q₀)) =
            z_od := by
          rw [D.cycSum_vtx, Function.update_self, add_sub_cancel_left, hq₀_od]
        rw [huniq_v d z_ev hzev_X u _ hzu.symm hsum_d0] at hu
        rw [huniq_v d z_od hzod_X w _ hzw.symm hsum_dq] at hw
        have hvd_ne : D.vtx jstar d ≠ D.vtx jstar (d + q₀) := fun heq ↦
          hq₀_ne0 (by simpa using (D.vtx jstar).injective heq)
        have he_eq : e = pairEdge d := sym2_eq_of_two_mem hvd_ne hu hw
        exact he_notM (he_eq ▸ heM)
      · refine ⟨Function.update D.zeroShift jstar 0, hok_of_not_both 0 fun _ _ ↦ ?_⟩
        by_cases h0_ev : localCycleSum (D.offset jstar) (D.m jstar) 0 = z_ev
        · refine ⟨z_od, hzod_X, fun v _ hv_eq ↦ ?_⟩
          obtain ⟨r, _, hl⟩ := hlocal 0 v z_od hzod_X hv_eq.symm
          exact hhas_both ⟨h0_ev, r - 0, hl⟩
        · refine ⟨z_ev, hzev_X, fun v _ hv_eq ↦ ?_⟩
          obtain ⟨r, _, hl⟩ := hlocal 0 v z_ev hzev_X hv_eq.symm
          by_cases hq0 : r - 0 = 0
          · rw [hq0] at hl; exact h0_ev hl
          · simp only [localCycleSum, hq0, ↓reduceIte] at hl; omega

/-! ### Main Theorems: Bounded-Degree, Cycle-Partitioned, and Hamiltonian Cubic AR-Graphs -/

/-- Every finite simple graph `G` with maximum degree `G.maxDegree ≤ 3` whose vertex set can be
partitioned into vertex sets of cycles of `G` is an AR-graph. -/
theorem isARGraph_of_maxDegree_le_three_of_hasCycleVertexPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ 3)
    (hpart : HasCycleVertexPartition G) : IsARGraph G := by
  classical
  let D := CycleDecomp.ofPartition hpart
  rcases eq_or_ne #D.matchingFinset 0 with hk0 | hkne0
  · refine D.isARGraph_of_hall hdeg D.zeroShift fun S ↦ ?_
    have : #S ≤ 0 := by have := card_le_univ S; rwa [Fintype.card_coe, hk0] at this
    omega
  · rcases eq_or_ne #D.matchingFinset 1 with hk1 | hkne1
    · exact D.isARGraph_of_card_eq_one hdeg hk1
    · rcases eq_or_ne #D.matchingFinset 2 with hk2 | hkne2
      · exact D.isARGraph_of_card_eq_two hdeg hk2
      · rcases eq_or_ne #D.matchingFinset 3 with hk3 | hkne3
        · exact D.isARGraph_of_card_eq_three hdeg hk3
        · have hk4 : 4 ≤ #D.matchingFinset := by omega
          have hX_card : #(Icc (Fintype.card V + 1) #G.edgeFinset) = #D.matchingFinset := by
            have := D.card_matchingFinset_add; rw [Nat.card_Icc]; omega
          obtain ⟨g, hg⟩ := exists_independentEdgeLabeling_of_four_le hk4
            (U := (univ : Finset V)) (ℓ := D.cycSum D.zeroShift)
            (D.card_filter_cycSum_le_two D.zeroShift) rfl
            (D.pairwise_disjoint_matchingFinset hdeg)
            (fun _ _ _ _ ↦ mem_univ _) hX_card
          exact D.isARGraph_of_matchingEquiv hdeg D.zeroShift g hg

/-- Every finite cubic (`3`-regular) graph whose vertex set can be expressed as a disjoint union
of vertex sets of cycles in the graph is an AR-graph. -/
theorem isARGraph_of_isCubic_of_hasCycleVertexPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (hpart : HasCycleVertexPartition G) : IsARGraph G :=
  isARGraph_of_maxDegree_le_three_of_hasCycleVertexPartition G
    (G.maxDegree_le_of_forall_degree_le 3 fun v ↦ (hcubic v).le) hpart

/-- Every finite Hamiltonian cubic (`3`-regular) graph is an AR-graph. -/
theorem isARGraph_of_isCubic_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (hham : G.IsHamiltonian) : IsARGraph G :=
  isARGraph_of_isCubic_of_hasCycleVertexPartition G hcubic
    (hasCycleVertexPartition_of_isCubic_of_isHamiltonian hcubic hham)

/-- Every nonempty finite cubic (`3`-regular) graph on at most `6` vertices is Hamiltonian. -/
theorem isHamiltonian_of_isCubic_of_card_le_six {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (hcard : Fintype.card V ≤ 6) : G.IsHamiltonian := by
  have h4 := four_le_card_of_isCubic G hcubic
  exact SimpleGraph.isHamiltonian_of_dirac (G := G) (by omega) fun v ↦ by rw [hcubic v]; omega

/-- Every finite cubic (`3`-regular) graph of order at most `6` (in particular $K_4$ on `4`
vertices and both cubic graphs on `6` vertices) is an AR-graph. -/
theorem isARGraph_of_isCubic_of_card_le_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (hcard : Fintype.card V ≤ 6) : IsARGraph G := by
  classical
  cases isEmpty_or_nonempty V
  · exact isARGraph_of_isCubic_of_hasCycleVertexPartition G hcubic
      (hasCycleVertexPartition_of_isEmpty G)
  · exact isARGraph_of_isCubic_of_isHamiltonian G hcubic
      (isHamiltonian_of_isCubic_of_card_le_six G hcubic hcard)

/-- The complete graph $K_4$ (`completeGraph (Fin 4)`) is an AR-graph. -/
theorem isARGraph_completeGraph_four : IsARGraph (completeGraph (Fin 4)) :=
  isARGraph_of_isCubic_of_card_le_six (completeGraph (Fin 4))
    (by simpa using IsRegularOfDegree.top (V := Fin 4)) (by simp)

end Papers.arxiv_2502_11760
