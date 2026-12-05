module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import Papers.arxiv_2511_20338.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing

/-!
# Hardness Results for Bipartite Temporal Sequence Colourings

Formalizes Section 3 (`main.tex:209–290`) of *Maintaining Bipartite Colourings on Temporal Graphs
on a Budget* (`arXiv:2511.20338`):

* Unconditional `NP`-hardness of `MinUnCut` reduced from `Cslib.Complexity.SimpleMaxCut`.
* The vertex-gadget / edge-matching construction (`main.tex:236–264`) turning any static graph `H`
  into a lifetime-`2` temporal graph `𝒢 = (G₁, G₂)` whose snapshots are disjoint unions of paths.
* **Lemma 1** (`lem:SAT_gadget_is_correct`, `main.tex:266–290`): `𝒢` admits a proper temporal
  sequence `2`-colouring of cost at most `k` iff `H` admits a bipartition with at most `k`
  monochromatic edges; in particular, `𝒢.minCost Bool = minUnCutCost H`.
* **Theorem 1** (`thm:alw-bip_hardness`, `main.tex:227–231`):
  1. `TwoTRecPathsLifetimeTwo` and `CTRec 2` are unconditionally `NP`-hard.
  2. `minUnCutProblem` reduces to `minTwoTRecPathsProblem` via an exact (`1`-factor)
     polynomial-time approximation-preserving reduction
     (`Cslib.Complexity.ApproxPreservingReducible`), so any polynomial-time constant-factor
     approximation algorithm for lifetime-`2` path-disjoint `2-TRec` yields a polynomial-time
     constant-factor approximation algorithm for `MinUnCut`.

## Main definitions

* `Papers.arxiv_2511_20338.simpleEdges`: deduplicated canonical edge list of an encoded graph.
* `Papers.arxiv_2511_20338.GadgetVertex`, `Papers.arxiv_2511_20338.mucGadget`: abstract
  lifetime-`2` vertex/edge gadget temporal graph.
* `Papers.arxiv_2511_20338.mucToTRec`, `Papers.arxiv_2511_20338.liftTRecToMinUnCut`:
  polynomial-time encoded reduction and solution-lifting map.

## Main results

* `Papers.arxiv_2511_20338.minUnCut_npHard`: `MinUnCut` is `NP`-hard.
* `Papers.arxiv_2511_20338.mucGadget_isAlwaysDisjointUnionOfPaths`: both snapshots of the gadget
  are disjoint unions of paths.
* `Papers.arxiv_2511_20338.lemma_1_gadget_correct`: Lemma 1 (`lem:SAT_gadget_is_correct`).
* `Papers.arxiv_2511_20338.minCost_mucGadget_eq_minUnCutCost`: exact optimum preservation.
* `Papers.arxiv_2511_20338.theorem_1_twoTRecPaths_npHard`,
  `Papers.arxiv_2511_20338.theorem_1_CTRec_two_npHard`,
  `Papers.arxiv_2511_20338.theorem_1_approxPreservingReducible`,
  `Papers.arxiv_2511_20338.theorem_1_constApprox_transfer`: Theorem 1 (`thm:alw-bip_hardness`).
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

universe u

/-! ### Canonical Simple Edge List and Unconditional `NP`-Hardness of `MinUnCut` -/

/-- Canonical deduplicated list of undirected edges `(u, v)` with `u < v` of `G.induced`. -/
def simpleEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  (G.distinctVertices.flatMap fun u =>
    G.distinctVertices.map fun v => (u, v)).filter fun e =>
      decide (e.1 < e.2) && G.adjBool e.1 e.2

/-- Membership in `simpleEdges G`. -/
theorem mem_simpleEdges_iff {G : Cslib.Complexity.Graph} {e : ℕ × ℕ} :
    e ∈ simpleEdges G ↔
      e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 < e.2 ∧ G.toSimpleGraph.Adj e.1 e.2 := by
  simp only [simpleEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
    Cslib.Complexity.Graph.mem_distinctVertices, Bool.and_eq_true, decide_eq_true_eq,
    Cslib.Complexity.Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨⟨u, hu, v, hv, rfl⟩, hlt, hadj⟩
    exact ⟨hu, hv, hlt, hadj⟩
  · rintro ⟨hu, hv, hlt, hadj⟩
    exact ⟨⟨e.1, hu, e.2, hv, rfl⟩, hlt, hadj⟩

/-- `simpleEdges G` has no duplicate entries. -/
theorem nodup_simpleEdges (G : Cslib.Complexity.Graph) : (simpleEdges G).Nodup :=
  (G.nodup_distinctVertices.product G.nodup_distinctVertices).filter _

/-- The length of `simpleEdges G` equals the number of undirected edges of `G.induced`. -/
theorem length_simpleEdges (G : Cslib.Complexity.Graph) :
    (simpleEdges G).length = G.induced.edgeFinset.card := by
  rw [← List.toFinset_card_of_nodup (nodup_simpleEdges G)]
  refine Finset.card_bij
    (fun (e : ℕ × ℕ) (he : e ∈ (simpleEdges G).toFinset) =>
      let h := mem_simpleEdges_iff.mp (List.mem_toFinset.mp he)
      s(⟨e.1, h.1⟩, ⟨e.2, h.2.1⟩)) ?_ ?_ ?_
  · intro e he
    have h := mem_simpleEdges_iff.mp (List.mem_toFinset.mp he)
    rw [SimpleGraph.mem_edgeFinset]
    exact h.2.2.2
  · intro e₁ h₁ e₂ h₂ heq
    have hm₁ := mem_simpleEdges_iff.mp (List.mem_toFinset.mp h₁)
    have hm₂ := mem_simpleEdges_iff.mp (List.mem_toFinset.mp h₂)
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
    · have h1 : e₁.1 = e₂.2 := congrArg Subtype.val ha
      have h2 : e₁.2 = e₂.1 := congrArg Subtype.val hb
      omega
  · intro s hs
    rw [SimpleGraph.mem_edgeFinset] at hs
    refine s.inductionOn (fun x y hxy => ?_) hs
    have hne : x.1 ≠ y.1 := G.toSimpleGraph.ne_of_adj hxy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(x.1, y.1), List.mem_toFinset.mpr
        (mem_simpleEdges_iff.mpr ⟨x.2, y.2, hlt, hxy⟩), rfl⟩
    · refine ⟨(y.1, x.1), List.mem_toFinset.mpr
        (mem_simpleEdges_iff.mpr ⟨y.2, x.2, hgt, hxy.symm⟩), Sym2.eq_swap⟩

/-- `simpleEdges` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_simpleEdges :
    ComputableInPolyTime simpleEdges encGraph (encList (encPair encNat encNat)) := by
  unfold simpleEdges
  have hpairs : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.flatMap fun u => G.distinctVertices.map fun v => (u, v))
      encGraph (encList (encPair encNat encNat)) := by
    fun_prop
  have hpred : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        decide (p.2.1 < p.2.2) && p.1.adjBool p.2.1 p.2.2)
      (encPair encGraph (encPair encNat encNat)) encBool := by
    have hlt : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => decide (p.2.1 < p.2.2))
        (encPair encGraph (encPair encNat encNat)) encBool :=
      binary_lt' (by fun_prop) (by fun_prop)
    have hadj : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => p.1.adjBool p.2.1 p.2.2)
        (encPair encGraph (encPair encNat encNat)) encBool := by
      fun_prop
    exact bool_and' hlt hadj
  exact filterWithInput hpairs hpred

/-- A fixed non-bipartite triangle `K₃` used as a canonical no-instance `(K₃, 0)` of `MinUnCut`. -/
private def triangleGraph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩

private theorem triangleGraph_not_mem_MinUnCut : (triangleGraph, 0) ∉ MinUnCut := by
  rw [mem_MinUnCut_iff]
  rintro ⟨c, hc⟩
  have h0 := (monoEdgeCount_eq_zero_iff triangleGraph.induced c).mp (Nat.eq_zero_of_le_zero hc)
  have h01 : triangleGraph.induced.Adj
      ⟨0, by simp [triangleGraph]⟩ ⟨1, by simp [triangleGraph]⟩ := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by simp [triangleGraph])⟩
  have h12 : triangleGraph.induced.Adj
      ⟨1, by simp [triangleGraph]⟩ ⟨2, by simp [triangleGraph]⟩ := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by simp [triangleGraph])⟩
  have h20 : triangleGraph.induced.Adj
      ⟨2, by simp [triangleGraph]⟩ ⟨0, by simp [triangleGraph]⟩ := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    exact ⟨by decide, Or.inl (by simp [triangleGraph])⟩
  have c01 := h0 _ _ h01
  have c12 := h0 _ _ h12
  have c20 := h0 _ _ h20
  cases h_a : c ⟨0, by simp [triangleGraph]⟩ <;>
    cases h_b : c ⟨1, by simp [triangleGraph]⟩ <;>
    cases h_c : c ⟨2, by simp [triangleGraph]⟩ <;> simp_all

/-- Polynomial-time reduction from `SimpleMaxCut` to `MinUnCut`. -/
private def simpleMaxCutToMinUnCut (x : SimpleMaxCutInstance) : MinUnCutInstance :=
  if x.bound ≤ (simpleEdges x.graph).length then
    (x.graph, (simpleEdges x.graph).length - x.bound)
  else
    (triangleGraph, 0)

private theorem computableInPolyTime_simpleMaxCutToMinUnCut :
    ComputableInPolyTime simpleMaxCutToMinUnCut encSimpleMaxCut encMinUnCut := by
  have hlen : ComputableInPolyTime (fun x : SimpleMaxCutInstance => (simpleEdges x.graph).length)
      encSimpleMaxCut encNat :=
    unary_to_binary.comp ((length_list (encPair encNat encNat)).comp
      (computableInPolyTime_simpleEdges.comp (by fun_prop)))
  have hcond : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance => decide (x.bound ≤ (simpleEdges x.graph).length))
      encSimpleMaxCut encBool :=
    binary_le' (by fun_prop) hlen
  have hsub : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance => (simpleEdges x.graph).length - x.bound)
      encSimpleMaxCut encNat :=
    binary_sub' hlen (by fun_prop)
  have hthen : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance => (x.graph, (simpleEdges x.graph).length - x.bound))
      encSimpleMaxCut encMinUnCut :=
    (by fun_prop : ComputableInPolyTime SimpleMaxCutInstance.graph encSimpleMaxCut encGraph).prod
      hsub
  have helse : ComputableInPolyTime (fun _ : SimpleMaxCutInstance => (triangleGraph, 0))
      encSimpleMaxCut encMinUnCut :=
    const (triangleGraph, 0)
  have heq : simpleMaxCutToMinUnCut = fun x =>
      if decide (x.bound ≤ (simpleEdges x.graph).length) then
        (x.graph, (simpleEdges x.graph).length - x.bound)
      else
        (triangleGraph, 0) := by
    funext x
    simp [simpleMaxCutToMinUnCut]
  rw [heq]
  exact ite' hcond hthen helse

private theorem simpleMaxCutToMinUnCut_mem_iff (x : SimpleMaxCutInstance) :
    simpleMaxCutToMinUnCut x ∈ MinUnCut ↔ x ∈ SimpleMaxCut := by
  have hM : (simpleEdges x.graph).length = x.graph.induced.edgeFinset.card :=
    length_simpleEdges x.graph
  by_cases hle : x.bound ≤ (simpleEdges x.graph).length
  · simp only [simpleMaxCutToMinUnCut, hle, ↓reduceIte, mem_MinUnCut_iff, SimpleMaxCut,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc⟩
      let S : Finset {v // v ∈ x.graph.vertices} := Finset.univ.filter fun v => c v
      refine ⟨S, ?_⟩
      have hfun : (fun v => decide (v ∈ S)) = c := by
        funext v
        simp [S]
      have hdual := monoEdgeCount_add_card_interedges x.graph.induced S
      rw [hfun, ← hM] at hdual
      omega
    · rintro ⟨S, hS⟩
      refine ⟨fun v => decide (v ∈ S), ?_⟩
      have hdual := monoEdgeCount_add_card_interedges x.graph.induced S
      rw [← hM] at hdual
      omega
  · simp only [simpleMaxCutToMinUnCut, hle, ↓reduceIte, triangleGraph_not_mem_MinUnCut, false_iff,
      SimpleMaxCut, Set.mem_ofPred_eq, not_exists, not_le]
    intro S
    have hdual := monoEdgeCount_add_card_interedges x.graph.induced S
    rw [← hM] at hdual
    omega

/-- **`MinUnCut` is `NP`-hard** (via duality with `SimpleMaxCut`). -/
theorem minUnCut_npHard : NPHard encMinUnCut MinUnCut :=
  SimpleMaxCut_npHard.trans
    ⟨simpleMaxCutToMinUnCut, computableInPolyTime_simpleMaxCutToMinUnCut,
      fun x => (simpleMaxCutToMinUnCut_mem_iff x).symm⟩

/-! ### Abstract Vertex/Edge Gadget Construction and Lemma 1 (`main.tex:236–290`) -/

section AbstractGadget

variable {V : Type u} [Fintype V]

/-- Vertex set of the Section 3 gadget temporal graph for `H`: vertex `v` of degree `d(v)` is
replaced by a path of `2 * d(v) - 1` vertices (`main.tex:241`). -/
abbrev GadgetVertex (H : SimpleGraph V) [DecidableRel H.Adj] : Type u :=
  Σ v : V, Fin (2 * H.degree v - 1)

/-- Vertex count formula `∑_v (2 d_v - 1) = 4 |E| - |V|` when `H` has no isolated vertices
(`main.tex:241`). -/
theorem card_gadgetVertex_eq (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v : V, 0 < H.degree v) :
    Fintype.card (GadgetVertex H) = 4 * H.edgeFinset.card - Fintype.card V := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hcard : Fintype.card V = ∑ _v : V, 1 := by simp
  have hsum : (∑ v : V, (2 * H.degree v - 1)) + Fintype.card V = 2 * ∑ v : V, H.degree v := by
    rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv := hdeg v
    omega
  have hhand := H.sum_degrees_eq_twice_card_edges
  omega

/-- First snapshot `G₁` of the gadget: disjoint union of vertex-gadget paths of length
`2 * d(v) - 2` (`main.tex:241`). -/
def gadgetSnap0 (H : SimpleGraph V) [DecidableRel H.Adj] : SimpleGraph (GadgetVertex H) where
  Adj x y := x.1 = y.1 ∧ (x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Second snapshot `G₂` of the gadget: a matching connecting `a_u^p` to `a_v^q` for every edge
`{u, v} ∈ E(H)` that is the `p`-th incident edge of `u` and `q`-th incident edge of `v`
(`main.tex:263`). -/
def gadgetSnap1 (H : SimpleGraph V) [DecidableRel H.Adj]
    (enum : ∀ v : V, H.neighborFinset v ≃ Fin (H.degree v)) :
    SimpleGraph (GadgetVertex H) where
  Adj x y := ∃ h : H.Adj x.1 y.1,
    x.2.1 = 2 * (enum x.1 ⟨y.1, (H.mem_neighborFinset x.1 y.1).mpr h⟩).1 ∧
    y.2.1 = 2 * (enum y.1 ⟨x.1, (H.mem_neighborFinset y.1 x.1).mpr h.symm⟩).1
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ => ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨h, _, _⟩ => H.ne_of_adj h rfl⟩

/-- The lifetime-`2` gadget temporal graph `𝒢 = (G₁, G₂)` of Section 3 (`main.tex:236–264`). -/
def mucGadget (H : SimpleGraph V) [DecidableRel H.Adj]
    (enum : ∀ v : V, H.neighborFinset v ≃ Fin (H.degree v)) :
    TemporalGraph (GadgetVertex H) 2 where
  snapshot
    | ⟨0, _⟩ => gadgetSnap0 H
    | ⟨1, _⟩ => gadgetSnap1 H enum

private theorem decide_odd_succ (k : ℕ) : decide (Odd (k + 1)) = !decide (Odd k) := by
  by_cases h : Odd k
  · have h2 : ¬ Odd (k + 1) := by
      rcases h with ⟨m, rfl⟩
      rintro ⟨r, hr⟩
      omega
    simp [h, h2]
  · have h2 : Odd (k + 1) := by
      rw [Nat.not_odd_iff_even] at h
      rcases h with ⟨m, rfl⟩
      exact ⟨m, by omega⟩
    simp [h, h2]

private theorem penultimate_mem_support {α : Type*} {G : SimpleGraph α} {x y : α}
    (p : G.Walk x y) : p.penultimate ∈ p.support := by
  induction p with
  | nil => simp [SimpleGraph.Walk.penultimate]
  | cons h q ih =>
    cases q with
    | nil => simp [SimpleGraph.Walk.penultimate]
    | cons h' r =>
      simp only [SimpleGraph.Walk.penultimate, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ ih

private theorem gadgetSnap0_isDisjointUnionOfPaths (H : SimpleGraph V) [DecidableRel H.Adj] :
    IsDisjointUnionOfPaths (gadgetSnap0 H) := by
  classical
  rw [isDisjointUnionOfPaths_iff]
  constructor
  · intro x c hc
    have hS_ne : c.support.toFinset.Nonempty :=
      ⟨x, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hm_mem, hm_max⟩ :=
      Finset.exists_max_image c.support.toFinset (fun z : GadgetVertex H => z.2.1) hS_ne
    have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' : (gadgetSnap0 H).Walk m m := c.rotate m hm_supp
    have hc' : c'.IsCycle := hc.rotate hm_supp
    have hsupp_eq : ∀ z ∈ c'.support, z ∈ c.support := fun z hz =>
      (SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp hz
    cases hc'_eq : c' with
    | nil => exact hc'.ne_nil hc'_eq
    | cons h₁ p =>
      rename_i u
      have hge : 3 ≤ (SimpleGraph.Walk.cons h₁ p).length := hc'_eq ▸ hc'.three_le_length
      cases p with
      | nil => simp at hge
      | cons h₂ q =>
        set p' : (gadgetSnap0 H).Walk u m := SimpleGraph.Walk.cons h₂ q
        have hp_ne : ¬ p'.Nil := by simp [p']
        have hpen : (gadgetSnap0 H).Adj p'.penultimate m := p'.adj_penultimate hp_ne
        have hu_supp : u ∈ c.support :=
          hsupp_eq u (hc'_eq ▸ List.mem_cons_of_mem _ p'.start_mem_support)
        have hpen_supp : p'.penultimate ∈ c.support :=
          hsupp_eq _ (hc'_eq ▸ List.mem_cons_of_mem _ (penultimate_mem_support p'))
        have hu_le : u.2.1 ≤ m.2.1 := hm_max u (List.mem_toFinset.mpr hu_supp)
        have hpen_le : p'.penultimate.2.1 ≤ m.2.1 :=
          hm_max p'.penultimate (List.mem_toFinset.mpr hpen_supp)
        have hu_eq : u.1 = m.1 ∧ u.2.1 + 1 = m.2.1 := by
          rcases h₁ with ⟨h1v, h1d | h1d⟩ <;> exact ⟨h1v.symm, by omega⟩
        have hpen_eq : p'.penultimate.1 = m.1 ∧ p'.penultimate.2.1 + 1 = m.2.1 := by
          rcases hpen with ⟨h1v, h1d | h1d⟩ <;> exact ⟨h1v, by omega⟩
        have heq_up : u = p'.penultimate := by
          have hmk : ∀ {a b : GadgetVertex H}, a.1 = b.1 → a.2.1 = b.2.1 → a = b := by
            rintro ⟨va, ia⟩ ⟨vb, ib⟩ h1 h2
            simp only at h1 h2
            subst h1
            exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
          exact hmk (hu_eq.1.trans hpen_eq.1.symm) (by omega)
        have hnd : (SimpleGraph.Walk.cons h₁ p').edges.Nodup := hc'_eq ▸ hc'.edges_nodup
        have hpen_edge : s(p'.penultimate, m) ∈ p'.edges :=
          penultimate_edge_mem_edges p' hp_ne
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 (by
          rw [Sym2.eq_swap]
          exact (congrArg (fun z => s(z, m)) heq_up).symm ▸ hpen_edge)
  · intro ⟨v, j⟩
    have hsub : ((gadgetSnap0 H).neighborSet ⟨v, j⟩) ⊆
        {z : GadgetVertex H | z.1 = v ∧ z.2.1 + 1 = j.1} ∪
          {z : GadgetVertex H | z.1 = v ∧ j.1 + 1 = z.2.1} := by
      intro z hz
      rw [SimpleGraph.mem_neighborSet] at hz
      rcases hz with ⟨hv, hd | hd⟩
      · exact Or.inr ⟨hv.symm, hd⟩
      · exact Or.inl ⟨hv.symm, hd⟩
    have h1 : Set.Subsingleton {z : GadgetVertex H | z.1 = v ∧ z.2.1 + 1 = j.1} := by
      rintro ⟨u₁, i₁⟩ ⟨rfl, h1⟩ ⟨u₂, i₂⟩ ⟨rfl, h2⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by omega)))
    have h2 : Set.Subsingleton {z : GadgetVertex H | z.1 = v ∧ j.1 + 1 = z.2.1} := by
      rintro ⟨u₁, i₁⟩ ⟨rfl, h1⟩ ⟨u₂, i₂⟩ ⟨rfl, h2⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by omega)))
    calc ((gadgetSnap0 H).neighborSet ⟨v, j⟩).encard
        ≤ ({z : GadgetVertex H | z.1 = v ∧ z.2.1 + 1 = j.1} ∪
            {z : GadgetVertex H | z.1 = v ∧ j.1 + 1 = z.2.1}).encard := Set.encard_le_encard hsub
      _ ≤ ({z : GadgetVertex H | z.1 = v ∧ z.2.1 + 1 = j.1}).encard +
            ({z : GadgetVertex H | z.1 = v ∧ j.1 + 1 = z.2.1}).encard := Set.encard_union_le _ _
      _ ≤ 1 + 1 := add_le_add (Set.encard_le_one_iff_subsingleton.mpr h1)
            (Set.encard_le_one_iff_subsingleton.mpr h2)
      _ = 2 := by norm_num

private theorem gadgetSnap1_maxDegree_le_one (H : SimpleGraph V) [DecidableRel H.Adj]
    (enum : ∀ v : V, H.neighborFinset v ≃ Fin (H.degree v)) :
    ∀ x : GadgetVertex H, ((gadgetSnap1 H enum).neighborSet x).encard ≤ 1 := by
  intro x
  refine Set.encard_le_one_iff_subsingleton.mpr fun y₁ hy₁ y₂ hy₂ => ?_
  rw [SimpleGraph.mem_neighborSet] at hy₁ hy₂
  rcases hy₁ with ⟨h₁, hx₁, hy₁_eq⟩
  rcases hy₂ with ⟨h₂, hx₂, hy₂_eq⟩
  have heq_idx : enum x.1 ⟨y₁.1, (H.mem_neighborFinset x.1 y₁.1).mpr h₁⟩ =
      enum x.1 ⟨y₂.1, (H.mem_neighborFinset x.1 y₂.1).mpr h₂⟩ :=
    Fin.ext (by omega)
  have hy_fst : y₁.1 = y₂.1 := congrArg Subtype.val ((enum x.1).injective heq_idx)
  cases y₁ with
  | mk v₁ j₁ =>
    cases y₂ with
    | mk v₂ j₂ =>
      simp only at hy_fst hy₁_eq hy₂_eq
      subst hy_fst
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by rw [hy₁_eq, hy₂_eq])))

/-- Both snapshots of `mucGadget H enum` are disjoint unions of paths (`main.tex:229, 263`). -/
theorem mucGadget_isAlwaysDisjointUnionOfPaths (H : SimpleGraph V) [DecidableRel H.Adj]
    (enum : ∀ v : V, H.neighborFinset v ≃ Fin (H.degree v)) :
    (mucGadget H enum).IsAlwaysDisjointUnionOfPaths := by
  rw [TemporalGraph.isAlwaysDisjointUnionOfPaths_iff]
  intro t
  fin_cases t
  · exact gadgetSnap0_isDisjointUnionOfPaths H
  · exact isDisjointUnionOfPaths_of_maxDegree_le_one (gadgetSnap1_maxDegree_le_one H enum)

/-- Every proper `2`-colouring of `G₁` alternates along each vertex-gadget path, so all even-index
vertices `a_v^p` receive the same colour (`main.tex:241`). -/
theorem gadgetSnap0_coloring_parity {H : SimpleGraph V} [DecidableRel H.Adj]
    (ψ : (gadgetSnap0 H).Coloring Bool) (v : V) (j : Fin (2 * H.degree v - 1)) :
    ψ ⟨v, j⟩ =
      xor (ψ ⟨v, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.isLt⟩⟩) (decide (Odd j.1)) := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev : k < 2 * H.degree v - 1 := by omega
    have hadj : (gadgetSnap0 H).Adj ⟨v, ⟨k, hprev⟩⟩ ⟨v, ⟨k + 1, hk⟩⟩ := ⟨rfl, Or.inl rfl⟩
    have hne : ψ ⟨v, ⟨k, hprev⟩⟩ ≠ ψ ⟨v, ⟨k + 1, hk⟩⟩ := ψ.valid hadj
    rw [ih hprev] at hne
    rw [decide_odd_succ]
    cases ha : ψ ⟨v, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hk⟩⟩ <;>
      cases hb : decide (Odd k) <;>
      cases hc : ψ ⟨v, ⟨k + 1, hk⟩⟩ <;> simp_all

/-- Forward direction of Lemma 1: any proper temporal sequence `2`-colouring `Ψ` of `mucGadget`
induces a `2`-colouring of `H` with at most `Ψ.cost` monochromatic edges (`main.tex:280–287`). -/
theorem monoEdgeCount_le_cost_of_mucGadget (H : SimpleGraph V) [DecidableRel H.Adj]
    (enum : ∀ v : V, H.neighborFinset v ≃ Fin (H.degree v))
    (Ψ : TemporalColoring (mucGadget H enum) Bool) :
    monoEdgeCount H (fun v =>
      if hv : 0 < H.degree v then Ψ.color 0 ⟨v, ⟨0, by omega⟩⟩ else false) ≤ Ψ.cost := by
  classical
  let c : V → Bool := fun v =>
    if hv : 0 < H.degree v then Ψ.color 0 ⟨v, ⟨0, by omega⟩⟩ else false
  change monoEdgeCount H c ≤ Ψ.cost
  rw [monoEdgeCount_eq_card_filter, TemporalColoring.cost_two, hammingDist]
  let S := H.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun x y => decide (c x = c y), fun _ _ => by simp [eq_comm]⟩ e = true
  let T := Finset.univ.filter fun z : GadgetVertex H => Ψ.color 0 z ≠ Ψ.color 1 z
  have hex : ∀ e ∈ S,
      ∃ z : GadgetVertex H, (Ψ.color 0 z ≠ Ψ.color 1 z) ∧
        ∃ y : GadgetVertex H, (gadgetSnap1 H enum).Adj z y ∧ s(z.1, y.1) = e := by
    intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    refine e.inductionOn (fun u v h => ?_) he
    rcases h with ⟨huv, hcuv⟩
    simp only [Sym2.lift_mk, decide_eq_true_eq] at hcuv
    have hdu : 0 < H.degree u := by
      have hm : v ∈ H.neighborFinset u := (H.mem_neighborFinset u v).mpr huv
      rw [← H.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, hm⟩
    have hdv : 0 < H.degree v := by
      have hm : u ∈ H.neighborFinset v := (H.mem_neighborFinset v u).mpr huv.symm
      rw [← H.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, hm⟩
    let p := enum u ⟨v, (H.mem_neighborFinset u v).mpr huv⟩
    let q := enum v ⟨u, (H.mem_neighborFinset v u).mpr huv.symm⟩
    let x : GadgetVertex H := ⟨u, ⟨2 * p.1, by have := p.isLt; omega⟩⟩
    let y : GadgetVertex H := ⟨v, ⟨2 * q.1, by have := q.isLt; omega⟩⟩
    have hadj : (gadgetSnap1 H enum).Adj x y := ⟨huv, rfl, rfl⟩
    have hx0 : Ψ.color 0 x = c u := by
      have hp := gadgetSnap0_coloring_parity (Ψ.color 0) u ⟨2 * p.1, by have := p.isLt; omega⟩
      have hne_odd : ¬ Odd (2 * p.1) := by simp
      simp only [hne_odd, decide_false, Bool.xor_false] at hp
      simp only [c, hdu, ↓reduceDIte]
      exact hp
    have hy0 : Ψ.color 0 y = c v := by
      have hq := gadgetSnap0_coloring_parity (Ψ.color 0) v ⟨2 * q.1, by have := q.isLt; omega⟩
      have hne_odd : ¬ Odd (2 * q.1) := by simp
      simp only [hne_odd, decide_false, Bool.xor_false] at hq
      simp only [c, hdv, ↓reduceDIte]
      exact hq
    have hvalid1 : Ψ.color 1 x ≠ Ψ.color 1 y := (Ψ.color 1).valid hadj
    by_cases hfx : Ψ.color 0 x ≠ Ψ.color 1 x
    · exact ⟨x, hfx, y, hadj, rfl⟩
    · push Not at hfx
      have hfy : Ψ.color 0 y ≠ Ψ.color 1 y := by
        intro h
        exact hvalid1 (hfx.symm.trans (hx0.trans (hcuv.trans (hy0.symm.trans h))))
      exact ⟨y, hfy, x, hadj.symm, Sym2.eq_swap⟩
  by_cases hS : S.Nonempty
  · obtain ⟨e₀, he₀⟩ := hS
    let z₀ : GadgetVertex H := (hex e₀ he₀).choose
    refine Finset.card_le_card_of_injOn
      (fun e => if he : e ∈ S then (hex e he).choose else z₀) ?_ ?_
    · intro e he
      have heS : e ∈ S := he
      simp only [heS, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex e heS).choose_spec.1⟩
    · intro e₁ h₁ e₂ h₂ heq
      have h₁S : e₁ ∈ S := h₁
      have h₂S : e₂ ∈ S := h₂
      simp only [h₁S, h₂S, ↓reduceDIte] at heq
      set z₁ := (hex e₁ h₁S).choose
      set z₂ := (hex e₂ h₂S).choose
      obtain ⟨_, y₁, hadj₁, hs₁⟩ := (hex e₁ h₁S).choose_spec
      obtain ⟨_, y₂, hadj₂, hs₂⟩ := (hex e₂ h₂S).choose_spec
      have hsub := Set.encard_le_one_iff_subsingleton.mp (gadgetSnap1_maxDegree_le_one H enum z₁)
      have hy2' : (gadgetSnap1 H enum).Adj z₁ y₂ := heq ▸ hadj₂
      have hy_eq : y₁ = y₂ := hsub hadj₁ hy2'
      have hchoose : (hex e₁ h₁S).choose = (hex e₂ h₂S).choose := heq
      rw [← hs₁, ← hs₂, hchoose, hy_eq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change S.card ≤ T.card
    rw [hS]
    exact Nat.zero_le _

/-- Backward direction of Lemma 1: any `2`-colouring `c` of `H` lifts to a proper temporal
sequence `2`-colouring of `mucGadget` of cost exactly `monoEdgeCount H c` (`main.tex:272–278`). -/
theorem exists_temporalColoring_mucGadget_cost_eq (H : SimpleGraph V) [DecidableRel H.Adj]
    (enum : ∀ v : V, H.neighborFinset v ≃ Fin (H.degree v)) (c : V → Bool) :
    ∃ Ψ : TemporalColoring (mucGadget H enum) Bool, Ψ.cost = monoEdgeCount H c := by
  classical
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let col0Fn : GadgetVertex H → Bool := fun x => xor (c x.1) (decide (Odd x.2.1))
  let col0 : (gadgetSnap0 H).Coloring Bool :=
    SimpleGraph.Coloring.mk col0Fn fun {x y} hxy => by
      rcases hxy with ⟨hxv, hd | hd⟩
      · have hodd : decide (Odd y.2.1) = !decide (Odd x.2.1) := by
          rw [← hd]; exact decide_odd_succ _
        simp only [col0Fn, hxv, hodd]
        cases c y.1 <;> cases decide (Odd x.2.1) <;> decide
      · have hodd : decide (Odd x.2.1) = !decide (Odd y.2.1) := by
          rw [← hd]; exact decide_odd_succ _
        simp only [col0Fn, hxv, hodd]
        cases c y.1 <;> cases decide (Odd y.2.1) <;> decide
  let shouldFlip : GadgetVertex H → Bool := fun x =>
    decide (∃ y : GadgetVertex H, (gadgetSnap1 H enum).Adj x y ∧ c x.1 = c y.1 ∧
      (ord x.1).1 < (ord y.1).1)
  let col1Fn : GadgetVertex H → Bool := fun x => xor (col0Fn x) (shouldFlip x)
  let col1 : (gadgetSnap1 H enum).Coloring Bool :=
    SimpleGraph.Coloring.mk col1Fn fun {x y} hxy => by
      have hx_even : ¬ Odd x.2.1 := by
        rcases hxy with ⟨_, hx, _⟩; rw [hx]; simp
      have hy_even : ¬ Odd y.2.1 := by
        rcases hxy with ⟨_, _, hy⟩; rw [hy]; simp
      have hx0 : col0Fn x = c x.1 := by simp [col0Fn, hx_even]
      have hy0 : col0Fn y = c y.1 := by simp [col0Fn, hy_even]
      have huniq_x := Set.encard_le_one_iff_subsingleton.mp (gadgetSnap1_maxDegree_le_one H enum x)
      have huniq_y := Set.encard_le_one_iff_subsingleton.mp (gadgetSnap1_maxDegree_le_one H enum y)
      by_cases hceq : c x.1 = c y.1
      · have hne_v : x.1 ≠ y.1 := H.ne_of_adj hxy.1
        have hne_ord : (ord x.1).1 ≠ (ord y.1).1 := fun h =>
          hne_v (ord.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hne_ord with hlt | hgt
        · have hfx : shouldFlip x = true := by
            simp only [shouldFlip, decide_eq_true_eq]
            exact ⟨y, hxy, hceq, hlt⟩
          have hfy : shouldFlip y = false := by
            simp only [shouldFlip, decide_eq_false_iff_not, not_exists]
            intro z ⟨hz, _, _⟩
            have hzx : z = x := huniq_y hz hxy.symm
            subst hzx
            omega
          simp [col1Fn, hx0, hy0, hfx, hfy, hceq]
        · have hfx : shouldFlip x = false := by
            simp only [shouldFlip, decide_eq_false_iff_not, not_exists]
            intro z ⟨hz, _, _⟩
            have hzy : z = y := huniq_x hz hxy
            subst hzy
            omega
          have hfy : shouldFlip y = true := by
            simp only [shouldFlip, decide_eq_true_eq]
            exact ⟨x, hxy.symm, hceq.symm, hgt⟩
          simp [col1Fn, hx0, hy0, hfx, hfy, hceq]
      · have hfx : shouldFlip x = false := by
          simp only [shouldFlip, decide_eq_false_iff_not, not_exists]
          intro z ⟨hz, hcz, _⟩
          have hzy : z = y := huniq_x hz hxy
          subst hzy
          exact hceq hcz
        have hfy : shouldFlip y = false := by
          simp only [shouldFlip, decide_eq_false_iff_not, not_exists]
          intro z ⟨hz, hcz, _⟩
          have hzx : z = x := huniq_y hz hxy.symm
          subst hzx
          exact hceq hcz.symm
        simp [col1Fn, hx0, hy0, hfx, hfy, hceq]
  let Ψ : TemporalColoring (mucGadget H enum) Bool :=
    ⟨fun t => match t with
      | ⟨0, _⟩ => col0
      | ⟨1, _⟩ => col1⟩
  refine ⟨Ψ, ?_⟩
  rw [TemporalColoring.cost_two, hammingDist, monoEdgeCount_eq_card_filter]
  have hflips : (Finset.univ.filter fun x : GadgetVertex H => Ψ.color 0 x ≠ Ψ.color 1 x) =
      Finset.univ.filter fun x : GadgetVertex H => shouldFlip x = true := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ψ, col0, col1, col1Fn]
    change (col0Fn x ≠ xor (col0Fn x) (shouldFlip x)) ↔ shouldFlip x = true
    cases col0Fn x <;> cases shouldFlip x <;> decide
  rw [hflips]
  refine Finset.card_bij
    (fun (x : GadgetVertex H) (hx : x ∈ Finset.univ.filter fun x => shouldFlip x = true) =>
      let hy := (decide_eq_true_eq.mp (Finset.mem_filter.mp hx).2).choose
      s(x.1, hy.1)) ?_ ?_ ?_
  · intro x hx
    have hspec := (decide_eq_true_eq.mp (Finset.mem_filter.mp hx).2).choose_spec
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hspec.1.1, by simp only [Sym2.lift_mk, decide_eq_true_eq]; exact hspec.2.1⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hs₁ := (decide_eq_true_eq.mp (Finset.mem_filter.mp hx₁).2).choose_spec
    have hs₂ := (decide_eq_true_eq.mp (Finset.mem_filter.mp hx₂).2).choose_spec
    set y₁ := (decide_eq_true_eq.mp (Finset.mem_filter.mp hx₁).2).choose
    set y₂ := (decide_eq_true_eq.mp (Finset.mem_filter.mp hx₂).2).choose
    rcases Sym2.eq_iff.mp heq with ⟨hx_v, hy_v⟩ | ⟨h1, h2⟩
    · cases x₁ with
      | mk u₁ i₁ =>
        cases x₂ with
        | mk u₂ i₂ =>
          simp only at hx_v
          subst hx_v
          have h_i1 := hs₁.1.2.1
          have h_i2 := hs₂.1.2.1
          have hy_sub : (⟨y₁.1, (H.mem_neighborFinset u₁ y₁.1).mpr hs₁.1.1⟩ : H.neighborFinset u₁) =
              ⟨y₂.1, (H.mem_neighborFinset u₁ y₂.1).mpr hs₂.1.1⟩ := Subtype.ext hy_v
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by rw [h_i1, h_i2, hy_sub])))
    · have := hs₁.2.2
      have := hs₂.2.2
      rw [h1, h2] at *
      omega
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    refine e.inductionOn (fun u v h => ?_) he
    rcases h with ⟨huv, hcuv⟩
    simp only [Sym2.lift_mk, decide_eq_true_eq] at hcuv
    have hne : (ord u).1 ≠ (ord v).1 := fun h => H.ne_of_adj huv (ord.injective (Fin.ext h))
    let p := enum u ⟨v, (H.mem_neighborFinset u v).mpr huv⟩
    let q := enum v ⟨u, (H.mem_neighborFinset v u).mpr huv.symm⟩
    let xu : GadgetVertex H := ⟨u, ⟨2 * p.1, by have := p.isLt; omega⟩⟩
    let xv : GadgetVertex H := ⟨v, ⟨2 * q.1, by have := q.isLt; omega⟩⟩
    have hadj : (gadgetSnap1 H enum).Adj xu xv := ⟨huv, rfl, rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : xu ∈ Finset.univ.filter fun x => shouldFlip x = true := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, decide_eq_true_eq.mpr ⟨xv, hadj, hcuv, hlt⟩⟩
      refine ⟨xu, hmem, ?_⟩
      have hspec := (decide_eq_true_eq.mp (Finset.mem_filter.mp hmem).2).choose_spec
      have huniq := Set.encard_le_one_iff_subsingleton.mp (gadgetSnap1_maxDegree_le_one H enum xu)
      have hy_eq : (decide_eq_true_eq.mp (Finset.mem_filter.mp hmem).2).choose = xv :=
        huniq hspec.1 hadj
      rw [hy_eq]
    · have hmem : xv ∈ Finset.univ.filter fun x => shouldFlip x = true := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, decide_eq_true_eq.mpr ⟨xu, hadj.symm, hcuv.symm, hgt⟩⟩
      refine ⟨xv, hmem, ?_⟩
      have hspec := (decide_eq_true_eq.mp (Finset.mem_filter.mp hmem).2).choose_spec
      have huniq := Set.encard_le_one_iff_subsingleton.mp (gadgetSnap1_maxDegree_le_one H enum xv)
      have hy_eq : (decide_eq_true_eq.mp (Finset.mem_filter.mp hmem).2).choose = xu :=
        huniq hspec.1 hadj.symm
      rw [hy_eq, Sym2.eq_swap]

/-- **Lemma 1 (`lem:SAT_gadget_is_correct`, `main.tex:266–290`)**: the gadget temporal graph
`mucGadget H enum` admits a proper temporal sequence `2`-colouring of cost at most `k` iff `H`
admits a `2`-colouring with at most `k` monochromatic edges. -/
theorem lemma_1_gadget_correct (H : SimpleGraph V) [DecidableRel H.Adj]
    (enum : ∀ v : V, H.neighborFinset v ≃ Fin (H.degree v)) (k : ℕ) :
    (∃ Ψ : TemporalColoring (mucGadget H enum) Bool, Ψ.cost ≤ k) ↔
      (∃ c : V → Bool, monoEdgeCount H c ≤ k) := by
  constructor
  · rintro ⟨Ψ, hcost⟩
    exact ⟨_, (monoEdgeCount_le_cost_of_mucGadget H enum Ψ).trans hcost⟩
  · rintro ⟨c, hc⟩
    obtain ⟨Ψ, hΨ⟩ := exists_temporalColoring_mucGadget_cost_eq H enum c
    exact ⟨Ψ, hΨ.le.trans hc⟩

/-- Exact optimum preservation: the minimum temporal recolouring cost of `mucGadget H enum` equals
the `MinUnCut` optimum of `H`. -/
theorem minCost_mucGadget_eq_minUnCutCost (H : SimpleGraph V) [DecidableRel H.Adj]
    (enum : ∀ v : V, H.neighborFinset v ≃ Fin (H.degree v)) :
    (mucGadget H enum).minCost Bool = minUnCutCost H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc⟩ := exists_coloring_monoEdgeCount_eq_minUnCutCost H
    obtain ⟨Ψ, hΨ⟩ := exists_temporalColoring_mucGadget_cost_eq H enum c
    exact (TemporalGraph.minCost_le Ψ).trans (hΨ.trans hc).le
  · obtain ⟨Ψ, hΨ, -⟩ := (mucGadget H enum).exists_temporalColoring_cost_eq_minCost
      (TemporalGraph.nonempty_temporalColoring_bool
        (mucGadget_isAlwaysDisjointUnionOfPaths H enum).isAlwaysBipartite)
    exact (minUnCutCost_le H _).trans ((monoEdgeCount_le_cost_of_mucGadget H enum Ψ).trans hΨ.le)

end AbstractGadget

/-! ### Encoded Polynomial-Time Gadget and Theorem 1 (`thm:alw-bip_hardness`, `main.tex:227–231`) -/

/-- Edges in `simpleEdges G` incident to vertex `u`, giving an explicit enumeration of `u`'s
neighbours. -/
def incidentEdges (G : Cslib.Complexity.Graph) (u : ℕ) : List (ℕ × ℕ) :=
  (simpleEdges G).filter fun e => decide (e.1 = u) || decide (e.2 = u)

/-- `incidentEdges` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_incidentEdges :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => incidentEdges p.1 p.2)
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
  unfold incidentEdges
  have hlist : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => simpleEdges p.1)
      (encPair encGraph encNat) (encList (encPair encNat encNat)) :=
    computableInPolyTime_simpleEdges.comp (fst encGraph encNat)
  have hpred : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × (ℕ × ℕ) =>
        decide (q.2.1 = q.1.2) || decide (q.2.2 = q.1.2))
      (encPair (encPair encGraph encNat) (encPair encNat encNat)) encBool := by
    fun_prop
  exact filterWithInput hlist hpred

/-- Snapshot `0` (`G₁`) edges of the encoded gadget for `G`. -/
def mucSnap0Edges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  G.distinctVertices.flatMap fun u =>
    (List.range (2 * (incidentEdges G u).length - 2)).map fun j =>
      (Nat.pair u j, Nat.pair u (j + 1))

/-- Snapshot `1` (`G₂`) edges of the encoded gadget for `G`. -/
def mucSnap1Edges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  (simpleEdges G).map fun e =>
    (Nat.pair e.1 (2 * (incidentEdges G e.1).idxOf e),
      Nat.pair e.2 (2 * (incidentEdges G e.2).idxOf e))

/-- Vertex list of the encoded gadget for `G`. -/
def mucGadgetVertices (G : Cslib.Complexity.Graph) : List ℕ :=
  G.distinctVertices.flatMap fun u =>
    (List.range (2 * (incidentEdges G u).length - 1)).map fun j => Nat.pair u j

/-- Encoded polynomial-time Section 3 gadget construction `H ↦ 𝒢 = (G₁, G₂)`. -/
@[expose] def mucToTRec (G : Cslib.Complexity.Graph) : EncodedTemporalGraph :=
  ⟨mucGadgetVertices G, [mucSnap0Edges G, mucSnap1Edges G]⟩

/-- Polynomial-time solution lifting from a temporal `2`-colouring of `mucToTRec G` to a
`MinUnCut` bipartition of `G` (`main.tex:281`). -/
def liftTRecToMinUnCut (G : Cslib.Complexity.Graph) (S : List (List ℕ)) : List ℕ :=
  G.distinctVertices.filter fun u => (S.getD 0 []).any fun w => decide (w = Nat.pair u 0)

private theorem computableInPolyTime_mucGadgetVertices :
    ComputableInPolyTime mucGadgetVertices encGraph (encList encNat) := by
  unfold mucGadgetVertices
  have hlen : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => 2 * (incidentEdges p.1 p.2).length - 1)
      (encPair encGraph encNat) encUnary := by
    have hl : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => (incidentEdges p.1 p.2).length)
        (encPair encGraph encNat) encUnary :=
      (length_list (encPair encNat encNat)).comp computableInPolyTime_incidentEdges
    have hmul : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => 2 * (incidentEdges p.1 p.2).length)
        (encPair encGraph encNat) encUnary :=
      unary_mul' (const 2) hl
    exact unary_sub' hmul (const 1)
  have hrange : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => List.range (2 * (incidentEdges p.1 p.2).length - 1))
      (encPair encGraph encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hinner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range (2 * (incidentEdges p.1 p.2).length - 1)).map fun j => Nat.pair p.2 j)
      (encPair encGraph encNat) (encList encNat) :=
    mapWithInput hrange
      (binary_pair' ((snd encGraph encNat).comp (fst _ _))
        (unary_to_binary.comp (snd _ _)))
  exact flatMapWithInput (by fun_prop) hinner

private theorem computableInPolyTime_mucSnap0Edges :
    ComputableInPolyTime mucSnap0Edges encGraph (encList (encPair encNat encNat)) := by
  unfold mucSnap0Edges
  have hlen : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => 2 * (incidentEdges p.1 p.2).length - 2)
      (encPair encGraph encNat) encUnary := by
    have hl : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ => (incidentEdges p.1 p.2).length)
        (encPair encGraph encNat) encUnary :=
      (length_list (encPair encNat encNat)).comp computableInPolyTime_incidentEdges
    exact unary_sub' (unary_mul' (const 2) hl) (const 2)
  have hrange : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => List.range (2 * (incidentEdges p.1 p.2).length - 2))
      (encPair encGraph encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hjbin : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.2)
      (encPair (encPair encGraph encNat) encUnary) encNat :=
    unary_to_binary.comp (snd _ _)
  have hu : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.2)
      (encPair (encPair encGraph encNat) encUnary) encNat :=
    (snd encGraph encNat).comp (fst _ _)
  have hinner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range (2 * (incidentEdges p.1 p.2).length - 2)).map fun j =>
          (Nat.pair p.2 j, Nat.pair p.2 (j + 1)))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) :=
    mapWithInput hrange
      ((binary_pair' hu hjbin).prod (binary_pair' hu (binary_add' hjbin (const 1))))
  exact flatMapWithInput (by fun_prop) hinner

private theorem computableInPolyTime_mucSnap1Edges :
    ComputableInPolyTime mucSnap1Edges encGraph (encList (encPair encNat encNat)) := by
  unfold mucSnap1Edges
  have hinc1 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => incidentEdges p.1 p.2.1)
      (encPair encGraph (encPair encNat encNat)) (encList (encPair encNat encNat)) :=
    computableInPolyTime_incidentEdges.comp ((fst _ _).prod ((fst encNat encNat).comp (snd _ _)))
  have hinc2 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => incidentEdges p.1 p.2.2)
      (encPair encGraph (encPair encNat encNat)) (encList (encPair encNat encNat)) :=
    computableInPolyTime_incidentEdges.comp ((fst _ _).prod ((snd encNat encNat).comp (snd _ _)))
  have hidx1 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => (incidentEdges p.1 p.2.1).idxOf p.2)
      (encPair encGraph (encPair encNat encNat)) encUnary :=
    idxOfWithInput hinc1 (snd _ _)
  have hidx2 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => (incidentEdges p.1 p.2.2).idxOf p.2)
      (encPair encGraph (encPair encNat encNat)) encUnary :=
    idxOfWithInput hinc2 (snd _ _)
  have h1 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        Nat.pair p.2.1 (2 * (incidentEdges p.1 p.2.1).idxOf p.2))
      (encPair encGraph (encPair encNat encNat)) encNat :=
    binary_pair' ((fst encNat encNat).comp (snd _ _))
      (unary_to_binary.comp (unary_mul' (const 2) hidx1))
  have h2 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        Nat.pair p.2.2 (2 * (incidentEdges p.1 p.2.2).idxOf p.2))
      (encPair encGraph (encPair encNat encNat)) encNat :=
    binary_pair' ((snd encNat encNat).comp (snd _ _))
      (unary_to_binary.comp (unary_mul' (const 2) hidx2))
  exact mapWithInput computableInPolyTime_simpleEdges (h1.prod h2)

/-- `mucToTRec` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mucToTRec :
    ComputableInPolyTime mucToTRec encGraph encTemporalGraph := by
  unfold mucToTRec
  have hsnaps : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => [mucSnap0Edges G, mucSnap1Edges G])
      encGraph (encList (encList (encPair encNat encNat))) :=
    computableInPolyTime_mucSnap0Edges.cons' (computableInPolyTime_mucSnap1Edges.cons' (const []))
  exact computableInPolyTime_encodedTemporalGraph_mk computableInPolyTime_mucGadgetVertices hsnaps

/-- `liftTRecToMinUnCut` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_liftTRecToMinUnCut :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (List ℕ) => liftTRecToMinUnCut p.1 p.2)
      (encPair encGraph (encList (encList encNat))) (encList encNat) := by
  unfold liftTRecToMinUnCut
  have hvs : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (List ℕ) => p.1.distinctVertices)
      (encPair encGraph (encList (encList encNat))) (encList encNat) := by
    fun_prop
  have hS0 : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (List ℕ) => p.2.getD 0 [])
      (encPair encGraph (encList (encList encNat))) (encList encNat) :=
    (listGetD (encA := encList encNat) (encL := encList (encList encNat)) []).comp
      ((snd encGraph _).prod (const 0))
  have hpred : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List (List ℕ)) × ℕ =>
        (q.1.2.getD 0 []).any fun w => decide (w = Nat.pair q.2 0))
      (encPair (encPair encGraph (encList (encList encNat))) encNat) encBool :=
    anyWithInput (hS0.comp (fst _ _))
      ((snd _ _).decide_eq' (binary_pair' ((snd _ _).comp (fst _ _)) (const 0)))
  exact filterWithInput hvs hpred

/-! #### Isomorphism Between `mucToTRec G` and `mucGadget G.induced` -/

private theorem nodup_incidentEdges (G : Cslib.Complexity.Graph) (u : ℕ) :
    (incidentEdges G u).Nodup :=
  (nodup_simpleEdges G).filter _

private theorem mem_incidentEdges_iff {G : Cslib.Complexity.Graph} {u : ℕ} {e : ℕ × ℕ} :
    e ∈ incidentEdges G u ↔ e ∈ simpleEdges G ∧ (e.1 = u ∨ e.2 = u) := by
  simp [incidentEdges]

private theorem length_incidentEdges_eq_degree (G : Cslib.Complexity.Graph)
    (u : {w // w ∈ G.vertices}) :
    (incidentEdges G u.1).length = G.induced.degree u := by
  rw [← G.induced.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup (nodup_incidentEdges G u.1)]
  symm
  refine Finset.card_bij
    (fun (v : {w // w ∈ G.vertices}) (_ : v ∈ G.induced.neighborFinset u) =>
      if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)) ?_ ?_ ?_
  · intro v hv
    have hadj : G.toSimpleGraph.Adj u.1 v.1 := (G.induced.mem_neighborFinset u v).mp hv
    have hne : u.1 ≠ v.1 := G.toSimpleGraph.ne_of_adj hadj
    rw [List.mem_toFinset, mem_incidentEdges_iff, mem_simpleEdges_iff]
    split_ifs with hlt
    · exact ⟨⟨u.2, v.2, hlt, hadj⟩, Or.inl rfl⟩
    · exact ⟨⟨v.2, u.2, by omega, hadj.symm⟩, Or.inr rfl⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have hne₁ : u.1 ≠ v₁.1 := G.toSimpleGraph.ne_of_adj ((G.induced.mem_neighborFinset u v₁).mp hv₁)
    have hne₂ : u.1 ≠ v₂.1 := G.toSimpleGraph.ne_of_adj ((G.induced.mem_neighborFinset u v₂).mp hv₂)
    by_cases h1 : u.1 < v₁.1 <;> by_cases h2 : u.1 < v₂.1
    · simp only [h1, h2, ↓reduceIte] at heq
      exact Subtype.ext (Prod.mk.inj heq).2
    · simp only [h1, h2, ↓reduceIte] at heq
      have := (Prod.mk.inj heq).1
      have := (Prod.mk.inj heq).2
      omega
    · simp only [h1, h2, ↓reduceIte] at heq
      have := (Prod.mk.inj heq).1
      have := (Prod.mk.inj heq).2
      omega
    · simp only [h1, h2, ↓reduceIte] at heq
      exact Subtype.ext (Prod.mk.inj heq).1
  · intro e he
    obtain ⟨hse, hinc⟩ := mem_incidentEdges_iff.mp (List.mem_toFinset.mp he)
    obtain ⟨h1v, h2v, hlt, hadj⟩ := mem_simpleEdges_iff.mp hse
    rcases hinc with hu1 | hu2
    · refine ⟨⟨e.2, h2v⟩, (G.induced.mem_neighborFinset u ⟨e.2, h2v⟩).mpr (by
        rw [Cslib.Complexity.Graph.induced_adj, ← hu1]; exact hadj), ?_⟩
      have hlt' : u.1 < e.2 := hu1 ▸ hlt
      simp only [hlt', ↓reduceIte]
      exact Prod.ext hu1.symm rfl
    · refine ⟨⟨e.1, h1v⟩, (G.induced.mem_neighborFinset u ⟨e.1, h1v⟩).mpr (by
        rw [Cslib.Complexity.Graph.induced_adj, ← hu2]; exact hadj.symm), ?_⟩
      have hnot : ¬ u.1 < e.1 := by omega
      simp only [hnot, ↓reduceIte]
      exact Prod.ext rfl hu2.symm

/-- Explicit enumeration of `G.induced.neighborFinset u` via `incidentEdges G u.1`. -/
private def listEnum (G : Cslib.Complexity.Graph) (u : {w // w ∈ G.vertices}) :
    G.induced.neighborFinset u ≃ Fin (G.induced.degree u) := by
  let edgeOf (v : G.induced.neighborFinset u) : ℕ × ℕ :=
    if u.1 < v.1.1 then (u.1, v.1.1) else (v.1.1, u.1)
  have hedge_mem (v : G.induced.neighborFinset u) : edgeOf v ∈ incidentEdges G u.1 := by
    have hadj : G.toSimpleGraph.Adj u.1 v.1.1 :=
      (G.induced.mem_neighborFinset u v.1).mp v.2
    have hne : u.1 ≠ v.1.1 := G.toSimpleGraph.ne_of_adj hadj
    rw [mem_incidentEdges_iff, mem_simpleEdges_iff]
    dsimp only [edgeOf]
    split_ifs with hlt
    · exact ⟨⟨u.2, v.1.2, hlt, hadj⟩, Or.inl rfl⟩
    · exact ⟨⟨v.1.2, u.2, by omega, hadj.symm⟩, Or.inr rfl⟩
  let idxEquiv : {e // e ∈ incidentEdges G u.1} ≃ Fin (incidentEdges G u.1).length :=
    ((nodup_incidentEdges G u.1).getEquiv _).symm
  let vEquiv : G.induced.neighborFinset u ≃ {e // e ∈ incidentEdges G u.1} :=
    { toFun := fun v => ⟨edgeOf v, hedge_mem v⟩
      invFun := fun ⟨e, he⟩ =>
        let hse := (mem_incidentEdges_iff.mp he).1
        let h := mem_simpleEdges_iff.mp hse
        if hu1 : e.1 = u.1 then
          ⟨⟨e.2, h.2.1⟩, (G.induced.mem_neighborFinset u ⟨e.2, h.2.1⟩).mpr (by
            rw [Cslib.Complexity.Graph.induced_adj, ← hu1]; exact h.2.2.2)⟩
        else
          have hu2 : e.2 = u.1 := (mem_incidentEdges_iff.mp he).2.resolve_left hu1
          ⟨⟨e.1, h.1⟩, (G.induced.mem_neighborFinset u ⟨e.1, h.1⟩).mpr (by
            rw [Cslib.Complexity.Graph.induced_adj, ← hu2]; exact h.2.2.2.symm)⟩
      left_inv := fun ⟨v, hv⟩ => by
        have hadj : G.toSimpleGraph.Adj u.1 v.1 := (G.induced.mem_neighborFinset u v).mp hv
        have hne : u.1 ≠ v.1 := G.toSimpleGraph.ne_of_adj hadj
        by_cases hlt : u.1 < v.1
        · have heq : edgeOf ⟨v, hv⟩ = (u.1, v.1) := by
            dsimp only [edgeOf]
            split_ifs
            rfl
          apply Subtype.ext
          apply Subtype.ext
          dsimp only
          simp only [heq, ↓reduceDIte]
        · have heq : edgeOf ⟨v, hv⟩ = (v.1, u.1) := by
            dsimp only [edgeOf]
            split_ifs
            rfl
          apply Subtype.ext
          apply Subtype.ext
          dsimp only
          simp only [heq, hne.symm, ↓reduceDIte]
      right_inv := fun ⟨e, he⟩ => by
        obtain ⟨hse, hinc⟩ := mem_incidentEdges_iff.mp he
        obtain ⟨_, _, hlt, _⟩ := mem_simpleEdges_iff.mp hse
        apply Subtype.ext
        by_cases hu1 : e.1 = u.1
        · have hlt' : u.1 < e.2 := hu1 ▸ hlt
          dsimp only
          simp only [hu1, ↓reduceDIte, edgeOf, hlt', ↓reduceIte]
          exact Prod.ext hu1.symm rfl
        · have hu2 : e.2 = u.1 := hinc.resolve_left hu1
          have hnot : ¬ u.1 < e.1 := by omega
          dsimp only
          simp only [hu1, ↓reduceDIte, edgeOf, hnot, ↓reduceIte]
          exact Prod.ext rfl hu2.symm }
  exact (vEquiv.trans idxEquiv).trans (finCongr (length_incidentEdges_eq_degree G u))

private theorem listEnum_val_eq_idxOf (G : Cslib.Complexity.Graph)
    (u v : {w // w ∈ G.vertices}) (huv : G.induced.Adj u v) :
    (listEnum G u ⟨v, (G.induced.mem_neighborFinset u v).mpr huv⟩).1 =
      (incidentEdges G u.1).idxOf (if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)) := by
  set l := incidentEdges G u.1
  set e := if u.1 < v.1 then (u.1, v.1) else (v.1, u.1)
  have he : e ∈ l := by
    have hne : u.1 ≠ v.1 := G.toSimpleGraph.ne_of_adj huv
    rw [mem_incidentEdges_iff, mem_simpleEdges_iff]
    dsimp only [e]
    split_ifs with hlt
    · exact ⟨⟨u.2, v.2, hlt, huv⟩, Or.inl rfl⟩
    · exact ⟨⟨v.2, u.2, by omega, huv.symm⟩, Or.inr rfl⟩
  have hnd : l.Nodup := nodup_incidentEdges G u.1
  have hget : l[((hnd.getEquiv _).symm ⟨e, he⟩).1] = e := by
    have h := (hnd.getEquiv _).apply_symm_apply ⟨e, he⟩
    exact congrArg Subtype.val h
  have hidx := List.Nodup.idxOf_getElem hnd ((hnd.getEquiv _).symm ⟨e, he⟩).1
    ((hnd.getEquiv _).symm ⟨e, he⟩).isLt
  rw [hget] at hidx
  change ((hnd.getEquiv _).symm ⟨e, he⟩).1 = l.idxOf e
  exact hidx.symm

/-- Bijection between `GadgetVertex G.induced` and the declared vertices of `mucToTRec G`. -/
private noncomputable def mucVertexEquiv (G : Cslib.Complexity.Graph) :
    GadgetVertex G.induced ≃ {w // w ∈ (mucToTRec G).vertices} := by
  have hmem : ∀ w : ℕ, w ∈ (mucToTRec G).vertices ↔
      ∃ (u : {v // v ∈ G.vertices}) (j : Fin (2 * G.induced.degree u - 1)),
        Nat.pair u.1 j.1 = w := by
    intro w
    simp only [mucToTRec, mucGadgetVertices, List.mem_flatMap, List.mem_map, List.mem_range,
      Cslib.Complexity.Graph.mem_distinctVertices]
    constructor
    · rintro ⟨u, hu, j, hj, rfl⟩
      rw [length_incidentEdges_eq_degree G ⟨u, hu⟩] at hj
      exact ⟨⟨u, hu⟩, ⟨j, hj⟩, rfl⟩
    · rintro ⟨⟨u, hu⟩, ⟨j, hj⟩, rfl⟩
      rw [← length_incidentEdges_eq_degree G ⟨u, hu⟩] at hj
      exact ⟨u, hu, j, hj, rfl⟩
  exact
    { toFun := fun x => ⟨Nat.pair x.1.1 x.2.1, (hmem _).mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ =>
        let h := (hmem w).mp hw
        ⟨h.choose, h.choose_spec.choose⟩
      left_inv := fun ⟨u, j⟩ => by
        dsimp only
        set h := (hmem (Nat.pair u.1 j.1)).mp ((hmem _).mpr ⟨u, j, rfl⟩)
        have heq := Nat.pair_eq_pair.mp h.choose_spec.choose_spec
        have hu : h.choose = u := Subtype.ext heq.1
        have hmk : ∀ (u' : {v // v ∈ G.vertices}) (j' : Fin (2 * G.induced.degree u' - 1)),
            u' = u → j'.1 = j.1 → (⟨u', j'⟩ : GadgetVertex G.induced) = ⟨u, j⟩ := by
          rintro u' j' rfl hj'
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hj'))
        exact hmk h.choose h.choose_spec.choose hu heq.2
      right_inv := fun ⟨w, hw⟩ =>
        Subtype.ext ((hmem w).mp hw).choose_spec.choose_spec }

private theorem mucVertexEquiv_val (G : Cslib.Complexity.Graph) (x : GadgetVertex G.induced) :
    (mucVertexEquiv G x).1 = Nat.pair x.1.1 x.2.1 :=
  rfl

/-- Snapshot-0 isomorphism between `gadgetSnap0 G.induced` and snapshot 0 of `mucToTRec G`. -/
private noncomputable def mucSnap0Iso (G : Cslib.Complexity.Graph) :
    gadgetSnap0 G.induced ≃g (mucToTRec G).toTemporalGraph.snapshot ⟨0, by simp [mucToTRec]⟩ := by
  refine ⟨mucVertexEquiv G, ?_⟩
  intro x y
  rw [EncodedTemporalGraph.toTemporalGraph_snapshot_adj, mucVertexEquiv_val, mucVertexEquiv_val]
  simp only [mucToTRec, Fin.getElem_fin, List.getElem_cons_zero, mucSnap0Edges,
    List.mem_flatMap, List.mem_map, List.mem_range, Cslib.Complexity.Graph.mem_distinctVertices]
  change (Nat.pair x.1.1 x.2.1 ≠ Nat.pair y.1.1 y.2.1 ∧ _) ↔
    (x.1 = y.1 ∧ (x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1))
  constructor
  · rintro ⟨_, ⟨u, hu, j, hj, hp⟩ | ⟨u, hu, j, hj, hp⟩⟩
    · rcases Prod.mk.inj hp with ⟨h1, h2⟩
      have hx := Nat.pair_eq_pair.mp h1
      have hy := Nat.pair_eq_pair.mp h2
      exact ⟨Subtype.ext (hx.1.symm.trans hy.1), Or.inl (by omega)⟩
    · rcases Prod.mk.inj hp with ⟨h1, h2⟩
      have hy := Nat.pair_eq_pair.mp h1
      have hx := Nat.pair_eq_pair.mp h2
      exact ⟨Subtype.ext (hx.1.symm.trans hy.1), Or.inr (by omega)⟩
  · rintro ⟨hxy, hd | hd⟩
    · rcases x with ⟨ux, ix⟩
      rcases y with ⟨uy, iy⟩
      simp only at hxy hd ⊢
      subst hxy
      refine ⟨fun h => by have := Nat.pair_eq_pair.mp h; omega, Or.inl ?_⟩
      refine ⟨ux.1, ux.2, ix.1, ?_, ?_⟩
      · rw [length_incidentEdges_eq_degree G ux]
        have hy := iy.isLt
        omega
      · rw [hd]
    · rcases x with ⟨ux, ix⟩
      rcases y with ⟨uy, iy⟩
      simp only at hxy hd ⊢
      subst hxy
      refine ⟨fun h => by have := Nat.pair_eq_pair.mp h; omega, Or.inr ?_⟩
      refine ⟨ux.1, ux.2, iy.1, ?_, ?_⟩
      · rw [length_incidentEdges_eq_degree G ux]
        have hx := ix.isLt
        omega
      · rw [hd]

/-- Snapshot-1 isomorphism between `gadgetSnap1 G.induced (listEnum G)` and snapshot 1 of
`mucToTRec G`. -/
private noncomputable def mucSnap1Iso (G : Cslib.Complexity.Graph) :
    gadgetSnap1 G.induced (listEnum G) ≃g
      (mucToTRec G).toTemporalGraph.snapshot ⟨1, by simp [mucToTRec]⟩ := by
  refine ⟨mucVertexEquiv G, ?_⟩
  intro x y
  rw [EncodedTemporalGraph.toTemporalGraph_snapshot_adj, mucVertexEquiv_val, mucVertexEquiv_val]
  simp only [mucToTRec, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero,
    mucSnap1Edges, List.mem_map]
  change (Nat.pair x.1.1 x.2.1 ≠ Nat.pair y.1.1 y.2.1 ∧ _) ↔
    (∃ h : G.induced.Adj x.1 y.1,
      x.2.1 = 2 * (listEnum G x.1 ⟨y.1, (G.induced.mem_neighborFinset x.1 y.1).mpr h⟩).1 ∧
      y.2.1 = 2 * (listEnum G y.1 ⟨x.1, (G.induced.mem_neighborFinset y.1 x.1).mpr h.symm⟩).1)
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, he, hp⟩ | ⟨⟨a, b⟩, he, hp⟩⟩
    · rcases Prod.mk.inj hp with ⟨h1, h2⟩
      have hx := Nat.pair_eq_pair.mp h1
      have hy := Nat.pair_eq_pair.mp h2
      obtain ⟨_, _, hlt, hadj⟩ := mem_simpleEdges_iff.mp he
      have hadj' : G.induced.Adj x.1 y.1 := by
        rw [Cslib.Complexity.Graph.induced_adj, ← hx.1, ← hy.1]
        exact hadj
      have hnot_ab : ¬ b < a := by omega
      refine ⟨hadj', ?_, ?_⟩
      · rw [listEnum_val_eq_idxOf G x.1 y.1 hadj']
        simp only [← hx.1, ← hy.1, hlt, ↓reduceIte]
        exact hx.2.symm
      · rw [listEnum_val_eq_idxOf G y.1 x.1 hadj'.symm]
        simp only [← hx.1, ← hy.1, hnot_ab, ↓reduceIte]
        exact hy.2.symm
    · rcases Prod.mk.inj hp with ⟨h1, h2⟩
      have hy := Nat.pair_eq_pair.mp h1
      have hx := Nat.pair_eq_pair.mp h2
      obtain ⟨_, _, hlt, hadj⟩ := mem_simpleEdges_iff.mp he
      have hadj' : G.induced.Adj x.1 y.1 := by
        rw [Cslib.Complexity.Graph.induced_adj, ← hx.1, ← hy.1]
        exact hadj.symm
      have hnot_ab : ¬ b < a := by omega
      refine ⟨hadj', ?_, ?_⟩
      · rw [listEnum_val_eq_idxOf G x.1 y.1 hadj']
        simp only [← hx.1, ← hy.1, hnot_ab, ↓reduceIte]
        exact hx.2.symm
      · rw [listEnum_val_eq_idxOf G y.1 x.1 hadj'.symm]
        simp only [← hx.1, ← hy.1, hlt, ↓reduceIte]
        exact hy.2.symm
  · rintro ⟨hadj, hx, hy⟩
    have hne : x.1.1 ≠ y.1.1 := G.toSimpleGraph.ne_of_adj hadj
    refine ⟨fun h => hne (Nat.pair_eq_pair.mp h).1, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Or.inl ⟨(x.1.1, y.1.1), mem_simpleEdges_iff.mpr ⟨x.1.2, y.1.2, hlt, hadj⟩, ?_⟩
      have hnot : ¬ y.1.1 < x.1.1 := by omega
      rw [listEnum_val_eq_idxOf G x.1 y.1 hadj] at hx
      rw [listEnum_val_eq_idxOf G y.1 x.1 hadj.symm] at hy
      simp only [hlt, hnot, ↓reduceIte] at hx hy
      exact Prod.ext (by rw [hx]) (by rw [hy])
    · refine Or.inr ⟨(y.1.1, x.1.1), mem_simpleEdges_iff.mpr ⟨y.1.2, x.1.2, hgt, hadj.symm⟩, ?_⟩
      have hnot : ¬ x.1.1 < y.1.1 := by omega
      rw [listEnum_val_eq_idxOf G x.1 y.1 hadj] at hx
      rw [listEnum_val_eq_idxOf G y.1 x.1 hadj.symm] at hy
      simp only [hgt, hnot, ↓reduceIte] at hx hy
      exact Prod.ext (by rw [hy]) (by rw [hx])

/-- Transport `IsDisjointUnionOfPaths` along a graph isomorphism. -/
private theorem isDisjointUnionOfPaths_of_iso {α β : Type*} {G : SimpleGraph α}
    {H : SimpleGraph β} (e : G ≃g H) (hG : IsDisjointUnionOfPaths G) :
    IsDisjointUnionOfPaths H := by
  rw [isDisjointUnionOfPaths_iff] at hG ⊢
  refine ⟨fun w c hc => ?_, fun w => ?_⟩
  · exact hG.1 (c.map e.symm.toHom) (hc.map e.symm.injective)
  · have hbij : H.neighborSet w = e '' G.neighborSet (e.symm w) := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      constructor
      · intro hz
        exact ⟨e.symm z, e.symm.map_rel_iff.mpr hz, e.apply_symm_apply z⟩
      · rintro ⟨a, ha, rfl⟩
        have h := e.map_rel_iff.mpr ha
        rwa [e.apply_symm_apply] at h
    rw [hbij, e.injective.encard_image]
    exact hG.2 (e.symm w)

/-- Both snapshots of `mucToTRec G` are disjoint unions of paths. -/
theorem mucToTRec_isAlwaysDisjointUnionOfPaths (G : Cslib.Complexity.Graph) :
    (mucToTRec G).toTemporalGraph.IsAlwaysDisjointUnionOfPaths := by
  rw [TemporalGraph.isAlwaysDisjointUnionOfPaths_iff]
  intro t
  have ht : t.1 < 2 := by simpa [mucToTRec] using t.isLt
  have hcases : t.1 = 0 ∨ t.1 = 1 := by omega
  rcases hcases with h0 | h1
  · have ht0 : t = ⟨0, by simp [mucToTRec]⟩ := Fin.ext h0
    rw [ht0]
    exact isDisjointUnionOfPaths_of_iso (mucSnap0Iso G)
      (gadgetSnap0_isDisjointUnionOfPaths G.induced)
  · have ht1 : t = ⟨1, by simp [mucToTRec]⟩ := Fin.ext h1
    rw [ht1]
    exact isDisjointUnionOfPaths_of_iso (mucSnap1Iso G)
      (isDisjointUnionOfPaths_of_maxDegree_le_one
        (gadgetSnap1_maxDegree_le_one G.induced (listEnum G)))

/-- Cost-preserving correspondence between temporal `2`-colourings of `mucToTRec G` and
`mucGadget G.induced (listEnum G)`. -/
private theorem mucToTRec_cost_equiv (G : Cslib.Complexity.Graph)
    (Ψ : TemporalColoring (mucToTRec G).toTemporalGraph Bool) :
    ∃ Ψ' : TemporalColoring (mucGadget G.induced (listEnum G)) Bool,
      Ψ'.cost = Ψ.cost ∧
      (∀ x : GadgetVertex G.induced,
        Ψ'.color 0 x = Ψ.color ⟨0, by simp [mucToTRec]⟩ (mucVertexEquiv G x)) ∧
      (∀ x : GadgetVertex G.induced,
        Ψ'.color 1 x = Ψ.color ⟨1, by simp [mucToTRec]⟩ (mucVertexEquiv G x)) := by
  let c0 : (gadgetSnap0 G.induced).Coloring Bool :=
    SimpleGraph.Coloring.mk
      (fun x => Ψ.color ⟨0, by simp [mucToTRec]⟩ (mucVertexEquiv G x))
      fun {x y} hxy => (Ψ.color ⟨0, by simp [mucToTRec]⟩).valid
        ((mucSnap0Iso G).map_rel_iff.mpr hxy)
  let c1 : (gadgetSnap1 G.induced (listEnum G)).Coloring Bool :=
    SimpleGraph.Coloring.mk
      (fun x => Ψ.color ⟨1, by simp [mucToTRec]⟩ (mucVertexEquiv G x))
      fun {x y} hxy => (Ψ.color ⟨1, by simp [mucToTRec]⟩).valid
        ((mucSnap1Iso G).map_rel_iff.mpr hxy)
  let Ψ' : TemporalColoring (mucGadget G.induced (listEnum G)) Bool :=
    ⟨fun t => match t with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1⟩
  refine ⟨Ψ', ?_, fun _ => rfl, fun _ => rfl⟩
  rw [TemporalColoring.cost_two, TemporalColoring.cost_eq_seqCost, seqCost_eq_sum]
  have hT : (mucToTRec G).snapshots.length = 2 := by simp [mucToTRec]
  have hsum : (∑ t : Fin ((mucToTRec G).snapshots.length - 1),
      hammingDist (fun w => Ψ.color ⟨t.1, by omega⟩ w)
        (fun w => Ψ.color ⟨t.1 + 1, by omega⟩ w)) =
      hammingDist (fun w => Ψ.color ⟨0, by simp [mucToTRec]⟩ w)
        (fun w => Ψ.color ⟨1, by simp [mucToTRec]⟩ w) := by
    have hcard : (mucToTRec G).snapshots.length - 1 = 1 := by omega
    let g : Fin 1 → ℕ := fun _ =>
      hammingDist (fun w => Ψ.color ⟨0, by simp [mucToTRec]⟩ w)
        (fun w => Ψ.color ⟨1, by simp [mucToTRec]⟩ w)
    have heq := Fintype.sum_equiv (finCongr hcard)
      (fun t : Fin ((mucToTRec G).snapshots.length - 1) =>
        hammingDist (fun w => Ψ.color ⟨t.1, by omega⟩ w)
          (fun w => Ψ.color ⟨t.1 + 1, by omega⟩ w)) g fun i => by
      have hi : i.1 = 0 := by omega
      have hi0 : (⟨i.1, by omega⟩ : Fin (mucToTRec G).snapshots.length) =
          ⟨0, by simp [mucToTRec]⟩ := Fin.ext hi
      have hi1 : (⟨i.1 + 1, by omega⟩ : Fin (mucToTRec G).snapshots.length) =
          ⟨1, by simp [mucToTRec]⟩ := Fin.ext (show i.1 + 1 = 1 by omega)
      dsimp only [g]
      rw [hi0, hi1]
    exact heq.trans (by simp [g])
  rw [hsum, hammingDist, hammingDist]
  refine Finset.card_bij (fun x _ => mucVertexEquiv G x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2⟩
  · intro x _ y _ hxy
    exact (mucVertexEquiv G).injective hxy
  · intro w hw
    rw [Finset.mem_filter] at hw
    refine ⟨(mucVertexEquiv G).symm w, ?_, (mucVertexEquiv G).apply_symm_apply w⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change Ψ.color ⟨0, by simp [mucToTRec]⟩ (mucVertexEquiv G ((mucVertexEquiv G).symm w)) ≠
      Ψ.color ⟨1, by simp [mucToTRec]⟩ (mucVertexEquiv G ((mucVertexEquiv G).symm w))
    rw [(mucVertexEquiv G).apply_symm_apply]
    exact hw.2

private theorem mucToTRec_cost_equiv_rev (G : Cslib.Complexity.Graph)
    (Ψ' : TemporalColoring (mucGadget G.induced (listEnum G)) Bool) :
    ∃ Ψ : TemporalColoring (mucToTRec G).toTemporalGraph Bool, Ψ.cost = Ψ'.cost := by
  let c0 : ((mucToTRec G).toTemporalGraph.snapshot ⟨0, by simp [mucToTRec]⟩).Coloring Bool :=
    SimpleGraph.Coloring.mk
      (fun w => Ψ'.color 0 ((mucVertexEquiv G).symm w))
      fun {x y} hxy => (Ψ'.color 0).valid
        ((mucSnap0Iso G).symm.map_rel_iff.mpr hxy)
  let c1 : ((mucToTRec G).toTemporalGraph.snapshot ⟨1, by simp [mucToTRec]⟩).Coloring Bool :=
    SimpleGraph.Coloring.mk
      (fun w => Ψ'.color 1 ((mucVertexEquiv G).symm w))
      fun {x y} hxy => (Ψ'.color 1).valid
        ((mucSnap1Iso G).symm.map_rel_iff.mpr hxy)
  let Ψ : TemporalColoring (mucToTRec G).toTemporalGraph Bool :=
    ⟨fun t => match t with
      | ⟨0, _⟩ => c0
      | ⟨1, _⟩ => c1⟩
  refine ⟨Ψ, ?_⟩
  obtain ⟨Ψ'', hcost'', h0, h1⟩ := mucToTRec_cost_equiv G Ψ
  rw [← hcost'', TemporalColoring.cost_two, TemporalColoring.cost_two, hammingDist, hammingDist]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h0x : Ψ''.color 0 x = Ψ'.color 0 x := by
    rw [h0 x]
    change Ψ'.color 0 ((mucVertexEquiv G).symm (mucVertexEquiv G x)) = _
    rw [(mucVertexEquiv G).symm_apply_apply]
  have h1x : Ψ''.color 1 x = Ψ'.color 1 x := by
    rw [h1 x]
    change Ψ'.color 1 ((mucVertexEquiv G).symm (mucVertexEquiv G x)) = _
    rw [(mucVertexEquiv G).symm_apply_apply]
  rw [h0x, h1x]

/-- Encoded Lemma 1: `(mucToTRec G, k) ∈ TwoTRecPathsLifetimeTwo ↔ (G, k) ∈ MinUnCut`. -/
theorem mucToTRec_mem_twoTRecPaths_iff (G : Cslib.Complexity.Graph) (k : ℕ) :
    (mucToTRec G, k) ∈ TwoTRecPathsLifetimeTwo ↔ (G, k) ∈ MinUnCut := by
  rw [mem_twoTRecPathsLifetimeTwo_iff, mem_MinUnCut_iff]
  constructor
  · rintro ⟨-, -, Ψ, hcost⟩
    obtain ⟨Ψ', hcost', -, -⟩ := mucToTRec_cost_equiv G Ψ
    exact (lemma_1_gadget_correct G.induced (listEnum G) k).mp ⟨Ψ', hcost'.le.trans hcost⟩
  · intro h
    obtain ⟨Ψ', hcost'⟩ := (lemma_1_gadget_correct G.induced (listEnum G) k).mpr h
    obtain ⟨Ψ, hcost⟩ := mucToTRec_cost_equiv_rev G Ψ'
    exact ⟨by simp [mucToTRec], mucToTRec_isAlwaysDisjointUnionOfPaths G, Ψ, hcost.le.trans hcost'⟩

/-- Exact optimum equality for the encoded gadget `mucToTRec G`. -/
theorem minCost_mucToTRec_eq_minUnCutCost (G : Cslib.Complexity.Graph) :
    (mucToTRec G).toTemporalGraph.minCost Bool = minUnCutCost G.induced := by
  rw [← minCost_mucGadget_eq_minUnCutCost G.induced (listEnum G)]
  refine le_antisymm ?_ ?_
  · obtain ⟨Ψ', hΨ', -⟩ :=
      (mucGadget G.induced (listEnum G)).exists_temporalColoring_cost_eq_minCost
        (TemporalGraph.nonempty_temporalColoring_bool
          (mucGadget_isAlwaysDisjointUnionOfPaths G.induced (listEnum G)).isAlwaysBipartite)
    obtain ⟨Ψ, hcost⟩ := mucToTRec_cost_equiv_rev G Ψ'
    exact (TemporalGraph.minCost_le Ψ).trans (hcost.trans hΨ').le
  · obtain ⟨Ψ, hΨ, -⟩ := (mucToTRec G).toTemporalGraph.exists_temporalColoring_cost_eq_minCost
      (TemporalGraph.nonempty_temporalColoring_bool
        (mucToTRec_isAlwaysDisjointUnionOfPaths G).isAlwaysBipartite)
    obtain ⟨Ψ', hcost', -, -⟩ := mucToTRec_cost_equiv G Ψ
    exact (TemporalGraph.minCost_le Ψ').trans (hcost'.trans hΨ).le

/-- **Theorem 1 (`thm:alw-bip_hardness`, NP-hardness part, `main.tex:227–231`)**: `2-TRec` is
`NP`-hard even when `C = 2`, every snapshot is a disjoint union of paths, and the lifetime is
`2`. -/
theorem theorem_1_twoTRecPaths_npHard :
    NPHard encCTRec TwoTRecPathsLifetimeTwo := by
  refine minUnCut_npHard.trans ⟨fun x => (mucToTRec x.1, x.2), ?_, fun x => ?_⟩
  · exact (computableInPolyTime_mucToTRec.comp (fst encGraph encNat)).prod (snd encGraph encNat)
  · exact (mucToTRec_mem_twoTRecPaths_iff x.1 x.2).symm

/-- **Theorem 1 (`thm:alw-bip_hardness`, `CTRec 2` corollary)**: `2-TRec` is `NP`-hard. -/
theorem theorem_1_CTRec_two_npHard : NPHard encCTRec (CTRec 2) := by
  refine minUnCut_npHard.trans ⟨fun x => (mucToTRec x.1, x.2), ?_, fun x => ?_⟩
  · exact (computableInPolyTime_mucToTRec.comp (fst encGraph encNat)).prod (snd encGraph encNat)
  · rw [mem_CTRec_two_iff, ← mucToTRec_mem_twoTRecPaths_iff x.1 x.2,
      mem_twoTRecPathsLifetimeTwo_iff]
    exact ⟨fun ⟨_, _, h⟩ => h,
      fun h => ⟨by simp [mucToTRec], mucToTRec_isAlwaysDisjointUnionOfPaths x.1, h⟩⟩

/-- **Theorem 1 (`thm:alw-bip_hardness`, approximation-preserving reduction, `main.tex:229`)**:
`MinUnCut` reduces to lifetime-`2` path-disjoint `2-TRec` with exact (`1`-factor) approximation
preservation (`Cslib.Complexity.ApproxPreservingReducible`). -/
theorem theorem_1_approxPreservingReducible :
    ApproxPreservingReducible minUnCutProblem minTwoTRecPathsProblem
      encGraph encTemporalGraph (encList encNat) (encList (encList encNat)) (fun _ ρ => ρ) := by
  refine ⟨mucToTRec, liftTRecToMinUnCut, computableInPolyTime_mucToTRec,
    computableInPolyTime_liftTRecToMinUnCut,
    fun G _ => ⟨by simp [mucToTRec], mucToTRec_isAlwaysDisjointUnionOfPaths G⟩,
    fun _ _ _ _ => trivial,
    fun G ρ S _ hS hcost => ?_⟩
  rw [minTwoTRecPathsProblem_cost, minTwoTRecPathsProblem_opt] at hcost
  rw [minUnCutProblem_cost, minUnCutProblem_opt]
  rw [minCost_mucToTRec_eq_minUnCutCost G] at hcost
  obtain ⟨Ψ', hcost', h0, -⟩ := mucToTRec_cost_equiv G hS.toTemporalColoring
  have hle : monoEdgeCount G.induced (fun u => decide (u.1 ∈ liftTRecToMinUnCut G S)) ≤
      (mucToTRec G).twoColoringListCost S := by
    have hmain := monoEdgeCount_le_cost_of_mucGadget G.induced (listEnum G) Ψ'
    rw [hcost', hS.cost_toTemporalColoring] at hmain
    refine le_trans (le_of_eq ?_) hmain
    refine monoEdgeCount_congr_adj G.induced fun u v huv => ?_
    have hdu : 0 < G.induced.degree u := by
      rw [← G.induced.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.induced.mem_neighborFinset u v).mpr huv⟩
    have hdv : 0 < G.induced.degree v := by
      rw [← G.induced.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.induced.mem_neighborFinset v u).mpr huv.symm⟩
    have heq_u : decide (u.1 ∈ liftTRecToMinUnCut G S) =
        Ψ'.color 0 ⟨u, ⟨0, by omega⟩⟩ := by
      rw [h0 ⟨u, ⟨0, by omega⟩⟩, hS.toTemporalColoring_color]
      simp [liftTRecToMinUnCut, Cslib.Complexity.Graph.mem_distinctVertices, u.2,
        mucVertexEquiv_val]
    have heq_v : decide (v.1 ∈ liftTRecToMinUnCut G S) =
        Ψ'.color 0 ⟨v, ⟨0, by omega⟩⟩ := by
      rw [h0 ⟨v, ⟨0, by omega⟩⟩, hS.toTemporalColoring_color]
      simp [liftTRecToMinUnCut, Cslib.Complexity.Graph.mem_distinctVertices, v.2,
        mucVertexEquiv_val]
    simp [hdu, hdv, heq_u, heq_v]
  exact le_trans (by exact_mod_cast hle) hcost

/-- **Theorem 1 (`thm:alw-bip_hardness`, constant-factor inapproximability transfer)**: any
polynomial-time `c`-approximation algorithm for lifetime-`2` path-disjoint `2-TRec` yields a
polynomial-time `c`-approximation algorithm for `MinUnCut`. -/
theorem theorem_1_constApprox_transfer {A : EncodedTemporalGraph → List (List ℕ)} {c : ℝ}
    (hA : ComputableInPolyTime A encTemporalGraph (encList (encList encNat)))
    (happrox : minTwoTRecPathsProblem.IsApprox (fun _ => c) A) :
    ∃ A' : Cslib.Complexity.Graph → List ℕ,
      ComputableInPolyTime A' encGraph (encList encNat) ∧
        minUnCutProblem.IsApprox (fun _ => c) A' :=
  theorem_1_approxPreservingReducible.comp_isApprox hA happrox

end Papers.arxiv_2511_20338
