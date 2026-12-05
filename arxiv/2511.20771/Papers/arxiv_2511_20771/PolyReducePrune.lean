module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.PolyReduceInSplit

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Excess-Leaf Pruning Stage for Theorem 1 (`thm:stc`)

This module implements Stage 3 of the polynomial-time reduction for
**Theorem 1 (`thm:stc`, `main.tex:1092-1097`)** on `Cslib.Complexity.Graph`:

* `contractVertGraph`, `delVertGraph`: executable tree-extension contraction and vertex deletion.
* `pruneReachPair`: Rule A reachability filtering to ancestors of `L(T)` and corresponding tree
  extension contractions.
* `pruneBCPair`, `pruneAllPair`: iterative Rules B and C pruning (`(1, 1)` suppression and
  out-degree-1 root deletion) proved `ComputableInPolyTime`, yielding a binary network `N'` with
  `L(N') = L(T)`, tree extension `Γ'` with `sw_{N'}(Γ') ≤ sw_N(Γ)`, and
  `SoftlyDisplays N' T ↔ SoftlyDisplays N T`.
-/

public section

namespace Papers.arxiv_2511_20771

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FinDigraph

/-! ### Elementary Executable Graph Operations (Contraction and Deletion) -/

/-- Contract vertex `v` into its first in-neighbor in `Γ` (matching `contractVert`). -/
def contractVertGraph (Γ : Graph) (v : ℕ) : Graph :=
  let p := (inNeighborsList Γ v).headD 0
  { vertices := Γ.distinctVertices.filter fun x => !(x == v)
    edges := ((distinctArcs Γ).filter fun e => !(e.1 == v) && !(e.2 == v)) ++
      ((outNeighborsList Γ v).map fun c => (p, c)) }

/-- Delete vertex `v` and all incident arcs from `G` (matching `FinDigraph.deleteVert`). -/
def delVertGraph (G : Graph) (v : ℕ) : Graph :=
  { vertices := G.distinctVertices.filter fun x => !(x == v)
    edges := (distinctArcs G).filter fun e => !(e.1 == v) && !(e.2 == v) }

private theorem computableInPolyTime_contractVertGraph :
    ComputableInPolyTime (fun p : Graph × ℕ => contractVertGraph p.1 p.2)
      (encPair encGraph encNat) encGraph := by
  unfold contractVertGraph
  let encP := encPair encGraph encNat
  let encArc := encPair encNat encNat
  have hΓ : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encP encGraph := fst _ _
  have hv : ComputableInPolyTime (fun p : Graph × ℕ => p.2) encP encNat := snd _ _
  have hp := listHeadDWithInput computableInPolyTime_inNeighborsList (const 0)
  have hverts : ComputableInPolyTime (fun p : Graph × ℕ =>
      p.1.distinctVertices.filter fun x => !(x == p.2)) encP (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hΓ)
      (bool_not.comp (beq (snd _ _) (hv.comp (fst _ _))))
  have he1 : ComputableInPolyTime (fun p : Graph × ℕ =>
      (distinctArcs p.1).filter fun e => !(e.1 == p.2) && !(e.2 == p.2)) encP (encList encArc) :=
    filterWithInput (computableInPolyTime_distinctArcs.comp hΓ)
      (bool_and'
        (bool_not.comp (beq ((fst encNat encNat).comp (snd _ _)) (hv.comp (fst _ _))))
        (bool_not.comp (beq ((snd encNat encNat).comp (snd _ _)) (hv.comp (fst _ _)))))
  have he2 : ComputableInPolyTime (fun p : Graph × ℕ =>
      (outNeighborsList p.1 p.2).map fun c => ((inNeighborsList p.1 p.2).headD 0, c))
      encP (encList encArc) :=
    mapWithInput computableInPolyTime_outNeighborsList ((hp.comp (fst _ _)).prod (snd _ _))
  have hedges : ComputableInPolyTime (fun p : Graph × ℕ =>
      ((distinctArcs p.1).filter fun e => !(e.1 == p.2) && !(e.2 == p.2)) ++
        ((outNeighborsList p.1 p.2).map fun c => ((inNeighborsList p.1 p.2).headD 0, c)))
      encP (encList encArc) := by
    simpa only [Function.comp_def] using (listAppend encArc).comp (he1.prod he2)
  exact encGraph_mk_polyTime hverts hedges

private theorem computableInPolyTime_delVertGraph :
    ComputableInPolyTime (fun p : Graph × ℕ => delVertGraph p.1 p.2)
      (encPair encGraph encNat) encGraph := by
  unfold delVertGraph
  let encP := encPair encGraph encNat
  let encArc := encPair encNat encNat
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encP encGraph := fst _ _
  have hv : ComputableInPolyTime (fun p : Graph × ℕ => p.2) encP encNat := snd _ _
  have hverts : ComputableInPolyTime (fun p : Graph × ℕ =>
      p.1.distinctVertices.filter fun x => !(x == p.2)) encP (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hG)
      (bool_not.comp (beq (snd _ _) (hv.comp (fst _ _))))
  have hedges : ComputableInPolyTime (fun p : Graph × ℕ =>
      (distinctArcs p.1).filter fun e => !(e.1 == p.2) && !(e.2 == p.2)) encP (encList encArc) :=
    filterWithInput (computableInPolyTime_distinctArcs.comp hG)
      (bool_and'
        (bool_not.comp (beq ((fst encNat encNat).comp (snd _ _)) (hv.comp (fst _ _))))
        (bool_not.comp (beq ((snd encNat encNat).comp (snd _ _)) (hv.comp (fst _ _)))))
  exact encGraph_mk_polyTime hverts hedges

private theorem length_filter_and_le {α : Type*} (p q : α → Bool) (l : List α) :
    (l.filter fun x => p x && q x).length ≤ (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

private theorem contractVertGraph_bounds {Γ : Graph} {b : ℕ} (v : ℕ)
    (hVb : ∀ u ∈ Γ.vertices, u.size ≤ b) :
    (contractVertGraph Γ v).vertices.length ≤ Γ.vertices.length ∧
    (contractVertGraph Γ v).edges.length ≤ Γ.edges.length ∧
    (∀ u ∈ (contractVertGraph Γ v).vertices, u.size ≤ b) ∧
    (∀ e ∈ (contractVertGraph Γ v).edges, e.1.size ≤ b ∧ e.2.size ≤ b) := by
  have hdv := length_distinctVertices_le Γ
  have hda := length_distinctArcs_le Γ
  have hsplit := length_filter_add_not (fun e : ℕ × ℕ => e.1 == v) (distinctArcs Γ)
  have hle_filt := length_filter_and_le (fun e : ℕ × ℕ => !(e.1 == v))
    (fun e : ℕ × ℕ => !(e.2 == v)) (distinctArcs Γ)
  have hp_sz : ((inNeighborsList Γ v).headD 0).size ≤ b := by
    cases hl : inNeighborsList Γ v with
    | nil => simp
    | cons a _ =>
      have ha := mem_inNeighborsList.mp (hl ▸ List.mem_cons_self)
      exact hVb a (mem_graphToFinDigraph_verts.mp
        ((graphToFinDigraph Γ).fst_mem_verts (mem_inNeighbors.mp ha)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold contractVertGraph; dsimp only
    exact (List.length_filter_le _ _).trans hdv
  · unfold contractVertGraph; dsimp only
    rw [List.length_append, List.length_map]
    have hout : (outNeighborsList Γ v).length =
        ((distinctArcs Γ).filter fun e => e.1 == v).length := by
      simp [outNeighborsList_eq_map, outArcsList_eq_filter]
    omega
  · intro u hu
    unfold contractVertGraph at hu; dsimp only at hu
    exact hVb u (Graph.mem_distinctVertices.mp (List.mem_filter.mp hu).1)
  · intro e he
    unfold contractVertGraph at he; dsimp only at he
    rcases List.mem_append.mp he with h1 | h2
    · have hA := mem_distinctArcs.mp (List.mem_filter.mp h1).1
      exact ⟨hVb e.1 (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph Γ).fst_mem_verts hA)),
        hVb e.2 (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph Γ).snd_mem_verts hA))⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2
      have hA := mem_outNeighbors.mp (mem_outNeighborsList.mp hc)
      exact ⟨hp_sz, hVb c (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph Γ).snd_mem_verts hA))⟩

private theorem delVertGraph_bounds {G : Graph} {b : ℕ} (v : ℕ)
    (hVb : ∀ u ∈ G.vertices, u.size ≤ b) :
    (delVertGraph G v).vertices.length ≤ G.vertices.length ∧
    (delVertGraph G v).edges.length ≤ G.edges.length ∧
    (∀ u ∈ (delVertGraph G v).vertices, u.size ≤ b) ∧
    (∀ e ∈ (delVertGraph G v).edges, e.1.size ≤ b ∧ e.2.size ≤ b) := by
  refine ⟨(List.length_filter_le _ _).trans (length_distinctVertices_le G),
    (List.length_filter_le _ _).trans (length_distinctArcs_le G), ?_, ?_⟩
  · intro u hu; exact hVb u (Graph.mem_distinctVertices.mp (List.mem_filter.mp hu).1)
  · intro e he
    have hA := mem_distinctArcs.mp (List.mem_filter.mp he).1
    exact ⟨hVb e.1 (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph G).fst_mem_verts hA)),
      hVb e.2 (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph G).snd_mem_verts hA))⟩

private theorem contractVertGraph_spec {Γ : Graph}
    (hΓ : (graphToFinDigraph Γ).IsOutTree) {v : ℕ}
    (hv : v ∈ (graphToFinDigraph Γ).verts) (hne : v ≠ (graphToFinDigraph Γ).root hΓ.isRooted) :
    IsValidDigraph (contractVertGraph Γ v) ∧
    graphToFinDigraph (contractVertGraph Γ v) =
      contractVert (graphToFinDigraph Γ) hΓ v hv hne := by
  set G := graphToFinDigraph Γ
  set p := hΓ.parent hv hne
  have hpv : (p, v) ∈ G.arcs := hΓ.parent_arc hv hne
  have hp_eq : (inNeighborsList Γ v).headD 0 = p := by
    have hmem : p ∈ inNeighborsList Γ v := mem_inNeighborsList.mpr (mem_inNeighbors.mpr hpv)
    cases hl : inNeighborsList Γ v with
    | nil => rw [hl] at hmem; simp at hmem
    | cons a _ =>
      have ha : (a, v) ∈ G.arcs :=
        mem_inNeighbors.mp (mem_inNeighborsList.mp (hl ▸ List.mem_cons_self))
      exact hΓ.eq_parent hv hne ha
  have hval : IsValidDigraph (contractVertGraph Γ v) := by
    intro e he
    unfold contractVertGraph at he ⊢; dsimp only at he ⊢
    rw [hp_eq] at he
    simp only [List.mem_append, List.mem_filter, List.mem_map, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne] at he ⊢
    rcases he with ⟨heA, hne1, hne2⟩ | ⟨c, hc, rfl⟩
    · have hA := mem_distinctArcs.mp heA
      exact ⟨⟨Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp (G.fst_mem_verts hA)),
          hne1⟩,
        ⟨Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp (G.snd_mem_verts hA)),
          hne2⟩,
        G.loopless hA⟩
    · have hvc := mem_outNeighbors.mp (mem_outNeighborsList.mp hc)
      refine ⟨⟨Graph.mem_distinctVertices.mpr
          (mem_graphToFinDigraph_verts.mp (G.fst_mem_verts hpv)),
          G.loopless hpv⟩,
        ⟨Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp (G.snd_mem_verts hvc)),
          (G.loopless hvc).symm⟩,
        fun hloop => by
          dsimp only at hloop
          exact hΓ.isDAG.acyclic p
            (Relation.TransGen.head hpv (Relation.TransGen.single (hloop ▸ hvc)))⟩
  refine ⟨hval, FinDigraph.ext ?_ ?_⟩
  · ext z
    rw [mem_graphToFinDigraph_verts, contractVert_verts]
    simp only [contractVertGraph, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
      beq_eq_false_iff_ne, Finset.mem_erase, ← mem_graphToFinDigraph_verts]
    tauto
  · ext e
    rw [mem_graphToFinDigraph_arcs_of_valid hval]
    rw [contractVert_arcs]; unfold contractVertGraph; dsimp only
    rw [hp_eq]
    simp only [List.mem_append, List.mem_filter, List.mem_map, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, mem_distinctArcs, mem_outNeighborsList,
      Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    tauto

private theorem delVertGraph_spec (G : Graph) (v : ℕ) :
    IsValidDigraph (delVertGraph G v) ∧
    graphToFinDigraph (delVertGraph G v) = (graphToFinDigraph G).deleteVert v := by
  have hval : IsValidDigraph (delVertGraph G v) := by
    intro e he
    simp only [delVertGraph, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne] at he ⊢
    have hA := mem_distinctArcs.mp he.1
    exact ⟨⟨Graph.mem_distinctVertices.mpr
        (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph G).fst_mem_verts hA)), he.2.1⟩,
      ⟨Graph.mem_distinctVertices.mpr
        (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph G).snd_mem_verts hA)), he.2.2⟩,
      (graphToFinDigraph G).loopless hA⟩
  refine ⟨hval, FinDigraph.ext ?_ ?_⟩
  · ext z
    rw [mem_graphToFinDigraph_verts]
    simp only [delVertGraph, deleteVert, deleteVerts, List.mem_filter, Graph.mem_distinctVertices,
      Bool.not_eq_true', beq_eq_false_iff_ne, Finset.mem_sdiff, Finset.mem_singleton,
      ← mem_graphToFinDigraph_verts]
  · ext e
    rw [mem_graphToFinDigraph_arcs_of_valid hval]
    simp only [delVertGraph, deleteVert, deleteVerts, List.mem_filter, mem_distinctArcs,
      Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Finset.mem_filter,
      Finset.mem_singleton]

/-! ### Stage 3a: Executable Reachability Filter (Rule A) -/

/-- Stage 3a: restrict `N` to ancestors of `L(T)` and contract removed vertices out of `Γ`. -/
def pruneReachPair (N T Γ : Graph) : Graph × Graph :=
  let R := N.distinctVertices.filter fun v => (leavesList T).any fun ℓ => reachesBool N v ℓ
  let U := N.distinctVertices.filter fun v => !R.contains v
  let N₁ : Graph :=
    { vertices := R
      edges := (distinctArcs N).filter fun e => R.contains e.1 && R.contains e.2 }
  let Γ₁ := U.foldl contractVertGraph Γ
  (N₁, Γ₁)

private theorem computableInPolyTime_pruneReachPair :
    ComputableInPolyTime (fun p : (Graph × Graph) × Graph => pruneReachPair p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encGraph) encGraph) (encPair encGraph encGraph) := by
  unfold pruneReachPair
  let encP := encPair (encPair encGraph encGraph) encGraph
  let encArc := encPair encNat encNat
  have hN : ComputableInPolyTime (fun p : (Graph × Graph) × Graph => p.1.1) encP encGraph :=
    (fst _ _).comp (fst _ _)
  have hT : ComputableInPolyTime (fun p : (Graph × Graph) × Graph => p.1.2) encP encGraph :=
    (snd _ _).comp (fst _ _)
  have hΓ : ComputableInPolyTime (fun p : (Graph × Graph) × Graph => p.2) encP encGraph :=
    snd _ _
  have hR : ComputableInPolyTime (fun p : (Graph × Graph) × Graph =>
      p.1.1.distinctVertices.filter fun v => (leavesList p.1.2).any fun ℓ => reachesBool p.1.1 v ℓ)
      encP (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hN)
      (anyWithInput (computableInPolyTime_leavesList.comp (hT.comp (fst _ _)))
        (computableInPolyTime_reachesBool_comp
          (hN.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) (snd _ _)))
  have hU : ComputableInPolyTime (fun p : (Graph × Graph) × Graph =>
      p.1.1.distinctVertices.filter fun v =>
        !(p.1.1.distinctVertices.filter fun w =>
          (leavesList p.1.2).any fun ℓ => reachesBool p.1.1 w ℓ).contains v)
      encP (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hN)
      (bool_not.comp (contains (hR.comp (fst _ _)) (snd _ _)))
  have hN₁_e : ComputableInPolyTime (fun p : (Graph × Graph) × Graph =>
      (distinctArcs p.1.1).filter fun e =>
        (p.1.1.distinctVertices.filter fun w =>
          (leavesList p.1.2).any fun ℓ => reachesBool p.1.1 w ℓ).contains e.1 &&
        (p.1.1.distinctVertices.filter fun w =>
          (leavesList p.1.2).any fun ℓ => reachesBool p.1.1 w ℓ).contains e.2)
      encP (encList encArc) :=
    filterWithInput (computableInPolyTime_distinctArcs.comp hN)
      (bool_and'
        (contains (hR.comp (fst _ _)) ((fst encNat encNat).comp (snd _ _)))
        (contains (hR.comp (fst _ _)) ((snd encNat encNat).comp (snd _ _))))
  have hN₁ := encGraph_mk_polyTime hR hN₁_e
  let B : (Graph × Graph) × Graph → ℕ := fun p =>
    let L := (encP p).length
    L * (4 * L + 2) + 1 + L * (6 * L + 3)
  have hB : PolyBounded (fun p => (encP p).length) B := by
    have hP : Cslib.PolynomiallyBounded fun L : ℕ => L * (4 * L + 2) + 1 + L * (6 * L + 3) := by
      fun_prop
    obtain ⟨C, D, hCD⟩ := Cslib.polynomiallyBounded_iff_le.mp hP
    exact PolyBounded.of_forall_le C D fun p => hCD (encP p).length
  have hΓ₁ : ComputableInPolyTime (fun p : (Graph × Graph) × Graph =>
      (p.1.1.distinctVertices.filter fun v =>
        !(p.1.1.distinctVertices.filter fun w =>
          (leavesList p.1.2).any fun ℓ => reachesBool p.1.1 w ℓ).contains v).foldl
        contractVertGraph p.2) encP encGraph := by
    refine foldl' (encA := encNat) (encB := encGraph) (encL := encList encNat)
      hU hΓ computableInPolyTime_contractVertGraph hB ?_
    intro ⟨⟨N, T⟩, Γ⟩ i _
    dsimp only [B]
    set L := (encP ((N, T), Γ)).length
    have hLΓ : (encGraph Γ).length ≤ L := by simp only [L, encP, length_encPair]; omega
    have hΓ_len := Graph.length_vertices_add_length_edges_le_encGraph Γ
    have hinv : ∀ (l : List ℕ),
        (l.foldl contractVertGraph Γ).vertices.length ≤ Γ.vertices.length ∧
        (l.foldl contractVertGraph Γ).edges.length ≤ Γ.edges.length ∧
        (∀ u ∈ (l.foldl contractVertGraph Γ).vertices, u.size ≤ (encGraph Γ).length) ∧
        (∀ e ∈ (l.foldl contractVertGraph Γ).edges,
          e.1.size ≤ (encGraph Γ).length ∧ e.2.size ≤ (encGraph Γ).length) := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        exact ⟨le_rfl, le_rfl, fun _ h => vert_size_le_encGraph h,
          fun _ h => edge_size_le_encGraph h⟩
      | append_singleton l a ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hb := contractVertGraph_bounds a ih.2.2.1
        exact ⟨hb.1.trans ih.1, hb.2.1.trans ih.2.1, hb.2.2.1, hb.2.2.2⟩
    obtain ⟨hv, he, hvb, heb⟩ := hinv _
    exact length_encGraph_le (Vmax := L) (Emax := L) (b := L) (by omega) (by omega)
      (fun u hu => (hvb u hu).trans hLΓ) (fun e he => ⟨(heb e he).1.trans hLΓ,
        (heb e he).2.trans hLΓ⟩)
  exact hN₁.prod hΓ₁

/-! ### Stage 3b: Executable Rules B and C Loop -/

/-- One step of Rules B (suppress `(1, 1)` vertex) and C (delete out-degree-1 root). -/
def pruneBCStep (st : Graph × Graph) : Graph × Graph :=
  let N := st.1
  let Γ := st.2
  Option.elim
    (N.distinctVertices.find? fun v =>
      (inNeighborsList N v).length == 1 && (outNeighborsList N v).length == 1)
    (let r := rootList N
     if (outNeighborsList N r).length == 1 then
       (delVertGraph N r, delVertGraph Γ r)
     else (N, Γ))
    fun v =>
      let p := (inNeighborsList N v).headD 0
      let q := (outNeighborsList N v).headD 0
      let N' : Graph :=
        { vertices := N.distinctVertices.filter fun x => !(x == v)
          edges := (p, q) :: ((distinctArcs N).filter fun e => !(e.1 == v) && !(e.2 == v)) }
      let Γ' := contractVertGraph Γ v
      (N', Γ')

/-- Stage 3b: exhaustively apply Rules B and C in polynomial time. -/
def pruneBCPair (N Γ : Graph) : Graph × Graph :=
  pruneBCStep^[N.distinctVertices.length] (N, Γ)

/-- Complete Stage 3: excess-leaf pruning on `(N, T, Γ)` in polynomial time. -/
def pruneAllPair (N T Γ : Graph) : Graph × Graph :=
  let p := pruneReachPair N T Γ
  pruneBCPair p.1 p.2

private theorem computableInPolyTime_pruneBCStep :
    ComputableInPolyTime pruneBCStep (encPair encGraph encGraph) (encPair encGraph encGraph) := by
  unfold pruneBCStep
  let encSt := encPair encGraph encGraph
  let encR := encPair encSt encNat
  let encArc := encPair encNat encNat
  have hN : ComputableInPolyTime (fun p : Graph × Graph => p.1) encSt encGraph := fst _ _
  have hΓ : ComputableInPolyTime (fun p : Graph × Graph => p.2) encSt encGraph := snd _ _
  have hfind : ComputableInPolyTime (fun p : Graph × Graph =>
      p.1.distinctVertices.find? fun v =>
        (inNeighborsList p.1 v).length == 1 && (outNeighborsList p.1 v).length == 1)
      encSt (encOption encNat) :=
    findWithInput (Graph.computableInPolyTime_distinctVertices.comp hN)
      (bool_and'
        (unary_beq ((length_list encNat).comp
          (computableInPolyTime_inNeighborsList_comp (hN.comp (fst _ _)) (snd _ _))) (const 1))
        (unary_beq ((length_list encNat).comp
          (computableInPolyTime_outNeighborsList_comp (hN.comp (fst _ _)) (snd _ _))) (const 1)))
  have hr : ComputableInPolyTime (fun p : Graph × Graph => rootList p.1) encSt encNat :=
    computableInPolyTime_rootList.comp hN
  have hdelN : ComputableInPolyTime (fun p : Graph × Graph => delVertGraph p.1 (rootList p.1))
      encSt encGraph := by
    simpa only [Function.comp_def] using computableInPolyTime_delVertGraph.comp (hN.prod hr)
  have hdelΓ : ComputableInPolyTime (fun p : Graph × Graph => delVertGraph p.2 (rootList p.1))
      encSt encGraph := by
    simpa only [Function.comp_def] using computableInPolyTime_delVertGraph.comp (hΓ.prod hr)
  have hnone := (unary_beq ((length_list encNat).comp
      (computableInPolyTime_outNeighborsList_comp hN hr)) (const 1)).ite
    (hdelN.prod hdelΓ) (hN.prod hΓ)
  have hsome : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ =>
      let N := q.1.1
      let Γ := q.1.2
      let v := q.2
      let p := (inNeighborsList N v).headD 0
      let qv := (outNeighborsList N v).headD 0
      let N' : Graph :=
        { vertices := N.distinctVertices.filter fun x => !(x == v)
          edges := (p, qv) :: ((distinctArcs N).filter fun e => !(e.1 == v) && !(e.2 == v)) }
      (N', contractVertGraph Γ v)) encR encSt := by
    have hNq : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => q.1.1) encR encGraph :=
      hN.comp (fst encSt encNat)
    have hΓq : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => q.1.2) encR encGraph :=
      hΓ.comp (fst encSt encNat)
    have hvq : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => q.2) encR encNat := snd _ _
    have hp := listHeadDWithInput (computableInPolyTime_inNeighborsList_comp hNq hvq) (const 0)
    have hqv := listHeadDWithInput (computableInPolyTime_outNeighborsList_comp hNq hvq) (const 0)
    have hNv : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ =>
        q.1.1.distinctVertices.filter fun x => !(x == q.2)) encR (encList encNat) :=
      filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hNq)
        (bool_not.comp (beq (snd _ _) (hvq.comp (fst _ _))))
    have hNf : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ =>
        (distinctArcs q.1.1).filter fun e => !(e.1 == q.2) && !(e.2 == q.2)) encR (encList encArc)
          :=
      filterWithInput (computableInPolyTime_distinctArcs.comp hNq)
        (bool_and'
          (bool_not.comp (beq ((fst encNat encNat).comp (snd _ _)) (hvq.comp (fst _ _))))
          (bool_not.comp (beq ((snd encNat encNat).comp (snd _ _)) (hvq.comp (fst _ _)))))
    have hNe : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ =>
        ((inNeighborsList q.1.1 q.2).headD 0, (outNeighborsList q.1.1 q.2).headD 0) ::
          ((distinctArcs q.1.1).filter fun e => !(e.1 == q.2) && !(e.2 == q.2)))
        encR (encList encArc) := by
      simpa only [Function.comp_def] using (cons encArc).comp ((hp.prod hqv).prod hNf)
    have hΓ' : ComputableInPolyTime (fun q : (Graph × Graph) × ℕ => contractVertGraph q.1.2 q.2)
        encR encGraph := by
      simpa only [Function.comp_def] using
        computableInPolyTime_contractVertGraph.comp (hΓq.prod hvq)
    exact (encGraph_mk_polyTime hNv hNe).prod hΓ'
  exact optionElimWithInput hfind hnone hsome

private theorem pruneBCStep_bounds {N Γ : Graph} {b : ℕ}
    (hNvb : ∀ u ∈ N.vertices, u.size ≤ b) (hΓvb : ∀ u ∈ Γ.vertices, u.size ≤ b)
    (hNeb : ∀ e ∈ N.edges, e.1.size ≤ b ∧ e.2.size ≤ b)
    (hΓeb : ∀ e ∈ Γ.edges, e.1.size ≤ b ∧ e.2.size ≤ b) :
    let st' := pruneBCStep (N, Γ)
    st'.1.vertices.length ≤ N.vertices.length ∧
    st'.1.edges.length ≤ N.edges.length ∧
    st'.2.vertices.length ≤ Γ.vertices.length ∧
    st'.2.edges.length ≤ Γ.edges.length ∧
    (∀ u ∈ st'.1.vertices, u.size ≤ b) ∧
    (∀ e ∈ st'.1.edges, e.1.size ≤ b ∧ e.2.size ≤ b) ∧
    (∀ u ∈ st'.2.vertices, u.size ≤ b) ∧
    (∀ e ∈ st'.2.edges, e.1.size ≤ b ∧ e.2.size ≤ b) := by
  dsimp only [pruneBCStep]
  cases hf : N.distinctVertices.find? fun v =>
      (inNeighborsList N v).length == 1 && (outNeighborsList N v).length == 1 with
  | none =>
    simp only [Option.elim_none]
    split_ifs
    · have h1 := delVertGraph_bounds (rootList N) hNvb
      have h2 := delVertGraph_bounds (rootList N) hΓvb
      exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, hNvb, hNeb, hΓvb, hΓeb⟩
  | some v =>
    simp only [Option.elim_some]
    have hcond := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hΓb := contractVertGraph_bounds v hΓvb
    have hsplit := length_filter_add_not (fun e : ℕ × ℕ => e.1 == v) (distinctArcs N)
    have hle_f := length_filter_and_le (fun e : ℕ × ℕ => !(e.1 == v))
      (fun e : ℕ × ℕ => !(e.2 == v)) (distinctArcs N)
    have hout1 : ((distinctArcs N).filter fun e => e.1 == v).length = 1 := by
      have hlen : (outNeighborsList N v).length =
          ((distinctArcs N).filter fun e => e.1 == v).length := by
        simp [outNeighborsList_eq_map, outArcsList_eq_filter]
      omega
    have hda := length_distinctArcs_le N
    have hp_sz : ((inNeighborsList N v).headD 0).size ≤ b := by
      cases hl : inNeighborsList N v with
      | nil => simp
      | cons a _ =>
        exact hNvb a (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph N).fst_mem_verts
          (mem_inNeighbors.mp (mem_inNeighborsList.mp (hl ▸ List.mem_cons_self)))))
    have hq_sz : ((outNeighborsList N v).headD 0).size ≤ b := by
      cases hl : outNeighborsList N v with
      | nil => simp
      | cons a _ =>
        exact hNvb a (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph N).snd_mem_verts
          (mem_outNeighbors.mp (mem_outNeighborsList.mp (hl ▸ List.mem_cons_self)))))
    refine ⟨(List.length_filter_le _ _).trans (length_distinctVertices_le N),
      by simp only [List.length_cons]; omega, hΓb.1, hΓb.2.1, ?_, ?_, hΓb.2.2.1, hΓb.2.2.2⟩
    · intro u hu; exact hNvb u (Graph.mem_distinctVertices.mp (List.mem_filter.mp hu).1)
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨hp_sz, hq_sz⟩
      · have hA := mem_distinctArcs.mp (List.mem_filter.mp h1).1
        exact ⟨hNvb e.1 (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph N).fst_mem_verts hA)),
          hNvb e.2 (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph N).snd_mem_verts hA))⟩

private theorem computableInPolyTime_pruneBCPair :
    ComputableInPolyTime (fun p : Graph × Graph => pruneBCPair p.1 p.2)
      (encPair encGraph encGraph) (encPair encGraph encGraph) := by
  unfold pruneBCPair
  let encP := encPair encGraph encGraph
  have hcnt : ComputableInPolyTime (fun p : Graph × Graph => p.1.distinctVertices.length)
      encP encUnary := (length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
  let B : Graph × Graph → ℕ := fun p =>
    let L := (encP p).length
    3 * (L * (4 * L + 2) + 1 + L * (6 * L + 3)) + 1
  have hB : PolyBounded (fun p => (encP p).length) B := by
    have hP : Cslib.PolynomiallyBounded fun L : ℕ =>
        3 * (L * (4 * L + 2) + 1 + L * (6 * L + 3)) + 1 := by fun_prop
    obtain ⟨C, D, hCD⟩ := Cslib.polynomiallyBounded_iff_le.mp hP
    exact PolyBounded.of_forall_le C D fun p => hCD (encP p).length
  have hiter := iterate (encIn := encP) (encState := encP)
    (count := fun p : Graph × Graph => p.1.distinctVertices.length)
    (init := id) (step := pruneBCStep) hcnt id' computableInPolyTime_pruneBCStep hB
    (fun ⟨N, Γ⟩ i _ => by
      dsimp only [encP, id_eq]
      rw [length_encPair]
      set L := (encP (N, Γ)).length
      have hLN : (encGraph N).length ≤ L := by simp only [L, encP, length_encPair]; omega
      have hLΓ : (encGraph Γ).length ≤ L := by simp only [L, encP, length_encPair]; omega
      have hN_len := Graph.length_vertices_add_length_edges_le_encGraph N
      have hΓ_len := Graph.length_vertices_add_length_edges_le_encGraph Γ
      have hinv : ∀ k,
          let st := pruneBCStep^[k] (N, Γ)
          st.1.vertices.length ≤ N.vertices.length ∧
          st.1.edges.length ≤ N.edges.length ∧
          st.2.vertices.length ≤ Γ.vertices.length ∧
          st.2.edges.length ≤ Γ.edges.length ∧
          (∀ u ∈ st.1.vertices, u.size ≤ L) ∧
          (∀ e ∈ st.1.edges, e.1.size ≤ L ∧ e.2.size ≤ L) ∧
          (∀ u ∈ st.2.vertices, u.size ≤ L) ∧
          (∀ e ∈ st.2.edges, e.1.size ≤ L ∧ e.2.size ≤ L) := by
        intro k
        induction k with
        | zero =>
          exact ⟨le_rfl, le_rfl, le_rfl, le_rfl,
            fun _ h => (vert_size_le_encGraph h).trans hLN,
            fun _ h => ⟨(edge_size_le_encGraph h).1.trans hLN,
              (edge_size_le_encGraph h).2.trans hLN⟩,
            fun _ h => (vert_size_le_encGraph h).trans hLΓ,
            fun _ h => ⟨(edge_size_le_encGraph h).1.trans hLΓ,
              (edge_size_le_encGraph h).2.trans hLΓ⟩⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have hb := pruneBCStep_bounds ih.2.2.2.2.1 ih.2.2.2.2.2.2.1
            ih.2.2.2.2.2.1 ih.2.2.2.2.2.2.2
          exact ⟨hb.1.trans ih.1, hb.2.1.trans ih.2.1, hb.2.2.1.trans ih.2.2.1,
            hb.2.2.2.1.trans ih.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
            hb.2.2.2.2.2.2.2⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv i
      have hG1 : (encGraph (pruneBCStep^[i] (N, Γ)).1).length ≤
          L * (4 * L + 2) + 1 + L * (6 * L + 3) :=
        length_encGraph_le (Vmax := L) (Emax := L) (b := L) (by omega) (by omega) h5 h6
      have hG2 : (encGraph (pruneBCStep^[i] (N, Γ)).2).length ≤
          L * (4 * L + 2) + 1 + L * (6 * L + 3) :=
        length_encGraph_le (Vmax := L) (Emax := L) (b := L) (by omega) (by omega) h7 h8
      change 2 * (encGraph (pruneBCStep^[i] (N, Γ)).1).length + 1 +
          (encGraph (pruneBCStep^[i] (N, Γ)).2).length ≤
        3 * (L * (4 * L + 2) + 1 + L * (6 * L + 3)) + 1
      omega)
  simpa only [id_eq] using hiter

theorem computableInPolyTime_pruneAllPair :
    ComputableInPolyTime (fun p : (Graph × Graph) × Graph => pruneAllPair p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encGraph) encGraph) (encPair encGraph encGraph) := by
  unfold pruneAllPair
  simpa only [Function.comp_def] using
    computableInPolyTime_pruneBCPair.comp computableInPolyTime_pruneReachPair

/-! ### Mathematical Correctness of Stage 3 (`pruneAllPair_spec`) -/

private structure PruneInvList (D : FinDigraph ℕ) (L : Finset ℕ) : Prop where
  isDAG : D.IsDAG
  isRooted : D.IsRooted
  leaves_eq : D.leaves = L
  maxInDeg_le : D.maxInDeg ≤ 2
  maxOutDeg_le : D.maxOutDeg ≤ 2
  leaf_inDeg : ∀ ℓ ∈ L, D.inDeg ℓ = 1
  nonroot_deg : ∀ v ∈ D.verts, v ≠ D.root isRooted → v ∉ L →
    (D.inDeg v = 1 ∧ 1 ≤ D.outDeg v) ∨ (D.inDeg v = 2 ∧ D.outDeg v = 1)

private theorem pruneBCStep_preserves {L : Finset ℕ} (hL2 : 2 ≤ L.card) {N Γ : Graph}
    (hNv : IsValidDigraph N) (hΓv : IsValidDigraph Γ)
    (hInv : PruneInvList (graphToFinDigraph N) L)
    (hTE : IsTreeExtension (graphToFinDigraph N) (graphToFinDigraph Γ)) :
    let st' := pruneBCStep (N, Γ)
    let D := graphToFinDigraph N
    let D' := graphToFinDigraph st'.1
    let G' := graphToFinDigraph st'.2
    IsValidDigraph st'.1 ∧ IsValidDigraph st'.2 ∧
    PruneInvList D' L ∧ IsTreeExtension D' G' ∧
    scanwidthOf D' G' ≤ scanwidthOf D (graphToFinDigraph Γ) ∧
    (∀ T' : FinDigraph ℕ, T'.IsTree → (FirmlyDisplays D' T' ↔ FirmlyDisplays D T')) ∧
    (D'.verts.card < D.verts.card ∨ (D'.IsNetwork ∧ D'.IsBinary ∧ st' = (N, Γ))) := by
  set D := graphToFinDigraph N
  set G := graphToFinDigraph Γ
  dsimp only [pruneBCStep]
  cases hf : N.distinctVertices.find? fun v =>
      (inNeighborsList N v).length == 1 && (outNeighborsList N v).length == 1 with
  | some v =>
    simp only [Option.elim_some]
    have hvN : v ∈ D.verts :=
      mem_graphToFinDigraph_verts.mpr (Graph.mem_distinctVertices.mp (List.mem_of_find?_eq_some hf))
    have hdeg := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, length_inNeighborsList,
      length_outNeighborsList] at hdeg
    obtain ⟨hvin1, hvout1⟩ := hdeg
    change D.inDeg v = 1 at hvin1
    change D.outDeg v = 1 at hvout1
    obtain ⟨p, hp_in⟩ := Finset.card_eq_one.mp hvin1
    obtain ⟨q, hq_out⟩ := Finset.card_eq_one.mp hvout1
    have hpv : (p, v) ∈ D.arcs := mem_inNeighbors.mp (hp_in ▸ Finset.mem_singleton_self _)
    have hvq : (v, q) ∈ D.arcs := mem_outNeighbors.mp (hq_out ▸ Finset.mem_singleton_self _)
    have hpq : p ≠ q := fun h => hInv.isDAG.acyclic p
      (Relation.TransGen.head hpv (Relation.TransGen.single (h ▸ hvq)))
    have hp_eq : (inNeighborsList N v).headD 0 = p := by
      have hm : p ∈ inNeighborsList N v := mem_inNeighborsList.mpr (mem_inNeighbors.mpr hpv)
      cases hl : inNeighborsList N v with
      | nil => rw [hl] at hm; simp at hm
      | cons a _ =>
        have ha := mem_inNeighborsList.mp (hl ▸ List.mem_cons_self)
        exact Finset.mem_singleton.mp (hp_in ▸ ha)
    have hq_eq : (outNeighborsList N v).headD 0 = q := by
      have hm : q ∈ outNeighborsList N v := mem_outNeighborsList.mpr (mem_outNeighbors.mpr hvq)
      cases hl : outNeighborsList N v with
      | nil => rw [hl] at hm; simp at hm
      | cons a _ =>
        have ha := mem_outNeighborsList.mp (hl ▸ List.mem_cons_self)
        exact Finset.mem_singleton.mp (hq_out ▸ ha)
    have hv_ne_r : v ≠ D.root hInv.isRooted := fun hr => by
      rw [hr] at hvin1; have := D.inDeg_root hInv.isRooted; omega
    have hv_ne_rG : v ≠ G.root hTE.isOutTree.isRooted :=
      (hTE.root_eq hInv.isDAG hInv.isRooted).symm ▸ hv_ne_r
    have hvG : v ∈ G.verts := hTE.verts_eq ▸ hvN
    set N_raw : Graph :=
      { vertices := N.distinctVertices.filter fun x => !(x == v)
        edges := ((inNeighborsList N v).headD 0, (outNeighborsList N v).headD 0) ::
          ((distinctArcs N).filter fun e => !(e.1 == v) && !(e.2 == v)) }
    have hN'_val : IsValidDigraph N_raw := by
      intro e he
      simp only [N_raw, hp_eq, hq_eq, List.mem_cons, List.mem_filter, Bool.and_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne] at he ⊢
      rcases he with rfl | ⟨heA, h1, h2⟩
      · exact ⟨⟨Graph.mem_distinctVertices.mpr
            (mem_graphToFinDigraph_verts.mp (D.fst_mem_verts hpv)),
            D.loopless hpv⟩,
          ⟨Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp (D.snd_mem_verts hvq)),
            (D.loopless hvq).symm⟩, hpq⟩
      · have hA := mem_distinctArcs.mp heA
        exact ⟨⟨Graph.mem_distinctVertices.mpr
            (mem_graphToFinDigraph_verts.mp (D.fst_mem_verts hA)),
            h1⟩,
          ⟨Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp (D.snd_mem_verts hA)),
            h2⟩, D.loopless hA⟩
    have hD'_eq : graphToFinDigraph N_raw = suppressVert D v p q hpv hvq hpq := by
      apply FinDigraph.ext
      · ext z
        rw [mem_graphToFinDigraph_verts]
        simp only [N_raw, suppressVert_verts, List.mem_filter, Graph.mem_distinctVertices,
          Bool.not_eq_true', beq_eq_false_iff_ne, Finset.mem_erase, ← mem_graphToFinDigraph_verts]
        tauto
      · ext e
        rw [mem_graphToFinDigraph_arcs_of_valid hN'_val]
        simp only [N_raw, suppressVert_arcs, hp_eq, hq_eq, List.mem_cons, List.mem_filter,
          mem_distinctArcs, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
          Finset.mem_insert, Finset.mem_filter]
        tauto
    obtain ⟨hG'_val, hG'_eq⟩ := contractVertGraph_spec hTE.isOutTree hvG hv_ne_rG
    obtain ⟨hTE₁, hsw₁⟩ := suppressVert_contractVert_treeExt hTE hvG hv_ne_rG hpv hvq hpq
    set D₁ := suppressVert D v p q hpv hvq hpq
    have hD₁_dag : D₁.IsDAG := by
      refine ⟨⟨D.root hInv.isRooted, Finset.mem_erase.mpr
        ⟨hv_ne_r.symm, D.root_mem_verts hInv.isRooted⟩⟩, fun x hx => ?_⟩
      have hlift : ∀ {a b}, Relation.TransGen D₁.toDigraph.Adj a b →
          Relation.TransGen D.toDigraph.Adj a b := by
        intro a b hab
        induction hab with
        | single h =>
          rcases Finset.mem_insert.mp h with h1 | h2
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            exact Relation.TransGen.head hpv (Relation.TransGen.single hvq)
          · exact Relation.TransGen.single (Finset.mem_filter.mp h2).1
        | tail _ h ih =>
          rcases Finset.mem_insert.mp h with h1 | h2
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
            exact (ih.tail hpv).tail hvq
          · exact ih.tail (Finset.mem_filter.mp h2).1
      exact hInv.isDAG.acyclic x (hlift hx)
    have hD₁_in : ∀ z ∈ D₁.verts, D₁.inNeighbors z =
        if z = q then insert p ((D.inNeighbors q).erase v) else D.inNeighbors z := by
      intro z hz
      obtain ⟨hzv, _⟩ := Finset.mem_erase.mp hz
      ext a
      simp only [D₁, mem_inNeighbors, suppressVert_arcs, Finset.mem_insert, Finset.mem_filter,
        Prod.mk.injEq]
      split_ifs with hzq
      · subst z
        simp only [Finset.mem_insert, Finset.mem_erase, mem_inNeighbors]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨ha, hav, _⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hav, ha⟩
        · rintro (rfl | ⟨hav, ha⟩)
          · exact Or.inl ⟨rfl, trivial⟩
          · exact Or.inr ⟨ha, hav, hzv⟩
      · simp only [mem_inNeighbors]
        constructor
        · rintro (⟨_, h2⟩ | ⟨ha, _, _⟩)
          · exact absurd h2 hzq
          · exact ha
        · intro ha
          have hav : a ≠ v := fun h =>
            hzq (Finset.mem_singleton.mp (hq_out ▸ mem_outNeighbors.mpr (h ▸ ha)))
          exact Or.inr ⟨ha, hav, hzv⟩
    have hD₁_out : ∀ z ∈ D₁.verts, D₁.outNeighbors z =
        if z = p then insert q ((D.outNeighbors p).erase v) else D.outNeighbors z := by
      intro z hz
      obtain ⟨hzv, _⟩ := Finset.mem_erase.mp hz
      ext b
      simp only [D₁, mem_outNeighbors, suppressVert_arcs, Finset.mem_insert, Finset.mem_filter,
        Prod.mk.injEq]
      split_ifs with hzp
      · subst z
        simp only [Finset.mem_insert, Finset.mem_erase, mem_outNeighbors]
        constructor
        · rintro (⟨_, rfl⟩ | ⟨hb, _, hbv⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hbv, hb⟩
        · rintro (rfl | ⟨hbv, hb⟩)
          · exact Or.inl ⟨trivial, rfl⟩
          · exact Or.inr ⟨hb, hzv, hbv⟩
      · simp only [mem_outNeighbors]
        constructor
        · rintro (⟨h1, _⟩ | ⟨hb, _, _⟩)
          · exact absurd h1 hzp
          · exact hb
        · intro hb
          have hbv : b ≠ v := fun h =>
            hzp (Finset.mem_singleton.mp (hp_in ▸ mem_inNeighbors.mpr (h ▸ hb)))
          exact Or.inr ⟨hb, hzv, hbv⟩
    have hq_in_le : D₁.inDeg q ≤ D.inDeg q := by
      have hq1 : q ∈ D₁.verts := Finset.mem_erase.mpr ⟨(D.loopless hvq).symm, D.snd_mem_verts hvq⟩
      rw [inDeg, hD₁_in q hq1]; simp only [↓reduceIte]
      have hvm : v ∈ D.inNeighbors q := mem_inNeighbors.mpr hvq
      have hpos : 0 < (D.inNeighbors q).card := Finset.card_pos.mpr ⟨v, hvm⟩
      have h1 := Finset.card_insert_le p ((D.inNeighbors q).erase v)
      rw [Finset.card_erase_of_mem hvm] at h1
      unfold inDeg; omega
    have hq_in_pos : 1 ≤ D₁.inDeg q := by
      have hq1 : q ∈ D₁.verts := Finset.mem_erase.mpr ⟨(D.loopless hvq).symm, D.snd_mem_verts hvq⟩
      rw [inDeg, hD₁_in q hq1]; simp only [↓reduceIte]
      exact Finset.card_pos.mpr ⟨p, Finset.mem_insert_self _ _⟩
    have hp_out_le : D₁.outDeg p ≤ D.outDeg p := by
      have hp1 : p ∈ D₁.verts := Finset.mem_erase.mpr ⟨D.loopless hpv, D.fst_mem_verts hpv⟩
      rw [outDeg, hD₁_out p hp1]; simp only [↓reduceIte]
      have hvm : v ∈ D.outNeighbors p := mem_outNeighbors.mpr hpv
      have hpos : 0 < (D.outNeighbors p).card := Finset.card_pos.mpr ⟨v, hvm⟩
      have h1 := Finset.card_insert_le q ((D.outNeighbors p).erase v)
      rw [Finset.card_erase_of_mem hvm] at h1
      unfold outDeg; omega
    have hp_out_pos : 1 ≤ D₁.outDeg p := by
      have hp1 : p ∈ D₁.verts := Finset.mem_erase.mpr ⟨D.loopless hpv, D.fst_mem_verts hpv⟩
      rw [outDeg, hD₁_out p hp1]; simp only [↓reduceIte]
      exact Finset.card_pos.mpr ⟨q, Finset.mem_insert_self _ _⟩
    have hr_ne_q : D.root hInv.isRooted ≠ q := fun hr => by
      have := (inDeg_eq_zero_iff.mp (D.inDeg_root hInv.isRooted)) v (hr ▸ hvq); exact this
    have hD₁_root : D₁.IsRooted := by
      have hr1 : D.root hInv.isRooted ∈ D₁.verts :=
        Finset.mem_erase.mpr ⟨hv_ne_r.symm, D.root_mem_verts hInv.isRooted⟩
      refine ⟨D.root hInv.isRooted, ⟨hr1, by
        rw [inDeg, hD₁_in _ hr1]; simp only [hr_ne_q, ↓reduceIte]; exact D.inDeg_root _⟩,
        fun z ⟨hz, hzin⟩ => ?_⟩
      by_cases hzq : z = q
      · subst hzq; omega
      · rw [inDeg, hD₁_in z hz] at hzin; simp only [hzq, ↓reduceIte] at hzin
        exact D.eq_root_of_isRoot hInv.isRooted ⟨Finset.mem_of_mem_erase hz, hzin⟩
    have hD₁_root_eq : D₁.root hD₁_root = D.root hInv.isRooted := by
      have hr1 : D.root hInv.isRooted ∈ D₁.verts :=
        Finset.mem_erase.mpr ⟨hv_ne_r.symm, D.root_mem_verts hInv.isRooted⟩
      exact (D₁.eq_root_of_isRoot hD₁_root ⟨hr1, by
        rw [inDeg, hD₁_in _ hr1]; simp only [hr_ne_q, ↓reduceIte]; exact D.inDeg_root _⟩).symm
    have hD₁_leaves : D₁.leaves = D.leaves := by
      ext z
      simp only [mem_leaves]
      constructor
      · rintro ⟨hz1, hz0⟩
        by_cases hzp : z = p
        · subst hzp; omega
        · rw [outDeg, hD₁_out z hz1] at hz0; simp only [hzp, ↓reduceIte] at hz0
          exact ⟨Finset.mem_of_mem_erase hz1, hz0⟩
      · rintro ⟨hzD, hz0⟩
        have hzv : z ≠ v := fun h => by subst h; omega
        have hzp : z ≠ p := fun h => by
          subst h; exact (outDeg_eq_zero_iff.mp hz0) v hpv
        have hz1 : z ∈ D₁.verts := Finset.mem_erase.mpr ⟨hzv, hzD⟩
        refine ⟨hz1, ?_⟩
        rw [outDeg, hD₁_out z hz1]; simp only [hzp, ↓reduceIte]; exact hz0
    have hInv₁ : PruneInvList D₁ L := by
      refine ⟨hD₁_dag, hD₁_root, hD₁_leaves.trans hInv.leaves_eq, ?_, ?_, ?_, ?_⟩
      · refine Finset.sup_le fun z hz => ?_
        by_cases hzq : z = q
        · subst hzq
          exact hq_in_le.trans ((inDeg_le_maxInDeg (D.snd_mem_verts hvq)).trans hInv.maxInDeg_le)
        · rw [inDeg, hD₁_in z hz]; simp only [hzq, ↓reduceIte]
          exact (inDeg_le_maxInDeg (Finset.mem_of_mem_erase hz)).trans hInv.maxInDeg_le
      · refine Finset.sup_le fun z hz => ?_
        by_cases hzp : z = p
        · subst hzp
          exact hp_out_le.trans
            ((outDeg_le_maxOutDeg (D.fst_mem_verts hpv)).trans hInv.maxOutDeg_le)
        · rw [outDeg, hD₁_out z hz]; simp only [hzp, ↓reduceIte]
          exact (outDeg_le_maxOutDeg (Finset.mem_of_mem_erase hz)).trans hInv.maxOutDeg_le
      · intro ℓ hℓ
        have hℓ1 : ℓ ∈ D₁.verts := (mem_leaves.mp (hD₁_leaves.trans hInv.leaves_eq ▸ hℓ)).1
        by_cases hℓq : ℓ = q
        · subst hℓq; have := hInv.leaf_inDeg ℓ hℓ; omega
        · rw [inDeg, hD₁_in ℓ hℓ1]; simp only [hℓq, ↓reduceIte]; exact hInv.leaf_inDeg ℓ hℓ
      · intro z hz hzr hznL
        have hzD : z ∈ D.verts := Finset.mem_of_mem_erase hz
        have hzr0 : z ≠ D.root hInv.isRooted := hD₁_root_eq ▸ hzr
        have hz_in : D₁.inDeg z ≤ D.inDeg z := by
          by_cases hzq : z = q
          · subst hzq; exact hq_in_le
          · rw [inDeg, hD₁_in z hz]; simp only [hzq, ↓reduceIte]; exact le_rfl
        have hz_in_pos : 1 ≤ D₁.inDeg z := by
          by_contra h0; exact hzr (D₁.eq_root_of_isRoot hD₁_root ⟨hz, by omega⟩)
        have hz_out : D₁.outDeg z ≤ D.outDeg z := by
          by_cases hzp : z = p
          · subst hzp; exact hp_out_le
          · rw [outDeg, hD₁_out z hz]; simp only [hzp, ↓reduceIte]; exact le_rfl
        have hz_out_pos : 1 ≤ D₁.outDeg z := by
          by_contra h0
          have hm : z ∈ D₁.leaves := mem_leaves.mpr ⟨hz, by omega⟩
          rw [hD₁_leaves, hInv.leaves_eq] at hm; exact hznL hm
        rcases hInv.nonroot_deg z hzD hzr0 hznL with ⟨hi, _⟩ | ⟨hi, ho⟩
        · exact Or.inl ⟨by omega, hz_out_pos⟩
        · by_cases hi1 : D₁.inDeg z = 1
          · exact Or.inl ⟨hi1, hz_out_pos⟩
          · exact Or.inr ⟨by omega, by omega⟩
    rw [hD'_eq, hG'_eq]
    refine ⟨hN'_val, hG'_val, hInv₁, hTE₁, hsw₁, fun T' hT' =>
      firmlyDisplays_suppressVert_iff hT' hpv hvq hpq hp_in hq_out hD₁_leaves, Or.inl ?_⟩
    exact Finset.card_erase_lt_of_mem hvN
  | none =>
    simp only [Option.elim_none]
    have hno11 : ∀ v ∈ D.verts, D.inDeg v = 1 → D.outDeg v ≠ 1 := by
      intro v hv hvin hvout
      have hm : v ∈ N.distinctVertices :=
        Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp hv)
      have hfalse := List.find?_eq_none.mp hf v hm
      simp only [Bool.and_eq_true, beq_iff_eq, length_inNeighborsList,
        length_outNeighborsList] at hfalse
      exact hfalse ⟨hvin, hvout⟩
    have hr_eq : rootList N = D.root hInv.isRooted := rootList_eq_root hInv.isRooted
    by_cases hC : (outNeighborsList N (rootList N)).length == 1
    · simp only [hC, ↓reduceIte]
      have hrout1 : D.outDeg (D.root hInv.isRooted) = 1 := by
        rw [beq_iff_eq, length_outNeighborsList, hr_eq] at hC; exact hC
      obtain ⟨c, hc_out⟩ := Finset.card_eq_one.mp hrout1
      obtain ⟨hN'_val, hN'_eq⟩ := delVertGraph_spec N (rootList N)
      obtain ⟨hG'_val, hG'_eq⟩ := delVertGraph_spec Γ (rootList N)
      rw [hr_eq] at hN'_eq hG'_eq
      obtain ⟨hD₁_dag, hD₁_root, hD₁_root_eq, hTE₁, hsw₁, hinc, hfd₁⟩ :=
        deleteRoot_spec hInv.isDAG hInv.isRooted hTE hc_out
      set r := D.root hInv.isRooted
      set D₁ := D.deleteVert r
      have hrc : (r, c) ∈ D.arcs := mem_outNeighbors.mp (hc_out ▸ Finset.mem_singleton_self _)
      have hrc_ne : r ≠ c := D.loopless hrc
      have hD₁_in : ∀ z ∈ D₁.verts, D₁.inNeighbors z = if z = c then ∅ else D.inNeighbors z := by
        intro z hz
        obtain ⟨hzD, hzr⟩ := Finset.mem_sdiff.mp hz
        rw [Finset.mem_singleton] at hzr
        ext a
        simp only [D₁, deleteVert, deleteVerts, mem_inNeighbors, Finset.mem_filter,
          Finset.mem_singleton]
        split_ifs with hzc
        · subst z; simp only [Finset.notMem_empty, iff_false, not_and]
          intro ha har _; exact har (Finset.mem_singleton.mp (hinc ▸ mem_inNeighbors.mpr ha))
        · simp only [mem_inNeighbors]
          exact ⟨fun h => h.1, fun ha => ⟨ha, fun har =>
            hzc (Finset.mem_singleton.mp (hc_out ▸ mem_outNeighbors.mpr (har ▸ ha))), hzr⟩⟩
      have hD₁_out : ∀ z ∈ D₁.verts, D₁.outNeighbors z = D.outNeighbors z := by
        intro z hz
        obtain ⟨_, hzr⟩ := Finset.mem_sdiff.mp hz
        rw [Finset.mem_singleton] at hzr
        ext b
        simp only [D₁, deleteVert, deleteVerts, mem_outNeighbors, Finset.mem_filter,
          Finset.mem_singleton]
        exact ⟨fun h => h.1, fun hb => ⟨hb, hzr, fun hbr => by
          dsimp only [r] at hbr
          exact (inDeg_eq_zero_iff.mp (D.inDeg_root hInv.isRooted)) z (hbr ▸ hb)⟩⟩
      have hD₁_leaves : D₁.leaves = D.leaves := by
        ext z
        simp only [mem_leaves]
        constructor
        · rintro ⟨hz1, hz0⟩
          rw [outDeg, hD₁_out z hz1] at hz0
          exact ⟨(Finset.mem_sdiff.mp hz1).1, hz0⟩
        · rintro ⟨hzD, hz0⟩
          have hzr : z ≠ r := fun h => by subst h; omega
          have hz1 : z ∈ D₁.verts := Finset.mem_sdiff.mpr ⟨hzD, Finset.notMem_singleton.mpr hzr⟩
          exact ⟨hz1, by rw [outDeg, hD₁_out z hz1]; exact hz0⟩
      have hc_notL : c ∉ L := fun hcL => by
        have hc_out0 : D.outDeg c = 0 := (mem_leaves.mp (hInv.leaves_eq.symm ▸ hcL)).2
        have hc_r : D₁.root hD₁_root = c := hD₁_root_eq hD₁_root
        have hsub : L ⊆ {c} := by
          intro ℓ hℓ
          have hℓ1 : ℓ ∈ D₁.verts := (mem_leaves.mp (hD₁_leaves.trans hInv.leaves_eq ▸ hℓ)).1
          have hreach := hD₁_dag.root_reaches hD₁_root hℓ1
          rw [hc_r] at hreach
          cases hreach.path using Relation.ReflTransGen.head_induction_on with
          | refl => exact Finset.mem_singleton_self _
          | head h _ _ =>
            have hc1 : c ∈ D₁.verts :=
              Finset.mem_sdiff.mpr ⟨D.snd_mem_verts hrc, Finset.notMem_singleton.mpr hrc_ne.symm⟩
            have hc0 : D₁.outDeg c = 0 := by rw [outDeg, hD₁_out c hc1]; exact hc_out0
            exact absurd h ((outDeg_eq_zero_iff.mp hc0) _)
        have := (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
        omega
      have hInv₁ : PruneInvList D₁ L := by
        refine ⟨hD₁_dag, hD₁_root, hD₁_leaves.trans hInv.leaves_eq, ?_, ?_, ?_, ?_⟩
        · refine Finset.sup_le fun z hz => ?_
          rw [inDeg, hD₁_in z hz]
          split_ifs
          · simp
          · exact (inDeg_le_maxInDeg (Finset.mem_sdiff.mp hz).1).trans hInv.maxInDeg_le
        · refine Finset.sup_le fun z hz => ?_
          rw [outDeg, hD₁_out z hz]
          exact (outDeg_le_maxOutDeg (Finset.mem_sdiff.mp hz).1).trans hInv.maxOutDeg_le
        · intro ℓ hℓ
          have hℓ1 : ℓ ∈ D₁.verts := (mem_leaves.mp (hD₁_leaves.trans hInv.leaves_eq ▸ hℓ)).1
          have hℓc : ℓ ≠ c := fun h => hc_notL (h ▸ hℓ)
          rw [inDeg, hD₁_in ℓ hℓ1]; simp only [hℓc, ↓reduceIte]; exact hInv.leaf_inDeg ℓ hℓ
        · intro z hz hzr hznL
          have hzD : z ∈ D.verts := (Finset.mem_sdiff.mp hz).1
          have hzc : z ≠ c := (hD₁_root_eq hD₁_root) ▸ hzr
          have hzr0 : z ≠ r := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_singleton.mpr h)
          have hzin : D₁.inDeg z = D.inDeg z := by
            rw [inDeg, hD₁_in z hz]; simp only [hzc, ↓reduceIte]; rfl
          have hzout : D₁.outDeg z = D.outDeg z := by rw [outDeg, hD₁_out z hz]; rfl
          rw [hzin, hzout]; exact hInv.nonroot_deg z hzD hzr0 hznL
      rw [hr_eq] at hN'_val hG'_val
      rw [hr_eq, hN'_eq, hG'_eq]
      refine ⟨hN'_val, hG'_val, hInv₁, hTE₁, hsw₁, hfd₁, Or.inl ?_⟩
      have hcard : D₁.verts = D.verts.erase r := by
        ext z; simp [D₁, deleteVert, deleteVerts, Finset.mem_sdiff, Finset.mem_erase, and_comm]
      rw [hcard]; exact Finset.card_erase_lt_of_mem (D.root_mem_verts hInv.isRooted)
    · simp only [hC]
      have hr_not1 : D.outDeg (D.root hInv.isRooted) ≠ 1 := by
        intro h1; exact hC (by rw [beq_iff_eq, length_outNeighborsList, hr_eq]; exact h1)
      have hr_notL : D.root hInv.isRooted ∉ L := fun hrL => by
        have hr0 : D.outDeg (D.root hInv.isRooted) = 0 :=
          (mem_leaves.mp (hInv.leaves_eq.symm ▸ hrL)).2
        have hsub : L ⊆ {D.root hInv.isRooted} := by
          intro ℓ hℓ
          have hℓv : ℓ ∈ D.verts := (mem_leaves.mp (hInv.leaves_eq.symm ▸ hℓ)).1
          have hreach := hInv.isDAG.root_reaches hInv.isRooted hℓv
          cases hreach.path using Relation.ReflTransGen.head_induction_on with
          | refl => exact Finset.mem_singleton_self _
          | head h _ _ => exact absurd h ((outDeg_eq_zero_iff.mp hr0) _)
        have := (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
        omega
      have hr_out2 : 2 ≤ D.outDeg (D.root hInv.isRooted) := by
        have hne0 : D.outDeg (D.root hInv.isRooted) ≠ 0 := fun h0 => by
          have hm : D.root hInv.isRooted ∈ D.leaves :=
            mem_leaves.mpr ⟨D.root_mem_verts hInv.isRooted, h0⟩
          rw [hInv.leaves_eq] at hm
          exact hr_notL hm
        omega
      have hNet : D.IsNetwork := by
        refine ⟨hInv.isDAG, hInv.isRooted, hr_out2, fun v hv hvr => ?_⟩
        by_cases hvL : v ∈ L
        · left
          have hvL' : v ∈ D.leaves := by rwa [hInv.leaves_eq]
          exact ⟨hInv.leaf_inDeg v hvL, by have := (mem_leaves.mp hvL').2; omega⟩
        · rcases hInv.nonroot_deg v hv hvr hvL with ⟨hi, _⟩ | ⟨hi, ho⟩
          · exact Or.inl ⟨hi, hno11 v hv hi⟩
          · exact Or.inr ⟨ho, by omega⟩
      exact ⟨hNv, hΓv, hInv, hTE, le_rfl, fun _ _ => Iff.rfl,
        Or.inr ⟨hNet, ⟨hInv.maxInDeg_le, hInv.maxOutDeg_le⟩, rfl⟩⟩

private theorem pruneBCStep_eq_self_of_isNetwork {N Γ : Graph}
    (hNet : (graphToFinDigraph N).IsNetwork) : pruneBCStep (N, Γ) = (N, Γ) := by
  unfold pruneBCStep; dsimp only
  have hnone : (N.distinctVertices.find? fun v =>
      (inNeighborsList N v).length == 1 && (outNeighborsList N v).length == 1) = none := by
    rw [List.find?_eq_none]
    intro v hv
    simp only [Bool.and_eq_true, beq_iff_eq, length_inNeighborsList, length_outNeighborsList]
    rintro ⟨hi, ho⟩
    have hvD : v ∈ (graphToFinDigraph N).verts :=
      mem_graphToFinDigraph_verts.mpr (Graph.mem_distinctVertices.mp hv)
    by_cases hvr : v = (graphToFinDigraph N).root hNet.isRooted
    · rw [hvr] at hi; have := (graphToFinDigraph N).inDeg_root hNet.isRooted; omega
    · rcases hNet.nonroot_deg v hvD hvr with ⟨_, hne⟩ | ⟨_, hne⟩ <;> omega
  rw [hnone]; simp only [Option.elim_none]
  have hne1 : ((outNeighborsList N (rootList N)).length == 1) = false := by
    rw [beq_eq_false_iff_ne, length_outNeighborsList, rootList_eq_root hNet.isRooted]
    have := hNet.root_outDeg; omega
  simp only [hne1, Bool.false_eq_true, ↓reduceIte]

private theorem pruneBCPair_spec {L : Finset ℕ} (hL2 : 2 ≤ L.card) {N Γ : Graph}
    (hNv : IsValidDigraph N) (hΓv : IsValidDigraph Γ)
    (hInv : PruneInvList (graphToFinDigraph N) L)
    (hTE : IsTreeExtension (graphToFinDigraph N) (graphToFinDigraph Γ)) :
    let res := pruneBCPair N Γ
    let D' := graphToFinDigraph res.1
    let G' := graphToFinDigraph res.2
    IsValidDigraph res.1 ∧ IsValidDigraph res.2 ∧
    D'.IsNetwork ∧ D'.IsBinary ∧ D'.leaves = L ∧
    IsTreeExtension D' G' ∧
      scanwidthOf D' G' ≤ scanwidthOf (graphToFinDigraph N) (graphToFinDigraph Γ) ∧
    (∀ T' : FinDigraph ℕ, T'.IsTree →
      (FirmlyDisplays D' T' ↔ FirmlyDisplays (graphToFinDigraph N) T')) := by
  dsimp only [pruneBCPair]
  set n := N.distinctVertices.length
  have hn_eq : n = (graphToFinDigraph N).verts.card := by
    dsimp only [n]
    rw [← List.toFinset_card_of_nodup N.nodup_distinctVertices]
    congr 1; ext z; rw [List.mem_toFinset, Graph.mem_distinctVertices, mem_graphToFinDigraph_verts]
  suffices h : ∀ k,
      let st := pruneBCStep^[k] (N, Γ)
      let D := graphToFinDigraph st.1
      let G := graphToFinDigraph st.2
      IsValidDigraph st.1 ∧ IsValidDigraph st.2 ∧
      PruneInvList D L ∧ IsTreeExtension D G ∧
      scanwidthOf D G ≤ scanwidthOf (graphToFinDigraph N) (graphToFinDigraph Γ) ∧
      (∀ T' : FinDigraph ℕ, T'.IsTree →
        (FirmlyDisplays D T' ↔ FirmlyDisplays (graphToFinDigraph N) T')) ∧
      (D.verts.card + k ≤ n ∨ (D.IsNetwork ∧ D.IsBinary)) by
    obtain ⟨hv1, hv2, hInv', hTE', hsw', hfd', hfin⟩ := h n
    rcases hfin with hcard | ⟨hNet, hBin⟩
    · exfalso
      have hpos : 0 < (graphToFinDigraph (pruneBCStep^[n] (N, Γ)).1).verts.card :=
        Finset.card_pos.mpr hInv'.isDAG.verts_nonempty
      omega
    · exact ⟨hv1, hv2, hNet, hBin, hInv'.leaves_eq, hTE', hsw', hfd'⟩
  intro k
  induction k with
  | zero =>
    exact ⟨hNv, hΓv, hInv, hTE, le_rfl, fun _ _ => Iff.rfl,
      Or.inl (by simp only [Function.iterate_zero_apply]; omega)⟩
  | succ k ih =>
    obtain ⟨hv1, hv2, hInvk, hTEk, hswk, hfdk, hterm⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases hterm with hle | ⟨hNetk, hBink⟩
    · have hst := pruneBCStep_preserves hL2 hv1 hv2 hInvk hTEk
      dsimp only at hst
      obtain ⟨hv1', hv2', hInv', hTE', hsw', hfd', hprog⟩ := hst
      refine ⟨hv1', hv2', hInv', hTE', hsw'.trans hswk,
        fun T' hT' => (hfd' T' hT').trans (hfdk T' hT'), ?_⟩
      rcases hprog with hlt | ⟨hNet', hBin', _⟩
      · exact Or.inl (by simp only [Prod.mk.eta] at hlt; omega)
      · exact Or.inr ⟨hNet', hBin'⟩
    · rw [pruneBCStep_eq_self_of_isNetwork hNetk]
      exact ⟨hv1, hv2, hInvk, hTEk, hswk, hfdk, Or.inr ⟨hNetk, hBink⟩⟩

theorem pruneAllPair_spec {N T Γ : Graph} (hΓv : IsValidDigraph Γ)
    (hNet : (graphToFinDigraph N).IsNetwork) (hBin : (graphToFinDigraph N).IsBinary)
    (hT : (graphToFinDigraph T).IsTree)
    (hL : (graphToFinDigraph T).leaves ⊆ (graphToFinDigraph N).leaves)
    (hTE : IsTreeExtension (graphToFinDigraph N) (graphToFinDigraph Γ)) :
    let res := pruneAllPair N T Γ
    let D' := graphToFinDigraph res.1
    let G' := graphToFinDigraph res.2
    IsValidDigraph res.1 ∧ IsValidDigraph res.2 ∧
    D'.IsNetwork ∧ D'.IsBinary ∧ D'.leaves = (graphToFinDigraph T).leaves ∧
    IsTreeExtension D' G' ∧
    scanwidthOf D' G' ≤ scanwidthOf (graphToFinDigraph N) (graphToFinDigraph Γ) ∧
    (SoftlyDisplays D' (graphToFinDigraph T) ↔
      SoftlyDisplays (graphToFinDigraph N) (graphToFinDigraph T)) := by
  classical
  dsimp only [pruneAllPair, pruneReachPair]
  set DN := graphToFinDigraph N
  set DT := graphToFinDigraph T
  set DG := graphToFinDigraph Γ
  have hL2 : 2 ≤ DT.leaves.card := two_le_card_leaves_of_isTree hT
  set RL := N.distinctVertices.filter fun v => (leavesList T).any fun ℓ => reachesBool N v ℓ
  set UL := N.distinctVertices.filter fun v => !RL.contains v
  set R : Finset ℕ := DN.verts.filter fun v => ∃ ℓ ∈ DT.leaves, DN.Reaches v ℓ
  set U : Finset ℕ := DN.verts \ R
  have hRL_iff : ∀ v, v ∈ RL ↔ v ∈ R := fun v => by
    simp only [RL, R, DN, DT, List.mem_filter, Graph.mem_distinctVertices,
      ← mem_graphToFinDigraph_verts, List.any_eq_true, mem_leavesList, reachesBool_eq_true_iff,
      Finset.mem_filter]
  have hUL_iff : ∀ v, v ∈ UL ↔ v ∈ U := fun v => by
    simp only [UL, U, DN, List.mem_filter, Graph.mem_distinctVertices,
      ← mem_graphToFinDigraph_verts,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem, hRL_iff, Finset.mem_sdiff]
  have hrR : DN.root hNet.isRooted ∈ R := by
    obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (by omega : 0 < DT.leaves.card)
    exact Finset.mem_filter.mpr ⟨DN.root_mem_verts hNet.isRooted, ℓ, hℓ,
      hNet.isDAG.root_reaches hNet.isRooted (mem_leaves.mp (hL hℓ)).1⟩
  have hfold_U : ∀ (S : List ℕ), S.Nodup → (∀ u ∈ S, u ∈ U) →
      let Γ_S := S.foldl contractVertGraph Γ
      IsValidDigraph Γ_S ∧
      ∃ hTE_S : IsTreeExtension (DN.deleteVerts S.toFinset) (graphToFinDigraph Γ_S),
        (graphToFinDigraph Γ_S).root hTE_S.isOutTree.isRooted = DN.root hNet.isRooted ∧
        scanwidthOf (DN.deleteVerts S.toFinset) (graphToFinDigraph Γ_S) ≤ scanwidthOf DN DG := by
    intro S
    induction S using List.reverseRecOn with
    | nil =>
      intro _ _
      have hEq : DN.deleteVerts ∅ = DN := by apply FinDigraph.ext <;> simp [deleteVerts]
      exact ⟨hΓv, by simpa [hEq] using hTE,
        by simpa [hEq] using hTE.root_eq hNet.isDAG hNet.isRooted,
        by simp [hEq, DG]⟩
    | append_singleton S u ih =>
      intro hnd hsub
      have hndS : S.Nodup := (List.nodup_append.mp hnd).1
      have hu_notS : u ∉ S := fun huS =>
        (List.nodup_append.mp hnd).2.2 u huS u List.mem_cons_self rfl
      have hsubS : ∀ x ∈ S, x ∈ U := fun x hx => hsub x (List.mem_append_left _ hx)
      have huU : u ∈ U := hsub u (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨_, hTE_S, hr_S, hsw_S⟩ := ih hndS hsubS
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Γ_S := S.foldl contractVertGraph Γ
      have huN : u ∈ DN.verts := (Finset.mem_sdiff.mp huU).1
      have hu_notR : u ∉ R := (Finset.mem_sdiff.mp huU).2
      have huS : u ∈ (DN.deleteVerts S.toFinset).verts :=
        Finset.mem_sdiff.mpr ⟨huN, fun h => hu_notS (List.mem_toFinset.mp h)⟩
      have huΓ : u ∈ (graphToFinDigraph Γ_S).verts := hTE_S.verts_eq ▸ huS
      have hu_ne_r : u ≠ (graphToFinDigraph Γ_S).root hTE_S.isOutTree.isRooted := fun h =>
        hu_notR ((hr_S.symm.trans h.symm) ▸ hrR)
      obtain ⟨hval', hG'_eq⟩ := contractVertGraph_spec hTE_S.isOutTree huΓ hu_ne_r
      obtain ⟨hTE', hsw'⟩ := deleteVert_contractVert_treeExt hTE_S huΓ hu_ne_r
      have hdel_eq : (DN.deleteVerts S.toFinset).deleteVert u =
          DN.deleteVerts (S ++ [u]).toFinset := by
        apply FinDigraph.ext
        · simp only [deleteVert, deleteVerts]; ext z
          simp only [Finset.mem_sdiff, Finset.mem_singleton, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false]; tauto
        · simp only [deleteVert, deleteVerts]; ext e
          simp only [Finset.mem_filter, Finset.mem_singleton, List.toFinset_append,
            List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false]; tauto
      have hroot' := (contractVert_spec hTE_S.isOutTree huΓ hu_ne_r).2.1
      rw [← hG'_eq] at hTE' hsw' hroot'
      refine ⟨hval', hdel_eq ▸ hTE', ?_, ?_⟩
      · exact (hroot' _).trans hr_S
      · rw [← hdel_eq]; exact hsw'.trans hsw_S
  have hUL_nd : UL.Nodup := N.nodup_distinctVertices.filter _
  obtain ⟨hΓ₁_val, hTE₁_raw, _, hsw₁_raw⟩ := hfold_U UL hUL_nd (fun u hu => (hUL_iff u).mp hu)
  have hUL_fin : UL.toFinset = U := by ext z; rw [List.mem_toFinset, hUL_iff]
  set N₁_raw : Graph :=
    { vertices := RL
      edges := (distinctArcs N).filter fun e => RL.contains e.1 && RL.contains e.2 }
  have hN₁_val : IsValidDigraph N₁_raw := by
    intro e he
    simp only [N₁_raw, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at he ⊢
    exact ⟨he.2.1, he.2.2, DN.loopless (mem_distinctArcs.mp he.1)⟩
  have hN₁_eq : graphToFinDigraph N₁_raw = DN.deleteVerts UL.toFinset := by
    rw [hUL_fin]
    apply FinDigraph.ext
    · ext z
      rw [mem_graphToFinDigraph_verts]
      simp only [N₁_raw, deleteVerts, hRL_iff, U, Finset.mem_sdiff]
      exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, fun h1 => h1.2 h⟩,
        fun ⟨h1, h2⟩ => by by_contra h; exact h2 ⟨h1, h⟩⟩
    · ext e
      rw [mem_graphToFinDigraph_arcs_of_valid hN₁_val]
      simp only [N₁_raw, deleteVerts, List.mem_filter, mem_distinctArcs, Bool.and_eq_true,
        List.contains_iff_mem, hRL_iff, U, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun ⟨he, h1, h2⟩ => ⟨he, fun h => h.2 h1, fun h => h.2 h2⟩,
        fun ⟨he, h1, h2⟩ => ⟨he, by by_contra h; exact h1 ⟨DN.fst_mem_verts he, h⟩,
          by by_contra h; exact h2 ⟨DN.snd_mem_verts he, h⟩⟩⟩
  set N₁ := graphToFinDigraph N₁_raw
  have hTE₁ : IsTreeExtension N₁ (graphToFinDigraph (UL.foldl contractVertGraph Γ)) :=
    hN₁_eq.symm ▸ hTE₁_raw
  have hsw₁ : scanwidthOf N₁ (graphToFinDigraph (UL.foldl contractVertGraph Γ)) ≤
      scanwidthOf DN DG := hN₁_eq.symm ▸ hsw₁_raw
  have hN₁_verts : N₁.verts = R := by
    ext z; rw [mem_graphToFinDigraph_verts]; exact hRL_iff z
  have hN₁_arcs : ∀ e, e ∈ N₁.arcs ↔ e ∈ DN.arcs ∧ e.1 ∈ R ∧ e.2 ∈ R := fun e => by
    rw [mem_graphToFinDigraph_arcs_of_valid hN₁_val]
    simp only [N₁_raw, DN, List.mem_filter, mem_distinctArcs, Bool.and_eq_true,
      List.contains_iff_mem, hRL_iff]
  have hR_closed_up : ∀ {a b : ℕ}, (a, b) ∈ DN.arcs → b ∈ R → a ∈ R := by
    intro a b hab hb
    obtain ⟨_, ℓ, hℓ, hbℓ⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨DN.fst_mem_verts hab, ℓ, hℓ,
      reaches_trans (reaches_of_arc hab) hbℓ⟩
  have hN₁_in_eq : ∀ z ∈ R, N₁.inNeighbors z = DN.inNeighbors z := fun z hz => by
    ext a; simp only [mem_inNeighbors, hN₁_arcs]
    exact ⟨fun h => h.1, fun ha => ⟨ha, hR_closed_up ha hz, hz⟩⟩
  have hN₁_dag : N₁.IsDAG := ⟨⟨DN.root hNet.isRooted, hN₁_verts ▸ hrR⟩, fun x hx =>
    hNet.isDAG.acyclic x (by
      have hlift : ∀ {a b}, Relation.TransGen N₁.toDigraph.Adj a b →
          Relation.TransGen DN.toDigraph.Adj a b := by
        intro a b hab
        induction hab with
        | single h => exact Relation.TransGen.single ((hN₁_arcs _).mp h).1
        | tail _ h ih => exact ih.tail ((hN₁_arcs _).mp h).1
      exact hlift hx)⟩
  have hN₁_root : N₁.IsRooted := by
    refine ⟨DN.root hNet.isRooted, ⟨hN₁_verts ▸ hrR, by
        rw [inDeg, hN₁_in_eq _ hrR]; exact DN.inDeg_root _⟩, fun z ⟨hz, hzin⟩ => ?_⟩
    have hzR : z ∈ R := hN₁_verts ▸ hz
    rw [inDeg, hN₁_in_eq z hzR] at hzin
    exact DN.eq_root_of_isRoot hNet.isRooted ⟨(Finset.mem_filter.mp hzR).1, hzin⟩
  have hN₁_r_eq : N₁.root hN₁_root = DN.root hNet.isRooted :=
    (N₁.eq_root_of_isRoot hN₁_root ⟨hN₁_verts ▸ hrR, by
      rw [inDeg, hN₁_in_eq _ hrR]; exact DN.inDeg_root _⟩).symm
  have hN₁_L : N₁.leaves = DT.leaves := by
    ext z; rw [mem_leaves, hN₁_verts]
    constructor
    · rintro ⟨hzR, hz0⟩
      obtain ⟨_, ℓ, hℓ, hzℓ⟩ := Finset.mem_filter.mp hzR
      rcases Relation.ReflTransGen.cases_head hzℓ.path with rfl | ⟨b, hab, hbℓ⟩
      · exact hℓ
      · have hbR : b ∈ R := Finset.mem_filter.mpr
          ⟨DN.snd_mem_verts hab, ℓ, hℓ, ⟨DN.snd_mem_verts hab, (mem_leaves.mp (hL hℓ)).1, hbℓ⟩⟩
        exact absurd ((hN₁_arcs (z, b)).mpr ⟨hab, hzR, hbR⟩) ((outDeg_eq_zero_iff.mp hz0) b)
    · intro hzL
      have hzN := (mem_leaves.mp (hL hzL)).1
      have hzR : z ∈ R := Finset.mem_filter.mpr ⟨hzN, z, hzL, reaches_refl hzN⟩
      refine ⟨hzR, outDeg_eq_zero_iff.mpr fun w hzw => ?_⟩
      exact (outDeg_eq_zero_iff.mp (mem_leaves.mp (hL hzL)).2) w ((hN₁_arcs (z, w)).mp hzw).1
  have hInv₁ : PruneInvList N₁ DT.leaves := by
    refine ⟨hN₁_dag, hN₁_root, hN₁_L, ?_, ?_, ?_, ?_⟩
    · refine Finset.sup_le fun z hz => ?_
      rw [inDeg, hN₁_in_eq z (hN₁_verts ▸ hz)]
      exact (inDeg_le_maxInDeg (Finset.mem_filter.mp (hN₁_verts ▸ hz)).1).trans hBin.maxInDeg_le
    · refine Finset.sup_le fun z hz => ?_
      exact (Finset.card_le_card fun b hb => mem_outNeighbors.mpr
        ((hN₁_arcs _).mp (mem_outNeighbors.mp hb)).1).trans
        ((outDeg_le_maxOutDeg (Finset.mem_filter.mp (hN₁_verts ▸ hz)).1).trans hBin.maxOutDeg_le)
    · intro ℓ hℓ
      have hℓN := (mem_leaves.mp (hL hℓ)).1
      have hℓR : ℓ ∈ R := Finset.mem_filter.mpr ⟨hℓN, ℓ, hℓ, reaches_refl hℓN⟩
      rw [inDeg, hN₁_in_eq ℓ hℓR]
      have hℓ_nr : ℓ ≠ DN.root hNet.isRooted := fun hr => by
        have h0 := (mem_leaves.mp (hL hℓ)).2; rw [hr] at h0; have := hNet.root_outDeg; omega
      rcases hNet.nonroot_deg ℓ hℓN hℓ_nr with ⟨hi, _⟩ | ⟨ho, _⟩
      · exact hi
      · have h0 := (mem_leaves.mp (hL hℓ)).2; omega
    · intro v hv hvr hvnL
      have hvR : v ∈ R := hN₁_verts ▸ hv
      have hvN : v ∈ DN.verts := (Finset.mem_filter.mp hvR).1
      have hvr0 : v ≠ DN.root hNet.isRooted := hN₁_r_eq ▸ hvr
      have hv_in : N₁.inDeg v = DN.inDeg v := by rw [inDeg, hN₁_in_eq v hvR]; rfl
      have hv_out_pos : 1 ≤ N₁.outDeg v := by
        by_contra h0; exact hvnL (hN₁_L ▸ mem_leaves.mpr ⟨hv, by omega⟩)
      have hv_out_le : N₁.outDeg v ≤ DN.outDeg v := Finset.card_le_card fun b hb =>
        mem_outNeighbors.mpr ((hN₁_arcs _).mp (mem_outNeighbors.mp hb)).1
      rcases hNet.nonroot_deg v hvN hvr0 with ⟨hi, _⟩ | ⟨ho, hne1⟩
      · exact Or.inl ⟨hv_in.trans hi, hv_out_pos⟩
      · have hi_le := (inDeg_le_maxInDeg hvN).trans hBin.maxInDeg_le
        have hi_ne0 : DN.inDeg v ≠ 0 :=
          fun h0 => hvr0 (DN.eq_root_of_isRoot hNet.isRooted ⟨hvN, h0⟩)
        exact Or.inr ⟨by omega, by omega⟩
  have hfd_N₁ : ∀ T' : FinDigraph ℕ, T'.IsTree → T'.leaves = DT.leaves →
      (FirmlyDisplays N₁ T' ↔ FirmlyDisplays DN T') := by
    intro T' hT' hT'L
    constructor
    · rintro ⟨T₁, D, ι, hsub, hlm, hι⟩
      refine ⟨T₁, D, ι, hsub,
        ⟨⟨fun x hx => (Finset.mem_filter.mp (hN₁_verts ▸ hlm.isSubdigraph.verts_subset hx)).1,
          fun e he => ((hN₁_arcs e).mp (hlm.isSubdigraph.arcs_subset he)).1⟩,
        hlm.leaves_subset.trans (hN₁_L.symm ▸ hL)⟩, hι⟩
    · rintro ⟨T₁, D, ι, hsub, hlm, hι⟩
      have hT₁_ot := (hsub.isOutTree hT'.isOutTree).1
      have hD_ot := hι.isOutTree hT₁_ot
      have hDL : D.leaves = DT.leaves := by
        rw [← hι.leaves_eq, (hsub.isOutTree hT'.isOutTree).2.1, hT'L]
      have hD_sub_R : D.verts ⊆ R := by
        intro x hx
        obtain ⟨ℓ, hℓD, hxℓ⟩ := hD_ot.isDAG.exists_leaf_reaches hx
        have hℓT : ℓ ∈ DT.leaves := hDL ▸ hℓD
        have hxN : x ∈ DN.verts := hlm.isSubdigraph.verts_subset hx
        have hℓN : ℓ ∈ DN.verts := hlm.isSubdigraph.verts_subset (mem_leaves.mp hℓD).1
        have hpathN : Relation.ReflTransGen DN.toDigraph.Adj x ℓ := by
          have hp := hxℓ.path
          clear hℓD hxℓ hℓT hℓN
          induction hp with
          | refl => exact .refl
          | tail _ h2 ih => exact ih.tail (hlm.isSubdigraph.arcs_subset h2)
        exact Finset.mem_filter.mpr ⟨hxN, ℓ, hℓT, ⟨hxN, hℓN, hpathN⟩⟩
      refine ⟨T₁, D, ι, hsub, ⟨⟨fun x hx => hN₁_verts ▸ hD_sub_R hx,
        fun e he => (hN₁_arcs e).mpr ⟨hlm.isSubdigraph.arcs_subset he,
          hD_sub_R (D.fst_mem_verts he), hD_sub_R (D.snd_mem_verts he)⟩⟩,
        by rw [hDL, hN₁_L]⟩, hι⟩
  obtain ⟨hv1, hv2, hNet', hBin', hL', hTE', hsw', hfd'⟩ :=
    pruneBCPair_spec hL2 hN₁_val hΓ₁_val hInv₁ hTE₁
  refine ⟨hv1, hv2, hNet', hBin', hL', hTE', hsw'.trans hsw₁, ?_⟩
  constructor
  · rintro ⟨M', T', hM'res, hTres, hfd⟩
    have hEq : M' = _ := (isBinaryResolution_iff_eq_of_isBinary hBin').mp hM'res
    subst hEq
    obtain ⟨hT'_tree, _, hT'L⟩ := hTres.isTree hT
    exact ⟨DN, T', (isBinaryResolution_iff_eq_of_isBinary hBin).mpr rfl, hTres,
      (hfd_N₁ T' hT'_tree hT'L).mp ((hfd' T' hT'_tree).mp hfd)⟩
  · rintro ⟨M, T', hMres, hTres, hfd⟩
    have hEq : M = DN := (isBinaryResolution_iff_eq_of_isBinary hBin).mp hMres
    subst hEq
    obtain ⟨hT'_tree, _, hT'L⟩ := hTres.isTree hT
    exact ⟨_, T', (isBinaryResolution_iff_eq_of_isBinary hBin').mpr rfl, hTres,
      (hfd' T' hT'_tree).mpr ((hfd_N₁ T' hT'_tree hT'L).mpr hfd)⟩

end Papers.arxiv_2511_20771
