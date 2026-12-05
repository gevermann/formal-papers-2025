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

public import Papers.arxiv_2511_20771.PolyReduceGadget

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Stretching Stage for Theorem 1 (`thm:stc`)

This module implements Stage 1 of the polynomial-time reduction for
**Theorem 1 (`thm:stc`, `main.tex:1082-1101`)** on `Cslib.Complexity.Graph`:

* `insertPathBelowGraph`: executable path insertion below `v` in an out-tree `Γ`, matching
  `insertPathBelow` (`StretchScanwidth.lean`).
* `stretchStepPair`, `stretchAllPair`: stretches every vertex of out-degree `≥ 3` in polynomial
  time, yielding `IsStretched`, `IsTreeExtension`, and `sw_{N'}(Γ') ≤ sw_N(Γ) + 2 * Δ⁺(N)`.
-/

public section

namespace Papers.arxiv_2511_20771

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FinDigraph

/-! ### Executable Path Insertion Below a Vertex in an Out-Tree -/

/-- Executable path insertion below `v` in an out-tree `Γ` (matching `insertPathBelow`). -/
def insertPathBelowGraph (Γ : Graph) (v : ℕ) (P : List ℕ) : Graph :=
  if P.isEmpty then Γ
  else
    let p0 := P.headD 0
    let pLast := P.reverse.headD 0
    { vertices := Γ.distinctVertices ++ P
      edges :=
        (v, p0) ::
        (((distinctArcs Γ).filter fun e => !(e.1 == v)) ++
         (P.zip P.tail) ++
         ((outNeighborsList Γ v).map fun q => (pLast, q))) }

private theorem computableInPolyTime_insertPathBelowGraph :
    ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => insertPathBelowGraph p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) (encList encNat)) encGraph := by
  unfold insertPathBelowGraph
  let encP := encPair (encPair encGraph encNat) (encList encNat)
  let encArc := encPair encNat encNat
  have hΓ : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.1.1) encP encGraph :=
    (fst _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.1.2) encP encNat :=
    (snd _ _).comp (fst _ _)
  have hP : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.2) encP (encList encNat) :=
    snd _ _
  have hp0 : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.2.headD 0) encP encNat :=
    listHeadDWithInput hP (const 0)
  have hpLast : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.2.reverse.headD 0)
      encP encNat := listHeadDWithInput ((listReverse encNat).comp hP) (const 0)
  have hverts : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ =>
      p.1.1.distinctVertices ++ p.2) encP (encList encNat) := by
    simpa only [Function.comp_def] using
      (listAppend encNat).comp ((Graph.computableInPolyTime_distinctVertices.comp hΓ).prod hP)
  have hfilt : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ =>
      (distinctArcs p.1.1).filter fun e => !(e.1 == p.1.2)) encP (encList encArc) :=
    filterWithInput (computableInPolyTime_distinctArcs.comp hΓ)
      (bool_not.comp (beq ((fst encNat encNat).comp (snd _ _)) (hv.comp (fst _ _))))
  have hzip : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.2.zip p.2.tail)
      encP (encList encArc) := by
    simpa only [Function.comp_def] using
      (zip encNat encNat).comp (hP.prod ((listTail encNat).comp hP))
  have hout : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ =>
      (outNeighborsList p.1.1 p.1.2).map fun q => (p.2.reverse.headD 0, q))
      encP (encList encArc) :=
    mapWithInput (computableInPolyTime_outNeighborsList_comp hΓ hv)
      ((hpLast.comp (fst _ _)).prod (snd _ _))
  have hedges : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ =>
      (p.1.2, p.2.headD 0) ::
        (((distinctArcs p.1.1).filter fun e => !(e.1 == p.1.2)) ++
         (p.2.zip p.2.tail) ++
         ((outNeighborsList p.1.1 p.1.2).map fun q => (p.2.reverse.headD 0, q))))
      encP (encList encArc) := by
    simpa only [Function.comp_def] using (cons encArc).comp ((hv.prod hp0).prod
      ((listAppend encArc).comp (((listAppend encArc).comp (hfilt.prod hzip)).prod hout)))
  exact ((listIsEmpty' encNat).comp hP).ite hΓ (encGraph_mk_polyTime hverts hedges)

private theorem insertPathBelow_verts_explicit {Γ : FinDigraph ℕ} {v : ℕ} {P : List ℕ}
    (hv : v ∈ Γ.verts) (hnd : P.Nodup) (hfresh : ∀ x ∈ P, x ∉ Γ.verts) :
    (insertPathBelow Γ v P hv hnd hfresh).verts = Γ.verts ∪ P.toFinset := by
  induction P generalizing Γ v with
  | nil => simp [insertPathBelow_nil]
  | cons p0 rest ih =>
    have hp0 : p0 ∉ Γ.verts := hfresh p0 List.mem_cons_self
    obtain ⟨hp0_not, hnd_r⟩ := List.nodup_cons.mp hnd
    have hfresh_r : ∀ x ∈ rest, x ∉ (insertOneBelow Γ v p0 hv hp0).verts := by
      intro x hx hmem
      rw [insertOneBelow_verts] at hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxΓ
      · exact hp0_not hx
      · exact hfresh x (List.mem_cons_of_mem _ hx) hxΓ
    change (insertPathBelow (insertOneBelow Γ v p0 hv hp0) p0 rest
      (Finset.mem_insert_self _ _) hnd_r hfresh_r).verts = _
    rw [ih (Finset.mem_insert_self _ _) hnd_r hfresh_r, insertOneBelow_verts, List.toFinset_cons]
    ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto

private theorem insertPathBelow_arcs_explicit {Γ : FinDigraph ℕ} {v : ℕ} {p0 : ℕ} {rest : List ℕ}
    (hv : v ∈ Γ.verts) (hnd : (p0 :: rest).Nodup)
    (hfresh : ∀ x ∈ p0 :: rest, x ∉ Γ.verts) :
    (insertPathBelow Γ v (p0 :: rest) hv hnd hfresh).arcs =
      insert (v, p0)
        ((Γ.arcs \ Γ.outArcs v) ∪ ((p0 :: rest).zip rest).toFinset ∪
          (Γ.outNeighbors v).image fun q => ((p0 :: rest).reverse.headD 0, q)) := by
  induction rest generalizing Γ v p0 with
  | nil =>
    have h1 : insertPathBelow Γ v [p0] hv hnd hfresh =
        insertOneBelow Γ v p0 hv (hfresh p0 List.mem_cons_self) := rfl
    rw [h1, insertOneBelow_arcs]; simp
  | cons p1 rest ih =>
    have hp0 : p0 ∉ Γ.verts := hfresh p0 List.mem_cons_self
    obtain ⟨hp0_not, hnd_r⟩ := List.nodup_cons.mp hnd
    have hfresh_r : ∀ x ∈ p1 :: rest, x ∉ (insertOneBelow Γ v p0 hv hp0).verts := by
      intro x hx hmem
      rw [insertOneBelow_verts] at hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxΓ
      · exact hp0_not hx
      · exact hfresh x (List.mem_cons_of_mem _ hx) hxΓ
    change (insertPathBelow (insertOneBelow Γ v p0 hv hp0) p0 (p1 :: rest)
      (Finset.mem_insert_self _ _) hnd_r hfresh_r).arcs = _
    rw [ih (Finset.mem_insert_self _ _) hnd_r hfresh_r]
    have h1_out : (insertOneBelow Γ v p0 hv hp0).outNeighbors p0 = Γ.outNeighbors v := by
      ext q
      simp only [mem_outNeighbors, insertOneBelow_arcs, Finset.mem_insert, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro (⟨hEq, _⟩ | ⟨hN, _⟩ | ⟨q', hq', _, rfl⟩)
        · exact absurd (hEq ▸ hv) hp0
        · exact absurd (Γ.fst_mem_verts hN) hp0
        · exact hq'
      · intro hq; exact Or.inr (Or.inr ⟨q, hq, trivial, rfl⟩)
    have h1_sdiff : (insertOneBelow Γ v p0 hv hp0).arcs \
        (insertOneBelow Γ v p0 hv hp0).outArcs p0 =
        insert (v, p0) (Γ.arcs \ Γ.outArcs v) := by
      ext e
      simp only [Finset.mem_sdiff, mem_outArcs, insertOneBelow_arcs, Finset.mem_insert,
        Finset.mem_union,
        Finset.mem_image, mem_outArcs]
      constructor
      · rintro ⟨h1 | h2 | ⟨q, _, rfl⟩, hnot⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exfalso; exact hnot ⟨Or.inr (Or.inr ⟨q, ‹_›, rfl⟩), rfl⟩
      · rintro (rfl | ⟨hN, hno⟩)
        · refine ⟨Or.inl rfl, fun ⟨_, hEq⟩ => hp0 (hEq ▸ hv)⟩
        · refine ⟨Or.inr (Or.inl ⟨hN, hno⟩), fun ⟨_, hEq⟩ => hp0 (hEq ▸ Γ.fst_mem_verts hN)⟩
    have hrev : (p0 :: p1 :: rest).reverse.headD 0 = (p1 :: rest).reverse.headD 0 := by
      rw [List.reverse_cons]
      cases h : (p1 :: rest).reverse with
      | nil => exact absurd (congrArg List.length h) (by simp)
      | cons a l => simp
    rw [h1_out, h1_sdiff, hrev, List.zip_cons_cons, List.toFinset_cons]
    ext e
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto

theorem insertPathBelowGraph_spec {Γ : Graph} {v : ℕ} {P : List ℕ}
    (hΓv : IsValidDigraph Γ) (hv : v ∈ (graphToFinDigraph Γ).verts)
    (hnd : P.Nodup) (hfresh : ∀ x ∈ P, x ∉ (graphToFinDigraph Γ).verts) :
    IsValidDigraph (insertPathBelowGraph Γ v P) ∧
    graphToFinDigraph (insertPathBelowGraph Γ v P) =
      insertPathBelow (graphToFinDigraph Γ) v P hv hnd hfresh := by
  cases P with
  | nil =>
    exact ⟨hΓv, rfl⟩
  | cons p0 rest =>
    have hPne : (p0 :: rest).isEmpty = false := rfl
    set G' := insertPathBelowGraph Γ v (p0 :: rest)
    have hpLast_mem : (p0 :: rest).reverse.headD 0 ∈ p0 :: rest := by
      cases h : (p0 :: rest).reverse with
      | nil => exact absurd (congrArg List.length h) (by simp)
      | cons a l =>
        have ha : a ∈ (p0 :: rest).reverse := h ▸ List.mem_cons_self
        exact List.mem_reverse.mp ha
    have hv_G : v ∈ Γ.distinctVertices :=
      Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp hv)
    have hval : IsValidDigraph G' := by
      intro e he
      simp only [G', insertPathBelowGraph, hPne, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.mem_cons, List.mem_append, List.mem_filter, List.mem_map,
        Bool.not_eq_true', beq_eq_false_iff_ne] at he
      have hG'_v : G'.vertices = Γ.distinctVertices ++ p0 :: rest := by
        simp [G', insertPathBelowGraph, hPne]
      rw [hG'_v]
      rcases he with rfl | ((⟨heA, _⟩ | hzip) | ⟨q, hq, rfl⟩)
      · exact ⟨List.mem_append_left _ hv_G, List.mem_append_right _ List.mem_cons_self,
          fun h => hfresh p0 List.mem_cons_self ((by exact h : v = p0) ▸ hv)⟩
      · have hA := mem_distinctArcs.mp heA
        exact ⟨List.mem_append_left _ (Graph.mem_distinctVertices.mpr
            (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph Γ).fst_mem_verts hA))),
          List.mem_append_left _ (Graph.mem_distinctVertices.mpr
            (mem_graphToFinDigraph_verts.mp ((graphToFinDigraph Γ).snd_mem_verts hA))),
          (graphToFinDigraph Γ).loopless hA⟩
      · have h1 := List.of_mem_zip hzip
        refine ⟨List.mem_append_right _ h1.1, List.mem_append_right _ (List.mem_cons_of_mem _ h1.2),
          ?_⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hzip
        simp only [List.length_zip, List.tail_cons, List.length_cons] at hi
        simp only [List.getElem_zip] at heq
        rw [← heq]
        have hnd_get := List.nodup_iff_injective_getElem.mp hnd
        intro hloop
        have hi1 : i < (p0 :: rest).length := by simp only [List.length_cons]; omega
        have hi2 : i + 1 < (p0 :: rest).length := by simp only [List.length_cons]; omega
        have hidx : (⟨i, hi1⟩ : Fin (p0 :: rest).length) = ⟨i + 1, hi2⟩ :=
          hnd_get (by simpa [List.getElem_cons_succ] using hloop)
        have hval_eq := congrArg Fin.val hidx
        dsimp only at hval_eq; omega
      · have hqN := (graphToFinDigraph Γ).snd_mem_verts
          (mem_outNeighbors.mp (mem_outNeighborsList.mp hq))
        exact ⟨List.mem_append_right _ hpLast_mem,
          List.mem_append_left _ (Graph.mem_distinctVertices.mpr
            (mem_graphToFinDigraph_verts.mp hqN)),
          fun h => hfresh _ hpLast_mem ((by exact h : (p0 :: rest).reverse.headD 0 = q) ▸ hqN)⟩
    refine ⟨hval, FinDigraph.ext ?_ ?_⟩
    · ext x
      rw [mem_graphToFinDigraph_verts, insertPathBelow_verts_explicit hv hnd hfresh]
      simp only [G', insertPathBelowGraph, hPne, Bool.false_eq_true, ↓reduceIte,
        List.mem_append, Graph.mem_distinctVertices, ← mem_graphToFinDigraph_verts,
        Finset.mem_union, List.mem_toFinset]
    · ext e
      rw [mem_graphToFinDigraph_arcs_of_valid hval, insertPathBelow_arcs_explicit hv hnd hfresh]
      simp only [G', insertPathBelowGraph, hPne, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.mem_append, List.mem_filter, List.mem_map, Bool.not_eq_true',
        beq_eq_false_iff_ne, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
        mem_outArcs, List.mem_toFinset, Finset.mem_image, mem_distinctArcs,
        mem_outNeighborsList, List.headD_cons]
      constructor
      · rintro (rfl | ((⟨hA, hne⟩ | hz) | ⟨q, hq, rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl ⟨hA, fun h => hne h.2⟩))
        · exact Or.inr (Or.inl (Or.inr hz))
        · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
      · rintro (rfl | ((⟨hA, hno⟩ | hz) | ⟨q, hq, rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl ⟨hA, fun h => hno ⟨hA, h⟩⟩))
        · exact Or.inr (Or.inl (Or.inr hz))
        · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)

/-! ### Stage 1: Executable Stretching Loop -/

/-- One stretching step on `(N, Γ)` for original vertex `v` at index `idx`. -/
def stretchStepPair (base0 stride : ℕ) (state : Graph × Graph) (vi : ℕ × ℕ) : Graph × Graph :=
  let N := state.1
  let Γ := state.2
  let v := vi.1
  let idx := vi.2
  let ch := outNeighborsList N v
  if decide (3 ≤ ch.length) then
    let d := ch.length
    let base := base0 + idx * stride
    let P := (gadgetVertList d).map fun g => allocGadgetVert base d g
    let N' : Graph :=
      { vertices := N.distinctVertices ++ P
        edges := ((distinctArcs N).filter fun e => !(e.1 == v)) ++
          stretchGadgetArcsList v base ch }
    let Γ' := insertPathBelowGraph Γ v P
    (N', Γ')
  else (N, Γ)

/-- Stage 1: stretch every vertex of out-degree `≥ 3` in `(N, Γ)` in polynomial time. -/
def stretchAllPair (N Γ : Graph) : Graph × Graph :=
  let base0 := freshVert N
  let n := N.distinctVertices.length
  let stride := 8 * (n + 1) * (n + 1)
  N.distinctVertices.zipIdx.foldl (stretchStepPair base0 stride) (N, Γ)

private theorem computableInPolyTime_stretchStepPair :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) =>
      stretchStepPair q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encNat encUnary) (encPair encGraph encGraph))
        (encPair encNat encUnary))
      (encPair encGraph encGraph) := by
  unfold stretchStepPair
  let encPar := encPair encNat encUnary
  let encSt := encPair encGraph encGraph
  let encVi := encPair encNat encUnary
  let encQ := encPair (encPair encPar encSt) encVi
  let encArc := encPair encNat encNat
  have hbase0 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) => q.1.1.1)
      encQ encNat := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hstride : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) => q.1.1.2)
      encQ encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hN : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) => q.1.2.1)
      encQ encGraph := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hΓ : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) => q.1.2.2)
      encQ encGraph := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hv : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) => q.2.1)
      encQ encNat := (fst _ _).comp (snd _ _)
  have hidx : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) => q.2.2)
      encQ encUnary := (snd _ _).comp (snd _ _)
  have hch := computableInPolyTime_outNeighborsList_comp hN hv
  have hd : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) =>
      (outNeighborsList q.1.2.1 q.2.1).length) encQ encUnary := (length_list encNat).comp hch
  have hbase : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) =>
      q.1.1.1 + q.2.2 * q.1.1.2) encQ encNat :=
    binary_add' hbase0 (unary_to_binary.comp (unary_mul' hidx hstride))
  have hP : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) =>
      (gadgetVertList (outNeighborsList q.1.2.1 q.2.1).length).map fun g =>
        allocGadgetVert (q.1.1.1 + q.2.2 * q.1.1.2) (outNeighborsList q.1.2.1 q.2.1).length g)
      encQ (encList encNat) :=
    mapWithInput (computableInPolyTime_gadgetVertList.comp hd)
      (computableInPolyTime_allocGadgetVert (hbase.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _))
  have hN'_v : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) =>
      q.1.2.1.distinctVertices ++
        (gadgetVertList (outNeighborsList q.1.2.1 q.2.1).length).map fun g =>
          allocGadgetVert (q.1.1.1 + q.2.2 * q.1.1.2) (outNeighborsList q.1.2.1 q.2.1).length g)
      encQ (encList encNat) := by
    simpa only [Function.comp_def] using
      (listAppend encNat).comp ((Graph.computableInPolyTime_distinctVertices.comp hN).prod hP)
  have hN'_e1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) =>
      (distinctArcs q.1.2.1).filter fun e => !(e.1 == q.2.1)) encQ (encList encArc) :=
    filterWithInput (computableInPolyTime_distinctArcs.comp hN)
      (bool_not.comp (beq ((fst encNat encNat).comp (snd _ _)) (hv.comp (fst _ _))))
  have hN'_e2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) =>
      stretchGadgetArcsList q.2.1 (q.1.1.1 + q.2.2 * q.1.1.2) (outNeighborsList q.1.2.1 q.2.1))
      encQ (encList encArc) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_stretchGadgetArcsList.comp ((hv.prod hbase).prod hch)
  have hN'_e : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) =>
      ((distinctArcs q.1.2.1).filter fun e => !(e.1 == q.2.1)) ++
        stretchGadgetArcsList q.2.1 (q.1.1.1 + q.2.2 * q.1.1.2) (outNeighborsList q.1.2.1 q.2.1))
      encQ (encList encArc) := by
    simpa only [Function.comp_def] using (listAppend encArc).comp (hN'_e1.prod hN'_e2)
  have hN' := encGraph_mk_polyTime hN'_v hN'_e
  have hΓ' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (Graph × Graph)) × (ℕ × ℕ) =>
      insertPathBelowGraph q.1.2.2 q.2.1
        ((gadgetVertList (outNeighborsList q.1.2.1 q.2.1).length).map fun g =>
          allocGadgetVert (q.1.1.1 + q.2.2 * q.1.1.2) (outNeighborsList q.1.2.1 q.2.1).length g))
      encQ encGraph := by
    simpa only [Function.comp_def] using
      computableInPolyTime_insertPathBelowGraph.comp ((hΓ.prod hv).prod hP)
  exact (unary_le' (const 3) hd).ite (hN'.prod hΓ') (hN.prod hΓ)

private theorem stretchAllPair_prefix_bounds (N₀ Γ₀ : Graph) (i : ℕ)
    (hi : i ≤ N₀.distinctVertices.length) :
    let base0 := freshVert N₀
    let n := N₀.distinctVertices.length
    let stride := 8 * (n + 1) * (n + 1)
    let st := (N₀.distinctVertices.zipIdx.take i).foldl (stretchStepPair base0 stride) (N₀, Γ₀)
    let bMax := max (encGraph N₀).length (encGraph Γ₀).length +
      (encNat base0).length + n * stride + 1
    st.1.vertices.length ≤ N₀.vertices.length + i * stride ∧
    st.1.edges.length ≤ N₀.edges.length + i * (2 * stride + 2) ∧
    st.2.vertices.length ≤ Γ₀.vertices.length + i * stride ∧
    st.2.edges.length ≤ Γ₀.edges.length + i * stride ∧
    (∀ u ∈ st.1.vertices, u < base0 + i * stride) ∧
    (∀ u ∈ st.1.vertices, u.size ≤ bMax) ∧
    (∀ e ∈ st.1.edges, e.1.size ≤ bMax ∧ e.2.size ≤ bMax) ∧
    (∀ u ∈ st.2.vertices, u.size ≤ bMax) ∧
    (∀ e ∈ st.2.edges, e.1.size ≤ bMax ∧ e.2.size ≤ bMax) ∧
    (∀ j, i ≤ j → (hj : j < N₀.distinctVertices.length) →
      ∀ w ∈ outNeighborsList st.1 (N₀.distinctVertices[j]'hj),
        w ∈ N₀.distinctVertices) := by
  dsimp only
  set base0 := freshVert N₀
  set n := N₀.distinctVertices.length
  set stride := 8 * (n + 1) * (n + 1)
  set bMax := max (encGraph N₀).length (encGraph Γ₀).length +
    (encNat base0).length + n * stride + 1
  have hsize_lt : ∀ x, x < base0 + n * stride → x.size ≤ bMax := fun x hx => by
    have h1 := Nat.size_le_size (le_of_lt hx)
    have h2 := nat_size_add_le base0 (n * stride)
    have h3 : (n * stride).size ≤ n * stride := Nat.size_le.mpr Nat.lt_two_pow_self
    have h0 : base0.size = (encNat base0).length := (length_encNat_eq_size base0).symm
    omega
  induction i with
  | zero =>
    simp only [List.take_zero, List.foldl_nil, Nat.zero_mul, Nat.add_zero]
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; have := List.le_sum_of_mem hu; unfold base0; rw [freshVert_eq_sum_succ]; omega
    · intro u hu; have := vert_size_le_encGraph hu; omega
    · intro e he; have := edge_size_le_encGraph he; omega
    · intro u hu; have := vert_size_le_encGraph hu; omega
    · intro e he; have := edge_size_le_encGraph he; omega
    · intro j _ hj w hw
      exact Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp
        ((graphToFinDigraph N₀).snd_mem_verts (mem_outNeighbors.mp (mem_outNeighborsList.mp hw))))
  | succ i ih =>
    have hi_lt : i < n := hi
    obtain ⟨hNv, hNe, hΓv, hΓe, hNlt, hNvb, hNeb, hΓvb, hΓeb, hout_old⟩ := ih (Nat.le_of_succ_le hi)
    set st := (N₀.distinctVertices.zipIdx.take i).foldl (stretchStepPair base0 stride) (N₀, Γ₀)
    have htake : N₀.distinctVertices.zipIdx.take (i + 1) =
        N₀.distinctVertices.zipIdx.take i ++ [(N₀.distinctVertices[i]'hi_lt, i)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.getElem_zipIdx]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set v := N₀.distinctVertices[i]'hi_lt
    set ch := outNeighborsList st.1 v
    by_cases h3 : 3 ≤ ch.length
    · set base := base0 + i * stride
      set P := (gadgetVertList ch.length).map fun g => allocGadgetVert base ch.length g
      set N_raw : Graph :=
        { vertices := st.1.distinctVertices ++ P
          edges := ((distinctArcs st.1).filter fun e => !(e.1 == v)) ++
            stretchGadgetArcsList v base ch }
      set Γ_raw : Graph := insertPathBelowGraph st.2 v P
      have hstep_eq : stretchStepPair base0 stride st (v, i) = (N_raw, Γ_raw) := by
        have h3' : 3 ≤ (outNeighborsList st.1 v).length := h3
        unfold stretchStepPair; dsimp only; simp only [decide_eq_true_eq, h3', ↓reduceIte]; rfl
      rw [hstep_eq]; dsimp only
      have hch_sub : ∀ w ∈ ch, w ∈ N₀.distinctVertices := hout_old i le_rfl hi_lt
      have hch_len : ch.length ≤ n := by
        have hsub : ch.toFinset ⊆ N₀.distinctVertices.toFinset := fun w hw =>
          List.mem_toFinset.mpr (hch_sub w (List.mem_toFinset.mp hw))
        have h1 := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup (nodup_outNeighborsList _ _),
          List.toFinset_card_of_nodup N₀.nodup_distinctVertices] at h1
        exact h1
      have h8_le : 8 * (ch.length + 1) * (ch.length + 1) ≤ stride := by
        have h2 : (ch.length + 1) * (ch.length + 1) ≤ (n + 1) * (n + 1) :=
          Nat.mul_le_mul (Nat.add_le_add_right hch_len 1) (Nat.add_le_add_right hch_len 1)
        dsimp only [stride]; nlinarith
      have hP_len : P.length ≤ stride := by
        simp only [P, List.length_map]
        exact (length_gadgetVertList_le ch.length).trans h8_le
      have hP_lt : ∀ x ∈ P, x < base0 + (i + 1) * stride := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        have hr := (gadgetRank_lt h3 ((mem_gadgetVertList_iff h3).mp hg)).trans_le h8_le
        rw [allocGadgetVert_eq_add]
        have hmul : (i + 1) * stride = i * stride + stride := by ring
        dsimp only [base]; omega
      have hP_ge : ∀ x ∈ P, base0 + i * stride ≤ x := by
        intro x hx; obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
        rw [allocGadgetVert_eq_add]; dsimp only [base]; omega
      have hP_sz : ∀ x ∈ P, x.size ≤ bMax := fun x hx =>
        hsize_lt x ((hP_lt x hx).trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right stride hi) _))
      have hNdv_len := length_distinctVertices_le st.1
      have hNda_len := length_distinctArcs_le st.1
      have hΓdv_len := length_distinctVertices_le st.2
      have hΓda_len := length_distinctArcs_le st.2
      have hga_len : (stretchGadgetArcsList v base ch).length ≤ 2 * stride + 2 := by
        have h1 := stretchGadgetArcsList_length_le v base ch
        rw [sq] at h1; linarith
      have hPne : P.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        exact ⟨allocGadgetVert base ch.length (.u 2 1), List.mem_map.mpr
          ⟨.u 2 1, (mem_gadgetVertList_iff h3).mpr (Or.inl (by omega)), rfl⟩⟩
      have hΓe_split : ((distinctArcs st.2).filter fun e => !(e.1 == v)).length +
          (outNeighborsList st.2 v).length = (distinctArcs st.2).length := by
        have hlen_out : (outNeighborsList st.2 v).length =
            ((distinctArcs st.2).filter fun e => e.1 == v).length := by
          simp [outNeighborsList_eq_map, outArcsList_eq_filter]
        rw [hlen_out, Nat.add_comm]
        exact length_filter_add_not (fun e : ℕ × ℕ => e.1 == v) (distinctArcs st.2)
      have hga_sz : ∀ e ∈ stretchGadgetArcsList v base ch, e.1.size ≤ bMax ∧ e.2.size ≤ bMax := by
        intro e he
        have he' := List.mem_toFinset.mpr he
        rw [stretchGadgetArcsList_toFinset v base ch h3, mem_stretchGadgetArcs_iff h3] at he'
        obtain ⟨x, y, hx, hy, rfl⟩ := he'
        have hy_val := stretchSucc_valid h3 hx hy
        constructor
        · rcases x with ⟨⟩ | g
          · exact hsize_lt v (by
              have hv0 : v ∈ N₀.vertices := Graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
              have := List.le_sum_of_mem hv0; unfold base0; rw [freshVert_eq_sum_succ]; omega)
          · exact hP_sz _ (List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff h3).mpr hx, rfl⟩)
        · rcases y with g | m
          · exact hP_sz _ (List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff h3).mpr hy_val, rfl⟩)
          · simp only [mapTgt_inr]
            have hm : ch.get m ∈ N₀.distinctVertices := hch_sub _ (List.get_mem ..)
            have := vert_size_le_encGraph (Graph.mem_distinctVertices.mp hm)
            omega
      have hP_head_sz : (P.headD 0).size ≤ bMax := by
        cases hPeq : P with
        | nil => simp
        | cons a l => exact hP_sz a (hPeq ▸ List.mem_cons_self)
      have hP_last_sz : (P.reverse.headD 0).size ≤ bMax := by
        cases hPeq : P.reverse with
        | nil => simp
        | cons a l =>
          exact hP_sz a (List.mem_reverse.mp (hPeq ▸ List.mem_cons_self))
      have hmul_s : (i + 1) * stride = i * stride + stride := by ring
      have hmul_e : (i + 1) * (2 * stride + 2) = i * (2 * stride + 2) + (2 * stride + 2) := by ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [N_raw, List.length_append]; omega
      · simp only [N_raw, List.length_append]
        have hf := List.length_filter_le (fun e : ℕ × ℕ => !(e.1 == v)) (distinctArcs st.1)
        omega
      · simp only [Γ_raw, insertPathBelowGraph, hPne, Bool.false_eq_true, ↓reduceIte,
          List.length_append]
        omega
      · have hlen_zip : (P.zip P.tail).length = P.length - 1 := by
          rw [List.length_zip, List.length_tail]; exact Nat.min_eq_right (Nat.sub_le _ _)
        have hlen_out : ((outNeighborsList st.2 v).map fun q => (P.reverse.headD 0, q)).length =
            (outNeighborsList st.2 v).length := List.length_map _
        have hP_pos : 1 ≤ P.length := by
          cases hPeq : P with
          | nil => simp [hPeq] at hPne
          | cons _ _ => simp
        simp only [Γ_raw, insertPathBelowGraph, hPne, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.length_append, hlen_zip, hlen_out]
        omega
      · intro u hu
        rcases List.mem_append.mp hu with hu1 | hu2
        · exact (hNlt u (Graph.mem_distinctVertices.mp hu1)).trans_le
            (Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.le_succ i)) _)
        · exact hP_lt u hu2
      · intro u hu
        rcases List.mem_append.mp hu with hu1 | hu2
        · exact hNvb u (Graph.mem_distinctVertices.mp hu1)
        · exact hP_sz u hu2
      · intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact hNeb e (mem_graphToFinDigraph_arcs.mp (mem_distinctArcs.mp
            (List.mem_filter.mp he1).1)).1
        · exact hga_sz e he2
      · intro u hu
        simp only [Γ_raw, insertPathBelowGraph, hPne, Bool.false_eq_true, ↓reduceIte,
          List.mem_append] at hu
        rcases hu with hu1 | hu2
        · exact hΓvb u (Graph.mem_distinctVertices.mp hu1)
        · exact hP_sz u hu2
      · intro e he
        simp only [Γ_raw, insertPathBelowGraph, hPne, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.mem_append, List.mem_filter, List.mem_map] at he
        rcases he with rfl | ((⟨heA, _⟩ | hz) | ⟨q, hq, rfl⟩)
        · exact ⟨hsize_lt v (by
            have hv0 := Graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
            have := List.le_sum_of_mem hv0; unfold base0; rw [freshVert_eq_sum_succ]; omega),
              hP_head_sz⟩
        · exact hΓeb e (mem_graphToFinDigraph_arcs.mp (mem_distinctArcs.mp heA)).1
        · have h1 := List.of_mem_zip hz
          exact ⟨hP_sz _ h1.1, hP_sz _ (List.mem_of_mem_tail h1.2)⟩
        · have hqV := mem_graphToFinDigraph_verts.mp
            ((graphToFinDigraph st.2).snd_mem_verts
              (mem_outNeighbors.mp (mem_outNeighborsList.mp hq)))
          exact ⟨hP_last_sz, hΓvb q hqV⟩
      · intro j hj hjlt w hw
        have hwA := mem_graphToFinDigraph_arcs.mp (mem_outNeighbors.mp (mem_outNeighborsList.mp hw))
        rcases List.mem_append.mp hwA.1 with h1 | h2
        · have hA := mem_distinctArcs.mp (List.mem_filter.mp h1).1
          exact hout_old j (Nat.le_of_succ_le hj) hjlt w
            (mem_outNeighborsList.mpr (mem_outNeighbors.mpr hA))
        · exfalso
          have h2' := List.mem_toFinset.mpr h2
          rw [stretchGadgetArcsList_toFinset v base ch h3, mem_stretchGadgetArcs_iff h3] at h2'
          obtain ⟨x, y, hx, _, hEq⟩ := h2'
          have hsrc := congrArg Prod.fst hEq
          rcases x with ⟨⟩ | g
          · simp only [mapSrc_inl] at hsrc
            have hnd := List.nodup_iff_injective_getElem.mp N₀.nodup_distinctVertices
            have hidx : (⟨i, hi_lt⟩ : Fin N₀.distinctVertices.length) = ⟨j, hjlt⟩ := hnd hsrc.symm
            have hval_eq := congrArg Fin.val hidx
            dsimp only at hval_eq; omega
          · simp only [mapSrc_inr] at hsrc
            have hge := hP_ge _ (List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff h3).mpr hx, rfl⟩)
            have hvj : N₀.distinctVertices[j]'hjlt ∈ N₀.vertices :=
              Graph.mem_distinctVertices.mp (List.getElem_mem hjlt)
            have hlt : N₀.distinctVertices[j]'hjlt < base0 := by
              have := List.le_sum_of_mem hvj; unfold base0; rw [freshVert_eq_sum_succ]; omega
            omega
    · have hstep_eq : stretchStepPair base0 stride st (v, i) = st := by
        have h3' : ¬ 3 ≤ (outNeighborsList st.1 v).length := h3
        unfold stretchStepPair; dsimp only; simp only [decide_eq_true_eq, h3', ↓reduceIte]
      rw [hstep_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, hNvb, hNeb, hΓvb, hΓeb, ?_⟩
      · exact hNv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.le_succ i)) _)
      · exact hNe.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _)
      · exact hΓv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.le_succ i)) _)
      · exact hΓe.trans (Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.le_succ i)) _)
      · intro u hu
        exact (hNlt u hu).trans_le
          (Nat.add_le_add_left (Nat.mul_le_mul_right stride (Nat.le_succ i)) _)
      · intro j hj hjlt w hw
        exact hout_old j (Nat.le_of_succ_le hj) hjlt w hw

theorem computableInPolyTime_stretchAllPair :
    ComputableInPolyTime (fun p : Graph × Graph => stretchAllPair p.1 p.2)
      (encPair encGraph encGraph) (encPair encGraph encGraph) := by
  unfold stretchAllPair
  let encP := encPair encGraph encGraph
  have hN : ComputableInPolyTime (fun p : Graph × Graph => p.1) encP encGraph := fst _ _
  have hΓ : ComputableInPolyTime (fun p : Graph × Graph => p.2) encP encGraph := snd _ _
  have hbase0 : ComputableInPolyTime (fun p : Graph × Graph => freshVert p.1) encP encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_freshVert.comp hN
  have hdv : ComputableInPolyTime (fun p : Graph × Graph => p.1.distinctVertices)
      encP (encList encNat) := by
    simpa only [Function.comp_def] using Graph.computableInPolyTime_distinctVertices.comp hN
  have hn : ComputableInPolyTime (fun p : Graph × Graph => p.1.distinctVertices.length)
      encP encUnary := by
    simpa only [Function.comp_def] using (length_list encNat).comp hdv
  have hstride : ComputableInPolyTime (fun p : Graph × Graph =>
      8 * (p.1.distinctVertices.length + 1) * (p.1.distinctVertices.length + 1)) encP encUnary :=
    unary_mul' (unary_mul' (const 8) (unary_add' hn (const 1))) (unary_add' hn (const 1))
  have hlist : ComputableInPolyTime (fun p : Graph × Graph => p.1.distinctVertices.zipIdx)
      encP (encList (encPair encNat encUnary)) := by
    simpa only [Function.comp_def] using (zipIdx encNat).comp hdv
  obtain ⟨c0, d0, hc0⟩ := computableInPolyTime_freshVert.polyBounded_length.exists_le
  let S_fn : ℕ → ℕ := fun L => 8 * (L + 1) * (L + 1)
  let bMax_fn : ℕ → ℕ := fun L => L + c0 * (L + 1) ^ d0 + L * S_fn L + 1
  let gBound_fn : ℕ → ℕ := fun L =>
    (L + L * S_fn L) * (4 * bMax_fn L + 2) + 1 + (L + L * (2 * S_fn L + 2)) * (6 * bMax_fn L + 3)
  let B : Graph × Graph → ℕ := fun p => 3 * gBound_fn (encP p).length + 1
  have hB : PolyBounded (fun p => (encP p).length) B := by
    refine PolyBounded.of_forall_le (700 * (c0 + 10)) (d0 + 6) fun p => ?_
    set L := (encP p).length
    have hM1 : 1 ≤ L + 1 := Nat.succ_le_succ (Nat.zero_le L)
    have hp3 : (L + 1) ^ 3 ≤ (L + 1) ^ (d0 + 3) := Nat.pow_le_pow_right hM1 (by omega)
    have hpd : (L + 1) ^ d0 ≤ (L + 1) ^ (d0 + 3) := Nat.pow_le_pow_right hM1 (by omega)
    have hp1 : 1 ≤ (L + 1) ^ (d0 + 3) := Nat.one_le_pow _ _ hM1
    have hL1 : L + 1 ≤ (L + 1) ^ (d0 + 3) := by
      simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ d0 + 3 by omega)
    have hS : S_fn L = 8 * (L + 1) ^ 2 := by dsimp only [S_fn]; ring
    have hLS : L * S_fn L ≤ 8 * (L + 1) ^ 3 := by
      rw [hS]
      calc L * (8 * (L + 1) ^ 2) ≤ (L + 1) * (8 * (L + 1) ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.le_succ L)
        _ = 8 * (L + 1) ^ 3 := by ring
    have hb : bMax_fn L ≤ (c0 + 10) * (L + 1) ^ (d0 + 3) := by
      dsimp only [bMax_fn]
      have hc : c0 * (L + 1) ^ d0 ≤ c0 * (L + 1) ^ (d0 + 3) := Nat.mul_le_mul_left c0 hpd
      nlinarith
    have hA1 : L + L * S_fn L ≤ 9 * (L + 1) ^ 3 := by
      have : L ≤ (L + 1) ^ 3 := by nlinarith
      omega
    have hA2 : L + L * (2 * S_fn L + 2) ≤ 19 * (L + 1) ^ 3 := by
      have h1 : L * (2 * S_fn L + 2) = 2 * (L * S_fn L) + 2 * L := by ring
      have h2 : L ≤ (L + 1) ^ 3 := by nlinarith
      omega
    have hB1 : 4 * bMax_fn L + 2 ≤ 6 * (c0 + 10) * (L + 1) ^ (d0 + 3) := by nlinarith
    have hB2 : 6 * bMax_fn L + 3 ≤ 9 * (c0 + 10) * (L + 1) ^ (d0 + 3) := by nlinarith
    have hmul1 : (L + L * S_fn L) * (4 * bMax_fn L + 2) ≤
        54 * (c0 + 10) * (L + 1) ^ (d0 + 6) := by
      calc (L + L * S_fn L) * (4 * bMax_fn L + 2)
          ≤ (9 * (L + 1) ^ 3) * (6 * (c0 + 10) * (L + 1) ^ (d0 + 3)) :=
            Nat.mul_le_mul hA1 hB1
        _ = 54 * (c0 + 10) * ((L + 1) ^ (d0 + 3) * (L + 1) ^ 3) := by ring
        _ = 54 * (c0 + 10) * (L + 1) ^ (d0 + 6) := by rw [← pow_add]
    have hmul2 : (L + L * (2 * S_fn L + 2)) * (6 * bMax_fn L + 3) ≤
        171 * (c0 + 10) * (L + 1) ^ (d0 + 6) := by
      calc (L + L * (2 * S_fn L + 2)) * (6 * bMax_fn L + 3)
          ≤ (19 * (L + 1) ^ 3) * (9 * (c0 + 10) * (L + 1) ^ (d0 + 3)) :=
            Nat.mul_le_mul hA2 hB2
        _ = 171 * (c0 + 10) * ((L + 1) ^ (d0 + 3) * (L + 1) ^ 3) := by ring
        _ = 171 * (c0 + 10) * (L + 1) ^ (d0 + 6) := by rw [← pow_add]
    have h1pow : 1 ≤ (L + 1) ^ (d0 + 6) := Nat.one_le_pow _ _ hM1
    dsimp only [B, gBound_fn]
    nlinarith
  have hpar : ComputableInPolyTime (fun p : Graph × Graph =>
      (freshVert p.1, 8 * (p.1.distinctVertices.length + 1) * (p.1.distinctVertices.length + 1)))
      encP (encPair encNat encUnary) := hbase0.prod hstride
  have hinit : ComputableInPolyTime (fun p : Graph × Graph => (p.1, p.2)) encP encP :=
    hN.prod hΓ
  have hfold := foldlWith (encIn := encP) (encA := encPair encNat encUnary) (encB := encP)
    (encL := encList (encPair encNat encUnary)) (encP := encPair encNat encUnary)
    (step := fun par => stretchStepPair par.1 par.2)
    hpar hlist hinit computableInPolyTime_stretchStepPair hB
    (fun ⟨N₀, Γ₀⟩ i hi => by
      simp only [List.length_zipIdx] at hi
      dsimp only [encP]
      rw [length_encPair]
      generalize hst : (N₀.distinctVertices.zipIdx.take i).foldl
        (stretchStepPair (freshVert N₀)
          (8 * (N₀.distinctVertices.length + 1) * (N₀.distinctVertices.length + 1)))
        (N₀, Γ₀) = st
      obtain ⟨hNv, hNe, hΓv, hΓe, _, hNvb, hNeb, hΓvb, hΓeb, _⟩ :=
        stretchAllPair_prefix_bounds N₀ Γ₀ i hi
      rw [hst] at hNv hNe hΓv hΓe hNvb hNeb hΓvb hΓeb
      set L := (encP (N₀, Γ₀)).length
      have hLN : (encGraph N₀).length ≤ L := by simp only [L, encP, length_encPair]; omega
      have hLΓ : (encGraph Γ₀).length ≤ L := by simp only [L, encP, length_encPair]; omega
      have hN_len := Graph.length_vertices_add_length_edges_le_encGraph N₀
      have hΓ_len := Graph.length_vertices_add_length_edges_le_encGraph Γ₀
      have hn_le : N₀.distinctVertices.length ≤ L :=
        (length_distinctVertices_le N₀).trans (by omega)
      have hS_le : 8 * (N₀.distinctVertices.length + 1) * (N₀.distinctVertices.length + 1) ≤
          S_fn L := by
        have h1 := Nat.mul_le_mul (Nat.add_le_add_right hn_le 1) (Nat.add_le_add_right hn_le 1)
        dsimp only [S_fn]; nlinarith
      have hb_le : max (encGraph N₀).length (encGraph Γ₀).length +
          (encNat (freshVert N₀)).length +
          N₀.distinctVertices.length *
            (8 * (N₀.distinctVertices.length + 1) * (N₀.distinctVertices.length + 1)) + 1 ≤
          bMax_fn L := by
        have h1 : (encNat (freshVert N₀)).length ≤ c0 * (L + 1) ^ d0 :=
          (hc0 N₀).trans
            (Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (Nat.add_le_add_right hLN 1) d0))
        have h2 := Nat.mul_le_mul hn_le hS_le
        dsimp only [bMax_fn]
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (max_le hLN hLΓ) h1) h2) 1
      have hiL : i ≤ L := hi.trans hn_le
      have hS2 : 2 * (8 * (N₀.distinctVertices.length + 1) * (N₀.distinctVertices.length + 1)) + 2 ≤
          2 * S_fn L + 2 := by omega
      have hG1 : (encGraph st.1).length ≤ gBound_fn L :=
        length_encGraph_le (G := st.1) (Vmax := L + L * S_fn L)
          (Emax := L + L * (2 * S_fn L + 2)) (b := bMax_fn L)
          (hNv.trans (by have := Nat.mul_le_mul hiL hS_le; omega))
          (hNe.trans (by have := Nat.mul_le_mul hiL hS2; omega))
          (fun u hu => (hNvb u hu).trans hb_le)
          (fun e he => ⟨(hNeb e he).1.trans hb_le, (hNeb e he).2.trans hb_le⟩)
      have hG2 : (encGraph st.2).length ≤ gBound_fn L :=
        length_encGraph_le (G := st.2) (Vmax := L + L * S_fn L)
          (Emax := L + L * (2 * S_fn L + 2)) (b := bMax_fn L)
          (hΓv.trans (by have := Nat.mul_le_mul hiL hS_le; omega))
          (hΓe.trans (by
            have := Nat.mul_le_mul hiL (hS_le.trans (show S_fn L ≤ 2 * S_fn L + 2 by omega))
            omega))
          (fun u hu => (hΓvb u hu).trans hb_le)
          (fun e he => ⟨(hΓeb e he).1.trans hb_le, (hΓeb e he).2.trans hb_le⟩)
      change 2 * (encGraph st.1).length + 1 + (encGraph st.2).length ≤ 3 * gBound_fn L + 1
      omega)
  exact hfold.of_enc_eq fun p => congrArg (encPair encGraph encGraph) (by rfl)

private theorem stretchSteps_verts_subset {A B : FinDigraph ℕ}
    (h : Relation.ReflTransGen IsStretchStep A B) : A.verts ⊆ B.verts := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hs ih =>
    obtain ⟨hs⟩ := hs
    exact ih.trans fun x hx => by
      rw [hs.eq, stretchVertexWith_verts]; exact Finset.mem_union_left _ hx

theorem stretchAllPair_spec {N₀ Γ₀ : Graph}
    (hNv : IsValidDigraph N₀) (hΓv : IsValidDigraph Γ₀)
    (hTE : IsTreeExtension (graphToFinDigraph N₀) (graphToFinDigraph Γ₀)) :
    let res := stretchAllPair N₀ Γ₀
    IsValidDigraph res.1 ∧ IsValidDigraph res.2 ∧
    IsStretched (graphToFinDigraph res.1) (graphToFinDigraph N₀) ∧
    IsTreeExtension (graphToFinDigraph res.1) (graphToFinDigraph res.2) ∧
    scanwidthOf (graphToFinDigraph res.1) (graphToFinDigraph res.2) ≤
      scanwidthOf (graphToFinDigraph N₀) (graphToFinDigraph Γ₀) +
        2 * (graphToFinDigraph N₀).maxOutDeg := by
  dsimp only [stretchAllPair]
  set base0 := freshVert N₀
  set n := N₀.distinctVertices.length
  set stride := 8 * (n + 1) * (n + 1)
  set D₀ := graphToFinDigraph N₀
  set G₀ := graphToFinDigraph Γ₀
  suffices h : ∀ i (hi : i ≤ n),
      let st := (N₀.distinctVertices.zipIdx.take i).foldl (stretchStepPair base0 stride) (N₀, Γ₀)
      let D := graphToFinDigraph st.1
      let G := graphToFinDigraph st.2
      IsValidDigraph st.1 ∧ IsValidDigraph st.2 ∧
      Relation.ReflTransGen IsStretchStep D₀ D ∧
      IsTreeExtension D G ∧
      (∀ t ∈ D₀.verts, (gwSet D G t).card ≤ (gwSet D₀ G₀ t).card) ∧
      (∀ t ∈ D.verts, (gwSet D G t).card ≤ scanwidthOf D₀ G₀ + 2 * D₀.maxOutDeg) ∧
      (∀ t ∈ D₀.verts, D.outDeg t ≤ D₀.outDeg t) ∧
      (∀ j (hj : j < i), D.outDeg (N₀.distinctVertices[j]'(lt_of_lt_of_le hj hi)) ≤ 2) ∧
      (∀ t ∈ D.verts, t ∉ D₀.verts → D.outDeg t ≤ 2) by
    have hall := h n le_rfl
    have htake : N₀.distinctVertices.zipIdx.take n = N₀.distinctVertices.zipIdx := by
      rw [List.take_of_length_le]; simp [n]
    rw [htake] at hall
    obtain ⟨hv1, hv2, hsteps, hte, _, hgw, _, hdone_old, hdone_new⟩ := hall
    refine ⟨hv1, hv2, ⟨hsteps, ?_⟩, hte, ?_⟩
    · refine Finset.sup_le fun t ht => ?_
      by_cases ht0 : t ∈ D₀.verts
      · have hmem : t ∈ N₀.distinctVertices :=
          Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp ht0)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
        exact hdone_old j hj
      · exact hdone_new t ht ht0
    · exact scanwidthOf_le_iff.mpr fun t ht => hgw t (hte.verts_eq ▸ ht)
  intro i hi
  induction i with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    exact ⟨hNv, hΓv, .refl, hTE, fun _ _ => le_rfl,
      fun t ht => (card_gwSet_le_scanwidthOf (hTE.verts_eq.symm ▸ ht)).trans (Nat.le_add_right _ _),
      fun _ _ => le_rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ ht hnot => absurd ht hnot⟩
  | succ i ih =>
    have hi_lt : i < n := hi
    obtain ⟨hv1, hv2, hsteps, hte, hold_gw, hbound_gw, hold_out, hdone_old, hdone_new⟩ :=
      ih (Nat.le_of_succ_le hi)
    have hpre := stretchAllPair_prefix_bounds N₀ Γ₀ i (Nat.le_of_succ_le hi)
    dsimp only at hpre
    set st := (N₀.distinctVertices.zipIdx.take i).foldl (stretchStepPair base0 stride) (N₀, Γ₀)
    set D := graphToFinDigraph st.1
    set G := graphToFinDigraph st.2
    have htake : N₀.distinctVertices.zipIdx.take (i + 1) =
        N₀.distinctVertices.zipIdx.take i ++ [(N₀.distinctVertices[i]'hi_lt, i)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.getElem_zipIdx]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set v := N₀.distinctVertices[i]'hi_lt
    have hv0 : v ∈ D₀.verts :=
      mem_graphToFinDigraph_verts.mpr (Graph.mem_distinctVertices.mp (List.getElem_mem hi_lt))
    have hD0_sub : D₀.verts ⊆ D.verts := stretchSteps_verts_subset hsteps
    have hvD : v ∈ D.verts := hD0_sub hv0
    set ch := outNeighborsList st.1 v
    by_cases h3 : 3 ≤ ch.length
    · set base := base0 + i * stride
      set P := (gadgetVertList ch.length).map fun g => allocGadgetVert base ch.length g
      set N_raw : Graph :=
        { vertices := st.1.distinctVertices ++ P
          edges := ((distinctArcs st.1).filter fun e => !(e.1 == v)) ++
            stretchGadgetArcsList v base ch }
      set Γ_raw : Graph := insertPathBelowGraph st.2 v P
      have hstep_eq : stretchStepPair base0 stride st (v, i) = (N_raw, Γ_raw) := by
        have h3' : 3 ≤ (outNeighborsList st.1 v).length := h3
        unfold stretchStepPair; dsimp only; simp only [decide_eq_true_eq, h3', ↓reduceIte]; rfl
      rw [hstep_eq]; dsimp only
      have halloc_fresh : ∀ g, IsGadgetVert ch.length g →
          allocGadgetVert base ch.length g ∉ D.verts := by
        intro g _ hmem
        have hlt := hpre.2.2.2.2.1 _ (mem_graphToFinDigraph_verts.mp hmem)
        rw [allocGadgetVert_eq_add] at hlt; dsimp only [base] at hlt; omega
      have halloc_inj : ∀ g₁ g₂, IsGadgetVert ch.length g₁ → IsGadgetVert ch.length g₂ →
          allocGadgetVert base ch.length g₁ = allocGadgetVert base ch.length g₂ → g₁ = g₂ := by
        intro g₁ g₂ hg1 hg2 hEq
        rw [allocGadgetVert_eq_add, allocGadgetVert_eq_add] at hEq
        exact gadgetRank_inj h3 hg1 hg2 (Nat.add_left_cancel hEq)
      have hchild_inj : Function.Injective (fun m : Fin ch.length => ch.get m) :=
        List.nodup_iff_injective_get.mp (nodup_outNeighborsList st.1 v)
      have hchild_range : ∀ w, w ∈ D.outNeighbors v ↔ ∃ m : Fin ch.length, ch.get m = w :=
        fun w => by rw [← mem_outNeighborsList]; exact List.mem_iff_get
      have hN'_val : IsValidDigraph N_raw := by
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · have hA := mem_distinctArcs.mp (List.mem_filter.mp he1).1
          exact ⟨List.mem_append_left _ (Graph.mem_distinctVertices.mpr
              (mem_graphToFinDigraph_verts.mp (D.fst_mem_verts hA))),
            List.mem_append_left _ (Graph.mem_distinctVertices.mpr
              (mem_graphToFinDigraph_verts.mp (D.snd_mem_verts hA))),
            D.loopless hA⟩
        · have h2' := List.mem_toFinset.mpr he2
          rw [stretchGadgetArcsList_toFinset v base ch h3, mem_stretchGadgetArcs_iff h3] at h2'
          obtain ⟨x, y, hx, hy, rfl⟩ := h2'
          have hy_val := stretchSucc_valid h3 hx hy
          have hmem_src : mapSrc v (allocGadgetVert base ch.length) x ∈
              st.1.distinctVertices ++ P := by
            rcases x with ⟨⟩ | g
            · exact List.mem_append_left _ (Graph.mem_distinctVertices.mpr
                (mem_graphToFinDigraph_verts.mp hvD))
            · exact List.mem_append_right _
                (List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff h3).mpr hx, rfl⟩)
          have hmem_tgt : mapTgt (allocGadgetVert base ch.length) (fun m => ch.get m) y ∈
              st.1.distinctVertices ++ P := by
            rcases y with g | m
            · exact List.mem_append_right _
                (List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff h3).mpr hy_val, rfl⟩)
            · have hm : (v, ch.get m) ∈ D.arcs :=
                mem_outNeighbors.mp (mem_outNeighborsList.mp (List.get_mem ..))
              exact List.mem_append_left _ (Graph.mem_distinctVertices.mpr
                (mem_graphToFinDigraph_verts.mp (D.snd_mem_verts hm)))
          refine ⟨hmem_src, hmem_tgt, ?_⟩
          rcases x with ⟨⟩ | g₁ <;> rcases y with g₂ | m
          · simp only [mapSrc_inl, mapTgt_inl]
            exact fun h => halloc_fresh g₂ hy_val (h ▸ hvD)
          · simp only [mapSrc_inl, mapTgt_inr]
            have hm : (v, ch.get m) ∈ D.arcs :=
              mem_outNeighbors.mp (mem_outNeighborsList.mp (List.get_mem ..))
            exact D.loopless hm
          · simp only [mapSrc_inr, mapTgt_inl]
            intro hEq
            have hgEq := halloc_inj g₁ g₂ hx hy_val hEq
            subst hgEq
            have hlt := gadgetRank_lt_of_arc h3 hx hy
            omega
          · simp only [mapSrc_inr, mapTgt_inr]
            have hm : (v, ch.get m) ∈ D.arcs :=
              mem_outNeighbors.mp (mem_outNeighborsList.mp (List.get_mem ..))
            exact fun h => halloc_fresh g₁ hx (h ▸ D.snd_mem_verts hm)
      have hD'_eq : graphToFinDigraph N_raw = stretchVertexWith D v h3 hvD
          (fun m : Fin ch.length => ch.get m)
          (fun m => mem_outNeighbors.mp ((hchild_range (ch.get m)).mpr ⟨m, rfl⟩))
          (allocGadgetVert base ch.length) halloc_fresh halloc_inj := by
        apply FinDigraph.ext
        · ext u
          rw [mem_graphToFinDigraph_verts, stretchVertexWith_verts]
          dsimp only [D, N_raw, P]
          simp only [List.mem_append, Graph.mem_distinctVertices,
            ← mem_graphToFinDigraph_verts, Finset.mem_union, List.mem_toFinset]
        · ext e
          rw [mem_graphToFinDigraph_arcs_of_valid hN'_val, stretchVertexWith_arcs]
          simp only [N_raw, List.mem_append, List.mem_filter, mem_distinctArcs, Bool.not_eq_true',
            beq_eq_false_iff_ne, Finset.mem_union, Finset.mem_sdiff, mem_outArcs,
            ← stretchGadgetArcsList_toFinset v base ch h3, List.mem_toFinset]
          tauto
      let hs : StretchStep D (graphToFinDigraph N_raw) :=
        { v := v
          hv := hvD
          d := ch.length
          hd := h3
          child := fun m => ch.get m
          child_inj := hchild_inj
          child_range := hchild_range
          alloc := allocGadgetVert base ch.length
          alloc_fresh := halloc_fresh
          alloc_inj := halloc_inj
          eq := hD'_eq }
      have hP_nd : P.Nodup :=
        gadgetVertList_nodup.map_on fun g₁ hg1 g₂ hg2 hEq =>
          halloc_inj g₁ g₂ ((mem_gadgetVertList_iff h3).mp hg1)
            ((mem_gadgetVertList_iff h3).mp hg2) hEq
      have hP_fresh_G : ∀ x ∈ P, x ∉ G.verts := fun x hx hmem => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact halloc_fresh g ((mem_gadgetVertList_iff h3).mp hg) (hte.verts_eq ▸ hmem)
      obtain ⟨hΓ'_val, hΓ'_eq⟩ := insertPathBelowGraph_spec hv2 (hte.verts_eq.symm ▸ hvD)
        hP_nd hP_fresh_G
      have hres := isTreeExtension_stretchStep_insertPath hte hs
      dsimp only at hres
      have hΓ'_match : graphToFinDigraph Γ_raw =
          insertPathBelow G hs.v ((gadgetVertList hs.d).map hs.alloc)
            (hte.verts_eq.symm ▸ hs.hv)
            (gadgetVertList_nodup.map_on fun g₁ h1 g₂ h2 hEq =>
              hs.alloc_inj g₁ g₂ ((mem_gadgetVertList_iff hs.hd).mp h1)
                ((mem_gadgetVertList_iff hs.hd).mp h2) hEq)
            (fun x hx hmem => by
              obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
              exact hs.alloc_fresh g ((mem_gadgetVertList_iff hs.hd).mp hg)
                (hte.verts_eq ▸ hmem)) := hΓ'_eq
      rw [← hΓ'_match] at hres
      obtain ⟨hTE', hold', hnew'⟩ := hres
      obtain ⟨houtv, _, hother, hgad, _, _⟩ := hs.preserves
      have hd_le : ch.length ≤ D₀.maxOutDeg := by
        have h1 : ch.length = D.outDeg v := hs.d_eq_outDeg
        rw [h1]; exact (hold_out v hv0).trans (outDeg_le_maxOutDeg hv0)
      refine ⟨hN'_val, hΓ'_val, hsteps.tail ⟨hs⟩, hTE',
        fun t ht => (hold' t (hD0_sub ht)).trans (hold_gw t ht), ?_, ?_, ?_, ?_⟩
      · intro t ht
        by_cases htD : t ∈ D.verts
        · exact (hold' t htD).trans (hbound_gw t htD)
        · have h1 := hnew' t ht htD
          have h2 := hold_gw v hv0
          have h3' := card_gwSet_le_scanwidthOf (D := D₀) (hTE.verts_eq.symm ▸ hv0)
          dsimp only [hs] at h1
          omega
      · intro t ht
        by_cases htv : t = v
        · rw [htv]; dsimp only [hs] at houtv; rw [houtv]
          have h1 : ch.length = D.outDeg v := hs.d_eq_outDeg
          have h2 := hold_out v hv0
          omega
        · rw [(hother t (hD0_sub ht) htv).2]; exact hold_out t ht
      · intro j hj
        by_cases hji : j = i
        · subst hji; exact houtv.le
        · have hne : N₀.distinctVertices[j]'(lt_of_lt_of_le hj hi) ≠ v := fun hEq => by
            have hnd := List.nodup_iff_injective_getElem.mp N₀.nodup_distinctVertices
            have hidx : (⟨j, lt_of_lt_of_le hj hi⟩ : Fin N₀.distinctVertices.length) =
                ⟨i, hi_lt⟩ := hnd hEq
            exact hji (congrArg Fin.val hidx)
          have hjD : N₀.distinctVertices[j]'(lt_of_lt_of_le hj hi) ∈ D.verts :=
            hD0_sub (mem_graphToFinDigraph_verts.mpr
              (Graph.mem_distinctVertices.mp (List.getElem_mem _)))
          rw [(hother _ hjD hne).2]
          exact hdone_old j (by omega)
      · intro t ht ht0
        rw [hs.eq, stretchVertexWith_verts, Finset.mem_union] at ht
        rcases ht with htD | htG
        · have htv : t ≠ v := fun h => ht0 (h ▸ hv0)
          rw [(hother t htD htv).2]; exact hdone_new t htD ht0
        · rw [List.mem_toFinset, List.mem_map] at htG
          obtain ⟨g, hg, rfl⟩ := htG
          rcases hgad g ((mem_gadgetVertList_iff h3).mp hg) with ⟨_, ho⟩ | ⟨_, ho⟩ <;> omega
    · have hstep_eq : stretchStepPair base0 stride st (v, i) = st := by
        have h3' : ¬ 3 ≤ (outNeighborsList st.1 v).length := h3
        unfold stretchStepPair; dsimp only; simp only [decide_eq_true_eq, h3', ↓reduceIte]
      rw [hstep_eq]
      refine ⟨hv1, hv2, hsteps, hte, hold_gw, hbound_gw, hold_out, ?_, hdone_new⟩
      intro j hj
      by_cases hji : j = i
      · subst hji
        have hlen : ch.length = D.outDeg v := length_outNeighborsList st.1 v
        dsimp only [D, v] at hlen ⊢
        omega
      · exact hdone_old j (by omega)

end Papers.arxiv_2511_20771
