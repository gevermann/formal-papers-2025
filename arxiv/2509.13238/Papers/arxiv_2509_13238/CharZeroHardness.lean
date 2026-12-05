module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13238.HomogOrbitPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Hardness of Homogeneous ROABP Equivalence Testing in Characteristic Zero (Section 4.1, Theorem
4.3)

This module proves Theorem 4.3 (`\label{thm:orbit_hardness}`, `hardness.tex:48-51`) of
`arXiv:2509.13238` unconditionally under standard Lean axioms via a polynomial-time reduction
`CharZeroReduction.toHomogROABPEquiv` from `CutWidth` to `HomogeneousROABPEquivalence` (and
`ROABPEquivalence`) over every field of characteristic `0`.

## Main definitions

* `Papers.arxiv_2509_13238.CharZeroReduction.sparseHomogOrbitGraph`: sparse polynomial
  encoding of `homogOrbitPoly`.
* `Papers.arxiv_2509_13238.CharZeroReduction.toHomogROABPEquiv`: polynomial-time reduction from
  `CutWidth` to homogeneous `ROABP-Equivalence`.

## Main results

* `Papers.arxiv_2509_13238.HomogeneousROABPEquivalence_npHard`,
  `Papers.arxiv_2509_13238.HomogeneousROABPEquivalenceInt_npHard`: Theorem 4.3.
* `Papers.arxiv_2509_13238.ROABPEquivalence_npHard_charZero`,
  `Papers.arxiv_2509_13238.ROABPEquivalenceInt_npHard_charZero`: general `ROABP-Equivalence`
  `NP`-hardness in characteristic `0`.
-/

public section

namespace Papers.arxiv_2509_13238

open MvPolynomial Finset Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Reduction and Theorem 4.3 -/

namespace CharZeroReduction

/-- Construct the sparse representation of `homogOrbitPoly` for `G` with coefficient `oneR : R`. -/
def sparseHomogOrbitGraph {R : Type} (oneR : R) (G : Cslib.Complexity.Graph) : SparsePoly R :=
  let n := G.distinctVertices.length
  let es := WallReduction.canonicalEdges G
  let m := es.length
  let edgeTerms := (List.range m).map fun k =>
    let e := es.getD k (0, 0)
    (oneR, (List.range n).map fun j =>
      (j, m + 2 + (if j = e.1 then k + 1 else 0) + (if j = e.2 then 2 * m - k else 0)))
  let diagTerms := (List.range n).map fun i =>
    (oneR, (List.range n).map fun j =>
      (j, m + 2 + if j = i then 2 * m + 1 else 0))
  ⟨n, edgeTerms ++ diagTerms⟩

/-- Polynomial-time reduction from `CutWidth` to `HomogeneousROABPEquivalence` (char `0`). -/
def toHomogROABPEquiv {R : Type} (oneR : R) (x : CutWidthInstance) : ROABPEquivInstance R :=
  if x.graph.distinctVertices.length < 2 then
    ⟨⟨1, [(oneR, [])]⟩, 1⟩
  else if (WallReduction.canonicalEdges x.graph).length ≤ x.bound then
    ⟨⟨1, [(oneR, [])]⟩, 1⟩
  else
    ⟨sparseHomogOrbitGraph oneR x.graph, x.bound + 2⟩

private theorem computableInPolyTime_sparseHomogOrbitGraph {R : Type} (encR : R ↪ List Bool)
    (oneR : R) :
    ComputableInPolyTime (sparseHomogOrbitGraph oneR) encGraph (encSparsePoly encR) := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    by fun_prop
  have hm : ComputableInPolyTime (fun G : Graph => (WallReduction.canonicalEdges G).length)
      encGraph encUnary := by
    simpa only [Function.comp_def] using
      (length_list (encPair encNat encNat)).comp WallReduction.computableInPolyTime_canonicalEdges
  have hedgeTerms : ComputableInPolyTime
      (fun G : Graph =>
        let n := G.distinctVertices.length
        let es := WallReduction.canonicalEdges G
        let m := es.length
        (List.range m).map fun k =>
          let e := es.getD k (0, 0)
          (oneR, (List.range n).map fun j =>
            (j, m + 2 + (if j = e.1 then k + 1 else 0) + (if j = e.2 then 2 * m - k else 0))))
      encGraph (encList (encPair encR (encList (encPair encNat encNat)))) := by
    refine mapWithInput (encA := encUnary) (range.comp hm) ?_
    set encP := encPair encGraph encUnary
    have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encP encGraph := by fun_prop
    have hnP : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
        encP encUnary := by simpa only [Function.comp_def] using hn.comp hG
    have hexpList : ComputableInPolyTime
        (fun p : Graph × ℕ =>
          (List.range p.1.distinctVertices.length).map fun j =>
            (j, (WallReduction.canonicalEdges p.1).length + 2 +
              (if j = ((WallReduction.canonicalEdges p.1).getD p.2 (0, 0)).1 then p.2 + 1 else 0) +
              (if j = ((WallReduction.canonicalEdges p.1).getD p.2 (0, 0)).2 then
                2 * (WallReduction.canonicalEdges p.1).length - p.2 else 0)))
        encP (encList (encPair encNat encNat)) := by
      refine mapWithInput (encA := encUnary) (range.comp hnP) ?_
      set encQ := encPair encP encUnary
      have hGq : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1) encQ encGraph := by
        fun_prop
      have hkU : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) encQ encUnary := by
        fun_prop
      have hjU : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) encQ encUnary := by fun_prop
      have hjB : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) encQ encNat := by
        simpa only [Function.comp_def] using unary_to_binary.comp hjU
      have hmU : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => (WallReduction.canonicalEdges q.1.1).length)
          encQ encUnary := by simpa only [Function.comp_def] using hm.comp hGq
      have hesQ : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => WallReduction.canonicalEdges q.1.1)
          encQ (encList (encPair encNat encNat)) := by
        simpa only [Function.comp_def] using
          WallReduction.computableInPolyTime_canonicalEdges.comp hGq
      have he : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => (WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0))
          encQ (encPair encNat encNat) := by
        simpa only [Function.comp_def] using
          (listGetD (encA := encPair encNat encNat) (0, 0)).comp (hesQ.prod hkU)
      have he1 : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).1)
          encQ encNat := by simpa only [Function.comp_def] using (fst encNat encNat).comp he
      have he2 : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).2)
          encQ encNat := by simpa only [Function.comp_def] using (snd encNat encNat).comp he
      have hje1 : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ =>
            decide (q.2 = ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).1))
          encQ encBool :=
        (beq hjB he1).of_enc_eq fun q => congrArg encBool (by
          generalize ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).1 = y
          by_cases h : q.2 = y <;> simp [h])
      have hje2 : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ =>
            decide (q.2 = ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).2))
          encQ encBool :=
        (beq hjB he2).of_enc_eq fun q => congrArg encBool (by
          generalize ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).2 = y
          by_cases h : q.2 = y <;> simp [h])
      have ht1 : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ =>
            if q.2 = ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).1 then q.1.2 + 1
            else 0) encQ encUnary :=
        (hje1.ite (unary_add' hkU (const 1)) (const 0)).of_enc_eq fun q =>
          congrArg encUnary (by
            by_cases h : q.2 = ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).1 <;>
              simp [h])
      have hsub2 : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => 2 * (WallReduction.canonicalEdges q.1.1).length - q.1.2)
          encQ encUnary := by
        simpa only [Function.comp_def] using unary_sub.comp ((unary_mul' (const 2) hmU).prod hkU)
      have ht2 : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ =>
            if q.2 = ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).2 then
              2 * (WallReduction.canonicalEdges q.1.1).length - q.1.2
            else 0) encQ encUnary :=
        (hje2.ite hsub2 (const 0)).of_enc_eq
          fun q => congrArg encUnary (by
            by_cases h : q.2 = ((WallReduction.canonicalEdges q.1.1).getD q.1.2 (0, 0)).2 <;>
              simp [h])
      have hexpU := unary_add' (unary_add' (unary_add' hmU (const 2)) ht1) ht2
      exact hjB.prod (unary_to_binary.comp hexpU)
    exact ((const oneR).prod hexpList).of_enc_eq fun _ =>
      congrArg (encPair encR (encList (encPair encNat encNat))) rfl
  have hdiagTerms : ComputableInPolyTime
      (fun G : Graph =>
        let n := G.distinctVertices.length
        let m := (WallReduction.canonicalEdges G).length
        (List.range n).map fun i =>
          (oneR, (List.range n).map fun j =>
            (j, m + 2 + if j = i then 2 * m + 1 else 0)))
      encGraph (encList (encPair encR (encList (encPair encNat encNat)))) := by
    refine mapWithInput (encA := encUnary) (range.comp hn) ?_
    set encP := encPair encGraph encUnary
    have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encP encGraph := by fun_prop
    have hnP : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
        encP encUnary := by simpa only [Function.comp_def] using hn.comp hG
    have hexpList : ComputableInPolyTime
        (fun p : Graph × ℕ =>
          (List.range p.1.distinctVertices.length).map fun j =>
            (j, (WallReduction.canonicalEdges p.1).length + 2 +
              if j = p.2 then 2 * (WallReduction.canonicalEdges p.1).length + 1 else 0))
        encP (encList (encPair encNat encNat)) := by
      refine mapWithInput (encA := encUnary) (range.comp hnP) ?_
      set encQ := encPair encP encUnary
      have hGq : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1) encQ encGraph := by
        fun_prop
      have hiU : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) encQ encUnary := by
        fun_prop
      have hjU : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) encQ encUnary := by fun_prop
      have hmU : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => (WallReduction.canonicalEdges q.1.1).length)
          encQ encUnary := by simpa only [Function.comp_def] using hm.comp hGq
      have hji : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => decide (q.2 = q.1.2))
          encQ encBool :=
        (unary_beq hjU hiU).of_enc_eq fun q =>
          congrArg encBool (by by_cases h : q.2 = q.1.2 <;> simp [h])
      have hadd : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ =>
            if q.2 = q.1.2 then 2 * (WallReduction.canonicalEdges q.1.1).length + 1 else 0)
          encQ encUnary :=
        (hji.ite (unary_add' (unary_mul' (const 2) hmU) (const 1)) (const 0)).of_enc_eq fun q =>
          congrArg encUnary (by by_cases h : q.2 = q.1.2 <;> simp [h])
      have hexpU := unary_add' (unary_add' hmU (const 2)) hadd
      exact (unary_to_binary.comp hjU).prod (unary_to_binary.comp hexpU)
    exact ((const oneR).prod hexpList).of_enc_eq fun _ =>
      congrArg (encPair encR (encList (encPair encNat encNat))) rfl
  have hterms := (listAppend (encPair encR (encList (encPair encNat encNat)))).comp
    (hedgeTerms.prod hdiagTerms)
  have hfn : ∀ G, sparseHomogOrbitGraph oneR G = ⟨G.distinctVertices.length,
      ((List.range (WallReduction.canonicalEdges G).length).map fun k =>
        let e := (WallReduction.canonicalEdges G).getD k (0, 0)
        (oneR, (List.range G.distinctVertices.length).map fun j =>
          (j, (WallReduction.canonicalEdges G).length + 2 +
            (if j = e.1 then k + 1 else 0) +
            (if j = e.2 then 2 * (WallReduction.canonicalEdges G).length - k else 0)))) ++
      ((List.range G.distinctVertices.length).map fun i =>
        (oneR, (List.range G.distinctVertices.length).map fun j =>
          (j, (WallReduction.canonicalEdges G).length + 2 +
            if j = i then 2 * (WallReduction.canonicalEdges G).length + 1 else 0)))⟩ :=
    fun _ => rfl
  exact (encSparsePoly_mk_polyTime hn hterms).of_enc_eq fun G =>
    congrArg (encSparsePoly encR) (hfn G)

/-- `toHomogROABPEquiv` is computable in polynomial time. -/
theorem computableInPolyTime_toHomogROABPEquiv {R : Type} (encR : R ↪ List Bool) (oneR : R) :
    ComputableInPolyTime (toHomogROABPEquiv oneR) encCutWidth (encROABPEquiv encR) := by
  have hG : ComputableInPolyTime (fun x : CutWidthInstance => x.graph) encCutWidth encGraph :=
    encCutWidth_graph_polyTime id'
  have hb : ComputableInPolyTime (fun x : CutWidthInstance => x.bound) encCutWidth encNat :=
    encCutWidth_bound_polyTime id'
  have hn : ComputableInPolyTime (fun x : CutWidthInstance => x.graph.distinctVertices.length)
      encCutWidth encUnary := by fun_prop
  have hmU : ComputableInPolyTime
      (fun x : CutWidthInstance => (WallReduction.canonicalEdges x.graph).length)
      encCutWidth encUnary := by
    simpa only [Function.comp_def] using
      (length_list (encPair encNat encNat)).comp
        (WallReduction.computableInPolyTime_canonicalEdges.comp hG)
  have hc1 : ComputableInPolyTime
      (fun x : CutWidthInstance => decide (x.graph.distinctVertices.length < 2))
      encCutWidth encBool := unary_lt' hn (const 2)
  have hc2 : ComputableInPolyTime
      (fun x : CutWidthInstance => decide ((WallReduction.canonicalEdges x.graph).length ≤ x.bound))
      encCutWidth encBool := binary_le' (unary_to_binary.comp hmU) hb
  have hmain : ComputableInPolyTime
      (fun x : CutWidthInstance =>
        (⟨sparseHomogOrbitGraph oneR x.graph, x.bound + 2⟩ : ROABPEquivInstance R))
      encCutWidth (encROABPEquiv encR) := by
    have hsp : ComputableInPolyTime
        (fun x : CutWidthInstance => sparseHomogOrbitGraph oneR x.graph)
        encCutWidth (encSparsePoly encR) := by
      simpa only [Function.comp_def] using
        (computableInPolyTime_sparseHomogOrbitGraph encR oneR).comp hG
    exact encROABPEquiv_mk_polyTime hsp (binary_add' hb (const 2))
  have hite := hc1.ite (const ⟨⟨1, [(oneR, [])]⟩, 1⟩)
    (hc2.ite (const ⟨⟨1, [(oneR, [])]⟩, 1⟩) hmain)
  exact hite.of_enc_eq fun x => congrArg (encROABPEquiv encR) (by
    unfold toHomogROABPEquiv
    by_cases h1 : x.graph.distinctVertices.length < 2 <;>
      by_cases h2 : (WallReduction.canonicalEdges x.graph).length ≤ x.bound <;>
      simp [h1, h2])

/-- List of `Fin n × Fin n` edges corresponding to `canonicalEdges G`. -/
private def canonicalEdgesFin (G : Cslib.Complexity.Graph) :
    List (Fin G.distinctVertices.length × Fin G.distinctVertices.length) :=
  (List.finRange (WallReduction.canonicalEdges G).length).map fun k =>
    have h := (WallReduction.canonicalEdges_mem_iff G
      ((WallReduction.canonicalEdges G)[k.val])).mp (List.getElem_mem k.isLt)
    (⟨((WallReduction.canonicalEdges G)[k.val]).1, lt_trans h.1 h.2.1⟩,
     ⟨((WallReduction.canonicalEdges G)[k.val]).2, h.2.1⟩)

private theorem length_canonicalEdgesFin (G : Cslib.Complexity.Graph) :
    (canonicalEdgesFin G).length = (WallReduction.canonicalEdges G).length := by
  simp [canonicalEdgesFin]

private theorem nodup_canonicalEdgesFin (G : Cslib.Complexity.Graph) :
    (canonicalEdgesFin G).Nodup := by
  unfold canonicalEdgesFin
  refine (List.nodup_finRange _).map fun k₁ k₂ heq => ?_
  have h1 : ((WallReduction.canonicalEdges G)[k₁.val]).1 =
      ((WallReduction.canonicalEdges G)[k₂.val]).1 := congrArg (fun p => p.1.val) heq
  have h2 : ((WallReduction.canonicalEdges G)[k₁.val]).2 =
      ((WallReduction.canonicalEdges G)[k₂.val]).2 := congrArg (fun p => p.2.val) heq
  exact Fin.ext ((List.Nodup.getElem_inj_iff (WallReduction.nodup_canonicalEdges G)).mp
    (Prod.ext h1 h2))

private theorem mem_canonicalEdgesFin_iff (G : Cslib.Complexity.Graph)
    (e : Fin G.distinctVertices.length × Fin G.distinctVertices.length) :
    e ∈ canonicalEdgesFin G ↔ e.1 < e.2 ∧ (WallReduction.idxGraph G).Adj e.1 e.2 := by
  unfold canonicalEdgesFin
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hk⟩
    have h := (WallReduction.canonicalEdges_mem_iff G
      ((WallReduction.canonicalEdges G)[k.val])).mp (List.getElem_mem k.isLt)
    have h1 : e.1.val = ((WallReduction.canonicalEdges G)[k.val]).1 :=
      (congrArg (fun p => p.1.val) hk).symm
    have h2 : e.2.val = ((WallReduction.canonicalEdges G)[k.val]).2 :=
      (congrArg (fun p => p.2.val) hk).symm
    refine ⟨by change e.1.val < e.2.val; omega, ?_⟩
    change G.toSimpleGraph.Adj (G.vertexEquiv e.1).1 (G.vertexEquiv e.2).1
    rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply, h1, h2]
    exact h.2.2
  · rintro ⟨hlt, hadj⟩
    have hmem : (e.1.val, e.2.val) ∈ WallReduction.canonicalEdges G := by
      rw [WallReduction.canonicalEdges_mem_iff]
      refine ⟨hlt, e.2.isLt, ?_⟩
      have h1 : G.toSimpleGraph.Adj (G.vertexEquiv e.1).1 (G.vertexEquiv e.2).1 := hadj
      rwa [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply] at h1
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨k, hk⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;> simp [heq]

private theorem sparseHomogOrbitGraph_toMvPolyWith {R : Type} {F : Type*} [Field F]
    (cast : R → F) (oneR : R) (h1 : cast oneR = 1) (G : Cslib.Complexity.Graph) :
    (sparseHomogOrbitGraph oneR G).toMvPolyWith cast =
      homogOrbitPoly F (canonicalEdgesFin G) := by
  set n := G.distinctVertices.length
  set es := WallReduction.canonicalEdges G
  set m := es.length
  rw [SparsePoly.toMvPolyWith_eq_sum, homogOrbitPoly_eq_mul_sum, piMonomial_eq_prod]
  unfold sparseHomogOrbitGraph
  dsimp only
  rw [List.map_append, List.sum_append]
  have hmlen : (canonicalEdgesFin G).length = m := length_canonicalEdgesFin G
  have hpi_fin : ∀ (f : Fin n → ℕ),
      ((List.range n).map fun j =>
        if h : j < n then (X (⟨j, h⟩ : Fin n) : MvPolynomial (Fin n) F) ^ f ⟨j, h⟩
        else 1).prod =
      ∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ f j := by
    intro f
    have hofFn : ((List.range n).map fun j =>
        if h : j < n then (X (⟨j, h⟩ : Fin n) : MvPolynomial (Fin n) F) ^ f ⟨j, h⟩ else 1) =
        List.ofFn fun j : Fin n => (X j : MvPolynomial (Fin n) F) ^ f j := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp [hi]
    rw [hofFn, List.prod_ofFn]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · -- Edge terms match `∑ k : Fin m, (∏ j, X j ^ (m + 2)) * (X e.1 ^ (k + 1) * X e.2 ^ (2m - k))`.
    have hofFn :
        ((List.range m).map fun k =>
          C (cast oneR) *
            (((List.range n).map fun j =>
              (j, m + 2 + (if j = (es.getD k (0, 0)).1 then k + 1 else 0) +
                (if j = (es.getD k (0, 0)).2 then 2 * m - k else 0))).map fun ve =>
              if h : ve.1 < n then (X (⟨ve.1, h⟩ : Fin n) : MvPolynomial (Fin n) F) ^ ve.2
              else 1).prod) =
        List.ofFn fun k : Fin (canonicalEdgesFin G).length =>
          (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ ((canonicalEdgesFin G).length + 2)) *
            ((X ((canonicalEdgesFin G)[k.val]).1 : MvPolynomial (Fin n) F) ^ (k.val + 1) *
             (X ((canonicalEdgesFin G)[k.val]).2 : MvPolynomial (Fin n) F) ^
               (2 * (canonicalEdgesFin G).length - k.val)) := by
      refine List.ext_getElem (by simp [hmlen]) fun k hk _ => ?_
      simp only [List.length_map, List.length_range] at hk
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, h1, map_one, one_mul,
        List.map_map]
      have hget : es.getD k (0, 0) = es[k] := List.getD_eq_getElem es (0, 0) hk
      have he_mem := (WallReduction.canonicalEdges_mem_iff G es[k]).mp (List.getElem_mem hk)
      let e1 : Fin n := ⟨(es[k]).1, lt_trans he_mem.1 he_mem.2.1⟩
      let e2 : Fin n := ⟨(es[k]).2, he_mem.2.1⟩
      have hcf : (canonicalEdgesFin G)[k]'(by rw [length_canonicalEdgesFin]; exact hk) =
        (e1, e2) := by
        simp [canonicalEdgesFin, e1, e2, es]
      rw [hcf]
      have hmap_eq :
          ((List.range n).map ((fun ve : ℕ × ℕ =>
            if h : ve.1 < n then (X (⟨ve.1, h⟩ : Fin n) : MvPolynomial (Fin n) F) ^ ve.2 else 1) ∘
            fun j => (j, m + 2 + (if j = (es.getD k (0, 0)).1 then k + 1 else 0) +
              (if j = (es.getD k (0, 0)).2 then 2 * m - k else 0)))) =
          ((List.range n).map fun j =>
            if h : j < n then
              (X (⟨j, h⟩ : Fin n) : MvPolynomial (Fin n) F) ^
                (m + 2 + (if (⟨j, h⟩ : Fin n) = e1 then k + 1 else 0) +
                  (if (⟨j, h⟩ : Fin n) = e2 then 2 * m - k else 0))
            else 1) := by
        refine List.map_congr_left fun j _ => ?_
        dsimp only [Function.comp_apply]
        by_cases hlt : j < n
        · rw [dite_eq_left hlt, dite_eq_left hlt, hget]
          congr 1
          by_cases h1j : j = (es[k]).1 <;> by_cases h2j : j = (es[k]).2 <;>
            simp [h1j, h2j, e1, e2, Fin.ext_iff]
        · rw [dite_eq_right hlt, dite_eq_right hlt]
      rw [hmap_eq, hpi_fin (fun j => m + 2 + (if j = e1 then k + 1 else 0) +
        (if j = e2 then 2 * m - k else 0))]
      have hsplit : (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^
            (m + 2 + (if j = e1 then k + 1 else 0) + (if j = e2 then 2 * m - k else 0))) =
          (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (m + 2)) *
          ((∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (if j = e1 then k + 1 else 0)) *
           (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (if j = e2 then 2 * m - k else 0))) := by
        rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by rw [pow_add, pow_add]
      rw [hsplit]
      congr 1
      · simp only [hmlen]
      · congr 1
        · rw [Finset.prod_eq_single e1 (fun j _ hj => by simp [hj])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
        · rw [Finset.prod_eq_single e2 (fun j _ hj => by simp [hj])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [hmlen]
    rw [List.map_map]
    exact (congrArg List.sum hofFn).trans List.sum_ofFn
  · -- Diagonal terms match `∑ i : Fin n, (∏ j, X j ^ (m + 2)) * X i ^ (2m + 1)`.
    rw [hmlen]
    have hofFn :
        ((List.range n).map fun i =>
          C (cast oneR) *
            (((List.range n).map fun j =>
              (j, m + 2 + if j = i then 2 * m + 1 else 0)).map fun ve =>
              if h : ve.1 < n then (X (⟨ve.1, h⟩ : Fin n) : MvPolynomial (Fin n) F) ^ ve.2
              else 1).prod) =
        List.ofFn fun i : Fin n =>
          (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (m + 2)) *
            (X i : MvPolynomial (Fin n) F) ^ (2 * m + 1) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, h1, map_one, one_mul,
        List.map_map]
      let ei : Fin n := ⟨i, hi⟩
      have hmap_eq :
          ((List.range n).map ((fun ve : ℕ × ℕ =>
            if h : ve.1 < n then (X (⟨ve.1, h⟩ : Fin n) : MvPolynomial (Fin n) F) ^ ve.2 else 1) ∘
            fun j => (j, m + 2 + if j = i then 2 * m + 1 else 0))) =
          ((List.range n).map fun j =>
            if h : j < n then
              (X (⟨j, h⟩ : Fin n) : MvPolynomial (Fin n) F) ^
                (m + 2 + if (⟨j, h⟩ : Fin n) = ei then 2 * m + 1 else 0)
            else 1) := by
        refine List.map_congr_left fun j _ => ?_
        dsimp only [Function.comp_apply]
        by_cases hlt : j < n
        · rw [dite_eq_left hlt, dite_eq_left hlt]
          congr 1
          by_cases hji : j = i
          · rw [ite_eq_left hji, ite_eq_left (Fin.ext hji)]
          · rw [ite_eq_right hji, ite_eq_right (fun h => hji (congrArg Fin.val h))]
        · rw [dite_eq_right hlt, dite_eq_right hlt]
      rw [hmap_eq, hpi_fin (fun j => m + 2 + if j = ei then 2 * m + 1 else 0)]
      have hsplit : (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^
            (m + 2 + if j = ei then 2 * m + 1 else 0)) =
          (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (m + 2)) *
          (∏ j : Fin n, (X j : MvPolynomial (Fin n) F) ^ (if j = ei then 2 * m + 1 else 0)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => by rw [pow_add]
      rw [hsplit]
      congr 1
      rw [Finset.prod_eq_single ei (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [ei]
    rw [List.map_map]
    exact (congrArg List.sum hofFn).trans List.sum_ofFn

/-- Correctness of `toHomogROABPEquiv` over any characteristic-`0` field `F`. -/
theorem toHomogROABPEquiv_mem_iff {R : Type} {F : Type*} [Field F] [CharZero F]
    (cast : R → F) (oneR : R) (h1 : cast oneR = 1) (x : CutWidthInstance) :
    ((∃ d, ((toHomogROABPEquiv oneR x).poly.toMvPolyWith cast).IsHomogeneous d) ∧
      InROABPOrbit (toHomogROABPEquiv oneR x).bound
        ((toHomogROABPEquiv oneR x).poly.toMvPolyWith cast)) ↔
      x ∈ CutWidth := by
  have htriv_poly :
      (({ numVars := 1, terms := [(oneR, [])] } : SparsePoly R).toMvPolyWith cast) =
        (1 : MvPolynomial (Fin 1) F) := by
    rw [SparsePoly.toMvPolyWith_singleton_empty, h1, map_one]
  have htriv_yes : (∃ d, (1 : MvPolynomial (Fin 1) F).IsHomogeneous d) ∧
      InROABPOrbit 1 (1 : MvPolynomial (Fin 1) F) := by
    refine ⟨⟨0, MvPolynomial.isHomogeneous_one (Fin 1) F⟩, ?_⟩
    obtain ⟨A, _, heval, hlw⟩ :=
      exists_roabp_layerWidth_eq_nisanRank (F := F) (n := 1) (by omega) one_ne_zero (Equiv.refl _)
    rw [inROABPOrbit_iff]
    refine ⟨1, 0, A, ?_, (ROABP.width_le_iff A).mpr fun k => ?_⟩
    · rw [heval, Units.val_one, affineSubst_one_zero, AlgHom.id_apply]
    · rw [hlw k]
      have hk : k.val = 0 ∨ k.val = 1 := by omega
      rcases hk with h | h
      · rw [h, prefixSet_zero, nisanRank_empty one_ne_zero]
      · rw [h, prefixSet_self, nisanRank_univ one_ne_zero]
  by_cases hn2 : x.graph.distinctVertices.length < 2
  · have hdef : toHomogROABPEquiv oneR x = ⟨⟨1, [(oneR, [])]⟩, 1⟩ := by
      unfold toHomogROABPEquiv; exact ite_eq_left hn2
    rw [hdef]; dsimp only; rw [htriv_poly]
    refine ⟨fun _ => ?_, fun _ => htriv_yes⟩
    rw [mem_CutWidth, cutwidth_le_iff]
    classical
    obtain ⟨π⟩ := Fintype.truncEquivFin { v // v ∈ x.graph.vertices }
    refine ⟨π.symm, (cutwidthOfOrder_le_iff x.graph.induced π.symm).mpr fun k hk => ?_⟩
    have hcard : Fintype.card { v // v ∈ x.graph.vertices } = x.graph.distinctVertices.length := by
      rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    have hk01 : k = 0 ∨ k = Fintype.card { v // v ∈ x.graph.vertices } := by omega
    rcases hk01 with rfl | rfl
    · simp
    · rw [layoutPrefix_card π.symm, cutSize_univ]; exact Nat.zero_le _
  · by_cases hbig : (WallReduction.canonicalEdges x.graph).length ≤ x.bound
    · have hdef : toHomogROABPEquiv oneR x = ⟨⟨1, [(oneR, [])]⟩, 1⟩ := by
        unfold toHomogROABPEquiv; rw [ite_eq_right hn2, ite_eq_left hbig]
      rw [hdef]; dsimp only; rw [htriv_poly]
      refine ⟨fun _ => ?_, fun _ => htriv_yes⟩
      rw [mem_CutWidth]
      have hm_eq := WallReduction.length_canonicalEdges_eq_card_edgeFinset x.graph
      exact (cutwidth_le_card_edgeFinset x.graph.induced).trans (by omega)
    · have hdef : toHomogROABPEquiv oneR x = ⟨sparseHomogOrbitGraph oneR x.graph, x.bound + 2⟩ := by
        unfold toHomogROABPEquiv; rw [ite_eq_right hn2, ite_eq_right hbig]
      rw [hdef]; dsimp only
      push Not at hn2 hbig
      rw [sparseHomogOrbitGraph_toMvPolyWith cast oneR h1 x.graph]
      change ((∃ d, (homogOrbitPoly F (canonicalEdgesFin x.graph)).IsHomogeneous d) ∧
        InROABPOrbit (x.bound + 2) (homogOrbitPoly F (canonicalEdgesFin x.graph))) ↔ x ∈ CutWidth
      set es := canonicalEdgesFin x.graph
      have hnd := nodup_canonicalEdgesFin x.graph
      have hes := mem_canonicalEdgesFin_iff x.graph
      have hlt : ∀ e ∈ es, e.1 < e.2 := fun e he => ((hes e).mp he).1
      have hhom : ∃ d, (homogOrbitPoly F es).IsHomogeneous d :=
        ⟨_, homogOrbitPoly_isHomogeneous F es⟩
      have hro := roWidth_homogOrbitPoly F hn2 es hnd hes
      have hne := homogOrbitPoly_ne_zero F (by omega) es hlt
      have hm_len : es.length = (WallReduction.canonicalEdges x.graph).length :=
        length_canonicalEdgesFin x.graph
      rw [mem_CutWidth, Iso.cutwidth_eq (WallReduction.idxGraph_iso x.graph)]
      constructor
      · rintro ⟨-, horb⟩
        obtain ⟨A, b, R, heval, hRw⟩ := inROABPOrbit_iff.mp horb
        by_cases hmon : IsMonomialMatrix A.val
        · have hle : roWidth (affineSubst A.val b (homogOrbitPoly F es)) ≤ x.bound + 2 := by
            have hne' := affineSubst_ne_zero A b hne
            rw [roWidth_le_iff (by omega) hne']
            exact ⟨R.order, fun k => (heval ▸ R.nisanRank_le_width k).trans hRw⟩
          rw [roWidth_affineSubst_monomial (by omega) hmon b, hro] at hle
          omega
        · exfalso
          have hge := roWidthInOrder_affineSubst_homogOrbitPoly_ge F (by omega) es hlt A hmon b
            R.order
          have hne' := affineSubst_ne_zero A b hne
          have hle : roWidthInOrder R.order
              (affineSubst A.val b (homogOrbitPoly F es)) ≤ x.bound + 2 := by
            rw [roWidthInOrder_le_iff (by omega) hne' R.order]
            exact fun k => (heval ▸ R.nisanRank_le_width k).trans hRw
          omega
      · intro hcw
        refine ⟨hhom, ?_⟩
        have hle : roWidth (homogOrbitPoly F es) ≤ x.bound + 2 := by rw [hro]; omega
        obtain ⟨σ, hσ⟩ := (roWidth_le_iff (by omega) hne).mp hle
        obtain ⟨R, _, heval, hlw⟩ := exists_roabp_layerWidth_eq_nisanRank (by omega) hne σ
        rw [inROABPOrbit_iff]
        refine ⟨1, 0, R, ?_, (ROABP.width_le_iff R).mpr fun k => ?_⟩
        · rw [heval, Units.val_one, affineSubst_one_zero, AlgHom.id_apply]
        · rw [hlw k]; exact hσ k

end CharZeroReduction

/-- **Theorem 4.3 (`\label{thm:orbit_hardness}`, `hardness.tex:48-51`)**:
`HomogeneousROABPEquivalence` is `NP`-hard over every encodable field `F` of characteristic `0`,
unconditionally under standard Lean axioms. -/
theorem HomogeneousROABPEquivalence_npHard (F : Type) [Field F] [CharZero F]
    (encF : F ↪ List Bool) :
    NPHard (encROABPEquiv encF) (HomogeneousROABPEquivalence F) :=
  GavrilReduction.CutWidth_npHard.trans
    ⟨CharZeroReduction.toHomogROABPEquiv (1 : F),
      CharZeroReduction.computableInPolyTime_toHomogROABPEquiv encF (1 : F),
      fun x => by
        rw [mem_HomogeneousROABPEquivalence]
        exact (CharZeroReduction.toHomogROABPEquiv_mem_iff id (1 : F) rfl x).symm⟩

/-- `ROABPEquivalence` is `NP`-hard over every encodable field `F` of characteristic `0`. -/
theorem ROABPEquivalence_npHard_charZero (F : Type) [Field F] [CharZero F]
    (encF : F ↪ List Bool) :
    NPHard (encROABPEquiv encF) (ROABPEquivalence F) :=
  GavrilReduction.CutWidth_npHard.trans
    ⟨CharZeroReduction.toHomogROABPEquiv (1 : F),
      CharZeroReduction.computableInPolyTime_toHomogROABPEquiv encF (1 : F),
      fun x => by
        rw [mem_ROABPEquivalence]
        have h := CharZeroReduction.toHomogROABPEquiv_mem_iff id (1 : F) rfl x
        constructor
        · intro hx; exact (h.mpr hx).2
        · intro hmem
          have hhom : ∃ d,
            ((CharZeroReduction.toHomogROABPEquiv (1 : F) x).poly.toMvPoly).IsHomogeneous d := by
            by_cases hn2 : x.graph.distinctVertices.length < 2
            · have hdef : CharZeroReduction.toHomogROABPEquiv (1 : F) x = ⟨⟨1, [(1, [])]⟩, 1⟩ := by
                unfold CharZeroReduction.toHomogROABPEquiv; exact ite_eq_left hn2
              rw [hdef]; dsimp only
              rw [SparsePoly.toMvPoly_eq_toMvPolyWith, SparsePoly.toMvPolyWith_singleton_empty,
                id_eq, map_one]
              exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
            · by_cases hbig : (WallReduction.canonicalEdges x.graph).length ≤ x.bound
              · have hdef :
                    CharZeroReduction.toHomogROABPEquiv (1 : F) x = ⟨⟨1, [(1, [])]⟩, 1⟩ := by
                  unfold CharZeroReduction.toHomogROABPEquiv
                  rw [ite_eq_right hn2, ite_eq_left hbig]
                rw [hdef]; dsimp only
                rw [SparsePoly.toMvPoly_eq_toMvPolyWith, SparsePoly.toMvPolyWith_singleton_empty,
                  id_eq, map_one]
                exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
              · have hdef : CharZeroReduction.toHomogROABPEquiv (1 : F) x =
                    ⟨CharZeroReduction.sparseHomogOrbitGraph (1 : F) x.graph, x.bound + 2⟩ := by
                  unfold CharZeroReduction.toHomogROABPEquiv
                  rw [ite_eq_right hn2, ite_eq_right hbig]
                rw [hdef]; dsimp only
                rw [SparsePoly.toMvPoly_eq_toMvPolyWith,
                  CharZeroReduction.sparseHomogOrbitGraph_toMvPolyWith id (1 : F) rfl]
                exact ⟨_, homogOrbitPoly_isHomogeneous F _⟩
          exact h.mp ⟨hhom, hmem⟩⟩

/-- **Theorem 4.3 over arbitrary characteristic-`0` fields** (`hardness.tex:48-51`):
for EVERY field `F : Type*` of characteristic `0` (including `ℝ` and `ℂ`),
`HomogeneousROABPEquivalenceInt F` is `NP`-hard unconditionally under standard Lean axioms. -/
theorem HomogeneousROABPEquivalenceInt_npHard (F : Type*) [Field F] [CharZero F] :
    NPHard (encROABPEquiv encIntBin) (HomogeneousROABPEquivalenceInt F) :=
  GavrilReduction.CutWidth_npHard.trans
    ⟨CharZeroReduction.toHomogROABPEquiv (1 : ℤ),
      CharZeroReduction.computableInPolyTime_toHomogROABPEquiv encIntBin (1 : ℤ),
      fun x => by
        rw [mem_HomogeneousROABPEquivalenceInt]
        exact (CharZeroReduction.toHomogROABPEquiv_mem_iff
          (Int.cast : ℤ → F) (1 : ℤ) Int.cast_one x).symm⟩

/-- `ROABPEquivalenceInt F` is `NP`-hard over every field `F : Type*` of characteristic `0`. -/
theorem ROABPEquivalenceInt_npHard_charZero (F : Type*) [Field F] [CharZero F] :
    NPHard (encROABPEquiv encIntBin) (ROABPEquivalenceInt F) :=
  GavrilReduction.CutWidth_npHard.trans
    ⟨CharZeroReduction.toHomogROABPEquiv (1 : ℤ),
      CharZeroReduction.computableInPolyTime_toHomogROABPEquiv encIntBin (1 : ℤ),
      fun x => by
        rw [mem_ROABPEquivalenceInt]
        have h := CharZeroReduction.toHomogROABPEquiv_mem_iff
          (Int.cast : ℤ → F) (1 : ℤ) Int.cast_one x
        constructor
        · intro hx; exact (h.mpr hx).2
        · intro hmem
          have hhom : ∃ d, ((CharZeroReduction.toHomogROABPEquiv (1 : ℤ)
              x).poly.toMvPolyOver F).IsHomogeneous d := by
            by_cases hn2 : x.graph.distinctVertices.length < 2
            · have hdef : CharZeroReduction.toHomogROABPEquiv (1 : ℤ) x = ⟨⟨1, [(1, [])]⟩, 1⟩ := by
                unfold CharZeroReduction.toHomogROABPEquiv; exact ite_eq_left hn2
              rw [hdef]; dsimp only
              rw [SparsePoly.toMvPolyOver_eq_toMvPolyWith, SparsePoly.toMvPolyWith_singleton_empty,
                Int.cast_one, map_one]
              exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
            · by_cases hbig : (WallReduction.canonicalEdges x.graph).length ≤ x.bound
              · have hdef :
                    CharZeroReduction.toHomogROABPEquiv (1 : ℤ) x = ⟨⟨1, [(1, [])]⟩, 1⟩ := by
                  unfold CharZeroReduction.toHomogROABPEquiv
                  rw [ite_eq_right hn2, ite_eq_left hbig]
                rw [hdef]; dsimp only
                rw [SparsePoly.toMvPolyOver_eq_toMvPolyWith,
                  SparsePoly.toMvPolyWith_singleton_empty,
                  Int.cast_one, map_one]
                exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
              · have hdef : CharZeroReduction.toHomogROABPEquiv (1 : ℤ) x =
                    ⟨CharZeroReduction.sparseHomogOrbitGraph (1 : ℤ) x.graph, x.bound + 2⟩ := by
                  unfold CharZeroReduction.toHomogROABPEquiv
                  rw [ite_eq_right hn2, ite_eq_right hbig]
                rw [hdef]; dsimp only
                rw [SparsePoly.toMvPolyOver_eq_toMvPolyWith,
                  CharZeroReduction.sparseHomogOrbitGraph_toMvPolyWith
                    (Int.cast : ℤ → F) (1 : ℤ) Int.cast_one]
                exact ⟨_, homogOrbitPoly_isHomogeneous F _⟩
          exact h.mp ⟨hhom, hmem⟩⟩

end Papers.arxiv_2509_13238
