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

public import Papers.arxiv_2509_13238.CharPOrbitPoly
public import Papers.arxiv_2509_13238.CharZeroHardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Papers.arxiv_2509_13238.Inapprox

/-!
# Hardness of ROABP Equivalence Testing in Characteristic `p` and Over All Fields (Section 4.2)

This module completes Section 4.2 (`hardness.tex:103-171`) and Theorem 1.5 (`intro.tex:78-80`) of
`arXiv:2509.13238`, proving unconditionally under standard Lean axioms that `ROABP-Equivalence`
(Problem 1.4) is `NP`-hard over every field of positive characteristic `p`
and therefore over every field `F` regardless of characteristic.

## Main definitions

* `Papers.arxiv_2509_13238.CharPReduction.toCharPROABPEquiv`: polynomial-time reduction from
  `CutWidth3` to `ROABP-Equivalence` in characteristic `p`.

## Main results

* `Papers.arxiv_2509_13238.ROABPEquivalence_npHard_charP`,
  `Papers.arxiv_2509_13238.ROABPEquivalenceInt_npHard_charP`: Theorem 4.6.
* `Papers.arxiv_2509_13238.ROABPEquivalence_npHard`,
  `Papers.arxiv_2509_13238.ROABPEquivalenceInt_npHard`: Theorem 1.5 (`intro.tex:78-80`).
-/

public section

namespace Papers.arxiv_2509_13238

open MvPolynomial Finset Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Reduction and Theorem 4.6 -/

namespace CharPReduction

private theorem of_fun_eq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (h : ComputableInPolyTime f encA encB) (heq : ∀ x, g x = f x) :
    ComputableInPolyTime g encA encB :=
  h.of_enc_eq fun x => congrArg encB (heq x)

/-- Threshold `M = max (m + 4) 7` for a graph with `m` edges (`hardness.tex:112`). -/
@[expose] def charPM (m : ℕ) : ℕ := max (m + 4) 7

/-- Smallest prime power `p ^ L > M` (`hardness.tex:112`): `L = Nat.clog p (M + 1)`. -/
@[expose] def charPL (p m : ℕ) : ℕ := Nat.clog p (charPM m + 1)

/-- Sparse edge terms of `charPOrbitPoly` for graph `G`. -/
def sparseCharPEdgeTerms {R : Type} (oneR : R) (G : Cslib.Complexity.Graph) :
    List (R × List (ℕ × ℕ)) :=
  (WallReduction.canonicalEdges G).map fun e =>
    (oneR, [(e.1, InapproxReduction.neighborIdxList G e.1 e.2 + 1),
      (e.2, InapproxReduction.neighborIdxList G e.2 e.1 + 1)])

/-- Sparse prime-power diagonal terms `∑_j x_j^{D_j}` of `charPOrbitPoly` for graph `G`. -/
def sparseCharPPowTerms {R : Type} (p : ℕ) (oneR : R) (G : Cslib.Complexity.Graph) :
    List (R × List (ℕ × ℕ)) :=
  (List.range G.distinctVertices.length).map fun j =>
    (oneR, [(j, (p ^ charPL p (WallReduction.canonicalEdges G).length - 1) +
      j * p ^ charPL p (WallReduction.canonicalEdges G).length)])

/-- Sparse representation of `charPOrbitPoly` for graph `G` with coefficient `oneR : R`. -/
def sparseCharPOrbitGraph {R : Type} (p : ℕ) (oneR : R) (G : Cslib.Complexity.Graph) :
    SparsePoly R :=
  ⟨G.distinctVertices.length, sparseCharPEdgeTerms oneR G ++ sparseCharPPowTerms p oneR G⟩

/-- Polynomial-time reduction from `CutWidth3` to `ROABPEquivalence` in characteristic `p`
(`hardness.tex:109-118`). -/
def toCharPROABPEquiv {R : Type} (p : ℕ) (oneR : R) (x : CutWidthInstance) :
    ROABPEquivInstance R :=
  if !InapproxReduction.hasMaxDegreeLe3Bool x.graph then
    ⟨⟨1, [(oneR, [])]⟩, 0⟩
  else if x.graph.distinctVertices.length < 2 then
    ⟨⟨1, [(oneR, [])]⟩, 1⟩
  else if (WallReduction.canonicalEdges x.graph).length ≤ x.bound then
    ⟨⟨1, [(oneR, [])]⟩, 1⟩
  else
    ⟨sparseCharPOrbitGraph p oneR x.graph, x.bound + 2⟩

private theorem computableInPolyTime_sparseCharPEdgeTerms {R : Type} (encR : R ↪ List Bool)
    (oneR : R) :
    ComputableInPolyTime (sparseCharPEdgeTerms oneR) encGraph
      (encList (encPair encR (encList (encPair encNat encNat)))) := by
  set encP := encPair encGraph (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1) encP encGraph :=
    fst encGraph (encPair encNat encNat)
  have he1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.1) encP encNat :=
    of_fun_eq ((fst encNat encNat).comp (snd encGraph (encPair encNat encNat))) fun _ => rfl
  have he2 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.2) encP encNat :=
    of_fun_eq ((snd encNat encNat).comp (snd encGraph (encPair encNat encNat))) fun _ => rfl
  have hr1 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) => InapproxReduction.neighborIdxList p.1 p.2.1 p.2.2 + 1)
      encP encNat :=
    unary_to_binary.comp (unary_add'
      (of_fun_eq (InapproxReduction.computableInPolyTime_neighborIdxList.comp
        ((hG.prod he1).prod he2)) fun _ => rfl) (const 1))
  have hr2 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) => InapproxReduction.neighborIdxList p.1 p.2.2 p.2.1 + 1)
      encP encNat :=
    unary_to_binary.comp (unary_add'
      (of_fun_eq (InapproxReduction.computableInPolyTime_neighborIdxList.comp
        ((hG.prod he2).prod he1)) fun _ => rfl) (const 1))
  have hnil : ComputableInPolyTime (fun _ : Graph × (ℕ × ℕ) => ([] : List (ℕ × ℕ)))
      encP (encList (encPair encNat encNat)) := const []
  have hlist2 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        [(p.2.1, InapproxReduction.neighborIdxList p.1 p.2.1 p.2.2 + 1),
         (p.2.2, InapproxReduction.neighborIdxList p.1 p.2.2 p.2.1 + 1)])
      encP (encList (encPair encNat encNat)) :=
    (he1.prod hr1).cons' ((he2.prod hr2).cons' hnil)
  have hbody : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        (oneR, [(p.2.1, InapproxReduction.neighborIdxList p.1 p.2.1 p.2.2 + 1),
          (p.2.2, InapproxReduction.neighborIdxList p.1 p.2.2 p.2.1 + 1)]))
      encP (encPair encR (encList (encPair encNat encNat))) :=
    (const oneR).prod hlist2
  exact mapWithInput (encA := encPair encNat encNat)
    WallReduction.computableInPolyTime_canonicalEdges hbody

private theorem computableInPolyTime_charPPow (p : ℕ) :
    ComputableInPolyTime
      (fun G : Graph => p ^ charPL p (WallReduction.canonicalEdges G).length)
      encGraph encUnary := by
  have hm : ComputableInPolyTime (fun G : Graph => (WallReduction.canonicalEdges G).length)
      encGraph encUnary := by
    simpa only [Function.comp_def] using
      (length_list (encPair encNat encNat)).comp WallReduction.computableInPolyTime_canonicalEdges
  have hm4 : ComputableInPolyTime (fun G : Graph => (WallReduction.canonicalEdges G).length + 4)
      encGraph encUnary := unary_add' hm (const 4)
  have hle : ComputableInPolyTime
      (fun G : Graph => decide ((WallReduction.canonicalEdges G).length + 4 ≤ 7))
      encGraph encBool := unary_le' hm4 (const 7)
  have hM : ComputableInPolyTime (fun G : Graph => charPM (WallReduction.canonicalEdges G).length)
      encGraph encUnary :=
    of_fun_eq (hle.ite (const 7) hm4) fun G => by
      unfold charPM
      by_cases h : (WallReduction.canonicalEdges G).length + 4 ≤ 7
      · simp [h]
      · simp [h, max_eq_left (by omega : 7 ≤ (WallReduction.canonicalEdges G).length + 4)]
  have hM1 : ComputableInPolyTime
      (fun G : Graph => charPM (WallReduction.canonicalEdges G).length + 1)
      encGraph encUnary := unary_add' hM (const 1)
  exact of_fun_eq (unary_pow_clog_const hM1 p p) fun _ => rfl

private theorem computableInPolyTime_sparseCharPPowTerms {R : Type} (encR : R ↪ List Bool)
    (p : ℕ) (oneR : R) :
    ComputableInPolyTime (sparseCharPPowTerms p oneR) encGraph
      (encList (encPair encR (encList (encPair encNat encNat)))) := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    by fun_prop
  have hlist : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    of_fun_eq (range.comp hn) fun _ => rfl
  set encP := encPair encGraph encUnary
  have hpPow : ComputableInPolyTime
      (fun q : Graph × ℕ => p ^ charPL p (WallReduction.canonicalEdges q.1).length)
      encP encUnary :=
    of_fun_eq ((computableInPolyTime_charPPow p).comp (fst encGraph encUnary)) fun _ => rfl
  have hjU : ComputableInPolyTime (fun q : Graph × ℕ => q.2) encP encUnary :=
    snd encGraph encUnary
  have hexpU : ComputableInPolyTime
      (fun q : Graph × ℕ =>
        (p ^ charPL p (WallReduction.canonicalEdges q.1).length - 1) +
          q.2 * p ^ charPL p (WallReduction.canonicalEdges q.1).length)
      encP encUnary :=
    unary_add' (unary_sub' hpPow (const 1)) (unary_mul' hjU hpPow)
  have hnil : ComputableInPolyTime (fun _ : Graph × ℕ => ([] : List (ℕ × ℕ)))
      encP (encList (encPair encNat encNat)) := const []
  have hsing : ComputableInPolyTime
      (fun q : Graph × ℕ =>
        [(q.2, (p ^ charPL p (WallReduction.canonicalEdges q.1).length - 1) +
          q.2 * p ^ charPL p (WallReduction.canonicalEdges q.1).length)])
      encP (encList (encPair encNat encNat)) :=
    ((unary_to_binary.comp hjU).prod (unary_to_binary.comp hexpU)).cons' hnil
  have hbody : ComputableInPolyTime
      (fun q : Graph × ℕ =>
        (oneR, [(q.2, (p ^ charPL p (WallReduction.canonicalEdges q.1).length - 1) +
          q.2 * p ^ charPL p (WallReduction.canonicalEdges q.1).length)]))
      encP (encPair encR (encList (encPair encNat encNat))) :=
    (const oneR).prod hsing
  exact mapWithInput (encA := encUnary) hlist hbody

private theorem computableInPolyTime_sparseCharPOrbitGraph {R : Type} (encR : R ↪ List Bool)
    (p : ℕ) (oneR : R) :
    ComputableInPolyTime (sparseCharPOrbitGraph p oneR) encGraph (encSparsePoly encR) := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    by fun_prop
  have hterms := (listAppend (encPair encR (encList (encPair encNat encNat)))).comp
    ((computableInPolyTime_sparseCharPEdgeTerms encR oneR).prod
      (computableInPolyTime_sparseCharPPowTerms encR p oneR))
  exact of_fun_eq (encSparsePoly_mk_polyTime hn hterms) fun _ => rfl

/-- `toCharPROABPEquiv` is computable in polynomial time. -/
theorem computableInPolyTime_toCharPROABPEquiv {R : Type} (encR : R ↪ List Bool)
    (p : ℕ) (oneR : R) :
    ComputableInPolyTime (toCharPROABPEquiv p oneR) encCutWidth (encROABPEquiv encR) := by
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
  have hc0 : ComputableInPolyTime
      (fun x : CutWidthInstance => !InapproxReduction.hasMaxDegreeLe3Bool x.graph)
      encCutWidth encBool := by
    simpa only [Function.comp_def] using
      bool_not.comp (InapproxReduction.computableInPolyTime_hasMaxDegreeLe3Bool.comp hG)
  have hc1 : ComputableInPolyTime
      (fun x : CutWidthInstance => decide (x.graph.distinctVertices.length < 2))
      encCutWidth encBool := unary_lt' hn (const 2)
  have hc2 : ComputableInPolyTime
      (fun x : CutWidthInstance => decide ((WallReduction.canonicalEdges x.graph).length ≤ x.bound))
      encCutWidth encBool := binary_le' (unary_to_binary.comp hmU) hb
  have hmain : ComputableInPolyTime
      (fun x : CutWidthInstance =>
        (⟨sparseCharPOrbitGraph p oneR x.graph, x.bound + 2⟩ : ROABPEquivInstance R))
      encCutWidth (encROABPEquiv encR) := by
    have hsp : ComputableInPolyTime
        (fun x : CutWidthInstance => sparseCharPOrbitGraph p oneR x.graph)
        encCutWidth (encSparsePoly encR) := by
      simpa only [Function.comp_def] using
        (computableInPolyTime_sparseCharPOrbitGraph encR p oneR).comp hG
    exact encROABPEquiv_mk_polyTime hsp (binary_add' hb (const 2))
  have hite := hc0.ite (const ⟨⟨1, [(oneR, [])]⟩, 0⟩)
    (hc1.ite (const ⟨⟨1, [(oneR, [])]⟩, 1⟩)
      (hc2.ite (const ⟨⟨1, [(oneR, [])]⟩, 1⟩) hmain))
  exact of_fun_eq hite fun x => by
    unfold toCharPROABPEquiv
    by_cases h0 : InapproxReduction.hasMaxDegreeLe3Bool x.graph = true <;>
      by_cases h1 : x.graph.distinctVertices.length < 2 <;>
      by_cases h2 : (WallReduction.canonicalEdges x.graph).length ≤ x.bound <;>
      simp [h0, h1, h2]

private theorem sparseCharPOrbitGraph_toMvPolyWith {R : Type} {F : Type*} [Field F]
    (cast : R → F) (p : ℕ) (oneR : R) (h1 : cast oneR = 1) (G : Cslib.Complexity.Graph) :
    (sparseCharPOrbitGraph p oneR G).toMvPolyWith cast =
      charPOrbitPoly F p (charPL p (WallReduction.canonicalEdges G).length)
        (WallReduction.idxGraph G) := by
  classical
  rw [SparsePoly.toMvPolyWith_eq_sum, charPOrbitPoly_eq_add]
  unfold sparseCharPOrbitGraph sparseCharPEdgeTerms sparseCharPPowTerms
  simp only [List.map_append, List.sum_append]
  congr 1
  · -- Edge sum
    have hnd := WallReduction.nodup_canonicalEdges G
    rw [List.map_map, ← List.sum_toFinset _ hnd]
    refine Finset.sum_bij
      (fun e he =>
        let h := (WallReduction.canonicalEdges_mem_iff G e).mp (List.mem_toFinset.mp he)
        (⟨e.1, lt_trans h.1 h.2.1⟩, ⟨e.2, h.2.1⟩))
      ?_ ?_ ?_ ?_
    · intro e he
      have h := (WallReduction.canonicalEdges_mem_iff G e).mp (List.mem_toFinset.mp he)
      refine mem_edgeSet.mpr ⟨h.1, ?_⟩
      change G.toSimpleGraph.Adj (G.vertexEquiv _).1 (G.vertexEquiv _).1
      rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
      exact h.2.2
    · intro e₁ _ e₂ _ heq
      exact Prod.ext (congrArg (fun p => p.1.val) heq) (congrArg (fun p => p.2.val) heq)
    · intro e he
      have he' := mem_edgeSet.mp he
      have hmem : (e.1.val, e.2.val) ∈ WallReduction.canonicalEdges G := by
        rw [WallReduction.canonicalEdges_mem_iff]
        refine ⟨he'.1, e.2.isLt, ?_⟩
        have hadj : G.toSimpleGraph.Adj (G.vertexEquiv e.1).1 (G.vertexEquiv e.2).1 := he'.2
        rwa [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply] at hadj
      exact ⟨(e.1.val, e.2.val), List.mem_toFinset.mpr hmem, by ext <;> rfl⟩
    · intro e he
      have h := (WallReduction.canonicalEdges_mem_iff G e).mp (List.mem_toFinset.mp he)
      have h1lt : e.1 < G.distinctVertices.length := lt_trans h.1 h.2.1
      have h2lt : e.2 < G.distinctVertices.length := h.2.1
      dsimp only [Function.comp_apply]
      rw [h1, map_one, one_mul]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        dite_eq_left h1lt, dite_eq_left h2lt]
      have hi1 := InapproxReduction.neighborIdxList_eq G ⟨e.1, h1lt⟩ ⟨e.2, h2lt⟩
      have hi2 := InapproxReduction.neighborIdxList_eq G ⟨e.2, h2lt⟩ ⟨e.1, h1lt⟩
      have hadj_idx : (WallReduction.idxGraph G).Adj ⟨e.1, h1lt⟩ ⟨e.2, h2lt⟩ := by
        change G.toSimpleGraph.Adj (G.vertexEquiv _).1 (G.vertexEquiv _).1
        rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
        exact h.2.2
      rw [neighborRank_eq_neighborIdx_add_one _ hadj_idx,
        neighborRank_eq_neighborIdx_add_one _ hadj_idx.symm, hi1, hi2]
  · -- Prime-power diagonal sum
    rw [List.map_map, ← List.sum_toFinset _ List.nodup_range]
    refine Finset.sum_bij
      (fun j hj => ⟨j, List.mem_range.mp (List.mem_toFinset.mp hj)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j _ => ⟨j.val, List.mem_toFinset.mpr (List.mem_range.mpr j.isLt), rfl⟩)
      (fun j hj => by
        have hjlt : j < G.distinctVertices.length := List.mem_range.mp (List.mem_toFinset.mp hj)
        dsimp only [Function.comp_apply]
        rw [h1, map_one, one_mul]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          dite_eq_left hjlt, charPExp_eq_add_mul])

/-- Correctness of `toCharPROABPEquiv` over any field `F` of prime characteristic `p`. -/
theorem toCharPROABPEquiv_mem_iff {R : Type} {F : Type*} [Field F] {p : ℕ}
    [Fact p.Prime] [CharP F p]
    (cast : R → F) (oneR : R) (h1 : cast oneR = 1) (x : CutWidthInstance) :
    InROABPOrbit (toCharPROABPEquiv p oneR x).bound
        ((toCharPROABPEquiv p oneR x).poly.toMvPolyWith cast) ↔
      x ∈ CutWidth3 := by
  have hp : p.Prime := Fact.out
  have htriv_poly :
      (({ numVars := 1, terms := [(oneR, [])] } : SparsePoly R).toMvPolyWith cast) =
        (1 : MvPolynomial (Fin 1) F) := by
    rw [SparsePoly.toMvPolyWith_singleton_empty, h1, map_one]
  have htriv_yes : InROABPOrbit 1 (1 : MvPolynomial (Fin 1) F) := by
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
  have htriv_no : ¬ InROABPOrbit 0 (1 : MvPolynomial (Fin 1) F) := by
    intro horb
    obtain ⟨A, b, R, heval, hRw⟩ := inROABPOrbit_iff.mp horb
    have h1eq : affineSubst (A : Matrix (Fin 1) (Fin 1) F) b (1 : MvPolynomial (Fin 1) F) = 1 :=
      map_one _
    rw [h1eq] at heval
    have hge : 1 ≤ R.width := by
      have hr := R.nisanRank_le_width 0
      rw [heval, Fin.val_zero, prefixSet_zero, nisanRank_empty one_ne_zero] at hr
      exact hr
    omega
  by_cases hdegF : (!InapproxReduction.hasMaxDegreeLe3Bool x.graph) = true
  · have hdef : toCharPROABPEquiv p oneR x = ⟨⟨1, [(oneR, [])]⟩, 0⟩ := by
      unfold toCharPROABPEquiv; exact ite_eq_left hdegF
    rw [hdef]; dsimp only; rw [htriv_poly]
    refine ⟨fun h => absurd h htriv_no, fun hx => ?_⟩
    rw [mem_CutWidth3] at hx
    have ht := (InapproxReduction.hasMaxDegreeLe3Bool_eq_true_iff x.graph).mpr hx.1
    simp [ht] at hdegF
  · have hdegT : HasMaxDegreeLe 3 x.graph := by
      rw [← InapproxReduction.hasMaxDegreeLe3Bool_eq_true_iff]
      simpa using hdegF
    by_cases hn2 : x.graph.distinctVertices.length < 2
    · have hdef : toCharPROABPEquiv p oneR x = ⟨⟨1, [(oneR, [])]⟩, 1⟩ := by
        unfold toCharPROABPEquiv; rw [ite_eq_right hdegF, ite_eq_left hn2]
      rw [hdef]; dsimp only; rw [htriv_poly]
      refine ⟨fun _ => ?_, fun _ => htriv_yes⟩
      rw [mem_CutWidth3]
      refine ⟨hdegT, ?_⟩
      rw [cutwidth_le_iff]
      classical
      obtain ⟨π⟩ := Fintype.truncEquivFin { v // v ∈ x.graph.vertices }
      refine ⟨π.symm, (cutwidthOfOrder_le_iff x.graph.induced π.symm).mpr fun k hk => ?_⟩
      have hcard : Fintype.card { v // v ∈ x.graph.vertices } =
        x.graph.distinctVertices.length := by
        rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
      have hk01 : k = 0 ∨ k = Fintype.card { v // v ∈ x.graph.vertices } := by omega
      rcases hk01 with rfl | rfl
      · simp
      · rw [layoutPrefix_card π.symm, cutSize_univ]; exact Nat.zero_le _
    · by_cases hbig : (WallReduction.canonicalEdges x.graph).length ≤ x.bound
      · have hdef : toCharPROABPEquiv p oneR x = ⟨⟨1, [(oneR, [])]⟩, 1⟩ := by
          unfold toCharPROABPEquiv
          rw [ite_eq_right hdegF, ite_eq_right hn2, ite_eq_left hbig]
        rw [hdef]; dsimp only; rw [htriv_poly]
        refine ⟨fun _ => ?_, fun _ => htriv_yes⟩
        rw [mem_CutWidth3]
        refine ⟨hdegT, ?_⟩
        have hm_eq := WallReduction.length_canonicalEdges_eq_card_edgeFinset x.graph
        exact (cutwidth_le_card_edgeFinset x.graph.induced).trans (by omega)
      · have hdef : toCharPROABPEquiv p oneR x =
            ⟨sparseCharPOrbitGraph p oneR x.graph, x.bound + 2⟩ := by
          unfold toCharPROABPEquiv
          rw [ite_eq_right hdegF, ite_eq_right hn2, ite_eq_right hbig]
        rw [hdef]; dsimp only
        push Not at hn2 hbig
        rw [sparseCharPOrbitGraph_toMvPolyWith cast p oneR h1 x.graph]
        change InROABPOrbit (x.bound + 2)
          (charPOrbitPoly F p (charPL p (WallReduction.canonicalEdges x.graph).length)
            (WallReduction.idxGraph x.graph)) ↔ x ∈ CutWidth3
        set m := (WallReduction.canonicalEdges x.graph).length
        set M := charPM m
        set L := charPL p m
        have hM7 : 7 ≤ M := le_max_right _ _
        have hMm : m + 4 ≤ M := le_max_left _ _
        have hML : M < p ^ L := by
          have hle : M + 1 ≤ p ^ L := Nat.le_pow_clog hp.one_lt (M + 1)
          omega
        have hL7 : 7 ≤ p ^ L - 1 := by omega
        have hdegIdx : ∀ v : Fin x.graph.distinctVertices.length,
            (WallReduction.idxGraph x.graph).degree v ≤ 3 := by
          intro v
          have hiso := WallReduction.idxGraph_iso x.graph
          rw [← hiso.symm.degree_eq v]
          exact (hasMaxDegreeLe_iff.mp hdegT) (hiso.symm v)
        have hro := roWidth_charPOrbitPoly F hn2 hdegIdx hL7
        have hne := charPOrbitPoly_ne_zero F (by omega) (WallReduction.idxGraph x.graph) hL7
        rw [mem_CutWidth3, Iso.cutwidth_eq (WallReduction.idxGraph_iso x.graph)]
        constructor
        · intro horb
          obtain ⟨A, b, R, heval, hRw⟩ := inROABPOrbit_iff.mp horb
          refine ⟨hdegT, ?_⟩
          by_cases hmon : IsMonomialMatrix A.val
          · have hle : roWidth (affineSubst A.val b
                (charPOrbitPoly F p L (WallReduction.idxGraph x.graph))) ≤ x.bound + 2 := by
              have hne' := affineSubst_ne_zero A b hne
              rw [roWidth_le_iff (by omega) hne']
              exact ⟨R.order, fun k => (heval ▸ R.nisanRank_le_width k).trans hRw⟩
            rw [roWidth_affineSubst_monomial (by omega) hmon b, hro] at hle
            omega
          · exfalso
            have hge := roWidthInOrder_affineSubst_charPOrbitPoly_ge F (by omega) hdegIdx hM7 hML
              A hmon b R.order
            have hne' := affineSubst_ne_zero A b hne
            have hle : roWidthInOrder R.order (affineSubst A.val b
                (charPOrbitPoly F p L (WallReduction.idxGraph x.graph))) ≤ x.bound + 2 := by
              rw [roWidthInOrder_le_iff (by omega) hne' R.order]
              exact fun k => (heval ▸ R.nisanRank_le_width k).trans hRw
            omega
        · rintro ⟨-, hcw⟩
          have hle : roWidth (charPOrbitPoly F p L (WallReduction.idxGraph x.graph)) ≤
              x.bound + 2 := by
            rw [hro]; omega
          obtain ⟨σ, hσ⟩ := (roWidth_le_iff (by omega) hne).mp hle
          obtain ⟨R, _, heval, hlw⟩ := exists_roabp_layerWidth_eq_nisanRank (by omega) hne σ
          rw [inROABPOrbit_iff]
          refine ⟨1, 0, R, ?_, (ROABP.width_le_iff R).mpr fun k => ?_⟩
          · rw [heval, Units.val_one, affineSubst_one_zero, AlgHom.id_apply]
          · rw [hlw k]; exact hσ k

end CharPReduction

/-- **Theorem 4.6 (`\label{thm:orbit_hardness_p}`, `hardness.tex:103-106`)**:
`ROABPEquivalence` is `NP`-hard over every encodable field `F` of prime characteristic `p`,
unconditionally under standard Lean axioms. -/
theorem ROABPEquivalence_npHard_charP (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (encF : F ↪ List Bool) :
    NPHard (encROABPEquiv encF) (ROABPEquivalence F) :=
  CutWidth3_npHard.trans
    ⟨CharPReduction.toCharPROABPEquiv p (1 : F),
      CharPReduction.computableInPolyTime_toCharPROABPEquiv encF p (1 : F),
      fun x => by
        rw [mem_ROABPEquivalence]
        exact (CharPReduction.toCharPROABPEquiv_mem_iff id (1 : F) rfl x).symm⟩

/-- **Theorem 4.6 over arbitrary characteristic-`p` fields**: for EVERY field `F : Type*` of
prime characteristic `p`, `ROABPEquivalenceInt F` is `NP`-hard unconditionally under standard Lean
axioms. -/
theorem ROABPEquivalenceInt_npHard_charP (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    NPHard (encROABPEquiv encIntBin) (ROABPEquivalenceInt F) :=
  CutWidth3_npHard.trans
    ⟨CharPReduction.toCharPROABPEquiv p (1 : ℤ),
      CharPReduction.computableInPolyTime_toCharPROABPEquiv encIntBin p (1 : ℤ),
      fun x => by
        rw [mem_ROABPEquivalenceInt]
        exact (CharPReduction.toCharPROABPEquiv_mem_iff
          (Int.cast : ℤ → F) (1 : ℤ) Int.cast_one x).symm⟩

/-! ### Theorem 1.5: Unconditional NP-Hardness Over Every Field `F` -/

/-- **Theorem 1.5 (`intro.tex:78-80`)**: testing equivalence to width-`w` ROABPs
(`ROABPEquivalence F`, Problem 1.4) is `NP`-hard over EVERY encodable field `F` (regardless of
characteristic), unconditionally under standard Lean axioms. -/
theorem ROABPEquivalence_npHard (F : Type) [Field F] (encF : F ↪ List Bool) :
    NPHard (encROABPEquiv encF) (ROABPEquivalence F) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  by_cases hp0 : p = 0
  · subst hp0
    have : CharZero F := CharP.charP_to_charZero F
    exact ROABPEquivalence_npHard_charZero F encF
  · have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero F p).resolve_right hp0⟩
    exact ROABPEquivalence_npHard_charP F p encF

/-- **Theorem 1.5 over arbitrary fields `F : Type*`**: for EVERY field `F : Type*` (of any
characteristic, including uncountable fields such as `ℝ`, `ℂ`, and `𝔽_p(t)`),
`ROABPEquivalenceInt F` is `NP`-hard unconditionally under standard Lean axioms. -/
theorem ROABPEquivalenceInt_npHard (F : Type*) [Field F] :
    NPHard (encROABPEquiv encIntBin) (ROABPEquivalenceInt F) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  by_cases hp0 : p = 0
  · subst hp0
    have : CharZero F := CharP.charP_to_charZero F
    exact ROABPEquivalenceInt_npHard_charZero F
  · have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero F p).resolve_right hp0⟩
    exact ROABPEquivalenceInt_npHard_charP F p

end Papers.arxiv_2509_13238
