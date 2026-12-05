module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Reduction.LinearApproximation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2506_21175.DecisionProblems
public import Papers.arxiv_2506_21175.Defs
public import Papers.arxiv_2506_21175.MinLinearArrangement
public import Papers.arxiv_2506_21175.PWiggleMinReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong NP-Completeness and Approximation Lower Bounds for `p-WiggleMin` and `Weighted-p-WiggleMin`

Formalization of **Theorem 4.2** (`main.tex:827-829`) and the approximation-preserving `LReduction`
and constant-factor approximation transfers of **Section 4.2** (`main.tex:832-841`) of
Dobler–Nöllenburg (*"On Minimizing Wiggle in Stacked Area Charts"*).

## Main definitions

* `Papers.arxiv_2506_21175.mlaToPWiggleMin`,
  `Papers.arxiv_2506_21175.mlaToWeightedPWiggleMin`.
* `Papers.arxiv_2506_21175.pWiggleMinOptProblem`,
  `Papers.arxiv_2506_21175.weightedPWiggleMinOptProblem`,
  `Papers.arxiv_2506_21175.recoverVertexOrdering`,
  `Papers.arxiv_2506_21175.mlaToPWiggleLReduction`,
  `Papers.arxiv_2506_21175.mlaToWeightedPWiggleLReduction`,
  `Papers.arxiv_2506_21175.HasConstFactorApprox`.

## Main results

* `Papers.arxiv_2506_21175.theorem_pWiggleMin_strongly_npComplete`,
  `Papers.arxiv_2506_21175.theorem_weightedPWiggleMin_strongly_npComplete` (Theorem 4.2).
* `Papers.arxiv_2506_21175.theorem_mla_ptas_of_pWiggleMin_ptas`,
  `Papers.arxiv_2506_21175.theorem_mla_ptas_of_weightedPWiggleMin_ptas`,
  `Papers.arxiv_2506_21175.theorem_mla_constApprox_of_pWiggleMin_constApprox`,
  `Papers.arxiv_2506_21175.theorem_mla_constApprox_of_weightedPWiggleMin_constApprox`.
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time computability of the Section 4.1 reductions -/

private lemma pwCongr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : f = g) :
    ComputableInPolyTime g encIn encOut :=
  h ▸ hf

private lemma pwPair {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma pwAnd {γ : Type} {encIn : γ ↪ List Bool} {p q : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) (hq : ComputableInPolyTime q encIn encBool) :
    ComputableInPolyTime (fun x => p x && q x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp (pwPair hp hq)

private lemma pwUnaryLt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool :=
  ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hf)
    (ComputableInPolyTime.unary_to_binary.comp hg)

private lemma computableInPolyTime_simpleEdgeIndices :
    ComputableInPolyTime simpleEdgeIndices encGraph (encList (encPair encUnary encUnary)) := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    pwCongr ((ComputableInPolyTime.length_list encNat).comp hV) rfl
  have hrng : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    pwCongr (ComputableInPolyTime.range.comp hn) rfl
  let encGA := encPair encGraph encUnary
  let encGAB := encPair encGA encUnary
  have hrngA : ComputableInPolyTime (fun p : Graph × ℕ => List.range p.1.distinctVertices.length)
      encGA (encList encUnary) :=
    pwCongr (hrng.comp (ComputableInPolyTime.fst encGraph encUnary)) rfl
  have hG_ab : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1) encGAB encGraph :=
    pwCongr ((ComputableInPolyTime.fst encGraph encUnary).comp
      (ComputableInPolyTime.fst encGA encUnary)) rfl
  have hV_ab : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices)
      encGAB (encList encNat) :=
    pwCongr (hV.comp hG_ab) rfl
  have ha_ab : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) encGAB encUnary :=
    pwCongr ((ComputableInPolyTime.snd encGraph encUnary).comp
      (ComputableInPolyTime.fst encGA encUnary)) rfl
  have hb_ab : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) encGAB encUnary :=
    ComputableInPolyTime.snd encGA encUnary
  have hcond : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        decide (q.1.2 < q.2) &&
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0)) encGAB encBool :=
    pwAnd (pwUnaryLt ha_ab hb_ab)
      (Graph.computableInPolyTime_adjBool_comp hG_ab
        (ComputableInPolyTime.listGetDWithInput hV_ab ha_ab 0)
        (ComputableInPolyTime.listGetDWithInput hV_ab hb_ab 0))
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun b =>
          decide (p.2 < b) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0)
              (p.1.distinctVertices.getD b 0)) encGA (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrngA hcond
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((List.range p.1.distinctVertices.length).filter fun b =>
          decide (p.2 < b) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0)
              (p.1.distinctVertices.getD b 0)).map fun b => (p.2, b))
      encGA (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.mapWithInput hfilt (pwPair ha_ab hb_ab)
  exact pwCongr (ComputableInPolyTime.flatMapWithInput hrng hinner) rfl

private lemma computableInPolyTime_mlaWiggleEntry :
    ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => mlaWiggleEntry q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary) encUnary := by
  let encE := encList (encPair encUnary encUnary)
  let encEI := encPair encE encUnary
  let encQ := encPair encEI encUnary
  have hE : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.1) encQ encE :=
    pwCongr ((ComputableInPolyTime.fst encE encUnary).comp
      (ComputableInPolyTime.fst encEI encUnary)) rfl
  have hi : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
    pwCongr ((ComputableInPolyTime.snd encE encUnary).comp
      (ComputableInPolyTime.fst encEI encUnary)) rfl
  have ht : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encEI encUnary
  have hElen : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.1.length)
      encQ encUnary :=
    pwCongr ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hE) rfl
  have htake : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => q.1.1.take q.2)
      encQ encE :=
    ComputableInPolyTime.listTakeWithInput hE ht
  let encQE := encPair encQ (encPair encUnary encUnary)
  have hi' : ComputableInPolyTime (fun r : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.2)
      encQE encUnary :=
    pwCongr (hi.comp (ComputableInPolyTime.fst encQ (encPair encUnary encUnary))) rfl
  have he1 : ComputableInPolyTime (fun r : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => r.2.1)
      encQE encUnary :=
    pwCongr ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd encQ (encPair encUnary encUnary))) rfl
  have he2 : ComputableInPolyTime (fun r : ((List (ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => r.2.2)
      encQE encUnary :=
    pwCongr ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encQ (encPair encUnary encUnary))) rfl
  have hc1 : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => ((q.1.1.take q.2).filter fun e => q.1.2 == e.1).length)
      encQ encUnary :=
    pwCongr ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.filterWithInput htake (ComputableInPolyTime.unary_beq hi' he1))) rfl
  have hc2 : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => ((q.1.1.take q.2).filter fun e => q.1.2 == e.2).length)
      encQ encUnary :=
    pwCongr ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.filterWithInput htake (ComputableInPolyTime.unary_beq hi' he2))) rfl
  have hres := ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_add' hElen hc1) hc2
  refine pwCongr hres ?_
  funext q
  exact (mlaWiggleEntry_eq_filter_lengths q.1.1 q.1.2 q.2).symm

/-- `mlaToWiggleRows` is polynomial-time computable into unary-encoded time-series matrices. -/
theorem computableInPolyTime_mlaToWiggleRows_unary :
    ComputableInPolyTime mlaToWiggleRows encGraph (encList (encList encUnary)) := by
  let encE := encList (encPair encUnary encUnary)
  have hE := computableInPolyTime_simpleEdgeIndices
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    pwCongr ((ComputableInPolyTime.length_list encNat).comp hV) rfl
  have hrngN : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    pwCongr (ComputableInPolyTime.range.comp hn) rfl
  let encGI := encPair encGraph encUnary
  let encGIT := encPair encGI encUnary
  have hE_gi : ComputableInPolyTime (fun p : Graph × ℕ => simpleEdgeIndices p.1) encGI encE :=
    pwCongr (hE.comp (ComputableInPolyTime.fst encGraph encUnary)) rfl
  have hrngT : ComputableInPolyTime
      (fun p : Graph × ℕ => List.range ((simpleEdgeIndices p.1).length + 1))
      encGI (encList encUnary) :=
    pwCongr (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add'
        (pwCongr ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hE_gi) rfl)
        (ComputableInPolyTime.const 1))) rfl
  have hE_git : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => simpleEdgeIndices q.1.1)
      encGIT encE :=
    pwCongr (hE_gi.comp (ComputableInPolyTime.fst encGI encUnary)) rfl
  have hi_git : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) encGIT encUnary :=
    pwCongr ((ComputableInPolyTime.snd encGraph encUnary).comp
      (ComputableInPolyTime.fst encGI encUnary)) rfl
  have ht_git : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) encGIT encUnary :=
    ComputableInPolyTime.snd encGI encUnary
  have hentry : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => mlaWiggleEntry (simpleEdgeIndices q.1.1) q.1.2 q.2)
      encGIT encUnary :=
    pwCongr (computableInPolyTime_mlaWiggleEntry.comp
      (pwPair (pwPair hE_git hi_git) ht_git)) rfl
  have hrow : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range ((simpleEdgeIndices p.1).length + 1)).map fun t =>
          mlaWiggleEntry (simpleEdgeIndices p.1) p.2 t)
      encGI (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hrngT hentry
  exact pwCongr (ComputableInPolyTime.mapWithInput hrngN hrow) rfl

/-- `mlaToWeightedWiggleRows` is polynomial-time computable into unary-encoded matrices. -/
theorem computableInPolyTime_mlaToWeightedWiggleRows_unary :
    ComputableInPolyTime mlaToWeightedWiggleRows encGraph (encList (encList encUnary)) := by
  let encE := encList (encPair encUnary encUnary)
  have hE := computableInPolyTime_simpleEdgeIndices
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hrngN : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    pwCongr (ComputableInPolyTime.range.comp
      (pwCongr ((ComputableInPolyTime.length_list encNat).comp hV) rfl)) rfl
  let encGI := encPair encGraph encUnary
  let encGIE := encPair encGI (encPair encUnary encUnary)
  have hE_gi : ComputableInPolyTime (fun p : Graph × ℕ => simpleEdgeIndices p.1) encGI encE :=
    pwCongr (hE.comp (ComputableInPolyTime.fst encGraph encUnary)) rfl
  have hi_gie : ComputableInPolyTime (fun q : (Graph × ℕ) × (ℕ × ℕ) => q.1.2) encGIE encUnary :=
    pwCongr ((ComputableInPolyTime.snd encGraph encUnary).comp
      (ComputableInPolyTime.fst encGI (encPair encUnary encUnary))) rfl
  have he1 : ComputableInPolyTime (fun q : (Graph × ℕ) × (ℕ × ℕ) => q.2.1) encGIE encUnary :=
    pwCongr ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd encGI (encPair encUnary encUnary))) rfl
  have he2 : ComputableInPolyTime (fun q : (Graph × ℕ) × (ℕ × ℕ) => q.2.2) encGIE encUnary :=
    pwCongr ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encGI (encPair encUnary encUnary))) rfl
  have hblk : ComputableInPolyTime
      (fun q : (Graph × ℕ) × (ℕ × ℕ) =>
        if q.1.2 == q.2.1 then [1, 2, 1, 0]
        else if q.1.2 == q.2.2 then [1, 0, 1, 2]
        else [1, 1, 1, 1]) encGIE (encList encUnary) :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hi_gie he1)
      (ComputableInPolyTime.const [1, 2, 1, 0])
      (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hi_gie he2)
        (ComputableInPolyTime.const [1, 0, 1, 2])
        (ComputableInPolyTime.const [1, 1, 1, 1]))
  have hflat : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (simpleEdgeIndices p.1).flatMap fun e =>
          if p.2 == e.1 then [1, 2, 1, 0]
          else if p.2 == e.2 then [1, 0, 1, 2]
          else [1, 1, 1, 1]) encGI (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput hE_gi hblk
  have hrow : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((simpleEdgeIndices p.1).flatMap fun e =>
          if p.2 == e.1 then [1, 2, 1, 0]
          else if p.2 == e.2 then [1, 0, 1, 2]
          else [1, 1, 1, 1]) ++ [1, 1, 1, 1, 1]) encGI (encList encUnary) :=
    ComputableInPolyTime.listAppend' hflat (ComputableInPolyTime.const [1, 1, 1, 1, 1])
  exact pwCongr (ComputableInPolyTime.mapWithInput hrngN hrow) rfl

private lemma pwRowsUnaryToBin {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List (List ℕ)}
    (hf : ComputableInPolyTime f encIn (encList (encList encUnary))) :
    ComputableInPolyTime f encIn (encList (encList encNat)) := by
  have hrow : ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encNat) :=
    pwCongr (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary)
      (funext fun l => by simp)
  exact pwCongr ((ComputableInPolyTime.map hrow).comp hf) (funext fun x => by simp)

/-- `mlaToWiggleRows` is polynomial-time computable into binary-encoded time-series matrices. -/
theorem computableInPolyTime_mlaToWiggleRows_bin :
    ComputableInPolyTime mlaToWiggleRows encGraph (encList (encList encNat)) :=
  pwRowsUnaryToBin computableInPolyTime_mlaToWiggleRows_unary

/-- `mlaToWeightedWiggleRows` is polynomial-time computable into binary-encoded matrices. -/
theorem computableInPolyTime_mlaToWeightedWiggleRows_bin :
    ComputableInPolyTime mlaToWeightedWiggleRows encGraph (encList (encList encNat)) :=
  pwRowsUnaryToBin computableInPolyTime_mlaToWeightedWiggleRows_unary

/-! ### Theorem 4.2: Strong `NP`-Completeness of `p-WiggleMin` and `Weighted-p-WiggleMin` -/

/-- Polynomial-time reduction from `MinLinearArrangement` to unary-encoded `p-WiggleMin`
(`main.tex:795-829`). The bound is clamped to `n * m`, which dominates every linear arrangement
cost on `x.graph`. -/
def mlaToPWiggleMin (x : MinLinearArrangementInstance) : WiggleMinInstance :=
  let m := (simpleEdgeIndices x.graph).length
  let n := x.graph.distinctVertices.length
  ⟨mlaToWiggleRows x.graph, m + 1, min (n * m) x.bound⟩

/-- Polynomial-time reduction from `MinLinearArrangement` to unary-encoded `Weighted-p-WiggleMin`
(`main.tex:826-829`). -/
def mlaToWeightedPWiggleMin (x : MinLinearArrangementInstance) : WiggleMinInstance :=
  let m := (simpleEdgeIndices x.graph).length
  let n := x.graph.distinctVertices.length
  ⟨mlaToWeightedWiggleRows x.graph, 4 * (m + 1) + 1, 4 * min (n * m) x.bound⟩

private lemma computableInPolyTime_mlaToPWiggleMin :
    ComputableInPolyTime mlaToPWiggleMin encMinLinearArrangement encWiggleMinUnary := by
  have hunpack : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => (x.graph, x.bound))
      encMinLinearArrangement (encPair encGraph encNat) :=
    ComputableInPolyTime.of_eq fun x => (encMinLinearArrangement_apply x).symm
  have hG : ComputableInPolyTime (fun x : MinLinearArrangementInstance => x.graph)
      encMinLinearArrangement encGraph :=
    pwCongr ((ComputableInPolyTime.fst encGraph encNat).comp hunpack) rfl
  have hB : ComputableInPolyTime (fun x : MinLinearArrangementInstance => x.bound)
      encMinLinearArrangement encNat :=
    pwCongr ((ComputableInPolyTime.snd encGraph encNat).comp hunpack) rfl
  have hrows : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => mlaToWiggleRows x.graph)
      encMinLinearArrangement (encList (encList encUnary)) :=
    pwCongr (computableInPolyTime_mlaToWiggleRows_unary.comp hG) rfl
  have hm : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => (simpleEdgeIndices x.graph).length)
      encMinLinearArrangement encUnary :=
    pwCongr ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      (pwCongr (computableInPolyTime_simpleEdgeIndices.comp hG) rfl)) rfl
  have hn : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => x.graph.distinctVertices.length)
      encMinLinearArrangement encUnary :=
    pwCongr ((ComputableInPolyTime.length_list encNat).comp
      (pwCongr (Graph.computableInPolyTime_distinctVertices.comp hG) rfl)) rfl
  have hℓ : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => (simpleEdgeIndices x.graph).length + 1)
      encMinLinearArrangement encUnary :=
    ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
  have hbd : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance =>
        min (x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length) x.bound)
      encMinLinearArrangement encUnary :=
    ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.unary_mul' hn hm) hB
  have hpack : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × ℕ => (⟨q.1.1, q.1.2, q.2⟩ : WiggleMinInstance))
      (encPair (encPair (encList (encList encUnary)) encUnary) encUnary) encWiggleMinUnary :=
    ComputableInPolyTime.of_eq fun q => encWiggleMinUnary_apply ⟨q.1.1, q.1.2, q.2⟩
  exact pwCongr (hpack.comp (pwPair (pwPair hrows hℓ) hbd)) rfl

private lemma computableInPolyTime_mlaToWeightedPWiggleMin :
    ComputableInPolyTime mlaToWeightedPWiggleMin encMinLinearArrangement encWiggleMinUnary := by
  have hunpack : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => (x.graph, x.bound))
      encMinLinearArrangement (encPair encGraph encNat) :=
    ComputableInPolyTime.of_eq fun x => (encMinLinearArrangement_apply x).symm
  have hG : ComputableInPolyTime (fun x : MinLinearArrangementInstance => x.graph)
      encMinLinearArrangement encGraph :=
    pwCongr ((ComputableInPolyTime.fst encGraph encNat).comp hunpack) rfl
  have hB : ComputableInPolyTime (fun x : MinLinearArrangementInstance => x.bound)
      encMinLinearArrangement encNat :=
    pwCongr ((ComputableInPolyTime.snd encGraph encNat).comp hunpack) rfl
  have hrows : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => mlaToWeightedWiggleRows x.graph)
      encMinLinearArrangement (encList (encList encUnary)) :=
    pwCongr (computableInPolyTime_mlaToWeightedWiggleRows_unary.comp hG) rfl
  have hm : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => (simpleEdgeIndices x.graph).length)
      encMinLinearArrangement encUnary :=
    pwCongr ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      (pwCongr (computableInPolyTime_simpleEdgeIndices.comp hG) rfl)) rfl
  have hn : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => x.graph.distinctVertices.length)
      encMinLinearArrangement encUnary :=
    pwCongr ((ComputableInPolyTime.length_list encNat).comp
      (pwCongr (Graph.computableInPolyTime_distinctVertices.comp hG) rfl)) rfl
  have hℓ : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance =>
        4 * ((simpleEdgeIndices x.graph).length + 1) + 1)
      encMinLinearArrangement encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 1)
  have hbd : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance =>
        4 * min (x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length) x.bound)
      encMinLinearArrangement encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.unary_mul' hn hm) hB)
  have hpack : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × ℕ => (⟨q.1.1, q.1.2, q.2⟩ : WiggleMinInstance))
      (encPair (encPair (encList (encList encUnary)) encUnary) encUnary) encWiggleMinUnary :=
    ComputableInPolyTime.of_eq fun q => encWiggleMinUnary_apply ⟨q.1.1, q.1.2, q.2⟩
  exact pwCongr (hpack.comp (pwPair (pwPair hrows hℓ) hbd)) rfl

private lemma mlaToPWiggleMin_mem_iff {p : ℕ} (hp : 1 ≤ p) (x : MinLinearArrangementInstance) :
    x ∈ MinLinearArrangement ↔ mlaToPWiggleMin x ∈ PWiggleMinDecision p := by
  rw [mem_minLinearArrangement_iff, mem_pWiggleMinDecision_iff]
  have hrows : ∀ row ∈ mlaToWiggleRows x.graph,
      row.length = (simpleEdgeIndices x.graph).length + 1 :=
    mlaToWiggleRows_row_length x.graph
  simp only [mlaToPWiggleMin, Nat.le_add_left, true_and]
  rw [and_iff_right hrows]
  rw [ordering_equiv_perm x.graph (mlaToWiggleRows_length x.graph)]
  refine exists_congr fun π => ?_
  rw [lemma_linarr_reduction hp x.graph π]
  have hcast_iff :
      (mlaCost x.graph (List.ofFn fun i : Fin (mlaToWiggleRows x.graph).length =>
          x.graph.distinctVertices.getD (π i).val 0) : ℝ) ≤
        ((min (x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length)
          x.bound : ℕ) : ℝ) ↔
      mlaCost x.graph (List.ofFn fun i : Fin (mlaToWiggleRows x.graph).length =>
          x.graph.distinctVertices.getD (π i).val 0) ≤
        min (x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length) x.bound :=
    Nat.cast_le
  rw [hcast_iff, le_min_iff]
  have hdom :
      mlaCost x.graph (List.ofFn fun i : Fin (mlaToWiggleRows x.graph).length =>
          x.graph.distinctVertices.getD (π i).val 0) ≤
        x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length := by
    have hok := (ordering_equiv_perm x.graph (mlaToWiggleRows_length x.graph)
      (P := fun pOrd => pOrd = List.ofFn fun i : Fin (mlaToWiggleRows x.graph).length =>
        x.graph.distinctVertices.getD (π i).val 0)).mpr ⟨π, rfl⟩
    rcases hok with ⟨_, hnd, hmem, rfl⟩
    exact mlaCost_le_mul_edges x.graph hnd hmem
  exact ⟨fun h => ⟨hdom, h⟩, fun h => h.2⟩

private lemma mlaToWeightedPWiggleMin_mem_iff {p : ℕ} (hp : 1 ≤ p)
    (x : MinLinearArrangementInstance) :
    x ∈ MinLinearArrangement ↔ mlaToWeightedPWiggleMin x ∈ WeightedPWiggleMinDecision p := by
  rw [mem_minLinearArrangement_iff, mem_weightedPWiggleMinDecision_iff]
  have hrows : ∀ row ∈ mlaToWeightedWiggleRows x.graph,
      row.length = 4 * ((simpleEdgeIndices x.graph).length + 1) + 1 :=
    mlaToWeightedWiggleRows_row_length x.graph
  simp only [mlaToWeightedPWiggleMin, Nat.le_add_left, true_and]
  rw [and_iff_right hrows]
  rw [ordering_equiv_perm x.graph (mlaToWeightedWiggleRows_length x.graph)]
  refine exists_congr fun π => ?_
  rw [weightedPWiggleCost_mlaToWeightedWiggleRows hp x.graph π]
  have h4 :
      4 * (mlaCost x.graph (List.ofFn fun i : Fin (mlaToWeightedWiggleRows x.graph).length =>
          x.graph.distinctVertices.getD (π i).val 0) : ℝ) ≤
        ((4 * min (x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length)
          x.bound : ℕ) : ℝ) ↔
      mlaCost x.graph (List.ofFn fun i : Fin (mlaToWeightedWiggleRows x.graph).length =>
          x.graph.distinctVertices.getD (π i).val 0) ≤
        min (x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length) x.bound := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · intro h
      have h' : (mlaCost x.graph (List.ofFn fun i : Fin (mlaToWeightedWiggleRows x.graph).length =>
          x.graph.distinctVertices.getD (π i).val 0) : ℝ) ≤
        ((min (x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length)
          x.bound : ℕ) : ℝ) := by linarith
      exact_mod_cast h'
    · intro h
      have h' : (mlaCost x.graph (List.ofFn fun i : Fin (mlaToWeightedWiggleRows x.graph).length =>
          x.graph.distinctVertices.getD (π i).val 0) : ℝ) ≤
        ((min (x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length)
          x.bound : ℕ) : ℝ) := by exact_mod_cast h
      linarith
  rw [h4, le_min_iff]
  have hdom :
      mlaCost x.graph (List.ofFn fun i : Fin (mlaToWeightedWiggleRows x.graph).length =>
          x.graph.distinctVertices.getD (π i).val 0) ≤
        x.graph.distinctVertices.length * (simpleEdgeIndices x.graph).length := by
    have hok := (ordering_equiv_perm x.graph (mlaToWeightedWiggleRows_length x.graph)
      (P := fun pOrd => pOrd = List.ofFn fun i : Fin (mlaToWeightedWiggleRows x.graph).length =>
        x.graph.distinctVertices.getD (π i).val 0)).mpr ⟨π, rfl⟩
    rcases hok with ⟨_, hnd, hmem, rfl⟩
    exact mlaCost_le_mul_edges x.graph hnd hmem
  exact ⟨fun h => ⟨hdom, h⟩, fun h => h.2⟩

/-- `MinLinearArrangement` reduces in polynomial time to unary-encoded `p-WiggleMin` for every
`p ≥ 1`. -/
theorem polyTimeReducible_mla_pWiggleMin {p : ℕ} (hp : 1 ≤ p) :
    PolyTimeReducible encMinLinearArrangement encWiggleMinUnary
      MinLinearArrangement (PWiggleMinDecision p) :=
  ⟨mlaToPWiggleMin, computableInPolyTime_mlaToPWiggleMin, mlaToPWiggleMin_mem_iff hp⟩

/-- `MinLinearArrangement` reduces in polynomial time to unary-encoded `Weighted-p-WiggleMin` for
every `p ≥ 1`. -/
theorem polyTimeReducible_mla_weightedPWiggleMin {p : ℕ} (hp : 1 ≤ p) :
    PolyTimeReducible encMinLinearArrangement encWiggleMinUnary
      MinLinearArrangement (WeightedPWiggleMinDecision p) :=
  ⟨mlaToWeightedPWiggleMin, computableInPolyTime_mlaToWeightedPWiggleMin,
    mlaToWeightedPWiggleMin_mem_iff hp⟩

/-- **Theorem 4.2 (`main.tex:827-829`, unweighted part)**: For every integer `p ≥ 1`, the decision
variant of `p-WiggleMin` is strongly `NP`-complete (i.e., `NP`-complete under unary encoding
`encWiggleMinUnary`). -/
theorem theorem_pWiggleMin_strongly_npComplete {p : ℕ} (hp : 1 ≤ p) :
    NPComplete encWiggleMinUnary (PWiggleMinDecision p) :=
  ⟨pWiggleMin_mem_NP_unary p, mla_npComplete.2.trans (polyTimeReducible_mla_pWiggleMin hp)⟩

/-- **Theorem 4.2 (`main.tex:827-829`, weighted part)**: For every integer `p ≥ 1`, the decision
variant of `Weighted-p-WiggleMin` is strongly `NP`-complete (i.e., `NP`-complete under unary
encoding `encWiggleMinUnary`). -/
theorem theorem_weightedPWiggleMin_strongly_npComplete {p : ℕ} (hp : 1 ≤ p) :
    NPComplete encWiggleMinUnary (WeightedPWiggleMinDecision p) :=
  ⟨weightedPWiggleMin_mem_NP_unary p,
    mla_npComplete.2.trans (polyTimeReducible_mla_weightedPWiggleMin hp)⟩

/-! ### Section 4.2 Optimization Problems, `LReduction`s, and Approximation Transfers -/

private lemma length_encList_nat_perm_bound (rows : List (List ℕ)) (pIdx : List ℕ)
    (hnd : pIdx.Nodup) (hmem : ∀ v, v ∈ pIdx ↔ v ∈ List.range rows.length) :
    (encList encNat pIdx).length ≤
      (2 * (encList (encList encNat) rows).length + 1) *
        (encList (encList encNat) rows).length := by
  have hlen : pIdx.length = rows.length := length_of_nodup_mem_range hnd hmem
  have hrlen : rows.length ≤ (encList (encList encNat) rows).length :=
    length_le_length_encList (encList encNat) rows
  have hall : ∀ v ∈ pIdx, 2 * (encNat v).length + 1 ≤
      2 * (encList (encList encNat) rows).length + 1 := by
    intro v hv
    have hvlt : v < rows.length := List.mem_range.mp ((hmem v).mp hv)
    have hvl := length_encNat_le_self v
    omega
  rw [length_encList]
  have hsum : ∀ l : List ℕ, (∀ v ∈ l, 2 * (encNat v).length + 1 ≤
      2 * (encList (encList encNat) rows).length + 1) →
      (l.map fun x => 2 * (encNat x).length + 1).sum ≤
        l.length * (2 * (encList (encList encNat) rows).length + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro ha
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := ha a (List.mem_cons_self ..)
      have h2 := ih fun v hv => ha v (List.mem_cons_of_mem _ hv)
      nlinarith
  have hbound := hsum pIdx hall
  rw [hlen] at hbound
  nlinarith

private lemma permFeasible_mem_P :
    {q : List (List ℕ) × List ℕ |
      q.2.Nodup ∧ ∀ v, v ∈ q.2 ↔ v ∈ List.range q.1.length} ∈
    P (encPair (encList (encList encNat)) (encList encNat)) := by
  refine ⟨fun q => Graph.enumeratesBool (List.range q.1.length) q.2, ?_, fun q => ?_⟩
  · have hrng_un : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => List.range q.1.length)
        (encPair (encList (encList encNat)) (encList encNat)) (encList encUnary) :=
      pwCongr (ComputableInPolyTime.range.comp
        (pwCongr ((ComputableInPolyTime.length_list (encList encNat)).comp
          (ComputableInPolyTime.fst (encList (encList encNat)) (encList encNat))) rfl)) rfl
    have hrng_bin : ComputableInPolyTime (fun q : List (List ℕ) × List ℕ => List.range q.1.length)
        (encPair (encList (encList encNat)) (encList encNat)) (encList encNat) :=
      pwCongr ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrng_un)
        (funext fun q => by simp)
    exact pwCongr (Graph.computableInPolyTime_enumeratesBool.comp
      (pwPair hrng_bin (ComputableInPolyTime.snd (encList (encList encNat)) (encList encNat)))) rfl
  · exact Graph.enumeratesBool_eq_true_iff.symm

/-- Optimization formulation of **`p-WiggleMin`** as a `Cslib.Complexity.NPOptimizationProblem`:
instances are binary-encoded matrices `rows : List (List ℕ)`, feasible solutions are duplicate-free
enumerations `pIdx` of `List.range rows.length`, and the objective is
`pWiggleCostNat p rows pIdx`. -/
def pWiggleMinOptProblem (p : ℕ) :
    NPOptimizationProblem (encList (encList encNat)) (encList encNat) where
  Feasible rows pIdx := pIdx.Nodup ∧ ∀ v, v ∈ pIdx ↔ v ∈ List.range rows.length
  exists_feasible rows := ⟨List.range rows.length, List.nodup_range, fun _ => Iff.rfl⟩
  feasible_mem_P := permFeasible_mem_P
  solution_length_bound := by
    refine ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X, fun rows pIdx ⟨hnd, hmem⟩ => ?_⟩
    have h := length_encList_nat_perm_bound rows pIdx hnd hmem
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sq]
    nlinarith
  value q := pWiggleCostNat p q.1 q.2
  computableInPolyTime_value := computableInPolyTime_pWiggleCostNat p
  goal := .minimize

/-- Unfolding characterization of `(pWiggleMinOptProblem p).Feasible`. -/
theorem pWiggleMinOptProblem_feasible_iff (p : ℕ) (rows : List (List ℕ)) (pIdx : List ℕ) :
    (pWiggleMinOptProblem p).Feasible rows pIdx ↔
      pIdx.Nodup ∧ ∀ v, v ∈ pIdx ↔ v ∈ List.range rows.length := by rfl

/-- Unfolding equation for `(pWiggleMinOptProblem p).value`. -/
theorem pWiggleMinOptProblem_value (p : ℕ) (rows : List (List ℕ)) (pIdx : List ℕ) :
    (pWiggleMinOptProblem p).value (rows, pIdx) = pWiggleCostNat p rows pIdx := by rfl

/-- `pWiggleMinOptProblem p` is a minimization problem. -/
theorem pWiggleMinOptProblem_goal (p : ℕ) : (pWiggleMinOptProblem p).goal = .minimize := by rfl

/-- Optimization formulation of **`Weighted-p-WiggleMin`** as an `NPOptimizationProblem`:
instances are binary-encoded matrices `rows : List (List ℕ)`, feasible solutions are permutations
`pIdx` of `List.range rows.length`, and the natural-valued objective is
`fourWeightedPWiggleCostNat p rows pIdx = 4 * weightedPWiggleCost p ...`. -/
def weightedPWiggleMinOptProblem (p : ℕ) :
    NPOptimizationProblem (encList (encList encNat)) (encList encNat) where
  Feasible rows pIdx := pIdx.Nodup ∧ ∀ v, v ∈ pIdx ↔ v ∈ List.range rows.length
  exists_feasible rows := ⟨List.range rows.length, List.nodup_range, fun _ => Iff.rfl⟩
  feasible_mem_P := permFeasible_mem_P
  solution_length_bound := by
    refine ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X, fun rows pIdx ⟨hnd, hmem⟩ => ?_⟩
    have h := length_encList_nat_perm_bound rows pIdx hnd hmem
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sq]
    nlinarith
  value q := fourWeightedPWiggleCostNat p q.1 q.2
  computableInPolyTime_value := computableInPolyTime_fourWeightedPWiggleCostNat p
  goal := .minimize

/-- Unfolding characterization of `(weightedPWiggleMinOptProblem p).Feasible`. -/
theorem weightedPWiggleMinOptProblem_feasible_iff (p : ℕ) (rows : List (List ℕ)) (pIdx : List ℕ) :
    (weightedPWiggleMinOptProblem p).Feasible rows pIdx ↔
      pIdx.Nodup ∧ ∀ v, v ∈ pIdx ↔ v ∈ List.range rows.length := by rfl

/-- Unfolding equation for `(weightedPWiggleMinOptProblem p).value`. -/
theorem weightedPWiggleMinOptProblem_value (p : ℕ) (rows : List (List ℕ)) (pIdx : List ℕ) :
    (weightedPWiggleMinOptProblem p).value (rows, pIdx) =
      fourWeightedPWiggleCostNat p rows pIdx := by rfl

/-- `weightedPWiggleMinOptProblem p` is a minimization problem. -/
theorem weightedPWiggleMinOptProblem_goal (p : ℕ) :
    (weightedPWiggleMinOptProblem p).goal = .minimize := by rfl

/-- Solution recovery map taking `(G, pIdx)` (where `pIdx` permutes row indices `0, ..., n - 1`)
to the corresponding vertex ordering of `G.distinctVertices`. -/
def recoverVertexOrdering (q : Graph × List ℕ) : List ℕ :=
  let V := q.1.distinctVertices
  q.2.map fun idx => V.getD (min V.length idx) 0

private lemma computableInPolyTime_recoverVertexOrdering :
    ComputableInPolyTime recoverVertexOrdering
      (encPair encGraph (encList encNat)) (encList encNat) := by
  let encQ := encPair encGraph (encList encNat)
  let encQI := encPair encQ encNat
  have hV : ComputableInPolyTime (fun q : Graph × List ℕ => q.1.distinctVertices)
      encQ (encList encNat) :=
    pwCongr (Graph.computableInPolyTime_distinctVertices.comp
      (ComputableInPolyTime.fst encGraph (encList encNat))) rfl
  have hp : ComputableInPolyTime (fun q : Graph × List ℕ => q.2) encQ (encList encNat) :=
    ComputableInPolyTime.snd encGraph (encList encNat)
  have hV_qi : ComputableInPolyTime (fun r : (Graph × List ℕ) × ℕ => r.1.1.distinctVertices)
      encQI (encList encNat) :=
    pwCongr (hV.comp (ComputableInPolyTime.fst encQ encNat)) rfl
  have hVlen_qi : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × ℕ => r.1.1.distinctVertices.length) encQI encUnary :=
    pwCongr ((ComputableInPolyTime.length_list encNat).comp hV_qi) rfl
  have hidx_qi : ComputableInPolyTime (fun r : (Graph × List ℕ) × ℕ => r.2) encQI encNat :=
    ComputableInPolyTime.snd encQ encNat
  have hmin : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × ℕ => min r.1.1.distinctVertices.length r.2) encQI encUnary :=
    ComputableInPolyTime.binary_min_unary' hVlen_qi hidx_qi
  have hget := ComputableInPolyTime.listGetDWithInput hV_qi hmin 0
  exact pwCongr (ComputableInPolyTime.mapWithInput hp hget) rfl

private lemma recoverVertexOrdering_eq_ofFn (G : Graph) {k : ℕ}
    (hk : k = G.distinctVertices.length) {pIdx : List ℕ}
    (hnd : pIdx.Nodup) (hmem : ∀ v, v ∈ pIdx ↔ v ∈ List.range k) :
    recoverVertexOrdering (G, pIdx) =
      List.ofFn fun i : Fin k => G.distinctVertices.getD (permOfList pIdx hnd hmem i).val 0 := by
  have hlen : pIdx.length = k := length_of_nodup_mem_range hnd hmem
  apply List.ext_getElem (by simp [recoverVertexOrdering, hlen])
  intro i hi _
  have hi' : i < pIdx.length := by
    simp only [recoverVertexOrdering, List.length_map] at hi; exact hi
  simp only [recoverVertexOrdering, List.getElem_map, List.getElem_ofFn, permOfList_val]
  have hlt : pIdx[i]'hi' < G.distinctVertices.length := by
    have := List.mem_range.mp ((hmem _).mp (List.getElem_mem hi')); omega
  rw [Nat.min_eq_right hlt.le]

private lemma feasible_recoverVertexOrdering (G : Graph) {k : ℕ}
    (hk : k = G.distinctVertices.length) {pIdx : List ℕ}
    (hnd : pIdx.Nodup) (hmem : ∀ v, v ∈ pIdx ↔ v ∈ List.range k) :
    mlaOptProblem.Feasible G (recoverVertexOrdering (G, pIdx)) := by
  rw [mlaOptProblem_feasible_iff, recoverVertexOrdering_eq_ofFn G hk hnd hmem]
  have hok := (ordering_equiv_perm G hk
    (P := fun pOrd => pOrd = List.ofFn fun i : Fin k =>
      G.distinctVertices.getD (permOfList pIdx hnd hmem i).val 0)).mpr
    ⟨permOfList pIdx hnd hmem, rfl⟩
  rcases hok with ⟨_, hnd', hmem', rfl⟩
  exact ⟨hnd', hmem'⟩

private lemma pWiggleCostNat_mlaToWiggleRows {p : ℕ} (hp : 1 ≤ p) (G : Graph) {pIdx : List ℕ}
    (hnd : pIdx.Nodup) (hmem : ∀ v, v ∈ pIdx ↔ v ∈ List.range (mlaToWiggleRows G).length) :
    pWiggleCostNat p (mlaToWiggleRows G) pIdx = mlaCost G (recoverVertexOrdering (G, pIdx)) := by
  have hreal : (pWiggleCostNat p (mlaToWiggleRows G) pIdx : ℝ) =
      (mlaCost G (recoverVertexOrdering (G, pIdx)) : ℝ) := by
    rw [pWiggleCostNat_eq (mlaToWiggleRows_row_length G) hnd hmem,
      lemma_linarr_reduction hp G (permOfList pIdx hnd hmem),
      recoverVertexOrdering_eq_ofFn G (mlaToWiggleRows_length G) hnd hmem]
  exact_mod_cast hreal

private lemma fourWeightedPWiggleCostNat_mlaToWeightedWiggleRows {p : ℕ} (hp : 1 ≤ p) (G : Graph)
    {pIdx : List ℕ} (hnd : pIdx.Nodup)
    (hmem : ∀ v, v ∈ pIdx ↔ v ∈ List.range (mlaToWeightedWiggleRows G).length) :
    fourWeightedPWiggleCostNat p (mlaToWeightedWiggleRows G) pIdx =
      16 * mlaCost G (recoverVertexOrdering (G, pIdx)) := by
  have hreal : (fourWeightedPWiggleCostNat p (mlaToWeightedWiggleRows G) pIdx : ℝ) =
      ((16 * mlaCost G (recoverVertexOrdering (G, pIdx)) : ℕ) : ℝ) := by
    rw [fourWeightedPWiggleCostNat_eq (mlaToWeightedWiggleRows_row_length G) hnd hmem,
      weightedPWiggleCost_mlaToWeightedWiggleRows hp G (permOfList pIdx hnd hmem),
      recoverVertexOrdering_eq_ofFn G (mlaToWeightedWiggleRows_length G) hnd hmem]
    push_cast; ring
  exact_mod_cast hreal

private lemma exists_pIdx_of_mla_feasible (G : Graph) {k : ℕ}
    (hk : k = G.distinctVertices.length) {pOrd : List ℕ}
    (hf : mlaOptProblem.Feasible G pOrd) :
    ∃ pIdx : List ℕ, pIdx.Nodup ∧ (∀ v, v ∈ pIdx ↔ v ∈ List.range k) ∧
      recoverVertexOrdering (G, pIdx) = pOrd := by
  rw [mlaOptProblem_feasible_iff] at hf
  have hok := (ordering_equiv_perm G hk (P := fun l => l = pOrd)).mp ⟨pOrd, hf.1, hf.2, rfl⟩
  obtain ⟨π, hπ⟩ := hok
  obtain ⟨pIdx, hnd, hmem, hpIdx⟩ :=
    (perm_iff_enumerates_range (n := k)
      (P := fun σ => List.ofFn (fun i : Fin k => G.distinctVertices.getD (σ i).val 0) = pOrd)).mp
      ⟨π, hπ⟩
  exact ⟨pIdx, hnd, hmem, (recoverVertexOrdering_eq_ofFn G hk hnd hmem).trans hpIdx⟩

private lemma pWiggleMinOpt_optimum_eq {p : ℕ} (hp : 1 ≤ p) (G : Graph) :
    (pWiggleMinOptProblem p).optimum (mlaToWiggleRows G) = mlaOptProblem.optimum G := by
  apply le_antisymm
  · obtain ⟨pOrd, hf, hval⟩ := mlaOptProblem.exists_optimum G
    obtain ⟨pIdx, hnd, hmem, hrec⟩ :=
      exists_pIdx_of_mla_feasible G (mlaToWiggleRows_length G) hf
    calc
      (pWiggleMinOptProblem p).optimum (mlaToWiggleRows G)
          ≤ (pWiggleMinOptProblem p).value (mlaToWiggleRows G, pIdx) :=
        (pWiggleMinOptProblem p).optimum_le_value (pWiggleMinOptProblem_goal p) ⟨hnd, hmem⟩
      _ = mlaCost G pOrd := by
        rw [pWiggleMinOptProblem_value, pWiggleCostNat_mlaToWiggleRows hp G hnd hmem, hrec]
      _ = mlaOptProblem.optimum G := by rw [← mlaOptProblem_value, hval]
  · obtain ⟨pIdx, ⟨hnd, hmem⟩, hval⟩ :=
      (pWiggleMinOptProblem p).exists_optimum (mlaToWiggleRows G)
    calc
      mlaOptProblem.optimum G
          ≤ mlaOptProblem.value (G, recoverVertexOrdering (G, pIdx)) :=
        mlaOptProblem.optimum_le_value mlaOptProblem_goal
          (feasible_recoverVertexOrdering G (mlaToWiggleRows_length G) hnd hmem)
      _ = (pWiggleMinOptProblem p).value (mlaToWiggleRows G, pIdx) := by
        rw [mlaOptProblem_value, pWiggleMinOptProblem_value,
          pWiggleCostNat_mlaToWiggleRows hp G hnd hmem]
      _ = (pWiggleMinOptProblem p).optimum (mlaToWiggleRows G) := hval

private lemma weightedPWiggleMinOpt_optimum_eq {p : ℕ} (hp : 1 ≤ p) (G : Graph) :
    (weightedPWiggleMinOptProblem p).optimum (mlaToWeightedWiggleRows G) =
      16 * mlaOptProblem.optimum G := by
  apply le_antisymm
  · obtain ⟨pOrd, hf, hval⟩ := mlaOptProblem.exists_optimum G
    obtain ⟨pIdx, hnd, hmem, hrec⟩ :=
      exists_pIdx_of_mla_feasible G (mlaToWeightedWiggleRows_length G) hf
    calc
      (weightedPWiggleMinOptProblem p).optimum (mlaToWeightedWiggleRows G)
          ≤ (weightedPWiggleMinOptProblem p).value (mlaToWeightedWiggleRows G, pIdx) :=
        (weightedPWiggleMinOptProblem p).optimum_le_value
          (weightedPWiggleMinOptProblem_goal p) ⟨hnd, hmem⟩
      _ = 16 * mlaCost G pOrd := by
        rw [weightedPWiggleMinOptProblem_value,
          fourWeightedPWiggleCostNat_mlaToWeightedWiggleRows hp G hnd hmem, hrec]
      _ = 16 * mlaOptProblem.optimum G := by rw [← mlaOptProblem_value, hval]
  · obtain ⟨pIdx, ⟨hnd, hmem⟩, hval⟩ :=
      (weightedPWiggleMinOptProblem p).exists_optimum (mlaToWeightedWiggleRows G)
    have hle : mlaOptProblem.optimum G ≤
        mlaOptProblem.value (G, recoverVertexOrdering (G, pIdx)) :=
      mlaOptProblem.optimum_le_value mlaOptProblem_goal
        (feasible_recoverVertexOrdering G (mlaToWeightedWiggleRows_length G) hnd hmem)
    calc
      16 * mlaOptProblem.optimum G
          ≤ 16 * mlaOptProblem.value (G, recoverVertexOrdering (G, pIdx)) :=
        Nat.mul_le_mul_left 16 hle
      _ = (weightedPWiggleMinOptProblem p).value (mlaToWeightedWiggleRows G, pIdx) := by
        rw [mlaOptProblem_value, weightedPWiggleMinOptProblem_value,
          fourWeightedPWiggleCostNat_mlaToWeightedWiggleRows hp G hnd hmem]
      _ = (weightedPWiggleMinOptProblem p).optimum (mlaToWeightedWiggleRows G) := hval

/-- Exact polynomial-time `LReduction` from `MLA` to `p-WiggleMin` (`optimumFactor = 1`,
`errorFactor = 1`) for every `p ≥ 1` (`main.tex:826, 833`). -/
def mlaToPWiggleLReduction {p : ℕ} (hp : 1 ≤ p) :
    LReduction mlaOptProblem (pWiggleMinOptProblem p) where
  mapInstance := mlaToWiggleRows
  recover := recoverVertexOrdering
  computableInPolyTime_mapInstance := computableInPolyTime_mlaToWiggleRows_bin
  computableInPolyTime_recover := computableInPolyTime_recoverVertexOrdering
  optimumFactor := 1
  optimumFactor_pos := Nat.one_pos
  errorFactor := 1
  errorFactor_pos := Nat.one_pos
  feasible_recover G pIdx h :=
    feasible_recoverVertexOrdering G (mlaToWiggleRows_length G) h.1 h.2
  optimum_bound G := by rw [one_mul, pWiggleMinOpt_optimum_eq hp G]
  error_bound G pIdx h := by
    rw [one_mul, pWiggleMinOpt_optimum_eq hp G, pWiggleMinOptProblem_value,
      pWiggleCostNat_mlaToWiggleRows hp G h.1 h.2, mlaOptProblem_value]

/-- Exact polynomial-time `LReduction` from `MLA` to `Weighted-p-WiggleMin` (`optimumFactor = 16`,
`errorFactor = 1`) for every `p ≥ 1` (`main.tex:826, 833`). -/
def mlaToWeightedPWiggleLReduction {p : ℕ} (hp : 1 ≤ p) :
    LReduction mlaOptProblem (weightedPWiggleMinOptProblem p) where
  mapInstance := mlaToWeightedWiggleRows
  recover := recoverVertexOrdering
  computableInPolyTime_mapInstance := computableInPolyTime_mlaToWeightedWiggleRows_bin
  computableInPolyTime_recover := computableInPolyTime_recoverVertexOrdering
  optimumFactor := 16
  optimumFactor_pos := by omega
  errorFactor := 1
  errorFactor_pos := Nat.one_pos
  feasible_recover G pIdx h :=
    feasible_recoverVertexOrdering G (mlaToWeightedWiggleRows_length G) h.1 h.2
  optimum_bound G := by rw [weightedPWiggleMinOpt_optimum_eq hp G]
  error_bound G pIdx h := by
    rw [one_mul, weightedPWiggleMinOpt_optimum_eq hp G, weightedPWiggleMinOptProblem_value,
      fourWeightedPWiggleCostNat_mlaToWeightedWiggleRows hp G h.1 h.2, mlaOptProblem_value]
    rw [Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min]
    omega

/-- **Section 4.2 PTAS transfer (unweighted, underlying Theorem 4.3, `main.tex:834-836`)**: for
every `p ≥ 1`, any `PTAS` for `p-WiggleMin` implies a `PTAS` for `MinLinearArrangement`. -/
theorem theorem_mla_ptas_of_pWiggleMin_ptas {p : ℕ} (hp : 1 ≤ p)
    (h : (pWiggleMinOptProblem p).PTAS) : mlaOptProblem.PTAS :=
  (mlaToPWiggleLReduction hp).ptas h

/-- **Section 4.2 PTAS transfer (weighted, underlying Theorem 4.3, `main.tex:834-836`)**: for
every `p ≥ 1`, any `PTAS` for `Weighted-p-WiggleMin` implies a `PTAS` for
`MinLinearArrangement`. -/
theorem theorem_mla_ptas_of_weightedPWiggleMin_ptas {p : ℕ} (hp : 1 ≤ p)
    (h : (weightedPWiggleMinOptProblem p).PTAS) : mlaOptProblem.PTAS :=
  (mlaToWeightedPWiggleLReduction hp).ptas h

/-- A minimization `NPOptimizationProblem` admits a polynomial-time `c`-approximation algorithm
(`1 ≤ c`). -/
def HasConstFactorApprox {α β : Type} {encI : α ↪ List Bool} {encS : β ↪ List Bool}
    (problem : NPOptimizationProblem encI encS) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∃ solve : α → β, ComputableInPolyTime solve encI encS ∧
    ∀ a, problem.Feasible a (solve a) ∧
      (problem.value (a, solve a) : ℝ) ≤ c * (problem.optimum a : ℝ)

/-- **Section 4.2 constant-factor approximation transfer (unweighted, underlying Theorem 4.4,
`main.tex:838-840`)**: for every `p ≥ 1` and every `c ≥ 1`, any polynomial-time `c`-approximation
for `p-WiggleMin` yields a polynomial-time `c`-approximation for `MinLinearArrangement`. -/
theorem theorem_mla_constApprox_of_pWiggleMin_constApprox {p : ℕ} (hp : 1 ≤ p) {c : ℝ}
    (h : HasConstFactorApprox (pWiggleMinOptProblem p) c) :
    HasConstFactorApprox mlaOptProblem c := by
  rcases h with ⟨hc, solve, hsolve_pt, hsolve_ok⟩
  refine ⟨hc, fun G => recoverVertexOrdering (G, solve (mlaToWiggleRows G)), ?_, fun G => ?_⟩
  · exact pwCongr (computableInPolyTime_recoverVertexOrdering.comp
      (pwPair ComputableInPolyTime.id'
        (pwCongr (hsolve_pt.comp computableInPolyTime_mlaToWiggleRows_bin) rfl))) rfl
  · obtain ⟨hfeas, happrox⟩ := hsolve_ok (mlaToWiggleRows G)
    refine ⟨feasible_recoverVertexOrdering G (mlaToWiggleRows_length G) hfeas.1 hfeas.2, ?_⟩
    rw [pWiggleMinOptProblem_value, pWiggleCostNat_mlaToWiggleRows hp G hfeas.1 hfeas.2,
      pWiggleMinOpt_optimum_eq hp G] at happrox
    rw [mlaOptProblem_value]
    exact happrox

/-- **Section 4.2 constant-factor approximation transfer (weighted, underlying Theorem 4.4,
`main.tex:838-840`)**: for every `p ≥ 1` and every `c ≥ 1`, any polynomial-time `c`-approximation
for `Weighted-p-WiggleMin` yields a polynomial-time `c`-approximation for `MinLinearArrangement`
with the exact same approximation ratio `c`. -/
theorem theorem_mla_constApprox_of_weightedPWiggleMin_constApprox {p : ℕ} (hp : 1 ≤ p) {c : ℝ}
    (h : HasConstFactorApprox (weightedPWiggleMinOptProblem p) c) :
    HasConstFactorApprox mlaOptProblem c := by
  rcases h with ⟨hc, solve, hsolve_pt, hsolve_ok⟩
  refine ⟨hc, fun G => recoverVertexOrdering (G, solve (mlaToWeightedWiggleRows G)), ?_,
    fun G => ?_⟩
  · exact pwCongr (computableInPolyTime_recoverVertexOrdering.comp
      (pwPair ComputableInPolyTime.id'
        (pwCongr (hsolve_pt.comp computableInPolyTime_mlaToWeightedWiggleRows_bin) rfl))) rfl
  · obtain ⟨hfeas, happrox⟩ := hsolve_ok (mlaToWeightedWiggleRows G)
    refine ⟨feasible_recoverVertexOrdering G (mlaToWeightedWiggleRows_length G) hfeas.1 hfeas.2, ?_⟩
    rw [weightedPWiggleMinOptProblem_value,
      fourWeightedPWiggleCostNat_mlaToWeightedWiggleRows hp G hfeas.1 hfeas.2,
      weightedPWiggleMinOpt_optimum_eq hp G] at happrox
    push_cast at happrox
    rw [mlaOptProblem_value]
    linarith

/-! ### Non-vacuity witness on the triangle graph `K₃` -/

/-- Non-vacuity witness for Lemma 4.1, Theorem 4.2, and the Section 4.2 weighted reduction on the
triangle graph `K₃` (`V = {0, 1, 2}`, `E = {{0,1}, {1,2}, {0,2}}`) with `p = 2`. -/
theorem pwigglemin_reduction_nonvacuity :
    let K3 : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩
    mlaToPWiggleMin ⟨K3, 4⟩ ∈ PWiggleMinDecision 2 ∧
    mlaToWeightedPWiggleMin ⟨K3, 4⟩ ∈ WeightedPWiggleMinDecision 2 ∧
    mlaCost K3 [0, 1, 2] = 4 := by
  intro K3
  have hcost : mlaCost K3 [0, 1, 2] = 4 := by
    classical
    rw [mlaCost_eq_sum_fin]
    have h01 : K3.toSimpleGraph.Adj 0 1 := by
      have : K3.adjBool 0 1 = true := by decide
      simpa [Graph.adjBool_eq_true_iff] using this
    have h02 : K3.toSimpleGraph.Adj 0 2 := by
      have : K3.adjBool 0 2 = true := by decide
      simpa [Graph.adjBool_eq_true_iff] using this
    have h12 : K3.toSimpleGraph.Adj 1 2 := by
      have : K3.adjBool 1 2 = true := by decide
      simpa [Graph.adjBool_eq_true_iff] using this
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three,
      Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero, List.getElem_cons_succ,
      lt_self_iff_false, false_and, ↓reduceIte, h01, h02, h12, Nat.zero_lt_one,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, show ¬ (1 : ℕ) < 0 by decide,
      show ¬ (2 : ℕ) < 0 by decide, show ¬ (2 : ℕ) < 1 by decide, and_self]
    rfl
  have hmem_mla : (⟨K3, 4⟩ : MinLinearArrangementInstance) ∈ MinLinearArrangement := by
    rw [mem_minLinearArrangement_iff]
    refine ⟨[0, 1, 2], by decide, fun v => Iff.rfl, by rw [hcost]⟩
  exact ⟨(mlaToPWiggleMin_mem_iff (p := 2) (by omega) ⟨K3, 4⟩).mp hmem_mla,
    (mlaToWeightedPWiggleMin_mem_iff (p := 2) (by omega) ⟨K3, 4⟩).mp hmem_mla,
    hcost⟩

end Papers.arxiv_2506_21175
