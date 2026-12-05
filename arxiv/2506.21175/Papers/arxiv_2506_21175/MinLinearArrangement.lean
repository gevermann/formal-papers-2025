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
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum Linear Arrangement (`MLA`): NP-Completeness and Optimization Formulation

Formalizes the **Minimum Linear Arrangement** (`MLA`) problem (`main.tex:790-793`), proves its
`NP`-completeness via the classical Garey–Johnson–Stockmeyer (1976) reduction from unweighted
`SimpleMaxCut` (`Cslib.Complexity.SimpleMaxCut_npComplete`), and packages its minimization version
as a `Cslib.Complexity.NPOptimizationProblem` for the Section 4.1–4.2 reductions to `p-WiggleMin`
and `Weighted-p-WiggleMin`.

## Main definitions

* `Papers.arxiv_2506_21175.MinLinearArrangementInstance`,
  `Papers.arxiv_2506_21175.encMinLinearArrangement`,
  `Papers.arxiv_2506_21175.mlaCost`,
  `Papers.arxiv_2506_21175.MinLinearArrangement`.
* `Papers.arxiv_2506_21175.simpleMaxCutToMLA`: Garey–Johnson–Stockmeyer reduction from
  `SimpleMaxCut` to `MinLinearArrangement`.
* `Papers.arxiv_2506_21175.mlaOptProblem`: `NPOptimizationProblem` formulation of `MLA`.

## Main results

* `Papers.arxiv_2506_21175.mlaCost_eq_sum_fin`: exact finite-sum characterization of `mlaCost`.
* `Papers.arxiv_2506_21175.mla_mem_NP`: `MinLinearArrangement ∈ NP encMinLinearArrangement`.
* `Papers.arxiv_2506_21175.polyTimeReducible_simpleMaxCut_mla`,
  `Papers.arxiv_2506_21175.mla_npComplete`: `NP`-completeness of `MinLinearArrangement`.

## References

* M. R. Garey, D. S. Johnson, L. Stockmeyer, *Some simplified NP-complete graph problems*,
  Theoretical Computer Science 1 (1976), 237–267.
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Instance, cost function, and decision problem -/

/-- An instance of **Minimum Linear Arrangement** (`MLA`, `main.tex:791-793`): an undirected graph
`graph` and an integer target `bound`. -/
@[ext]
structure MinLinearArrangementInstance where
  /-- The input graph, interpreted via `graph.induced` on its declared vertices. -/
  graph : Graph
  /-- The target upper bound on the linear arrangement cost. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `MinLinearArrangementInstance` as `(graph, bound)`. -/
def encMinLinearArrangement : MinLinearArrangementInstance ↪ List Bool where
  toFun x := encPair encGraph encNat (x.graph, x.bound)
  inj' a b h := by
    have hp := (encPair encGraph encNat).injective h
    exact MinLinearArrangementInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Unfolding equation for `encMinLinearArrangement`. -/
theorem encMinLinearArrangement_apply (x : MinLinearArrangementInstance) :
    encMinLinearArrangement x = encPair encGraph encNat (x.graph, x.bound) := by
  rfl

/-- The linear arrangement cost `∑_{{u,v} ∈ E} |pos_p(u) - pos_p(v)|` of a vertex ordering `p`
on the graph `G` (`main.tex:792`). -/
def mlaCost (G : Graph) (p : List ℕ) : ℕ :=
  ((List.range p.length).flatMap fun i =>
    ((List.range p.length).filter fun j =>
      decide (i < j) && G.adjBool (p.getD i 0) (p.getD j 0)).map fun j => j - i).sum

/-- **Minimum Linear Arrangement** (`MLA`, `main.tex:791-793`): there exists an ordering `p` of the
declared vertices of `x.graph` without duplicates whose linear arrangement cost is at most
`x.bound`. -/
def MinLinearArrangement : Set MinLinearArrangementInstance :=
  {x | ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ x.graph.vertices) ∧ mlaCost x.graph p ≤ x.bound}

/-- Membership characterization for `MinLinearArrangement`. -/
theorem mem_minLinearArrangement_iff {x : MinLinearArrangementInstance} :
    x ∈ MinLinearArrangement ↔
      ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ x.graph.vertices) ∧
        mlaCost x.graph p ≤ x.bound := by
  rfl

/-! ### Exact algebraic identities for `mlaCost` -/

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Fin.sum_univ_castSucc]
    simp

private lemma list_sum_flatMap_range (n : ℕ) (g : ℕ → List ℕ) :
    ((List.range n).flatMap g).sum = ∑ i : Fin n, (g i.val).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Fin.sum_univ_castSucc]
    simp

private lemma list_sum_map_filter_range (n : ℕ) (P : ℕ → Bool) (f : ℕ → ℕ) :
    (((List.range n).filter P).map f).sum = ∑ i : Fin n, if P i.val then f i.val else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.filter_cons, List.filter_nil]
    cases hP : P n <;> simp

private lemma mlaCost_eq_sum_fin_bool (G : Graph) (p : List ℕ) :
    mlaCost G p =
      ∑ i : Fin p.length, ∑ j : Fin p.length,
        if i.val < j.val ∧ G.adjBool p[i.val] p[j.val] = true then j.val - i.val else 0 := by
  unfold mlaCost
  rw [list_sum_flatMap_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [list_sum_map_filter_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Exact finite-sum expression for `mlaCost`: sum of `j - i` over all pairs `i < j` whose vertices
`p[i]` and `p[j]` are adjacent in `G.toSimpleGraph`. -/
theorem mlaCost_eq_sum_fin (G : Graph) (p : List ℕ) [DecidableRel G.toSimpleGraph.Adj] :
    mlaCost G p =
      ∑ i : Fin p.length, ∑ j : Fin p.length,
        if i.val < j.val ∧ G.toSimpleGraph.Adj p[i.val] p[j.val] then j.val - i.val else 0 := by
  rw [mlaCost_eq_sum_fin_bool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Graph.adjBool_eq_true_iff]

/-! ### Polynomial-time computability of `mlaCost` and `NP` membership -/

private lemma mlaPair {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma mlaAnd {γ : Type} {encIn : γ ↪ List Bool} {p q : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) (hq : ComputableInPolyTime q encIn encBool) :
    ComputableInPolyTime (fun x => p x && q x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp (mlaPair hp hq)

private lemma mlaNot {γ : Type} {encIn : γ ↪ List Bool} {p : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) :
    ComputableInPolyTime (fun x => !p x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
    (fun b : Bool => !b)).comp hp

private lemma mlaUnaryLt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool :=
  ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hf)
    (ComputableInPolyTime.unary_to_binary.comp hg)

/-- Evaluating `mlaCost G p` in binary takes polynomial time. -/
theorem computableInPolyTime_mlaCost :
    ComputableInPolyTime (fun q : Graph × List ℕ => mlaCost q.1 q.2)
      (encPair encGraph (encList encNat)) encNat := by
  have hG : ComputableInPolyTime (fun q : Graph × List ℕ => q.1)
      (encPair encGraph (encList encNat)) encGraph :=
    ComputableInPolyTime.fst encGraph (encList encNat)
  have hp : ComputableInPolyTime (fun q : Graph × List ℕ => q.2)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd encGraph (encList encNat)
  have hlen : ComputableInPolyTime (fun q : Graph × List ℕ => q.2.length)
      (encPair encGraph (encList encNat)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hp
  have hrange : ComputableInPolyTime (fun q : Graph × List ℕ => List.range q.2.length)
      (encPair encGraph (encList encNat)) (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hrange_i : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × ℕ => List.range r.1.2.length)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encUnary) :=
    hrange.comp (ComputableInPolyTime.fst _ _)
  have hG_ij : ComputableInPolyTime
      (fun s : ((Graph × List ℕ) × ℕ) × ℕ => s.1.1.1)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary) encGraph :=
    hG.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hp_ij : ComputableInPolyTime
      (fun s : ((Graph × List ℕ) × ℕ) × ℕ => s.1.1.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary) (encList encNat) :=
    hp.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hi_ij : ComputableInPolyTime
      (fun s : ((Graph × List ℕ) × ℕ) × ℕ => s.1.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj_ij : ComputableInPolyTime
      (fun s : ((Graph × List ℕ) × ℕ) × ℕ => s.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hcond : ComputableInPolyTime
      (fun s : ((Graph × List ℕ) × ℕ) × ℕ =>
        decide (s.1.2 < s.2) && s.1.1.1.adjBool (s.1.1.2.getD s.1.2 0) (s.1.1.2.getD s.2 0))
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary) encBool :=
    mlaAnd (mlaUnaryLt hi_ij hj_ij)
      (Graph.computableInPolyTime_adjBool_comp hG_ij
        (ComputableInPolyTime.listGetDWithInput hp_ij hi_ij 0)
        (ComputableInPolyTime.listGetDWithInput hp_ij hj_ij 0))
  have hfilt : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × ℕ =>
        (List.range r.1.2.length).filter fun j =>
          decide (r.2 < j) && r.1.1.adjBool (r.1.2.getD r.2 0) (r.1.2.getD j 0))
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange_i hcond
  have hdiff : ComputableInPolyTime
      (fun s : ((Graph × List ℕ) × ℕ) × ℕ => s.2 - s.1.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hj_ij hi_ij)
  have hinner : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × ℕ =>
        ((List.range r.1.2.length).filter fun j =>
          decide (r.2 < j) && r.1.1.adjBool (r.1.2.getD r.2 0) (r.1.2.getD j 0)).map
            fun j => j - r.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput hfilt hdiff
  have hflat : ComputableInPolyTime
      (fun q : Graph × List ℕ =>
        (List.range q.2.length).flatMap fun i =>
          ((List.range q.2.length).filter fun j =>
            decide (i < j) && q.1.adjBool (q.2.getD i 0) (q.2.getD j 0)).map fun j => j - i)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hrange hinner
  exact ComputableInPolyTime.binary_sum.comp hflat

private lemma mlaCongr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : f = g) :
    ComputableInPolyTime g encIn encOut :=
  h ▸ hf

private def mlaCheck (x : MinLinearArrangementInstance) (p : List ℕ) : Bool :=
  decide (mlaCost x.graph p ≤ x.bound)

private lemma mla_check_of_cost {α : Type} {encIn : α ↪ List Bool}
    (gr : α → Graph) (bd : α → ℕ) (cost : Graph → List ℕ → ℕ)
    (hgr : ComputableInPolyTime gr encIn encGraph)
    (hbd : ComputableInPolyTime bd encIn encNat)
    (hcost : ComputableInPolyTime (fun q : Graph × List ℕ => cost q.1 q.2)
      (encPair encGraph (encList encNat)) encNat) :
    ComputableInPolyTime
      (fun q : α × List ℕ => decide (cost (gr q.1) q.2 ≤ bd q.1))
      (encPair encIn (encList encNat)) encBool := by
  have h1 : ComputableInPolyTime (fun q : α × List ℕ => gr q.1)
      (encPair encIn (encList encNat)) encGraph :=
    mlaCongr (hgr.comp (ComputableInPolyTime.fst encIn (encList encNat))) rfl
  have h2 : ComputableInPolyTime (fun q : α × List ℕ => q.2)
      (encPair encIn (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd encIn (encList encNat)
  have hc : ComputableInPolyTime (fun q : α × List ℕ => cost (gr q.1) q.2)
      (encPair encIn (encList encNat)) encNat :=
    mlaCongr (hcost.comp (mlaPair h1 h2)) rfl
  have hb : ComputableInPolyTime (fun q : α × List ℕ => bd q.1)
      (encPair encIn (encList encNat)) encNat :=
    mlaCongr (hbd.comp (ComputableInPolyTime.fst encIn (encList encNat))) rfl
  exact ComputableInPolyTime.binary_le' hc hb

private lemma computableInPolyTime_mla_V :
    ComputableInPolyTime (fun x : MinLinearArrangementInstance => x.graph.vertices)
      encMinLinearArrangement (encList encNat) := by
  have hunpack : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => (x.graph, x.bound))
      encMinLinearArrangement (encPair encGraph encNat) :=
    ComputableInPolyTime.of_eq fun x => (encMinLinearArrangement_apply x).symm
  have hG : ComputableInPolyTime (fun x : MinLinearArrangementInstance => x.graph)
      encMinLinearArrangement encGraph :=
    mlaCongr ((ComputableInPolyTime.fst encGraph encNat).comp hunpack) rfl
  exact encGraph_vertices_polyTime hG

private lemma computableInPolyTime_mla_check :
    ComputableInPolyTime
      (fun q : MinLinearArrangementInstance × List ℕ => mlaCheck q.1 q.2)
      (encPair encMinLinearArrangement (encList encNat)) encBool := by
  have hunpack : ComputableInPolyTime
      (fun x : MinLinearArrangementInstance => (x.graph, x.bound))
      encMinLinearArrangement (encPair encGraph encNat) :=
    ComputableInPolyTime.of_eq fun x => (encMinLinearArrangement_apply x).symm
  have hG : ComputableInPolyTime (fun x : MinLinearArrangementInstance => x.graph)
      encMinLinearArrangement encGraph :=
    mlaCongr ((ComputableInPolyTime.fst encGraph encNat).comp hunpack) rfl
  have hB : ComputableInPolyTime (fun x : MinLinearArrangementInstance => x.bound)
      encMinLinearArrangement encNat :=
    mlaCongr ((ComputableInPolyTime.snd encGraph encNat).comp hunpack) rfl
  exact mlaCongr
    (mla_check_of_cost (fun x => x.graph) (fun x => x.bound) mlaCost hG hB
      computableInPolyTime_mlaCost) rfl

/-- `MinLinearArrangement` belongs to `NP`. -/
theorem mla_mem_NP : MinLinearArrangement ∈ NP encMinLinearArrangement := by
  have hset : MinLinearArrangement =
      {x : MinLinearArrangementInstance | ∃ p : List ℕ, p.Nodup ∧
        (∀ v, v ∈ p ↔ v ∈ x.graph.vertices) ∧ mlaCheck x p = true} := by
    ext x
    simp only [Set.mem_ofPred_eq, MinLinearArrangement, mlaCheck, decide_eq_true_eq]
  rw [hset]
  refine ⟨Polynomial.X ^ 2,
    Graph.verifyOrdering (fun x : MinLinearArrangementInstance => x.graph.vertices) mlaCheck,
    Graph.computableInPolyTime_verifyOrdering
      computableInPolyTime_mla_V computableInPolyTime_mla_check,
    Graph.isVerifier_verifyOrdering (fun x => ?_) fun _ _ => Iff.rfl⟩
  have h1 := x.graph.length_vertices_le_encGraph
  have h2 : (encGraph x.graph).length ≤ (encMinLinearArrangement x).length := by
    rw [encMinLinearArrangement_apply]
    exact length_le_encPair_left encGraph encNat (x.graph, x.bound)
  omega

/-! ### Garey–Johnson–Stockmeyer (1976) reduction from `SimpleMaxCut` -/

/-- Total linear arrangement cost of the complete graph `K_N`: `∑_{0 ≤ i < j < N} (j - i)`. -/
def totalCompleteCost (N : ℕ) : ℕ :=
  ((List.range N).map fun d => d * (N - d)).sum

private lemma totalCompleteCost_succ (N : ℕ) :
    totalCompleteCost (N + 1) = totalCompleteCost N + ∑ d : Fin (N + 1), d.val := by
  unfold totalCompleteCost
  rw [list_sum_map_range, list_sum_map_range, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlast : N + 1 - N = 1 := by omega
  rw [hlast, mul_one]
  have hdiff : ∀ d : Fin N, d.val * (N + 1 - d.val) = d.val * (N - d.val) + d.val := fun d => by
    have h1 : N + 1 - d.val = (N - d.val) + 1 := by omega
    rw [h1, Nat.mul_add, mul_one]
  simp_rw [hdiff, Finset.sum_add_distrib]
  omega

private lemma totalCompleteCost_eq_sum (N : ℕ) :
    totalCompleteCost N =
      ∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then j.val - i.val else 0 := by
  induction N with
  | zero => simp [totalCompleteCost]
  | succ N ih =>
    have hstep :
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val < j.val then j.val - i.val else 0) =
        (∑ i : Fin N, ∑ j : Fin N, if i.val < j.val then j.val - i.val else 0) +
          ∑ i : Fin N, (N - i.val) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (N + 1),
          if (Fin.last N).val < j.val then j.val - (Fin.last N).val else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : ¬ N < j.val := by have := j.isLt; omega
        simp [hj]
      rw [hlast, add_zero]
      have hinner : ∀ i : Fin N,
          (∑ j : Fin (N + 1), if i.castSucc.val < j.val then j.val - i.castSucc.val else 0) =
          (∑ j : Fin N, if i.val < j.val then j.val - i.val else 0) + (N - i.val) := by
        intro i
        rw [Fin.sum_univ_castSucc]
        simp [i.isLt]
      simp_rw [hinner, Finset.sum_add_distrib]
    rw [hstep, ← ih, totalCompleteCost_succ]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, Fin.val_succ]
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega

private lemma six_mul_totalCompleteCost (N : ℕ) :
    6 * totalCompleteCost N = N * (N - 1) * (N + 1) := by
  induction N with
  | zero => simp [totalCompleteCost]
  | succ N ih =>
    rw [totalCompleteCost_succ, mul_add, ih]
    have htri : 2 * (∑ d : Fin (N + 1), d.val) = N * (N + 1) := by
      clear ih
      induction N with
      | zero => simp
      | succ k ihk =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [mul_add, ihk]
        ring
    cases N with
    | zero => simp at htri ⊢
    | succ m =>
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 - 1 = m := by omega
      rw [h1, h2]
      nlinarith

/-- Garey–Johnson–Stockmeyer (1976) reduction from `SimpleMaxCut` to `MinLinearArrangement`. -/
def simpleMaxCutToMLA (x : SimpleMaxCutInstance) : MinLinearArrangementInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  if x.bound == 0 then ⟨⟨[], []⟩, 0⟩
  else if decide (2 ≤ n) && decide (x.bound ≤ n * n) then
    let M := n * n * n + 1
    let N := n + M
    let edges := (List.range N).flatMap fun a =>
      ((List.range N).filter fun b =>
        decide (a < b) &&
        !(decide (a < n) && decide (b < n) && x.graph.adjBool (V.getD a 0) (V.getD b 0))).map
        fun b => (a, b)
    ⟨⟨List.range N, edges⟩, totalCompleteCost N - x.bound * (M + 1)⟩
  else ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩

private lemma computableInPolyTime_totalCompleteCost :
    ComputableInPolyTime totalCompleteCost encUnary encNat := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hd : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have hterm : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 * (p.1 - p.2))
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.unary_to_binary.comp hd)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hN hd))
  unfold totalCompleteCost
  exact ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hrange hterm)

private lemma computableInPolyTime_simpleMaxCutToMLA :
    ComputableInPolyTime simpleMaxCutToMLA encSimpleMaxCut encMinLinearArrangement := by
  have hG : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph)
      encSimpleMaxCut encGraph := encSimpleMaxCut_graph_polyTime ComputableInPolyTime.id'
  have hB : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound)
      encSimpleMaxCut encNat := encSimpleMaxCut_bound_polyTime ComputableInPolyTime.id'
  have hV : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices)
      encSimpleMaxCut (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn_u : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hn_b : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn_u
  have hB0 : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound == 0)
      encSimpleMaxCut encBool := by
    have hle := ComputableInPolyTime.binary_le' hB (ComputableInPolyTime.const 0)
    have hfun : (fun x : SimpleMaxCutInstance => decide (x.bound ≤ 0)) =
        (fun x => x.bound == 0) := by
      funext x; by_cases h : x.bound = 0 <;> simp [h]
    rwa [hfun] at hle
  have hguard : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        decide (2 ≤ n) && decide (x.bound ≤ n * n))
      encSimpleMaxCut encBool :=
    mlaAnd
      (ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 2) hn_b)
      (ComputableInPolyTime.binary_le' hB (ComputableInPolyTime.binary_mul' hn_b hn_b))
  have hM_u : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        n * n * n + 1)
      encSimpleMaxCut encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' hn_u hn_u) hn_u)
      (ComputableInPolyTime.const 1)
  have hN_u : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        n + (n * n * n + 1))
      encSimpleMaxCut encUnary :=
    ComputableInPolyTime.unary_add' hn_u hM_u
  have hrangeN : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        List.range (n + (n * n * n + 1)))
      encSimpleMaxCut (encList encUnary) :=
    ComputableInPolyTime.range.comp hN_u
  have hverts : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        List.range (n + (n * n * n + 1)))
      encSimpleMaxCut (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrangeN).of_enc_eq
      fun x => by simp
  have hrangeN_a : ComputableInPolyTime
      (fun r : SimpleMaxCutInstance × ℕ =>
        let n := r.1.graph.distinctVertices.length
        List.range (n + (n * n * n + 1)))
      (encPair encSimpleMaxCut encUnary) (encList encUnary) :=
    hrangeN.comp (ComputableInPolyTime.fst _ _)
  have hG_ab : ComputableInPolyTime
      (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.1.1.graph)
      (encPair (encPair encSimpleMaxCut encUnary) encUnary) encGraph :=
    hG.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hV_ab : ComputableInPolyTime
      (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.1.1.graph.distinctVertices)
      (encPair (encPair encSimpleMaxCut encUnary) encUnary) (encList encNat) :=
    hV.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hn_ab : ComputableInPolyTime
      (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.1.1.graph.distinctVertices.length)
      (encPair (encPair encSimpleMaxCut encUnary) encUnary) encUnary :=
    hn_u.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have ha_ab : ComputableInPolyTime
      (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.1.2)
      (encPair (encPair encSimpleMaxCut encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hb_ab : ComputableInPolyTime
      (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => s.2)
      (encPair (encPair encSimpleMaxCut encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hfiltCond : ComputableInPolyTime
      (fun s : (SimpleMaxCutInstance × ℕ) × ℕ =>
        let V := s.1.1.graph.distinctVertices
        let n := V.length
        decide (s.1.2 < s.2) &&
          !(decide (s.1.2 < n) && decide (s.2 < n) &&
            s.1.1.graph.adjBool (V.getD s.1.2 0) (V.getD s.2 0)))
      (encPair (encPair encSimpleMaxCut encUnary) encUnary) encBool :=
    mlaAnd (mlaUnaryLt ha_ab hb_ab)
      (mlaNot (mlaAnd (mlaAnd (mlaUnaryLt ha_ab hn_ab) (mlaUnaryLt hb_ab hn_ab))
        (Graph.computableInPolyTime_adjBool_comp hG_ab
          (ComputableInPolyTime.listGetDWithInput hV_ab ha_ab 0)
          (ComputableInPolyTime.listGetDWithInput hV_ab hb_ab 0))))
  have hfiltB : ComputableInPolyTime
      (fun r : SimpleMaxCutInstance × ℕ =>
        let V := r.1.graph.distinctVertices
        let n := V.length
        (List.range (n + (n * n * n + 1))).filter fun b =>
          decide (r.2 < b) &&
            !(decide (r.2 < n) && decide (b < n) && r.1.graph.adjBool (V.getD r.2 0) (V.getD b 0)))
      (encPair encSimpleMaxCut encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrangeN_a hfiltCond
  have hpairAB : ComputableInPolyTime
      (fun s : (SimpleMaxCutInstance × ℕ) × ℕ => (s.1.2, s.2))
      (encPair (encPair encSimpleMaxCut encUnary) encUnary) (encPair encNat encNat) :=
    mlaPair (ComputableInPolyTime.unary_to_binary.comp ha_ab)
      (ComputableInPolyTime.unary_to_binary.comp hb_ab)
  have hedges : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let V := x.graph.distinctVertices
        let n := V.length
        let N := n + (n * n * n + 1)
        (List.range N).flatMap fun a =>
          ((List.range N).filter fun b =>
            decide (a < b) &&
              !(decide (a < n) && decide (b < n) && x.graph.adjBool (V.getD a 0) (V.getD b 0))).map
            fun b => (a, b))
      encSimpleMaxCut (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput hrangeN (ComputableInPolyTime.mapWithInput hfiltB hpairAB)
  have hH : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let V := x.graph.distinctVertices
        let n := V.length
        let N := n + (n * n * n + 1)
        let edges := (List.range N).flatMap fun a =>
          ((List.range N).filter fun b =>
            decide (a < b) &&
              !(decide (a < n) && decide (b < n) && x.graph.adjBool (V.getD a 0) (V.getD b 0))).map
            fun b => (a, b)
        (⟨List.range N, edges⟩ : Graph))
      encSimpleMaxCut encGraph :=
    encGraph_mk_polyTime hverts hedges
  have hbd : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        let M := n * n * n + 1
        totalCompleteCost (n + M) - x.bound * (M + 1))
      encSimpleMaxCut encNat :=
    ComputableInPolyTime.binary_sub'
      (computableInPolyTime_totalCompleteCost.comp hN_u)
      (ComputableInPolyTime.binary_mul' hB
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.unary_to_binary.comp hM_u)
          (ComputableInPolyTime.const 1)))
  have hmk : ComputableInPolyTime
      (fun q : Graph × ℕ => (⟨q.1, q.2⟩ : MinLinearArrangementInstance))
      (encPair encGraph encNat) encMinLinearArrangement :=
    ComputableInPolyTime.of_eq fun q => (encMinLinearArrangement_apply ⟨q.1, q.2⟩).symm
  have hmain := hmk.comp (mlaPair hH hbd)
  unfold simpleMaxCutToMLA
  exact ComputableInPolyTime.ite' hB0
    (ComputableInPolyTime.const (⟨⟨[], []⟩, 0⟩ : MinLinearArrangementInstance))
    (ComputableInPolyTime.ite' hguard hmain
      (ComputableInPolyTime.const (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : MinLinearArrangementInstance)))

/-! ### Correctness of the GJS reduction -/

private lemma card_interedges_le_sq (G : Graph) (S : Finset {v // v ∈ G.vertices}) :
    (G.induced.interedges S Sᶜ).card ≤ G.distinctVertices.length * G.distinctVertices.length := by
  have hsub : G.induced.interedges S Sᶜ ⊆ (Finset.univ : Finset ({v // v ∈ G.vertices} ×
      {v // v ∈ G.vertices})) := Finset.subset_univ _
  calc (G.induced.interedges S Sᶜ).card
      ≤ (Finset.univ : Finset ({v // v ∈ G.vertices} × {v // v ∈ G.vertices})).card :=
        Finset.card_le_card hsub
    _ = Fintype.card {v // v ∈ G.vertices} * Fintype.card {v // v ∈ G.vertices} := by
        rw [Finset.card_univ, Fintype.card_prod]
    _ = G.distinctVertices.length * G.distinctVertices.length := by
        rw [Graph.card_vertexSubtype, Graph.length_distinctVertices]

private lemma card_interedges_eq_zero_of_le_one (G : Graph)
    (hle : G.distinctVertices.length ≤ 1) (S : Finset {v // v ∈ G.vertices}) :
    (G.induced.interedges S Sᶜ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨u, v⟩ huv
  rw [SimpleGraph.mem_interedges_iff] at huv
  have hne : u ≠ v := G.induced.ne_of_adj huv.2.2
  have hcard : Fintype.card {v // v ∈ G.vertices} ≤ 1 := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]; exact hle
  have hsub : Subsingleton {v // v ∈ G.vertices} := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact hne (Subsingleton.elim u v)

private lemma nodup_getElem_inj {l : List ℕ} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

private lemma mla_noInst_not_mem :
    (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : MinLinearArrangementInstance) ∉ MinLinearArrangement := by
  rw [mem_minLinearArrangement_iff]
  rintro ⟨p, hnd, hmem, hle⟩
  dsimp only at hmem hle
  have h0 : (0 : ℕ) ∈ p := (hmem 0).mpr (by simp)
  have h1 : (1 : ℕ) ∈ p := (hmem 1).mpr (by simp)
  have hlen : p.length = 2 := by
    have hperm : p.Perm [0, 1] := (List.perm_ext_iff_of_nodup hnd (by decide)).mpr fun v => by
      simpa using hmem v
    exact hperm.length_eq
  rw [mlaCost_eq_sum_fin_bool] at hle
  obtain ⟨i0, hi0, hp0⟩ := List.getElem_of_mem h0
  obtain ⟨i1, hi1, hp1⟩ := List.getElem_of_mem h1
  have hne : i0 ≠ i1 := by intro h; subst h; omega
  have hadj01 : (⟨[0, 1], [(0, 1)]⟩ : Graph).adjBool 0 1 = true := by decide
  have hadj10 : (⟨[0, 1], [(0, 1)]⟩ : Graph).adjBool 1 0 = true := by decide
  have hge1 : 1 ≤ ∑ i : Fin p.length, ∑ j : Fin p.length,
      if i.val < j.val ∧ (⟨[0, 1], [(0, 1)]⟩ : Graph).adjBool p[i.val] p[j.val] = true then
        j.val - i.val else 0 := by
    by_cases hlt : i0 < i1
    · have h1 := Finset.single_le_sum (f := fun j : Fin p.length =>
          if i0 < j.val ∧ (⟨[0, 1], [(0, 1)]⟩ : Graph).adjBool p[i0] p[j.val] = true then
            j.val - i0 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i1, hi1⟩)
      have h2 := Finset.single_le_sum (f := fun i : Fin p.length => ∑ j : Fin p.length,
          if i.val < j.val ∧
            (⟨[0, 1], [(0, 1)]⟩ : Graph).adjBool p[i.val] p[j.val] = true then
            j.val - i.val else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i0, hi0⟩)
      dsimp only at h1 h2
      rw [hp0, hp1] at h1
      simp only [hlt, hadj01, and_self, ↓reduceIte] at h1
      rw [hp0] at h2
      omega
    · have hlt' : i1 < i0 := by omega
      have h1 := Finset.single_le_sum (f := fun j : Fin p.length =>
          if i1 < j.val ∧ (⟨[0, 1], [(0, 1)]⟩ : Graph).adjBool p[i1] p[j.val] = true then
            j.val - i1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i0, hi0⟩)
      have h2 := Finset.single_le_sum (f := fun i : Fin p.length => ∑ j : Fin p.length,
          if i.val < j.val ∧
            (⟨[0, 1], [(0, 1)]⟩ : Graph).adjBool p[i.val] p[j.val] = true then
            j.val - i.val else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨i1, hi1⟩)
      dsimp only at h1 h2
      rw [hp0, hp1] at h1
      simp only [hlt', hadj10, and_self, ↓reduceIte] at h1
      rw [hp1] at h2
      omega
  omega

private def gjsGraph (G : Graph) : Graph :=
  let V := G.distinctVertices
  let n := V.length
  let N := n + (n * n * n + 1)
  let edges := (List.range N).flatMap fun a =>
    ((List.range N).filter fun b =>
      decide (a < b) &&
      !(decide (a < n) && decide (b < n) && G.adjBool (V.getD a 0) (V.getD b 0))).map
      fun b => (a, b)
  ⟨List.range N, edges⟩

private def gjsEmbCost (G : Graph) (p : List ℕ) : ℕ :=
  let V := G.distinctVertices
  let n := V.length
  ∑ i : Fin p.length, ∑ j : Fin p.length,
    if i.val < j.val ∧ p[i.val] < n ∧ p[j.val] < n ∧
      G.adjBool (V.getD p[i.val] 0) (V.getD p[j.val] 0) = true then
      j.val - i.val else 0

private def gjsGapCut (G : Graph) (p : List ℕ) (t : Fin p.length) : ℕ :=
  let V := G.distinctVertices
  let n := V.length
  ((Finset.univ.filter fun i : Fin p.length => i.val ≤ t.val) ×ˢ
    (Finset.univ.filter fun j : Fin p.length => t.val < j.val)).filter
    (fun q : Fin p.length × Fin p.length =>
      p[q.1.val] < n ∧ p[q.2.val] < n ∧
        G.adjBool (V.getD p[q.1.val] 0) (V.getD p[q.2.val] 0) = true) |>.card

private lemma gjsGraph_adj (G : Graph) {u v : ℕ}
    (hu : u < G.distinctVertices.length + (G.distinctVertices.length * G.distinctVertices.length *
      G.distinctVertices.length + 1))
    (hv : v < G.distinctVertices.length + (G.distinctVertices.length * G.distinctVertices.length *
      G.distinctVertices.length + 1)) :
    (gjsGraph G).toSimpleGraph.Adj u v ↔
      u ≠ v ∧ ¬ (u < G.distinctVertices.length ∧ v < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)) := by
  set V := G.distinctVertices
  set n := V.length
  set N := n + (n * n * n + 1)
  rw [Graph.toSimpleGraph_adj]
  have hmem_e : ∀ a b : ℕ, (a, b) ∈ (gjsGraph G).edges ↔
      a < N ∧ b < N ∧ a < b ∧
      ¬ (a < n ∧ b < n ∧ G.toSimpleGraph.Adj (V.getD a 0) (V.getD b 0)) := by
    intro a b
    simp only [gjsGraph, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Graph.adjBool_eq_false_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', b', ⟨hb', hab, hna⟩, rfl, rfl⟩
      refine ⟨ha', hb', hab, ?_⟩
      rintro ⟨h1, h2, h3⟩
      rcases hna with (h1' | h2') | h3'
      · exact h1' h1
      · exact h2' h2
      · exact h3' h3
    · rintro ⟨ha, hb, hab, hna⟩
      refine ⟨a, ha, b, ⟨hb, hab, ?_⟩, rfl, rfl⟩
      by_cases h1 : a < n
      · by_cases h2 : b < n
        · exact Or.inr fun h3 => hna ⟨h1, h2, h3⟩
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · rw [hmem_e] at h1; exact ⟨hne, h1.2.2.2⟩
    · rw [hmem_e] at h2
      refine ⟨hne, fun ⟨h1', h2', h3'⟩ => h2.2.2.2 ⟨h2', h1', h3'.symm⟩⟩
  · rintro ⟨hne, hna⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ((hmem_e u v).mpr ⟨hu, hv, hlt, hna⟩)
    · exact Or.inr ((hmem_e v u).mpr ⟨hv, hu, hgt,
        fun ⟨h1', h2', h3'⟩ => hna ⟨h2', h1', h3'.symm⟩⟩)

private lemma gjs_comp_sum (G : Graph) {p : List ℕ} (hnd : p.Nodup)
    (hmem : ∀ v, v ∈ p ↔ v ∈ List.range (G.distinctVertices.length +
      (G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length + 1))) :
    mlaCost (gjsGraph G) p + gjsEmbCost G p =
      totalCompleteCost (G.distinctVertices.length +
        (G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length +
          1)) := by
  set V := G.distinctVertices
  set n := V.length
  set N := n + (n * n * n + 1)
  have hplen : p.length = N := by
    have hperm : p.Perm (List.range N) :=
      (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr hmem
    simpa using hperm.length_eq
  rw [mlaCost_eq_sum_fin_bool, totalCompleteCost_eq_sum]
  unfold gjsEmbCost
  dsimp only
  rw [← Finset.sum_add_distrib]
  have hlhs :
      (∑ i : Fin p.length,
        ((∑ j : Fin p.length,
            if i.val < j.val ∧ (gjsGraph G).adjBool p[i.val] p[j.val] = true then
              j.val - i.val else 0) +
         (∑ j : Fin p.length,
            if i.val < j.val ∧ p[i.val] < n ∧ p[j.val] < n ∧
              G.adjBool (V.getD p[i.val] 0) (V.getD p[j.val] 0) = true then
              j.val - i.val else 0))) =
      ∑ i : Fin p.length, ∑ j : Fin p.length,
        if i.val < j.val then j.val - i.val else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpi : p[i.val] < N := List.mem_range.mp ((hmem _).mp (List.getElem_mem i.isLt))
    have hpj : p[j.val] < N := List.mem_range.mp ((hmem _).mp (List.getElem_mem j.isLt))
    by_cases hij : i.val < j.val
    · have hne : p[i.val] ≠ p[j.val] := by
        intro heq
        have := nodup_getElem_inj hnd i.isLt j.isLt heq
        omega
      have hadj := gjsGraph_adj G hpi hpj
      by_cases hG : p[i.val] < n ∧ p[j.val] < n ∧
          G.adjBool (V.getD p[i.val] 0) (V.getD p[j.val] 0) = true
      · have hG' : p[i.val] < n ∧ p[j.val] < n ∧
            G.toSimpleGraph.Adj (V.getD p[i.val] 0) (V.getD p[j.val] 0) :=
          ⟨hG.1, hG.2.1, (Graph.adjBool_eq_true_iff ..).mp hG.2.2⟩
        have hH : (gjsGraph G).adjBool p[i.val] p[j.val] = false :=
          (Graph.adjBool_eq_false_iff ..).mpr fun h => (hadj.mp h).2 hG'
        simp only [hij, hG, hH, true_and, and_self, Bool.false_eq_true, ↓reduceIte, zero_add]
      · have hG' : ¬ (p[i.val] < n ∧ p[j.val] < n ∧
            G.toSimpleGraph.Adj (V.getD p[i.val] 0) (V.getD p[j.val] 0)) :=
          fun h => hG ⟨h.1, h.2.1, (Graph.adjBool_eq_true_iff ..).mpr h.2.2⟩
        have hH : (gjsGraph G).adjBool p[i.val] p[j.val] = true :=
          (Graph.adjBool_eq_true_iff ..).mpr (hadj.mpr ⟨hne, hG'⟩)
        simp only [hij, hH, true_and, ↓reduceIte, hG, add_zero]
    · simp [hij]
  rw [hlhs]
  refine Fintype.sum_equiv (finCongr hplen) _ _ fun i => ?_
  exact Fintype.sum_equiv (finCongr hplen) _ _ fun j => by simp

private lemma gjs_emb_eq_gaps (G : Graph) (p : List ℕ) :
    gjsEmbCost G p = ∑ t : Fin p.length, gjsGapCut G p t := by
  set V := G.distinctVertices
  set n := V.length
  have hgap : ∀ t : Fin p.length,
      gjsGapCut G p t =
      ∑ i : Fin p.length, ∑ j : Fin p.length,
        if i.val ≤ t.val ∧ t.val < j.val ∧ p[i.val] < n ∧ p[j.val] < n ∧
          G.adjBool (V.getD p[i.val] 0) (V.getD p[j.val] 0) = true then 1 else 0 := by
    intro t
    unfold gjsGapCut
    dsimp only
    rw [Finset.card_eq_sum_ones, ← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨i, j⟩
    simp [and_assoc, n, V]
  simp_rw [hgap]
  unfold gjsEmbCost
  dsimp only
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hcond : i.val < j.val ∧ p[i.val] < n ∧ p[j.val] < n ∧
      G.adjBool (V.getD p[i.val] 0) (V.getD p[j.val] 0) = true
  · have hcond' : i.val < j.val ∧ p[i.val] < G.distinctVertices.length ∧
        p[j.val] < G.distinctVertices.length ∧
        G.adjBool (G.distinctVertices.getD p[i.val] 0) (G.distinctVertices.getD p[j.val] 0) =
          true := hcond
    conv_lhs => simp only [hcond', true_and, and_self, ↓reduceIte]
    have hfilt : (∑ t : Fin p.length,
        if i.val ≤ t.val ∧ t.val < j.val ∧ p[i.val] < n ∧ p[j.val] < n ∧
          G.adjBool (V.getD p[i.val] 0) (V.getD p[j.val] 0) = true then 1 else 0) =
        (Finset.univ.filter fun t : Fin p.length => i.val ≤ t.val ∧ t.val < j.val).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => by simp only [hcond.2, and_true]
    rw [hfilt]
    refine ((Finset.card_bij
      (fun (t : Fin p.length) ht => (⟨t.val - i.val, by
        have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (j.val - i.val)))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.val - i.val = b.val - i.val := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun r _ => ⟨⟨i.val + r.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by ext; dsimp; omega⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])).symm
  · have hcond' : ¬ (i.val < j.val ∧ p[i.val] < G.distinctVertices.length ∧
        p[j.val] < G.distinctVertices.length ∧
        G.adjBool (G.distinctVertices.getD p[i.val] 0) (G.distinctVertices.getD p[j.val] 0) =
          true) := hcond
    conv_lhs => simp only [hcond', ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    have hnot : ¬ (i.val ≤ t.val ∧ t.val < j.val ∧ p[i.val] < n ∧ p[j.val] < n ∧
        G.adjBool (V.getD p[i.val] 0) (V.getD p[j.val] 0) = true) := by
      rintro ⟨h1, h2, h3, h4, h5⟩
      exact hcond ⟨by omega, h3, h4, h5⟩
    simp only [hnot, ↓reduceIte]

private lemma gjs_gap_eq_cut (G : Graph) {p : List ℕ} (hnd : p.Nodup)
    (hmem : ∀ v, v ∈ p ↔ v ∈ List.range (G.distinctVertices.length +
      (G.distinctVertices.length * G.distinctVertices.length * G.distinctVertices.length + 1)))
    (t : Fin p.length) :
    ∃ S : Finset {v // v ∈ G.vertices},
      gjsGapCut G p t = (G.induced.interedges S Sᶜ).card := by
  set V := G.distinctVertices
  set n := V.length
  set N := n + (n * n * n + 1)
  let S : Finset {v // v ∈ G.vertices} :=
    (Finset.univ.filter fun i : Fin p.length => i.val ≤ t.val ∧ p[i.val] < n).attach.image
      fun i => ⟨V.getD p[i.val.val] 0, by
        have hlt : p[i.val.val] < V.length := (Finset.mem_filter.mp i.2).2.2
        rw [List.getD_eq_getElem _ _ hlt]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem hlt)⟩
  refine ⟨S, ?_⟩
  unfold gjsGapCut
  dsimp only
  refine Finset.card_bij
    (fun (q : Fin p.length × Fin p.length) hq =>
      let hq' := (Finset.mem_filter.mp hq).2
      (⟨V.getD p[q.1.val] 0, by
          rw [List.getD_eq_getElem _ _ hq'.1]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hq'.1)⟩,
       ⟨V.getD p[q.2.val] 0, by
          rw [List.getD_eq_getElem _ _ hq'.2.1]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hq'.2.1)⟩))
    ?_ ?_ ?_
  · intro q hq
    have hmem1 := (Finset.mem_filter.mp hq).1
    have hcond := (Finset.mem_filter.mp hq).2
    have hi_le : q.1.val ≤ t.val := (Finset.mem_filter.mp (Finset.mem_product.mp hmem1).1).2
    have hj_gt : t.val < q.2.val := (Finset.mem_filter.mp (Finset.mem_product.mp hmem1).2).2
    rw [SimpleGraph.mem_interedges_iff]
    refine ⟨?_, ?_, (Graph.adjBool_eq_true_iff ..).mp hcond.2.2⟩
    · exact Finset.mem_image.mpr
        ⟨⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_le, hcond.1⟩⟩,
          Finset.mem_attach _ _, rfl⟩
    · rw [Finset.mem_compl]
      intro hmemS
      obtain ⟨⟨i', hi'⟩, -, heq⟩ := Finset.mem_image.mp hmemS
      have hi'_f := (Finset.mem_filter.mp hi').2
      have hval : V.getD p[i'.val] 0 = V.getD p[q.2.val] 0 := congrArg Subtype.val heq
      rw [List.getD_eq_getElem _ _ hi'_f.2, List.getD_eq_getElem _ _ hcond.2.1] at hval
      have hp_eq : p[i'.val] = p[q.2.val] :=
        nodup_getElem_inj G.nodup_distinctVertices hi'_f.2 hcond.2.1 hval
      have hidx_eq : i'.val = q.2.val := nodup_getElem_inj hnd i'.isLt q.2.isLt hp_eq
      omega
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 := (Finset.mem_filter.mp hq₁).2
    have h2 := (Finset.mem_filter.mp hq₂).2
    have hf1 : V.getD p[q₁.1.val] 0 = V.getD p[q₂.1.val] 0 := congrArg (fun z => z.1.val) heq
    have hf2 : V.getD p[q₁.2.val] 0 = V.getD p[q₂.2.val] 0 := congrArg (fun z => z.2.val) heq
    rw [List.getD_eq_getElem _ _ h1.1, List.getD_eq_getElem _ _ h2.1] at hf1
    rw [List.getD_eq_getElem _ _ h1.2.1, List.getD_eq_getElem _ _ h2.2.1] at hf2
    have hp1 := nodup_getElem_inj G.nodup_distinctVertices h1.1 h2.1 hf1
    have hp2 := nodup_getElem_inj G.nodup_distinctVertices h1.2.1 h2.2.1 hf2
    have hi1 := nodup_getElem_inj hnd q₁.1.isLt q₂.1.isLt hp1
    have hi2 := nodup_getElem_inj hnd q₁.2.isLt q₂.2.isLt hp2
    exact Prod.ext (Fin.ext hi1) (Fin.ext hi2)
  · rintro ⟨u, v⟩ huv
    rw [SimpleGraph.mem_interedges_iff] at huv
    obtain ⟨huS, hvC, hadj⟩ := huv
    rw [Finset.mem_compl] at hvC
    obtain ⟨⟨i, hi⟩, -, hiu⟩ := Finset.mem_image.mp huS
    have hi_f := (Finset.mem_filter.mp hi).2
    have hv_mem : v.val ∈ V := Graph.mem_distinctVertices.mpr v.2
    obtain ⟨av, hav, hVav⟩ := List.getElem_of_mem hv_mem
    have hav_p : av ∈ p := (hmem av).mpr (List.mem_range.mpr (by omega))
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hav_p
    have hpj_lt : p[j] < n := by rw [hpj]; exact hav
    have hj_gt : t.val < j := by
      by_contra hle
      have hj_mem : v ∈ S := Finset.mem_image.mpr
        ⟨⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
          by dsimp; exact hpj_lt⟩⟩,
          Finset.mem_attach _ _, Subtype.ext (by
            simp only [hpj, List.getD_eq_getElem _ _ hav, hVav])⟩
      exact hvC hj_mem
    refine ⟨(i, ⟨j, hj⟩), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_f.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_gt⟩⟩,
        hi_f.2, by dsimp; exact hpj_lt, ?_⟩
      have hu_eq : V.getD p[i.val] 0 = u.val := congrArg Subtype.val hiu
      have hv_eq : V.getD p[j] 0 = v.val := by rw [hpj, List.getD_eq_getElem _ _ hav, hVav]
      rw [hu_eq, hv_eq, Graph.adjBool_eq_true_iff]; exact hadj
    · exact Prod.ext hiu (Subtype.ext (by simp only [hpj, List.getD_eq_getElem _ _ hav, hVav]))

private lemma gjs_forward {x : SimpleMaxCutInstance}
    (hk0 : x.bound ≠ 0) (hn2 : 2 ≤ x.graph.distinctVertices.length)
    (hkle : x.bound ≤ x.graph.distinctVertices.length * x.graph.distinctVertices.length)
    (hx : x ∈ SimpleMaxCut) :
    let n := x.graph.distinctVertices.length
    let M := n * n * n + 1
    let N := n + M
    ∃ p : List ℕ, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ (gjsGraph x.graph).vertices) ∧
      mlaCost (gjsGraph x.graph) p ≤ totalCompleteCost N - x.bound * (M + 1) := by
  set V := x.graph.distinctVertices
  set n := V.length
  set M := n * n * n + 1
  set N := n + M
  obtain ⟨S, hScut⟩ := hx
  let inS (a : ℕ) : Bool :=
    if h : a < n then decide (⟨V[a], Graph.mem_distinctVertices.mp (List.getElem_mem h)⟩ ∈ S)
    else false
  let LS := (List.range n).filter inS
  let LnotS := (List.range n).filter fun a => !inS a
  let Ldum := (List.range M).map (· + n)
  let p := LS ++ Ldum ++ LnotS
  have hLS_nd : LS.Nodup := List.nodup_range.filter _
  have hLnotS_nd : LnotS.Nodup := List.nodup_range.filter _
  have hLdum_nd : Ldum.Nodup := List.nodup_range.map fun _ _ h => by omega
  have hp_nd : p.Nodup := by
    simp only [p, List.nodup_append]
    refine ⟨⟨hLS_nd, hLdum_nd, ?_⟩, hLnotS_nd, ?_⟩
    · intro a ha b hb heq
      have ha' := List.mem_range.mp (List.mem_filter.mp ha).1
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
      omega
    · intro a ha b hb heq
      have hb' := List.mem_filter.mp hb
      have hb_lt := List.mem_range.mp hb'.1
      simp only [List.mem_append] at ha
      rcases ha with ha1 | ha2
      · have ha1' := List.mem_filter.mp ha1
        subst heq
        have := ha1'.2; have := hb'.2; simp_all
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha2
        omega
  have hp_mem : ∀ v, v ∈ p ↔ v ∈ List.range N := by
    intro v
    simp only [p, LS, Ldum, LnotS, List.mem_append, List.mem_filter, List.mem_range,
      List.mem_map, Bool.not_eq_true']
    constructor
    · rintro ((⟨h, -⟩ | ⟨c, hc, rfl⟩) | ⟨h, -⟩) <;> omega
    · intro hv
      by_cases hvn : v < n
      · cases hin : inS v
        · exact Or.inr ⟨hvn, rfl⟩
        · exact Or.inl (Or.inl ⟨hvn, rfl⟩)
      · exact Or.inl (Or.inr ⟨v - n, by omega, by omega⟩)
  have hplen : p.length = N := by
    have hperm : p.Perm (List.range N) :=
      (List.perm_ext_iff_of_nodup hp_nd List.nodup_range).mpr hp_mem
    simpa using hperm.length_eq
  have hLS_add : LS.length + LnotS.length = n := by
    have h1 : p.length = LS.length + M + LnotS.length := by simp [p, Ldum, Nat.add_assoc]
    omega
  have hLS_pos : 1 ≤ LS.length := by
    by_contra h0
    have hSempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨a, ha, hVa⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr v.2)
      have ha' : a < n := ha
      have hin : inS a = true := by
        simp only [inS, ha', ↓reduceDIte, decide_eq_true_eq]
        have hsub : (⟨V[a], Graph.mem_distinctVertices.mp (List.getElem_mem ha')⟩ :
            {v // v ∈ x.graph.vertices}) = v := Subtype.ext hVa
        rw [hsub]; exact hv
      have hmemLS : a ∈ LS := List.mem_filter.mpr ⟨List.mem_range.mpr ha', hin⟩
      have := List.length_pos_of_mem hmemLS; omega
    rw [hSempty] at hScut
    simp only [SimpleGraph.interedges_empty_left, Finset.card_empty] at hScut
    omega
  have hLnotS_pos : 1 ≤ LnotS.length := by
    by_contra h0
    have hSuniv : Sᶜ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_compl] at hv
      obtain ⟨a, ha, hVa⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr v.2)
      have ha' : a < n := ha
      have hin : inS a = false := by
        simp only [inS, ha', ↓reduceDIte, decide_eq_false_iff_not]
        have hsub : (⟨V[a], Graph.mem_distinctVertices.mp (List.getElem_mem ha')⟩ :
            {v // v ∈ x.graph.vertices}) = v := Subtype.ext hVa
        rw [hsub]; exact hv
      have hmemL : a ∈ LnotS := List.mem_filter.mpr ⟨List.mem_range.mpr ha', by simp [hin]⟩
      have := List.length_pos_of_mem hmemL; omega
    rw [hSuniv] at hScut
    have hcard0 : (x.graph.induced.interedges S ∅).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he; simp [SimpleGraph.mem_interedges_iff] at he
    omega
  have hmid_gap : ∀ t : Fin p.length,
      LS.length - 1 ≤ t.val → t.val ≤ LS.length + M - 1 →
      x.bound ≤ gjsGapCut x.graph p t := by
    intro t ht1 ht2
    refine hScut.trans ?_
    unfold gjsGapCut
    dsimp only
    refine Finset.card_le_card_of_injOn
      (fun e : {v // v ∈ x.graph.vertices} × {v // v ∈ x.graph.vertices} =>
        let a := V.idxOf e.1.val
        let b := V.idxOf e.2.val
        (⟨p.idxOf a, List.idxOf_lt_length_iff.mpr ((hp_mem a).mpr (List.mem_range.mpr (by
          have ha_lt : a < n :=
            List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr e.1.2)
          omega)))⟩,
         ⟨p.idxOf b, List.idxOf_lt_length_iff.mpr ((hp_mem b).mpr (List.mem_range.mpr (by
          have hb_lt : b < n :=
            List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr e.2.2)
          omega)))⟩))
      ?_ ?_
    · intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at he
      obtain ⟨huS, hvC, hadj⟩ := he
      rw [Finset.mem_compl] at hvC
      set a := V.idxOf e.1.val
      set b := V.idxOf e.2.val
      have ha_lt : a < n := List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr e.1.2)
      have hb_lt : b < n := List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr e.2.2)
      have hVa : V[a] = e.1.val := List.getElem_idxOf ha_lt
      have hVb : V[b] = e.2.val := List.getElem_idxOf hb_lt
      have ha_inS : inS a = true := by
        simp only [inS, ha_lt, ↓reduceDIte, decide_eq_true_eq]
        have hsub : (⟨V[a], Graph.mem_distinctVertices.mp (List.getElem_mem ha_lt)⟩ :
            {v // v ∈ x.graph.vertices}) = e.1 := Subtype.ext hVa
        rw [hsub]; exact huS
      have hb_notS : inS b = false := by
        simp only [inS, hb_lt, ↓reduceDIte, decide_eq_false_iff_not]
        have hsub : (⟨V[b], Graph.mem_distinctVertices.mp (List.getElem_mem hb_lt)⟩ :
            {v // v ∈ x.graph.vertices}) = e.2 := Subtype.ext hVb
        rw [hsub]; exact hvC
      have ha_memLS : a ∈ LS := List.mem_filter.mpr ⟨List.mem_range.mpr ha_lt, ha_inS⟩
      have hb_memLnotS : b ∈ LnotS :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hb_lt, by simp [hb_notS]⟩
      have hpa_lt : p.idxOf a < LS.length := by
        have hia : LS.idxOf a < LS.length := List.idxOf_lt_length_iff.mpr ha_memLS
        have hp_eq : p[LS.idxOf a]'(by simp [p]; omega) = a := by
          simp only [p]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left hia, List.getElem_idxOf hia]
        have := hp_nd.idxOf_getElem (i := LS.idxOf a) (by simp [p]; omega)
        rw [hp_eq] at this; omega
      have hpb_ge : LS.length + M ≤ p.idxOf b := by
        have hib : LnotS.idxOf b < LnotS.length := List.idxOf_lt_length_iff.mpr hb_memLnotS
        have hp_eq : p[LS.length + M + LnotS.idxOf b]'(by simp [p, Ldum]; omega) = b := by
          simp only [p]
          have hge : (LS ++ Ldum).length ≤ LS.length + M + LnotS.idxOf b := by simp [Ldum]
          rw [List.getElem_append_right hge]
          have hsub : LS.length + M + LnotS.idxOf b - (LS ++ Ldum).length = LnotS.idxOf b := by
            simp [Ldum]
          simp only [hsub, List.getElem_idxOf hib]
        have := hp_nd.idxOf_getElem (i := LS.length + M + LnotS.idxOf b) (by simp [p, Ldum]; omega)
        rw [hp_eq] at this; omega
      have hp_get_a : p[p.idxOf a]'(List.idxOf_lt_length_iff.mpr
          ((hp_mem a).mpr (List.mem_range.mpr (by omega)))) = a := List.getElem_idxOf _
      have hp_get_b : p[p.idxOf b]'(List.idxOf_lt_length_iff.mpr
          ((hp_mem b).mpr (List.mem_range.mpr (by omega)))) = b := List.getElem_idxOf _
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change p.idxOf a ≤ t.val; omega⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change t.val < p.idxOf b; omega⟩⟩, ?_⟩
      dsimp only
      rw [hp_get_a, hp_get_b]
      refine ⟨ha_lt, hb_lt, ?_⟩
      rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt, hVa, hVb,
        Graph.adjBool_eq_true_iff]
      exact hadj
    · intro e₁ _ e₂ _ heq
      have h1 := congrArg (fun q => q.1.val) heq
      have h2 := congrArg (fun q => q.2.val) heq
      dsimp only at h1 h2
      have ha1 : V.idxOf e₁.1.val < n :=
        List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr e₁.1.2)
      have ha2 : V.idxOf e₂.1.val < n :=
        List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr e₂.1.2)
      have hb1 : V.idxOf e₁.2.val < n :=
        List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr e₁.2.2)
      have hb2 : V.idxOf e₂.2.val < n :=
        List.idxOf_lt_length_iff.mpr (Graph.mem_distinctVertices.mpr e₂.2.2)
      have ha_eq : V.idxOf e₁.1.val = V.idxOf e₂.1.val := by
        have hpa1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
          ((hp_mem (V.idxOf e₁.1.val)).mpr (List.mem_range.mpr (by omega))))
        have hpa2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
          ((hp_mem (V.idxOf e₂.1.val)).mpr (List.mem_range.mpr (by omega))))
        rw [← hpa1, ← hpa2]; congr 1
      have hb_eq : V.idxOf e₁.2.val = V.idxOf e₂.2.val := by
        have hpb1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
          ((hp_mem (V.idxOf e₁.2.val)).mpr (List.mem_range.mpr (by omega))))
        have hpb2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
          ((hp_mem (V.idxOf e₂.2.val)).mpr (List.mem_range.mpr (by omega))))
        rw [← hpb1, ← hpb2]; congr 1
      have hv1 : e₁.1.val = e₂.1.val := by
        rw [← List.getElem_idxOf ha1, ← List.getElem_idxOf ha2]; congr 1
      have hv2 : e₁.2.val = e₂.2.val := by
        rw [← List.getElem_idxOf hb1, ← List.getElem_idxOf hb2]; congr 1
      exact Prod.ext (Subtype.ext hv1) (Subtype.ext hv2)
  have hemb_ge : x.bound * (M + 1) ≤ gjsEmbCost x.graph p := by
    rw [gjs_emb_eq_gaps]
    let mid : Finset (Fin p.length) :=
      Finset.univ.filter fun t : Fin p.length =>
        LS.length - 1 ≤ t.val ∧ t.val ≤ LS.length + M - 1
    have hcard_mid : mid.card = M + 1 := by
      refine (Finset.card_bij
        (fun (t : Fin p.length) ht => (⟨t.val - (LS.length - 1), by
          have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (M + 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv : a.val - (LS.length - 1) = b.val - (LS.length - 1) := by
            simpa using congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun r _ => ⟨⟨(LS.length - 1) + r.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by ext; dsimp; omega⟩)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    calc x.bound * (M + 1) = (M + 1) * x.bound := Nat.mul_comm _ _
      _ = ∑ _t ∈ mid, x.bound := by rw [Finset.sum_const, hcard_mid, smul_eq_mul]
      _ ≤ ∑ t ∈ mid, gjsGapCut x.graph p t :=
          Finset.sum_le_sum fun t ht =>
            hmid_gap t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
      _ ≤ ∑ t : Fin p.length, gjsGapCut x.graph p t :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ mid)
  have hsum : mlaCost (gjsGraph x.graph) p + gjsEmbCost x.graph p = totalCompleteCost N :=
    gjs_comp_sum x.graph hp_nd hp_mem
  have _ := hkle; have _ := hn2
  dsimp only [N, M] at hsum hemb_ge ⊢
  exact ⟨p, hp_nd, hp_mem, by omega⟩

private lemma simpleMaxCutToMLA_mem_iff (x : SimpleMaxCutInstance) :
    simpleMaxCutToMLA x ∈ MinLinearArrangement ↔ x ∈ SimpleMaxCut := by
  set V := x.graph.distinctVertices
  set n := V.length
  by_cases hk0 : x.bound = 0
  · have hb : (x.bound == 0) = true := beq_iff_eq.mpr hk0
    have hred : simpleMaxCutToMLA x = ⟨⟨[], []⟩, 0⟩ := by
      unfold simpleMaxCutToMLA; simp [hb]
    rw [hred, mem_minLinearArrangement_iff]
    constructor
    · intro _; exact ⟨∅, by simp [hk0]⟩
    · intro _; exact ⟨[], by simp, fun v => by simp, by simp [mlaCost]⟩
  · have hb : (x.bound == 0) = false := beq_eq_false_iff_ne.mpr hk0
    by_cases hgd : 2 ≤ n ∧ x.bound ≤ n * n
    · obtain ⟨hn2, hkle⟩ := hgd
      set M := n * n * n + 1
      set N := n + M
      have hred : simpleMaxCutToMLA x =
        ⟨gjsGraph x.graph, totalCompleteCost N - x.bound * (M + 1)⟩ := by
        unfold simpleMaxCutToMLA
        have hgdB : (decide (2 ≤ n) && decide (x.bound ≤ n * n)) = true := by simp [hn2, hkle]
        change (if (x.bound == 0) = true then _ else
          if (decide (2 ≤ n) && decide (x.bound ≤ n * n)) = true then _ else _) = _
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hgdB]; rfl
      rw [hred, mem_minLinearArrangement_iff]
      have hbound_lt : x.bound * (M + 1) < totalCompleteCost N := by
        have h6 := six_mul_totalCompleteCost N
        have hN_ge : M + 2 ≤ N := by omega
        have hM_ge : 9 ≤ M := by
          have : 8 ≤ n * n * n := by nlinarith
          omega
        have h6_lhs : 6 * (x.bound * (M + 1)) ≤ 6 * (n * n) * (M + 1) := by nlinarith
        have h6_mid : 6 * (n * n) * (M + 1) < (M + 1) * (M + 2) * (M + 3) := by
          have hM_n2 : 2 * (n * n) ≤ M := by
            have : 2 * (n * n) ≤ n * n * n := by nlinarith
            omega
          have h1 : 6 * (n * n) < (M + 2) * (M + 3) := by nlinarith
          nlinarith
        have h6_rhs : (M + 1) * (M + 2) * (M + 3) ≤ N * (N - 1) * (N + 1) := by
          have ha : M + 1 ≤ N - 1 := by omega
          have hb' : M + 2 ≤ N := by omega
          have hc : M + 3 ≤ N + 1 := by omega
          have hmul1 : (M + 1) * (M + 2) ≤ (N - 1) * N := Nat.mul_le_mul ha hb'
          calc (M + 1) * (M + 2) * (M + 3) ≤ (N - 1) * N * (N + 1) := Nat.mul_le_mul hmul1 hc
            _ = N * (N - 1) * (N + 1) := by ring
        omega
      constructor
      · rintro ⟨p, hnd, hmem, hle⟩
        dsimp only at hmem hle
        have hmem_range : ∀ v, v ∈ p ↔ v ∈ List.range N := fun v => hmem v
        have hplen : p.length = N := by
          have hperm : p.Perm (List.range N) :=
            (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr hmem_range
          simpa using hperm.length_eq
        have hsum : mlaCost (gjsGraph x.graph) p + gjsEmbCost x.graph p = totalCompleteCost N :=
          gjs_comp_sum x.graph hnd hmem_range
        have hemb_ge : x.bound * (M + 1) ≤ gjsEmbCost x.graph p := by omega
        by_contra hno
        have hall_lt : ∀ S : Finset {v // v ∈ x.graph.vertices},
            (x.graph.induced.interedges S Sᶜ).card ≤ x.bound - 1 := by
          intro S; by_contra hge; exact hno ⟨S, by omega⟩
        have hgap_le : ∀ t : Fin p.length, gjsGapCut x.graph p t ≤ x.bound - 1 := by
          intro t
          obtain ⟨S, hS⟩ := gjs_gap_eq_cut x.graph hnd hmem_range t
          rw [hS]; exact hall_lt S
        have hlast_zero : gjsGapCut x.graph p ⟨p.length - 1, by omega⟩ = 0 := by
          unfold gjsGapCut; dsimp only
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro q hq
          have hj := (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hq).1).2).2
          have := q.2.isLt; change p.length - 1 < q.2.val at hj; omega
        have hemb_le : gjsEmbCost x.graph p ≤ (N - 1) * (x.bound - 1) := by
          rw [gjs_emb_eq_gaps]
          have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p.length))
            (fun t : Fin p.length => t.val < p.length - 1) (gjsGapCut x.graph p)
          rw [← hsplit]
          have hrest0 : ∑ t : Fin p.length with ¬ t.val < p.length - 1,
              gjsGapCut x.graph p t = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have hteq : t = ⟨p.length - 1, by omega⟩ :=
              Fin.ext (by have := (Finset.mem_filter.mp ht).2; have := t.isLt; dsimp; omega)
            rw [hteq]; exact hlast_zero
          rw [hrest0, add_zero]
          have hcard : (Finset.univ.filter fun t : Fin p.length => t.val < p.length - 1).card =
              N - 1 := by
            refine (Finset.card_bij
              (fun (t : Fin p.length) ht => (⟨t.val, by
                have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (N - 1)))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun r _ => ⟨⟨r.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)).trans
              (by rw [Finset.card_univ, Fintype.card_fin])
          calc ∑ t : Fin p.length with t.val < p.length - 1, gjsGapCut x.graph p t
              ≤ ∑ _t : Fin p.length with _t.val < p.length - 1, (x.bound - 1) :=
                Finset.sum_le_sum fun t _ => hgap_le t
            _ = (N - 1) * (x.bound - 1) := by rw [Finset.sum_const, hcard, smul_eq_mul]
        have hcontra : (N - 1) * (x.bound - 1) < x.bound * (M + 1) := by
          have hk1 : 1 ≤ x.bound := by omega
          have h1m : 1 ≤ M + n := by omega
          have h1 : (N - 1) * (x.bound - 1) + (M + n - 1) = (M + n - 1) * x.bound := by
            have hN1 : N - 1 = M + n - 1 := by omega
            rw [hN1]; zify [hk1]; ring
          have h2 : x.bound * (n - 2) < M + n - 1 := by
            have hmul : x.bound * (n - 2) ≤ (n * n) * n := Nat.mul_le_mul hkle (by omega)
            omega
          have h3 : (M + n - 1) * x.bound = x.bound * (M + 1) + x.bound * (n - 2) := by
            zify [hn2, h1m]; ring
          omega
        omega
      · exact gjs_forward hk0 hn2 hkle
    · have hgdB : (decide (2 ≤ n) && decide (x.bound ≤ n * n)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      have hred : simpleMaxCutToMLA x = ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ := by
        unfold simpleMaxCutToMLA
        change (if (x.bound == 0) = true then _ else
          if (decide (2 ≤ n) && decide (x.bound ≤ n * n)) = true then _ else _) = _
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hgdB]
      rw [hred]
      refine ⟨fun h => absurd h mla_noInst_not_mem, fun hx => ?_⟩
      exfalso
      obtain ⟨S, hS⟩ := hx
      by_cases hn2 : 2 ≤ n
      · have hgt : n * n < x.bound := by omega
        have hle : (x.graph.induced.interedges S Sᶜ).card ≤ n * n :=
          card_interedges_le_sq x.graph S
        omega
      · have h0 := card_interedges_eq_zero_of_le_one x.graph (show x.graph.distinctVertices.length ≤
        1 by dsimp only [n, V] at hn2; omega) S
        omega

/-- `SimpleMaxCut` reduces in polynomial time to `MinLinearArrangement`. -/
theorem polyTimeReducible_simpleMaxCut_mla :
    PolyTimeReducible encSimpleMaxCut encMinLinearArrangement SimpleMaxCut MinLinearArrangement :=
  ⟨simpleMaxCutToMLA, computableInPolyTime_simpleMaxCutToMLA,
    fun x => (simpleMaxCutToMLA_mem_iff x).symm⟩

/-- **`MinLinearArrangement` (`MLA`) is `NP`-complete** (Garey–Johnson–Stockmeyer 1976; cited in
`main.tex:790, 826`). -/
theorem mla_npComplete : NPComplete encMinLinearArrangement MinLinearArrangement :=
  ⟨mla_mem_NP, SimpleMaxCut_npComplete.2.trans polyTimeReducible_simpleMaxCut_mla⟩

/-! ### `NPOptimizationProblem` formulation of `MLA` -/

private lemma length_encList_mem_le {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : 2 * (enc a).length + 1 ≤ (encList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [length_encList, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih hxs; rw [length_encList] at this; omega

private lemma length_encList_le_mul {α : Type} (enc : α ↪ List Bool) {B : ℕ} {p : List α}
    (hall : ∀ v ∈ p, 2 * (enc v).length + 1 ≤ B) :
    (encList enc p).length ≤ p.length * B := by
  rw [length_encList]
  induction p with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hall a (List.mem_cons_self ..)
    have h2 := ih fun v hv => hall v (List.mem_cons_of_mem _ hv)
    nlinarith

/-- The **Minimum Linear Arrangement** optimization problem as a
`Cslib.Complexity.NPOptimizationProblem`: instances are graphs `G : Graph`, feasible solutions are
duplicate-free enumerations `p : List ℕ` of `G.vertices`, and the objective is `mlaCost G p`. -/
def mlaOptProblem : NPOptimizationProblem encGraph (encList encNat) where
  Feasible G p := p.Nodup ∧ ∀ v, v ∈ p ↔ v ∈ G.vertices
  exists_feasible G :=
    ⟨G.distinctVertices, G.nodup_distinctVertices, fun _ => G.mem_distinctVertices⟩
  feasible_mem_P := by
    refine ⟨fun q : Graph × List ℕ => Graph.enumeratesBool q.1.vertices q.2, ?_, fun q => ?_⟩
    · exact Graph.computableInPolyTime_enumeratesBool.comp
        (mlaPair (encGraph_vertices_polyTime (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))
    · exact Graph.enumeratesBool_eq_true_iff.symm
  solution_length_bound := by
    refine ⟨Polynomial.X ^ 2, fun G p ⟨hnd, hmem⟩ => ?_⟩
    have hV_enc : (encList encNat G.vertices).length ≤ (encGraph G).length := by
      enc_len [encGraph_apply]
    have hp_len : p.length ≤ (encGraph G).length := by
      have h1 : p.length ≤ G.vertices.length := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact (Finset.card_le_card fun v hv =>
          List.mem_toFinset.mpr ((hmem v).mp (List.mem_toFinset.mp hv))).trans
          (List.toFinset_card_le G.vertices)
      exact h1.trans G.length_vertices_le_encGraph
    have hsum_le : (encList encNat p).length ≤ p.length * (encList encNat G.vertices).length :=
      length_encList_le_mul encNat fun v hv => length_encList_mem_le encNat ((hmem v).mp hv)
    rw [Polynomial.eval_pow, Polynomial.eval_X, sq]
    exact hsum_le.trans (Nat.mul_le_mul hp_len hV_enc)
  value q := mlaCost q.1 q.2
  computableInPolyTime_value := computableInPolyTime_mlaCost
  goal := .minimize

/-- Unfolding characterization of `mlaOptProblem.Feasible`. -/
theorem mlaOptProblem_feasible_iff (G : Graph) (p : List ℕ) :
    mlaOptProblem.Feasible G p ↔ p.Nodup ∧ ∀ v, v ∈ p ↔ v ∈ G.vertices := by
  rfl

/-- Unfolding equation for `mlaOptProblem.value`. -/
theorem mlaOptProblem_value (G : Graph) (p : List ℕ) :
    mlaOptProblem.value (G, p) = mlaCost G p := by
  rfl

/-- `mlaOptProblem` is a minimization problem. -/
theorem mlaOptProblem_goal : mlaOptProblem.goal = .minimize := by
  rfl

end Papers.arxiv_2506_21175
