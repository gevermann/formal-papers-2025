module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2511_23093.Defs
public import Papers.arxiv_2511_23093.PermutationPatternDefs
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Papers.arxiv_2511_23093.PermutationPattern

/-!
# NP-Completeness of Ordered Matching Subgraph Problems

Formalizes Section 3 and shared NP verifiers of Čertík, Feldmann, Nešetřil, and Rzążewski,
*On Computational Aspects of Ordered Matching Problems* (`arXiv:2511.23093`).

## Main definitions

* `orderedSubgraphVerifier`, `orderedInducedSubgraphVerifier`, `orderedHomVerifier`:
  polynomial-time NP verifiers for ordered subgraph, induced subgraph, and homomorphism problems.
* `permMatching`, `permPatternToSepMatching`: Section 3 reduction (`thm:matsub`) from
  `PermutationPatternMatching` to `SeparatedMatchingSubgraph`.

## Main results

* `separatedMatchingSubgraph_npComplete`, `separatedMatchingInducedSubgraph_npComplete`:
  Theorem 1 (`thm:matsub`, `main.tex:216-218`).
* `matchingSubgraph_npComplete`, `matchingInducedSubgraph_npComplete`,
  `orderedGraphSubgraph_npComplete`, `orderedGraphInducedSubgraph_npComplete`:
  Corollary of Theorem 1 (`main.tex:254-256`).
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Pair encoding for two encoded ordered graphs. -/
abbrev encOrderedGraphPair : OrderedGraph × OrderedGraph ↪ List Bool :=
  encPair encOrderedGraph encOrderedGraph

/-! ### NP Membership of Subgraph, Induced Subgraph, and Homomorphism Problems -/

/-- Verifier for `OrderedGraphSubgraph`: the certificate mask selects `N.numVertices` indices in
`0 .. M.numVertices - 1` (in strictly increasing order) preserving adjacency. -/
@[expose]
def orderedSubgraphVerifier (p : (OrderedGraph × OrderedGraph) × List Bool) : Bool :=
  let N := p.1.1
  let M := p.1.2
  let w := p.2
  let idxs := (List.range M.numVertices).filter fun j => w.getD j false
  decide (idxs.length = N.numVertices) &&
    (List.range N.numVertices).all fun u =>
      (List.range N.numVertices).all fun v =>
        !N.adjBool u v || M.adjBool (idxs.getD u 0) (idxs.getD v 0)

/-- Verifier for `OrderedGraphInducedSubgraph`: the certificate mask selects `N.numVertices`
indices in strictly increasing order preserving adjacency iff. -/
@[expose]
def orderedInducedSubgraphVerifier (p : (OrderedGraph × OrderedGraph) × List Bool) : Bool :=
  let N := p.1.1
  let M := p.1.2
  let w := p.2
  let idxs := (List.range M.numVertices).filter fun j => w.getD j false
  decide (idxs.length = N.numVertices) &&
    (List.range N.numVertices).all fun u =>
      (List.range N.numVertices).all fun v =>
        N.adjBool u v == M.adjBool (idxs.getD u 0) (idxs.getD v 0)

private theorem isVerifier_orderedSubgraphVerifier :
    IsVerifier encOrderedGraphPair Polynomial.X orderedSubgraphVerifier OrderedGraphSubgraph := by
  intro ⟨N, M⟩
  rw [mem_orderedGraphSubgraph_iff]
  simp only [Polynomial.eval_X,
    orderedSubgraphVerifier, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨f⟩
    let L := (encOrderedGraphPair (N, M)).length
    have hM_le : M.numVertices ≤ L :=
      le_trans M.numVertices_le_enc (length_le_encPair_right encOrderedGraph encOrderedGraph (N, M))
    let w : List Bool := (List.range L).map fun j =>
      (List.range N.numVertices).any fun i =>
        if hi : i < N.numVertices then decide ((f ⟨i, hi⟩).val = j) else false
    let idxs := (List.range M.numVertices).filter fun j => w.getD j false
    have hidxs : idxs = List.ofFn (fun i : Fin N.numVertices => (f i).val) := by
      apply list_eq_of_perm_of_pairwise_lt
      · dsimp only [idxs]
        refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
          (List.nodup_ofFn.mpr fun a b h => f.strictMono'.injective (Fin.ext h))).mpr fun j => ?_
        simp only [List.mem_filter, List.mem_range, List.mem_ofFn, w]
        constructor
        · rintro ⟨hj, hw⟩
          have hjL : j < L := lt_of_lt_of_le hj hM_le
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjL,
            Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range] at hw
          obtain ⟨i, hi, hfi⟩ := hw
          simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hfi
          exact ⟨⟨i, hi⟩, hfi⟩
        · rintro ⟨i, rfl⟩
          refine ⟨(f i).isLt, ?_⟩
          have hjL : (f.toFun i).val < L := lt_of_lt_of_le (f i).isLt hM_le
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjL,
            Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range]
          exact ⟨i.val, i.isLt, by simp [i.isLt]; rfl⟩
      · exact List.pairwise_lt_range.filter _
      · exact List.pairwise_ofFn.mpr fun a b hab => f.strictMono' hab
    refine ⟨w, by simp [w, L],
      by change idxs.length = N.numVertices; rw [hidxs, List.length_ofFn],
      fun u hu v hv => ?_⟩
    by_cases hadj : N.adjBool u v = true
    · right
      change M.adjBool (idxs.getD u 0) (idxs.getD v 0) = true
      rw [hidxs, List.getD_eq_getElem _ _ (by simp [hu]),
        List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn, List.getElem_ofFn]
      exact (M.adjBool_eq_true_iff _ _).mpr
        (f.map_rel' ((N.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hadj))
    · left; exact Bool.eq_false_iff.mpr hadj
  · rintro ⟨w, -, hlen, hall⟩
    let idxs := (List.range M.numVertices).filter fun j => w.getD j false
    have hlen' : idxs.length = N.numVertices := hlen
    have hsorted : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hlt : ∀ i : Fin N.numVertices, idxs[i.val]'(by omega) < M.numVertices := fun i =>
      List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
    let f : Fin N.numVertices → Fin M.numVertices := fun i => ⟨idxs[i.val]'(by omega), hlt i⟩
    refine ⟨⟨f, fun a b hab =>
        List.pairwise_iff_getElem.mp hsorted a.val b.val (by omega) (by omega) hab,
      fun {u v} huv => ?_⟩⟩
    have h := hall u.val u.isLt v.val v.isLt
    have hadj : N.adjBool u.val v.val = true := (N.adjBool_eq_true_iff u v).mpr huv
    simp only [hadj, Bool.true_eq_false, false_or] at h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact (M.adjBool_eq_true_iff (f u) (f v)).mp h

private theorem isVerifier_orderedInducedSubgraphVerifier :
    IsVerifier encOrderedGraphPair Polynomial.X orderedInducedSubgraphVerifier
      OrderedGraphInducedSubgraph := by
  intro ⟨N, M⟩
  rw [mem_orderedGraphInducedSubgraph_iff]
  simp only [Polynomial.eval_X,
    orderedInducedSubgraphVerifier, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨f⟩
    let L := (encOrderedGraphPair (N, M)).length
    have hM_le : M.numVertices ≤ L :=
      le_trans M.numVertices_le_enc (length_le_encPair_right encOrderedGraph encOrderedGraph (N, M))
    let w : List Bool := (List.range L).map fun j =>
      (List.range N.numVertices).any fun i =>
        if hi : i < N.numVertices then decide ((f ⟨i, hi⟩).val = j) else false
    let idxs := (List.range M.numVertices).filter fun j => w.getD j false
    have hidxs : idxs = List.ofFn (fun i : Fin N.numVertices => (f i).val) := by
      apply list_eq_of_perm_of_pairwise_lt
      · dsimp only [idxs]
        refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
          (List.nodup_ofFn.mpr fun a b h => f.strictMono'.injective (Fin.ext h))).mpr fun j => ?_
        simp only [List.mem_filter, List.mem_range, List.mem_ofFn, w]
        constructor
        · rintro ⟨hj, hw⟩
          have hjL : j < L := lt_of_lt_of_le hj hM_le
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjL,
            Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range] at hw
          obtain ⟨i, hi, hfi⟩ := hw
          simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hfi
          exact ⟨⟨i, hi⟩, hfi⟩
        · rintro ⟨i, rfl⟩
          refine ⟨(f i).isLt, ?_⟩
          have hjL : (f.toFun i).val < L := lt_of_lt_of_le (f i).isLt hM_le
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjL,
            Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range]
          exact ⟨i.val, i.isLt, by simp [i.isLt]; rfl⟩
      · exact List.pairwise_lt_range.filter _
      · exact List.pairwise_ofFn.mpr fun a b hab => f.strictMono' hab
    refine ⟨w, by simp [w, L],
      by change idxs.length = N.numVertices; rw [hidxs, List.length_ofFn],
      fun u hu v hv => ?_⟩
    change N.adjBool u v = M.adjBool (idxs.getD u 0) (idxs.getD v 0)
    rw [hidxs, List.getD_eq_getElem _ _ (by simp [hu]),
      List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn, List.getElem_ofFn]
    exact Bool.eq_iff_iff.mpr
      ((N.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).trans
        (f.map_rel_iff'.symm.trans (M.adjBool_eq_true_iff _ _).symm))
  · rintro ⟨w, -, hlen, hall⟩
    let idxs := (List.range M.numVertices).filter fun j => w.getD j false
    have hlen' : idxs.length = N.numVertices := hlen
    have hsorted : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hlt : ∀ i : Fin N.numVertices, idxs[i.val]'(by omega) < M.numVertices := fun i =>
      List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
    let f : Fin N.numVertices → Fin M.numVertices := fun i => ⟨idxs[i.val]'(by omega), hlt i⟩
    refine ⟨⟨f, fun a b hab =>
        List.pairwise_iff_getElem.mp hsorted a.val b.val (by omega) (by omega) hab,
      fun {u v} => ?_⟩⟩
    have h := hall u.val u.isLt v.val v.isLt
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    rw [← M.adjBool_eq_true_iff (f u) (f v), ← N.adjBool_eq_true_iff u v, ← h]

private theorem verifier_all_pair
    {P : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ → Bool}
    (hP : ComputableInPolyTime P
      (encPair (encPair (encPair encOrderedGraphPair (encList encUnary)) encUnary) encUnary)
      encBool) :
    ComputableInPolyTime
      (fun q : (OrderedGraph × OrderedGraph) × List ℕ =>
        (List.range q.1.1.numVertices).all fun u =>
          (List.range q.1.1.numVertices).all fun v => P ((q, u), v))
      (encPair encOrderedGraphPair (encList encUnary)) encBool := by
  have hrv : ComputableInPolyTime
      (fun q : ((OrderedGraph × OrderedGraph) × List ℕ) × ℕ => List.range q.1.1.1.numVertices)
      (encPair (encPair encOrderedGraphPair (encList encUnary)) encUnary) (encList encUnary) :=
    range.comp (encOrderedGraph_numVertices_polyTime
      ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hallv : ComputableInPolyTime
      (fun q : ((OrderedGraph × OrderedGraph) × List ℕ) × ℕ =>
        (List.range q.1.1.1.numVertices).all fun v => P (q, v))
      (encPair (encPair encOrderedGraphPair (encList encUnary)) encUnary) encBool :=
    allWithInput hrv hP
  have hru : ComputableInPolyTime
      (fun q : (OrderedGraph × OrderedGraph) × List ℕ => List.range q.1.1.numVertices)
      (encPair encOrderedGraphPair (encList encUnary)) (encList encUnary) :=
    range.comp (encOrderedGraph_numVertices_polyTime ((fst _ _).comp (fst _ _)))
  exact allWithInput hru hallv

@[fun_prop]
private theorem computableInPolyTime_orderedSubgraphVerifier :
    ComputableInPolyTime orderedSubgraphVerifier
      (encPair encOrderedGraphPair encBits) encBool := by
  unfold orderedSubgraphVerifier
  have hidxs : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × List Bool =>
        (List.range p.1.2.numVertices).filter fun j => p.2.getD j false)
      (encPair encOrderedGraphPair encBits) (encList encUnary) := by
    have hr : ComputableInPolyTime
        (fun p : (OrderedGraph × OrderedGraph) × List Bool => List.range p.1.2.numVertices)
        (encPair encOrderedGraphPair encBits) (encList encUnary) := by fun_prop
    exact filterWithInput hr (bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false)
  have hlen : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × List Bool =>
        decide (((List.range p.1.2.numVertices).filter fun j => p.2.getD j false).length =
          p.1.1.numVertices))
      (encPair encOrderedGraphPair encBits) encBool :=
    (unary_beq ((length_list encUnary).comp hidxs)
      (encOrderedGraph_numVertices_polyTime ((fst _ _).comp (fst _ _)))).of_enc_eq
      fun _ => by simp [beq_eq_decide]
  have hpair : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × List Bool =>
        (p.1, (List.range p.1.2.numVertices).filter fun j => p.2.getD j false))
      (encPair encOrderedGraphPair encBits) (encPair encOrderedGraphPair (encList encUnary)) :=
    (fst _ _).prod hidxs
  have hcheck : ComputableInPolyTime
      (fun q : (OrderedGraph × OrderedGraph) × List ℕ =>
        (List.range q.1.1.numVertices).all fun u =>
          (List.range q.1.1.numVertices).all fun v =>
            !q.1.1.adjBool u v || q.1.2.adjBool (q.2.getD u 0) (q.2.getD v 0))
      (encPair encOrderedGraphPair (encList encUnary)) encBool := by
    have hinner : ComputableInPolyTime
        (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
          !r.1.1.1.1.adjBool r.1.2 r.2 ||
            r.1.1.1.2.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
        (encPair (encPair (encPair encOrderedGraphPair (encList encUnary)) encUnary) encUnary)
        encBool := by
      have ha : ComputableInPolyTime
          (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
            !r.1.1.1.1.adjBool r.1.2 r.2)
          (encPair (encPair (encPair encOrderedGraphPair (encList encUnary)) encUnary) encUnary)
          encBool := bool_not.comp (by fun_prop)
      have hb : ComputableInPolyTime
          (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
            r.1.1.1.2.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
          (encPair (encPair (encPair encOrderedGraphPair (encList encUnary)) encUnary) encUnary)
          encBool :=
        OrderedGraph.computableInPolyTime_adjBool_unary (by fun_prop) (by fun_prop) (by fun_prop)
      exact bool_or' ha hb
    exact verifier_all_pair hinner
  exact bool_and' hlen (hcheck.comp hpair)

@[fun_prop]
private theorem computableInPolyTime_orderedInducedSubgraphVerifier :
    ComputableInPolyTime orderedInducedSubgraphVerifier
      (encPair encOrderedGraphPair encBits) encBool := by
  unfold orderedInducedSubgraphVerifier
  have hidxs : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × List Bool =>
        (List.range p.1.2.numVertices).filter fun j => p.2.getD j false)
      (encPair encOrderedGraphPair encBits) (encList encUnary) := by
    have hr : ComputableInPolyTime
        (fun p : (OrderedGraph × OrderedGraph) × List Bool => List.range p.1.2.numVertices)
        (encPair encOrderedGraphPair encBits) (encList encUnary) := by fun_prop
    exact filterWithInput hr (bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false)
  have hlen : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × List Bool =>
        decide (((List.range p.1.2.numVertices).filter fun j => p.2.getD j false).length =
          p.1.1.numVertices))
      (encPair encOrderedGraphPair encBits) encBool :=
    (unary_beq ((length_list encUnary).comp hidxs)
      (encOrderedGraph_numVertices_polyTime ((fst _ _).comp (fst _ _)))).of_enc_eq
      fun _ => by simp [beq_eq_decide]
  have hpair : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × List Bool =>
        (p.1, (List.range p.1.2.numVertices).filter fun j => p.2.getD j false))
      (encPair encOrderedGraphPair encBits) (encPair encOrderedGraphPair (encList encUnary)) :=
    (fst _ _).prod hidxs
  have hcheck : ComputableInPolyTime
      (fun q : (OrderedGraph × OrderedGraph) × List ℕ =>
        (List.range q.1.1.numVertices).all fun u =>
          (List.range q.1.1.numVertices).all fun v =>
            q.1.1.adjBool u v == q.1.2.adjBool (q.2.getD u 0) (q.2.getD v 0))
      (encPair encOrderedGraphPair (encList encUnary)) encBool := by
    have hinner : ComputableInPolyTime
        (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
          r.1.1.1.1.adjBool r.1.2 r.2 ==
            r.1.1.1.2.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
        (encPair (encPair (encPair encOrderedGraphPair (encList encUnary)) encUnary) encUnary)
        encBool := by
      have ha : ComputableInPolyTime
          (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
            r.1.1.1.1.adjBool r.1.2 r.2)
          (encPair (encPair (encPair encOrderedGraphPair (encList encUnary)) encUnary) encUnary)
          encBool := by fun_prop
      have hb : ComputableInPolyTime
          (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
            r.1.1.1.2.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
          (encPair (encPair (encPair encOrderedGraphPair (encList encUnary)) encUnary) encUnary)
          encBool :=
        OrderedGraph.computableInPolyTime_adjBool_unary (by fun_prop) (by fun_prop) (by fun_prop)
      exact ha.beq hb
    exact verifier_all_pair hinner
  exact bool_and' hlen (hcheck.comp hpair)

/-- Verifier for `OrderedGraphHom`: decodes a function `Fin G.numVertices → Fin H.numVertices`
from unary blocks of length `H.numVertices` in `w` and checks monotonicity and edge
preservation. -/
@[expose]
def orderedHomVerifier (p : (OrderedGraph × OrderedGraph) × List Bool) : Bool :=
  let G := p.1.1
  let H := p.1.2
  let w := p.2
  let vals := (List.range G.numVertices).map fun i =>
    (List.range H.numVertices).countP fun c => w.getD (H.numVertices * i + c) false
  vals.all (fun v => decide (v < H.numVertices)) &&
    (List.range G.numVertices).all fun u =>
      (List.range G.numVertices).all fun v =>
        (!decide (u ≤ v) || decide (vals.getD u 0 ≤ vals.getD v 0)) &&
          (!G.adjBool u v || H.adjBool (vals.getD u 0) (vals.getD v 0))

private theorem isVerifier_orderedHomVerifier :
    IsVerifier encOrderedGraphPair (Polynomial.X ^ 2) orderedHomVerifier OrderedGraphHom := by
  intro ⟨G, H⟩
  rw [mem_orderedGraphHom_iff]
  simp only [Polynomial.eval_pow, Polynomial.eval_X,
    orderedHomVerifier, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  let L := (encOrderedGraphPair (G, H)).length
  have hGL : G.numVertices ≤ L :=
    le_trans G.numVertices_le_enc (length_le_encPair_left encOrderedGraph encOrderedGraph (G, H))
  have hHL : H.numVertices ≤ L :=
    le_trans H.numVertices_le_enc (length_le_encPair_right encOrderedGraph encOrderedGraph (G, H))
  constructor
  · rintro ⟨f⟩
    let w := unaryBlocks H.numVertices (L ^ 2) fun i =>
      if h : i < G.numVertices then (f ⟨i, h⟩).val else 0
    let vals := (List.range G.numVertices).map fun i =>
      (List.range H.numVertices).countP fun c => w.getD (H.numVertices * i + c) false
    have hvals : ∀ i : Fin G.numVertices, vals.getD i.val 0 = (f i).val := by
      intro i
      rw [List.getD_eq_getElem _ _ (by simp [vals, i.isLt])]
      simp only [vals, List.getElem_map, List.getElem_range]
      have hcount := countP_unaryBlocks (m := H.numVertices) (N := L ^ 2) (a := i.val)
        (f := fun k => if h : k < G.numVertices then (f ⟨k, h⟩).val else 0)
        (by simp only [i.isLt, ↓reduceDIte]; exact le_of_lt (f i).isLt)
        (calc H.numVertices * (i.val + 1) ≤ L * L := Nat.mul_le_mul hHL (by omega)
          _ = L ^ 2 := (sq L).symm)
      simpa [w, i.isLt] using hcount
    refine ⟨w, length_unaryBlocks _ _ _, ?_, fun u hu v hv => ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi' : i < G.numVertices := List.mem_range.mp hi
      have h := hvals ⟨i, hi'⟩
      rw [List.getD_eq_getElem _ _ (by simp [vals, hi'])] at h
      simp only [vals, List.getElem_map, List.getElem_range] at h
      rw [h]
      exact (f ⟨i, hi'⟩).isLt
    · rw [hvals ⟨u, hu⟩, hvals ⟨v, hv⟩]
      refine ⟨?_, ?_⟩
      · by_cases huv : u ≤ v
        · right; exact f.monotone' huv
        · left; exact decide_eq_false huv
      · by_cases hadj : G.adjBool u v = true
        · right
          exact (H.adjBool_eq_true_iff _ _).mpr
            (f.map_rel' ((G.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hadj))
        · left; exact Bool.eq_false_iff.mpr hadj
  · rintro ⟨w, -, hlt, hall⟩
    let vals := (List.range G.numVertices).map fun i =>
      (List.range H.numVertices).countP fun c => w.getD (H.numVertices * i + c) false
    have hval_lt : ∀ i : Fin G.numVertices, vals.getD i.val 0 < H.numVertices := by
      intro i
      rw [List.getD_eq_getElem _ _ (by simp [vals, i.isLt])]
      exact hlt _ (List.getElem_mem _)
    let f : Fin G.numVertices → Fin H.numVertices := fun i => ⟨vals.getD i.val 0, hval_lt i⟩
    refine ⟨⟨f, fun {u v} huv => ?_, fun u v huv => ?_⟩⟩
    · have h := (hall u.val u.isLt v.val v.isLt).2
      have hadj : G.adjBool u.val v.val = true := (G.adjBool_eq_true_iff u v).mpr huv
      simp only [hadj, Bool.true_eq_false, false_or] at h
      exact (H.adjBool_eq_true_iff (f u) (f v)).mp h
    · have h := (hall u.val u.isLt v.val v.isLt).1
      have hle : decide (u.val ≤ v.val) = true := decide_eq_true huv
      simp only [hle, Bool.true_eq_false, false_or] at h
      exact h

@[fun_prop]
private theorem computableInPolyTime_orderedHomVerifier :
    ComputableInPolyTime orderedHomVerifier (encPair encOrderedGraphPair encBits) encBool := by
  unfold orderedHomVerifier
  have hvals : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × List Bool =>
        (List.range p.1.1.numVertices).map fun i =>
          (List.range p.1.2.numVertices).countP fun c =>
            p.2.getD (p.1.2.numVertices * i + c) false)
      (encPair encOrderedGraphPair encBits) (encList encUnary) := by
    have hcount : ComputableInPolyTime
        (fun q : ((OrderedGraph × OrderedGraph) × List Bool) × ℕ =>
          (List.range q.1.1.2.numVertices).countP fun c =>
            q.1.2.getD (q.1.1.2.numVertices * q.2 + c) false)
        (encPair (encPair encOrderedGraphPair encBits) encUnary) encUnary :=
      countPWithInput (by fun_prop)
        (bitsGetDWithInput (by fun_prop) (by fun_prop) false)
    exact mapWithInput (by fun_prop) hcount
  have hpair : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × List Bool =>
        (p.1, (List.range p.1.1.numVertices).map fun i =>
          (List.range p.1.2.numVertices).countP fun c =>
            p.2.getD (p.1.2.numVertices * i + c) false))
      (encPair encOrderedGraphPair encBits) (encPair encOrderedGraphPair (encList encUnary)) :=
    (fst _ _).prod hvals
  have hcheck : ComputableInPolyTime
      (fun q : (OrderedGraph × OrderedGraph) × List ℕ =>
        q.2.all (fun v => decide (v < q.1.2.numVertices)) &&
          (List.range q.1.1.numVertices).all fun u =>
            (List.range q.1.1.numVertices).all fun v =>
              (!decide (u ≤ v) || decide (q.2.getD u 0 ≤ q.2.getD v 0)) &&
                (!q.1.1.adjBool u v || q.1.2.adjBool (q.2.getD u 0) (q.2.getD v 0)))
      (encPair encOrderedGraphPair (encList encUnary)) encBool := by
    have hlt : ComputableInPolyTime
        (fun q : (OrderedGraph × OrderedGraph) × List ℕ =>
          q.2.all fun v => decide (v < q.1.2.numVertices))
        (encPair encOrderedGraphPair (encList encUnary)) encBool :=
      allWithInput (snd _ _) (unary_lt' (snd _ _) (by fun_prop))
    have hinner : ComputableInPolyTime
        (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
          (!decide (r.1.2 ≤ r.2) || decide (r.1.1.2.getD r.1.2 0 ≤ r.1.1.2.getD r.2 0)) &&
            (!r.1.1.1.1.adjBool r.1.2 r.2 ||
              r.1.1.1.2.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0)))
        (encPair (encPair (encPair (encPair encOrderedGraph encOrderedGraph) (encList encUnary))
          encUnary) encUnary)
        encBool := by
      have h1 : ComputableInPolyTime
          (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ => !decide (r.1.2 ≤ r.2))
          (encPair (encPair (encPair (encPair encOrderedGraph encOrderedGraph) (encList encUnary))
            encUnary) encUnary)
          encBool :=
        bool_not.comp (unary_le' ((snd _ _).comp (fst _ _)) (snd _ _))
      have h2 : ComputableInPolyTime
          (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
            decide (r.1.1.2.getD r.1.2 0 ≤ r.1.1.2.getD r.2 0))
          (encPair (encPair (encPair (encPair encOrderedGraph encOrderedGraph) (encList encUnary))
            encUnary) encUnary)
          encBool :=
        unary_le' (by fun_prop) (by fun_prop)
      have h3 : ComputableInPolyTime
          (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
            !r.1.1.1.1.adjBool r.1.2 r.2)
          (encPair (encPair (encPair (encPair encOrderedGraph encOrderedGraph) (encList encUnary))
            encUnary) encUnary)
          encBool := bool_not.comp (by fun_prop)
      have h4 : ComputableInPolyTime
          (fun r : (((OrderedGraph × OrderedGraph) × List ℕ) × ℕ) × ℕ =>
            r.1.1.1.2.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
          (encPair (encPair (encPair (encPair encOrderedGraph encOrderedGraph) (encList encUnary))
            encUnary) encUnary)
          encBool :=
        OrderedGraph.computableInPolyTime_adjBool_unary (by fun_prop) (by fun_prop) (by fun_prop)
      exact bool_and' (bool_or' h1 h2) (bool_or' h3 h4)
    exact bool_and' hlt (verifier_all_pair hinner)
  exact hcheck.comp hpair

/-- `OrderedGraphSubgraph` is in `NP`. -/
theorem orderedGraphSubgraph_mem_NP : OrderedGraphSubgraph ∈ NP encOrderedGraphPair :=
  ⟨Polynomial.X, orderedSubgraphVerifier, computableInPolyTime_orderedSubgraphVerifier,
    isVerifier_orderedSubgraphVerifier⟩

/-- `OrderedGraphInducedSubgraph` is in `NP`. -/
theorem orderedGraphInducedSubgraph_mem_NP :
    OrderedGraphInducedSubgraph ∈ NP encOrderedGraphPair :=
  ⟨Polynomial.X, orderedInducedSubgraphVerifier,
    computableInPolyTime_orderedInducedSubgraphVerifier,
    isVerifier_orderedInducedSubgraphVerifier⟩

/-- `OrderedGraphHom` is in `NP`. -/
theorem orderedGraphHom_mem_NP : OrderedGraphHom ∈ NP encOrderedGraphPair :=
  ⟨Polynomial.X ^ 2, orderedHomVerifier, computableInPolyTime_orderedHomVerifier,
    isVerifier_orderedHomVerifier⟩

private theorem mem_NP_guard {α : Type} {enc : α ↪ List Bool} {A : Set α} {c : α → Bool}
    (hA : A ∈ NP enc) (hc : ComputableInPolyTime c enc encBool) :
    {a | c a = true ∧ a ∈ A} ∈ NP enc := by
  obtain ⟨p, V, hV, hIsV⟩ := hA
  exact ⟨p, fun x => c x.1 && V x, bool_and' (hc.comp (fst _ _)) hV, hIsV.guard⟩

/-- `MatchingSubgraph` is in `NP`. -/
theorem matchingSubgraph_mem_NP : MatchingSubgraph ∈ NP encOrderedGraphPair := by
  have hEq : MatchingSubgraph =
      {p : OrderedGraph × OrderedGraph |
        (p.1.isMatchingBool && p.2.isMatchingBool) = true ∧ p ∈ OrderedGraphSubgraph} := by
    ext p
    simp [mem_matchingSubgraph_iff, mem_orderedGraphSubgraph_iff,
      OrderedGraph.isMatchingBool_eq_true_iff, and_assoc]
  rw [hEq]
  exact mem_NP_guard orderedGraphSubgraph_mem_NP (by fun_prop)

/-- `MatchingInducedSubgraph` is in `NP`. -/
theorem matchingInducedSubgraph_mem_NP : MatchingInducedSubgraph ∈ NP encOrderedGraphPair := by
  have hEq : MatchingInducedSubgraph =
      {p : OrderedGraph × OrderedGraph |
        (p.1.isMatchingBool && p.2.isMatchingBool) = true ∧
          p ∈ OrderedGraphInducedSubgraph} := by
    ext p
    simp [mem_matchingInducedSubgraph_iff, mem_orderedGraphInducedSubgraph_iff,
      OrderedGraph.isMatchingBool_eq_true_iff, and_assoc]
  rw [hEq]
  exact mem_NP_guard orderedGraphInducedSubgraph_mem_NP (by fun_prop)

/-- `SeparatedMatchingSubgraph` is in `NP`. -/
theorem separatedMatchingSubgraph_mem_NP :
    SeparatedMatchingSubgraph ∈ NP encOrderedGraphPair := by
  have hEq : SeparatedMatchingSubgraph =
      {p : OrderedGraph × OrderedGraph |
        (p.1.isSeparatedBool && p.1.isMatchingBool &&
          p.2.isSeparatedBool && p.2.isMatchingBool) = true ∧ p ∈ OrderedGraphSubgraph} := by
    ext p
    simp only [mem_separatedMatchingSubgraph_iff, mem_orderedGraphSubgraph_iff,
      Set.mem_ofPred_eq, Bool.and_eq_true, OrderedGraph.isSeparatedBool_eq_true_iff,
      OrderedGraph.isMatchingBool_eq_true_iff, and_assoc]
  rw [hEq]
  exact mem_NP_guard orderedGraphSubgraph_mem_NP (by fun_prop)

/-- `SeparatedMatchingInducedSubgraph` is in `NP`. -/
theorem separatedMatchingInducedSubgraph_mem_NP :
    SeparatedMatchingInducedSubgraph ∈ NP encOrderedGraphPair := by
  have hEq : SeparatedMatchingInducedSubgraph =
      {p : OrderedGraph × OrderedGraph |
        (p.1.isSeparatedBool && p.1.isMatchingBool &&
          p.2.isSeparatedBool && p.2.isMatchingBool) = true ∧
          p ∈ OrderedGraphInducedSubgraph} := by
    ext p
    simp only [mem_separatedMatchingInducedSubgraph_iff, mem_orderedGraphInducedSubgraph_iff,
      Set.mem_ofPred_eq, Bool.and_eq_true, OrderedGraph.isSeparatedBool_eq_true_iff,
      OrderedGraph.isMatchingBool_eq_true_iff, and_assoc]
  rw [hEq]
  exact mem_NP_guard orderedGraphInducedSubgraph_mem_NP (by fun_prop)

/-- `MatchingHom` is in `NP`. -/
theorem matchingHom_mem_NP : MatchingHom ∈ NP encOrderedGraphPair := by
  have hEq : MatchingHom =
      {p : OrderedGraph × OrderedGraph |
        (p.1.isMatchingBool && p.2.isMatchingBool) = true ∧ p ∈ OrderedGraphHom} := by
    ext p
    simp [mem_matchingHom_iff, mem_orderedGraphHom_iff, OrderedGraph.isMatchingBool_eq_true_iff,
      and_assoc]
  rw [hEq]
  exact mem_NP_guard orderedGraphHom_mem_NP (by fun_prop)

/-! ### Section 3: Theorem 1 (`thm:matsub`) and Corollary 1 -/

/-- Fixed 1-edge separated ordered matching `K₂` (`0 — 1`). -/
@[expose]
def sepMatchingOneEdge : OrderedGraph := ⟨2, [(0, 1)]⟩

/-- `sepMatchingOneEdge` has 2 vertices. -/
@[simp]
theorem sepMatchingOneEdge_numVertices : sepMatchingOneEdge.numVertices = 2 := rfl

/-- Fixed 2-edge separated ordered matching (`0 — 2, 1 — 3`). -/
@[expose]
def sepMatchingTwoEdges : OrderedGraph := ⟨4, [(0, 2), (1, 3)]⟩

/-- The separated ordered matching on `2 * π.length` vertices associated to a permutation `π`,
with edges `(i, π.length + π[i])` for `i < π.length` (`main.tex:224-225`). -/
@[expose]
def permMatching (π : List ℕ) : OrderedGraph :=
  ⟨2 * π.length, (List.range π.length).map fun i => (i, π.length + π.getD i 0)⟩

/-- Section 3 reduction (`thm:matsub`) from `PermutationPatternMatching` to
`SeparatedMatchingSubgraph`. -/
@[expose]
def permPatternToSepMatching (x : PermPatternInstance) : OrderedGraph × OrderedGraph :=
  if !(isPermListBool x.pattern && isPermListBool x.text) then
    (sepMatchingTwoEdges, sepMatchingOneEdge)
  else if x.pattern.isEmpty then
    (sepMatchingOneEdge, sepMatchingOneEdge)
  else if x.text.isEmpty then
    (sepMatchingTwoEdges, sepMatchingOneEdge)
  else
    (permMatching x.pattern, permMatching x.text)

private theorem permMatching_adj_iff {π : List ℕ} (hπ : IsPermList π)
    (u v : Fin (permMatching π).numVertices) :
    (permMatching π).toSimpleGraph.Adj u v ↔
      (∃ i : Fin π.length, u.val = i.val ∧ v.val = π.length + π[i]) ∨
      (∃ i : Fin π.length, v.val = i.val ∧ u.val = π.length + π[i]) := by
  have hlt : ∀ i : Fin π.length, π[i] < π.length := fun i =>
    List.mem_range.mp (hπ.subset (List.getElem_mem i.isLt))
  rw [OrderedGraph.toSimpleGraph_adj]
  simp only [permMatching, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, ⟨i, hi, hu, hv⟩ | ⟨i, hi, hv, hu⟩⟩
    · left; refine ⟨⟨i, hi⟩, hu.symm, ?_⟩
      rw [← hv, List.getD_eq_getElem _ _ hi]; rfl
    · right; refine ⟨⟨i, hi⟩, hv.symm, ?_⟩
      rw [← hu, List.getD_eq_getElem _ _ hi]; rfl
  · rintro (⟨i, hu, hv⟩ | ⟨i, hv, hu⟩)
    · have hi' := hlt i
      refine ⟨by intro heq; have := congrArg Fin.val heq; omega,
        Or.inl ⟨i.val, i.isLt, hu.symm, by rw [hv, List.getD_eq_getElem _ _ i.isLt]; rfl⟩⟩
    · have hi' := hlt i
      refine ⟨by intro heq; have := congrArg Fin.val heq; omega,
        Or.inr ⟨i.val, i.isLt, hv.symm, by rw [hu, List.getD_eq_getElem _ _ i.isLt]; rfl⟩⟩

private theorem isOrderedMatching_permMatching {π : List ℕ} (hπ : IsPermList π) :
    IsOrderedMatching (permMatching π).toSimpleGraph := by
  have hlt : ∀ i : Fin π.length, π[i] < π.length := fun i =>
    List.mem_range.mp (hπ.subset (List.getElem_mem i.isLt))
  have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  intro u
  by_cases hu : u.val < π.length
  · let w : Fin (permMatching π).numVertices :=
      ⟨π.length + π[u.val], by
        have := hlt ⟨u.val, hu⟩; simp only [Fin.getElem_fin, permMatching] at this ⊢; omega⟩
    refine ⟨w, (permMatching_adj_iff hπ u w).mpr (Or.inl ⟨⟨u.val, hu⟩, rfl, rfl⟩), ?_⟩
    intro y hy
    rcases (permMatching_adj_iff hπ u y).mp hy with ⟨i, hi, hy'⟩ | ⟨i, _, hu'⟩
    · have hui : i = ⟨u.val, hu⟩ := Fin.ext hi.symm
      subst hui; exact Fin.ext hy'
    · have := hlt i; omega
  · have hsub : u.val - π.length < π.length := by
      have hu_lt := u.isLt; simp [permMatching] at hu_lt; omega
    have hmem : u.val - π.length ∈ π := hπ.symm.subset (List.mem_range.mpr hsub)
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    let w : Fin (permMatching π).numVertices := ⟨i, by simp [permMatching]; omega⟩
    refine ⟨w, (permMatching_adj_iff hπ u w).mpr
      (Or.inr ⟨⟨i, hi⟩, rfl, by simp only [Fin.getElem_fin]; omega⟩), ?_⟩
    intro y hy
    rcases (permMatching_adj_iff hπ u y).mp hy with ⟨j, hj, _⟩ | ⟨j, hy', hu'⟩
    · omega
    · have hval : π[j] = π[i] := by omega
      have hji : j.val = i := hnd.getElem_inj_iff.mp hval
      exact Fin.ext (hy'.trans hji)

private theorem isSeparated_permMatching {π : List ℕ} (hπ : IsPermList π) (hne : π ≠ []) :
    IsSeparated (permMatching π).toSimpleGraph := by
  have hpos : 0 < π.length := List.length_pos_iff.mpr hne
  refine ⟨⟨π.length - 1, by simp [permMatching]; omega⟩,
    ⟨⟨π.length, by simp [permMatching]; omega⟩, by simp [Fin.lt_def]; omega⟩, ?_⟩
  intro u v huv
  rcases (permMatching_adj_iff hπ u v).mp huv with ⟨i, hu, hv⟩ | ⟨i, hv, hu⟩
  · left; simp only [Fin.le_iff_val_le_val, Fin.lt_def]; omega
  · right; simp only [Fin.le_iff_val_le_val, Fin.lt_def]; omega

private theorem hasOrderedSubgraph_permMatching_iff {π τ : List ℕ}
    (hπ : IsPermList π) (hτ : IsPermList τ) :
    HasOrderedSubgraph (permMatching π).toSimpleGraph (permMatching τ).toSimpleGraph ↔
      PermContains π τ := by
  have hπ_lt : ∀ i : Fin π.length, π[i.val] < π.length := fun i =>
    List.mem_range.mp (hπ.subset (List.getElem_mem i.isLt))
  have hτ_lt : ∀ i : Fin τ.length, τ[i.val] < τ.length := fun i =>
    List.mem_range.mp (hτ.subset (List.getElem_mem i.isLt))
  constructor
  · rintro ⟨f⟩
    have h1 : ∀ i : Fin π.length,
        ∃ j : Fin τ.length,
          (f ⟨i.val, by simp [permMatching]; omega⟩).val = j.val ∧
          (f ⟨π.length + π[i], by have := hπ_lt i; simp [permMatching]; omega⟩).val =
            τ.length + τ[j] := by
      intro i
      have hadj : (permMatching π).toSimpleGraph.Adj
          ⟨i.val, by simp [permMatching]; omega⟩
          ⟨π.length + π[i], by have := hπ_lt i; simp [permMatching]; omega⟩ :=
        (permMatching_adj_iff hπ _ _).mpr (Or.inl ⟨i, rfl, rfl⟩)
      have hM := (permMatching_adj_iff hτ _ _).mp (f.map_rel' hadj)
      have hlt_f : (f ⟨i.val, by simp [permMatching]; omega⟩).val <
          (f ⟨π.length + π[i], by have := hπ_lt i; simp [permMatching]; omega⟩).val :=
        f.strictMono' (by simp [Fin.lt_def]; omega)
      rcases hM with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
      · exact ⟨j, hj1, hj2⟩
      · exfalso
        have := hτ_lt j
        simp only [Fin.getElem_fin] at hj2
        have hj1' : (f ⟨π.length + π[i], by have := hπ_lt i; simp [permMatching]; omega⟩).val =
            j.val := hj1
        have hj2' : (f ⟨i.val, by simp [permMatching]; omega⟩).val = τ.length + τ[j.val] := hj2
        omega
    let g : Fin π.length → Fin τ.length := fun i => (h1 i).choose
    have hg_eq : ∀ i : Fin π.length,
        (f ⟨i.val, by simp [permMatching]; omega⟩).val = (g i).val := fun i =>
      (h1 i).choose_spec.1
    have hg_right : ∀ i : Fin π.length,
        (f ⟨π.length + π[i], by have := hπ_lt i; simp [permMatching]; omega⟩).val =
          τ.length + τ[g i] := fun i => (h1 i).choose_spec.2
    refine ⟨g, fun a b hab => ?_, fun a b => ?_⟩
    · have hlt : (f ⟨a.val, by simp [permMatching]; omega⟩).val <
          (f ⟨b.val, by simp [permMatching]; omega⟩).val :=
        f.strictMono' (by exact hab)
      rw [hg_eq a, hg_eq b] at hlt
      exact hlt
    · have ha := hg_right a
      have hb := hg_right b
      have hord : (⟨π.length + π[a], by have := hπ_lt a; simp [permMatching]; omega⟩ :
          Fin (permMatching π).numVertices) <
          ⟨π.length + π[b], by have := hπ_lt b; simp [permMatching]; omega⟩ ↔
          (f ⟨π.length + π[a], by have := hπ_lt a; simp [permMatching]; omega⟩) <
          (f ⟨π.length + π[b], by have := hπ_lt b; simp [permMatching]; omega⟩) :=
        f.strictMono'.lt_iff_lt.symm
      simp only [Fin.lt_def] at hord
      rw [ha, hb] at hord
      simpa using hord
  · rintro ⟨g, hg_mono, hg_ord⟩
    have hπ_nd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
    have hinv : ∀ k : ℕ, k < π.length → ∃ i : Fin π.length, π[i] = k := by
      intro k hk
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hπ.symm.subset (List.mem_range.mpr hk))
      exact ⟨⟨i, hi⟩, heq⟩
    classical
    let inv : Fin π.length → Fin π.length := fun k => (hinv k.val k.isLt).choose
    have hinv_spec : ∀ k : Fin π.length, π[inv k] = k.val := fun k =>
      (hinv k.val k.isLt).choose_spec
    let f : Fin (permMatching π).numVertices → Fin (permMatching τ).numVertices := fun u =>
      if h : u.val < π.length then
        ⟨(g ⟨u.val, h⟩).val, by have := (g ⟨u.val, h⟩).isLt; simp [permMatching]; omega⟩
      else
        let k : Fin π.length :=
          ⟨u.val - π.length, by have hu_lt := u.isLt; simp [permMatching] at hu_lt; omega⟩
        ⟨τ.length + τ[g (inv k)], by have := hτ_lt (g (inv k)); simp [permMatching]; omega⟩
    have hf_mono : StrictMono f := by
      intro u v huv
      simp only [Fin.lt_def] at huv ⊢
      by_cases hu : u.val < π.length <;> by_cases hv : v.val < π.length
      · simp only [f, hu, hv, ↓reduceDIte]; exact hg_mono huv
      · simp only [f, hu, hv, ↓reduceDIte]
        have := (g ⟨u.val, hu⟩).isLt; omega
      · omega
      · simp only [f, hu, hv, ↓reduceDIte]
        have hu_lt : u.val - π.length < π.length := by
          have h := u.isLt; simp [permMatching] at h; omega
        have hv_lt : v.val - π.length < π.length := by
          have h := v.isLt; simp [permMatching] at h; omega
        have hk : (⟨u.val - π.length, hu_lt⟩ : Fin π.length) < ⟨v.val - π.length, hv_lt⟩ := by
          simp [Fin.lt_def]; omega
        have hlt_inv : π[inv ⟨u.val - π.length, hu_lt⟩] < π[inv ⟨v.val - π.length, hv_lt⟩] := by
          rw [hinv_spec, hinv_spec]; exact hk
        have := (hg_ord _ _).mp hlt_inv
        omega
    refine ⟨⟨f, hf_mono, fun {u v} huv => ?_⟩⟩
    rcases (permMatching_adj_iff hπ u v).mp huv with ⟨i, hu, hv⟩ | ⟨i, hv, hu⟩
    · refine (permMatching_adj_iff hτ (f u) (f v)).mpr (Or.inl ⟨g i, ?_, ?_⟩)
      · simp [f, hu, i.isLt]
      · have hnot : ¬(v.val < π.length) := by omega
        simp only [f, hnot, ↓reduceDIte]
        have hsub : v.val - π.length = π[i] := by omega
        have hv_lt : v.val - π.length < π.length := by
          have h := v.isLt; simp [permMatching] at h; omega
        have hinv_eq : inv ⟨v.val - π.length, hv_lt⟩ = i := by
          apply Fin.ext
          exact hπ_nd.getElem_inj_iff.mp ((hinv_spec _).trans hsub)
        exact congrArg (fun x : Fin π.length => τ.length + τ[g x]) hinv_eq
    · refine (permMatching_adj_iff hτ (f u) (f v)).mpr (Or.inr ⟨g i, ?_, ?_⟩)
      · simp [f, hv, i.isLt]
      · have hnot : ¬(u.val < π.length) := by omega
        simp only [f, hnot, ↓reduceDIte]
        have hsub : u.val - π.length = π[i] := by omega
        have hu_lt : u.val - π.length < π.length := by
          have h := u.isLt; simp [permMatching] at h; omega
        have hinv_eq : inv ⟨u.val - π.length, hu_lt⟩ = i := by
          apply Fin.ext
          exact hπ_nd.getElem_inj_iff.mp ((hinv_spec _).trans hsub)
        exact congrArg (fun x : Fin π.length => τ.length + τ[g x]) hinv_eq

private theorem isSeparated_sepMatchingOneEdge :
    IsSeparated sepMatchingOneEdge.toSimpleGraph := by
  refine ⟨⟨0, by decide⟩, ⟨⟨1, by decide⟩, by decide⟩, fun u v huv => ?_⟩
  rw [OrderedGraph.toSimpleGraph_adj] at huv
  fin_cases u <;> fin_cases v <;> simp_all [sepMatchingOneEdge]

/-- `sepMatchingOneEdge` is an ordered matching. -/
theorem isOrderedMatching_sepMatchingOneEdge :
    IsOrderedMatching sepMatchingOneEdge.toSimpleGraph := by
  intro v
  fin_cases v
  · refine ⟨⟨1, by decide⟩, by simp [OrderedGraph.toSimpleGraph_adj, sepMatchingOneEdge],
      fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [sepMatchingOneEdge]
  · refine ⟨⟨0, by decide⟩, by simp [OrderedGraph.toSimpleGraph_adj, sepMatchingOneEdge],
      fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [sepMatchingOneEdge]

private theorem isSeparated_sepMatchingTwoEdges :
    IsSeparated sepMatchingTwoEdges.toSimpleGraph := by
  refine ⟨⟨1, by decide⟩, ⟨⟨2, by decide⟩, by decide⟩, fun u v huv => ?_⟩
  rw [OrderedGraph.toSimpleGraph_adj] at huv
  fin_cases u <;> fin_cases v <;> simp_all [sepMatchingTwoEdges]

private theorem isOrderedMatching_sepMatchingTwoEdges :
    IsOrderedMatching sepMatchingTwoEdges.toSimpleGraph := by
  intro v
  fin_cases v
  · refine ⟨⟨2, by decide⟩,
      by dsimp only; rw [OrderedGraph.toSimpleGraph_adj]; decide, fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [sepMatchingTwoEdges]
  · refine ⟨⟨3, by decide⟩,
      by dsimp only; rw [OrderedGraph.toSimpleGraph_adj]; decide, fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [sepMatchingTwoEdges]
  · refine ⟨⟨0, by decide⟩,
      by dsimp only; rw [OrderedGraph.toSimpleGraph_adj]; decide, fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [sepMatchingTwoEdges]
  · refine ⟨⟨1, by decide⟩,
      by dsimp only; rw [OrderedGraph.toSimpleGraph_adj]; decide, fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [sepMatchingTwoEdges]

private theorem not_hasOrderedSubgraph_two_one :
    ¬HasOrderedSubgraph sepMatchingTwoEdges.toSimpleGraph sepMatchingOneEdge.toSimpleGraph := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective f f.strictMono'.injective
  simp only [Fintype.card_fin] at h
  simp [sepMatchingTwoEdges, sepMatchingOneEdge] at h

/-- Correctness of the Section 3 reduction `permPatternToSepMatching`. -/
theorem mem_separatedMatchingSubgraph_permPatternToSepMatching_iff (x : PermPatternInstance) :
    permPatternToSepMatching x ∈ SeparatedMatchingSubgraph ↔ x ∈ PermutationPatternMatching := by
  unfold permPatternToSepMatching
  by_cases hvalid : (isPermListBool x.pattern && isPermListBool x.text) = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ⟨hp, ht⟩ : IsPermList x.pattern ∧ IsPermList x.text := by
      simpa [isPermListBool_eq_true_iff] using hvalid
    by_cases hp0 : x.pattern.isEmpty = true
    · simp only [hp0, ↓reduceIte]
      have hnil : x.pattern = [] := List.isEmpty_iff.mp hp0
      have hlen0 : x.pattern.length = 0 := by simp [hnil]
      refine ⟨fun _ => ⟨hp, ht, ⟨fun i => (hlen0 ▸ i).elim0, fun a => (hlen0 ▸ a).elim0,
        fun a => (hlen0 ▸ a).elim0⟩⟩,
        fun _ => ⟨isSeparated_sepMatchingOneEdge, isOrderedMatching_sepMatchingOneEdge,
          isSeparated_sepMatchingOneEdge, isOrderedMatching_sepMatchingOneEdge,
          ⟨⟨_root_.id, fun _ _ h => h, fun h => h⟩⟩⟩⟩
    · simp only [hp0]
      have hpne : x.pattern ≠ [] := fun h => hp0 (by simp [h])
      by_cases ht0 : x.text.isEmpty = true
      · simp only [ht0, ↓reduceIte]
        have htnil : x.text = [] := List.isEmpty_iff.mp ht0
        refine ⟨fun h => absurd h.2.2.2.2 not_hasOrderedSubgraph_two_one,
          fun ⟨_, _, f, hf, _⟩ => ?_⟩
        have hcard := Fintype.card_le_of_injective f hf.injective
        have hpos : 0 < x.pattern.length := List.length_pos_iff.mpr hpne
        simp only [Fintype.card_fin] at hcard
        rw [htnil, List.length_nil] at hcard; omega
      · simp only [ht0]
        have htne : x.text ≠ [] := fun h => ht0 (by simp [h])
        rw [mem_separatedMatchingSubgraph_iff, mem_permutationPatternMatching_iff]
        exact ⟨fun h => ⟨hp, ht, (hasOrderedSubgraph_permMatching_iff hp ht).mp h.2.2.2.2⟩,
          fun h => ⟨isSeparated_permMatching hp hpne, isOrderedMatching_permMatching hp,
            isSeparated_permMatching ht htne, isOrderedMatching_permMatching ht,
            (hasOrderedSubgraph_permMatching_iff hp ht).mpr h.2.2⟩⟩
  · have hvf : (isPermListBool x.pattern && isPermListBool x.text) = false :=
      Bool.eq_false_iff.mpr hvalid
    simp only [hvf, Bool.not_false, ↓reduceIte]
    have hnot : ¬(IsPermList x.pattern ∧ IsPermList x.text) := by
      simpa [isPermListBool_eq_true_iff] using hvalid
    exact ⟨fun h => absurd h.2.2.2.2 not_hasOrderedSubgraph_two_one,
      fun h => absurd ⟨h.1, h.2.1⟩ hnot⟩

@[fun_prop]
private theorem computableInPolyTime_permMatching :
    ComputableInPolyTime permMatching (encList encNat) encOrderedGraph := by
  unfold permMatching
  have hnum : ComputableInPolyTime (fun π : List ℕ => 2 * π.length) (encList encNat) encUnary :=
    unary_mul' (const 2) (length_list encNat)
  have hedges : ComputableInPolyTime
      (fun π : List ℕ => (List.range π.length).map fun i => (i, π.length + π.getD i 0))
      (encList encNat) (encList (encPair encNat encNat)) := by
    have hmap : ComputableInPolyTime
        (fun q : List ℕ × ℕ => (q.2, q.1.length + q.1.getD q.2 0))
        (encPair (encList encNat) encUnary) (encPair encNat encNat) := by
      have h1 : ComputableInPolyTime (fun q : List ℕ × ℕ => q.2)
          (encPair (encList encNat) encUnary) encNat := unary_to_binary.comp (snd _ _)
      have h2 : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.length + q.1.getD q.2 0)
          (encPair (encList encNat) encUnary) encNat :=
        binary_add' (unary_to_binary.comp ((length_list encNat).comp (fst _ _)))
          (by fun_prop)
      exact h1.prod h2
    exact mapWithInput (range.comp (length_list encNat)) hmap
  exact encOrderedGraph_mk_polyTime hnum hedges

/-- `permPatternToSepMatching` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_permPatternToSepMatching :
    ComputableInPolyTime permPatternToSepMatching encPermPatternInstance encOrderedGraphPair := by
  unfold permPatternToSepMatching
  have hc1 : ComputableInPolyTime
      (fun x : PermPatternInstance => !(isPermListBool x.pattern && isPermListBool x.text))
      encPermPatternInstance encBool := by fun_prop
  have hc2 : ComputableInPolyTime (fun x : PermPatternInstance => x.pattern.isEmpty)
      encPermPatternInstance encBool := by fun_prop
  have hc3 : ComputableInPolyTime (fun x : PermPatternInstance => x.text.isEmpty)
      encPermPatternInstance encBool := by fun_prop
  have hmain : ComputableInPolyTime
      (fun x : PermPatternInstance => (permMatching x.pattern, permMatching x.text))
      encPermPatternInstance encOrderedGraphPair :=
    (computableInPolyTime_permMatching.comp (encPermPatternInstance_pattern_polyTime id')).prod
      (computableInPolyTime_permMatching.comp (encPermPatternInstance_text_polyTime id'))
  exact hc1.ite (const (sepMatchingTwoEdges, sepMatchingOneEdge))
    (hc2.ite (const (sepMatchingOneEdge, sepMatchingOneEdge))
      (hc3.ite (const (sepMatchingTwoEdges, sepMatchingOneEdge)) hmain))

/-- **Theorem 1 (`thm:matsub`, subgraph variant)**: Deciding whether a separated ordered matching
`N` is an ordered subgraph of a separated ordered matching `M` is `NP`-complete. -/
theorem separatedMatchingSubgraph_npComplete :
    NPComplete encOrderedGraphPair SeparatedMatchingSubgraph :=
  ⟨separatedMatchingSubgraph_mem_NP,
    permutationPatternMatching_npHard.trans
      ⟨permPatternToSepMatching, computableInPolyTime_permPatternToSepMatching,
        fun x => (mem_separatedMatchingSubgraph_permPatternToSepMatching_iff x).symm⟩⟩

/-- **Theorem 1 (`thm:matsub`, induced subgraph variant)**: Deciding whether a separated ordered
matching `N` is an induced ordered subgraph of a separated ordered matching `M` is
`NP`-complete. -/
theorem separatedMatchingInducedSubgraph_npComplete :
    NPComplete encOrderedGraphPair SeparatedMatchingInducedSubgraph := by
  have hEq : SeparatedMatchingInducedSubgraph = SeparatedMatchingSubgraph := by
    ext ⟨N, M⟩
    rw [mem_separatedMatchingInducedSubgraph_iff, mem_separatedMatchingSubgraph_iff]
    exact and_congr_right fun _ => and_congr_right fun hN =>
      and_congr_right fun _ => and_congr_right fun hM =>
        (hasOrderedSubgraph_iff_hasOrderedInducedSubgraph_of_isOrderedMatching hN hM).symm
  rw [hEq]
  exact separatedMatchingSubgraph_npComplete

/-- **Corollary 1 (`SUB_<^M`, subgraph variant)**: `MatchingSubgraph` is `NP`-complete. -/
theorem matchingSubgraph_npComplete : NPComplete encOrderedGraphPair MatchingSubgraph := by
  refine ⟨matchingSubgraph_mem_NP, separatedMatchingSubgraph_npComplete.2.trans ?_⟩
  refine ⟨fun p => if p.1.isSeparatedBool && p.2.isSeparatedBool then p
      else (sepMatchingTwoEdges, sepMatchingOneEdge),
    (bool_and' (OrderedGraph.computableInPolyTime_isSeparatedBool.comp (fst _ _))
      (OrderedGraph.computableInPolyTime_isSeparatedBool.comp (snd _ _))).ite id'
      (const (sepMatchingTwoEdges, sepMatchingOneEdge)), ?_⟩
  intro ⟨N, M⟩
  by_cases hsep : (N.isSeparatedBool && M.isSeparatedBool) = true
  · simp only [hsep, ↓reduceIte]
    simp only [Bool.and_eq_true, OrderedGraph.isSeparatedBool_eq_true_iff] at hsep
    simp [mem_separatedMatchingSubgraph_iff, mem_matchingSubgraph_iff, hsep.1, hsep.2]
  · simp only [hsep]
    simp only [Bool.and_eq_true, OrderedGraph.isSeparatedBool_eq_true_iff, not_and] at hsep
    rw [mem_separatedMatchingSubgraph_iff, mem_matchingSubgraph_iff]
    exact ⟨fun ⟨h1, _, h2, _, _⟩ => absurd h2 (hsep h1),
      fun ⟨_, _, h⟩ => absurd h not_hasOrderedSubgraph_two_one⟩

/-- **Corollary 1 (`SUB_<^M`, induced subgraph variant)**: `MatchingInducedSubgraph` is
`NP`-complete. -/
theorem matchingInducedSubgraph_npComplete :
    NPComplete encOrderedGraphPair MatchingInducedSubgraph := by
  have hEq : MatchingInducedSubgraph = MatchingSubgraph := by
    ext ⟨N, M⟩
    rw [mem_matchingInducedSubgraph_iff, mem_matchingSubgraph_iff]
    exact and_congr_right fun hN => and_congr_right fun hM =>
      (hasOrderedSubgraph_iff_hasOrderedInducedSubgraph_of_isOrderedMatching hN hM).symm
  rw [hEq]
  exact matchingSubgraph_npComplete

/-- **Corollary 1 (`SUB_<`, subgraph variant)**: `OrderedGraphSubgraph` is `NP`-complete. -/
theorem orderedGraphSubgraph_npComplete :
    NPComplete encOrderedGraphPair OrderedGraphSubgraph := by
  refine ⟨orderedGraphSubgraph_mem_NP, matchingSubgraph_npComplete.2.trans ?_⟩
  refine ⟨fun p => if p.1.isMatchingBool && p.2.isMatchingBool then p
      else (sepMatchingTwoEdges, sepMatchingOneEdge),
    (bool_and' (OrderedGraph.computableInPolyTime_isMatchingBool.comp (fst _ _))
      (OrderedGraph.computableInPolyTime_isMatchingBool.comp (snd _ _))).ite id'
      (const (sepMatchingTwoEdges, sepMatchingOneEdge)), ?_⟩
  intro ⟨N, M⟩
  by_cases hm : (N.isMatchingBool && M.isMatchingBool) = true
  · simp only [hm, ↓reduceIte]
    simp only [Bool.and_eq_true, OrderedGraph.isMatchingBool_eq_true_iff] at hm
    simp [mem_matchingSubgraph_iff, mem_orderedGraphSubgraph_iff, hm.1, hm.2]
  · simp only [hm]
    simp only [Bool.and_eq_true, OrderedGraph.isMatchingBool_eq_true_iff, not_and] at hm
    rw [mem_matchingSubgraph_iff, mem_orderedGraphSubgraph_iff]
    exact ⟨fun ⟨h1, h2, _⟩ => absurd h2 (hm h1),
      fun h => absurd h not_hasOrderedSubgraph_two_one⟩

/-- **Corollary 1 (`SUB_<`, induced subgraph variant)**: `OrderedGraphInducedSubgraph` is
`NP`-complete. -/
theorem orderedGraphInducedSubgraph_npComplete :
    NPComplete encOrderedGraphPair OrderedGraphInducedSubgraph := by
  refine ⟨orderedGraphInducedSubgraph_mem_NP, matchingInducedSubgraph_npComplete.2.trans ?_⟩
  refine ⟨fun p => if p.1.isMatchingBool && p.2.isMatchingBool then p
      else (sepMatchingTwoEdges, sepMatchingOneEdge),
    (bool_and' (OrderedGraph.computableInPolyTime_isMatchingBool.comp (fst _ _))
      (OrderedGraph.computableInPolyTime_isMatchingBool.comp (snd _ _))).ite id'
      (const (sepMatchingTwoEdges, sepMatchingOneEdge)), ?_⟩
  intro ⟨N, M⟩
  by_cases hm : (N.isMatchingBool && M.isMatchingBool) = true
  · simp only [hm, ↓reduceIte]
    simp only [Bool.and_eq_true, OrderedGraph.isMatchingBool_eq_true_iff] at hm
    simp [mem_matchingInducedSubgraph_iff, mem_orderedGraphInducedSubgraph_iff, hm.1, hm.2]
  · simp only [hm]
    simp only [Bool.and_eq_true, OrderedGraph.isMatchingBool_eq_true_iff, not_and] at hm
    rw [mem_matchingInducedSubgraph_iff, mem_orderedGraphInducedSubgraph_iff]
    exact ⟨fun ⟨h1, h2, _⟩ => absurd h2 (hm h1),
      fun ⟨h⟩ => absurd ⟨h.toSubgraphEmb⟩ not_hasOrderedSubgraph_two_one⟩

end Papers.arxiv_2511_23093
