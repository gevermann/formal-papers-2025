module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2509_11602.NPHardnessUpper

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Computing `ĉ(T)` (Theorem 1)

This module formalizes **Theorem 1** (`main.tex:136-138`): deciding whether a nonempty string `T`
over `ℕ` admits an internal collage system of size at most `k` (`ĉ(T) ≤ k`) is NP-hard.

We establish an unconditional polynomial-time many-one reduction `vertexCoverToSmallestICS` from
`Cslib.Complexity.VertexCover` (whose NP-hardness is upstream in
`CslibFrontier.Computability.Complexity.Problems.VertexCover.VertexCover_npHard`) to
`SmallestICSDecision`, using the Poljak 2-subdivision digram-gadget construction proved in
`NPHardnessLower.lean` and `NPHardnessPoljak.lean`.

## Main definitions

* `Papers.arxiv_2509_11602.SmallestICSDecision`: decision version of computing `ĉ(T)`,
  `{ (T, k) | T ≠ [] ∧ smallestICSSize T ≤ k }`.
* `Papers.arxiv_2509_11602.canonicalEdges`: canonical deduplicated undirected edge list of a
  `Cslib.Complexity.Graph`.
* `Papers.arxiv_2509_11602.vertexCoverToSmallestICS`: polynomial-time many-one reduction from
  `VertexCover` to `SmallestICSDecision`.

## Main results

* `Papers.arxiv_2509_11602.vertexCoverToSmallestICS_mem_iff`: correctness of the reduction.
* `Papers.arxiv_2509_11602.computableInPolyTime_vertexCoverToSmallestICS`: polynomial-time
  computability of the reduction.
* `Papers.arxiv_2509_11602.theo_ics_np_hard`: Theorem 1 (`NPHard` of `SmallestICSDecision`).
-/

public section

namespace Papers.arxiv_2509_11602

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Decision problem for computing the smallest internal collage system size `ĉ(T)`
(`main.tex:136-138`): given a nonempty string `T` over `ℕ` and a threshold `k`, decide whether
`ĉ(T) ≤ k`. -/
@[expose]
def SmallestICSDecision : Set (List ℕ × ℕ) :=
  { p | p.1 ≠ [] ∧ smallestICSSize p.1 ≤ p.2 }

/-- Canonical deduplicated list of undirected edges `(u, v)` (`u < v`) of `G` between declared
vertices. -/
@[expose]
def canonicalEdges (G : Graph) : List (ℕ × ℕ) :=
  G.distinctVertices.flatMap fun u =>
    (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u, v)

/-- Deduplicated list of declared vertices of `G` incident to at least one edge. -/
@[expose]
def activeVertices (G : Graph) : List ℕ :=
  G.distinctVertices.filter fun v => G.distinctVertices.any fun w => G.adjBool v w

/-- Single-pass construction of the Poljak 2-subdivision gadget string for an edge list `E`. -/
@[expose]
def poljakString (E : List (ℕ × ℕ)) : List ℕ :=
  E.zipIdx.flatMap fun p =>
    let u := p.1.1
    let v := p.1.2
    let j := p.2
    [4 * u, 4 * u + 1, 4 * j + 2, 4 * (3 * j) + 3,
     4 * u + 1, 4 * j + 2, 4 * v, 4 * (3 * j + 1) + 3,
     4 * j + 2, 4 * v, 4 * v + 1, 4 * (3 * j + 2) + 3]

/-- Polynomial-time many-one reduction from `Cslib.Complexity.VertexCover` to
`SmallestICSDecision`. -/
@[expose]
def vertexCoverToSmallestICS (x : VertexCoverInstance) : List ℕ × ℕ :=
  let G := x.graph
  let k := x.k
  let V := G.distinctVertices
  let E := canonicalEdges G
  let m := E.length
  let a := (activeVertices G).length
  if decide (V.length < k) then
    ([0, 1], 1)
  else if decide (m = 0) then
    ([0], 1)
  else
    (poljakString E, 14 * m + 2 * a - 1 + k)

section Correctness

private theorem poljakString_eq_gadgetString (E : List (ℕ × ℕ)) :
    poljakString E = gadgetString (poljakGadgets E) := by
  have hgen : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
      (l.zipIdx off).flatMap (fun p =>
        [4 * p.1.1, 4 * p.1.1 + 1, 4 * p.2 + 2, 4 * (3 * p.2) + 3,
         4 * p.1.1 + 1, 4 * p.2 + 2, 4 * p.1.2, 4 * (3 * p.2 + 1) + 3,
         4 * p.2 + 2, 4 * p.1.2, 4 * p.1.2 + 1, 4 * (3 * p.2 + 2) + 3]) =
      (((l.zipIdx off).flatMap fun p =>
          [(4 * p.1.1, 4 * p.1.1 + 1, 4 * p.2 + 2),
           (4 * p.1.1 + 1, 4 * p.2 + 2, 4 * p.1.2),
           (4 * p.2 + 2, 4 * p.1.2, 4 * p.1.2 + 1)]).zipIdx (3 * off)).flatMap
        fun q => [q.1.1, q.1.2.1, q.1.2.2, 4 * q.2 + 3] := by
    intro l
    induction l with
    | nil => intro off; simp
    | cons e tl ih =>
      intro off
      simp only [List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      have hrec := ih (off + 1)
      have h2 : 3 * off + 1 + 1 = 3 * off + 2 := by omega
      have h3 : 3 * off + 1 + 1 + 1 = 3 * (off + 1) := by omega
      rw [h3, h2, hrec]
  exact hgen E 0

private theorem mem_canonicalEdges_iff {G : Graph} {u v : ℕ} :
    (u, v) ∈ canonicalEdges G ↔
      u ∈ G.vertices ∧ v ∈ G.vertices ∧ u < v ∧ G.toSimpleGraph.Adj u v := by
  simp only [canonicalEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Graph.mem_distinctVertices, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hlt, hadj⟩, rfl, rfl⟩
    exact ⟨ha, hb, hlt, hadj⟩
  · rintro ⟨hu, hv, hlt, hadj⟩
    exact ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl, rfl⟩

private theorem activeVertices_card_eq (G : Graph) :
    (activeVertices G).length =
      ((canonicalEdges G).flatMap fun e => [e.1, e.2]).toFinset.card := by
  have hnd : (activeVertices G).Nodup := G.nodup_distinctVertices.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp only [activeVertices, List.mem_toFinset, List.mem_filter, List.any_eq_true,
    Graph.mem_distinctVertices, Graph.adjBool_eq_true_iff, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hv, w, hw, hadj⟩
    have hne : v ≠ w := G.toSimpleGraph.ne_of_adj hadj
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨(v, w), mem_canonicalEdges_iff.mpr ⟨hv, hw, hlt, hadj⟩, Or.inl rfl⟩
    · exact ⟨(w, v), mem_canonicalEdges_iff.mpr ⟨hw, hv, hlt, hadj.symm⟩, Or.inr rfl⟩
  · rintro ⟨⟨a, b⟩, he, rfl | rfl⟩
    · obtain ⟨ha, hb, _, hadj⟩ := mem_canonicalEdges_iff.mp he
      exact ⟨ha, b, hb, hadj⟩
    · obtain ⟨ha, hb, _, hadj⟩ := mem_canonicalEdges_iff.mp he
      exact ⟨hb, a, ha, hadj.symm⟩

private theorem smallestICSSize_singleton_zero : smallestICSSize ([0] : List ℕ) ≤ 1 := by
  let G : CollageSystem ℕ :=
    { size := 1
      rule := fun _ => .atomic 0
      start := ⟨0, by omega⟩
      acyclic := fun _ => trivial
      trunc_valid := fun _ => trivial }
  have hD : G.Derives [0] := (G.derives_iff [0]).mpr (G.expand_atomic (x := G.start) rfl)
  have hint : G.IsInternal := (G.isInternal_iff).mpr fun x => by
    have hx : x = G.start := Fin.ext (by have := x.2; dsimp [G] at this ⊢; omega)
    subst hx
    exact .refl
  exact smallestICSSize_le hD hint

private theorem numTypeC_cast {α : Type*} {T₁ T₂ : List α} (h : T₁ = T₂) {F : List (List α)}
    (S : ValidReferenceStructure T₁ F) : (h ▸ S).numTypeC = S.numTypeC := by
  subst h; rfl

private theorem two_le_smallestICSSize_zero_one : 2 ≤ smallestICSSize ([0, 1] : List ℕ) := by
  have hne : ([0, 1] : List ℕ) ≠ [] := by decide
  rw [smallestICSSize_eq_min_factorization_cost hne]
  have hcard : ([0, 1] : List ℕ).toFinset.card = 2 := by decide
  obtain ⟨G₀, _, hD₀, hint₀⟩ := exists_internal_smallest hne
  obtain ⟨S₀, _⟩ := validRefStructure_of_ics hD₀ hint₀
  refine le_csInf ⟨_, G₀.icsFactorization, S₀, rfl⟩ ?_
  rintro m ⟨F, S, rfl⟩
  have hFne : F ≠ [] := ((isFactorization_iff _ F).mp S.isFac).2.1
  have hFpos : 1 ≤ F.length := List.length_pos_of_ne_nil hFne
  rw [hcard]; omega

/-- Correctness of the polynomial-time reduction `vertexCoverToSmallestICS`. -/
theorem vertexCoverToSmallestICS_mem_iff (x : VertexCoverInstance) :
    vertexCoverToSmallestICS x ∈ SmallestICSDecision ↔ x ∈ VertexCover := by
  rcases x with ⟨G, k⟩
  rw [mem_VertexCover_iff_exists_card_le_mk]
  simp only [vertexCoverToSmallestICS, SmallestICSDecision, Set.mem_ofPred_eq,
    Graph.length_distinctVertices]
  by_cases hk : G.vertices.toFinset.card < k
  · simp only [hk, decide_true, ↓reduceIte]
    have hge2 := two_le_smallestICSSize_zero_one
    constructor
    · intro ⟨_, hle⟩; omega
    · intro ⟨hle, _⟩; omega
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hk_le : k ≤ G.vertices.toFinset.card := by omega
    by_cases hm : (canonicalEdges G).length = 0
    · simp only [hm, decide_true, ↓reduceIte]
      have hE_nil : canonicalEdges G = [] := List.eq_nil_of_length_eq_zero hm
      constructor
      · intro _
        refine ⟨hk_le, ∅, by simp, fun u hu v hv hadj => ?_, by simp⟩
        have hne : u ≠ v := G.toSimpleGraph.ne_of_adj hadj
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have hmem := mem_canonicalEdges_iff.mpr ⟨hu, hv, hlt, hadj⟩
          rw [hE_nil] at hmem; simp at hmem
        · have hmem := mem_canonicalEdges_iff.mpr ⟨hv, hu, hlt, hadj.symm⟩
          rw [hE_nil] at hmem; simp at hmem
      · intro _
        exact ⟨by decide, smallestICSSize_singleton_zero⟩
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      set E := canonicalEdges G
      have hE_ne : E ≠ [] := fun h => hm (by simp [E, h])
      have hm_pos : 1 ≤ E.length := List.length_pos_of_ne_nil hE_ne
      have hT_eq : poljakString E = gadgetString (poljakGadgets E) := poljakString_eq_gadgetString E
      have hT_ne : poljakString E ≠ [] := by
        rw [hT_eq]; intro h
        have hlen := congrArg List.length h
        simp only [length_gadgetString, length_poljakGadgets, List.length_nil] at hlen; omega
      have hcard :
          (poljakString E).toFinset.card = 4 * E.length + 2 * (activeVertices G).length := by
        rw [hT_eq, poljak_toFinset_card E, activeVertices_card_eq G]
      have hgood : GoodGadgets (poljakGadgets E) := goodGadgets_poljakGadgets hE_ne
      constructor
      · rintro ⟨_, hics⟩
        rw [smallestICSSize_eq_min_factorization_cost hT_ne] at hics
        obtain ⟨G₀, _, hD₀, hint₀⟩ := exists_internal_smallest hT_ne
        obtain ⟨S₀, _⟩ := validRefStructure_of_ics hD₀ hint₀
        obtain ⟨m_opt, ⟨F, S, rfl⟩, hm_eq⟩ :
            ∃ m_opt ∈ { m : ℕ | ∃ F, ∃ S : ValidReferenceStructure (poljakString E) F,
              m = F.length + S.numTypeC + (poljakString E).toFinset.card - 1 },
            m_opt = sInf { m : ℕ | ∃ F, ∃ S : ValidReferenceStructure (poljakString E) F,
              m = F.length + S.numTypeC + (poljakString E).toFinset.card - 1 } :=
          ⟨_, Nat.sInf_mem ⟨_, G₀.icsFactorization, S₀, rfl⟩, rfl⟩
        rw [← hm_eq] at hics
        let S' : ValidReferenceStructure (gadgetString (poljakGadgets E)) F := hT_eq ▸ S
        have hnumC_eq : S'.numTypeC = S.numTypeC := numTypeC_cast hT_eq S
        obtain ⟨D, hD_low⟩ := gadget_refStructure_lower hgood S'
        obtain ⟨C, hC_sub, hC_cov, hC_card⟩ := poljak_vertexCover_of_digrams E D
        have hgs_len : (poljakGadgets E).length = 3 * E.length := length_poljakGadgets E
        rw [hnumC_eq] at hD_low
        refine ⟨hk_le, C, ?_, ?_, ?_⟩
        · intro w hw
          obtain ⟨⟨u, v⟩, he, rfl | rfl⟩ := hC_sub w hw
          · exact (mem_canonicalEdges_iff.mp he).1
          · exact (mem_canonicalEdges_iff.mp he).2.1
        · intro u hu v hv hadj
          have hne : u ≠ v := G.toSimpleGraph.ne_of_adj hadj
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact hC_cov (u, v) (mem_canonicalEdges_iff.mpr ⟨hu, hv, hlt, hadj⟩)
          · exact (hC_cov (v, u) (mem_canonicalEdges_iff.mpr ⟨hv, hu, hlt, hadj.symm⟩)).symm
        · rw [hcard] at hics; omega
      · rintro ⟨_, C, _, hC_cov, hC_le⟩
        have hE_cov : ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C := by
          intro ⟨u, v⟩ he
          obtain ⟨hu, hv, _, hadj⟩ := mem_canonicalEdges_iff.mp he
          exact hC_cov u hu v hv hadj
        obtain ⟨F, R, hnumC, hF_le⟩ := poljak_upper_of_vertexCover hE_ne hE_cov
        let R' : ValidReferenceStructure (poljakString E) F := hT_eq.symm ▸ R
        have hnumC' : R'.numTypeC = 0 := by rw [numTypeC_cast hT_eq.symm R, hnumC]
        refine ⟨hT_ne, ?_⟩
        rw [smallestICSSize_eq_min_factorization_cost hT_ne]
        have hle := Nat.sInf_le
          (s := { m : ℕ | ∃ F, ∃ S : ValidReferenceStructure (poljakString E) F,
            m = F.length + S.numTypeC + (poljakString E).toFinset.card - 1 }) ⟨F, R', rfl⟩
        omega

end Correctness

section PolyTime

private theorem computableInPolyTime_canonicalEdges :
    ComputableInPolyTime canonicalEdges encGraph (encList (encPair encNat encNat)) := by
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (p.1.distinctVertices.filter fun v => decide (p.2 < v) && p.1.adjBool p.2 v).map
          fun v => (p.2, v))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
    have hflt : ComputableInPolyTime
        (fun p : Graph × ℕ =>
          p.1.distinctVertices.filter fun v => decide (p.2 < v) && p.1.adjBool p.2 v)
        (encPair encGraph encNat) (encList encNat) := by
      refine filterWithInput (by fun_prop) ?_
      have hlt : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
          (encPair (encPair encGraph encNat) encNat) encBool :=
        binary_lt' (by fun_prop) (by fun_prop)
      have hadj : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => q.1.1.adjBool q.1.2 q.2)
          (encPair (encPair encGraph encNat) encNat) encBool :=
        Graph.computableInPolyTime_adjBool
      fun_prop
    exact mapWith (encP := encNat) (f := fun q : ℕ × ℕ => (q.1, q.2))
      (by fun_prop) (by fun_prop) hflt
  exact flatMapWithInput Graph.computableInPolyTime_distinctVertices hinner

private theorem computableInPolyTime_activeVertices :
    ComputableInPolyTime activeVertices encGraph (encList encNat) := by
  refine filterWithInput Graph.computableInPolyTime_distinctVertices ?_
  exact anyWithInput (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
    Graph.computableInPolyTime_adjBool

private theorem computableInPolyTime_mulConst (c : ℕ) :
    ComputableInPolyTime (fun n : ℕ => c * n) encNat encNat :=
  binary_mul.comp ((const (α := ℕ) (encIn := encNat) (encOut := encNat) c).prod (by fun_prop))

private theorem computableInPolyTime_addConst (c : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n + c) encNat encNat :=
  binary_add' (by fun_prop) (const c)

private theorem computableInPolyTime_poljakString :
    ComputableInPolyTime poljakString (encList (encPair encNat encNat)) (encList encNat) := by
  have hzip : ComputableInPolyTime
      (fun E : List (ℕ × ℕ) => E.zipIdx)
      (encList (encPair encNat encNat)) (encList (encPair (encPair encNat encNat) encUnary)) :=
    zipIdx (encPair encNat encNat)
  let blockFn : ((ℕ × ℕ) × ℕ) → List ℕ := fun p =>
    [4 * p.1.1, 4 * p.1.1 + 1, 4 * p.2 + 2, 4 * (3 * p.2) + 3,
     4 * p.1.1 + 1, 4 * p.2 + 2, 4 * p.1.2, 4 * (3 * p.2 + 1) + 3,
     4 * p.2 + 2, 4 * p.1.2, 4 * p.1.2 + 1, 4 * (3 * p.2 + 2) + 3]
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encNat encNat) encUnary) encNat := by fun_prop
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encNat encNat) encUnary) encNat := by fun_prop
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  have h4u : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 4 * p.1.1)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_mulConst 4).comp hu
  have h4u1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 4 * p.1.1 + 1)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_addConst 1).comp h4u
  have h4v : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 4 * p.1.2)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_mulConst 4).comp hv
  have h4v1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 4 * p.1.2 + 1)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_addConst 1).comp h4v
  have h4j2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 4 * p.2 + 2)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_addConst 2).comp ((computableInPolyTime_mulConst 4).comp hj)
  have h3j : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 3 * p.2)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_mulConst 3).comp hj
  have hs0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 4 * (3 * p.2) + 3)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_addConst 3).comp ((computableInPolyTime_mulConst 4).comp h3j)
  have hs1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 4 * (3 * p.2 + 1) + 3)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_addConst 3).comp
      ((computableInPolyTime_mulConst 4).comp ((computableInPolyTime_addConst 1).comp h3j))
  have hs2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 4 * (3 * p.2 + 2) + 3)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    (computableInPolyTime_addConst 3).comp
      ((computableInPolyTime_mulConst 4).comp ((computableInPolyTime_addConst 2).comp h3j))
  have hblk : ComputableInPolyTime blockFn
      (encPair (encPair encNat encNat) encUnary) (encList encNat) := by
    let idxFn : ((ℕ × ℕ) × ℕ) → Fin 12 → ℕ := fun p i =>
      match i.1 with
      | 0 => 4 * p.1.1
      | 1 => 4 * p.1.1 + 1
      | 2 => 4 * p.2 + 2
      | 3 => 4 * (3 * p.2) + 3
      | 4 => 4 * p.1.1 + 1
      | 5 => 4 * p.2 + 2
      | 6 => 4 * p.1.2
      | 7 => 4 * (3 * p.2 + 1) + 3
      | 8 => 4 * p.2 + 2
      | 9 => 4 * p.1.2
      | 10 => 4 * p.1.2 + 1
      | _ => 4 * (3 * p.2 + 2) + 3
    have heq : blockFn = fun p => (List.finRange 12).map (idxFn p) := funext fun p => rfl
    rw [heq]
    refine mapConst (List.finRange 12) fun i _ => ?_
    fin_cases i <;> assumption
  have hflat : ComputableInPolyTime
      (fun E : List (ℕ × ℕ) => E.zipIdx.flatMap blockFn)
      (encList (encPair encNat encNat)) (encList encNat) :=
    flatMapWith (encP := encNat) (f := fun q : ℕ × ((ℕ × ℕ) × ℕ) => blockFn q.2)
      (par := fun _ => 0) (hf := hblk.comp (by fun_prop)) (hpar := const 0) (hlist := hzip)
  exact hflat

/-- Polynomial-time computability of the reduction `vertexCoverToSmallestICS`. -/
theorem computableInPolyTime_vertexCoverToSmallestICS :
    ComputableInPolyTime vertexCoverToSmallestICS encVertexCoverInstance
      (encPair (encList encNat) encNat) := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph := by fun_prop
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := by fun_prop
  have hVlen : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encNat :=
    length_list_binary' (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hE : ComputableInPolyTime (fun x : VertexCoverInstance => canonicalEdges x.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    computableInPolyTime_canonicalEdges.comp hG
  have hm : ComputableInPolyTime (fun x : VertexCoverInstance => (canonicalEdges x.graph).length)
      encVertexCoverInstance encNat :=
    length_list_binary' hE
  have ha : ComputableInPolyTime (fun x : VertexCoverInstance => (activeVertices x.graph).length)
      encVertexCoverInstance encNat :=
    length_list_binary' (computableInPolyTime_activeVertices.comp hG)
  have hcond1 : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide (x.graph.distinctVertices.length < x.k))
      encVertexCoverInstance encBool :=
    binary_lt' hVlen hk
  have hcond2 : ComputableInPolyTime
      (fun x : VertexCoverInstance => decide ((canonicalEdges x.graph).length = 0))
      encVertexCoverInstance encBool :=
    hm.decide_eq' (const 0)
  have hstr : ComputableInPolyTime
      (fun x : VertexCoverInstance => poljakString (canonicalEdges x.graph))
      encVertexCoverInstance (encList encNat) :=
    computableInPolyTime_poljakString.comp hE
  have hthresh : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        14 * (canonicalEdges x.graph).length + 2 * (activeVertices x.graph).length - 1 + x.k)
      encVertexCoverInstance encNat :=
    binary_add'
      (binary_sub'
        (binary_add'
          ((computableInPolyTime_mulConst 14).comp hm)
          ((computableInPolyTime_mulConst 2).comp ha))
        (const 1))
      hk
  exact ite' hcond1 (const ([0, 1], 1)) (ite' hcond2 (const ([0], 1)) (hstr.prod hthresh))

end PolyTime

/-- **Theorem 1** (`main.tex:136-138`): Computing the smallest internal collage system size
`ĉ(T)` (formulated as the decision problem `SmallestICSDecision`) is NP-hard. -/
theorem theo_ics_np_hard :
    NPHard (encPair (encList encNat) encNat) SmallestICSDecision :=
  VertexCover_npHard.trans
    (polyTimeReducible_iff_manyOneReducibleBy.mpr
      ⟨vertexCoverToSmallestICS, computableInPolyTime_vertexCoverToSmallestICS,
        fun x => (vertexCoverToSmallestICS_mem_iff x).symm⟩)

end Papers.arxiv_2509_11602
