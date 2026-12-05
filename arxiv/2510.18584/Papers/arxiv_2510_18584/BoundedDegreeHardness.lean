module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2510_18584.BoundedDegreeIso

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Theorem 4: NP-Completeness of Weighted Treedepth on Graphs of Maximum Degree 10

This module proves polynomial-time computability of `vc3ToWtd10` and `NP` membership for
`WeightedTreedepthMaxDegPolyBounded Δ c`, establishing **Theorem 4** (`thm:td-degree`,
`main.tex:712-716`): Weighted Treedepth is NP-complete on graphs of maximum degree at most 10
(even with linear/polynomial vertex weights). It also proves a concrete non-degenerate joint
non-vacuity witness on `K_4`.

## Main results

* `Papers.arxiv_2510_18584.WeightedTreedepthMaxDegPolyBounded.mem_NP`: NP membership with
  polynomial weight bound.
* `Papers.arxiv_2510_18584.computableInPolyTime_vc3ToWtd10`: polynomial-time computability.
* `Papers.arxiv_2510_18584.WeightedTreedepthMaxDeg10_npHard`,
  `Papers.arxiv_2510_18584.WeightedTreedepthMaxDeg10_npComplete`,
  `Papers.arxiv_2510_18584.WeightedTreedepthMaxDegPolyBounded10_npComplete`,
  `Papers.arxiv_2510_18584.theorem_td_degree`: **Theorem 4** (`main.tex:712-716`).
* `Papers.arxiv_2510_18584.section3_concrete_nonvacuity_witness`: concrete witness on `K_4`.

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### NP membership for polynomially weighted bounded-degree Treedepth -/

/-- Executable check that all declared vertex weights are bounded by `|V(G)|^c`. -/
def polyWeightsBool (c : ℕ) (x : WeightedGraphInstance) : Bool :=
  x.graph.distinctVertices.all fun v =>
    decide (colorOf x.graph x.weights v ≤ x.graph.distinctVertices.length ^ c)

theorem polyWeightsBool_eq_true_iff (c : ℕ) (x : WeightedGraphInstance) :
    polyWeightsBool c x = true ↔
      ∀ v ∈ x.graph.vertices,
        colorOf x.graph x.weights v ≤ x.graph.vertices.toFinset.card ^ c := by
  have hlen : x.graph.distinctVertices.length = x.graph.vertices.toFinset.card := by
    rw [← List.toFinset_card_of_nodup x.graph.nodup_distinctVertices]
    congr 1
    ext v
    simp [Graph.mem_distinctVertices]
  simp only [polyWeightsBool, List.all_eq_true, decide_eq_true_eq, Graph.mem_distinctVertices, hlen]

private theorem computableInPolyTime_binary_pow_const (c : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ c) encNat encNat := by
  induction c with
  | zero => exact const 1
  | succ c ih => exact binary_mul' ih id'

theorem computableInPolyTime_polyWeightsBool (c : ℕ) :
    ComputableInPolyTime (polyWeightsBool c) encWeightedGraphInstance encBool := by
  unfold polyWeightsBool
  have hG : ComputableInPolyTime (fun x : WeightedGraphInstance => x.graph)
      encWeightedGraphInstance encGraph := encWeightedGraphInstance_graph_polyTime id'
  have hW : ComputableInPolyTime (fun x : WeightedGraphInstance => x.weights)
      encWeightedGraphInstance (encList encNat) := encWeightedGraphInstance_weights_polyTime id'
  have hV : ComputableInPolyTime (fun x : WeightedGraphInstance => x.graph.distinctVertices)
      encWeightedGraphInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  refine allWithInput hV ?_
  have hx := fst encWeightedGraphInstance encNat
  have hv := snd encWeightedGraphInstance encNat
  have hcol := computableInPolyTime_colorOf_comp (hG.comp hx) (hW.comp hx) hv
  have hpow : ComputableInPolyTime
      (fun p : WeightedGraphInstance × ℕ => p.1.graph.distinctVertices.length ^ c)
      (encPair encWeightedGraphInstance encNat) encNat :=
    (computableInPolyTime_binary_pow_const c).comp
      (unary_to_binary.comp ((length encNat).comp (hV.comp hx)))
  exact binary_le' hcol hpow

/-- `WeightedTreedepthMaxDegPolyBounded Δ c` belongs to `NP`. -/
theorem WeightedTreedepthMaxDegPolyBounded.mem_NP (Δ c : ℕ) :
    WeightedTreedepthMaxDegPolyBounded Δ c ∈ NP encWeightedGraphInstance := by
  refine ⟨Polynomial.X ^ 2,
    fun p => WeightedTreedepth.verifier p && polyWeightsBool c p.1 && maxDegreeLeBool Δ p.1.graph,
    bool_and' (bool_and' WeightedTreedepth.computableInPolyTime_verifier
      ((computableInPolyTime_polyWeightsBool c).comp (fst encWeightedGraphInstance encBits)))
      ((computableInPolyTime_maxDegreeLeBool Δ).comp
        (encWeightedGraphInstance_graph_polyTime (fst encWeightedGraphInstance encBits))),
    fun x => ?_⟩
  have hv := WeightedTreedepth.isVerifier x
  change x ∈ WeightedTreedepth ↔
    ∃ w : List Bool, w.length = (Polynomial.X ^ 2).eval (encWeightedGraphInstance x).length ∧
      WeightedTreedepth.verifier (x, w) = true at hv
  rw [mem_WeightedTreedepthMaxDegPolyBounded_iff, mem_WeightedTreedepthPolyBounded_iff]
  simp only [Bool.and_eq_true, polyWeightsBool_eq_true_iff, maxDegreeLeBool_eq_true_iff]
  constructor
  · rintro ⟨⟨hx, hpw⟩, hdeg⟩
    obtain ⟨w, hw, hvw⟩ := hv.mp hx
    exact ⟨w, hw, ⟨hvw, hpw⟩, hdeg⟩
  · rintro ⟨w, hw, ⟨hvw, hpw⟩, hdeg⟩
    exact ⟨⟨hv.mpr ⟨w, hw, hvw⟩, hpw⟩, hdeg⟩


private theorem computableInPolyTime_nextPow2 :
    ComputableInPolyTime nextPow2 encUnary (encPair encUnary encUnary) := by
  set encB := encPair encUnary encUnary
  set encStep := encPair (encPair encUnary encB) encUnary
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × ℕ =>
        if p.1.2.2 < p.1.1 then (p.1.2.1 + 1, p.1.2.2 + p.1.2.2) else p.1.2)
      encStep encB := by
    have hn := (fst encUnary encB).comp (fst (encPair encUnary encB) encUnary)
    have hacc := (snd encUnary encB).comp (fst (encPair encUnary encB) encUnary)
    have hd := (fst encUnary encUnary).comp hacc
    have hp := (snd encUnary encUnary).comp hacc
    exact ((unary_lt' hp hn).ite' ((unary_add' hd (const 1)).prod (unary_add' hp hp))
      hacc).of_enc_eq fun p => by simp [encB]
  have hpoly : PolyBounded (fun n : ℕ => (encUnary n).length) (fun n => 2 * n + 4) := by
    refine PolyBounded.of_forall_le 4 1 fun n => ?_
    simp only [encUnary_apply, List.length_replicate, pow_one]
    omega
  refine (foldlWith_of_bounded_growth (par := fun n => n) (list := List.range)
    (init := fun _ => (0, 1))
    (step := fun n acc _ => if acc.2 < n then (acc.1 + 1, acc.2 + acc.2) else acc)
    id' range (const (0, 1)) hstep hpoly ?_).of_enc_eq fun _ => rfl
  intro n acc _ _
  split_ifs with hlt
  · simp only [encB, length_encPair, encUnary_apply, List.length_replicate]; omega
  · exact Nat.le_add_right _ _

private theorem computableInPolyTime_pow2Cap :
    ComputableInPolyTime (fun p : ℕ × ℕ => pow2Cap p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  set encP := encPair encUnary encUnary
  set encStep := encPair (encPair encUnary encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.1.2 + q.1.2 ≤ q.1.1 then q.1.2 + q.1.2 else q.1.1)
      encStep encUnary := by
    have hN := (fst encUnary encUnary).comp (fst encP encUnary)
    have hp := (snd encUnary encUnary).comp (fst encP encUnary)
    exact ((unary_le' (unary_add' hp hp) hN).ite' (unary_add' hp hp) hN).of_enc_eq fun q => by simp
  have hpoly : PolyBounded (fun p : ℕ × ℕ => (encP p).length) (fun p => p.1 + 2) := by
    refine PolyBounded.of_forall_le 2 1 fun p => ?_
    have h1 : (encUnary p.1).length ≤ (encP p).length := by enc_len [encP]
    simp only [encUnary_apply, List.length_replicate, pow_one] at h1 ⊢
    omega
  refine (foldlWith_of_bounded_growth (par := Prod.fst) (list := fun p => List.range p.2)
    (init := fun _ => 1)
    (step := fun N acc _ => if acc + acc ≤ N then acc + acc else N)
    (fst encUnary encUnary) (range.comp (snd encUnary encUnary)) (const 1) hstep hpoly ?_).of_enc_eq
    fun _ => rfl
  intro p acc _ _
  split_ifs with hle
  · simp only [encUnary_apply, List.length_replicate]; omega
  · simp only [encUnary_apply, List.length_replicate]; omega

private theorem computableInPolyTime_degMidCopyEdges :
    ComputableInPolyTime degMidCopyEdges encUnary (encList (encPair encNat encNat)) := by
  set encE := encPair encNat encNat
  set encP := encPair encUnary encUnary
  set encQ := encPair encP encP
  have hN := (fst encUnary encUnary).comp (fst encP encP)
  have hv := (snd encUnary encUnary).comp (fst encP encP)
  have hp1 := (fst encUnary encUnary).comp (snd encP encP)
  have hp2 := (snd encUnary encUnary).comp (snd encP encP)
  have hedge : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.2.1 * q.1.1 + q.1.2, q.2.2 * q.1.1 + q.1.2)) encQ encE :=
    (unary_to_binary.comp (unary_add' (unary_mul' hp1 hN) hv)).prod
    (unary_to_binary.comp (unary_add' (unary_mul' hp2 hN) hv))
  exact ((flatten encE).comp (mapWithInput range
    (mapWithInput (const ([(0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4)] : List (ℕ × ℕ)))
      hedge))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_degLeafAttachEdges :
    ComputableInPolyTime degLeafAttachEdges encUnary (encList (encPair encNat encNat)) := by
  set encE := encPair encNat encNat
  set encP := encPair encUnary encUnary
  set encT := encPair encUnary encP
  set encQ := encPair encP encT
  have hN := (fst encUnary encUnary).comp (fst encP encT)
  have hv := (snd encUnary encUnary).comp (fst encP encT)
  have hp1 := (fst encUnary encP).comp (snd encP encT)
  have hp21 := (fst encUnary encUnary).comp ((snd encUnary encP).comp (snd encP encT))
  have hp22 := (snd encUnary encUnary).comp ((snd encUnary encP).comp (snd encP encT))
  have hedge : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) =>
        (q.2.1 * q.1.1 + q.1.2, q.2.2.1 * q.1.1 - q.2.2.2 + q.1.2)) encQ encE :=
    (unary_to_binary.comp (unary_add' (unary_mul' hp1 hN) hv)).prod
    (unary_to_binary.comp (unary_add' (unary_sub' (unary_mul' hp21 hN) hp22) hv))
  exact ((flatten encE).comp (mapWithInput range
    (mapWithInput
      (const ([(0, (6, 1)), (1, (8, 2)), (2, (6, 1)), (3, (8, 2)), (4, (10, 3))] :
        List (ℕ × (ℕ × ℕ)))) hedge))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_degTreeEdges (j : ℕ) :
    ComputableInPolyTime (degTreeEdges j) encUnary (encList (encPair encNat encNat)) := by
  set encE := encPair encNat encNat
  set encP := encPair encUnary encUnary
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encUnary := fst encUnary encUnary
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encUnary := snd encUnary encUnary
  have hB : ComputableInPolyTime (fun p : ℕ × ℕ => 5 * p.1 + j * (2 * p.1 - 1)) encP encUnary :=
    unary_add' (unary_mul' (const 5) hN)
      (unary_mul' (const j) (unary_sub' (unary_mul' (const 2) hN) (const 1)))
  have he1 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (5 * p.1 + j * (2 * p.1 - 1) + p.2,
        5 * p.1 + j * (2 * p.1 - 1) + 2 * p.2 + 1)) encP encE :=
    (unary_to_binary.comp (unary_add' hB hi)).prod
    (unary_to_binary.comp (unary_add' (unary_add' hB (unary_mul' (const 2) hi)) (const 1)))
  have he2 : ComputableInPolyTime
      (fun p : ℕ × ℕ => (5 * p.1 + j * (2 * p.1 - 1) + p.2,
        5 * p.1 + j * (2 * p.1 - 1) + 2 * p.2 + 2)) encP encE :=
    (unary_to_binary.comp (unary_add' hB hi)).prod
    (unary_to_binary.comp (unary_add' (unary_add' hB (unary_mul' (const 2) hi)) (const 2)))
  have hrg : ComputableInPolyTime (fun N : ℕ => List.range (N - 1)) encUnary (encList encUnary) :=
    range.comp (unary_sub' id' (const 1))
  have hp1 : ComputableInPolyTime
      (fun N : ℕ => (List.range (N - 1)).map fun i =>
        (5 * N + j * (2 * N - 1) + i, 5 * N + j * (2 * N - 1) + 2 * i + 1))
      encUnary (encList encE) := mapWithInput hrg he1
  have hp2 : ComputableInPolyTime
      (fun N : ℕ => (List.range (N - 1)).map fun i =>
        (5 * N + j * (2 * N - 1) + i, 5 * N + j * (2 * N - 1) + 2 * i + 2))
      encUnary (encList encE) := mapWithInput hrg he2
  exact ((listAppend encE).comp (hp1.prod hp2)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_degCopyEdges :
    ComputableInPolyTime (fun p : Graph × ℕ => degCopyEdges p.1 p.2)
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
  set encE := encPair encNat encNat
  set encP := encPair encGraph encUnary
  have hG := fst encGraph encUnary
  have hN := snd encGraph encUnary
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn := (length encNat).comp hV
  refine ((flatten encE).comp (mapWithInput (range.comp hn) ?_)).of_enc_eq fun _ => rfl
  set encQ := encPair encP encUnary
  have hpQ := fst encP encUnary
  have huQ := snd encP encUnary
  have hGQ := hG.comp hpQ
  have hVQ := hV.comp hpQ
  have hnQ := hn.comp hpQ
  have hflt : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        (List.range q.1.1.distinctVertices.length).filter fun v =>
          decide (q.2 < v) &&
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.2 0) (q.1.1.distinctVertices.getD v 0))
      encQ (encList encUnary) := by
    refine filterWithInput (range.comp hnQ) ?_
    have hqR := fst encQ encUnary
    have hvR := snd encQ encUnary
    have huR := huQ.comp hqR
    have hGR := hGQ.comp hqR
    have hVR := hVQ.comp hqR
    have hvu := (listGetD (encA := encNat) 0).comp (hVR.prod huR)
    have hvv := (listGetD (encA := encNat) 0).comp (hVR.prod hvR)
    exact bool_and' (unary_lt' huR hvR) (Graph.computableInPolyTime_adjBool_comp hGR hvu hvv)
  refine (flatten encE).comp (mapWithInput hflt ?_)
  set encR := encPair encQ encUnary
  have hqR := fst encQ encUnary
  have hvR := snd encQ encUnary
  have huR := huQ.comp hqR
  have hNR := (hN.comp hpQ).comp hqR
  refine mapWithInput (encA := encPair encUnary encUnary)
    (const (encOut := encList (encPair encUnary encUnary))
      ([(0, 0), (1, 1), (0, 1), (1, 0)] : List (ℕ × ℕ))) ?_
  have hrS := fst encR (encPair encUnary encUnary)
  have hpS := snd encR (encPair encUnary encUnary)
  have hp1 := (fst encUnary encUnary).comp hpS
  have hp2 := (snd encUnary encUnary).comp hpS
  exact (unary_to_binary.comp (unary_add' (unary_mul' hp1 (hNR.comp hrS)) (huR.comp hrS))).prod
    (unary_to_binary.comp (unary_add' (unary_mul' hp2 (hNR.comp hrS)) (hvR.comp hrS)))

private theorem computableInPolyTime_degTreeWeights :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => degTreeWeights p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat) (encList encNat) := by
  set encDN := encPair encUnary encUnary
  set encP := encPair encDN encNat
  have hd := (fst encUnary encUnary).comp (fst encDN encNat)
  have hN := (snd encUnary encUnary).comp (fst encDN encNat)
  have hβ := snd encDN encNat
  refine ((flatten encNat).comp
    (mapWithInput (range.comp (unary_add' hd (const 1))) ?_)).of_enc_eq fun _ => rfl
  set encQ := encPair encP encUnary
  have hpQ := fst encP encUnary
  have hlQ := snd encP encUnary
  have hcnt := computableInPolyTime_pow2Cap.comp ((hN.comp hpQ).prod hlQ)
  have hval := binary_add' (hβ.comp hpQ) (binary_mul' (const 3) (unary_to_binary.comp hlQ))
  exact replicate hcnt hval

/-- `vc3ToWtd10` is computable in polynomial time under `encVertexCoverInstance` and
`encWeightedGraphInstance`. -/
theorem computableInPolyTime_vc3ToWtd10 :
    ComputableInPolyTime vc3ToWtd10 encVertexCoverInstance encWeightedGraphInstance := by
  set encE := encPair encNat encNat
  set encLE := encList encE
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph := encVertexCoverInstance_graph_polyTime id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := encVertexCoverInstance_k_polyTime id'
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn := (length encNat).comp hV
  have hdeg := (computableInPolyTime_maxDegreeLeBool 3).comp hG
  have hzero : ComputableInPolyTime (fun x : VertexCoverInstance => hasZeroVCBool x.graph)
      encVertexCoverInstance encBool := by
    refine (allWithInput hV
      (allWithInput (hV.comp (fst encVertexCoverInstance encNat)) ?_)).of_enc_eq fun _ => rfl
    have hx := (fst encVertexCoverInstance encNat).comp
      (fst (encPair encVertexCoverInstance encNat) encNat)
    have hu := (snd encVertexCoverInstance encNat).comp
      (fst (encPair encVertexCoverInstance encNat) encNat)
    have hv := snd (encPair encVertexCoverInstance encNat) encNat
    exact bool_not.comp (Graph.computableInPolyTime_adjBool_comp (hG.comp hx) hu hv)
  have hone : ComputableInPolyTime (fun x : VertexCoverInstance => hasOneVCBool x.graph)
      encVertexCoverInstance encBool := by
    refine (anyWithInput hV (allWithInput (hV.comp (fst encVertexCoverInstance encNat))
      (allWithInput (hV.comp ((fst encVertexCoverInstance encNat).comp
        (fst (encPair encVertexCoverInstance encNat) encNat))) ?_))).of_enc_eq fun _ => rfl
    set enc1 := encPair encVertexCoverInstance encNat
    set enc2 := encPair enc1 encNat
    have h2 := fst enc2 encNat
    have hv := snd enc2 encNat
    have h1 := (fst enc1 encNat).comp h2
    have hu := (snd enc1 encNat).comp h2
    have hx := (fst encVertexCoverInstance encNat).comp h1
    have hc := (snd encVertexCoverInstance encNat).comp h1
    exact bool_or'
      (bool_or' (bool_not.comp (Graph.computableInPolyTime_adjBool_comp (hG.comp hx) hu hv))
        (ComputableInPolyTime.beq hu hc))
      (ComputableInPolyTime.beq hv hc)
  have hbuild : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        let p := nextPow2 x.graph.distinctVertices.length
        buildDegGadget x.graph x.k p.1 p.2)
      encVertexCoverInstance encWeightedGraphInstance := by
    have hp := computableInPolyTime_nextPow2.comp hn
    have hd := (fst encUnary encUnary).comp hp
    have hN := (snd encUnary encUnary).comp hp
    have hNbin := unary_to_binary.comp hN
    have hβ : ComputableInPolyTime
        (fun x : VertexCoverInstance =>
          3 * (nextPow2 x.graph.distinctVertices.length).2 + x.k + 3)
        encVertexCoverInstance encNat :=
      binary_add' (binary_add' (binary_mul' (const 3) hNbin) hk) (const 3)
    have hα : ComputableInPolyTime
        (fun x : VertexCoverInstance =>
          let p := nextPow2 x.graph.distinctVertices.length
          ((List.range (p.1 + 1)).map fun l => (3 * p.2 + x.k + 3) + 3 * l).sum)
        encVertexCoverInstance encNat := by
      refine binary_sum.comp (mapWithInput (range.comp (unary_add' hd (const 1))) ?_)
      have hx := fst encVertexCoverInstance encUnary
      have hl := snd encVertexCoverInstance encUnary
      exact binary_add' (hβ.comp hx) (binary_mul' (const 3) (unary_to_binary.comp hl))
    have hk' : ComputableInPolyTime
        (fun x : VertexCoverInstance =>
          let p := nextPow2 x.graph.distinctVertices.length
          3 * p.2 + x.k +
            ((List.range (p.1 + 1)).map fun l => (3 * p.2 + x.k + 3) + 3 * l).sum + 2)
        encVertexCoverInstance encNat :=
      binary_add' (binary_add' (binary_add' (binary_mul' (const 3) hNbin) hk) hα) (const 2)
    have hverts : ComputableInPolyTime
        (fun x : VertexCoverInstance =>
          List.range (11 * (nextPow2 x.graph.distinctVertices.length).2 - 3))
        encVertexCoverInstance (encList encNat) := by
      have hrg : ComputableInPolyTime
          (fun x : VertexCoverInstance =>
            List.range (11 * (nextPow2 x.graph.distinctVertices.length).2 - 3))
          encVertexCoverInstance (encList encUnary) :=
        range.comp (unary_sub' (unary_mul' (const 11) hN) (const 3))
      exact ((map unary_to_binary).comp hrg).of_enc_eq fun _ => by simp
    have he1 := computableInPolyTime_degCopyEdges.comp (hG.prod hN)
    have he2 := computableInPolyTime_degMidCopyEdges.comp hN
    have he3 := computableInPolyTime_degLeafAttachEdges.comp hN
    have he4 := (computableInPolyTime_degTreeEdges 0).comp hN
    have he5 := (computableInPolyTime_degTreeEdges 1).comp hN
    have he6 := (computableInPolyTime_degTreeEdges 2).comp hN
    have appE := fun {f g : VertexCoverInstance → List (ℕ × ℕ)}
      (hf : ComputableInPolyTime f encVertexCoverInstance encLE)
      (hg : ComputableInPolyTime g encVertexCoverInstance encLE) =>
      (listAppend encE).comp (hf.prod hg)
    have hedges := appE (appE (appE (appE (appE he1 he2) he3) he4) he5) he6
    have htw := computableInPolyTime_degTreeWeights.comp (hp.prod hβ)
    have hw1 : ComputableInPolyTime
        (fun x : VertexCoverInstance =>
          List.replicate (2 * (nextPow2 x.graph.distinctVertices.length).2) 2)
        encVertexCoverInstance (encList encNat) :=
      replicate (encA := encNat) (unary_mul' (const 2) hN) (const 2)
    have hw2 : ComputableInPolyTime
        (fun x : VertexCoverInstance =>
          List.replicate (3 * (nextPow2 x.graph.distinctVertices.length).2) 1)
        encVertexCoverInstance (encList encNat) :=
      replicate (encA := encNat) (unary_mul' (const 3) hN) (const 1)
    have appN := fun {f g : VertexCoverInstance → List ℕ}
      (hf : ComputableInPolyTime f encVertexCoverInstance (encList encNat))
      (hg : ComputableInPolyTime g encVertexCoverInstance (encList encNat)) =>
      (listAppend encNat).comp (hf.prod hg)
    have hweights := appN (appN (appN (appN hw1 hw2) htw) htw) htw
    exact encWeightedGraphInstance_mk_polyTime (encGraph_mk_polyTime hverts hedges) hweights hk'
  have hnbin := unary_to_binary.comp hn
  exact ((bool_not.comp hdeg).ite' (const degNoInst)
    ((ComputableInPolyTime.beq hk (const 0)).ite'
      (hzero.ite' (const degYesInst) (const degNoInst))
      ((ComputableInPolyTime.beq hk (const 1)).ite'
        (hone.ite' (const degYesInst) (const degNoInst))
        ((binary_le' hnbin (binary_add' hk (const 1))).ite'
          ((binary_le' hk hnbin).ite' (const degYesInst) (const degNoInst))
          hbuild)))).of_enc_eq fun _ => rfl

/-! ### Theorem 4 (`thm:td-degree`, `main.tex:712-716`) -/

/-- **Theorem 4 (`thm:td-degree`, `main.tex:712-714`)**: **Weighted Treedepth** is NP-hard on
graphs of maximum degree at most 10. -/
theorem WeightedTreedepthMaxDeg10_npHard :
    NPHard encWeightedGraphInstance (WeightedTreedepthMaxDeg 10) :=
  VertexCoverMaxDeg3_npHard.trans
    (show PolyTimeReducible encVertexCoverInstance encWeightedGraphInstance
        (VertexCoverMaxDeg 3) (WeightedTreedepthMaxDeg 10) from
      ⟨vc3ToWtd10, computableInPolyTime_vc3ToWtd10, fun x => (vc3ToWtd10_mem_iff x).symm⟩)

/-- **Theorem 4 (NP-completeness, `main.tex:712-716`)**: **Weighted Treedepth** is NP-complete on
graphs of maximum degree at most 10. -/
theorem WeightedTreedepthMaxDeg10_npComplete :
    NPComplete encWeightedGraphInstance (WeightedTreedepthMaxDeg 10) :=
  ⟨WeightedTreedepthMaxDeg.mem_NP 10, WeightedTreedepthMaxDeg10_npHard⟩

/-- **Theorem 4 (polynomially bounded weights)**: **Weighted Treedepth** with weights bounded by
`|V(G)|^c` (`c ≥ 1`) is NP-complete on graphs of maximum degree at most 10. -/
theorem WeightedTreedepthMaxDegPolyBounded10_npComplete {c : ℕ} (hc : 1 ≤ c) :
    NPComplete encWeightedGraphInstance (WeightedTreedepthMaxDegPolyBounded 10 c) :=
  ⟨WeightedTreedepthMaxDegPolyBounded.mem_NP 10 c,
    VertexCoverMaxDeg3_npHard.trans
      (show PolyTimeReducible encVertexCoverInstance encWeightedGraphInstance
          (VertexCoverMaxDeg 3) (WeightedTreedepthMaxDegPolyBounded 10 c) from
        ⟨vc3ToWtd10, computableInPolyTime_vc3ToWtd10, fun x =>
          (vc3ToWtd10_mem_polyBounded_iff hc x).symm⟩)⟩

/-- Headline statement of **Theorem 4** (`thm:td-degree`, `main.tex:712-716`):
**Weighted Treedepth** is NP-complete on graphs of maximum degree at most 10, even with weights
linearly bounded by `|V(G)|`. -/
theorem theorem_td_degree :
    NPComplete encWeightedGraphInstance (WeightedTreedepthMaxDeg 10) ∧
    ∀ c ≥ 1, NPComplete encWeightedGraphInstance (WeightedTreedepthMaxDegPolyBounded 10 c) :=
  ⟨WeightedTreedepthMaxDeg10_npComplete,
    fun _ hc => WeightedTreedepthMaxDegPolyBounded10_npComplete hc⟩

/-! ### Concrete non-degenerate joint non-vacuity witness for Section 3 -/

/-- Non-degenerate concrete witness on `G = K_4` (4 vertices, cubic, `k = 3` YES-instance and
`k = 2` NO-instance of `VertexCoverMaxDeg 3`, plus non-trivial Section 3 gadget `G'` on `41`
vertices of max degree `≤ 10` and `wtd(G', w) > degTarget 2 2`). -/
theorem section3_concrete_nonvacuity_witness :
    let G : SimpleGraph (Fin (2 ^ 2)) := ⊤
    G.maxDegree = 3 ∧
    Fintype.card (DegGadgetVertex 2) = 41 ∧
    (degGadgetGraph G).maxDegree ≤ 10 ∧
    weightedTreedepth (degGadgetGraph G) (degGadgetWeight 2 3) ≤ degTarget 2 3 ∧
    degTarget 2 2 < weightedTreedepth (degGadgetGraph G) (degGadgetWeight 2 2) := by
  dsimp only
  have hdeg : (⊤ : SimpleGraph (Fin (2 ^ 2))).maxDegree = 3 := by
    have hle : (⊤ : SimpleGraph (Fin (2 ^ 2))).maxDegree ≤ 3 := by
      refine (⊤ : SimpleGraph (Fin (2 ^ 2))).maxDegree_le_of_forall_degree_le 3 fun u => ?_
      fin_cases u <;> decide
    have hge : 3 ≤ (⊤ : SimpleGraph (Fin (2 ^ 2))).maxDegree := by
      have h0 : (⊤ : SimpleGraph (Fin (2 ^ 2))).degree 0 = 3 := by decide
      exact h0 ▸ (⊤ : SimpleGraph (Fin (2 ^ 2))).degree_le_maxDegree 0
    exact le_antisymm hle hge
  refine ⟨hdeg, by rw [card_degGadgetVertex]; decide,
    degGadgetGraph_maxDegree_le_ten (⊤ : SimpleGraph (Fin (2 ^ 2))) (le_of_eq hdeg), ?_, ?_⟩
  · -- `S = {0, 1, 2}` is a vertex cover of `K_4` of size `3`
    refine lemma_small_vc_small_td_le ({0, 1, 2} : Finset (Fin (2 ^ 2)))
      (fun u v huv => ?_) (by decide)
    fin_cases u <;> fin_cases v <;> simp_all
  · -- `K_4` has no vertex cover of size `2`, so `wtd(G', w) > degTarget 2 2` by Lemma 2
    by_contra hle
    push Not at hle
    obtain ⟨S, hcov, hcard⟩ := lemma_small_td_small_vs_le (by decide : 2 + 2 ≤ 2 ^ 2) hle
    have hdiff : 2 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
    have h1 := (Finset.mem_sdiff.mp hu).2
    have h2 := (Finset.mem_sdiff.mp hv).2
    exact (hcov u v hne).elim h1 h2

end Papers.arxiv_2510_18584
