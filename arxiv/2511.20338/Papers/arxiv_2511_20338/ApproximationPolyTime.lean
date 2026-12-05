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

public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2511_20338.Approximation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing

/-!
# Polynomial-Time Factor-2 Reduction to `MinUnCut` (Theorem 2)

Completes Section 4 (`main.tex:367–435`) of *Maintaining Bipartite Colourings on Temporal Graphs
on a Budget* (`arXiv:2511.20338`) by constructing the polynomial-time encoded reduction
`buildAuxGraph` and solution-repair map `liftAuxCut`, proving exact isomorphism to
`auxiliaryGraph`, and establishing **Theorem 2** (`thm:approximating_budget`, `main.tex:425–434`)
as both a `Cslib.Complexity.ApproxPreservingReducible` factor-`2` reduction and an explicit
approximation-ratio transfer for any `MinUnCut` solver.

## Main definitions

* `Papers.arxiv_2511_20338.parityStep`, `Papers.arxiv_2511_20338.parityReach`
* `Papers.arxiv_2511_20338.buildAuxGraph`
* `Papers.arxiv_2511_20338.liftAuxCut`
* `Papers.arxiv_2511_20338.buildAuxGraphIso`

## Main results

* `Papers.arxiv_2511_20338.computableInPolyTime_buildAuxGraph`
* `Papers.arxiv_2511_20338.computableInPolyTime_liftAuxCut`
* `Papers.arxiv_2511_20338.card_buildAuxGraph_vertices`
* `Papers.arxiv_2511_20338.theorem_2_approxPreservingReducible`
* `Papers.arxiv_2511_20338.theorem_2_approximating_budget_transfer`
* `Papers.arxiv_2511_20338.theorem_2_polyTime_transfer`
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-Time Constructions (`buildAuxGraph`, `liftAuxCut`) -/

/-- One breadth-first parity-expansion step on a vertex list `V` and undirected edge list `E`,
returning `(evenReachable, oddReachable)` as filtered sublists of `V`. -/
def parityStep (V : List ℕ) (E : List (ℕ × ℕ)) (state : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (V.filter fun w =>
      (state.1.any fun x => decide (x = w)) ||
        E.any fun e => decide (e.1 ≠ e.2) &&
          ((decide (e.1 = w) && state.2.any fun x => decide (x = e.2)) ||
            (decide (e.2 = w) && state.2.any fun x => decide (x = e.1))),
    V.filter fun w =>
      (state.2.any fun x => decide (x = w)) ||
        E.any fun e => decide (e.1 ≠ e.2) &&
          ((decide (e.1 = w) && state.1.any fun x => decide (x = e.2)) ||
            (decide (e.2 = w) && state.1.any fun x => decide (x = e.1))))

/-- Even- and odd-length reachability sets from vertex `u` in `(V, E)`, computed by `2 * V.length`
iterations of `parityStep`. -/
def parityReach (V : List ℕ) (E : List (ℕ × ℕ)) (u : ℕ) : List ℕ × List ℕ :=
  (parityStep V E)^[2 * V.length] (V.filter fun w => decide (w = u), [])

/-- Parity of a unary natural number computed by iterating Boolean negation. -/
def isOddBool (t : ℕ) : Bool := (! ·)^[t] false

private theorem isOddBool_eq_decide_odd (t : ℕ) : isOddBool t = decide (Odd t) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [isOddBool, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, decide_odd_succ_nat]

/-- Deduplicated declared vertices of `𝒢 : EncodedTemporalGraph`. -/
def distinctTemporalVertices (𝒢 : EncodedTemporalGraph) : List ℕ :=
  (Cslib.Complexity.Graph.mk 𝒢.vertices []).distinctVertices

private theorem mem_distinctTemporalVertices (𝒢 : EncodedTemporalGraph) (w : ℕ) :
    w ∈ distinctTemporalVertices 𝒢 ↔ w ∈ 𝒢.vertices :=
  Cslib.Complexity.Graph.mem_distinctVertices

private theorem nodup_distinctTemporalVertices (𝒢 : EncodedTemporalGraph) :
    (distinctTemporalVertices 𝒢).Nodup :=
  Cslib.Complexity.Graph.nodup_distinctVertices _

/-- Encoded vertices `V_α` of `buildAuxGraph 𝒢`: `Nat.pair v t` for `v ∈ V` and `t < T`. -/
def auxVertices (𝒢 : EncodedTemporalGraph) : List ℕ :=
  let V := distinctTemporalVertices 𝒢
  (List.range 𝒢.snapshots.length).flatMap fun t => V.map fun v => Nat.pair v t

/-- Encoded temporal edges `C` of `buildAuxGraph 𝒢`. -/
def auxTemporalEdges (𝒢 : EncodedTemporalGraph) : List (ℕ × ℕ) :=
  let V := distinctTemporalVertices 𝒢
  (List.range (𝒢.snapshots.length - 1)).flatMap fun t =>
    V.map fun v => (Nat.pair v t, Nat.pair v (t + 1))

/-- Same-snapshot odd-walk edges for a single snapshot `(V, E)` at time index `t`. -/
private def auxSpatialSnap (V : List ℕ) (E : List (ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) :=
  V.flatMap fun u =>
    ((parityReach V E u).2.filter fun v => decide (u ≠ v)).map fun v =>
      (Nat.pair u t, Nat.pair v t)

/-- Encoded same-snapshot odd-walk edges `S` of `buildAuxGraph 𝒢`. -/
def auxSpatialEdges (𝒢 : EncodedTemporalGraph) : List (ℕ × ℕ) :=
  let V := distinctTemporalVertices 𝒢
  (List.range 𝒢.snapshots.length).flatMap fun t =>
    auxSpatialSnap V (𝒢.snapshots.getD t []) t

/-- Polynomial-time encoded construction of the auxiliary static graph `α(𝒢)`
(`main.tex:380–382`). -/
def buildAuxGraph (𝒢 : EncodedTemporalGraph) : Cslib.Complexity.Graph :=
  ⟨auxVertices 𝒢, auxTemporalEdges 𝒢 ++ auxSpatialEdges 𝒢⟩

/-- Vertices of the connected component of `v` in `(V, E)`, listed in the canonical order of `V`. -/
def compList (V : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  let r := parityReach V E v
  V.filter fun w => (r.1.any fun x => decide (x = w)) || (r.2.any fun x => decide (x = w))

/-- Canonical proper `2`-colouring bit of vertex `v` in bipartite snapshot `(V, E)`:
odd-distance parity from the canonical representative `(compList V E v).headD v`. -/
def canonSnapColor (V : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  let rep := (compList V E v).headD v
  (parityReach V E rep).2.any fun x => decide (x = v)

/-- Repaired colour class at a single snapshot `(V, E)` at time `t` from cut `S`. -/
private def liftAuxSnap (V : List ℕ) (E : List (ℕ × ℕ)) (S : List ℕ) (t : ℕ) : List ℕ :=
  let oddT := isOddBool t
  V.filter fun v =>
    let comp := compList V E v
    let agree := comp.countP fun w =>
      decide (xor (S.any fun x => decide (x = Nat.pair w t)) oddT = canonSnapColor V E w)
    let disagree := comp.countP fun w =>
      decide (xor (S.any fun x => decide (x = Nat.pair w t)) oddT ≠ canonSnapColor V E w)
    xor (canonSnapColor V E v) (decide (agree < disagree))

/-- Polynomial-time Lemma 3 solution-repair map: given `𝒢` and a vertex-list bipartition `S` of
`buildAuxGraph 𝒢`, returns a feasible temporal sequence `2`-colouring of `𝒢` with cost at most
`2 * monoEdgeCount (buildAuxGraph 𝒢).induced (decide (· ∈ S))` (`main.tex:409–419`). -/
def liftAuxCut (𝒢 : EncodedTemporalGraph) (S : List ℕ) : List (List ℕ) :=
  let V := distinctTemporalVertices 𝒢
  (List.range 𝒢.snapshots.length).map fun t =>
    liftAuxSnap V (𝒢.snapshots.getD t []) S t

/-! ### Polynomial-Time Certificates for `buildAuxGraph` and `liftAuxCut` -/

private theorem computableInPolyTime_isOddBool :
    ComputableInPolyTime isOddBool encUnary encBool := by
  unfold isOddBool
  exact iterate id' (const false) bool_not (bound := fun _ => 1) (.const 1) (fun _ _ _ => by simp)

private theorem computableInPolyTime_distinctTemporalVertices :
    ComputableInPolyTime distinctTemporalVertices encTemporalGraph (encList encNat) := by
  unfold distinctTemporalVertices
  have hmk : ComputableInPolyTime
      (fun 𝒢 : EncodedTemporalGraph => Cslib.Complexity.Graph.mk 𝒢.vertices [])
      encTemporalGraph encGraph := by
    have h1 := computableInPolyTime_encodedTemporalGraph_vertices
    have h2 : ComputableInPolyTime
        (fun _ : EncodedTemporalGraph => ([] : List (ℕ × ℕ)))
        encTemporalGraph (encList (encPair encNat encNat)) := const []
    exact (h1.prod h2).of_enc_eq fun _ => rfl
  exact Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hmk

private theorem parityStep_sublist (V : List ℕ) (E : List (ℕ × ℕ)) (state : List ℕ × List ℕ) :
    (parityStep V E state).1.Sublist V ∧ (parityStep V E state).2.Sublist V :=
  ⟨List.filter_sublist, List.filter_sublist⟩

private theorem parityStep_iterate_sublist (V : List ℕ) (E : List (ℕ × ℕ)) (u : ℕ) :
    ∀ k : ℕ, ((parityStep V E)^[k] (V.filter fun w => decide (w = u), [])).1.Sublist V ∧
      ((parityStep V E)^[k] (V.filter fun w => decide (w = u), [])).2.Sublist V
  | 0 => ⟨List.filter_sublist, List.nil_sublist V⟩
  | k + 1 => by
    simp only [Function.iterate_succ_apply']
    exact parityStep_sublist V E _

private theorem computableInPolyTime_parityStep :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × List ℕ) => parityStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair (encList encNat) (encList encNat)))
      (encPair (encList encNat) (encList encNat)) := by
  unfold parityStep
  have h1 : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × List ℕ) =>
        p.1.1.filter fun w =>
          (p.2.1.any fun x => decide (x = w)) ||
            p.1.2.any fun e => decide (e.1 ≠ e.2) &&
              ((decide (e.1 = w) && p.2.2.any fun x => decide (x = e.2)) ||
                (decide (e.2 = w) && p.2.2.any fun x => decide (x = e.1))))
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair (encList encNat) (encList encNat)))
      (encList encNat) := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × List ℕ) =>
        p.1.1.filter fun w =>
          (p.2.2.any fun x => decide (x = w)) ||
            p.1.2.any fun e => decide (e.1 ≠ e.2) &&
              ((decide (e.1 = w) && p.2.1.any fun x => decide (x = e.2)) ||
                (decide (e.2 = w) && p.2.1.any fun x => decide (x = e.1))))
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair (encList encNat) (encList encNat)))
      (encList encNat) := by
    fun_prop
  exact h1.prod h2

private theorem computableInPolyTime_parityReach :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => parityReach p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) encNat)
      (encPair (encList encNat) (encList encNat)) := by
  unfold parityReach
  let encP := encPair (encList encNat) (encList (encPair encNat encNat))
  let encIn := encPair encP encNat
  let encS := encPair (encList encNat) (encList encNat)
  have hpar : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1) encIn encP := fst encP encNat
  have hcount : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => 2 * p.1.1.length) encIn encUnary := by
    have hl : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.1.length)
        encIn encUnary :=
      (length_list encNat).comp ((fst (encList encNat) (encList (encPair encNat encNat))).comp hpar)
    exact unary_mul' (const 2) hl
  have hinit : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => (p.1.1.filter fun w => decide (w = p.2), []))
      encIn encS := by
    have hf : ComputableInPolyTime
        (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.1.filter fun w => decide (w = p.2))
        encIn (encList encNat) := by fun_prop
    exact hf.prod (const [])
  have hbound : PolyBounded (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => (encIn p).length)
      (fun p => 3 * (encIn p).length + 1) :=
    PolyBounded.of_forall_le 3 1 fun p => by simp only [pow_one]; omega
  refine iterateWith (encIn := encIn) (encState := encS) (encPar := encP)
    (step := fun par st => parityStep par.1 par.2 st)
    hpar hcount hinit computableInPolyTime_parityStep hbound ?_
  intro p i _
  have hsub := parityStep_iterate_sublist p.1.1 p.1.2 p.2 i
  have h1 := length_encList_sublist encNat hsub.1
  have h2 := length_encList_sublist encNat hsub.2
  have hV : (encList encNat p.1.1).length ≤ (encIn p).length := by
    simp only [encIn, encP, length_encPair]
    omega
  change (encS ((parityStep p.1.1 p.1.2)^[i]
    (p.1.1.filter fun w => decide (w = p.2), []))).length ≤ _
  simp only [encS, length_encPair]
  omega

private theorem computableInPolyTime_auxVertices :
    ComputableInPolyTime auxVertices encTemporalGraph (encList encNat) := by
  unfold auxVertices
  have hrange : ComputableInPolyTime
      (fun 𝒢 : EncodedTemporalGraph => List.range 𝒢.snapshots.length)
      encTemporalGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((length_list (encList (encPair encNat encNat))).comp
        computableInPolyTime_encodedTemporalGraph_snapshots)
  have hinner : ComputableInPolyTime
      (fun p : EncodedTemporalGraph × ℕ =>
        (distinctTemporalVertices p.1).map fun v => Nat.pair v p.2)
      (encPair encTemporalGraph encUnary) (encList encNat) := by
    have hlist : ComputableInPolyTime
        (fun p : EncodedTemporalGraph × ℕ => distinctTemporalVertices p.1)
        (encPair encTemporalGraph encUnary) (encList encNat) :=
      computableInPolyTime_distinctTemporalVertices.comp (fst encTemporalGraph encUnary)
    exact mapWithInput hlist
      (binary_pair' (snd _ encNat)
        (unary_to_binary.comp ((snd encTemporalGraph encUnary).comp (fst _ encNat))))
  exact flatMapWithInput hrange hinner

private theorem computableInPolyTime_auxTemporalEdges :
    ComputableInPolyTime auxTemporalEdges encTemporalGraph (encList (encPair encNat encNat)) := by
  unfold auxTemporalEdges
  have hlen : ComputableInPolyTime
      (fun 𝒢 : EncodedTemporalGraph => 𝒢.snapshots.length - 1) encTemporalGraph encUnary :=
    unary_sub'
      ((length_list (encList (encPair encNat encNat))).comp
        computableInPolyTime_encodedTemporalGraph_snapshots)
      (const 1)
  have hrange : ComputableInPolyTime
      (fun 𝒢 : EncodedTemporalGraph => List.range (𝒢.snapshots.length - 1))
      encTemporalGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  have hinner : ComputableInPolyTime
      (fun p : EncodedTemporalGraph × ℕ =>
        (distinctTemporalVertices p.1).map fun v => (Nat.pair v p.2, Nat.pair v (p.2 + 1)))
      (encPair encTemporalGraph encUnary) (encList (encPair encNat encNat)) := by
    have hlist : ComputableInPolyTime
        (fun p : EncodedTemporalGraph × ℕ => distinctTemporalVertices p.1)
        (encPair encTemporalGraph encUnary) (encList encNat) :=
      computableInPolyTime_distinctTemporalVertices.comp (fst encTemporalGraph encUnary)
    have ht : ComputableInPolyTime
        (fun q : (EncodedTemporalGraph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encTemporalGraph encUnary) encNat) encUnary :=
      (snd encTemporalGraph encUnary).comp (fst _ encNat)
    have hp1 : ComputableInPolyTime
        (fun q : (EncodedTemporalGraph × ℕ) × ℕ => Nat.pair q.2 q.1.2)
        (encPair (encPair encTemporalGraph encUnary) encNat) encNat :=
      binary_pair' (snd _ encNat) (unary_to_binary.comp ht)
    have hp2 : ComputableInPolyTime
        (fun q : (EncodedTemporalGraph × ℕ) × ℕ => Nat.pair q.2 (q.1.2 + 1))
        (encPair (encPair encTemporalGraph encUnary) encNat) encNat :=
      binary_pair' (snd _ encNat) (unary_to_binary.comp (unary_add' ht (const 1)))
    exact mapWithInput hlist (hp1.prod hp2)
  exact flatMapWithInput hrange hinner

private theorem computableInPolyTime_decide_ne {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x ≠ g x)) encIn encBool := by
  have h := bool_not.comp (ComputableInPolyTime.beq hf hg)
  convert h using 1
  funext x
  by_cases heq : f x = g x <;> simp [heq]

private theorem computableInPolyTime_decide_eq {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool := by
  have h := ComputableInPolyTime.beq hf hg
  convert h using 1

private theorem computableInPolyTime_auxSpatialSnap :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => auxSpatialSnap p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) encUnary)
      (encList (encPair encNat encNat)) := by
  unfold auxSpatialSnap
  let encVE := encPair (encList encNat) (encList (encPair encNat encNat))
  let encIn := encPair encVE encUnary
  let encU := encPair encIn encNat
  let encUV := encPair encU encNat
  have hV : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.1)
      encIn (encList encNat) :=
    (fst (encList encNat) (encList (encPair encNat encNat))).comp (fst encVE encUnary)
  have hreach : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => parityReach q.1.1.1 q.1.1.2 q.2)
      encU (encPair (encList encNat) (encList encNat)) :=
    computableInPolyTime_parityReach.comp
      (((fst encVE encUnary).comp (fst encIn encNat)).prod (snd encIn encNat))
  have hodd : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
        (parityReach q.1.1.1 q.1.1.2 q.2).2.filter fun v => decide (q.2 ≠ v))
      encU (encList encNat) :=
    filterWithInput ((snd (encList encNat) (encList encNat)).comp hreach)
      (computableInPolyTime_decide_ne ((snd encIn encNat).comp (fst encU encNat)) (snd encU encNat))
  have ht : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.2) encUV encUnary :=
    (snd encVE encUnary).comp ((fst encIn encNat).comp (fst encU encNat))
  have hu : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.2) encUV encNat :=
    (snd encIn encNat).comp (fst encU encNat)
  have hp1 : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => Nat.pair r.1.2 r.1.1.2) encUV encNat :=
    binary_pair' hu (unary_to_binary.comp ht)
  have hp2 : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => Nat.pair r.2 r.1.1.2) encUV encNat :=
    binary_pair' (snd encU encNat) (unary_to_binary.comp ht)
  exact flatMapWithInput hV (mapWithInput hodd (hp1.prod hp2))

private theorem computableInPolyTime_auxSpatialEdges :
    ComputableInPolyTime auxSpatialEdges encTemporalGraph (encList (encPair encNat encNat)) := by
  unfold auxSpatialEdges
  let encGt := encPair encTemporalGraph encUnary
  have hrange : ComputableInPolyTime
      (fun 𝒢 : EncodedTemporalGraph => List.range 𝒢.snapshots.length)
      encTemporalGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((length_list (encList (encPair encNat encNat))).comp
        computableInPolyTime_encodedTemporalGraph_snapshots)
  have hV : ComputableInPolyTime
      (fun p : EncodedTemporalGraph × ℕ => distinctTemporalVertices p.1)
      encGt (encList encNat) :=
    computableInPolyTime_distinctTemporalVertices.comp (fst encTemporalGraph encUnary)
  have hE : ComputableInPolyTime
      (fun p : EncodedTemporalGraph × ℕ => p.1.snapshots.getD p.2 [])
      encGt (encList (encPair encNat encNat)) :=
    listGetDWithInput
      (computableInPolyTime_encodedTemporalGraph_snapshots.comp (fst encTemporalGraph encUnary))
      (snd encTemporalGraph encUnary) []
  have hbody : ComputableInPolyTime
      (fun p : EncodedTemporalGraph × ℕ =>
        auxSpatialSnap (distinctTemporalVertices p.1) (p.1.snapshots.getD p.2 []) p.2)
      encGt (encList (encPair encNat encNat)) :=
    computableInPolyTime_auxSpatialSnap.comp ((hV.prod hE).prod (snd encTemporalGraph encUnary))
  exact flatMapWithInput hrange hbody

/-- `buildAuxGraph` is computable in polynomial time. -/
theorem computableInPolyTime_buildAuxGraph :
    ComputableInPolyTime buildAuxGraph encTemporalGraph encGraph := by
  unfold buildAuxGraph
  have hedges : ComputableInPolyTime
      (fun 𝒢 : EncodedTemporalGraph => auxTemporalEdges 𝒢 ++ auxSpatialEdges 𝒢)
      encTemporalGraph (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp
      (computableInPolyTime_auxTemporalEdges.prod computableInPolyTime_auxSpatialEdges)
  exact (computableInPolyTime_auxVertices.prod hedges).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_compList :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => compList p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) encNat)
      (encList encNat) := by
  unfold compList
  let encP := encPair (encList encNat) (encList (encPair encNat encNat))
  let encIn := encPair encP encNat
  let encQ := encPair encIn encNat
  have hV : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.1)
      encIn (encList encNat) :=
    (fst (encList encNat) (encList (encPair encNat encNat))).comp (fst encP encNat)
  have hR : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => parityReach p.1.1 p.1.2 p.2)
      encIn (encPair (encList encNat) (encList encNat)) :=
    computableInPolyTime_parityReach
  have hpred : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
        ((parityReach q.1.1.1 q.1.1.2 q.1.2).1.any fun x => decide (x = q.2)) ||
          ((parityReach q.1.1.1 q.1.1.2 q.1.2).2.any fun x => decide (x = q.2)))
      encQ encBool := by
    have hR' : ComputableInPolyTime
        (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => parityReach q.1.1.1 q.1.1.2 q.1.2)
        encQ (encPair (encList encNat) (encList encNat)) :=
      hR.comp (fst encIn encNat)
    have heq : ComputableInPolyTime
        (fun r : (((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => decide (r.2 = r.1.2))
        (encPair encQ encNat) encBool :=
      computableInPolyTime_decide_eq (snd encQ encNat) ((snd encIn encNat).comp (fst encQ encNat))
    have h1 : ComputableInPolyTime
        (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
          (parityReach q.1.1.1 q.1.1.2 q.1.2).1.any fun x => decide (x = q.2))
        encQ encBool :=
      anyWithInput ((fst (encList encNat) (encList encNat)).comp hR') heq
    have h2 : ComputableInPolyTime
        (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
          (parityReach q.1.1.1 q.1.1.2 q.1.2).2.any fun x => decide (x = q.2))
        encQ encBool :=
      anyWithInput ((snd (encList encNat) (encList encNat)).comp hR') heq
    exact bool_or.comp (h1.prod h2)
  exact filterWithInput hV hpred

private theorem computableInPolyTime_canonSnapColor :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => canonSnapColor p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) encNat)
      encBool := by
  unfold canonSnapColor
  let encP := encPair (encList encNat) (encList (encPair encNat encNat))
  let encIn := encPair encP encNat
  have hrep : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => (compList p.1.1 p.1.2 p.2).headD p.2)
      encIn encNat :=
    listHeadDWithInput computableInPolyTime_compList (snd encP encNat)
  have hreach : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ =>
        (parityReach p.1.1 p.1.2 ((compList p.1.1 p.1.2 p.2).headD p.2)).2)
      encIn (encList encNat) :=
    (snd (encList encNat) (encList encNat)).comp
      (computableInPolyTime_parityReach.comp ((fst encP encNat).prod hrep))
  have heq : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => decide (q.2 = q.1.2))
      (encPair encIn encNat) encBool :=
    computableInPolyTime_decide_eq (snd encIn encNat) ((snd encP encNat).comp (fst encIn encNat))
  exact anyWithInput hreach heq

private theorem computableInPolyTime_liftAuxSnap :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ) =>
        liftAuxSnap p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair (encList encNat) encUnary))
      (encList encNat) := by
  unfold liftAuxSnap
  let encVE := encPair (encList encNat) (encList (encPair encNat encNat))
  let encSt := encPair (encList encNat) encUnary
  let encIn := encPair encVE encSt
  let encV := encPair encIn encNat
  let encVW := encPair encV encNat
  have hV : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ) => p.1.1)
      encIn (encList encNat) :=
    (fst (encList encNat) (encList (encPair encNat encNat))).comp (fst encVE encSt)
  have hVE_v : ComputableInPolyTime
      (fun r : ((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ => r.1.1) encV encVE :=
    (fst encVE encSt).comp (fst encIn encNat)
  have hcomp_v : ComputableInPolyTime
      (fun r : ((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
        compList r.1.1.1 r.1.1.2 r.2) encV (encList encNat) :=
    computableInPolyTime_compList.comp (hVE_v.prod (snd encIn encNat))
  have hcanon_v : ComputableInPolyTime
      (fun r : ((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
        canonSnapColor r.1.1.1 r.1.1.2 r.2) encV encBool :=
    computableInPolyTime_canonSnapColor.comp (hVE_v.prod (snd encIn encNat))
  have hinit_w : ComputableInPolyTime
      (fun z : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ) × ℕ =>
        xor (z.1.1.2.1.any fun x => decide (x = Nat.pair z.2 z.1.1.2.2))
          (isOddBool z.1.1.2.2))
      encVW encBool := by
    have hS : ComputableInPolyTime
        (fun z : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ) × ℕ => z.1.1.2.1)
        encVW (encList encNat) :=
      (fst (encList encNat) encUnary).comp
        ((snd encVE encSt).comp ((fst encIn encNat).comp (fst encV encNat)))
    have ht : ComputableInPolyTime
        (fun z : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ) × ℕ => z.1.1.2.2)
        encVW encUnary :=
      (snd (encList encNat) encUnary).comp
        ((snd encVE encSt).comp ((fst encIn encNat).comp (fst encV encNat)))
    have hpair : ComputableInPolyTime
        (fun z : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ) × ℕ => Nat.pair z.2 z.1.1.2.2)
        encVW encNat :=
      binary_pair' (snd encV encNat) (unary_to_binary.comp ht)
    have hmem : ComputableInPolyTime
        (fun z : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ) × ℕ =>
          z.1.1.2.1.any fun x => decide (x = Nat.pair z.2 z.1.1.2.2))
        encVW encBool :=
      anyWithInput hS
        (computableInPolyTime_decide_eq (snd encVW encNat) (hpair.comp (fst encVW encNat)))
    exact bool_xor.comp (hmem.prod (computableInPolyTime_isOddBool.comp ht))
  have hcanon_w : ComputableInPolyTime
      (fun z : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ) × ℕ =>
        canonSnapColor z.1.1.1.1 z.1.1.1.2 z.2) encVW encBool :=
    computableInPolyTime_canonSnapColor.comp
      ((hVE_v.comp (fst encV encNat)).prod (snd encV encNat))
  have hbeq_w : ComputableInPolyTime
      (fun z : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ) × ℕ =>
        decide (xor (z.1.1.2.1.any fun x => decide (x = Nat.pair z.2 z.1.1.2.2))
          (isOddBool z.1.1.2.2) = canonSnapColor z.1.1.1.1 z.1.1.1.2 z.2))
      encVW encBool := by
    have h := ComputableInPolyTime.beq hinit_w hcanon_w
    convert h using 1
  have hbne_w : ComputableInPolyTime
      (fun z : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ) × ℕ =>
        decide (xor (z.1.1.2.1.any fun x => decide (x = Nat.pair z.2 z.1.1.2.2))
          (isOddBool z.1.1.2.2) ≠ canonSnapColor z.1.1.1.1 z.1.1.1.2 z.2))
      encVW encBool := by
    have h := bool_not.comp hbeq_w
    convert h using 1
    funext z
    dsimp only [Function.comp_apply]
    cases xor (z.1.1.2.1.any fun x => decide (x = Nat.pair z.2 z.1.1.2.2))
      (isOddBool z.1.1.2.2) <;> cases canonSnapColor z.1.1.1.1 z.1.1.1.2 z.2 <;> rfl
  have hagree : ComputableInPolyTime
      (fun r : ((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
        (compList r.1.1.1 r.1.1.2 r.2).countP fun w =>
          decide (xor (r.1.2.1.any fun x => decide (x = Nat.pair w r.1.2.2))
            (isOddBool r.1.2.2) = canonSnapColor r.1.1.1 r.1.1.2 w))
      encV encUnary :=
    countPWithInput (encIn := encV) (encA := encNat)
      (test := fun r w =>
        decide (xor (r.1.2.1.any fun x => decide (x = Nat.pair w r.1.2.2))
          (isOddBool r.1.2.2) = canonSnapColor r.1.1.1 r.1.1.2 w))
      hcomp_v hbeq_w
  have hdisagree : ComputableInPolyTime
      (fun r : ((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ℕ =>
        (compList r.1.1.1 r.1.1.2 r.2).countP fun w =>
          decide (xor (r.1.2.1.any fun x => decide (x = Nat.pair w r.1.2.2))
            (isOddBool r.1.2.2) ≠ canonSnapColor r.1.1.1 r.1.1.2 w))
      encV encUnary :=
    countPWithInput (encIn := encV) (encA := encNat)
      (test := fun r w =>
        decide (xor (r.1.2.1.any fun x => decide (x = Nat.pair w r.1.2.2))
          (isOddBool r.1.2.2) ≠ canonSnapColor r.1.1.1 r.1.1.2 w))
      hcomp_v hbne_w
  exact filterWithInput hV (bool_xor.comp (hcanon_v.prod (unary_lt' hagree hdisagree)))

/-- `liftAuxCut` is computable in polynomial time. -/
theorem computableInPolyTime_liftAuxCut :
    ComputableInPolyTime (fun p : EncodedTemporalGraph × List ℕ => liftAuxCut p.1 p.2)
      (encPair encTemporalGraph (encList encNat)) (encList (encList encNat)) := by
  let encGS := encPair encTemporalGraph (encList encNat)
  let encGSt := encPair encGS encUnary
  have hrange : ComputableInPolyTime
      (fun p : EncodedTemporalGraph × List ℕ => List.range p.1.snapshots.length)
      encGS (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((length_list (encList (encPair encNat encNat))).comp
        (computableInPolyTime_encodedTemporalGraph_snapshots.comp
          (fst encTemporalGraph (encList encNat))))
  have hV_t : ComputableInPolyTime
      (fun q : (EncodedTemporalGraph × List ℕ) × ℕ => distinctTemporalVertices q.1.1)
      encGSt (encList encNat) :=
    computableInPolyTime_distinctTemporalVertices.comp
      ((fst encTemporalGraph (encList encNat)).comp (fst encGS encUnary))
  have hE_t : ComputableInPolyTime
      (fun q : (EncodedTemporalGraph × List ℕ) × ℕ => q.1.1.snapshots.getD q.2 [])
      encGSt (encList (encPair encNat encNat)) :=
    listGetDWithInput
      (computableInPolyTime_encodedTemporalGraph_snapshots.comp
        ((fst encTemporalGraph (encList encNat)).comp (fst encGS encUnary)))
      (snd encGS encUnary) []
  have hS_t : ComputableInPolyTime
      (fun q : (EncodedTemporalGraph × List ℕ) × ℕ => q.1.2) encGSt (encList encNat) :=
    (snd encTemporalGraph (encList encNat)).comp (fst encGS encUnary)
  have hbody : ComputableInPolyTime
      (fun q : (EncodedTemporalGraph × List ℕ) × ℕ =>
        liftAuxSnap (distinctTemporalVertices q.1.1) (q.1.1.snapshots.getD q.2 []) q.1.2 q.2)
      encGSt (encList encNat) :=
    (computableInPolyTime_liftAuxSnap.comp
      ((hV_t.prod hE_t).prod (hS_t.prod (snd encGS encUnary)))).of_enc_eq fun _ => rfl
  exact (mapWithInput (encIn := encGS) (encA := encUnary) (encB := encList encNat)
    (f := fun p t => liftAuxSnap (distinctTemporalVertices p.1) (p.1.snapshots.getD t []) p.2 t)
    hrange hbody).of_enc_eq fun _ => rfl

/-! ### Correctness of `parityReach`, `buildAuxGraph`, and `liftAuxCut` -/

private theorem exists_walk_split {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) (k : ℕ), k ≤ p.length →
      (∃ p₁ : G.Walk u (p.getVert k), p₁.length = k) ∧
      (∃ p₂ : G.Walk (p.getVert k) v, p₂.length = p.length - k)
  | _, _, SimpleGraph.Walk.nil, 0, _ => ⟨⟨.nil, rfl⟩, ⟨.nil, rfl⟩⟩
  | _, _, SimpleGraph.Walk.nil, _ + 1, hk => by simp at hk
  | _, _, SimpleGraph.Walk.cons h q, 0, _ => ⟨⟨.nil, rfl⟩, ⟨.cons h q, rfl⟩⟩
  | _, _, SimpleGraph.Walk.cons h q, k + 1, hk => by
    obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ := exists_walk_split q k (by simpa using hk)
    exact ⟨⟨.cons h p₁, by simp [hp₁]⟩, ⟨p₂, by simp [hp₂]⟩⟩

/-- Every walk in a finite graph can be shortened to a walk of length at most `2 * |V|` with
the same length parity. -/
private theorem exists_short_walk_same_parity {α : Type*} [Fintype α] {G : SimpleGraph α}
    {u v : α} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.length ≤ 2 * Fintype.card α ∧ (Odd q.length ↔ Odd p.length) := by
  classical
  suffices ∀ n : ℕ, ∀ (p : G.Walk u v), p.length = n →
      ∃ q : G.Walk u v, q.length ≤ 2 * Fintype.card α ∧ (Odd q.length ↔ Odd p.length) from
    this p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen
    by_cases hle : n ≤ 2 * Fintype.card α
    · exact ⟨p, hlen ▸ hle, Iff.rfl⟩
    · have hlt : Fintype.card (α × Bool) < Fintype.card (Fin (n + 1)) := by
        simp [Fintype.card_prod]
        omega
      let f : Fin (n + 1) → α × Bool := fun i => (p.getVert i.1, decide (Odd i.1))
      obtain ⟨i, j, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
      have hij : i.1 < j.1 ∨ j.1 < i.1 := by
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · exact Or.inl h
        · exact Or.inr h
      wlog hlt_ij : i.1 < j.1 generalizing i j
      · exact this j i hne.symm hfeq.symm hij.symm (hij.resolve_left hlt_ij)
      have hv_eq : p.getVert i.1 = p.getVert j.1 := (Prod.mk.inj hfeq).1
      have hpar_eq : decide (Odd i.1) = decide (Odd j.1) := (Prod.mk.inj hfeq).2
      obtain ⟨⟨p₁, hp₁⟩, -⟩ := exists_walk_split p i.1 (by omega)
      obtain ⟨-, ⟨p₂, hp₂⟩⟩ := exists_walk_split p j.1 (by omega)
      have hp₂' : ∃ p₂' : G.Walk (p.getVert i.1) v, p₂'.length = n - j.1 := by
        have hcast : ∀ {a b : α} (h : a = b) (w : G.Walk b v),
            ∃ w' : G.Walk a v, w'.length = w.length := by
          rintro a b rfl w
          exact ⟨w, rfl⟩
        obtain ⟨p₂', hp₂'_len⟩ := hcast hv_eq p₂
        exact ⟨p₂', by rw [hp₂'_len, hp₂, hlen]⟩
      obtain ⟨p₂', hp₂'⟩ := hp₂'
      let p' : G.Walk u v := p₁.append p₂'
      have hlen_p' : p'.length = n - (j.1 - i.1) := by
        simp only [p', SimpleGraph.Walk.length_append, hp₁, hp₂']
        omega
      have hlt_n : p'.length < n := by omega
      obtain ⟨q, hq_le, hq_par⟩ := ih p'.length hlt_n p' rfl
      refine ⟨q, hq_le, hq_par.trans ?_⟩
      have hdiff_even : Even (j.1 - i.1) := by
        have hiff : Odd i.1 ↔ Odd j.1 := by
          constructor <;> intro h
          · exact decide_eq_true_eq.mp (hpar_eq ▸ decide_eq_true h)
          · exact decide_eq_true_eq.mp (hpar_eq.symm ▸ decide_eq_true h)
        by_cases hi : Odd i.1
        · rcases hi with ⟨a, ha⟩
          rcases hiff.mp ⟨a, ha⟩ with ⟨b, hb⟩
          exact ⟨b - a, by omega⟩
        · have hj : ¬ Odd j.1 := fun h => hi (hiff.mpr h)
          rw [Nat.not_odd_iff_even] at hi hj
          rcases hi with ⟨a, ha⟩
          rcases hj with ⟨b, hb⟩
          exact ⟨b - a, by omega⟩
      rcases hdiff_even with ⟨d, hd⟩
      rw [hlen_p', hlen]
      constructor <;> rintro ⟨m, hm⟩
      · exact ⟨m + d, by omega⟩
      · exact ⟨m - d, by omega⟩

private theorem mem_parityStep_iterate_iff (V : List ℕ) (E : List (ℕ × ℕ))
    (u : {w // w ∈ V}) (k : ℕ) :
    let G := (Cslib.Complexity.Graph.mk V E).induced
    (∀ w : {x // x ∈ V},
      w.1 ∈ ((parityStep V E)^[k] (V.filter fun x => decide (x = u.1), [])).1 ↔
        ∃ p : G.Walk u w, Even p.length ∧ p.length ≤ k) ∧
    (∀ w : {x // x ∈ V},
      w.1 ∈ ((parityStep V E)^[k] (V.filter fun x => decide (x = u.1), [])).2 ↔
        ∃ p : G.Walk u w, Odd p.length ∧ p.length ≤ k) := by
  intro G
  induction k with
  | zero =>
    constructor
    · intro w
      simp only [Function.iterate_zero, id_eq, List.mem_filter, decide_eq_true_eq, Nat.le_zero]
      constructor
      · rintro ⟨_, hwu⟩
        have hw : w = u := Subtype.ext hwu
        subst hw
        exact ⟨SimpleGraph.Walk.nil, ⟨0, rfl⟩, rfl⟩
      · rintro ⟨p, _, hp0⟩
        cases p with
        | nil => exact ⟨u.2, rfl⟩
        | cons _ _ => simp at hp0
    · intro w
      simp only [Function.iterate_zero, id_eq, List.not_mem_nil, false_iff, not_exists, not_and]
      intro p hp hle
      have hp0 : p.length = 0 := Nat.eq_zero_of_le_zero hle
      rw [hp0] at hp
      exact Nat.not_odd_zero hp
  | succ k ih =>
    rcases ih with ⟨ih_ev, ih_od⟩
    simp only [Function.iterate_succ_apply']
    have hadj_iff : ∀ a b : {x // x ∈ V}, G.Adj a b ↔
        a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ E ∨ (b.1, a.1) ∈ E) := fun a b => by
      rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    have hsub := parityStep_iterate_sublist V E u.1 k
    constructor
    · intro w
      simp only [parityStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
        decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro ⟨_, ⟨x, hx, hxw⟩ | ⟨e, he, hne, ⟨he1, y, hy, hy2⟩ | ⟨he2, y, hy, hy1⟩⟩⟩
        · rw [hxw] at hx
          obtain ⟨p, hp, hle⟩ := (ih_ev w).mp hx
          exact ⟨p, hp, by omega⟩
        · have hyV : y ∈ V := hsub.2.subset hy
          obtain ⟨p, hp, hle⟩ := (ih_od ⟨y, hyV⟩).mp hy
          have heq_e : e = (w.1, y) := Prod.ext he1 hy2.symm
          have hne' : y ≠ w.1 := by rw [hy2, ← he1]; exact hne.symm
          have hadj : G.Adj ⟨y, hyV⟩ w :=
            (hadj_iff ⟨y, hyV⟩ w).mpr ⟨hne', Or.inr (heq_e ▸ he)⟩
          refine ⟨p.concat hadj, ?_, by simp; omega⟩
          rw [SimpleGraph.Walk.length_concat]
          rcases hp with ⟨m, hm⟩
          exact ⟨m + 1, by omega⟩
        · have hyV : y ∈ V := hsub.2.subset hy
          obtain ⟨p, hp, hle⟩ := (ih_od ⟨y, hyV⟩).mp hy
          have heq_e : e = (y, w.1) := Prod.ext hy1.symm he2
          have hne' : y ≠ w.1 := by rw [hy1, ← he2]; exact hne
          have hadj : G.Adj ⟨y, hyV⟩ w :=
            (hadj_iff ⟨y, hyV⟩ w).mpr ⟨hne', Or.inl (heq_e ▸ he)⟩
          refine ⟨p.concat hadj, ?_, by simp; omega⟩
          rw [SimpleGraph.Walk.length_concat]
          rcases hp with ⟨m, hm⟩
          exact ⟨m + 1, by omega⟩
      · rintro ⟨p, hp, hle⟩
        refine ⟨w.2, ?_⟩
        by_cases hle' : p.length ≤ k
        · exact Or.inl ⟨w.1, (ih_ev w).mpr ⟨p, hp, hle'⟩, rfl⟩
        · have hrev : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
          cases hpr : p.reverse with
          | nil =>
            have h0 := congrArg SimpleGraph.Walk.length hpr
            simp only [hrev, SimpleGraph.Walk.length_nil] at h0
            omega
          | cons hadj_r r =>
            rename_i z
            have hlen_r : r.length + 1 = p.length := by
              have h1 := congrArg SimpleGraph.Walk.length hpr
              rw [hrev, SimpleGraph.Walk.length_cons] at h1
              exact h1.symm
            have hodd_r : Odd r.reverse.length := by
              rw [SimpleGraph.Walk.length_reverse]
              rcases hp with ⟨m, hm⟩
              exact ⟨m - 1, by omega⟩
            have hle_r : r.reverse.length ≤ k := by rw [SimpleGraph.Walk.length_reverse]; omega
            have hz_mem := (ih_od z).mpr ⟨r.reverse, hodd_r, hle_r⟩
            obtain ⟨hne, he | he⟩ := (hadj_iff z w).mp hadj_r.symm
            · exact Or.inr ⟨(z.1, w.1), he, hne, Or.inr ⟨rfl, z.1, hz_mem, rfl⟩⟩
            · exact Or.inr ⟨(w.1, z.1), he, hne.symm, Or.inl ⟨rfl, z.1, hz_mem, rfl⟩⟩
    · intro w
      simp only [parityStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
        decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro ⟨_, ⟨x, hx, hxw⟩ | ⟨e, he, hne, ⟨he1, y, hy, hy2⟩ | ⟨he2, y, hy, hy1⟩⟩⟩
        · rw [hxw] at hx
          obtain ⟨p, hp, hle⟩ := (ih_od w).mp hx
          exact ⟨p, hp, by omega⟩
        · have hyV : y ∈ V := hsub.1.subset hy
          obtain ⟨p, hp, hle⟩ := (ih_ev ⟨y, hyV⟩).mp hy
          have heq_e : e = (w.1, y) := Prod.ext he1 hy2.symm
          have hne' : y ≠ w.1 := by rw [hy2, ← he1]; exact hne.symm
          have hadj : G.Adj ⟨y, hyV⟩ w :=
            (hadj_iff ⟨y, hyV⟩ w).mpr ⟨hne', Or.inr (heq_e ▸ he)⟩
          refine ⟨p.concat hadj, ?_, by simp; omega⟩
          rw [SimpleGraph.Walk.length_concat]
          rcases hp with ⟨m, hm⟩
          exact ⟨m, by omega⟩
        · have hyV : y ∈ V := hsub.1.subset hy
          obtain ⟨p, hp, hle⟩ := (ih_ev ⟨y, hyV⟩).mp hy
          have heq_e : e = (y, w.1) := Prod.ext hy1.symm he2
          have hne' : y ≠ w.1 := by rw [hy1, ← he2]; exact hne
          have hadj : G.Adj ⟨y, hyV⟩ w :=
            (hadj_iff ⟨y, hyV⟩ w).mpr ⟨hne', Or.inl (heq_e ▸ he)⟩
          refine ⟨p.concat hadj, ?_, by simp; omega⟩
          rw [SimpleGraph.Walk.length_concat]
          rcases hp with ⟨m, hm⟩
          exact ⟨m, by omega⟩
      · rintro ⟨p, hp, hle⟩
        refine ⟨w.2, ?_⟩
        by_cases hle' : p.length ≤ k
        · exact Or.inl ⟨w.1, (ih_od w).mpr ⟨p, hp, hle'⟩, rfl⟩
        · have hrev : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
          cases hpr : p.reverse with
          | nil =>
            have h0 := congrArg SimpleGraph.Walk.length hpr
            simp only [hrev, SimpleGraph.Walk.length_nil] at h0
            omega
          | cons hadj_r r =>
            rename_i z
            have hlen_r : r.length + 1 = p.length := by
              have h1 := congrArg SimpleGraph.Walk.length hpr
              rw [hrev, SimpleGraph.Walk.length_cons] at h1
              exact h1.symm
            have hev_r : Even r.reverse.length := by
              rw [SimpleGraph.Walk.length_reverse]
              rcases hp with ⟨m, hm⟩
              exact ⟨m, by omega⟩
            have hle_r : r.reverse.length ≤ k := by rw [SimpleGraph.Walk.length_reverse]; omega
            have hz_mem := (ih_ev z).mpr ⟨r.reverse, hev_r, hle_r⟩
            obtain ⟨hne, he | he⟩ := (hadj_iff z w).mp hadj_r.symm
            · exact Or.inr ⟨(z.1, w.1), he, hne, Or.inr ⟨rfl, z.1, hz_mem, rfl⟩⟩
            · exact Or.inr ⟨(w.1, z.1), he, hne.symm, Or.inl ⟨rfl, z.1, hz_mem, rfl⟩⟩

private theorem card_subtype_mem_le_length (V : List ℕ) :
    Fintype.card {w // w ∈ V} ≤ V.length := by
  let e : {w // w ∈ V} ≃ {w // w ∈ V.toFinset} :=
    Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact List.toFinset_card_le V

private theorem mem_parityReach_iff (V : List ℕ) (E : List (ℕ × ℕ)) (u w : {x // x ∈ V}) :
    let G := (Cslib.Complexity.Graph.mk V E).induced
    (w.1 ∈ (parityReach V E u.1).1 ↔ ∃ p : G.Walk u w, Even p.length) ∧
    (w.1 ∈ (parityReach V E u.1).2 ↔ ∃ p : G.Walk u w, Odd p.length) := by
  intro G
  have h := mem_parityStep_iterate_iff V E u (2 * V.length)
  have hcard : Fintype.card {v // v ∈ (Cslib.Complexity.Graph.mk V E).vertices} ≤ V.length :=
    card_subtype_mem_le_length V
  constructor
  · rw [parityReach, h.1 w]
    constructor
    · rintro ⟨p, hp, _⟩; exact ⟨p, hp⟩
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq_le, hq_par⟩ := exists_short_walk_same_parity p
      refine ⟨q, ?_, hq_le.trans (by omega)⟩
      rw [← Nat.not_odd_iff_even] at hp ⊢
      exact fun hodd => hp (hq_par.mp hodd)
  · rw [parityReach, h.2 w]
    constructor
    · rintro ⟨p, hp, _⟩; exact ⟨p, hp⟩
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq_le, hq_par⟩ := exists_short_walk_same_parity p
      exact ⟨q, hq_par.mpr hp, hq_le.trans (by omega)⟩

private def snapshotGraph_iso_distinct (𝒢 : EncodedTemporalGraph)
    (t : Fin 𝒢.snapshots.length) :
    (𝒢.toTemporalGraph.snapshot t) ≃g
      (Cslib.Complexity.Graph.mk
        (distinctTemporalVertices 𝒢) (𝒢.snapshots.getD t.1 [])).induced where
  toFun v := ⟨v.1, (mem_distinctTemporalVertices 𝒢 v.1).mpr v.2⟩
  invFun v := ⟨v.1, (mem_distinctTemporalVertices 𝒢 v.1).mp v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj,
      EncodedTemporalGraph.toTemporalGraph_snapshot_adj, List.getD_eq_getElem _ _ t.isLt]
    rfl

private theorem mem_parityReach_snapshot_iff (𝒢 : EncodedTemporalGraph)
    (t : Fin 𝒢.snapshots.length) (u w : {x // x ∈ 𝒢.vertices}) :
    let V := distinctTemporalVertices 𝒢
    let E := 𝒢.snapshots.getD t.1 []
    (w.1 ∈ (parityReach V E u.1).1 ↔
      ∃ p : (𝒢.toTemporalGraph.snapshot t).Walk u w, Even p.length) ∧
    (w.1 ∈ (parityReach V E u.1).2 ↔
      ∃ p : (𝒢.toTemporalGraph.snapshot t).Walk u w, Odd p.length) := by
  intro V E
  let e := snapshotGraph_iso_distinct 𝒢 t
  have h := mem_parityReach_iff V E (e u) (e w)
  have heu : (e u).1 = u.1 := rfl
  have hew : (e w).1 = w.1 := rfl
  rw [heu, hew] at h
  constructor
  · rw [h.1]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply w),
        by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]; exact hp⟩
    · rintro ⟨p, hp⟩
      exact ⟨p.map e.toHom, by rw [SimpleGraph.Walk.length_map]; exact hp⟩
  · rw [h.2]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply w),
        by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]; exact hp⟩
    · rintro ⟨p, hp⟩
      exact ⟨p.map e.toHom, by rw [SimpleGraph.Walk.length_map]; exact hp⟩

/-- Bijection between `V × Fin T` and the declared vertices of `buildAuxGraph 𝒢`. -/
private noncomputable def auxVertexEquiv (𝒢 : EncodedTemporalGraph) :
    ({w // w ∈ 𝒢.vertices} × Fin 𝒢.snapshots.length) ≃
      {w // w ∈ (buildAuxGraph 𝒢).vertices} := by
  have hmem : ∀ w : ℕ, w ∈ (buildAuxGraph 𝒢).vertices ↔
      ∃ (u : {v // v ∈ 𝒢.vertices}) (t : Fin 𝒢.snapshots.length), Nat.pair u.1 t.1 = w := by
    intro w
    simp only [buildAuxGraph, auxVertices, List.mem_flatMap, List.mem_range, List.mem_map,
      mem_distinctTemporalVertices]
    constructor
    · rintro ⟨t, ht, v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, ⟨t, ht⟩, rfl⟩
    · rintro ⟨⟨v, hv⟩, ⟨t, ht⟩, rfl⟩
      exact ⟨t, ht, v, hv, rfl⟩
  exact
    { toFun := fun p => ⟨Nat.pair p.1.1 p.2.1, (hmem _).mpr ⟨p.1, p.2, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ =>
        let h := (hmem w).mp hw
        (h.choose, h.choose_spec.choose)
      left_inv := fun ⟨u, t⟩ => by
        dsimp only
        set h := (hmem (Nat.pair u.1 t.1)).mp ((hmem _).mpr ⟨u, t, rfl⟩)
        have heq := Nat.pair_eq_pair.mp h.choose_spec.choose_spec
        exact Prod.ext (Subtype.ext heq.1) (Fin.ext heq.2)
      right_inv := fun ⟨w, hw⟩ => Subtype.ext ((hmem w).mp hw).choose_spec.choose_spec }

private theorem auxVertexEquiv_val (𝒢 : EncodedTemporalGraph)
    (p : {w // w ∈ 𝒢.vertices} × Fin 𝒢.snapshots.length) :
    (auxVertexEquiv 𝒢 p).1 = Nat.pair p.1.1 p.2.1 :=
  rfl

/-- Graph isomorphism between the abstract auxiliary graph `auxiliaryGraph 𝒢.toTemporalGraph`
and the polynomial-time encoded graph `(buildAuxGraph 𝒢).induced`. -/
noncomputable def buildAuxGraphIso (𝒢 : EncodedTemporalGraph) :
    auxiliaryGraph 𝒢.toTemporalGraph ≃g (buildAuxGraph 𝒢).induced := by
  refine ⟨auxVertexEquiv 𝒢, ?_⟩
  intro x y
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj,
    auxVertexEquiv_val, auxVertexEquiv_val, auxiliaryGraph_adj, temporalEdgeAdj_iff,
    spatialGraph_adj]
  simp only [buildAuxGraph, List.mem_append, auxTemporalEdges, auxSpatialEdges, auxSpatialSnap,
    List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq,
    mem_distinctTemporalVertices]
  constructor
  · rintro ⟨_, (⟨t, ht, v, hv, hp⟩ | ⟨t, ht, u, hu, v, ⟨hv_od, huv⟩, hp⟩) |
        (⟨t, ht, v, hv, hp⟩ | ⟨t, ht, u, hu, v, ⟨hv_od, huv⟩, hp⟩)⟩
    · rcases Prod.mk.inj hp with ⟨h1, h2⟩
      have hx := Nat.pair_eq_pair.mp h1
      have hy := Nat.pair_eq_pair.mp h2
      exact Or.inl ⟨Subtype.ext (hx.1.symm.trans hy.1), Or.inl (by omega)⟩
    · rcases Prod.mk.inj hp with ⟨h1, h2⟩
      have hx := Nat.pair_eq_pair.mp h1
      have hy := Nat.pair_eq_pair.mp h2
      have htx : x.2 = ⟨t, ht⟩ := Fin.ext hx.2.symm
      have hty : y.2 = ⟨t, ht⟩ := Fin.ext hy.2.symm
      have hxt : x.2 = y.2 := htx.trans hty.symm
      refine Or.inr ⟨hxt, fun h => huv (hx.1.trans ((congrArg Subtype.val h).trans hy.1.symm)), ?_⟩
      have hsub := (parityStep_iterate_sublist (distinctTemporalVertices 𝒢)
        (𝒢.snapshots.getD t []) u (2 * (distinctTemporalVertices 𝒢).length)).2.subset hv_od
      have hv_mem : v ∈ 𝒢.vertices := (mem_distinctTemporalVertices 𝒢 v).mp hsub
      have hodd := (mem_parityReach_snapshot_iff 𝒢 ⟨t, ht⟩ ⟨u, hu⟩ ⟨v, hv_mem⟩).2.mp hv_od
      have hxu : x.1 = ⟨u, hu⟩ := Subtype.ext hx.1.symm
      have hyv : y.1 = ⟨v, hv_mem⟩ := Subtype.ext hy.1.symm
      rw [htx, hxu, hyv]
      exact hodd
    · rcases Prod.mk.inj hp with ⟨h1, h2⟩
      have hy := Nat.pair_eq_pair.mp h1
      have hx := Nat.pair_eq_pair.mp h2
      exact Or.inl ⟨Subtype.ext (hx.1.symm.trans hy.1), Or.inr (by omega)⟩
    · rcases Prod.mk.inj hp with ⟨h1, h2⟩
      have hy := Nat.pair_eq_pair.mp h1
      have hx := Nat.pair_eq_pair.mp h2
      have htx : x.2 = ⟨t, ht⟩ := Fin.ext hx.2.symm
      have hty : y.2 = ⟨t, ht⟩ := Fin.ext hy.2.symm
      have hxt : x.2 = y.2 := htx.trans hty.symm
      refine Or.inr ⟨hxt,
        fun h => huv (hy.1.trans ((congrArg Subtype.val h.symm).trans hx.1.symm)), ?_⟩
      have hsub := (parityStep_iterate_sublist (distinctTemporalVertices 𝒢)
        (𝒢.snapshots.getD t []) u (2 * (distinctTemporalVertices 𝒢).length)).2.subset hv_od
      have hv_mem : v ∈ 𝒢.vertices := (mem_distinctTemporalVertices 𝒢 v).mp hsub
      obtain ⟨p, hp_odd⟩ := (mem_parityReach_snapshot_iff 𝒢 ⟨t, ht⟩ ⟨u, hu⟩ ⟨v, hv_mem⟩).2.mp hv_od
      have hyu : y.1 = ⟨u, hu⟩ := Subtype.ext hy.1.symm
      have hxv : x.1 = ⟨v, hv_mem⟩ := Subtype.ext hx.1.symm
      rw [htx, hxv, hyu]
      exact ⟨p.reverse, by simpa using hp_odd⟩
  · rintro (⟨hv, hd | hd⟩ | ⟨ht, hne_v, w, hw⟩)
    · refine ⟨fun h => by have := Nat.pair_eq_pair.mp h; omega,
        Or.inl (Or.inl ⟨x.2.1, by omega, x.1.1, x.1.2, ?_⟩)⟩
      rw [hv, hd]
    · refine ⟨fun h => by have := Nat.pair_eq_pair.mp h; omega,
        Or.inr (Or.inl ⟨y.2.1, by omega, y.1.1, y.1.2, ?_⟩)⟩
      rw [hv, hd]
    · refine ⟨fun h => hne_v (Subtype.ext (Nat.pair_eq_pair.mp h).1),
        Or.inl (Or.inr ⟨x.2.1, x.2.isLt, x.1.1, x.1.2, y.1.1,
          ⟨?_, fun h => hne_v (Subtype.ext h)⟩, ?_⟩)⟩
      · exact (mem_parityReach_snapshot_iff 𝒢 x.2 x.1 y.1).2.mpr ⟨w, hw⟩
      · rw [ht]

/-- Exact vertex count of `(buildAuxGraph 𝒢).induced`: `|V| * T`. -/
theorem card_buildAuxGraph_vertices (𝒢 : EncodedTemporalGraph) :
    Fintype.card {w // w ∈ (buildAuxGraph 𝒢).vertices} =
      Fintype.card {w // w ∈ 𝒢.vertices} * 𝒢.snapshots.length := by
  rw [← Fintype.card_congr (auxVertexEquiv 𝒢), Fintype.card_prod, Fintype.card_fin]

/-- Exact `MinUnCut` optimum correspondence between `buildAuxGraph 𝒢` and `auxiliaryGraph`. -/
theorem minUnCutCost_buildAuxGraph_eq (𝒢 : EncodedTemporalGraph) :
    minUnCutCost (buildAuxGraph 𝒢).induced = minUnCutCost (auxiliaryGraph 𝒢.toTemporalGraph) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc⟩ :=
      exists_coloring_monoEdgeCount_eq_minUnCutCost (auxiliaryGraph 𝒢.toTemporalGraph)
    let c' : {w // w ∈ (buildAuxGraph 𝒢).vertices} → Bool := c ∘ (buildAuxGraphIso 𝒢).symm
    have heq : monoEdgeCount (buildAuxGraph 𝒢).induced c' =
        monoEdgeCount (auxiliaryGraph 𝒢.toTemporalGraph) c :=
      monoEdgeCount_comp_iso (buildAuxGraphIso 𝒢).symm c
    exact (minUnCutCost_le _ c').trans (heq.trans hc).le
  · obtain ⟨c, hc⟩ := exists_coloring_monoEdgeCount_eq_minUnCutCost (buildAuxGraph 𝒢).induced
    have heq := monoEdgeCount_comp_iso (buildAuxGraphIso 𝒢) c
    exact (minUnCutCost_le _ (c ∘ buildAuxGraphIso 𝒢)).trans (by rw [heq, hc])

/-- On any bipartite snapshot `t`, `canonSnapColor` defines a proper `2`-colouring. -/
private theorem canonSnapColor_valid (𝒢 : EncodedTemporalGraph) (t : Fin 𝒢.snapshots.length)
    (hBip : (𝒢.toTemporalGraph.snapshot t).IsBipartite) :
    let V := distinctTemporalVertices 𝒢
    let E := 𝒢.snapshots.getD t.1 []
    ∀ u v : {w // w ∈ 𝒢.vertices}, (𝒢.toTemporalGraph.snapshot t).Adj u v →
      canonSnapColor V E u.1 ≠ canonSnapColor V E v.1 := by
  intro V E u v huv
  obtain ⟨φ⟩ := isBipartite_iff_nonempty_coloring_bool.mp hBip
  have hcomp_eq : compList V E u.1 = compList V E v.1 := by
    unfold compList
    refine List.filter_congr fun w hw => ?_
    have hw_mem : w ∈ 𝒢.vertices := (mem_distinctTemporalVertices 𝒢 w).mp hw
    have hreach_u : (w ∈ (parityReach V E u.1).1 ∨ w ∈ (parityReach V E u.1).2) ↔
        (𝒢.toTemporalGraph.snapshot t).Reachable u ⟨w, hw_mem⟩ := by
      have h := mem_parityReach_snapshot_iff 𝒢 t u ⟨w, hw_mem⟩
      rw [h.1, h.2]
      constructor
      · rintro (⟨p, _⟩ | ⟨p, _⟩) <;> exact ⟨p⟩
      · rintro ⟨p⟩
        by_cases ho : Odd p.length
        · exact Or.inr ⟨p, ho⟩
        · exact Or.inl ⟨p, Nat.not_odd_iff_even.mp ho⟩
    have hreach_v : (w ∈ (parityReach V E v.1).1 ∨ w ∈ (parityReach V E v.1).2) ↔
        (𝒢.toTemporalGraph.snapshot t).Reachable v ⟨w, hw_mem⟩ := by
      have h := mem_parityReach_snapshot_iff 𝒢 t v ⟨w, hw_mem⟩
      rw [h.1, h.2]
      constructor
      · rintro (⟨p, _⟩ | ⟨p, _⟩) <;> exact ⟨p⟩
      · rintro ⟨p⟩
        by_cases ho : Odd p.length
        · exact Or.inr ⟨p, ho⟩
        · exact Or.inl ⟨p, Nat.not_odd_iff_even.mp ho⟩
    have huv_r : (𝒢.toTemporalGraph.snapshot t).Reachable u v :=
      ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩
    have hiff : (𝒢.toTemporalGraph.snapshot t).Reachable u ⟨w, hw_mem⟩ ↔
        (𝒢.toTemporalGraph.snapshot t).Reachable v ⟨w, hw_mem⟩ :=
      ⟨fun h => huv_r.symm.trans h, fun h => huv_r.trans h⟩
    have h1 : (((parityReach V E u.1).1.any fun x => decide (x = w)) ||
        ((parityReach V E u.1).2.any fun x => decide (x = w))) = true ↔
        w ∈ (parityReach V E u.1).1 ∨ w ∈ (parityReach V E u.1).2 := by
      simp [Bool.or_eq_true, List.any_eq_true]
    have h2 : (((parityReach V E v.1).1.any fun x => decide (x = w)) ||
        ((parityReach V E v.1).2.any fun x => decide (x = w))) = true ↔
        w ∈ (parityReach V E v.1).1 ∨ w ∈ (parityReach V E v.1).2 := by
      simp [Bool.or_eq_true, List.any_eq_true]
    exact Bool.eq_iff_iff.mpr (h1.trans (hreach_u.trans (hiff.trans (hreach_v.symm.trans h2.symm))))
  have hu_in_comp : u.1 ∈ compList V E u.1 := by
    unfold compList
    rw [List.mem_filter]
    refine ⟨(mem_distinctTemporalVertices 𝒢 u.1).mpr u.2, ?_⟩
    rw [Bool.or_eq_true]
    left
    rw [List.any_eq_true]
    refine ⟨u.1, (mem_parityReach_snapshot_iff 𝒢 t u u).1.mpr ⟨SimpleGraph.Walk.nil, ⟨0, rfl⟩⟩,
      by simp⟩
  have hcomp_ne : compList V E u.1 ≠ [] := List.ne_nil_of_mem hu_in_comp
  have hrep_eq : (compList V E u.1).headD u.1 = (compList V E v.1).headD v.1 := by
    rw [← hcomp_eq]
    cases h : compList V E u.1 with
    | nil => exact (hcomp_ne h).elim
    | cons r rs => rfl
  let repVal := (compList V E u.1).headD u.1
  have hrep_mem_comp : repVal ∈ compList V E u.1 := by
    dsimp only [repVal]
    cases h : compList V E u.1 with
    | nil => exact (hcomp_ne h).elim
    | cons r rs => simp
  have hrep_in_V : repVal ∈ 𝒢.vertices := by
    have hsub : (compList V E u.1).Sublist V := List.filter_sublist
    exact (mem_distinctTemporalVertices 𝒢 repVal).mp (hsub.subset hrep_mem_comp)
  let rep : {w // w ∈ 𝒢.vertices} := ⟨repVal, hrep_in_V⟩
  have hreach_rep_u : (𝒢.toTemporalGraph.snapshot t).Reachable rep u := by
    have hmem := hrep_mem_comp
    unfold compList at hmem
    rw [List.mem_filter, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hmem
    have hspec := mem_parityReach_snapshot_iff 𝒢 t u rep
    rcases hmem.2 with ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
    · simp only [decide_eq_true_eq] at hxe
      subst hxe
      obtain ⟨p, _⟩ := hspec.1.mp hx
      exact ⟨p.reverse⟩
    · simp only [decide_eq_true_eq] at hxe
      subst hxe
      obtain ⟨p, _⟩ := hspec.2.mp hx
      exact ⟨p.reverse⟩
  have hreach_rep_v : (𝒢.toTemporalGraph.snapshot t).Reachable rep v :=
    hreach_rep_u.trans ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩
  have hcu : canonSnapColor V E u.1 = decide (φ rep ≠ φ u) := by
    unfold canonSnapColor
    change ((parityReach V E rep.1).2.any fun x => decide (x = u.1)) = decide (φ rep ≠ φ u)
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    simp only [decide_eq_true_eq, exists_eq_right]
    rw [(mem_parityReach_snapshot_iff 𝒢 t rep u).2]
    constructor
    · rintro ⟨p, hp⟩
      have hpar := coloring_walk_parity φ p
      simp only [hp, decide_true] at hpar
      rw [hpar]
      cases φ rep <;> decide
    · intro hne
      obtain ⟨p⟩ := hreach_rep_u
      refine ⟨p, ?_⟩
      have hpar := coloring_walk_parity φ p
      by_contra hnot
      simp only [hnot, decide_false, Bool.xor_false] at hpar
      exact hne hpar.symm
  have hcv : canonSnapColor V E v.1 = decide (φ rep ≠ φ v) := by
    unfold canonSnapColor
    rw [← hrep_eq]
    change ((parityReach V E rep.1).2.any fun x => decide (x = v.1)) = decide (φ rep ≠ φ v)
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    simp only [decide_eq_true_eq, exists_eq_right]
    rw [(mem_parityReach_snapshot_iff 𝒢 t rep v).2]
    constructor
    · rintro ⟨p, hp⟩
      have hpar := coloring_walk_parity φ p
      simp only [hp, decide_true] at hpar
      rw [hpar]
      cases φ rep <;> decide
    · intro hne
      obtain ⟨p⟩ := hreach_rep_v
      refine ⟨p, ?_⟩
      have hpar := coloring_walk_parity φ p
      by_contra hnot
      simp only [hnot, decide_false, Bool.xor_false] at hpar
      exact hne hpar.symm
  rw [hcu, hcv]
  have hne_uv : φ u ≠ φ v := φ.valid huv
  cases ha : φ rep <;> cases hb : φ u <;> cases hc : φ v <;> simp_all

/-- On any always-bipartite `𝒢` and any bipartition `S` of `buildAuxGraph 𝒢`, `liftAuxCut 𝒢 S`
is a feasible temporal sequence `2`-colouring of cost at most twice the monochromatic edge count
of `S` in `(buildAuxGraph 𝒢).induced`. -/
theorem liftAuxCut_feasible_and_cost_le (𝒢 : EncodedTemporalGraph)
    (hBip : 𝒢.toTemporalGraph.IsAlwaysBipartite) (S : List ℕ) :
    𝒢.IsFeasibleTwoColoring (liftAuxCut 𝒢 S) ∧
      𝒢.twoColoringListCost (liftAuxCut 𝒢 S) ≤
        2 * monoEdgeCount (buildAuxGraph 𝒢).induced (fun w => decide (w.1 ∈ S)) := by
  let V := distinctTemporalVertices 𝒢
  let φ : ∀ t : Fin 𝒢.snapshots.length, (𝒢.toTemporalGraph.snapshot t).Coloring Bool :=
    fun t => SimpleGraph.Coloring.mk
      (fun v => canonSnapColor V (𝒢.snapshots.getD t.1 []) v.1)
      (fun {u v} huv =>
        canonSnapColor_valid 𝒢 t ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) t) u v huv)
  let χ : ({w // w ∈ 𝒢.vertices} × Fin 𝒢.snapshots.length) → Bool :=
    fun p => decide ((auxVertexEquiv 𝒢 p).1 ∈ S)
  let rep := repairedTemporalColoring 𝒢.toTemporalGraph φ χ
  have hcolor : ∀ (t : Fin 𝒢.snapshots.length) (v : {w // w ∈ 𝒢.vertices}),
      decide (v.1 ∈ (liftAuxCut 𝒢 S).getD t.1 []) = rep.color t v := by
    intro t v
    have hlt : t.1 < (liftAuxCut 𝒢 S).length := by simp [liftAuxCut]
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [liftAuxCut, liftAuxSnap, List.getElem_map, List.getElem_range, List.mem_filter,
      mem_distinctTemporalVertices, v.2, true_and]
    rw [repairedTemporalColoring_color, repairStatic_apply]
    let _ := Classical.decEq (𝒢.toTemporalGraph.snapshot t).ConnectedComponent
    have hcomp_nodup : (compList V (𝒢.snapshots.getD t.1 []) v.1).Nodup :=
      (nodup_distinctTemporalVertices 𝒢).sublist List.filter_sublist
    have hcomp_mem : ∀ w : ℕ, w ∈ compList V (𝒢.snapshots.getD t.1 []) v.1 ↔
        ∃ hw : w ∈ 𝒢.vertices,
          (𝒢.toTemporalGraph.snapshot t).connectedComponentMk ⟨w, hw⟩ =
            (𝒢.toTemporalGraph.snapshot t).connectedComponentMk v := by
      intro w
      unfold compList
      rw [List.mem_filter, mem_distinctTemporalVertices, Bool.or_eq_true,
        List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨hw, ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩⟩
        · simp only [decide_eq_true_eq] at hxe; rw [hxe] at hx
          obtain ⟨p, _⟩ := (mem_parityReach_snapshot_iff 𝒢 t v ⟨w, hw⟩).1.mp hx
          exact ⟨hw, (SimpleGraph.ConnectedComponent.sound ⟨p⟩).symm⟩
        · simp only [decide_eq_true_eq] at hxe; rw [hxe] at hx
          obtain ⟨p, _⟩ := (mem_parityReach_snapshot_iff 𝒢 t v ⟨w, hw⟩).2.mp hx
          exact ⟨hw, (SimpleGraph.ConnectedComponent.sound ⟨p⟩).symm⟩
      · rintro ⟨hw, hce⟩
        refine ⟨hw, ?_⟩
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hce.symm
        by_cases ho : Odd p.length
        · exact Or.inr ⟨w, (mem_parityReach_snapshot_iff 𝒢 t v ⟨w, hw⟩).2.mpr ⟨p, ho⟩, by simp⟩
        · exact Or.inl ⟨w, (mem_parityReach_snapshot_iff 𝒢 t v ⟨w, hw⟩).1.mpr
            ⟨p, Nat.not_odd_iff_even.mp ho⟩, by simp⟩
    have hcount_eq : ∀ (P : ℕ → Bool) (Q : {w // w ∈ 𝒢.vertices} → Prop) [DecidablePred Q],
        (∀ w : {x // x ∈ 𝒢.vertices}, P w.1 = true ↔ Q w) →
        (compList V (𝒢.snapshots.getD t.1 []) v.1).countP P =
          (Finset.univ.filter fun w : {x // x ∈ 𝒢.vertices} =>
            (𝒢.toTemporalGraph.snapshot t).connectedComponentMk w =
              (𝒢.toTemporalGraph.snapshot t).connectedComponentMk v ∧ Q w).card := by
      intro P Q _ hPQ
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hcomp_nodup.filter P)]
      refine Finset.card_bij (fun w hw => ⟨w, (hcomp_mem w).mp (List.mem_filter.mp
          (List.mem_toFinset.mp hw)).1 |>.1⟩) ?_ ?_ ?_
      · intro w hw
        have hf := List.mem_filter.mp (List.mem_toFinset.mp hw)
        have hc := (hcomp_mem w).mp hf.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hc.2, (hPQ ⟨w, hc.1⟩).mp hf.2⟩
      · intro w₁ _ w₂ _ heq
        exact congrArg Subtype.val heq
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(hcomp_mem w.1).mpr ⟨w.2, hw.1⟩, (hPQ w).mpr hw.2⟩), rfl⟩
    have hinit_eq : ∀ w : {x // x ∈ 𝒢.vertices},
        xor (S.any fun x => decide (x = Nat.pair w.1 t.1)) (isOddBool t.1) = initColor χ t w := by
      intro w
      rw [isOddBool_eq_decide_odd, initColor_apply]
      dsimp only [χ]
      congr 1
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, auxVertexEquiv_val]
      simp only [decide_eq_true_eq, exists_eq_right]
    have hagree := hcount_eq
      (fun w => decide (xor (S.any fun x => decide (x = Nat.pair w t.1)) (isOddBool t.1) =
        canonSnapColor V (𝒢.snapshots.getD t.1 []) w))
      (fun w => initColor χ t w = φ t w)
      (fun w => by
        simp only [decide_eq_true_eq, hinit_eq w]
        rfl)
    have hdisagree := hcount_eq
      (fun w => decide (xor (S.any fun x => decide (x = Nat.pair w t.1)) (isOddBool t.1) ≠
        canonSnapColor V (𝒢.snapshots.getD t.1 []) w))
      (fun w => initColor χ t w ≠ φ t w)
      (fun w => by
        simp only [decide_eq_true_eq, hinit_eq w]
        rfl)
    rw [hagree, hdisagree]
    change decide (xor (φ t v) _ = true) = xor (φ t v) _
    cases xor (φ t v) (decide (
      (Finset.univ.filter fun w : {x // x ∈ 𝒢.vertices} =>
        (𝒢.toTemporalGraph.snapshot t).connectedComponentMk w =
          (𝒢.toTemporalGraph.snapshot t).connectedComponentMk v ∧ initColor χ t w = φ t w).card <
      (Finset.univ.filter fun w : {x // x ∈ 𝒢.vertices} =>
        (𝒢.toTemporalGraph.snapshot t).connectedComponentMk w =
          (𝒢.toTemporalGraph.snapshot t).connectedComponentMk v ∧
          initColor χ t w ≠ φ t w).card)) <;> rfl
  refine ⟨(𝒢.isFeasibleTwoColoring_iff _).mpr ⟨by simp [liftAuxCut], fun t u v huv => ?_⟩, ?_⟩
  · rw [hcolor t u, hcolor t v]
    exact (rep.color t).valid huv
  · have hcost_eq : 𝒢.twoColoringListCost (liftAuxCut 𝒢 S) = rep.cost := by
      rw [EncodedTemporalGraph.twoColoringListCost_eq_seqCost, TemporalColoring.cost_eq_seqCost]
      congr 1
      funext t v
      exact hcolor t v
    rw [hcost_eq]
    have hbound := cost_repairedTemporalColoring_le 𝒢.toTemporalGraph φ χ
    have hiso : monoEdgeCount (auxiliaryGraph 𝒢.toTemporalGraph) χ =
        monoEdgeCount (buildAuxGraph 𝒢).induced (fun w => decide (w.1 ∈ S)) :=
      monoEdgeCount_comp_iso (buildAuxGraphIso 𝒢) (fun w => decide (w.1 ∈ S))
    rw [hiso] at hbound
    exact hbound

/-! ### Theorem 2: Approximation-Preserving Reduction and Approximation Transfer -/

/-- **Theorem 2 (`thm:approximating_budget`, approximation-preserving reduction,
`main.tex:425–434`)**: always-bipartite `2-TRec` reduces in polynomial time to `MinUnCut` with
approximation-factor blowup at most `2` (`Cslib.Complexity.ApproxPreservingReducible`). -/
theorem theorem_2_approxPreservingReducible :
    ApproxPreservingReducible minTwoTRecProblem minUnCutProblem
      encTemporalGraph encGraph (encList (encList encNat)) (encList encNat) (fun _ ρ => 2 * ρ) := by
  refine ⟨buildAuxGraph, liftAuxCut, computableInPolyTime_buildAuxGraph,
    computableInPolyTime_liftAuxCut, fun _ _ => trivial,
    fun 𝒢 S hBip _ => (liftAuxCut_feasible_and_cost_le 𝒢 hBip S).1,
    fun 𝒢 ρ S hBip _ hcost => ?_⟩
  rw [minUnCutProblem_cost, minUnCutProblem_opt] at hcost
  rw [minTwoTRecProblem_cost, minTwoTRecProblem_opt]
  have hlift := (liftAuxCut_feasible_and_cost_le 𝒢 hBip S).2
  have hopt_le : minUnCutCost (buildAuxGraph 𝒢).induced ≤ 𝒢.toTemporalGraph.minCost Bool := by
    rw [minUnCutCost_buildAuxGraph_eq]
    exact minUnCutCost_auxiliaryGraph_le_minCost 𝒢.toTemporalGraph hBip
  have hopt_ge : 𝒢.toTemporalGraph.minCost Bool ≤ 2 * minUnCutCost (buildAuxGraph 𝒢).induced := by
    rw [minUnCutCost_buildAuxGraph_eq]
    exact minCost_le_two_mul_minUnCutCost_auxiliaryGraph 𝒢.toTemporalGraph hBip
  by_cases h0 : minUnCutCost (buildAuxGraph 𝒢).induced = 0
  · have hmono0_r :
        (monoEdgeCount (buildAuxGraph 𝒢).induced (fun w => decide (w.1 ∈ S)) : ℝ) ≤ 0 := by
      simpa [h0] using hcost
    have hmono0 : monoEdgeCount (buildAuxGraph 𝒢).induced (fun w => decide (w.1 ∈ S)) = 0 := by
      exact_mod_cast le_antisymm hmono0_r (Nat.cast_nonneg _)
    have hlift0 : 𝒢.twoColoringListCost (liftAuxCut 𝒢 S) = 0 := by omega
    have hmin0 : 𝒢.toTemporalGraph.minCost Bool = 0 := by omega
    simp [hlift0, hmin0]
  · have hpos : (0 : ℝ) < (minUnCutCost (buildAuxGraph 𝒢).induced : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hnn : (0 : ℝ) ≤ ρ * (minUnCutCost (buildAuxGraph 𝒢).induced : ℝ) :=
      (Nat.cast_nonneg _).trans hcost
    have hρ_nonneg : 0 ≤ ρ := nonneg_of_mul_nonneg_left hnn hpos
    have hlift_r : (𝒢.twoColoringListCost (liftAuxCut 𝒢 S) : ℝ) ≤
        2 * (monoEdgeCount (buildAuxGraph 𝒢).induced (fun w => decide (w.1 ∈ S)) : ℝ) := by
      exact_mod_cast hlift
    have hopt_r : (minUnCutCost (buildAuxGraph 𝒢).induced : ℝ) ≤
        (𝒢.toTemporalGraph.minCost Bool : ℝ) := by
      exact_mod_cast hopt_le
    calc (𝒢.twoColoringListCost (liftAuxCut 𝒢 S) : ℝ)
        ≤ 2 * (monoEdgeCount (buildAuxGraph 𝒢).induced (fun w => decide (w.1 ∈ S)) : ℝ) := hlift_r
      _ ≤ 2 * (ρ * (minUnCutCost (buildAuxGraph 𝒢).induced : ℝ)) :=
          mul_le_mul_of_nonneg_left hcost (by norm_num)
      _ = (2 * ρ) * (minUnCutCost (buildAuxGraph 𝒢).induced : ℝ) := by ring
      _ ≤ (2 * ρ) * (𝒢.toTemporalGraph.minCost Bool : ℝ) :=
          mul_le_mul_of_nonneg_left hopt_r (by linarith)

/-- **Theorem 2 (`thm:approximating_budget`, explicit ratio transfer, `main.tex:425–434`)**:
any `MinUnCut` algorithm `A` achieving approximation ratio `ρ(m)` on `m`-vertex graphs lifts via
`buildAuxGraph` and `liftAuxCut` to an algorithm for always-bipartite `2-TRec` achieving ratio
`2 * ρ(n * T)`. -/
theorem theorem_2_approximating_budget_transfer
    {A : Cslib.Complexity.Graph → List ℕ} {ρ : ℕ → ℝ}
    (hρ_nonneg : ∀ m : ℕ, 0 ≤ ρ m)
    (hA : ∀ G : Cslib.Complexity.Graph,
      (monoEdgeCount G.induced (fun w => decide (w.1 ∈ A G)) : ℝ) ≤
        ρ (Fintype.card {w // w ∈ G.vertices}) * (minUnCutCost G.induced : ℝ)) :
    ∀ 𝒢 : EncodedTemporalGraph, 𝒢.toTemporalGraph.IsAlwaysBipartite →
      let S := liftAuxCut 𝒢 (A (buildAuxGraph 𝒢))
      𝒢.IsFeasibleTwoColoring S ∧
        (𝒢.twoColoringListCost S : ℝ) ≤
          2 * ρ (Fintype.card {w // w ∈ 𝒢.vertices} * 𝒢.snapshots.length) *
            (𝒢.toTemporalGraph.minCost Bool : ℝ) := by
  intro 𝒢 hBip
  have hlift := liftAuxCut_feasible_and_cost_le 𝒢 hBip (A (buildAuxGraph 𝒢))
  refine ⟨hlift.1, ?_⟩
  have hA_aux := hA (buildAuxGraph 𝒢)
  rw [card_buildAuxGraph_vertices 𝒢, minUnCutCost_buildAuxGraph_eq 𝒢] at hA_aux
  have hopt : (minUnCutCost (auxiliaryGraph 𝒢.toTemporalGraph) : ℝ) ≤
      (𝒢.toTemporalGraph.minCost Bool : ℝ) := by
    exact_mod_cast minUnCutCost_auxiliaryGraph_le_minCost 𝒢.toTemporalGraph hBip
  have hlift_r : (𝒢.twoColoringListCost (liftAuxCut 𝒢 (A (buildAuxGraph 𝒢))) : ℝ) ≤
      2 * (monoEdgeCount (buildAuxGraph 𝒢).induced
        (fun w => decide (w.1 ∈ A (buildAuxGraph 𝒢))) : ℝ) := by
    exact_mod_cast hlift.2
  have hnn : 0 ≤ ρ (Fintype.card {w // w ∈ 𝒢.vertices} * 𝒢.snapshots.length) :=
    hρ_nonneg _
  calc (𝒢.twoColoringListCost (liftAuxCut 𝒢 (A (buildAuxGraph 𝒢))) : ℝ)
      ≤ 2 * (monoEdgeCount (buildAuxGraph 𝒢).induced
          (fun w => decide (w.1 ∈ A (buildAuxGraph 𝒢))) : ℝ) := hlift_r
    _ ≤ 2 * (ρ (Fintype.card {w // w ∈ 𝒢.vertices} * 𝒢.snapshots.length) *
          (minUnCutCost (auxiliaryGraph 𝒢.toTemporalGraph) : ℝ)) :=
        mul_le_mul_of_nonneg_left hA_aux (by norm_num)
    _ = 2 * ρ (Fintype.card {w // w ∈ 𝒢.vertices} * 𝒢.snapshots.length) *
          (minUnCutCost (auxiliaryGraph 𝒢.toTemporalGraph) : ℝ) := by ring
    _ ≤ 2 * ρ (Fintype.card {w // w ∈ 𝒢.vertices} * 𝒢.snapshots.length) *
          (𝒢.toTemporalGraph.minCost Bool : ℝ) :=
        mul_le_mul_of_nonneg_left hopt (by linarith)

/-- Polynomial-time composition certificate for `theorem_2_approximating_budget_transfer`: if `A`
is polynomial-time computable, then so is `fun 𝒢 => liftAuxCut 𝒢 (A (buildAuxGraph 𝒢))`. -/
theorem theorem_2_polyTime_transfer {A : Cslib.Complexity.Graph → List ℕ}
    (hA : ComputableInPolyTime A encGraph (encList encNat)) :
    ComputableInPolyTime (fun 𝒢 => liftAuxCut 𝒢 (A (buildAuxGraph 𝒢)))
      encTemporalGraph (encList (encList encNat)) :=
  (computableInPolyTime_liftAuxCut.comp
    ((id' (encIn := encTemporalGraph)).prod (hA.comp computableInPolyTime_buildAuxGraph))).of_enc_eq
    fun _ => rfl

end Papers.arxiv_2511_20338
