module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.DagProtocol
public import Papers.arxiv_2506_24072.DagOrder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.FunProp

/-!
# Polynomial-Time Witness Verifier for `K`-Bounded Protocol Insecurity

This module defines the polynomial-size DAG attack certificate (`DagSessionWitness`,
`AttackWitness`), its canonical binary encoding (`encAttackWitness`) and total polynomial-time
decoder (`decoderAttackWitness`), and the polynomial-time verifier `insecurityCheck` for Section 3.4
of R Ramanujam, Vaishnavi Sundararajan, and S P Suresh, *Protocol insecurity with finitely many
sessions and XOR* (`arXiv:2506.24072`, `main.tex:755–764`).

Soundness, completeness, witness size bounds, and the main membership theorem
`dagKBoundedInsecurity K ∈ Cslib.Complexity.NP encDagProtocol` are established in
`Papers.arxiv_2506_24072.InsecurityNP`.

## Main definitions

* `Papers.arxiv_2506_24072.DagSessionWitness`, `AttackWitness`, `encAttackWitness`,
  `decoderAttackWitness`: encoded DAG certificate for a `K`-session attack.
* `Papers.arxiv_2506_24072.xorParity`: `GF(2)` parity fold for checking normalized XOR images.
* `Papers.arxiv_2506_24072.dpToSessCheck`, `sessionCheck`, `coherenceCheck`,
  `interleavingCheck`, `sigmaMapCheck`, `derivStepsCheck`, `insecurityCheck`: modular components of
  the polynomial-time NP verifier.

## Main results

* `Papers.arxiv_2506_24072.xorParity_eq_true_iff`: exact odd-count characterization of
  `xorParity`.
* `Papers.arxiv_2506_24072.computableInPolyTime_insecurityCheck`: native multi-tape
  polynomial-time certificate for `insecurityCheck K`.
-/

public section

namespace Papers.arxiv_2506_24072

open Turing.MultiTapeTM
open Cslib.Complexity

/-! ### Attack witness structures, encodings, and total polytime decoder -/

/-- Witness for one session `η = (R, τ)` in a `K`-bounded attack. -/
@[ext] structure DagSessionWitness where
  /-- Index of the chosen role in `dp.roles`. -/
  roleIdx : ℕ
  /-- Node-index homomorphism `dp.nodes → sessNodes` implementing `τ`. -/
  tauMap : List ℕ
  deriving DecidableEq

/-- Default fallback `DagSessionWitness` for total list indexing. -/
def defaultDagSessionWitness : DagSessionWitness := ⟨0, []⟩

/-- Canonical binary encoding of `DagSessionWitness`. -/
enc_structure encDagSessionWitness : DagSessionWitness where
  roleIdx : encNat, tauMap : (encList encNat)

/-- Total polynomial-time decoder for `encDagSessionWitness`. -/
def decoderDagSessionWitness : Decoder encDagSessionWitness :=
  Decoder.map (Decoder.pair Decoder.nat (Decoder.list Decoder.nat))
    (fun p => ⟨p.1, p.2⟩) (fun w => (w.roleIdx, w.tauMap)) (fun _ => rfl)
    (fun _ => encDagSessionWitness_apply _)

/-- Complete DAG certificate for a `K`-bounded protocol attack (`main.tex:755–764`). -/
@[ext] structure AttackWitness where
  /-- Shared hash-consed DAG containing `dp.nodes` and all session-instantiated terms. -/
  sessNodes : List DagNode
  /-- Total-order rank table under `Term.<` for `dp.nodes`. -/
  dpRank : List ℕ
  /-- Total-order rank table under `Term.<` for `sessNodes`. -/
  sessRank : List ℕ
  /-- Identity embedding `dp.nodes → sessNodes`. -/
  dpToSess : List ℕ
  /-- List of `K` session witnesses `(Rᵢ, τᵢ)`. -/
  sessions : List DagSessionWitness
  /-- Ground hash-consed DAG containing `st(nf(T_p σ*))` and `Term.name 1`. -/
  sigmaNodes : List DagNode
  /-- Homomorphism `sessNodes → sigmaNodes` implementing `t ↦ nf(σ*(t))` on `ξ`-reachable terms. -/
  sigmaMap : List ℕ
  /-- Interleaving schedule of `(sessionIdx, stepIdx)` pairs representing `ξ`. -/
  taggedXi : List (ℕ × ℕ)
  /-- Index of the revealed secret `Term.name 1` in `sigmaNodes`. -/
  secretIdx : ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `AttackWitness`. -/
enc_structure encAttackWitness : AttackWitness where
  sessNodes : (encList encDagNode),
  dpRank : (encList encNat),
  sessRank : (encList encNat),
  dpToSess : (encList encNat),
  sessions : (encList encDagSessionWitness),
  sigmaNodes : (encList encDagNode),
  sigmaMap : (encList encNat),
  taggedXi : (encList (encPair encNat encNat)),
  secretIdx : encNat

/-- Total polynomial-time decoder for `encAttackWitness`. -/
def decoderAttackWitness : Decoder encAttackWitness :=
  Decoder.map
    (Decoder.pair (Decoder.list decoderDagNode)
      (Decoder.pair (Decoder.list Decoder.nat)
        (Decoder.pair (Decoder.list Decoder.nat)
          (Decoder.pair (Decoder.list Decoder.nat)
            (Decoder.pair (Decoder.list decoderDagSessionWitness)
              (Decoder.pair (Decoder.list decoderDagNode)
                (Decoder.pair (Decoder.list Decoder.nat)
                  (Decoder.pair (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
                    Decoder.nat))))))))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
      p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩)
    (fun w => (w.sessNodes, (w.dpRank, (w.sessRank, (w.dpToSess, (w.sessions,
      (w.sigmaNodes, (w.sigmaMap, (w.taggedXi, w.secretIdx)))))))))
    (fun _ => rfl)
    (fun _ => encAttackWitness_apply _)

/-! ### Boolean XOR parity fold -/

/-- Boolean XOR step written in terms of `&&`, `||`, and equality with `false`. -/
def boolXorStep (a b : Bool) : Bool :=
  (a && decide (b = false)) || (decide (a = false) && b)

/-- Parity (XOR sum) of a list of Booleans. -/
def xorParity (bs : List Bool) : Bool :=
  bs.foldl boolXorStep false

private theorem boolXorStep_eq_xor (a b : Bool) : boolXorStep a b = xor a b := by
  cases a <;> cases b <;> rfl

theorem xorParity_eq_true_iff (bs : List Bool) :
    xorParity bs = true ↔ bs.count true % 2 = 1 := by
  have hgen : ∀ (l : List Bool) (acc : Bool),
      l.foldl boolXorStep acc = true ↔ (l.count true + if acc then 1 else 0) % 2 = 1 := by
    intro l
    induction l with
    | nil =>
      intro acc
      cases acc <;> simp
    | cons b rest ih =>
      intro acc
      rw [List.foldl_cons, ih, List.count_cons, boolXorStep_eq_xor]
      cases b <;> cases acc <;> simp; omega
  simpa [xorParity] using hgen bs false

/-! ### Verifier component predicates -/

/-- Check that `dpToSess` embeds `dpNodes` identically into `sessNodes`. -/
@[expose] def dpToSessCheck (dpNodes sessNodes : List DagNode) (dpToSess : List ℕ) : Bool :=
  decide (dpToSess.length = dpNodes.length) &&
  dpToSess.all (fun j => decide (j < sessNodes.length)) &&
  (List.range dpNodes.length).all (fun i =>
    let nd := dpNodes.getD i defaultDagNode
    let nd' := sessNodes.getD (dpToSess.getD i 0) defaultDagNode
    decide (nd'.tag = nd.tag) &&
    (if decide (nd.tag = 0) || decide (nd.tag = 1) then
      decide (nd'.arg1 = nd.arg1)
    else if decide (nd.tag = 2) then
      decide (nd'.arg1 = dpToSess.getD nd.arg1 0)
    else if decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5) then
      decide (nd'.arg1 = dpToSess.getD nd.arg1 0) &&
      decide (nd'.arg2 = dpToSess.getD nd.arg2 0)
    else
      decide (nd'.factors.length = nd.factors.length) &&
      nd.factors.all (fun f => nd'.factors.contains (dpToSess.getD f 0))))

/-- Check that a `DagSessionWitness` validly instantiates a role of `roles` from `dpNodes` into
`sessNodes`, preserving `Term.<` on XOR factors via `dpRank` and `sessRank`. -/
@[expose] def sessionCheck (dpNodes sessNodes : List DagNode) (dpRank sessRank : List ℕ)
    (roles : List DagRole) (sw : DagSessionWitness) : Bool :=
  let r := roles.getD sw.roleIdx defaultDagRole
  let reach := downClosure dpNodes (initMaskOfIndices dpNodes.length (roleStepIndices r.steps))
  decide (sw.roleIdx < roles.length) &&
  decide (sw.tauMap.length = dpNodes.length) &&
  sw.tauMap.all (fun j => decide (j < sessNodes.length)) &&
  (List.range dpNodes.length).all (fun i =>
    decide (reach.getD i false = false) ||
    let nd := dpNodes.getD i defaultDagNode
    let nd' := sessNodes.getD (sw.tauMap.getD i 0) defaultDagNode
    if decide (nd.tag = 0) then
      if isAgVarNode dpNodes r.steps i then decide (nd'.tag = 1) else decide (nd'.tag = 0)
    else if decide (nd.tag = 1) then
      decide (nd'.tag = 1) && decide (nd'.arg1 = nd.arg1)
    else if decide (nd.tag = 2) then
      decide (nd'.tag = 2) && decide (nd'.arg1 = sw.tauMap.getD nd.arg1 0)
    else if decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5) then
      decide (nd'.tag = nd.tag) &&
      decide (nd'.arg1 = sw.tauMap.getD nd.arg1 0) &&
      decide (nd'.arg2 = sw.tauMap.getD nd.arg2 0)
    else
      decide (nd'.tag = 6) &&
      decide (nd'.factors.length = nd.factors.length) &&
      nd.factors.all (fun f => nd'.factors.contains (sw.tauMap.getD f 0)) &&
      nd.factors.all (fun f₁ =>
        nd.factors.all (fun f₂ =>
          decide (decide (dpRank.getD f₁ 0 < dpRank.getD f₂ 0) = false) ||
          decide (sessRank.getD (sw.tauMap.getD f₁ 0) 0 <
            sessRank.getD (sw.tauMap.getD f₂ 0) 0))))

/-- All instantiated step node indices in `sessNodes` for one session witness. -/
@[expose] def sessionStepIndices (roles : List DagRole) (sw : DagSessionWitness) : List ℕ :=
  (roleStepIndices (roles.getD sw.roleIdx defaultDagRole).steps).map (fun i => sw.tauMap.getD i 0)

/-- Check pairwise session coherence (`vars(ρ_i τ_i) ∩ vars(ρ_j τ_j) = ∅` for `i ≠ j`). -/
@[expose] def coherenceCheck (sessNodes : List DagNode) (roles : List DagRole)
    (sessions : List DagSessionWitness) : Bool :=
  (List.range sessions.length).all (fun s₁ =>
    (List.range sessions.length).all (fun s₂ =>
      decide (s₁ = s₂) ||
      let cl₁ := downClosure sessNodes (initMaskOfIndices sessNodes.length
        (sessionStepIndices roles (sessions.getD s₁ defaultDagSessionWitness)))
      let cl₂ := downClosure sessNodes (initMaskOfIndices sessNodes.length
        (sessionStepIndices roles (sessions.getD s₂ defaultDagSessionWitness)))
      (List.range sessNodes.length).all (fun v =>
        decide ((sessNodes.getD v defaultDagNode).tag ≠ 0) ||
        decide (cl₁.getD v false = false) ||
        decide (cl₂.getD v false = false))))

/-- Check that `sessions.length = K` and `taggedXi` encodes a valid prefix interleaving of the `K`
sessions. -/
@[expose] def interleavingCheck (K : ℕ) (roles : List DagRole) (sessions : List DagSessionWitness)
    (taggedXi : List (ℕ × ℕ)) : Bool :=
  decide (sessions.length = K) &&
  (List.range taggedXi.length).all (fun p =>
    let e := taggedXi.getD p (0, 0)
    let r := roles.getD (sessions.getD e.1 defaultDagSessionWitness).roleIdx defaultDagRole
    decide (e.1 < K) &&
    decide (e.2 < r.steps.length) &&
    (List.range p).all (fun q =>
      let eq := taggedXi.getD q (0, 0)
      decide (eq.1 ≠ e.1) || decide (eq.2 < e.2)) &&
    (decide (e.2 = 0) ||
      (List.range p).any (fun q =>
        let eq := taggedXi.getD q (0, 0)
        decide (eq.1 = e.1) && decide (eq.2 + 1 = e.2))))

/-- Instantiated `(recvIdx, sendIdx)` in `sessNodes` for one tagged interleaving event `(s, m)`. -/
@[expose] def xiStepIndex (roles : List DagRole) (sessions : List DagSessionWitness)
    (e : ℕ × ℕ) : ℕ × ℕ :=
  let sw := sessions.getD e.1 defaultDagSessionWitness
  let r := roles.getD sw.roleIdx defaultDagRole
  let st := r.steps.getD e.2 (0, 0)
  (sw.tauMap.getD st.1 0, sw.tauMap.getD st.2 0)

/-- All `sessNodes` root indices needed for `initKnowledge ∪ stepTerms ξ`. -/
@[expose] def xiAllSessIndices (dpInit dpToSess : List ℕ) (roles : List DagRole)
    (sessions : List DagSessionWitness) (taggedXi : List (ℕ × ℕ)) : List ℕ :=
  dpInit.map (fun i => dpToSess.getD i 0) ++
  taggedXi.map (fun e => (xiStepIndex roles sessions e).1) ++
  taggedXi.map (fun e => (xiStepIndex roles sessions e).2)

/-- Standard-factor indicator with binary node index `k`, clamped by `min nodes.length k` for
polynomial-time binary-to-unary conversion. -/
def hasStdFactorBin (nodes : List DagNode) (k r : ℕ) : Bool :=
  hasStdFactor nodes (min nodes.length k) r

theorem hasStdFactorBin_eq_hasStdFactor (nodes : List DagNode) {k r : ℕ}
    (hk : k < nodes.length) :
    hasStdFactorBin nodes k r = hasStdFactor nodes k r := by
  simp [hasStdFactorBin, Nat.min_eq_right (le_of_lt hk)]

/-- Check that `sigmaNodes` is a well-formed ground DAG and `sigmaMap` implements
`t ↦ nf(σ*(t))` on all nodes marked by `xiReach`. -/
@[expose] def sigmaMapCheck (sessNodes sigmaNodes : List DagNode) (xiReach : List Bool)
    (sigmaMap : List ℕ) : Bool :=
  dagWellFormedBool sigmaNodes &&
  (List.range sigmaNodes.length).all (fun k =>
    decide ((sigmaNodes.getD k defaultDagNode).tag ≠ 0)) &&
  decide (sigmaMap.length = sessNodes.length) &&
  sigmaMap.all (fun k => decide (k < sigmaNodes.length)) &&
  (List.range sessNodes.length).all (fun j =>
    decide (xiReach.getD j false = false) ||
    let nd := sessNodes.getD j defaultDagNode
    let k := sigmaMap.getD j 0
    let nd' := sigmaNodes.getD k defaultDagNode
    if decide (nd.tag = 0) then
      true
    else if decide (nd.tag = 1) then
      decide (nd'.tag = 1) && decide (nd'.arg1 = nd.arg1)
    else if decide (nd.tag = 2) then
      decide (nd'.tag = 2) && decide (nd'.arg1 = sigmaMap.getD nd.arg1 0)
    else if decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5) then
      decide (nd'.tag = nd.tag) &&
      decide (nd'.arg1 = sigmaMap.getD nd.arg1 0) &&
      decide (nd'.arg2 = sigmaMap.getD nd.arg2 0)
    else
      (List.range sigmaNodes.length).all (fun r =>
        decide (hasStdFactorBin sigmaNodes k r =
          xorParity (nd.factors.map (fun f =>
            hasStdFactorBin sigmaNodes (sigmaMap.getD f 0) r)))))

/-- Check Dolev–Yao derivability of every receive step in `taggedXi` and of `Term.name 1` at
`secretIdx` in `sigmaNodes`. -/
@[expose] def derivStepsCheck (dpInit dpToSess : List ℕ) (roles : List DagRole)
    (sessions : List DagSessionWitness) (sigmaNodes : List DagNode) (sigmaMap : List ℕ)
    (taggedXi : List (ℕ × ℕ)) (secretIdx : ℕ) : Bool :=
  let initSigma := dpInit.map (fun i => sigmaMap.getD (dpToSess.getD i 0) 0)
  let sendSigma := taggedXi.map (fun e => sigmaMap.getD (xiStepIndex roles sessions e).2 0)
  let recvSigma := taggedXi.map (fun e => sigmaMap.getD (xiStepIndex roles sessions e).1 0)
  decide (secretIdx < sigmaNodes.length) &&
  decide ((sigmaNodes.getD secretIdx defaultDagNode).tag = 1) &&
  decide ((sigmaNodes.getD secretIdx defaultDagNode).arg1 = 1) &&
  (List.range taggedXi.length).all (fun p =>
    let prem := initSigma ++ (List.range p).map (fun q => sendSigma.getD q 0)
    derivCheckCore ((sigmaNodes, prem), recvSigma.getD p 0)) &&
  derivCheckCore ((sigmaNodes, initSigma ++ sendSigma), secretIdx)

/-- Complete polynomial-time NP verifier for `K`-bounded protocol insecurity (`main.tex:755–764`).
-/
@[expose] def insecurityCheck (K : ℕ) (p : DagProtocol × AttackWitness) : Bool :=
  let dp := p.1
  let w := p.2
  let xiRoots := xiAllSessIndices dp.initKnowledge w.dpToSess dp.roles w.sessions w.taggedXi
  let xiReach := downClosure w.sessNodes (initMaskOfIndices w.sessNodes.length xiRoots)
  protWellFormedBool dp &&
  dagWellFormedBool w.sessNodes &&
  dagRankCheck dp.nodes w.dpRank &&
  dagRankCheck w.sessNodes w.sessRank &&
  dpToSessCheck dp.nodes w.sessNodes w.dpToSess &&
  w.sessions.all (fun sw => sessionCheck dp.nodes w.sessNodes w.dpRank w.sessRank dp.roles sw) &&
  coherenceCheck w.sessNodes dp.roles w.sessions &&
  interleavingCheck K dp.roles w.sessions w.taggedXi &&
  sigmaMapCheck w.sessNodes w.sigmaNodes xiReach w.sigmaMap &&
  derivStepsCheck dp.initKnowledge w.dpToSess dp.roles w.sessions w.sigmaNodes w.sigmaMap
    w.taggedXi w.secretIdx

/-! ### Semantic characterization lemmas -/

theorem sessionStepIndices_eq (roles : List DagRole) (sw : DagSessionWitness) :
    sessionStepIndices roles sw =
      (roleStepIndices (roles.getD sw.roleIdx defaultDagRole).steps).map
        (fun i => sw.tauMap.getD i 0) := rfl

theorem xiStepIndex_eq (roles : List DagRole) (sessions : List DagSessionWitness) (e : ℕ × ℕ) :
    xiStepIndex roles sessions e =
      let sw := sessions.getD e.1 defaultDagSessionWitness
      let r := roles.getD sw.roleIdx defaultDagRole
      let st := r.steps.getD e.2 (0, 0)
      (sw.tauMap.getD st.1 0, sw.tauMap.getD st.2 0) := rfl

theorem xiAllSessIndices_eq (dpInit dpToSess : List ℕ) (roles : List DagRole)
    (sessions : List DagSessionWitness) (taggedXi : List (ℕ × ℕ)) :
    xiAllSessIndices dpInit dpToSess roles sessions taggedXi =
      dpInit.map (fun i => dpToSess.getD i 0) ++
      taggedXi.map (fun e => (xiStepIndex roles sessions e).1) ++
      taggedXi.map (fun e => (xiStepIndex roles sessions e).2) := rfl

theorem dpToSessCheck_eq_true_iff (dpNodes sessNodes : List DagNode) (dpToSess : List ℕ) :
    dpToSessCheck dpNodes sessNodes dpToSess = true ↔
      dpToSess.length = dpNodes.length ∧
      (∀ j ∈ dpToSess, j < sessNodes.length) ∧
      ∀ i < dpNodes.length,
        let nd := dpNodes.getD i defaultDagNode
        let nd' := sessNodes.getD (dpToSess.getD i 0) defaultDagNode
        nd'.tag = nd.tag ∧
        (if decide (nd.tag = 0) || decide (nd.tag = 1) then
          decide (nd'.arg1 = nd.arg1)
        else if decide (nd.tag = 2) then
          decide (nd'.arg1 = dpToSess.getD nd.arg1 0)
        else if decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5) then
          decide (nd'.arg1 = dpToSess.getD nd.arg1 0) &&
          decide (nd'.arg2 = dpToSess.getD nd.arg2 0)
        else
          decide (nd'.factors.length = nd.factors.length) &&
          nd.factors.all (fun f => nd'.factors.contains (dpToSess.getD f 0))) = true := by
  simp only [dpToSessCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc]

theorem sessionCheck_eq_true_iff (dpNodes sessNodes : List DagNode) (dpRank sessRank : List ℕ)
    (roles : List DagRole) (sw : DagSessionWitness) :
    sessionCheck dpNodes sessNodes dpRank sessRank roles sw = true ↔
      let r := roles.getD sw.roleIdx defaultDagRole
      let reach := downClosure dpNodes (initMaskOfIndices dpNodes.length (roleStepIndices r.steps))
      sw.roleIdx < roles.length ∧
      sw.tauMap.length = dpNodes.length ∧
      (∀ j ∈ sw.tauMap, j < sessNodes.length) ∧
      ∀ i < dpNodes.length,
        reach.getD i false = false ∨
        (let nd := dpNodes.getD i defaultDagNode
         let nd' := sessNodes.getD (sw.tauMap.getD i 0) defaultDagNode
         (if decide (nd.tag = 0) then
           if isAgVarNode dpNodes r.steps i then decide (nd'.tag = 1) else decide (nd'.tag = 0)
          else if decide (nd.tag = 1) then
           decide (nd'.tag = 1) && decide (nd'.arg1 = nd.arg1)
          else if decide (nd.tag = 2) then
           decide (nd'.tag = 2) && decide (nd'.arg1 = sw.tauMap.getD nd.arg1 0)
          else if decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5) then
           decide (nd'.tag = nd.tag) &&
           decide (nd'.arg1 = sw.tauMap.getD nd.arg1 0) &&
           decide (nd'.arg2 = sw.tauMap.getD nd.arg2 0)
          else
           decide (nd'.tag = 6) &&
           decide (nd'.factors.length = nd.factors.length) &&
           nd.factors.all (fun f => nd'.factors.contains (sw.tauMap.getD f 0)) &&
           nd.factors.all (fun f₁ =>
             nd.factors.all (fun f₂ =>
               decide (decide (dpRank.getD f₁ 0 < dpRank.getD f₂ 0) = false) ||
               decide (sessRank.getD (sw.tauMap.getD f₁ 0) 0 <
                 sessRank.getD (sw.tauMap.getD f₂ 0) 0)))) = true) := by
  simp only [sessionCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc]

theorem coherenceCheck_eq_true_iff (sessNodes : List DagNode) (roles : List DagRole)
    (sessions : List DagSessionWitness) :
    coherenceCheck sessNodes roles sessions = true ↔
      ∀ s₁ < sessions.length, ∀ s₂ < sessions.length, s₁ = s₂ ∨
        let cl₁ := downClosure sessNodes (initMaskOfIndices sessNodes.length
          (sessionStepIndices roles (sessions.getD s₁ defaultDagSessionWitness)))
        let cl₂ := downClosure sessNodes (initMaskOfIndices sessNodes.length
          (sessionStepIndices roles (sessions.getD s₂ defaultDagSessionWitness)))
        ∀ v < sessNodes.length,
          (sessNodes.getD v defaultDagNode).tag ≠ 0 ∨
          cl₁.getD v false = false ∨ cl₂.getD v false = false := by
  simp only [coherenceCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    or_assoc]

theorem interleavingCheck_eq_true_iff (K : ℕ) (roles : List DagRole)
    (sessions : List DagSessionWitness) (taggedXi : List (ℕ × ℕ)) :
    interleavingCheck K roles sessions taggedXi = true ↔
      sessions.length = K ∧
      ∀ p < taggedXi.length,
        let e := taggedXi.getD p (0, 0)
        let r := roles.getD (sessions.getD e.1 defaultDagSessionWitness).roleIdx defaultDagRole
        e.1 < K ∧ e.2 < r.steps.length ∧
        (∀ q < p, (taggedXi.getD q (0, 0)).1 ≠ e.1 ∨ (taggedXi.getD q (0, 0)).2 < e.2) ∧
        (e.2 = 0 ∨ ∃ q < p, (taggedXi.getD q (0, 0)).1 = e.1 ∧
          (taggedXi.getD q (0, 0)).2 + 1 = e.2) := by
  simp only [interleavingCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_range, decide_eq_true_eq, and_assoc]

theorem sigmaMapCheck_eq_true_iff (sessNodes sigmaNodes : List DagNode) (xiReach : List Bool)
    (sigmaMap : List ℕ) :
    sigmaMapCheck sessNodes sigmaNodes xiReach sigmaMap = true ↔
      DagWellFormed sigmaNodes ∧
      (∀ k < sigmaNodes.length, (sigmaNodes.getD k defaultDagNode).tag ≠ 0) ∧
      sigmaMap.length = sessNodes.length ∧
      (∀ k ∈ sigmaMap, k < sigmaNodes.length) ∧
      ∀ j < sessNodes.length,
        xiReach.getD j false = false ∨
        (let nd := sessNodes.getD j defaultDagNode
         let k := sigmaMap.getD j 0
         let nd' := sigmaNodes.getD k defaultDagNode
         (if decide (nd.tag = 0) then true
          else if decide (nd.tag = 1) then
            decide (nd'.tag = 1) && decide (nd'.arg1 = nd.arg1)
          else if decide (nd.tag = 2) then
            decide (nd'.tag = 2) && decide (nd'.arg1 = sigmaMap.getD nd.arg1 0)
          else if decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5) then
            decide (nd'.tag = nd.tag) &&
            decide (nd'.arg1 = sigmaMap.getD nd.arg1 0) &&
            decide (nd'.arg2 = sigmaMap.getD nd.arg2 0)
          else
            (List.range sigmaNodes.length).all (fun r =>
              decide (hasStdFactorBin sigmaNodes k r =
                xorParity (nd.factors.map (fun f =>
                  hasStdFactorBin sigmaNodes (sigmaMap.getD f 0) r))))) = true) := by
  simp only [sigmaMapCheck, dagWellFormed_iff_bool, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, and_assoc]

theorem derivStepsCheck_eq_true_iff (dpInit dpToSess : List ℕ) (roles : List DagRole)
    (sessions : List DagSessionWitness) (sigmaNodes : List DagNode) (sigmaMap : List ℕ)
    (taggedXi : List (ℕ × ℕ)) (secretIdx : ℕ) :
    derivStepsCheck dpInit dpToSess roles sessions sigmaNodes sigmaMap taggedXi secretIdx = true ↔
      let initSigma := dpInit.map (fun i => sigmaMap.getD (dpToSess.getD i 0) 0)
      let sendSigma := taggedXi.map (fun e => sigmaMap.getD (xiStepIndex roles sessions e).2 0)
      let recvSigma := taggedXi.map (fun e => sigmaMap.getD (xiStepIndex roles sessions e).1 0)
      secretIdx < sigmaNodes.length ∧
      (sigmaNodes.getD secretIdx defaultDagNode).tag = 1 ∧
      (sigmaNodes.getD secretIdx defaultDagNode).arg1 = 1 ∧
      (∀ p < taggedXi.length,
        derivCheckCore ((sigmaNodes,
          initSigma ++ (List.range p).map (fun q => sendSigma.getD q 0)),
          recvSigma.getD p 0) = true) ∧
      derivCheckCore ((sigmaNodes, initSigma ++ sendSigma), secretIdx) = true := by
  simp only [derivStepsCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, and_assoc]

theorem insecurityCheck_eq_true_iff (K : ℕ) (dp : DagProtocol) (w : AttackWitness) :
    insecurityCheck K (dp, w) = true ↔
      let xiRoots := xiAllSessIndices dp.initKnowledge w.dpToSess dp.roles w.sessions w.taggedXi
      let xiReach := downClosure w.sessNodes (initMaskOfIndices w.sessNodes.length xiRoots)
      protWellFormedBool dp = true ∧
      DagWellFormed w.sessNodes ∧
      dagRankCheck dp.nodes w.dpRank = true ∧
      dagRankCheck w.sessNodes w.sessRank = true ∧
      dpToSessCheck dp.nodes w.sessNodes w.dpToSess = true ∧
      (∀ sw ∈ w.sessions,
        sessionCheck dp.nodes w.sessNodes w.dpRank w.sessRank dp.roles sw = true) ∧
      coherenceCheck w.sessNodes dp.roles w.sessions = true ∧
      interleavingCheck K dp.roles w.sessions w.taggedXi = true ∧
      sigmaMapCheck w.sessNodes w.sigmaNodes xiReach w.sigmaMap = true ∧
      derivStepsCheck dp.initKnowledge w.dpToSess dp.roles w.sessions w.sigmaNodes w.sigmaMap
        w.taggedXi w.secretIdx = true := by
  simp only [insecurityCheck, dagWellFormed_iff_bool, Bool.and_eq_true, List.all_eq_true,
    and_assoc]

/-! ### Native multi-tape polynomial-time certificates -/

open ComputableInPolyTime

private theorem dagNode_fields_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → DagNode}
    (hf : ComputableInPolyTime f enc encDagNode) :
    ComputableInPolyTime (fun x => (f x).tag) enc encNat ∧
    ComputableInPolyTime (fun x => (f x).arg1) enc encNat ∧
    ComputableInPolyTime (fun x => (f x).arg2) enc encNat ∧
    ComputableInPolyTime (fun x => (f x).factors) enc (encList encNat) :=
  ⟨encDagNode_tag_polyTime hf, encDagNode_arg1_polyTime hf,
   encDagNode_arg2_polyTime hf, encDagNode_factors_polyTime hf⟩

/-- Computing `xorParity` is computable in polynomial time. -/
theorem computableInPolyTime_xorParity :
    ComputableInPolyTime xorParity encBits encBool := by
  have hstep : ComputableInPolyTime (fun p : Bool × Bool => boolXorStep p.1 p.2)
      (encPair encBool encBool) encBool := by
    have h1 := fst encBool encBool
    have h2 := snd encBool encBool
    have hbody := (h1.bool_and' (decide_eq' h2 (const false))).bool_or'
      ((decide_eq' h1 (const false)).bool_and' h2)
    convert hbody using 1
    funext a
    simp only [boolXorStep]
  have hfold := foldl_of_bounded_growth (encA := encBool) (encL := encBits) (encB := encBool)
    (id' (encIn := encBits)) (const false) hstep (growth := 0) (fun _ _ => le_rfl)
  convert hfold using 1
  funext bs
  simp only [xorParity]

/-- Computing `hasStdFactorBin` is computable in polynomial time for binary node index `k` and
unary factor index `r`. -/
theorem computableInPolyTime_hasStdFactorBin :
    ComputableInPolyTime (fun p : (List DagNode × ℕ) × ℕ => hasStdFactorBin p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagNode) encNat) encUnary) encBool := by
  let encIn := encPair (encPair (encList encDagNode) encNat) encUnary
  have hnodes : ComputableInPolyTime
      (fun p : (List DagNode × ℕ) × ℕ => p.1.1) encIn (encList encDagNode) :=
    (fst _ _).comp (fst _ _)
  have hk : ComputableInPolyTime
      (fun p : (List DagNode × ℕ) × ℕ => p.1.2) encIn encNat :=
    (snd _ _).comp (fst _ _)
  have hr : ComputableInPolyTime
      (fun p : (List DagNode × ℕ) × ℕ => p.2) encIn encUnary :=
    snd _ _
  have hlen := (length_list encDagNode).comp hnodes
  have hmin := binary_min_unary.comp (hlen.prod hk)
  have hres := computableInPolyTime_hasStdFactor.comp ((hnodes.prod hmin).prod hr)
  convert hres using 1
  funext p
  simp only [hasStdFactorBin, Function.comp_apply]

/-- Computing `dpToSessCheck` is computable in polynomial time. -/
theorem computableInPolyTime_dpToSessCheck :
    ComputableInPolyTime
      (fun p : (List DagNode × List DagNode) × List ℕ => dpToSessCheck p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagNode) (encList encDagNode)) (encList encNat)) encBool := by
  let encIn := encPair (encPair (encList encDagNode) (encList encDagNode)) (encList encNat)
  have hdp : ComputableInPolyTime
      (fun p : (List DagNode × List DagNode) × List ℕ => p.1.1) encIn (encList encDagNode) :=
    (fst _ _).comp (fst _ _)
  have hsess : ComputableInPolyTime
      (fun p : (List DagNode × List DagNode) × List ℕ => p.1.2) encIn (encList encDagNode) :=
    (snd _ _).comp (fst _ _)
  have hmap : ComputableInPolyTime
      (fun p : (List DagNode × List DagNode) × List ℕ => p.2) encIn (encList encNat) :=
    snd _ _
  have hdplen := (length_list encDagNode).comp hdp
  have hsesslen := (length_list encDagNode).comp hsess
  have hmaplen := (length_list encNat).comp hmap
  have h1 := decide_eq' (unary_to_binary.comp hmaplen) (unary_to_binary.comp hdplen)
  have h2 : ComputableInPolyTime
      (fun p : (List DagNode × List DagNode) × List ℕ =>
        p.2.all (fun j => decide (j < p.1.2.length))) encIn encBool := by
    refine allWithInput hmap ?_
    exact binary_lt' (snd encIn encNat) (unary_to_binary.comp (hsesslen.comp (fst encIn encNat)))
  have h3 : ComputableInPolyTime
      (fun p : (List DagNode × List DagNode) × List ℕ =>
        (List.range p.1.1.length).all (fun i =>
          let nd := p.1.1.getD i defaultDagNode
          let nd' := p.1.2.getD (p.2.getD i 0) defaultDagNode
          decide (nd'.tag = nd.tag) &&
          (if decide (nd.tag = 0) || decide (nd.tag = 1) then
            decide (nd'.arg1 = nd.arg1)
          else if decide (nd.tag = 2) then
            decide (nd'.arg1 = p.2.getD nd.arg1 0)
          else if decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5) then
            decide (nd'.arg1 = p.2.getD nd.arg1 0) &&
            decide (nd'.arg2 = p.2.getD nd.arg2 0)
          else
            decide (nd'.factors.length = nd.factors.length) &&
            nd.factors.all (fun f => nd'.factors.contains (p.2.getD f 0)))))
      encIn encBool := by
    refine allWithInput (range.comp hdplen) ?_
    let encQ := encPair encIn encUnary
    have hdpq := hdp.comp (fst encIn encUnary)
    have hsessq := hsess.comp (fst encIn encUnary)
    have hmapq := hmap.comp (fst encIn encUnary)
    have hi : ComputableInPolyTime
        (fun q : ((List DagNode × List DagNode) × List ℕ) × ℕ => q.2) encQ encUnary :=
      snd encIn encUnary
    have hnd := listGetDWithInput hdpq hi defaultDagNode
    have hj := listGetDWithInput hmapq hi 0
    have hnd' := listGetD_binary (encA := encDagNode) defaultDagNode hsessq hj
    obtain ⟨htag, ha1, ha2, hfac⟩ := dagNode_fields_polyTime hnd
    obtain ⟨htag', ha1', ha2', hfac'⟩ := dagNode_fields_polyTime hnd'
    have hma1 := listGetD_binary (encA := encNat) 0 hmapq ha1
    have hma2 := listGetD_binary (encA := encNat) 0 hmapq ha2
    have hfacLen := decide_eq'
      (unary_to_binary.comp ((length_list encNat).comp hfac'))
      (unary_to_binary.comp ((length_list encNat).comp hfac))
    have hfacMem : ComputableInPolyTime
        (fun q : ((List DagNode × List DagNode) × List ℕ) × ℕ =>
          (q.1.1.1.getD q.2 defaultDagNode).factors.all (fun f =>
            (q.1.1.2.getD (q.1.2.getD q.2 0) defaultDagNode).factors.contains (q.1.2.getD f 0)))
        encQ encBool := by
      refine allWithInput hfac ?_
      have hmf := listGetD_binary (encA := encNat) 0
        (hmapq.comp (fst encQ encNat)) (snd encQ encNat)
      have hres := contains (hfac'.comp (fst encQ encNat)) hmf
      convert hres using 1
      funext x
      simp only [Function.comp_apply]
    have hc01 := (decide_eq' htag (const 0)).bool_or' (decide_eq' htag (const 1))
    have hc2 := decide_eq' htag (const 2)
    have hc345 := ((decide_eq' htag (const 3)).bool_or' (decide_eq' htag (const 4))).bool_or'
      (decide_eq' htag (const 5))
    have hb01 := decide_eq' ha1' ha1
    have hb2 := decide_eq' ha1' hma1
    have hb345 := (decide_eq' ha1' hma1).bool_and' (decide_eq' ha2' hma2)
    have hb6 := hfacLen.bool_and' hfacMem
    have hite := ite' hc01 hb01 (ite' hc2 hb2 (ite' hc345 hb345 hb6))
    have hbody := (decide_eq' htag' htag).bool_and' hite
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have hall := (h1.bool_and' h2).bool_and' h3
  convert hall using 1
  funext p
  simp only [dpToSessCheck, Function.comp_apply]

/-- Computing `sessionCheck` is computable in polynomial time. -/
theorem computableInPolyTime_sessionCheck :
    ComputableInPolyTime
      (fun p : (((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
          DagSessionWitness =>
        sessionCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encList encDagNode) (encList encDagNode))
          (encPair (encList encNat) (encList encNat))) (encList encDagRole))
        encDagSessionWitness) encBool := by
  let encIn := encPair
    (encPair (encPair (encPair (encList encDagNode) (encList encDagNode))
      (encPair (encList encNat) (encList encNat))) (encList encDagRole))
    encDagSessionWitness
  have hdp : ComputableInPolyTime
      (fun p : (((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
          DagSessionWitness => p.1.1.1.1)
      encIn (encList encDagNode) := (((fst _ _).comp (fst _ _)).comp (fst _ _)).comp (fst _ _)
  have hsess : ComputableInPolyTime
      (fun p : (((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
          DagSessionWitness => p.1.1.1.2)
      encIn (encList encDagNode) := (((snd _ _).comp (fst _ _)).comp (fst _ _)).comp (fst _ _)
  have hdpR : ComputableInPolyTime
      (fun p : (((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
          DagSessionWitness => p.1.1.2.1)
      encIn (encList encNat) := (((fst _ _).comp (snd _ _)).comp (fst _ _)).comp (fst _ _)
  have hsessR : ComputableInPolyTime
      (fun p : (((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
          DagSessionWitness => p.1.1.2.2)
      encIn (encList encNat) := (((snd _ _).comp (snd _ _)).comp (fst _ _)).comp (fst _ _)
  have hroles : ComputableInPolyTime
      (fun p : (((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
          DagSessionWitness => p.1.2)
      encIn (encList encDagRole) := (snd _ _).comp (fst _ _)
  have hsw : ComputableInPolyTime
      (fun p : (((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
          DagSessionWitness => p.2)
      encIn encDagSessionWitness := snd _ _
  have hrIdx := encDagSessionWitness_roleIdx_polyTime hsw
  have htau := encDagSessionWitness_tauMap_polyTime hsw
  have hr := listGetD_binary (encA := encDagRole) defaultDagRole hroles hrIdx
  have hrSteps := encDagRole_steps_polyTime hr
  have hdplen := (length_list encDagNode).comp hdp
  have hsesslen := (length_list encDagNode).comp hsess
  have hroleslen := (length_list encDagRole).comp hroles
  have htaulen := (length_list encNat).comp htau
  have hreach := computableInPolyTime_downClosure.comp
    (hdp.prod (computableInPolyTime_initMaskOfIndices.comp
      (hdplen.prod (computableInPolyTime_roleStepIndices.comp hrSteps))))
  have h1 := binary_lt' hrIdx (unary_to_binary.comp hroleslen)
  have h2 := decide_eq' (unary_to_binary.comp htaulen) (unary_to_binary.comp hdplen)
  have h3 : ComputableInPolyTime
      (fun p : (((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
          DagSessionWitness =>
        p.2.tauMap.all (fun j => decide (j < p.1.1.1.2.length))) encIn encBool := by
    refine allWithInput htau ?_
    exact binary_lt' (snd encIn encNat) (unary_to_binary.comp (hsesslen.comp (fst encIn encNat)))
  have h4 : ComputableInPolyTime
      (fun p : (((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
          DagSessionWitness =>
        let r := p.1.2.getD p.2.roleIdx defaultDagRole
        let reach := downClosure p.1.1.1.1
          (initMaskOfIndices p.1.1.1.1.length (roleStepIndices r.steps))
        (List.range p.1.1.1.1.length).all (fun i =>
          decide (reach.getD i false = false) ||
          let nd := p.1.1.1.1.getD i defaultDagNode
          let nd' := p.1.1.1.2.getD (p.2.tauMap.getD i 0) defaultDagNode
          if decide (nd.tag = 0) then
            if isAgVarNode p.1.1.1.1 r.steps i then decide (nd'.tag = 1) else decide (nd'.tag = 0)
          else if decide (nd.tag = 1) then
            decide (nd'.tag = 1) && decide (nd'.arg1 = nd.arg1)
          else if decide (nd.tag = 2) then
            decide (nd'.tag = 2) && decide (nd'.arg1 = p.2.tauMap.getD nd.arg1 0)
          else if decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5) then
            decide (nd'.tag = nd.tag) &&
            decide (nd'.arg1 = p.2.tauMap.getD nd.arg1 0) &&
            decide (nd'.arg2 = p.2.tauMap.getD nd.arg2 0)
          else
            decide (nd'.tag = 6) &&
            decide (nd'.factors.length = nd.factors.length) &&
            nd.factors.all (fun f => nd'.factors.contains (p.2.tauMap.getD f 0)) &&
            nd.factors.all (fun f₁ =>
              nd.factors.all (fun f₂ =>
                decide (decide (p.1.1.2.1.getD f₁ 0 < p.1.1.2.1.getD f₂ 0) = false) ||
                decide (p.1.1.2.2.getD (p.2.tauMap.getD f₁ 0) 0 <
                  p.1.1.2.2.getD (p.2.tauMap.getD f₂ 0) 0)))))
      encIn encBool := by
    refine allWithInput (range.comp hdplen) ?_
    let encQ := encPair encIn encUnary
    have hdpq := hdp.comp (fst encIn encUnary)
    have hsessq := hsess.comp (fst encIn encUnary)
    have hdpRq := hdpR.comp (fst encIn encUnary)
    have hsessRq := hsessR.comp (fst encIn encUnary)
    have htauq := htau.comp (fst encIn encUnary)
    have hrStepsq := hrSteps.comp (fst encIn encUnary)
    have hreachq := hreach.comp (fst encIn encUnary)
    have hi : ComputableInPolyTime
        (fun q : ((((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
            DagSessionWitness) × ℕ => q.2)
        encQ encUnary := snd encIn encUnary
    have hreachBit := (listGetD (encA := encBool) (encL := encBits) false).comp (hreachq.prod hi)
    have hnd := listGetDWithInput hdpq hi defaultDagNode
    have hj := listGetDWithInput htauq hi 0
    have hnd' := listGetD_binary (encA := encDagNode) defaultDagNode hsessq hj
    obtain ⟨htag, ha1, ha2, hfac⟩ := dagNode_fields_polyTime hnd
    obtain ⟨htag', ha1', ha2', hfac'⟩ := dagNode_fields_polyTime hnd'
    have hma1 := listGetD_binary (encA := encNat) 0 htauq ha1
    have hma2 := listGetD_binary (encA := encNat) 0 htauq ha2
    have hfacLen := decide_eq'
      (unary_to_binary.comp ((length_list encNat).comp hfac'))
      (unary_to_binary.comp ((length_list encNat).comp hfac))
    have hfacMem : ComputableInPolyTime
        (fun q : ((((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
            DagSessionWitness) × ℕ =>
          (q.1.1.1.1.1.getD q.2 defaultDagNode).factors.all (fun f =>
            (q.1.1.1.1.2.getD (q.1.2.tauMap.getD q.2 0) defaultDagNode).factors.contains
              (q.1.2.tauMap.getD f 0)))
        encQ encBool := by
      refine allWithInput hfac ?_
      have hmf := listGetD_binary (encA := encNat) 0
        (htauq.comp (fst encQ encNat)) (snd encQ encNat)
      have hres := contains (hfac'.comp (fst encQ encNat)) hmf
      convert hres using 1
      funext x
      simp only [Function.comp_apply]
    have hfacOrd : ComputableInPolyTime
        (fun q : ((((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
            DagSessionWitness) × ℕ =>
          (q.1.1.1.1.1.getD q.2 defaultDagNode).factors.all (fun f₁ =>
            (q.1.1.1.1.1.getD q.2 defaultDagNode).factors.all (fun f₂ =>
              decide (decide (q.1.1.1.2.1.getD f₁ 0 < q.1.1.1.2.1.getD f₂ 0) = false) ||
              decide (q.1.1.1.2.2.getD (q.1.2.tauMap.getD f₁ 0) 0 <
                q.1.1.1.2.2.getD (q.1.2.tauMap.getD f₂ 0) 0))))
        encQ encBool := by
      refine allWithInput hfac ?_
      let encF₁ := encPair encQ encNat
      refine allWithInput (hfac.comp (fst encQ encNat)) ?_
      let encF₂ := encPair encF₁ encNat
      have hdpRF := hdpRq.comp ((fst encQ encNat).comp (fst encF₁ encNat))
      have hsessRF := hsessRq.comp ((fst encQ encNat).comp (fst encF₁ encNat))
      have htauF := htauq.comp ((fst encQ encNat).comp (fst encF₁ encNat))
      have hf₁ : ComputableInPolyTime
          (fun z : ((((((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
              DagSessionWitness) × ℕ) × ℕ) × ℕ => z.1.2)
          encF₂ encNat := (snd encQ encNat).comp (fst encF₁ encNat)
      have hf₂ : ComputableInPolyTime
          (fun z : ((((((List DagNode × List DagNode) × (List ℕ × List ℕ)) × List DagRole) ×
              DagSessionWitness) × ℕ) × ℕ) × ℕ => z.2)
          encF₂ encNat := snd encF₁ encNat
      have hdr₁ := listGetD_binary (encA := encNat) 0 hdpRF hf₁
      have hdr₂ := listGetD_binary (encA := encNat) 0 hdpRF hf₂
      have hsr₁ := listGetD_binary (encA := encNat) 0 hsessRF
        (listGetD_binary (encA := encNat) 0 htauF hf₁)
      have hsr₂ := listGetD_binary (encA := encNat) 0 hsessRF
        (listGetD_binary (encA := encNat) 0 htauF hf₂)
      have hbody := (decide_eq' (binary_lt' hdr₁ hdr₂) (const false)).bool_or'
        (binary_lt' hsr₁ hsr₂)
      convert hbody using 1
      funext z
      simp only [Function.comp_apply]
    have hag := computableInPolyTime_isAgVarNode.comp ((hdpq.prod hrStepsq).prod hi)
    have hb0 := ite' hag (decide_eq' htag' (const 1)) (decide_eq' htag' (const 0))
    have hb1 := (decide_eq' htag' (const 1)).bool_and' (decide_eq' ha1' ha1)
    have hb2 := (decide_eq' htag' (const 2)).bool_and' (decide_eq' ha1' hma1)
    have hb345 := ((decide_eq' htag' htag).bool_and' (decide_eq' ha1' hma1)).bool_and'
      (decide_eq' ha2' hma2)
    have hb6 := (((decide_eq' htag' (const 6)).bool_and' hfacLen).bool_and' hfacMem).bool_and'
      hfacOrd
    have hc0 := decide_eq' htag (const 0)
    have hc1 := decide_eq' htag (const 1)
    have hc2 := decide_eq' htag (const 2)
    have hc345 := ((decide_eq' htag (const 3)).bool_or' (decide_eq' htag (const 4))).bool_or'
      (decide_eq' htag (const 5))
    have hite := ite' hc0 hb0 (ite' hc1 hb1 (ite' hc2 hb2 (ite' hc345 hb345 hb6)))
    have hbody := (decide_eq' hreachBit (const false)).bool_or' hite
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have hall := ((h1.bool_and' h2).bool_and' h3).bool_and' h4
  convert hall using 1
  funext p
  simp only [sessionCheck, Function.comp_apply]

/-- Computing `sessionStepIndices` is computable in polynomial time. -/
theorem computableInPolyTime_sessionStepIndices :
    ComputableInPolyTime (fun p : List DagRole × DagSessionWitness => sessionStepIndices p.1 p.2)
      (encPair (encList encDagRole) encDagSessionWitness) (encList encNat) := by
  let encIn := encPair (encList encDagRole) encDagSessionWitness
  have hroles : ComputableInPolyTime
      (fun p : List DagRole × DagSessionWitness => p.1) encIn (encList encDagRole) := fst _ _
  have hsw : ComputableInPolyTime
      (fun p : List DagRole × DagSessionWitness => p.2) encIn encDagSessionWitness := snd _ _
  have hrIdx := encDagSessionWitness_roleIdx_polyTime hsw
  have htau := encDagSessionWitness_tauMap_polyTime hsw
  have hr := listGetD_binary (encA := encDagRole) defaultDagRole hroles hrIdx
  have hidxs := computableInPolyTime_roleStepIndices.comp (encDagRole_steps_polyTime hr)
  have hmap : ComputableInPolyTime
      (fun p : List DagRole × DagSessionWitness =>
        (roleStepIndices (p.1.getD p.2.roleIdx defaultDagRole).steps).map
          (fun i => p.2.tauMap.getD i 0))
      encIn (encList encNat) := by
    refine mapWithInput hidxs ?_
    have hres := listGetD_binary (encA := encNat) 0
      (htau.comp (fst encIn encNat)) (snd encIn encNat)
    convert hres using 1
    funext x
    simp only [Function.comp_apply]
  convert hmap using 1
  funext p
  simp only [sessionStepIndices]

/-- Computing `coherenceCheck` is computable in polynomial time. -/
theorem computableInPolyTime_coherenceCheck :
    ComputableInPolyTime
      (fun p : (List DagNode × List DagRole) × List DagSessionWitness =>
        coherenceCheck p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagNode) (encList encDagRole)) (encList encDagSessionWitness))
      encBool := by
  let encIn := encPair (encPair (encList encDagNode) (encList encDagRole))
    (encList encDagSessionWitness)
  have hsess : ComputableInPolyTime
      (fun p : (List DagNode × List DagRole) × List DagSessionWitness => p.1.1)
      encIn (encList encDagNode) := (fst _ _).comp (fst _ _)
  have hroles : ComputableInPolyTime
      (fun p : (List DagNode × List DagRole) × List DagSessionWitness => p.1.2)
      encIn (encList encDagRole) := (snd _ _).comp (fst _ _)
  have hsessions : ComputableInPolyTime
      (fun p : (List DagNode × List DagRole) × List DagSessionWitness => p.2)
      encIn (encList encDagSessionWitness) := snd _ _
  have hslen := (length_list encDagSessionWitness).comp hsessions
  have hall : ComputableInPolyTime
      (fun p : (List DagNode × List DagRole) × List DagSessionWitness =>
        (List.range p.2.length).all (fun s₁ =>
          (List.range p.2.length).all (fun s₂ =>
            decide (s₁ = s₂) ||
            let cl₁ := downClosure p.1.1 (initMaskOfIndices p.1.1.length
              (sessionStepIndices p.1.2 (p.2.getD s₁ defaultDagSessionWitness)))
            let cl₂ := downClosure p.1.1 (initMaskOfIndices p.1.1.length
              (sessionStepIndices p.1.2 (p.2.getD s₂ defaultDagSessionWitness)))
            (List.range p.1.1.length).all (fun v =>
              decide ((p.1.1.getD v defaultDagNode).tag ≠ 0) ||
              decide (cl₁.getD v false = false) ||
              decide (cl₂.getD v false = false)))))
      encIn encBool := by
    refine allWithInput (range.comp hslen) ?_
    let encQ₁ := encPair encIn encUnary
    have hslen₁ := hslen.comp (fst encIn encUnary)
    refine allWithInput (range.comp hslen₁) ?_
    let encQ₂ := encPair encQ₁ encUnary
    have hsess₂ := hsess.comp ((fst encIn encUnary).comp (fst encQ₁ encUnary))
    have hroles₂ := hroles.comp ((fst encIn encUnary).comp (fst encQ₁ encUnary))
    have hsessions₂ := hsessions.comp ((fst encIn encUnary).comp (fst encQ₁ encUnary))
    have hs₁ : ComputableInPolyTime
        (fun q : (((List DagNode × List DagRole) × List DagSessionWitness) × ℕ) × ℕ => q.1.2)
        encQ₂ encUnary := (snd encIn encUnary).comp (fst encQ₁ encUnary)
    have hs₂ : ComputableInPolyTime
        (fun q : (((List DagNode × List DagRole) × List DagSessionWitness) × ℕ) × ℕ => q.2)
        encQ₂ encUnary := snd encQ₁ encUnary
    have hlen₂ := (length_list encDagNode).comp hsess₂
    have hsw₁ := listGetDWithInput hsessions₂ hs₁ defaultDagSessionWitness
    have hsw₂ := listGetDWithInput hsessions₂ hs₂ defaultDagSessionWitness
    have hidx₁ := computableInPolyTime_sessionStepIndices.comp (hroles₂.prod hsw₁)
    have hidx₂ := computableInPolyTime_sessionStepIndices.comp (hroles₂.prod hsw₂)
    have hcl₁ := computableInPolyTime_downClosure.comp
      (hsess₂.prod (computableInPolyTime_initMaskOfIndices.comp (hlen₂.prod hidx₁)))
    have hcl₂ := computableInPolyTime_downClosure.comp
      (hsess₂.prod (computableInPolyTime_initMaskOfIndices.comp (hlen₂.prod hidx₂)))
    have heq := decide_eq' (unary_to_binary.comp hs₁) (unary_to_binary.comp hs₂)
    have hinner : ComputableInPolyTime
        (fun q : (((List DagNode × List DagRole) × List DagSessionWitness) × ℕ) × ℕ =>
          let cl₁ := downClosure q.1.1.1.1 (initMaskOfIndices q.1.1.1.1.length
            (sessionStepIndices q.1.1.1.2 (q.1.1.2.getD q.1.2 defaultDagSessionWitness)))
          let cl₂ := downClosure q.1.1.1.1 (initMaskOfIndices q.1.1.1.1.length
            (sessionStepIndices q.1.1.1.2 (q.1.1.2.getD q.2 defaultDagSessionWitness)))
          (List.range q.1.1.1.1.length).all (fun v =>
            decide ((q.1.1.1.1.getD v defaultDagNode).tag ≠ 0) ||
            decide (cl₁.getD v false = false) ||
            decide (cl₂.getD v false = false)))
        encQ₂ encBool := by
      refine allWithInput (range.comp hlen₂) ?_
      have hv : ComputableInPolyTime
          (fun r : ((((List DagNode × List DagRole) × List DagSessionWitness) × ℕ) × ℕ) × ℕ => r.2)
          (encPair encQ₂ encUnary) encUnary := snd encQ₂ encUnary
      have hnd := listGetDWithInput (hsess₂.comp (fst encQ₂ encUnary)) hv defaultDagNode
      have htag := encDagNode_tag_polyTime hnd
      have hb₁ := (listGetD (encA := encBool) (encL := encBits) false).comp
        ((hcl₁.comp (fst encQ₂ encUnary)).prod hv)
      have hb₂ := (listGetD (encA := encBool) (encL := encBits) false).comp
        ((hcl₂.comp (fst encQ₂ encUnary)).prod hv)
      have hbody := ((decide_ne htag (const 0)).bool_or'
        (decide_eq' hb₁ (const false))).bool_or' (decide_eq' hb₂ (const false))
      convert hbody using 1
      funext r
      simp only [Function.comp_apply]
    have hbody₂ := heq.bool_or' hinner
    convert hbody₂ using 1
    funext q
    simp only [Function.comp_apply]
  convert hall using 1
  funext p
  simp only [coherenceCheck]

/-- Computing `interleavingCheck K` is computable in polynomial time. -/
theorem computableInPolyTime_interleavingCheck (K : ℕ) :
    ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × List (ℕ × ℕ) =>
        interleavingCheck K p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagRole) (encList encDagSessionWitness))
        (encList (encPair encNat encNat))) encBool := by
  let encIn := encPair (encPair (encList encDagRole) (encList encDagSessionWitness))
    (encList (encPair encNat encNat))
  have hroles : ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × List (ℕ × ℕ) => p.1.1)
      encIn (encList encDagRole) := (fst _ _).comp (fst _ _)
  have hsessions : ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × List (ℕ × ℕ) => p.1.2)
      encIn (encList encDagSessionWitness) := (snd _ _).comp (fst _ _)
  have hxi : ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × List (ℕ × ℕ) => p.2)
      encIn (encList (encPair encNat encNat)) := snd _ _
  have hslen := (length_list encDagSessionWitness).comp hsessions
  have hxilen := (length_list (encPair encNat encNat)).comp hxi
  have h1 := decide_eq' (unary_to_binary.comp hslen) (const K)
  have h2 : ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × List (ℕ × ℕ) =>
        (List.range p.2.length).all (fun idx =>
          let e := p.2.getD idx (0, 0)
          let r := p.1.1.getD (p.1.2.getD e.1 defaultDagSessionWitness).roleIdx defaultDagRole
          decide (e.1 < K) &&
          decide (e.2 < r.steps.length) &&
          (List.range idx).all (fun q =>
            let eq := p.2.getD q (0, 0)
            decide (eq.1 ≠ e.1) || decide (eq.2 < e.2)) &&
          (decide (e.2 = 0) ||
            (List.range idx).any (fun q =>
              let eq := p.2.getD q (0, 0)
              decide (eq.1 = e.1) && decide (eq.2 + 1 = e.2)))))
      encIn encBool := by
    refine allWithInput (range.comp hxilen) ?_
    let encQ := encPair encIn encUnary
    have hrolesq := hroles.comp (fst encIn encUnary)
    have hsessq := hsessions.comp (fst encIn encUnary)
    have hxiq := hxi.comp (fst encIn encUnary)
    have hp : ComputableInPolyTime
        (fun q : ((List DagRole × List DagSessionWitness) × List (ℕ × ℕ)) × ℕ => q.2)
        encQ encUnary := snd encIn encUnary
    have he := listGetDWithInput hxiq hp (0, 0)
    have he1 := (fst encNat encNat).comp he
    have he2 := (snd encNat encNat).comp he
    have hsw := listGetD_binary (encA := encDagSessionWitness) defaultDagSessionWitness hsessq he1
    have hr := listGetD_binary (encA := encDagRole) defaultDagRole hrolesq
      (encDagSessionWitness_roleIdx_polyTime hsw)
    have hrlen := (length_list (encPair encNat encNat)).comp (encDagRole_steps_polyTime hr)
    have hc1 := binary_lt' he1 (const K)
    have hc2 := binary_lt' he2 (unary_to_binary.comp hrlen)
    have hprevAll : ComputableInPolyTime
        (fun q : ((List DagRole × List DagSessionWitness) × List (ℕ × ℕ)) × ℕ =>
          let e := q.1.2.getD q.2 (0, 0)
          (List.range q.2).all (fun r =>
            let eq := q.1.2.getD r (0, 0)
            decide (eq.1 ≠ e.1) || decide (eq.2 < e.2)))
        encQ encBool := by
      refine allWithInput (range.comp hp) ?_
      have hq : ComputableInPolyTime
          (fun z : (((List DagRole × List DagSessionWitness) × List (ℕ × ℕ)) × ℕ) × ℕ => z.2)
          (encPair encQ encUnary) encUnary := snd encQ encUnary
      have heq := listGetDWithInput (hxiq.comp (fst encQ encUnary)) hq (0, 0)
      have heq1 := (fst encNat encNat).comp heq
      have heq2 := (snd encNat encNat).comp heq
      have he1' := he1.comp (fst encQ encUnary)
      have he2' := he2.comp (fst encQ encUnary)
      have hbody := (decide_ne heq1 he1').bool_or' (binary_lt' heq2 he2')
      convert hbody using 1
      funext z
      simp only [Function.comp_apply]
    have hprevAny : ComputableInPolyTime
        (fun q : ((List DagRole × List DagSessionWitness) × List (ℕ × ℕ)) × ℕ =>
          let e := q.1.2.getD q.2 (0, 0)
          (List.range q.2).any (fun r =>
            let eq := q.1.2.getD r (0, 0)
            decide (eq.1 = e.1) && decide (eq.2 + 1 = e.2)))
        encQ encBool := by
      refine anyWithInput (range.comp hp) ?_
      have hq : ComputableInPolyTime
          (fun z : (((List DagRole × List DagSessionWitness) × List (ℕ × ℕ)) × ℕ) × ℕ => z.2)
          (encPair encQ encUnary) encUnary := snd encQ encUnary
      have heq := listGetDWithInput (hxiq.comp (fst encQ encUnary)) hq (0, 0)
      have heq1 := (fst encNat encNat).comp heq
      have heq2 := (snd encNat encNat).comp heq
      have he1' := he1.comp (fst encQ encUnary)
      have he2' := he2.comp (fst encQ encUnary)
      have hbody := (decide_eq' heq1 he1').bool_and'
        (decide_eq' (binary_add' heq2 (const 1)) he2')
      convert hbody using 1
      funext z
      simp only [Function.comp_apply]
    have hbody := ((hc1.bool_and' hc2).bool_and' hprevAll).bool_and'
      ((decide_eq' he2 (const 0)).bool_or' hprevAny)
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have hall := h1.bool_and' h2
  convert hall using 1
  funext p
  simp only [interleavingCheck, Function.comp_apply]

/-- Computing `xiStepIndex` is computable in polynomial time. -/
theorem computableInPolyTime_xiStepIndex :
    ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × (ℕ × ℕ) =>
        xiStepIndex p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagRole) (encList encDagSessionWitness))
        (encPair encNat encNat))
      (encPair encNat encNat) := by
  let encIn := encPair (encPair (encList encDagRole) (encList encDagSessionWitness))
    (encPair encNat encNat)
  have hroles : ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × (ℕ × ℕ) => p.1.1)
      encIn (encList encDagRole) := (fst _ _).comp (fst _ _)
  have hsess : ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × (ℕ × ℕ) => p.1.2)
      encIn (encList encDagSessionWitness) := (snd _ _).comp (fst _ _)
  have he1 : ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × (ℕ × ℕ) => p.2.1) encIn encNat :=
    (fst _ _).comp (snd _ _)
  have he2 : ComputableInPolyTime
      (fun p : (List DagRole × List DagSessionWitness) × (ℕ × ℕ) => p.2.2) encIn encNat :=
    (snd _ _).comp (snd _ _)
  have hsw := listGetD_binary (encA := encDagSessionWitness) defaultDagSessionWitness hsess he1
  have hr := listGetD_binary (encA := encDagRole) defaultDagRole hroles
    (encDagSessionWitness_roleIdx_polyTime hsw)
  have hst := listGetD_binary (encA := encPair encNat encNat) (0, 0)
    (encDagRole_steps_polyTime hr) he2
  have htau := encDagSessionWitness_tauMap_polyTime hsw
  have h1 := listGetD_binary (encA := encNat) 0 htau ((fst encNat encNat).comp hst)
  have h2 := listGetD_binary (encA := encNat) 0 htau ((snd encNat encNat).comp hst)
  have hpair := h1.prod h2
  convert hpair using 1
  funext a
  simp only [xiStepIndex, Function.comp_apply]

/-- Computing `xiAllSessIndices` is computable in polynomial time. -/
theorem computableInPolyTime_xiAllSessIndices :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) × List (ℕ × ℕ) =>
        xiAllSessIndices p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat))
        (encPair (encList encDagRole) (encList encDagSessionWitness)))
        (encList (encPair encNat encNat)))
      (encList encNat) := by
  let encIn := encPair (encPair (encPair (encList encNat) (encList encNat))
    (encPair (encList encDagRole) (encList encDagSessionWitness)))
    (encList (encPair encNat encNat))
  have hinit : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) × List (ℕ × ℕ) =>
        p.1.1.1) encIn (encList encNat) := ((fst _ _).comp (fst _ _)).comp (fst _ _)
  have hdts : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) × List (ℕ × ℕ) =>
        p.1.1.2) encIn (encList encNat) := ((snd _ _).comp (fst _ _)).comp (fst _ _)
  have hrs : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) × List (ℕ × ℕ) =>
        p.1.2) encIn (encPair (encList encDagRole) (encList encDagSessionWitness)) :=
    (snd _ _).comp (fst _ _)
  have hxi : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) × List (ℕ × ℕ) =>
        p.2) encIn (encList (encPair encNat encNat)) := snd _ _
  have hm1 : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) × List (ℕ × ℕ) =>
        p.1.1.1.map (fun i => p.1.1.2.getD i 0)) encIn (encList encNat) := by
    refine mapWithInput hinit ?_
    have hres := listGetD_binary (encA := encNat) 0
      (hdts.comp (fst encIn encNat)) (snd encIn encNat)
    convert hres using 1
    funext x
    simp only [Function.comp_apply]
  have hm2 : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) × List (ℕ × ℕ) =>
        p.2.map (fun e => (xiStepIndex p.1.2.1 p.1.2.2 e).1)) encIn (encList encNat) := by
    refine mapWithInput hxi ?_
    have hres := (fst encNat encNat).comp (computableInPolyTime_xiStepIndex.comp
      ((hrs.comp (fst encIn (encPair encNat encNat))).prod (snd encIn (encPair encNat encNat))))
    convert hres using 1
    funext x
    simp only [Function.comp_apply]
  have hm3 : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) × List (ℕ × ℕ) =>
        p.2.map (fun e => (xiStepIndex p.1.2.1 p.1.2.2 e).2)) encIn (encList encNat) := by
    refine mapWithInput hxi ?_
    have hres := (snd encNat encNat).comp (computableInPolyTime_xiStepIndex.comp
      ((hrs.comp (fst encIn (encPair encNat encNat))).prod (snd encIn (encPair encNat encNat))))
    convert hres using 1
    funext x
    simp only [Function.comp_apply]
  have hall := listAppend' (listAppend' hm1 hm2) hm3
  convert hall using 1
  funext p
  simp only [xiAllSessIndices]

/-- Computing `sigmaMapCheck` is computable in polynomial time. -/
theorem computableInPolyTime_sigmaMapCheck :
    ComputableInPolyTime
      (fun p : ((List DagNode × List DagNode) × List Bool) × List ℕ =>
        sigmaMapCheck p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encDagNode) (encList encDagNode)) encBits)
        (encList encNat)) encBool := by
  let encIn := encPair (encPair (encPair (encList encDagNode) (encList encDagNode)) encBits)
    (encList encNat)
  have hsess : ComputableInPolyTime
      (fun p : ((List DagNode × List DagNode) × List Bool) × List ℕ => p.1.1.1)
      encIn (encList encDagNode) := ((fst _ _).comp (fst _ _)).comp (fst _ _)
  have hsig : ComputableInPolyTime
      (fun p : ((List DagNode × List DagNode) × List Bool) × List ℕ => p.1.1.2)
      encIn (encList encDagNode) := ((snd _ _).comp (fst _ _)).comp (fst _ _)
  have hreach : ComputableInPolyTime
      (fun p : ((List DagNode × List DagNode) × List Bool) × List ℕ => p.1.2)
      encIn encBits := (snd _ _).comp (fst _ _)
  have hsmap : ComputableInPolyTime
      (fun p : ((List DagNode × List DagNode) × List Bool) × List ℕ => p.2)
      encIn (encList encNat) := snd _ _
  have hsesslen := (length_list encDagNode).comp hsess
  have hsiglen := (length_list encDagNode).comp hsig
  have hsmaplen := (length_list encNat).comp hsmap
  have h1 := computableInPolyTime_dagWellFormedBool.comp hsig
  have h2 : ComputableInPolyTime
      (fun p : ((List DagNode × List DagNode) × List Bool) × List ℕ =>
        (List.range p.1.1.2.length).all (fun k =>
          decide ((p.1.1.2.getD k defaultDagNode).tag ≠ 0))) encIn encBool := by
    refine allWithInput (range.comp hsiglen) ?_
    have hnd := listGetDWithInput (hsig.comp (fst encIn encUnary)) (snd encIn encUnary)
      defaultDagNode
    have hbody := decide_ne (encDagNode_tag_polyTime hnd) (const 0)
    convert hbody using 1
    funext x
    simp only [Function.comp_apply]
  have h3 := decide_eq' (unary_to_binary.comp hsmaplen) (unary_to_binary.comp hsesslen)
  have h4 : ComputableInPolyTime
      (fun p : ((List DagNode × List DagNode) × List Bool) × List ℕ =>
        p.2.all (fun k => decide (k < p.1.1.2.length))) encIn encBool := by
    refine allWithInput hsmap ?_
    exact binary_lt' (snd encIn encNat) (unary_to_binary.comp (hsiglen.comp (fst encIn encNat)))
  have h5 : ComputableInPolyTime
      (fun p : ((List DagNode × List DagNode) × List Bool) × List ℕ =>
        (List.range p.1.1.1.length).all (fun j =>
          decide (p.1.2.getD j false = false) ||
          let nd := p.1.1.1.getD j defaultDagNode
          let k := p.2.getD j 0
          let nd' := p.1.1.2.getD k defaultDagNode
          if decide (nd.tag = 0) then
            true
          else if decide (nd.tag = 1) then
            decide (nd'.tag = 1) && decide (nd'.arg1 = nd.arg1)
          else if decide (nd.tag = 2) then
            decide (nd'.tag = 2) && decide (nd'.arg1 = p.2.getD nd.arg1 0)
          else if decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5) then
            decide (nd'.tag = nd.tag) &&
            decide (nd'.arg1 = p.2.getD nd.arg1 0) &&
            decide (nd'.arg2 = p.2.getD nd.arg2 0)
          else
            (List.range p.1.1.2.length).all (fun r =>
              decide (hasStdFactorBin p.1.1.2 k r =
                xorParity (nd.factors.map (fun f =>
                  hasStdFactorBin p.1.1.2 (p.2.getD f 0) r))))))
      encIn encBool := by
    refine allWithInput (range.comp hsesslen) ?_
    let encQ := encPair encIn encUnary
    have hsessq := hsess.comp (fst encIn encUnary)
    have hsigq := hsig.comp (fst encIn encUnary)
    have hsiglenq := hsiglen.comp (fst encIn encUnary)
    have hreachq := hreach.comp (fst encIn encUnary)
    have hsmapq := hsmap.comp (fst encIn encUnary)
    have hj : ComputableInPolyTime
        (fun q : (((List DagNode × List DagNode) × List Bool) × List ℕ) × ℕ => q.2)
        encQ encUnary := snd encIn encUnary
    have hreachBit := (listGetD (encA := encBool) (encL := encBits) false).comp (hreachq.prod hj)
    have hnd := listGetDWithInput hsessq hj defaultDagNode
    have hk := listGetDWithInput hsmapq hj 0
    have hnd' := listGetD_binary (encA := encDagNode) defaultDagNode hsigq hk
    obtain ⟨htag, ha1, ha2, hfac⟩ := dagNode_fields_polyTime hnd
    obtain ⟨htag', ha1', ha2', _⟩ := dagNode_fields_polyTime hnd'
    have hma1 := listGetD_binary (encA := encNat) 0 hsmapq ha1
    have hma2 := listGetD_binary (encA := encNat) 0 hsmapq ha2
    have hxor : ComputableInPolyTime
        (fun q : (((List DagNode × List DagNode) × List Bool) × List ℕ) × ℕ =>
          let nd := q.1.1.1.1.getD q.2 defaultDagNode
          let k := q.1.2.getD q.2 0
          (List.range q.1.1.1.2.length).all (fun r =>
            decide (hasStdFactorBin q.1.1.1.2 k r =
              xorParity (nd.factors.map (fun f =>
                hasStdFactorBin q.1.1.1.2 (q.1.2.getD f 0) r)))))
        encQ encBool := by
      refine allWithInput (range.comp hsiglenq) ?_
      let encR := encPair encQ encUnary
      have hsigR := hsigq.comp (fst encQ encUnary)
      have hsmapR := hsmapq.comp (fst encQ encUnary)
      have hkR := hk.comp (fst encQ encUnary)
      have hfacR := hfac.comp (fst encQ encUnary)
      have hr : ComputableInPolyTime
          (fun z : ((((List DagNode × List DagNode) × List Bool) × List ℕ) × ℕ) × ℕ => z.2)
          encR encUnary := snd encQ encUnary
      have hlhs := computableInPolyTime_hasStdFactorBin.comp ((hsigR.prod hkR).prod hr)
      have hbits : ComputableInPolyTime
          (fun z : ((((List DagNode × List DagNode) × List Bool) × List ℕ) × ℕ) × ℕ =>
            (z.1.1.1.1.1.getD z.1.2 defaultDagNode).factors.map (fun f =>
              hasStdFactorBin z.1.1.1.1.2 (z.1.1.2.getD f 0) z.2))
          encR encBits := by
        refine mapToBitsWithInput hfacR ?_
        have hsf := listGetD_binary (encA := encNat) 0
          (hsmapR.comp (fst encR encNat)) (snd encR encNat)
        have hhsf := computableInPolyTime_hasStdFactorBin.comp
          (((hsigR.comp (fst encR encNat)).prod hsf).prod (hr.comp (fst encR encNat)))
        convert hhsf using 1
        funext z
        simp only [Function.comp_apply]
      have hrhs := computableInPolyTime_xorParity.comp hbits
      have hbody := decide_eq' hlhs hrhs
      convert hbody using 1
      funext z
      simp only [Function.comp_apply]
    have hc0 := decide_eq' htag (const 0)
    have hc1 := decide_eq' htag (const 1)
    have hc2 := decide_eq' htag (const 2)
    have hc345 := ((decide_eq' htag (const 3)).bool_or' (decide_eq' htag (const 4))).bool_or'
      (decide_eq' htag (const 5))
    have hb1 := (decide_eq' htag' (const 1)).bool_and' (decide_eq' ha1' ha1)
    have hb2 := (decide_eq' htag' (const 2)).bool_and' (decide_eq' ha1' hma1)
    have hb345 := ((decide_eq' htag' htag).bool_and' (decide_eq' ha1' hma1)).bool_and'
      (decide_eq' ha2' hma2)
    have hite := ite' hc0 (const true) (ite' hc1 hb1 (ite' hc2 hb2 (ite' hc345 hb345 hxor)))
    have hbody := (decide_eq' hreachBit (const false)).bool_or' hite
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have hall := (((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5
  convert hall using 1
  funext p
  simp only [sigmaMapCheck, Function.comp_apply]

/-- Computing `derivStepsCheck` is computable in polynomial time. -/
theorem computableInPolyTime_derivStepsCheck :
    ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) =>
        derivStepsCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair (encList encNat) (encList encNat))
          (encPair (encList encDagRole) (encList encDagSessionWitness)))
          (encPair (encList encDagNode) (encList encNat)))
        (encPair (encList (encPair encNat encNat)) encNat))
      encBool := by
  let encA := encPair (encPair (encList encNat) (encList encNat))
    (encPair (encList encDagRole) (encList encDagSessionWitness))
  let encB := encPair (encList encDagNode) (encList encNat)
  let encC := encPair (encList (encPair encNat encNat)) encNat
  let encIn := encPair (encPair encA encB) encC
  have hinit : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) => p.1.1.1.1)
      encIn (encList encNat) := (((fst _ _).comp (fst _ _)).comp (fst _ _)).comp (fst _ _)
  have hdts : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) => p.1.1.1.2)
      encIn (encList encNat) := (((snd _ _).comp (fst _ _)).comp (fst _ _)).comp (fst _ _)
  have hrs : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) => p.1.1.2)
      encIn (encPair (encList encDagRole) (encList encDagSessionWitness)) :=
    ((snd _ _).comp (fst _ _)).comp (fst _ _)
  have hsig : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) => p.1.2.1)
      encIn (encList encDagNode) := ((fst _ _).comp (snd _ _)).comp (fst _ _)
  have hsmap : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) => p.1.2.2)
      encIn (encList encNat) := ((snd _ _).comp (snd _ _)).comp (fst _ _)
  have hxi : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) => p.2.1)
      encIn (encList (encPair encNat encNat)) := (fst _ _).comp (snd _ _)
  have hsec : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) => p.2.2)
      encIn encNat := (snd _ _).comp (snd _ _)
  have hsiglen := (length_list encDagNode).comp hsig
  have hxilen := (length_list (encPair encNat encNat)).comp hxi
  have hinitSig : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) =>
        p.1.1.1.1.map (fun i => p.1.2.2.getD (p.1.1.1.2.getD i 0) 0))
      encIn (encList encNat) := by
    refine mapWithInput hinit ?_
    have hj := listGetD_binary (encA := encNat) 0 (hdts.comp (fst encIn encNat)) (snd encIn encNat)
    have hres := listGetD_binary (encA := encNat) 0 (hsmap.comp (fst encIn encNat)) hj
    convert hres using 1
    funext x
    simp only [Function.comp_apply]
  have hsendSig : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) =>
        p.2.1.map (fun e => p.1.2.2.getD (xiStepIndex p.1.1.2.1 p.1.1.2.2 e).2 0))
      encIn (encList encNat) := by
    refine mapWithInput hxi ?_
    have hidx := (snd encNat encNat).comp (computableInPolyTime_xiStepIndex.comp
      ((hrs.comp (fst encIn (encPair encNat encNat))).prod (snd encIn (encPair encNat encNat))))
    have hres := listGetD_binary (encA := encNat) 0
      (hsmap.comp (fst encIn (encPair encNat encNat))) hidx
    convert hres using 1
    funext x
    simp only [Function.comp_apply]
  have hrecvSig : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) =>
        p.2.1.map (fun e => p.1.2.2.getD (xiStepIndex p.1.1.2.1 p.1.1.2.2 e).1 0))
      encIn (encList encNat) := by
    refine mapWithInput hxi ?_
    have hidx := (fst encNat encNat).comp (computableInPolyTime_xiStepIndex.comp
      ((hrs.comp (fst encIn (encPair encNat encNat))).prod (snd encIn (encPair encNat encNat))))
    have hres := listGetD_binary (encA := encNat) 0
      (hsmap.comp (fst encIn (encPair encNat encNat))) hidx
    convert hres using 1
    funext x
    simp only [Function.comp_apply]
  have hsecNode := listGetD_binary (encA := encDagNode) defaultDagNode hsig hsec
  have h1 := binary_lt' hsec (unary_to_binary.comp hsiglen)
  have h2 := decide_eq' (encDagNode_tag_polyTime hsecNode) (const 1)
  have h3 := decide_eq' (encDagNode_arg1_polyTime hsecNode) (const 1)
  have h4 : ComputableInPolyTime
      (fun p : (((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
          (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ) =>
        let initSigma := p.1.1.1.1.map (fun i => p.1.2.2.getD (p.1.1.1.2.getD i 0) 0)
        let sendSigma := p.2.1.map (fun e => p.1.2.2.getD (xiStepIndex p.1.1.2.1 p.1.1.2.2 e).2 0)
        let recvSigma := p.2.1.map (fun e => p.1.2.2.getD (xiStepIndex p.1.1.2.1 p.1.1.2.2 e).1 0)
        (List.range p.2.1.length).all (fun idx =>
          derivCheckCore
            ((p.1.2.1, initSigma ++ (List.range idx).map (fun q => sendSigma.getD q 0)),
             recvSigma.getD idx 0)))
      encIn encBool := by
    refine allWithInput (range.comp hxilen) ?_
    let encQ := encPair encIn encUnary
    have hp : ComputableInPolyTime
        (fun q : ((((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
            (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ)) × ℕ => q.2)
        encQ encUnary := snd encIn encUnary
    have hsendq := hsendSig.comp (fst encIn encUnary)
    have hpref : ComputableInPolyTime
        (fun q : ((((List ℕ × List ℕ) × (List DagRole × List DagSessionWitness)) ×
            (List DagNode × List ℕ)) × (List (ℕ × ℕ) × ℕ)) × ℕ =>
          (List.range q.2).map (fun r =>
            (q.1.2.1.map (fun e => q.1.1.2.2.getD (xiStepIndex q.1.1.1.2.1 q.1.1.1.2.2 e).2 0)).getD
              r 0))
        encQ (encList encNat) := by
      refine mapWithInput (range.comp hp) ?_
      have hres := listGetDWithInput (hsendq.comp (fst encQ encUnary)) (snd encQ encUnary) 0
      convert hres using 1
      funext x
      simp only [Function.comp_apply]
    have hprem := listAppend' (hinitSig.comp (fst encIn encUnary)) hpref
    have htarg := listGetDWithInput (hrecvSig.comp (fst encIn encUnary)) hp 0
    have hbody := computableInPolyTime_derivCheckCore.comp
      (((hsig.comp (fst encIn encUnary)).prod hprem).prod htarg)
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have h5 := computableInPolyTime_derivCheckCore.comp
    ((hsig.prod (listAppend' hinitSig hsendSig)).prod hsec)
  have hall := (((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5
  convert hall using 1
  funext p
  simp only [derivStepsCheck, Function.comp_apply]

/-- Native multi-tape polynomial-time certificate for `insecurityCheck K` (`main.tex:755–764`). -/
theorem computableInPolyTime_insecurityCheck (K : ℕ) :
    ComputableInPolyTime (insecurityCheck K)
      (encPair encDagProtocol encAttackWitness) encBool := by
  let encIn := encPair encDagProtocol encAttackWitness
  have hdp : ComputableInPolyTime
      (fun p : DagProtocol × AttackWitness => p.1) encIn encDagProtocol := fst _ _
  have hw : ComputableInPolyTime
      (fun p : DagProtocol × AttackWitness => p.2) encIn encAttackWitness := snd _ _
  have hdpNodes := encDagProtocol_nodes_polyTime hdp
  have hdpInit := encDagProtocol_initKnowledge_polyTime hdp
  have hdpRoles := encDagProtocol_roles_polyTime hdp
  have hsessNodes := encAttackWitness_sessNodes_polyTime hw
  have hdpRank := encAttackWitness_dpRank_polyTime hw
  have hsessRank := encAttackWitness_sessRank_polyTime hw
  have hdpToSess := encAttackWitness_dpToSess_polyTime hw
  have hsessions := encAttackWitness_sessions_polyTime hw
  have hsigmaNodes := encAttackWitness_sigmaNodes_polyTime hw
  have hsigmaMap := encAttackWitness_sigmaMap_polyTime hw
  have htaggedXi := encAttackWitness_taggedXi_polyTime hw
  have hsecretIdx := encAttackWitness_secretIdx_polyTime hw
  have hsessLen := (length_list encDagNode).comp hsessNodes
  have hxiRoots := computableInPolyTime_xiAllSessIndices.comp
    ((((hdpInit.prod hdpToSess).prod (hdpRoles.prod hsessions)).prod htaggedXi))
  have hxiReach := computableInPolyTime_downClosure.comp
    (hsessNodes.prod (computableInPolyTime_initMaskOfIndices.comp (hsessLen.prod hxiRoots)))
  have h1 := computableInPolyTime_protWellFormedBool.comp hdp
  have h2 := computableInPolyTime_dagWellFormedBool.comp hsessNodes
  have h2a := computableInPolyTime_dagRankCheck.comp (hdpNodes.prod hdpRank)
  have h2b := computableInPolyTime_dagRankCheck.comp (hsessNodes.prod hsessRank)
  have h3 := computableInPolyTime_dpToSessCheck.comp ((hdpNodes.prod hsessNodes).prod hdpToSess)
  have h4 : ComputableInPolyTime
      (fun p : DagProtocol × AttackWitness =>
        p.2.sessions.all (fun sw =>
          sessionCheck p.1.nodes p.2.sessNodes p.2.dpRank p.2.sessRank p.1.roles sw))
      encIn encBool := by
    refine allWithInput hsessions ?_
    have hbody := computableInPolyTime_sessionCheck.comp
      (((((hdpNodes.comp (fst encIn encDagSessionWitness)).prod
        (hsessNodes.comp (fst encIn encDagSessionWitness))).prod
        ((hdpRank.comp (fst encIn encDagSessionWitness)).prod
        (hsessRank.comp (fst encIn encDagSessionWitness)))).prod
        (hdpRoles.comp (fst encIn encDagSessionWitness))).prod
        (snd encIn encDagSessionWitness))
    convert hbody using 1
    funext q
    simp only [Function.comp_apply]
  have h5 := computableInPolyTime_coherenceCheck.comp
    ((hsessNodes.prod hdpRoles).prod hsessions)
  have h6 := (computableInPolyTime_interleavingCheck K).comp
    ((hdpRoles.prod hsessions).prod htaggedXi)
  have h7 := computableInPolyTime_sigmaMapCheck.comp
    (((hsessNodes.prod hsigmaNodes).prod hxiReach).prod hsigmaMap)
  have h8 := computableInPolyTime_derivStepsCheck.comp
    (((((hdpInit.prod hdpToSess).prod (hdpRoles.prod hsessions)).prod
      (hsigmaNodes.prod hsigmaMap)).prod (htaggedXi.prod hsecretIdx)))
  have hall := ((((((((h1.bool_and' h2).bool_and' h2a).bool_and' h2b).bool_and' h3).bool_and'
    h4).bool_and' h5).bool_and' h6).bool_and' h7).bool_and' h8
  convert hall using 1
  funext p
  simp only [insecurityCheck, Function.comp_apply]

end Papers.arxiv_2506_24072
