module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Balakrishnan, Sheryl Paul, Simone
   Silvetti, Laura Nenzi, Jyotirmoy V. Deshmukh, "Monitoring Spatially Distributed
   Cyber-Physical Systems with Alternating Finite Automata", arXiv:2503.21906,
   https://arxiv.org/abs/2503.21906, DOI: https://doi.org/10.1145/3716863.3718033. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2503_21906.Algebra
public import Papers.arxiv_2503_21906.Automata
public import Papers.arxiv_2503_21906.AutomataDefs
public import Papers.arxiv_2503_21906.Polynomials
public import Papers.arxiv_2503_21906.STREL
public import Papers.arxiv_2503_21906.SpatialModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online/Offline STREL Monitoring, Complexity Corollary, and Drone-Swarm Case Study

This module formalizes Section 4 (`main.tex:1247-1437`, including the worst-case monitoring
complexity Corollary at `main.tex:1418-1423`) and Section 5 (`main.tex:1442-1650`, Case Study)
of `arXiv:2503.21906`:

- **Online Monotone-Table Monitor** (`onlineStep`, `onlineFold`, `onlineMonitor`,
  `onlineMonitorSpLTL`, `onlineMonitorSTREL`): evaluates any `AlternatingWeightedAutomaton` over
  any totally ordered bounded distributive lattice / De Morgan algebra `K` (including `Bool` and
  `EReal`) by maintaining the upward-closed `MonotoneTable K Q`, proved exact in
  `onlineMonitor_eq_weight`, `onlineMonitorSpLTL_eq_eval`, and
  `onlineMonitorSTREL_sound_and_linear`.
- **Offline Backward Monitor** (`offlineStep`, `offlineFold`, `offlineMonitor`): single backward
  state-vector pass over `σ`, proved exact in `offlineMonitor_eq_weight` with complexity
  `O(|σ| · |Q| · b^k)` (`offline_monitoring_complexity`).
- **Section 4 Complexity Corollary (`main.tex:1418-1423`)**:
  - Closed-form bound `corollary_online_monitoring_complexity`:
    `onlineTraceOps Q σ f d₂ k ≤ 4 * σ.length * |Q| * 2 ^ |Q| * b ^ k`.
  - Asymptotic `Cslib.CostIsBigO` formulation (`corollary_online_monitoring_isBigO`) over genuine
    depth-limited monitoring runs `DepthLimitedRun`.
- **Section 5 Drone-Swarm Case Study (`main.tex:1565-1621`) and Joint Non-Vacuity Witnesses**:
  exact `SwarmAtom`, `hopsDist`, `establishCommunication` (`φ₁`), and `reachAvoid` (`φ₂`), with
  non-degenerate 3-location (`b = 2`), 2-step witnesses verified in both `Bool` (positive and
  obstacle-violation traces) and `EReal` (evaluating `reachAvoid` to the finite real value `3`).
-/

public section

namespace Papers.arxiv_2503_21906

/-! ### Online Monotone-Table Monitor (Section 4) -/

section OnlineMonitor

variable {K Alph Q : Type*} [DistribLattice K] [BoundedOrder K] [@Std.Total K (· ≤ ·)]
  [Fintype Q] [DecidableEq Q]

/-- Single online monitoring step on a monotone table `t : MonotoneTable K Q` upon observing
symbol `a : Alph`: composes `t` with the monotone tables of `A.delta · a` via sorted-prefix
evaluation (`2 * |Q| * 2 ^ |Q|` semiring ops). -/
noncomputable def onlineStep (A : AlternatingWeightedAutomaton K Alph Q)
    (t : MonotoneTable K Q) (a : Alph) : MonotoneTable K Q :=
  MonotoneTable.composeTable t fun q ↦ MonotoneTable.ofPoly (A.delta q a)

/-- Online forward fold maintaining `MonotoneTable K Q` across a finite word `σ`. -/
noncomputable def onlineFold (A : AlternatingWeightedAutomaton K Alph Q) :
    MonotoneTable K Q → List Alph → MonotoneTable K Q
  | t, [] => t
  | t, a :: w => onlineFold A (onlineStep A t a) w

/-- `onlineFold` preserves the `MonotoneTable.ofPoly` invariant at every step of `A.foldPoly`. -/
theorem onlineFold_eq_ofPoly_foldPoly (A : AlternatingWeightedAutomaton K Alph Q) :
    ∀ (σ : List Alph) (θ : MultilinearPoly K Q),
      onlineFold A (MonotoneTable.ofPoly θ) σ = MonotoneTable.ofPoly (A.foldPoly θ σ)
  | [], _ => by simp [onlineFold]
  | a :: w, θ => by
    simp only [onlineFold, onlineStep, AlternatingWeightedAutomaton.foldPoly_cons]
    rw [MonotoneTable.composeTable_eq_ofPoly_compose, onlineFold_eq_ofPoly_foldPoly]

/-- Online monitor returning the automaton weight on `σ` via an `O(1)` final lookup at the
accepting subset `F : Finset Q` (`main.tex:1259-1275`). -/
noncomputable def onlineMonitor (A : AlternatingWeightedAutomaton K Alph Q)
    (F : Finset Q) (σ : List Alph) : K :=
  (onlineFold A (MonotoneTable.ofPoly A.init) σ).val F

/-- Exact algebraic soundness of `onlineMonitor`: whenever `A.term` is the `{⊥, ⊤}` indicator of
`F : Finset Q`, `onlineMonitor A F σ = A.weight σ`. -/
theorem onlineMonitor_eq_weight (A : AlternatingWeightedAutomaton K Alph Q) (F : Finset Q)
    (hF : ∀ q : Q, A.term q = if q ∈ F then ⊤ else ⊥) (σ : List Alph) :
    onlineMonitor A F σ = A.weight σ := by
  unfold onlineMonitor
  rw [AlternatingWeightedAutomaton.weight_eq_eval_foldPoly, onlineFold_eq_ofPoly_foldPoly,
    MonotoneTable.eval_indicator_eq_lookup _ F A.term hF]

end OnlineMonitor

/-! ### Offline Backward Monitor -/

section OfflineMonitor

variable {K Alph Q : Type*} [DistribLattice K] [BoundedOrder K] [Fintype Q]

/-- Single backward offline monitoring step mapping a suffix state-value vector `v : Q → K` across
symbol `a : Alph`. -/
def offlineStep (A : AlternatingWeightedAutomaton K Alph Q) (a : Alph) (v : Q → K) : Q → K :=
  fun q ↦ (A.delta q a).eval v

/-- Offline backward pass computing `fun q ↦ A.evalState q σ` in `|σ|` steps without forming
a `2 ^ |Q|` table. -/
def offlineFold (A : AlternatingWeightedAutomaton K Alph Q) : List Alph → (Q → K)
  | [] => A.term
  | a :: w => offlineStep A a (offlineFold A w)

/-- `offlineFold A σ` computes `fun q ↦ A.evalState q σ` identically. -/
theorem offlineFold_eq_evalState (A : AlternatingWeightedAutomaton K Alph Q) :
    ∀ (σ : List Alph) (q : Q), offlineFold A σ q = A.evalState q σ
  | [], _ => by simp [offlineFold]
  | a :: w, q => by
    simp only [offlineFold, offlineStep, AlternatingWeightedAutomaton.evalState_cons]
    have hfun : offlineFold A w = fun q' ↦ A.evalState q' w :=
      funext (offlineFold_eq_evalState A w)
    rw [hfun]

/-- Offline monitor evaluating `A.init` at the backward-computed state vector `offlineFold A σ`. -/
def offlineMonitor (A : AlternatingWeightedAutomaton K Alph Q) (σ : List Alph) : K :=
  A.init.eval (offlineFold A σ)

/-- Exact algebraic soundness of `offlineMonitor`: `offlineMonitor A σ = A.weight σ`. -/
theorem offlineMonitor_eq_weight [DecidableEq Q] (A : AlternatingWeightedAutomaton K Alph Q)
    (σ : List Alph) :
    offlineMonitor A σ = A.weight σ := by
  rw [AlternatingWeightedAutomaton.weight_eq_eval_evalState]
  unfold offlineMonitor
  have hfun : offlineFold A σ = fun q ↦ A.evalState q σ :=
    funext (offlineFold_eq_evalState A σ)
  rw [hfun]

end OfflineMonitor

/-! ### End-to-End Online Monitoring for SpLTL and STREL -/

/-- Accepting state subset `F = { q ∈ SpLTLState φ L | q.2.2 = true }` of `spLTLToAWA`. -/
noncomputable def spLTLAcceptFinset {L A F D : Type*} [Fintype L]
    (φ : SpLTLFormula A F D) : Finset (SpLTLState φ L) :=
  Finset.univ.filter fun q ↦ q.2.2 = true

/-- Online monotone-table monitor for any SpLTL specification `φ` and ego location `l₀` over any
totally ordered `DeMorganAlgebra K` (including `Bool` and `EReal`). -/
noncomputable def onlineMonitorSpLTL {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    [@Std.Total K (· ≤ ·)] (distFn : F → W → D) (ν : Labeling L W A K)
    (φ : SpLTLFormula A F D) (l₀ : L) (σ : Trace L W) : K :=
  onlineMonitor (spLTLToAWA distFn ν φ l₀) (spLTLAcceptFinset φ) σ

/-- Exact soundness of `onlineMonitorSpLTL` over every totally ordered `DeMorganAlgebra K` and
every nonempty finite trace `σ`. -/
theorem onlineMonitorSpLTL_eq_eval {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    [@Std.Total K (· ≤ ·)] (distFn : F → W → D) (ν : Labeling L W A K)
    (φ : SpLTLFormula A F D) (l₀ : L) (σ : Trace L W) (hσ : σ ≠ []) :
    onlineMonitorSpLTL distFn ν φ l₀ σ = φ.eval distFn ν σ l₀ 0 := by
  unfold onlineMonitorSpLTL
  rw [onlineMonitor_eq_weight _ (spLTLAcceptFinset φ) ?_ σ]
  · exact spLTLToAWA_weight_eq_eval distFn ν φ l₀ σ hσ
  · intro q
    simp [spLTLAcceptFinset]

/-- Online monotone-table monitor for any discrete-time STREL formula `φ`, obtained by translating
`φ` via `STRELFormula.toSpLTL` and executing `onlineMonitorSpLTL`. -/
noncomputable def onlineMonitorSTREL {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    [@Std.Total K (· ≤ ·)] (distFn : F → W → D) (ν : Labeling L W A K)
    (φ : STRELFormula A F D) (l₀ : L) (σ : Trace L W) : K :=
  onlineMonitorSpLTL distFn ν φ.toSpLTL l₀ σ

/-- **End-to-End Quantitative STREL Online Monitoring Theorem**:
For every discrete-time STREL formula `φ`, finite location universe `L`, ego location `l₀`, and
totally ordered De Morgan algebra `K` (including `Bool` and `EReal`):
1. The automaton state space has cardinality
   `|Q| ≤ 4 * |L| * (|φ| + 3 * intervalUpperSum(φ))`.
2. On every nonempty finite trace `σ`, `onlineMonitorSTREL distFn ν φ l₀ σ` equals
   `φ.eval distFn ν σ l₀ 0` identically. -/
theorem onlineMonitorSTREL_sound_and_linear {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] [DeMorganAlgebra K]
    [@Std.Total K (· ≤ ·)] (distFn : F → W → D) (ν : Labeling L W A K)
    (φ : STRELFormula A F D) (l₀ : L) :
    Fintype.card (SpLTLState φ.toSpLTL L) ≤
      4 * Fintype.card L * (φ.size + 3 * φ.intervalUpperSum) ∧
    ∀ (σ : Trace L W), σ ≠ [] →
      onlineMonitorSTREL distFn ν φ l₀ σ = φ.eval distFn ν σ l₀ 0 := by
  refine ⟨?_, ?_⟩
  · calc Fintype.card (SpLTLState φ.toSpLTL L)
        ≤ 4 * Fintype.card L * φ.toSpLTL.subformulas.card := (spLTLState_card_le φ.toSpLTL).1
      _ ≤ 4 * Fintype.card L * (φ.size + 3 * φ.intervalUpperSum) := by
          gcongr
          exact strel_toSpLTL_subformulas_card_le φ
  · intro σ hσ
    unfold onlineMonitorSTREL
    rw [onlineMonitorSpLTL_eq_eval distFn ν φ.toSpLTL l₀ σ hσ]
    exact strel_toSpLTL_eval_eq distFn ν σ φ l₀ 0 (List.length_pos_iff.mpr hσ)

/-- Boolean corollary of `onlineMonitorSTREL_sound_and_linear`: for every nonempty trace `σ`,
`onlineMonitorSTREL` returns `true` if and only if `σ ⊨ (φ, l₀)`. -/
theorem onlineMonitorSTREL_bool_iff {L W A F D : Type*} [Fintype L] [DecidableEq L]
    [DecidableEq A] [DecidableEq F] [DistanceDomain D] (distFn : F → W → D)
    (ν : Labeling L W A Bool) (φ : STRELFormula A F D) (l₀ : L) (σ : Trace L W) (hσ : σ ≠ []) :
    onlineMonitorSTREL distFn ν φ l₀ σ = true ↔ φ.Satisfies distFn ν l₀ σ := by
  rw [(onlineMonitorSTREL_sound_and_linear distFn ν φ l₀).2 σ hσ, STRELFormula.satisfies_iff]

/-! ### Section 4 Complexity Corollary (`main.tex:1418-1423`) -/

/-- Worst-case number of depth-limited DFS node visits across all starting locations `l ∈ L` in
a spatial model `S` for distance bound `d₂` and step cap `k - 1`. -/
def maxSpatialVisits {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (d₂ : D) (k : ℕ) : ℕ :=
  (Finset.univ : Finset L).sup fun l ↦ dfsVisits S f d₂ (k - 1) l [l] ⊥

/-- Worst-case single-step online monitoring operations (building transition tables over `|Q|`
states via depth-limited DFS visits plus one `MonotoneTable.composeTable` update). -/
def onlineStepOps (Q : Type*) [Fintype Q] (visits : ℕ) : ℕ :=
  Fintype.card Q * Fintype.card (Finset Q) * visits + MonotoneTable.composeTableSemiringOps Q Q

/-- Total worst-case online monitoring operations across a trace `σ`. -/
def onlineTraceOps {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (Q : Type*) [Fintype Q] (σ : Trace L W) (f : W → D) (d₂ : D) (k : ℕ) : ℕ :=
  (σ.map fun S ↦ onlineStepOps Q (maxSpatialVisits S f d₂ k)).sum

/-- Total worst-case offline backward monitoring operations across a trace `σ`: at each step,
each of the `|Q|` states evaluates its transition via at most `maxSpatialVisits` DFS visits. -/
def offlineTraceOps {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (Q : Type*) [Fintype Q] (σ : Trace L W) (f : W → D) (d₂ : D) (k : ℕ) : ℕ :=
  (σ.map fun S ↦ Fintype.card Q * maxSpatialVisits S f d₂ k).sum

/-- Every location's depth-limited DFS visits are bounded by `2 * b ^ k` whenever
`S.maxOutDegree ≤ b` and `2 ≤ b`. -/
theorem maxSpatialVisits_le {L W D : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (S : SpatialModel L W) (f : W → D) (d₂ : D) {b k : ℕ} (hb : 2 ≤ b)
    (hdeg : S.maxOutDegree ≤ b) :
    maxSpatialVisits S f d₂ k ≤ 2 * b ^ k := by
  refine Finset.sup_le fun l _ ↦ ?_
  have hrec := dfsVisits_le_sum_pow S f d₂ (k - 1) l [l] ⊥
  have hsum : ∑ j ∈ Finset.range (k - 1 + 1), S.maxOutDegree ^ j ≤
      ∑ j ∈ Finset.range (k - 1 + 1), b ^ j := by
    refine Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left hdeg j
  have hgeo : ∑ j ∈ Finset.range (k - 1 + 1), b ^ j ≤ 2 * b ^ (k - 1) := by
    have hmul : (b - 1) * ∑ j ∈ Finset.range (k - 1 + 1), b ^ j + 1 = b ^ (k - 1 + 1) := by
      clear hrec hsum
      induction k - 1 with
      | zero => simp; omega
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
        have h1 : b ^ (n + 1) + (b - 1) * b ^ (n + 1) = b * b ^ (n + 1) := by
          have : 1 + (b - 1) = b := by omega
          calc b ^ (n + 1) + (b - 1) * b ^ (n + 1)
              = (1 + (b - 1)) * b ^ (n + 1) := by ring
            _ = b * b ^ (n + 1) := by rw [this]
        rw [h1, mul_comm, ← pow_succ]
    have hpow_le : b ^ (k - 1 + 1) ≤ (b - 1) * (2 * b ^ (k - 1)) := by
      rw [pow_succ, mul_comm (b ^ (k - 1)) b]
      have : b ≤ (b - 1) * 2 := by omega
      calc b * b ^ (k - 1) ≤ ((b - 1) * 2) * b ^ (k - 1) :=
            Nat.mul_le_mul_right _ this
        _ = (b - 1) * (2 * b ^ (k - 1)) := by ring
    have hstrict : (b - 1) * ∑ j ∈ Finset.range (k - 1 + 1), b ^ j ≤
        (b - 1) * (2 * b ^ (k - 1)) := by omega
    exact Nat.le_of_mul_le_mul_left hstrict (by omega)
  have hpow : b ^ (k - 1) ≤ b ^ k := Nat.pow_le_pow_right (by omega) (Nat.sub_le k 1)
  omega

/-- **Section 4 Corollary (`main.tex:1418-1423`) — Closed-Form Online Monitoring Bound & Spatial
Completeness**:
For any trace `σ` of spatial models with maximum out-degree at most `b` (`2 ≤ b`) and distance
bound `d₂ < k • d_min` (`1 ≤ k`) at every step:
1. At every snapshot `S ∈ σ` and location `l`, depth-limited DFS at cap `k - 1` enumerates every
   simple path from `l` of distance at most `d₂`.
2. Computing the weight of `σ` via the online monotone-table monitor performs at most
   `4 * |σ| * |Q| * 2 ^ |Q| * b ^ k` operations (`O(|σ| · |Q| · 2^{|Q|} · b^k)`). -/
theorem corollary_online_monitoring_complexity {L W D : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] (Q : Type*) [Fintype Q] (σ : Trace L W) (f : W → D) (d₂ : D)
    {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hdeg : ∀ S ∈ σ, S.maxOutDegree ≤ b)
    (hlt : ∀ S ∈ σ, d₂ < k • S.minEdgeWeight f) :
    (∀ S ∈ σ, ∀ (l : L) (xs : List L),
      xs ∈ dfsSimplePaths S f d₂ (k - 1) l [l] ⊥ ↔
        xs.head? = some l ∧ IsWalk S xs ∧ xs.Nodup ∧ edgeListDistance S f xs ≤ d₂) ∧
    onlineTraceOps Q σ f d₂ k ≤ 4 * σ.length * Fintype.card Q * 2 ^ Fintype.card Q * b ^ k := by
  refine ⟨fun S hS l xs ↦ ?_, ?_⟩
  · have hltS : d₂ < (k - 1 + 1) • S.minEdgeWeight f := by
      simpa [Nat.sub_add_cancel hk] using hlt S hS
    exact mem_dfsSimplePaths_complete S f hltS l xs
  · induction σ with
    | nil => simp [onlineTraceOps]
    | cons S σ' ih =>
      have hdegS : S.maxOutDegree ≤ b := hdeg S (List.mem_cons_self ..)
      have hvis : maxSpatialVisits S f d₂ k ≤ 2 * b ^ k := maxSpatialVisits_le S f d₂ hb hdegS
      have hbk_pos : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
      have hstep : onlineStepOps Q (maxSpatialVisits S f d₂ k) ≤
          4 * Fintype.card Q * 2 ^ Fintype.card Q * b ^ k := by
        unfold onlineStepOps
        rw [MonotoneTable.composeTableSemiringOps_eq, Fintype.card_finset]
        have h1 : Fintype.card Q * 2 ^ Fintype.card Q * maxSpatialVisits S f d₂ k ≤
            Fintype.card Q * 2 ^ Fintype.card Q * (2 * b ^ k) :=
          Nat.mul_le_mul_left _ hvis
        have h2 : 2 * Fintype.card Q * 2 ^ Fintype.card Q ≤
            2 * Fintype.card Q * 2 ^ Fintype.card Q * b ^ k :=
          Nat.le_mul_of_pos_right _ (by omega)
        linarith
      have ih' := ih (fun S' hS' ↦ hdeg S' (List.mem_cons_of_mem S hS'))
        (fun S' hS' ↦ hlt S' (List.mem_cons_of_mem S hS'))
      simp only [onlineTraceOps, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
      calc onlineStepOps Q (maxSpatialVisits S f d₂ k) +
              (σ'.map fun S ↦ onlineStepOps Q (maxSpatialVisits S f d₂ k)).sum
          ≤ 4 * Fintype.card Q * 2 ^ Fintype.card Q * b ^ k +
              4 * σ'.length * Fintype.card Q * 2 ^ Fintype.card Q * b ^ k :=
            Nat.add_le_add hstep ih'
        _ = 4 * (σ'.length + 1) * Fintype.card Q * 2 ^ Fintype.card Q * b ^ k := by ring

/-- **Offline Monitoring Complexity Bound**:
Under the same branching hypotheses, the offline backward monitor performs at most
`2 * |σ| * |Q| * b ^ k` operations (`O(|σ| · |Q| · b^k)`), avoiding the `2 ^ |Q|` online table
factor. -/
theorem offline_monitoring_complexity {L W D : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] (Q : Type*) [Fintype Q] (σ : Trace L W) (f : W → D) (d₂ : D)
    {b k : ℕ} (hb : 2 ≤ b) (hdeg : ∀ S ∈ σ, S.maxOutDegree ≤ b) :
    offlineTraceOps Q σ f d₂ k ≤ 2 * σ.length * Fintype.card Q * b ^ k := by
  induction σ with
  | nil => simp [offlineTraceOps]
  | cons S σ' ih =>
    have hvis : maxSpatialVisits S f d₂ k ≤ 2 * b ^ k :=
      maxSpatialVisits_le S f d₂ hb (hdeg S (List.mem_cons_self ..))
    have hstep : Fintype.card Q * maxSpatialVisits S f d₂ k ≤ 2 * Fintype.card Q * b ^ k := by
      calc Fintype.card Q * maxSpatialVisits S f d₂ k
          ≤ Fintype.card Q * (2 * b ^ k) := Nat.mul_le_mul_left _ hvis
        _ = 2 * Fintype.card Q * b ^ k := by ring
    have ih' := ih (fun S' hS' ↦ hdeg S' (List.mem_cons_of_mem S hS'))
    simp only [offlineTraceOps, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
    calc Fintype.card Q * maxSpatialVisits S f d₂ k +
            (σ'.map fun S ↦ Fintype.card Q * maxSpatialVisits S f d₂ k).sum
        ≤ 2 * Fintype.card Q * b ^ k + 2 * σ'.length * Fintype.card Q * b ^ k :=
          Nat.add_le_add hstep ih'
      _ = 2 * (σ'.length + 1) * Fintype.card Q * b ^ k := by ring

/-- A depth-limited monitoring run over spatial models on `(L, W)` with edge-distance function `f`
and distance bound `d₂`, recording the branching cap `maxBranch ≥ 2` and hop cap `maxHops ≥ 1`. -/
@[ext]
structure DepthLimitedRun (L W D : Type*) [Fintype L] [DecidableEq L] [DistanceDomain D]
    (f : W → D) (d₂ : D) where
  /-- Observed finite trace of spatial models. -/
  trace : Trace L W
  /-- Branching cap `b ≥ 2` bounding out-degrees across `trace`. -/
  maxBranch : ℕ
  /-- Hop cap `k ≥ 1` satisfying `d₂ < k • d_min` across `trace`. -/
  maxHops : ℕ
  /-- Non-trivial branching assumption `2 ≤ b`. -/
  branch_ge_two : 2 ≤ maxBranch
  /-- Positive hop-cap assumption `1 ≤ k`. -/
  hops_pos : 1 ≤ maxHops
  /-- Every spatial model in `trace` has maximum out-degree at most `maxBranch`. -/
  deg_le : ∀ S ∈ trace, S.maxOutDegree ≤ maxBranch
  /-- Every spatial model in `trace` satisfies `d₂ < maxHops • S.minEdgeWeight f`. -/
  dist_lt : ∀ S ∈ trace, d₂ < maxHops • S.minEdgeWeight f

/-- **Section 4 Corollary (`main.tex:1418-1423`) — Asymptotic `Cslib.CostIsBigO` Formulation**:
Online monitoring operation count is `O(|σ| · |Q| · 2^{|Q|} · b^k)` in the sense of
`Cslib.CostIsBigO`. -/
theorem corollary_online_monitoring_isBigO {L W D : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] (Q : Type*) [Fintype Q] (f : W → D) (d₂ : D) :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun r : DepthLimitedRun L W D f d₂ ↦
        r.trace.length * Fintype.card Q * 2 ^ Fintype.card Q * r.maxBranch ^ r.maxHops)
      (fun r : DepthLimitedRun L W D f d₂ ↦
        onlineTraceOps Q r.trace f d₂ r.maxHops) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0 4 fun r ↦ ?_
  simpa [Nat.zero_add, mul_assoc] using
    (corollary_online_monitoring_complexity Q r.trace f d₂ r.branch_ge_two r.hops_pos
      r.deg_le r.dist_lt).2

/-! ### Section 5 Case Study: Drone-Swarm Specifications & Joint Non-Vacuity Witnesses -/

/-- Atomic propositions used in the Section 5 drone-swarm case study (`main.tex:1591-1612`). -/
inductive SwarmAtom : Type where
  /-- Location hosts a drone (`drone`). -/
  | drone : SwarmAtom
  /-- Location hosts a stationary ground station (`groundstation`). -/
  | groundstation : SwarmAtom
  /-- Location intersects an obstacle (`obstacle`). -/
  | obstacle : SwarmAtom
  /-- Location lies inside the goal region (`goal`). -/
  | goal : SwarmAtom
  deriving DecidableEq

/-- Counting hop distance function `hops` labeling every communication edge with weight `1 ∈ ENat`
(`main.tex:1614-1617`). -/
def hopsDist : Unit → Unit → ENat := fun _ _ ↦ 1

/-- Section 5 specification `φ₁` (**Establish Communication**, `main.tex:1591-1598`):
`G (◇◇_{[1,2]}^{hops} drone ∨ F_{[0,100]} ◇◇_{[1,2]}^{hops} (drone ∨ groundstation))`. -/
def establishCommunication : STRELFormula SwarmAtom Unit ENat :=
  STRELFormula.globallyInf 0
    (.or
      (STRELFormula.somewhere 1 2 () (.atom .drone))
      (STRELFormula.eventually 0 100
        (STRELFormula.somewhere 1 2 () (.or (.atom .drone) (.atom .groundstation)))))

/-- Section 5 specification `φ₂` (**Reach Avoid**, `main.tex:1605-1609`):
`G (¬ obstacle) ∧ ((drone R_{[0,2]}^{hops} groundstation) U goal)`. -/
def reachAvoid : STRELFormula SwarmAtom Unit ENat :=
  .and
    (STRELFormula.globallyInf 0 (.neg (.atom .obstacle)))
    (.tUntilInf 0
      (.reach 0 2 () (.atom .drone) (.atom .groundstation))
      (.atom .goal))

/-- Concrete 3-location spatial model (`Fin 3`: Drone 0, Drone 1, Ground Station 2) with
communication edges `0 → 1`, `0 → 2`, `1 → 0`, `1 → 2` (maximum out-degree `b = 2`,
minimum hop weight `d_min = 1`). -/
def swarmSampleModel : SpatialModel (Fin 3) Unit where
  edge u v :=
    if (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) then some () else none

/-- Second snapshot of the 3-location drone swarm, adding an edge `2 → 1`. -/
def swarmSampleModelStep1 : SpatialModel (Fin 3) Unit where
  edge u v :=
    if (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨ (u = 2 ∧ v = 1) then
      some ()
    else none

/-- Explicit 1-hop route `0 → 1` in `swarmSampleModel`. -/
private def route01 : Route swarmSampleModel where
  nodes := [0, 1]
  nonempty := by simp
  walk := (isWalk_iff _ _).mpr fun e he ↦ by
    simp only [listEdges_cons_cons, listEdges_singleton, List.mem_singleton] at he
    subst he
    simp [swarmSampleModel]
  edgesNodup := by simp [listEdges_cons_cons, listEdges_singleton]

/-- Explicit 1-hop route `0 → 2` in `swarmSampleModel`. -/
private def route02 : Route swarmSampleModel where
  nodes := [0, 2]
  nonempty := by simp
  walk := (isWalk_iff _ _).mpr fun e he ↦ by
    simp only [listEdges_cons_cons, listEdges_singleton, List.mem_singleton] at he
    subst he
    simp [swarmSampleModel]
  edgesNodup := by simp [listEdges_cons_cons, listEdges_singleton]

/-- Explicit 1-hop route `0 → 1` in `swarmSampleModelStep1`. -/
private def route01Step1 : Route swarmSampleModelStep1 where
  nodes := [0, 1]
  nonempty := by simp
  walk := (isWalk_iff _ _).mpr fun e he ↦ by
    simp only [listEdges_cons_cons, listEdges_singleton, List.mem_singleton] at he
    subst he
    simp [swarmSampleModelStep1]
  edgesNodup := by simp [listEdges_cons_cons, listEdges_singleton]

/-- Both sample spatial models have maximum out-degree equal to `2` and minimum hop weight `1`. -/
theorem swarmSampleModel_degree_and_weight :
    swarmSampleModel.maxOutDegree = 2 ∧
    swarmSampleModelStep1.maxOutDegree = 2 ∧
    swarmSampleModel.minEdgeWeight (hopsDist ()) = 1 ∧
    swarmSampleModelStep1.minEdgeWeight (hopsDist ()) = 1 := by
  have hdeg0 : swarmSampleModel.maxOutDegree = 2 := by
    apply le_antisymm
    · rw [SpatialModel.maxOutDegree_le_iff]
      intro u
      rw [SpatialModel.outDegree_eq_card]
      fin_cases u
      · have hsub : swarmSampleModel.outNeighbors 0 ⊆ ({1, 2} : Finset (Fin 3)) := by
          intro v hv
          simp only [SpatialModel.mem_outNeighbors, swarmSampleModel] at hv
          fin_cases v <;> simp_all
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : swarmSampleModel.outNeighbors 1 ⊆ ({0, 2} : Finset (Fin 3)) := by
          intro v hv
          simp only [SpatialModel.mem_outNeighbors, swarmSampleModel] at hv
          fin_cases v <;> simp_all
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hemp : swarmSampleModel.outNeighbors 2 = ∅ := by
          ext v
          simp only [SpatialModel.mem_outNeighbors, swarmSampleModel, Finset.notMem_empty,
            iff_false]
          fin_cases v <;> simp
        simp [hemp]
    · have hmem : ({1, 2} : Finset (Fin 3)) ⊆ swarmSampleModel.outNeighbors 0 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [SpatialModel.mem_outNeighbors, swarmSampleModel]
      have hcard : 2 ≤ swarmSampleModel.outDegree 0 := by
        rw [SpatialModel.outDegree_eq_card]
        exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hmem)
      exact hcard.trans (swarmSampleModel.outDegree_le_maxOutDegree 0)
  have hdeg1 : swarmSampleModelStep1.maxOutDegree = 2 := by
    apply le_antisymm
    · rw [SpatialModel.maxOutDegree_le_iff]
      intro u
      rw [SpatialModel.outDegree_eq_card]
      fin_cases u
      · have hsub : swarmSampleModelStep1.outNeighbors 0 ⊆ ({1, 2} : Finset (Fin 3)) := by
          intro v hv
          simp only [SpatialModel.mem_outNeighbors, swarmSampleModelStep1] at hv
          fin_cases v <;> simp_all
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : swarmSampleModelStep1.outNeighbors 1 ⊆ ({0, 2} : Finset (Fin 3)) := by
          intro v hv
          simp only [SpatialModel.mem_outNeighbors, swarmSampleModelStep1] at hv
          fin_cases v <;> simp_all
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : swarmSampleModelStep1.outNeighbors 2 ⊆ ({1} : Finset (Fin 3)) := by
          intro v hv
          simp only [SpatialModel.mem_outNeighbors, swarmSampleModelStep1] at hv
          fin_cases v <;> simp_all
        exact (Finset.card_le_card hsub).trans (by decide)
    · have hmem : ({1, 2} : Finset (Fin 3)) ⊆ swarmSampleModelStep1.outNeighbors 0 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [SpatialModel.mem_outNeighbors, swarmSampleModelStep1]
      have hcard : 2 ≤ swarmSampleModelStep1.outDegree 0 := by
        rw [SpatialModel.outDegree_eq_card]
        exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hmem)
      exact hcard.trans (swarmSampleModelStep1.outDegree_le_maxOutDegree 0)
  have hw0 : swarmSampleModel.minEdgeWeight (hopsDist ()) = 1 := by
    apply le_antisymm
    · exact swarmSampleModel.minEdgeWeight_le (hopsDist ())
        (show swarmSampleModel.edge 0 1 = some () by simp [swarmSampleModel])
    · exact swarmSampleModel.le_minEdgeWeight_of_forall (hopsDist ()) fun _ _ _ _ ↦ le_rfl
  have hw1 : swarmSampleModelStep1.minEdgeWeight (hopsDist ()) = 1 := by
    apply le_antisymm
    · exact swarmSampleModelStep1.minEdgeWeight_le (hopsDist ())
        (show swarmSampleModelStep1.edge 0 1 = some () by simp [swarmSampleModelStep1])
    · exact swarmSampleModelStep1.le_minEdgeWeight_of_forall (hopsDist ()) fun _ _ _ _ ↦ le_rfl
  exact ⟨hdeg0, hdeg1, hw0, hw1⟩

/-- Concrete Boolean labeling on the 2-step swarm trace `[swarmSampleModel, swarmSampleModelStep1]`:
locations `0, 1` are drones, location `2` is a ground station, no obstacles occur, and Drone `0`
reaches the goal at step `1` (`swarmSampleModelStep1`). -/
def swarmBoolLabeling : Labeling (Fin 3) Unit SwarmAtom Bool :=
  fun S l a ↦
    match a with
    | .drone => l = 0 || l = 1
    | .groundstation => l = 2
    | .obstacle => false
    | .goal => (S.edge 2 1).isSome && (l = 0)

/-- Variant Boolean labeling where Drone `0` hits an obstacle at step `0`, falsifying
`reachAvoid`. -/
def swarmObstacleLabeling : Labeling (Fin 3) Unit SwarmAtom Bool :=
  fun S l a ↦
    match a with
    | .obstacle => !(S.edge 2 1).isSome && (l = 0)
    | other => swarmBoolLabeling S l other

/-- Concrete quantitative `EReal` labeling on `[swarmSampleModel, swarmSampleModelStep1]` taking
non-trivial finite real values (`5`, `3`, `4`, `-1`, `-4`, `-7`). -/
noncomputable def swarmERealLabeling : Labeling (Fin 3) Unit SwarmAtom EReal :=
  fun S l a ↦
    match a with
    | .drone => if l = 0 ∨ l = 1 then (5 : EReal) else (-5 : EReal)
    | .groundstation => if l = 2 then (3 : EReal) else (-4 : EReal)
    | .obstacle => (-7 : EReal)
    | .goal => if (S.edge 2 1).isSome ∧ l = 0 then (4 : EReal) else (-1 : EReal)

/-- **Joint Non-Vacuity & Case-Study Witness Theorem (Boolean + `EReal` + Complexity)**:
On the non-degenerate 3-location (`|L| = 3`, `b = 2`, `d_min = 1`), 2-step swarm trace
`σ = [swarmSampleModel, swarmSampleModelStep1]` with ego Drone `0`:
1. `σ` satisfies all hypotheses of `DepthLimitedRun` and `corollary_online_monitoring_complexity`
   for `d₂ = 2`, `b = 2`, `k = 3`.
2. `establishCommunication` (`φ₁`) is satisfied and `onlineMonitorSTREL` returns `true`.
3. `reachAvoid` (`φ₂`) is satisfied under `swarmBoolLabeling` (`onlineMonitorSTREL = true`) and
   falsified under `swarmObstacleLabeling` (`onlineMonitorSTREL = false`).
4. Under the quantitative `EReal` labeling `swarmERealLabeling`, `onlineMonitorSTREL` and
   `reachAvoid.eval` both produce the exact finite real robustness value `(3 : EReal)` (neither
   `⊥` nor `⊤`). -/
theorem case_study_joint_witness :
    let σ : Trace (Fin 3) Unit := [swarmSampleModel, swarmSampleModelStep1]
    (∃ r : DepthLimitedRun (Fin 3) Unit ENat (hopsDist ()) 2,
      r.trace = σ ∧ r.maxBranch = 2 ∧ r.maxHops = 3) ∧
    onlineMonitorSTREL hopsDist swarmBoolLabeling establishCommunication 0 σ = true ∧
    onlineMonitorSTREL hopsDist swarmBoolLabeling reachAvoid 0 σ = true ∧
    onlineMonitorSTREL hopsDist swarmObstacleLabeling reachAvoid 0 σ = false ∧
    onlineMonitorSTREL hopsDist swarmERealLabeling reachAvoid 0 σ = (3 : EReal) := by
  let σ : Trace (Fin 3) Unit := [swarmSampleModel, swarmSampleModelStep1]
  have hσne : σ ≠ [] := by simp [σ]
  have hdw := swarmSampleModel_degree_and_weight
  have hrun : ∃ r : DepthLimitedRun (Fin 3) Unit ENat (hopsDist ()) 2,
      r.trace = σ ∧ r.maxBranch = 2 ∧ r.maxHops = 3 := by
    refine ⟨⟨σ, 2, 3, le_rfl, by omega, ?_, ?_⟩, rfl, rfl, rfl⟩
    · intro S hS
      simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl <;> omega
    · intro S hS
      simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · rw [hdw.2.2.1]; decide
      · rw [hdw.2.2.2]; decide
  have hphi1 : onlineMonitorSTREL hopsDist swarmBoolLabeling establishCommunication 0 σ = true := by
    rw [(onlineMonitorSTREL_sound_and_linear hopsDist swarmBoolLabeling
      establishCommunication 0).2 σ hσne]
    simp only [establishCommunication, STRELFormula.eval_globallyInf, STRELFormula.eval_or]
    change (Finset.Ico (0 + 0) σ.length).inf _ = (⊤ : Bool)
    rw [eq_top_iff, Finset.le_inf_iff]
    intro t' ht'
    rw [Finset.mem_Ico] at ht'
    have ht_cases : t' = 0 ∨ t' = 1 := by simp [σ] at ht'; omega
    refine le_trans ?_ le_sup_left
    rw [STRELFormula.eval_somewhere]
    have htlt : t' < σ.length := ht'.2
    simp only [htlt, ↓reduceDIte]
    rcases ht_cases with rfl | rfl
    · have hs0 : route01.start = 0 := by rw [Route.start_eq_head]; rfl
      refine le_trans ?_ (Finset.le_sup ((mem_routesFrom _ _ _).mpr hs0))
      refine le_trans ?_ (Finset.le_sup (f := fun i : Fin route01.nodes.length ↦ _)
        (Finset.mem_univ ⟨1, by decide⟩))
      have hdist : route01.prefixDistance (hopsDist ()) 1 = 1 := by
        rw [Route.prefixDistance_eq_edgeListDistance]
        simp [route01, edgeListDistance_cons_cons, edgeListDistance_singleton,
          swarmSampleModel, hopsDist]
      have h12 : (1 : ENat) ≤ 2 := by decide
      rw [hdist]
      simp [h12, STRELFormula.eval_atom, σ, route01, swarmBoolLabeling]
    · have hs1 : route01Step1.start = 0 := by rw [Route.start_eq_head]; rfl
      refine le_trans ?_ (Finset.le_sup ((mem_routesFrom _ _ _).mpr hs1))
      refine le_trans ?_ (Finset.le_sup (f := fun i : Fin route01Step1.nodes.length ↦ _)
        (Finset.mem_univ ⟨1, by decide⟩))
      have hdist : route01Step1.prefixDistance (hopsDist ()) 1 = 1 := by
        rw [Route.prefixDistance_eq_edgeListDistance]
        simp [route01Step1, edgeListDistance_cons_cons, edgeListDistance_singleton,
          swarmSampleModelStep1, hopsDist]
      have h12 : (1 : ENat) ≤ 2 := by decide
      rw [hdist]
      simp [h12, STRELFormula.eval_atom, σ, route01Step1, swarmBoolLabeling]
  have hphi2_bool : onlineMonitorSTREL hopsDist swarmBoolLabeling reachAvoid 0 σ = true := by
    rw [(onlineMonitorSTREL_sound_and_linear hopsDist swarmBoolLabeling reachAvoid 0).2 σ hσne]
    simp only [reachAvoid, STRELFormula.eval_and, STRELFormula.eval_globallyInf,
      STRELFormula.eval_neg, STRELFormula.eval_atom, STRELFormula.eval_tUntilInf, dmNeg_bool]
    have hno_obs :
        (Finset.Ico (0 + 0) σ.length).inf (fun t' ↦
          !(if h : t' < σ.length then swarmBoolLabeling σ[t'] 0 .obstacle else (⊥ : Bool))) =
          true := by
      change _ = (⊤ : Bool)
      rw [eq_top_iff, Finset.le_inf_iff]
      intro t' ht'
      rw [Finset.mem_Ico] at ht'
      simp [ht'.2, swarmBoolLabeling]
    have hunt :
        (Finset.Ico (0 + 0) σ.length).sup (fun t' ↦
          (if h : t' < σ.length then swarmBoolLabeling σ[t'] 0 .goal else (⊥ : Bool)) ⊓
            (Finset.Ico 0 t').inf fun t'' ↦
              (STRELFormula.reach 0 2 () (.atom .drone) (.atom .groundstation)).eval hopsDist
                swarmBoolLabeling σ 0 t'') = true := by
      apply top_le_iff.mp
      refine le_trans ?_ (Finset.le_sup (Finset.mem_Ico.mpr ⟨by omega, by simp [σ]⟩ :
        1 ∈ Finset.Ico (0 + 0) σ.length))
      have hico : Finset.Ico 0 1 = {0} := by decide
      rw [hico, Finset.inf_singleton]
      have hreach0 :
          (STRELFormula.reach 0 2 () (.atom .drone) (.atom .groundstation)).eval hopsDist
            swarmBoolLabeling σ 0 0 = true := by
        rw [STRELFormula.eval_reach]
        simp only [show 0 < σ.length by simp [σ], ↓reduceDIte]
        apply top_le_iff.mp
        have hs2 : route02.start = 0 := by rw [Route.start_eq_head]; rfl
        refine le_trans ?_ (Finset.le_sup ((mem_routesFrom _ _ _).mpr hs2))
        refine le_trans ?_ (Finset.le_sup (f := fun i : Fin route02.nodes.length ↦ _)
          (Finset.mem_univ ⟨1, by decide⟩))
        have hdist : route02.prefixDistance (hopsDist ()) 1 = 1 := by
          rw [Route.prefixDistance_eq_edgeListDistance]
          simp [route02, edgeListDistance_cons_cons, edgeListDistance_singleton,
            swarmSampleModel, hopsDist]
        have h01 : (1 : ENat) ≤ 2 := by decide
        have h00 : (0 : ENat) ≤ 1 := by decide
        simp only [hdist, h00, h01, and_self, ↓reduceIte, STRELFormula.eval_atom,
          show 0 < σ.length by simp [σ], ↓reduceDIte]
        have hfilt : (Finset.univ.filter fun j : Fin route02.nodes.length ↦ j.val < 1) =
            {⟨0, by decide⟩} := by decide
        rw [hfilt, Finset.inf_singleton]
        simp [σ, route02, swarmBoolLabeling]
      rw [hreach0]
      simp [σ, swarmBoolLabeling, swarmSampleModelStep1]
    rw [hno_obs, hunt]
    rfl
  have hphi2_obs : onlineMonitorSTREL hopsDist swarmObstacleLabeling reachAvoid 0 σ = false := by
    rw [(onlineMonitorSTREL_sound_and_linear hopsDist swarmObstacleLabeling reachAvoid 0).2 σ hσne]
    simp only [reachAvoid, STRELFormula.eval_and, STRELFormula.eval_globallyInf,
      STRELFormula.eval_neg, STRELFormula.eval_atom, dmNeg_bool]
    have hobs_false :
        (Finset.Ico (0 + 0) σ.length).inf (fun t' ↦
          !(if h : t' < σ.length then swarmObstacleLabeling σ[t'] 0 .obstacle else (⊥ : Bool))) =
          false := by
      apply le_bot_iff.mp
      refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨le_rfl, by simp [σ]⟩ :
        0 ∈ Finset.Ico (0 + 0) σ.length)).trans ?_
      simp [σ, swarmObstacleLabeling, swarmSampleModel]
    rw [hobs_false]
    rfl
  have hphi2_ereal :
      onlineMonitorSTREL hopsDist swarmERealLabeling reachAvoid 0 σ = (3 : EReal) := by
    rw [(onlineMonitorSTREL_sound_and_linear hopsDist swarmERealLabeling reachAvoid 0).2 σ hσne]
    simp only [reachAvoid, STRELFormula.eval_and, STRELFormula.eval_globallyInf,
      STRELFormula.eval_neg, STRELFormula.eval_atom, STRELFormula.eval_tUntilInf, dmNeg_ereal]
    have hobs_val :
        (Finset.Ico (0 + 0) σ.length).inf (fun t' ↦
          -(if h : t' < σ.length then swarmERealLabeling σ[t'] 0 .obstacle else ⊥)) =
          (7 : EReal) := by
      have hico : Finset.Ico (0 + 0) σ.length = {0, 1} := by
        simp only [σ, List.length_cons, List.length_nil]
        decide
      rw [hico, Finset.inf_insert, Finset.inf_singleton]
      simp [σ, swarmERealLabeling]
    have hreach0_val :
        (STRELFormula.reach 0 2 () (.atom .drone) (.atom .groundstation)).eval hopsDist
          swarmERealLabeling σ 0 0 = (3 : EReal) := by
      rw [STRELFormula.eval_reach]
      simp only [show 0 < σ.length by simp [σ], ↓reduceDIte]
      apply le_antisymm
      · refine Finset.sup_le fun τ _ ↦ Finset.sup_le fun i _ ↦ ?_
        split_ifs
        · refine inf_le_left.trans ?_
          simp only [STRELFormula.eval_atom, show 0 < σ.length by simp [σ], ↓reduceDIte,
            swarmERealLabeling]
          split_ifs
          · exact le_rfl
          · change ((-4 : ℝ) : EReal) ≤ ((3 : ℝ) : EReal)
            exact EReal.coe_le_coe_iff.mpr (by norm_num)
        · exact bot_le
      · have hs2 : route02.start = 0 := by rw [Route.start_eq_head]; rfl
        refine le_trans ?_ (Finset.le_sup ((mem_routesFrom _ _ _).mpr hs2))
        refine le_trans ?_ (Finset.le_sup (f := fun i : Fin route02.nodes.length ↦ _)
          (Finset.mem_univ ⟨1, by decide⟩))
        have hdist : route02.prefixDistance (hopsDist ()) 1 = 1 := by
          rw [Route.prefixDistance_eq_edgeListDistance]
          simp [route02, edgeListDistance_cons_cons, edgeListDistance_singleton,
            swarmSampleModel, hopsDist]
        have h01 : (1 : ENat) ≤ 2 := by decide
        have h00 : (0 : ENat) ≤ 1 := by decide
        simp only [hdist, h00, h01, and_self, ↓reduceIte, STRELFormula.eval_atom,
          show 0 < σ.length by simp [σ], ↓reduceDIte]
        have hfilt : (Finset.univ.filter fun j : Fin route02.nodes.length ↦ j.val < 1) =
            {⟨0, by decide⟩} := by decide
        rw [hfilt, Finset.inf_singleton]
        simp only [σ, List.getElem_cons_zero, route02, swarmERealLabeling]
        have hle35 : (3 : EReal) ≤ 5 := by exact_mod_cast (by norm_num : (3 : ℝ) ≤ 5)
        exact le_inf le_rfl hle35
    have hunt_val :
        (Finset.Ico (0 + 0) σ.length).sup (fun t' ↦
          (if h : t' < σ.length then swarmERealLabeling σ[t'] 0 .goal else ⊥) ⊓
            (Finset.Ico 0 t').inf fun t'' ↦
              (STRELFormula.reach 0 2 () (.atom .drone) (.atom .groundstation)).eval hopsDist
                swarmERealLabeling σ 0 t'') = (3 : EReal) := by
      have hico : Finset.Ico (0 + 0) σ.length = {0, 1} := by
        simp only [σ, List.length_cons, List.length_nil]
        decide
      rw [hico, Finset.sup_insert, Finset.sup_singleton]
      have hico1 : Finset.Ico 0 1 = {0} := by decide
      rw [Finset.Ico_self, Finset.inf_empty, inf_top_eq, hico1, Finset.inf_singleton, hreach0_val]
      simp only [σ, List.length_cons, List.length_nil, Nat.zero_lt_succ, Nat.lt_succ_self,
        ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, swarmERealLabeling,
        swarmSampleModel, swarmSampleModelStep1]
      have hmin : min (4 : EReal) 3 = 3 :=
        min_eq_right (by exact_mod_cast (by norm_num : (3 : ℝ) ≤ 4))
      have hmax : max (-1 : EReal) 3 = 3 :=
        max_eq_right (by
          change ((-1 : ℝ) : EReal) ≤ ((3 : ℝ) : EReal)
          exact EReal.coe_le_coe_iff.mpr (by norm_num))
      simpa [hmin] using hmax
    rw [hobs_val, hunt_val]
    exact min_eq_right (by exact_mod_cast (by norm_num : (3 : ℝ) ≤ 7))
  exact ⟨hrun, hphi1, hphi2_bool, hphi2_obs, hphi2_ereal⟩

end Papers.arxiv_2503_21906

end
