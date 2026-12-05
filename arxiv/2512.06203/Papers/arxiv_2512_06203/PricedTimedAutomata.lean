module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius Tranquilli, Naman Gupta, "Formal
   State-Machine Models for Uniswap v3 Concentrated-Liquidity AMMs: Priced Timed Automata,
   Finite-State Transducers, and Provable Rounding Bounds", arXiv:2512.06203,
   https://arxiv.org/abs/2512.06203. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Finset.Defs
public import Papers.arxiv_2512_06203.PoolState
public import Papers.arxiv_2512_06203.RoundingCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Priced Timed Automata, Pool Automaton, and TCTL Safety Properties

This module formalizes Section 5 of Tranquilli and Gupta (`arXiv:2512.06203`):

- **Section 5.1 (PTA Syntax, `main.tex:394-410`)**: atomic clock constraints `ClockConstraint`,
  conjunctive clock guards `ClockGuard`, clock valuations `ClockValuation`, reset and delay
  operations, `PricedTimedAutomaton` $\mathcal{A} = (L, \ell_0, X_c, E, \mathrm{Inv}, C)$,
  extended data-bearing PTA `DataPTA` (UPPAAL integer global variables), operational `Cslib.LTS`
  semantics with both continuous real-valued delays (accumulating location cost rate) and
  discrete edge transitions (checking guards, resetting clocks, accumulating edge cost), and
  synchronized network composition `PTANetwork` (`main.tex:409`, `main.tex:455-479`).
- **Section 5.2 (Pool Automaton, `main.tex:411-454`)**: concrete pool automaton `poolPTA` over a
  tick range `tr` with location `ℓ_i` per tick, clock invariant `t ≤ T_max`, discretized swap
  edges resetting clock `t`, tick-crossing edges `ℓ_i → ℓ_{i±1}`, and mint/burn self-loops.
- **Section 5.4 (TCTL Safety, `main.tex:481-495`)**: TCTL invariance operator `tctlAlways`
  (`A[] φ`) and the formal safety theorem `poolPTA_tctl_always_k_bound` establishing
  `A[] (|K - K_0| ≤ n * B_X)` for both standalone pool runs and parallel `Pool || Trader`
  networks.
-/

public section

namespace Papers.arxiv_2512_06203

open scoped NNReal

/-- Atomic clock constraint comparing a real-valued clock against a nonnegative threshold
(`main.tex:107`, `main.tex:404`). -/
inductive ClockConstraint (Clock : Type*) where
  /-- Upper bound `c ≤ k`. -/
  | le (c : Clock) (k : ℝ≥0)
  /-- Strict upper bound `c < k`. -/
  | lt (c : Clock) (k : ℝ≥0)
  /-- Lower bound `c ≥ k`. -/
  | ge (c : Clock) (k : ℝ≥0)
  /-- Strict lower bound `c > k`. -/
  | gt (c : Clock) (k : ℝ≥0)
  /-- Equality constraint `c = k`. -/
  | eq (c : Clock) (k : ℝ≥0)

/-- A clock valuation assigns a nonnegative real time to each clock (`main.tex:403`). -/
abbrev ClockValuation (Clock : Type*) : Type _ :=
  Clock → ℝ≥0

/-- Evaluation of an atomic clock constraint under a valuation `v`. -/
def ClockConstraint.Satisfies {Clock : Type*} (v : ClockValuation Clock) :
    ClockConstraint Clock → Prop
  | .le c k => v c ≤ k
  | .lt c k => v c < k
  | .ge c k => k ≤ v c
  | .gt c k => k < v c
  | .eq c k => v c = k

/-- A conjunctive clock guard `g ∈ G(X_c)` represented as a finite list of atomic constraints
(`main.tex:404-405`). -/
abbrev ClockGuard (Clock : Type*) : Type _ :=
  List (ClockConstraint Clock)

/-- Satisfaction of a conjunctive clock guard under valuation `v`. -/
def ClockGuard.Satisfies {Clock : Type*} (g : ClockGuard Clock) (v : ClockValuation Clock) :
    Prop :=
  ∀ c ∈ g, c.Satisfies v

/-- Delaying all clocks uniformly by `d : ℝ≥0`. -/
def ClockValuation.delay {Clock : Type*} (v : ClockValuation Clock) (d : ℝ≥0) :
    ClockValuation Clock :=
  fun c ↦ v c + d

/-- Resetting all clocks in a finite set `R` to `0`. -/
def ClockValuation.reset {Clock : Type*} [DecidableEq Clock]
    (v : ClockValuation Clock) (R : Finset Clock) : ClockValuation Clock :=
  fun c ↦ if c ∈ R then 0 else v c

/-- Initial all-zero clock valuation. -/
def ClockValuation.zero (Clock : Type*) : ClockValuation Clock :=
  fun _ ↦ 0

/-- An edge `(ℓ, g, a, R, ℓ')` of a priced timed automaton equipped with an edge cost weight
(`main.tex:404`, `main.tex:406`). -/
structure PTAEdge (Loc Clock Act : Type*) where
  /-- Source location `ℓ`. -/
  source : Loc
  /-- Clock guard `g ∈ G(X_c)`. -/
  guard : ClockGuard Clock
  /-- Action label `a ∈ Act`. -/
  action : Act
  /-- Set of clocks `R ⊆ X_c` reset upon taking the edge. -/
  resets : Finset Clock
  /-- Target location `ℓ'`. -/
  target : Loc
  /-- Discrete cost weight `C(e) ∈ ℝ≥0`. -/
  edgeCost : ℝ≥0

/-- Priced timed automaton `A = (L, ℓ₀, X_c, E, Inv, C)` (Section 5.1, `main.tex:396-407`). -/
structure PricedTimedAutomaton (Loc Clock Act : Type*) where
  /-- Initial location `ℓ₀ ∈ L`. -/
  initLoc : Loc
  /-- Set of priced edges `E`. -/
  edges : Set (PTAEdge Loc Clock Act)
  /-- Location invariant map `Inv : L → G(X_c)`. -/
  inv : Loc → ClockGuard Clock
  /-- Per-location cost rate `C(ℓ) ∈ ℝ≥0` per unit elapsed time. -/
  locCostRate : Loc → ℝ≥0

/-- An edge of an UPPAAL-style extended PTA with discrete state variables `Data`, data guard,
and state update relation (`main.tex:417`, `main.tex:430-454`). -/
structure DataPTAEdge (Loc Clock Act Data : Type*) extends PTAEdge Loc Clock Act where
  /-- Discrete variable guard and update relation `(d, d')`. -/
  dataRel : Data → Data → Prop

/-- Extended priced timed automaton with discrete global variables `Data` (`main.tex:411-454`). -/
structure DataPTA (Loc Clock Act Data : Type*) where
  /-- Initial location `ℓ₀`. -/
  initLoc : Loc
  /-- Initial discrete variable predicate. -/
  initData : Data → Prop
  /-- Set of data-bearing edges. -/
  edges : Set (DataPTAEdge Loc Clock Act Data)
  /-- Location clock invariant `Inv : L → G(X_c)`. -/
  inv : Loc → ClockGuard Clock
  /-- Per-location cost rate `C(ℓ) ∈ ℝ≥0`. -/
  locCostRate : Loc → ℝ≥0

/-- Operational configuration `(ℓ, v, d, cost)` of a `DataPTA`. -/
@[ext]
structure PTAConfig (Loc Clock Data : Type*) where
  /-- Current location `ℓ`. -/
  loc : Loc
  /-- Current clock valuation `v : Clock → ℝ≥0`. -/
  valuation : ClockValuation Clock
  /-- Current discrete data valuation `d : Data`. -/
  data : Data
  /-- Accumulated nonnegative cost along the run. -/
  cost : ℝ≥0

/-- Transition labels of the operational timed LTS of a PTA: either a real delay `d` or a discrete
action `a`. -/
inductive PTAStepLabel (Act : Type*) where
  /-- Continuous time delay by `d : ℝ≥0`. -/
  | delay (d : ℝ≥0)
  /-- Discrete edge action `a : Act`. -/
  | act (a : Act)

/-- Operational transition relation of an extended `DataPTA` (`main.tex:107-109`,
`main.tex:396-407`): continuous delays respect the location invariant over `[0, d]` and add
`d * C(ℓ)` to cost; discrete transitions fire an enabled edge, reset its clock set, check the
target invariant, and add `edgeCost`. -/
inductive DataPTAStep {Loc Clock Act Data : Type*} [DecidableEq Clock]
    (A : DataPTA Loc Clock Act Data) :
    PTAConfig Loc Clock Data → PTAStepLabel Act → PTAConfig Loc Clock Data → Prop where
  /-- Continuous time-passage transition of duration `d : ℝ≥0`. -/
  | delay {cfg : PTAConfig Loc Clock Data} (d : ℝ≥0)
      (hinv : ∀ τ : ℝ≥0, τ ≤ d → (A.inv cfg.loc).Satisfies (cfg.valuation.delay τ)) :
      DataPTAStep A cfg (.delay d)
        { cfg with
          valuation := cfg.valuation.delay d
          cost := cfg.cost + d * A.locCostRate cfg.loc }
  /-- Discrete edge transition along an edge `e ∈ A.edges`. -/
  | edge {cfg : PTAConfig Loc Clock Data} {d' : Data} {e : DataPTAEdge Loc Clock Act Data}
      (he : e ∈ A.edges)
      (hsrc : e.source = cfg.loc)
      (hguard : e.guard.Satisfies cfg.valuation)
      (hdata : e.dataRel cfg.data d')
      (hinv : (A.inv e.target).Satisfies (cfg.valuation.reset e.resets)) :
      DataPTAStep A cfg (.act e.action)
        { loc := e.target
          valuation := cfg.valuation.reset e.resets
          data := d'
          cost := cfg.cost + e.edgeCost }

/-- `Cslib.LTS` operational semantics of a `DataPTA`. -/
def DataPTA.toLTS {Loc Clock Act Data : Type*} [DecidableEq Clock]
    (A : DataPTA Loc Clock Act Data) :
    Cslib.LTS (PTAConfig Loc Clock Data) (PTAStepLabel Act) where
  Tr := DataPTAStep A

/-- Initial configuration predicate of a `DataPTA`: at `initLoc`, clocks zeroed, cost zero,
invariant satisfied, and initial discrete data valid. -/
def DataPTA.Init {Loc Clock Act Data : Type*}
    (A : DataPTA Loc Clock Act Data) (cfg : PTAConfig Loc Clock Data) : Prop :=
  cfg.loc = A.initLoc ∧
  cfg.valuation = ClockValuation.zero Clock ∧
  A.initData cfg.data ∧
  cfg.cost = 0 ∧
  (A.inv A.initLoc).Satisfies cfg.valuation

/-- Any pure `PricedTimedAutomaton` embeds into `DataPTA` with trivial `Unit` data. -/
def PricedTimedAutomaton.toDataPTA {Loc Clock Act : Type*}
    (A : PricedTimedAutomaton Loc Clock Act) : DataPTA Loc Clock Act Unit where
  initLoc := A.initLoc
  initData := fun _ ↦ True
  edges := { e | ∃ e₀ ∈ A.edges, e.toPTAEdge = e₀ ∧ e.dataRel = fun _ _ ↦ True }
  inv := A.inv
  locCostRate := A.locCostRate

/-- TCTL safety operator `A[] φ` (`main.tex:492`): property `φ` holds in every state reachable from
any initial state via the LTS `lts`. -/
@[expose]
def tctlAlways {State Label : Type*} (lts : Cslib.LTS State Label)
    (Init : State → Prop) (φ : State → Prop) : Prop :=
  ∀ s₀ s, Init s₀ → lts.CanReach s₀ s → φ s

/-- Equivalence of `tctlAlways` with invariance along all finite `MTr` runs. -/
theorem tctlAlways_iff_mTr {State Label : Type*} (lts : Cslib.LTS State Label)
    (Init : State → Prop) (φ : State → Prop) :
    tctlAlways lts Init φ ↔ ∀ s₀ μs s, Init s₀ → lts.MTr s₀ μs s → φ s := by
  constructor
  · intro h s₀ μs s h0 hmtr
    exact h s₀ s h0 ⟨μs, hmtr⟩
  · intro h s₀ s h0 ⟨μs, hmtr⟩
    exact h s₀ μs s h0 hmtr

/-- `tctlAlways` implies `φ` holds at every point along every infinite `Cslib.LTS.OmegaExecution`
starting from `Init`. -/
theorem tctlAlways_omegaExecution {State Label : Type*} {lts : Cslib.LTS State Label}
    {Init φ : State → Prop} (h : tctlAlways lts Init φ)
    {ss : Cslib.ωSequence State} {μs : Cslib.ωSequence Label}
    (h0 : Init (ss 0)) (hex : lts.OmegaExecution ss μs) (k : ℕ) :
    φ (ss k) := by
  have hmtr : lts.MTr (ss 0) (μs.extract 0 k) (ss k) := hex.extract_mTr (Nat.zero_le k)
  exact h (ss 0) (ss k) h0 ⟨μs.extract 0 k, hmtr⟩

/-- Inductive invariant proof rule for TCTL safety `A[] φ`. -/
theorem tctlAlways_of_inductive {State Label : Type*} {lts : Cslib.LTS State Label}
    {Init I φ : State → Prop}
    (hinit : ∀ s, Init s → I s)
    (hstep : ∀ s μ s', I s → lts.Tr s μ s' → I s')
    (himp : ∀ s, I s → φ s) :
    tctlAlways lts Init φ := by
  intro s₀ s h0 ⟨μs, hmtr⟩
  have hI : ∀ {a b : State} {ls : List Label}, I a → lts.MTr a ls b → I b := by
    intro a b ls hIa hm
    induction hm with
    | refl => exact hIa
    | stepL htr _ ih => exact ih (hstep _ _ _ hIa htr)
  exact himp s (hI (hinit s₀ h0) hmtr)

/-! ### Section 5.2 & 5.4: Concrete Pool PTA and TCTL Safety (`main.tex:411-495`) -/

/-- Action channels of the Uniswap v3 pool automaton (`main.tex:420`, `main.tex:432`,
`main.tex:450-453`). -/
inductive PoolPTAAction where
  /-- Token-`A` intra-tick swap channel `swap0?` with input `δx`. -/
  | swap0 (δx : ℕ)
  /-- Token-`B` intra-tick swap channel `swap1?` with input `δy`. -/
  | swap1 (δy : ℕ)
  /-- Upward tick crossing `ℓ_i → ℓ_{i+1}`. -/
  | crossUp
  /-- Downward tick crossing `ℓ_i → ℓ_{i-1}`. -/
  | crossDown
  /-- Mint liquidity channel `mint!` updating active liquidity at `ℓ_i` (`main.tex:452-453`). -/
  | mint (deltaL : ℕ)
  /-- Burn liquidity channel `burn!` updating active liquidity at `ℓ_i` (`main.tex:452-453`). -/
  | burn (deltaL : ℕ)
  deriving DecidableEq

/-- Integer global state variables carried by the pool PTA (`main.tex:417`, `main.tex:441-443`,
`main.tex:486`), including derived product `K = X * Y` and ghost initial product `K₀`. -/
@[ext]
structure PoolPTAData where
  /-- Token-`A` reserve `X`. -/
  reserveX : ℕ
  /-- Token-`B` reserve `Y`. -/
  reserveY : ℕ
  /-- Active liquidity `L_act`. -/
  activeLiquidity : ℕ
  /-- Cumulative token-`A` fees `F_x`. -/
  feeX : ℕ
  /-- Cumulative token-`B` fees `F_y`. -/
  feeY : ℕ
  /-- Number of swaps executed so far. -/
  swapCount : ℕ
  /-- Ghost variable `K₀` storing the initial product `X₀ * Y₀`. -/
  initialK : ℕ
  deriving DecidableEq

/-- Derived product variable `K := X * Y` in the pool PTA (`main.tex:441-443`). -/
@[expose]
def PoolPTAData.productK (d : PoolPTAData) : ℕ :=
  d.reserveX * d.reserveY

/-- Configuration parameters of the bounded pool PTA (`main.tex:425`, `main.tex:436`,
`main.tex:486-493`). -/
structure PoolPTAParams where
  /-- Finite tick range `Tick`. -/
  tickRange : TickRange
  /-- Initial tick `i₀ ∈ Tick`. -/
  initTick : ℤ
  /-- Proof that `i₀ ∈ Tick`. -/
  initTick_mem : tickRange.Mem initTick
  /-- Maximum dwell time `T_max` in each location (`Inv(ℓ_i) : t ≤ T_max`). -/
  maxDwell : ℝ≥0
  /-- Uniform reserve bound `B_X` (`X ≤ B_X` and `Y ≤ B_X`). -/
  reserveBound : ℕ
  /-- Maximum liquidity bound `L_max`. -/
  maxLiquidity : ℕ
  /-- Maximum number of swaps `n`. -/
  maxSwaps : ℕ
  /-- Per-tick location cost rate `C(ℓ_i)`. -/
  locCostRate : ℤ → ℝ≥0
  /-- Discrete gas/swap edge cost weight. -/
  swapCost : ℝ≥0
  /-- Discrete tick-crossing edge cost weight. -/
  crossCost : ℝ≥0

/-- Clock invariant `t ≤ T_max` on each tick location `ℓ_i` (`main.tex:423-426`). -/
def poolLocationInv (Tmax : ℝ≥0) : ClockGuard Unit :=
  [.le () Tmax]

/-- Swap-edge data relation for `swap0?(δx)` in the pool PTA (`main.tex:430-448`):
`0 < δx`, `X + δx ≤ B_X`, `swapCount < n`, updating `(X, Y)` via `swapX` and incrementing
`swapCount`. -/
def poolSwap0Rel (p : PoolPTAParams) (δx : ℕ) (d d' : PoolPTAData) : Prop :=
  0 < δx ∧
  d.swapCount < p.maxSwaps ∧
  d.reserveX + δx ≤ p.reserveBound ∧
  d' = { d with
    reserveX := (swapX d.reserveX d.reserveY δx).1
    reserveY := (swapX d.reserveX d.reserveY δx).2
    swapCount := d.swapCount + 1 }

/-- Symmetric swap-edge data relation for `swap1?(δy)` in the pool PTA (`main.tex:420`). -/
def poolSwap1Rel (p : PoolPTAParams) (δy : ℕ) (d d' : PoolPTAData) : Prop :=
  0 < δy ∧
  d.swapCount < p.maxSwaps ∧
  d.reserveY + δy ≤ p.reserveBound ∧
  d' = { d with
    reserveX := (swapY d.reserveX d.reserveY δy).1
    reserveY := (swapY d.reserveX d.reserveY δy).2
    swapCount := d.swapCount + 1 }

/-- Tick-crossing data relation: leaves `(X, Y, F_x, F_y, swapCount, K₀)` unchanged and updates
`activeLiquidity` within `0..L_max` (`main.tex:450`). -/
def poolCrossRel (p : PoolPTAParams) (d d' : PoolPTAData) : Prop :=
  ∃ L' ≤ p.maxLiquidity, d' = { d with activeLiquidity := L' }

/-- Mint data relation: increases `activeLiquidity` by `ΔL` within `L_max` (`main.tex:453`). -/
def poolMintRel (p : PoolPTAParams) (deltaL : ℕ) (d d' : PoolPTAData) : Prop :=
  d.activeLiquidity + deltaL ≤ p.maxLiquidity ∧
  d' = { d with activeLiquidity := d.activeLiquidity + deltaL }

/-- Burn data relation: decreases `activeLiquidity` by `ΔL ≤ L_act` (`main.tex:453`). -/
def poolBurnRel (deltaL : ℕ) (d d' : PoolPTAData) : Prop :=
  deltaL ≤ d.activeLiquidity ∧
  d' = { d with activeLiquidity := d.activeLiquidity - deltaL }

/-- Edge set of the pool PTA `A_Pool` (`main.tex:429-453`). -/
inductive PoolPTAEdgeMem (p : PoolPTAParams) :
    DataPTAEdge p.tickRange.Elem Unit PoolPTAAction PoolPTAData → Prop where
  /-- Intra-tick token-`A` swap self-loop resetting clock `t`. -/
  | swap0 (ℓ : p.tickRange.Elem) (δx : ℕ) :
      PoolPTAEdgeMem p
        { source := ℓ
          guard := []
          action := .swap0 δx
          resets := {()}
          target := ℓ
          edgeCost := p.swapCost
          dataRel := poolSwap0Rel p δx }
  /-- Intra-tick token-`B` swap self-loop resetting clock `t`. -/
  | swap1 (ℓ : p.tickRange.Elem) (δy : ℕ) :
      PoolPTAEdgeMem p
        { source := ℓ
          guard := []
          action := .swap1 δy
          resets := {()}
          target := ℓ
          edgeCost := p.swapCost
          dataRel := poolSwap1Rel p δy }
  /-- Upward tick-crossing edge `ℓ_i → ℓ_{i+1}`. -/
  | crossUp (ℓ ℓ' : p.tickRange.Elem) (hstep : ℓ'.1 = ℓ.1 + 1) :
      PoolPTAEdgeMem p
        { source := ℓ
          guard := []
          action := .crossUp
          resets := ∅
          target := ℓ'
          edgeCost := p.crossCost
          dataRel := poolCrossRel p }
  /-- Downward tick-crossing edge `ℓ_i → ℓ_{i-1}`. -/
  | crossDown (ℓ ℓ' : p.tickRange.Elem) (hstep : ℓ'.1 = ℓ.1 - 1) :
      PoolPTAEdgeMem p
        { source := ℓ
          guard := []
          action := .crossDown
          resets := ∅
          target := ℓ'
          edgeCost := p.crossCost
          dataRel := poolCrossRel p }
  /-- Mint self-loop `mint!` at location `ℓ_i` (`main.tex:452-453`). -/
  | mint (ℓ : p.tickRange.Elem) (deltaL : ℕ) :
      PoolPTAEdgeMem p
        { source := ℓ
          guard := []
          action := .mint deltaL
          resets := ∅
          target := ℓ
          edgeCost := p.crossCost
          dataRel := poolMintRel p deltaL }
  /-- Burn self-loop `burn!` at location `ℓ_i` (`main.tex:452-453`). -/
  | burn (ℓ : p.tickRange.Elem) (deltaL : ℕ) :
      PoolPTAEdgeMem p
        { source := ℓ
          guard := []
          action := .burn deltaL
          resets := ∅
          target := ℓ
          edgeCost := p.crossCost
          dataRel := poolBurnRel deltaL }

/-- Concrete Uniswap v3 pool priced timed automaton `A_Pool` (Section 5.2, `main.tex:411-454`). -/
def poolPTA (p : PoolPTAParams) :
    DataPTA p.tickRange.Elem Unit PoolPTAAction PoolPTAData where
  initLoc := ⟨p.initTick, p.initTick_mem⟩
  initData := fun d ↦
    d.reserveX ≤ p.reserveBound ∧
    d.reserveY ≤ p.reserveBound ∧
    d.activeLiquidity ≤ p.maxLiquidity ∧
    d.swapCount = 0 ∧
    d.initialK = d.reserveX * d.reserveY
  edges := { e | PoolPTAEdgeMem p e }
  inv := fun _ ↦ poolLocationInv p.maxDwell
  locCostRate := fun ℓ ↦ p.locCostRate ℓ.1

/-- Inductive invariant for the pool PTA tracking `swapCount ≤ maxSwaps`, bounded reserves, and
`K₀ - swapCount * B_X ≤ K ≤ K₀`. -/
def PoolPTAInv (p : PoolPTAParams) (cfg : PTAConfig p.tickRange.Elem Unit PoolPTAData) : Prop :=
  cfg.data.reserveX ≤ p.reserveBound ∧
  cfg.data.reserveY ≤ p.reserveBound ∧
  cfg.data.activeLiquidity ≤ p.maxLiquidity ∧
  cfg.data.swapCount ≤ p.maxSwaps ∧
  (cfg.data.initialK : ℤ) - ((cfg.data.swapCount * p.reserveBound : ℕ) : ℤ) ≤
    (cfg.data.productK : ℤ) ∧
  (cfg.data.productK : ℤ) ≤ (cfg.data.initialK : ℤ)

/-- Every transition (delay or discrete edge) of `poolPTA p` preserves `PoolPTAInv p`. -/
theorem poolPTA_step_preserves_inv (p : PoolPTAParams)
    {cfg cfg' : PTAConfig p.tickRange.Elem Unit PoolPTAData} {μ : PTAStepLabel PoolPTAAction}
    (hinv : PoolPTAInv p cfg) (hstep : (poolPTA p).toLTS.Tr cfg μ cfg') :
    PoolPTAInv p cfg' := by
  obtain ⟨hX, hY, hL, hcnt, hlo, hhi⟩ := hinv
  cases hstep with
  | delay _ _ =>
      exact ⟨hX, hY, hL, hcnt, hlo, hhi⟩
  | @edge d' e he _ _ hdata _ =>
      cases he with
      | swap0 _ δx =>
          obtain ⟨_, hlt, hX', rfl⟩ := hdata
          have hY' : (swapX cfg.data.reserveX cfg.data.reserveY δx).2 ≤ p.reserveBound :=
            (swapX_snd_le _ _ _).trans hY
          rw [swapX_snd] at hY'
          have ⟨h1lo, h1hi⟩ := (single_swap_bound cfg.data.reserveX cfg.data.reserveY δx).1
          have hX'Z : ((cfg.data.reserveX + δx : ℕ) : ℤ) ≤ (p.reserveBound : ℤ) :=
            Nat.cast_le.mpr hX'
          simp only [PoolPTAInv, PoolPTAData.productK, swapX_fst, swapX_snd, Nat.add_mul, one_mul,
            Nat.cast_add] at hlo hhi h1lo h1hi hX'Z ⊢
          refine ⟨hX', hY', hL, by omega, by linarith [hX'Z], by linarith⟩
      | swap1 _ δy =>
          obtain ⟨_, hlt, hY', rfl⟩ := hdata
          have hX' : (swapY cfg.data.reserveX cfg.data.reserveY δy).1 ≤ p.reserveBound :=
            (swapY_fst_le _ _ _).trans hX
          rw [swapY_fst] at hX'
          have ⟨h1lo, h1hi⟩ := (single_swap_y_bound cfg.data.reserveX cfg.data.reserveY δy).1
          have hY'Z : ((cfg.data.reserveY + δy : ℕ) : ℤ) ≤ (p.reserveBound : ℤ) :=
            Nat.cast_le.mpr hY'
          simp only [PoolPTAInv, PoolPTAData.productK, swapY_fst, swapY_snd, Nat.add_mul, one_mul,
            Nat.cast_add] at hlo hhi h1lo h1hi hY'Z ⊢
          refine ⟨hX', hY', hL, by omega, by linarith [hY'Z], by linarith⟩
      | crossUp _ _ _ =>
          obtain ⟨L', hL', rfl⟩ := hdata
          exact ⟨hX, hY, hL', hcnt, hlo, hhi⟩
      | crossDown _ _ _ =>
          obtain ⟨L', hL', rfl⟩ := hdata
          exact ⟨hX, hY, hL', hcnt, hlo, hhi⟩
      | mint _ _ =>
          obtain ⟨hL', rfl⟩ := hdata
          exact ⟨hX, hY, hL', hcnt, hlo, hhi⟩
      | burn _ _ =>
          obtain ⟨_, rfl⟩ := hdata
          exact ⟨hX, hY, (Nat.sub_le _ _).trans hL, hcnt, hlo, hhi⟩

/-- **TCTL Safety Property (Section 5.4, `main.tex:485-495`)**: the pool PTA satisfies
`A[] (|K - K₀| ≤ n * B_X)` (together with `K₀ - n * B_X ≤ K ≤ K₀` and reserve bounds) over all
reachable timed/priced configurations. -/
theorem poolPTA_tctl_always_k_bound (p : PoolPTAParams) :
    tctlAlways (poolPTA p).toLTS (poolPTA p).Init
      (fun cfg ↦
        (cfg.data.initialK : ℤ) - ((p.maxSwaps * p.reserveBound : ℕ) : ℤ) ≤
          (cfg.data.productK : ℤ) ∧
        (cfg.data.productK : ℤ) ≤ (cfg.data.initialK : ℤ) ∧
        |(cfg.data.productK : ℤ) - (cfg.data.initialK : ℤ)| ≤
          ((p.maxSwaps * p.reserveBound : ℕ) : ℤ)) := by
  refine tctlAlways_of_inductive (I := PoolPTAInv p) ?_ ?_ ?_
  · intro cfg hinit
    obtain ⟨_, _, ⟨hX, hY, hL, hcnt, hK0⟩, _, _⟩ := hinit
    refine ⟨hX, hY, hL, by omega, ?_, ?_⟩ <;>
      simp only [PoolPTAData.productK, hcnt, zero_mul, Nat.cast_zero, sub_zero, hK0, le_refl]
  · intro cfg μ cfg' hI hstep
    exact poolPTA_step_preserves_inv p hI hstep
  · intro cfg ⟨_, _, _, hcnt, hlo, hhi⟩
    have hmul : ((cfg.data.swapCount * p.reserveBound : ℕ) : ℤ) ≤
        ((p.maxSwaps * p.reserveBound : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right p.reserveBound hcnt)
    refine ⟨by linarith, hhi, ?_⟩
    rw [abs_le]
    constructor <;> linarith

/-! ### Parallel Network Composition of PTAs (`main.tex:409`, `main.tex:455-479`) -/

/-- Synchronized product of two `DataPTA`s (e.g., `Pool || Trader`, `main.tex:409`, Figure 2):
both components advance time together on delays and synchronize on shared action labels `Act`. -/
inductive PTANetworkStep {Loc₁ Clock₁ Loc₂ Clock₂ Act Data₁ Data₂ : Type*}
    [DecidableEq Clock₁] [DecidableEq Clock₂]
    (A₁ : DataPTA Loc₁ Clock₁ Act Data₁) (A₂ : DataPTA Loc₂ Clock₂ Act Data₂) :
    PTAConfig Loc₁ Clock₁ Data₁ × PTAConfig Loc₂ Clock₂ Data₂ →
    PTAStepLabel Act →
    PTAConfig Loc₁ Clock₁ Data₁ × PTAConfig Loc₂ Clock₂ Data₂ → Prop where
  /-- Joint continuous time delay `d` advancing both automata simultaneously. -/
  | delay {c₁ c₁' : PTAConfig Loc₁ Clock₁ Data₁} {c₂ c₂' : PTAConfig Loc₂ Clock₂ Data₂} (d : ℝ≥0)
      (h₁ : DataPTAStep A₁ c₁ (.delay d) c₁')
      (h₂ : DataPTAStep A₂ c₂ (.delay d) c₂') :
      PTANetworkStep A₁ A₂ (c₁, c₂) (.delay d) (c₁', c₂')
  /-- Synchronized discrete action `a` taken jointly by both automata. -/
  | sync {c₁ c₁' : PTAConfig Loc₁ Clock₁ Data₁} {c₂ c₂' : PTAConfig Loc₂ Clock₂ Data₂} (a : Act)
      (h₁ : DataPTAStep A₁ c₁ (.act a) c₁')
      (h₂ : DataPTAStep A₂ c₂ (.act a) c₂') :
      PTANetworkStep A₁ A₂ (c₁, c₂) (.act a) (c₁', c₂')

/-- `Cslib.LTS` semantics of the parallel composition `A₁ || A₂`. -/
def ptaNetworkLTS {Loc₁ Clock₁ Loc₂ Clock₂ Act Data₁ Data₂ : Type*}
    [DecidableEq Clock₁] [DecidableEq Clock₂]
    (A₁ : DataPTA Loc₁ Clock₁ Act Data₁) (A₂ : DataPTA Loc₂ Clock₂ Act Data₂) :
    Cslib.LTS (PTAConfig Loc₁ Clock₁ Data₁ × PTAConfig Loc₂ Clock₂ Data₂) (PTAStepLabel Act) where
  Tr := PTANetworkStep A₁ A₂

/-- Any TCTL safety invariant `A[] φ` of component `A₁` lifts automatically to the composed network
`A₁ || A₂` (`main.tex:455-457`). -/
theorem ptaNetwork_lift_tctlAlways_left {Loc₁ Clock₁ Loc₂ Clock₂ Act Data₁ Data₂ : Type*}
    [DecidableEq Clock₁] [DecidableEq Clock₂]
    (A₁ : DataPTA Loc₁ Clock₁ Act Data₁) (A₂ : DataPTA Loc₂ Clock₂ Act Data₂)
    {φ : PTAConfig Loc₁ Clock₁ Data₁ → Prop}
    (hφ : tctlAlways A₁.toLTS A₁.Init φ) :
    tctlAlways (ptaNetworkLTS A₁ A₂) (fun s ↦ A₁.Init s.1 ∧ A₂.Init s.2) (fun s ↦ φ s.1) := by
  intro s₀ s ⟨hinit₁, _⟩ ⟨μs, hmtr⟩
  have hproj : ∀ {a b : PTAConfig Loc₁ Clock₁ Data₁ × PTAConfig Loc₂ Clock₂ Data₂}
      {ls : List (PTAStepLabel Act)},
      (ptaNetworkLTS A₁ A₂).MTr a ls b → A₁.toLTS.MTr a.1 ls b.1 := by
    intro a b ls hm
    induction hm with
    | refl => exact .refl
    | stepL htr _ ih =>
        cases htr with
        | delay _ h₁ _ => exact .stepL h₁ ih
        | sync _ h₁ _ => exact .stepL h₁ ih
  exact hφ s₀.1 s.1 hinit₁ ⟨μs, hproj hmtr⟩

/-- Non-vacuity witness for the pool PTA: starting from `(X = 4, Y = 4, K₀ = 16)` at tick `0` with
`T_max = 5` and cost rate `2`, a continuous delay of `d = 3` advances clock `t` to `3` and
accumulates time cost `6`, followed by a `swap0?(1)` edge resetting `t` to `0`, updating reserves
to `(5, 3)` (`K = 15`), and adding edge cost `1` for total cost `7`. -/
theorem poolPTA_nonvacuity_witness :
    let tr : TickRange := ⟨0, 2, by decide⟩
    let p : PoolPTAParams :=
      { tickRange := tr
        initTick := 0
        initTick_mem := ⟨by decide, by decide⟩
        maxDwell := 5
        reserveBound := 10
        maxLiquidity := 5
        maxSwaps := 3
        locCostRate := fun _ ↦ 2
        swapCost := 1
        crossCost := 1 }
    let cfg0 : PTAConfig tr.Elem Unit PoolPTAData :=
      ⟨⟨0, ⟨by decide, by decide⟩⟩, ClockValuation.zero Unit, ⟨4, 4, 3, 0, 0, 0, 16⟩, 0⟩
    (poolPTA p).Init cfg0 ∧
    ∃ cfg2,
      (poolPTA p).toLTS.MTr cfg0 [.delay 3, .act (.swap0 1)] cfg2 ∧
      cfg2.valuation () = 0 ∧
      cfg2.cost = 7 ∧
      cfg2.data.reserveX = 5 ∧
      cfg2.data.reserveY = 3 ∧
      cfg2.data.productK = 15 := by
  let tr : TickRange := ⟨0, 2, by decide⟩
  let p : PoolPTAParams :=
    { tickRange := tr
      initTick := 0
      initTick_mem := ⟨by decide, by decide⟩
      maxDwell := 5
      reserveBound := 10
      maxLiquidity := 5
      maxSwaps := 3
      locCostRate := fun _ ↦ 2
      swapCost := 1
      crossCost := 1 }
  let ℓ0 : tr.Elem := ⟨0, ⟨by decide, by decide⟩⟩
  let d0 : PoolPTAData := ⟨4, 4, 3, 0, 0, 0, 16⟩
  let cfg0 : PTAConfig tr.Elem Unit PoolPTAData := ⟨ℓ0, ClockValuation.zero Unit, d0, 0⟩
  have hinit : (poolPTA p).Init cfg0 := by
    refine ⟨rfl, rfl, ⟨by decide, by decide, by decide, rfl, rfl⟩, rfl, ?_⟩
    intro c hc
    simp only [poolPTA, poolLocationInv, List.mem_singleton] at hc
    subst hc
    change (0 : ℝ≥0) ≤ 5
    exact zero_le
  let cfg1 : PTAConfig tr.Elem Unit PoolPTAData :=
    { cfg0 with
      valuation := cfg0.valuation.delay 3
      cost := cfg0.cost + 3 * (poolPTA p).locCostRate cfg0.loc }
  have hdelay : (poolPTA p).toLTS.Tr cfg0 (.delay 3) cfg1 := by
    refine DataPTAStep.delay 3 ?_
    intro τ hτ c hc
    simp only [poolPTA, poolLocationInv, List.mem_singleton] at hc
    subst hc
    change (0 : ℝ≥0) + τ ≤ 5
    rw [zero_add]
    exact hτ.trans (by norm_num)
  let d1 : PoolPTAData := { d0 with reserveX := 5, reserveY := 3, swapCount := 1 }
  let e : DataPTAEdge tr.Elem Unit PoolPTAAction PoolPTAData :=
    { source := ℓ0
      guard := []
      action := .swap0 1
      resets := {()}
      target := ℓ0
      edgeCost := p.swapCost
      dataRel := poolSwap0Rel p 1 }
  let cfg2 : PTAConfig tr.Elem Unit PoolPTAData :=
    { loc := ℓ0
      valuation := cfg1.valuation.reset {()}
      data := d1
      cost := cfg1.cost + e.edgeCost }
  have hedge : (poolPTA p).toLTS.Tr cfg1 (.act (.swap0 1)) cfg2 := by
    refine DataPTAStep.edge (e := e) (PoolPTAEdgeMem.swap0 (p := p) ℓ0 1) rfl ?_ ?_ ?_
    · intro c hc; cases hc
    · refine ⟨by decide, by decide, by decide, ?_⟩
      simp only [d1, d0, cfg1, cfg0, swapX_fst, swapX_snd]
    · intro c hc
      simp only [poolPTA, poolLocationInv, List.mem_singleton] at hc
      subst hc
      change (if () ∈ ({()} : Finset Unit) then (0 : ℝ≥0) else cfg1.valuation ()) ≤ 5
      simp only [Finset.mem_singleton, ↓reduceIte, zero_le]
  refine ⟨hinit, cfg2, .stepL hdelay (.stepL hedge .refl), ?_, ?_, rfl, rfl, rfl⟩
  · change (if () ∈ ({()} : Finset Unit) then (0 : ℝ≥0) else cfg1.valuation ()) = 0
    simp only [Finset.mem_singleton, ↓reduceIte]
  · change ((0 : ℝ≥0) + 3 * 2) + 1 = 7
    norm_num

end Papers.arxiv_2512_06203
