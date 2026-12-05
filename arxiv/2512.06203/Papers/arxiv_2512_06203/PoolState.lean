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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniswap v3 Discrete Pool State, Transitions, and Piecewise Invariants

This module formalizes Sections 2.1 and 3 of Tranquilli and Gupta (`arXiv:2512.06203`):

- Finite tick ranges `TickRange` and the geometric tick-to-price mapping `tickPrice`
  ($P_i = \lambda^i$, Section 2.1 and Section 3.1).
- Liquidity-provider positions `LPPosition` and pool configurations `PoolConfig` (Definition 1,
  `main.tex:132-145`), together with derived active liquidity (`main.tex:147-150`) and exact net
  liquidity updates across tick crossings (`main.tex:179-184`) and mint/burn events
  (`main.tex:187`).
- Operational state-machine transitions `poolLTS` modeled as a `Cslib.LTS` (Section 3.2,
  `main.tex:154-188`).
- The tick-wise constant-product invariant `tickInvariant` (Definition 2, `main.tex:195-201`) and
  cross-tick $k$-invariance `SatisfiesCrossTickKInvariance` (Definition 3, `main.tex:205-211`).
-/

public section

namespace Papers.arxiv_2512_06203

/-- A finite contiguous tick range `{i_min, ..., i_max} ⊂ ℤ` (Section 3.1, `main.tex:127`). -/
@[ext]
structure TickRange where
  /-- Lower endpoint `i_min` of the tick range. -/
  minTick : ℤ
  /-- Upper endpoint `i_max` of the tick range. -/
  maxTick : ℤ
  /-- The range is nonempty (`i_min ≤ i_max`). -/
  min_le_max : minTick ≤ maxTick
  deriving DecidableEq

namespace TickRange

/-- Membership predicate `i ∈ Tick` for a tick index `i : ℤ`. -/
@[expose]
def Mem (tr : TickRange) (i : ℤ) : Prop :=
  tr.minTick ≤ i ∧ i ≤ tr.maxTick

instance (tr : TickRange) (i : ℤ) : Decidable (tr.Mem i) :=
  inferInstanceAs (Decidable (tr.minTick ≤ i ∧ i ≤ tr.maxTick))

/-- Characterization of tick-range membership. -/
theorem mem_iff (tr : TickRange) (i : ℤ) :
    tr.Mem i ↔ tr.minTick ≤ i ∧ i ≤ tr.maxTick :=
  Iff.rfl

/-- The finite set of integer ticks in `tr`. -/
def toFinset (tr : TickRange) : Finset ℤ :=
  Finset.Icc tr.minTick tr.maxTick

/-- Membership in `tr.toFinset` matches `tr.Mem`. -/
theorem mem_toFinset_iff (tr : TickRange) (i : ℤ) :
    i ∈ tr.toFinset ↔ tr.Mem i := by
  simp only [toFinset, Finset.mem_Icc, Mem]

/-- The finite subtype of ticks belonging to `tr`. -/
abbrev Elem (tr : TickRange) : Type :=
  { i : ℤ // tr.Mem i }

/-- The minimum tick always belongs to `tr`. -/
theorem minTick_mem (tr : TickRange) : tr.Mem tr.minTick :=
  ⟨le_rfl, tr.min_le_max⟩

/-- The maximum tick always belongs to `tr`. -/
theorem maxTick_mem (tr : TickRange) : tr.Mem tr.maxTick :=
  ⟨tr.min_le_max, le_rfl⟩

/-- `tr.Elem` is finite because it embeds into `Finset.Icc tr.minTick tr.maxTick`. -/
instance finite_elem (tr : TickRange) : Finite tr.Elem := by
  refine Finite.of_injective
    (fun x : tr.Elem ↦ (⟨x.1, (tr.mem_toFinset_iff x.1).2 x.2⟩ : { i : ℤ // i ∈ tr.toFinset })) ?_
  intro x y hxy
  exact Subtype.ext (congrArg (Subtype.val : { i : ℤ // i ∈ tr.toFinset } → ℤ) hxy)

end TickRange

/-- The geometric tick-to-price mapping `P_i = base ^ i` (Section 2.1, `main.tex:94-96`, and
Section 3.1, `main.tex:128`). -/
@[expose]
noncomputable def tickPrice (base : ℝ) (i : ℤ) : ℝ :=
  base ^ i

/-- At tick `0`, the geometric tick price is `1`. -/
@[simp]
theorem tickPrice_zero (base : ℝ) : tickPrice base 0 = 1 :=
  zpow_zero base

/-- At tick `1`, the geometric tick price equals `base`. -/
@[simp]
theorem tickPrice_one (base : ℝ) : tickPrice base 1 = base :=
  zpow_one base

/-- For any positive base `λ > 0`, every tick price `P_i = λ^i` is strictly positive. -/
theorem tickPrice_pos {base : ℝ} (hbase : 0 < base) (i : ℤ) : 0 < tickPrice base i :=
  zpow_pos hbase i

/-- For `λ > 1`, the tick-to-price mapping `i ↦ λ^i` is strictly increasing. -/
theorem tickPrice_strictMono {base : ℝ} (hbase : 1 < base) : StrictMono (tickPrice base) := by
  intro i j hij
  exact zpow_lt_zpow_right₀ hbase hij

/-- Stepping one tick upward multiplies the tick price by `λ`. -/
theorem tickPrice_add_one {base : ℝ} (hbase : base ≠ 0) (i : ℤ) :
    tickPrice base (i + 1) = tickPrice base i * base := by
  simp only [tickPrice, zpow_add_one₀ hbase]

/-- A liquidity-provider position `(L_k, i_ℓ^k, i_u^k)` with `i_ℓ^k < i_u^k` (Section 2.1,
`main.tex:99`, and Definition 1, `main.tex:142`). -/
@[ext]
structure LPPosition (tr : TickRange) where
  /-- Liquidity amount `L_k ∈ ℕ`. -/
  liquidity : ℕ
  /-- Lower tick bound `i_ℓ^k ∈ Tick`. -/
  lower : ℤ
  /-- Upper tick bound `i_u^k ∈ Tick`. -/
  upper : ℤ
  /-- The lower tick lies in `tr`. -/
  lower_mem : tr.Mem lower
  /-- The upper tick lies in `tr`. -/
  upper_mem : tr.Mem upper
  /-- Strict ordering `i_ℓ^k < i_u^k`. -/
  lower_lt_upper : lower < upper
  deriving DecidableEq

namespace LPPosition

/-- A position is active at tick `i_c` iff `i_ℓ ≤ i_c < i_u` (`main.tex:99`, `main.tex:149`). -/
@[expose]
def IsActive {tr : TickRange} (p : LPPosition tr) (i : ℤ) : Prop :=
  p.lower ≤ i ∧ i < p.upper

instance {tr : TickRange} (p : LPPosition tr) (i : ℤ) : Decidable (p.IsActive i) :=
  inferInstanceAs (Decidable (p.lower ≤ i ∧ i < p.upper))

/-- Characterization of position activity at a tick. -/
theorem isActive_iff {tr : TickRange} (p : LPPosition tr) (i : ℤ) :
    p.IsActive i ↔ p.lower ≤ i ∧ i < p.upper :=
  Iff.rfl

end LPPosition

/-- Definition 1 (Pool Configuration, `main.tex:132-145`): a discrete Uniswap v3 pool state
`cfg = (i_c, X, Y, L_act, L, F_x, F_y)` over tick range `tr` and `N` indexed LP positions. -/
@[ext]
structure PoolConfig (tr : TickRange) (N : ℕ) where
  /-- Current tick index `i_c ∈ Tick`. -/
  currentTick : ℤ
  /-- Proof that `i_c ∈ Tick`. -/
  currentTick_mem : tr.Mem currentTick
  /-- Reserve `X ∈ ℕ` of token `A` in minimal units. -/
  reserveX : ℕ
  /-- Reserve `Y ∈ ℕ` of token `B` in minimal units. -/
  reserveY : ℕ
  /-- Active liquidity `L_act ∈ ℕ` at tick `i_c`. -/
  activeLiquidity : ℕ
  /-- Position table `L : Fin N → LPPosition tr`. -/
  positions : Fin N → LPPosition tr
  /-- Cumulative fee-growth variable `F_x ∈ ℕ` for token `A`. -/
  feeX : ℕ
  /-- Cumulative fee-growth variable `F_y ∈ ℕ` for token `B`. -/
  feeY : ℕ

/-- Derived active liquidity at tick `i` from a position map `Lp` (`main.tex:147-150`):
`∑_{k : i_ℓ^k ≤ i < i_u^k} L_k`. -/
def derivedActiveLiquidity {tr : TickRange} {N : ℕ}
    (Lp : Fin N → LPPosition tr) (i : ℤ) : ℕ :=
  ∑ k : Fin N, if (Lp k).IsActive i then (Lp k).liquidity else 0

/-- Net liquidity change `ΔL_j` at tick boundary `j` (`main.tex:182-184`): liquidity of positions
starting at `j` minus liquidity of positions ending at `j`. -/
def netLiquidityDelta {tr : TickRange} {N : ℕ}
    (Lp : Fin N → LPPosition tr) (j : ℤ) : ℤ :=
  ∑ k : Fin N,
    ((if (Lp k).lower = j then ((Lp k).liquidity : ℤ) else 0) -
     (if (Lp k).upper = j then ((Lp k).liquidity : ℤ) else 0))

/-- Consistency predicate asserting that `cfg.activeLiquidity` matches the sum of active positions
(`main.tex:149`). -/
def PoolConfig.LiquidityConsistent {tr : TickRange} {N : ℕ} (cfg : PoolConfig tr N) : Prop :=
  cfg.activeLiquidity = derivedActiveLiquidity cfg.positions cfg.currentTick

/-- Pointwise identity for a single LP position crossing upward from tick `i` to `i + 1`. -/
private lemma position_active_crossUp_int {tr : TickRange} (p : LPPosition tr) (i : ℤ) :
    (if p.IsActive (i + 1) then (p.liquidity : ℤ) else 0) =
      (if p.IsActive i then (p.liquidity : ℤ) else 0) +
      ((if p.lower = i + 1 then (p.liquidity : ℤ) else 0) -
       (if p.upper = i + 1 then (p.liquidity : ℤ) else 0)) := by
  have hlt : p.lower < p.upper := p.lower_lt_upper
  by_cases h1 : p.IsActive i <;> by_cases h2 : p.IsActive (i + 1) <;>
    by_cases hl : p.lower = i + 1 <;> by_cases hu : p.upper = i + 1
  all_goals
    simp only [h1, h2, hl, hu, ↓reduceIte]
    simp only [LPPosition.isActive_iff] at h1 h2
    omega

/-- Upward tick-crossing active-liquidity update law (`main.tex:180-184`): crossing from `i` to
`i + 1` changes `derivedActiveLiquidity` by `+ ΔL_{i+1}`. -/
theorem derivedActiveLiquidity_crossUp {tr : TickRange} {N : ℕ}
    (Lp : Fin N → LPPosition tr) (i : ℤ) :
    (derivedActiveLiquidity Lp (i + 1) : ℤ) =
      (derivedActiveLiquidity Lp i : ℤ) + netLiquidityDelta Lp (i + 1) := by
  simp only [derivedActiveLiquidity, netLiquidityDelta, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero] using
    position_active_crossUp_int (Lp k) i

/-- Downward tick-crossing active-liquidity update law (`main.tex:184`): crossing from `i` to
`i - 1` changes `derivedActiveLiquidity` by `- ΔL_i`. -/
theorem derivedActiveLiquidity_crossDown {tr : TickRange} {N : ℕ}
    (Lp : Fin N → LPPosition tr) (i : ℤ) :
    (derivedActiveLiquidity Lp (i - 1) : ℤ) =
      (derivedActiveLiquidity Lp i : ℤ) - netLiquidityDelta Lp i := by
  have h := derivedActiveLiquidity_crossUp Lp (i - 1)
  have hsub : i - 1 + 1 = i := by ring
  rw [hsub] at h
  linarith

/-- Updating a single LP position `k` (`Mint`/`Burn`, `main.tex:187`) changes derived active
liquidity at tick `i` by the difference between the new and old active contributions of slot `k`. -/
theorem derivedActiveLiquidity_update {tr : TickRange} {N : ℕ}
    (Lp : Fin N → LPPosition tr) (k : Fin N) (p : LPPosition tr) (i : ℤ) :
    (derivedActiveLiquidity (Function.update Lp k p) i : ℤ) +
      (if (Lp k).IsActive i then ((Lp k).liquidity : ℤ) else 0) =
    (derivedActiveLiquidity Lp i : ℤ) +
      (if p.IsActive i then (p.liquidity : ℤ) else 0) := by
  classical
  simp only [derivedActiveLiquidity, Nat.cast_sum]
  have hsplit : ∀ (f : Fin N → ℤ),
      ∑ j : Fin N, f j = f k + ∑ j ∈ Finset.univ.erase k, f j := fun f ↦
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
  rw [hsplit (fun j ↦ ((if (Function.update Lp k p j).IsActive i
        then (Function.update Lp k p j).liquidity else 0 : ℕ) : ℤ)),
      hsplit (fun j ↦ ((if (Lp j).IsActive i then (Lp j).liquidity else 0 : ℕ) : ℤ))]
  have hrest :
      ∑ j ∈ Finset.univ.erase k,
        ((if (Function.update Lp k p j).IsActive i
          then (Function.update Lp k p j).liquidity else 0 : ℕ) : ℤ) =
      ∑ j ∈ Finset.univ.erase k,
        ((if (Lp j).IsActive i then (Lp j).liquidity else 0 : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp only [Function.update_of_ne hne]
  rw [hrest, Function.update_self]
  simp only [apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero]
  ring

/-- Actions of the operational Uniswap v3 pool state machine (Section 3.2, `main.tex:156-188`). -/
inductive PoolAction (tr : TickRange) (N : ℕ) where
  /-- Intra-tick token-`A` swap with input `δx > 0`. -/
  | swap0 (δx : ℕ)
  /-- Intra-tick token-`B` swap with input `δy > 0`. -/
  | swap1 (δy : ℕ)
  /-- Upward tick crossing `i_c → i_c + 1`. -/
  | crossUp
  /-- Downward tick crossing `i_c → i_c - 1`. -/
  | crossDown
  /-- Mint/update LP position at slot `k`. -/
  | mint (k : Fin N) (pos : LPPosition tr)
  /-- Burn (zero out liquidity of) LP position at slot `k`. -/
  | burn (k : Fin N)
  deriving DecidableEq

/-- Predicate identifying swap and tick-crossing actions (excluding mint and burn,
Definition 3, `main.tex:206`). -/
@[expose]
def PoolAction.IsSwapOrCross {tr : TickRange} {N : ℕ} : PoolAction tr N → Prop
  | .swap0 _ | .swap1 _ | .crossUp | .crossDown => True
  | .mint _ _ | .burn _ => False

instance {tr : TickRange} {N : ℕ} (a : PoolAction tr N) : Decidable a.IsSwapOrCross := by
  cases a <;> simp only [PoolAction.IsSwapOrCross] <;> infer_instance

/-- Setting a position's liquidity to zero when burning slot `k`. -/
def LPPosition.zeroLiquidity {tr : TickRange} (p : LPPosition tr) : LPPosition tr where
  liquidity := 0
  lower := p.lower
  upper := p.upper
  lower_mem := p.lower_mem
  upper_mem := p.upper_mem
  lower_lt_upper := p.lower_lt_upper

/-- Operational transition relation `Next` of the discrete pool state machine (Section 3.2,
`main.tex:165-188`), parameterized by discretized output functions `outY` (for token `A` input)
and `outX` (for token `B` input). -/
inductive PoolStep {tr : TickRange} {N : ℕ}
    (outY outX : ℕ → ℕ → ℕ → ℕ → ℤ → ℕ) :
    PoolConfig tr N → PoolAction tr N → PoolConfig tr N → Prop where
  /-- Intra-tick token-`A` swap (`main.tex:168-174`). -/
  | swap0 {cfg : PoolConfig tr N} {δx : ℕ}
      (hL : 0 < cfg.activeLiquidity) (hδ : 0 < δx)
      (hY : outY cfg.reserveX cfg.reserveY δx cfg.activeLiquidity cfg.currentTick ≤ cfg.reserveY) :
      PoolStep outY outX cfg (.swap0 δx)
        { cfg with
          reserveX := cfg.reserveX + δx
          reserveY := cfg.reserveY -
            outY cfg.reserveX cfg.reserveY δx cfg.activeLiquidity cfg.currentTick }
  /-- Symmetric intra-tick token-`B` swap (`main.tex:176`). -/
  | swap1 {cfg : PoolConfig tr N} {δy : ℕ}
      (hL : 0 < cfg.activeLiquidity) (hδ : 0 < δy)
      (hX : outX cfg.reserveX cfg.reserveY δy cfg.activeLiquidity cfg.currentTick ≤ cfg.reserveX) :
      PoolStep outY outX cfg (.swap1 δy)
        { cfg with
          reserveX := cfg.reserveX -
            outX cfg.reserveX cfg.reserveY δy cfg.activeLiquidity cfg.currentTick
          reserveY := cfg.reserveY + δy }
  /-- Upward tick crossing (`main.tex:179-184`). -/
  | crossUp {cfg : PoolConfig tr N} (hmem : tr.Mem (cfg.currentTick + 1)) :
      PoolStep outY outX cfg .crossUp
        { cfg with
          currentTick := cfg.currentTick + 1
          currentTick_mem := hmem
          activeLiquidity := derivedActiveLiquidity cfg.positions (cfg.currentTick + 1) }
  /-- Downward tick crossing (`main.tex:184`). -/
  | crossDown {cfg : PoolConfig tr N} (hmem : tr.Mem (cfg.currentTick - 1)) :
      PoolStep outY outX cfg .crossDown
        { cfg with
          currentTick := cfg.currentTick - 1
          currentTick_mem := hmem
          activeLiquidity := derivedActiveLiquidity cfg.positions (cfg.currentTick - 1) }
  /-- Minting/updating position `k` (`main.tex:187`). -/
  | mint {cfg : PoolConfig tr N} (k : Fin N) (pos : LPPosition tr) :
      PoolStep outY outX cfg (.mint k pos)
        { cfg with
          positions := Function.update cfg.positions k pos
          activeLiquidity := derivedActiveLiquidity (Function.update cfg.positions k pos)
            cfg.currentTick }
  /-- Burning position `k` (`main.tex:187`). -/
  | burn {cfg : PoolConfig tr N} (k : Fin N) :
      PoolStep outY outX cfg (.burn k)
        { cfg with
          positions := Function.update cfg.positions k (cfg.positions k).zeroLiquidity
          activeLiquidity :=
            derivedActiveLiquidity
              (Function.update cfg.positions k (cfg.positions k).zeroLiquidity)
              cfg.currentTick }

/-- The operational pool state machine packaged as a `Cslib.LTS` (Section 3.2). -/
def poolLTS {tr : TickRange} {N : ℕ}
    (outY outX : ℕ → ℕ → ℕ → ℕ → ℤ → ℕ) :
    Cslib.LTS (PoolConfig tr N) (PoolAction tr N) where
  Tr := PoolStep outY outX

/-- Every transition of `poolLTS` preserves liquidity consistency once it holds initially. -/
theorem poolStep_preserves_liquidityConsistent {tr : TickRange} {N : ℕ}
    {outY outX : ℕ → ℕ → ℕ → ℕ → ℤ → ℕ} {cfg cfg' : PoolConfig tr N} {a : PoolAction tr N}
    (hcons : cfg.LiquidityConsistent) (hstep : PoolStep outY outX cfg a cfg') :
    cfg'.LiquidityConsistent := by
  cases hstep with
  | swap0 _ _ _ => exact hcons
  | swap1 _ _ _ => exact hcons
  | crossUp _ => rfl
  | crossDown _ => rfl
  | mint _ _ => rfl
  | burn _ => rfl

/-- Pure tick crossings preserve reserves `(X, Y)` and fee-growth variables `(F_x, F_y)`
(`main.tex:184`). -/
theorem poolStep_crossUp_preserves_reserves_fees {tr : TickRange} {N : ℕ}
    {outY outX : ℕ → ℕ → ℕ → ℕ → ℤ → ℕ} {cfg cfg' : PoolConfig tr N}
    (hstep : PoolStep outY outX cfg .crossUp cfg') :
    cfg'.reserveX = cfg.reserveX ∧ cfg'.reserveY = cfg.reserveY ∧
    cfg'.feeX = cfg.feeX ∧ cfg'.feeY = cfg.feeY := by
  cases hstep
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Downward tick crossings preserve reserves `(X, Y)` and fee-growth variables `(F_x, F_y)`
(`main.tex:184`). -/
theorem poolStep_crossDown_preserves_reserves_fees {tr : TickRange} {N : ℕ}
    {outY outX : ℕ → ℕ → ℕ → ℕ → ℤ → ℕ} {cfg cfg' : PoolConfig tr N}
    (hstep : PoolStep outY outX cfg .crossDown cfg') :
    cfg'.reserveX = cfg.reserveX ∧ cfg'.reserveY = cfg.reserveY ∧
    cfg'.feeX = cfg.feeX ∧ cfg'.feeY = cfg.feeY := by
  cases hstep
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Definition 2 (Tick-wise Invariant, `main.tex:195-201`): for tick `i`, reserves `(X, Y)`,
and active liquidity `L`, `K_i(X, Y, L) := X * Y`. -/
def tickInvariant (_i : ℤ) (X Y _L : ℕ) : ℕ :=
  X * Y

/-- Value of `tickInvariant`. -/
theorem tickInvariant_eq (i : ℤ) (X Y L : ℕ) : tickInvariant i X Y L = X * Y := by
  rfl

/-- The tick-wise invariant evaluated on a pool configuration. -/
def PoolConfig.invariantK {tr : TickRange} {N : ℕ} (cfg : PoolConfig tr N) : ℕ :=
  tickInvariant cfg.currentTick cfg.reserveX cfg.reserveY cfg.activeLiquidity

/-- Value of `PoolConfig.invariantK`. -/
theorem PoolConfig.invariantK_eq {tr : TickRange} {N : ℕ} (cfg : PoolConfig tr N) :
    cfg.invariantK = cfg.reserveX * cfg.reserveY := by
  rfl

/-- Definition 3 (Cross-Tick `k`-Invariance, `main.tex:205-211`): a CLAMM transition system
`(lts, K)` with initial configuration `q₀` and swap/crossing action predicate `IsNoMintBurn`
satisfies cross-tick `k`-invariance if there exist `kbar : ℤ` and `ε : ℕ` such that every
configuration reachable from `q₀` via sequences of swaps and tick crossings satisfies
`|K(q) - kbar| ≤ ε`. -/
def SatisfiesCrossTickKInvariance {State Label : Type*}
    (lts : Cslib.LTS State Label) (K : State → ℕ) (IsNoMintBurn : Label → Prop)
    (q₀ : State) : Prop :=
  ∃ (kbar : ℤ) (ε : ℕ), ∀ (μs : List Label) (q : State),
    (∀ μ ∈ μs, IsNoMintBurn μ) → lts.MTr q₀ μs q →
    |(K q : ℤ) - kbar| ≤ (ε : ℤ)

/-- Characterization of `SatisfiesCrossTickKInvariance`. -/
theorem satisfiesCrossTickKInvariance_iff {State Label : Type*}
    (lts : Cslib.LTS State Label) (K : State → ℕ) (IsNoMintBurn : Label → Prop)
    (q₀ : State) :
    SatisfiesCrossTickKInvariance lts K IsNoMintBurn q₀ ↔
      ∃ (kbar : ℤ) (ε : ℕ), ∀ (μs : List Label) (q : State),
        (∀ μ ∈ μs, IsNoMintBurn μ) → lts.MTr q₀ μs q →
        |(K q : ℤ) - kbar| ≤ (ε : ℤ) := by
  rfl

/-- Non-vacuity witness for Section 3: a three-tick pool (`0..2`) with two overlapping LP
positions (`[0, 2)` of liquidity `3` and `[1, 2)` of liquidity `5`), proving exact derived active
liquidity (`3` at tick `0`, `8` at tick `1`, `ΔL₁ = 5`), and a valid upward tick crossing in
`poolLTS`. -/
theorem poolConfig_nonvacuity_witness :
    let tr : TickRange := ⟨0, 2, by decide⟩
    let p0 : LPPosition tr := ⟨3, 0, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
    let p1 : LPPosition tr := ⟨5, 1, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
    let Lp : Fin 2 → LPPosition tr := fun k ↦ if k = 0 then p0 else p1
    let cfg0 : PoolConfig tr 2 :=
      ⟨0, ⟨by decide, by decide⟩, 10, 10, derivedActiveLiquidity Lp 0, Lp, 0, 0⟩
    cfg0.LiquidityConsistent ∧
    cfg0.activeLiquidity = 3 ∧
    derivedActiveLiquidity Lp 1 = 8 ∧
    netLiquidityDelta Lp 1 = 5 ∧
    (∃ cfg1, (poolLTS (fun x y dx _ _ ↦ y - (x * y) / (x + dx))
        (fun x y dy _ _ ↦ x - (x * y) / (y + dy))).Tr cfg0 .crossUp cfg1 ∧
      cfg1.currentTick = 1 ∧ cfg1.activeLiquidity = 8 ∧ cfg1.invariantK = 100) := by
  let tr : TickRange := ⟨0, 2, by decide⟩
  let p0 : LPPosition tr := ⟨3, 0, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
  let p1 : LPPosition tr := ⟨5, 1, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
  let Lp : Fin 2 → LPPosition tr := fun k ↦ if k = 0 then p0 else p1
  let cfg0 : PoolConfig tr 2 :=
    ⟨0, ⟨by decide, by decide⟩, 10, 10, derivedActiveLiquidity Lp 0, Lp, 0, 0⟩
  have hact0 : derivedActiveLiquidity Lp 0 = 3 := by
    simp only [derivedActiveLiquidity, Fin.sum_univ_two, Lp, LPPosition.IsActive]
    decide
  have hact1 : derivedActiveLiquidity Lp 1 = 8 := by
    simp only [derivedActiveLiquidity, Fin.sum_univ_two, Lp, LPPosition.IsActive]
    decide
  have hdelta1 : netLiquidityDelta Lp 1 = 5 := by
    simp only [netLiquidityDelta, Fin.sum_univ_two, Lp]
    decide
  refine ⟨rfl, hact0, hact1, hdelta1, ?_⟩
  refine ⟨{ cfg0 with
    currentTick := 1
    currentTick_mem := ⟨by decide, by decide⟩
    activeLiquidity := derivedActiveLiquidity Lp 1 }, ?_, rfl, hact1, rfl⟩
  exact PoolStep.crossUp (cfg := cfg0) ⟨by decide, by decide⟩

end Papers.arxiv_2512_06203
