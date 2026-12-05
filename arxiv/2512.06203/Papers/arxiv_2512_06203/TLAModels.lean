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

public import Cslib.Foundations.Data.OmegaSequence.Init
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2512_06203.RoundingCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# TLA+ Specifications, Instantiated Invariants, and Calibrated Bounds

This module formalizes Section 7 of Tranquilli and Gupta (`arXiv:2512.06203`):

- **TLA+ temporal specification semantics (`main.tex:590-599`)**: `TLASpec`, Lamport's stuttering
  satisfaction `TLASpec.Satisfies` (`Init ∧ □[Next]_v`) over `Cslib.ωSequence`, `tlaAlways`
  (`□ P`), `TLASpec.Always` (`Spec ⇒ □ P`), the inductive invariant rule
  `TLASpec.always_of_inductive`, and the correspondence with `Cslib.LTS.OmegaExecution`.
- **Single-direction `ToyCLAMM` and Proposition 1 (`prop:toy-invariant`, `main.tex:605-642`)**:
  universal proof `toyCLAMM_always_invAll` for arbitrary `(Bx, By, LMax, NMax)` and instantiation
  `prop_toy_invariant` for `Bx = By = 10`, `LMax = 0`, `NMax = 3` (`ε = 30`).
- **Bidirectional `ToyCLAMM2Dir` and Proposition 2 (`prop:2dir-invariant`, `main.tex:644-654`)**:
  universal proofs `toyCLAMM2Dir_always_invMax` and `toyCLAMM2Dir_always_invAll` plus
  instantiation `prop_2dir_invariant` for `Bx = By = 10`, `LMax = 0`, `NMax = 3` (`ε = 30`).
- **Rounding-only arbitrage `ToyCLAMM2DirArb` and Proposition 3 (`prop:no-rounding-arb`,
  `main.tex:658-670`)**: exact pool+trader token conservation
  `toyCLAMM2DirArb_always_token_conservation`, universal impossibility
  `toyCLAMM2DirArb_always_not_badArb` for arbitrary `NMax`, instantiations
  `prop_no_rounding_arb` (`NMax = 6`) and `prop_no_rounding_arb_four_swaps` (`NMax = 4`), plus
  the sharpness witness `toyCLAMM2DirArb_nonreturning_profit_witness` showing a 2-swap sequence
  that strictly increases trader value while depleting the pool.
- **Three-tick `ToyCLAMM3Tick` and Proposition 4 (`prop:3tick-invariant`, `main.tex:672-677`)**:
  universal cross-tick proofs `toyCLAMM3Tick_always_invMax` and
  `toyCLAMM3Tick_always_invAll3` plus instantiation `prop_3tick_invariant` for `Bx = By = 10`,
  `LMax = 5`, `NMax = 4`, `(TickMin, TickMid, TickMax) = (0, 1, 2)` (`ε = 40`).
- **Section 7.5 (`main.tex:681-689`)** and **Section 7.7 (`main.tex:679`, `main.tex:711-724`)**:
  non-Uniswap constant-product instantiation `uniswapV2_epsilon_slack` and calibrated relative
  drift bounds `calibrated_relative_drift_six_swaps` and
  `calibrated_relative_drift_hundred_swaps`.
-/

public section

namespace Papers.arxiv_2512_06203

/-! ### TLA+ Temporal Specification Semantics on `Cslib.ωSequence` (`main.tex:590-599`) -/

/-- A TLA+ state-machine specification `Spec ≜ Init ∧ □[Next]_v` over state type `S`
(`main.tex:590-593`). -/
structure TLASpec (S : Type*) where
  /-- Initial-state predicate `Init`. -/
  init : S → Prop
  /-- Next-state action relation `Next`. -/
  next : S → S → Prop

namespace TLASpec

/-- Stuttering step `[Next]_v`: either a `Next` transition or a stuttering step `s' = s`. -/
@[expose]
def StutterStep {S : Type*} (spec : TLASpec S) (s s' : S) : Prop :=
  spec.next s s' ∨ s' = s

/-- A behaviour `σ : Cslib.ωSequence S` satisfies `spec` iff `Init (σ 0)` and every transition
step satisfies `[Next]_v` (`main.tex:592`). -/
@[expose]
def Satisfies {S : Type*} (spec : TLASpec S) (σ : Cslib.ωSequence S) : Prop :=
  spec.init (σ 0) ∧ ∀ t : ℕ, spec.StutterStep (σ t) (σ (t + 1))

/-- TLA+ temporal operator `□ P` ("always `P`") evaluated on a behaviour `σ`. -/
@[expose]
def AlwaysOn {S : Type*} (P : S → Prop) (σ : Cslib.ωSequence S) : Prop :=
  ∀ t : ℕ, P (σ t)

/-- TLA+ safety theorem `Spec ⇒ □ P`: every behaviour satisfying `spec` satisfies `P` in every
state (`main.tex:596-598`). -/
@[expose]
def Always {S : Type*} (spec : TLASpec S) (P : S → Prop) : Prop :=
  ∀ σ : Cslib.ωSequence S, spec.Satisfies σ → AlwaysOn P σ

/-- Inductive invariant rule for TLA+ safety (`Spec ⇒ □ P`): if `I` holds on `Init`, is preserved
by `Next`, and implies `P`, then `spec.Always P`. -/
theorem always_of_inductive {S : Type*} {spec : TLASpec S} {I P : S → Prop}
    (hinit : ∀ s, spec.init s → I s)
    (hnext : ∀ s s', I s → spec.next s s' → I s')
    (himp : ∀ s, I s → P s) :
    spec.Always P := by
  intro σ ⟨h0, hsteps⟩ t
  have hI : I (σ t) := by
    induction t with
    | zero => exact hinit (σ 0) h0
    | succ k ih =>
        rcases hsteps k with hstep | hstutter
        · exact hnext _ _ ih hstep
        · rw [hstutter]
          exact ih
  exact himp (σ t) hI

/-- Unlabelled `Cslib.LTS` induced by a TLA+ specification's stuttering step relation `[Next]_v`. -/
def toLTS {S : Type*} (spec : TLASpec S) : Cslib.LTS S Unit where
  Tr s _ s' := spec.StutterStep s s'

/-- Every TLA+ behaviour `σ` satisfying `spec` yields a `Cslib.LTS.OmegaExecution` of `spec.toLTS`
with `spec.init (σ 0)`. -/
theorem satisfies_iff_omegaExecution {S : Type*} (spec : TLASpec S) (σ : Cslib.ωSequence S) :
    spec.Satisfies σ ↔
      spec.init (σ 0) ∧ spec.toLTS.OmegaExecution σ (Cslib.ωSequence.const ()) :=
  Iff.rfl

/-- Constant stuttering behaviour starting from a fixed state `s₀`. -/
def stutterFrom {S : Type*} (s₀ : S) : Cslib.ωSequence S :=
  Cslib.ωSequence.const s₀

/-- Prepending a finite list of states to an infinite tail of stuttering on the last state yields
a valid TLA+ behaviour whenever `Init` holds on the head and each consecutive pair satisfies
`Next`. -/
@[expose]
def extendStutter {S : Type*} (prefixStates : List S) (finalState : S) : Cslib.ωSequence S :=
  fun t ↦ prefixStates.getD t finalState

end TLASpec

/-! ### Module 1 & 2: `ToyCLAMM` and `ToyCLAMM2Dir` (`main.tex:605-656`) -/

/-- Configuration constants `(Bx, By, LMax, NMax)` shared by `ToyCLAMM` and `ToyCLAMM2Dir`
(`main.tex:608`, `main.tex:645`). -/
@[ext]
structure ToyCLAMMParams where
  /-- Upper bound `Bx` on token-`A` reserve `X`. -/
  boundX : ℕ
  /-- Upper bound `By` on token-`B` reserve `Y`. -/
  boundY : ℕ
  /-- Upper bound `LMax` on active liquidity `LAct`. -/
  maxLiquidity : ℕ
  /-- Maximum swap budget `NMax`. -/
  maxSwaps : ℕ
  deriving DecidableEq

/-- State vector `(X, Y, LAct, step, K0)` of `ToyCLAMM` and `ToyCLAMM2Dir` (`main.tex:609`,
`main.tex:645`). Note that `X, Y, LAct : ℕ` enforces `Inv_NonNeg` (`X ≥ 0 ∧ Y ≥ 0 ∧ LAct ≥ 0`)
structurally. -/
@[ext]
structure ToyCLAMMState where
  /-- Token-`A` reserve `X ∈ ℕ`. -/
  reserveX : ℕ
  /-- Token-`B` reserve `Y ∈ ℕ`. -/
  reserveY : ℕ
  /-- Active liquidity `LAct ∈ ℕ`. -/
  activeLiquidity : ℕ
  /-- Number of swaps executed so far `step ∈ ℕ`. -/
  step : ℕ
  /-- Ghost variable `K0` storing the initial product `X₀ * Y₀`. -/
  initialK : ℕ
  deriving DecidableEq

/-- Derived product expression `K ≜ X * Y` (`main.tex:609`). -/
@[expose]
def ToyCLAMMState.productK (s : ToyCLAMMState) : ℕ :=
  s.reserveX * s.reserveY

/-- Initial-state predicate `Init` of `ToyCLAMM` and `ToyCLAMM2Dir` (`1 ≤ X ≤ Bx`, `1 ≤ Y ≤ By`,
`LAct ≤ LMax`, `step = 0`, `K0 = X * Y`; matches the 855 and 2,542 TLC states in Table 1). -/
@[expose]
def toyCLAMMInit (p : ToyCLAMMParams) (s : ToyCLAMMState) : Prop :=
  1 ≤ s.reserveX ∧ s.reserveX ≤ p.boundX ∧
  1 ≤ s.reserveY ∧ s.reserveY ≤ p.boundY ∧
  s.activeLiquidity ≤ p.maxLiquidity ∧
  s.step = 0 ∧
  s.initialK = s.reserveX * s.reserveY

/-- Token-`A` swap action `Swap0` of `ToyCLAMM` (`main.tex:610-615`). -/
@[expose]
def toyCLAMMSwap0 (p : ToyCLAMMParams) (s s' : ToyCLAMMState) : Prop :=
  ∃ δx : ℕ,
    s.step < p.maxSwaps ∧
    1 ≤ δx ∧
    s.reserveX + δx ≤ p.boundX ∧
    s' = { s with
      reserveX := (swapX s.reserveX s.reserveY δx).1
      reserveY := (swapX s.reserveX s.reserveY δx).2
      step := s.step + 1 }

/-- Symmetric token-`B` swap action `Swap1` of `ToyCLAMM2Dir` (`main.tex:648`). -/
@[expose]
def toyCLAMMSwap1 (p : ToyCLAMMParams) (s s' : ToyCLAMMState) : Prop :=
  ∃ δy : ℕ,
    s.step < p.maxSwaps ∧
    1 ≤ δy ∧
    s.reserveY + δy ≤ p.boundY ∧
    s' = { s with
      reserveX := (swapY s.reserveX s.reserveY δy).1
      reserveY := (swapY s.reserveX s.reserveY δy).2
      step := s.step + 1 }

/-- Next-state relation `Next` of single-direction `ToyCLAMM`: `Swap0 ∨ Stop`
(`main.tex:610-616`). -/
@[expose]
def toyCLAMMNext (p : ToyCLAMMParams) (s s' : ToyCLAMMState) : Prop :=
  toyCLAMMSwap0 p s s' ∨ s' = s

/-- TLA+ specification `Spec_Toy` of single-direction `ToyCLAMM` (`main.tex:632`). -/
@[expose]
def toyCLAMMSpec (p : ToyCLAMMParams) : TLASpec ToyCLAMMState where
  init := toyCLAMMInit p
  next := toyCLAMMNext p

/-- Combined invariant `Inv_All` (`main.tex:622-630`) combining bounded reserves/liquidity and
the `ε`-bounded product constraint `K0 - NMax * Bx ≤ K ≤ K0` (with non-negativity guaranteed
structurally by `ℕ`). -/
@[expose]
def toyCLAMMInvAll (p : ToyCLAMMParams) (s : ToyCLAMMState) : Prop :=
  s.reserveX ≤ p.boundX ∧
  s.reserveY ≤ p.boundY ∧
  s.activeLiquidity ≤ p.maxLiquidity ∧
  (s.initialK : ℤ) - ((p.maxSwaps * p.boundX : ℕ) : ℤ) ≤ (s.productK : ℤ) ∧
  (s.productK : ℤ) ≤ (s.initialK : ℤ)

/-- General combined invariant for asymmetric bidirectional bounds `(Bx, By)` using
`ε = NMax * max Bx By`. -/
@[expose]
def toyCLAMMInvMax (p : ToyCLAMMParams) (s : ToyCLAMMState) : Prop :=
  s.reserveX ≤ p.boundX ∧
  s.reserveY ≤ p.boundY ∧
  s.activeLiquidity ≤ p.maxLiquidity ∧
  (s.initialK : ℤ) - ((p.maxSwaps * max p.boundX p.boundY : ℕ) : ℤ) ≤ (s.productK : ℤ) ∧
  (s.productK : ℤ) ≤ (s.initialK : ℤ)

/-- Step-indexed inductive invariant strengthening `Inv_All` with `step ≤ maxSwaps` and
`K0 - step * B ≤ K ≤ K0`. -/
private def toyCLAMMIndInv (p : ToyCLAMMParams) (B : ℕ) (s : ToyCLAMMState) : Prop :=
  s.reserveX ≤ p.boundX ∧
  s.reserveY ≤ p.boundY ∧
  s.activeLiquidity ≤ p.maxLiquidity ∧
  s.step ≤ p.maxSwaps ∧
  (s.initialK : ℤ) - ((s.step * B : ℕ) : ℤ) ≤ (s.productK : ℤ) ∧
  (s.productK : ℤ) ≤ (s.initialK : ℤ)

private lemma toyCLAMMIndInv_of_init {p : ToyCLAMMParams} {B : ℕ} {s : ToyCLAMMState}
    (hinit : toyCLAMMInit p s) : toyCLAMMIndInv p B s := by
  obtain ⟨_, hX, _, hY, hL, hst, hK0⟩ := hinit
  refine ⟨hX, hY, hL, by omega, ?_, ?_⟩ <;>
    simp only [ToyCLAMMState.productK, hst, zero_mul, Nat.cast_zero, sub_zero, hK0, le_refl]

private lemma toyCLAMMIndInv_of_swap0 {p : ToyCLAMMParams} {B : ℕ} (hB : p.boundX ≤ B)
    {s s' : ToyCLAMMState} (hI : toyCLAMMIndInv p B s) (hstep : toyCLAMMSwap0 p s s') :
    toyCLAMMIndInv p B s' := by
  obtain ⟨_, hY, hL, _, hlo, hhi⟩ := hI
  obtain ⟨δx, hlt, _, hX', rfl⟩ := hstep
  have hY' : (swapX s.reserveX s.reserveY δx).2 ≤ p.boundY :=
    (swapX_snd_le s.reserveX s.reserveY δx).trans hY
  have ⟨h1lo, h1hi⟩ := (single_swap_bound s.reserveX s.reserveY δx).1
  have hBZ : ((s.reserveX + δx : ℕ) : ℤ) ≤ (B : ℤ) := Nat.cast_le.mpr (hX'.trans hB)
  simp only [toyCLAMMIndInv, ToyCLAMMState.productK, swapX_fst, swapX_snd, Nat.add_mul, one_mul,
    Nat.cast_add] at hlo hhi h1lo h1hi hBZ hY' ⊢
  exact ⟨hX', hY', hL, by omega, by linarith [hBZ], by linarith⟩

private lemma toyCLAMMIndInv_of_swap1 {p : ToyCLAMMParams} {B : ℕ} (hB : p.boundY ≤ B)
    {s s' : ToyCLAMMState} (hI : toyCLAMMIndInv p B s) (hstep : toyCLAMMSwap1 p s s') :
    toyCLAMMIndInv p B s' := by
  obtain ⟨hX, _, hL, _, hlo, hhi⟩ := hI
  obtain ⟨δy, hlt, _, hY', rfl⟩ := hstep
  have hX' : (swapY s.reserveX s.reserveY δy).1 ≤ p.boundX :=
    (swapY_fst_le s.reserveX s.reserveY δy).trans hX
  have ⟨h1lo, h1hi⟩ := (single_swap_y_bound s.reserveX s.reserveY δy).1
  have hBZ : ((s.reserveY + δy : ℕ) : ℤ) ≤ (B : ℤ) := Nat.cast_le.mpr (hY'.trans hB)
  simp only [toyCLAMMIndInv, ToyCLAMMState.productK, swapY_fst, swapY_snd, Nat.add_mul, one_mul,
    Nat.cast_add] at hlo hhi h1lo h1hi hBZ hX' ⊢
  exact ⟨hX', hY', hL, by omega, by linarith [hBZ], by linarith⟩

/-- General safety theorem for single-direction `ToyCLAMM` (`main.tex:636`): for arbitrary
parameters `p`, every behaviour of `Spec_Toy` satisfies `□(Inv_All)`. -/
theorem toyCLAMM_always_invAll (p : ToyCLAMMParams) :
    (toyCLAMMSpec p).Always (toyCLAMMInvAll p) := by
  refine TLASpec.always_of_inductive (I := toyCLAMMIndInv p p.boundX) ?_ ?_ ?_
  · exact fun _ ↦ toyCLAMMIndInv_of_init
  · intro s s' hI hnext
    rcases hnext with hsw | rfl
    · exact toyCLAMMIndInv_of_swap0 le_rfl hI hsw
    · exact hI
  · intro s ⟨hX, hY, hL, hst, hlo, hhi⟩
    have hmul : ((s.step * p.boundX : ℕ) : ℤ) ≤ ((p.maxSwaps * p.boundX : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right p.boundX hst)
    exact ⟨hX, hY, hL, by linarith, hhi⟩

/-- Concrete parameters of Proposition 1 and Proposition 2: `Bx = By = 10`, `LMax = 0`,
`NMax = 3` (`main.tex:619`, `main.tex:641`, `main.tex:653`). -/
@[expose]
def toyCLAMMProp1Params : ToyCLAMMParams :=
  ⟨10, 10, 0, 3⟩

/-- **Proposition 1 (Instantiated Single-Tick Invariant, `prop:toy-invariant`,
`main.tex:640-642`)**: for `Bx = By = 10`, `LMax = 0`, `NMax = 3`, every behaviour of `Spec_Toy`
satisfies `□(Inv_All)` with explicit slack `ε = 30`. -/
theorem prop_toy_invariant :
    (toyCLAMMSpec toyCLAMMProp1Params).Always (toyCLAMMInvAll toyCLAMMProp1Params) ∧
    (toyCLAMMSpec toyCLAMMProp1Params).Always
      (fun s ↦ (s.initialK : ℤ) - 30 ≤ (s.productK : ℤ) ∧ (s.productK : ℤ) ≤ (s.initialK : ℤ) ∧
        |(s.productK : ℤ) - (s.initialK : ℤ)| ≤ 30) := by
  have hall := toyCLAMM_always_invAll toyCLAMMProp1Params
  refine ⟨hall, ?_⟩
  intro σ hσ t
  have ⟨_, _, _, hlo, hhi⟩ := hall σ hσ t
  change ((σ t).initialK : ℤ) - 30 ≤ ((σ t).productK : ℤ) at hlo
  refine ⟨hlo, hhi, ?_⟩
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Next-state relation `Next` of bidirectional `ToyCLAMM2Dir`: `Swap0 ∨ Swap1 ∨ Stop`
(`main.tex:645-650`). -/
@[expose]
def toyCLAMM2DirNext (p : ToyCLAMMParams) (s s' : ToyCLAMMState) : Prop :=
  toyCLAMMSwap0 p s s' ∨ toyCLAMMSwap1 p s s' ∨ s' = s

/-- TLA+ specification of bidirectional `ToyCLAMM2Dir` (`main.tex:644-654`). -/
@[expose]
def toyCLAMM2DirSpec (p : ToyCLAMMParams) : TLASpec ToyCLAMMState where
  init := toyCLAMMInit p
  next := toyCLAMM2DirNext p

/-- General bidirectional safety theorem for arbitrary `(Bx, By, LMax, NMax)` with slack
`NMax * max Bx By`. -/
theorem toyCLAMM2Dir_always_invMax (p : ToyCLAMMParams) :
    (toyCLAMM2DirSpec p).Always (toyCLAMMInvMax p) := by
  refine TLASpec.always_of_inductive (I := toyCLAMMIndInv p (max p.boundX p.boundY)) ?_ ?_ ?_
  · exact fun _ ↦ toyCLAMMIndInv_of_init
  · intro s s' hI hnext
    rcases hnext with h0 | h1 | rfl
    · exact toyCLAMMIndInv_of_swap0 (le_max_left _ _) hI h0
    · exact toyCLAMMIndInv_of_swap1 (le_max_right _ _) hI h1
    · exact hI
  · intro s ⟨hX, hY, hL, hst, hlo, hhi⟩
    have hmul : ((s.step * max p.boundX p.boundY : ℕ) : ℤ) ≤
        ((p.maxSwaps * max p.boundX p.boundY : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right _ hst)
    exact ⟨hX, hY, hL, by linarith, hhi⟩

/-- Bidirectional safety theorem with `Inv_All` (`ε = NMax * Bx`) whenever `By ≤ Bx`. -/
theorem toyCLAMM2Dir_always_invAll (p : ToyCLAMMParams) (hBy : p.boundY ≤ p.boundX) :
    (toyCLAMM2DirSpec p).Always (toyCLAMMInvAll p) := by
  intro σ hσ t
  have h := toyCLAMM2Dir_always_invMax p σ hσ t
  simpa only [toyCLAMMInvMax, toyCLAMMInvAll, max_eq_left hBy] using h

/-- **Proposition 2 (Bidirectional Single-Tick Invariant, `prop:2dir-invariant`,
`main.tex:652-654`)**: for `Bx = By = 10`, `LMax = 0`, `NMax = 3`, every behaviour of
`ToyCLAMM2Dir` satisfies `□(Inv_All)` with explicit slack `ε = 30`. -/
theorem prop_2dir_invariant :
    (toyCLAMM2DirSpec toyCLAMMProp1Params).Always (toyCLAMMInvAll toyCLAMMProp1Params) ∧
    (toyCLAMM2DirSpec toyCLAMMProp1Params).Always
      (fun s ↦ (s.initialK : ℤ) - 30 ≤ (s.productK : ℤ) ∧ (s.productK : ℤ) ≤ (s.initialK : ℤ) ∧
        |(s.productK : ℤ) - (s.initialK : ℤ)| ≤ 30) := by
  have hall := toyCLAMM2Dir_always_invAll toyCLAMMProp1Params le_rfl
  refine ⟨hall, ?_⟩
  intro σ hσ t
  have ⟨_, _, _, hlo, hhi⟩ := hall σ hσ t
  change ((σ t).initialK : ℤ) - 30 ≤ ((σ t).productK : ℤ) at hlo
  refine ⟨hlo, hhi, ?_⟩
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Module 3: `ToyCLAMM2DirArb` and Proposition 3 (`main.tex:658-670`) -/

/-- Configuration constants `(Bx, By, LMax, NMax, T0x, T0y)` of `ToyCLAMM2DirArb`
(`main.tex:663`, `main.tex:667`). -/
@[ext]
structure ToyCLAMM2DirArbParams where
  /-- Upper bound `Bx` on token-`A` reserve `X`. -/
  boundX : ℕ
  /-- Upper bound `By` on token-`B` reserve `Y`. -/
  boundY : ℕ
  /-- Upper bound `LMax` on active liquidity `LAct`. -/
  maxLiquidity : ℕ
  /-- Maximum swap budget `NMax`. -/
  maxSwaps : ℕ
  /-- Initial trader token-`A` balance `T0x`. -/
  initTraderX : ℕ
  /-- Initial trader token-`B` balance `T0y`. -/
  initTraderY : ℕ
  deriving DecidableEq

/-- State vector of `ToyCLAMM2DirArb` (`main.tex:659-662`), extending `ToyCLAMM2Dir` with
trader balances `TraderX, TraderY` and ghost variables `X₀, Y₀, Val₀`. -/
@[ext]
structure ToyCLAMM2DirArbState where
  /-- Pool token-`A` reserve `X`. -/
  reserveX : ℕ
  /-- Pool token-`B` reserve `Y`. -/
  reserveY : ℕ
  /-- Pool active liquidity `LAct`. -/
  activeLiquidity : ℕ
  /-- Swap step counter `step`. -/
  step : ℕ
  /-- Ghost initial product `K0 = X₀ * Y₀`. -/
  initialK : ℕ
  /-- Trader token-`A` balance `TraderX`. -/
  traderX : ℕ
  /-- Trader token-`B` balance `TraderY`. -/
  traderY : ℕ
  /-- Ghost initial pool reserve `X₀`. -/
  initReserveX : ℕ
  /-- Ghost initial pool reserve `Y₀`. -/
  initReserveY : ℕ
  /-- Ghost initial trader mark-to-market value `Val₀ = T0x + T0y`. -/
  initVal : ℕ
  deriving DecidableEq

/-- Derived mark-to-market trader value `Val := TraderX + TraderY` (`main.tex:659`). -/
@[expose]
def ToyCLAMM2DirArbState.val (s : ToyCLAMM2DirArbState) : ℕ :=
  s.traderX + s.traderY

/-- Derived pool product `K := X * Y`. -/
@[expose]
def ToyCLAMM2DirArbState.productK (s : ToyCLAMM2DirArbState) : ℕ :=
  s.reserveX * s.reserveY

/-- Rounding-only arbitrage state predicate `BadArb ≜ (X = X₀) ∧ (Y = Y₀) ∧ (Val > Val₀)`
(`main.tex:660-662`). -/
@[expose]
def ToyCLAMM2DirArbState.BadArb (s : ToyCLAMM2DirArbState) : Prop :=
  s.reserveX = s.initReserveX ∧ s.reserveY = s.initReserveY ∧ s.val > s.initVal

/-- Initial-state predicate `Init` of `ToyCLAMM2DirArb` (matches the 10,849 TLC states in
Table 1). -/
def toyCLAMM2DirArbInit (p : ToyCLAMM2DirArbParams) (s : ToyCLAMM2DirArbState) : Prop :=
  1 ≤ s.reserveX ∧ s.reserveX ≤ p.boundX ∧
  1 ≤ s.reserveY ∧ s.reserveY ≤ p.boundY ∧
  s.activeLiquidity ≤ p.maxLiquidity ∧
  s.step = 0 ∧
  s.initialK = s.reserveX * s.reserveY ∧
  s.traderX = p.initTraderX ∧
  s.traderY = p.initTraderY ∧
  s.initReserveX = s.reserveX ∧
  s.initReserveY = s.reserveY ∧
  s.initVal = p.initTraderX + p.initTraderY

/-- Token-`A` swap action transferring `δx` from trader to pool and `Y - Y'` from pool to trader
(`main.tex:659`, `main.tex:683`). -/
def toyCLAMM2DirArbSwap0 (p : ToyCLAMM2DirArbParams) (s s' : ToyCLAMM2DirArbState) : Prop :=
  ∃ δx : ℕ,
    s.step < p.maxSwaps ∧
    1 ≤ δx ∧
    s.reserveX + δx ≤ p.boundX ∧
    δx ≤ s.traderX ∧
    let X' := (swapX s.reserveX s.reserveY δx).1
    let Y' := (swapX s.reserveX s.reserveY δx).2
    s' = { s with
      reserveX := X'
      reserveY := Y'
      step := s.step + 1
      traderX := s.traderX - δx
      traderY := s.traderY + (s.reserveY - Y') }

/-- Symmetric token-`B` swap action transferring `δy` from trader to pool and `X - X'` from pool
to trader (`main.tex:659`). -/
def toyCLAMM2DirArbSwap1 (p : ToyCLAMM2DirArbParams) (s s' : ToyCLAMM2DirArbState) : Prop :=
  ∃ δy : ℕ,
    s.step < p.maxSwaps ∧
    1 ≤ δy ∧
    s.reserveY + δy ≤ p.boundY ∧
    δy ≤ s.traderY ∧
    let X' := (swapY s.reserveX s.reserveY δy).1
    let Y' := (swapY s.reserveX s.reserveY δy).2
    s' = { s with
      reserveX := X'
      reserveY := Y'
      step := s.step + 1
      traderX := s.traderX + (s.reserveX - X')
      traderY := s.traderY - δy }

/-- Next-state relation `Next` of `ToyCLAMM2DirArb`: `Swap0 ∨ Swap1 ∨ Stop`. -/
def toyCLAMM2DirArbNext (p : ToyCLAMM2DirArbParams) (s s' : ToyCLAMM2DirArbState) : Prop :=
  toyCLAMM2DirArbSwap0 p s s' ∨ toyCLAMM2DirArbSwap1 p s s' ∨ s' = s

/-- TLA+ specification of `ToyCLAMM2DirArb` (`main.tex:658-668`). -/
def toyCLAMM2DirArbSpec (p : ToyCLAMM2DirArbParams) : TLASpec ToyCLAMM2DirArbState where
  init := toyCLAMM2DirArbInit p
  next := toyCLAMM2DirArbNext p

/-- Closed-system token conservation invariant for `ToyCLAMM2DirArb`: total pool + trader balances
in both tokens remain constant along every execution. -/
def toyCLAMM2DirArbConservation (p : ToyCLAMM2DirArbParams) (s : ToyCLAMM2DirArbState) : Prop :=
  s.reserveX + s.traderX = s.initReserveX + p.initTraderX ∧
  s.reserveY + s.traderY = s.initReserveY + p.initTraderY ∧
  s.initVal = p.initTraderX + p.initTraderY

/-- Exact token conservation theorem for `ToyCLAMM2DirArb`: both token-`A` and token-`B` totals
across pool and trader are invariant in every reachable state for arbitrary parameters `p`. -/
theorem toyCLAMM2DirArb_always_token_conservation (p : ToyCLAMM2DirArbParams) :
    (toyCLAMM2DirArbSpec p).Always (toyCLAMM2DirArbConservation p) := by
  refine TLASpec.always_of_inductive (I := toyCLAMM2DirArbConservation p) ?_ ?_ (fun _ h ↦ h)
  · intro s hinit
    obtain ⟨_, _, _, _, _, _, _, htx, hty, hx0, hy0, hv0⟩ := hinit
    exact ⟨by omega, by omega, hv0⟩
  · intro s s' ⟨hcx, hcy, hv0⟩ hnext
    rcases hnext with ⟨δx, _, _, _, hδtx, rfl⟩ | ⟨δy, _, _, _, hδty, rfl⟩ | rfl
    · have hY'le : (swapX s.reserveX s.reserveY δx).2 ≤ s.reserveY :=
        swapX_snd_le s.reserveX s.reserveY δx
      simp only [toyCLAMM2DirArbConservation, swapX_fst]
      exact ⟨by omega, by omega, hv0⟩
    · have hX'le : (swapY s.reserveX s.reserveY δy).1 ≤ s.reserveX :=
        swapY_fst_le s.reserveX s.reserveY δy
      simp only [toyCLAMM2DirArbConservation, swapY_snd]
      exact ⟨by omega, by omega, hv0⟩
    · exact ⟨hcx, hcy, hv0⟩

/-- Universal no-rounding-only-arbitrage theorem: for ANY parameters `(Bx, By, LMax, NMax, T0x,
T0y)` — in particular for arbitrary cycle length `NMax` — no behaviour of `ToyCLAMM2DirArb` can
return the pool to `(X₀, Y₀)` while strictly increasing the trader's value `Val`. -/
theorem toyCLAMM2DirArb_always_not_badArb (p : ToyCLAMM2DirArbParams) :
    (toyCLAMM2DirArbSpec p).Always (fun s ↦ ¬ s.BadArb) := by
  intro σ hσ t ⟨hX, hY, hVal⟩
  have ⟨hcx, hcy, hv0⟩ := toyCLAMM2DirArb_always_token_conservation p σ hσ t
  simp only [ToyCLAMM2DirArbState.val] at hVal
  omega

/-- Concrete parameters of Proposition 3 (`prop:no-rounding-arb`, `main.tex:667`, Table 1):
`Bx = By = 10`, `LMax = 0`, `NMax = 6`, `T0x = 10`, `T0y = 0`. -/
@[expose]
def toyCLAMM2DirArbProp3Params : ToyCLAMM2DirArbParams :=
  ⟨10, 10, 0, 6, 10, 0⟩

/-- **Proposition 3 (No Short Rounding-Only Arbitrage, `prop:no-rounding-arb`,
`main.tex:666-668`)**: for `Bx = By = 10`, `LMax = 0`, `NMax = 6`, `T0x = 10`, `T0y = 0`, there
is no behaviour of `ToyCLAMM2DirArb` reaching `BadArb`. -/
theorem prop_no_rounding_arb :
    (toyCLAMM2DirArbSpec toyCLAMM2DirArbProp3Params).Always (fun s ↦ ¬ s.BadArb) :=
  toyCLAMM2DirArb_always_not_badArb toyCLAMM2DirArbProp3Params

/-- Corollary covering the 4-swap parameter variant mentioned in prose (`main.tex:663`,
`main.tex:670`): `Bx = By = 10`, `LMax = 0`, `NMax = 4`, `T0x = 10`, `T0y = 0`. -/
theorem prop_no_rounding_arb_four_swaps :
    (toyCLAMM2DirArbSpec ⟨10, 10, 0, 4, 10, 0⟩).Always (fun s ↦ ¬ s.BadArb) :=
  toyCLAMM2DirArb_always_not_badArb ⟨10, 10, 0, 4, 10, 0⟩

/-- Sharpness and non-vacuity witness for `ToyCLAMM2DirArb`: without returning the pool to
`(X₀, Y₀)`, a 2-swap behaviour starting at `(X₀ = 4, Y₀ = 4, TraderX = 10, TraderY = 0)`
reaches `(X = 3, Y = 4, TraderX = 11, TraderY = 0)` with `Val = 11 > 10 = Val₀`, confirming that
both `toyCLAMM2DirArbSpec` is non-vacuously inhabited and the pool-return condition in `BadArb`
is essential. -/
theorem toyCLAMM2DirArb_nonreturning_profit_witness :
    ∃ σ : Cslib.ωSequence ToyCLAMM2DirArbState,
      (toyCLAMM2DirArbSpec toyCLAMM2DirArbProp3Params).Satisfies σ ∧
      (σ 0).val = 10 ∧ (σ 2).val = 11 ∧ (σ 2).val > (σ 2).initVal ∧
      (σ 2).reserveX = 3 ∧ (σ 2).reserveY = 4 := by
  let s0 : ToyCLAMM2DirArbState := ⟨4, 4, 0, 0, 16, 10, 0, 4, 4, 10⟩
  let s1 : ToyCLAMM2DirArbState := ⟨5, 3, 0, 1, 16, 9, 1, 4, 4, 10⟩
  let s2 : ToyCLAMM2DirArbState := ⟨3, 4, 0, 2, 16, 11, 0, 4, 4, 10⟩
  let σ : Cslib.ωSequence ToyCLAMM2DirArbState := TLASpec.extendStutter [s0, s1] s2
  have h01 : toyCLAMM2DirArbSwap0 toyCLAMM2DirArbProp3Params s0 s1 := by
    refine ⟨1, by decide, by decide, by decide, by decide, ?_⟩
    simp only [s0, s1, swapX_fst, swapX_snd]
  have h12 : toyCLAMM2DirArbSwap1 toyCLAMM2DirArbProp3Params s1 s2 := by
    refine ⟨1, by decide, by decide, by decide, by decide, ?_⟩
    simp only [s1, s2, swapY_fst, swapY_snd]
  refine ⟨σ, ⟨?_, ?_⟩, rfl, rfl, by decide, rfl, rfl⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  · intro t
    match t with
    | 0 => exact Or.inl (Or.inl h01)
    | 1 => exact Or.inl (Or.inr (Or.inl h12))
    | _ + 2 => exact Or.inr rfl

/-! ### Module 4: `ToyCLAMM3Tick` and Proposition 4 (`main.tex:672-677`) -/

/-- Configuration constants of `ToyCLAMM3Tick` (`main.tex:673-676`). -/
@[ext]
structure ToyCLAMM3TickParams where
  /-- Upper bound `Bx` on virtual token-`A` reserve `X`. -/
  boundX : ℕ
  /-- Upper bound `By` on virtual token-`B` reserve `Y`. -/
  boundY : ℕ
  /-- Upper bound `LMax` on active liquidity `LAct`. -/
  maxLiquidity : ℕ
  /-- Maximum step budget `NMax`. -/
  maxSwaps : ℕ
  /-- Minimum tick `TickMin`. -/
  tickMin : ℤ
  /-- Initial middle tick `TickMid`. -/
  tickMid : ℤ
  /-- Maximum tick `TickMax`. -/
  tickMax : ℤ
  /-- Ordering `TickMin ≤ TickMid`. -/
  min_le_mid : tickMin ≤ tickMid
  /-- Ordering `TickMid ≤ TickMax`. -/
  mid_le_max : tickMid ≤ tickMax
  deriving DecidableEq

/-- State vector `(tick, X, Y, LAct, step, K0)` of `ToyCLAMM3Tick` (`main.tex:673`). -/
@[ext]
structure ToyCLAMM3TickState where
  /-- Current tick index `tick ∈ {TickMin, ..., TickMax}`. -/
  tick : ℤ
  /-- Virtual token-`A` reserve `X`. -/
  reserveX : ℕ
  /-- Virtual token-`B` reserve `Y`. -/
  reserveY : ℕ
  /-- Active liquidity `LAct`. -/
  activeLiquidity : ℕ
  /-- Step counter `step`. -/
  step : ℕ
  /-- Ghost initial product `K0 = X₀ * Y₀`. -/
  initialK : ℕ
  deriving DecidableEq

/-- Derived virtual-reserve product `K := X * Y` in `ToyCLAMM3Tick`. -/
@[expose]
def ToyCLAMM3TickState.productK (s : ToyCLAMM3TickState) : ℕ :=
  s.reserveX * s.reserveY

/-- Initial-state predicate `Init` of `ToyCLAMM3Tick` (matches the 54,756 TLC states in Table 1):
starts at `tick = TickMid`, `1 ≤ X ≤ Bx`, `1 ≤ Y ≤ By`, `LAct ≤ LMax`, `step = 0`, `K0 = X * Y`. -/
def toyCLAMM3TickInit (p : ToyCLAMM3TickParams) (s : ToyCLAMM3TickState) : Prop :=
  s.tick = p.tickMid ∧
  1 ≤ s.reserveX ∧ s.reserveX ≤ p.boundX ∧
  1 ≤ s.reserveY ∧ s.reserveY ≤ p.boundY ∧
  s.activeLiquidity ≤ p.maxLiquidity ∧
  s.step = 0 ∧
  s.initialK = s.reserveX * s.reserveY

/-- Intra-tick token-`A` swap in `ToyCLAMM3Tick`. -/
def toyCLAMM3TickSwap0 (p : ToyCLAMM3TickParams) (s s' : ToyCLAMM3TickState) : Prop :=
  ∃ δx : ℕ,
    s.step < p.maxSwaps ∧
    1 ≤ δx ∧
    s.reserveX + δx ≤ p.boundX ∧
    s' = { s with
      reserveX := (swapX s.reserveX s.reserveY δx).1
      reserveY := (swapX s.reserveX s.reserveY δx).2
      step := s.step + 1 }

/-- Intra-tick token-`B` swap in `ToyCLAMM3Tick`. -/
def toyCLAMM3TickSwap1 (p : ToyCLAMM3TickParams) (s s' : ToyCLAMM3TickState) : Prop :=
  ∃ δy : ℕ,
    s.step < p.maxSwaps ∧
    1 ≤ δy ∧
    s.reserveY + δy ≤ p.boundY ∧
    s' = { s with
      reserveX := (swapY s.reserveX s.reserveY δy).1
      reserveY := (swapY s.reserveX s.reserveY δy).2
      step := s.step + 1 }

/-- Upward tick crossing `CrossUp` in `ToyCLAMM3Tick`: increments `tick` within `TickMax`,
adjusts `LAct` within `0..LMax`, increments `step`, and leaves `(X, Y, K0)` unchanged
(`main.tex:673`). -/
def toyCLAMM3TickCrossUp (p : ToyCLAMM3TickParams) (s s' : ToyCLAMM3TickState) : Prop :=
  ∃ L' : ℕ,
    s.step < p.maxSwaps ∧
    s.tick < p.tickMax ∧
    L' ≤ p.maxLiquidity ∧
    s' = { s with tick := s.tick + 1, activeLiquidity := L', step := s.step + 1 }

/-- Downward tick crossing `CrossDown` in `ToyCLAMM3Tick`: decrements `tick` within `TickMin`,
adjusts `LAct` within `0..LMax`, increments `step`, and leaves `(X, Y, K0)` unchanged
(`main.tex:673`). -/
def toyCLAMM3TickCrossDown (p : ToyCLAMM3TickParams) (s s' : ToyCLAMM3TickState) : Prop :=
  ∃ L' : ℕ,
    s.step < p.maxSwaps ∧
    p.tickMin < s.tick ∧
    L' ≤ p.maxLiquidity ∧
    s' = { s with tick := s.tick - 1, activeLiquidity := L', step := s.step + 1 }

/-- Next-state relation `Next` of `ToyCLAMM3Tick`: `Swap0 ∨ Swap1 ∨ CrossUp ∨ CrossDown ∨ Stop`. -/
def toyCLAMM3TickNext (p : ToyCLAMM3TickParams) (s s' : ToyCLAMM3TickState) : Prop :=
  toyCLAMM3TickSwap0 p s s' ∨
  toyCLAMM3TickSwap1 p s s' ∨
  toyCLAMM3TickCrossUp p s s' ∨
  toyCLAMM3TickCrossDown p s s' ∨
  s' = s

/-- TLA+ specification of `ToyCLAMM3Tick` (`main.tex:672-677`). -/
def toyCLAMM3TickSpec (p : ToyCLAMM3TickParams) : TLASpec ToyCLAMM3TickState where
  init := toyCLAMM3TickInit p
  next := toyCLAMM3TickNext p

/-- Combined invariant `Inv_All3` (`main.tex:673-677`) with `ε = NMax * Bx`. -/
@[expose]
def toyCLAMM3TickInvAll3 (p : ToyCLAMM3TickParams) (s : ToyCLAMM3TickState) : Prop :=
  p.tickMin ≤ s.tick ∧ s.tick ≤ p.tickMax ∧
  s.reserveX ≤ p.boundX ∧
  s.reserveY ≤ p.boundY ∧
  s.activeLiquidity ≤ p.maxLiquidity ∧
  (s.initialK : ℤ) - ((p.maxSwaps * p.boundX : ℕ) : ℤ) ≤ (s.productK : ℤ) ∧
  (s.productK : ℤ) ≤ (s.initialK : ℤ)

/-- General combined invariant for `ToyCLAMM3Tick` with asymmetric bounds using
`ε = NMax * max Bx By`. -/
@[expose]
def toyCLAMM3TickInvMax (p : ToyCLAMM3TickParams) (s : ToyCLAMM3TickState) : Prop :=
  p.tickMin ≤ s.tick ∧ s.tick ≤ p.tickMax ∧
  s.reserveX ≤ p.boundX ∧
  s.reserveY ≤ p.boundY ∧
  s.activeLiquidity ≤ p.maxLiquidity ∧
  (s.initialK : ℤ) - ((p.maxSwaps * max p.boundX p.boundY : ℕ) : ℤ) ≤ (s.productK : ℤ) ∧
  (s.productK : ℤ) ≤ (s.initialK : ℤ)

/-- Step-indexed inductive invariant for `ToyCLAMM3Tick`. -/
private def toyCLAMM3TickIndInv (p : ToyCLAMM3TickParams) (B : ℕ) (s : ToyCLAMM3TickState) : Prop :=
  p.tickMin ≤ s.tick ∧ s.tick ≤ p.tickMax ∧
  s.reserveX ≤ p.boundX ∧
  s.reserveY ≤ p.boundY ∧
  s.activeLiquidity ≤ p.maxLiquidity ∧
  s.step ≤ p.maxSwaps ∧
  (s.initialK : ℤ) - ((s.step * B : ℕ) : ℤ) ≤ (s.productK : ℤ) ∧
  (s.productK : ℤ) ≤ (s.initialK : ℤ)

/-- General cross-tick safety theorem for `ToyCLAMM3Tick` with arbitrary bounds `(Bx, By)`. -/
theorem toyCLAMM3Tick_always_invMax (p : ToyCLAMM3TickParams) :
    (toyCLAMM3TickSpec p).Always (toyCLAMM3TickInvMax p) := by
  set B : ℕ := max p.boundX p.boundY
  refine TLASpec.always_of_inductive (I := toyCLAMM3TickIndInv p B) ?_ ?_ ?_
  · intro s ⟨ht, _, hX, _, hY, hL, hst, hK0⟩
    refine ⟨ht ▸ p.min_le_mid, ht ▸ p.mid_le_max, hX, hY, hL, by omega, ?_, ?_⟩ <;>
      simp only [ToyCLAMM3TickState.productK, hst, zero_mul, Nat.cast_zero, sub_zero, hK0, le_refl]
  · intro s s' ⟨htmin, htmax, hX, hY, hL, hst, hlo, hhi⟩ hnext
    rcases hnext with
      ⟨δx, hlt, _, hX', rfl⟩ |
      ⟨δy, hlt, _, hY', rfl⟩ |
      ⟨L', hlt, htick, hL', rfl⟩ |
      ⟨L', hlt, htick, hL', rfl⟩ |
      rfl
    · have hY' : (swapX s.reserveX s.reserveY δx).2 ≤ p.boundY :=
        (swapX_snd_le s.reserveX s.reserveY δx).trans hY
      have ⟨h1lo, h1hi⟩ := (single_swap_bound s.reserveX s.reserveY δx).1
      have hBZ : ((s.reserveX + δx : ℕ) : ℤ) ≤ (B : ℤ) :=
        Nat.cast_le.mpr (hX'.trans (le_max_left _ _))
      simp only [toyCLAMM3TickIndInv, ToyCLAMM3TickState.productK, swapX_fst, swapX_snd,
        Nat.add_mul, one_mul, Nat.cast_add] at hlo hhi h1lo h1hi hBZ hY' ⊢
      exact ⟨htmin, htmax, hX', hY', hL, by omega, by linarith, by linarith⟩
    · have hX' : (swapY s.reserveX s.reserveY δy).1 ≤ p.boundX :=
        (swapY_fst_le s.reserveX s.reserveY δy).trans hX
      have ⟨h1lo, h1hi⟩ := (single_swap_y_bound s.reserveX s.reserveY δy).1
      have hBZ : ((s.reserveY + δy : ℕ) : ℤ) ≤ (B : ℤ) :=
        Nat.cast_le.mpr (hY'.trans (le_max_right _ _))
      simp only [toyCLAMM3TickIndInv, ToyCLAMM3TickState.productK, swapY_fst, swapY_snd,
        Nat.add_mul, one_mul, Nat.cast_add] at hlo hhi h1lo h1hi hBZ hX' ⊢
      exact ⟨htmin, htmax, hX', hY', hL, by omega, by linarith, by linarith⟩
    · simp only [toyCLAMM3TickIndInv, ToyCLAMM3TickState.productK, Nat.add_mul, one_mul,
        Nat.cast_add] at hlo hhi ⊢
      exact ⟨by omega, by omega, hX, hY, hL', by omega,
        by linarith [Int.natCast_nonneg B], hhi⟩
    · simp only [toyCLAMM3TickIndInv, ToyCLAMM3TickState.productK, Nat.add_mul, one_mul,
        Nat.cast_add] at hlo hhi ⊢
      exact ⟨by omega, by omega, hX, hY, hL', by omega,
        by linarith [Int.natCast_nonneg B], hhi⟩
    · exact ⟨htmin, htmax, hX, hY, hL, hst, hlo, hhi⟩
  · intro s ⟨htmin, htmax, hX, hY, hL, hst, hlo, hhi⟩
    have hmul : ((s.step * B : ℕ) : ℤ) ≤ ((p.maxSwaps * B : ℕ) : ℤ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right B hst)
    exact ⟨htmin, htmax, hX, hY, hL, by linarith, hhi⟩

/-- Cross-tick safety theorem for `ToyCLAMM3Tick` with `Inv_All3` (`ε = NMax * Bx`) whenever
`By ≤ Bx`. -/
theorem toyCLAMM3Tick_always_invAll3 (p : ToyCLAMM3TickParams) (hBy : p.boundY ≤ p.boundX) :
    (toyCLAMM3TickSpec p).Always (toyCLAMM3TickInvAll3 p) := by
  intro σ hσ t
  have h := toyCLAMM3Tick_always_invMax p σ hσ t
  simpa only [toyCLAMM3TickInvMax, toyCLAMM3TickInvAll3, max_eq_left hBy] using h

/-- Concrete parameters of Proposition 4 (`prop:3tick-invariant`, `main.tex:676`, Table 1):
`Bx = By = 10`, `LMax = 5`, `NMax = 4`, `(TickMin, TickMid, TickMax) = (0, 1, 2)`. -/
@[expose]
def toyCLAMM3TickProp4Params : ToyCLAMM3TickParams :=
  ⟨10, 10, 5, 4, 0, 1, 2, by decide, by decide⟩

/-- **Proposition 4 (Three-Tick Cross-Tick Invariant, `prop:3tick-invariant`,
`main.tex:675-677`)**: for `Bx = By = 10`, `LMax = 5`, `NMax = 4`, and
`(TickMin, TickMid, TickMax) = (0, 1, 2)`, every behaviour of `ToyCLAMM3Tick` satisfies
`□(Inv_All3)` with explicit slack `ε = 40`. -/
theorem prop_3tick_invariant :
    (toyCLAMM3TickSpec toyCLAMM3TickProp4Params).Always
      (toyCLAMM3TickInvAll3 toyCLAMM3TickProp4Params) ∧
    (toyCLAMM3TickSpec toyCLAMM3TickProp4Params).Always
      (fun s ↦ (s.initialK : ℤ) - 40 ≤ (s.productK : ℤ) ∧ (s.productK : ℤ) ≤ (s.initialK : ℤ) ∧
        |(s.productK : ℤ) - (s.initialK : ℤ)| ≤ 40) := by
  have hall := toyCLAMM3Tick_always_invAll3 toyCLAMM3TickProp4Params le_rfl
  refine ⟨hall, ?_⟩
  intro σ hσ t
  have ⟨_, _, _, _, _, hlo, hhi⟩ := hall σ hσ t
  change ((σ t).initialK : ℤ) - 40 ≤ ((σ t).productK : ℤ) at hlo
  refine ⟨hlo, hhi, ?_⟩
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 7.5 & Section 7.7: Non-Uniswap Example & Calibrated Drift Bounds -/

/-- **Section 7.5 (Non-Uniswap Constant-Product Example, `main.tex:681-689`)**: any Uniswap v2-style
full-range constant-product pool using `X' = X + δ`, `Y' = ⌊K / X'⌋` with reserve bound `B`
satisfies `|K_j - K₀| ≤ n * B` along every sequence of at most `n` fee-free swaps. -/
theorem uniswapV2_epsilon_slack (B maxInput : ℕ)
    {st₀ stEnd : ℕ × ℕ} {δs : List ℕ} {ss : List (ℕ × ℕ)} {n : ℕ}
    (hex : (DiscretizedConstantProductCore.mk B maxInput).toLTS.Execution st₀ δs stEnd ss)
    (hlen : δs.length ≤ n) (j : ℕ) (hj : j < ss.length) :
    |((ss[j].1 * ss[j].2 : ℕ) : ℤ) - ((st₀.1 * st₀.2 : ℕ) : ℤ)| ≤ ((n * B : ℕ) : ℤ) := by
  have h := (DiscretizedConstantProductCore.mk B maxInput).rounding_core_epsilon_slack
    hex hlen j hj
  simpa only [DiscretizedConstantProductCore.productK_eq] using h.2.2

/-- **Section 7.7 (Calibrated Rounding-Only Relative Drift Bound, `main.tex:711-722`)**: for
`B = 10^6`, `n = 6`, and `K₀ ≥ 10^{12}`, the additive slack is `ε = 6 * 10^6` and the relative
invariant drift `ε / K₀` is at most `6 * 10^{-6}` (`0.06` basis points). -/
theorem calibrated_relative_drift_six_swaps {K₀ : ℕ} (hK₀ : 10 ^ 12 ≤ K₀) :
    let B : ℕ := 10 ^ 6
    let n : ℕ := 6
    let ε : ℕ := n * B
    ε = 6 * 10 ^ 6 ∧
    (ε : ℝ) / (K₀ : ℝ) ≤ 6 * (10 : ℝ) ^ (-6 : ℤ) := by
  refine ⟨by decide, ?_⟩
  have hK₀R : (10 ^ 12 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
  have hK₀pos : (0 : ℝ) < (K₀ : ℝ) := by linarith [show (0 : ℝ) < (10 ^ 12 : ℝ) by norm_num]
  rw [div_le_iff₀ hK₀pos]
  push_cast
  nlinarith [show (6 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * (10 ^ 12 : ℝ) = 6 * (10 ^ 6 : ℝ) by norm_num]

/-- **Section 7.4 Scaling Remark (`main.tex:679`)**: for `B = 10^6`, `n = 100`, and `K₀ ≥ 10^{18}`,
the cumulative slack is `ε = 10^8` and the relative drift `ε / K₀` is at most `10^{-10}`. -/
theorem calibrated_relative_drift_hundred_swaps {K₀ : ℕ} (hK₀ : 10 ^ 18 ≤ K₀) :
    let B : ℕ := 10 ^ 6
    let n : ℕ := 100
    let ε : ℕ := n * B
    ε = 10 ^ 8 ∧
    (ε : ℝ) / (K₀ : ℝ) ≤ (10 : ℝ) ^ (-10 : ℤ) := by
  refine ⟨by decide, ?_⟩
  have hK₀R : (10 ^ 18 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
  have hK₀pos : (0 : ℝ) < (K₀ : ℝ) := by linarith [show (0 : ℝ) < (10 ^ 18 : ℝ) by norm_num]
  rw [div_le_iff₀ hK₀pos]
  push_cast
  nlinarith [show (10 : ℝ) ^ (-10 : ℤ) * (10 ^ 18 : ℝ) = 100 * (10 ^ 6 : ℝ) by norm_num]

/-- Non-vacuity witness for `ToyCLAMM` and `ToyCLAMM2Dir`: a concrete 2-swap behaviour (one
`Swap0`, one `Swap1`) satisfying `toyCLAMM2DirSpec toyCLAMMProp1Params`, plus a concrete 1-swap
behaviour satisfying `toyCLAMMSpec toyCLAMMProp1Params`. -/
theorem toyCLAMM_and_2Dir_nonvacuity_witness :
    (∃ σ₁ : Cslib.ωSequence ToyCLAMMState,
      (toyCLAMMSpec toyCLAMMProp1Params).Satisfies σ₁ ∧
      (σ₁ 0).productK = 16 ∧ (σ₁ 1).productK = 15) ∧
    (∃ σ₂ : Cslib.ωSequence ToyCLAMMState,
      (toyCLAMM2DirSpec toyCLAMMProp1Params).Satisfies σ₂ ∧
      (σ₂ 0).productK = 16 ∧ (σ₂ 1).productK = 15 ∧ (σ₂ 2).productK = 12) := by
  let s0 : ToyCLAMMState := ⟨4, 4, 0, 0, 16⟩
  let s1 : ToyCLAMMState := ⟨5, 3, 0, 1, 16⟩
  let s2 : ToyCLAMMState := ⟨3, 4, 0, 2, 16⟩
  have hinit : toyCLAMMInit toyCLAMMProp1Params s0 :=
    ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl⟩
  have h01 : toyCLAMMSwap0 toyCLAMMProp1Params s0 s1 := by
    refine ⟨1, by decide, by decide, by decide, ?_⟩
    simp only [s0, s1, swapX_fst, swapX_snd]
  have h12 : toyCLAMMSwap1 toyCLAMMProp1Params s1 s2 := by
    refine ⟨1, by decide, by decide, by decide, ?_⟩
    simp only [s1, s2, swapY_fst, swapY_snd]
  refine ⟨⟨TLASpec.extendStutter [s0] s1, ⟨hinit, ?_⟩, rfl, rfl⟩,
    ⟨TLASpec.extendStutter [s0, s1] s2, ⟨hinit, ?_⟩, rfl, rfl, rfl⟩⟩
  · intro t
    match t with
    | 0 => exact Or.inl (Or.inl h01)
    | _ + 1 => exact Or.inr rfl
  · intro t
    match t with
    | 0 => exact Or.inl (Or.inl h01)
    | 1 => exact Or.inl (Or.inr (Or.inl h12))
    | _ + 2 => exact Or.inr rfl

/-- Non-vacuity witness for `ToyCLAMM3Tick`: a concrete 2-step behaviour performing a `Swap0`
at tick `1` followed by a `CrossUp` to tick `2` updating active liquidity from `3` to `5`. -/
theorem toyCLAMM3Tick_nonvacuity_witness :
    ∃ σ : Cslib.ωSequence ToyCLAMM3TickState,
      (toyCLAMM3TickSpec toyCLAMM3TickProp4Params).Satisfies σ ∧
      (σ 0).tick = 1 ∧ (σ 1).productK = 15 ∧ (σ 2).tick = 2 ∧ (σ 2).activeLiquidity = 5 := by
  let s0 : ToyCLAMM3TickState := ⟨1, 4, 4, 3, 0, 16⟩
  let s1 : ToyCLAMM3TickState := ⟨1, 5, 3, 3, 1, 16⟩
  let s2 : ToyCLAMM3TickState := ⟨2, 5, 3, 5, 2, 16⟩
  have hinit : toyCLAMM3TickInit toyCLAMM3TickProp4Params s0 :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, rfl, rfl⟩
  have h01 : toyCLAMM3TickSwap0 toyCLAMM3TickProp4Params s0 s1 := by
    refine ⟨1, by decide, by decide, by decide, ?_⟩
    simp only [s0, s1, swapX_fst, swapX_snd]
  have h12 : toyCLAMM3TickCrossUp toyCLAMM3TickProp4Params s1 s2 :=
    ⟨5, by decide, by decide, by decide, rfl⟩
  refine ⟨TLASpec.extendStutter [s0, s1] s2, ⟨hinit, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro t
  match t with
  | 0 => exact Or.inl (Or.inl h01)
  | 1 => exact Or.inl (Or.inr (Or.inr (Or.inl h12)))
  | _ + 2 => exact Or.inr rfl

end Papers.arxiv_2512_06203
