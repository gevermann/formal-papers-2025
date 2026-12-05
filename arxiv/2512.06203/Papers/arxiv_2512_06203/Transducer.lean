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

public import Cslib.Computability.Automata.Transducers.Transducer
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2512_06203.PoolState
public import Papers.arxiv_2512_06203.RoundingCore

import Mathlib.Tactic.Linarith

/-!
# Finite-State Transducer Abstraction of a CLAMM

This module formalizes Section 6 of Tranquilli and Gupta (`arXiv:2512.06203`):

- **Definition 5 (CLAMM Transducer, `main.tex:515-529`)**: `CLAMMTransducer Q Σ Γ` encoding the
  tuple $\mathcal{T} = (Q, \Sigma, \Gamma, q_0, \delta, \lambda)$ with possibly partial transition
  and output functions, equipped with a canonical `Cslib.Automata.Transducer` instance (`xs [T] ys`)
  and `Cslib.LTS` operational semantics `toLTS`.
- Input alphabet `CLAMMInput` ($\Sigma = \{\texttt{Swap0}, \texttt{Swap1}, \texttt{CrossUp},
  \texttt{CrossDown}, \texttt{Mint}, \texttt{Burn}\}$, `main.tex:532-537`) and output alphabet
  `CLAMMOutput` ($\Gamma = \{\texttt{Traded}, \texttt{Fees}, \texttt{Crossed}\}$,
  `main.tex:540-543`).
- Concrete finite-state bounded CLAMM transducer `boundedCLAMMFST` over finite state type
  `BoundedCLAMMState` (with a proved `Finite` instance, `main.tex:508-522`).
- **Automata-theoretic invariant (`main.tex:545-549`)**: `boundedCLAMMFST_intra_tick_k_bound`
  proving `|K(q_n) - K(q_0)| ≤ n * B` along any intra-tick swap run of length `n`, and
  `boundedCLAMMFST_cross_tick_k_invariant` proving Definition 3 (`SatisfiesCrossTickKInvariance`)
  for bounded swap-and-crossing runs.
-/

public section

namespace Papers.arxiv_2512_06203

/-- Input alphabet `Σ` of a CLAMM finite-state transducer (`main.tex:532-537`). -/
inductive CLAMMInput where
  /-- Intra-tick token-`A` swap request `Swap0(δx)`. -/
  | swap0 (δx : ℕ)
  /-- Intra-tick token-`B` swap request `Swap1(δy)`. -/
  | swap1 (δy : ℕ)
  /-- Upward tick crossing setting new active liquidity `L'`. -/
  | crossUp (newLiquidity : ℕ)
  /-- Downward tick crossing setting new active liquidity `L'`. -/
  | crossDown (newLiquidity : ℕ)
  /-- Mint liquidity action `Mint(ΔL)` at the current tick. -/
  | mint (deltaL : ℕ)
  /-- Burn liquidity action `Burn(ΔL)` at the current tick. -/
  | burn (deltaL : ℕ)
  deriving DecidableEq

/-- Output alphabet `Γ` of a CLAMM finite-state transducer (`main.tex:540-543`). -/
inductive CLAMMOutput where
  /-- Observed trade amounts `Traded(dx, dy)`. -/
  | traded (dx dy : ℕ)
  /-- Observed fee update `Fees(fx, fy)`. -/
  | fees (fx fy : ℕ)
  /-- Observed tick crossing `Crossed(i → j)`. -/
  | crossed (fromTick toTick : ℤ)
  deriving DecidableEq

/-- **Definition 5 (CLAMM Transducer, `main.tex:515-529`)**: a (possibly partial) Mealy
finite-state transducer `T = (Q, Σ, Γ, q₀, δ, λ)`. -/
@[ext]
structure CLAMMTransducer (Q : Type*) (InSym : Type*) (OutSym : Type*) where
  /-- Initial state `q₀ ∈ Q`. -/
  init : Q
  /-- Partial transition function `δ : Q × Σ ⇀ Q`. -/
  delta : Q → InSym → Option Q
  /-- Partial output function `λ : Q × Σ ⇀ Γ`. -/
  output : Q → InSym → Option OutSym

namespace CLAMMTransducer

/-- Single transition step of a `CLAMMTransducer`: input `a` moves `q` to `q'` and emits `b`. -/
def Step {Q InSym OutSym : Type*} (T : CLAMMTransducer Q InSym OutSym)
    (q : Q) (ab : InSym × OutSym) (q' : Q) : Prop :=
  T.delta q ab.1 = some q' ∧ T.output q ab.1 = some ab.2

/-- `Cslib.LTS` semantics of a `CLAMMTransducer`, labeled by input/output pairs `(a, b)`. -/
def toLTS {Q InSym OutSym : Type*} (T : CLAMMTransducer Q InSym OutSym) :
    Cslib.LTS Q (InSym × OutSym) where
  Tr := T.Step

/-- Inductive multi-step transduction relation from state `q` translating input word `xs` to
output word `ys` and ending in state `q'`. -/
inductive Run {Q InSym OutSym : Type*} (T : CLAMMTransducer Q InSym OutSym) :
    Q → List InSym → List OutSym → Q → Prop where
  /-- Empty input produces empty output with no state change. -/
  | nil (q : Q) : Run T q [] [] q
  /-- Single transition step prepended to a run. -/
  | cons {q₁ q₂ q₃ : Q} {a : InSym} {b : OutSym} {xs : List InSym} {ys : List OutSym}
      (hδ : T.delta q₁ a = some q₂) (hout : T.output q₁ a = some b)
      (hrun : Run T q₂ xs ys q₃) :
      Run T q₁ (a :: xs) (b :: ys) q₃

/-- Output word length equals input word length along any transducer run. -/
theorem Run.length_eq {Q InSym OutSym : Type*} {T : CLAMMTransducer Q InSym OutSym}
    {q q' : Q} {xs : List InSym} {ys : List OutSym} (h : T.Run q xs ys q') :
    ys.length = xs.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ ih => simp only [List.length_cons, ih]

/-- A `CLAMMTransducer` run corresponds directly to a multistep `Cslib.LTS.MTr` in `T.toLTS`. -/
theorem Run.to_mTr {Q InSym OutSym : Type*} {T : CLAMMTransducer Q InSym OutSym}
    {q q' : Q} {xs : List InSym} {ys : List OutSym} (h : T.Run q xs ys q') :
    T.toLTS.MTr q (xs.zip ys) q' := by
  induction h with
  | nil _ => exact .refl
  | cons hδ hout _ ih => exact .stepL ⟨hδ, hout⟩ ih

/-- Every `CLAMMTransducer` instantiates `Cslib.Automata.Transducer`. -/
instance instCslibTransducer.{u, v} {Q : Type u} {InSym OutSym : Type v} :
    Cslib.Automata.Transducer (CLAMMTransducer Q InSym OutSym) InSym OutSym where
  Translates T xs ys := ∃ q', T.Run T.init xs ys q'

end CLAMMTransducer

/-- Bounded finite-state CLAMM transducer parameters (`main.tex:508-513`). -/
structure BoundedCLAMMFSTParams where
  /-- Finite tick range `Tick`. -/
  tickRange : TickRange
  /-- Uniform upper bound `B` on reserves `X, Y ≤ B`. -/
  reserveBound : ℕ
  /-- Upper bound `L_max` on active liquidity. -/
  maxLiquidity : ℕ
  /-- Upper bound `N_max` on swap/crossing step budget for cross-tick `k`-invariance. -/
  maxSteps : ℕ

/-- Finite state space `Q` of the bounded CLAMM transducer (`main.tex:508-522`), encoding tick
index, bounded reserves `(X, Y)`, bounded active liquidity, and bounded step count. -/
@[ext]
structure BoundedCLAMMState (p : BoundedCLAMMFSTParams) where
  /-- Current tick `i_c ∈ Tick`. -/
  tick : p.tickRange.Elem
  /-- Bounded token-`A` reserve `X ∈ {0, ..., B}`. -/
  reserveX : Fin (p.reserveBound + 1)
  /-- Bounded token-`B` reserve `Y ∈ {0, ..., B}`. -/
  reserveY : Fin (p.reserveBound + 1)
  /-- Bounded active liquidity `L_act ∈ {0, ..., L_max}`. -/
  activeLiquidity : Fin (p.maxLiquidity + 1)
  /-- Bounded step count `step ∈ {0, ..., N_max}`. -/
  step : Fin (p.maxSteps + 1)
  deriving DecidableEq

/-- The state space `BoundedCLAMMState p` is finite (`main.tex:522`). -/
instance BoundedCLAMMState.instFinite (p : BoundedCLAMMFSTParams) :
    Finite (BoundedCLAMMState p) := by
  refine Finite.of_injective
    (fun q : BoundedCLAMMState p ↦
      (q.tick, q.reserveX, q.reserveY, q.activeLiquidity, q.step)) ?_
  intro q₁ q₂ h
  cases q₁; cases q₂
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Constant-product quantity `K(q) := X * Y` encoded in FST state `q` (`main.tex:549`). -/
@[expose]
def BoundedCLAMMState.productK {p : BoundedCLAMMFSTParams} (q : BoundedCLAMMState p) : ℕ :=
  q.reserveX.1 * q.reserveY.1

/-- Partial transition function `δ` of the bounded CLAMM FST (`main.tex:526`, `main.tex:545`). -/
def boundedCLAMMDelta (p : BoundedCLAMMFSTParams)
    (q : BoundedCLAMMState p) : CLAMMInput → Option (BoundedCLAMMState p)
  | .swap0 δx =>
      if h : 0 < δx ∧ q.step.1 < p.maxSteps ∧ q.reserveX.1 + δx ≤ p.reserveBound then
        let X' := q.reserveX.1 + δx
        let Y' := (q.reserveX.1 * q.reserveY.1) / X'
        have hY' : Y' ≤ p.reserveBound := by
          have hle := swapX_snd_le q.reserveX.1 q.reserveY.1 δx
          rw [swapX_snd] at hle
          exact hle.trans (Nat.lt_succ_iff.mp q.reserveY.2)
        some
          { q with
            reserveX := ⟨X', Nat.lt_succ_of_le h.2.2⟩
            reserveY := ⟨Y', Nat.lt_succ_of_le hY'⟩
            step := ⟨q.step.1 + 1, Nat.succ_lt_succ h.2.1⟩ }
      else none
  | .swap1 δy =>
      if h : 0 < δy ∧ q.step.1 < p.maxSteps ∧ q.reserveY.1 + δy ≤ p.reserveBound then
        let Y' := q.reserveY.1 + δy
        let X' := (q.reserveX.1 * q.reserveY.1) / Y'
        have hX' : X' ≤ p.reserveBound := by
          have hle := swapY_fst_le q.reserveX.1 q.reserveY.1 δy
          rw [swapY_fst] at hle
          exact hle.trans (Nat.lt_succ_iff.mp q.reserveX.2)
        some
          { q with
            reserveX := ⟨X', Nat.lt_succ_of_le hX'⟩
            reserveY := ⟨Y', Nat.lt_succ_of_le h.2.2⟩
            step := ⟨q.step.1 + 1, Nat.succ_lt_succ h.2.1⟩ }
      else none
  | .crossUp L' =>
      if h : p.tickRange.Mem (q.tick.1 + 1) ∧ L' ≤ p.maxLiquidity ∧ q.step.1 < p.maxSteps then
        some
          { q with
            tick := ⟨q.tick.1 + 1, h.1⟩
            activeLiquidity := ⟨L', Nat.lt_succ_of_le h.2.1⟩
            step := ⟨q.step.1 + 1, Nat.succ_lt_succ h.2.2⟩ }
      else none
  | .crossDown L' =>
      if h : p.tickRange.Mem (q.tick.1 - 1) ∧ L' ≤ p.maxLiquidity ∧ q.step.1 < p.maxSteps then
        some
          { q with
            tick := ⟨q.tick.1 - 1, h.1⟩
            activeLiquidity := ⟨L', Nat.lt_succ_of_le h.2.1⟩
            step := ⟨q.step.1 + 1, Nat.succ_lt_succ h.2.2⟩ }
      else none
  | .mint ΔL =>
      if h : q.activeLiquidity.1 + ΔL ≤ p.maxLiquidity then
        some { q with activeLiquidity := ⟨q.activeLiquidity.1 + ΔL, Nat.lt_succ_of_le h⟩ }
      else none
  | .burn ΔL =>
      if ΔL ≤ q.activeLiquidity.1 then
        some
          { q with
            activeLiquidity :=
              ⟨q.activeLiquidity.1 - ΔL,
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.activeLiquidity.2⟩ }
      else none

/-- Partial output function `λ` of the bounded CLAMM FST (`main.tex:527`, `main.tex:540-543`). -/
def boundedCLAMMOutput (p : BoundedCLAMMFSTParams)
    (q : BoundedCLAMMState p) : CLAMMInput → Option CLAMMOutput
  | .swap0 δx =>
      if 0 < δx ∧ q.step.1 < p.maxSteps ∧ q.reserveX.1 + δx ≤ p.reserveBound then
        let Y' := (q.reserveX.1 * q.reserveY.1) / (q.reserveX.1 + δx)
        some (.traded δx (q.reserveY.1 - Y'))
      else none
  | .swap1 δy =>
      if 0 < δy ∧ q.step.1 < p.maxSteps ∧ q.reserveY.1 + δy ≤ p.reserveBound then
        let X' := (q.reserveX.1 * q.reserveY.1) / (q.reserveY.1 + δy)
        some (.traded (q.reserveX.1 - X') δy)
      else none
  | .crossUp L' =>
      if p.tickRange.Mem (q.tick.1 + 1) ∧ L' ≤ p.maxLiquidity ∧ q.step.1 < p.maxSteps then
        some (.crossed q.tick.1 (q.tick.1 + 1))
      else none
  | .crossDown L' =>
      if p.tickRange.Mem (q.tick.1 - 1) ∧ L' ≤ p.maxLiquidity ∧ q.step.1 < p.maxSteps then
        some (.crossed q.tick.1 (q.tick.1 - 1))
      else none
  | .mint ΔL =>
      if q.activeLiquidity.1 + ΔL ≤ p.maxLiquidity then
        some (.fees 0 0)
      else none
  | .burn ΔL =>
      if ΔL ≤ q.activeLiquidity.1 then
        some (.fees 0 0)
      else none

/-- Concrete bounded CLAMM finite-state transducer `T` (Section 6.1, `main.tex:515-549`). -/
def boundedCLAMMFST (p : BoundedCLAMMFSTParams) (q₀ : BoundedCLAMMState p) :
    CLAMMTransducer (BoundedCLAMMState p) CLAMMInput CLAMMOutput where
  init := q₀
  delta := boundedCLAMMDelta p
  output := boundedCLAMMOutput p

/-- Predicate identifying intra-tick swap inputs (`swap0` or `swap1`). -/
def CLAMMInput.IsSwap : CLAMMInput → Prop
  | .swap0 _ | .swap1 _ => True
  | .crossUp _ | .crossDown _ | .mint _ | .burn _ => False

/-- Predicate identifying swap or tick-crossing inputs (no mint/burn, Definition 3). -/
def CLAMMInput.IsSwapOrCross : CLAMMInput → Prop
  | .swap0 _ | .swap1 _ | .crossUp _ | .crossDown _ => True
  | .mint _ | .burn _ => False

/-- One step of `boundedCLAMMDelta` under a swap or crossing input perturbs `K` downward by at
most `p.reserveBound` and increments `step` by `1`. -/
theorem boundedCLAMMDelta_swapOrCross_bounds {p : BoundedCLAMMFSTParams}
    {q q' : BoundedCLAMMState p} {a : CLAMMInput}
    (ha : a.IsSwapOrCross) (hδ : boundedCLAMMDelta p q a = some q') :
    (q.productK : ℤ) - (p.reserveBound : ℤ) ≤ (q'.productK : ℤ) ∧
    (q'.productK : ℤ) ≤ (q.productK : ℤ) ∧
    q'.step.1 = q.step.1 + 1 := by
  cases a with
  | swap0 δx =>
      simp only [boundedCLAMMDelta] at hδ
      split_ifs at hδ with h
      · cases hδ
        have ⟨hlo, hhi⟩ := (single_swap_bound q.reserveX.1 q.reserveY.1 δx).1
        have hB : ((q.reserveX.1 + δx : ℕ) : ℤ) ≤ (p.reserveBound : ℤ) := Nat.cast_le.mpr h.2.2
        simp only [BoundedCLAMMState.productK, swapX_fst, swapX_snd] at hlo hhi ⊢
        exact ⟨by linarith, hhi, trivial⟩
  | swap1 δy =>
      simp only [boundedCLAMMDelta] at hδ
      split_ifs at hδ with h
      · cases hδ
        have ⟨hlo, hhi⟩ := (single_swap_y_bound q.reserveX.1 q.reserveY.1 δy).1
        have hB : ((q.reserveY.1 + δy : ℕ) : ℤ) ≤ (p.reserveBound : ℤ) := Nat.cast_le.mpr h.2.2
        simp only [BoundedCLAMMState.productK, swapY_fst, swapY_snd] at hlo hhi ⊢
        exact ⟨by linarith, hhi, trivial⟩
  | crossUp L' =>
      simp only [boundedCLAMMDelta] at hδ
      split_ifs at hδ with h
      · cases hδ
        simp only [BoundedCLAMMState.productK]
        refine ⟨by linarith [Int.natCast_nonneg p.reserveBound], le_rfl, trivial⟩
  | crossDown L' =>
      simp only [boundedCLAMMDelta] at hδ
      split_ifs at hδ with h
      · cases hδ
        simp only [BoundedCLAMMState.productK]
        refine ⟨by linarith [Int.natCast_nonneg p.reserveBound], le_rfl, trivial⟩
  | mint _ => cases ha
  | burn _ => cases ha

/-- **Automata-Theoretic Invariant (Section 6.1, `main.tex:545-549`)**: for any intra-tick swap
run (and more generally any swap-and-crossing run) of length `n = xs.length` in `boundedCLAMMFST`,
the constant-product quantity `K(q)` satisfies `K(q₀) - n * B ≤ K(qₙ) ≤ K(q₀)` and
`|K(qₙ) - K(q₀)| ≤ n * B`. -/
theorem boundedCLAMMFST_run_k_bound (p : BoundedCLAMMFSTParams)
    {q₀ qₙ : BoundedCLAMMState p} {xs : List CLAMMInput} {ys : List CLAMMOutput}
    (hswap : ∀ a ∈ xs, a.IsSwapOrCross)
    (hrun : (boundedCLAMMFST p q₀).Run q₀ xs ys qₙ) :
    (q₀.productK : ℤ) - ((xs.length * p.reserveBound : ℕ) : ℤ) ≤ (qₙ.productK : ℤ) ∧
    (qₙ.productK : ℤ) ≤ (q₀.productK : ℤ) ∧
    |(qₙ.productK : ℤ) - (q₀.productK : ℤ)| ≤ ((xs.length * p.reserveBound : ℕ) : ℤ) := by
  have hgen : ∀ {q q' : BoundedCLAMMState p} {ls : List CLAMMInput} {os : List CLAMMOutput},
      (∀ a ∈ ls, a.IsSwapOrCross) →
      (boundedCLAMMFST p q₀).Run q ls os q' →
      (q.productK : ℤ) - ((ls.length * p.reserveBound : ℕ) : ℤ) ≤ (q'.productK : ℤ) ∧
      (q'.productK : ℤ) ≤ (q.productK : ℤ) := by
    intro q q' ls os hls hr
    induction hr with
    | nil _ =>
        simp only [List.length_nil, zero_mul, Nat.cast_zero, sub_zero, le_refl, and_self]
    | @cons q₁ q₂ q₃ a _ ls' _ hδ _ _ ih =>
        have ha : a.IsSwapOrCross := hls a (List.mem_cons_self ..)
        have hls' : ∀ x ∈ ls', x.IsSwapOrCross :=
          fun x hx ↦ hls x (List.mem_cons_of_mem a hx)
        have ⟨h1lo, h1hi, _⟩ := boundedCLAMMDelta_swapOrCross_bounds ha hδ
        have ⟨h2lo, h2hi⟩ := ih hls'
        simp only [List.length_cons, Nat.add_mul, one_mul, Nat.cast_add]
        exact ⟨by linarith, by linarith⟩
  have ⟨hlo, hhi⟩ := hgen hswap hrun
  refine ⟨hlo, hhi, ?_⟩
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Specialization of `boundedCLAMMFST_run_k_bound` to purely intra-tick swap runs
(`main.tex:545-549`). -/
theorem boundedCLAMMFST_intra_tick_k_bound (p : BoundedCLAMMFSTParams)
    {q₀ qₙ : BoundedCLAMMState p} {xs : List CLAMMInput} {ys : List CLAMMOutput}
    (hswap : ∀ a ∈ xs, a.IsSwap)
    (hrun : (boundedCLAMMFST p q₀).Run q₀ xs ys qₙ) :
    |(qₙ.productK : ℤ) - (q₀.productK : ℤ)| ≤ ((xs.length * p.reserveBound : ℕ) : ℤ) := by
  refine (boundedCLAMMFST_run_k_bound p ?_ hrun).2.2
  intro a ha
  have hs := hswap a ha
  cases a <;> simp only [CLAMMInput.IsSwap, CLAMMInput.IsSwapOrCross] at hs ⊢

/-- **Cross-Tick `k`-Invariance of the Bounded CLAMM FST (Definition 3 + Section 6)**:
starting from any initial state `q₀`, the LTS of `boundedCLAMMFST p q₀` satisfies
`SatisfiesCrossTickKInvariance` with `kbar = K(q₀)` and uniform slack `ε = p.maxSteps * B`. -/
theorem boundedCLAMMFST_cross_tick_k_invariant (p : BoundedCLAMMFSTParams)
    (q₀ : BoundedCLAMMState p) :
    SatisfiesCrossTickKInvariance (boundedCLAMMFST p q₀).toLTS BoundedCLAMMState.productK
      (fun ab ↦ ab.1.IsSwapOrCross) q₀ := by
  rw [satisfiesCrossTickKInvariance_iff]
  refine ⟨(q₀.productK : ℤ), p.maxSteps * p.reserveBound, ?_⟩
  intro μs q hμs hmtr
  have hgen : ∀ {q₁ q₂ : BoundedCLAMMState p} {ls : List (CLAMMInput × CLAMMOutput)},
      (∀ ab ∈ ls, ab.1.IsSwapOrCross) →
      (boundedCLAMMFST p q₀).toLTS.MTr q₁ ls q₂ →
      (q₁.productK : ℤ) - ((ls.length * p.reserveBound : ℕ) : ℤ) ≤ (q₂.productK : ℤ) ∧
      (q₂.productK : ℤ) ≤ (q₁.productK : ℤ) ∧
      q₂.step.1 = q₁.step.1 + ls.length := by
    intro q₁ q₂ ls hls hm
    induction hm with
    | refl =>
        simp only [List.length_nil, zero_mul, Nat.cast_zero, sub_zero, add_zero, le_refl, and_self]
    | @stepL s1 ab s2 ls' s3 htr _ ih =>
        have hab : ab.1.IsSwapOrCross := hls ab (List.mem_cons_self ..)
        have hls' : ∀ x ∈ ls', x.1.IsSwapOrCross :=
          fun x hx ↦ hls x (List.mem_cons_of_mem ab hx)
        have ⟨h1lo, h1hi, h1step⟩ := boundedCLAMMDelta_swapOrCross_bounds hab htr.1
        have ⟨h2lo, h2hi, h2step⟩ := ih hls'
        simp only [List.length_cons, Nat.add_mul, one_mul, Nat.cast_add]
        exact ⟨by linarith, by linarith, by omega⟩
  have ⟨hlo, hhi, hstep⟩ := hgen hμs hmtr
  have hlen : μs.length ≤ p.maxSteps :=
    Nat.le_of_add_left_le (hstep ▸ Nat.lt_succ_iff.mp q.step.2)
  have hmul : ((μs.length * p.reserveBound : ℕ) : ℤ) ≤
      ((p.maxSteps * p.reserveBound : ℕ) : ℤ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right p.reserveBound hlen)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Non-vacuity witness for Definition 5 and `Cslib.Automata.Transducer`: a concrete two-step
transduction `[swap0 1, crossUp 4] ↦ [traded 1 1, crossed 0 1]` in `boundedCLAMMFST`. -/
theorem boundedCLAMMFST_nonvacuity_witness :
    let tr : TickRange := ⟨0, 2, by decide⟩
    let p : BoundedCLAMMFSTParams := ⟨tr, 10, 5, 4⟩
    let q₀ : BoundedCLAMMState p :=
      ⟨⟨0, ⟨by decide, by decide⟩⟩, ⟨4, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩⟩
    Cslib.Automata.Transducer.Translates (boundedCLAMMFST p q₀)
      [.swap0 1, .crossUp 4] [.traded 1 1, .crossed 0 1] := by
  let tr : TickRange := ⟨0, 2, by decide⟩
  let p : BoundedCLAMMFSTParams := ⟨tr, 10, 5, 4⟩
  let q₁ : BoundedCLAMMState p :=
    ⟨⟨0, ⟨by decide, by decide⟩⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩⟩
  let q₂ : BoundedCLAMMState p :=
    ⟨⟨1, ⟨by decide, by decide⟩⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩⟩
  refine ⟨q₂, CLAMMTransducer.Run.cons (q₂ := q₁) ?_ ?_
    (CLAMMTransducer.Run.cons (q₂ := q₂) ?_ ?_ (CLAMMTransducer.Run.nil q₂))⟩
  · simp only [boundedCLAMMFST, boundedCLAMMDelta]
    decide
  · simp only [boundedCLAMMFST, boundedCLAMMOutput]
    decide
  · simp only [boundedCLAMMFST, boundedCLAMMDelta]
    decide
  · simp only [boundedCLAMMFST, boundedCLAMMOutput]
    decide

end Papers.arxiv_2512_06203
