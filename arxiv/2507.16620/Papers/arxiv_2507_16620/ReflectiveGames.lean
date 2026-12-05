module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Hamdi Al Alakkad,
   "Transordinal Fixed-Point Operators and Self-Referential Games: A Categorical Framework for
   Reflective Semantic Convergence", arXiv:2507.16620, https://arxiv.org/abs/2507.16620.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Strategic.Basic
public import CslibFrontier.GameTheory.Strategic.Nash
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2507_16620.FixedPointTheorem
public import Papers.arxiv_2507_16620.Transordinal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reflective Semantic Games, Convergence, and Disproof of Theorem 4.2 (`arXiv:2507.16620`)

This module formalizes Definitions 3.3 and 3.4 (`\label{def:reflectivegame}`,
`main.tex:131-152`) on top of upstream `Cslib.GameTheory.CostGame`
and `Cslib.GameTheory.CostGame.exists_isMixedNash` (Nash's theorem), and proves under standard
Lean axioms that Theorem 4.2 (`\label{thm:reflectiveeq}`, `main.tex:181-194`) is false in its
stated generality under all standing and local hypotheses:

## Main definitions

* `Player`, `StageGame`, `StageGame.toCostGame`, `StageGame.IsPureNash`, `StageGame.IsMixedNash`:
  two-player stage games between Player `T` (Text/Speaker) and Player `M` (Model/Interpreter),
  bridged directly to `Cslib.GameTheory.CostGame`.
* `ReflectiveSemanticGame`: Definition 3.3 (`main.tex:131-146`), an ordinal-indexed hierarchy of
  stage games with contravariant strategy restrictions, covariant outcome promotions, and a
  winning condition evaluated at the limit stage `Θ`.
* `ReflectiveSemanticGame.CoherentProfile`, `ReflectiveSemanticGame.IsReflectiveEquilibrium`,
  `ReflectiveSemanticGame.CoherentMixedProfile`,
  `ReflectiveSemanticGame.IsMixedReflectiveEquilibrium`: pure and mixed reflective equilibria.
* `ReflectiveSemanticGame.Converges`, `ReflectiveSemanticGame.IsConvergentMeaning`: Definition 3.4
  (`main.tex:150-152`).
* `ReflectiveGameHypotheses`: the three explicit hypotheses (1)–(3) of Theorem 4.2
  (`main.tex:184-186`).

## Main results

* `StageGame.exists_isMixedNash`, `StageGame.isMixedNash_single_iff`: direct specialization of
  upstream `Cslib.GameTheory.CostGame.exists_isMixedNash` and `isMixedNash_single_iff`.
* `reflectiveGameHypotheses_nonvacuous`: unconditional non-degenerate joint-hypothesis witness
  (2×2 common-payoff Stag Hunt at rank `Θ = ω` with non-trivial agreement winning condition).
* `thm_reflectiveeq_existence_false_empty_win`: refutes existence (in both pure and mixed
  strategies) under all hypotheses of Theorem 4.2 when `W = ∅`.
* `thm_reflectiveeq_pure_existence_false_matching_pennies`: refutes pure reflective equilibrium
  existence (`main.tex:136,188`) even with `W = Set.univ`, via 2×2 Matching Pennies.
* `thm_reflectiveeq_uniqueness_false_stag_hunt`: refutes Theorem 4.2(1) (`main.tex:190`) in both
  pure and mixed strategies via 2×2 symmetric common-payoff Stag Hunt with agreement winning
  condition, yielding two distinct reflective equilibria with distinct outcomes and strictly ranked
  payoffs (`2 > 1`) at every stage `α ≤ Θ`.
* `thm_reflectiveeq_stabilization_below_theta_false`: refutes Theorem 4.2(2)'s strict bound
  `∃ β < Θ, ∀ α ≥ β, M_α = M_β` (`main.tex:191`) on `Θ = ω` even when the reflective equilibrium
  is unique and its limit `M_ω = ω` is a fixed point of `omegaSuccFunctor`.
* `adamekChain_convergentGame`: sound positive bridge realizing Definition 3.4 (`main.tex:151`)
  from any stabilized Adámek chain (Theorem 4.1) to a convergent reflective semantic game whose
  unique convergent meaning is `𝟙 (transordinalFixedPoint F κ hStab)`.
-/

public section

namespace Papers.arxiv_2507_16620

open CategoryTheory CategoryTheory.Limits Cslib.GameTheory Finset

universe u v w

/-! ### Stage Games Bridged to `Cslib.GameTheory.CostGame` -/

/-- The two players of a reflective semantic game (`main.tex:138`): Player `T` (Text/Speaker) and
Player `M` (Model/Interpreter). -/
inductive Player : Type
  | T
  | M
  deriving DecidableEq

/-- `Player` is finite with two elements `.T` and `.M`. -/
instance instFintypePlayer : Fintype Player where
  elems := {.T, .M}
  complete := fun p => by cases p <;> simp

/-- A two-player stage game `G_α` between Player `T` (Text/Speaker) and Player `M`
(Model/Interpreter) whose payoffs factor through an explicit outcome space (automatically ensuring
outcome-equivalence of profiles sharing an outcome, `main.tex:186`). -/
structure StageGame where
  /-- Strategy set of Player `T`. -/
  StratT : Type u
  /-- Strategy set of Player `M`. -/
  StratM : Type u
  /-- Outcome / interpretation space. -/
  Outcome : Type v
  /-- Outcome produced by pure strategies `(σ, τ)`. -/
  outcome : StratT → StratM → Outcome
  /-- Real-valued payoff for Player `T`. -/
  payoffT : Outcome → ℝ
  /-- Real-valued payoff for Player `M`. -/
  payoffM : Outcome → ℝ

namespace StageGame

/-- Strategy family indexed by `Player`. -/
@[expose] def stratFamily (g : StageGame.{u, v}) : Player → Type u
  | .T => g.StratT
  | .M => g.StratM

/-- `Fintype` instance on `g.stratFamily i` when both players have finite strategy sets. -/
instance instFintypeStratFamily (g : StageGame.{u, v}) [Fintype g.StratT] [Fintype g.StratM] :
    ∀ i : Player, Fintype (g.stratFamily i)
  | .T => inferInstanceAs (Fintype g.StratT)
  | .M => inferInstanceAs (Fintype g.StratM)

/-- `DecidableEq` instance on `g.stratFamily i`. -/
instance instDecidableEqStratFamily (g : StageGame.{u, v})
    [DecidableEq g.StratT] [DecidableEq g.StratM] :
    ∀ i : Player, DecidableEq (g.stratFamily i)
  | .T => inferInstanceAs (DecidableEq g.StratT)
  | .M => inferInstanceAs (DecidableEq g.StratM)

/-- `Nonempty` instance on `g.stratFamily i`. -/
instance instNonemptyStratFamily (g : StageGame.{u, v})
    [Nonempty g.StratT] [Nonempty g.StratM] :
    ∀ i : Player, Nonempty (g.stratFamily i)
  | .T => inferInstanceAs (Nonempty g.StratT)
  | .M => inferInstanceAs (Nonempty g.StratM)

/-- Convert a two-player payoff-maximization `StageGame` into an upstream
`Cslib.GameTheory.CostGame` by negating payoffs. -/
def toCostGame (g : StageGame.{u, v}) : CostGame Player g.stratFamily where
  cost
    | .T, s => -g.payoffT (g.outcome (s .T) (s .M))
    | .M, s => -g.payoffM (g.outcome (s .T) (s .M))

/-- Package a pair `(σ, τ)` of pure strategies into a dependent profile on `Player`. -/
def mkProfile (g : StageGame.{u, v}) (σ : g.StratT) (τ : g.StratM) :
    ∀ i : Player, g.stratFamily i
  | .T => σ
  | .M => τ

/-- Package a pair `(pT, pM)` of mixed strategies into a dependent mixed profile on `Player`. -/
def mkMixedProfile (g : StageGame.{u, v}) (pT : g.StratT → ℝ) (pM : g.StratM → ℝ) :
    ∀ i : Player, g.stratFamily i → ℝ
  | .T => pT
  | .M => pM

/-- Pure Nash equilibrium in `g`, defined directly via `Cslib.GameTheory.CostGame.IsPureNash`. -/
def IsPureNash (g : StageGame.{u, v}) (σ : g.StratT) (τ : g.StratM) : Prop :=
  g.toCostGame.IsPureNash (g.mkProfile σ τ)

/-- Semantic characterization of `IsPureNash`: neither player can strictly increase their payoff by
a unilateral pure deviation. -/
theorem isPureNash_iff (g : StageGame.{u, v}) (σ : g.StratT) (τ : g.StratM) :
    g.IsPureNash σ τ ↔
      (∀ σ' : g.StratT, g.payoffT (g.outcome σ' τ) ≤ g.payoffT (g.outcome σ τ)) ∧
      (∀ τ' : g.StratM, g.payoffM (g.outcome σ τ') ≤ g.payoffM (g.outcome σ τ)) := by
  constructor
  · intro h
    refine ⟨fun σ' => ?_, fun τ' => ?_⟩
    · have hT := h .T σ'
      change -g.payoffT (g.outcome σ τ) ≤ -g.payoffT (g.outcome σ' τ) at hT
      linarith
    · have hM := h .M τ'
      change -g.payoffM (g.outcome σ τ) ≤ -g.payoffM (g.outcome σ τ') at hM
      linarith
  · rintro ⟨hT, hM⟩ i a
    cases i with
    | T =>
      change -g.payoffT (g.outcome σ τ) ≤ -g.payoffT (g.outcome a τ)
      linarith [hT a]
    | M =>
      change -g.payoffM (g.outcome σ τ) ≤ -g.payoffM (g.outcome σ a)
      linarith [hM a]

/-- Mixed Nash equilibrium in a finite `StageGame`, defined directly via
`Cslib.GameTheory.CostGame.IsMixedNash`. -/
def IsMixedNash (g : StageGame.{u, v}) [Fintype g.StratT] [Fintype g.StratM]
    (pT : g.StratT → ℝ) (pM : g.StratM → ℝ) : Prop :=
  g.toCostGame.IsMixedNash (g.mkMixedProfile pT pM)

/-- Expected payoff of Player `T` under a mixed profile `(pT, pM)`. -/
def expectedPayoffT (g : StageGame.{u, v}) [Fintype g.StratT] [Fintype g.StratM]
    (pT : g.StratT → ℝ) (pM : g.StratM → ℝ) : ℝ :=
  -g.toCostGame.expectedCost (g.mkMixedProfile pT pM) .T

/-- Expected payoff of Player `M` under a mixed profile `(pT, pM)`. -/
def expectedPayoffM (g : StageGame.{u, v}) [Fintype g.StratT] [Fintype g.StratM]
    (pT : g.StratT → ℝ) (pM : g.StratM → ℝ) : ℝ :=
  -g.toCostGame.expectedCost (g.mkMixedProfile pT pM) .M

/-- Every finite nonempty `StageGame` admits a mixed Nash equilibrium (by upstream
`Cslib.GameTheory.CostGame.exists_isMixedNash`). -/
theorem exists_isMixedNash (g : StageGame.{u, v}) [Fintype g.StratT] [Fintype g.StratM]
    [Nonempty g.StratT] [Nonempty g.StratM] :
    ∃ pT pM, g.IsMixedNash pT pM := by
  obtain ⟨p, hp⟩ := g.toCostGame.exists_isMixedNash
  refine ⟨p .T, p .M, ?_⟩
  have hEq : g.mkMixedProfile (p .T) (p .M) = p := by
    funext i
    cases i <;> rfl
  simpa [IsMixedNash, hEq] using hp

/-- Point-mass mixed profiles are mixed Nash equilibria iff the underlying pure profile is a pure
Nash equilibrium (via `Cslib.GameTheory.CostGame.isMixedNash_single_iff`). -/
theorem isMixedNash_single_iff (g : StageGame.{u, v}) [Fintype g.StratT] [Fintype g.StratM]
    [DecidableEq g.StratT] [DecidableEq g.StratM] (σ : g.StratT) (τ : g.StratM) :
    g.IsMixedNash (Pi.single σ 1) (Pi.single τ 1) ↔ g.IsPureNash σ τ := by
  have hEq : g.mkMixedProfile (Pi.single σ 1) (Pi.single τ 1) =
      fun i => Pi.single (g.mkProfile σ τ i) 1 := by
    funext i
    cases i <;> rfl
  rw [IsMixedNash, hEq, CostGame.isMixedNash_single_iff, IsPureNash]

/-- Expected payoff of Player `T` at a point-mass profile equals the pure payoff. -/
theorem expectedPayoffT_single (g : StageGame.{u, v}) [Fintype g.StratT] [Fintype g.StratM]
    [DecidableEq g.StratT] [DecidableEq g.StratM] (σ : g.StratT) (τ : g.StratM) :
    g.expectedPayoffT (Pi.single σ 1) (Pi.single τ 1) = g.payoffT (g.outcome σ τ) := by
  have hEq : g.mkMixedProfile (Pi.single σ 1) (Pi.single τ 1) =
      fun i => Pi.single (g.mkProfile σ τ i) 1 := by
    funext i
    cases i <;> rfl
  rw [expectedPayoffT, hEq, CostGame.expectedCost_single]
  change -(-g.payoffT (g.outcome σ τ)) = g.payoffT (g.outcome σ τ)
  ring

/-- Expected payoff of Player `M` at a point-mass profile equals the pure payoff. -/
theorem expectedPayoffM_single (g : StageGame.{u, v}) [Fintype g.StratT] [Fintype g.StratM]
    [DecidableEq g.StratT] [DecidableEq g.StratM] (σ : g.StratT) (τ : g.StratM) :
    g.expectedPayoffM (Pi.single σ 1) (Pi.single τ 1) = g.payoffM (g.outcome σ τ) := by
  have hEq : g.mkMixedProfile (Pi.single σ 1) (Pi.single τ 1) =
      fun i => Pi.single (g.mkProfile σ τ i) 1 := by
    funext i
    cases i <;> rfl
  rw [expectedPayoffM, hEq, CostGame.expectedCost_single]
  change -(-g.payoffM (g.outcome σ τ)) = g.payoffM (g.outcome σ τ)
  ring

end StageGame

/-! ### Definition 3.3 (`ReflectiveSemanticGame`) & Definition 3.4 (`Converges`) -/

/-- **Definition 3.3 (`\label{def:reflectivegame}`, `main.tex:131-146`)**: A reflective semantic
game indexed by ordinals `α ≤ Θ`, comprising:
1. a stage game `G_α` for each ordinal `α ≤ Θ`,
2. contravariant strategy restriction maps `restrictT` / `restrictM` and covariant outcome
   promotions `promoteOutcome` along `α ≤ β ≤ Θ` encoding the promotion embeddings `π_α`, and
3. stage winning predicates `stageWin` whose top component `stageWin ⟨Θ, le_refl Θ⟩` is the limit
   winning condition `W`. -/
structure ReflectiveSemanticGame (Θ : Ordinal.{w}) where
  /-- Stage game `G_α` for each ordinal `α ≤ Θ`. -/
  game : Set.Iic Θ → StageGame.{u, v}
  /-- Contravariant strategy restriction for Player `T` along `α ≤ β`. -/
  restrictT : ∀ {α β : Set.Iic Θ}, α ≤ β → (game β).StratT → (game α).StratT
  /-- Identity law for `restrictT`. -/
  restrictT_refl : ∀ (α : Set.Iic Θ) (σ : (game α).StratT), restrictT (le_refl α) σ = σ
  /-- Functoriality of `restrictT`. -/
  restrictT_comp : ∀ {α β γ : Set.Iic Θ} (h₁ : α ≤ β) (h₂ : β ≤ γ) (σ : (game γ).StratT),
    restrictT h₁ (restrictT h₂ σ) = restrictT (h₁.trans h₂) σ
  /-- Contravariant strategy restriction for Player `M` along `α ≤ β`. -/
  restrictM : ∀ {α β : Set.Iic Θ}, α ≤ β → (game β).StratM → (game α).StratM
  /-- Identity law for `restrictM`. -/
  restrictM_refl : ∀ (α : Set.Iic Θ) (τ : (game α).StratM), restrictM (le_refl α) τ = τ
  /-- Functoriality of `restrictM`. -/
  restrictM_comp : ∀ {α β γ : Set.Iic Θ} (h₁ : α ≤ β) (h₂ : β ≤ γ) (τ : (game γ).StratM),
    restrictM h₁ (restrictM h₂ τ) = restrictM (h₁.trans h₂) τ
  /-- Covariant outcome promotion along `α ≤ β`. -/
  promoteOutcome : ∀ {α β : Set.Iic Θ}, α ≤ β → (game α).Outcome → (game β).Outcome
  /-- Identity law for `promoteOutcome`. -/
  promoteOutcome_refl : ∀ (α : Set.Iic Θ) (o : (game α).Outcome),
    promoteOutcome (le_refl α) o = o
  /-- Functoriality of `promoteOutcome`. -/
  promoteOutcome_comp : ∀ {α β γ : Set.Iic Θ} (h₁ : α ≤ β) (h₂ : β ≤ γ) (o : (game α).Outcome),
    promoteOutcome h₂ (promoteOutcome h₁ o) = promoteOutcome (h₁.trans h₂) o
  /-- Stage winning set `W_α` of outcomes of `G_α`; the limit winning condition `W` is
  `stageWin ⟨Θ, le_refl Θ⟩`. -/
  stageWin : ∀ α : Set.Iic Θ, Set (game α).Outcome

namespace ReflectiveSemanticGame

variable {Θ : Ordinal.{w}} (G : ReflectiveSemanticGame.{u, v, w} Θ)

/-- The top ordinal index `Θ ∈ Set.Iic Θ`. -/
abbrev limitIdx (_G : ReflectiveSemanticGame Θ) : Set.Iic Θ :=
  ⟨Θ, Set.mem_Iic.2 (le_refl Θ)⟩

/-- The limit game `G_Θ`. -/
abbrev limitGame (G : ReflectiveSemanticGame Θ) : StageGame := G.game G.limitIdx

/-- The limit winning set `W` of outcomes of `G_Θ`. -/
abbrev limitWin (G : ReflectiveSemanticGame Θ) : Set G.limitGame.Outcome :=
  G.stageWin G.limitIdx

/-- A coherent pure strategy `{σ_α}_{α ≤ Θ}` for Player `T` (`main.tex:140`). -/
@[ext]
structure CoherentStrategyT where
  /-- Stage-`α` strategy `σ_α`. -/
  atStage : ∀ α : Set.Iic Θ, (G.game α).StratT
  /-- Coherence: `σ_β` restricts to `σ_α` whenever `α ≤ β`. -/
  coherent : ∀ {α β : Set.Iic Θ} (h : α ≤ β), G.restrictT h (atStage β) = atStage α

/-- A coherent pure strategy `{τ_α}_{α ≤ Θ}` for Player `M` (`main.tex:140`). -/
@[ext]
structure CoherentStrategyM where
  /-- Stage-`α` strategy `τ_α`. -/
  atStage : ∀ α : Set.Iic Θ, (G.game α).StratM
  /-- Coherence: `τ_β` restricts to `τ_α` whenever `α ≤ β`. -/
  coherent : ∀ {α β : Set.Iic Θ} (h : α ≤ β), G.restrictM h (atStage β) = atStage α

/-- A coherent pure strategy profile `({σ_α}, {τ_α})` in `G` (`main.tex:140`). -/
@[ext]
structure CoherentProfile where
  /-- Coherent strategy of Player `T`. -/
  stratT : G.CoherentStrategyT
  /-- Coherent strategy of Player `M`. -/
  stratM : G.CoherentStrategyM

/-- The outcome `o_α` induced by a coherent pure strategy profile at stage `α ≤ Θ`. -/
def CoherentProfile.outcome {G : ReflectiveSemanticGame.{u, v, w} Θ}
    (p : G.CoherentProfile) (α : Set.Iic Θ) : (G.game α).Outcome :=
  (G.game α).outcome (p.stratT.atStage α) (p.stratM.atStage α)

/-- **Pure Reflective Equilibrium (Definition 3.3(1)–(3), `main.tex:140-145`)**: a coherent pure
strategy profile `p = ({σ_α}, {τ_α})` such that:
1. `(σ_α, τ_α)` is a pure Nash equilibrium of `G_α` for every stage `α ≤ Θ`,
2. the induced outcomes are consistent under outcome promotion `promoteOutcome h o_α = o_β` for
   all `α ≤ β ≤ Θ`, and
3. the limit outcome `o_Θ` satisfies the winning condition `W`. -/
structure IsReflectiveEquilibrium (p : G.CoherentProfile) : Prop where
  /-- Stagewise pure Nash equilibrium at every stage `α ≤ Θ`. -/
  stageNash : ∀ α : Set.Iic Θ, (G.game α).IsPureNash (p.stratT.atStage α) (p.stratM.atStage α)
  /-- Outcome consistency under promotions along `α ≤ β`. -/
  outcomeConsistent : ∀ {α β : Set.Iic Θ} (h : α ≤ β),
    G.promoteOutcome h (p.outcome α) = p.outcome β
  /-- Limit winning condition `o_Θ ∈ W`. -/
  limitWins : p.outcome G.limitIdx ∈ G.limitWin

/-- A coherent mixed strategy profile `(pT, pM)` in a finite-stage reflective semantic game, where
coherence is pushforward of probability distributions along `restrictT` and `restrictM`. -/
@[ext]
structure CoherentMixedProfile [∀ α, Fintype (G.game α).StratT]
    [∀ α, Fintype (G.game α).StratM]
    [∀ α, DecidableEq (G.game α).StratT] [∀ α, DecidableEq (G.game α).StratM] where
  /-- Stage-`α` mixed strategy of Player `T`. -/
  mixT : ∀ α : Set.Iic Θ, (G.game α).StratT → ℝ
  /-- Stage-`α` mixed strategy of Player `M`. -/
  mixM : ∀ α : Set.Iic Θ, (G.game α).StratM → ℝ
  /-- Each `mixT α` is a probability distribution. -/
  isMixedT : ∀ α : Set.Iic Θ, IsMixedStrategy (mixT α)
  /-- Each `mixM α` is a probability distribution. -/
  isMixedM : ∀ α : Set.Iic Θ, IsMixedStrategy (mixM α)
  /-- Pushforward coherence for Player `T` along `α ≤ β`. -/
  coherentT : ∀ {α β : Set.Iic Θ} (h : α ≤ β) (s : (G.game α).StratT),
    ∑ t ∈ Finset.univ.filter (fun t => G.restrictT h t = s), mixT β t = mixT α s
  /-- Pushforward coherence for Player `M` along `α ≤ β`. -/
  coherentM : ∀ {α β : Set.Iic Θ} (h : α ≤ β) (t : (G.game α).StratM),
    ∑ u ∈ Finset.univ.filter (fun u => G.restrictM h u = t), mixM β u = mixM α t

/-- **Mixed Reflective Equilibrium**: a coherent mixed strategy profile `(pT, pM)` such that:
1. `(pT α, pM α)` is a mixed Nash equilibrium of `G_α` for every stage `α ≤ Θ`,
2. the pushforward of the stage-`α` outcome distribution along `promoteOutcome h` equals the
   stage-`β` outcome distribution (tested against all functions `f : Outcome_β → ℝ`), and
3. every outcome in the support of `(pT Θ, pM Θ)` satisfies `W`. -/
structure IsMixedReflectiveEquilibrium [∀ α, Fintype (G.game α).StratT]
    [∀ α, Fintype (G.game α).StratM]
    [∀ α, DecidableEq (G.game α).StratT] [∀ α, DecidableEq (G.game α).StratM]
    (p : G.CoherentMixedProfile) : Prop where
  /-- Stagewise mixed Nash equilibrium at every stage `α ≤ Θ`. -/
  stageNash : ∀ α : Set.Iic Θ, (G.game α).IsMixedNash (p.mixT α) (p.mixM α)
  /-- Pushforward outcome-distribution consistency along `α ≤ β`. -/
  outcomeConsistent : ∀ {α β : Set.Iic Θ} (h : α ≤ β) (f : (G.game β).Outcome → ℝ),
    ∑ s : (G.game α).StratT, ∑ t : (G.game α).StratM,
      p.mixT α s * p.mixM α t * f (G.promoteOutcome h ((G.game α).outcome s t)) =
    ∑ s : (G.game β).StratT, ∑ t : (G.game β).StratM,
      p.mixT β s * p.mixM β t * f ((G.game β).outcome s t)
  /-- Every outcome in the support of the limit mixed profile lies in `W`. -/
  limitWins : ∀ (s : G.limitGame.StratT) (t : G.limitGame.StratM),
    0 < p.mixT G.limitIdx s → 0 < p.mixM G.limitIdx t → G.limitGame.outcome s t ∈ G.limitWin

/-- Embed a coherent pure profile into a coherent mixed profile via point masses. -/
def CoherentProfile.toMixed {G : ReflectiveSemanticGame.{u, v, w} Θ}
    (p : G.CoherentProfile)
    [∀ α, Fintype (G.game α).StratT] [∀ α, Fintype (G.game α).StratM]
    [∀ α, DecidableEq (G.game α).StratT] [∀ α, DecidableEq (G.game α).StratM] :
    G.CoherentMixedProfile where
  mixT α := Pi.single (p.stratT.atStage α) 1
  mixM α := Pi.single (p.stratM.atStage α) 1
  isMixedT α := isMixedStrategy_single (p.stratT.atStage α)
  isMixedM α := isMixedStrategy_single (p.stratM.atStage α)
  coherentT {α β} h s := by
    by_cases hs : s = p.stratT.atStage α
    · subst hs
      rw [Finset.sum_eq_single (p.stratT.atStage β)]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht]
      · intro hnot
        exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, p.stratT.coherent h⟩)).elim
    · rw [Pi.single_eq_of_ne hs]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t ≠ p.stratT.atStage β := by
        rintro rfl
        have hmem := (Finset.mem_filter.1 ht).2
        rw [p.stratT.coherent h] at hmem
        exact hs hmem.symm
      simp [Pi.single_eq_of_ne hne]
  coherentM {α β} h t := by
    by_cases ht : t = p.stratM.atStage α
    · subst ht
      rw [Finset.sum_eq_single (p.stratM.atStage β)]
      · simp
      · intro u _ hu; simp [Pi.single_eq_of_ne hu]
      · intro hnot
        exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, p.stratM.coherent h⟩)).elim
    · rw [Pi.single_eq_of_ne ht]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hne : u ≠ p.stratM.atStage β := by
        rintro rfl
        have hmem := (Finset.mem_filter.1 hu).2
        rw [p.stratM.coherent h] at hmem
        exact ht hmem.symm
      simp [Pi.single_eq_of_ne hne]

/-- Every pure reflective equilibrium induces a mixed reflective equilibrium via point masses
(using `StageGame.isMixedNash_single_iff` / `Cslib.GameTheory.CostGame.isMixedNash_single_iff`). -/
theorem IsReflectiveEquilibrium.toMixed {G : ReflectiveSemanticGame.{u, v, w} Θ}
    {p : G.CoherentProfile} (hp : G.IsReflectiveEquilibrium p)
    [∀ α, Fintype (G.game α).StratT] [∀ α, Fintype (G.game α).StratM]
    [∀ α, DecidableEq (G.game α).StratT] [∀ α, DecidableEq (G.game α).StratM] :
    G.IsMixedReflectiveEquilibrium p.toMixed where
  stageNash α := ((G.game α).isMixedNash_single_iff _ _).2 (hp.stageNash α)
  outcomeConsistent {α β} h f := by
    have hsum : ∀ {A B : Type u} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
        (a₀ : A) (b₀ : B) (g : A → B → ℝ),
        ∑ a : A, ∑ b : B,
          (Pi.single (M := fun _ => ℝ) a₀ 1 a) * (Pi.single (M := fun _ => ℝ) b₀ 1 b) * g a b =
          g a₀ b₀ := by
      intro A B _ _ _ _ a₀ b₀ g
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single b₀]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h; exact (h (Finset.mem_univ b₀)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Pi.single_eq_of_ne ha]
      · intro h; exact (h (Finset.mem_univ a₀)).elim
    dsimp only [CoherentProfile.toMixed]
    rw [hsum, hsum]
    exact congrArg f (hp.outcomeConsistent h)
  limitWins s t hs ht := by
    dsimp only [CoherentProfile.toMixed] at hs ht
    have hsEq : s = p.stratT.atStage G.limitIdx := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at hs
    have htEq : t = p.stratM.atStage G.limitIdx := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at ht
    subst hsEq; subst htEq
    exact hp.limitWins

/-- **Definition 3.4 (`\label{def:convergence}`, `main.tex:150-152`)**: `G` converges if it admits a
reflective equilibrium (whose limit outcome is a Nash equilibrium of `G_Θ` and satisfies `W`). -/
def Converges : Prop :=
  ∃ p : G.CoherentProfile, G.IsReflectiveEquilibrium p

/-- **Definition 3.4 (`main.tex:150-152`)**: `o` is a convergent meaning (invariant semantic fixed
point) of `G` if it is the limit outcome `o_Θ` of some reflective equilibrium of `G`. -/
def IsConvergentMeaning (o : G.limitGame.Outcome) : Prop :=
  ∃ p : G.CoherentProfile, G.IsReflectiveEquilibrium p ∧ p.outcome G.limitIdx = o

/-- Mixed-strategy counterpart of `Converges`. -/
def ConvergesMixed [∀ α, Fintype (G.game α).StratT] [∀ α, Fintype (G.game α).StratM]
    [∀ α, DecidableEq (G.game α).StratT] [∀ α, DecidableEq (G.game α).StratM] : Prop :=
  ∃ p : G.CoherentMixedProfile, G.IsMixedReflectiveEquilibrium p

end ReflectiveSemanticGame

/-! ### Hypotheses of Theorem 4.2 (`\label{thm:reflectiveeq}`, `main.tex:181-187`) -/

/-- Exact formalization of the three hypotheses (1)–(3) of Theorem 4.2 (`\label{thm:reflectiveeq}`,
`main.tex:183-187`) on a reflective semantic game `G` of length `Θ`:
1. `winPersistent`: winning persists beyond some stage `α₀ ≤ Θ` under outcome promotions,
2. `bestResponseMonotonicity`: strict payoff preference at stage `β < Θ` between coherent profiles
   with comparable earlier outcomes persists to stage `β + 1`, and
3. `finiteStratT` / `finiteStratM` / `nonemptyStratT` / `nonemptyStratM`: finitary local stage
   games (outcome-equivalence is already guaranteed by `StageGame`'s payoff factorization through
   `Outcome`). -/
structure ReflectiveGameHypotheses {Θ : Ordinal.{w}}
    (G : ReflectiveSemanticGame.{u, v, w} Θ) : Prop where
  /-- Hypothesis (1) (`main.tex:184`): winning persists past some ordinal stage `α₀ ≤ Θ`. -/
  winPersistent :
    ∃ α₀ : Set.Iic Θ, ∀ {α β : Set.Iic Θ} (h : α ≤ β), α₀ ≤ α →
      ∀ o : (G.game α).Outcome, o ∈ G.stageWin α → G.promoteOutcome h o ∈ G.stageWin β
  /-- Hypothesis (2) (`main.tex:185`): monotonicity of best-response/payoff rankings from `β` to
  `β + 1`. -/
  bestResponseMonotonicity :
    ∀ (p p' : G.CoherentProfile) (β : Set.Iic Θ) (hβ : β.1 < Θ),
      (∀ α : Set.Iic Θ, α < β →
        (G.game α).payoffT (p.outcome α) ≥ (G.game α).payoffT (p'.outcome α) ∧
        (G.game α).payoffM (p.outcome α) ≥ (G.game α).payoffM (p'.outcome α)) →
      let βsucc : Set.Iic Θ := ⟨Order.succ β.1, Order.succ_le_of_lt hβ⟩
      ((G.game β).payoffT (p.outcome β) > (G.game β).payoffT (p'.outcome β) →
        (G.game βsucc).payoffT (p.outcome βsucc) > (G.game βsucc).payoffT (p'.outcome βsucc)) ∧
      ((G.game β).payoffM (p.outcome β) > (G.game β).payoffM (p'.outcome β) →
        (G.game βsucc).payoffM (p.outcome βsucc) > (G.game βsucc).payoffM (p'.outcome βsucc))
  /-- Hypothesis (3a) (`main.tex:186`): finite strategy space for Player `T` at every stage. -/
  finiteStratT : ∀ α : Set.Iic Θ, Finite (G.game α).StratT
  /-- Hypothesis (3b) (`main.tex:186`): finite strategy space for Player `M` at every stage. -/
  finiteStratM : ∀ α : Set.Iic Θ, Finite (G.game α).StratM
  /-- Hypothesis (3c) (`main.tex:186`): nonempty strategy space for Player `T` at every stage. -/
  nonemptyStratT : ∀ α : Set.Iic Θ, Nonempty (G.game α).StratT
  /-- Hypothesis (3d) (`main.tex:186`): nonempty strategy space for Player `M` at every stage. -/
  nonemptyStratM : ∀ α : Set.Iic Θ, Nonempty (G.game α).StratM

/-! ### Constant-Stage Reflective Games -/

/-- Build a constant-stage reflective semantic game of length `Θ` from a single stage game `g` and
winning set `W`, with identity strategy restrictions and outcome promotions. -/
abbrev constReflectiveGame (Θ : Ordinal.{w}) (g : StageGame.{u, v}) (W : Set g.Outcome) :
    ReflectiveSemanticGame.{u, v, w} Θ where
  game _ := g
  restrictT _ := id
  restrictT_refl _ _ := rfl
  restrictT_comp _ _ _ := rfl
  restrictM _ := id
  restrictM_refl _ _ := rfl
  restrictM_comp _ _ _ := rfl
  promoteOutcome _ := id
  promoteOutcome_refl _ _ := rfl
  promoteOutcome_comp _ _ _ := rfl
  stageWin _ := W

/-- Every coherent pure profile in `constReflectiveGame Θ g W` is constant across all stages. -/
theorem constReflectiveGame_profile_const {Θ : Ordinal.{w}} {g : StageGame.{u, v}}
    {W : Set g.Outcome} (p : (constReflectiveGame Θ g W).CoherentProfile)
    (α β : Set.Iic Θ) :
    p.stratT.atStage α = p.stratT.atStage β ∧ p.stratM.atStage α = p.stratM.atStage β := by
  have hα : α ≤ (constReflectiveGame Θ g W).limitIdx := α.2
  have hβ : β ≤ (constReflectiveGame Θ g W).limitIdx := β.2
  exact ⟨(p.stratT.coherent hα).symm.trans (p.stratT.coherent hβ),
    (p.stratM.coherent hα).symm.trans (p.stratM.coherent hβ)⟩

/-- Construct a constant coherent pure profile `(σ, τ)` in `constReflectiveGame Θ g W`. -/
def constCoherentProfile (Θ : Ordinal.{w}) (g : StageGame.{u, v}) (W : Set g.Outcome)
    (σ : g.StratT) (τ : g.StratM) : (constReflectiveGame Θ g W).CoherentProfile where
  stratT := { atStage := fun _ => σ, coherent := fun _ => rfl }
  stratM := { atStage := fun _ => τ, coherent := fun _ => rfl }

/-- Any finite nonempty `StageGame` with any winning set `W` satisfies all three hypotheses
of Theorem 4.2 (`ReflectiveGameHypotheses`) as a constant-stage reflective semantic game. -/
theorem constReflectiveGame_hypotheses (Θ : Ordinal.{w}) (g : StageGame.{u, v})
    (W : Set g.Outcome) [Finite g.StratT] [Finite g.StratM]
    [Nonempty g.StratT] [Nonempty g.StratM] :
    ReflectiveGameHypotheses (constReflectiveGame Θ g W) where
  winPersistent := ⟨⟨0, Set.mem_Iic.2 bot_le⟩, fun _ _ _ ho => ho⟩
  bestResponseMonotonicity := fun p p' β hβ _ => by
    let βsucc : Set.Iic Θ := ⟨Order.succ β.1, Order.succ_le_of_lt hβ⟩
    obtain ⟨hT, hM⟩ := constReflectiveGame_profile_const p β βsucc
    obtain ⟨hT', hM'⟩ := constReflectiveGame_profile_const p' β βsucc
    have ho : p.outcome β = p.outcome βsucc := by
      change g.outcome (p.stratT.atStage β) (p.stratM.atStage β) =
        g.outcome (p.stratT.atStage βsucc) (p.stratM.atStage βsucc)
      rw [hT, hM]
    have ho' : p'.outcome β = p'.outcome βsucc := by
      change g.outcome (p'.stratT.atStage β) (p'.stratM.atStage β) =
        g.outcome (p'.stratT.atStage βsucc) (p'.stratM.atStage βsucc)
      rw [hT', hM']
    constructor <;> intro h <;> simpa only [ho, ho'] using h
  finiteStratT _ := inferInstance
  finiteStratM _ := inferInstance
  nonemptyStratT _ := inferInstance
  nonemptyStratM _ := inferInstance

/-- A constant profile `(σ, τ)` is a pure reflective equilibrium of `constReflectiveGame Θ g W`
whenever `(σ, τ)` is a pure Nash equilibrium of `g` and `g.outcome σ τ ∈ W`. -/
theorem constCoherentProfile_isReflectiveEquilibrium {Θ : Ordinal.{w}} {g : StageGame.{u, v}}
    {W : Set g.Outcome} {σ : g.StratT} {τ : g.StratM}
    (hNash : g.IsPureNash σ τ) (hW : g.outcome σ τ ∈ W) :
    (constReflectiveGame Θ g W).IsReflectiveEquilibrium (constCoherentProfile Θ g W σ τ) where
  stageNash _ := hNash
  outcomeConsistent _ := rfl
  limitWins := hW

/-! ### Case-2 Refutations of Theorem 4.2 (`\label{thm:reflectiveeq}`, `main.tex:181-194`) -/

section Refutations

/-- Outcome space of the 2×2 symmetric common-payoff Stag Hunt game. -/
inductive StagOutcome : Type
  | bothStag
  | bothHare
  | miscoord
  deriving DecidableEq

/-- 2×2 symmetric common-payoff Stag Hunt stage game (`true = Stag`, `false = Hare`):
`(Stag, Stag)` pays `(2, 2)`, `(Hare, Hare)` pays `(1, 1)`, miscoordination pays `(0, 0)`. -/
abbrev stagHuntStageGame : StageGame.{0, 0} where
  StratT := Bool
  StratM := Bool
  Outcome := StagOutcome
  outcome
    | true, true => .bothStag
    | false, false => .bothHare
    | _, _ => .miscoord
  payoffT
    | .bothStag => 2
    | .bothHare => 1
    | .miscoord => 0
  payoffM
    | .bothStag => 2
    | .bothHare => 1
    | .miscoord => 0

/-- Agreement winning set for Stag Hunt (`main.tex:144`: players' interpretations coincide):
contains `.bothStag` and `.bothHare`, excludes `.miscoord`. -/
abbrev stagHuntWin : Set StagOutcome := {.bothStag, .bothHare}

/-- Stag Hunt reflective semantic game of length `Θ` with agreement winning set. -/
abbrev stagHuntGame (Θ : Ordinal.{0}) : ReflectiveSemanticGame.{0, 0, 0} Θ :=
  constReflectiveGame Θ stagHuntStageGame stagHuntWin

private theorem stagHunt_isPureNash_true : stagHuntStageGame.IsPureNash true true := by
  rw [StageGame.isPureNash_iff]
  constructor <;> intro b <;> cases b <;> norm_num [stagHuntStageGame]

private theorem stagHunt_isPureNash_false : stagHuntStageGame.IsPureNash false false := by
  rw [StageGame.isPureNash_iff]
  constructor <;> intro b <;> cases b <;> norm_num [stagHuntStageGame]

/-- **Joint Non-Vacuity Witness for Theorem 4.2's Hypotheses**: `stagHuntGame Ordinal.omega0` is a
non-degenerate transfinite (`Θ = ω`) symmetric common-payoff reflective semantic game with 2
strategies per player, 3 distinct outcomes, a non-trivial winning condition (satisfied by agreement
outcomes and violated by miscoordination), satisfying all three hypotheses of Theorem 4.2, and
admitting pure and mixed reflective equilibria (hence `Converges` and `ConvergesMixed`). -/
theorem reflectiveGameHypotheses_nonvacuous :
    ReflectiveGameHypotheses (stagHuntGame Ordinal.omega0) ∧
    (stagHuntGame Ordinal.omega0).Converges ∧
    (stagHuntGame Ordinal.omega0).ConvergesMixed ∧
    (∃ o : (stagHuntGame Ordinal.omega0).limitGame.Outcome,
      o ∈ (stagHuntGame Ordinal.omega0).limitWin) ∧
    (∃ o : (stagHuntGame Ordinal.omega0).limitGame.Outcome,
      o ∉ (stagHuntGame Ordinal.omega0).limitWin) := by
  have hHyp : ReflectiveGameHypotheses (stagHuntGame Ordinal.omega0) :=
    constReflectiveGame_hypotheses Ordinal.omega0 stagHuntStageGame stagHuntWin
  have hEqStag : (stagHuntGame Ordinal.omega0).IsReflectiveEquilibrium
      (constCoherentProfile Ordinal.omega0 stagHuntStageGame stagHuntWin true true) :=
    constCoherentProfile_isReflectiveEquilibrium stagHunt_isPureNash_true (Or.inl rfl)
  exact ⟨hHyp, ⟨_, hEqStag⟩, ⟨_, hEqStag.toMixed⟩, ⟨.bothStag, Or.inl rfl⟩,
    ⟨.miscoord, by rintro (h | h) <;> cases h⟩⟩

/-- **Refutation of Theorem 4.2 (Uniqueness, `main.tex:190`)**: For every ordinal `Θ` (including
transfinite `Θ = ω`), the symmetric common-payoff 2×2 Stag Hunt reflective semantic game
`stagHuntGame Θ` satisfies all three hypotheses of Theorem 4.2 (`ReflectiveGameHypotheses`), with
constant payoffs across stages and a non-trivial agreement winning condition, yet admits **two**
pure reflective equilibria `pStag` and `pHare` — which also yield two mixed reflective equilibria
via `Cslib.GameTheory.CostGame.isMixedNash_single_iff` — whose outcomes are **distinct at every
stage** `α ≤ Θ` (including `o_Θ`) and whose payoffs are **strictly ranked** (`2 > 1`) for both
players at every stage. -/
theorem thm_reflectiveeq_uniqueness_false_stag_hunt (Θ : Ordinal.{0}) :
    ReflectiveGameHypotheses (stagHuntGame Θ) ∧
    (∀ (α : Set.Iic Θ) (o : StagOutcome),
      ((stagHuntGame Θ).game α).payoffT o = ((stagHuntGame Θ).game α).payoffM o) ∧
    ∃ (pStag pHare : (stagHuntGame Θ).CoherentProfile),
      (stagHuntGame Θ).IsReflectiveEquilibrium pStag ∧
      (stagHuntGame Θ).IsReflectiveEquilibrium pHare ∧
      (stagHuntGame Θ).IsMixedReflectiveEquilibrium pStag.toMixed ∧
      (stagHuntGame Θ).IsMixedReflectiveEquilibrium pHare.toMixed ∧
      (∀ α : Set.Iic Θ, pStag.outcome α ≠ pHare.outcome α) ∧
      (∀ α : Set.Iic Θ,
        ((stagHuntGame Θ).game α).payoffT (pHare.outcome α) <
          ((stagHuntGame Θ).game α).payoffT (pStag.outcome α) ∧
        ((stagHuntGame Θ).game α).payoffM (pHare.outcome α) <
          ((stagHuntGame Θ).game α).payoffM (pStag.outcome α)) := by
  have hHyp := constReflectiveGame_hypotheses Θ stagHuntStageGame stagHuntWin
  let pStag := constCoherentProfile Θ stagHuntStageGame stagHuntWin true true
  let pHare := constCoherentProfile Θ stagHuntStageGame stagHuntWin false false
  have hStag : (stagHuntGame Θ).IsReflectiveEquilibrium pStag :=
    constCoherentProfile_isReflectiveEquilibrium stagHunt_isPureNash_true (Or.inl rfl)
  have hHare : (stagHuntGame Θ).IsReflectiveEquilibrium pHare :=
    constCoherentProfile_isReflectiveEquilibrium stagHunt_isPureNash_false (Or.inr rfl)
  refine ⟨hHyp, fun _ o => by cases o <;> rfl, pStag, pHare, hStag, hHare,
    hStag.toMixed, hHare.toMixed, (fun _ h => by cases h), fun _ => ?_⟩
  change (1 : ℝ) < 2 ∧ (1 : ℝ) < 2
  norm_num

/-- Trivial 1×1 stage game with unique pure and mixed strategy profile. -/
abbrev unitStageGame : StageGame.{0, 0} where
  StratT := Unit
  StratM := Unit
  Outcome := Unit
  outcome _ _ := ()
  payoffT _ := 0
  payoffM _ := 0

/-- Reflective semantic game of length `Θ` with 1×1 local games and empty winning set `W = ∅`. -/
abbrev emptyWinGame (Θ : Ordinal.{0}) : ReflectiveSemanticGame.{0, 0, 0} Θ :=
  constReflectiveGame Θ unitStageGame (∅ : Set Unit)

/-- **Refutation of Theorem 4.2 (Existence when `W = ∅`, `main.tex:188`)**: Under all three
hypotheses of Theorem 4.2 (even on a 1×1 game where every stage has a unique strict Nash
equilibrium), if the winning condition `W` is empty, hypothesis (1) holds vacuously while neither a
pure nor a mixed reflective equilibrium exists. -/
theorem thm_reflectiveeq_existence_false_empty_win (Θ : Ordinal.{0}) :
    ReflectiveGameHypotheses (emptyWinGame Θ) ∧
    (∀ α : Set.Iic Θ, ((emptyWinGame Θ).game α).IsPureNash () ()) ∧
    ¬ (emptyWinGame Θ).Converges ∧
    ¬ (emptyWinGame Θ).ConvergesMixed := by
  refine ⟨constReflectiveGame_hypotheses Θ unitStageGame (∅ : Set Unit), fun _ => ?_, ?_, ?_⟩
  · rw [StageGame.isPureNash_iff]
    exact ⟨fun _ => le_refl _, fun _ => le_refl _⟩
  · rintro ⟨p, hp⟩
    exact hp.limitWins
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs⟩ := (p.isMixedT (emptyWinGame Θ).limitIdx).exists_pos
    obtain ⟨t, ht⟩ := (p.isMixedM (emptyWinGame Θ).limitIdx).exists_pos
    exact hp.limitWins s t hs ht

/-- 2×2 zero-sum Matching Pennies stage game: Player `T` wins `+1` on matching choices and loses
`-1` on mismatching choices; Player `M` receives the opposite payoff. -/
abbrev matchingPenniesStageGame : StageGame.{0, 0} where
  StratT := Bool
  StratM := Bool
  Outcome := Bool
  outcome σ τ := σ == τ
  payoffT b := if b then 1 else -1
  payoffM b := if b then -1 else 1

/-- Matching Pennies reflective semantic game of length `Θ` with universal winning set
`W = Set.univ`. -/
abbrev matchingPenniesGame (Θ : Ordinal.{0}) : ReflectiveSemanticGame.{0, 0, 0} Θ :=
  constReflectiveGame Θ matchingPenniesStageGame (Set.univ : Set Bool)

/-- **Refutation of Theorem 4.2 (Pure-Strategy Existence, `main.tex:136,188`)**: Even when
`W = Set.univ` and every finite stage game admits a mixed Nash equilibrium (by
`StageGame.exists_isMixedNash`), the constant 2×2 Matching Pennies reflective semantic game
satisfies all three hypotheses of Theorem 4.2 yet admits **no pure reflective equilibrium**
(refuting existence without chance elements, cf. `main.tex:136`). -/
theorem thm_reflectiveeq_pure_existence_false_matching_pennies (Θ : Ordinal.{0}) :
    ReflectiveGameHypotheses (matchingPenniesGame Θ) ∧
    (∀ α : Set.Iic Θ, ∃ pT pM, ((matchingPenniesGame Θ).game α).IsMixedNash pT pM) ∧
    ¬ (matchingPenniesGame Θ).Converges := by
  refine ⟨constReflectiveGame_hypotheses Θ matchingPenniesStageGame (Set.univ : Set Bool),
    fun _ => matchingPenniesStageGame.exists_isMixedNash, ?_⟩
  rintro ⟨p, hp⟩
  have h0 := hp.stageNash ⟨0, Set.mem_Iic.2 bot_le⟩
  rw [StageGame.isPureNash_iff] at h0
  rcases h0 with ⟨hT, hM⟩
  cases hσ : p.stratT.atStage ⟨0, Set.mem_Iic.2 bot_le⟩ <;>
    cases hτ : p.stratM.atStage ⟨0, Set.mem_Iic.2 bot_le⟩
  · have h := hM true
    rw [hσ, hτ] at h
    change (1 : ℝ) ≤ -1 at h
    linarith
  · have h := hT true
    rw [hσ, hτ] at h
    change (1 : ℝ) ≤ -1 at h
    linarith
  · have h := hT false
    rw [hσ, hτ] at h
    change (1 : ℝ) ≤ -1 at h
    linarith
  · have h := hM false
    rw [hσ, hτ] at h
    change (1 : ℝ) ≤ -1 at h
    linarith

/-- Stage game at ordinal `α ≤ ω` for the strictly increasing interpretation-chain counterexample
to Theorem 4.2(2): unique strategy profile `((), ())` producing approximation `α ∈ Set.Iic α`. -/
abbrev increasingInterpStageGame (α : Set.Iic (Ordinal.omega0 : Ordinal.{0})) :
    StageGame.{0, 1} where
  StratT := Unit
  StratM := Unit
  Outcome := Set.Iic α.1
  outcome _ _ := ⟨α.1, Set.mem_Iic.2 (le_refl α.1)⟩
  payoffT _ := 0
  payoffM _ := 0

/-- Reflective semantic game of length `Θ = ω` with unique strategy profile at every stage whose
induced interpretation chain `M_α = α` increases strictly through all finite ordinals `n < ω` and
reaches the fixed point `M_ω = ω = omegaSuccFunctor(ω)` only at `Θ = ω`. -/
noncomputable abbrev increasingInterpGame :
    ReflectiveSemanticGame.{0, 1, 0} (Ordinal.omega0 : Ordinal.{0}) where
  game := increasingInterpStageGame
  restrictT _ := id
  restrictT_refl _ _ := rfl
  restrictT_comp _ _ _ := rfl
  restrictM _ := id
  restrictM_refl _ _ := rfl
  restrictM_comp _ _ _ := rfl
  promoteOutcome {α β} h o := by
    classical
    exact if o.1 = α.1 then ⟨β.1, Set.mem_Iic.2 (le_refl β.1)⟩
      else ⟨o.1, Set.mem_Iic.2 (o.2.trans h)⟩
  promoteOutcome_refl α o := by
    apply Subtype.ext
    by_cases ho : o.1 = α.1
    · simp [ho]
    · simp [ho]
  promoteOutcome_comp {α β γ} h₁ h₂ o := by
    apply Subtype.ext
    by_cases hα : o.1 = α.1
    · simp [hα]
    · have hlt : o.1 < α.1 := lt_of_le_of_ne o.2 hα
      have hneβ : o.1 ≠ β.1 := ne_of_lt (lt_of_lt_of_le hlt h₁)
      simp [hα, hneβ]
  stageWin _ := Set.univ

/-- Canonical inclusion of stage-`α` outcomes of `increasingInterpGame` into the ambient
interpretation domain `OmegaChainCat = Set.Iic ω`. -/
def increasingInterpReadout (α : Set.Iic (Ordinal.omega0 : Ordinal.{0}))
    (o : (increasingInterpGame.game α).Outcome) : OmegaChainCat :=
  ⟨o.1, Set.mem_Iic.2 (o.2.trans α.2)⟩

/-- **Refutation of Theorem 4.2(2) (Strict Stabilization Bound `β < Θ`, `main.tex:191`)**: On
`Θ = ω`, `increasingInterpGame` satisfies all three hypotheses of Theorem 4.2 and admits a
**unique** reflective equilibrium `p*` whose limit interpretation `M_ω = ω` is a fixed point of
`omegaSuccFunctor`, yet the increasing interpretation sequence `M_α = α` does **not** stabilize at
any stage `β < ω`: for every `β < ω`, there exists `α ≥ β` (in fact `α = ω`) with `M_α ≠ M_β`. -/
theorem thm_reflectiveeq_stabilization_below_theta_false :
    ReflectiveGameHypotheses increasingInterpGame ∧
    ∃! p : increasingInterpGame.CoherentProfile,
      increasingInterpGame.IsReflectiveEquilibrium p ∧
      omegaSuccFunctor.obj (increasingInterpReadout increasingInterpGame.limitIdx
          (p.outcome increasingInterpGame.limitIdx)) =
        increasingInterpReadout increasingInterpGame.limitIdx
          (p.outcome increasingInterpGame.limitIdx) ∧
      (∀ β : Set.Iic (Ordinal.omega0 : Ordinal.{0}), β.1 < Ordinal.omega0 →
        ∃ α : Set.Iic (Ordinal.omega0 : Ordinal.{0}), β ≤ α ∧
          increasingInterpReadout α (p.outcome α) ≠
            increasingInterpReadout β (p.outcome β)) := by
  have hHyp : ReflectiveGameHypotheses increasingInterpGame :=
    { winPersistent := ⟨⟨0, Set.mem_Iic.2 bot_le⟩, fun _ _ _ _ => trivial⟩
      bestResponseMonotonicity := fun _ _ _ _ _ =>
        ⟨fun h => (lt_irrefl (0 : ℝ) h).elim, fun h => (lt_irrefl (0 : ℝ) h).elim⟩
      finiteStratT := fun _ => inferInstanceAs (Finite Unit)
      finiteStratM := fun _ => inferInstanceAs (Finite Unit)
      nonemptyStratT := fun _ => inferInstanceAs (Nonempty Unit)
      nonemptyStratM := fun _ => inferInstanceAs (Nonempty Unit) }
  let pStar : increasingInterpGame.CoherentProfile :=
    { stratT := { atStage := fun _ => (), coherent := fun _ => rfl }
      stratM := { atStage := fun _ => (), coherent := fun _ => rfl } }
  have hpStar : increasingInterpGame.IsReflectiveEquilibrium pStar :=
    { stageNash := fun _ => (StageGame.isPureNash_iff _ _ _).2
        ⟨fun _ => le_refl _, fun _ => le_refl _⟩
      outcomeConsistent := fun {α β} h => by
        apply Subtype.ext
        simp [ReflectiveSemanticGame.CoherentProfile.outcome]
      limitWins := trivial }
  have hFix : omegaSuccFunctor.obj (increasingInterpReadout increasingInterpGame.limitIdx
      (pStar.outcome increasingInterpGame.limitIdx)) =
      increasingInterpReadout increasingInterpGame.limitIdx
        (pStar.outcome increasingInterpGame.limitIdx) := by
    apply Subtype.ext
    rw [omegaSuccFunctor_obj_val]
    change min (Order.succ (Ordinal.omega0 : Ordinal.{0})) Ordinal.omega0 = Ordinal.omega0
    exact min_eq_right (Order.le_succ Ordinal.omega0)
  have hNoStrictStab : ∀ β : Set.Iic (Ordinal.omega0 : Ordinal.{0}), β.1 < Ordinal.omega0 →
      ∃ α : Set.Iic (Ordinal.omega0 : Ordinal.{0}), β ≤ α ∧
        increasingInterpReadout α (pStar.outcome α) ≠
          increasingInterpReadout β (pStar.outcome β) := by
    intro β hβ
    refine ⟨increasingInterpGame.limitIdx, β.2, fun hEq => ?_⟩
    have hval : (Ordinal.omega0 : Ordinal.{0}) = β.1 := congrArg Subtype.val hEq
    exact (ne_of_gt hβ) hval
  refine ⟨hHyp, pStar, ⟨hpStar, hFix, hNoStrictStab⟩, fun q _ => ?_⟩
  ext α

end Refutations

/-! ### Positive Bridge: From a Stabilized Adámek Chain to a Convergent Game -/

section CategoricalBridge

variable {C : Type u} [Category.{v} C]

/-- Stage game attached to a stabilized transordinal fixed point `X_Θ = F^∞`, whose outcome space
is `End(X_Θ)` and whose target outcome is `𝟙 X_Θ` (`main.tex:151`). -/
noncomputable abbrev adamekStageGame (F : C ⥤ C) (κ : Ordinal.{w}) [HasInitial C]
    [HasOrdinalColimitsUpTo.{w} C κ]
    (hStab : ∃ α : Set.Iic κ, StabilizesAt F κ α) : StageGame.{0, v} where
  StratT := Unit
  StratM := Unit
  Outcome := transordinalFixedPoint F κ hStab ⟶ transordinalFixedPoint F κ hStab
  outcome _ _ := 𝟙 (transordinalFixedPoint F κ hStab)
  payoffT f := by classical exact if f = 𝟙 (transordinalFixedPoint F κ hStab) then 1 else 0
  payoffM f := by classical exact if f = 𝟙 (transordinalFixedPoint F κ hStab) then 1 else 0

/-- Canonical reflective semantic game of length `Θ = stabilizationRank F κ hStab` associated with
a stabilized Adámek chain, with winning set `W = {𝟙 (F^∞)}` (`main.tex:151`). -/
noncomputable abbrev adamekConvergentGame (F : C ⥤ C) (κ : Ordinal.{w}) [HasInitial C]
    [HasOrdinalColimitsUpTo.{w} C κ]
    (hStab : ∃ α : Set.Iic κ, StabilizesAt F κ α) :
    ReflectiveSemanticGame.{0, v, w} (stabilizationRank F κ hStab) :=
  constReflectiveGame (stabilizationRank F κ hStab)
    (adamekStageGame F κ hStab)
    {𝟙 (transordinalFixedPoint F κ hStab)}

/-- **Positive Bridge (Definition 3.4 & Theorem 4.1, `main.tex:151`)**: Given any endofunctor `F`
whose Adámek chain stabilizes by stage `κ` (e.g. under Theorem 4.1), `adamekConvergentGame`
satisfies `ReflectiveGameHypotheses`, converges with unique convergent meaning
`o_Θ = 𝟙 (F^∞)`, and its underlying object satisfies `F^∞ ≅ F(F^∞)`. -/
theorem adamekChain_convergentGame (F : C ⥤ C) (κ : Ordinal.{w}) [HasInitial C]
    [HasOrdinalColimitsUpTo.{w} C κ]
    (hStab : ∃ α : Set.Iic κ, StabilizesAt F κ α) :
    ReflectiveGameHypotheses (adamekConvergentGame F κ hStab) ∧
    (adamekConvergentGame F κ hStab).Converges ∧
    (adamekConvergentGame F κ hStab).IsConvergentMeaning
      (𝟙 (transordinalFixedPoint F κ hStab)) ∧
    (∀ p : (adamekConvergentGame F κ hStab).CoherentProfile,
      (adamekConvergentGame F κ hStab).IsReflectiveEquilibrium p →
      p.outcome (adamekConvergentGame F κ hStab).limitIdx =
        𝟙 (transordinalFixedPoint F κ hStab)) ∧
    Nonempty (transordinalFixedPoint F κ hStab ≅ F.obj (transordinalFixedPoint F κ hStab)) := by
  have hHyp : ReflectiveGameHypotheses (adamekConvergentGame F κ hStab) :=
    constReflectiveGame_hypotheses (stabilizationRank F κ hStab) (adamekStageGame F κ hStab) _
  let pStar := constCoherentProfile (stabilizationRank F κ hStab) (adamekStageGame F κ hStab)
    {𝟙 (transordinalFixedPoint F κ hStab)} () ()
  have hpStar : (adamekConvergentGame F κ hStab).IsReflectiveEquilibrium pStar :=
    constCoherentProfile_isReflectiveEquilibrium
      ((StageGame.isPureNash_iff _ _ _).2 ⟨fun _ => le_refl _, fun _ => le_refl _⟩) rfl
  exact ⟨hHyp, ⟨pStar, hpStar⟩, ⟨pStar, hpStar, rfl⟩,
    fun p hp => hp.limitWins, ⟨transordinalFixedPointIso F κ hStab⟩⟩

end CategoricalBridge

end Papers.arxiv_2507_16620
