module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youzhi Zhang, "Co-opetition Equilibrium in
   Adversarial Team Games with Heterogeneous Utilities", arXiv:2512.18989,
   https://arxiv.org/abs/2512.18989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Bimatrix.ZeroSum
public import CslibFrontier.GameTheory.Strategic.Nash
public import CslibFrontier.GameTheory.Strategic.Payoff
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adversarial Team Games and Co-opetition Equilibrium: Core Definitions

Core definitions and canonical bridges to `Cslib.GameTheory` for the formalization of Youzhi Zhang,
*Co-opetition Equilibrium in Adversarial Team Games with Heterogeneous Utilities*
(`arXiv:2512.18989`, compiled source `main.tex`).

An adversarial team game consists of a finite team `T` with action sets `A : T → Type*`, an
adversary with action set `B : Type*`, team utilities `teamUtility : T → (∀ i, A i) → B → ℝ`,
and adversary utility `advUtility : (∀ i, A i) → B → ℝ`.

## Main definitions

* `Papers.arxiv_2512_18989.AdversarialTeamGame`: finite normal-form adversarial team game.
* `Papers.arxiv_2512_18989.AdversarialTeamGame.toPayoffGame`,
  `Papers.arxiv_2512_18989.AdversarialTeamGame.toCostGame`,
  `Papers.arxiv_2512_18989.AdversarialTeamGame.toBimatrixGame`: canonical bridges to
  `Cslib.GameTheory.PayoffGame`, `Cslib.GameTheory.CostGame`, and `Cslib.GameTheory.BimatrixGame`.
* `Papers.arxiv_2512_18989.AdversarialTeamGame.IsCoE`: Co-opetition Equilibrium (Definition 1,
  `main.tex:470-478`, Eq. (1) `\label{GCTMEConstraint}`).
* `Papers.arxiv_2512_18989.AdversarialTeamGame.IsTMCoE`: Team-Maximizing Co-opetition
  Equilibrium (`main.tex:695-697`).
* `Papers.arxiv_2512_18989.AdversarialTeamGame.IsProgram3Feasible`,
  `Papers.arxiv_2512_18989.AdversarialTeamGame.IsProgram3Optimal`: Nonlinear Program (3)
  (`\label{GCTMENLP}`, `main.tex:703-718`).
* `Papers.arxiv_2512_18989.AdversarialTeamGame.HasConsistentConstraints`: consistent utility
  constraints (Eq. (4) `\label{eqconsistentconstraint}`, `main.tex:826-840`).
* `Papers.arxiv_2512_18989.AdversarialTeamGame.IsProgram5Feasible`,
  `Papers.arxiv_2512_18989.AdversarialTeamGame.IsProgram5Optimal`: Program (5)
  (`\label{ne_linear}`, `main.tex:847-858`).
* `Papers.arxiv_2512_18989.AdversarialTeamGame.IsTwoPlayerNash`: two-player Nash equilibrium
  between the team as a single player and the adversary.
-/

public section

namespace Papers.arxiv_2512_18989

open Cslib.GameTheory Finset Function Matrix

universe u v

/-! ### Full player indexing (`Option T`) and action spaces -/

/-- Action space for player `p : Option T` in an adversarial team game: `some i` is team player
`i : T` with actions `A i`, and `none` is the adversary with actions `B`. -/
@[expose] def playerActions {T : Type u} (A : T → Type v) (B : Type v) : Option T → Type v
  | some i => A i
  | none => B

instance instFintypePlayerActions {T : Type u} {A : T → Type v} {B : Type v}
    [∀ i, Fintype (A i)] [Fintype B] : ∀ p, Fintype (playerActions A B p)
  | some i => inferInstanceAs (Fintype (A i))
  | none => inferInstanceAs (Fintype B)

instance instDecidableEqPlayerActions {T : Type u} {A : T → Type v} {B : Type v}
    [∀ i, DecidableEq (A i)] [DecidableEq B] : ∀ p, DecidableEq (playerActions A B p)
  | some i => inferInstanceAs (DecidableEq (A i))
  | none => inferInstanceAs (DecidableEq B)

instance instNonemptyPlayerActions {T : Type u} {A : T → Type v} {B : Type v}
    [∀ i, Nonempty (A i)] [Nonempty B] : ∀ p, Nonempty (playerActions A B p)
  | some i => inferInstanceAs (Nonempty (A i))
  | none => inferInstanceAs (Nonempty B)

/-- Combine a joint team pure action `aT` and an adversary pure action `b` into a full action
profile indexed by `Option T`. -/
def combineActions {T : Type u} {A : T → Type v} {B : Type v}
    (aT : ∀ i, A i) (b : B) : ∀ p, playerActions A B p
  | some i => aT i
  | none => b

/-- Restrict a full action profile indexed by `Option T` to the team joint action. -/
def teamActionOf {T : Type u} {A : T → Type v} {B : Type v}
    (s : ∀ p, playerActions A B p) : ∀ i, A i :=
  fun i ↦ s (some i)

/-- Extract the adversary's pure action from a full action profile indexed by `Option T`. -/
def advActionOf {T : Type u} {A : T → Type v} {B : Type v}
    (s : ∀ p, playerActions A B p) : B :=
  s none

@[simp]
theorem combineActions_some {T : Type u} {A : T → Type v} {B : Type v}
    (aT : ∀ i, A i) (b : B) (i : T) :
    combineActions aT b (some i) = aT i := by rfl

@[simp]
theorem combineActions_none {T : Type u} {A : T → Type v} {B : Type v}
    (aT : ∀ i, A i) (b : B) :
    combineActions aT b none = b := by rfl

@[simp]
theorem teamActionOf_combineActions {T : Type u} {A : T → Type v} {B : Type v}
    (aT : ∀ i, A i) (b : B) :
    teamActionOf (combineActions aT b) = aT := by rfl

@[simp]
theorem advActionOf_combineActions {T : Type u} {A : T → Type v} {B : Type v}
    (aT : ∀ i, A i) (b : B) :
    advActionOf (combineActions aT b) = b := by rfl

@[simp]
theorem combineActions_teamActionOf_advActionOf {T : Type u} {A : T → Type v} {B : Type v}
    (s : ∀ p, playerActions A B p) :
    combineActions (teamActionOf s) (advActionOf s) = s := by
  funext p
  cases p <;> rfl

/-- Equivalence between full action profiles `∀ p, playerActions A B p` and pairs `(aT, b)`. -/
def profileEquiv {T : Type u} (A : T → Type v) (B : Type v) :
    (∀ p, playerActions A B p) ≃ (∀ i, A i) × B where
  toFun s := (teamActionOf s, advActionOf s)
  invFun ab := combineActions ab.1 ab.2
  left_inv s := combineActions_teamActionOf_advActionOf s
  right_inv ab := by cases ab; rfl

@[simp]
theorem profileEquiv_apply {T : Type u} {A : T → Type v} {B : Type v}
    (s : ∀ p, playerActions A B p) :
    profileEquiv A B s = (teamActionOf s, advActionOf s) := by rfl

@[simp]
theorem profileEquiv_symm_apply {T : Type u} {A : T → Type v} {B : Type v}
    (ab : (∀ i, A i) × B) :
    (profileEquiv A B).symm ab = combineActions ab.1 ab.2 := by rfl

/-- Updating a combined action profile at a team player `some i` updates the team action. -/
theorem update_combineActions_some {T : Type u} {A : T → Type v} {B : Type v} [DecidableEq T]
    (aT : ∀ i, A i) (b : B) (i : T) (a' : A i) :
    Function.update (combineActions aT b) (some i) a' =
      combineActions (Function.update aT i a') b := by
  funext p
  cases p with
  | none =>
    change Function.update (combineActions aT b) (some i) a' none = b
    simp [Function.update]
    rfl
  | some j =>
    by_cases h : j = i
    · subst h
      change Function.update (combineActions aT b) (some j) a' (some j) =
        Function.update aT j a' j
      simp [Function.update]
      rfl
    · change Function.update (combineActions aT b) (some i) a' (some j) =
        Function.update aT i a' j
      simp [Function.update, h]
      rfl

/-- Updating a combined action profile at the adversary `none` updates the adversary action. -/
theorem update_combineActions_none {T : Type u} {A : T → Type v} {B : Type v} [DecidableEq T]
    (aT : ∀ i, A i) (b b' : B) :
    Function.update (combineActions aT b) none b' = combineActions aT b' := by
  funext p
  cases p with
  | none =>
    change Function.update (combineActions aT b) none b' none = b'
    simp [Function.update]
    rfl
  | some j =>
    change Function.update (combineActions aT b) none b' (some j) = aT j
    simp [Function.update]
    rfl

/-- Combine independent mixed strategies for the team and a mixed strategy for the adversary into a
full mixed strategy profile indexed by `Option T`. -/
def combineMixed {T : Type u} {A : T → Type v} {B : Type v}
    (xT : ∀ i, A i → ℝ) (xn : B → ℝ) : ∀ p, playerActions A B p → ℝ
  | some i => xT i
  | none => xn

@[simp]
theorem combineMixed_some {T : Type u} {A : T → Type v} {B : Type v}
    (xT : ∀ i, A i → ℝ) (xn : B → ℝ) (i : T) :
    combineMixed xT xn (some i) = xT i := by rfl

@[simp]
theorem combineMixed_none {T : Type u} {A : T → Type v} {B : Type v}
    (xT : ∀ i, A i → ℝ) (xn : B → ℝ) :
    combineMixed xT xn none = xn := by rfl

/-- Product correlated strategy `x_T(a_T) = ∏_{i ∈ T} x_i(a_i)` induced by independent team
mixed strategies (`main.tex:585`). -/
def productTeamStrategy {T : Type u} {A : T → Type v} [Fintype T]
    (xT : ∀ i, A i → ℝ) (aT : ∀ i, A i) : ℝ :=
  ∏ i : T, xT i (aT i)

theorem productTeamStrategy_apply {T : Type u} {A : T → Type v} [Fintype T]
    (xT : ∀ i, A i → ℝ) (aT : ∀ i, A i) :
    productTeamStrategy xT aT = ∏ i : T, xT i (aT i) := by rfl

theorem productWeight_combineMixed {T : Type u} {A : T → Type v} {B : Type v} [Fintype T]
    (xT : ∀ i, A i → ℝ) (xn : B → ℝ) (aT : ∀ i, A i) (b : B) :
    productWeight (combineMixed xT xn) (combineActions aT b) =
      productTeamStrategy xT aT * xn b := by
  rw [productWeight_def, Fintype.prod_option, mul_comm]
  rfl

theorem isMixedStrategy_productTeamStrategy {T : Type u} {A : T → Type v}
    [Fintype T] [DecidableEq T] [∀ i, Fintype (A i)] {xT : ∀ i, A i → ℝ}
    (hxT : ∀ i, IsMixedStrategy (xT i)) :
    IsMixedStrategy (productTeamStrategy xT) := by
  rw [isMixedStrategy_iff]
  refine ⟨fun aT ↦ Finset.prod_nonneg fun i _ ↦ (hxT i).nonneg (aT i), ?_⟩
  have h := Fintype.prod_sum (fun i a ↦ xT i a)
  simpa [productTeamStrategy, (hxT _).sum_eq_one] using h.symm

/-! ### Normal-form adversarial team games -/

/-- A normal-form **adversarial team game** (`main.tex:285-288`): a team `T` with individual action
sets `A i` and potentially heterogeneous utility functions `teamUtility i` plays against a single
adversary with action set `B` and utility function `advUtility`. -/
@[ext]
structure AdversarialTeamGame (T : Type u) (A : T → Type v) (B : Type v) where
  /-- Utility `u_i(a_T, a_n)` of team player `i ∈ T`. -/
  teamUtility : T → (∀ i, A i) → B → ℝ
  /-- Utility `u_n(a_T, a_n)` of the adversary `n`. -/
  advUtility : (∀ i, A i) → B → ℝ

namespace AdversarialTeamGame

variable {T : Type u} {A : T → Type v} {B : Type v}

/-- The team's total utility `u_T(a_T, a_n) = ∑_{i ∈ T} u_i(a_T, a_n)` (`main.tex:286`). -/
def teamTotalUtility [Fintype T] (G : AdversarialTeamGame T A B)
    (aT : ∀ i, A i) (b : B) : ℝ :=
  ∑ i : T, G.teamUtility i aT b

theorem teamTotalUtility_apply [Fintype T] (G : AdversarialTeamGame T A B)
    (aT : ∀ i, A i) (b : B) :
    G.teamTotalUtility aT b = ∑ i : T, G.teamUtility i aT b := by rfl

/-- Zero-sum condition `u_T(a_T, a_n) + u_n(a_T, a_n) = 0` for all pure action profiles
(`main.tex:286,480`). -/
def IsZeroSum [Fintype T] (G : AdversarialTeamGame T A B) : Prop :=
  ∀ (aT : ∀ i, A i) (b : B), G.teamTotalUtility aT b + G.advUtility aT b = 0

theorem isZeroSum_iff [Fintype T] (G : AdversarialTeamGame T A B) :
    G.IsZeroSum ↔ ∀ aT b, G.advUtility aT b = -G.teamTotalUtility aT b := by
  constructor
  · intro h aT b; linarith [h aT b]
  · intro h aT b; linarith [h aT b]

/-- Canonical `Cslib.GameTheory.PayoffGame` representation of `G` with player set `Option T`. -/
def toPayoffGame (G : AdversarialTeamGame T A B) :
    PayoffGame (Option T) (playerActions A B) where
  payoff
    | some i, s => G.teamUtility i (teamActionOf s) (advActionOf s)
    | none, s => G.advUtility (teamActionOf s) (advActionOf s)

/-- Canonical `Cslib.GameTheory.CostGame` representation of `G` (`cost = -payoff`). -/
def toCostGame (G : AdversarialTeamGame T A B) :
    CostGame (Option T) (playerActions A B) :=
  G.toPayoffGame.toCostGame

@[simp]
theorem toCostGame_cost_some (G : AdversarialTeamGame T A B) (i : T)
    (s : ∀ p, playerActions A B p) :
    G.toCostGame.cost (some i) s = -G.teamUtility i (teamActionOf s) (advActionOf s) := by rfl

@[simp]
theorem toCostGame_cost_none (G : AdversarialTeamGame T A B)
    (s : ∀ p, playerActions A B p) :
    G.toCostGame.cost none s = -G.advUtility (teamActionOf s) (advActionOf s) := by rfl

/-- Two-player metagame `G.toBimatrixGame` treating the team as player 1 (payoff `u_T`) and the
adversary as player 2 (payoff `u_n`) (`main.tex:899-904`). -/
def toBimatrixGame [Fintype T] (G : AdversarialTeamGame T A B) :
    BimatrixGame (∀ i, A i) B where
  A := Matrix.of fun aT b ↦ G.teamTotalUtility aT b
  B := Matrix.of fun aT b ↦ G.advUtility aT b

@[simp]
theorem toBimatrixGame_A [Fintype T] (G : AdversarialTeamGame T A B) (aT : ∀ i, A i) (b : B) :
    G.toBimatrixGame.A aT b = G.teamTotalUtility aT b := by rfl

@[simp]
theorem toBimatrixGame_B [Fintype T] (G : AdversarialTeamGame T A B) (aT : ∀ i, A i) (b : B) :
    G.toBimatrixGame.B aT b = G.advUtility aT b := by rfl

theorem isZeroSum_toBimatrixGame_iff [Fintype T] (G : AdversarialTeamGame T A B) :
    G.toBimatrixGame.IsZeroSum ↔ G.IsZeroSum := by
  rw [BimatrixGame.IsZeroSum, isZeroSum_iff]
  constructor
  · intro h aT b
    have := congr_fun (congr_fun h aT) b
    simpa [toBimatrixGame] using this
  · intro h
    ext aT b
    simpa [toBimatrixGame] using h aT b

/-! ### Expected utilities under correlated team strategy `x_T` and adversary strategy `x_n` -/

section ExpectedUtilities

variable [Fintype T] [DecidableEq T] [∀ i, Fintype (A i)] [Fintype B]

/-- Team player `i`'s expected utility `u_i(a_T, x_n)` against adversary mixed strategy `x_n`. -/
def expectedTeamUtilityMixedAdv (G : AdversarialTeamGame T A B)
    (i : T) (aT : ∀ j, A j) (xn : B → ℝ) : ℝ :=
  ∑ b : B, xn b * G.teamUtility i aT b

/-- Team total expected utility `u_T(a_T, x_n)` against adversary mixed strategy `x_n`. -/
def expectedTeamTotalUtilityMixedAdv (G : AdversarialTeamGame T A B)
    (aT : ∀ j, A j) (xn : B → ℝ) : ℝ :=
  ∑ b : B, xn b * G.teamTotalUtility aT b

/-- Team player `i`'s expected utility `u_i(x_T, x_n)` under correlated team strategy `x_T` and
adversary mixed strategy `x_n`. -/
def expectedTeamUtility (G : AdversarialTeamGame T A B)
    (i : T) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : ℝ :=
  ∑ aT : ∀ j, A j, xT aT * G.expectedTeamUtilityMixedAdv i aT xn

/-- Team total expected utility `u_T(x_T, x_n)` under correlated team strategy `x_T` and adversary
mixed strategy `x_n` (`main.tex:699`). -/
def expectedTeamTotalUtility (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : ℝ :=
  ∑ aT : ∀ j, A j, xT aT * G.expectedTeamTotalUtilityMixedAdv aT xn

/-- Team total expected utility `u_T(x_T, a_n)` against a pure adversary action `a_n`
(`main.tex:852`). -/
def expectedTeamTotalUtilityPureAdv (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (b : B) : ℝ :=
  ∑ aT : ∀ j, A j, xT aT * G.teamTotalUtility aT b

/-- Adversary's expected utility `u_n(x_T, x_n)` under `(x_T, x_n)` (`main.tex:471`). -/
def expectedAdvUtility (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : ℝ :=
  ∑ aT : ∀ j, A j, ∑ b : B, xT aT * xn b * G.advUtility aT b

/-- Adversary's expected utility `u_n(x_T, a_n)` from playing pure action `a_n` against `x_T`
(`main.tex:708`). -/
def expectedAdvUtilityPure (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (b : B) : ℝ :=
  ∑ aT : ∀ j, A j, xT aT * G.advUtility aT b

omit [Fintype T] [DecidableEq T] [∀ i, Fintype (A i)] in
/-- Evaluation formula for `expectedTeamUtilityMixedAdv`. -/
theorem expectedTeamUtilityMixedAdv_eq (G : AdversarialTeamGame T A B)
    (i : T) (aT : ∀ j, A j) (xn : B → ℝ) :
    G.expectedTeamUtilityMixedAdv i aT xn = ∑ b : B, xn b * G.teamUtility i aT b := by rfl

omit [DecidableEq T] [∀ i, Fintype (A i)] in
/-- Evaluation formula for `expectedTeamTotalUtilityMixedAdv`. -/
theorem expectedTeamTotalUtilityMixedAdv_eq (G : AdversarialTeamGame T A B)
    (aT : ∀ j, A j) (xn : B → ℝ) :
    G.expectedTeamTotalUtilityMixedAdv aT xn = ∑ b : B, xn b * G.teamTotalUtility aT b := by rfl

/-- Evaluation formula for `expectedTeamUtility`. -/
theorem expectedTeamUtility_eq (G : AdversarialTeamGame T A B)
    (i : T) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.expectedTeamUtility i xT xn =
      ∑ aT : ∀ j, A j, xT aT * G.expectedTeamUtilityMixedAdv i aT xn := by rfl

/-- Evaluation formula for `expectedTeamTotalUtility`. -/
theorem expectedTeamTotalUtility_eq (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.expectedTeamTotalUtility xT xn =
      ∑ aT : ∀ j, A j, xT aT * G.expectedTeamTotalUtilityMixedAdv aT xn := by rfl

omit [Fintype B] in
/-- Evaluation formula for `expectedTeamTotalUtilityPureAdv`. -/
theorem expectedTeamTotalUtilityPureAdv_eq (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (b : B) :
    G.expectedTeamTotalUtilityPureAdv xT b = ∑ aT : ∀ j, A j, xT aT * G.teamTotalUtility aT b := by
  rfl

/-- Evaluation formula for `expectedAdvUtility`. -/
theorem expectedAdvUtility_eq (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.expectedAdvUtility xT xn =
      ∑ aT : ∀ j, A j, ∑ b : B, xT aT * xn b * G.advUtility aT b := by rfl

omit [Fintype B] in
/-- Evaluation formula for `expectedAdvUtilityPure`. -/
theorem expectedAdvUtilityPure_eq (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (b : B) :
    G.expectedAdvUtilityPure xT b = ∑ aT : ∀ j, A j, xT aT * G.advUtility aT b := by rfl

omit [DecidableEq T] [∀ i, Fintype (A i)] in
theorem expectedTeamTotalUtilityMixedAdv_eq_sum (G : AdversarialTeamGame T A B)
    (aT : ∀ j, A j) (xn : B → ℝ) :
    G.expectedTeamTotalUtilityMixedAdv aT xn =
      ∑ i : T, G.expectedTeamUtilityMixedAdv i aT xn := by
  simp only [expectedTeamTotalUtilityMixedAdv, expectedTeamUtilityMixedAdv,
    teamTotalUtility, Finset.mul_sum]
  exact Finset.sum_comm

theorem expectedTeamTotalUtility_eq_sum (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.expectedTeamTotalUtility xT xn = ∑ i : T, G.expectedTeamUtility i xT xn := by
  simp only [expectedTeamTotalUtility, expectedTeamUtility,
    expectedTeamTotalUtilityMixedAdv_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem expectedTeamTotalUtility_eq_sum_adv (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.expectedTeamTotalUtility xT xn =
      ∑ b : B, xn b * G.expectedTeamTotalUtilityPureAdv xT b := by
  simp only [expectedTeamTotalUtility, expectedTeamTotalUtilityMixedAdv,
    expectedTeamTotalUtilityPureAdv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun aT _ ↦ ?_
  ring

theorem expectedAdvUtility_eq_sum_pure (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.expectedAdvUtility xT xn = ∑ b : B, xn b * G.expectedAdvUtilityPure xT b := by
  simp only [expectedAdvUtility, expectedAdvUtilityPure, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun aT _ ↦ ?_
  ring

theorem expectedTeamTotalUtility_eq_bimatrix_payoff₁ (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.expectedTeamTotalUtility xT xn = G.toBimatrixGame.payoff₁ xT xn := by
  rw [BimatrixGame.payoff₁_eq_dotProduct]
  simp only [expectedTeamTotalUtility, expectedTeamTotalUtilityMixedAdv,
    dotProduct, Matrix.mulVec, toBimatrixGame_A]
  refine Finset.sum_congr rfl fun aT _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

theorem expectedAdvUtility_eq_bimatrix_payoff₂ (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.expectedAdvUtility xT xn = G.toBimatrixGame.payoff₂ xT xn := by
  rw [BimatrixGame.payoff₂_eq_dotProduct, expectedAdvUtility_eq_sum_pure]
  simp only [dotProduct, Matrix.vecMul, expectedAdvUtilityPure, toBimatrixGame_B]

omit [Fintype B] in
theorem expectedTeamTotalUtilityPureAdv_eq_vecMul (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (b : B) :
    G.expectedTeamTotalUtilityPureAdv xT b = (xT ᵥ* G.toBimatrixGame.A) b := by
  simp [expectedTeamTotalUtilityPureAdv, Matrix.vecMul, dotProduct, toBimatrixGame_A]

omit [Fintype B] in
theorem expectedAdvUtilityPure_eq_vecMul (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (b : B) :
    G.expectedAdvUtilityPure xT b = (xT ᵥ* G.toBimatrixGame.B) b := by
  simp [expectedAdvUtilityPure, Matrix.vecMul, dotProduct, toBimatrixGame_B]

omit [DecidableEq T] [∀ i, Fintype (A i)] in
theorem expectedTeamTotalUtilityMixedAdv_eq_mulVec (G : AdversarialTeamGame T A B)
    (aT : ∀ j, A j) (xn : B → ℝ) :
    G.expectedTeamTotalUtilityMixedAdv aT xn = (G.toBimatrixGame.A *ᵥ xn) aT := by
  simp only [expectedTeamTotalUtilityMixedAdv, Matrix.mulVec, dotProduct, toBimatrixGame_A]
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

omit [Fintype B] in
theorem IsZeroSum.expectedAdvUtilityPure_eq_neg {G : AdversarialTeamGame T A B}
    (hG : G.IsZeroSum) (xT : (∀ j, A j) → ℝ) (b : B) :
    G.expectedAdvUtilityPure xT b = -G.expectedTeamTotalUtilityPureAdv xT b := by
  rw [isZeroSum_iff] at hG
  simp [expectedAdvUtilityPure, expectedTeamTotalUtilityPureAdv, hG]

theorem IsZeroSum.expectedAdvUtility_eq_neg {G : AdversarialTeamGame T A B}
    (hG : G.IsZeroSum) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.expectedAdvUtility xT xn = -G.expectedTeamTotalUtility xT xn := by
  rw [expectedAdvUtility_eq_sum_pure, expectedTeamTotalUtility_eq_sum_adv]
  simp [hG.expectedAdvUtilityPure_eq_neg]

/-! ### Definition 1: Co-opetition Equilibrium (CoE) and Team-Maximizing CoE (TMCoE) -/

/-- Adversary best-response condition: `x_n ∈ X_n` maximizes `u_n(x_T, ·)` over all mixed
strategies `x'_n ∈ X_n` (`main.tex:471`). -/
def IsAdvBestResponse (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : Prop :=
  IsMixedStrategy xn ∧
    ∀ xn' : B → ℝ, IsMixedStrategy xn' →
      G.expectedAdvUtility xT xn' ≤ G.expectedAdvUtility xT xn

theorem isAdvBestResponse_iff_pure (G : AdversarialTeamGame T A B)
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsAdvBestResponse xT xn ↔
      IsMixedStrategy xn ∧
        ∀ b : B, G.expectedAdvUtilityPure xT b ≤ G.expectedAdvUtility xT xn := by
  classical
  constructor
  · rintro ⟨hxn, hbr⟩
    refine ⟨hxn, fun b ↦ ?_⟩
    have hb := hbr (Pi.single b 1) (isMixedStrategy_single b)
    rw [expectedAdvUtility_eq_sum_pure] at hb
    simpa [Pi.single_apply] using hb
  · rintro ⟨hxn, hpure⟩
    refine ⟨hxn, fun xn' hxn' ↦ ?_⟩
    rw [expectedAdvUtility_eq_sum_pure]
    exact hxn'.dotProduct_le_of_forall_le hpure

theorem isAdvBestResponse_iff_bimatrix (G : AdversarialTeamGame T A B)
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsAdvBestResponse xT xn ↔ G.toBimatrixGame.IsBestResponse₂ xn xT := by
  rw [isAdvBestResponse_iff_pure, BimatrixGame.isBestResponse₂_iff_le_payoff₂]
  simp only [expectedAdvUtilityPure_eq_vecMul, expectedAdvUtility_eq_bimatrix_payoff₂]

/-- Left-hand side of the team correlated-equilibrium constraint Eq. (1) (`\label{GCTMEConstraint}`,
`main.tex:472-477`) for team player `i ∈ T`, recommended action `a_i`, and alternative action
`a'_i`, given `(x_T, x_n)`. -/
def teamDevGain [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (i : T) (ai ai' : A i)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : ℝ :=
  ∑ aT ∈ Finset.univ.filter (fun aT : ∀ j, A j ↦ aT i = ai),
    xT aT * (G.expectedTeamUtilityMixedAdv i aT xn -
      G.expectedTeamUtilityMixedAdv i (Function.update aT i ai') xn)

/-- Evaluation formula for `teamDevGain`. -/
theorem teamDevGain_eq [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (i : T) (ai ai' : A i)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.teamDevGain i ai ai' xT xn =
      ∑ aT ∈ Finset.univ.filter (fun aT : ∀ j, A j ↦ aT i = ai),
        xT aT * (G.expectedTeamUtilityMixedAdv i aT xn -
          G.expectedTeamUtilityMixedAdv i (Function.update aT i ai') xn) := by rfl

/-- Equivalence between `teamDevGain` and the explicit sum over complementary team profiles
`a_{-(i,n)} ∈ A_{-(i,n)}` written in Eq. (1) (`main.tex:474-475`). -/
theorem teamDevGain_eq_sum_rest [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (i : T) (ai ai' : A i)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.teamDevGain i ai ai' xT xn =
      ∑ aRest : ∀ j : {j : T // j ≠ i}, A j.1,
        let aT : ∀ j, A j := fun j ↦ if h : j = i then h ▸ ai else aRest ⟨j, h⟩
        xT aT * (G.expectedTeamUtilityMixedAdv i aT xn -
          G.expectedTeamUtilityMixedAdv i (Function.update aT i ai') xn) := by
  unfold teamDevGain
  refine Finset.sum_nbij'
    (fun (aT : ∀ j, A j) ↦ fun (j : {j : T // j ≠ i}) ↦ aT j.1)
    (fun (aRest : ∀ j : {j : T // j ≠ i}, A j.1) ↦
      fun j ↦ if h : j = i then h ▸ ai else aRest ⟨j, h⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun aRest _ ↦ by simp)
    (fun aT haT ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haT
      funext j
      by_cases h : j = i
      · subst h; simp [haT]
      · simp [h])
    (fun aRest _ ↦ by
      funext ⟨j, hj⟩
      simp [hj])
    (fun aT haT ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haT
      have heq : (fun j ↦ if h : j = i then h ▸ ai else aT j) = aT := by
        funext j
        by_cases h : j = i
        · subst h; simp [haT]
        · simp [h]
      simp [heq])

/-- Team correlated-equilibrium condition given adversary mixed strategy `x_n`
(`main.tex:471-477`, Eq. (1) `\label{GCTMEConstraint}`). -/
def IsTeamCE [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : Prop :=
  IsMixedStrategy xT ∧ ∀ (i : T) (ai ai' : A i), 0 ≤ G.teamDevGain i ai ai' xT xn

/-- Characterization of `IsTeamCE`. -/
theorem isTeamCE_iff [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsTeamCE xT xn ↔
      IsMixedStrategy xT ∧ ∀ (i : T) (ai ai' : A i), 0 ≤ G.teamDevGain i ai ai' xT xn := by rfl

/-- **Definition 1 (`main.tex:470-478`)**: `(x_T, x_n)` is a **Co-opetition Equilibrium (CoE)** if
`x_n` is an adversary best response to `x_T` and `x_T` satisfies the team correlated-equilibrium
constraints Eq. (1) given `x_n`. -/
def IsCoE [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : Prop :=
  G.IsTeamCE xT xn ∧ G.IsAdvBestResponse xT xn

/-- Characterization of `IsCoE` as team CE and adversary best response. -/
theorem isCoE_iff_and [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsCoE xT xn ↔ G.IsTeamCE xT xn ∧ G.IsAdvBestResponse xT xn := by rfl

/-- Expanded characterization of `IsCoE`. -/
theorem isCoE_iff [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsCoE xT xn ↔
      IsMixedStrategy xT ∧ IsMixedStrategy xn ∧
      (∀ xn', IsMixedStrategy xn' →
        G.expectedAdvUtility xT xn' ≤ G.expectedAdvUtility xT xn) ∧
      ∀ (i : T) (ai ai' : A i), 0 ≤ G.teamDevGain i ai ai' xT xn := by
  simp only [IsCoE, IsTeamCE, IsAdvBestResponse]
  tauto

/-- Team mixed-strategy projection from `IsCoE`. -/
theorem IsCoE.isMixedStrategy_team [∀ j, DecidableEq (A j)] {G : AdversarialTeamGame T A B}
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} (h : G.IsCoE xT xn) : IsMixedStrategy xT := h.1.1

/-- Adversary mixed-strategy projection from `IsCoE`. -/
theorem IsCoE.isMixedStrategy_adv [∀ j, DecidableEq (A j)] {G : AdversarialTeamGame T A B}
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} (h : G.IsCoE xT xn) : IsMixedStrategy xn := h.2.1

/-- Adversary best-response projection from `IsCoE`. -/
theorem IsCoE.isAdvBestResponse [∀ j, DecidableEq (A j)] {G : AdversarialTeamGame T A B}
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} (h : G.IsCoE xT xn) : G.IsAdvBestResponse xT xn := h.2

/-- Team CE projection from `IsCoE`. -/
theorem IsCoE.isTeamCE [∀ j, DecidableEq (A j)] {G : AdversarialTeamGame T A B}
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} (h : G.IsCoE xT xn) : G.IsTeamCE xT xn := h.1

/-- Team correlated-deviation inequality projection from `IsCoE`. -/
theorem IsCoE.teamDevGain_nonneg [∀ j, DecidableEq (A j)] {G : AdversarialTeamGame T A B}
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} (h : G.IsCoE xT xn) (i : T) (ai ai' : A i) :
    0 ≤ G.teamDevGain i ai ai' xT xn := h.1.2 i ai ai'

/-- **Team-Maximizing Co-opetition Equilibrium (TMCoE)** (`main.tex:695-697`): a CoE that maximizes
the team's expected total utility `u_T(x_T, x_n)` among all CoEs. -/
def IsTMCoE [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : Prop :=
  G.IsCoE xT xn ∧
    ∀ xT' xn', G.IsCoE xT' xn' →
      G.expectedTeamTotalUtility xT' xn' ≤ G.expectedTeamTotalUtility xT xn

/-- Characterization of `IsTMCoE`. -/
theorem isTMCoE_iff [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsTMCoE xT xn ↔
      G.IsCoE xT xn ∧
        ∀ xT' xn', G.IsCoE xT' xn' →
          G.expectedTeamTotalUtility xT' xn' ≤ G.expectedTeamTotalUtility xT xn := by rfl

/-! ### Nonlinear Program (3) (`\label{GCTMENLP}`, `main.tex:703-718`) -/

/-- Feasible set of Nonlinear Program (3) (`\label{GCTMENLP}`, Eqs. (3b)–(3e),
`main.tex:708-715`). -/
def IsProgram3Feasible [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : Prop :=
  IsMixedStrategy xT ∧ IsMixedStrategy xn ∧
    (∀ b : B, G.expectedAdvUtilityPure xT b ≤ G.expectedAdvUtility xT xn) ∧
    ∀ (i : T) (ai ai' : A i), 0 ≤ G.teamDevGain i ai ai' xT xn

/-- Characterization of `IsProgram3Feasible`. -/
theorem isProgram3Feasible_iff [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsProgram3Feasible xT xn ↔
      IsMixedStrategy xT ∧ IsMixedStrategy xn ∧
        (∀ b : B, G.expectedAdvUtilityPure xT b ≤ G.expectedAdvUtility xT xn) ∧
        ∀ (i : T) (ai ai' : A i), 0 ≤ G.teamDevGain i ai ai' xT xn := by rfl

/-- Optimal solution of Nonlinear Program (3) (`\label{GCTMENLP}`, `main.tex:703-718`). -/
def IsProgram3Optimal [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : Prop :=
  G.IsProgram3Feasible xT xn ∧
    ∀ xT' xn', G.IsProgram3Feasible xT' xn' →
      G.expectedTeamTotalUtility xT' xn' ≤ G.expectedTeamTotalUtility xT xn

/-- Characterization of `IsProgram3Optimal`. -/
theorem isProgram3Optimal_iff [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsProgram3Optimal xT xn ↔
      G.IsProgram3Feasible xT xn ∧
        ∀ xT' xn', G.IsProgram3Feasible xT' xn' →
          G.expectedTeamTotalUtility xT' xn' ≤ G.expectedTeamTotalUtility xT xn := by rfl

/-! ### Consistent constraints (Eq. (4)), Program (5), and two-player NE (`main.tex:826-904`) -/

/-- Team-utility analogue of the correlated-equilibrium constraint (left-hand side of Eq. (4),
`main.tex:835-836`). -/
def teamTotalDevGain [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (i : T) (ai ai' : A i)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : ℝ :=
  ∑ aT ∈ Finset.univ.filter (fun aT : ∀ j, A j ↦ aT i = ai),
    xT aT * (G.expectedTeamTotalUtilityMixedAdv aT xn -
      G.expectedTeamTotalUtilityMixedAdv (Function.update aT i ai') xn)

/-- Evaluation formula for `teamTotalDevGain`. -/
theorem teamTotalDevGain_eq [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) (i : T) (ai ai' : A i)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) :
    G.teamTotalDevGain i ai ai' xT xn =
      ∑ aT ∈ Finset.univ.filter (fun aT : ∀ j, A j ↦ aT i = ai),
        xT aT * (G.expectedTeamTotalUtilityMixedAdv aT xn -
          G.expectedTeamTotalUtilityMixedAdv (Function.update aT i ai') xn) := by rfl

/-- **Consistent constraints** Eq. (4) (`\label{eqconsistentconstraint}`, `main.tex:826-840`):
for all `i ∈ T`, `a_i, a'_i ∈ A_i`, `x_T ∈ X_T`, and `x_n ∈ X_n`, there exists `k > 0` such that
the team-utility correlated-deviation sum equals `k` times player `i`'s correlated-deviation
sum. -/
def HasConsistentConstraints [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) : Prop :=
  ∀ (i : T) (ai ai' : A i) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ),
    IsMixedStrategy xT → IsMixedStrategy xn →
    ∃ k : ℝ, 0 < k ∧ G.teamTotalDevGain i ai ai' xT xn = k * G.teamDevGain i ai ai' xT xn

/-- Characterization of `HasConsistentConstraints`. -/
theorem hasConsistentConstraints_iff [∀ j, DecidableEq (A j)]
    (G : AdversarialTeamGame T A B) :
    G.HasConsistentConstraints ↔
      ∀ (i : T) (ai ai' : A i) (xT : (∀ j, A j) → ℝ) (xn : B → ℝ),
        IsMixedStrategy xT → IsMixedStrategy xn →
        ∃ k : ℝ, 0 < k ∧
          G.teamTotalDevGain i ai ai' xT xn = k * G.teamDevGain i ai ai' xT xn := by rfl

/-- Sufficient positive-ratio condition (`main.tex:842`): if each team player's utility is a
positive scalar multiple `u_i = c_i · u_T` (`c_i > 0`) of the team utility, then `G` satisfies
consistent constraints Eq. (4). -/
theorem hasConsistentConstraints_of_pos_ratio [∀ j, DecidableEq (A j)]
    {G : AdversarialTeamGame T A B}
    (h : ∀ i : T, ∃ c : ℝ, 0 < c ∧ ∀ aT b, G.teamUtility i aT b = c * G.teamTotalUtility aT b) :
    G.HasConsistentConstraints := by
  intro i ai ai' xT xn _ _
  obtain ⟨c, hc, hci⟩ := h i
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  simp only [teamTotalDevGain, teamDevGain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun aT _ ↦ ?_
  have h1 : G.expectedTeamUtilityMixedAdv i aT xn =
      c * G.expectedTeamTotalUtilityMixedAdv aT xn := by
    simp only [expectedTeamUtilityMixedAdv, expectedTeamTotalUtilityMixedAdv, hci, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : G.expectedTeamUtilityMixedAdv i (Function.update aT i ai') xn =
      c * G.expectedTeamTotalUtilityMixedAdv (Function.update aT i ai') xn := by
    simp only [expectedTeamUtilityMixedAdv, expectedTeamTotalUtilityMixedAdv, hci, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [h1, h2]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

/-- Feasible set of Program (5) (`\label{ne_linear}`, Eqs. (5b)–(5d), `main.tex:852-855`). -/
def IsProgram5Feasible (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : Prop :=
  IsMixedStrategy xT ∧ IsMixedStrategy xn ∧
    ∀ b : B, G.expectedTeamTotalUtility xT xn ≤ G.expectedTeamTotalUtilityPureAdv xT b

/-- Characterization of `IsProgram5Feasible`. -/
theorem isProgram5Feasible_iff (G : AdversarialTeamGame T A B)
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsProgram5Feasible xT xn ↔
      IsMixedStrategy xT ∧ IsMixedStrategy xn ∧
        ∀ b : B, G.expectedTeamTotalUtility xT xn ≤ G.expectedTeamTotalUtilityPureAdv xT b := by rfl

/-- Optimal solution of Program (5) (`\label{ne_linear}`, `main.tex:847-858`). -/
def IsProgram5Optimal (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : Prop :=
  G.IsProgram5Feasible xT xn ∧
    ∀ xT' xn', G.IsProgram5Feasible xT' xn' →
      G.expectedTeamTotalUtility xT' xn' ≤ G.expectedTeamTotalUtility xT xn

/-- Characterization of `IsProgram5Optimal`. -/
theorem isProgram5Optimal_iff (G : AdversarialTeamGame T A B)
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsProgram5Optimal xT xn ↔
      G.IsProgram5Feasible xT xn ∧
        ∀ xT' xn', G.IsProgram5Feasible xT' xn' →
          G.expectedTeamTotalUtility xT' xn' ≤ G.expectedTeamTotalUtility xT xn := by rfl

/-- Two-player Nash equilibrium between the team (as a single player with payoff `u_T`) and the
adversary (with payoff `u_n`) (`main.tex:900-904`). -/
def IsTwoPlayerNash (G : AdversarialTeamGame T A B)
    (xT : (∀ j, A j) → ℝ) (xn : B → ℝ) : Prop :=
  G.toBimatrixGame.IsNash xT xn

/-- Equivalence of `IsTwoPlayerNash` with `G.toBimatrixGame.IsNash`. -/
theorem isTwoPlayerNash_iff_bimatrix (G : AdversarialTeamGame T A B)
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsTwoPlayerNash xT xn ↔ G.toBimatrixGame.IsNash xT xn := by rfl

theorem isTwoPlayerNash_iff (G : AdversarialTeamGame T A B)
    {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsTwoPlayerNash xT xn ↔
      G.toBimatrixGame.IsBestResponse₁ xT xn ∧ G.IsAdvBestResponse xT xn := by
  rw [IsTwoPlayerNash, BimatrixGame.isNash_iff, isAdvBestResponse_iff_bimatrix]

theorem IsZeroSum.isProgram5Feasible_iff_advBestResponse {G : AdversarialTeamGame T A B}
    (hG : G.IsZeroSum) {xT : (∀ j, A j) → ℝ} {xn : B → ℝ} :
    G.IsProgram5Feasible xT xn ↔ IsMixedStrategy xT ∧ G.IsAdvBestResponse xT xn := by
  rw [IsProgram5Feasible, isAdvBestResponse_iff_pure]
  constructor
  · rintro ⟨hxT, hxn, hmin⟩
    refine ⟨hxT, hxn, fun b ↦ ?_⟩
    rw [hG.expectedAdvUtilityPure_eq_neg, hG.expectedAdvUtility_eq_neg]
    exact neg_le_neg (hmin b)
  · rintro ⟨hxT, hxn, hbr⟩
    refine ⟨hxT, hxn, fun b ↦ ?_⟩
    have := hbr b
    rw [hG.expectedAdvUtilityPure_eq_neg, hG.expectedAdvUtility_eq_neg] at this
    linarith

end ExpectedUtilities

end AdversarialTeamGame

end Papers.arxiv_2512_18989
