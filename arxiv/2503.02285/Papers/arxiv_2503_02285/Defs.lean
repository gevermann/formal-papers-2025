module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Garde, Jaya Prakash Champati, Arpan
   Chattopadhyay, "Minimizing Age of Detection for a Markov Source over a Lossy Channel",
   arXiv:2503.02285 (v1), https://arxiv.org/abs/2503.02285. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Data.PNat.Defs

import Mathlib.Data.PNat.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Age of Detection MDP Definitions and Trajectory Averages (`arXiv:2503.02285v1`)

Core mathematical definitions from Sections II-A, II-B, and II-C of *Minimizing Age of Detection for
a Markov Source over a Lossy Channel* (`arXiv:2503.02285v1`):

1. **Source DTMC and AoD MDP state/action spaces**: ergodic finite-state source transition matrix
   `P : Matrix X X ℝ` (`IsErgodicDTMC`), countable MDP state `AoDState X := ℕ × ℕ+ × X × X`
   encoding `(τ₁, τ₂, i, j)`, and binary pull-request action space `Bool` (`actionCost`).
2. **MDP transition kernel (Eqs. (1)–(4))**: `aodStepPMF` mapping `(s, u)` to a `PMF (AoDState X)`
   via Bernoulli channel success probability `q ∈ [0, 1]` and multi-step DTMC transitions
   `P ^ (τ₁ + τ₂)`.
3. **Age of Detection per-slot cost (Eq. (5)) and repaired variant**: literal `aodCost` and its
   simplified form `aodCostSimplified`, exact equivalence `aodCost_eq_simplified`, bounds
   `0 ≤ aodCost ≤ 1`, vanishing on `(τ₁ = 0)` and `(q = 1, u = true)`, and `repairedAoDCost`
   restoring the `k = i` diagonal term.
4. **Ionescu–Tulcea trajectory averages and Lagrangian cost (Eqs. (6)–(7))**: Cesàro expected stage
   costs `avgExpectedStageCost`, `avgExpectedAoD`, `avgExpectedUsage`, `lagrangianStageCost`,
   `lagrangianAoDCost`, and `avgExpectedLagrangian`.

## Main declarations

- `Papers.arxiv_2503_02285.IsErgodicDTMC`, `Papers.arxiv_2503_02285.AoDState`,
  `Papers.arxiv_2503_02285.actionCost`.
- `Papers.arxiv_2503_02285.isStochasticMatrix_pow`, `Papers.arxiv_2503_02285.rowPMF`,
  `Papers.arxiv_2503_02285.channelPMF`, `Papers.arxiv_2503_02285.aodStepPMF`,
  `Papers.arxiv_2503_02285.aodStepPMF_false_fail`,
  `Papers.arxiv_2503_02285.aodStepPMF_false_succ`,
  `Papers.arxiv_2503_02285.aodStepPMF_true_fail`,
  `Papers.arxiv_2503_02285.aodStepPMF_true_succ`.
- `Papers.arxiv_2503_02285.aodCost`, `Papers.arxiv_2503_02285.aodCostSimplified`,
  `Papers.arxiv_2503_02285.aodCost_eq_simplified`,
  `Papers.arxiv_2503_02285.aodCost_tau1_zero`,
  `Papers.arxiv_2503_02285.repairedAoDCost`.
- `Papers.arxiv_2503_02285.lagrangianStageCost`,
  `Papers.arxiv_2503_02285.lagrangianAoDCost`,
  `Papers.arxiv_2503_02285.avgExpectedStageCost`,
  `Papers.arxiv_2503_02285.avgExpectedAoD`,
  `Papers.arxiv_2503_02285.avgExpectedUsage`,
  `Papers.arxiv_2503_02285.avgExpectedLagrangian`.

## Source correspondence

Formalizes Section II-A, Section II-B (`\eqref{eq1:transProb}`–`\eqref{eqn: cost function}`,
`\eqref{eqn: optimization problem}`), and Section II-C (`\eqref{eqn: lagrangian opt problem}`) of
`main.tex` (`arXiv:2503.02285v1`).

## Formalization Notes

See `README.md#formalization-notes` for Proposition 1 (`main.tex:166-188`), arising from the
`j ≠ i` restriction in `\eqref{eqn: cost function}` (`aodCost_tau1_zero`) and the slot-`τ`
`(1 - q u_t)` factor (`repairedAoDCost` at `q = 1, u = true`).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_02285

/-! ### 1. Ergodic Source DTMC, MDP State, and Action Space -/

section ModelDefs

/-- An `N`-state ergodic discrete-time Markov chain on finite state space `X`: row-stochastic,
irreducible, and aperiodic (`main.tex:107`). -/
def IsErgodicDTMC {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) : Prop :=
  IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic

lemma isErgodicDTMC_def {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) :
    IsErgodicDTMC P = (IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic) :=
  (rfl)

@[simp, grind =]
lemma isErgodicDTMC_iff {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) :
    IsErgodicDTMC P ↔ IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic :=
  Iff.rfl

lemma IsErgodicDTMC.isStochasticMatrix {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsErgodicDTMC P) : IsStochasticMatrix P :=
  hP.1

lemma IsErgodicDTMC.isIrreducible {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsErgodicDTMC P) : P.IsIrreducible :=
  hP.2.1

lemma IsErgodicDTMC.isAperiodic {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsErgodicDTMC P) : P.IsAperiodic :=
  hP.2.2

/-- Every ergodic finite DTMC is unichain on a nonempty state space. -/
theorem IsErgodicDTMC.isUnichain {X : Type*} [Nonempty X] [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} (hP : IsErgodicDTMC P) : P.IsUnichain :=
  hP.isIrreducible.isUnichain hP.isStochasticMatrix

/-- Countable state space `S_t = (τ₁, τ₂, i, j)` for the Age of Detection MDP (`main.tex:121`),
where `τ₁ = T_g(t) - T_G(t) ∈ ℕ`, `τ₂ = t - T_g(t) ∈ ℕ+`, `i = X(T_G(t))`, `j = X(T_g(t))`. -/
abbrev AoDState (X : Type*) : Type _ := ℕ × ℕ+ × X × X

/-- Extract `τ₁ = T_g(t) - T_G(t)` from an `AoDState`. -/
def AoDState.tau1 {X : Type*} (s : AoDState X) : ℕ := s.1

/-- Extract `τ₂ = t - T_g(t) ≥ 1` from an `AoDState`. -/
def AoDState.tau2 {X : Type*} (s : AoDState X) : ℕ+ := s.2.1

/-- Extract `i = X(T_G(t))` (latest received state) from an `AoDState`. -/
def AoDState.received {X : Type*} (s : AoDState X) : X := s.2.2.1

/-- Extract `j = X(T_g(t))` (latest sampled state) from an `AoDState`. -/
def AoDState.sampled {X : Type*} (s : AoDState X) : X := s.2.2.2

@[simp, grind =] lemma AoDState.tau1_apply {X : Type*} (s : AoDState X) : s.tau1 = s.1 := (rfl)
@[simp, grind =] lemma AoDState.tau2_apply {X : Type*} (s : AoDState X) : s.tau2 = s.2.1 := (rfl)
@[simp, grind =] lemma AoDState.received_apply {X : Type*} (s : AoDState X) :
    s.received = s.2.2.1 := (rfl)
@[simp, grind =] lemma AoDState.sampled_apply {X : Type*} (s : AoDState X) :
    s.sampled = s.2.2.2 := (rfl)

/-- Real indicator `{0, 1}` of the binary pull request action `u ∈ {false, true}` (`main.tex:125`).
-/
def actionCost (u : Bool) : ℝ := if u then 1 else 0

lemma actionCost_def (u : Bool) : actionCost u = if u then 1 else 0 := (rfl)

@[simp, grind =] lemma actionCost_false : actionCost false = 0 := (rfl)
@[simp, grind =] lemma actionCost_true : actionCost true = 1 := (rfl)

lemma actionCost_nonneg (u : Bool) : 0 ≤ actionCost u := by cases u <;> norm_num
lemma actionCost_le_one (u : Bool) : actionCost u ≤ 1 := by cases u <;> norm_num

end ModelDefs

/-! ### 2. Multi-Step Stochastic Powers and MDP Transition Kernel (Eqs. (1)–(4)) -/

section TransitionKernel

/-- Any natural power `P ^ k` of a row-stochastic matrix is row-stochastic. -/
theorem isStochasticMatrix_pow {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) : ∀ k : ℕ, IsStochasticMatrix (P ^ k)
  | 0 => by
    rw [pow_zero]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | k + 1 => by
    have ih := isStochasticMatrix_pow hP k
    rw [pow_succ]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih.nonneg i m) (hP.nonneg m j)
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ m : X, ∑ j : X, (P ^ k) i m * P m j
          = ∑ m : X, (P ^ k) i m * ∑ j : X, P m j :=
            Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ m : X, (P ^ k) i m * 1 :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hP.row_sum m]
        _ = 1 := by simpa using ih.row_sum i

private lemma rowPMF_tsum {X : Type*} [Fintype X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (i : X) :
    ∑ j : X, ENNReal.ofReal (P i j) = 1 := by
  have hsum : ∑ j : X, ENNReal.ofReal (P i j) = ENNReal.ofReal (∑ j : X, P i j) :=
    (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hP.nonneg i j).symm
  rw [hsum, hP.row_sum i, ENNReal.ofReal_one]

/-- Probability mass function on `X` given by row `i` of a row-stochastic matrix `P`. -/
def rowPMF {X : Type*} [Fintype X] (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (i : X) :
    PMF X :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (P i j)) (rowPMF_tsum hP i)

@[simp, grind =]
lemma rowPMF_apply {X : Type*} [Fintype X] (P : Matrix X X ℝ) (hP : IsStochasticMatrix P)
    (i j : X) :
    rowPMF P hP i j = ENNReal.ofReal (P i j) := by
  rw [rowPMF]
  exact PMF.ofFintype_apply _ j

lemma rowPMF_toReal_apply {X : Type*} [Fintype X] (P : Matrix X X ℝ) (hP : IsStochasticMatrix P)
    (i j : X) :
    (rowPMF P hP i j).toReal = P i j := by
  rw [rowPMF_apply, ENNReal.toReal_ofReal (hP.nonneg i j)]

private lemma channelPMF_tsum (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∑ b : Bool, ENNReal.ofReal (if b then q else 1 - q) = 1 := by
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hq₀ (sub_nonneg.mpr hq₁), add_sub_cancel, ENNReal.ofReal_one]

/-- Bernoulli channel outcome `PMF` with success probability `q ∈ [0, 1]`. -/
def channelPMF (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then q else 1 - q))
    (channelPMF_tsum q hq₀ hq₁)

@[simp, grind =]
lemma channelPMF_apply (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (b : Bool) :
    channelPMF q hq₀ hq₁ b = ENNReal.ofReal (if b then q else 1 - q) := by
  rw [channelPMF]
  exact PMF.ofFintype_apply _ b

lemma channelPMF_true (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    channelPMF q hq₀ hq₁ true = ENNReal.ofReal q := by
  simp

lemma channelPMF_false (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    channelPMF q hq₀ hq₁ false = ENNReal.ofReal (1 - q) := by
  simp

/-- One-step MDP transition `PMF` for Age of Detection (`main.tex:131-141`, Eqs. (1)–(4)):
- when `u = false` (`u_t = 0`), channel success `(0, τ₂ + 1, j, j)` occurs w.p. `q` and failure
  `(τ₁, τ₂ + 1, i, j)` occurs w.p. `1 - q`;
- when `u = true` (`u_t = 1`), new state `j' ~ P ^ (τ₁ + τ₂) (i, ·)` is sampled, yielding
  `(0, 1, j', j')` w.p. `q` and `(τ₁ + τ₂, 1, i, j')` w.p. `1 - q`. -/
def aodStepPMF {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : AoDState X) (u : Bool) : PMF (AoDState X) :=
  if u then
    (rowPMF (P ^ (s.1 + s.2.1.val)) (isStochasticMatrix_pow hP _) s.2.2.1).bind fun j' ↦
      (channelPMF q hq₀ hq₁).map fun succ ↦
        if succ then (0, 1, j', j') else (s.1 + s.2.1.val, 1, s.2.2.1, j')
  else
    (channelPMF q hq₀ hq₁).map fun succ ↦
      if succ then (0, s.2.1 + 1, s.2.2.2, s.2.2.2) else (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2)

lemma aodStepPMF_def {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s : AoDState X) (u : Bool) :
    aodStepPMF P hP q hq₀ hq₁ s u =
      if u then
        (rowPMF (P ^ (s.1 + s.2.1.val)) (isStochasticMatrix_pow hP _) s.2.2.1).bind fun j' ↦
          (channelPMF q hq₀ hq₁).map fun succ ↦
            if succ then (0, 1, j', j') else (s.1 + s.2.1.val, 1, s.2.2.1, j')
      else
        (channelPMF q hq₀ hq₁).map fun succ ↦
          if succ then (0, s.2.1 + 1, s.2.2.2, s.2.2.2) else (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2) :=
  (rfl)

/-- Eq. (1) (`main.tex:132`): when `u = false` and `(τ₁, i) ≠ (0, j)`, failure state
`(τ₁, τ₂ + 1, i, j)` receives probability `1 - q`. -/
theorem aodStepPMF_false_fail {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (s : AoDState X)
    (hne : s.1 ≠ 0 ∨ s.2.2.1 ≠ s.2.2.2) :
    aodStepPMF P hP q hq₀ hq₁ s false (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2) =
      ENNReal.ofReal (1 - q) := by
  classical
  have hneq : (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2) ≠ (0, s.2.1 + 1, s.2.2.2, s.2.2.2) := by
    intro h
    rcases hne with h1 | h2
    · exact h1 (congrArg Prod.fst h)
    · exact h2 (congrArg (fun x : AoDState X ↦ x.2.2.1) h)
  rw [aodStepPMF_def, ite_eq_right Bool.false_ne_true, PMF.map_apply, tsum_eq_single false]
  · simp
  · intro b hb
    cases b with
    | false => exact absurd rfl hb
    | true => simp only [↓reduceIte, ite_eq_right hneq]

/-- Eq. (2) (`main.tex:133`): when `u = false` and `(τ₁, i) ≠ (0, j)`, reception state
`(0, τ₂ + 1, j, j)` receives probability `q`. -/
theorem aodStepPMF_false_succ {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (s : AoDState X)
    (hne : s.1 ≠ 0 ∨ s.2.2.1 ≠ s.2.2.2) :
    aodStepPMF P hP q hq₀ hq₁ s false (0, s.2.1 + 1, s.2.2.2, s.2.2.2) = ENNReal.ofReal q := by
  classical
  have hneq : (0, s.2.1 + 1, s.2.2.2, s.2.2.2) ≠ (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2) := by
    intro h
    rcases hne with h1 | h2
    · exact h1 (congrArg Prod.fst h).symm
    · exact h2 (congrArg (fun x : AoDState X ↦ x.2.2.1) h).symm
  rw [aodStepPMF_def, ite_eq_right Bool.false_ne_true, PMF.map_apply, tsum_eq_single true]
  · simp
  · intro b hb
    cases b with
    | true => exact absurd rfl hb
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hneq]

/-- Eq. (3) (`main.tex:139`): when `u = true`, failure state `(τ₁ + τ₂, 1, i, j')` receives
probability `p_{ij'}^{(τ₁ + τ₂)} * (1 - q)`. -/
theorem aodStepPMF_true_fail {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (s : AoDState X) (j' : X) :
    aodStepPMF P hP q hq₀ hq₁ s true (s.1 + s.2.1.val, 1, s.2.2.1, j') =
      ENNReal.ofReal ((P ^ (s.1 + s.2.1.val)) s.2.2.1 j' * (1 - q)) := by
  classical
  have hpos : s.1 + s.2.1.val ≠ 0 := by have := s.2.1.pos; omega
  rw [aodStepPMF_def, ite_eq_left rfl, PMF.bind_apply, tsum_eq_single j']
  · rw [PMF.map_apply, tsum_eq_single false]
    · simp only [Bool.false_eq_true, ↓reduceIte, rowPMF_apply, channelPMF_false,
        ENNReal.ofReal_mul (isStochasticMatrix_pow hP _ |>.nonneg _ _)]
    · intro b hb
      cases b with
      | false => exact absurd rfl hb
      | true =>
        have hne : (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, j') ≠ (0, (1 : ℕ+), j', j') := by
          intro h; exact hpos (congrArg Prod.fst h)
        simp only [↓reduceIte, ite_eq_right hne]
  · intro x hx
    have hmap : ((channelPMF q hq₀ hq₁).map fun succ ↦
        if succ then (0, (1 : ℕ+), x, x) else (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, x))
        (s.1 + s.2.1.val, 1, s.2.2.1, j') = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      intro b
      cases b with
      | true =>
        have hne : (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, j') ≠ (0, (1 : ℕ+), x, x) := by
          intro h; exact hpos (congrArg Prod.fst h)
        simp only [↓reduceIte, ite_eq_right hne]
      | false =>
        have hne : (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, j') ≠
            (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, x) := by
          intro h; exact hx (congrArg (fun z : AoDState X ↦ z.2.2.2) h).symm
        simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne]
    rw [hmap, mul_zero]

/-- Eq. (4) (`main.tex:140`): when `u = true`, reception state `(0, 1, j', j')` receives
probability `p_{ij'}^{(τ₁ + τ₂)} * q`. -/
theorem aodStepPMF_true_succ {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (s : AoDState X) (j' : X) :
    aodStepPMF P hP q hq₀ hq₁ s true (0, 1, j', j') =
      ENNReal.ofReal ((P ^ (s.1 + s.2.1.val)) s.2.2.1 j' * q) := by
  classical
  have hpos : s.1 + s.2.1.val ≠ 0 := by have := s.2.1.pos; omega
  rw [aodStepPMF_def, ite_eq_left rfl, PMF.bind_apply, tsum_eq_single j']
  · rw [PMF.map_apply, tsum_eq_single true]
    · simp only [↓reduceIte, rowPMF_apply, channelPMF_true,
        ENNReal.ofReal_mul (isStochasticMatrix_pow hP _ |>.nonneg _ _)]
    · intro b hb
      cases b with
      | true => exact absurd rfl hb
      | false =>
        have hne : (0, (1 : ℕ+), j', j') ≠ (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, j') := by
          intro h; exact hpos (congrArg Prod.fst h).symm
        simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne]
  · intro x hx
    have hmap : ((channelPMF q hq₀ hq₁).map fun succ ↦
        if succ then (0, (1 : ℕ+), x, x) else (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, x))
        (0, 1, j', j') = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      intro b
      cases b with
      | true =>
        have hne : (0, (1 : ℕ+), j', j') ≠ (0, (1 : ℕ+), x, x) := by
          intro h; exact hx (congrArg (fun z : AoDState X ↦ z.2.2.2) h).symm
        simp only [↓reduceIte, ite_eq_right hne]
      | false =>
        have hne : (0, (1 : ℕ+), j', j') ≠ (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, x) := by
          intro h; exact hpos (congrArg Prod.fst h).symm
        simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne]
    rw [hmap, mul_zero]

/-- On an ideal lossless channel (`q = 1`), every transition lands on a state with `τ₁' = 0`
(`main.tex:174`). -/
theorem aodStepPMF_one_tau1_ne_zero {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (hP : IsStochasticMatrix P) (hq₀ : (0 : ℝ) ≤ 1) (hq₁ : (1 : ℝ) ≤ 1)
    (s s' : AoDState X) (u : Bool) (hs' : s'.1 ≠ 0) :
    aodStepPMF P hP 1 hq₀ hq₁ s u s' = 0 := by
  classical
  have hchan : channelPMF 1 hq₀ hq₁ false = 0 := by simp
  rw [aodStepPMF_def]
  cases u with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_apply]
    rw [tsum_eq_zero_iff]
    intro b
    cases b with
    | false => simp [hchan]
    | true =>
      have hne : s' ≠ (0, s.2.1 + 1, s.2.2.2, s.2.2.2) := fun h ↦ hs' (by rw [h])
      simp only [↓reduceIte, ite_eq_right hne]
  | true =>
    simp only [↓reduceIte, PMF.bind_apply]
    rw [tsum_eq_zero_iff]
    intro j'
    have hmap : ((channelPMF 1 hq₀ hq₁).map fun succ ↦
        if succ then (0, (1 : ℕ+), j', j') else (s.1 + s.2.1.val, (1 : ℕ+), s.2.2.1, j')) s' =
        0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro b
      cases b with
      | false => simp [hchan]
      | true =>
        have hne : s' ≠ (0, (1 : ℕ+), j', j') := fun h ↦ hs' (by rw [h])
        simp only [↓reduceIte, ite_eq_right hne]
    rw [hmap, mul_zero]

end TransitionKernel

/-! ### 3. Age of Detection Cost (Eq. (5)) and Diagonal-Restored Variant -/

section AoDCost

/-- Literal Age of Detection per-slot cost `c(S_t, u_t)` (`main.tex:150-152`):
`u_t (1 - q) ∑_{k ≠ i} p_{ik}^{(τ₁)} (1 - p_{kk}^{τ₂ - 1}) +
 (1 - u_t) ∑_{k ≠ i} p_{ik}^{(τ₁)} (1 - p_{kk}^{τ₂ - 1})`. -/
def aodCost {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q : ℝ)
    (s : AoDState X) (u : Bool) : ℝ :=
  actionCost u * (1 - q) *
      ∑ k ∈ Finset.univ.erase s.2.2.1, (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1)) +
    (1 - actionCost u) *
      ∑ k ∈ Finset.univ.erase s.2.2.1, (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1))

lemma aodCost_def {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q : ℝ)
    (s : AoDState X) (u : Bool) :
    aodCost P q s u =
      actionCost u * (1 - q) *
          ∑ k ∈ Finset.univ.erase s.2.2.1,
            (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1)) +
        (1 - actionCost u) *
          ∑ k ∈ Finset.univ.erase s.2.2.1,
            (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1)) :=
  (rfl)

/-- Simplified AoD cost expression from Eq. (5) (`main.tex:161`):
`(1 - q u_t) * (1 - p_{ii}^{(τ₁)} - ∑_{k ≠ i} p_{ik}^{(τ₁)} p_{kk}^{τ₂ - 1})`. -/
def aodCostSimplified {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q : ℝ)
    (s : AoDState X) (u : Bool) : ℝ :=
  (1 - q * actionCost u) *
    (1 - (P ^ s.1) s.2.2.1 s.2.2.1 -
      ∑ k ∈ Finset.univ.erase s.2.2.1, (P ^ s.1) s.2.2.1 k * (P k k) ^ (s.2.1.val - 1))

lemma aodCostSimplified_def {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q : ℝ)
    (s : AoDState X) (u : Bool) :
    aodCostSimplified P q s u =
      (1 - q * actionCost u) *
        (1 - (P ^ s.1) s.2.2.1 s.2.2.1 -
          ∑ k ∈ Finset.univ.erase s.2.2.1, (P ^ s.1) s.2.2.1 k * (P k k) ^ (s.2.1.val - 1)) :=
  (rfl)

/-- Exact algebraic equivalence between `aodCost` (`main.tex:150-152`) and Eq. (5)
(`main.tex:161`) for any row-stochastic transition matrix `P`. -/
theorem aodCost_eq_simplified {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (q : ℝ) (s : AoDState X) (u : Bool) :
    aodCost P q s u = aodCostSimplified P q s u := by
  rw [aodCost_def, aodCostSimplified_def]
  have hpow := isStochasticMatrix_pow hP s.1
  have hrow : ∑ k ∈ Finset.univ.erase s.2.2.1, (P ^ s.1) s.2.2.1 k =
      1 - (P ^ s.1) s.2.2.1 s.2.2.1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ (P ^ s.1) s.2.2.1 k)
      (Finset.mem_univ s.2.2.1)
    linarith [hpow.row_sum s.2.2.1]
  have hsum :
      ∑ k ∈ Finset.univ.erase s.2.2.1, (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1)) =
        1 - (P ^ s.1) s.2.2.1 s.2.2.1 -
          ∑ k ∈ Finset.univ.erase s.2.2.1, (P ^ s.1) s.2.2.1 k * (P k k) ^ (s.2.1.val - 1) := by
    have hterm : (fun k ↦ (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1))) =
        fun k ↦ (P ^ s.1) s.2.2.1 k - (P ^ s.1) s.2.2.1 k * (P k k) ^ (s.2.1.val - 1) := by
      ext k; ring
    rw [hterm, Finset.sum_sub_distrib, hrow]
  rw [hsum]
  cases u with
  | false => simp [actionCost]
  | true => simp [actionCost]

private lemma aodSum_nonneg {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (s : AoDState X) (S : Finset X) :
    0 ≤ ∑ k ∈ S, (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1)) := by
  have hpow := isStochasticMatrix_pow hP s.1
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hpow.nonneg _ _) ?_
  have hle : P k k ≤ 1 :=
    (Finset.single_le_sum (fun m _ ↦ hP.nonneg k m) (Finset.mem_univ k)).trans_eq (hP.row_sum k)
  exact sub_nonneg.mpr (pow_le_one₀ (hP.nonneg k k) hle)

private lemma aodSum_le_one {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (s : AoDState X) (S : Finset X) :
    ∑ k ∈ S, (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1)) ≤ 1 := by
  have hpow := isStochasticMatrix_pow hP s.1
  have h1 : ∀ k ∈ S,
      (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1)) ≤ (P ^ s.1) s.2.2.1 k := fun k _ ↦ by
    have hge : 0 ≤ (P k k) ^ (s.2.1.val - 1) := pow_nonneg (hP.nonneg k k) _
    nlinarith [hpow.nonneg s.2.2.1 k]
  calc ∑ k ∈ S, (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1))
      ≤ ∑ k ∈ S, (P ^ s.1) s.2.2.1 k := Finset.sum_le_sum h1
    _ ≤ ∑ k : X, (P ^ s.1) s.2.2.1 k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hpow.nonneg _ _
    _ = 1 := hpow.row_sum _

theorem aodCost_nonneg {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {q : ℝ} (hq₁ : q ≤ 1) (s : AoDState X) (u : Bool) :
    0 ≤ aodCost P q s u := by
  rw [aodCost_def]
  have hS := aodSum_nonneg hP s (Finset.univ.erase s.2.2.1)
  cases u with
  | false => simpa [actionCost_false] using hS
  | true =>
    simp only [actionCost_true, one_mul, sub_self, zero_mul, add_zero]
    exact mul_nonneg (sub_nonneg.mpr hq₁) hS

theorem aodCost_le_one {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {q : ℝ} (hq₀ : 0 ≤ q) (s : AoDState X)
    (u : Bool) :
    aodCost P q s u ≤ 1 := by
  rw [aodCost_def]
  have hS_le := aodSum_le_one hP s (Finset.univ.erase s.2.2.1)
  have hS_nn := aodSum_nonneg hP s (Finset.univ.erase s.2.2.1)
  cases u with
  | false => simpa [actionCost_false] using hS_le
  | true =>
    simp only [actionCost_true, one_mul, sub_self, zero_mul, add_zero]
    nlinarith

/-- Whenever `q = 1` and `u = true` (`u_t = 1`), `aodCost` vanishes (`main.tex:163`). -/
@[simp, grind =]
theorem aodCost_one_true {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (s : AoDState X) :
    aodCost P 1 s true = 0 := by
  simp [aodCost_def]

/-- Because of the `k ≠ i` restriction in Eq. (5) (`main.tex:161`), `aodCost` vanishes identically
whenever `τ₁ = 0`. -/
@[simp, grind =]
theorem aodCost_tau1_zero {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q : ℝ)
    (τ₂ : ℕ+) (i j : X) (u : Bool) :
    aodCost P q (0, τ₂, i, j) u = 0 := by
  have hsum : ∑ k ∈ Finset.univ.erase i,
      (P ^ 0) i k * (1 - (P k k) ^ (τ₂.val - 1)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    simp [pow_zero, hne]
  rw [aodCost_def, hsum]
  simp

/-- Diagonal-restored AoD cost including `k = i`:
`(1 - q u_t) * ∑ k, p_{ik}^{(τ₁)} * (1 - p_{kk}^{τ₂ - 1})`. -/
def repairedAoDCost {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q : ℝ)
    (s : AoDState X) (u : Bool) : ℝ :=
  (1 - q * actionCost u) * ∑ k : X, (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1))

lemma repairedAoDCost_def {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q : ℝ)
    (s : AoDState X) (u : Bool) :
    repairedAoDCost P q s u =
      (1 - q * actionCost u) * ∑ k : X, (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1)) :=
  (rfl)

theorem repairedAoDCost_eq {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (q : ℝ) (s : AoDState X) (u : Bool) :
    repairedAoDCost P q s u =
      (1 - q * actionCost u) * (1 - ∑ k : X, (P ^ s.1) s.2.2.1 k * (P k k) ^ (s.2.1.val - 1)) := by
  rw [repairedAoDCost_def]
  have hpow := isStochasticMatrix_pow hP s.1
  have hterm : (fun k : X ↦ (P ^ s.1) s.2.2.1 k * (1 - (P k k) ^ (s.2.1.val - 1))) =
      fun k : X ↦ (P ^ s.1) s.2.2.1 k - (P ^ s.1) s.2.2.1 k * (P k k) ^ (s.2.1.val - 1) := by
    ext k; ring
  rw [hterm, Finset.sum_sub_distrib, hpow.row_sum s.2.2.1]

@[simp, grind =]
theorem repairedAoDCost_tau1_zero {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (q : ℝ) (τ₂ : ℕ+) (i j : X) (u : Bool) :
    repairedAoDCost P q (0, τ₂, i, j) u =
      (1 - q * actionCost u) * (1 - (P i i) ^ (τ₂.val - 1)) := by
  have hsum : ∑ k : X, (P ^ 0) i k * (1 - (P k k) ^ (τ₂.val - 1)) = 1 - (P i i) ^ (τ₂.val - 1) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [pow_zero, hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [repairedAoDCost_def, hsum]

@[simp, grind =]
theorem repairedAoDCost_one_true {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (s : AoDState X) :
    repairedAoDCost P 1 s true = 0 := by
  simp [repairedAoDCost_def]

theorem repairedAoDCost_nonneg {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {q : ℝ} (hq₁ : q ≤ 1) (s : AoDState X) (u : Bool) :
    0 ≤ repairedAoDCost P q s u := by
  rw [repairedAoDCost_def]
  have hS := aodSum_nonneg hP s Finset.univ
  cases u with
  | false => simpa [actionCost_false] using hS
  | true =>
    simp only [actionCost_true, mul_one]
    exact mul_nonneg (sub_nonneg.mpr hq₁) hS

theorem repairedAoDCost_le_one {X : Type*} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {q : ℝ} (hq₀ : 0 ≤ q) (s : AoDState X)
    (u : Bool) :
    repairedAoDCost P q s u ≤ 1 := by
  rw [repairedAoDCost_def]
  have hS_nn := aodSum_nonneg hP s Finset.univ
  have hS_le := aodSum_le_one hP s Finset.univ
  cases u with
  | false => simpa [actionCost_false] using hS_le
  | true =>
    simp only [actionCost_true, mul_one]
    nlinarith

end AoDCost

/-! ### 4. Trajectory Averages and Lagrangian Relaxation (Eqs. (6)–(7)) -/

section TrajectoryAverages

/-- Relaxed per-stage Lagrangian cost `c^λ(S, u) = c(S, u) + λ u` (`main.tex:204`, Eq. (7)). -/
def lagrangianStageCost {S : Type*} (c : S → Bool → ℝ) (lam : ℝ) (s : S) (u : Bool) : ℝ :=
  c s u + lam * actionCost u

lemma lagrangianStageCost_def {S : Type*} (c : S → Bool → ℝ) (lam : ℝ) (s : S) (u : Bool) :
    lagrangianStageCost c lam s u = c s u + lam * actionCost u :=
  (rfl)

@[simp, grind =]
lemma lagrangianStageCost_apply {S : Type*} (c : S → Bool → ℝ) (lam : ℝ) (s : S) (u : Bool) :
    lagrangianStageCost c lam s u = c s u + lam * actionCost u :=
  (rfl)

/-- Concrete Lagrangian AoD per-stage cost `c^λ(S, u) = aodCost P q S u + λ u`. -/
def lagrangianAoDCost {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q lam : ℝ)
    (s : AoDState X) (u : Bool) : ℝ :=
  lagrangianStageCost (aodCost P q) lam s u

lemma lagrangianAoDCost_def {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (q lam : ℝ)
    (s : AoDState X) (u : Bool) :
    lagrangianAoDCost P q lam s u = aodCost P q s u + lam * actionCost u :=
  (rfl)

/-- Finite-horizon expected Cesàro average `(1 / T) * ∑_{t=0}^{T-1} E^π[f(S_t, u_t)]` under
`MDP.trajMeasure` (`main.tex:193-194, 210`). -/
def avgExpectedStageCost {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X)
    (f : AoDState X → Bool → ℝ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    ∫ ω, f (ω t).1 (ω t).2 ∂(MDP.trajMeasure (aodStepPMF P hP q hq₀ hq₁) π s₀)

lemma avgExpectedStageCost_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X)
    (f : AoDState X → Bool → ℝ) (T : ℕ) :
    avgExpectedStageCost P hP q hq₀ hq₁ π s₀ f T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, f (ω t).1 (ω t).2 ∂(MDP.trajMeasure (aodStepPMF P hP q hq₀ hq₁) π s₀) :=
  (rfl)

/-- Finite-horizon expected average AoD (`main.tex:193`). -/
def avgExpectedAoD {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (T : ℕ) : ℝ :=
  avgExpectedStageCost P hP q hq₀ hq₁ π s₀ (aodCost P q) T

lemma avgExpectedAoD_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (T : ℕ) :
    avgExpectedAoD P hP q hq₀ hq₁ π s₀ T =
      avgExpectedStageCost P hP q hq₀ hq₁ π s₀ (aodCost P q) T :=
  (rfl)

/-- Finite-horizon expected average sampling frequency (`main.tex:194`). -/
def avgExpectedUsage {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (T : ℕ) : ℝ :=
  avgExpectedStageCost P hP q hq₀ hq₁ π s₀ (fun _ u ↦ actionCost u) T

lemma avgExpectedUsage_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (T : ℕ) :
    avgExpectedUsage P hP q hq₀ hq₁ π s₀ T =
      avgExpectedStageCost P hP q hq₀ hq₁ π s₀ (fun _ u ↦ actionCost u) T :=
  (rfl)

/-- Finite-horizon expected average Lagrangian cost (`main.tex:210`). -/
def avgExpectedLagrangian {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (lam : ℝ) (T : ℕ) : ℝ :=
  avgExpectedStageCost P hP q hq₀ hq₁ π s₀ (lagrangianAoDCost P q lam) T

lemma avgExpectedLagrangian_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (lam : ℝ) (T : ℕ) :
    avgExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam T =
      avgExpectedStageCost P hP q hq₀ hq₁ π s₀ (lagrangianAoDCost P q lam) T :=
  (rfl)

theorem avgExpectedLagrangian_eq {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (lam : ℝ) (T : ℕ) :
    avgExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam T =
      avgExpectedAoD P hP q hq₀ hq₁ π s₀ T + lam * avgExpectedUsage P hP q hq₀ hq₁ π s₀ T := by
  let μ := MDP.trajMeasure (aodStepPMF P hP q hq₀ hq₁) π s₀
  have hmeas_aod (t : ℕ) :
      Integrable (fun ω : ℕ → AoDState X × Bool ↦ aodCost P q (ω t).1 (ω t).2) μ := by
    refine Integrable.of_bound
      ((measurable_of_countable (fun sa : AoDState X × Bool ↦ aodCost P q sa.1 sa.2)).comp
        (measurable_pi_apply t)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (aodCost_nonneg hP hq₁ _ _)]
    exact aodCost_le_one hP hq₀ _ _
  have hmeas_act (t : ℕ) :
      Integrable (fun ω : ℕ → AoDState X × Bool ↦ actionCost (ω t).2) μ := by
    refine Integrable.of_bound
      ((measurable_of_countable (fun sa : AoDState X × Bool ↦ actionCost sa.2)).comp
        (measurable_pi_apply t)).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (actionCost_nonneg _)]
    exact actionCost_le_one _
  simp only [avgExpectedLagrangian, avgExpectedAoD, avgExpectedUsage, avgExpectedStageCost_def,
    lagrangianAoDCost_def]
  have hint (t : ℕ) :
      ∫ ω, aodCost P q (ω t).1 (ω t).2 + lam * actionCost (ω t).2 ∂μ =
        (∫ ω, aodCost P q (ω t).1 (ω t).2 ∂μ) + lam * ∫ ω, actionCost (ω t).2 ∂μ := by
    rw [integral_add (hmeas_aod t) ((hmeas_act t).const_mul lam), integral_const_mul]
  rw [Finset.sum_congr rfl fun t _ ↦ hint t, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end TrajectoryAverages

end Papers.arxiv_2503_02285

end
end
