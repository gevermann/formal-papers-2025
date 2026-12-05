module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravani Boddepalli, Prathamesh Kothavale,
   "Comparative Analysis of Discrete and Continuous Action Spaces in Reservoir Management and
   Inventory Control Problems", arXiv:2511.02093 (v1), https://arxiv.org/abs/2511.02093v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02093.HybridMDP
public import Papers.arxiv_2511_02093.CaseCalculus

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symbolic Dynamic Programming Regression and Symbolic Value Iteration for HMDPs

This module formalizes the symbolic dynamic programming (SDP) regression operator and symbolic
value iteration (SVI) algorithms for factored hybrid Markov decision processes (HMDPs) over mixed
boolean and continuous state and action spaces. A `SymbolicHMDP` specifies boolean conditional
probability functions, deterministic piecewise continuous transitions, and extended-real rewards as
symbolic case statements (`CaseStmt`), interpreting into an analytical `FactoredHMDP` via
`SymbolicHMDP.toFactoredHMDP`. Symbolic regression transforms any continuation value case statement
into an exact state-action quality case statement via priming, discounted reward addition, Dirac
continuous integration, and Bernoulli boolean marginalization; combining regression with discrete
and bounded-interval quadratic continuous action maximization yields exact finite-horizon value
functions and optimal policies under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_02093.SymbolicHMDP`, `SymbolicHMDP.toFactoredHMDP`, and
  `SymbolicHMDP.IsSymbolicModel`: symbolic HMDP specification, analytical model extraction, and
  partition/stochasticity invariants.
* `Papers.arxiv_2511_02093.primeValue`, `addRewardValue`, `integrateContCoord`, `regressContStep`,
  `sumOutBoolCoord`, `regressCase`, and `regressCaseLateReward`: symbolic regression and exact
  `bellmanQ` soundness `evalCaseEReal_regressCase` (plus `evalCaseEReal_regressCaseLateReward` and
  `integral_coordTransMeasure_step`).
* `Papers.arxiv_2511_02093.casemaxActions`, `symbolicBackupDiscrete`, `symbolicVIDiscrete`,
  `symbolicGreedyPolicy`, and `symbolicVIDiscrete_early_convergence`: symbolic value iteration,
  `evalCaseEReal_symbolicVIDiscrete`, `policyReturn_symbolicGreedyPolicySeq_eq_valueIter`, and
  early-convergence stationarity.
* `Papers.arxiv_2511_02093.QuadBoxBranch`, `quadBoxToCaseStmt`, `symbolicContMaxQuad`, and
  `peelActionParam`: constructive quadratic/affine continuous action maximization
  (`evalCaseEReal_symbolicContMaxQuad`) and multivariate parameter reduction.
* `Papers.arxiv_2511_02093.symbolicBenchmarkHMDP` and `symbolicInventoryDAHMDP`: concrete
  continuous-action and discrete-action symbolic HMDP witnesses verified end-to-end.

## Source correspondence

* Symbolic value iteration and early convergence (`arXiv:2511.02093v1`, Section 3.2, Algorithm 1
  `\label{alg:vi}`, lines 788–832 and 1116–1147): `casemaxActions`, `symbolicBackupDiscrete`,
  `symbolicVIDiscrete`, `evalCaseEReal_symbolicVIDiscrete`, `symbolicGreedyPolicy`,
  `symbolicVIDiscrete_early_convergence`.
* Symbolic regression (`arXiv:2511.02093v1`, Section 3.2, Algorithm 2 `\label{alg:regress}`,
  Equation (7) `\label{eq:cond_sub}`, Steps 1–4, lines 836–986): `primeValue`, `addRewardValue`,
  `integrateContCoord`, `regressContStep`, `sumOutBoolCoord`, `regressCase`,
  `regressCaseLateReward`, `evalCaseEReal_regressCase`.
* Continuous action maximization and multivariate reduction (`arXiv:2511.02093v1`, Section 3.2,
  Algorithm 3 `\label{alg:contMax}` and Step 5, lines 989–1115): `QuadBoxBranch`,
  `symbolicContMaxQuad`, `evalCaseEReal_symbolicContMaxQuad`, `peelActionParam`,
  `iSup_evalCaseEReal_peelActionParam`.

## Formalization Notes

* **Boolean marginalization subscript in Algorithm 2 (`arXiv:2511.02093v1`, Section 3.2,
  Algorithm 2 `\label{alg:regress}` line 12, `ExactSDP-JAIR9.tex` line 858)**: Line 12 writes the
  `b'_i = 0` summand as `[Q ⊗ P(b'_i | \vec{b}, \vec{b}, \vec{x}, \vec{x}', a, \vec{y})]|_{b'_i=0}`
  with repeated unprimed `\vec{b}, \vec{b}`, whereas lines 975–976 write
  `\vec{b}, \vec{x}, \vec{b}', \vec{x}'`. Substituting `\vec{b}` in place of `\vec{b}'` inside `P`
  before setting `b'_i = 0` evaluates `P(b'_i = 1 | ...)` instead of `1 - P(b'_i = 1 | ...)` when
  `b_i = 1`, failing normalization (`literalBoolSum_counterexample`). `sumOutBoolCoord` implements
  the complementary Bernoulli weighting of lines 975–976.
-/

@[expose] public section
open scoped BigOperators
namespace Papers.arxiv_2511_02093
noncomputable section

/-! ### Symbolic Factored HMDP Carrier and Analytical Semantics -/

/-- Domain of next-boolean transition case statements `(s, b', y)` for action dimension `d`. -/
abbrev TransBoolDom (n m d : ℕ) : Type := HybridState n m × (Fin n → Bool) × (Fin d → ℝ)
theorem transBoolDom_def (n m d : ℕ) :
    TransBoolDom n m d = (HybridState n m × (Fin n → Bool) × (Fin d → ℝ)) := rfl

/-- Domain of full transition case statements `(s, s', y)` for action dimension `d`. -/
abbrev TransFullDom (n m d : ℕ) : Type := HybridState n m × HybridState n m × (Fin d → ℝ)
theorem transFullDom_def (n m d : ℕ) :
    TransFullDom n m d = (HybridState n m × HybridState n m × (Fin d → ℝ)) := rfl

/-- Pure symbolic data specification of a factored hybrid Markov decision process with `n` boolean
state variables, `m` continuous state variables, and `p` parameterized action templates,
representing all conditional probability functions, continuous transition equations, and
extended-real rewards as symbolic case statements. -/
@[ext]
structure SymbolicHMDP (n m p : ℕ) where
  /-- Dimension of the continuous action parameter vector for each action template `k`. -/
  paramDim : Fin p → ℕ
  /-- Symbolic case statement for the Bernoulli probability `P(b'_i = true | s, a_k(y))`. -/
  boolCPFCase : ∀ (_ : Fin n) (k : Fin p), CaseStmt (HybridState n m × (Fin (paramDim k) → ℝ)) ℝ
  /-- Symbolic case statement for the deterministic continuous transition `x'_j = g_j(s, b', y)`. -/
  contTransCase : ∀ (_ : Fin m) (k : Fin p), CaseStmt (TransBoolDom n m (paramDim k)) ℝ
  /-- Symbolic case statement for the immediate extended-real reward `R(s, s', a_k(y))`. -/
  rewardCase : ∀ k : Fin p, CaseStmt (TransFullDom n m (paramDim k)) EReal
  /-- Stage discount factor `γ`. -/
  discount : ℝ

namespace SymbolicHMDP

variable {n m p : ℕ}

/-- Extracts the underlying analytical `FactoredHMDP` by evaluating all symbolic case statements. -/
def toFactoredHMDP (S : SymbolicHMDP n m p) : FactoredHMDP n m p where
  paramDim := S.paramDim
  boolCPF i s u := evalCaseTotal (S.boolCPFCase i u.1) 0 (s, u.2)
  contTrans s b' u j := evalCaseTotal (S.contTransCase j u.1) 0 (s, b', u.2)
  reward s s' u := evalCaseEReal (S.rewardCase u.1) (s, s', u.2)
  discount := S.discount
theorem toFactoredHMDP_def (S : SymbolicHMDP n m p) :
    S.toFactoredHMDP =
      { paramDim := S.paramDim
        boolCPF := fun i s u ↦ evalCaseTotal (S.boolCPFCase i u.1) 0 (s, u.2)
        contTrans := fun s b' u j ↦ evalCaseTotal (S.contTransCase j u.1) 0 (s, b', u.2)
        reward := fun s s' u ↦ evalCaseEReal (S.rewardCase u.1) (s, s', u.2)
        discount := S.discount } := rfl
@[simp, grind =] theorem toFactoredHMDP_paramDim (S : SymbolicHMDP n m p) :
    S.toFactoredHMDP.paramDim = S.paramDim := rfl
@[simp, grind =] theorem toFactoredHMDP_boolCPF (S : SymbolicHMDP n m p) (i : Fin n)
    (s : HybridState n m) (k : Fin p) (y : Fin (S.paramDim k) → ℝ) :
    S.toFactoredHMDP.boolCPF i s ⟨k, y⟩ = evalCaseTotal (S.boolCPFCase i k) 0 (s, y) := rfl
@[simp, grind =] theorem toFactoredHMDP_contTrans (S : SymbolicHMDP n m p) (s : HybridState n m)
    (b' : Fin n → Bool) (k : Fin p) (y : Fin (S.paramDim k) → ℝ) (j : Fin m) :
    S.toFactoredHMDP.contTrans s b' ⟨k, y⟩ j = evalCaseTotal (S.contTransCase j k) 0 (s, b', y) :=
  rfl
@[simp, grind =] theorem toFactoredHMDP_reward (S : SymbolicHMDP n m p) (s s' : HybridState n m)
    (k : Fin p) (y : Fin (S.paramDim k) → ℝ) :
    S.toFactoredHMDP.reward s s' ⟨k, y⟩ = evalCaseEReal (S.rewardCase k) (s, s', y) := rfl
@[simp, grind =] theorem toFactoredHMDP_discount (S : SymbolicHMDP n m p) :
    S.toFactoredHMDP.discount = S.discount := rfl

/-- Well-formedness predicate for a `SymbolicHMDP`: the induced `FactoredHMDP` is stochastic and
all boolean CPF, continuous transition, and reward case statements form mutually exclusive and
exhaustive partitions of their domains. -/
def IsSymbolicModel (S : SymbolicHMDP n m p) : Prop :=
  S.toFactoredHMDP.IsStochasticHMDP ∧
    (∀ (i : Fin n) (k : Fin p),
      IsMutuallyExclusive (S.boolCPFCase i k) ∧ IsExhaustive (S.boolCPFCase i k)) ∧
    (∀ (j : Fin m) (k : Fin p),
      IsMutuallyExclusive (S.contTransCase j k) ∧ IsExhaustive (S.contTransCase j k)) ∧
    (∀ k : Fin p, IsMutuallyExclusive (S.rewardCase k) ∧ IsExhaustive (S.rewardCase k))
theorem isSymbolicModel_def (S : SymbolicHMDP n m p) :
    S.IsSymbolicModel ↔
      S.toFactoredHMDP.IsStochasticHMDP ∧
        (∀ (i : Fin n) (k : Fin p),
          IsMutuallyExclusive (S.boolCPFCase i k) ∧ IsExhaustive (S.boolCPFCase i k)) ∧
        (∀ (j : Fin m) (k : Fin p),
          IsMutuallyExclusive (S.contTransCase j k) ∧ IsExhaustive (S.contTransCase j k)) ∧
        (∀ k : Fin p, IsMutuallyExclusive (S.rewardCase k) ∧ IsExhaustive (S.rewardCase k)) :=
  Iff.rfl
@[simp] theorem isSymbolicModel_iff (S : SymbolicHMDP n m p) :
    S.IsSymbolicModel ↔
      S.toFactoredHMDP.IsStochasticHMDP ∧
        (∀ (i : Fin n) (k : Fin p),
          IsMutuallyExclusive (S.boolCPFCase i k) ∧ IsExhaustive (S.boolCPFCase i k)) ∧
        (∀ (j : Fin m) (k : Fin p),
          IsMutuallyExclusive (S.contTransCase j k) ∧ IsExhaustive (S.contTransCase j k)) ∧
        (∀ k : Fin p, IsMutuallyExclusive (S.rewardCase k) ∧ IsExhaustive (S.rewardCase k)) :=
  Iff.rfl

namespace IsSymbolicModel
theorem isStochasticHMDP {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel) :
    S.toFactoredHMDP.IsStochasticHMDP := hS.1
theorem boolCPF_mutuallyExclusive {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (i : Fin n) (k : Fin p) : IsMutuallyExclusive (S.boolCPFCase i k) := (hS.2.1 i k).1
theorem boolCPF_exhaustive {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (i : Fin n) (k : Fin p) : IsExhaustive (S.boolCPFCase i k) := (hS.2.1 i k).2
theorem contTrans_mutuallyExclusive {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (j : Fin m) (k : Fin p) : IsMutuallyExclusive (S.contTransCase j k) := (hS.2.2.1 j k).1
theorem contTrans_exhaustive {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (j : Fin m) (k : Fin p) : IsExhaustive (S.contTransCase j k) := (hS.2.2.1 j k).2
theorem reward_mutuallyExclusive {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (k : Fin p) : IsMutuallyExclusive (S.rewardCase k) := (hS.2.2.2 k).1
theorem reward_exhaustive {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (k : Fin p) : IsExhaustive (S.rewardCase k) := (hS.2.2.2 k).2
end IsSymbolicModel

end SymbolicHMDP

/-! ### Step 1 and Step 2 of Symbolic Regression: Priming and Discounted Reward Addition -/

/-- Symbolic priming operator mapping a state value case statement `V(b, x)` to `V(b', x')` over
the full transition domain `(s, s', y)`, completed with `⊥` so total exhaustiveness holds even when
`V` is partial and the discount factor is `0`. -/
def primeValue {n m d : ℕ} (V : CaseStmt (HybridState n m) EReal) :
    CaseStmt (TransFullDom n m d) EReal :=
  caseSubst (fun z ↦ z.2.1) (completeWithBot V)
theorem primeValue_def {n m d : ℕ} (V : CaseStmt (HybridState n m) EReal) :
    primeValue (d := d) V = caseSubst (fun z ↦ z.2.1) (completeWithBot V) := rfl
@[simp] theorem evalCaseEReal_primeValue {n m d : ℕ} (V : CaseStmt (HybridState n m) EReal)
    (s s' : HybridState n m) (y : Fin d → ℝ) :
    evalCaseEReal (primeValue V) (s, s', y) = evalCaseEReal V s' := by
  rw [primeValue_def, evalCaseEReal_caseSubst, evalCaseEReal_completeWithBot]
theorem isMutuallyExclusive_primeValue {n m d : ℕ} {V : CaseStmt (HybridState n m) EReal}
    (hV : IsMutuallyExclusive V) : IsMutuallyExclusive (primeValue (d := d) V) :=
  isMutuallyExclusive_caseSubst _ (isMutuallyExclusive_completeWithBot hV)
theorem isExhaustive_primeValue {n m d : ℕ} (V : CaseStmt (HybridState n m) EReal) :
    IsExhaustive (primeValue (d := d) V) :=
  isExhaustive_caseSubst _ (isExhaustive_completeWithBot V)

/-- Symbolic discounted reward addition `R(s, s', a_k(y)) ⊕ (γ · Prime(V))`. -/
def addRewardValue {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (V : CaseStmt (HybridState n m) EReal) : CaseStmt (TransFullDom n m (S.paramDim k)) EReal :=
  caseAddEReal (S.rewardCase k) (caseScaleEReal S.discount (primeValue V))
theorem addRewardValue_def {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (V : CaseStmt (HybridState n m) EReal) :
    addRewardValue S k V =
      caseAddEReal (S.rewardCase k) (caseScaleEReal S.discount (primeValue V)) := rfl
@[simp] theorem evalCaseEReal_addRewardValue {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (V : CaseStmt (HybridState n m) EReal) (s s' : HybridState n m)
    (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (addRewardValue S k V) (s, s', y) =
      S.toFactoredHMDP.reward s s' ⟨k, y⟩ + (S.discount : EReal) * evalCaseEReal V s' := by
  rw [addRewardValue_def, evalCaseEReal_caseAddEReal,
    evalCaseEReal_caseScaleEReal_of_isExhaustive S.discount (isExhaustive_primeValue V),
    evalCaseEReal_primeValue, SymbolicHMDP.toFactoredHMDP_reward]
theorem isMutuallyExclusive_addRewardValue {n m p : ℕ} {S : SymbolicHMDP n m p} {k : Fin p}
    {V : CaseStmt (HybridState n m) EReal} (hR : IsMutuallyExclusive (S.rewardCase k))
    (hV : IsMutuallyExclusive V) : IsMutuallyExclusive (addRewardValue S k V) :=
  isMutuallyExclusive_caseAddEReal hR
    (isMutuallyExclusive_caseScaleEReal S.discount (isMutuallyExclusive_primeValue hV))
theorem isExhaustive_addRewardValue {n m p : ℕ} {S : SymbolicHMDP n m p} {k : Fin p}
    (V : CaseStmt (HybridState n m) EReal) (hR : IsExhaustive (S.rewardCase k)) :
    IsExhaustive (addRewardValue S k V) :=
  isExhaustive_caseAddEReal hR
    (isExhaustive_caseScaleEReal S.discount (isExhaustive_primeValue V))

/-! ### Step 3 of Symbolic Regression: Coordinatewise Dirac Continuous Integration -/

private theorem evalCaseOpt_eq_some_evalCaseTotal_of_isExhaustive {α β : Type*}
    {f : CaseStmt α β} (hf : IsExhaustive f) (d : β) (s : α) :
    evalCaseOpt f s = some (evalCaseTotal f d s) := by
  have hsome := (isSome_evalCaseOpt_iff f s).mpr (hf s)
  rw [evalCaseTotal_def]
  cases ho : evalCaseOpt f s with | none => simp [ho] at hsome | some _ => rfl

/-- Symbolic Dirac marginal integration eliminating the `j`-th next continuous variable `x'_j` via
conditional substitution along `S.contTransCase j k`. -/
def integrateContCoord {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p) (j : Fin m)
    (Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal) :
    CaseStmt (TransFullDom n m (S.paramDim k)) EReal :=
  diracCondSubst
    (caseSubst (fun z : TransFullDom n m (S.paramDim k) ↦ (z.1, z.2.1.1, z.2.2))
      (S.contTransCase j k))
    (caseSubst (fun zv : TransFullDom n m (S.paramDim k) × ℝ ↦
      (zv.1.1, (zv.1.2.1.1, Function.update zv.1.2.1.2 j zv.2), zv.1.2.2)) Q)
theorem integrateContCoord_def {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p) (j : Fin m)
    (Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal) :
    integrateContCoord S k j Q =
      diracCondSubst
        (caseSubst (fun z : TransFullDom n m (S.paramDim k) ↦ (z.1, z.2.1.1, z.2.2))
          (S.contTransCase j k))
        (caseSubst (fun zv : TransFullDom n m (S.paramDim k) × ℝ ↦
          (zv.1.1, (zv.1.2.1.1, Function.update zv.1.2.1.2 j zv.2), zv.1.2.2)) Q) := rfl
/-- Evaluation of `integrateContCoord` substitutes the `j`-th continuous transition coordinate. -/
theorem evalCaseEReal_integrateContCoord {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (j : Fin m)
    (Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal)
    (s : HybridState n m) (b' : Fin n → Bool) (x' : Fin m → ℝ) (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (integrateContCoord S k j Q) (s, (b', x'), y) =
      evalCaseEReal Q
        (s, (b', Function.update x' j (S.toFactoredHMDP.contTrans s b' ⟨k, y⟩ j)), y) := by
  have hple_me : IsMutuallyExclusive
      (caseSubst (fun z : TransFullDom n m (S.paramDim k) ↦ (z.1, z.2.1.1, z.2.2))
        (S.contTransCase j k)) :=
    isMutuallyExclusive_caseSubst _ (hS.contTrans_mutuallyExclusive j k)
  rw [integrateContCoord_def, evalCaseEReal_diracCondSubst hple_me, evalCaseOpt_caseSubst,
    evalCaseOpt_eq_some_evalCaseTotal_of_isExhaustive (hS.contTrans_exhaustive j k) 0 (s, b', y)]
  simp only [evalCaseEReal_caseSubst, SymbolicHMDP.toFactoredHMDP_contTrans]

/-- Bochner Dirac integral bridge for one continuous integration coordinate step when `Q` evaluates
to coerced real values `q`. -/
theorem integral_coordTransMeasure_step {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (j : Fin m)
    (Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal)
    (q : TransFullDom n m (S.paramDim k) → ℝ) (hq : ∀ z, evalCaseEReal Q z = (q z : EReal))
    (s : HybridState n m) (b' : Fin n → Bool) (x' : Fin m → ℝ)
    (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (integrateContCoord S k j Q) (s, (b', x'), y) =
      ((∫ val, q (s, (b', Function.update x' j val), y)
          ∂(S.toFactoredHMDP.coordTransMeasure s b' ⟨k, y⟩ j) : ℝ) : EReal) := by
  rw [evalCaseEReal_integrateContCoord hS, integral_coordTransMeasure, hq]

theorem isMutuallyExclusive_integrateContCoord {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (j : Fin m)
    {Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal} (hQ : IsMutuallyExclusive Q) :
    IsMutuallyExclusive (integrateContCoord S k j Q) :=
  isMutuallyExclusive_diracCondSubst
    (isMutuallyExclusive_caseSubst _ (hS.contTrans_mutuallyExclusive j k))
    (isMutuallyExclusive_caseSubst _ hQ)
theorem isExhaustive_integrateContCoord {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (j : Fin m)
    {Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal} (hQ : IsExhaustive Q) :
    IsExhaustive (integrateContCoord S k j Q) :=
  isExhaustive_diracCondSubst
    (isExhaustive_caseSubst _ (hS.contTrans_exhaustive j k))
    (isExhaustive_caseSubst _ hQ)

private def partialContVec {m : ℕ} (x₀ g : Fin m → ℝ) (r : ℕ) : Fin m → ℝ :=
  fun i ↦ if i.1 < r then g i else x₀ i
private theorem partialContVec_zero {m : ℕ} (x₀ g : Fin m → ℝ) : partialContVec x₀ g 0 = x₀ := by
  funext i; simp [partialContVec]
private theorem partialContVec_update_succ {m : ℕ} (x₀ g : Fin m → ℝ) (r : ℕ) (hr : r < m) :
    partialContVec (Function.update x₀ ⟨r, hr⟩ (g ⟨r, hr⟩)) g r =
      partialContVec x₀ g (r + 1) := by
  funext i; simp only [partialContVec]
  by_cases hlt : i.1 < r
  · simp [hlt, Nat.lt_succ_of_lt hlt]
  · by_cases heq : i.1 = r
    · have hi : i = ⟨r, hr⟩ := Fin.ext heq
      subst hi; simp
    · have hlt' : ¬(i.1 < r + 1) := by omega
      have hne : i ≠ ⟨r, hr⟩ := fun h ↦ heq (congrArg Fin.val h)
      simp [hlt, hlt', Function.update_of_ne hne]
private theorem partialContVec_full {m : ℕ} (x₀ g : Fin m → ℝ) : partialContVec x₀ g m = g := by
  funext i; simp [partialContVec, i.2]

/-- Iteratively integrates out the first `r` continuous coordinates `x'_0, …, x'_{r-1}`. -/
def integrateContAux {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p) :
    ∀ (r : ℕ), r ≤ m → CaseStmt (TransFullDom n m (S.paramDim k)) EReal →
      CaseStmt (TransFullDom n m (S.paramDim k)) EReal
  | 0, _, Q => Q
  | r + 1, hr, Q =>
    integrateContCoord S k ⟨r, Nat.lt_of_succ_le hr⟩
      (integrateContAux S k r (Nat.le_of_succ_le hr) Q)
@[simp] theorem integrateContAux_zero {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p) (hm : 0 ≤ m)
    (Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal) :
    integrateContAux S k 0 hm Q = Q := rfl
@[simp] theorem integrateContAux_succ {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (r : ℕ) (hr : r + 1 ≤ m) (Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal) :
    integrateContAux S k (r + 1) hr Q =
      integrateContCoord S k ⟨r, Nat.lt_of_succ_le hr⟩
        (integrateContAux S k r (Nat.le_of_succ_le hr) Q) := rfl
private theorem evalCaseEReal_integrateContAux {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (r : ℕ) (hr : r ≤ m)
    (Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal)
    (s : HybridState n m) (b' : Fin n → Bool) (x' : Fin m → ℝ) (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (integrateContAux S k r hr Q) (s, (b', x'), y) =
      evalCaseEReal Q
        (s, (b', partialContVec x' (S.toFactoredHMDP.contTrans s b' ⟨k, y⟩) r), y) := by
  induction r generalizing x' with
  | zero => simp [partialContVec_zero]
  | succ r ih =>
    rw [integrateContAux_succ, evalCaseEReal_integrateContCoord hS,
      ih (Nat.le_of_succ_le hr), partialContVec_update_succ]
private theorem isMutuallyExclusive_integrateContAux {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (r : ℕ) (hr : r ≤ m)
    {Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal} (hQ : IsMutuallyExclusive Q) :
    IsMutuallyExclusive (integrateContAux S k r hr Q) := by
  induction r with
  | zero => exact hQ
  | succ r ih => exact isMutuallyExclusive_integrateContCoord hS k _ (ih (Nat.le_of_succ_le hr))
private theorem isExhaustive_integrateContAux {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (r : ℕ) (hr : r ≤ m)
    {Q : CaseStmt (TransFullDom n m (S.paramDim k)) EReal} (hQ : IsExhaustive Q) :
    IsExhaustive (integrateContAux S k r hr Q) := by
  induction r with
  | zero => exact hQ
  | succ r ih => exact isExhaustive_integrateContCoord hS k _ (ih (Nat.le_of_succ_le hr))

/-- Partial symbolic regression after priming, adding immediate reward, and integrating out all `m`
continuous next-state variables `x'`, producing a case statement over `(s, b', y)`. -/
def regressContStep {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (V : CaseStmt (HybridState n m) EReal) : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal :=
  caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, (w.2.1, fun _ ↦ 0), w.2.2))
    (integrateContAux S k m le_rfl (addRewardValue S k V))
theorem regressContStep_def {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (V : CaseStmt (HybridState n m) EReal) :
    regressContStep S k V =
      caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, (w.2.1, fun _ ↦ 0), w.2.2))
        (integrateContAux S k m le_rfl (addRewardValue S k V)) := rfl
/-- Evaluation of `regressContStep` substitutes the full continuous transition vector `x'`. -/
theorem evalCaseEReal_regressContStep {n m p : ℕ} {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (k : Fin p) (V : CaseStmt (HybridState n m) EReal) (s : HybridState n m) (b' : Fin n → Bool)
    (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (regressContStep S k V) (s, b', y) =
      S.toFactoredHMDP.reward s (b', S.toFactoredHMDP.contTrans s b' ⟨k, y⟩) ⟨k, y⟩ +
        (S.discount : EReal) * evalCaseEReal V (b', S.toFactoredHMDP.contTrans s b' ⟨k, y⟩) := by
  rw [regressContStep_def, evalCaseEReal_caseSubst, evalCaseEReal_integrateContAux hS,
    partialContVec_full, evalCaseEReal_addRewardValue]
theorem isMutuallyExclusive_regressContStep {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) {V : CaseStmt (HybridState n m) EReal}
    (hV : IsMutuallyExclusive V) : IsMutuallyExclusive (regressContStep S k V) :=
  isMutuallyExclusive_caseSubst _ (isMutuallyExclusive_integrateContAux hS k m le_rfl
    (isMutuallyExclusive_addRewardValue (hS.reward_mutuallyExclusive k) hV))
theorem isExhaustive_regressContStep {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (V : CaseStmt (HybridState n m) EReal) :
    IsExhaustive (regressContStep S k V) :=
  isExhaustive_caseSubst _ (isExhaustive_integrateContAux hS k m le_rfl
    (isExhaustive_addRewardValue V (hS.reward_exhaustive k)))

/-! ### Step 4 of Symbolic Regression: Discrete Boolean Marginalization and `bellmanQ` Soundness -/

private theorem evalCaseEReal_liftRealCase_of_isExhaustive {α : Type*} {f : CaseStmt α ℝ}
    (hf : IsExhaustive f) (d : ℝ) (s : α) :
    evalCaseEReal (liftRealCase f) s = ((evalCaseTotal f d s : ℝ) : EReal) := by
  have ho := evalCaseOpt_eq_some_evalCaseTotal_of_isExhaustive hf d s
  rw [evalCaseEReal_liftRealCase, evalCaseReal_def, ho]

/-- Symbolic lifted Bernoulli probability factor `P(b'_i = true | s, a_k(y))` over `(s, b', y)`. -/
def cpfTrueCase {n m p : ℕ} (S : SymbolicHMDP n m p) (i : Fin n) (k : Fin p) :
    CaseStmt (TransBoolDom n m (S.paramDim k)) EReal :=
  liftRealCase
    (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, w.2.2)) (S.boolCPFCase i k))
theorem cpfTrueCase_def {n m p : ℕ} (S : SymbolicHMDP n m p) (i : Fin n) (k : Fin p) :
    cpfTrueCase S i k = liftRealCase
      (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, w.2.2)) (S.boolCPFCase i k)) :=
  rfl

/-- Symbolic lifted complementary Bernoulli probability factor `1 - P(b'_i = true | s, a_k(y))`. -/
def cpfFalseCase {n m p : ℕ} (S : SymbolicHMDP n m p) (i : Fin n) (k : Fin p) :
    CaseStmt (TransBoolDom n m (S.paramDim k)) EReal :=
  liftRealCase (caseSub [⟨fun _ ↦ true, fun _ ↦ 1⟩]
    (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, w.2.2)) (S.boolCPFCase i k)))
theorem cpfFalseCase_def {n m p : ℕ} (S : SymbolicHMDP n m p) (i : Fin n) (k : Fin p) :
    cpfFalseCase S i k = liftRealCase (caseSub [⟨fun _ ↦ true, fun _ ↦ 1⟩]
      (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, w.2.2)) (S.boolCPFCase i k))) :=
  rfl
/-- Evaluation of `cpfTrueCase` equals `(S.toFactoredHMDP.boolCPF i s ⟨k, y⟩ : EReal)`. -/
theorem evalCaseEReal_cpfTrueCase {n m p : ℕ} {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (i : Fin n) (k : Fin p) (s : HybridState n m) (b' : Fin n → Bool) (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (cpfTrueCase S i k) (s, b', y) =
      (S.toFactoredHMDP.boolCPF i s ⟨k, y⟩ : EReal) := by
  rw [cpfTrueCase_def, evalCaseEReal_liftRealCase_of_isExhaustive
    (isExhaustive_caseSubst _ (hS.boolCPF_exhaustive i k)) 0, evalCaseTotal_caseSubst]; rfl
/-- `cpfFalseCase` evaluates to `((1 - S.toFactoredHMDP.boolCPF i s ⟨k, y⟩ : ℝ) : EReal)`. -/
theorem evalCaseEReal_cpfFalseCase {n m p : ℕ} {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (i : Fin n) (k : Fin p) (s : HybridState n m) (b' : Fin n → Bool) (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (cpfFalseCase S i k) (s, b', y) =
      ((1 - S.toFactoredHMDP.boolCPF i s ⟨k, y⟩ : ℝ) : EReal) := by
  have hone_ex : IsExhaustive
      ([⟨fun _ ↦ true, fun _ ↦ (1 : ℝ)⟩] : CaseStmt (TransBoolDom n m (S.paramDim k)) ℝ) :=
    fun _ ↦ ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  have hsub_ex : IsExhaustive (caseSub [⟨fun _ ↦ true, fun _ ↦ 1⟩]
      (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, w.2.2)) (S.boolCPFCase i k))) :=
    isExhaustive_caseSub hone_ex (isExhaustive_caseSubst _ (hS.boolCPF_exhaustive i k))
  have hcpf := evalCaseOpt_eq_some_evalCaseTotal_of_isExhaustive
    (hS.boolCPF_exhaustive i k) 0 (s, y)
  rw [cpfFalseCase_def, evalCaseEReal_liftRealCase_of_isExhaustive hsub_ex 0, evalCaseTotal_def,
    evalCaseOpt_caseSub, evalCaseOpt_cons, evalCaseOpt_caseSubst, hcpf]; rfl
private theorem isMutuallyExclusive_cpfTrueCase {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (i : Fin n) (k : Fin p) :
    IsMutuallyExclusive (cpfTrueCase S i k) :=
  isMutuallyExclusive_liftRealCase (isMutuallyExclusive_caseSubst _
    (hS.boolCPF_mutuallyExclusive i k))
private theorem isExhaustive_cpfTrueCase {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (i : Fin n) (k : Fin p) : IsExhaustive (cpfTrueCase S i k) :=
  isExhaustive_liftRealCase (isExhaustive_caseSubst _ (hS.boolCPF_exhaustive i k))
private theorem isMutuallyExclusive_cpfFalseCase {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (i : Fin n) (k : Fin p) :
    IsMutuallyExclusive (cpfFalseCase S i k) :=
  isMutuallyExclusive_liftRealCase (isMutuallyExclusive_caseSub (isMutuallyExclusive_singleton _)
    (isMutuallyExclusive_caseSubst _ (hS.boolCPF_mutuallyExclusive i k)))
private theorem isExhaustive_cpfFalseCase {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (i : Fin n) (k : Fin p) : IsExhaustive (cpfFalseCase S i k) :=
  isExhaustive_liftRealCase (isExhaustive_caseSub (fun _ ↦ ⟨_, List.mem_singleton.mpr rfl, rfl⟩)
    (isExhaustive_caseSubst _ (hS.boolCPF_exhaustive i k)))

/-- Symbolic marginalization of the `i`-th next boolean variable `b'_i` via
`[Q ⊗ P(b'_i = true)]|_{b'_i := true} ⊕ [Q ⊗ (1 - P(b'_i = true))]|_{b'_i := false}`. -/
def sumOutBoolCoord {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p) (i : Fin n)
    (Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal) :
    CaseStmt (TransBoolDom n m (S.paramDim k)) EReal :=
  caseAddEReal
    (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
        (w.1, Function.update w.2.1 i true, w.2.2))
      (caseMulEReal (cpfTrueCase S i k) Q))
    (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
        (w.1, Function.update w.2.1 i false, w.2.2))
      (caseMulEReal (cpfFalseCase S i k) Q))
theorem sumOutBoolCoord_def {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p) (i : Fin n)
    (Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal) :
    sumOutBoolCoord S k i Q =
      caseAddEReal
        (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
            (w.1, Function.update w.2.1 i true, w.2.2))
          (caseMulEReal (cpfTrueCase S i k) Q))
        (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
            (w.1, Function.update w.2.1 i false, w.2.2))
          (caseMulEReal (cpfFalseCase S i k) Q)) := rfl
/-- Evaluation of `sumOutBoolCoord` expands into the two Bernoulli outcome branches for `b'_i`. -/
theorem evalCaseEReal_sumOutBoolCoord {n m p : ℕ} {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (k : Fin p) (i : Fin n) {Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal}
    (hQ : IsExhaustive Q) (s : HybridState n m) (b' : Fin n → Bool) (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (sumOutBoolCoord S k i Q) (s, b', y) =
      (S.toFactoredHMDP.boolCPF i s ⟨k, y⟩ : EReal) *
          evalCaseEReal Q (s, Function.update b' i true, y) +
        ((1 - S.toFactoredHMDP.boolCPF i s ⟨k, y⟩ : ℝ) : EReal) *
          evalCaseEReal Q (s, Function.update b' i false, y) := by
  rw [sumOutBoolCoord_def, evalCaseEReal_caseAddEReal, evalCaseEReal_caseSubst,
    evalCaseEReal_caseSubst,
    evalCaseEReal_caseMulEReal_of_isExhaustive (isExhaustive_cpfTrueCase hS i k) hQ,
    evalCaseEReal_caseMulEReal_of_isExhaustive (isExhaustive_cpfFalseCase hS i k) hQ,
    evalCaseEReal_cpfTrueCase hS, evalCaseEReal_cpfFalseCase hS]
theorem isMutuallyExclusive_sumOutBoolCoord {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (i : Fin n)
    {Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal} (hQ : IsMutuallyExclusive Q) :
    IsMutuallyExclusive (sumOutBoolCoord S k i Q) :=
  isMutuallyExclusive_caseAddEReal
    (isMutuallyExclusive_caseSubst _
      (isMutuallyExclusive_caseMulEReal (isMutuallyExclusive_cpfTrueCase hS i k) hQ))
    (isMutuallyExclusive_caseSubst _
      (isMutuallyExclusive_caseMulEReal (isMutuallyExclusive_cpfFalseCase hS i k) hQ))
theorem isExhaustive_sumOutBoolCoord {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (i : Fin n)
    {Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal} (hQ : IsExhaustive Q) :
    IsExhaustive (sumOutBoolCoord S k i Q) :=
  isExhaustive_caseAddEReal
    (isExhaustive_caseSubst _
      (isExhaustive_caseMulEReal (isExhaustive_cpfTrueCase hS i k) hQ))
    (isExhaustive_caseSubst _
      (isExhaustive_caseMulEReal (isExhaustive_cpfFalseCase hS i k) hQ))

private theorem coe_mul_coe_mul_ereal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : EReal) :
    (a : EReal) * ((b : EReal) * z) = ((a * b : ℝ) : EReal) * z := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · cases z with
      | bot =>
        rw [EReal.coe_mul_bot_of_pos hb', EReal.coe_mul_bot_of_pos ha',
          EReal.coe_mul_bot_of_pos (mul_pos ha' hb')]
      | coe _ => norm_cast; ring
      | top =>
        rw [EReal.coe_mul_top_of_pos hb', EReal.coe_mul_top_of_pos ha',
          EReal.coe_mul_top_of_pos (mul_pos ha' hb')]
private theorem coe_mul_finset_sum_ereal {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (f : ι → EReal) : (c : EReal) * ∑ x ∈ s, f x = ∑ x ∈ s, (c : EReal) * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc) (EReal.coe_ne_top c), ih]
private def boolSnocEquiv (r : ℕ) : (Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool) where
  toFun p := Fin.snoc p.2 p.1
  invFun γ := (γ (Fin.last r), Fin.init γ)
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
  right_inv γ := Fin.snoc_init_self γ
private def partialBoolMerge {n : ℕ} (b₀ : Fin n → Bool) (r : ℕ) (β : Fin r → Bool) :
    Fin n → Bool := fun i ↦ if hi : i.1 < r then β ⟨i.1, hi⟩ else b₀ i
private theorem partialBoolMerge_zero {n : ℕ} (b₀ : Fin n → Bool) (β : Fin 0 → Bool) :
    partialBoolMerge b₀ 0 β = b₀ := by funext i; simp [partialBoolMerge]
private theorem partialBoolMerge_update_snoc {n : ℕ} (b₀ : Fin n → Bool) (r : ℕ) (hr : r < n)
    (bit : Bool) (β : Fin r → Bool) :
    partialBoolMerge (Function.update b₀ ⟨r, hr⟩ bit) r β =
      partialBoolMerge b₀ (r + 1) (Fin.snoc β bit) := by
  funext i; simp only [partialBoolMerge]
  by_cases hlt : i.1 < r
  · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceDIte]
    change β ⟨i.1, hlt⟩ = Fin.snoc (α := fun _ ↦ Bool) β bit (Fin.castSucc ⟨i.1, hlt⟩)
    rw [Fin.snoc_castSucc]
  · simp only [hlt, ↓reduceDIte]
    by_cases hlt' : i.1 < r + 1
    · simp only [hlt', ↓reduceDIte]
      have heq : i.1 = r := by omega
      have hi : i = ⟨r, hr⟩ := Fin.ext heq
      subst hi
      change Function.update b₀ ⟨r, hr⟩ bit ⟨r, hr⟩ =
        Fin.snoc (α := fun _ ↦ Bool) β bit (Fin.last r)
      rw [Function.update_self, Fin.snoc_last]
    · simp only [hlt', ↓reduceDIte]
      have hne : i ≠ ⟨r, hr⟩ := fun h ↦ hlt' (h ▸ Nat.lt_succ_self r)
      exact Function.update_of_ne hne bit b₀
private theorem partialBoolMerge_full {n : ℕ} (b₀ b' : Fin n → Bool) :
    partialBoolMerge b₀ n b' = b' := by funext i; simp [partialBoolMerge, i.2]
private def partialBoolProb {n m p : ℕ} (M : FactoredHMDP n m p) (s : HybridState n m)
    (u : ActionChoice p M.paramDim) (r : ℕ) (hr : r ≤ n) (β : Fin r → Bool) : ℝ :=
  ∏ j : Fin r,
    if β j then M.boolCPF ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ s u
    else 1 - M.boolCPF ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ s u
private theorem partialBoolProb_nonneg {n m p : ℕ} {M : FactoredHMDP n m p}
    (hM : M.IsStochasticHMDP) (s : HybridState n m) (u : ActionChoice p M.paramDim)
    (r : ℕ) (hr : r ≤ n) (β : Fin r → Bool) : 0 ≤ partialBoolProb M s u r hr β := by
  refine Finset.prod_nonneg fun j _ ↦ ?_
  split_ifs
  · exact hM.boolCPF_nonneg _ s u
  · exact hM.one_sub_boolCPF_nonneg _ s u
private theorem partialBoolProb_snoc {n m p : ℕ} (M : FactoredHMDP n m p) (s : HybridState n m)
    (u : ActionChoice p M.paramDim) (r : ℕ) (hr : r + 1 ≤ n) (bit : Bool) (β : Fin r → Bool) :
    partialBoolProb M s u (r + 1) hr (Fin.snoc β bit) =
      (if bit then M.boolCPF ⟨r, Nat.lt_of_succ_le hr⟩ s u
        else 1 - M.boolCPF ⟨r, Nat.lt_of_succ_le hr⟩ s u) *
        partialBoolProb M s u r (Nat.le_of_succ_le hr) β := by
  unfold partialBoolProb; rw [Fin.prod_univ_castSucc, mul_comm]; congr 1
  · simp [Fin.snoc_last]
  · exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.snoc_castSucc]
private theorem partialBoolProb_full {n m p : ℕ} (M : FactoredHMDP n m p) (s : HybridState n m)
    (u : ActionChoice p M.paramDim) (b' : Fin n → Bool) :
    partialBoolProb M s u n le_rfl b' = M.jointBoolProb s u b' := by rw [jointBoolProb_def]; rfl

/-- Iteratively sums out the first `r` next-state boolean coordinates `b'_0, …, b'_{r-1}`. -/
def marginalizeBoolAux {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p) :
    ∀ (r : ℕ), r ≤ n → CaseStmt (TransBoolDom n m (S.paramDim k)) EReal →
      CaseStmt (TransBoolDom n m (S.paramDim k)) EReal
  | 0, _, Q => Q
  | r + 1, hr, Q =>
    sumOutBoolCoord S k ⟨r, Nat.lt_of_succ_le hr⟩
      (marginalizeBoolAux S k r (Nat.le_of_succ_le hr) Q)
@[simp] theorem marginalizeBoolAux_zero {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (hn : 0 ≤ n) (Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal) :
    marginalizeBoolAux S k 0 hn Q = Q := rfl
@[simp] theorem marginalizeBoolAux_succ {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (r : ℕ) (hr : r + 1 ≤ n) (Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal) :
    marginalizeBoolAux S k (r + 1) hr Q =
      sumOutBoolCoord S k ⟨r, Nat.lt_of_succ_le hr⟩
        (marginalizeBoolAux S k r (Nat.le_of_succ_le hr) Q) := rfl
private theorem isMutuallyExclusive_marginalizeBoolAux {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (r : ℕ) (hr : r ≤ n)
    {Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal} (hQ : IsMutuallyExclusive Q) :
    IsMutuallyExclusive (marginalizeBoolAux S k r hr Q) := by
  induction r with
  | zero => exact hQ
  | succ r ih => exact isMutuallyExclusive_sumOutBoolCoord hS k _ (ih (Nat.le_of_succ_le hr))
private theorem isExhaustive_marginalizeBoolAux {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (r : ℕ) (hr : r ≤ n)
    {Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal} (hQ : IsExhaustive Q) :
    IsExhaustive (marginalizeBoolAux S k r hr Q) := by
  induction r with
  | zero => exact hQ
  | succ r ih => exact isExhaustive_sumOutBoolCoord hS k _ (ih (Nat.le_of_succ_le hr))
private theorem evalCaseEReal_marginalizeBoolAux {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (r : ℕ) (hr : r ≤ n)
    {Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal} (hQ : IsExhaustive Q)
    (s : HybridState n m) (b₀ : Fin n → Bool) (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (marginalizeBoolAux S k r hr Q) (s, b₀, y) =
      ∑ β : Fin r → Bool,
        (partialBoolProb S.toFactoredHMDP s ⟨k, y⟩ r hr β : EReal) *
          evalCaseEReal Q (s, partialBoolMerge b₀ r β, y) := by
  induction r generalizing b₀ with
  | zero =>
    rw [marginalizeBoolAux_zero, Fintype.sum_subsingleton _ Fin.elim0]
    have hp : partialBoolProb S.toFactoredHMDP s ⟨k, y⟩ 0 hr Fin.elim0 = 1 := by
      simp [partialBoolProb]
    rw [hp, partialBoolMerge_zero, EReal.coe_one, one_mul]
  | succ r ih =>
    have hr' : r ≤ n := Nat.le_of_succ_le hr
    have hQr_ex := isExhaustive_marginalizeBoolAux hS k r hr' hQ
    have hp_nn := hS.isStochasticHMDP.boolCPF_nonneg ⟨r, Nat.lt_of_succ_le hr⟩ s ⟨k, y⟩
    have hq_nn := hS.isStochasticHMDP.one_sub_boolCPF_nonneg ⟨r, Nat.lt_of_succ_le hr⟩ s ⟨k, y⟩
    rw [marginalizeBoolAux_succ, evalCaseEReal_sumOutBoolCoord hS k _ hQr_ex,
      ih hr' (Function.update b₀ ⟨r, Nat.lt_of_succ_le hr⟩ true),
      ih hr' (Function.update b₀ ⟨r, Nat.lt_of_succ_le hr⟩ false),
      coe_mul_finset_sum_ereal Finset.univ hp_nn, coe_mul_finset_sum_ereal Finset.univ hq_nn,
      ← Equiv.sum_comp (boolSnocEquiv r), Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hβ_nn := partialBoolProb_nonneg hS.isStochasticHMDP s ⟨k, y⟩ r hr' β
      have hsnoc := partialBoolProb_snoc S.toFactoredHMDP s ⟨k, y⟩ r hr true β
      rw [coe_mul_coe_mul_ereal hp_nn hβ_nn, partialBoolMerge_update_snoc]
      change _ = (partialBoolProb S.toFactoredHMDP s ⟨k, y⟩ (r + 1) hr (Fin.snoc β true) : EReal) *
        evalCaseEReal Q (s, partialBoolMerge b₀ (r + 1) (Fin.snoc β true), y)
      rw [hsnoc]; rfl
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hβ_nn := partialBoolProb_nonneg hS.isStochasticHMDP s ⟨k, y⟩ r hr' β
      have hsnoc := partialBoolProb_snoc S.toFactoredHMDP s ⟨k, y⟩ r hr false β
      rw [coe_mul_coe_mul_ereal hq_nn hβ_nn, partialBoolMerge_update_snoc]
      change _ = (partialBoolProb S.toFactoredHMDP s ⟨k, y⟩ (r + 1) hr (Fin.snoc β false) : EReal) *
        evalCaseEReal Q (s, partialBoolMerge b₀ (r + 1) (Fin.snoc β false), y)
      rw [hsnoc]; rfl

/-- Full symbolic regression `Regress(V, a_k, y)` returning a symbolic case statement over
`HybridState n m × (Fin (S.paramDim k) → ℝ)` representing `Q_{a_k}(b, x, y)`. -/
def regressCase {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (V : CaseStmt (HybridState n m) EReal) :
    CaseStmt (HybridState n m × (Fin (S.paramDim k) → ℝ)) EReal :=
  caseSubst (fun sy : HybridState n m × (Fin (S.paramDim k) → ℝ) ↦ (sy.1, fun _ ↦ false, sy.2))
    (marginalizeBoolAux S k n le_rfl (regressContStep S k V))
theorem regressCase_def {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (V : CaseStmt (HybridState n m) EReal) :
    regressCase S k V =
      caseSubst (fun sy : HybridState n m × (Fin (S.paramDim k) → ℝ) ↦
          (sy.1, fun _ ↦ false, sy.2))
        (marginalizeBoolAux S k n le_rfl (regressContStep S k V)) := rfl

/-- Exact soundness of symbolic regression: `regressCase S k V` evaluates at every `(s, y)` to the
analytical quality value `S.toFactoredHMDP.bellmanQ (evalCaseEReal V) k s y`. -/
theorem evalCaseEReal_regressCase {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (V : CaseStmt (HybridState n m) EReal)
    (s : HybridState n m) (y : Fin (S.paramDim k) → ℝ) :
    evalCaseEReal (regressCase S k V) (s, y) =
      S.toFactoredHMDP.bellmanQ (evalCaseEReal V) k s y := by
  refine Eq.trans ?_ (bellmanQ_def S.toFactoredHMDP (evalCaseEReal V) k s y).symm
  rw [regressCase_def, evalCaseEReal_caseSubst]; dsimp only
  rw [evalCaseEReal_marginalizeBoolAux hS k n le_rfl (isExhaustive_regressContStep hS k V)]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [partialBoolProb_full, partialBoolMerge_full, evalCaseEReal_regressContStep hS,
    SymbolicHMDP.toFactoredHMDP_discount]
theorem isMutuallyExclusive_regressCase {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) {V : CaseStmt (HybridState n m) EReal}
    (hV : IsMutuallyExclusive V) : IsMutuallyExclusive (regressCase S k V) :=
  isMutuallyExclusive_caseSubst _ (isMutuallyExclusive_marginalizeBoolAux hS k n le_rfl
    (isMutuallyExclusive_regressContStep hS k hV))
theorem isExhaustive_regressCase {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p) (V : CaseStmt (HybridState n m) EReal) :
    IsExhaustive (regressCase S k V) :=
  isExhaustive_caseSubst _
    (isExhaustive_marginalizeBoolAux hS k n le_rfl (isExhaustive_regressContStep hS k V))

/-- Variant of symbolic regression for unprimed rewards `R₀(s, y)` independent of next-state
variables `(b', x')`, adding `R₀` after marginalizing `γ · Prime(V)` over `x'` and `b'`. -/
def regressCaseLateReward {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (R₀ : CaseStmt (HybridState n m × (Fin (S.paramDim k) → ℝ)) EReal)
    (V : CaseStmt (HybridState n m) EReal) :
    CaseStmt (HybridState n m × (Fin (S.paramDim k) → ℝ)) EReal :=
  caseAddEReal R₀
    (caseSubst (fun sy : HybridState n m × (Fin (S.paramDim k) → ℝ) ↦
        (sy.1, fun _ ↦ false, sy.2))
      (marginalizeBoolAux S k n le_rfl
        (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, (w.2.1, fun _ ↦ 0), w.2.2))
          (integrateContAux S k m le_rfl (caseScaleEReal S.discount (primeValue V))))))
theorem regressCaseLateReward_def {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (R₀ : CaseStmt (HybridState n m × (Fin (S.paramDim k) → ℝ)) EReal)
    (V : CaseStmt (HybridState n m) EReal) :
    regressCaseLateReward S k R₀ V =
      caseAddEReal R₀
        (caseSubst (fun sy : HybridState n m × (Fin (S.paramDim k) → ℝ) ↦
            (sy.1, fun _ ↦ false, sy.2))
          (marginalizeBoolAux S k n le_rfl
            (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
                (w.1, (w.2.1, fun _ ↦ 0), w.2.2))
              (integrateContAux S k m le_rfl (caseScaleEReal S.discount (primeValue V)))))) := rfl

private theorem finset_sum_coe_add_ereal {ι : Type*} {s : Finset ι} (p : ι → ℝ) (f : ι → EReal)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (r : EReal) (hr_top : r ≠ ⊤) :
    r + ∑ i ∈ s, (p i : EReal) * f i = ∑ i ∈ s, (p i : EReal) * (r + f i) := by
  classical
  cases r with
  | top => exact absurd rfl hr_top
  | bot =>
    rw [EReal.bot_add]
    have hpos_ex : ∃ i ∈ s, 0 < p i := by
      by_contra! hle
      have hzero : ∑ i ∈ s, p i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (hle i hi) (hp_nn i hi)
      linarith
    rcases hpos_ex with ⟨i₀, hi₀, hp₀⟩
    symm; rw [← Finset.add_sum_erase s _ hi₀, EReal.bot_add,
      EReal.coe_mul_bot_of_pos hp₀, EReal.bot_add]
  | coe c =>
    have hc : (c : EReal) = ∑ i ∈ s, (p i : EReal) * (c : EReal) := by
      have hmul : ∑ i ∈ s, p i * c = c := by rw [← Finset.sum_mul, hp_sum, one_mul]
      nth_rw 1 [← hmul]; rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ EReal.coe_mul (p i) c
    nth_rw 1 [hc]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (hp_nn i hi))
      (EReal.coe_ne_top (p i))]

/-- Equivalence of late unprimed-reward addition with full `bellmanQ` when `S.rewardCase k` pulls
back `R₀(s, y)` and never takes value `⊤`. -/
theorem evalCaseEReal_regressCaseLateReward {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (k : Fin p)
    (R₀ : CaseStmt (HybridState n m × (Fin (S.paramDim k) → ℝ)) EReal)
    (V : CaseStmt (HybridState n m) EReal) (s : HybridState n m)
    (y : Fin (S.paramDim k) → ℝ)
    (hR : ∀ s', S.toFactoredHMDP.reward s s' ⟨k, y⟩ = evalCaseEReal R₀ (s, y))
    (hR_top : evalCaseEReal R₀ (s, y) ≠ ⊤) :
    evalCaseEReal (regressCaseLateReward S k R₀ V) (s, y) =
      S.toFactoredHMDP.bellmanQ (evalCaseEReal V) k s y := by
  refine Eq.trans ?_ (bellmanQ_def S.toFactoredHMDP (evalCaseEReal V) k s y).symm
  have hex_inner : IsExhaustive
      (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, (w.2.1, fun _ ↦ 0), w.2.2))
        (integrateContAux S k m le_rfl (caseScaleEReal S.discount (primeValue V)))) :=
    isExhaustive_caseSubst _ (isExhaustive_integrateContAux hS k m le_rfl
      (isExhaustive_caseScaleEReal S.discount (isExhaustive_primeValue V)))
  rw [regressCaseLateReward_def, evalCaseEReal_caseAddEReal, evalCaseEReal_caseSubst]; dsimp only
  rw [evalCaseEReal_marginalizeBoolAux hS k n le_rfl hex_inner]
  have hsum_eq :
      (∑ β : Fin n → Bool,
          (partialBoolProb S.toFactoredHMDP s ⟨k, y⟩ n le_rfl β : EReal) *
            evalCaseEReal
              (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
                  (w.1, (w.2.1, fun _ ↦ 0), w.2.2))
                (integrateContAux S k m le_rfl (caseScaleEReal S.discount (primeValue V))))
              (s, partialBoolMerge (fun _ ↦ false) n β, y)) =
        ∑ b' : Fin n → Bool,
          (S.toFactoredHMDP.jointBoolProb s ⟨k, y⟩ b' : EReal) *
            ((S.toFactoredHMDP.discount : EReal) *
              evalCaseEReal V (b', S.toFactoredHMDP.contTrans s b' ⟨k, y⟩)) := by
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [partialBoolProb_full, partialBoolMerge_full, evalCaseEReal_caseSubst,
      evalCaseEReal_integrateContAux hS, partialContVec_full,
      evalCaseEReal_caseScaleEReal_of_isExhaustive S.discount (isExhaustive_primeValue V),
      evalCaseEReal_primeValue, SymbolicHMDP.toFactoredHMDP_discount]
  rw [hsum_eq, finset_sum_coe_add_ereal
    (fun b' ↦ S.toFactoredHMDP.jointBoolProb s ⟨k, y⟩ b')
    (fun b' ↦ (S.toFactoredHMDP.discount : EReal) *
      evalCaseEReal V (b', S.toFactoredHMDP.contTrans s b' ⟨k, y⟩))
    (fun b' _ ↦ jointBoolProb_nonneg hS.isStochasticHMDP s ⟨k, y⟩ b')
    (sum_jointBoolProb_eq_one S.toFactoredHMDP s ⟨k, y⟩)
    (evalCaseEReal R₀ (s, y)) hR_top]
  exact Finset.sum_congr rfl fun b' _ ↦ by rw [hR]

/-! ### Symbolic Value Iteration, Greedy Policy Extraction, and Early Convergence -/

/-- Symbolic action maximization folding `casemaxERealList` over all `p` actions. -/
def casemaxActions {α : Type*} {p : ℕ} (Q : Fin p → CaseStmt α EReal) : CaseStmt α EReal :=
  casemaxERealList ((List.finRange p).map Q)
theorem casemaxActions_def {α : Type*} {p : ℕ} (Q : Fin p → CaseStmt α EReal) :
    casemaxActions Q = casemaxERealList ((List.finRange p).map Q) := rfl
@[simp] theorem evalCaseEReal_casemaxActions {α : Type*} {p : ℕ}
    (Q : Fin p → CaseStmt α EReal) (s : α) :
    evalCaseEReal (casemaxActions Q) s = ⨆ k : Fin p, evalCaseEReal (Q k) s := by
  rw [casemaxActions_def]; apply le_antisymm
  · rw [evalCaseEReal_casemaxERealList_le_iff]; intro c hc
    rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
    exact le_iSup (fun k' ↦ evalCaseEReal (Q k') s) k
  · exact iSup_le fun k ↦ le_evalCaseEReal_casemaxERealList_of_mem
      (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩) s
theorem isMutuallyExclusive_casemaxActions {α : Type*} {p : ℕ} {Q : Fin p → CaseStmt α EReal}
    (hQ : ∀ k, IsMutuallyExclusive (Q k)) : IsMutuallyExclusive (casemaxActions Q) := by
  rw [casemaxActions_def]; refine isMutuallyExclusive_casemaxERealList fun c hc ↦ ?_
  rcases List.mem_map.mp hc with ⟨k, _, rfl⟩; exact hQ k

/-- Initial zero-horizon symbolic value case statement `[true : 0]`. -/
def zeroValueCase (n m : ℕ) : CaseStmt (HybridState n m) EReal := [⟨fun _ ↦ true, fun _ ↦ 0⟩]
theorem zeroValueCase_def (n m : ℕ) :
    zeroValueCase n m = [⟨fun _ ↦ true, fun _ ↦ (0 : EReal)⟩] := rfl
@[simp] theorem evalCaseEReal_zeroValueCase (n m : ℕ) (s : HybridState n m) :
    evalCaseEReal (zeroValueCase n m) s = 0 := rfl
theorem isMutuallyExclusive_zeroValueCase (n m : ℕ) :
    IsMutuallyExclusive (zeroValueCase n m) := isMutuallyExclusive_singleton _
theorem isExhaustive_zeroValueCase (n m : ℕ) :
    IsExhaustive (zeroValueCase n m) := fun _ ↦ ⟨_, List.mem_singleton.mpr rfl, rfl⟩

/-- Canonical empty parameter vector of type `Fin (S.paramDim k) → ℝ` for a discrete action `k`. -/
def discreteZeroParam {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (hk : S.toFactoredHMDP.IsDiscreteAction k) : Fin (S.paramDim k) → ℝ :=
  fun i ↦ Fin.elim0 (Fin.cast ((isDiscreteAction_iff S.toFactoredHMDP k).mp hk) i)
theorem discreteZeroParam_def {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (hk : S.toFactoredHMDP.IsDiscreteAction k) (i : Fin (S.paramDim k)) :
    discreteZeroParam S k hk i =
      Fin.elim0 (Fin.cast ((isDiscreteAction_iff S.toFactoredHMDP k).mp hk) i) := rfl

/-- Eliminates the trivial empty continuous parameter tuple for a discrete action `k`. -/
def elimDiscreteParam {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (hk : S.toFactoredHMDP.IsDiscreteAction k)
    (Q : CaseStmt (HybridState n m × (Fin (S.paramDim k) → ℝ)) EReal) :
    CaseStmt (HybridState n m) EReal :=
  caseSubst (fun s ↦ (s, discreteZeroParam S k hk)) Q
theorem elimDiscreteParam_def {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (hk : S.toFactoredHMDP.IsDiscreteAction k)
    (Q : CaseStmt (HybridState n m × (Fin (S.paramDim k) → ℝ)) EReal) :
    elimDiscreteParam S k hk Q = caseSubst (fun s ↦ (s, discreteZeroParam S k hk)) Q := rfl
@[simp] theorem evalCaseEReal_elimDiscreteParam {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (hk : S.toFactoredHMDP.IsDiscreteAction k)
    (Q : CaseStmt (HybridState n m × (Fin (S.paramDim k) → ℝ)) EReal) (s : HybridState n m) :
    evalCaseEReal (elimDiscreteParam S k hk Q) s =
      evalCaseEReal Q (s, discreteZeroParam S k hk) := by
  rw [elimDiscreteParam_def, evalCaseEReal_caseSubst]
theorem isMutuallyExclusive_elimDiscreteParam {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p)
    (hk : S.toFactoredHMDP.IsDiscreteAction k)
    {Q : CaseStmt (HybridState n m × (Fin (S.paramDim k) → ℝ)) EReal}
    (hQ : IsMutuallyExclusive Q) : IsMutuallyExclusive (elimDiscreteParam S k hk Q) :=
  isMutuallyExclusive_caseSubst _ hQ

/-- Symbolic one-step Bellman optimality backup for discrete-action HMDPs (`DA-HMDP`). -/
def symbolicBackupDiscrete {n m p : ℕ} (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k)
    (V : CaseStmt (HybridState n m) EReal) : CaseStmt (HybridState n m) EReal :=
  casemaxActions fun k ↦ elimDiscreteParam S k (hd k) (regressCase S k V)
theorem symbolicBackupDiscrete_def {n m p : ℕ} (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) (V : CaseStmt (HybridState n m) EReal) :
    symbolicBackupDiscrete S hd V =
      casemaxActions fun k ↦ elimDiscreteParam S k (hd k) (regressCase S k V) := rfl
/-- Evaluation of `symbolicBackupDiscrete` matches the analytical `bellmanBackup`. -/
theorem evalCaseEReal_symbolicBackupDiscrete {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k)
    (V : CaseStmt (HybridState n m) EReal) (s : HybridState n m) :
    evalCaseEReal (symbolicBackupDiscrete S hd V) s =
      S.toFactoredHMDP.bellmanBackup (evalCaseEReal V) s := by
  rw [symbolicBackupDiscrete_def, evalCaseEReal_casemaxActions, bellmanBackup_def S.toFactoredHMDP]
  refine iSup_congr fun k ↦ ?_
  rw [evalCaseEReal_elimDiscreteParam, evalCaseEReal_regressCase hS]
  exact (bellmanBackup_discreteAction_eq S.toFactoredHMDP (evalCaseEReal V) k s (hd k)
    (discreteZeroParam S k (hd k))).symm
theorem isMutuallyExclusive_symbolicBackupDiscrete {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k)
    {V : CaseStmt (HybridState n m) EReal} (hV : IsMutuallyExclusive V) :
    IsMutuallyExclusive (symbolicBackupDiscrete S hd V) :=
  isMutuallyExclusive_casemaxActions fun k ↦
    isMutuallyExclusive_elimDiscreteParam S k (hd k) (isMutuallyExclusive_regressCase hS k hV)

/-- Finite-horizon symbolic value iteration (`VI`) for discrete-action HMDPs. -/
def symbolicVIDiscrete {n m p : ℕ} (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) : ℕ → CaseStmt (HybridState n m) EReal
  | 0 => zeroValueCase n m
  | h + 1 => symbolicBackupDiscrete S hd (symbolicVIDiscrete S hd h)
theorem symbolicVIDiscrete_def {n m p : ℕ} (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) (h : ℕ) :
    symbolicVIDiscrete S hd h = match h with
      | 0 => zeroValueCase n m
      | t + 1 => symbolicBackupDiscrete S hd (symbolicVIDiscrete S hd t) := by cases h <;> rfl
@[simp] theorem symbolicVIDiscrete_zero {n m p : ℕ} (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) :
    symbolicVIDiscrete S hd 0 = zeroValueCase n m := rfl
@[simp] theorem symbolicVIDiscrete_succ {n m p : ℕ} (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) (h : ℕ) :
    symbolicVIDiscrete S hd (h + 1) =
      symbolicBackupDiscrete S hd (symbolicVIDiscrete S hd h) := rfl

/-- Complete inductive soundness of symbolic value iteration on discrete-action HMDPs: at every
horizon `h` and hybrid state `s`, `symbolicVIDiscrete S hd h` evaluates to the exact optimal value
`S.toFactoredHMDP.valueIter h s`. -/
theorem evalCaseEReal_symbolicVIDiscrete {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k)
    (h : ℕ) (s : HybridState n m) :
    evalCaseEReal (symbolicVIDiscrete S hd h) s = S.toFactoredHMDP.valueIter h s := by
  induction h generalizing s with
  | zero => simp
  | succ h ih =>
    rw [symbolicVIDiscrete_succ, evalCaseEReal_symbolicBackupDiscrete hS hd, valueIter_succ,
      funext ih]
theorem isMutuallyExclusive_symbolicVIDiscrete {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) (h : ℕ) :
    IsMutuallyExclusive (symbolicVIDiscrete S hd h) := by
  induction h with
  | zero => exact isMutuallyExclusive_zeroValueCase n m
  | succ _ ih => exact isMutuallyExclusive_symbolicBackupDiscrete hS hd ih

private theorem le_score_foldl_argmax {p : ℕ} (score : Fin p → EReal) :
    ∀ (ks : List (Fin p)) (best : Fin p),
      score best ≤
          score (ks.foldl (fun b k ↦ if decide (score b < score k) then k else b) best) ∧
        ∀ k ∈ ks, score k ≤
          score (ks.foldl (fun b k ↦ if decide (score b < score k) then k else b) best)
  | [], _ => ⟨le_rfl, by simp⟩
  | k :: ks, best => by
    let b' : Fin p := if decide (score best < score k) then k else best
    have hb_le : score best ≤ score b' := by
      dsimp only [b']; split_ifs with h
      · exact le_of_lt (of_decide_eq_true h)
      · exact le_rfl
    have hk_le : score k ≤ score b' := by
      dsimp only [b']; split_ifs with h
      · exact le_rfl
      · exact le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr h))
    have ih := le_score_foldl_argmax score ks b'
    refine ⟨hb_le.trans ih.1, fun k' hk' ↦ ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hmem
    · exact hk_le.trans ih.1
    · exact ih.2 k' hmem

/-- Deterministic greedy stage policy extracted from symbolic regressed action case statements. -/
def symbolicGreedyPolicy {n m p : ℕ} [NeZero p] (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k)
    (V : CaseStmt (HybridState n m) EReal) : S.toFactoredHMDP.StagePolicy := fun s ↦
  let score : Fin p → EReal := fun k ↦
    evalCaseEReal (elimDiscreteParam S k (hd k) (regressCase S k V)) s
  let kBest : Fin p :=
    (List.finRange p).foldl (fun b k ↦ if decide (score b < score k) then k else b) 0
  ⟨kBest, discreteZeroParam S kBest (hd kBest)⟩
theorem symbolicGreedyPolicy_def {n m p : ℕ} [NeZero p] (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k)
    (V : CaseStmt (HybridState n m) EReal) (s : HybridState n m) :
    symbolicGreedyPolicy S hd V s =
      let score : Fin p → EReal := fun k ↦
        evalCaseEReal (elimDiscreteParam S k (hd k) (regressCase S k V)) s
      let kBest : Fin p :=
        (List.finRange p).foldl (fun b k ↦ if decide (score b < score k) then k else b) 0
      ⟨kBest, discreteZeroParam S kBest (hd kBest)⟩ := rfl

/-- `symbolicGreedyPolicy` is stagewise greedy with respect to `evalCaseEReal V`. -/
theorem isStageGreedy_symbolicGreedyPolicy {n m p : ℕ} [NeZero p] {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k)
    (V : CaseStmt (HybridState n m) EReal) :
    S.toFactoredHMDP.IsStageGreedy (evalCaseEReal V) (symbolicGreedyPolicy S hd V) := by
  rw [isStageGreedy_iff]; intro s
  let score : Fin p → EReal := fun k ↦
    evalCaseEReal (elimDiscreteParam S k (hd k) (regressCase S k V)) s
  let kBest : Fin p :=
    (List.finRange p).foldl (fun b k ↦ if decide (score b < score k) then k else b) 0
  have hscore_eq : ∀ k, score k =
      S.toFactoredHMDP.bellmanQ (evalCaseEReal V) k s (discreteZeroParam S k (hd k)) := fun k ↦ by
    dsimp only [score]; rw [evalCaseEReal_elimDiscreteParam, evalCaseEReal_regressCase hS]
  have hpol : S.toFactoredHMDP.policyStepEval (symbolicGreedyPolicy S hd V) (evalCaseEReal V) s =
      score kBest := by
    rw [policyStepEval_def, symbolicGreedyPolicy_def]; exact (hscore_eq kBest).symm
  rw [hpol]; apply le_antisymm
  · rw [hscore_eq kBest]
    exact le_bellmanBackup S.toFactoredHMDP (evalCaseEReal V) kBest s
      (discreteZeroParam S kBest (hd kBest))
  · rw [bellmanBackup_le_iff]; intro k y
    have hy : y = discreteZeroParam S k (hd k) :=
      ((hd k).eq_defaultParam y).trans ((hd k).eq_defaultParam (discreteZeroParam S k (hd k))).symm
    rw [hy, ← hscore_eq k]
    exact (le_score_foldl_argmax score (List.finRange p) 0).2 k (List.mem_finRange k)

/-- Nonstationary `H`-stage greedy policy sequence extracted across `symbolicVIDiscrete`. -/
def symbolicGreedyPolicySeq {n m p : ℕ} [NeZero p] (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) (H : ℕ) :
    Fin H → S.toFactoredHMDP.StagePolicy :=
  fun j ↦ symbolicGreedyPolicy S hd (symbolicVIDiscrete S hd (H - 1 - j.1))
theorem symbolicGreedyPolicySeq_def {n m p : ℕ} [NeZero p] (S : SymbolicHMDP n m p)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) (H : ℕ) (j : Fin H) :
    symbolicGreedyPolicySeq S hd H j =
      symbolicGreedyPolicy S hd (symbolicVIDiscrete S hd (H - 1 - j.1)) := rfl

/-- Exact Bellman optimality of `(symbolicVIDiscrete S hd H, symbolicGreedyPolicySeq S hd H)`: the
extracted policy sequence achieves `S.toFactoredHMDP.valueIter H s` and dominates every competing
`H`-stage policy. -/
theorem policyReturn_symbolicGreedyPolicySeq_eq_valueIter {n m p : ℕ} [NeZero p]
    {S : SymbolicHMDP n m p} (hS : S.IsSymbolicModel)
    (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) (H : ℕ) (s : HybridState n m) :
    S.toFactoredHMDP.policyReturn H (symbolicGreedyPolicySeq S hd H) s =
        evalCaseEReal (symbolicVIDiscrete S hd H) s ∧
      ∀ polSeq' : Fin H → S.toFactoredHMDP.StagePolicy,
        S.toFactoredHMDP.policyReturn H polSeq' s ≤
          S.toFactoredHMDP.policyReturn H (symbolicGreedyPolicySeq S hd H) s := by
  have hgreedy : ∀ j : Fin H,
      S.toFactoredHMDP.IsStageGreedy (S.toFactoredHMDP.valueIter (H - 1 - j.1))
        (symbolicGreedyPolicySeq S hd H j) := fun j ↦ by
    have hV : S.toFactoredHMDP.valueIter (H - 1 - j.1) =
        evalCaseEReal (symbolicVIDiscrete S hd (H - 1 - j.1)) :=
      funext fun s' ↦ (evalCaseEReal_symbolicVIDiscrete hS hd (H - 1 - j.1) s').symm
    rw [hV, symbolicGreedyPolicySeq_def]; exact isStageGreedy_symbolicGreedyPolicy hS hd _
  refine ⟨?_, fun polSeq' ↦ policyReturn_le_of_isStageGreedy hS.isStochasticHMDP H _ polSeq'
    hgreedy s⟩
  rw [policyReturn_eq_valueIter_of_isStageGreedy S.toFactoredHMDP H _ hgreedy s,
    evalCaseEReal_symbolicVIDiscrete hS hd H s]

/-- Early-convergence termination theorem for `symbolicVIDiscrete`: if consecutive symbolic value
case statements agree semantically at horizon `h`, then `V^h` is a Bellman fixed point and agrees
with every subsequent horizon `t ≥ h`. -/
theorem symbolicVIDiscrete_early_convergence {n m p : ℕ} {S : SymbolicHMDP n m p}
    (hS : S.IsSymbolicModel) (hd : ∀ k, S.toFactoredHMDP.IsDiscreteAction k) {h : ℕ}
    (heq : ∀ s, evalCaseEReal (symbolicVIDiscrete S hd (h + 1)) s =
      evalCaseEReal (symbolicVIDiscrete S hd h) s) :
    S.toFactoredHMDP.bellmanBackup (S.toFactoredHMDP.valueIter h) =
        S.toFactoredHMDP.valueIter h ∧
      (∀ t ≥ h, S.toFactoredHMDP.valueIter t = S.toFactoredHMDP.valueIter h) ∧
      (∀ t ≥ h, ∀ s, evalCaseEReal (symbolicVIDiscrete S hd t) s =
        evalCaseEReal (symbolicVIDiscrete S hd h) s) := by
  have hval : S.toFactoredHMDP.valueIter (h + 1) = S.toFactoredHMDP.valueIter h := by
    ext s; rw [← evalCaseEReal_symbolicVIDiscrete hS hd (h + 1) s,
      ← evalCaseEReal_symbolicVIDiscrete hS hd h s, heq s]
  obtain ⟨hfp, hstab⟩ := valueIter_eq_of_succ_eq S.toFactoredHMDP hval
  refine ⟨hfp, hstab, fun t ht s ↦ ?_⟩
  rw [evalCaseEReal_symbolicVIDiscrete hS hd t s, evalCaseEReal_symbolicVIDiscrete hS hd h s,
    hstab t ht]

/-! ### Constructive Continuous Action Maximization and Multivariate Parameter Reduction -/

/-- Pure symbolic data for a univariate bounded-interval quadratic/affine case branch over `α × ℝ`:
state guard `ind`, bounds `lb, ub`, and coefficients `c₂, c₁, c₀` for `c₂ y^2 + c₁ y + c₀`. -/
@[ext] structure QuadBoxBranch (α : Type*) where
  /-- State-only Boolean feasibility condition `IND(s)`. -/
  ind : α → Bool
  /-- Symbolic lower bound `LB(s)` on continuous action parameter `y`. -/
  lb : α → ℝ
  /-- Symbolic upper bound `UB(s)` on continuous action parameter `y`. -/
  ub : α → ℝ
  /-- Quadratic coefficient `c₂(s)` in `y` (`0` for affine branches). -/
  c₂ : α → ℝ
  /-- Linear coefficient `c₁(s)` in `y`. -/
  c₁ : α → ℝ
  /-- Constant term `c₀(s)` in `y`. -/
  c₀ : α → ℝ
@[simp] theorem QuadBoxBranch.mk_ind {α : Type*} (i : α → Bool) (l u c₂ c₁ c₀ : α → ℝ) :
    (QuadBoxBranch.mk i l u c₂ c₁ c₀).ind = i := rfl
@[simp] theorem QuadBoxBranch.mk_lb {α : Type*} (i : α → Bool) (l u c₂ c₁ c₀ : α → ℝ) :
    (QuadBoxBranch.mk i l u c₂ c₁ c₀).lb = l := rfl
@[simp] theorem QuadBoxBranch.mk_ub {α : Type*} (i : α → Bool) (l u c₂ c₁ c₀ : α → ℝ) :
    (QuadBoxBranch.mk i l u c₂ c₁ c₀).ub = u := rfl
@[simp] theorem QuadBoxBranch.mk_c₂ {α : Type*} (i : α → Bool) (l u c₂ c₁ c₀ : α → ℝ) :
    (QuadBoxBranch.mk i l u c₂ c₁ c₀).c₂ = c₂ := rfl
@[simp] theorem QuadBoxBranch.mk_c₁ {α : Type*} (i : α → Bool) (l u c₂ c₁ c₀ : α → ℝ) :
    (QuadBoxBranch.mk i l u c₂ c₁ c₀).c₁ = c₁ := rfl
@[simp] theorem QuadBoxBranch.mk_c₀ {α : Type*} (i : α → Bool) (l u c₂ c₁ c₀ : α → ℝ) :
    (QuadBoxBranch.mk i l u c₂ c₁ c₀).c₀ = c₀ := rfl

/-- Converts a `QuadBoxBranch α` into its corresponding `CaseBranch (α × ℝ) EReal`. -/
def QuadBoxBranch.toCaseBranch {α : Type*} (b : QuadBoxBranch α) : CaseBranch (α × ℝ) EReal :=
  ⟨fun sy ↦ b.ind sy.1 && decide (b.lb sy.1 ≤ sy.2 ∧ sy.2 ≤ b.ub sy.1),
    fun sy ↦ ((b.c₂ sy.1 * sy.2 ^ 2 + b.c₁ sy.1 * sy.2 + b.c₀ sy.1 : ℝ) : EReal)⟩
theorem QuadBoxBranch.toCaseBranch_def {α : Type*} (b : QuadBoxBranch α) :
    b.toCaseBranch =
      ⟨fun sy ↦ b.ind sy.1 && decide (b.lb sy.1 ≤ sy.2 ∧ sy.2 ≤ b.ub sy.1),
        fun sy ↦ ((b.c₂ sy.1 * sy.2 ^ 2 + b.c₁ sy.1 * sy.2 + b.c₀ sy.1 : ℝ) : EReal)⟩ := rfl
/-- Symbolic univariate continuous maximization of a single `QuadBoxBranch` via `contMaxBranch`. -/
def QuadBoxBranch.symbolicMax {α : Type*} (b : QuadBoxBranch α) : CaseStmt α EReal :=
  contMaxBranch b.ind b.lb b.ub
    (fun s y ↦ b.c₂ s * y ^ 2 + b.c₁ s * y + b.c₀ s) [quadRoot b.c₂ b.c₁]
theorem QuadBoxBranch.symbolicMax_def {α : Type*} (b : QuadBoxBranch α) :
    b.symbolicMax = contMaxBranch b.ind b.lb b.ub
      (fun s y ↦ b.c₂ s * y ^ 2 + b.c₁ s * y + b.c₀ s) [quadRoot b.c₂ b.c₁] := rfl
/-- Converts a list of `QuadBoxBranch` specifications into a symbolic `CaseStmt (α × ℝ) EReal`. -/
def quadBoxToCaseStmt {α : Type*} (B : List (QuadBoxBranch α)) : CaseStmt (α × ℝ) EReal :=
  B.map QuadBoxBranch.toCaseBranch
theorem quadBoxToCaseStmt_def {α : Type*} (B : List (QuadBoxBranch α)) :
    quadBoxToCaseStmt B = B.map QuadBoxBranch.toCaseBranch := rfl
/-- Constructive symbolic univariate continuous maximization across an entire list of quadratic or
affine box branches via `casemaxERealList`. -/
def symbolicContMaxQuad {α : Type*} (B : List (QuadBoxBranch α)) : CaseStmt α EReal :=
  casemaxERealList (B.map QuadBoxBranch.symbolicMax)
theorem symbolicContMaxQuad_def {α : Type*} (B : List (QuadBoxBranch α)) :
    symbolicContMaxQuad B = casemaxERealList (B.map QuadBoxBranch.symbolicMax) := rfl
theorem isMutuallyExclusive_symbolicContMaxQuad {α : Type*} (B : List (QuadBoxBranch α)) :
    IsMutuallyExclusive (symbolicContMaxQuad B) := by
  rw [symbolicContMaxQuad_def]; refine isMutuallyExclusive_casemaxERealList fun c hc ↦ ?_
  rcases List.mem_map.mp hc with ⟨b, _, rfl⟩
  rw [QuadBoxBranch.symbolicMax_def]; exact isMutuallyExclusive_contMaxBranch _ _ _ _ _

/-- Unconditional soundness of constructive symbolic continuous maximization: for any mutually
exclusive `QuadBoxBranch` partition `B`, `symbolicContMaxQuad B` evaluates at every `s` to the exact
supremum `⨆ y : ℝ, evalCaseEReal (quadBoxToCaseStmt B) (s, y)`. -/
@[simp] theorem evalCaseEReal_symbolicContMaxQuad {α : Type*} {B : List (QuadBoxBranch α)}
    (hB : IsMutuallyExclusive (quadBoxToCaseStmt B)) (s : α) :
    evalCaseEReal (symbolicContMaxQuad B) s =
      ⨆ y : ℝ, evalCaseEReal (quadBoxToCaseStmt B) (s, y) := by
  rw [iSup_evalCaseEReal_eq_foldr_iSup hB s, symbolicContMaxQuad_def, quadBoxToCaseStmt_def,
    evalCaseEReal_casemaxERealList]
  induction B with
  | nil => rfl
  | cons b bs ih =>
    rw [quadBoxToCaseStmt_def, List.map_cons, isMutuallyExclusive_cons] at hB
    simp only [List.map_cons, List.foldr_cons]
    rw [QuadBoxBranch.symbolicMax_def,
      evalCaseEReal_contMaxQuadratic_eq_iSup b.ind b.lb b.ub b.c₂ b.c₁ b.c₀ s,
      QuadBoxBranch.toCaseBranch_def, ih hB.2]

/-- Peels off the head coordinate `y₀ : ℝ` of a `(d + 1)`-dimensional continuous action parameter
vector `Fin (d + 1) → ℝ` for coordinatewise continuous maximization. -/
def peelActionParam {α : Type*} {d : ℕ} (F : CaseStmt (α × (Fin (d + 1) → ℝ)) EReal) :
    CaseStmt ((α × (Fin d → ℝ)) × ℝ) EReal :=
  caseSubst (fun z ↦ (z.1.1, Fin.cons z.2 z.1.2)) F
theorem peelActionParam_def {α : Type*} {d : ℕ} (F : CaseStmt (α × (Fin (d + 1) → ℝ)) EReal) :
    peelActionParam F = caseSubst (fun z ↦ (z.1.1, Fin.cons z.2 z.1.2)) F := rfl
@[simp] theorem evalCaseEReal_peelActionParam {α : Type*} {d : ℕ}
    (F : CaseStmt (α × (Fin (d + 1) → ℝ)) EReal) (s : α) (y_rest : Fin d → ℝ) (y₀ : ℝ) :
    evalCaseEReal (peelActionParam F) ((s, y_rest), y₀) =
      evalCaseEReal F (s, Fin.cons y₀ y_rest) := by
  rw [peelActionParam_def, evalCaseEReal_caseSubst]
theorem isMutuallyExclusive_peelActionParam {α : Type*} {d : ℕ}
    {F : CaseStmt (α × (Fin (d + 1) → ℝ)) EReal} (hF : IsMutuallyExclusive F) :
    IsMutuallyExclusive (peelActionParam F) :=
  isMutuallyExclusive_caseSubst _ hF

/-- Multivariate continuous action maximization over `Fin (d + 1) → ℝ` reduces coordinatewise to
univariate maximization of `peelActionParam F` followed by maximization over `Fin d → ℝ`. -/
theorem iSup_evalCaseEReal_peelActionParam {α : Type*} {d : ℕ}
    (F : CaseStmt (α × (Fin (d + 1) → ℝ)) EReal) (s : α) :
    (⨆ y : Fin (d + 1) → ℝ, evalCaseEReal F (s, y)) =
      ⨆ y_rest : Fin d → ℝ, ⨆ y₀ : ℝ, evalCaseEReal (peelActionParam F) ((s, y_rest), y₀) := by
  rw [iSup_pi_fin_succ, iSup_comm]
  exact iSup_congr fun y_rest ↦
    iSup_congr fun y₀ ↦ (evalCaseEReal_peelActionParam F s y_rest y₀).symm

/-! ### Concrete Benchmark Symbolic HMDPs and Boolean Marginalization Counterexample -/

private theorem isMutuallyExclusive_two_compl {α β : Type*} (p : α → Bool) (a b : α → β) :
    IsMutuallyExclusive ([⟨p, a⟩, ⟨fun x ↦ !(p x), b⟩] : CaseStmt α β) := by
  rw [isMutuallyExclusive_cons]
  refine ⟨fun c hc x ⟨hp, hnot⟩ ↦ ?_, isMutuallyExclusive_singleton _⟩
  rw [List.mem_singleton] at hc; subst hc
  dsimp only at hp hnot; simp [hp] at hnot

private theorem isExhaustive_two_compl {α β : Type*} (p : α → Bool) (a b : α → β) :
    IsExhaustive ([⟨p, a⟩, ⟨fun x ↦ !(p x), b⟩] : CaseStmt α β) := by
  intro x; cases hp : p x
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), by simp [hp]⟩
  · exact ⟨_, List.mem_cons_self, hp⟩

/-- Concrete continuous-action stochastic symbolic HMDP lifting `benchmarkQuadraticHMDP` (`1`
boolean state variable, `1` continuous state variable, `1` continuous action parameter `y ∈ [-1, 1]`
with quadratic reward `1 - (y - x)^2`, boolean probabilities `7/10` and `3/10`, discount `1/2`). -/
def symbolicBenchmarkHMDP : SymbolicHMDP 1 1 1 where
  paramDim := fun _ ↦ 1
  boolCPFCase := fun _ _ ↦
    [⟨fun sy ↦ sy.1.1 0, fun _ ↦ 7 / 10⟩, ⟨fun sy ↦ !(sy.1.1 0), fun _ ↦ 3 / 10⟩]
  contTransCase := fun _ _ ↦
    [⟨fun w ↦ w.2.1 0, fun w ↦ w.1.2 0 + w.2.2 ⟨0, Nat.zero_lt_one⟩ - 1⟩,
      ⟨fun w ↦ !(w.2.1 0), fun w ↦ w.1.2 0 + w.2.2 ⟨0, Nat.zero_lt_one⟩⟩]
  rewardCase := fun _ ↦ completeWithBot
    [⟨fun z ↦ decide (-1 ≤ z.2.2 ⟨0, Nat.zero_lt_one⟩ ∧ z.2.2 ⟨0, Nat.zero_lt_one⟩ ≤ 1),
      fun z ↦ ((1 - (z.2.2 ⟨0, Nat.zero_lt_one⟩ - z.1.2 0) ^ 2 : ℝ) : EReal)⟩]
  discount := 1 / 2
theorem symbolicBenchmarkHMDP_def :
    symbolicBenchmarkHMDP =
      { paramDim := fun _ ↦ 1
        boolCPFCase := fun _ _ ↦
          [⟨fun sy ↦ sy.1.1 0, fun _ ↦ 7 / 10⟩, ⟨fun sy ↦ !(sy.1.1 0), fun _ ↦ 3 / 10⟩]
        contTransCase := fun _ _ ↦
          [⟨fun w ↦ w.2.1 0, fun w ↦ w.1.2 0 + w.2.2 ⟨0, Nat.zero_lt_one⟩ - 1⟩,
            ⟨fun w ↦ !(w.2.1 0), fun w ↦ w.1.2 0 + w.2.2 ⟨0, Nat.zero_lt_one⟩⟩]
        rewardCase := fun _ ↦ completeWithBot
          [⟨fun z ↦ decide (-1 ≤ z.2.2 ⟨0, Nat.zero_lt_one⟩ ∧ z.2.2 ⟨0, Nat.zero_lt_one⟩ ≤ 1),
            fun z ↦ ((1 - (z.2.2 ⟨0, Nat.zero_lt_one⟩ - z.1.2 0) ^ 2 : ℝ) : EReal)⟩]
        discount := 1 / 2 } := rfl
@[simp] theorem symbolicBenchmarkHMDP_toFactoredHMDP :
    symbolicBenchmarkHMDP.toFactoredHMDP = benchmarkQuadraticHMDP := by
  rw [SymbolicHMDP.toFactoredHMDP_def, symbolicBenchmarkHMDP_def, benchmarkQuadraticHMDP_def]
  congr 1
  · funext i s u; rw [evalCaseTotal_def, evalCaseOpt_cons, evalCaseOpt_cons, evalCaseOpt_nil]
    dsimp only; by_cases hb : s.1 0 = true <;> simp [hb]
  · funext s b' u j; rw [evalCaseTotal_def, evalCaseOpt_cons, evalCaseOpt_cons, evalCaseOpt_nil]
    dsimp only; by_cases hb : b' 0 = true <;> simp [hb]
  · funext s s' u; rw [evalCaseEReal_completeWithBot, evalCaseEReal_cons, evalCaseEReal_nil]
    dsimp only; by_cases h : -1 ≤ u.2 ⟨0, Nat.zero_lt_one⟩ ∧ u.2 ⟨0, Nat.zero_lt_one⟩ ≤ 1 <;> simp
theorem symbolicBenchmarkHMDP_isSymbolicModel : symbolicBenchmarkHMDP.IsSymbolicModel := by
  rw [SymbolicHMDP.isSymbolicModel_iff, symbolicBenchmarkHMDP_toFactoredHMDP]
  exact ⟨benchmarkQuadraticHMDP_isStochasticHMDP,
    fun _ _ ↦ ⟨isMutuallyExclusive_two_compl _ _ _, isExhaustive_two_compl _ _ _⟩,
    fun _ _ ↦ ⟨isMutuallyExclusive_two_compl _ _ _, isExhaustive_two_compl _ _ _⟩,
    fun _ ↦ ⟨isMutuallyExclusive_completeWithBot (isMutuallyExclusive_singleton _),
      isExhaustive_completeWithBot _⟩⟩

/-- Quadratic box partition representing the horizon-`1` regressed Q-function of
`symbolicBenchmarkHMDP`. -/
def symbolicBenchmarkQ1Quad : List (QuadBoxBranch (HybridState 1 1)) :=
  [⟨fun _ ↦ true, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ -1, fun s ↦ 2 * s.2 0, fun s ↦ 1 - (s.2 0) ^ 2⟩]
theorem symbolicBenchmarkQ1Quad_def :
    symbolicBenchmarkQ1Quad =
      [⟨fun _ ↦ true, fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ -1, fun s ↦ 2 * s.2 0,
        fun s ↦ 1 - (s.2 0) ^ 2⟩] := rfl

/-- End-to-end continuous-action SDP verification on `symbolicBenchmarkHMDP`: `symbolicContMaxQuad`
applied to the horizon-`1` quadratic Q-partition recovers `benchmarkQuadraticHMDP.valueIter 1` at
every hybrid state `s` and achieves optimal value `1` at `benchmarkOriginState`. -/
theorem evalCaseEReal_symbolicBenchmarkV1 :
    (∀ s : HybridState 1 1,
      evalCaseEReal (symbolicContMaxQuad symbolicBenchmarkQ1Quad) s =
        benchmarkQuadraticHMDP.valueIter 1 s) ∧
      evalCaseEReal (symbolicContMaxQuad symbolicBenchmarkQ1Quad) benchmarkOriginState =
        (1 : EReal) := by
  have hB_me : IsMutuallyExclusive (quadBoxToCaseStmt symbolicBenchmarkQ1Quad) := by
    rw [quadBoxToCaseStmt_def, symbolicBenchmarkQ1Quad_def, List.map_singleton]
    exact isMutuallyExclusive_singleton _
  let M := symbolicBenchmarkHMDP.toFactoredHMDP
  let idx0 : Fin (M.paramDim 0) := ⟨0, Nat.zero_lt_one⟩
  have hQ_eq : ∀ (s : HybridState 1 1) (y : Fin (M.paramDim 0) → ℝ),
      evalCaseEReal (quadBoxToCaseStmt symbolicBenchmarkQ1Quad) (s, y idx0) =
        M.bellmanQ 0 0 s y := fun s y ↦ by
    let yval : ℝ := y idx0
    refine Eq.trans ?_ (bellmanQ_one_bool M 0 0 s y).symm
    rw [quadBoxToCaseStmt_def, symbolicBenchmarkQ1Quad_def, List.map_singleton, evalCaseEReal_cons,
      evalCaseEReal_nil, QuadBoxBranch.toCaseBranch_def]
    simp only [Bool.true_and, Pi.zero_apply, mul_zero, add_zero]
    dsimp only [M, SymbolicHMDP.toFactoredHMDP, symbolicBenchmarkHMDP]
    rw [evalCaseTotal_def, evalCaseOpt_cons, evalCaseOpt_cons, evalCaseOpt_nil,
      evalCaseEReal_completeWithBot, evalCaseEReal_cons, evalCaseEReal_nil,
      evalCaseEReal_completeWithBot, evalCaseEReal_cons, evalCaseEReal_nil]
    let rew : EReal :=
      if decide (-1 ≤ yval ∧ yval ≤ 1) = true then ((1 - (yval - s.2 0) ^ 2 : ℝ) : EReal) else ⊥
    change (if decide (-1 ≤ yval ∧ yval ≤ 1) = true then
        ((-1 * yval ^ 2 + 2 * s.2 0 * yval + (1 - s.2 0 ^ 2) : ℝ) : EReal) else ⊥) =
      (((if s.1 0 = true then some (7 / 10 : ℝ)
          else if (!s.1 0) = true then some (3 / 10 : ℝ) else none).getD 0 : ℝ) : EReal) * rew +
      ((1 - (if s.1 0 = true then some (7 / 10 : ℝ)
          else if (!s.1 0) = true then some (3 / 10 : ℝ) else none).getD 0 : ℝ) : EReal) * rew
    dsimp only [rew]
    by_cases hy : -1 ≤ yval ∧ yval ≤ 1
    · rw [decide_eq_true hy]; cases s.1 0 <;> simp <;> norm_cast <;> ring
    · rw [decide_eq_false hy]; cases s.1 0
      · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Option.getD_some]
        rw [EReal.coe_mul_bot_of_pos (by norm_num), EReal.bot_add]
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]
        rw [EReal.coe_mul_bot_of_pos (by norm_num), EReal.bot_add]
  have hmain : ∀ s : HybridState 1 1,
      evalCaseEReal (symbolicContMaxQuad symbolicBenchmarkQ1Quad) s =
        benchmarkQuadraticHMDP.valueIter 1 s := fun s ↦ by
    rw [← symbolicBenchmarkHMDP_toFactoredHMDP]
    change evalCaseEReal (symbolicContMaxQuad symbolicBenchmarkQ1Quad) s = M.valueIter 1 s
    have hv0 : M.valueIter 0 = 0 := funext (valueIter_zero _)
    rw [evalCaseEReal_symbolicContMaxQuad hB_me s, valueIter_succ, hv0, bellmanBackup_def]
    apply le_antisymm
    · refine iSup_le fun y₀ ↦ ?_
      let yvec : Fin (M.paramDim 0) → ℝ := fun _ ↦ y₀
      exact (hQ_eq s yvec).le.trans
        (le_iSup₂ (f := fun (k : Fin 1) (y : Fin (M.paramDim k) → ℝ) ↦ M.bellmanQ 0 k s y) 0 yvec)
    · refine iSup_le fun k ↦ iSup_le fun y ↦ ?_
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      let yconst : Fin (M.paramDim 0) → ℝ := fun _ ↦ y idx0
      have hy : y = yconst := funext fun j ↦ by
        have hj : j = idx0 := Fin.ext (Nat.lt_one_iff.mp j.2)
        subst hj; rfl
      rw [hy]
      exact (hQ_eq s yconst).symm.le.trans
        (le_iSup (fun y₀ ↦ evalCaseEReal (quadBoxToCaseStmt symbolicBenchmarkQ1Quad) (s, y₀))
          (y idx0))
  exact ⟨hmain, (hmain benchmarkOriginState).trans benchmarkQuadraticHMDP_valueIter_one⟩

/-- Symbolic conditional probability factor `P(b'_i | s, b', a_k(y))` dispatching on `b' i`. -/
def boolOutcomeFactor {n m p : ℕ} (S : SymbolicHMDP n m p) (i : Fin n) (k : Fin p) :
    CaseStmt (TransBoolDom n m (S.paramDim k)) EReal :=
  caseRestrict (fun w ↦ w.2.1 i) (cpfTrueCase S i k) ++
    caseRestrict (fun w ↦ !(w.2.1 i)) (cpfFalseCase S i k)
theorem boolOutcomeFactor_def {n m p : ℕ} (S : SymbolicHMDP n m p) (i : Fin n) (k : Fin p) :
    boolOutcomeFactor S i k =
      caseRestrict (fun w ↦ w.2.1 i) (cpfTrueCase S i k) ++
        caseRestrict (fun w ↦ !(w.2.1 i)) (cpfFalseCase S i k) := rfl

/-- Literal transcription of the boolean marginalization step with unprimed `\vec{b}` substituted in
place of `\vec{b}'` inside the `b'_i = 0` probability factor. -/
def literalBoolSumCoord {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p) (i : Fin n)
    (Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal) :
    CaseStmt (TransBoolDom n m (S.paramDim k)) EReal :=
  caseAddEReal
    (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
        (w.1, Function.update w.2.1 i true, w.2.2)) (caseMulEReal (boolOutcomeFactor S i k) Q))
    (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
        (w.1, Function.update w.2.1 i false, w.2.2))
      (caseMulEReal (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, w.1.1, w.2.2))
        (boolOutcomeFactor S i k)) Q))
theorem literalBoolSumCoord_def {n m p : ℕ} (S : SymbolicHMDP n m p) (k : Fin p) (i : Fin n)
    (Q : CaseStmt (TransBoolDom n m (S.paramDim k)) EReal) :
    literalBoolSumCoord S k i Q =
      caseAddEReal
        (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
            (w.1, Function.update w.2.1 i true, w.2.2)) (caseMulEReal (boolOutcomeFactor S i k) Q))
        (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦
            (w.1, Function.update w.2.1 i false, w.2.2))
          (caseMulEReal (caseSubst (fun w : TransBoolDom n m (S.paramDim k) ↦ (w.1, w.1.1, w.2.2))
            (boolOutcomeFactor S i k)) Q)) := rfl

private theorem evalCaseEReal_literalBoolSumCoord_origin
    {Q : CaseStmt (TransBoolDom 1 1 (symbolicBenchmarkHMDP.paramDim 0)) EReal}
    (hQ_ex : IsExhaustive Q)
    (hQ_val : ∀ b', evalCaseEReal Q (benchmarkOriginState, b', fun _ ↦ 0) = 1) :
    evalCaseEReal (literalBoolSumCoord symbolicBenchmarkHMDP 0 0 Q)
      (benchmarkOriginState, fun _ ↦ false, fun _ ↦ 0) = ((7 / 5 : ℝ) : EReal) := by
  let y0 : Fin (symbolicBenchmarkHMDP.paramDim 0) → ℝ := fun _ ↦ 0
  have hS := symbolicBenchmarkHMDP_isSymbolicModel
  have hbo_ex : IsExhaustive (boolOutcomeFactor symbolicBenchmarkHMDP 0 0) := fun w ↦ by
    rw [boolOutcomeFactor_def]; cases hb : w.2.1 0
    · obtain ⟨c, hc, hcg⟩ := isExhaustive_cpfFalseCase hS 0 0 w
      exact ⟨⟨fun w' ↦ c.guard w' && !(w'.2.1 0), c.val⟩,
        List.mem_append_right _ (by rw [caseRestrict_def]; exact List.mem_map_of_mem hc),
        by simp [hb, hcg]⟩
    · obtain ⟨c, hc, hcg⟩ := isExhaustive_cpfTrueCase hS 0 0 w
      exact ⟨⟨fun w' ↦ c.guard w' && w'.2.1 0, c.val⟩,
        List.mem_append_left _ (by rw [caseRestrict_def]; exact List.mem_map_of_mem hc),
        by simp [hb, hcg]⟩
  have hcpf : symbolicBenchmarkHMDP.toFactoredHMDP.boolCPF 0 benchmarkOriginState ⟨0, y0⟩ =
      (7 / 10 : ℝ) := by
    dsimp only [SymbolicHMDP.toFactoredHMDP, symbolicBenchmarkHMDP, y0]
    rw [evalCaseTotal_def, evalCaseOpt_cons, benchmarkOriginState_def]
    dsimp only; norm_num
  have hbo_true : ∀ b' : Fin 1 → Bool, b' 0 = true →
      evalCaseEReal (boolOutcomeFactor symbolicBenchmarkHMDP 0 0)
        (benchmarkOriginState, b', y0) = ((7 / 10 : ℝ) : EReal) := by
    intro b' hb'
    have hcpf_eq := evalCaseEReal_cpfTrueCase hS 0 0 benchmarkOriginState b' y0
    rw [boolOutcomeFactor_def, evalCaseEReal_def, evalCaseOpt_append, evalCaseOpt_caseRestrict]
    simp only [hb', ↓reduceIte]
    have hsome := (isSome_evalCaseOpt_iff _ (benchmarkOriginState, b', y0)).mpr
      (isExhaustive_cpfTrueCase hS 0 0 _)
    rw [evalCaseEReal_def] at hcpf_eq
    cases ho : evalCaseOpt (cpfTrueCase symbolicBenchmarkHMDP 0 0)
        (benchmarkOriginState, b', y0) with
    | none => simp [ho] at hsome
    | some v =>
      rw [Option.some_or]; simp only [ho] at hcpf_eq
      exact hcpf_eq.trans (by rw [hcpf])
  rw [literalBoolSumCoord_def, evalCaseEReal_caseAddEReal, evalCaseEReal_caseSubst,
    evalCaseEReal_caseSubst, evalCaseEReal_caseMulEReal_of_isExhaustive hbo_ex hQ_ex,
    evalCaseEReal_caseMulEReal_of_isExhaustive (isExhaustive_caseSubst _ hbo_ex) hQ_ex,
    evalCaseEReal_caseSubst]; dsimp only
  rw [hbo_true _ (by simp : Function.update (fun _ : Fin 1 ↦ false) 0 true 0 = true),
    hbo_true benchmarkOriginState.1 (by rw [benchmarkOriginState_def]),
    hQ_val _, hQ_val _, mul_one]; norm_cast; norm_num

/-- Counterexample on the stochastic `IsSymbolicModel` carrier `symbolicBenchmarkHMDP`: at
`benchmarkOriginState` (`b_0 = true`) and action `y = 0` (unit reward `1`, continuation value `0`),
`regressCase` (`sumOutBoolCoord`) evaluates to the exact normalized `bellmanQ` value `1`, whereas
`literalBoolSumCoord` evaluates to `7 / 5 ≠ 1`. -/
theorem literalBoolSum_counterexample :
    let Q := regressContStep symbolicBenchmarkHMDP 0 (zeroValueCase 1 1)
    let y0 : Fin (symbolicBenchmarkHMDP.paramDim 0) → ℝ := fun _ ↦ 0
    evalCaseEReal (regressCase symbolicBenchmarkHMDP 0 (zeroValueCase 1 1))
        (benchmarkOriginState, y0) = (1 : EReal) ∧
      evalCaseEReal (literalBoolSumCoord symbolicBenchmarkHMDP 0 0 Q)
        (benchmarkOriginState, fun _ ↦ false, y0) = ((7 / 5 : ℝ) : EReal) ∧
      evalCaseEReal (literalBoolSumCoord symbolicBenchmarkHMDP 0 0 Q)
        (benchmarkOriginState, fun _ ↦ false, y0) ≠
        evalCaseEReal (regressCase symbolicBenchmarkHMDP 0 (zeroValueCase 1 1))
          (benchmarkOriginState, y0) := by
  intro Q y0
  have hS := symbolicBenchmarkHMDP_isSymbolicModel
  have hrew : ∀ s', symbolicBenchmarkHMDP.toFactoredHMDP.reward benchmarkOriginState s' ⟨0, y0⟩ =
      (1 : EReal) := fun s' ↦ by
    dsimp only [SymbolicHMDP.toFactoredHMDP, symbolicBenchmarkHMDP, y0]
    rw [evalCaseEReal_completeWithBot, evalCaseEReal_cons, evalCaseEReal_nil,
      benchmarkOriginState_def]
    dsimp only; norm_num
  have hcpf : symbolicBenchmarkHMDP.toFactoredHMDP.boolCPF 0 benchmarkOriginState ⟨0, y0⟩ =
      (7 / 10 : ℝ) := by
    dsimp only [SymbolicHMDP.toFactoredHMDP, symbolicBenchmarkHMDP, y0]
    rw [evalCaseTotal_def, evalCaseOpt_cons, benchmarkOriginState_def]
    dsimp only; norm_num
  have hreg : evalCaseEReal (regressCase symbolicBenchmarkHMDP 0 (zeroValueCase 1 1))
      (benchmarkOriginState, y0) = (1 : EReal) := by
    refine (evalCaseEReal_regressCase hS 0 (zeroValueCase 1 1) benchmarkOriginState y0).trans ?_
    refine (bellmanQ_one_bool symbolicBenchmarkHMDP.toFactoredHMDP
      (evalCaseEReal (zeroValueCase 1 1)) 0 benchmarkOriginState y0).trans ?_
    simp only [evalCaseEReal_zeroValueCase, mul_zero, add_zero, hcpf, hrew, mul_one]
    norm_cast; norm_num
  have hQ_val : ∀ b' : Fin 1 → Bool, evalCaseEReal Q (benchmarkOriginState, b', y0) = 1 := by
    intro b'; dsimp only [Q]
    rw [evalCaseEReal_regressContStep hS, evalCaseEReal_zeroValueCase, mul_zero, add_zero, hrew]
  have hlit := evalCaseEReal_literalBoolSumCoord_origin
    (isExhaustive_regressContStep hS 0 (zeroValueCase 1 1)) hQ_val
  exact ⟨hreg, hlit, by rw [hlit, hreg]; norm_cast; norm_num⟩

/-- Concrete discrete-action stochastic inventory control symbolic HMDP (`DAIC`) with `1` boolean
demand variable (`7/10` vs `3/10`), `1` continuous stock variable `x ∈ [0, 500]`, `2` discrete
order actions (`0` vs `200` units), capacity guard `⊥` outside `[0, 500]`, and discount `9/10`. -/
def symbolicInventoryDAHMDP : SymbolicHMDP 1 1 2 where
  paramDim := fun _ ↦ 0
  boolCPFCase := fun _ _ ↦
    [⟨fun sy ↦ sy.1.1 0, fun _ ↦ 7 / 10⟩, ⟨fun sy ↦ !(sy.1.1 0), fun _ ↦ 3 / 10⟩]
  contTransCase := fun _ k ↦
    let ord : ℝ := if k = 0 then 0 else 200
    [⟨fun w ↦ w.2.1 0, fun w ↦ w.1.2 0 + ord - 150⟩,
      ⟨fun w ↦ !(w.2.1 0), fun w ↦ w.1.2 0 + ord - 50⟩]
  rewardCase := fun k ↦
    let ord : ℝ := if k = 0 then 0 else 200
    completeWithBot
      [⟨fun z ↦ decide (0 ≤ z.1.2 0 ∧ z.1.2 0 ≤ 500 ∧ 0 ≤ z.2.1.2 0 ∧ z.2.1.2 0 ≤ 500),
        fun z ↦ (((if z.1.1 0 then min (z.1.2 0) 150 else min (z.1.2 0) 50) -
          (1 / 10) * ord - (1 / 20) * z.1.2 0 : ℝ) : EReal)⟩]
  discount := 9 / 10
theorem symbolicInventoryDAHMDP_def :
    symbolicInventoryDAHMDP =
      { paramDim := fun _ ↦ 0
        boolCPFCase := fun _ _ ↦
          [⟨fun sy ↦ sy.1.1 0, fun _ ↦ 7 / 10⟩, ⟨fun sy ↦ !(sy.1.1 0), fun _ ↦ 3 / 10⟩]
        contTransCase := fun _ k ↦
          let ord : ℝ := if k = 0 then 0 else 200
          [⟨fun w ↦ w.2.1 0, fun w ↦ w.1.2 0 + ord - 150⟩,
            ⟨fun w ↦ !(w.2.1 0), fun w ↦ w.1.2 0 + ord - 50⟩]
        rewardCase := fun k ↦
          let ord : ℝ := if k = 0 then 0 else 200
          completeWithBot
            [⟨fun z ↦ decide (0 ≤ z.1.2 0 ∧ z.1.2 0 ≤ 500 ∧ 0 ≤ z.2.1.2 0 ∧ z.2.1.2 0 ≤ 500),
              fun z ↦ (((if z.1.1 0 then min (z.1.2 0) 150 else min (z.1.2 0) 50) -
                (1 / 10) * ord - (1 / 20) * z.1.2 0 : ℝ) : EReal)⟩]
        discount := 9 / 10 } := rfl
theorem symbolicInventoryDAHMDP_discrete (k : Fin 2) :
    symbolicInventoryDAHMDP.toFactoredHMDP.IsDiscreteAction k := by rw [isDiscreteAction_iff]; rfl
theorem symbolicInventoryDAHMDP_isSymbolicModel : symbolicInventoryDAHMDP.IsSymbolicModel := by
  rw [SymbolicHMDP.isSymbolicModel_iff]
  refine ⟨?_, fun _ _ ↦ ⟨isMutuallyExclusive_two_compl _ _ _, isExhaustive_two_compl _ _ _⟩,
    fun _ _ ↦ ⟨isMutuallyExclusive_two_compl _ _ _, isExhaustive_two_compl _ _ _⟩,
    fun _ ↦ ⟨isMutuallyExclusive_completeWithBot (isMutuallyExclusive_singleton _),
      isExhaustive_completeWithBot _⟩⟩
  rw [isStochasticHMDP_iff]
  refine ⟨by norm_num [symbolicInventoryDAHMDP_def], by norm_num [symbolicInventoryDAHMDP_def],
    fun i s u ↦ ?_⟩
  dsimp only [SymbolicHMDP.toFactoredHMDP, symbolicInventoryDAHMDP]
  rw [evalCaseTotal_def, evalCaseOpt_cons, evalCaseOpt_cons, evalCaseOpt_nil]; dsimp only
  by_cases hb : s.1 0 = true <;> simp [hb] <;> norm_num

/-- Multi-horizon optimal value and greedy policy verification on `symbolicInventoryDAHMDP`. -/
theorem symbolicInventoryDAHMDP_optimal_vi (H : ℕ) (s : HybridState 1 1) :
    evalCaseEReal (symbolicVIDiscrete symbolicInventoryDAHMDP symbolicInventoryDAHMDP_discrete H)
        s = symbolicInventoryDAHMDP.toFactoredHMDP.valueIter H s ∧
      symbolicInventoryDAHMDP.toFactoredHMDP.policyReturn H
          (symbolicGreedyPolicySeq symbolicInventoryDAHMDP symbolicInventoryDAHMDP_discrete H) s =
        symbolicInventoryDAHMDP.toFactoredHMDP.valueIter H s := by
  have hS := symbolicInventoryDAHMDP_isSymbolicModel
  have hvi := evalCaseEReal_symbolicVIDiscrete hS symbolicInventoryDAHMDP_discrete H s
  exact ⟨hvi, ((policyReturn_symbolicGreedyPolicySeq_eq_valueIter hS
    symbolicInventoryDAHMDP_discrete H s).1).trans hvi⟩

end

end Papers.arxiv_2511_02093
