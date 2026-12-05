module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Lo Bianco, Willem van Jaarsveld,
   Jeroen Middelhuis, Luca Begnardi, Remco Dijkman, "Automated decision-making for dynamic task
   assignment at scale", arXiv:2504.19933 (v1), https://arxiv.org/abs/2504.19933. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy

/-!
# Observation Markov Decision Process and Trajectory Value Functions

Formalizes Section 4.1 and the MDP value-function equations of Section 4.3 of `arXiv:2504.19933v1`
(*DTAP as a Markov Decision Process* and *Actor and Critic Neural Networks*) under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers (`ProbabilityTheory.MDP`, `PMF`, and
`MeasureTheory.Measure`):

- **Observation MDP**: tuple `ObservationMDP (O, A, P, R, γ)` with discount factor `γ ∈ [0, 1]`
  (`\label{def:mdp}`).
- **Trajectory state- and action-value functions**: genuine Ionescu–Tulcea trajectory expectations
  `ObservationMDP.valueFunction` (`V^π(o)`, `\label{value_function}`) and
  `ObservationMDP.actionValueFunction` (`Q^π(o, a)`, `\label{action_value_function}`), defined
  via `ProbabilityTheory.MDP.trajMeasure` and `forceFirstAction`.
- **Bellman equations and Banach fixed-point identifications**: exact one-step Bellman identity
  `Q^π(o, a) = R(o, a) + γ ∑_{o'} P(o' | o, a) V^π(o')`, action-averaging law
  `V^π(o) = ∑_a π(a | o) Q^π(o, a)`, and coincidences with `ProbabilityTheory.randPolicyValue`,
  `ProbabilityTheory.bellmanActionVal`, and `ProbabilityTheory.policyValue` for `γ < 1`.

## Main declarations

- `Papers.«arxiv-2504.19933».ObservationMDP`, `Papers.«arxiv-2504.19933».forceFirstAction`.
- `Papers.«arxiv-2504.19933».ObservationMDP.valueFunction`,
  `Papers.«arxiv-2504.19933».ObservationMDP.actionValueFunction`.
- `Papers.«arxiv-2504.19933».ObservationMDP.valueFunction_eq_randPolicyValue`,
  `Papers.«arxiv-2504.19933».ObservationMDP.actionValueFunction_eq_reward_add_discount_sum`,
  `Papers.«arxiv-2504.19933».ObservationMDP.actionValueFunction_eq_bellmanActionVal`,
  `Papers.«arxiv-2504.19933».ObservationMDP.valueFunction_eq_sum_actionValueFunction`,
  `Papers.«arxiv-2504.19933».ObservationMDP.valueFunction_pure_eq_actionValueFunction`,
  `Papers.«arxiv-2504.19933».ObservationMDP.valueFunction_pure_eq_policyValue`,
  `Papers.«arxiv-2504.19933».ObservationMDP.actionValueFunction_pure_eq_policyValue`.

## Source correspondence

Corresponds to `04_method.tex` (`arXiv:2504.19933v1`, L16–52,
L107–120):
- `\label{def:mdp}` (`04_method.tex:21-31`): `ObservationMDP`.
- `\label{action_value_function}`, `\label{value_function}` (`04_method.tex:109-120`):
  `forceFirstAction`, `ObservationMDP.valueFunction`, `ObservationMDP.actionValueFunction`, and
  the Bellman / fixed-point theorems.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

universe u v

/-! ### 1. Observation MDP and Trajectory Value Functions
(`\label{def:mdp}`, `\label{action_value_function}`, `\label{value_function}`) -/

/-- Observation-based Markov Decision Process tuple `(O, A, P, R, γ)` with observation space `O`,
action space `A`, transition kernel `P( · | o, a)`, immediate reward `R(o, a)`, and discount
factor `γ ∈ [0, 1]`. -/
@[ext]
structure ObservationMDP (O : Type u) (A : Type v) where
  /-- State-transition probability kernel `P( · | o, a) : PMF O`. -/
  trans : O → A → PMF O
  /-- Immediate reward `R(o, a)` received after taking action `a` in observation `o`. -/
  reward : O → A → ℝ
  /-- Discount factor `γ` weighting future rewards. -/
  discount : ℝ
  /-- Nonnegativity `0 ≤ γ` of the discount factor. -/
  discount_nonneg : 0 ≤ discount
  /-- Upper bound `γ ≤ 1` of the discount factor. -/
  discount_le_one : discount ≤ 1

/-- History-dependent policy playing `PMF.pure a₀` at `t = 0` and following stationary policy `π`
on `h.lastState` at every subsequent step `t + 1`. -/
def forceFirstAction {O A : Type u}
    (π : MDP.StationaryPolicy O A) (a₀ : A) : MDP.HistoryPolicy O A
  | 0, _ => PMF.pure a₀
  | _ + 1, h => π h.lastState

@[simp, grind =] lemma forceFirstAction_zero {O A : Type u}
    (π : MDP.StationaryPolicy O A) (a₀ : A) (h : MDP.History O A 0) :
    forceFirstAction π a₀ 0 h = PMF.pure a₀ := (rfl)

@[simp, grind =] lemma forceFirstAction_succ {O A : Type u}
    (π : MDP.StationaryPolicy O A) (a₀ : A) (t : ℕ) (h : MDP.History O A (t + 1)) :
    forceFirstAction π a₀ (t + 1) h = π h.lastState := (rfl)

section PurePrefixHelpers

private def histStagePair {O A : Type u} (t : ℕ) (H : MDP.History O A (t + 1)) : O × A :=
  (MDP.History.lastState H.1, H.2.1)

private lemma lastState_trajToHistory {O A : Type u} :
    ∀ (t : ℕ) (ω : ℕ → O × A), (MDP.trajToHistory t ω).lastState = (ω t).1
  | 0, _ => rfl
  | _ + 1, _ => rfl

private lemma histStagePair_trajToHistory {O A : Type u} (t : ℕ) (ω : ℕ → O × A) :
    histStagePair t (MDP.trajToHistory (t + 1) ω) = ω t := by
  simp [histStagePair, lastState_trajToHistory]

private lemma pure_map_eq {α β : Type*} (a : α) (f : α → β) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  rw [← PMF.bind_pure_comp, PMF.pure_bind]
  rfl

private lemma map_prefixPMF_succ {O A : Type u} {β : Type*}
    (P : O → A → PMF O) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ)
    (f : MDP.History O A (t + 1) → β) :
    (MDP.prefixPMF P π_hist o (t + 1)).map f =
      (MDP.prefixPMF P π_hist o t).bind fun h ↦
        (π_hist t h).bind fun a ↦ (P h.lastState a).map fun o' ↦ f (h, a, o') := by
  rw [MDP.prefixPMF_succ]
  refine (@PMF.map_bind (MDP.History O A t) (MDP.History O A (t + 1)) β
    (MDP.prefixPMF P π_hist o t)
    (fun h ↦ (π_hist t h).bind fun a ↦ (P h.lastState a).map fun o' ↦ (h, a, o')) f).trans ?_
  refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
  refine (@PMF.map_bind A (MDP.History O A (t + 1)) β (π_hist t h)
    (fun a ↦ (P h.lastState a).map fun o' ↦ (h, a, o')) f).trans ?_
  refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
  exact @PMF.map_comp O (MDP.History O A (t + 1)) β (fun o' ↦ (h, a, o')) (P h.lastState a) f

private lemma map_histStagePair_prefixPMF_succ {O A : Type u}
    (P : O → A → PMF O) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ) :
    (MDP.prefixPMF P π_hist o (t + 1)).map (histStagePair t) =
      (MDP.prefixPMF P π_hist o t).bind fun h ↦
        (π_hist t h).map fun a ↦ (h.lastState, a) := by
  rw [map_prefixPMF_succ]
  refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
  rw [← PMF.bind_pure_comp]
  exact PMF.bind_const (P h.lastState a) (PMF.pure (h.lastState, a))

private lemma map_lastState_prefixPMF_succ {O A : Type u}
    (P : O → A → PMF O) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ) :
    (MDP.prefixPMF P π_hist o (t + 1)).map MDP.History.lastState =
      (MDP.prefixPMF P π_hist o t).bind fun h ↦
        (π_hist t h).bind fun a ↦ P h.lastState a := by
  rw [map_prefixPMF_succ]
  refine congrArg (PMF.bind _) (funext fun h ↦ ?_)
  refine congrArg (PMF.bind _) (funext fun a ↦ ?_)
  have hid : (fun o' : O ↦ MDP.History.lastState (t := t + 1) (h, a, o')) = id :=
    funext fun o' ↦ MDP.History.lastState_succ h a o'
  rw [hid, PMF.map_id]

private lemma map_lastState_forceFirstAction {O A : Type u}
    (P : O → A → PMF O) (π : MDP.StationaryPolicy O A) (o : O) (a₀ : A) :
    ∀ m : ℕ,
      (MDP.prefixPMF P (forceFirstAction π a₀) o (m + 1)).map MDP.History.lastState =
        (P o a₀).bind fun o' ↦
          (MDP.prefixPMF P π.toHistoryPolicy o' m).map MDP.History.lastState
  | 0 => by
      let h₀ : MDP.History O A 0 := o
      rw [map_lastState_prefixPMF_succ, MDP.prefixPMF_zero]
      refine (PMF.pure_bind h₀ (fun h : MDP.History O A 0 ↦
        (forceFirstAction π a₀ 0 h).bind fun a ↦ P h.lastState a)).trans ?_
      rw [forceFirstAction_zero, PMF.pure_bind, MDP.History.lastState_zero]
      symm
      refine Eq.trans (congrArg (PMF.bind (P o a₀)) (funext fun o' ↦ ?_)) (PMF.bind_pure _)
      let h₀' : MDP.History O A 0 := o'
      rw [MDP.prefixPMF_zero]
      exact (pure_map_eq h₀' MDP.History.lastState).trans
        (congrArg PMF.pure (MDP.History.lastState_zero o'))
  | m + 1 => by
      have step : ∀ (k : ℕ) (π_h : MDP.HistoryPolicy O A) (x : O),
          (∀ h : MDP.History O A k, π_h k h = π h.lastState) →
          (MDP.prefixPMF P π_h x (k + 1)).map MDP.History.lastState =
            ((MDP.prefixPMF P π_h x k).map MDP.History.lastState).bind
              fun s ↦ (π s).bind fun a ↦ P s a := fun k π_h x hpol ↦ by
        rw [map_lastState_prefixPMF_succ, PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun h ↦ by simp [hpol h])
      rw [step (m + 1) (forceFirstAction π a₀) o (fun _ ↦ rfl),
        map_lastState_forceFirstAction P π o a₀ m, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun o' ↦
        (step m π.toHistoryPolicy o' (fun _ ↦ rfl)).symm)

private lemma map_histStagePair_forceFirstAction_succ {O A : Type u}
    (P : O → A → PMF O) (π : MDP.StationaryPolicy O A) (o : O) (a₀ : A) (m : ℕ) :
    (MDP.prefixPMF P (forceFirstAction π a₀) o (m + 2)).map (histStagePair (m + 1)) =
      (P o a₀).bind fun o' ↦
        (MDP.prefixPMF P π.toHistoryPolicy o' (m + 1)).map (histStagePair m) := by
  have step : ∀ (k : ℕ) (π_h : MDP.HistoryPolicy O A) (x : O),
      (∀ h : MDP.History O A k, π_h k h = π h.lastState) →
      (MDP.prefixPMF P π_h x (k + 1)).map (histStagePair k) =
        ((MDP.prefixPMF P π_h x k).map MDP.History.lastState).bind
          fun s ↦ (π s).map fun a ↦ (s, a) := fun k π_h x hpol ↦ by
    rw [map_histStagePair_prefixPMF_succ, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun h ↦ by simp [hpol h])
  rw [step (m + 1) (forceFirstAction π a₀) o (fun _ ↦ rfl),
    map_lastState_forceFirstAction P π o a₀ m, PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun o' ↦
    (step m π.toHistoryPolicy o' (fun _ ↦ rfl)).symm)

private lemma sum_toReal_bind_mul_fin {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    ∑ b : β, ((p.bind q) b).toReal * f b =
      ∑ a : α, (p a).toReal * ∑ b : β, (q a b).toReal * f b := by
  have hcoord : ∀ b : β, ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hcoord, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _

private lemma stageRewardBound {O A : Type*} [Finite O] [Finite A] (R : O → A → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ o a, |R o a| ≤ B := by
  cases nonempty_fintype O; cases nonempty_fintype A
  exact ⟨∑ o : O, ∑ a : A, |R o a|,
    Finset.sum_nonneg fun o _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg (R o a),
    fun o a ↦
      (Finset.single_le_sum (fun a' _ ↦ abs_nonneg (R o a')) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (fun o' _ ↦
          Finset.sum_nonneg fun a' _ ↦ abs_nonneg (R o' a')) (Finset.mem_univ o))⟩

private lemma summable_stageExpectation {O A : Type u} [Fintype O] [Fintype A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π_hist : MDP.HistoryPolicy O A) (o : O) :
    Summable (fun t : ℕ ↦ M.discount ^ t *
      ∑ sa : O × A,
        (((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)) sa).toReal *
          M.reward sa.1 sa.2) := by
  obtain ⟨B, _, hR⟩ := stageRewardBound M.reward
  refine ((summable_geometric_of_lt_one M.discount_nonneg hγ₁).mul_right B).of_norm_bounded
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg t)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    (pow_nonneg M.discount_nonneg t)
  simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (Finset.sum_le_sum fun sa _ ↦
    mul_le_mul_of_nonneg_left (hR sa.1 sa.2) ENNReal.toReal_nonneg).trans_eq
      (by
        have hsum : ∑ sa, ((PMF.map (histStagePair t)
            (MDP.prefixPMF M.trans π_hist o (t + 1))) sa).toReal = 1 :=
          (PMF.isProbDist_toProbDist _).sum_eq_one
        rw [← Finset.sum_mul, hsum, one_mul])

end PurePrefixHelpers

section ObservationMDPValues

variable {O A : Type u} [MeasurableSpace O] [MeasurableSpace A]
  [MeasurableSingletonClass O] [MeasurableSingletonClass A]

/-- State-value function `V^π(o) = E[∑_{t=0}^∞ γ^t R(o_t, a_t) | o_0 = o, π]` defined as the
trajectory expectation of `MDP.discountedReturn` under `MDP.trajMeasure`. -/
def ObservationMDP.valueFunction [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O) : ℝ :=
  ∫ ω, MDP.discountedReturn M.reward M.discount ω
    ∂(MDP.trajMeasure M.trans π.toHistoryPolicy o)

lemma ObservationMDP.valueFunction_def [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) :
    M.valueFunction π = fun o ↦
      ∫ ω, MDP.discountedReturn M.reward M.discount ω
        ∂(MDP.trajMeasure M.trans π.toHistoryPolicy o) := (rfl)

@[simp, grind =] lemma ObservationMDP.valueFunction_apply [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O) :
    M.valueFunction π o =
      ∫ ω, MDP.discountedReturn M.reward M.discount ω
        ∂(MDP.trajMeasure M.trans π.toHistoryPolicy o) := (rfl)

/-- Action-value function `Q^π(o, a) = E[∑_{t=0}^∞ γ^t R(o_t, a_t) | o_0 = o, a_0 = a, π]`
defined as the trajectory expectation under `forceFirstAction π a` starting at `o`. -/
def ObservationMDP.actionValueFunction [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O) (a : A) : ℝ :=
  ∫ ω, MDP.discountedReturn M.reward M.discount ω
    ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o)

lemma ObservationMDP.actionValueFunction_def [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) :
    M.actionValueFunction π = fun o a ↦
      ∫ ω, MDP.discountedReturn M.reward M.discount ω
        ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) := (rfl)

@[simp, grind =] lemma ObservationMDP.actionValueFunction_apply [Countable O] [Countable A]
    (M : ObservationMDP O A) (π : MDP.StationaryPolicy O A) (o : O) (a : A) :
    M.actionValueFunction π o a =
      ∫ ω, MDP.discountedReturn M.reward M.discount ω
        ∂(MDP.trajMeasure M.trans (forceFirstAction π a) o) := (rfl)

private lemma map_eval_trajMeasure_eq_prefixPMF [Countable O] [Countable A]
    (P : O → A → PMF O) (π_hist : MDP.HistoryPolicy O A) (o : O) (t : ℕ) :
    (MDP.trajMeasure P π_hist o).map (fun ω ↦ ω t) =
      ((MDP.prefixPMF P π_hist o (t + 1)).map (histStagePair t)).toMeasure := by
  have hmeas : Measurable (histStagePair (O := O) (A := A) t) := measurable_of_countable _
  have hcomp : (fun ω : ℕ → O × A ↦ ω t) = histStagePair t ∘ MDP.trajToHistory (t + 1) :=
    funext fun ω ↦ (histStagePair_trajToHistory t ω).symm
  rw [hcomp, ← Measure.map_map hmeas (MDP.measurable_trajToHistory (t + 1)),
    MDP.map_trajMeasure_eq_prefixPMF P π_hist o (t + 1),
    ← PMF.toMeasure_map (histStagePair t) (MDP.prefixPMF P π_hist o (t + 1)) hmeas]

private lemma integral_discountedReturn_eq_tsum [Fintype O] [Fintype A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π_hist : MDP.HistoryPolicy O A) (o : O) :
    ∫ ω, MDP.discountedReturn M.reward M.discount ω ∂(MDP.trajMeasure M.trans π_hist o) =
      ∑' t : ℕ, M.discount ^ t *
        ∑ sa : O × A,
          (((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)) sa).toReal *
            M.reward sa.1 sa.2 := by
  obtain ⟨B, hB₀, hR⟩ := stageRewardBound M.reward
  let μ := MDP.trajMeasure M.trans π_hist o
  have haes : ∀ t : ℕ,
      AEStronglyMeasurable
        (fun ω : ℕ → O × A ↦ M.discount ^ t * M.reward (ω t).1 (ω t).2) μ := fun t ↦
    (measurable_const.mul ((measurable_of_countable (Function.uncurry M.reward)).comp
      (measurable_pi_apply t))).aestronglyMeasurable
  have hne : ∑' t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ ∂μ ≠ ∞ := by
    have hle : ∀ t : ℕ, ∫⁻ ω, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ ∂μ ≤
        ENNReal.ofReal (M.discount ^ t * B) := fun t ↦ by
      have hpt : ∀ ω : ℕ → O × A, ‖M.discount ^ t * M.reward (ω t).1 (ω t).2‖ₑ ≤
          ENNReal.ofReal (M.discount ^ t * B) := fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg t)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hR _ _) (pow_nonneg M.discount_nonneg t))
      exact (lintegral_mono hpt).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    have hsum_enn : (∑' t : ℕ, ENNReal.ofReal (M.discount ^ t * B)) =
        ENNReal.ofReal (∑' t : ℕ, M.discount ^ t * B) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg M.discount_nonneg t) hB₀)
        ((summable_geometric_of_lt_one M.discount_nonneg hγ₁).mul_right B)).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne ((tsum_le_tsum hle).trans_eq hsum_enn)
  rw [MDP.discountedReturn_def, integral_tsum haes hne]
  refine tsum_congr fun t ↦ ?_
  have hmeas : Measurable (fun sa : O × A ↦ M.discount ^ t * M.reward sa.1 sa.2) :=
    measurable_of_countable _
  have hmap : ∫ ω, M.discount ^ t * M.reward (ω t).1 (ω t).2 ∂μ =
      ∫ sa : O × A, M.discount ^ t * M.reward sa.1 sa.2
        ∂(((MDP.prefixPMF M.trans π_hist o (t + 1)).map (histStagePair t)).toMeasure) := by
    rw [← map_eval_trajMeasure_eq_prefixPMF M.trans π_hist o t,
      integral_map (measurable_pi_apply t).aemeasurable hmeas.aestronglyMeasurable]
  rw [hmap, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On finite observation and action spaces with `γ < 1`, `M.valueFunction π` coincides with the
Banach fixed point `ProbabilityTheory.randPolicyValue`. -/
theorem ObservationMDP.valueFunction_eq_randPolicyValue [Fintype O] [Fintype A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π : MDP.StationaryPolicy O A) (o : O) :
    M.valueFunction π o = randPolicyValue M.trans M.reward M.discount_nonneg hγ₁ π o :=
  MDP.integral_discountedReturn_stationary_eq_randPolicyValue
    M.trans M.reward M.discount_nonneg hγ₁ π o

/-- One-step Bellman decomposition `Q^π(o, a) = R(o, a) + γ ∑_{o'} P(o' | o, a) V^π(o')` of the
trajectory action-value function. -/
theorem ObservationMDP.actionValueFunction_eq_reward_add_discount_sum [Fintype O] [Finite A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π : MDP.StationaryPolicy O A) (o : O) (a : A) :
    M.actionValueFunction π o a =
      M.reward o a + M.discount * ∑ o' : O, (M.trans o a o').toReal * M.valueFunction π o' := by
  cases nonempty_fintype A
  classical
  let gStat : O → ℕ → ℝ := fun o' m ↦
    ∑ sa : O × A,
      (((MDP.prefixPMF M.trans π.toHistoryPolicy o' (m + 1)).map (histStagePair m)) sa).toReal *
        M.reward sa.1 sa.2
  rw [M.actionValueFunction_apply, integral_discountedReturn_eq_tsum M hγ₁ (forceFirstAction π a) o,
    (summable_stageExpectation M hγ₁ (forceFirstAction π a) o).tsum_eq_zero_add,
    pow_zero, one_mul]
  have hzero : ∑ sa : O × A,
      (((MDP.prefixPMF M.trans (forceFirstAction π a) o 1).map (histStagePair 0)) sa).toReal *
        M.reward sa.1 sa.2 = M.reward o a := by
    have hp0 : (MDP.prefixPMF M.trans (forceFirstAction π a) o 1).map (histStagePair 0) =
        PMF.pure (o, a) := by
      let h₀ : MDP.History O A 0 := o
      rw [map_histStagePair_prefixPMF_succ, MDP.prefixPMF_zero]
      refine (PMF.pure_bind h₀ (fun h : MDP.History O A 0 ↦
        (forceFirstAction π a 0 h).map fun a' ↦ (h.lastState, a'))).trans ?_
      rw [forceFirstAction_zero, pure_map_eq]
      exact congrArg (fun x ↦ PMF.pure (x, a)) (MDP.History.lastState_zero o)
    rw [hp0]
    simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  have hsucc : ∀ m : ℕ,
      ∑ sa : O × A, (((MDP.prefixPMF M.trans (forceFirstAction π a) o (m + 2)).map
          (histStagePair (m + 1))) sa).toReal * M.reward sa.1 sa.2 =
        ∑ o' : O, (M.trans o a o').toReal * gStat o' m := fun m ↦ by
    rw [map_histStagePair_forceFirstAction_succ, sum_toReal_bind_mul_fin]
  rw [hzero]; congr 1
  simp_rw [hsucc, pow_succ', mul_assoc]; rw [tsum_mul_left]; congr 1
  have hterm : (fun m : ℕ ↦ M.discount ^ m * ∑ o' : O, (M.trans o a o').toReal * gStat o' m) =
      fun m : ℕ ↦ ∑ o' : O, (M.trans o a o').toReal * (M.discount ^ m * gStat o' m) := by
    ext m; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm, Summable.tsum_finsetSum (fun o' _ ↦
    (summable_stageExpectation M hγ₁ π.toHistoryPolicy o').mul_left (M.trans o a o').toReal)]
  refine Finset.sum_congr rfl fun o' _ ↦ ?_
  rw [tsum_mul_left, M.valueFunction_apply,
    integral_discountedReturn_eq_tsum M hγ₁ π.toHistoryPolicy o']

/-- Identification of `M.actionValueFunction π` with `ProbabilityTheory.bellmanActionVal`
evaluated on `M.valueFunction π`. -/
theorem ObservationMDP.actionValueFunction_eq_bellmanActionVal [Fintype O] [Finite A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π : MDP.StationaryPolicy O A) (o : O) (a : A) :
    M.actionValueFunction π o a =
      bellmanActionVal M.trans M.reward M.discount (M.valueFunction π) o a := by
  rw [M.actionValueFunction_eq_reward_add_discount_sum hγ₁ π o a, bellmanActionVal_def]

/-- Action-averaging relation `V^π(o) = ∑_a π(a | o) Q^π(o, a)` between state and action values. -/
theorem ObservationMDP.valueFunction_eq_sum_actionValueFunction [Finite O] [Fintype A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1)
    (π : MDP.StationaryPolicy O A) (o : O) :
    M.valueFunction π o = ∑ a : A, (π o a).toReal * M.actionValueFunction π o a := by
  cases nonempty_fintype O
  simp_rw [M.actionValueFunction_eq_bellmanActionVal hγ₁ π o, ← randPolicyBellmanOp_apply,
    funext (M.valueFunction_eq_randPolicyValue hγ₁ π)]
  exact (congr_fun
    (randPolicyBellmanOp_randPolicyValue M.trans M.reward M.discount_nonneg hγ₁ π) o).symm

/-- Under a deterministic stationary policy `o' ↦ PMF.pure (π_det o')`, `V^π(o)` equals
`Q^π(o, π_det(o))`. -/
theorem ObservationMDP.valueFunction_pure_eq_actionValueFunction [Countable O] [Countable A]
    (M : ObservationMDP O A) (π_det : O → A) (o : O) :
    M.valueFunction (fun o' ↦ PMF.pure (π_det o')) o =
      M.actionValueFunction (fun o' ↦ PMF.pure (π_det o')) o (π_det o) := by
  let π : MDP.StationaryPolicy O A := fun o' ↦ PMF.pure (π_det o')
  have htraj : MDP.trajMeasure M.trans π.toHistoryPolicy o =
      MDP.trajMeasure M.trans (forceFirstAction π (π_det o)) o := by
    rw [MDP.trajMeasure_def, MDP.trajMeasure_def]; congr 1
  rw [M.valueFunction_apply, M.actionValueFunction_apply, htraj]

/-- Under a deterministic stationary policy `o' ↦ PMF.pure (π_det o')` on finite spaces with
`γ < 1`, `M.valueFunction` equals `ProbabilityTheory.policyValue`. -/
theorem ObservationMDP.valueFunction_pure_eq_policyValue [Fintype O] [Finite A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1) (π_det : O → A) (o : O) :
    M.valueFunction (fun o' ↦ PMF.pure (π_det o')) o =
      policyValue M.trans M.reward M.discount_nonneg hγ₁ π_det o := by
  cases nonempty_fintype A
  rw [M.valueFunction_eq_randPolicyValue hγ₁,
    congr_fun (randPolicyValue_pure M.trans M.reward M.discount_nonneg hγ₁ π_det) o]

/-- Under a deterministic stationary policy `o' ↦ PMF.pure (π_det o')` on finite spaces with
`γ < 1`, `Q^π(o, π_det(o))` equals `ProbabilityTheory.policyValue`. -/
theorem ObservationMDP.actionValueFunction_pure_eq_policyValue [Fintype O] [Finite A]
    (M : ObservationMDP O A) (hγ₁ : M.discount < 1) (π_det : O → A) (o : O) :
    M.actionValueFunction (fun o' ↦ PMF.pure (π_det o')) o (π_det o) =
      policyValue M.trans M.reward M.discount_nonneg hγ₁ π_det o := by
  rw [← M.valueFunction_pure_eq_actionValueFunction π_det o,
    M.valueFunction_pure_eq_policyValue hγ₁ π_det o]

end ObservationMDPValues

end Papers.arxiv_2504_19933
