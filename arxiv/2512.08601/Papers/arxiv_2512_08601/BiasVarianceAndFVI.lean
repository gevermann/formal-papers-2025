module

public import Papers.arxiv_2512_08601.UndiscountedMDP
public import Papers.arxiv_2512_08601.ValueBoundsAndNorms
public import Papers.arxiv_2512_08601.COToMDP
public import TauCeti.Probability.ProbabilityMassFunction.Finite
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Fitted Q-Iteration, Bias-Variance Decomposition, and Fitted Value Iteration

Formalization of Section 4.6 (`sec:bias_variance`) and its Appendix A.2 proof (`lem:bias_var`)
of Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`):

- Algorithm 1 (`alg:fqi`, L1118–1131): joint transition distribution `fqiJointPMF`, target
  `fqiTarget`, sample loss `fqiSampleLoss`, empirical batch loss `fqiEmpiricalLoss`, and
  iteration recursion `fqiStep` / `fqiIter`.
- Q-function Bellman expectation identity `eq_BQy` (`eq:BQy`, L1141; reading `s' ~ σ` as
  conditional `s' ~ p(· | s, a)`), bias-variance decomposition `q_bias_variance` /
  `q_bias_variance_integral` (`eq:q_bias_variance`, L1147), and minimizer equivalence
  `argmin_equality_q_function` (`eq:argmin_equality_q_function`, L1152).
- Joint distribution `(s, ξ) ∈ S × (A → S)` via `condEnvPMF` and `fviJointPMF`, discounted
  Bellman operator `discBellman`, FVI loss `fviSampleLoss`, and Lemma `lem_bias_var`
  (`lem:bias_var`, L1165–1173, App. A.2 L1919–1946).
- Deterministic collapse (`eq:make_bias_var_work`, `eq:argmin_equality_value_func`, L1187–1191):
  `eq_make_bias_var_work_of_det`, vanishing variance and cross-bias terms, and
  `argmin_equality_value_func`, together with Algorithm 2 (`alg:fvi`, L1195–1208) via
  `fviEmpiricalLoss` / `fviStep` / `fviIter`.
- General Jensen lower bound `discBellman_le_condExp_fviTarget` and strict non-commutation
  witness `exists_max_expectation_strict_gap` on `Bool`.

Source discrepancies: None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2512_08601

private lemma bind_map_uncurry_apply {α β γ : Type*} (μ : PMF α) (ν : α → PMF β)
    (f : α → β → γ) (hf : ∀ a₁ b₁ a₂ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (a : α) (b : β) :
    (μ.bind fun u ↦ (ν u).map fun v ↦ f u v) (f a b) = μ a * ν a b := by
  classical
  rw [PMF.bind_apply]
  have hterm : ∀ u : α,
      μ u * ((ν u).map (fun v ↦ f u v)) (f a b) = if u = a then μ a * ν a b else 0 := by
    intro u
    rw [PMF.map_apply]
    by_cases hu : u = a
    · rcases hu with rfl
      rw [ite_eq_left (rfl : u = u)]
      have hsingle : (∑' v : β, if f u b = f u v then ν u v else 0) = ν u b := by
        rw [tsum_eq_single b]
        · simp
        · intro v hv
          have hne : f u b ≠ f u v := fun h ↦ hv (hf u b u v h).2.symm
          exact ite_eq_right hne
      rw [hsingle]
    · rw [ite_eq_right hu]
      have hzero : (∑' v : β, if f a b = f u v then ν u v else 0) = 0 := by
        refine tsum_eq_zero_iff.mpr fun v ↦ ?_
        have hne : f a b ≠ f u v := fun h ↦ hu (hf a b u v h).1.symm
        exact ite_eq_right hne
      rw [hzero, mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-! ### 1. Fitted Q-Iteration and Q-Function Bias-Variance Decomposition (`alg:fqi`) -/

section FittedQIteration

variable {S A : Type*}

/-- Joint sampling distribution `p_σ(s, a, s') = σ(s, a) p(s' | s, a)` on `S × A × S` for
Fitted Q-Iteration (L1143). -/
noncomputable def fqiJointPMF (P : S → A → PMF S) (σSA : PMF (S × A)) : PMF (S × A × S) :=
  σSA.bind fun p ↦ (P p.1 p.2).map fun s' ↦ (p.1, p.2, s')

@[simp, grind =]
theorem fqiJointPMF_apply (P : S → A → PMF S) (σSA : PMF (S × A)) (x : S × A × S) :
    fqiJointPMF P σSA x = σSA (x.1, x.2.1) * P x.1 x.2.1 x.2.2 := by
  rcases x with ⟨s, a, s'⟩
  have hinj : ∀ (p₁ : S × A) (u₁ : S) (p₂ : S × A) (u₂ : S),
      (p₁.1, p₁.2, u₁) = (p₂.1, p₂.2, u₂) → p₁ = p₂ ∧ u₁ = u₂ := by
    intro p₁ u₁ p₂ u₂ h
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    rcases Prod.ext_iff.mp h2 with ⟨h21, h22⟩
    exact ⟨Prod.ext h1 h21, h22⟩
  exact bind_map_uncurry_apply σSA (fun p ↦ P p.1 p.2)
    (fun p u ↦ (p.1, p.2, u)) hinj (s, a) s'

theorem fqiJointPMF_toReal_apply (P : S → A → PMF S) (σSA : PMF (S × A)) (x : S × A × S) :
    (fqiJointPMF P σSA x).toReal = (σSA (x.1, x.2.1)).toReal * (P x.1 x.2.1 x.2.2).toReal := by
  rw [fqiJointPMF_apply, ENNReal.toReal_mul]

/-- The `(s, a)`-marginal of `fqiJointPMF P σSA` is `σSA`. -/
theorem fqiJointPMF_map_sa (P : S → A → PMF S) (σSA : PMF (S × A)) :
    (fqiJointPMF P σSA).map (fun x ↦ (x.1, x.2.1)) = σSA := by
  rw [fqiJointPMF, PMF.map_bind]
  have hconst : ∀ p : S × A,
      ((P p.1 p.2).map (fun s' ↦ (p.1, p.2, s'))).map (fun x ↦ (x.1, x.2.1)) =
        PMF.pure p := fun p ↦ by
    rw [PMF.map_comp]
    exact PMF.map_const (P p.1 p.2) p
  simp_rw [hconst]
  exact PMF.bind_pure σSA

section WithFintypeA

variable [Fintype A] [Nonempty A]

/-- FQI Bellman regression target `y(s, a, s') = r(s, a) + δ max_{a'} Q̃(s', a')` (L1125,
L1138). -/
noncomputable def fqiTarget (r : S → A → ℝ) (δ : ℝ) (Qtilde : S → A → ℝ)
    (x : S × A × S) : ℝ :=
  r x.1 x.2.1 + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qtilde x.2.2 a')

@[simp, grind =]
theorem fqiTarget_apply (r : S → A → ℝ) (δ : ℝ) (Qtilde : S → A → ℝ) (x : S × A × S) :
    fqiTarget r δ Qtilde x =
      r x.1 x.2.1 + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Qtilde x.2.2 a') := rfl

/-- FQI sample squared loss `f(θ, s, a, s') = (y(s, a, s') - Q_θ(s, a))^2` (L1138). -/
noncomputable def fqiSampleLoss (r : S → A → ℝ) (δ : ℝ) (Qtilde Qθ : S → A → ℝ)
    (x : S × A × S) : ℝ :=
  (fqiTarget r δ Qtilde x - Qθ x.1 x.2.1) ^ 2

@[simp, grind =]
theorem fqiSampleLoss_apply (r : S → A → ℝ) (δ : ℝ) (Qtilde Qθ : S → A → ℝ)
    (x : S × A × S) :
    fqiSampleLoss r δ Qtilde Qθ x = (fqiTarget r δ Qtilde x - Qθ x.1 x.2.1) ^ 2 := rfl

/-- Empirical batch loss `f_{t, n}(θ) = (1 / n) ∑_{i=1}^n (y_i - Q_θ(s_i, a_i))^2` of
Algorithm 1 (Line 5, `alg:fqi`, L1126). -/
noncomputable def fqiEmpiricalLoss (r : S → A → ℝ) (δ : ℝ) (Qtilde Qθ : S → A → ℝ)
    {n : ℕ} (samples : Fin n → S × A × S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, fqiSampleLoss r δ Qtilde Qθ (samples i)

@[simp, grind =]
theorem fqiEmpiricalLoss_apply (r : S → A → ℝ) (δ : ℝ) (Qtilde Qθ : S → A → ℝ)
    {n : ℕ} (samples : Fin n → S × A × S) :
    fqiEmpiricalLoss r δ Qtilde Qθ samples =
      (n : ℝ)⁻¹ * ∑ i : Fin n, fqiSampleLoss r δ Qtilde Qθ (samples i) := rfl

/-- One outer iteration of Fitted Q-Iteration (Algorithm 1, `alg:fqi`, L1124–1128) given sample
batch `samples` and an empirical-loss minimization rule `est`. -/
noncomputable def fqiStep {Θ : Type*} (r : S → A → ℝ) (δ : ℝ) (Q : Θ → S → A → ℝ)
    (est : (Θ → ℝ) → Θ) {n : ℕ} (samples : Fin n → S × A × S) (θ : Θ) : Θ :=
  est fun θ' ↦ fqiEmpiricalLoss r δ (Q θ) (Q θ') samples

/-- `T`-step Fitted Q-Iteration recursion (`alg:fqi`, L1123–1129) returning parameter `θ̃_T`. -/
noncomputable def fqiIter {Θ : Type*} (r : S → A → ℝ) (δ : ℝ) (Q : Θ → S → A → ℝ)
    (est : (Θ → ℝ) → Θ) {n : ℕ} (samples : ℕ → Fin n → S × A × S) (θ₀ : Θ) : ℕ → Θ
  | 0 => θ₀
  | t + 1 => fqiStep r δ Q est (samples t) (fqiIter r δ Q est samples θ₀ t)

@[simp, grind =]
theorem fqiIter_zero {Θ : Type*} (r : S → A → ℝ) (δ : ℝ) (Q : Θ → S → A → ℝ)
    (est : (Θ → ℝ) → Θ) {n : ℕ} (samples : ℕ → Fin n → S × A × S) (θ₀ : Θ) :
    fqiIter r δ Q est samples θ₀ 0 = θ₀ := rfl

@[simp, grind =]
theorem fqiIter_succ {Θ : Type*} (r : S → A → ℝ) (δ : ℝ) (Q : Θ → S → A → ℝ)
    (est : (Θ → ℝ) → Θ) {n : ℕ} (samples : ℕ → Fin n → S × A × S) (θ₀ : Θ) (t : ℕ) :
    fqiIter r δ Q est samples θ₀ (t + 1) =
      fqiStep r δ Q est (samples t) (fqiIter r δ Q est samples θ₀ t) := rfl

section WithFintypeS

variable [Fintype S]

/-- **Equation `eq:BQy` (L1141)**: conditional expectation of the FQI target `y(s, a, s')` under
`s' ~ p(· | s, a)` equals `BQ̃(s, a)`. -/
theorem eq_BQy (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ) (Qtilde : S → A → ℝ)
    (s : S) (a : A) :
    ∑ s' : S, (P s a s').toReal * fqiTarget r δ Qtilde (s, a, s') =
      qBellmanOp P r δ Qtilde s a := by
  rw [qBellmanOp_apply]
  simp only [fqiTarget_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul, mul_left_comm (P s a _).toReal δ, ← Finset.mul_sum]

/-- Integral formulation of `eq:BQy` with respect to `(P s a).toMeasure`. -/
theorem eq_BQy_integral [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ) (Qtilde : S → A → ℝ) (s : S) (a : A) :
    ∫ s', fqiTarget r δ Qtilde (s, a, s') ∂(P s a).toMeasure =
      qBellmanOp P r δ Qtilde s a := by
  rw [PMF.integral_eq_sum]
  simpa only [smul_eq_mul] using eq_BQy P r δ Qtilde s a

/-- **Equation `eq:q_bias_variance` (L1147, sum form)**: FQI expected squared loss decomposes
into conditional target variance plus `‖BQ̃ - Q_θ‖_σ^2` over `S × A`. -/
theorem q_bias_variance (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ)
    (σSA : PMF (S × A)) (Qtilde Qθ : S → A → ℝ) :
    ∑ x : S × A × S, (fqiJointPMF P σSA x).toReal * fqiSampleLoss r δ Qtilde Qθ x =
      (∑ x : S × A × S, (fqiJointPMF P σSA x).toReal *
          (fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1) ^ 2) +
        ∑ p : S × A, (σSA p).toReal * (qBellmanOp P r δ Qtilde p.1 p.2 - Qθ p.1 p.2) ^ 2 := by
  have hsq : ∀ x : S × A × S,
      fqiSampleLoss r δ Qtilde Qθ x =
        (fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1) ^ 2 +
          2 * ((qBellmanOp P r δ Qtilde x.1 x.2.1 - Qθ x.1 x.2.1) *
            (fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1)) +
          (qBellmanOp P r δ Qtilde x.1 x.2.1 - Qθ x.1 x.2.1) ^ 2 := fun x ↦ by
    rw [fqiSampleLoss_apply]
    ring
  have hcross_sa : ∀ (s : S) (a : A),
      ∑ s' : S, (P s a s').toReal *
          (fqiTarget r δ Qtilde (s, a, s') - qBellmanOp P r δ Qtilde s a) = 0 := fun s a ↦ by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
      eq_BQy P r δ Qtilde s a, sub_self]
  have hcross_zero :
      ∑ x : S × A × S, (fqiJointPMF P σSA x).toReal *
          (2 * ((qBellmanOp P r δ Qtilde x.1 x.2.1 - Qθ x.1 x.2.1) *
            (fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1))) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hfac : ∀ s' : S,
        (fqiJointPMF P σSA (s, a, s')).toReal *
            (2 * ((qBellmanOp P r δ Qtilde s a - Qθ s a) *
              (fqiTarget r δ Qtilde (s, a, s') - qBellmanOp P r δ Qtilde s a))) =
          ((σSA (s, a)).toReal * (2 * (qBellmanOp P r δ Qtilde s a - Qθ s a))) *
            ((P s a s').toReal *
              (fqiTarget r δ Qtilde (s, a, s') - qBellmanOp P r δ Qtilde s a)) := fun s' ↦ by
      rw [fqiJointPMF_toReal_apply]
      ring
    simp_rw [hfac, ← Finset.mul_sum, hcross_sa s a, mul_zero]
  have hthird :
      ∑ x : S × A × S, (fqiJointPMF P σSA x).toReal *
          (qBellmanOp P r δ Qtilde x.1 x.2.1 - Qθ x.1 x.2.1) ^ 2 =
        ∑ p : S × A, (σSA p).toReal * (qBellmanOp P r δ Qtilde p.1 p.2 - Qθ p.1 p.2) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hfac : ∀ s' : S,
        (fqiJointPMF P σSA (s, a, s')).toReal *
            (qBellmanOp P r δ Qtilde s a - Qθ s a) ^ 2 =
          ((σSA (s, a)).toReal * (qBellmanOp P r δ Qtilde s a - Qθ s a) ^ 2) *
            (P s a s').toReal := fun s' ↦ by
      rw [fqiJointPMF_toReal_apply]
      ring
    simp_rw [hfac, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  calc
    ∑ x : S × A × S, (fqiJointPMF P σSA x).toReal * fqiSampleLoss r δ Qtilde Qθ x
      = ∑ x : S × A × S, (fqiJointPMF P σSA x).toReal *
          ((fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1) ^ 2 +
            2 * ((qBellmanOp P r δ Qtilde x.1 x.2.1 - Qθ x.1 x.2.1) *
              (fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1)) +
            (qBellmanOp P r δ Qtilde x.1 x.2.1 - Qθ x.1 x.2.1) ^ 2) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hsq x]
    _ = (∑ x : S × A × S, (fqiJointPMF P σSA x).toReal *
            (fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1) ^ 2) +
          (∑ x : S × A × S, (fqiJointPMF P σSA x).toReal *
            (2 * ((qBellmanOp P r δ Qtilde x.1 x.2.1 - Qθ x.1 x.2.1) *
              (fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1)))) +
          (∑ x : S × A × S, (fqiJointPMF P σSA x).toReal *
            (qBellmanOp P r δ Qtilde x.1 x.2.1 - Qθ x.1 x.2.1) ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [hcross_zero, add_zero, hthird]

/-- `sigmaNorm` expression of `q_bias_variance` (`eq:q_bias_variance`, L1147). -/
theorem q_bias_variance_sigmaNorm (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ)
    (σSA : PMF (S × A)) (Qtilde Qθ : S → A → ℝ) :
    ∑ x : S × A × S, (fqiJointPMF P σSA x).toReal * fqiSampleLoss r δ Qtilde Qθ x =
      (∑ x : S × A × S, (fqiJointPMF P σSA x).toReal *
          (fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1) ^ 2) +
        sigmaNorm (fun p : S × A ↦ (σSA p).toReal)
          (Function.uncurry (qBellmanOp P r δ Qtilde) - Function.uncurry Qθ) ^ 2 := by
  rw [q_bias_variance, sigmaNorm_sq (fun _ ↦ ENNReal.toReal_nonneg)]
  rfl

/-- Integral formulation of `eq:q_bias_variance` with respect to `(fqiJointPMF P σSA).toMeasure`. -/
theorem q_bias_variance_integral [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ) (σSA : PMF (S × A)) (Qtilde Qθ : S → A → ℝ) :
    ∫ x, fqiSampleLoss r δ Qtilde Qθ x ∂(fqiJointPMF P σSA).toMeasure =
      (∫ x, (fqiTarget r δ Qtilde x - qBellmanOp P r δ Qtilde x.1 x.2.1) ^ 2
        ∂(fqiJointPMF P σSA).toMeasure) +
      sigmaNorm (fun p : S × A ↦ (σSA p).toReal)
        (Function.uncurry (qBellmanOp P r δ Qtilde) - Function.uncurry Qθ) ^ 2 := by
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  simpa only [smul_eq_mul] using q_bias_variance_sigmaNorm P r δ σSA Qtilde Qθ

/-- **Equation `eq:argmin_equality_q_function` (L1152, sum form)**: minimizing expected FQI
sample loss over `QΘ : Set (S → A → ℝ)` has the exact same minimizers as minimizing
`‖BQ̃ - Q_θ‖_σ^2`. -/
theorem argmin_equality_q_function (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ)
    (σSA : PMF (S × A)) (Qtilde : S → A → ℝ) (QΘ : Set (S → A → ℝ)) (Qθ : S → A → ℝ) :
    IsMinOn (fun Q' ↦ ∑ x : S × A × S,
        (fqiJointPMF P σSA x).toReal * fqiSampleLoss r δ Qtilde Q' x) QΘ Qθ ↔
      IsMinOn (fun Q' ↦ sigmaNorm (fun p : S × A ↦ (σSA p).toReal)
        (Function.uncurry (qBellmanOp P r δ Qtilde) - Function.uncurry Q') ^ 2) QΘ Qθ := by
  simp only [isMinOn_iff, q_bias_variance_sigmaNorm, add_le_add_iff_left]

/-- Integral formulation of `eq:argmin_equality_q_function` (L1152). -/
theorem argmin_equality_q_function_integral [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ) (σSA : PMF (S × A))
    (Qtilde : S → A → ℝ) (QΘ : Set (S → A → ℝ)) (Qθ : S → A → ℝ) :
    IsMinOn (fun Q' ↦ ∫ x, fqiSampleLoss r δ Qtilde Q' x ∂(fqiJointPMF P σSA).toMeasure)
        QΘ Qθ ↔
      IsMinOn (fun Q' ↦ sigmaNorm (fun p : S × A ↦ (σSA p).toReal)
        (Function.uncurry (qBellmanOp P r δ Qtilde) - Function.uncurry Q') ^ 2) QΘ Qθ := by
  simp only [isMinOn_iff, q_bias_variance_integral, add_le_add_iff_left]

end WithFintypeS

end WithFintypeA

end FittedQIteration

/-! ### 2. Joint Distribution `(s, ξ)`, FVI Bias-Variance Lemma, and Deterministic Collapse -/

section FVIBiasVariance

variable {S A : Type*}

section EnvDist

variable [Fintype S] [Fintype A]

/-- Conditional distribution of next-state maps `ξ : A → S` given state `s : S`, defined by
the product `∏ a : A, P s a (ξ a)` (`ξ | s ~ ∏_{a ∈ A} p(· | s, a)`, L1162, L1181). -/
noncomputable def condEnvPMF (P : S → A → PMF S) (s : S) : PMF (A → S) := by
  classical
  refine PMF.ofFintype (fun ξ : A → S ↦ ∏ a : A, P s a (ξ a)) ?_
  rw [← Fintype.prod_sum (fun a s' ↦ P s a s')]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  exact (tsum_fintype fun s' ↦ P s a s').symm.trans (P s a).tsum_coe

@[simp, grind =]
theorem condEnvPMF_apply (P : S → A → PMF S) (s : S) (ξ : A → S) :
    condEnvPMF P s ξ = ∏ a : A, P s a (ξ a) := rfl

theorem condEnvPMF_toReal_apply (P : S → A → PMF S) (s : S) (ξ : A → S) :
    (condEnvPMF P s ξ).toReal = ∏ a : A, (P s a (ξ a)).toReal := by
  rw [condEnvPMF_apply, ENNReal.toReal_prod]

/-- Coordinate evaluation `ξ ↦ ξ a` under `condEnvPMF P s` has law `P s a`:
`Pr[ξ(a) = s' | s] = p(s' | s, a)` (L1162). -/
theorem map_eval_condEnvPMF (P : S → A → PMF S) (s : S) (a : A) :
    (condEnvPMF P s).map (fun ξ ↦ ξ a) = P s a := by
  classical
  ext s'
  rw [PMF.map_apply, tsum_fintype]
  let g : A → S → ℝ≥0∞ := fun b u ↦ if b = a then (if u = s' then P s b u else 0) else P s b u
  have hterm : ∀ ξ : A → S,
      (if s' = ξ a then condEnvPMF P s ξ else 0) = ∏ b : A, g b (ξ b) := fun ξ ↦ by
    rw [condEnvPMF_apply]
    by_cases hξ : ξ a = s'
    · rw [ite_eq_left hξ.symm]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      by_cases hba : b = a
      · rcases hba with rfl
        simp [g, hξ]
      · simp [g, hba]
    · have hne : s' ≠ ξ a := Ne.symm hξ
      rw [ite_eq_right hne]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      simp [g, hξ]
  simp_rw [hterm, ← Fintype.prod_sum g]
  have hprod := Finset.prod_eq_single a (f := fun b ↦ ∑ u : S, g b u)
    (fun b _ hba ↦ by
      simp only [g, ite_eq_right hba]
      exact (tsum_fintype fun u ↦ P s b u).symm.trans (P s b).tsum_coe)
    (fun h ↦ (h (Finset.mem_univ a)).elim)
  refine hprod.trans ?_
  simp only [g, ↓reduceIte]
  rw [Finset.sum_eq_single s']
  · simp
  · intro u _ hus
    simp [hus]
  · intro h
    exact (h (Finset.mem_univ s')).elim

/-- Joint FVI distribution `p_σ` over `S × (A → S)` with state marginal `σ` and conditional
environment law `condEnvPMF P s` (L1161–1163). -/
noncomputable def fviJointPMF (P : S → A → PMF S) (σ : PMF S) : PMF (S × (A → S)) :=
  σ.bind fun s ↦ (condEnvPMF P s).map fun ξ ↦ (s, ξ)

@[simp, grind =]
theorem fviJointPMF_apply (P : S → A → PMF S) (σ : PMF S) (x : S × (A → S)) :
    fviJointPMF P σ x = σ x.1 * ∏ a : A, P x.1 a (x.2 a) := by
  rcases x with ⟨s, ξ⟩
  have hinj : ∀ (u₁ : S) (η₁ : A → S) (u₂ : S) (η₂ : A → S),
      (u₁, η₁) = (u₂, η₂) → u₁ = u₂ ∧ η₁ = η₂ := by
    intro u₁ η₁ u₂ η₂ h
    exact Prod.ext_iff.mp h
  exact bind_map_uncurry_apply σ (condEnvPMF P) Prod.mk hinj s ξ

theorem fviJointPMF_toReal_apply (P : S → A → PMF S) (σ : PMF S) (x : S × (A → S)) :
    (fviJointPMF P σ x).toReal = (σ x.1).toReal * (condEnvPMF P x.1 x.2).toReal := by
  rw [fviJointPMF_apply, condEnvPMF_apply, ENNReal.toReal_mul]

/-- Marginalizing `fviJointPMF P σ` over `A → S` recovers `σ` (L1161). -/
theorem fviJointPMF_map_fst (P : S → A → PMF S) (σ : PMF S) :
    (fviJointPMF P σ).map Prod.fst = σ := by
  rw [fviJointPMF, PMF.map_bind]
  have hconst : ∀ s : S,
      ((condEnvPMF P s).map fun ξ ↦ (s, ξ)).map Prod.fst = PMF.pure s := fun s ↦ by
    rw [PMF.map_comp]
    exact PMF.map_const (condEnvPMF P s) s
  simp_rw [hconst]
  exact PMF.bind_pure σ

/-- Joint marginal of `(s, ξ a)` under `fviJointPMF P σ` has law `σ(s) p(s' | s, a)` (L1162). -/
theorem fviJointPMF_map_eval (P : S → A → PMF S) (σ : PMF S) (a : A) :
    (fviJointPMF P σ).map (fun x ↦ (x.1, x.2 a)) =
      σ.bind fun s ↦ (P s a).map fun s' ↦ (s, s') := by
  rw [fviJointPMF, PMF.map_bind]
  refine congrArg (σ.bind) (funext fun s ↦ ?_)
  rw [PMF.map_comp]
  have hcomp : (fun x : S × (A → S) ↦ (x.1, x.2 a)) ∘ (fun ξ : A → S ↦ (s, ξ)) =
      (fun s' : S ↦ (s, s')) ∘ (fun ξ : A → S ↦ ξ a) := rfl
  rw [hcomp, ← PMF.map_comp, map_eval_condEnvPMF P s a]

end EnvDist

section FVIValues

variable [Fintype A] [Nonempty A]

/-- FVI random Bellman target `y(s, ξ) = max_{a ∈ A} {r(s, a) + δ Ṽ(ξ(a))}` (L1161). -/
noncomputable def fviTarget (r : S → A → ℝ) (δ : ℝ) (Vtilde : S → ℝ) (s : S) (ξ : A → S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ r s a + δ * Vtilde (ξ a)

@[simp, grind =]
theorem fviTarget_apply (r : S → A → ℝ) (δ : ℝ) (Vtilde : S → ℝ) (s : S) (ξ : A → S) :
    fviTarget r δ Vtilde s ξ =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦ r s a + δ * Vtilde (ξ a) := rfl

/-- FVI sample squared loss `f(θ, s, ξ) = (y(s, ξ) - V_θ(s))^2` (`eq:fvi_loss`, L1160). -/
noncomputable def fviSampleLoss (r : S → A → ℝ) (δ : ℝ) (Vtilde Vθ : S → ℝ)
    (s : S) (ξ : A → S) : ℝ :=
  (fviTarget r δ Vtilde s ξ - Vθ s) ^ 2

@[simp, grind =]
theorem fviSampleLoss_apply (r : S → A → ℝ) (δ : ℝ) (Vtilde Vθ : S → ℝ) (s : S) (ξ : A → S) :
    fviSampleLoss r δ Vtilde Vθ s ξ = (fviTarget r δ Vtilde s ξ - Vθ s) ^ 2 := rfl

variable [Fintype S]

/-- General discounted state-value Bellman operator `B V(s) = max_{a ∈ A} {r(s, a) + δ ∑_{s'}
p(s' | s, a) V(s')}` (`eq:B`, L350), reusing `ProbabilityTheory.optBellmanOp`. -/
noncomputable def discBellman (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ) :
    (S → ℝ) → (S → ℝ) :=
  ProbabilityTheory.optBellmanOp P r δ

@[simp, grind =]
theorem discBellman_apply (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ) (V : S → ℝ) (s : S) :
    discBellman P r δ V s =
      Finset.univ.sup' Finset.univ_nonempty
        fun a ↦ r s a + δ * ∑ s' : S, (P s a s').toReal * V s' := by
  simp only [discBellman, ProbabilityTheory.optBellmanOp_apply,
    ProbabilityTheory.bellmanActionVal_def]

theorem discBellman_one (P : S → A → PMF S) (r : S → A → ℝ) :
    discBellman P r 1 = undiscBellman P r := by
  ext s
  simp only [discBellman_apply, undiscBellman_apply, one_mul]

/-- **Lemma `lem:bias_var` (L1165–1173, App. A.2 L1919–1946, sum form)**:
FVI expected sample loss splits into target variance, cross-bias term `2 E_σ[(B Ṽ - V_θ)
E_{ξ|s}[y - B Ṽ]]`, and projected squared distance `‖B Ṽ - V_θ‖_σ^2`. -/
theorem lem_bias_var_sum [DecidableEq A] (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ)
    (σ : PMF S) (Vtilde Vθ : S → ℝ) :
    ∑ x : S × (A → S), (fviJointPMF P σ x).toReal * fviSampleLoss r δ Vtilde Vθ x.1 x.2 =
      (∑ x : S × (A → S), (fviJointPMF P σ x).toReal *
          (fviTarget r δ Vtilde x.1 x.2 - discBellman P r δ Vtilde x.1) ^ 2) +
        2 * ∑ s : S, (σ s).toReal *
          ((discBellman P r δ Vtilde s - Vθ s) *
            ∑ ξ : A → S, (condEnvPMF P s ξ).toReal *
              (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s)) +
        sigmaNorm (fun s ↦ (σ s).toReal) (discBellman P r δ Vtilde - Vθ) ^ 2 := by
  have hsq : ∀ (s : S) (ξ : A → S),
      fviSampleLoss r δ Vtilde Vθ s ξ =
        (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s) ^ 2 +
          2 * ((discBellman P r δ Vtilde s - Vθ s) *
            (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s)) +
          (discBellman P r δ Vtilde s - Vθ s) ^ 2 := fun s ξ ↦ by
    rw [fviSampleLoss_apply]
    ring
  have hmid :
      ∑ x : S × (A → S), (fviJointPMF P σ x).toReal *
          (2 * ((discBellman P r δ Vtilde x.1 - Vθ x.1) *
            (fviTarget r δ Vtilde x.1 x.2 - discBellman P r δ Vtilde x.1))) =
        2 * ∑ s : S, (σ s).toReal *
          ((discBellman P r δ Vtilde s - Vθ s) *
            ∑ ξ : A → S, (condEnvPMF P s ξ).toReal *
              (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfac : ∀ ξ : A → S,
        (fviJointPMF P σ (s, ξ)).toReal *
            (2 * ((discBellman P r δ Vtilde s - Vθ s) *
              (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s))) =
          (2 * ((σ s).toReal * (discBellman P r δ Vtilde s - Vθ s))) *
            ((condEnvPMF P s ξ).toReal *
              (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s)) := fun ξ ↦ by
      rw [fviJointPMF_toReal_apply]
      ring
    simp_rw [hfac, ← Finset.mul_sum]
    ring
  have hthird :
      ∑ x : S × (A → S), (fviJointPMF P σ x).toReal *
          (discBellman P r δ Vtilde x.1 - Vθ x.1) ^ 2 =
        sigmaNorm (fun s ↦ (σ s).toReal) (discBellman P r δ Vtilde - Vθ) ^ 2 := by
    rw [Fintype.sum_prod_type, sigmaNorm_sq (fun _ ↦ ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfac : ∀ ξ : A → S,
        (fviJointPMF P σ (s, ξ)).toReal * (discBellman P r δ Vtilde s - Vθ s) ^ 2 =
          ((σ s).toReal * (discBellman P r δ Vtilde s - Vθ s) ^ 2) *
            (condEnvPMF P s ξ).toReal := fun ξ ↦ by
      rw [fviJointPMF_toReal_apply]
      ring
    simp_rw [hfac, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, Pi.sub_apply]
  calc
    ∑ x : S × (A → S), (fviJointPMF P σ x).toReal * fviSampleLoss r δ Vtilde Vθ x.1 x.2
      = ∑ x : S × (A → S), (fviJointPMF P σ x).toReal *
          ((fviTarget r δ Vtilde x.1 x.2 - discBellman P r δ Vtilde x.1) ^ 2 +
            2 * ((discBellman P r δ Vtilde x.1 - Vθ x.1) *
              (fviTarget r δ Vtilde x.1 x.2 - discBellman P r δ Vtilde x.1)) +
            (discBellman P r δ Vtilde x.1 - Vθ x.1) ^ 2) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hsq x.1 x.2]
    _ = (∑ x : S × (A → S), (fviJointPMF P σ x).toReal *
            (fviTarget r δ Vtilde x.1 x.2 - discBellman P r δ Vtilde x.1) ^ 2) +
          (∑ x : S × (A → S), (fviJointPMF P σ x).toReal *
            (2 * ((discBellman P r δ Vtilde x.1 - Vθ x.1) *
              (fviTarget r δ Vtilde x.1 x.2 - discBellman P r δ Vtilde x.1)))) +
          (∑ x : S × (A → S), (fviJointPMF P σ x).toReal *
            (discBellman P r δ Vtilde x.1 - Vθ x.1) ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [hmid, hthird]

/-- **Lemma `lem:bias_var` (L1165–1173, App. A.2 L1919–1946, integral form)**:
`E_{p_σ}[f(θ, s, ξ)] = E_{p_σ}[(y(s, ξ) - B Ṽ(s))^2] + 2 E_σ[(B Ṽ(s) - V_θ(s)) E_{ξ|s}[y(s, ξ) -
B Ṽ(s)]] + ‖B Ṽ - V_θ‖_σ^2`. -/
theorem lem_bias_var [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ) (σ : PMF S) (Vtilde Vθ : S → ℝ) :
    ∫ x, fviSampleLoss r δ Vtilde Vθ x.1 x.2 ∂(fviJointPMF P σ).toMeasure =
      (∫ x, (fviTarget r δ Vtilde x.1 x.2 - discBellman P r δ Vtilde x.1) ^ 2
          ∂(fviJointPMF P σ).toMeasure) +
        2 * ∫ s, (discBellman P r δ Vtilde s - Vθ s) *
          (∫ ξ, (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s)
            ∂(condEnvPMF P s).toMeasure) ∂σ.toMeasure +
        sigmaNorm (fun s ↦ (σ s).toReal) (discBellman P r δ Vtilde - Vθ) ^ 2 := by
  classical
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp_rw [PMF.integral_eq_sum, smul_eq_mul]
  exact lem_bias_var_sum P r δ σ Vtilde Vθ

/-- Linearity of the conditional middle factor `E_{ξ|s}[y(s, ξ) - B Ṽ(s)] = E_{ξ|s}[y(s, ξ)] -
B Ṽ(s)` (L1177–1180). -/
theorem condExp_fviTarget_sub_discBellman [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ) (Vtilde : S → ℝ) (s : S) :
    ∫ ξ, (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s) ∂(condEnvPMF P s).toMeasure =
      (∫ ξ, fviTarget r δ Vtilde s ξ ∂(condEnvPMF P s).toMeasure) -
        discBellman P r δ Vtilde s := by
  classical
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul]

end FVIValues

/-- Determinism witness for `detTrans step`: `detTrans step s a = PMF.pure (step s a)`. -/
theorem detTrans_eq_pure (step : S → A → S) (s : S) (a : A) :
    detTrans step s a = PMF.pure (step s a) := by
  ext s'
  by_cases hs' : s' = step s a
  · rcases hs' with rfl
    rw [PMF.pure_apply_self]
    have htsum : ∑' u : S, detTrans step s a u = 1 := (detTrans step s a).tsum_coe
    have hzero : ∀ u ≠ step s a, detTrans step s a u = 0 := fun u hu ↦ by
      have hnot : ¬ (0 < (detTrans step s a u).toReal) := by
        rw [detTrans_apply_toReal_pos_iff]
        exact hu
      have htr : (detTrans step s a u).toReal = 0 :=
        le_antisymm (le_of_not_gt hnot) ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff _).mp htr).resolve_right (PMF.apply_ne_top _ _)
    rw [tsum_eq_single (step s a) hzero] at htsum
    exact htsum
  · rw [PMF.pure_apply, ite_eq_right hs']
    have hnot : ¬ (0 < (detTrans step s a s').toReal) := by
      rw [detTrans_apply_toReal_pos_iff]
      exact hs'
    have htr : (detTrans step s a s').toReal = 0 :=
      le_antisymm (le_of_not_gt hnot) ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp htr).resolve_right (PMF.apply_ne_top _ _)

section DetCollapse

variable [Fintype S] [Fintype A]

/-- Under deterministic transitions `p(· | s, a) = δ_{step s a}`, `condEnvPMF P s` concentrates
on `step s` with probability `1` (L1187). -/
theorem condEnvPMF_eq_pure_of_det {P : S → A → PMF S} {step : S → A → S}
    (hdet : ∀ s a, P s a = PMF.pure (step s a)) (s : S) :
    condEnvPMF P s = PMF.pure (step s) := by
  classical
  ext ξ
  rw [condEnvPMF_apply, PMF.pure_apply]
  by_cases hξ : ξ = step s
  · rcases hξ with rfl
    rw [ite_eq_left (rfl : step s = step s)]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    rw [hdet s a, PMF.pure_apply_self]
  · rw [ite_eq_right hξ]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hξ
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    rw [hdet s a, PMF.pure_apply, ite_eq_right ha]

/-- Specialization of `condEnvPMF_eq_pure_of_det` to `detTrans step`. -/
theorem condEnvPMF_detTrans (step : S → A → S) (s : S) :
    condEnvPMF (detTrans step) s = PMF.pure (step s) :=
  condEnvPMF_eq_pure_of_det (detTrans_eq_pure step) s

variable [Nonempty A]

/-- Under deterministic transitions `p(· | s, a) = δ_{step s a}`, `B V(s) = y(s, step s)`
(L1185–1187). -/
theorem discBellman_eq_fviTarget_of_det {P : S → A → PMF S} {step : S → A → S}
    (hdet : ∀ s a, P s a = PMF.pure (step s a)) (r : S → A → ℝ) (δ : ℝ)
    (V : S → ℝ) (s : S) :
    discBellman P r δ V s = fviTarget r δ V s (step s) := by
  classical
  rw [discBellman_apply, fviTarget_apply]
  have hsum : ∀ a : A, ∑ s' : S, (P s a s').toReal * V s' = V (step s a) := fun a ↦ by
    simp only [hdet s a, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
      ENNReal.toReal_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (step s a) (fun _ _ hx ↦ by simp [hx])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  simp_rw [hsum]

/-- **Equation `eq:make_bias_var_work` (L1183–1187, sum form)**: under deterministic transitions,
`E_{ξ | s}[y(s, ξ)] = B Ṽ(s)`. -/
theorem eq_make_bias_var_work_of_det_sum [DecidableEq A] {P : S → A → PMF S} {step : S → A → S}
    (hdet : ∀ s a, P s a = PMF.pure (step s a)) (r : S → A → ℝ) (δ : ℝ)
    (Vtilde : S → ℝ) (s : S) :
    ∑ ξ : A → S, (condEnvPMF P s ξ).toReal * fviTarget r δ Vtilde s ξ =
      discBellman P r δ Vtilde s := by
  simp only [condEnvPMF_eq_pure_of_det hdet s, PMF.pure_apply, apply_ite ENNReal.toReal,
    ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (step s) (fun _ _ hx ↦ by simp [hx])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, discBellman_eq_fviTarget_of_det hdet]

/-- **Equation `eq:make_bias_var_work` (L1183–1187, integral form)**: under deterministic
transitions, `∫ ξ, y(s, ξ) ∂(condEnvPMF P s).toMeasure = B Ṽ(s)`. -/
theorem eq_make_bias_var_work_of_det [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : S → A → PMF S} {step : S → A → S} (hdet : ∀ s a, P s a = PMF.pure (step s a))
    (r : S → A → ℝ) (δ : ℝ) (Vtilde : S → ℝ) (s : S) :
    ∫ ξ, fviTarget r δ Vtilde s ξ ∂(condEnvPMF P s).toMeasure = discBellman P r δ Vtilde s := by
  classical
  rw [PMF.integral_eq_sum]
  simpa only [smul_eq_mul] using eq_make_bias_var_work_of_det_sum hdet r δ Vtilde s

private lemma fvi_variance_sum_eq_zero_of_det [DecidableEq A] {P : S → A → PMF S}
    {step : S → A → S} (hdet : ∀ s a, P s a = PMF.pure (step s a)) (r : S → A → ℝ) (δ : ℝ)
    (σ : PMF S) (Vtilde : S → ℝ) :
    ∑ x : S × (A → S), (fviJointPMF P σ x).toReal *
        (fviTarget r δ Vtilde x.1 x.2 - discBellman P r δ Vtilde x.1) ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [fviJointPMF_toReal_apply, condEnvPMF_eq_pure_of_det hdet x.1]
  by_cases hξ : x.2 = step x.1
  · rw [hξ, discBellman_eq_fviTarget_of_det hdet, sub_self, sq, mul_zero, mul_zero]
  · rw [PMF.pure_apply, ite_eq_right hξ, ENNReal.toReal_zero, mul_zero, zero_mul]

/-- Under deterministic transitions, the FVI conditional target variance term vanishes
identically (L1190). -/
theorem fvi_variance_eq_zero_of_det [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : S → A → PMF S} {step : S → A → S} (hdet : ∀ s a, P s a = PMF.pure (step s a))
    (r : S → A → ℝ) (δ : ℝ) (σ : PMF S) (Vtilde : S → ℝ) :
    ∫ x, (fviTarget r δ Vtilde x.1 x.2 - discBellman P r δ Vtilde x.1) ^ 2
        ∂(fviJointPMF P σ).toMeasure = 0 := by
  classical
  rw [PMF.integral_eq_sum]
  simpa only [smul_eq_mul] using fvi_variance_sum_eq_zero_of_det hdet r δ σ Vtilde

/-- Under deterministic transitions, the FVI cross-bias term vanishes identically (L1187–1190). -/
theorem fvi_crossBias_eq_zero_of_det [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : S → A → PMF S} {step : S → A → S} (hdet : ∀ s a, P s a = PMF.pure (step s a))
    (r : S → A → ℝ) (δ : ℝ) (σ : PMF S) (Vtilde Vθ : S → ℝ) :
    2 * ∫ s, (discBellman P r δ Vtilde s - Vθ s) *
        (∫ ξ, (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s)
          ∂(condEnvPMF P s).toMeasure) ∂σ.toMeasure = 0 := by
  have hinner : ∀ s : S,
      ∫ ξ, (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s)
        ∂(condEnvPMF P s).toMeasure = 0 := fun s ↦ by
    rw [condExp_fviTarget_sub_discBellman, eq_make_bias_var_work_of_det hdet, sub_self]
  simp_rw [hinner]
  simp

/-- **Equation `eq:argmin_equality_value_func` (L1190, sum form)**: under deterministic
transitions, expected FVI sample loss equals `‖B Ṽ - V_θ‖_σ^2`. -/
theorem fvi_loss_eq_sigmaNorm_of_det_sum [DecidableEq A] {P : S → A → PMF S} {step : S → A → S}
    (hdet : ∀ s a, P s a = PMF.pure (step s a)) (r : S → A → ℝ) (δ : ℝ)
    (σ : PMF S) (Vtilde Vθ : S → ℝ) :
    ∑ x : S × (A → S), (fviJointPMF P σ x).toReal * fviSampleLoss r δ Vtilde Vθ x.1 x.2 =
      sigmaNorm (fun s ↦ (σ s).toReal) (discBellman P r δ Vtilde - Vθ) ^ 2 := by
  have hcross : ∀ s : S,
      ∑ ξ : A → S, (condEnvPMF P s ξ).toReal *
          (fviTarget r δ Vtilde s ξ - discBellman P r δ Vtilde s) = 0 := fun s ↦ by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
      eq_make_bias_var_work_of_det_sum hdet, sub_self]
  rw [lem_bias_var_sum, fvi_variance_sum_eq_zero_of_det hdet]
  simp_rw [hcross]
  simp

/-- **Equation `eq:argmin_equality_value_func` (L1190, integral form)**: under deterministic
transitions, `E_{p_σ}[f(θ, s, ξ)] = ‖B Ṽ - V_θ‖_σ^2`. -/
theorem fvi_loss_eq_sigmaNorm_of_det [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : S → A → PMF S} {step : S → A → S} (hdet : ∀ s a, P s a = PMF.pure (step s a))
    (r : S → A → ℝ) (δ : ℝ) (σ : PMF S) (Vtilde Vθ : S → ℝ) :
    ∫ x, fviSampleLoss r δ Vtilde Vθ x.1 x.2 ∂(fviJointPMF P σ).toMeasure =
      sigmaNorm (fun s ↦ (σ s).toReal) (discBellman P r δ Vtilde - Vθ) ^ 2 := by
  rw [lem_bias_var, fvi_variance_eq_zero_of_det hdet, fvi_crossBias_eq_zero_of_det hdet,
    zero_add, zero_add]

/-- Minimizer equivalence for FVI under deterministic transitions (L1190–1193). -/
theorem argmin_equality_value_func [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : S → A → PMF S} {step : S → A → S} (hdet : ∀ s a, P s a = PMF.pure (step s a))
    (r : S → A → ℝ) (δ : ℝ) (σ : PMF S) (Vtilde : S → ℝ) (VΘ : Set (S → ℝ)) (Vθ : S → ℝ) :
    IsMinOn (fun V' ↦ ∫ x, fviSampleLoss r δ Vtilde V' x.1 x.2 ∂(fviJointPMF P σ).toMeasure)
        VΘ Vθ ↔
      IsMinOn (fun V' ↦ sigmaNorm (fun s ↦ (σ s).toReal)
        (discBellman P r δ Vtilde - V') ^ 2) VΘ Vθ := by
  simp only [isMinOn_iff, fvi_loss_eq_sigmaNorm_of_det hdet]

/-- Specialization of `argmin_equality_value_func` to `detTrans step`. -/
theorem argmin_equality_value_func_detTrans [MeasurableSpace S] [MeasurableSingletonClass S]
    (step : S → A → S) (r : S → A → ℝ) (δ : ℝ) (σ : PMF S)
    (Vtilde : S → ℝ) (VΘ : Set (S → ℝ)) (Vθ : S → ℝ) :
    IsMinOn (fun V' ↦ ∫ x, fviSampleLoss r δ Vtilde V' x.1 x.2
          ∂(fviJointPMF (detTrans step) σ).toMeasure) VΘ Vθ ↔
      IsMinOn (fun V' ↦ sigmaNorm (fun s ↦ (σ s).toReal)
        (discBellman (detTrans step) r δ Vtilde - V') ^ 2) VΘ Vθ :=
  argmin_equality_value_func (detTrans_eq_pure step) r δ σ Vtilde VΘ Vθ

end DetCollapse

end FVIBiasVariance

/-! ### 3. Algorithm 2 (Fitted Value Iteration) and Non-Commutation Witness -/

section FittedValueIterationAndGap

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Empirical FVI batch loss `f_{t, n}(θ) = (1 / n) ∑_{i=1}^n (y_i - V_θ(s_i))^2` of
Algorithm 2 (Line 5, `alg:fvi`, L1203) under deterministic transitions `step`. -/
noncomputable def fviEmpiricalLoss (step : S → A → S) (r : S → A → ℝ) (δ : ℝ)
    (Vtilde Vθ : S → ℝ) {n : ℕ} (samples : Fin n → S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, fviSampleLoss r δ Vtilde Vθ (samples i) (step (samples i))

@[simp, grind =]
theorem fviEmpiricalLoss_apply (step : S → A → S) (r : S → A → ℝ) (δ : ℝ)
    (Vtilde Vθ : S → ℝ) {n : ℕ} (samples : Fin n → S) :
    fviEmpiricalLoss step r δ Vtilde Vθ samples =
      (n : ℝ)⁻¹ * ∑ i : Fin n, fviSampleLoss r δ Vtilde Vθ (samples i) (step (samples i)) := rfl

/-- Under deterministic transitions `detTrans step`, `fviEmpiricalLoss` equals the sample-average
Bellman regression loss `(1 / n) ∑_{i=1}^n (B Ṽ(s_i) - V_θ(s_i))^2` (`eq:loss_sample_average`,
L1234, L1243). -/
theorem fviEmpiricalLoss_eq_discBellman [Fintype S] (step : S → A → S) (r : S → A → ℝ) (δ : ℝ)
    (Vtilde Vθ : S → ℝ) {n : ℕ} (samples : Fin n → S) :
    fviEmpiricalLoss step r δ Vtilde Vθ samples =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (discBellman (detTrans step) r δ Vtilde (samples i) - Vθ (samples i)) ^ 2 := by
  rw [fviEmpiricalLoss_apply]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [fviSampleLoss_apply, discBellman_eq_fviTarget_of_det (detTrans_eq_pure step)]

/-- One outer iteration of Fitted Value Iteration (Algorithm 2, `alg:fvi`, L1201–1204) given
state batch `samples` and an empirical-loss minimization rule `est`. -/
noncomputable def fviStep {Θ : Type*} (step : S → A → S) (r : S → A → ℝ) (δ : ℝ)
    (V : Θ → S → ℝ) (est : (Θ → ℝ) → Θ) {n : ℕ} (samples : Fin n → S) (θ : Θ) : Θ :=
  est fun θ' ↦ fviEmpiricalLoss step r δ (V θ) (V θ') samples

/-- `T`-step Fitted Value Iteration recursion (`alg:fvi`, L1200–1206) returning parameter `θ̃_T`. -/
noncomputable def fviIter {Θ : Type*} (step : S → A → S) (r : S → A → ℝ) (δ : ℝ)
    (V : Θ → S → ℝ) (est : (Θ → ℝ) → Θ) {n : ℕ} (samples : ℕ → Fin n → S)
    (θ₀ : Θ) : ℕ → Θ
  | 0 => θ₀
  | t + 1 => fviStep step r δ V est (samples t) (fviIter step r δ V est samples θ₀ t)

@[simp, grind =]
theorem fviIter_zero {Θ : Type*} (step : S → A → S) (r : S → A → ℝ) (δ : ℝ)
    (V : Θ → S → ℝ) (est : (Θ → ℝ) → Θ) {n : ℕ} (samples : ℕ → Fin n → S) (θ₀ : Θ) :
    fviIter step r δ V est samples θ₀ 0 = θ₀ := rfl

@[simp, grind =]
theorem fviIter_succ {Θ : Type*} (step : S → A → S) (r : S → A → ℝ) (δ : ℝ)
    (V : Θ → S → ℝ) (est : (Θ → ℝ) → Θ) {n : ℕ} (samples : ℕ → Fin n → S)
    (θ₀ : Θ) (t : ℕ) :
    fviIter step r δ V est samples θ₀ (t + 1) =
      fviStep step r δ V est (samples t) (fviIter step r δ V est samples θ₀ t) := rfl

/-- Jensen inequality (`max E ≤ E max`) for `discBellman` vs `fviTarget` under `condEnvPMF`
(L1184–1187). -/
theorem discBellman_le_condExp_fviTarget [Fintype S] [DecidableEq A]
    (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ) (Vtilde : S → ℝ) (s : S) :
    discBellman P r δ Vtilde s ≤
      ∑ ξ : A → S, (condEnvPMF P s ξ).toReal * fviTarget r δ Vtilde s ξ := by
  classical
  rw [discBellman_apply]
  refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
  have h_marg : ∑ ξ : A → S, (condEnvPMF P s ξ).toReal * Vtilde (ξ a) =
      ∑ s' : S, (P s a s').toReal * Vtilde s' := by
    have h1 := congrArg (fun μ : PMF S ↦ ∑ s' : S, (μ s').toReal * Vtilde s')
      (map_eval_condEnvPMF P s a)
    rw [← h1]
    have hmap : ∀ s' : S,
        ((condEnvPMF P s).map (fun ξ ↦ ξ a) s').toReal * Vtilde s' =
          ∑ ξ ∈ Finset.univ.filter (fun ξ : A → S ↦ ξ a = s'),
            (condEnvPMF P s ξ).toReal * Vtilde (ξ a) := fun s' ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ξ _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      by_cases h : s' = ξ a
      · rw [ite_eq_left h, ite_eq_left h.symm, h]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ENNReal.toReal_zero, zero_mul]
    simp_rw [hmap]
    exact (Finset.sum_fiberwise Finset.univ (fun ξ : A → S ↦ ξ a)
      (fun ξ ↦ (condEnvPMF P s ξ).toReal * Vtilde (ξ a))).symm
  have hval : r s a + δ * ∑ s' : S, (P s a s').toReal * Vtilde s' =
      ∑ ξ : A → S, (condEnvPMF P s ξ).toReal * (r s a + δ * Vtilde (ξ a)) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
      mul_left_comm (condEnvPMF P s _).toReal δ, ← Finset.mul_sum, h_marg]
  rw [hval]
  refine Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact Finset.le_sup' (fun b : A ↦ r s b + δ * Vtilde (ξ b)) (Finset.mem_univ a)

/-- Integral form of `discBellman_le_condExp_fviTarget`. -/
theorem discBellman_le_condExp_fviTarget_integral [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : S → A → PMF S) (r : S → A → ℝ) (δ : ℝ)
    (Vtilde : S → ℝ) (s : S) :
    discBellman P r δ Vtilde s ≤
      ∫ ξ, fviTarget r δ Vtilde s ξ ∂(condEnvPMF P s).toMeasure := by
  classical
  rw [PMF.integral_eq_sum]
  simpa only [smul_eq_mul] using discBellman_le_condExp_fviTarget P r δ Vtilde s

/-- **Non-commutation of maximum and expectation (`L1187`)**: on `S = Bool, A = Bool` with
fair-coin transitions, `B Ṽ s < E_{ξ | s}[y(s, ξ)]`, so the cross-bias term in `lem:bias_var`
is strictly nonzero in general. -/
theorem exists_max_expectation_strict_gap :
    ∃ (P : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ) (Vtilde : Bool → ℝ) (s : Bool),
      discBellman P r 1 Vtilde s <
        ∑ ξ : Bool → Bool, (condEnvPMF P s ξ).toReal * fviTarget r 1 Vtilde s ξ := by
  let coin : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)
  let P : Bool → Bool → PMF Bool := fun _ _ ↦ coin
  let r : Bool → Bool → ℝ := fun _ _ ↦ 0
  let Vtilde : Bool → ℝ := fun b ↦ if b then 1 else 0
  refine ⟨P, r, Vtilde, false, ?_⟩
  have hcoin : ∀ b : Bool, (coin b).toReal = 1 / 2 := fun b ↦ by
    simp [coin]
  have hB : discBellman P r 1 Vtilde false = 1 / 2 := by
    rw [discBellman_apply]
    have hact : ∀ a : Bool,
        r false a + 1 * ∑ s' : Bool, (P false a s').toReal * Vtilde s' = 1 / 2 := fun a ↦ by
      rw [Fintype.sum_bool]
      simp only [P, hcoin, Vtilde, ↓reduceIte, Bool.false_eq_true, r]
      norm_num
    simp_rw [hact]
    exact Finset.sup'_const Finset.univ_nonempty (1 / 2 : ℝ)
  have hE : ∑ ξ : Bool → Bool, (condEnvPMF P false ξ).toReal * fviTarget r 1 Vtilde false ξ =
      3 / 4 := by
    let e : (Bool → Bool) ≃ Bool × Bool := Equiv.boolArrowEquivProd Bool
    rw [Fintype.sum_equiv e
      (fun ξ ↦ (condEnvPMF P false ξ).toReal * fviTarget r 1 Vtilde false ξ)
      (fun p : Bool × Bool ↦
        (condEnvPMF P false (e.symm p)).toReal * fviTarget r 1 Vtilde false (e.symm p))
      (fun ξ ↦ by simp [e])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hprob : ∀ b₁ b₂ : Bool,
        (condEnvPMF P false (e.symm (b₁, b₂))).toReal = 1 / 4 := fun b₁ b₂ ↦ by
      rw [condEnvPMF_toReal_apply, Fintype.prod_bool]
      simp only [P, hcoin]
      norm_num
    have hsup : ∀ g : Bool → ℝ,
        Finset.univ.sup' Finset.univ_nonempty g = max (g true) (g false) := by
      intro g
      apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_
        cases b
        · exact le_max_right _ _
        · exact le_max_left _ _
      · exact max_le (Finset.le_sup' g (Finset.mem_univ true))
          (Finset.le_sup' g (Finset.mem_univ false))
    simp_rw [hprob]
    simp only [fviTarget_apply, hsup, e, Equiv.boolArrowEquivProd, r, Vtilde]
    norm_num
  rw [hB, hE]
  norm_num

end FittedValueIterationAndGap

end Papers.arxiv_2512_08601
