module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María González-Calderón, María Jaenada,
   Leandro Pardo, "Robust statistical inference for accelerated life-tests with one-shot devices
   under log-logistic distributions", arXiv:2502.20467, https://arxiv.org/abs/2502.20467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Implicit
public import Papers.arxiv_2502_20467.WmdpEstimators
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Influence Functions and Robustness Analysis of the WMDPDE

This module formalizes Section 4 of González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467`):

1. **Population objective `H_γ`, Fisher consistency, and estimating gradient**:
   `popWeightedDPD`, `popWeightedDPDCore`, `popWeightedKL`, `logLogisticPopScoreVec`,
   Fisher consistency (both `γ > 0` and `γ = 0`) with strict uniqueness under identifiability,
   and exact Fréchet derivative formulas for `popWeightedDPDCore` and `popWeightedKL`.
2. **Statistical functional `wmdpFunctional` (`T_γ`) via the Implicit Function Theorem**:
   genuine local construction of `T_γ` around `(θ₀, p₀)` (`p₀ i = F_i(θ₀)`) via Mathlib's
   `ImplicitFunctionData`, proving `wmdpFunctional_self`,
   `eventually_score_eq_zero_wmdpFunctional`, and `hasStrictFDerivAt_wmdpFunctional` uniformly
   for all `γ ≥ 0` (including the `γ = 0` MLE).
3. **Exact influence functions**: directional derivative along `contaminatedProbVec p₀ δ ε`,
   repaired Theorem 5 / Theorem 7(1) for single-stratum
   contamination and normalized single-device `(i₀, k)` contamination, repaired Theorem 6 /
   Theorem 7(2) for all-strata contamination, and expectation zero at
   the model.
4. **Robustness comparison (`γ > 0` vs `γ = 0` MLE)**: exact simplification of the sensitivity
   weight `ifWeightFactor γ F`, unit sensitivity `1` at `γ = 0`, uniform boundedness by `1`
   (and `2`) for `γ > 0`, and boundary redescending limits `→ 0` as `F → 0⁺` or `F → 1⁻` for
   `γ > 0` in contrast with limit `1` for `γ = 0`.

## Main declarations

* `Papers.arxiv_2502_20467.popWeightedDPD`, `popWeightedDPDCore`, `popWeightedKL`,
  `logLogisticPopScoreVec`, `isMinOn_popWeightedDPD_self`, `isMinOn_popWeightedKL_self`,
  `hasFDerivAt_popWeightedDPDCore`, `hasFDerivAt_popWeightedKL`.
* `Papers.arxiv_2502_20467.wmdpFunctional`, `wmdpFunctional_self`,
  `eventually_score_eq_zero_wmdpFunctional`, `hasStrictFDerivAt_wmdpFunctional`.
* `Papers.arxiv_2502_20467.contaminatedProbVec`, `logLogisticIF`,
  `hasDerivAt_wmdpFunctional_contaminatedProbVec`, `hasDerivAt_wmdpFunctional_singleStratum`,
  `hasDerivAt_wmdpFunctional_allStrata`, `logLogisticIF_self`.
* `Papers.arxiv_2502_20467.ifWeightFactor`, `ifWeightFactor_zero`, `ifWeightFactor_le_one`,
  `tendsto_ifWeightFactor_nhdsGT_zero`, `tendsto_ifWeightFactor_nhdsLT_one`.

## Source correspondence

* Section 4 (`\label{Tgamma}`, Theorem 5 `\label{prop:robustness1}`,
  Theorem 6 `\label{prop:robustez2}`, Theorem 7(1)–(2)).

## Formalization Notes

* **Sign error in influence functions**: Theorem 5, Theorem 6, and Theorem 7(1)–(2) write `(F -
  Δ)` instead of `(Δ - F)`.
  Differentiating `Φ(T_γ(p_ε), p_ε) = 0` along `p_ε = (1 - ε) p₀ + ε δ` yields
  `J_γ(θ₀) (dT_γ/dε|_{ε=0}) = - D_p Φ (δ - p₀)`, giving the sign `(Δ - F)`.
* **Missing `(γ + 1)` factor in `\label{eq:ecuacionesIF}`**: the gradient `∂H_γ(θ)/∂θ` of
  `\label{Tgamma}` carries an overall factor `(γ + 1)` (only agreeing with
  `\label{eq:ecuacionesIF}` on the zero locus `= 0`); see `hasFDerivAt_popWeightedDPDCore`.
* **Normalization and index typos in `\Delta_{t_i}^{(1)}` and Theorems 5–7**: Theorem 6 and
  Theorem 7(2) define
  `Δ_{t_i}^{(1)} = ∑_{k=1}^{K_I} Δ_{t_{i,k}}^{(1)}`, which uses `K_I` instead of `K_i` and omits
  the averaging factor `1 / K_i` needed for a Bernoulli stratum probability in `[0, 1]` (and for
  expectation zero at the model). In addition, Theorem 5 writes `τ_i, x_i` in place of
  `τ_{i_0}, x_{i_0}` and uses stratum weight `K_{i_0}/K` (corresponding to contaminating the
  `i_0`-th stratum distribution rather than a single device, which carries weight `1 / K`), while
  Theorem 7(2) writes `i_0` inside the sum over `i` and `IF(t_{i_0, k}, ...)` on the left-hand
  side.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Real Set WithLp
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Population Objective `H_γ`, Fisher Consistency, and Score Equation -/

section PopulationObjective

/-- True Bernoulli probability mass vector `![p i, 1 - p i]` for stratum `i`, where index `0`
denotes failure (`y = 1` in `\label{Tgamma}`) and index `1` denotes survival (`y = 0`). -/
def trueProbVec {I : ℕ} (p : EuclideanSpace ℝ (Fin I)) (i : Fin I) : Fin 2 → ℝ :=
  ![p i, 1 - p i]

/-- Unfolding lemma for `trueProbVec`. -/
theorem trueProbVec_def {I : ℕ} (p : EuclideanSpace ℝ (Fin I)) (i : Fin I) :
    trueProbVec p i = ![p i, 1 - p i] := rfl

/-- Gradient of the model Bernoulli PMF `![F_i(θ), R_i(θ)]` for stratum `i`. -/
def modelProbGrad {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) : Fin 2 → ParamSpace J :=
  ![modelFailureGrad x τ θ i, -modelFailureGrad x τ θ i]

/-- Unfolding lemma for `modelProbGrad`. -/
theorem modelProbGrad_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    modelProbGrad x τ θ i = ![modelFailureGrad x τ θ i, -modelFailureGrad x τ θ i] := rfl

/-- Population weighted density power divergence objective `∑ i, w_i * D_γ(p_i, F_i(θ))` for
`γ > 0`. -/
def popWeightedDPD {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) : ℝ :=
  ∑ i : Fin I, w i * dpdBernoulli γ (p i) (modelFailureProb x τ θ i)

/-- Unfolding lemma for `popWeightedDPD`. -/
theorem popWeightedDPD_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) :
    popWeightedDPD x τ w γ p θ =
      ∑ i : Fin I, w i * dpdBernoulli γ (p i) (modelFailureProb x τ θ i) := rfl

/-- Reduced population weighted DPD objective `H_γ(θ)` for `γ > 0`. -/
def popWeightedDPDCore {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) : ℝ :=
  ∑ i : Fin I, w i * dpdBernoulliCore γ (p i) (modelFailureProb x τ θ i)

/-- Unfolding lemma for `popWeightedDPDCore`. -/
theorem popWeightedDPDCore_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) :
    popWeightedDPDCore x τ w γ p θ =
      ∑ i : Fin I, w i * dpdBernoulliCore γ (p i) (modelFailureProb x τ θ i) := rfl

/-- Population weighted Kullback–Leibler objective (`γ = 0`). -/
def popWeightedKL {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) : ℝ :=
  ∑ i : Fin I, w i * bernoulliKL (p i) (modelFailureProb x τ θ i)

/-- Unfolding lemma for `popWeightedKL`. -/
theorem popWeightedKL_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) :
    popWeightedKL x τ w p θ =
      ∑ i : Fin I, w i * bernoulliKL (p i) (modelFailureProb x τ θ i) := rfl

/-- PMF sum representation of `popWeightedDPDCore` matching equation `\label{Tgamma}`. -/
theorem popWeightedDPDCore_eq_sum_pmf {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) :
    popWeightedDPDCore x τ w γ p θ =
      ∑ i : Fin I, w i * ∑ y : Fin 2,
        ((modelProbVec x τ θ i y) ^ (γ + 1) -
          ((γ + 1) / γ) * (modelProbVec x τ θ i y) ^ γ * trueProbVec p i y) := by
  rw [popWeightedDPDCore_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two, dpdBernoulliCore_def, modelProbVec_def, trueProbVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [modelSurvivalProb_def]
  ring

/-- On empirical frequencies `p_i = n_i / K_i` and weights `w_i = K_i / K`, `popWeightedDPD` agrees
with `weightedDPD`. -/
theorem popWeightedDPD_eq_weightedDPD {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) :
    popWeightedDPD x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ
        (toLp 2 (empFailureProp K n)) θ =
      weightedDPD x τ K n γ θ := by
  rw [popWeightedDPD_def, weightedDPD_def]

/-- On empirical frequencies `p_i = n_i / K_i` and weights `w_i = K_i / K`, `popWeightedDPDCore`
agrees with `weightedDPDCore`. -/
theorem popWeightedDPDCore_eq_weightedDPDCore {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) :
    popWeightedDPDCore x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ
        (toLp 2 (empFailureProp K n)) θ =
      weightedDPDCore x τ K n γ θ := by
  rw [popWeightedDPDCore_def, weightedDPDCore_def]

/-- On empirical frequencies `p_i = n_i / K_i` and weights `w_i = K_i / K`, `popWeightedKL` agrees
with `weightedKL`. -/
theorem popWeightedKL_eq_weightedKL {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (θ : ParamSpace J) :
    popWeightedKL x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ))
        (toLp 2 (empFailureProp K n)) θ =
      weightedKL x τ K n θ := by
  rw [popWeightedKL_def, weightedKL_def]

/-- Minimizing `popWeightedDPD` over any set `S` is equivalent to minimizing
`popWeightedDPDCore`. -/
theorem isMinOn_popWeightedDPD_iff_isMinOn_popWeightedDPDCore {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ) (γ : ℝ)
    (p : EuclideanSpace ℝ (Fin I)) (S : Set (ParamSpace J)) (θ₀ : ParamSpace J) :
    IsMinOn (popWeightedDPD x τ w γ p) S θ₀ ↔
      IsMinOn (popWeightedDPDCore x τ w γ p) S θ₀ := by
  let C : ℝ := ∑ i : Fin I, w i * ((1 / γ) * ((p i) ^ (γ + 1) + (1 - p i) ^ (γ + 1)))
  have heq (θ : ParamSpace J) :
      popWeightedDPD x τ w γ p θ = popWeightedDPDCore x τ w γ p θ + C := by
    rw [popWeightedDPD_def, popWeightedDPDCore_def]
    simp only [dpdBernoulli_eq_core_add, mul_add, Finset.sum_add_distrib, C]
  constructor <;> intro h θ hθ
  · have h1 : popWeightedDPD x τ w γ p θ₀ ≤ popWeightedDPD x τ w γ p θ := h hθ
    change popWeightedDPDCore x τ w γ p θ₀ ≤ popWeightedDPDCore x τ w γ p θ
    rw [heq θ₀, heq θ] at h1
    linarith
  · have h1 : popWeightedDPDCore x τ w γ p θ₀ ≤ popWeightedDPDCore x τ w γ p θ := h hθ
    change popWeightedDPD x τ w γ p θ₀ ≤ popWeightedDPD x τ w γ p θ
    rw [heq θ₀, heq θ]
    linarith

/-- Self-divergence `bernoulliKL p p = 0`. -/
@[simp]
theorem bernoulliKL_self (p : ℝ) : bernoulliKL p p = 0 := by
  rw [bernoulliKL_def]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rcases eq_or_ne (1 - p) 0 with h1p | h1p
    · have : p = 1 := by linarith
      subst this; simp
    · rw [div_self hp0, div_self h1p, Real.log_one, mul_zero, mul_zero, add_zero]

private lemma mul_log_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (b / a) ≤ b - a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using hb.le
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha_pos)) ha
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ ha_pos.ne'] at h

private lemma neg_bernoulliKL_eq {p q : ℝ} :
    -(bernoulliKL p q) = p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) := by
  rw [bernoulliKL_def]
  have flip (a b : ℝ) : -(a * Real.log (a / b)) = a * Real.log (b / a) := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [← mul_neg, ← Real.log_inv, inv_div]
  linarith [flip p q, flip (1 - p) (1 - q)]

/-- Gibbs' inequality for the Bernoulli KL divergence: `0 ≤ bernoulliKL p q` for `0 ≤ p ≤ 1`
and `0 < q < 1`. -/
theorem bernoulliKL_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ bernoulliKL p q := by
  have h1 := mul_log_div_le hp0 hq0
  have h2 := mul_log_div_le (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  linarith [neg_bernoulliKL_eq (p := p) (q := q)]

/-- Strict positivity of `bernoulliKL p q` when `0 ≤ p ≤ 1`, `0 < q < 1`, and `p ≠ q`. -/
theorem bernoulliKL_eq_zero_iff {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    bernoulliKL p q = 0 ↔ p = q := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; exact bernoulliKL_self p⟩
  by_contra hne
  have h2 := mul_log_div_le (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  have hstrict : p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) < 0 := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · rw [zero_mul, zero_add, sub_zero, one_mul, div_one]
      exact (Real.log_lt_sub_one_of_pos (sub_pos.mpr hq1) (by linarith)).trans_le (by linarith)
    · have hdiv_ne : q / p ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hp_pos.ne').mp h).symm
      have hlt := mul_lt_mul_of_pos_left
        (Real.log_lt_sub_one_of_pos (div_pos hq0 hp_pos) hdiv_ne) hp_pos
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne'] at hlt
      linarith
  linarith [neg_bernoulliKL_eq (p := p) (q := q)]

/-- At `p₀ i = modelFailureProb x τ θ₀ i`, `popWeightedDPD` vanishes at `θ₀`. -/
@[simp]
theorem popWeightedDPD_self_eq_zero {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) {γ : ℝ} (hγ : 0 < γ) (hτ : ∀ i, 0 < τ i) (θ₀ : ParamSpace J) :
    popWeightedDPD x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ₀ = 0 := by
  rw [popWeightedDPD_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hF0 : 0 < modelFailureProb x τ θ₀ i := modelFailureProb_pos θ₀ (hτ i)
  have hF1 : modelFailureProb x τ θ₀ i < 1 := modelFailureProb_lt_one θ₀ (hτ i)
  have h0 : dpdBernoulli γ (modelFailureProb x τ θ₀ i) (modelFailureProb x τ θ₀ i) = 0 :=
    (dpdBernoulli_eq_zero_iff hγ hF0.le hF1.le hF0 hF1).mpr rfl
  simp [h0]

/-- At `p₀ i = modelFailureProb x τ θ₀ i`, `popWeightedKL` vanishes at `θ₀`. -/
@[simp]
theorem popWeightedKL_self_eq_zero {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (θ₀ : ParamSpace J) :
    popWeightedKL x τ w (toLp 2 (modelFailureProb x τ θ₀)) θ₀ = 0 := by
  rw [popWeightedKL_def]
  simp [bernoulliKL_self]

/-- **Fisher consistency (`γ > 0`)**: at `p₀ i = modelFailureProb x τ θ₀ i`, `θ₀` is a global
minimizer of `popWeightedDPD x τ w γ p₀` on `Set.univ`. -/
theorem isMinOn_popWeightedDPD_self {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) {γ : ℝ} (hγ : 0 < γ) (hτ : ∀ i, 0 < τ i) (hw : ∀ i, 0 ≤ w i)
    (θ₀ : ParamSpace J) :
    IsMinOn (popWeightedDPD x τ w γ (toLp 2 (modelFailureProb x τ θ₀))) Set.univ θ₀ := by
  intro θ _
  change popWeightedDPD x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ₀ ≤
    popWeightedDPD x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ
  rw [popWeightedDPD_self_eq_zero x τ w hγ hτ θ₀, popWeightedDPD_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) ?_
  exact dpdBernoulli_nonneg hγ
    (modelFailureProb_pos θ₀ (hτ i)).le (modelFailureProb_lt_one θ₀ (hτ i)).le
    (modelFailureProb_pos θ (hτ i)) (modelFailureProb_lt_one θ (hτ i))

/-- **Fisher consistency (`γ > 0`, core objective)**: `θ₀` is a global minimizer of `H_γ` at `p₀
i = modelFailureProb x τ θ₀ i`. -/
theorem isMinOn_popWeightedDPDCore_self {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) {γ : ℝ} (hγ : 0 < γ) (hτ : ∀ i, 0 < τ i) (hw : ∀ i, 0 ≤ w i)
    (θ₀ : ParamSpace J) :
    IsMinOn (popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₀))) Set.univ θ₀ :=
  (isMinOn_popWeightedDPD_iff_isMinOn_popWeightedDPDCore x τ w γ
    (toLp 2 (modelFailureProb x τ θ₀)) Set.univ θ₀).mp
    (isMinOn_popWeightedDPD_self x τ w hγ hτ hw θ₀)

/-- **Fisher consistency (`γ = 0`, MLE)**: at `p₀ i = modelFailureProb x τ θ₀ i`, `θ₀` is a
global minimizer of `popWeightedKL x τ w p₀` on `Set.univ`. -/
theorem isMinOn_popWeightedKL_self {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (hτ : ∀ i, 0 < τ i) (hw : ∀ i, 0 ≤ w i) (θ₀ : ParamSpace J) :
    IsMinOn (popWeightedKL x τ w (toLp 2 (modelFailureProb x τ θ₀))) Set.univ θ₀ := by
  intro θ _
  change popWeightedKL x τ w (toLp 2 (modelFailureProb x τ θ₀)) θ₀ ≤
    popWeightedKL x τ w (toLp 2 (modelFailureProb x τ θ₀)) θ
  rw [popWeightedKL_self_eq_zero, popWeightedKL_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) ?_
  exact bernoulliKL_nonneg
    (modelFailureProb_pos θ₀ (hτ i)).le (modelFailureProb_lt_one θ₀ (hτ i)).le
    (modelFailureProb_pos θ (hτ i)) (modelFailureProb_lt_one θ (hτ i))

/-- **Strict uniqueness of Fisher consistency (`γ > 0`)**: when `w_i > 0` and the model failure
probabilities identify `θ₀`, `θ₀` is the unique global minimizer of `popWeightedDPD` and
`popWeightedDPDCore`. -/
theorem popWeightedDPD_self_lt_of_ne {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) {γ : ℝ} (hγ : 0 < γ) (hτ : ∀ i, 0 < τ i) (hw : ∀ i, 0 < w i)
    {θ₀ θ : ParamSpace J}
    (hident : ∀ θ', (∀ i, modelFailureProb x τ θ' i = modelFailureProb x τ θ₀ i) → θ' = θ₀)
    (hne : θ ≠ θ₀) :
    popWeightedDPD x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ₀ <
      popWeightedDPD x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ := by
  have hle : popWeightedDPD x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ₀ ≤
      popWeightedDPD x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ :=
    isMinOn_popWeightedDPD_self x τ w hγ hτ (fun i ↦ (hw i).le) θ₀ (Set.mem_univ θ)
  rw [popWeightedDPD_self_eq_zero x τ w hγ hτ θ₀] at hle ⊢
  refine lt_of_le_of_ne hle fun heq ↦ hne (hident θ fun i ↦ ?_)
  have hsum : ∑ j : Fin I, w j *
      dpdBernoulli γ (modelFailureProb x τ θ₀ j) (modelFailureProb x τ θ j) = 0 := by
    simpa [popWeightedDPD_def] using heq.symm
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw j).le
    (dpdBernoulli_nonneg hγ (modelFailureProb_pos θ₀ (hτ j)).le
      (modelFailureProb_lt_one θ₀ (hτ j)).le (modelFailureProb_pos θ (hτ j))
      (modelFailureProb_lt_one θ (hτ j)))).mp hsum i (Finset.mem_univ i)
  have hdpd0 : dpdBernoulli γ (modelFailureProb x τ θ₀ i) (modelFailureProb x τ θ i) = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (hw i).ne'
  exact ((dpdBernoulli_eq_zero_iff hγ
    (modelFailureProb_pos θ₀ (hτ i)).le (modelFailureProb_lt_one θ₀ (hτ i)).le
    (modelFailureProb_pos θ (hτ i)) (modelFailureProb_lt_one θ (hτ i))).mp hdpd0).symm

/-- **Strict uniqueness of Fisher consistency (`γ > 0`, core objective)**: when `w_i > 0` and
the model failure probabilities identify `θ₀`, `θ₀` is the unique global minimizer of
`popWeightedDPDCore`. -/
theorem popWeightedDPDCore_self_lt_of_ne {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) {γ : ℝ} (hγ : 0 < γ) (hτ : ∀ i, 0 < τ i) (hw : ∀ i, 0 < w i)
    {θ₀ θ : ParamSpace J}
    (hident : ∀ θ', (∀ i, modelFailureProb x τ θ' i = modelFailureProb x τ θ₀ i) → θ' = θ₀)
    (hne : θ ≠ θ₀) :
    popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ₀ <
      popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ := by
  let p₀ := toLp 2 (modelFailureProb x τ θ₀)
  let C : ℝ := ∑ i : Fin I, w i * ((1 / γ) * ((p₀ i) ^ (γ + 1) + (1 - p₀ i) ^ (γ + 1)))
  have heq (θ' : ParamSpace J) :
      popWeightedDPD x τ w γ p₀ θ' = popWeightedDPDCore x τ w γ p₀ θ' + C := by
    rw [popWeightedDPD_def, popWeightedDPDCore_def]
    simp only [dpdBernoulli_eq_core_add, mul_add, Finset.sum_add_distrib, C]
  have hlt := popWeightedDPD_self_lt_of_ne x τ w hγ hτ hw hident hne
  change popWeightedDPD x τ w γ p₀ θ₀ < popWeightedDPD x τ w γ p₀ θ at hlt
  rw [heq θ₀, heq θ] at hlt
  linarith

/-- **Strict uniqueness of Fisher consistency (`γ = 0`, MLE)**: when `w_i > 0` and the model
failure probabilities identify `θ₀`, `θ₀` is the unique global minimizer of `popWeightedKL`. -/
theorem popWeightedKL_self_lt_of_ne {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (hτ : ∀ i, 0 < τ i) (hw : ∀ i, 0 < w i)
    {θ₀ θ : ParamSpace J}
    (hident : ∀ θ', (∀ i, modelFailureProb x τ θ' i = modelFailureProb x τ θ₀ i) → θ' = θ₀)
    (hne : θ ≠ θ₀) :
    popWeightedKL x τ w (toLp 2 (modelFailureProb x τ θ₀)) θ₀ <
      popWeightedKL x τ w (toLp 2 (modelFailureProb x τ θ₀)) θ := by
  have hle : popWeightedKL x τ w (toLp 2 (modelFailureProb x τ θ₀)) θ₀ ≤
      popWeightedKL x τ w (toLp 2 (modelFailureProb x τ θ₀)) θ :=
    isMinOn_popWeightedKL_self x τ w hτ (fun i ↦ (hw i).le) θ₀ (Set.mem_univ θ)
  rw [popWeightedKL_self_eq_zero] at hle ⊢
  refine lt_of_le_of_ne hle fun heq ↦ hne (hident θ fun i ↦ ?_)
  have hsum : ∑ j : Fin I, w j *
      bernoulliKL (modelFailureProb x τ θ₀ j) (modelFailureProb x τ θ j) = 0 := by
    simpa [popWeightedKL_def] using heq.symm
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw j).le
    (bernoulliKL_nonneg (modelFailureProb_pos θ₀ (hτ j)).le
      (modelFailureProb_lt_one θ₀ (hτ j)).le (modelFailureProb_pos θ (hτ j))
      (modelFailureProb_lt_one θ (hτ j)))).mp hsum i (Finset.mem_univ i)
  have hkl0 : bernoulliKL (modelFailureProb x τ θ₀ i) (modelFailureProb x τ θ i) = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (hw i).ne'
  exact ((bernoulliKL_eq_zero_iff
    (modelFailureProb_pos θ₀ (hτ i)).le (modelFailureProb_lt_one θ₀ (hτ i)).le
    (modelFailureProb_pos θ (hτ i)) (modelFailureProb_lt_one θ (hτ i))).mp hkl0).symm

/-- Population estimating score vector `Φ(θ, p)` (`\label{eq:ecuacionesIF}`, divided by `γ + 1`
for `γ > 0`, and equally valid at `γ = 0`):
`∑ i, (w_i * (F_i(θ) - p_i) * (F_i(θ)^(γ - 1) + R_i(θ)^(γ - 1))) • ∇F_i(θ)`. -/
def logLogisticPopScoreVec {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) : ParamSpace J :=
  ∑ i : Fin I,
    (w i * (modelFailureProb x τ θ i - p i) *
      ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1))) •
      modelFailureGrad x τ θ i

/-- Unfolding lemma for `logLogisticPopScoreVec`. -/
theorem logLogisticPopScoreVec_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) :
    logLogisticPopScoreVec x τ w γ p θ =
      ∑ i : Fin I,
        (w i * (modelFailureProb x τ θ i - p i) *
          ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1))) •
          modelFailureGrad x τ θ i := rfl

/-- At the model failure probability vector `p₀ i = modelFailureProb x τ θ₀ i`,
`logLogisticPopScoreVec` vanishes at `θ₀`. -/
@[simp]
theorem logLogisticPopScoreVec_self {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) :
    logLogisticPopScoreVec x τ w γ (toLp 2 (modelFailureProb x τ θ₀)) θ₀ = 0 := by
  rw [logLogisticPopScoreVec_def]
  simp

/-- PMF sum representation of `logLogisticPopScoreVec`, matching the bracketed sum in
`\label{eq:ecuacionesIF}`. -/
theorem logLogisticPopScoreVec_eq_pmf_sum {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J)
    (hτ : ∀ i, 0 < τ i) :
    logLogisticPopScoreVec x τ w γ p θ =
      ∑ i : Fin I, w i • ∑ y : Fin 2,
        ((modelProbVec x τ θ i y) ^ γ -
          (modelProbVec x τ θ i y) ^ (γ - 1) * trueProbVec p i y) •
          modelProbGrad x τ θ i y := by
  rw [logLogisticPopScoreVec_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
  have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
  have hFpow : (modelFailureProb x τ θ i) ^ γ =
      (modelFailureProb x τ θ i) ^ (γ - 1) * modelFailureProb x τ θ i := by
    conv_lhs => rw [← sub_add_cancel γ 1]
    rw [Real.rpow_add hF, Real.rpow_one]
  have hRpow : (modelSurvivalProb x τ θ i) ^ γ =
      (modelSurvivalProb x τ θ i) ^ (γ - 1) * modelSurvivalProb x τ θ i := by
    conv_lhs => rw [← sub_add_cancel γ 1]
    rw [Real.rpow_add hR, Real.rpow_one]
  rw [Fin.sum_univ_two, modelProbVec_def, trueProbVec_def, modelProbGrad_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_neg]
  rw [← neg_smul, ← add_smul, smul_smul, hFpow, hRpow,
    show modelSurvivalProb x τ θ i = 1 - modelFailureProb x τ θ i from rfl]
  congr 1; ring

/-- Relationship between the sample score `logLogisticScoreVec` and `logLogisticPopScoreVec` at
empirical proportions `p_i = n_i / K_i` and weights `w_i = K_i / K`. -/
theorem smul_logLogisticPopScoreVec_eq_logLogisticScoreVec {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ)
    (γ : ℝ) (θ : ParamSpace J) (hτ : ∀ i, 0 < τ i) (hK : ∀ i, 0 < K i)
    (hKtot : 0 < totalDevices K) :
    (totalDevices K : ℝ) •
        logLogisticPopScoreVec x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ
          (toLp 2 (empFailureProp K n)) θ =
      logLogisticScoreVec x τ K n γ θ := by
  rw [logLogisticPopScoreVec_def, logLogisticScoreVec_eq_sum_grad x τ K n γ θ hτ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]; congr 1
  have hKi : (K i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK i)).ne'
  have hKtot_ne : (totalDevices K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKtot).ne'
  simp only [empFailureProp_def]; field_simp [hKi, hKtot_ne]

private lemma rpow_eq_rpow_sub_one_mul {x γ : ℝ} (hx : 0 < x) :
    x ^ γ = x ^ (γ - 1) * x := by
  conv_lhs => rw [← sub_add_cancel γ 1]
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma hasDerivAt_bernoulliKL {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (bernoulliKL p) (-p / q + (1 - p) / (1 - q)) q := by
  have h1 : HasDerivAt (fun u : ℝ ↦ p * Real.log (p / u)) (-p / q) q := by
    by_cases hp0 : p = 0
    · simpa [hp0] using hasDerivAt_const q (0 : ℝ)
    · have hdiv := (hasDerivAt_const q p).div (hasDerivAt_id q) hq0.ne'
      have hd := (Real.hasDerivAt_log (div_ne_zero hp0 hq0.ne')).comp q hdiv
      refine (hd.const_mul p).congr_deriv ?_
      simp only [id_eq, zero_mul, mul_one, zero_sub]
      field_simp [hp0, hq0.ne']
  have h2 : HasDerivAt (fun u : ℝ ↦ (1 - p) * Real.log ((1 - p) / (1 - u)))
      ((1 - p) / (1 - q)) q := by
    by_cases hp1 : 1 - p = 0
    · simpa [hp1] using hasDerivAt_const q (0 : ℝ)
    · have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
      have hdiv := (hasDerivAt_const q (1 - p)).div ((hasDerivAt_id q).const_sub 1) h1q
      have hd := (Real.hasDerivAt_log (div_ne_zero hp1 h1q)).comp q hdiv
      refine (hd.const_mul (1 - p)).congr_deriv ?_
      simp only [id_eq, zero_mul, zero_sub, mul_neg, neg_neg]
      field_simp [hp1, h1q]
  exact h1.add h2

/-- **Repaired estimating derivative identity (`\label{eq:ecuacionesIF}`, `γ > 0`)**:
the Fréchet derivative of `H_γ` (`popWeightedDPDCore`) at `θ` is represented by
`(γ + 1) • logLogisticPopScoreVec x τ w γ p θ` (making explicit the factor `(γ + 1)` omitted in
`\label{eq:ecuacionesIF}`). -/
theorem hasFDerivAt_popWeightedDPDCore {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) {γ : ℝ} (hγ : 0 < γ) (hτ : ∀ i, 0 < τ i)
    (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) :
    HasFDerivAt (popWeightedDPDCore x τ w γ p)
      (innerSL ℝ ((γ + 1) • logLogisticPopScoreVec x τ w γ p θ)) θ := by
  have hterm (i : Fin I) :
      HasFDerivAt (fun θ' ↦ w i * dpdBernoulliCore γ (p i) (modelFailureProb x τ θ' i))
        (innerSL ℝ (((γ + 1) * (w i * (modelFailureProb x τ θ i - p i) *
          ((modelFailureProb x τ θ i) ^ (γ - 1) +
            (modelSurvivalProb x τ θ i) ^ (γ - 1)))) • modelFailureGrad x τ θ i)) θ := by
    let q := modelFailureProb x τ θ i
    have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
    have hR : 0 < 1 - q := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) q := by
      simpa using (hasDerivAt_id q).const_sub 1
    have hq1 : HasDerivAt (fun u : ℝ ↦ u ^ (γ + 1)) ((γ + 1) * q ^ γ) q :=
      (Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hF.ne')).congr_deriv (by dsimp [q]; simp)
    have hq2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (γ + 1)) ((γ + 1) * (1 - q) ^ γ * (-1)) q :=
      ((Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hR.ne')).congr_deriv
        (by dsimp [q]; simp)).comp q hsub
    have hq3 : HasDerivAt (fun u : ℝ ↦ u ^ γ) (γ * q ^ (γ - 1)) q :=
      Real.hasDerivAt_rpow_const (p := γ) (Or.inl hF.ne')
    have hq4 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ γ) (γ * (1 - q) ^ (γ - 1) * (-1)) q :=
      (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hR.ne')).comp q hsub
    have hcore : HasDerivAt (dpdBernoulliCore γ (p i))
        (((γ + 1) * q ^ γ + (γ + 1) * (1 - q) ^ γ * (-1)) -
          ((γ + 1) / γ) * (p i * (γ * q ^ (γ - 1)) +
            (1 - p i) * (γ * (1 - q) ^ (γ - 1) * (-1)))) q := by
      rw [show dpdBernoulliCore γ (p i) = fun u : ℝ ↦ (u ^ (γ + 1) + (1 - u) ^ (γ + 1)) -
          ((γ + 1) / γ) * (p i * u ^ γ + (1 - p i) * (1 - u) ^ γ) from
        funext (dpdBernoulliCore_def γ (p i))]
      exact (hq1.add hq2).sub (((hq3.const_mul _).add (hq4.const_mul _)).const_mul ((γ + 1) / γ))
    refine ((hcore.comp_hasFDerivAt θ (hasFDerivAt_modelFailureProb x τ (hτ i) θ)).const_mul
      (w i)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      conj_trivial]
    rw [show modelSurvivalProb x τ θ i = 1 - q from rfl,
      rpow_eq_rpow_sub_one_mul hF, rpow_eq_rpow_sub_one_mul hR]
    field_simp [hγ.ne']
    ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have heq_fun : popWeightedDPDCore x τ w γ p = ∑ i : Fin I, fun θ' ↦
      w i * dpdBernoulliCore γ (p i) (modelFailureProb x τ θ' i) := by
    ext θ'; simp [popWeightedDPDCore_def, Finset.sum_apply]
  rw [heq_fun]
  refine hsum.congr_fderiv ?_
  ext v
  rw [logLogisticPopScoreVec_def, Finset.smul_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, sum_inner, smul_smul,
    inner_smul_left, conj_trivial]

/-- Fréchet derivative of `popWeightedKL x τ w p` at `θ` (`γ = 0`). -/
theorem hasFDerivAt_popWeightedKL {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (hτ : ∀ i, 0 < τ i) (p : EuclideanSpace ℝ (Fin I)) (θ : ParamSpace J) :
    HasFDerivAt (popWeightedKL x τ w p)
      (innerSL ℝ (logLogisticPopScoreVec x τ w 0 p θ)) θ := by
  have hterm (i : Fin I) :
      HasFDerivAt (fun θ' ↦ w i * bernoulliKL (p i) (modelFailureProb x τ θ' i))
        (innerSL ℝ ((w i * (modelFailureProb x τ θ i - p i) *
          ((modelFailureProb x τ θ i) ^ ((0 : ℝ) - 1) +
            (modelSurvivalProb x τ θ i) ^ ((0 : ℝ) - 1))) • modelFailureGrad x τ θ i)) θ := by
    have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
    have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
    have hkl := hasDerivAt_bernoulliKL (p := p i) hF (modelFailureProb_lt_one θ (hτ i))
    refine ((hkl.comp_hasFDerivAt θ (hasFDerivAt_modelFailureProb x τ (hτ i) θ)).const_mul
      (w i)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      conj_trivial, zero_sub, Real.rpow_neg_one, modelSurvivalProb_def]
    have hR_ne : 1 - modelFailureProb x τ θ i ≠ 0 := hR.ne'
    field_simp [hF.ne', hR_ne]
    ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have heq_fun : popWeightedKL x τ w p = ∑ i : Fin I, fun θ' ↦
      w i * bernoulliKL (p i) (modelFailureProb x τ θ' i) := by
    ext θ'; simp [popWeightedKL_def, Finset.sum_apply]
  rw [heq_fun]
  refine hsum.congr_fderiv ?_
  ext v
  rw [logLogisticPopScoreVec_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, sum_inner,
    inner_smul_left, conj_trivial]

end PopulationObjective

/-! ### 2. Statistical Functional `wmdpFunctional` via the Implicit Function Theorem -/

section ImplicitFunctional

private lemma contDiff_aParam {J : ℕ} (j : Fin (J + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace J ↦ aParam θ j) :=
  (EuclideanSpace.proj (Sum.inl j) : ParamSpace J →L[ℝ] ℝ).contDiff

private lemma contDiff_bParam {J : ℕ} (j : Fin (J + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace J ↦ bParam θ j) :=
  (EuclideanSpace.proj (Sum.inr j) : ParamSpace J →L[ℝ] ℝ).contDiff

private lemma contDiff_logLinearAlpha {J : ℕ} (x : Fin (J + 1) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace J ↦ logLinearAlpha x θ) :=
  ContDiff.exp (ContDiff.sum fun j _ ↦ (contDiff_aParam j).mul contDiff_const)

private lemma contDiff_logLinearBeta {J : ℕ} (x : Fin (J + 1) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace J ↦ logLinearBeta x θ) :=
  ContDiff.exp (ContDiff.sum fun j _ ↦ (contDiff_bParam j).mul contDiff_const)

private lemma modelFailureProb_eq_inv_one_add_exp {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) {i : Fin I} (hτ : 0 < τ i) (θ : ParamSpace J) :
    modelFailureProb x τ θ i =
      (1 + Real.exp (-(logLinearBeta (x i) θ *
        (Real.log (τ i) - ∑ j : Fin (J + 1), aParam θ j * x i j))))⁻¹ := by
  rw [modelFailureProb_eq θ hτ]
  have hα : 0 < logLinearAlpha (x i) θ := logLinearAlpha_pos _ _
  have hL : Real.exp (logLinearBeta (x i) θ * (Real.log (τ i) - ∑ j, aParam θ j * x i j)) =
      (τ i / logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ := by
    rw [Real.rpow_def_of_pos (div_pos hτ hα), Real.log_div hτ.ne' hα.ne', log_logLinearAlpha,
      mul_comm]
  rw [Real.exp_neg, hL, Real.div_rpow hτ.le hα.le, inv_div]
  have hα_pos : 0 < (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ :=
    Real.rpow_pos_of_pos hα _
  have ht_pos : 0 < (τ i) ^ logLinearBeta (x i) θ := Real.rpow_pos_of_pos hτ _
  have hden : 0 < (τ i) ^ logLinearBeta (x i) θ +
      (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ := by positivity
  field_simp [hα_pos.ne', ht_pos.ne', hden.ne']

private lemma contDiff_modelFailureProb {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) {i : Fin I} (hτ : 0 < τ i) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) := by
  rw [show (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) = fun θ ↦
      (1 + Real.exp (-(logLinearBeta (x i) θ *
        (Real.log (τ i) - ∑ j : Fin (J + 1), aParam θ j * x i j))))⁻¹ from
    funext (modelFailureProb_eq_inv_one_add_exp x τ hτ)]
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace J ↦
      logLinearBeta (x i) θ * (Real.log (τ i) - ∑ j : Fin (J + 1), aParam θ j * x i j)) :=
    (contDiff_logLinearBeta (x i)).mul
      (contDiff_const.sub (ContDiff.sum fun j _ ↦ (contDiff_aParam j).mul contDiff_const))
  exact (contDiff_const.add hL.neg.exp).inv fun _ ↦ by positivity

/-- Strict Fréchet derivative of `θ ↦ modelFailureProb x τ θ i` at `θ` when `0 < τ i`. -/
theorem hasStrictFDerivAt_modelFailureProb {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) {i : Fin I} (hτ : 0 < τ i) (θ : ParamSpace J) :
    HasStrictFDerivAt (fun θ' ↦ modelFailureProb x τ θ' i)
      (innerSL ℝ (modelFailureGrad x τ θ i)) θ :=
  (contDiff_modelFailureProb x τ hτ).contDiffAt.hasStrictFDerivAt
    (hasFDerivAt_modelFailureProb x τ hτ θ) (by simp)

private lemma contDiff_modelFailureGrad {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) {i : Fin I} (hτ : 0 < τ i) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace J ↦ modelFailureGrad x τ θ i) := by
  let e : (Fin (J + 1) ⊕ Fin (J + 1) → ℝ) →L[ℝ] ParamSpace J :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap
  let g : ParamSpace J → Fin (J + 1) ⊕ Fin (J + 1) → ℝ := fun θ t ↦ match t with
    | Sum.inl j => -(modelFailureProb x τ θ i * (1 - modelFailureProb x τ θ i) *
        logLinearBeta (x i) θ * x i j)
    | Sum.inr j => modelFailureProb x τ θ i * (1 - modelFailureProb x τ θ i) *
        (Real.log (τ i) - ∑ k : Fin (J + 1), aParam θ k * x i k) *
        logLinearBeta (x i) θ * x i j
  have heq : (fun θ : ParamSpace J ↦ modelFailureGrad x τ θ i) = fun θ ↦ e (g θ) := by
    ext θ s
    have hlog : Real.log (τ i / logLinearAlpha (x i) θ) =
        Real.log (τ i) - ∑ k : Fin (J + 1), aParam θ k * x i k := by
      rw [Real.log_div hτ.ne' (logLinearAlpha_pos _ _).ne', log_logLinearAlpha]
    rcases s with j | j <;>
      simp [e, g, modelFailureGrad_def, modelSurvivalProb_def, mkParam_def, hlog]
  rw [heq]
  refine e.contDiff.comp (contDiff_pi.mpr fun t ↦ ?_)
  have hF := contDiff_modelFailureProb x τ hτ
  have hR : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace J ↦ 1 - modelFailureProb x τ θ i) :=
    contDiff_const.sub hF
  have hβ := contDiff_logLinearBeta (x i)
  have hlog : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ParamSpace J ↦
      Real.log (τ i) - ∑ k : Fin (J + 1), aParam θ k * x i k) :=
    contDiff_const.sub (ContDiff.sum fun k _ ↦ (contDiff_aParam k).mul contDiff_const)
  rcases t with j | j
  · exact (((hF.mul hR).mul hβ).mul contDiff_const).neg
  · exact (((hF.mul hR).mul hlog).mul hβ).mul contDiff_const

/-- Action of `(logLogisticJMatrix x τ w γ θ₀).toEuclideanCLM` on `h : ParamSpace J`. -/
theorem toEuclideanCLM_logLogisticJMatrix_apply {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ h : ParamSpace J) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀) h =
      ∑ i : Fin I,
        (w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
          (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) *
          ⟪modelFailureGrad x τ θ₀ i, h⟫) • modelFailureGrad x τ θ₀ i := by
  ext s
  rw [logLogisticJMatrix_eq_dpdJMatrix, dpdJMatrix_def, Matrix.toEuclideanCLM_apply_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.sum_mul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ⟪modelFailureGrad x τ θ₀ i, h⟫ =
      ∑ t : Fin (J + 1) ⊕ Fin (J + 1), modelFailureGrad x τ θ₀ i t * h t := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ by
    rw [modelSurvivalProb_def]
    ring

/-- Partial Fréchet derivative of `(θ, p) ↦ logLogisticPopScoreVec x τ w γ p θ` with respect to
`p` at `(θ₀, p₀)`. -/
def logLogisticPopScoreDerivP {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) : EuclideanSpace ℝ (Fin I) →L[ℝ] ParamSpace J :=
  -∑ i : Fin I,
    ((w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
        (modelSurvivalProb x τ θ₀ i) ^ (γ - 1))) •
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin I) →L[ℝ] ℝ)).smulRight
      (modelFailureGrad x τ θ₀ i)

/-- Unfolding lemma for `logLogisticPopScoreDerivP`. -/
theorem logLogisticPopScoreDerivP_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) :
    logLogisticPopScoreDerivP x τ w γ θ₀ =
      -∑ i : Fin I,
        ((w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
            (modelSurvivalProb x τ θ₀ i) ^ (γ - 1))) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin I) →L[ℝ] ℝ)).smulRight
          (modelFailureGrad x τ θ₀ i) := rfl

/-- Evaluation formula for `logLogisticPopScoreDerivP`:
`h_p ↦ -∑ i, w_i * (F_i^(γ - 1) + R_i^(γ - 1)) * h_p i • ∇F_i(θ₀)`. -/
@[simp, grind =]
theorem logLogisticPopScoreDerivP_apply {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (h : EuclideanSpace ℝ (Fin I)) :
    logLogisticPopScoreDerivP x τ w γ θ₀ h =
      -∑ i : Fin I,
        (w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
          (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) * h i) • modelFailureGrad x τ θ₀ i := by
  rw [logLogisticPopScoreDerivP_def]
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rfl

/-- Joint strict Fréchet differentiability of `(θ, p) ↦ logLogisticPopScoreVec x τ w γ p θ` at
`(θ₀, toLp 2 (modelFailureProb x τ θ₀))`. -/
theorem hasStrictFDerivAt_logLogisticPopScoreVec {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i) :
    HasStrictFDerivAt
      (fun z : ParamSpace J × EuclideanSpace ℝ (Fin I) ↦
        logLogisticPopScoreVec x τ w γ z.2 z.1)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)).coprod
        (logLogisticPopScoreDerivP x τ w γ θ₀))
      (θ₀, toLp 2 (modelFailureProb x τ θ₀)) := by
  let p₀ : EuclideanSpace ℝ (Fin I) := toLp 2 (modelFailureProb x τ θ₀)
  let fstL := ContinuousLinearMap.fst ℝ (ParamSpace J) (EuclideanSpace ℝ (Fin I))
  let sndL := ContinuousLinearMap.snd ℝ (ParamSpace J) (EuclideanSpace ℝ (Fin I))
  have hfst : HasStrictFDerivAt Prod.fst fstL (θ₀, p₀) := hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt Prod.snd sndL (θ₀, p₀) := hasStrictFDerivAt_snd
  have hterm (i : Fin I) :
      HasStrictFDerivAt
        (fun z : ParamSpace J × EuclideanSpace ℝ (Fin I) ↦
          (w i * (modelFailureProb x τ z.1 i - z.2 i) *
            ((modelFailureProb x τ z.1 i) ^ (γ - 1) +
              (modelSurvivalProb x τ z.1 i) ^ (γ - 1))) • modelFailureGrad x τ z.1 i)
        (((((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
            (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) * w i) •
          ((innerSL ℝ (modelFailureGrad x τ θ₀ i)).comp fstL -
            (EuclideanSpace.proj i).comp sndL)).smulRight (modelFailureGrad x τ θ₀ i))
        (θ₀, p₀) := by
    have hF_pos := modelFailureProb_pos (x := x) (τ := τ) θ₀ (hτ i)
    have hR_pos := modelSurvivalProb_pos (x := x) (τ := τ) θ₀ (hτ i)
    have hF_deriv : HasStrictFDerivAt
        (fun z : ParamSpace J × EuclideanSpace ℝ (Fin I) ↦ modelFailureProb x τ z.1 i)
        ((innerSL ℝ (modelFailureGrad x τ θ₀ i)).comp fstL) (θ₀, p₀) :=
      (hasStrictFDerivAt_modelFailureProb x τ (hτ i) θ₀).comp (θ₀, p₀) hfst
    have hp_deriv : HasStrictFDerivAt
        (fun z : ParamSpace J × EuclideanSpace ℝ (Fin I) ↦ z.2 i)
        ((EuclideanSpace.proj i).comp sndL) (θ₀, p₀) :=
      (PiLp.hasStrictFDerivAt_apply 2 p₀ i).comp (θ₀, p₀) hsnd
    have hf_deriv := (hF_deriv.sub hp_deriv).const_mul (w i)
    have hFg_deriv :=
      (Real.hasStrictDerivAt_rpow_const_of_ne hF_pos.ne' (γ - 1)).comp_hasStrictFDerivAt
        (θ₀, p₀) hF_deriv
    have hR_deriv : HasStrictFDerivAt
        (fun z : ParamSpace J × EuclideanSpace ℝ (Fin I) ↦ modelSurvivalProb x τ z.1 i)
        (-((innerSL ℝ (modelFailureGrad x τ θ₀ i)).comp fstL)) (θ₀, p₀) := by
      rw [show (fun z : ParamSpace J × EuclideanSpace ℝ (Fin I) ↦
          modelSurvivalProb x τ z.1 i) = fun z ↦ 1 - modelFailureProb x τ z.1 i from rfl]
      exact hF_deriv.const_sub 1
    have hRg_deriv :=
      (Real.hasStrictDerivAt_rpow_const_of_ne hR_pos.ne' (γ - 1)).comp_hasStrictFDerivAt
        (θ₀, p₀) hR_deriv
    have hv_deriv : HasStrictFDerivAt
        (fun z : ParamSpace J × EuclideanSpace ℝ (Fin I) ↦ modelFailureGrad x τ z.1 i)
        ((fderiv ℝ (fun θ ↦ modelFailureGrad x τ θ i) θ₀).comp fstL) (θ₀, p₀) :=
      ((contDiff_modelFailureGrad x τ (hτ i)).contDiffAt.hasStrictFDerivAt_fderiv (by simp)).comp
        (θ₀, p₀) hfst
    have hsmul := (hf_deriv.mul (hFg_deriv.add hRg_deriv)).smul hv_deriv
    have hzero : w i * (modelFailureProb x τ θ₀ i - p₀ i) = 0 := by simp [p₀]
    refine hsmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨hθ, hp⟩; ext s
    simp [hzero, mul_assoc, mul_comm, mul_left_comm]
  have hsum := HasStrictFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have heq_fun : (fun z : ParamSpace J × EuclideanSpace ℝ (Fin I) ↦
      logLogisticPopScoreVec x τ w γ z.2 z.1) = ∑ i : Fin I, fun z ↦
        (w i * (modelFailureProb x τ z.1 i - z.2 i) *
          ((modelFailureProb x τ z.1 i) ^ (γ - 1) +
            (modelSurvivalProb x τ z.1 i) ^ (γ - 1))) • modelFailureGrad x τ z.1 i := by
    ext z s; simp [logLogisticPopScoreVec_def, Finset.sum_apply]
  rw [heq_fun]
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨hθ, hp⟩; ext s
  simp only [ContinuousLinearMap.coprod_apply, toEuclideanCLM_logLogisticJMatrix_apply,
    logLogisticPopScoreDerivP_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, fstL, sndL]
  rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_sum,
    WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfst_eq :
      (ContinuousLinearMap.fst ℝ (ParamSpace J) (EuclideanSpace ℝ (Fin I))) (hθ, hp) = hθ := rfl
  have hsnd_eq :
      (ContinuousLinearMap.snd ℝ (ParamSpace J) (EuclideanSpace ℝ (Fin I))) (hθ, hp) = hp := rfl
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hfst_eq, hsnd_eq]
  ring

/-- Implicit function bundle for solving `logLogisticPopScoreVec x τ w γ p θ = 0` near
`(θ₀, p₀)` with `p₀ i = modelFailureProb x τ θ₀ i`. -/
def wmdpImplicitFun {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) :
    ImplicitFunctionData ℝ (ParamSpace J × EuclideanSpace ℝ (Fin I)) (ParamSpace J)
      (EuclideanSpace ℝ (Fin I)) where
  leftFun z := logLogisticPopScoreVec x τ w γ z.2 z.1
  leftDeriv := (Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)).coprod
    (logLogisticPopScoreDerivP x τ w γ θ₀)
  rightFun := Prod.snd
  rightDeriv := ContinuousLinearMap.snd ℝ (ParamSpace J) (EuclideanSpace ℝ (Fin I))
  pt := (θ₀, toLp 2 (modelFailureProb x τ θ₀))
  hasStrictFDerivAt_leftFun := hasStrictFDerivAt_logLogisticPopScoreVec x τ w γ θ₀ hτ
  hasStrictFDerivAt_rightFun := hasStrictFDerivAt_snd
  range_leftDeriv := by
    rw [eq_top_iff]; intro y _
    let E := (logLogisticJMatrix x τ w γ θ₀).toEuclideanCLE hdet.ne_zero
    refine ⟨(E.symm y, 0), ?_⟩
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀) (E.symm y) +
      logLogisticPopScoreDerivP x τ w γ θ₀ 0 = y
    rw [map_zero, add_zero,
      ← Matrix.coe_toEuclideanCLE (logLogisticJMatrix x τ w γ θ₀) hdet.ne_zero]
    exact E.apply_symm_apply y
  range_rightDeriv := Submodule.range_snd
  isCompl_ker := by
    let E := (logLogisticJMatrix x τ w γ θ₀).toEuclideanCLE hdet.ne_zero
    constructor
    · rw [LinearMap.disjoint_ker]
      rintro ⟨hθ, hp⟩ hleft hright
      change hp = 0 at hright; subst hright
      rw [LinearMap.mem_ker] at hleft
      change Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀) hθ +
        logLogisticPopScoreDerivP x τ w γ θ₀ 0 = 0 at hleft
      rw [map_zero, add_zero] at hleft
      have hE : E hθ = 0 := by
        change (E : ParamSpace J →L[ℝ] ParamSpace J) hθ = 0
        rw [Matrix.coe_toEuclideanCLE]; exact hleft
      have hθ0 : hθ = 0 := E.injective (hE.trans (map_zero E).symm)
      subst hθ0; rfl
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      rintro ⟨hθ, hp⟩
      let θ' : ParamSpace J := -(E.symm (logLogisticPopScoreDerivP x τ w γ θ₀ hp))
      refine ⟨(θ', hp), (hθ - θ', 0), ?_, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        change Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀) θ' +
          logLogisticPopScoreDerivP x τ w γ θ₀ hp = 0
        have hE : Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀) θ' =
            -(logLogisticPopScoreDerivP x τ w γ θ₀ hp) := by
          dsimp [θ']
          rw [map_neg, ← Matrix.coe_toEuclideanCLE (logLogisticJMatrix x τ w γ θ₀) hdet.ne_zero]
          exact congrArg Neg.neg (E.apply_symm_apply _)
        rw [hE, neg_add_cancel]
      · rw [LinearMap.mem_ker]; rfl
      · ext s <;> simp

/-- Unfolding lemma for `wmdpImplicitFun` (its left function). -/
theorem wmdpImplicitFun_leftFun {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) :
    (wmdpImplicitFun x τ w γ θ₀ hτ hdet).leftFun =
      fun z ↦ logLogisticPopScoreVec x τ w γ z.2 z.1 := rfl

/-- Local WMDPDE statistical functional `T_γ(p)` constructed via Mathlib's Implicit Function
Theorem around `(θ₀, p₀)` with `p₀ i = modelFailureProb x τ θ₀ i`. Works uniformly for all
`γ ≥ 0` (including the `γ = 0` MLE). -/
def wmdpFunctional {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (p : EuclideanSpace ℝ (Fin I)) : ParamSpace J :=
  ((wmdpImplicitFun x τ w γ θ₀ hτ hdet).implicitFunction 0 p).1

/-- Unfolding lemma for `wmdpFunctional`. -/
theorem wmdpFunctional_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) :
    wmdpFunctional x τ w γ θ₀ hτ hdet =
      fun p ↦ ((wmdpImplicitFun x τ w γ θ₀ hτ hdet).implicitFunction 0 p).1 := rfl

/-- **Fisher consistency of `T_γ`**: `wmdpFunctional` evaluates to `θ₀` at the model failure
probability vector `p₀ i = modelFailureProb x τ θ₀ i`. -/
@[simp]
theorem wmdpFunctional_self {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) :
    wmdpFunctional x τ w γ θ₀ hτ hdet (toLp 2 (modelFailureProb x τ θ₀)) = θ₀ := by
  let φ := wmdpImplicitFun x τ w γ θ₀ hτ hdet
  have himg := φ.implicitFunction_apply_image.self_of_nhds
  have hleft : φ.leftFun φ.pt = 0 := logLogisticPopScoreVec_self x τ w γ θ₀
  have hright : φ.rightFun φ.pt = toLp 2 (modelFailureProb x τ θ₀) := rfl
  rw [wmdpFunctional_def]
  change (φ.implicitFunction 0 (toLp 2 (modelFailureProb x τ θ₀))).1 = θ₀
  rw [← hleft, ← hright, himg]; rfl

/-- **Local estimating equation property**: in a neighborhood of `p₀`, `θ = T_γ(p)` solves the
population score equation `logLogisticPopScoreVec x τ w γ p θ = 0`. -/
theorem eventually_score_eq_zero_wmdpFunctional {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) :
    ∀ᶠ p in 𝓝 (toLp 2 (modelFailureProb x τ θ₀)),
      logLogisticPopScoreVec x τ w γ p (wmdpFunctional x τ w γ θ₀ hτ hdet p) = 0 := by
  let φ := wmdpImplicitFun x τ w γ θ₀ hτ hdet
  have hprod : φ.prodFun φ.pt = (0, toLp 2 (modelFailureProb x τ θ₀)) := by
    rw [φ.prodFun_apply]; exact Prod.ext (logLogisticPopScoreVec_self x τ w γ θ₀) rfl
  have hev := φ.leftFun_implicitFunction.and φ.rightFun_implicitFunction
  rw [hprod] at hev
  have htend : Tendsto (fun p : EuclideanSpace ℝ (Fin I) ↦ ((0 : ParamSpace J), p))
      (𝓝 (toLp 2 (modelFailureProb x τ θ₀))) (𝓝 (0, toLp 2 (modelFailureProb x τ θ₀))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [htend.eventually hev] with p ⟨hl, hr⟩
  have hr' : (φ.implicitFunction 0 p).2 = p := hr
  change logLogisticPopScoreVec x τ w γ (φ.implicitFunction 0 p).2
    (φ.implicitFunction 0 p).1 = 0 at hl
  rw [hr'] at hl; exact hl

/-- **Strict Fréchet differentiability of `T_γ`**: `wmdpFunctional` is strictly differentiable at
`p₀` with derivative `-J_γ(θ₀)⁻¹ ∘ D_p Φ = J_γ(θ₀)⁻¹ ∘ (-D_p Φ)`. -/
theorem hasStrictFDerivAt_wmdpFunctional {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) :
    HasStrictFDerivAt (wmdpFunctional x τ w γ θ₀ hτ hdet)
      (-(((logLogisticJMatrix x τ w γ θ₀).toEuclideanCLE
        hdet.ne_zero).symm.toContinuousLinearMap.comp
          (logLogisticPopScoreDerivP x τ w γ θ₀)))
      (toLp 2 (modelFailureProb x τ θ₀)) := by
  let φ := wmdpImplicitFun x τ w γ θ₀ hτ hdet
  let E := (logLogisticJMatrix x τ w γ θ₀).toEuclideanCLE hdet.ne_zero
  let Dθ : EuclideanSpace ℝ (Fin I) →L[ℝ] ParamSpace J :=
    -(E.symm.toContinuousLinearMap.comp (logLogisticPopScoreDerivP x τ w γ θ₀))
  let g'inv := Dθ.prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin I)))
  have hright : φ.rightDeriv.comp g'inv = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin I)) := by
    ext p i; simp [φ, g'inv, wmdpImplicitFun]
  have hleft : φ.leftDeriv.comp g'inv = 0 := by
    ext p s
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀) (Dθ p) +
      logLogisticPopScoreDerivP x τ w γ θ₀ p) s = 0
    have hE : Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)
        (E.symm (logLogisticPopScoreDerivP x τ w γ θ₀ p)) =
        logLogisticPopScoreDerivP x τ w γ θ₀ p := by
      rw [← Matrix.coe_toEuclideanCLE (logLogisticJMatrix x τ w γ θ₀) hdet.ne_zero]
      exact E.apply_symm_apply _
    rw [show Dθ p = -(E.symm (logLogisticPopScoreDerivP x τ w γ θ₀ p)) from rfl,
      map_neg, hE, neg_add_cancel, WithLp.ofLp_zero, Pi.zero_apply]
  have himp := φ.hasStrictFDerivAt_implicitFunction g'inv hright hleft
  rw [show φ.leftFun φ.pt = 0 from logLogisticPopScoreVec_self x τ w γ θ₀,
    show φ.rightFun φ.pt = toLp 2 (modelFailureProb x τ θ₀) from rfl] at himp
  exact (himp.fst).congr_fderiv (ContinuousLinearMap.fst_comp_prod Dθ
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin I))))

/-- Matrix-inverse form of `hasStrictFDerivAt_wmdpFunctional`: the Fréchet derivative of `T_γ` at
`p₀` equals `-(Matrix.toEuclideanCLM (J_γ(θ₀)⁻¹)) ∘ D_p Φ`. -/
theorem hasStrictFDerivAt_wmdpFunctional_invMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) :
    HasStrictFDerivAt (wmdpFunctional x τ w γ θ₀ hτ hdet)
      (-((Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹).comp
        (logLogisticPopScoreDerivP x τ w γ θ₀)))
      (toLp 2 (modelFailureProb x τ θ₀)) := by
  refine (hasStrictFDerivAt_wmdpFunctional x τ w γ θ₀ hτ hdet).congr_fderiv ?_
  ext p s
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Matrix.toEuclideanCLE_symm_apply, Matrix.toEuclideanCLM_apply]

end ImplicitFunctional

/-! ### 3. Influence Functions (`\label{prop:robustness1}`, Theorem 7) -/

section InfluenceFunctions

/-- Contaminated stratum failure-probability vector `p_ε = (1 - ε) p₀ + ε δ`. -/
def contaminatedProbVec {I : ℕ} (p₀ δ : EuclideanSpace ℝ (Fin I)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin I) :=
  (1 - ε) • p₀ + ε • δ

/-- Unfolding lemma for `contaminatedProbVec`. -/
theorem contaminatedProbVec_def {I : ℕ} (p₀ δ : EuclideanSpace ℝ (Fin I)) (ε : ℝ) :
    contaminatedProbVec p₀ δ ε = (1 - ε) • p₀ + ε • δ := rfl

/-- At `ε = 0`, `contaminatedProbVec p₀ δ 0 = p₀`. -/
@[simp, grind =]
theorem contaminatedProbVec_zero {I : ℕ} (p₀ δ : EuclideanSpace ℝ (Fin I)) :
    contaminatedProbVec p₀ δ 0 = p₀ := by
  simp [contaminatedProbVec_def]

/-- Derivative of `ε ↦ contaminatedProbVec p₀ δ ε` at `ε = 0` is `δ - p₀`. -/
theorem hasDerivAt_contaminatedProbVec {I : ℕ} (p₀ δ : EuclideanSpace ℝ (Fin I)) :
    HasDerivAt (contaminatedProbVec p₀ δ) (δ - p₀) 0 := by
  have heq : contaminatedProbVec p₀ δ = fun ε : ℝ ↦ (1 - ε) • p₀ + ε • δ := rfl
  rw [heq]
  have h1 : HasDerivAt (fun ε : ℝ ↦ (1 - ε) • p₀) (-p₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const p₀
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε • δ) δ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const δ
  refine (h1.add h2).congr_deriv ?_
  abel

/-- Repaired influence function vector `IF(δ, T_γ, F_{θ₀})` for the WMDPDE (`γ > 0`) and MLE
(`γ = 0`): `J_γ⁻¹(θ₀) (∑ i, w_i * (F_i^(γ - 1) + R_i^(γ - 1)) * (δ_i - F_i) • ∇F_i(θ₀))`. -/
def logLogisticIF {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) (δ : EuclideanSpace ℝ (Fin I)) : ParamSpace J :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
    (∑ i : Fin I,
      (w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
        (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) *
        (δ i - modelFailureProb x τ θ₀ i)) • modelFailureGrad x τ θ₀ i)

/-- Unfolding lemma for `logLogisticIF`. -/
theorem logLogisticIF_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) (δ : EuclideanSpace ℝ (Fin I)) :
    logLogisticIF x τ w γ θ₀ δ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
        (∑ i : Fin I,
          (w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
            (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) *
            (δ i - modelFailureProb x τ θ₀ i)) • modelFailureGrad x τ θ₀ i) := rfl

private lemma modelFailureGrad_eq_smul_scoreUnit {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (θ : ParamSpace J) (i : Fin I) :
    modelFailureGrad x τ θ i =
      (modelFailureProb x τ θ i * modelSurvivalProb x τ θ i) •
        logLogisticScoreUnit x τ θ i := by
  ext s
  rcases s with j | j <;> simp [modelFailureGrad_def, logLogisticScoreUnit_def] <;> ring

/-- **General Influence Function Derivative**: along `p_ε = (1 - ε) p₀ + ε δ`, the
Gâteaux directional derivative of `wmdpFunctional` at `ε = 0` equals `logLogisticIF`. -/
theorem hasDerivAt_wmdpFunctional_contaminatedProbVec {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (δ : EuclideanSpace ℝ (Fin I)) :
    HasDerivAt
      (fun ε : ℝ ↦ wmdpFunctional x τ w γ θ₀ hτ hdet
        (contaminatedProbVec (toLp 2 (modelFailureProb x τ θ₀)) δ ε))
      (logLogisticIF x τ w γ θ₀ δ) 0 := by
  let p₀ : EuclideanSpace ℝ (Fin I) := toLp 2 (modelFailureProb x τ θ₀)
  have hF := (hasStrictFDerivAt_wmdpFunctional_invMatrix x τ w γ θ₀ hτ hdet).hasFDerivAt
  have hp := hasDerivAt_contaminatedProbVec p₀ δ
  have hF' : HasFDerivAt (wmdpFunctional x τ w γ θ₀ hτ hdet)
      (-((Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹).comp
        (logLogisticPopScoreDerivP x τ w γ θ₀)))
      (contaminatedProbVec p₀ δ 0) := by
    simpa [contaminatedProbVec_zero, p₀] using hF
  refine (hF'.comp_hasDerivAt 0 hp).congr_deriv ?_
  rw [logLogisticIF_def]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, logLogisticPopScoreDerivP_apply,
    map_neg, neg_neg, p₀, WithLp.ofLp_sub, Pi.sub_apply]

/-- Contamination target placing probability `Δ` in stratum `i₀` and keeping `F_i(θ₀)` for
`i ≠ i₀`. -/
def singleStratumContamTarget {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ₀ : ParamSpace J) (i₀ : Fin I) (Δ : ℝ) : EuclideanSpace ℝ (Fin I) :=
  toLp 2 (Function.update (modelFailureProb x τ θ₀) i₀ Δ)

/-- Unfolding lemma for `singleStratumContamTarget`. -/
theorem singleStratumContamTarget_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ₀ : ParamSpace J) (i₀ : Fin I) (Δ : ℝ) :
    singleStratumContamTarget x τ θ₀ i₀ Δ =
      toLp 2 (Function.update (modelFailureProb x τ θ₀) i₀ Δ) := rfl

@[simp, grind =]
theorem singleStratumContamTarget_apply_self {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (θ₀ : ParamSpace J) (i₀ : Fin I) (Δ : ℝ) :
    singleStratumContamTarget x τ θ₀ i₀ Δ i₀ = Δ := by
  simp [singleStratumContamTarget_def]

@[simp, grind =]
theorem singleStratumContamTarget_apply_of_ne {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (θ₀ : ParamSpace J) {i₀ i : Fin I} (h : i ≠ i₀) (Δ : ℝ) :
    singleStratumContamTarget x τ θ₀ i₀ Δ i = modelFailureProb x τ θ₀ i := by
  simp [singleStratumContamTarget_def, Function.update_of_ne h]

/-- Coordinate form of single-stratum contamination matching `p_i(y)` in Section 4 of the paper. -/
theorem contaminatedProbVec_singleStratum_apply {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (θ₀ : ParamSpace J) (i₀ : Fin I) (Δ ε : ℝ) (i : Fin I) :
    contaminatedProbVec (toLp 2 (modelFailureProb x τ θ₀))
        (singleStratumContamTarget x τ θ₀ i₀ Δ) ε i =
      if i = i₀ then (1 - ε) * modelFailureProb x τ θ₀ i₀ + ε * Δ
      else modelFailureProb x τ θ₀ i := by
  rw [contaminatedProbVec_def]
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with hi
  · subst hi; simp
  · simp [singleStratumContamTarget_apply_of_ne x τ θ₀ hi]
    ring

/-- **Repaired Theorem 5 (`\label{prop:robustness1}`, general gradient form)** for single-stratum
contamination at stratum `i₀` with indicator `Δ` and stratum weight `w i₀`, correcting `(F - Δ)`
to `(Δ - F)` and `i` to `i₀`. -/
theorem logLogisticIF_singleStratum_eq_grad {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (i₀ : Fin I) (Δ : ℝ) :
    logLogisticIF x τ w γ θ₀ (singleStratumContamTarget x τ θ₀ i₀ Δ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
        ((w i₀ * ((modelFailureProb x τ θ₀ i₀) ^ (γ - 1) +
            (modelSurvivalProb x τ θ₀ i₀) ^ (γ - 1)) *
          (Δ - modelFailureProb x τ θ₀ i₀)) • modelFailureGrad x τ θ₀ i₀) := by
  rw [logLogisticIF_def]
  congr 1
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [singleStratumContamTarget_apply_of_ne x τ θ₀ hi]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- **Repaired Theorem 7(1) (explicit log-logistic form)** for single-stratum contamination at
`i₀`, correcting `(F - Δ)` to `(Δ - F)`. -/
theorem logLogisticIF_singleStratum_eq_explicit {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (i₀ : Fin I) (Δ : ℝ) :
    logLogisticIF x τ w γ θ₀ (singleStratumContamTarget x τ θ₀ i₀ Δ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
        ((w i₀ * (modelFailureProb x τ θ₀ i₀ * modelSurvivalProb x τ θ₀ i₀ *
            ((modelFailureProb x τ θ₀ i₀) ^ (γ - 1) +
              (modelSurvivalProb x τ θ₀ i₀) ^ (γ - 1))) *
          (Δ - modelFailureProb x τ θ₀ i₀)) • logLogisticScoreUnit x τ θ₀ i₀) := by
  rw [logLogisticIF_singleStratum_eq_grad, modelFailureGrad_eq_smul_scoreUnit, smul_smul]
  congr 2
  ring

/-- Exact directional derivative of `wmdpFunctional` under single-stratum contamination at `i₀`
(combining Theorem 5 `\label{prop:robustness1}` and Theorem 7(1)). -/
theorem hasDerivAt_wmdpFunctional_singleStratum {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) (i₀ : Fin I) (Δ : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ wmdpFunctional x τ w γ θ₀ hτ hdet
        (contaminatedProbVec (toLp 2 (modelFailureProb x τ θ₀))
          (singleStratumContamTarget x τ θ₀ i₀ Δ) ε))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
        ((w i₀ * (modelFailureProb x τ θ₀ i₀ * modelSurvivalProb x τ θ₀ i₀ *
            ((modelFailureProb x τ θ₀ i₀) ^ (γ - 1) +
              (modelSurvivalProb x τ θ₀ i₀) ^ (γ - 1))) *
          (Δ - modelFailureProb x τ θ₀ i₀)) • logLogisticScoreUnit x τ θ₀ i₀)) 0 := by
  rw [← logLogisticIF_singleStratum_eq_explicit]
  exact hasDerivAt_wmdpFunctional_contaminatedProbVec x τ w γ θ₀ hτ hdet _

/-- **Normalized single-device `(i₀, k)` contamination**: when one device out of `K i₀` in
stratum `i₀` is replaced by `Δ` under weights `w i = K_i / K`, the influence function carries
per-device weight `1 / K` (instead of `K_{i₀} / K`). -/
theorem logLogisticIF_singleDevice_eq_explicit {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (K : Fin I → ℕ) (γ : ℝ) (θ₀ : ParamSpace J)
    (i₀ : Fin I) (hK : 0 < K i₀) (Δ : ℝ) :
    let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
    let Δ_strat := (1 / (K i₀ : ℝ)) * Δ +
      (1 - 1 / (K i₀ : ℝ)) * modelFailureProb x τ θ₀ i₀
    logLogisticIF x τ w γ θ₀ (singleStratumContamTarget x τ θ₀ i₀ Δ_strat) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
        (((1 / (totalDevices K : ℝ)) *
            (modelFailureProb x τ θ₀ i₀ * modelSurvivalProb x τ θ₀ i₀ *
              ((modelFailureProb x τ θ₀ i₀) ^ (γ - 1) +
                (modelSurvivalProb x τ θ₀ i₀) ^ (γ - 1))) *
            (Δ - modelFailureProb x τ θ₀ i₀)) • logLogisticScoreUnit x τ θ₀ i₀) := by
  dsimp only
  rw [logLogisticIF_singleStratum_eq_explicit]
  have hKi : (K i₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  congr 2
  field_simp [hKi]
  ring

/-- Normalized stratum average `Δ_i = (1 / K_i) ∑_{k=1}^{K_i} Δ_{i,k}` for all-strata
contamination (repairing the missing `1 / K_i` factor and wrong `K_I` limit in Theorem 6 and
Theorem 7(2)). -/
def stratumContamAvg {I : ℕ} (K : Fin I → ℕ) (Δ_dev : (i : Fin I) → Fin (K i) → ℝ) :
    EuclideanSpace ℝ (Fin I) :=
  toLp 2 fun i ↦ (1 / (K i : ℝ)) * ∑ k : Fin (K i), Δ_dev i k

/-- Unfolding lemma for `stratumContamAvg`. -/
theorem stratumContamAvg_def {I : ℕ} (K : Fin I → ℕ) (Δ_dev : (i : Fin I) → Fin (K i) → ℝ) :
    stratumContamAvg K Δ_dev =
      toLp 2 fun i ↦ (1 / (K i : ℝ)) * ∑ k : Fin (K i), Δ_dev i k := rfl

@[simp, grind =]
theorem stratumContamAvg_apply {I : ℕ} (K : Fin I → ℕ) (Δ_dev : (i : Fin I) → Fin (K i) → ℝ)
    (i : Fin I) :
    stratumContamAvg K Δ_dev i = (1 / (K i : ℝ)) * ∑ k : Fin (K i), Δ_dev i k := rfl

/-- **Repaired Theorem 6 (`\label{prop:robustez2}`, general gradient form)** for all-strata
contamination with normalized stratum averages `stratumContamAvg K Δ_dev` and weights
`w_i = K_i / K`, correcting `(F - Δ)` to `(Δ - F)`. -/
theorem logLogisticIF_allStrata_eq_grad {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (K : Fin I → ℕ) (γ : ℝ) (θ₀ : ParamSpace J)
    (Δ_dev : (i : Fin I) → Fin (K i) → ℝ) :
    let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
    logLogisticIF x τ w γ θ₀ (stratumContamAvg K Δ_dev) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
        (∑ i : Fin I,
          (w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
              (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) *
            (stratumContamAvg K Δ_dev i - modelFailureProb x τ θ₀ i)) •
            modelFailureGrad x τ θ₀ i) :=
  logLogisticIF_def x τ _ γ θ₀ (stratumContamAvg K Δ_dev)

/-- **Repaired Theorem 7(2) (explicit log-logistic form)** for all-strata contamination,
correcting `(F - Δ)` to `(Δ - F)`, per-stratum indices `i`, and normalized `stratumContamAvg`. -/
theorem logLogisticIF_allStrata_eq_explicit {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (K : Fin I → ℕ) (γ : ℝ) (θ₀ : ParamSpace J)
    (Δ_dev : (i : Fin I) → Fin (K i) → ℝ) :
    let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
    logLogisticIF x τ w γ θ₀ (stratumContamAvg K Δ_dev) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
        (∑ i : Fin I,
          (w i * (modelFailureProb x τ θ₀ i * modelSurvivalProb x τ θ₀ i *
              ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
                (modelSurvivalProb x τ θ₀ i) ^ (γ - 1))) *
            (stratumContamAvg K Δ_dev i - modelFailureProb x τ θ₀ i)) •
            logLogisticScoreUnit x τ θ₀ i) := by
  dsimp only
  rw [logLogisticIF_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modelFailureGrad_eq_smul_scoreUnit, smul_smul]
  congr 1
  ring

/-- Exact directional derivative of `wmdpFunctional` under all-strata contamination (combining
Theorem 6 `\label{prop:robustez2}` and Theorem 7(2)). -/
theorem hasDerivAt_wmdpFunctional_allStrata {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (K : Fin I → ℕ) (γ : ℝ) (θ₀ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticJMatrix x τ
      (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ θ₀).det)
    (Δ_dev : (i : Fin I) → Fin (K i) → ℝ) :
    let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
    HasDerivAt
      (fun ε : ℝ ↦ wmdpFunctional x τ w γ θ₀ hτ hdet
        (contaminatedProbVec (toLp 2 (modelFailureProb x τ θ₀)) (stratumContamAvg K Δ_dev) ε))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
        (∑ i : Fin I,
          (w i * (modelFailureProb x τ θ₀ i * modelSurvivalProb x τ θ₀ i *
              ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
                (modelSurvivalProb x τ θ₀ i) ^ (γ - 1))) *
            (stratumContamAvg K Δ_dev i - modelFailureProb x τ θ₀ i)) •
            logLogisticScoreUnit x τ θ₀ i)) 0 := by
  dsimp only
  rw [← logLogisticIF_allStrata_eq_explicit]
  exact hasDerivAt_wmdpFunctional_contaminatedProbVec x τ _ γ θ₀ hτ hdet _

/-- **Expectation zero at the model**: evaluating `logLogisticIF` at `p₀ = modelFailureProb x τ θ₀`
yields `0`. -/
@[simp]
theorem logLogisticIF_self {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (γ : ℝ) (θ₀ : ParamSpace J) :
    logLogisticIF x τ w γ θ₀ (toLp 2 (modelFailureProb x τ θ₀)) = 0 := by
  simp [logLogisticIF_def]

/-- Centered single-stratum contamination at `Δ = F_{i₀}(θ₀)` gives zero influence. -/
theorem logLogisticIF_singleStratum_self {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (i₀ : Fin I) :
    logLogisticIF x τ w γ θ₀
        (singleStratumContamTarget x τ θ₀ i₀ (modelFailureProb x τ θ₀ i₀)) = 0 := by
  simp [logLogisticIF_singleStratum_eq_grad]

/-- **Expectation zero for any mixture centered at the model**: if `∑ m, q_m = 1` and
`∑ m, q_m • δ_m = p₀`, then `∑ m, q_m • IF(δ_m, T_γ, p₀) = 0`. -/
theorem logLogisticIF_convex_expectation_zero {I J M : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J)
    (q : Fin M → ℝ) (δ : Fin M → EuclideanSpace ℝ (Fin I))
    (hq : ∑ m : Fin M, q m = 1)
    (hexp : ∑ m : Fin M, q m • δ m = toLp 2 (modelFailureProb x τ θ₀)) :
    ∑ m : Fin M, q m • logLogisticIF x τ w γ θ₀ (δ m) = 0 := by
  simp only [logLogisticIF_def, ← map_smul, ← map_sum]
  have hsum : ∑ m : Fin M, q m • ∑ i : Fin I,
      (w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
        (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) *
        (δ m i - modelFailureProb x τ θ₀ i)) • modelFailureGrad x τ θ₀ i = 0 := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [← Finset.sum_smul]
    have hi : ∑ m : Fin M, q m * δ m i = modelFailureProb x τ θ₀ i := by
      simpa [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin I) ↦ v i) hexp
    have hcoeff : ∑ m : Fin M, q m * (w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
        (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) *
        (δ m i - modelFailureProb x τ θ₀ i)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hs1 : ∑ m : Fin M, q m * (w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
          (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) * δ m i) =
          w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
            (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) * (∑ m : Fin M, q m * δ m i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hs2 : ∑ m : Fin M, q m * (w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
          (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) * modelFailureProb x τ θ₀ i) =
          w i * ((modelFailureProb x τ θ₀ i) ^ (γ - 1) +
            (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) *
            ((∑ m : Fin M, q m) * modelFailureProb x τ θ₀ i) := by
        rw [← Finset.sum_mul]; ring
      rw [hs1, hs2, hi, hq, one_mul, sub_self]
    rw [hcoeff, zero_smul]
  rw [hsum, map_zero]

end InfluenceFunctions

/-! ### 4. Robustness Analysis: WMDPDE (`γ > 0`) vs MLE (`γ = 0`) -/

section RobustnessAnalysis

/-- Scalar sensitivity weight `F * (1 - F) * (F^(γ - 1) + (1 - F)^(γ - 1))` appearing in the
WMDPDE and MLE influence functions. -/
def ifWeightFactor (γ F : ℝ) : ℝ := F * (1 - F) * (F ^ (γ - 1) + (1 - F) ^ (γ - 1))

/-- Unfolding lemma for `ifWeightFactor`. -/
theorem ifWeightFactor_def (γ F : ℝ) :
    ifWeightFactor γ F = F * (1 - F) * (F ^ (γ - 1) + (1 - F) ^ (γ - 1)) := rfl

/-- Exact algebraic simplification `F * R * (F^(γ - 1) + R^(γ - 1)) = F^γ * R + F * R^γ` on
`0 < F < 1`. -/
theorem ifWeightFactor_eq {γ F : ℝ} (hF0 : 0 < F) (hF1 : F < 1) :
    ifWeightFactor γ F = F ^ γ * (1 - F) + F * (1 - F) ^ γ := by
  rw [ifWeightFactor_def, rpow_eq_rpow_sub_one_mul hF0 (γ := γ),
    rpow_eq_rpow_sub_one_mul (sub_pos.mpr hF1) (γ := γ)]
  ring

/-- At `γ = 0` (MLE), `ifWeightFactor 0 F = 1` identically on `0 < F < 1`. -/
theorem ifWeightFactor_zero {F : ℝ} (hF0 : 0 < F) (hF1 : F < 1) :
    ifWeightFactor 0 F = 1 := by
  rw [ifWeightFactor_eq hF0 hF1]; simp

/-- Expressing the single-stratum influence function in terms of `ifWeightFactor`. -/
theorem logLogisticIF_singleStratum_eq_ifWeightFactor {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) (i₀ : Fin I) (Δ : ℝ) :
    logLogisticIF x τ w γ θ₀ (singleStratumContamTarget x τ θ₀ i₀ Δ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)⁻¹
        ((w i₀ * ifWeightFactor γ (modelFailureProb x τ θ₀ i₀) *
          (Δ - modelFailureProb x τ θ₀ i₀)) • logLogisticScoreUnit x τ θ₀ i₀) := by
  rw [logLogisticIF_singleStratum_eq_explicit, ifWeightFactor_def, modelSurvivalProb_def]

/-- **MLE unit sensitivity (`γ = 0`)**: at `γ = 0`, the sensitivity factor cancels to `1`, leaving
`I_F⁻¹(θ₀) (w_{i₀} * (Δ - F_{i₀}) • u_{i₀})` with no boundary downweighting of gross outliers. -/
theorem logLogisticIF_singleStratum_mle {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (hτ : ∀ i, 0 < τ i) (θ₀ : ParamSpace J) (i₀ : Fin I) (Δ : ℝ) :
    logLogisticIF x τ w 0 θ₀ (singleStratumContamTarget x τ θ₀ i₀ Δ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticFisherMatrix x τ w θ₀)⁻¹
        ((w i₀ * (Δ - modelFailureProb x τ θ₀ i₀)) • logLogisticScoreUnit x τ θ₀ i₀) := by
  rw [logLogisticIF_singleStratum_eq_ifWeightFactor,
    ifWeightFactor_zero (modelFailureProb_pos θ₀ (hτ i₀)) (modelFailureProb_lt_one θ₀ (hτ i₀)),
    logLogisticJMatrix_zero_eq_fisher, mul_one]

/-- Positivity of `ifWeightFactor γ F` on `0 < F < 1`. -/
theorem ifWeightFactor_pos {γ F : ℝ} (hF0 : 0 < F) (hF1 : F < 1) :
    0 < ifWeightFactor γ F := by
  rw [ifWeightFactor_eq hF0 hF1]
  have h1 : 0 < F ^ γ := Real.rpow_pos_of_pos hF0 γ
  have h2 : 0 < (1 - F) ^ γ := Real.rpow_pos_of_pos (sub_pos.mpr hF1) γ
  have h1F : 0 < 1 - F := sub_pos.mpr hF1
  positivity

/-- Uniform bound `ifWeightFactor γ F ≤ 1` for all `γ ≥ 0` and `0 < F < 1`. -/
theorem ifWeightFactor_le_one {γ F : ℝ} (hγ : 0 ≤ γ) (hF0 : 0 < F) (hF1 : F < 1) :
    ifWeightFactor γ F ≤ 1 := by
  rw [ifWeightFactor_eq hF0 hF1]
  have hF_le : F ^ γ ≤ 1 := Real.rpow_le_one hF0.le hF1.le hγ
  have h1F_le : (1 - F) ^ γ ≤ 1 :=
    Real.rpow_le_one (sub_pos.mpr hF1).le (by linarith) hγ
  have h1 : F ^ γ * (1 - F) ≤ 1 - F :=
    mul_le_of_le_one_left (sub_pos.mpr hF1).le hF_le
  have h2 : F * (1 - F) ^ γ ≤ F :=
    mul_le_of_le_one_right hF0.le h1F_le
  linarith

/-- Uniform bound `ifWeightFactor γ F ≤ 2` for all `γ ≥ 0` and `0 < F < 1`. -/
theorem ifWeightFactor_le_two {γ F : ℝ} (hγ : 0 ≤ γ) (hF0 : 0 < F) (hF1 : F < 1) :
    ifWeightFactor γ F ≤ 2 :=
  (ifWeightFactor_le_one hγ hF0 hF1).trans (by norm_num)

private lemma eventually_Ioo_nhdsGT_zero : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
  inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))

private lemma eventually_Ioo_nhdsLT_one : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
  inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin

/-- **Left boundary redescending property (`γ > 0`)**: as `F → 0⁺`, `ifWeightFactor γ F → 0`
(downweighting gross outliers `Δ = 1` when true failure probability is near `0`). -/
theorem tendsto_ifWeightFactor_nhdsGT_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (ifWeightFactor γ) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ F : ℝ in 𝓝[>] 0, ifWeightFactor γ F = F ^ γ * (1 - F) + F * (1 - F) ^ γ := by
    filter_upwards [eventually_Ioo_nhdsGT_zero] with F hF
    exact ifWeightFactor_eq hF.1 hF.2
  have hF : Tendsto (fun F : ℝ ↦ F) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1F : Tendsto (fun F : ℝ ↦ 1 - F) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hF
  have hc0 : ContinuousAt (fun x : ℝ ↦ x ^ γ) 0 :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le).continuousAt
  have hc1 : ContinuousAt (fun x : ℝ ↦ x ^ γ) 1 :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le).continuousAt
  have hpow0 : Tendsto (fun F : ℝ ↦ F ^ γ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have h1Fpow : Tendsto (fun F : ℝ ↦ (1 - F) ^ γ) (𝓝[>] 0) (𝓝 1) := by
    have heq : (fun F : ℝ ↦ (1 - F) ^ γ) = (fun x : ℝ ↦ x ^ γ) ∘ (fun F : ℝ ↦ 1 - F) := rfl
    rw [heq]; simpa using hc1.tendsto.comp h1F
  exact (by simpa using (hpow0.mul h1F).add (hF.mul h1Fpow) :
    Tendsto (fun F : ℝ ↦ F ^ γ * (1 - F) + F * (1 - F) ^ γ) (𝓝[>] 0) (𝓝 0)).congr'
    (hev.mono fun _ h ↦ h.symm)

/-- **Right boundary redescending property (`γ > 0`)**: as `F → 1⁻`, `ifWeightFactor γ F → 0`
(downweighting gross outliers `Δ = 0` when true failure probability is near `1`). -/
theorem tendsto_ifWeightFactor_nhdsLT_one {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (ifWeightFactor γ) (𝓝[<] 1) (𝓝 0) := by
  have hev : ∀ᶠ F : ℝ in 𝓝[<] 1, ifWeightFactor γ F = F ^ γ * (1 - F) + F * (1 - F) ^ γ := by
    filter_upwards [eventually_Ioo_nhdsLT_one] with F hF
    exact ifWeightFactor_eq hF.1 hF.2
  have hF : Tendsto (fun F : ℝ ↦ F) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1F : Tendsto (fun F : ℝ ↦ 1 - F) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hF
  have hc0 : ContinuousAt (fun x : ℝ ↦ x ^ γ) 0 :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le).continuousAt
  have hc1 : ContinuousAt (fun x : ℝ ↦ x ^ γ) 1 :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le).continuousAt
  have h1Fpow : Tendsto (fun F : ℝ ↦ (1 - F) ^ γ) (𝓝[<] 1) (𝓝 0) := by
    have heq : (fun F : ℝ ↦ (1 - F) ^ γ) = (fun x : ℝ ↦ x ^ γ) ∘ (fun F : ℝ ↦ 1 - F) := rfl
    rw [heq]; simpa [Real.zero_rpow hγ.ne'] using hc0.tendsto.comp h1F
  have hFpow : Tendsto (fun F : ℝ ↦ F ^ γ) (𝓝[<] 1) (𝓝 1) := by
    simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
  exact (by simpa using (hFpow.mul h1F).add (hF.mul h1Fpow) :
    Tendsto (fun F : ℝ ↦ F ^ γ * (1 - F) + F * (1 - F) ^ γ) (𝓝[<] 1) (𝓝 0)).congr'
    (hev.mono fun _ h ↦ h.symm)

/-- **MLE non-vanishing boundary sensitivity (`γ = 0`)**: `ifWeightFactor 0 F → 1` as
`F → 0⁺`. -/
theorem tendsto_ifWeightFactor_zero_nhdsGT_zero :
    Tendsto (ifWeightFactor 0) (𝓝[>] 0) (𝓝 1) := by
  have hev : ∀ᶠ F : ℝ in 𝓝[>] 0, ifWeightFactor 0 F = 1 := by
    filter_upwards [eventually_Ioo_nhdsGT_zero] with F hF
    exact ifWeightFactor_zero hF.1 hF.2
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **MLE non-vanishing boundary sensitivity (`γ = 0`)**: `ifWeightFactor 0 F → 1` as
`F → 1⁻`. -/
theorem tendsto_ifWeightFactor_zero_nhdsLT_one :
    Tendsto (ifWeightFactor 0) (𝓝[<] 1) (𝓝 1) := by
  have hev : ∀ᶠ F : ℝ in 𝓝[<] 1, ifWeightFactor 0 F = 1 := by
    filter_upwards [eventually_Ioo_nhdsLT_one] with F hF
    exact ifWeightFactor_zero hF.1 hF.2
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end RobustnessAnalysis

end Papers.arxiv_2502_20467

end
