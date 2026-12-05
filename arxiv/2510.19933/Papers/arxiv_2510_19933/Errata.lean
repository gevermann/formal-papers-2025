module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sultan AlRashed (Alrashed),
   Francesco Orabona, and Peter Richtárik, "Beyond the Ideal: Analyzing the Inexact Muon Update",
   arXiv:2510.19933 (v1), https://arxiv.org/abs/2510.19933.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19933.PolynomialSchedule

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statement Discrepancies and Counterexamples for Time-Varying Momentum Bounds

Formal disproofs on canonical shared carriers (`TauCeti.IsDualNormPair`, `IsGradientLipschitz`,
`IsStochasticGradientOracle`, `IsInexactLMO`, `polyStepSchedule`, `polyMomentumSchedule`) for two
compiled inequalities in Egor Shulgin, Sultan AlRashed (Alrashed), Francesco Orabona, and Peter
Richtárik, *Beyond the Ideal: Analyzing the Inexact Muon Update* (`arXiv:2510.19933v1`,
`arxiv_submission.tex`), formalized under standard Lean axioms.

Both counterexamples use strictly interior, non-degenerate problem and algorithm parameters: a
strongly convex smooth quadratic objective $f(x) = \frac{1}{2}\|x\|^2$ ($L = 1 > 0$), a fair-coin
probability space with nonzero Rademacher gradient noise ($\sigma \ge 1 > 0$), strictly interior
momentum weights $\alpha_k \in (0, 1)$, strictly positive step sizes $\gamma_k > 0$, and strictly
interior LMO inexactness $\delta_k = 1/4 \in (0, 1)$ with $\hat{d}^k \ne d^k$.

## Main declarations

* `Papers.«arxiv-2510.19933».LiteralTimeVaryingMomentumBound`,
  `Papers.«arxiv-2510.19933».not_literalTimeVaryingMomentumBound`: formal statement and
  strictly-interior stochastic counterexample refuting the literal time-varying reading of the
  one-step momentum error bound in Lemma 1 (`\label{lemma:inexact_momentum_error_main}`). The sharp
  repaired one-step and unrolled bounds are proved in `StochasticConstant.lean`
  (`momentum_error_one_step_repaired_le`) and `StochasticTimeVarying.lean`
  (`momentum_error_time_varying_le`).
* `Papers.«arxiv-2510.19933».LiteralLine1108MomentumSumBound`,
  `Papers.«arxiv-2510.19933».not_literalLine1108MomentumSumBound`: formal statement and
  strictly-interior stochastic counterexample refuting the literal non-asymptotic intermediate
  momentum sum inequality at line 1108 of the proof of Theorem 4
  (`\label{thm:time_varying_rate_final}`). The sharp repaired non-asymptotic bound retaining the
  $5 \gamma \rho \sigma / \alpha$ initial-error term is proved in `PolynomialSchedule.lean`
  (`repaired_momentum_sum_poly_schedule_le`).

## Source correspondence

Read against `arxiv_submission.tex` (`arXiv:2510.19933v1`):
* Lemma 1 (`\label{lemma:inexact_momentum_error_main}`, Section 3.2, lines 266–273):
  `LiteralTimeVaryingMomentumBound`, `not_literalTimeVaryingMomentumBound`.
* Theorem 4 (`\label{thm:time_varying_rate_final}`, Appendix B.4 intermediate display inequality
  at line 1108): `LiteralLine1108MomentumSumBound`, `not_literalLine1108MomentumSumBound`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_19933

open Finset MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Shared Bernoulli probability space and scalar LMO helpers -/

section CounterexampleHelpers

private lemma stronglyMeasurable_bool_top {E : Type*} [TopologicalSpace E] (h : Bool → E) :
    StronglyMeasurable[⊤] h := by
  have heq : h = fun b : Bool ↦ if b = true then h true else h false := by
    ext b; cases b <;> rfl
  rw [heq]
  exact StronglyMeasurable.ite trivial stronglyMeasurable_const stronglyMeasurable_const

private lemma memLp_bool {E : Type*} [NormedAddCommGroup E] {μ : Measure Bool}
    [IsFiniteMeasure μ] (h : Bool → E) (p : ℝ≥0∞) : MemLp h p μ := by
  have hsm : StronglyMeasurable h := (stronglyMeasurable_bool_top h).mono le_top
  refine MemLp.of_bound hsm.aestronglyMeasurable (max ‖h true‖ ‖h false‖)
    (Filter.Eventually.of_forall fun b ↦ ?_)
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

private def errataCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_errataCoinMeasure : IsProbabilityMeasure errataCoinMeasure where
  measure_univ := by
    simp only [errataCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_errataCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Bool → E) :
    ∫ b, h b ∂errataCoinMeasure = (1 / 2 : ℝ) • h true + (1 / 2 : ℝ) • h false := by
  have hint_t : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    ((memLp_bool (μ := Measure.dirac true) h 1).integrable le_rfl).smul_measure (by simp)
  have hint_f : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    ((memLp_bool (μ := Measure.dirac false) h 1).integrable le_rfl).smul_measure (by simp)
  rw [errataCoinMeasure, integral_add_measure hint_t hint_f,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private def errataFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private lemma isGradientLipschitz_real_half_sq :
    IsGradientLipschitz (norm : ℝ → ℝ) (norm : ℝ → ℝ) 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id := by
  rw [isGradientLipschitz_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
  refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext; simp [two_smul]; ring

private def exactRealDir (v : ℝ) : ℝ :=
  if 0 ≤ v then -1 else 1

private lemma isExactLMO_exactRealDir (v : ℝ) : IsExactLMO (norm : ℝ → ℝ) v (exactRealDir v) := by
  rw [isExactLMO_iff]
  by_cases hv : 0 ≤ v
  · simp only [exactRealDir, hv, ↓reduceIte, norm_neg, norm_one, le_rfl, true_and]
    intro u hu
    rw [Real.norm_eq_abs] at hu
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [neg_le_of_abs_le hu]
  · have hvn : v < 0 := lt_of_not_ge hv
    simp only [exactRealDir, hv, ↓reduceIte, norm_one, le_rfl, true_and]
    intro u hu
    rw [Real.norm_eq_abs] at hu
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [le_of_abs_le hu]

private def inexactRealDir (v : ℝ) : ℝ :=
  (5 / 4 : ℝ) * exactRealDir v

private lemma isInexactLMO_inexactRealDir (v : ℝ) :
    IsInexactLMO (norm : ℝ → ℝ) v (inexactRealDir v) (1 / 4) := by
  rw [isInexactLMO_iff]
  refine ⟨by norm_num, exactRealDir v, isExactLMO_exactRealDir v, ?_⟩
  have hnorm : ‖exactRealDir v‖ = 1 := by
    by_cases hv : 0 ≤ v <;> simp [exactRealDir, hv]
  have hdiff : inexactRealDir v - exactRealDir v = (1 / 4 : ℝ) * exactRealDir v := by
    dsimp only [inexactRealDir]; ring
  rw [hdiff, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), hnorm, mul_one]

private lemma isStochasticGradientOracle_real_bernoulli
    (σ : ℝ) (hσ : 0 ≤ σ) (x : ℕ → Bool → ℝ) :
    let ξ : ℕ → Bool → ℝ := fun k b ↦
      match k with | 0 => if b then σ else -σ | _ + 1 => 0
    IsStochasticGradientOracle errataCoinMeasure errataFiltration id x
      (fun k b ↦ x k b + ξ k b) σ := by
  let : IsProbabilityMeasure errataCoinMeasure := isProbabilityMeasure_errataCoinMeasure
  intro ξ
  rw [isStochasticGradientOracle_iff]
  have hnoise : ∀ k b, (x k b + ξ k b) - id (x k b) = ξ k b := fun k b ↦ by simp
  simp_rw [hnoise]
  refine ⟨hσ,
    fun k ↦ stronglyMeasurable_bool_top (ξ k),
    fun k ↦ memLp_bool (ξ k) 2, fun k ↦ ?_, fun k ↦ ?_⟩
  · cases k with
    | zero =>
      change errataCoinMeasure[ξ 0 | ⊥] =ᵐ[errataCoinMeasure] 0
      rw [condExp_bot]
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      rw [integral_errataCoinMeasure]
      simp only [ξ, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, Pi.zero_apply]
      ring
    | succ k =>
      rw [show ξ (k + 1) = 0 by ext; rfl, condExp_zero]
  · cases k with
    | zero =>
      change errataCoinMeasure[fun b ↦ ‖ξ 0 b‖ ^ 2 | ⊥] ≤ᵐ[errataCoinMeasure] fun _ ↦ σ ^ 2
      rw [condExp_bot]
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      rw [integral_errataCoinMeasure]
      simp only [ξ, ↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs, abs_of_nonneg hσ, abs_neg,
        smul_eq_mul]
      linarith
    | succ k =>
      have hconst : (fun b ↦ ‖ξ (k + 1) b‖ ^ 2) = 0 := by ext b; simp [ξ]
      rw [hconst, condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ by positivity

end CounterexampleHelpers

/-! ### Unshifted-drift time-varying one-step momentum bound -/

section DiscrepancyOne

/-- Universal one-step dual momentum-error inequality for time-varying parameters written with
current-step drift `L * γ k * (1 + δ k)` (step index `k` and no `1 - α k` prefactor) in place of
`(1 - α k) * L * γ (k - 1) * (1 + δ (k - 1))`, quantified over strictly interior problem and
algorithm parameters (`0 < L`, `0 < σ`, `α k ∈ (0, 1)`, `0 < γ k`, `δ k ∈ (0, 1)`). -/
def LiteralTimeVaryingMomentumBound : Prop :=
  ∀ (Ω E : Type) [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (p q : E → ℝ) (L ρ σ fStar : ℝ) (f : E → ℝ) (g : E → E)
    (x gStoch m dHat : ℕ → Ω → E) (α γ δ : ℕ → ℝ),
    TauCeti.IsDualNormPair p q →
    0 < ρ →
    (∀ v : E, q v ≤ ρ * ‖v‖) →
    0 < L →
    IsGradientLipschitz p q L f g →
    Continuous g →
    (∀ z : E, fStar ≤ f z) →
    StronglyAdapted ℱ x →
    0 < σ →
    IsStochasticGradientOracle μ ℱ g x gStoch σ →
    m 0 = gStoch 0 →
    (∀ k, α k ∈ Set.Ioo (0 : ℝ) 1) →
    (∀ k, 0 < γ k) →
    (∀ k, δ k ∈ Set.Ioo (0 : ℝ) 1) →
    (∀ k ω, m (k + 1) ω = (1 - α k) • m k ω + α k • gStoch k ω) →
    (∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δ k)) →
    (∀ k ω, x (k + 1) ω = x k ω + γ k • dHat k ω) →
    ∀ k ≥ 1,
      ∫ ω, q (m (k + 1) ω - g (x k ω)) ∂μ ≤
        (1 - α k) * ∫ ω, q (m k ω - g (x (k - 1) ω)) ∂μ +
          ρ * σ * Real.sqrt (α k) / Real.sqrt (2 - α k) + L * γ k * (1 + δ k)

/-- Unapplied equivalence for `LiteralTimeVaryingMomentumBound`. -/
theorem literalTimeVaryingMomentumBound_def :
    LiteralTimeVaryingMomentumBound ↔
      ∀ (Ω E : Type) [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
        (p q : E → ℝ) (L ρ σ fStar : ℝ) (f : E → ℝ) (g : E → E)
        (x gStoch m dHat : ℕ → Ω → E) (α γ δ : ℕ → ℝ),
        TauCeti.IsDualNormPair p q →
        0 < ρ →
        (∀ v : E, q v ≤ ρ * ‖v‖) →
        0 < L →
        IsGradientLipschitz p q L f g →
        Continuous g →
        (∀ z : E, fStar ≤ f z) →
        StronglyAdapted ℱ x →
        0 < σ →
        IsStochasticGradientOracle μ ℱ g x gStoch σ →
        m 0 = gStoch 0 →
        (∀ k, α k ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ k, 0 < γ k) →
        (∀ k, δ k ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ k ω, m (k + 1) ω = (1 - α k) • m k ω + α k • gStoch k ω) →
        (∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δ k)) →
        (∀ k ω, x (k + 1) ω = x k ω + γ k • dHat k ω) →
        ∀ k ≥ 1,
          ∫ ω, q (m (k + 1) ω - g (x k ω)) ∂μ ≤
            (1 - α k) * ∫ ω, q (m k ω - g (x (k - 1) ω)) ∂μ +
              ρ * σ * Real.sqrt (α k) / Real.sqrt (2 - α k) + L * γ k * (1 + δ k) :=
  Iff.rfl

/-- Strictly-interior stochastic counterexample refuting `LiteralTimeVaryingMomentumBound`: on
`E = ℝ` with `f(x) = x^2 / 2` (`L = 1 > 0`, `fStar = 0`), fair-coin Rademacher noise (`σ = 1 > 0`),
`x^0 ≡ 2`, `α_k = 1/2`, `δ_k = 1/4` (`dHat_k = (5/4) d_k`), `γ_0 = 20`, and `γ_{k+1} = 1/100`, at
`k = 1` the expected momentum error is `25 / 2 = 12.5` while the literal right-hand side is at most
`121 / 80 = 1.5125`. -/
theorem not_literalTimeVaryingMomentumBound : ¬ LiteralTimeVaryingMomentumBound := by
  intro hBound
  let : IsProbabilityMeasure errataCoinMeasure := isProbabilityMeasure_errataCoinMeasure
  let γ : ℕ → ℝ := fun k ↦ if k = 0 then 20 else 1 / 100
  let ξ : ℕ → Bool → ℝ := fun k b ↦ match k with | 0 => if b then 1 else -1 | _ + 1 => 0
  let state : ℕ → Bool → ℝ × ℝ := fun k b ↦
    Nat.recOn k (2, 2 + ξ 0 b) fun t cur ↦
      let gt := cur.1 + ξ t b
      let mt1 := (1 - (1 / 2 : ℝ)) • cur.2 + (1 / 2 : ℝ) • gt
      (cur.1 + γ t • inexactRealDir mt1, mt1)
  let x : ℕ → Bool → ℝ := fun k b ↦ (state k b).1
  let m : ℕ → Bool → ℝ := fun k b ↦ (state k b).2
  let gStoch : ℕ → Bool → ℝ := fun k b ↦ x k b + ξ k b
  let dHat : ℕ → Bool → ℝ := fun k b ↦ inexactRealDir (m (k + 1) b)
  have hx_adapt : StronglyAdapted errataFiltration x := by
    intro k
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k => exact stronglyMeasurable_bool_top (x (k + 1))
  have horacle : IsStochasticGradientOracle errataCoinMeasure errataFiltration id x gStoch 1 :=
    isStochasticGradientOracle_real_bernoulli 1 zero_le_one x
  have hineq := hBound Bool ℝ errataCoinMeasure errataFiltration norm norm 1 1 1 0
    (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) id x gStoch m dHat (fun _ ↦ 1 / 2) γ (fun _ ↦ 1 / 4)
    TauCeti.isDualNormPair_norm zero_lt_one (fun v ↦ by simp) zero_lt_one
    isGradientLipschitz_real_half_sq continuous_id (fun z ↦ by positivity) hx_adapt zero_lt_one
    horacle rfl (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun k ↦ by cases k <;> norm_num [γ]) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun _ _ ↦ rfl) (fun k b ↦ isInexactLMO_inexactRealDir (m (k + 1) b)) (fun _ _ ↦ rfl)
    1 le_rfl
  have hm1t : m 1 true = 3 := by dsimp only [m, state, ξ]; norm_num
  have hm1f : m 1 false = 1 := by dsimp only [m, state, ξ]; norm_num
  have hx1t : x 1 true = -23 := by
    change (state 0 true).1 + γ 0 • inexactRealDir (m 1 true) = -23
    rw [hm1t]; dsimp only [state, γ, inexactRealDir, exactRealDir]; norm_num
  have hx1f : x 1 false = -23 := by
    change (state 0 false).1 + γ 0 • inexactRealDir (m 1 false) = -23
    rw [hm1f]; dsimp only [state, γ, inexactRealDir, exactRealDir]; norm_num
  have hm2t : m 2 true = -10 := by
    change (1 - (1 / 2 : ℝ)) • m 1 true + (1 / 2 : ℝ) • (x 1 true + ξ 1 true) = -10
    rw [hm1t, hx1t]; dsimp only [ξ]; norm_num
  have hm2f : m 2 false = -11 := by
    change (1 - (1 / 2 : ℝ)) • m 1 false + (1 / 2 : ℝ) • (x 1 false + ξ 1 false) = -11
    rw [hm1f, hx1f]; dsimp only [ξ]; norm_num
  have hlhs : ∫ b, ‖m 2 b - id (x 1 b)‖ ∂errataCoinMeasure = 25 / 2 := by
    rw [integral_errataCoinMeasure, hm2t, hm2f, hx1t, hx1f]
    simp only [id_eq, Real.norm_eq_abs, smul_eq_mul]
    norm_num
  have hrhs1 : ∫ b, ‖m 1 b - id (x 0 b)‖ ∂errataCoinMeasure = 1 := by
    have hx0t : x 0 true = 2 := rfl
    have hx0f : x 0 false = 2 := rfl
    rw [integral_errataCoinMeasure, hm1t, hm1f, hx0t, hx0f]
    simp only [id_eq, Real.norm_eq_abs, smul_eq_mul]
    norm_num
  have hsqrt_le : 1 * 1 * Real.sqrt (1 / 2) / Real.sqrt (2 - 1 / 2) ≤ 1 := by
    have hnum : Real.sqrt (1 / 2) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
    have hden : 1 ≤ Real.sqrt (2 - 1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have hpos : 0 < Real.sqrt (2 - 1 / 2) := by positivity
    rw [one_mul, one_mul, div_le_one hpos]
    exact hnum.trans hden
  have hγ1 : γ 1 = 1 / 100 := rfl
  change ∫ ω, ‖m 2 ω - id (x 1 ω)‖ ∂errataCoinMeasure ≤
    (1 - 1 / 2) * ∫ ω, ‖m 1 ω - id (x 0 ω)‖ ∂errataCoinMeasure +
      1 * 1 * Real.sqrt (1 / 2) / Real.sqrt (2 - 1 / 2) + 1 * γ 1 * (1 + 1 / 4) at hineq
  rw [hlhs, hrhs1, hγ1] at hineq
  linarith

end DiscrepancyOne

/-! ### Initial-error-free polynomial-schedule momentum sum bound -/

section DiscrepancyTwo

/-- Non-asymptotic accumulated momentum-error bound under polynomial schedules
`polyStepSchedule γ` and `polyMomentumSchedule α`, asserting universal constants `C₁, C₂` such that
`∑_{k=0}^{K-1} γ_k E[‖g(x^k) - m^{k+1}‖_*]` is bounded purely by
`(C₁ ρ σ γ √α + C₂ L (1 + δ) (γ^2 / α)) log(K + 1)` without an `O(γ ρ σ / α)` initial-error term,
quantified over strictly interior parameters (`0 < L`, `0 < σ`, `α ∈ (0, 1)`, `δ ∈ (0, 1)`). -/
def LiteralLine1108MomentumSumBound : Prop :=
  ∃ C₁ C₂ : ℝ,
    ∀ (Ω E : Type) [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
      (p q : E → ℝ) (L ρ σ fStar γ α δ : ℝ) (f : E → ℝ) (g : E → E)
      (x gStoch m dHat : ℕ → Ω → E) (δSeq : ℕ → ℝ),
      TauCeti.IsDualNormPair p q →
      0 < ρ →
      (∀ v : E, q v ≤ ρ * ‖v‖) →
      0 < L →
      IsGradientLipschitz p q L f g →
      Continuous g →
      (∀ z : E, fStar ≤ f z) →
      StronglyAdapted ℱ x →
      0 < σ →
      IsStochasticGradientOracle μ ℱ g x gStoch σ →
      0 < γ →
      α ∈ Set.Ioo (0 : ℝ) 1 →
      δ ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ k, δSeq k ∈ Set.Icc (0 : ℝ) δ) →
      m 0 = gStoch 0 →
      (∀ k ω, m (k + 1) ω =
        (1 - polyMomentumSchedule α k) • m k ω + polyMomentumSchedule α k • gStoch k ω) →
      (∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δSeq k)) →
      (∀ k ω, x (k + 1) ω = x k ω + polyStepSchedule γ k • dHat k ω) →
      ∀ K : ℕ, 1 ≤ K →
        ∑ k ∈ Finset.range K,
            polyStepSchedule γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ ≤
          (C₁ * ρ * σ * γ * Real.sqrt α + C₂ * L * (1 + δ) * (γ ^ 2 / α)) *
            Real.log ((K : ℝ) + 1)

/-- Unapplied equivalence for `LiteralLine1108MomentumSumBound`. -/
theorem literalLine1108MomentumSumBound_def :
    LiteralLine1108MomentumSumBound ↔
      ∃ C₁ C₂ : ℝ,
        ∀ (Ω E : Type) [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
          (p q : E → ℝ) (L ρ σ fStar γ α δ : ℝ) (f : E → ℝ) (g : E → E)
          (x gStoch m dHat : ℕ → Ω → E) (δSeq : ℕ → ℝ),
          TauCeti.IsDualNormPair p q →
          0 < ρ →
          (∀ v : E, q v ≤ ρ * ‖v‖) →
          0 < L →
          IsGradientLipschitz p q L f g →
          Continuous g →
          (∀ z : E, fStar ≤ f z) →
          StronglyAdapted ℱ x →
          0 < σ →
          IsStochasticGradientOracle μ ℱ g x gStoch σ →
          0 < γ →
          α ∈ Set.Ioo (0 : ℝ) 1 →
          δ ∈ Set.Ioo (0 : ℝ) 1 →
          (∀ k, δSeq k ∈ Set.Icc (0 : ℝ) δ) →
          m 0 = gStoch 0 →
          (∀ k ω, m (k + 1) ω =
            (1 - polyMomentumSchedule α k) • m k ω + polyMomentumSchedule α k • gStoch k ω) →
          (∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δSeq k)) →
          (∀ k ω, x (k + 1) ω = x k ω + polyStepSchedule γ k • dHat k ω) →
          ∀ K : ℕ, 1 ≤ K →
            ∑ k ∈ Finset.range K,
                polyStepSchedule γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ ≤
              (C₁ * ρ * σ * γ * Real.sqrt α + C₂ * L * (1 + δ) * (γ ^ 2 / α)) *
                Real.log ((K : ℝ) + 1) :=
  Iff.rfl

/-- Strictly-interior stochastic counterexample refuting `LiteralLine1108MomentumSumBound`: for any
candidate universal constants `C₁, C₂`, on `E = ℝ` with `f(x) = x^2 / 2` (`L = 1 > 0`, `fStar = 0`),
`x^0 ≡ 0`, `γ = 1`, `δ = 1/4` (`dHat_k = (5/4) d_k`), choosing
`α = min(1/2, 1 / (16 max(C₁, 1)^2)) ∈ (0, 1)` and then `σ = max(1, 8 max(|C₂|, 1) / α) ≥ 1` gives
left-hand side `σ` at `K = 1`, whereas the literal right-hand side is at most `σ / 2 < σ`. -/
theorem not_literalLine1108MomentumSumBound : ¬ LiteralLine1108MomentumSumBound := by
  rintro ⟨C₁, C₂, hBound⟩
  let : IsProbabilityMeasure errataCoinMeasure := isProbabilityMeasure_errataCoinMeasure
  let M₁ : ℝ := max C₁ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
  let M₂ : ℝ := max |C₂| 1
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right |C₂| 1)
  let α : ℝ := min (1 / 2) (1 / (16 * M₁ ^ 2))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_lt1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let σ : ℝ := max 1 (8 * M₂ / α)
  have hσ_ge1 : 1 ≤ σ := le_max_left _ _
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one hσ_ge1
  let ξ : ℕ → Bool → ℝ := fun k b ↦ match k with | 0 => if b then σ else -σ | _ + 1 => 0
  let state : ℕ → Bool → ℝ × ℝ := fun k b ↦
    Nat.recOn k (0, 0 + ξ 0 b) fun t cur ↦
      let gt := cur.1 + ξ t b
      let mt1 := (1 - polyMomentumSchedule α t) • cur.2 + polyMomentumSchedule α t • gt
      (cur.1 + polyStepSchedule 1 t • inexactRealDir mt1, mt1)
  let x : ℕ → Bool → ℝ := fun k b ↦ (state k b).1
  let m : ℕ → Bool → ℝ := fun k b ↦ (state k b).2
  let gStoch : ℕ → Bool → ℝ := fun k b ↦ x k b + ξ k b
  let dHat : ℕ → Bool → ℝ := fun k b ↦ inexactRealDir (m (k + 1) b)
  have hx_adapt : StronglyAdapted errataFiltration x := by
    intro k
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ k => exact stronglyMeasurable_bool_top (x (k + 1))
  have horacle : IsStochasticGradientOracle errataCoinMeasure errataFiltration id x gStoch σ :=
    isStochasticGradientOracle_real_bernoulli σ hσ_pos.le x
  have hineq := hBound Bool ℝ errataCoinMeasure errataFiltration norm norm 1 1 σ 0 1 α (1 / 4)
    (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) id x gStoch m dHat (fun _ ↦ 1 / 4)
    TauCeti.isDualNormPair_norm zero_lt_one (fun v ↦ by simp) zero_lt_one
    isGradientLipschitz_real_half_sq continuous_id (fun z ↦ by positivity) hx_adapt hσ_pos
    horacle zero_lt_one ⟨hα_pos, hα_lt1⟩ ⟨by norm_num, by norm_num⟩
    (fun _ ↦ ⟨by norm_num, le_rfl⟩) rfl (fun _ _ ↦ rfl)
    (fun k b ↦ isInexactLMO_inexactRealDir (m (k + 1) b)) (fun _ _ ↦ rfl) 1 le_rfl
  have hm1 : ∀ b : Bool, m 1 b = ξ 0 b := fun b ↦ by
    change (1 - polyMomentumSchedule α 0) * (0 + ξ 0 b) +
      polyMomentumSchedule α 0 * (0 + ξ 0 b) = ξ 0 b
    ring
  have hlhs : ∑ k ∈ Finset.range 1,
      polyStepSchedule 1 k * ∫ b, ‖id (x k b) - m (k + 1) b‖ ∂errataCoinMeasure = σ := by
    rw [Finset.sum_range_one, polyStepSchedule_apply, integral_errataCoinMeasure]
    have hx0t : x 0 true = 0 := rfl
    have hx0f : x 0 false = 0 := rfl
    rw [Nat.zero_add, hx0t, hx0f, hm1 true, hm1 false]
    simp only [ξ, ↓reduceIte, Bool.false_eq_true, id_eq, zero_sub, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg hσ_pos.le, smul_eq_mul, Nat.cast_zero, zero_add, Real.one_rpow, div_one,
      one_mul]
    ring
  rw [hlhs] at hineq
  have hterm1 : C₁ * 1 * σ * 1 * Real.sqrt α ≤ (1 / 4) * σ := by
    have hC1_sqrt : C₁ * Real.sqrt α ≤ 1 / 4 := by
      by_cases hC1 : C₁ ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hC1 (Real.sqrt_nonneg α)).trans (by norm_num)
      · have hα_le : α ≤ 1 / (16 * M₁ ^ 2) := min_le_right _ _
        have hsqrt_le : Real.sqrt α ≤ 1 / (4 * M₁) := by
          calc Real.sqrt α ≤ Real.sqrt (1 / (16 * M₁ ^ 2)) := Real.sqrt_le_sqrt hα_le
            _ = Real.sqrt ((1 / (4 * M₁)) ^ 2) := by congr 1; ring
            _ = 1 / (4 * M₁) := Real.sqrt_sq (by positivity)
        calc C₁ * Real.sqrt α ≤ M₁ * Real.sqrt α :=
              mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (Real.sqrt_nonneg α)
          _ ≤ M₁ * (1 / (4 * M₁)) := mul_le_mul_of_nonneg_left hsqrt_le hM₁_pos.le
          _ = 1 / 4 := by field_simp [hM₁_pos.ne']
    have := mul_le_mul_of_nonneg_left hC1_sqrt hσ_pos.le
    linarith
  have hterm2 : C₂ * 1 * (1 + 1 / 4) * (1 ^ 2 / α) ≤ (1 / 4) * σ := by
    have hC2_le : C₂ ≤ M₂ := (le_abs_self C₂).trans (le_max_left |C₂| 1)
    have hσ_bound : 8 * M₂ / α ≤ σ := le_max_right _ _
    have hmul : C₂ * 1 * (1 + 1 / 4) * (1 ^ 2 / α) ≤ (5 / 4) * (M₂ / α) := by
      calc C₂ * 1 * (1 + 1 / 4) * (1 ^ 2 / α) = C₂ * ((5 / 4) / α) := by ring
        _ ≤ M₂ * ((5 / 4) / α) := mul_le_mul_of_nonneg_right hC2_le (by positivity)
        _ = (5 / 4) * (M₂ / α) := by ring
    have hscale : (5 / 4) * (M₂ / α) = (5 / 32) * (8 * M₂ / α) := by ring
    linarith
  have hlog_nn : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by norm_num)
  have hlog_le1 : Real.log (((1 : ℕ) : ℝ) + 1) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + 1 by norm_num)
    norm_num at this ⊢
    linarith
  have hrhs_le : (C₁ * 1 * σ * 1 * Real.sqrt α + C₂ * 1 * (1 + 1 / 4) * (1 ^ 2 / α)) *
      Real.log (((1 : ℕ) : ℝ) + 1) ≤ (1 / 2) * σ := by
    calc (C₁ * 1 * σ * 1 * Real.sqrt α + C₂ * 1 * (1 + 1 / 4) * (1 ^ 2 / α)) *
            Real.log (((1 : ℕ) : ℝ) + 1)
        ≤ ((1 / 4) * σ + (1 / 4) * σ) * Real.log (((1 : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) hlog_nn
      _ ≤ ((1 / 4) * σ + (1 / 4) * σ) * 1 :=
          mul_le_mul_of_nonneg_left hlog_le1 (by positivity)
      _ = (1 / 2) * σ := by ring
  linarith

end DiscrepancyTwo

end Papers.arxiv_2510_19933
