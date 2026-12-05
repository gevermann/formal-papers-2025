module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.InitMoments
public import Papers.arxiv_2509_24544.KernelMoments
public import Papers.arxiv_2509_24544.PolynomialBounds
public import Papers.arxiv_2509_24544.QuenchedLinearization
public import Papers.arxiv_2509_24544.WassersteinProps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Overparametrized Regime and Nonlinear-to-Linear Wasserstein Bound

Formalizes the overparametrized initialization regime (Assumption 4), its
asymptotic realizability for sufficiently wide hidden layers (Remark 3.1), the high-probability
good initialization event $S$, and the quantitative squared $2$-Wasserstein bound between the
trained shallow neural network and its linearization along gradient flow (Proposition 3.6, lines
640–668, 743–755, and Appendix C lines 1724–1943 of
`arXiv:2509.24544v1`).

## Source correspondence & errata notes (`arXiv:2509.24544v1`)

1. **Assumption 4 (`\label{ass:r}`, lines 644 & 1752–1763)**:
   To deduce `4 * L(𝒳) * ‖f₀(𝒳) - y‖ < λ_min(k₀)` from `λ_min(k_∞) / 2 ≤ λ_min(k₀)` on the good
   event $S$, the prefactor must be `8` rather than `4` (`8 * L(𝒳) * ‖f₀ - y‖ < λ_min(k_∞)`).
   Moreover, `‖θ^{(1)}‖^2 / n₁ ≤ 5` alone only controls `‖f₀(𝒳)‖` at order `√(n n₁) ‖Φ‖_∞` via
   Cauchy–Schwarz, whereas conditioning on `innerWeights θ₀` shows each `f₀(𝒳_i; θ₀)` is centered
   Gaussian with variance at most `‖Φ‖_∞^2`, giving the sharp logarithmic initialization bound
   `‖f₀(𝒳; θ₀) - y‖ ≤ √(n r log n₁) ‖Φ‖_∞ + ‖y‖` with tail probability at most `n / n₁^{r / 2}`.
   `IsOverparametrizedRegime` incorporates both sharp corrections and still holds for all
   sufficiently large widths `n₁` (`eventually_isOverparametrizedRegime`, Remark 3.1).
2. **Proposition 3.6 (`\label{quasi_main}`, lines 743–749 & Appendix C lines 1734–1942)**:
   On $S$ (`goodInitEvent`), `quenched_abs_shallowNet_sub_linearizedNet_le` combined with the fourth
   moment bound `integral_norm_shallowNetVec_sub_pow_four_le` yields the `O(r log n₁ / (λ_min^3 n₁
   n₀))` contribution with a constant `a₁ > 0` independent of `n₀`, `n₁`, `r`, and `t`. On $S^c$,
   cancelling the shared `t = 0` initialization `f(x; θ₀) = f^{lin}(x; θ₀)` gives a width-free
   polynomial trajectory bound in `‖outerWeights θ₀‖ / √n₁` and `‖f₀(𝒳; θ₀) - y‖`, which via
   `(6 / 5, 6)`-Hölder against the uniform $L^{12}$ moment yields the exact `n₁^{-r / 4} (1 + t^8)`
   rate for every `r ≥ 5`.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory Set Topology WithLp
open scoped ENNReal Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_24544

/-! ### 1. Overparametrized Regime and Asymptotic Width Realizability -/

section OverparametrizedRegime

variable {n₀ n : ℕ}

/-- Repaired overparametrization regime condition ensuring that on `goodInitEvent`, the quenched
lazy-training hypothesis `IsQuenchedLinearizationRegime` holds (`8 L(𝒳) ‖f₀ - y‖ < λ_min(k_∞)`
with the sharp Gaussian residual scale `√(n r log n₁) ‖Φ‖_∞ + ‖y‖`). -/
def IsOverparametrizedRegime (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (n₁ : ℕ) (r : ℝ) : Prop :=
  1 ≤ n₀ ∧ 2 ≤ n₁ ∧ 5 ≤ r ∧
    8 * ‖datasetMatrix 𝒳‖ *
        (Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖) /
        Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) *
      (funcSupNorm Φ' + funcLipConst Φ +
        ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
          Real.sqrt (n₀ : ℝ)) <
      symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)

theorem isOverparametrizedRegime_def (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (n₁ : ℕ) (r : ℝ) :
    IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r =
      (1 ≤ n₀ ∧ 2 ≤ n₁ ∧ 5 ≤ r ∧
        8 * ‖datasetMatrix 𝒳‖ *
            (Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖) /
            Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) *
          (funcSupNorm Φ' + funcLipConst Φ +
            ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
              Real.sqrt (n₀ : ℝ)) <
          symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) := by rfl

@[simp] theorem isOverparametrizedRegime_iff (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (n₁ : ℕ) (r : ℝ) :
    IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r ↔
      1 ≤ n₀ ∧ 2 ≤ n₁ ∧ 5 ≤ r ∧
        8 * ‖datasetMatrix 𝒳‖ *
            (Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖) /
            Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) *
          (funcSupNorm Φ' + funcLipConst Φ +
            ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
              Real.sqrt (n₀ : ℝ)) <
          symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) := Iff.rfl

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hc : 0 ≤ 2 * Real.exp (1 / 2 : ℝ) :=
      mul_nonneg zero_le_two (Real.exp_pos (1 / 2 : ℝ)).le
    have hmul := mul_le_mul_of_nonneg_left hexp_neg hc
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hexp_le
  rwa [Real.log_exp] at hlog

private lemma one_le_mul_log_of_two_le {n₁ : ℕ} (hn₁ : 2 ≤ n₁) {r : ℝ} (hr : 5 ≤ r) :
    1 ≤ r * Real.log (n₁ : ℝ) := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n₁ : ℝ) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hn₁))
  nlinarith

private lemma one_le_sqrt_mul_log_of_two_le {n₁ : ℕ} (hn₁ : 2 ≤ n₁) {r : ℝ} (hr : 5 ≤ r) :
    1 ≤ Real.sqrt (r * Real.log (n₁ : ℝ)) :=
  Real.sqrt_one ▸ Real.sqrt_le_sqrt (one_le_mul_log_of_two_le hn₁ hr)

namespace IsOverparametrizedRegime

variable {Φ Φ' : ℝ → ℝ} {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
  {y : EuclideanSpace ℝ (Fin n)} {n₁ : ℕ} {r : ℝ}

/-- Input dimension is positive (`1 ≤ n₀`). -/
theorem hn₀ (h : IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r) : 1 ≤ n₀ := h.1
/-- Hidden width satisfies `2 ≤ n₁`. -/
theorem hn₁ (h : IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r) : 2 ≤ n₁ := h.2.1
/-- Hidden width is positive (`1 ≤ n₁`). -/
theorem one_le_n₁ (h : IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r) : 1 ≤ n₁ := Nat.one_le_of_lt h.hn₁
/-- Concentration exponent satisfies `5 ≤ r`. -/
theorem hr (h : IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r) : 5 ≤ r := h.2.2.1

/-- Strict spectral dominance bound characterizing the overparametrized regime. -/
theorem bound (h : IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r) :
    8 * ‖datasetMatrix 𝒳‖ *
        (Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖) /
        Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) *
      (funcSupNorm Φ' + funcLipConst Φ +
        ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
          Real.sqrt (n₀ : ℝ)) <
      symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) := h.2.2.2

/-- Under bounded-Lipschitz activation regularity, `IsOverparametrizedRegime` implies strict
positivity of `symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)`. -/
theorem symmLamMin_pos (h : IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r)
    (hΦ : IsBoundedLipActivation Φ Φ') :
    0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) := by
  refine lt_of_le_of_lt ?_ h.bound
  have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg
  have := hΦ.funcLipConst_nonneg; have := hΦ.funcLipConst_deriv_nonneg
  positivity

end IsOverparametrizedRegime

/-- Asymptotic width realizability: for any `1 ≤ n₀`, bounded-Lipschitz activation `(Φ, Φ')`,
dataset `𝒳`, labels `y`, positive limiting NTK minimum eigenvalue
`0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)`, and `5 ≤ r`, `IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r`
holds for all sufficiently large widths `n₁`. -/
theorem eventually_isOverparametrizedRegime (hn₀ : 1 ≤ n₀) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳))
    {r : ℝ} (hr : 5 ≤ r) :
    ∃ N₀ : ℕ, ∀ n₁ : ℕ, N₀ ≤ n₁ → IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r := by
  let _ := hΦ
  have hr_nn : 0 ≤ r := by linarith
  set z : ℕ → ℝ := fun k ↦ Real.sqrt (Real.log (k : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ))
  set w : ℕ → ℝ := fun k ↦ ((k : ℝ) ^ (1 / 4 : ℝ))⁻¹
  have hw_tend : Tendsto w atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  have hz_tend : Tendsto z atTop (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp
      (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop)
  set F₁ : ℕ → ℝ := fun k ↦ Real.sqrt ((n : ℝ) * r) * funcSupNorm Φ * z k + ‖y‖ * w k
  set F₂ : ℕ → ℝ := fun k ↦ (funcSupNorm Φ' + funcLipConst Φ) * w k +
    (‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt r / Real.sqrt (n₀ : ℝ)) * z k
  have hF₁ : Tendsto F₁ atTop (𝓝 0) := by
    simpa [F₁] using (hz_tend.const_mul _).add (hw_tend.const_mul _)
  have hF₂ : Tendsto F₂ atTop (𝓝 0) := by
    simpa [F₂] using (hw_tend.const_mul _).add (hz_tend.const_mul _)
  have hprod : Tendsto (fun k : ℕ ↦ (8 * ‖datasetMatrix 𝒳‖ / Real.sqrt (n₀ : ℝ)) * (F₁ k * F₂ k))
      atTop (𝓝 0) := by
    simpa using (hF₁.mul hF₂).const_mul (8 * ‖datasetMatrix 𝒳‖ / Real.sqrt (n₀ : ℝ))
  have hev := (eventually_ge_atTop 2).and ((tendsto_order.mp hprod).2 _ hlam)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n₁ hn₁ ↦ ⟨hn₀, (hN₀ n₁ hn₁).1, hr, ?_⟩⟩
  have hn₁_two := (hN₀ n₁ hn₁).1
  have hk_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n₁))
  have hz_eq : z n₁ = Real.sqrt (Real.log (n₁ : ℝ)) * w n₁ := by
    dsimp [z, w]; rw [div_eq_mul_inv, Real.sqrt_mul hlog_nn, Real.sqrt_inv]; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk_pos.le]; norm_num
  have hw_sq : w n₁ * w n₁ = (Real.sqrt (n₁ : ℝ))⁻¹ := by
    dsimp [w]; rw [← mul_inv, ← Real.rpow_add hk_pos,
      show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hF₁_eq : F₁ n₁ =
      (Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖) * w n₁ := by
    dsimp [F₁]; rw [hz_eq, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n) hr_nn)]; ring
  have hF₂_eq : F₂ n₁ = (funcSupNorm Φ' + funcLipConst Φ +
      ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
        Real.sqrt (n₀ : ℝ)) * w n₁ := by
    dsimp [F₂]; rw [hz_eq, Real.sqrt_mul hr_nn]; ring
  suffices heq :
      8 * ‖datasetMatrix 𝒳‖ *
          (Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖) /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) *
        (funcSupNorm Φ' + funcLipConst Φ +
          ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
            Real.sqrt (n₀ : ℝ)) =
      (8 * ‖datasetMatrix 𝒳‖ / Real.sqrt (n₀ : ℝ)) * (F₁ n₁ * F₂ n₁) by
    exact heq ▸ (hN₀ n₁ hn₁).2
  rw [hF₁_eq, hF₂_eq, Real.sqrt_mul hk_pos.le (n₀ : ℝ)]
  calc 8 * ‖datasetMatrix 𝒳‖ *
          (Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖) /
          (Real.sqrt (n₁ : ℝ) * Real.sqrt (n₀ : ℝ)) *
        (funcSupNorm Φ' + funcLipConst Φ +
          ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
            Real.sqrt (n₀ : ℝ))
      = (8 * ‖datasetMatrix 𝒳‖ / Real.sqrt (n₀ : ℝ)) *
          ((Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖) *
            (funcSupNorm Φ' + funcLipConst Φ +
              ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
                Real.sqrt (n₀ : ℝ)) * (Real.sqrt (n₁ : ℝ))⁻¹) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [← hw_sq]; ring

end OverparametrizedRegime

/-! ### 2. High-Probability Good Initialization Event and Quenched Regime Implication -/

section GoodInitEvent

variable {n₀ n₁ n : ℕ}

/-- High-probability good initialization event $S \subset \mathrm{ParamSpace}\,n_0\,n_1$ combining
chi-squared concentration of `‖outerWeights θ₀‖^2 / n₁`, Gaussian sup-norm concentration of
`outerInfNorm (outerWeights θ₀)`, conditional Gaussian concentration of `‖f₀(𝒳; θ₀) - y‖`, and
Frobenius concentration of `empiricalNTKMatrix` around `limitingNTKMatrix`. -/
def goodInitEvent (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (n₁ : ℕ) (r : ℝ) : Set (ParamSpace n₀ n₁) :=
  {θ₀ | ‖outerWeights θ₀‖ ^ 2 / (n₁ : ℝ) ≤ 5 ∧
    outerInfNorm (outerWeights θ₀) ≤ Real.sqrt (r * Real.log (n₁ : ℝ)) ∧
    ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ≤
      Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖ ∧
    ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ≤
      symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2}

theorem goodInitEvent_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (n₁ : ℕ) (r : ℝ) :
    goodInitEvent Φ Φ' 𝒳 y n₁ r =
      {θ₀ | ‖outerWeights θ₀‖ ^ 2 / (n₁ : ℝ) ≤ 5 ∧
        outerInfNorm (outerWeights θ₀) ≤ Real.sqrt (r * Real.log (n₁ : ℝ)) ∧
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ≤
          Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖ ∧
        ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ≤
          symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2} := by rfl

@[simp] theorem mem_goodInitEvent_iff {Φ Φ' : ℝ → ℝ} {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    {y : EuclideanSpace ℝ (Fin n)} {r : ℝ} {θ₀ : ParamSpace n₀ n₁} :
    θ₀ ∈ goodInitEvent Φ Φ' 𝒳 y n₁ r ↔
      ‖outerWeights θ₀‖ ^ 2 / (n₁ : ℝ) ≤ 5 ∧
        outerInfNorm (outerWeights θ₀) ≤ Real.sqrt (r * Real.log (n₁ : ℝ)) ∧
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ≤
          Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖ ∧
        ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ≤
          symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2 := Iff.rfl

/-- Measurability of `goodInitEvent` under bounded-Lipschitz activation regularity. -/
theorem measurableSet_goodInitEvent {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (n₁ : ℕ) (r : ℝ) :
    MeasurableSet (goodInitEvent Φ Φ' 𝒳 y n₁ r) :=
  (measurableSet_le (((continuous_outerWeights.norm.pow 2).div_const _).measurable)
    measurable_const).inter <|
  (measurableSet_le ((continuous_outerInfNorm.comp continuous_outerWeights).measurable)
    measurable_const).inter <|
  (measurableSet_le (((continuous_shallowNetVec hΦ.continuous 𝒳).sub continuous_const).norm
    |>.measurable) measurable_const).inter <|
  measurableSet_le ((((continuous_empiricalNTKMatrix hΦ.continuous hΦ.continuous_deriv 𝒳).sub
    continuous_const).norm).measurable) measurable_const

/-- Every initialization `θ₀ ∈ goodInitEvent Φ Φ' 𝒳 y n₁ r` (for nonempty dataset `1 ≤ n`)
satisfies the deterministic quenched linearization hypothesis `IsQuenchedLinearizationRegime`
whenever `IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r` holds. -/
theorem isQuenchedLinearizationRegime_of_mem_goodInitEvent (hn : 1 ≤ n) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
    {y : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hover : IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r)
    {θ₀ : ParamSpace n₀ n₁} (hθ₀ : θ₀ ∈ goodInitEvent Φ Φ' 𝒳 y n₁ r) :
    IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀ := by
  obtain ⟨_, hinf, hres, hntk⟩ := hθ₀
  have hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) := hover.symmLamMin_pos hΦ
  have hlam_k0 : symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2 ≤
      symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) :=
    symmLamMin_div_two_le_of_frobenius_le (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
      (isSymm_limitingNTKMatrix Φ Φ' 𝒳) hntk
  have hk0_pos : 0 < symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) := by linarith
  rw [isQuenchedLinearizationRegime_iff]
  refine ⟨hn, (posDef_iff_symmLamMin_pos (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) hn).mpr hk0_pos, ?_⟩
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hover.hn₀
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hover.one_le_n₁
  have hL_le : anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ ≤
      ‖datasetMatrix 𝒳‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) *
        (funcSupNorm Φ' + funcLipConst Φ +
          ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
            Real.sqrt (n₀ : ℝ)) := by
    refine (anchoredDatasetJacLip_le hΦ 𝒳 θ₀).trans ?_
    have hdenom : Real.sqrt (n₁ : ℝ) * (n₀ : ℝ) =
        Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) * Real.sqrt (n₀ : ℝ) := by
      rw [Real.sqrt_mul hn₁_pos.le (n₀ : ℝ), mul_assoc, Real.mul_self_sqrt hn₀_pos.le]
    have hterm2 : ‖datasetMatrix 𝒳‖ ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
        (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ)) ≤
        ‖datasetMatrix 𝒳‖ ^ 2 * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
          (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) * Real.sqrt (n₀ : ℝ)) := by
      rw [hdenom]; gcongr; exact mul_nonneg (sq_nonneg _) hΦ.funcLipConst_deriv_nonneg
    exact (add_le_add_right hterm2 _).trans_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)
  have hfac_nn : 0 ≤ ‖datasetMatrix 𝒳‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) *
      (funcSupNorm Φ' + funcLipConst Φ +
        ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
          Real.sqrt (n₀ : ℝ)) := by
    have := hΦ.funcSupNorm_deriv_nonneg; have := hΦ.funcLipConst_nonneg
    have := hΦ.funcLipConst_deriv_nonneg; positivity
  have hprod_le : 4 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ≤
      (8 * ‖datasetMatrix 𝒳‖ *
          (Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖) /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) *
        (funcSupNorm Φ' + funcLipConst Φ +
          ‖datasetMatrix 𝒳‖ * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) /
            Real.sqrt (n₀ : ℝ))) / 2 := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hL_le hres (norm_nonneg _) hfac_nn) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
    simp only [div_eq_mul_inv]; ring
  linarith [hover.bound]

/-- Conditional sub-Gaussian tail bound for `shallowNet Φ x θ₀` under `gaussianInitMeasure n₀ n₁`:
conditioning on `innerWeights θ₀`, `shallowNet Φ x θ₀` is centered Gaussian with variance at most
`funcSupNorm Φ ^ 2`, giving tail probability `≤ exp(-b^2 / 2)` at threshold `b * funcSupNorm Φ`. -/
theorem measureReal_abs_shallowNet_gt_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) {b : ℝ} (hb : 0 ≤ b) :
    (gaussianInitMeasure n₀ n₁).real {θ₀ | b * funcSupNorm Φ < |shallowNet Φ x θ₀|} ≤
      Real.exp (-b ^ 2 / 2) := by
  let μW := innerGaussianMeasure n₀ n₁
  let μa := stdGaussian (EuclideanSpace ℝ (Fin n₁))
  let u : Matrix (Fin n₀) (Fin n₁) ℝ → EuclideanSpace ℝ (Fin n₁) := fun W ↦
    WithLp.toLp 2 fun v ↦ (Real.sqrt (n₁ : ℝ))⁻¹ * Φ (preactivation x (mkParams W 0) v)
  have hu_norm : ∀ W, ‖u W‖ ≤ funcSupNorm Φ := fun W ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero hΦ.funcSupNorm_nonneg ?_
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [u, mul_pow, ← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
    · simp [sq_nonneg]
    · have hn₁_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
      have hsum : ∑ v : Fin n₁, Φ (preactivation x (mkParams W 0) v) ^ 2 ≤
          (n₁ : ℝ) * funcSupNorm Φ ^ 2 :=
        (Finset.sum_le_sum (g := fun _ : Fin n₁ ↦ funcSupNorm Φ ^ 2) fun v _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦ.abs_le_funcSupNorm _) 2
        ).trans_eq (by simp)
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
        rw [sq, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n₁), inv_mul_cancel_left₀ hn₁_ne])
  have heq : ∀ W a, shallowNet Φ x (mkParams W a) = ⟪u W, a⟫ := fun W a ↦ by
    simp only [u, shallowNet_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      preactivation_mkParams, outerWeights_mkParams, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlaw : ∀ W, μa.map (fun a ↦ ⟪u W, a⟫) =
      (gaussianReal 0 1).map (fun z ↦ ‖u W‖ * z) := fun W ↦ by
    apply Measure.ext_of_charFun; ext t
    rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop),
      show (fun a : EuclideanSpace ℝ (Fin n₁) ↦ Complex.exp ((t : ℂ) * (⟪u W, a⟫ : ℂ) * Complex.I))
        = fun a ↦ Complex.exp ((⟪a, t • u W⟫ : ℂ) * Complex.I) by
          ext a; congr 2; rw [real_inner_comm, inner_smul_right]; push_cast; ring,
      show (fun z : ℝ ↦ Complex.exp ((t : ℂ) * ((‖u W‖ * z : ℝ) : ℂ) * Complex.I)) =
        fun z : ℝ ↦ Complex.exp (((t * ‖u W‖ : ℝ) : ℂ) * (z : ℂ) * Complex.I) by
          ext z; congr 2; push_cast; ring,
      ← charFun_apply, charFun_stdGaussian, ← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul, norm_smul, Real.norm_eq_abs, mul_pow, Complex.ofReal_mul]
    congr 1; rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
  let S_prod : Set (Matrix (Fin n₀) (Fin n₁) ℝ × EuclideanSpace ℝ (Fin n₁)) :=
    {p | b * funcSupNorm Φ < |shallowNet Φ x (mkParams p.1 p.2)|}
  have hS_meas : MeasurableSet S_prod :=
    measurableSet_lt measurable_const
      (((continuous_shallowNet hΦ.continuous x).comp continuous_mkParams).abs.measurable)
  have hpre : (fun θ₀ : ParamSpace n₀ n₁ ↦ (innerWeights θ₀, outerWeights θ₀)) ⁻¹' S_prod =
      {θ₀ | b * funcSupNorm Φ < |shallowNet Φ x θ₀|} := by ext θ₀; simp [S_prod]
  have hmeas_eq : (gaussianInitMeasure n₀ n₁) {θ₀ | b * funcSupNorm Φ < |shallowNet Φ x θ₀|} =
      (μW.prod μa) S_prod := by
    rw [← hpre, ← Measure.map_apply (measurable_innerWeights.prodMk measurable_outerWeights)
      hS_meas, map_innerWeights_prod_outerWeights_gaussianInitMeasure]
  have hslice : ∀ W, μa (Prod.mk W ⁻¹' S_prod) ≤
      ENNReal.ofReal (Real.exp (-b ^ 2 / 2)) := fun W ↦ by
    let T : Set ℝ := {w : ℝ | b * funcSupNorm Φ < |w|}
    have hT : MeasurableSet T := measurableSet_Ioi.preimage continuous_abs.measurable
    have h1 : Prod.mk W ⁻¹' S_prod = (fun a ↦ ⟪u W, a⟫) ⁻¹' T := by ext a; simp [S_prod, T, heq W a]
    rw [h1, ← Measure.map_apply (by fun_prop) hT, hlaw W, Measure.map_apply (by fun_prop) hT]
    have hsub : ((fun z : ℝ ↦ ‖u W‖ * z) ⁻¹' T) ⊆ {z : ℝ | b < |z|} := fun z hz ↦ by
      simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, abs_mul, abs_norm] at hz ⊢
      nlinarith [hu_norm W, norm_nonneg (u W), abs_nonneg z]
    refine (measure_mono hsub).trans ?_
    rw [← MeasureTheory.ofReal_measureReal (μ := gaussianReal 0 1) (s := {z : ℝ | b < |z|})]
    exact ENNReal.ofReal_le_ofReal (measureReal_abs_gt_gaussianReal_le hb)
  have hbound : (μW.prod μa) S_prod ≤ ENNReal.ofReal (Real.exp (-b ^ 2 / 2)) := by
    rw [Measure.prod_apply hS_meas]
    exact (lintegral_mono hslice).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  rw [Measure.real_def, hmeas_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

/-- High-probability logarithmic tail bound for `‖shallowNetVec Φ 𝒳 θ₀ - y‖` under
`gaussianInitMeasure n₀ n₁`: for `1 ≤ n₁` and `0 ≤ r`,
`ℙ(‖f₀(𝒳; θ₀) - y‖ > √(n r log n₁) ‖Φ‖_∞ + ‖y‖) ≤ n / n₁^{r / 2}`. -/
theorem measureReal_norm_shallowNetVec_sub_gt_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (hn₁ : 1 ≤ n₁) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianInitMeasure n₀ n₁).real
        {θ₀ | Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖ <
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖} ≤
      (n : ℝ) / (n₁ : ℝ) ^ (r / 2) := by
  let P := gaussianInitMeasure n₀ n₁
  set b : ℝ := Real.sqrt (r * Real.log (n₁ : ℝ))
  have hn₁_one : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₁_pos : (0 : ℝ) < n₁ := by positivity
  have hlog_nn : 0 ≤ Real.log (n₁ : ℝ) := Real.log_nonneg hn₁_one
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hsub : {θ₀ : ParamSpace n₀ n₁ |
        Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖ <
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖} ⊆
      ⋃ i : Fin n, {θ₀ : ParamSpace n₀ n₁ | b * funcSupNorm Φ < |shallowNet Φ (𝒳 i) θ₀|} := by
    intro θ₀ hθ₀
    simp only [Set.mem_ofPred_eq] at hθ₀
    have hnorm : Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ <
        ‖shallowNetVec Φ 𝒳 θ₀‖ := by linarith [norm_sub_le (shallowNetVec Φ 𝒳 θ₀) y]
    have hsq_lt : ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ ^ 2 <
        ∑ i : Fin n, (shallowNet Φ (𝒳 i) θ₀) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hnorm
        (mul_nonneg (Real.sqrt_nonneg _) hΦ.funcSupNorm_nonneg) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [shallowNetVec_ofLp_apply] using hsq
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hsum_le : ∑ i : Fin n, (shallowNet Φ (𝒳 i) θ₀) ^ 2 ≤
        (n : ℝ) * (b ^ 2 * funcSupNorm Φ ^ 2) := by
      refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ b ^ 2 * funcSupNorm Φ ^ 2) fun i _ ↦ ?_
        ).trans_eq (by simp)
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hnot i) 2
    rw [Real.sq_sqrt (by positivity)] at hsum_le; linarith
  have hexp_eq : Real.exp (-b ^ 2 / 2) = 1 / (n₁ : ℝ) ^ (r / 2) := by
    rw [show b ^ 2 = r * Real.log (n₁ : ℝ) from Real.sq_sqrt (by positivity),
      show -(r * Real.log (n₁ : ℝ)) / 2 = Real.log (n₁ : ℝ) * -(r / 2) by ring,
      ← Real.rpow_def_of_pos hn₁_pos, Real.rpow_neg hn₁_pos.le, one_div]
  have hmono : P {θ₀ | Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖ <
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖} ≤ ENNReal.ofReal ((n : ℝ) / (n₁ : ℝ) ^ (r / 2)) := by
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le P _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ ENNReal.ofReal (1 / (n₁ : ℝ) ^ (r / 2)))
      fun i _ ↦ ?_).trans_eq ?_
    · rw [← MeasureTheory.ofReal_measureReal (μ := P)]
      exact ENNReal.ofReal_le_ofReal
        ((measureReal_abs_shallowNet_gt_le hΦ (𝒳 i) hb_nn).trans_eq hexp_eq)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_one_div]
  rw [Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end GoodInitEvent

/-! ### 3. Width-Free Trajectory Increment Bounds, $L^{12}$ Moments, and Event Integrals -/

section EventIntegrals

variable {n₀ n₁ n : ℕ}

private lemma bilinear_le_mul_one_add_sq {a b c d u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a * u + b) * (c * u + d) ≤ (a + b) * (c + d) * (1 + u ^ 2) := by
  have hcross : 0 ≤ a * d + b * c := add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc)
  nlinarith [mul_nonneg ha hc, mul_nonneg hb hd,
    mul_nonneg hcross (sq_nonneg (u - 1 / 2)),
    mul_nonneg hcross (by norm_num : (0 : ℝ) ≤ 3 / 4)]

private lemma young_four_two_le_six {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    u ^ 4 * s ^ 2 ≤ u ^ 6 + s ^ 6 := by
  rcases le_total (u ^ 2) (s ^ 2) with hle | hge
  · have : (u ^ 2) ^ 2 * s ^ 2 ≤ (s ^ 2) ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hle 2) (sq_nonneg _)
    linarith [pow_nonneg hu 6]
  · have : (u ^ 2) ^ 2 * s ^ 2 ≤ (u ^ 2) ^ 2 * u ^ 2 :=
      mul_le_mul_of_nonneg_left hge (by positivity)
    linarith [pow_nonneg hs 6]

private lemma poly_increment_sq_le {K c u s t : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (K * ((2 + 3 * u ^ 2) * s * t + 2 * c * s ^ 3 * t ^ 3)) ^ 2 ≤
      (2 * K ^ 2 * (26 + 4 * c ^ 2)) * (1 + u ^ 6 + s ^ 6) * (1 + t ^ 8) := by
  have hsq : ((2 + 3 * u ^ 2) * s * t + 2 * c * s ^ 3 * t ^ 3) ^ 2 ≤
      2 * ((8 + 18 * u ^ 4) * s ^ 2 * t ^ 2 + 4 * c ^ 2 * s ^ 6 * t ^ 6) := by
    nlinarith [sq_nonneg ((2 + 3 * u ^ 2) * s * t - 2 * c * s ^ 3 * t ^ 3),
      sq_nonneg (2 - 3 * u ^ 2), sq_nonneg (s * t)]
  have ht2 : t ^ 2 ≤ 1 + t ^ 8 := by
    rcases le_total t 1 with hle | hge
    · have : t ^ 2 ≤ 1 := pow_le_one₀ ht hle
      linarith [pow_nonneg ht 8]
    · linarith [pow_le_pow_right₀ hge (by omega : 2 ≤ 8)]
  have ht6 : t ^ 6 ≤ 1 + t ^ 8 := by
    rcases le_total t 1 with hle | hge
    · have : t ^ 6 ≤ 1 := pow_le_one₀ ht hle
      linarith [pow_nonneg ht 8]
    · linarith [pow_le_pow_right₀ hge (by omega : 6 ≤ 8)]
  have hs2 : s ^ 2 ≤ 1 + s ^ 6 := by
    rcases le_total (s ^ 2) 1 with hle | hge
    · linarith [pow_nonneg hs 6]
    · have : s ^ 2 ≤ (s ^ 2) ^ 3 := le_self_pow₀ hge (by omega)
      linarith
  have hyoung := young_four_two_le_six hu hs
  have hbase : (8 + 18 * u ^ 4) * s ^ 2 ≤ 8 * (1 + s ^ 6) + 18 * (u ^ 6 + s ^ 6) := by
    linarith [show (8 + 18 * u ^ 4) * s ^ 2 = 8 * s ^ 2 + 18 * (u ^ 4 * s ^ 2) by ring]
  have hp1 : (8 + 18 * u ^ 4) * s ^ 2 * t ^ 2 ≤
      (8 * (1 + s ^ 6) + 18 * (u ^ 6 + s ^ 6)) * (1 + t ^ 8) :=
    mul_le_mul hbase ht2 (sq_nonneg t) (by positivity)
  have hp2 : 4 * c ^ 2 * s ^ 6 * t ^ 6 ≤ (4 * c ^ 2 * s ^ 6) * (1 + t ^ 8) :=
    mul_le_mul_of_nonneg_left ht6 (by positivity)
  have hcoef : 8 * (1 + s ^ 6) + 18 * (u ^ 6 + s ^ 6) + 4 * c ^ 2 * s ^ 6 ≤
      (26 + 4 * c ^ 2) * (1 + u ^ 6 + s ^ 6) := by
    nlinarith [pow_nonneg hu 6, pow_nonneg hs 6, sq_nonneg c]
  have hpoly : (8 + 18 * u ^ 4) * s ^ 2 * t ^ 2 + 4 * c ^ 2 * s ^ 6 * t ^ 6 ≤
      (26 + 4 * c ^ 2) * (1 + u ^ 6 + s ^ 6) * (1 + t ^ 8) :=
    (add_le_add hp1 hp2).trans ((by ring : _ =
      (8 * (1 + s ^ 6) + 18 * (u ^ 6 + s ^ 6) + 4 * c ^ 2 * s ^ 6) * (1 + t ^ 8)).le.trans
      (mul_le_mul_of_nonneg_right hcoef (by positivity)))
  rw [mul_pow]
  calc K ^ 2 * ((2 + 3 * u ^ 2) * s * t + 2 * c * s ^ 3 * t ^ 3) ^ 2
      ≤ K ^ 2 * (2 * ((8 + 18 * u ^ 4) * s ^ 2 * t ^ 2 + 4 * c ^ 2 * s ^ 6 * t ^ 6)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg K)
    _ ≤ K ^ 2 * (2 * ((26 + 4 * c ^ 2) * (1 + u ^ 6 + s ^ 6) * (1 + t ^ 8))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly zero_le_two) (sq_nonneg K)
    _ = _ := by ring

private lemma paramFlow_eq_init_of_fin_zero {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin 0 → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin 0))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) : paramFlow Φ Φ' 𝒳 y θ₀ t = θ₀ :=
  (eqOn_paramFlow hΦ 𝒳 y (γ := fun _ ↦ θ₀) rfl continuousOn_const
    (fun s _ ↦ by
      have h0 : -empiricalRiskGrad Φ Φ' 𝒳 y θ₀ = 0 := by simp [empiricalRiskGrad_def]
      rw [h0]; exact hasDerivWithinAt_const s (Ici 0) θ₀) ht).symm

private lemma linParamFlow_eq_init_of_fin_zero (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin 0 → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin 0))
    (θ₀ : ParamSpace n₀ n₁) (t : ℝ) : linParamFlow Φ Φ' 𝒳 y θ₀ t = θ₀ := by
  rw [linParamFlow_def,
    Subsingleton.elim (Matrix.toEuclideanLin (matrixIt t (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
      (shallowNetVec Φ 𝒳 θ₀ - y)) 0, map_zero, sub_zero]

private lemma norm_empiricalNTKTestVec_le_one_add_sq (hn₀ : 1 ≤ n₀) (hn₁ : 1 ≤ n₁)
    {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) :
    ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ‖ ≤
      ((‖x‖ * funcSupNorm Φ' + funcSupNorm Φ) *
          (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' + Real.sqrt (n : ℝ) * funcSupNorm Φ)) *
        (1 + (‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)) ^ 2) := by
  set u : ℝ := ‖outerWeights θ‖ / Real.sqrt (n₁ : ℝ)
  have hn₀_one : (1 : ℝ) ≤ Real.sqrt (n₀ : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn₀)
  have hn₁_pos : (0 : ℝ) < Real.sqrt (n₁ : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n₁))
  have hdiv_le : ‖outerWeights θ‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) ≤ u := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n₁) (n₀ : ℝ)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hn₁_pos
      (le_mul_of_one_le_right hn₁_pos.le hn₀_one)
  have hGx : ‖shallowNetGrad Φ Φ' x θ‖ ≤ ‖x‖ * funcSupNorm Φ' * u + funcSupNorm Φ := by
    refine (norm_shallowNetGrad_le hΦ x θ).trans ?_
    rw [mul_div_assoc]; gcongr; exact mul_nonneg (norm_nonneg _) hΦ.funcSupNorm_deriv_nonneg
  have hGX : ‖datasetJacobianMatrix Φ Φ' 𝒳 θ‖ ≤
      ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * u + Real.sqrt (n : ℝ) * funcSupNorm Φ := by
    refine (norm_datasetJacobianMatrix_le hΦ 𝒳 θ).trans ?_
    rw [mul_div_assoc]; gcongr; exact mul_nonneg (norm_nonneg _) hΦ.funcSupNorm_deriv_nonneg
  have hkvec : ‖empiricalNTKTestVec Φ Φ' x 𝒳 θ‖ ≤
      ‖shallowNetGrad Φ Φ' x θ‖ * ‖datasetJacobianMatrix Φ Φ' 𝒳 θ‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, norm_datasetJacobianMatrix_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [empiricalNTKTestVec_ofLp_apply, empiricalNTK_def, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (shallowNetGrad Φ Φ' x θ) (shallowNetGrad Φ Φ' (𝒳 i) θ)) 2
  refine hkvec.trans ((mul_le_mul hGx hGX (norm_nonneg _)
    (by have := hΦ.funcSupNorm_deriv_nonneg; have := hΦ.funcSupNorm_nonneg; positivity)).trans ?_)
  exact bilinear_le_mul_one_add_sq (mul_nonneg (norm_nonneg _) hΦ.funcSupNorm_deriv_nonneg)
    hΦ.funcSupNorm_nonneg (mul_nonneg (norm_nonneg _) hΦ.funcSupNorm_deriv_nonneg)
    (mul_nonneg (Real.sqrt_nonneg _) hΦ.funcSupNorm_nonneg)

private lemma abs_shallowNet_sub_linearizedNet_sq_le_widthFree (hn₀ : 1 ≤ n₀) (hn₁ : 1 ≤ n₁)
    {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2 ≤
      (2 * ((‖x‖ * funcSupNorm Φ' + funcSupNorm Φ) *
          (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' + Real.sqrt (n : ℝ) * funcSupNorm Φ)) ^ 2 *
        (26 + 4 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4)) *
        (1 + (‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)) ^ 6 +
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6) *
        (1 + t ^ 8) := by
  set K : ℝ := (‖x‖ * funcSupNorm Φ' + funcSupNorm Φ) *
    (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' + Real.sqrt (n : ℝ) * funcSupNorm Φ)
  have hK : 0 ≤ K := by
    have := hΦ.funcSupNorm_deriv_nonneg; have := hΦ.funcSupNorm_nonneg; positivity
  set u₀ : ℝ := ‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)
  set s₀ : ℝ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  have hn₁_one : (1 : ℝ) ≤ Real.sqrt (n₁ : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn₁)
  have hlin : |linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - shallowNet Φ x θ₀| ≤
      K * (1 + u₀ ^ 2) * s₀ * t := by
    rw [linearizedNet_linParamFlow, sub_sub_cancel_left, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul
      (norm_empiricalNTKTestVec_le_one_add_sq hn₀ hn₁ hΦ x 𝒳 θ₀)
      (norm_matrixIt_toEuclideanLin_le_time (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) ht _)
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  set C_nl : ℝ := K * ((1 + 2 * u₀ ^ 2) * s₀ + 2 * (n : ℝ) * funcSupNorm Φ ^ 2 * s₀ ^ 3 * t ^ 2)
  have hnl : |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) - shallowNet Φ x θ₀| ≤ C_nl * t := by
    let g : ℝ → ℝ := fun s ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ s)
    let g' : ℝ → ℝ := fun s ↦ -⟪empiricalNTKTestVec Φ Φ' x 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s),
      shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s) - y⟫
    have hg_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt g (g' s) (Icc 0 t) s := fun s hs ↦
      (hasDerivWithinAt_shallowNet_paramFlow hΦ x 𝒳 y θ₀ hs.1).mono Icc_subset_Ici_self
    have hg_bound : ∀ s ∈ Icc 0 t, ‖g' s‖ ≤ C_nl := fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      set θ_s := paramFlow Φ Φ' 𝒳 y θ₀ s
      have hus : ‖outerWeights θ_s‖ / Real.sqrt (n₁ : ℝ) ≤
          u₀ + Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t := by
        have hstep : ‖outerWeights θ_s‖ ≤
            ‖outerWeights θ₀‖ + Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t := by
          refine (norm_outerWeights_paramFlow_le_time hΦ 𝒳 y θ₀ hs.1).trans ?_
          have hc_nn : 0 ≤ Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ := by
            have := hΦ.funcSupNorm_nonneg; positivity
          linarith [mul_le_mul_of_nonneg_left hs.2 hc_nn]
        calc ‖outerWeights θ_s‖ / Real.sqrt (n₁ : ℝ)
            ≤ (‖outerWeights θ₀‖ + Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t) /
                Real.sqrt (n₁ : ℝ) := div_le_div_of_nonneg_right hstep (zero_le_one.trans hn₁_one)
          _ = u₀ + (Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t) / Real.sqrt (n₁ : ℝ) :=
                add_div _ _ _
          _ ≤ u₀ + Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t := by
                gcongr; exact div_le_self (by have := hΦ.funcSupNorm_nonneg; positivity) hn₁_one
      have hus_sq : 1 + (‖outerWeights θ_s‖ / Real.sqrt (n₁ : ℝ)) ^ 2 ≤
          1 + 2 * u₀ ^ 2 + 2 * (n : ℝ) * funcSupNorm Φ ^ 2 * s₀ ^ 2 * t ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hus 2
        have h2 : 1 + (u₀ + Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t) ^ 2 ≤
            1 + 2 * u₀ ^ 2 + 2 * (Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t) ^ 2 := by
          nlinarith [sq_nonneg (u₀ - Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t)]
        refine (by linarith : 1 + (‖outerWeights θ_s‖ / Real.sqrt (n₁ : ℝ)) ^ 2 ≤
          1 + (u₀ + Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * t) ^ 2).trans (h2.trans_eq ?_)
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul
        ((norm_empiricalNTKTestVec_le_one_add_sq hn₀ hn₁ hΦ x 𝒳 θ_s).trans
          (mul_le_mul_of_nonneg_left hus_sq hK))
        (norm_shallowNetVec_paramFlow_sub_le hΦ 𝒳 y θ₀ hs.1)
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C_nl]; ring))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
      (convex_Icc 0 t) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    simpa only [g, paramFlow_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] using hmvt
  have htot : |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ≤
      K * ((2 + 3 * u₀ ^ 2) * s₀ * t + 2 * (n : ℝ) * funcSupNorm Φ ^ 2 * s₀ ^ 3 * t ^ 3) := by
    rw [show shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) =
      (shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) - shallowNet Φ x θ₀) -
        (linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t) - shallowNet Φ x θ₀) by ring]
    exact (abs_sub _ _).trans ((add_le_add hnl hlin).trans_eq (by dsimp [C_nl]; ring))
  refine (pow_le_pow_left₀ (abs_nonneg _) htot 2).trans ?_
  have hinc := poly_increment_sq_le (K := K) (c := (n : ℝ) * funcSupNorm Φ ^ 2)
    (u := u₀) (s := s₀) (t := t) (by positivity) (norm_nonneg _) ht
  exact (by ring : _ = (K * ((2 + 3 * u₀ ^ 2) * s₀ * t +
    2 * ((n : ℝ) * funcSupNorm Φ ^ 2) * s₀ ^ 3 * t ^ 3)) ^ 2).le.trans (hinc.trans_eq (by ring))

/-- Every trained evaluation `θ₀ ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t)` belongs to
`MemLp · 2 (gaussianInitMeasure n₀ n₁)` for `0 ≤ t`. -/
theorem memLp_shallowNet_paramFlow_two {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun θ₀ : ParamSpace n₀ n₁ ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t)) 2
      (gaussianInitMeasure n₀ n₁) := by
  let P := gaussianInitMeasure n₀ n₁
  have hcont : Continuous (fun θ₀ : ParamSpace n₀ n₁ ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t)) :=
    (continuous_shallowNet hΦ.continuous x).comp (continuous_paramFlow_init hΦ 𝒳 y ht)
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hdom : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      2 * funcSupNorm Φ ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
        2 * (n : ℝ) * funcSupNorm Φ ^ 4 * t ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2) P :=
    ((integrable_norm_outerWeights_pow_two_mul n₀ n₁ 1).const_mul _).add
      ((integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 2).const_mul _)
  refine hdom.mono' ((hcont.norm).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  have habs : |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t)| ≤
      funcSupNorm Φ * ‖outerWeights θ₀‖ +
        Real.sqrt (n : ℝ) * funcSupNorm Φ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * t :=
    (abs_shallowNet_le_funcSupNorm_mul_outerWeights hΦ x _).trans
      ((mul_le_mul_of_nonneg_left (norm_outerWeights_paramFlow_le_time hΦ 𝒳 y θ₀ ht)
        hΦ.funcSupNorm_nonneg).trans_eq (by ring))
  refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans ?_
  have h2 : (funcSupNorm Φ * ‖outerWeights θ₀‖ +
        Real.sqrt (n : ℝ) * funcSupNorm Φ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * t) ^ 2 ≤
      2 * (funcSupNorm Φ * ‖outerWeights θ₀‖) ^ 2 +
        2 * (Real.sqrt (n : ℝ) * funcSupNorm Φ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * t) ^ 2 := by
    nlinarith [sq_nonneg (funcSupNorm Φ * ‖outerWeights θ₀‖ -
      Real.sqrt (n : ℝ) * funcSupNorm Φ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * t)]
  refine h2.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

private lemma continuous_linearizedNet_linParamFlow_init {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Continuous (fun θ₀ : ParamSpace n₀ n₁ ↦
      linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)) := by
  have h1 := continuous_shallowNet (n₁ := n₁) hΦ.continuous x
  have h2 := continuous_shallowNetGrad (n₁ := n₁) hΦ.continuous hΦ.continuous_deriv x
  have h3 := continuous_linParamFlow_init (n₁ := n₁) hΦ.continuous hΦ.continuous_deriv 𝒳 y t
  simp_rw [linearizedNet_def]
  exact h1.add (h2.inner (h3.sub continuous_id))

/-- Every linearized evaluation `θ₀ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)` belongs
to `MemLp · 2 (gaussianInitMeasure n₀ n₁)` for `0 ≤ t`. -/
theorem memLp_linearizedNet_linParamFlow_two {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun θ₀ : ParamSpace n₀ n₁ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)) 2
      (gaussianInitMeasure n₀ n₁) := by
  let P := gaussianInitMeasure n₀ n₁
  have hX := memLp_shallowNet_paramFlow_two (n₁ := n₁) hΦ x 𝒳 y ht
  let Δ : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
    shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
      linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)
  have hcont_Δ : Continuous Δ :=
    ((continuous_shallowNet hΦ.continuous x).comp (continuous_paramFlow_init hΦ 𝒳 y ht)).sub
      (continuous_linearizedNet_linParamFlow_init hΦ x 𝒳 y t)
  have hΔ : MemLp Δ 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hcont_Δ.aestronglyMeasurable]
    set α : ℝ := ‖x‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
    set β : ℝ := ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
    set K₀ : ℝ := (α + funcSupNorm Φ) * (β + Real.sqrt (n : ℝ) * funcSupNorm Φ)
    have hdom : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
        (8 * funcSupNorm Φ ^ 2 * ‖outerWeights θ₀‖ ^ 2 +
          (4 * (n : ℝ) * funcSupNorm Φ ^ 4 + 8 * K₀ ^ 2) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 +
          8 * K₀ ^ 2 * (‖outerWeights θ₀‖ ^ 6 + ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6)) *
          (1 + t ^ 8)) P :=
      ((((integrable_norm_outerWeights_pow_two_mul n₀ n₁ 1).const_mul _).add
        ((integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 2).const_mul _)).add
        (((integrable_norm_outerWeights_pow_two_mul n₀ n₁ 3).add
          (integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 6)).const_mul _)).mul_const _
    refine hdom.mono' ((hcont_Δ.norm).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    refine (badEvent_abs_shallowNet_sub_linearizedNet_sq_le_one_add_pow_eight hΦ x 𝒳 y θ₀ ht).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    set w := ‖outerWeights θ₀‖
    set s := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
    have hprod_le : (‖x‖ * funcSupNorm Φ' * w / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + funcSupNorm Φ) *
        (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * w / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
          Real.sqrt (n : ℝ) * funcSupNorm Φ) ≤ K₀ * (1 + w ^ 2) := by
      rw [show ‖x‖ * funcSupNorm Φ' * w / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) = α * w by
          dsimp [α]; ring,
        show ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * w / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) = β * w by
          dsimp [β]; ring]
      exact bilinear_le_mul_one_add_sq
        (by dsimp [α]; have := hΦ.funcSupNorm_deriv_nonneg; positivity) hΦ.funcSupNorm_nonneg
        (by dsimp [β]; have := hΦ.funcSupNorm_deriv_nonneg; positivity)
        (mul_nonneg (Real.sqrt_nonneg _) hΦ.funcSupNorm_nonneg)
    have hsq_prod : ((‖x‖ * funcSupNorm Φ' * w / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) + funcSupNorm Φ) *
        (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * w / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
          Real.sqrt (n : ℝ) * funcSupNorm Φ)) ^ 2 ≤ 2 * K₀ ^ 2 * (1 + w ^ 4) :=
      (pow_le_pow_left₀
        (by have := hΦ.funcSupNorm_deriv_nonneg; have := hΦ.funcSupNorm_nonneg; positivity)
        hprod_le 2).trans (by rw [mul_pow]; nlinarith [sq_nonneg K₀, sq_nonneg (1 - w ^ 2)])
    have hyoung := young_four_two_le_six (norm_nonneg (outerWeights θ₀))
      (norm_nonneg (shallowNetVec Φ 𝒳 θ₀ - y))
    nlinarith [sq_nonneg K₀, sq_nonneg s]
  exact (hX.sub hΔ).ae_eq (Filter.Eventually.of_forall fun θ₀ ↦ by simp [Δ])

private lemma integrable_linearization_sq {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
        |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
          linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2)
      (gaussianInitMeasure n₀ n₁) := by
  have hsub := (memLp_shallowNet_paramFlow_two (n₁ := n₁) hΦ x 𝒳 y ht).sub
    (memLp_linearizedNet_linParamFlow_two (n₁ := n₁) hΦ x 𝒳 y ht)
  exact ((memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub).congr
    (Filter.Eventually.of_forall fun θ₀ ↦ by simp [Real.norm_eq_abs])

private lemma jac_formula_le_on_good {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (hn₀ : 1 ≤ n₀) (hn₁ : 2 ≤ n₁) {r : ℝ} (hr : 5 ≤ r) {θ₀ : ParamSpace n₀ n₁}
    (hinf : outerInfNorm (outerWeights θ₀) ≤ Real.sqrt (r * Real.log (n₁ : ℝ)))
    {N : ℝ} (hN : 0 ≤ N) :
    N * (funcSupNorm Φ' + funcLipConst Φ) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
        N ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
          (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ)) ≤
      (N * (funcSupNorm Φ' + funcLipConst Φ) + N ^ 2 * funcLipConst Φ') *
        Real.sqrt (r * Real.log (n₁ : ℝ)) / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) := by
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega)
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hL_one : 1 ≤ Real.sqrt (r * Real.log (n₁ : ℝ)) := one_le_sqrt_mul_log_of_two_le hn₁ hr
  have hn₀_sqrt_one : (1 : ℝ) ≤ Real.sqrt (n₀ : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn₀)
  set d := Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (mul_pos hn₁_pos hn₀_pos)
  have hd_le : d ≤ Real.sqrt (n₁ : ℝ) * (n₀ : ℝ) := by
    rw [show d = Real.sqrt (n₁ : ℝ) * Real.sqrt (n₀ : ℝ) from Real.sqrt_mul hn₁_pos.le (n₀ : ℝ),
      show Real.sqrt (n₁ : ℝ) * (n₀ : ℝ) =
        Real.sqrt (n₁ : ℝ) * (Real.sqrt (n₀ : ℝ) * Real.sqrt (n₀ : ℝ)) by
        rw [Real.mul_self_sqrt hn₀_pos.le]]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) hn₀_sqrt_one) (Real.sqrt_nonneg _)
  have hp1 : N * (funcSupNorm Φ' + funcLipConst Φ) / d ≤
      N * (funcSupNorm Φ' + funcLipConst Φ) * Real.sqrt (r * Real.log (n₁ : ℝ)) / d :=
    div_le_div_of_nonneg_right
      (le_mul_of_one_le_right
        (mul_nonneg hN (add_nonneg hΦ.funcSupNorm_deriv_nonneg hΦ.funcLipConst_nonneg)) hL_one)
      hd_pos.le
  have hp2 : N ^ 2 * funcLipConst Φ' * outerInfNorm (outerWeights θ₀) /
      (Real.sqrt (n₁ : ℝ) * (n₀ : ℝ)) ≤
      N ^ 2 * funcLipConst Φ' * Real.sqrt (r * Real.log (n₁ : ℝ)) / d :=
    (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (sq_nonneg N) hΦ.funcLipConst_deriv_nonneg) (outerInfNorm_nonneg _))
      hd_pos hd_le).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinf (mul_nonneg (sq_nonneg N) hΦ.funcLipConst_deriv_nonneg))
        hd_pos.le)
  exact (add_le_add hp1 hp2).trans_eq (by ring)

/-- **Good-event integral bound**: on `goodInitEvent`, combining the deterministic quenched
bound `quenched_abs_shallowNet_sub_linearizedNet_le` with the uniform fourth-moment bound
`integral_norm_shallowNetVec_sub_pow_four_le` yields an explicit constant `a₁ > 0` independent of
`n₀`, `n₁`, `r`, and `t` controlling the squared linearization error integral over `goodInitEvent`.
-/
theorem integral_goodInitEvent_linearization_sq_le (hn₀ : 1 ≤ n₀) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳))
    (x : EuclideanSpace ℝ (Fin n₀)) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ {n₁ : ℕ} {r : ℝ},
      IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r → ∀ {t : ℝ}, 0 ≤ t →
        ∫ θ₀ in goodInitEvent Φ Φ' 𝒳 y n₁ r,
          |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
            linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2
            ∂(gaussianInitMeasure n₀ n₁) ≤
          r * (a₁ * Real.log (n₁ : ℝ) /
            ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ 3 * (n₁ : ℝ) * (n₀ : ℝ))) := by
  set lam : ℝ := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  set C_x : ℝ := ‖x‖ * (funcSupNorm Φ' + funcLipConst Φ) + ‖x‖ ^ 2 * funcLipConst Φ'
  set C_X : ℝ := ‖datasetMatrix 𝒳‖ * (funcSupNorm Φ' + funcLipConst Φ) +
    ‖datasetMatrix 𝒳‖ ^ 2 * funcLipConst Φ'
  set G_x : ℝ := Real.sqrt 5 * ‖x‖ * funcSupNorm Φ' + funcSupNorm Φ
  set K₁ : ℝ := 32 * C_x ^ 2 * lam + 1600 * C_X ^ 2 * G_x ^ 2 + 1
  set M₄ : ℝ := 32 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4 + 8 * ‖y‖ ^ 4 + 1
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hM₄_pos : 0 < M₄ := by have := hΦ.funcSupNorm_nonneg; dsimp [M₄]; positivity
  refine ⟨K₁ * M₄, mul_pos hK₁_pos hM₄_pos, fun {n₁ r} hover {t} ht ↦ ?_⟩
  have hr_pos : 0 < r := by linarith [hover.hr]
  have hlog_pos : 0 < Real.log (n₁ : ℝ) := by
    have := one_le_mul_log_of_two_le hover.hn₁ hover.hr; nlinarith
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hover.one_le_n₁
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ θ₀ : ParamSpace n₀ n₁,
        |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
          linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2 = 0 := fun θ₀ ↦ by
      rw [paramFlow_eq_init_of_fin_zero hΦ 𝒳 y θ₀ ht,
        linParamFlow_eq_init_of_fin_zero Φ Φ' 𝒳 y θ₀ t, linearizedNet_self, sub_self, abs_zero,
        zero_pow two_ne_zero]
    simp_rw [hzero]
    rw [MeasureTheory.setIntegral_const, smul_zero]
    positivity
  · let P := gaussianInitMeasure n₀ n₁
    let G := goodInitEvent Φ Φ' 𝒳 y n₁ r
    set c : ℝ := K₁ * r * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ))
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hn₀_sqrt_one : (1 : ℝ) ≤ Real.sqrt (n₀ : ℝ) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn₀)
    have hpt : ∀ θ₀ ∈ G,
        |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
            linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2 ≤
          c * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 := fun θ₀ hθ₀ ↦ by
      have hreg := isQuenchedLinearizationRegime_of_mem_goodInitEvent hn hΦ hover hθ₀
      obtain ⟨hout, hinf, _, hntk⟩ := hθ₀
      have hlam_k0 : lam / 2 ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) :=
        symmLamMin_div_two_le_of_frobenius_le (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
          (isSymm_limitingNTKMatrix Φ Φ' 𝒳) hntk
      have hk0_pos : 0 < symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) := by linarith
      set L_log : ℝ := Real.sqrt (r * Real.log (n₁ : ℝ))
      set denom_sqrt : ℝ := Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
      have hLx : anchoredJacLip Φ Φ' x θ₀ ≤ C_x * L_log / denom_sqrt :=
        (anchoredJacLip_le hΦ x θ₀).trans
          (jac_formula_le_on_good hΦ hn₀ hover.hn₁ hover.hr hinf (norm_nonneg x))
      have hLX : anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ ≤ C_X * L_log / denom_sqrt :=
        (anchoredDatasetJacLip_le hΦ 𝒳 θ₀).trans
          (jac_formula_le_on_good hΦ hn₀ hover.hn₁ hover.hr hinf (norm_nonneg _))
      have hgrad : ‖shallowNetGrad Φ Φ' x θ₀‖ ≤ G_x := by
        refine (norm_shallowNetGrad_le hΦ x θ₀).trans ?_
        have hu_sq : (‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hn₁_pos.le, Real.sq_sqrt (by norm_num)]; exact hout
        have hu1 : ‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ) ≤ Real.sqrt 5 :=
          le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg 5) hu_sq
        have hu_le : ‖outerWeights θ₀‖ / denom_sqrt ≤ Real.sqrt 5 :=
          (div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.mpr hn₁_pos)
            (by rw [show denom_sqrt = Real.sqrt (n₁ : ℝ) * Real.sqrt (n₀ : ℝ) from
                  Real.sqrt_mul hn₁_pos.le (n₀ : ℝ)]
                exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hn₀_sqrt_one)).trans hu1
        dsimp [G_x]
        have hmul := mul_le_mul_of_nonneg_left hu_le
          (mul_nonneg (norm_nonneg x) hΦ.funcSupNorm_deriv_nonneg)
        linarith [show ‖x‖ * funcSupNorm Φ' * ‖outerWeights θ₀‖ / denom_sqrt =
          (‖x‖ * funcSupNorm Φ') * (‖outerWeights θ₀‖ / denom_sqrt) by ring]
      have hq := quenched_abs_shallowNet_sub_linearizedNet_le hΦ hreg x ht
      set s₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
      set m₀ := symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
      set A₁ := 2 * anchoredJacLip Φ Φ' x θ₀ / m₀ * s₀ ^ 2
      set A₂ := 10 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ / (Real.sqrt m₀) ^ 3 * s₀ ^ 2 *
        ‖shallowNetGrad Φ Φ' x θ₀‖
      have hsq_sum : |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
          linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2 ≤ 2 * A₁ ^ 2 + 2 * A₂ ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) hq 2).trans (by nlinarith [sq_nonneg (A₁ - A₂)])
      have hC_x_nn : 0 ≤ C_x := by
        dsimp [C_x]; have := hΦ.funcSupNorm_deriv_nonneg; have := hΦ.funcLipConst_nonneg
        have := hΦ.funcLipConst_deriv_nonneg; positivity
      have hC_X_nn : 0 ≤ C_X := by
        dsimp [C_X]; have := hΦ.funcSupNorm_deriv_nonneg; have := hΦ.funcLipConst_nonneg
        have := hΦ.funcLipConst_deriv_nonneg; positivity
      have hL_sq : L_log ^ 2 = r * Real.log (n₁ : ℝ) := Real.sq_sqrt (by positivity)
      have hden_sq : denom_sqrt ^ 2 = (n₁ : ℝ) * (n₀ : ℝ) := Real.sq_sqrt (by positivity)
      have hA₁_le : A₁ ≤ (4 * C_x / lam) * (L_log / denom_sqrt) * s₀ ^ 2 := by
        dsimp [A₁]
        have hm_inv : m₀⁻¹ ≤ (lam / 2)⁻¹ := inv_anti₀ (by positivity) hlam_k0
        calc 2 * anchoredJacLip Φ Φ' x θ₀ / m₀ * s₀ ^ 2
            = 2 * anchoredJacLip Φ Φ' x θ₀ * m₀⁻¹ * s₀ ^ 2 := by ring
          _ ≤ 2 * (C_x * L_log / denom_sqrt) * (lam / 2)⁻¹ * s₀ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hLx zero_le_two) hm_inv
                  (inv_nonneg.mpr hk0_pos.le) (by positivity)) (sq_nonneg s₀)
          _ = (4 * C_x / lam) * (L_log / denom_sqrt) * s₀ ^ 2 := by field_simp [hlam.ne']; ring
      have hA₁_sq : 2 * A₁ ^ 2 ≤
          (32 * C_x ^ 2 * lam / (lam ^ 3 * ((n₁ : ℝ) * (n₀ : ℝ)))) *
            (r * Real.log (n₁ : ℝ)) * s₀ ^ 4 := by
        have h1 := pow_le_pow_left₀
          (by have := anchoredJacLip_nonneg Φ Φ' x θ₀; dsimp [A₁]; positivity) hA₁_le 2
        refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq ?_
        rw [mul_pow, mul_pow, div_pow, div_pow, hL_sq, hden_sq]
        field_simp [hlam.ne', hn₁_pos.ne', hn₀_pos.ne']; ring
      have hA₂_sq : 2 * A₂ ^ 2 ≤
          (1600 * C_X ^ 2 * G_x ^ 2 / (lam ^ 3 * ((n₁ : ℝ) * (n₀ : ℝ)))) *
            (r * Real.log (n₁ : ℝ)) * s₀ ^ 4 := by
        have hm3 : (lam / 2) ^ 3 ≤ ((Real.sqrt m₀) ^ 3) ^ 2 := by
          rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hk0_pos.le]
          exact pow_le_pow_left₀ (by positivity) hlam_k0 3
        have hinv3 : (((Real.sqrt m₀) ^ 3) ^ 2)⁻¹ ≤ ((lam / 2) ^ 3)⁻¹ :=
          inv_anti₀ (by positivity) hm3
        have hnum : (10 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * s₀ ^ 2 *
            ‖shallowNetGrad Φ Φ' x θ₀‖) ^ 2 ≤
            (10 * (C_X * L_log / denom_sqrt) * s₀ ^ 2 * G_x) ^ 2 :=
          pow_le_pow_left₀ (by have := anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀; positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLX (by norm_num))
              (sq_nonneg s₀)) hgrad (norm_nonneg _) (by positivity)) 2
        have hA₂_rew : A₂ ^ 2 = (10 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * s₀ ^ 2 *
            ‖shallowNetGrad Φ Φ' x θ₀‖) ^ 2 * (((Real.sqrt m₀) ^ 3) ^ 2)⁻¹ := by
          dsimp [A₂]; simp only [div_eq_mul_inv]; ring
        rw [hA₂_rew]
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul hnum hinv3 (by positivity) (by positivity)) zero_le_two).trans_eq ?_
        rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, hL_sq, hden_sq]
        field_simp [hlam.ne', hn₁_pos.ne', hn₀_pos.ne']; ring
      refine hsq_sum.trans ((add_le_add hA₁_sq hA₂_sq).trans ?_)
      have hle_K₁ : 32 * C_x ^ 2 * lam + 1600 * C_X ^ 2 * G_x ^ 2 ≤ K₁ := by dsimp [K₁]; linarith
      calc (32 * C_x ^ 2 * lam / (lam ^ 3 * ((n₁ : ℝ) * (n₀ : ℝ)))) *
              (r * Real.log (n₁ : ℝ)) * s₀ ^ 4 +
            (1600 * C_X ^ 2 * G_x ^ 2 / (lam ^ 3 * ((n₁ : ℝ) * (n₀ : ℝ)))) *
              (r * Real.log (n₁ : ℝ)) * s₀ ^ 4
          = ((32 * C_x ^ 2 * lam + 1600 * C_X ^ 2 * G_x ^ 2) * r * Real.log (n₁ : ℝ) /
              (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ))) * s₀ ^ 4 := by
            simp only [div_eq_mul_inv, mul_inv]; ring
        _ ≤ c * s₀ ^ 4 := by
            dsimp [c]; gcongr
    have hdom_int : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦ c * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4)
        P := (integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 4).const_mul c
    calc ∫ θ₀ in G, |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
            linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2 ∂P
        ≤ ∫ θ₀ in G, c * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 ∂P :=
          setIntegral_mono_on (integrable_linearization_sq hΦ x 𝒳 y ht).integrableOn
            hdom_int.integrableOn (measurableSet_goodInitEvent hΦ 𝒳 y n₁ r) hpt
      _ ≤ ∫ θ₀, c * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 ∂P :=
          setIntegral_le_integral hdom_int
            (Filter.Eventually.of_forall fun _ ↦
              mul_nonneg hc_pos.le (pow_nonneg (norm_nonneg _) 4))
      _ = c * ∫ θ₀, ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 ∂P := integral_const_mul _ _
      _ ≤ c * M₄ := mul_le_mul_of_nonneg_left
          ((integral_norm_shallowNetVec_sub_pow_four_le hΦ 𝒳 y).trans (by dsimp [M₄]; linarith))
          hc_pos.le
      _ = r * ((K₁ * M₄) * Real.log (n₁ : ℝ) / (lam ^ 3 * (n₁ : ℝ) * (n₀ : ℝ))) := by
          dsimp [c]; ring

private lemma pow_six_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 6 ≤ 729 * (a ^ 6 + b ^ 6 + c ^ 6) := by
  let m := max a (max b c)
  have hsum : a + b + c ≤ 3 * m := by
    have h1 : a ≤ m := le_max_left _ _
    have h2 : b ≤ m := (le_max_left b c).trans (le_max_right _ _)
    have h3 : c ≤ m := (le_max_right b c).trans (le_max_right _ _)
    linarith
  have hpow : (a + b + c) ^ 6 ≤ 729 * m ^ 6 :=
    (pow_le_pow_left₀ (by positivity) hsum 6).trans_eq (by ring)
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases max_cases a (max b c) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
  · rw [show m = a from hm_eq]; linarith [pow_nonneg hb 6, pow_nonneg hc 6]
  · rcases max_cases b c with ⟨hm2, _⟩ | ⟨hm2, _⟩
    · rw [show m = b from hm_eq.trans hm2]; linarith [pow_nonneg ha 6, pow_nonneg hc 6]
    · rw [show m = c from hm_eq.trans hm2]; linarith [pow_nonneg ha 6, pow_nonneg hb 6]

private lemma integral_linearization_sq_pow_six_le (hn₀ : 1 ≤ n₀) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ M₁₂ > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
          (|shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
            linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2) ^ 6)
        (gaussianInitMeasure n₀ n₁) ∧
      ∫ θ₀, (|shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
          linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2) ^ 6
        ∂(gaussianInitMeasure n₀ n₁) ≤ M₁₂ ^ 6 * (1 + t ^ 8) ^ 6 := by
  set K_bad : ℝ := 2 * ((‖x‖ * funcSupNorm Φ' + funcSupNorm Φ) *
      (‖datasetMatrix 𝒳‖ * funcSupNorm Φ' + Real.sqrt (n : ℝ) * funcSupNorm Φ)) ^ 2 *
    (26 + 4 * (n : ℝ) ^ 2 * funcSupNorm Φ ^ 4)
  have hK_nn : 0 ≤ K_bad := by dsimp [K_bad]; positivity
  set C_mom : ℝ := 1 + ((2 * 18 - 1).doubleFactorial : ℝ) +
    2 ^ (2 * 18 - 1) * ((n : ℝ) ^ 18 * ((2 * 18 - 1).doubleFactorial : ℝ) *
      funcSupNorm Φ ^ (2 * 18) + ‖y‖ ^ (2 * 18))
  have hC_pos : 0 < C_mom := by have := hΦ.funcSupNorm_nonneg; dsimp [C_mom]; positivity
  set M₁₂ : ℝ := (K_bad + 1) * 4 * (C_mom + 1)
  refine ⟨M₁₂, by dsimp [M₁₂]; positivity, fun {n₁} hn₁ {t} ht ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  have hcont_sq : Continuous (fun θ₀ : ParamSpace n₀ n₁ ↦
      |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2) :=
    ((((continuous_shallowNet hΦ.continuous x).comp (continuous_paramFlow_init hΦ 𝒳 y ht)).sub
      (continuous_linearizedNet_linParamFlow_init hΦ x 𝒳 y t)).abs).pow 2
  have hu36_int : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      (‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)) ^ 36) P := by
    simp_rw [div_pow, show 36 = 2 * 18 by omega]
    exact (integrable_norm_outerWeights_pow_two_mul n₀ n₁ 18).div_const _
  have hs36_int : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 36) P := integrable_norm_shallowNetVec_sub_pow hΦ 𝒳 y 36
  let dom : ParamSpace n₀ n₁ → ℝ := fun θ₀ ↦
    K_bad ^ 6 * 729 * (1 + (‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)) ^ 36 +
      ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 36) * (1 + t ^ 8) ^ 6
  have hdom_int : Integrable dom P :=
    ((((integrable_const (1 : ℝ)).add hu36_int).add hs36_int).const_mul _).mul_const _
  have hpt : ∀ θ₀ : ParamSpace n₀ n₁,
      (|shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2) ^ 6 ≤ dom θ₀ := fun θ₀ ↦ by
    have hbound : |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2 ≤
        K_bad * (1 + (‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)) ^ 6 +
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 6) * (1 + t ^ 8) :=
      abs_shallowNet_sub_linearizedNet_sq_le_widthFree hn₀ hn₁ hΦ x 𝒳 y θ₀ ht
    have h1 := pow_le_pow_left₀ (sq_nonneg _) hbound 6
    rw [mul_pow, mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h3 := pow_six_add_three_le zero_le_one
      (pow_nonneg (div_nonneg (norm_nonneg (outerWeights θ₀)) (Real.sqrt_nonneg (n₁ : ℝ))) 6)
      (pow_nonneg (norm_nonneg (shallowNetVec Φ 𝒳 θ₀ - y)) 6)
    rw [one_pow, ← pow_mul, ← pow_mul] at h3
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hint : Integrable (fun θ₀ : ParamSpace n₀ n₁ ↦
      (|shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2) ^ 6) P :=
    hdom_int.mono' (hcont_sq.pow 6).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ₀ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt θ₀)
  refine ⟨hint, (integral_mono hint hdom_int hpt).trans ?_⟩
  dsimp only [dom]
  have hint_1u : Integrable (fun a : ParamSpace n₀ n₁ ↦
      1 + (‖outerWeights a‖ / Real.sqrt (n₁ : ℝ)) ^ 36) P :=
    (integrable_const (1 : ℝ)).add hu36_int
  rw [integral_mul_const, integral_const_mul,
    integral_add (f := fun a ↦ 1 + (‖outerWeights a‖ / Real.sqrt (n₁ : ℝ)) ^ 36) hint_1u hs36_int,
    integral_add (f := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) hu36_int,
    integral_const, probReal_univ, one_smul]
  have hu36_le : ∫ θ₀, (‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)) ^ 36 ∂P ≤
      ((2 * 18 - 1).doubleFactorial : ℝ) := by
    simpa only [show 2 * 18 = 36 by omega] using
      integral_div_sqrt_outerWeights_pow_two_mul_le (n₀ := n₀) hn₁ 18
  have hs36_le : ∫ θ₀, ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 36 ∂P ≤
      2 ^ (2 * 18 - 1) * ((n : ℝ) ^ 18 * ((2 * 18 - 1).doubleFactorial : ℝ) *
        funcSupNorm Φ ^ (2 * 18) + ‖y‖ ^ (2 * 18)) := by
    simpa only [show 2 * 18 = 36 by omega] using
      integral_norm_shallowNetVec_sub_even_pow_le (n₁ := n₁) hΦ 𝒳 y (m := 18) (by omega)
  have hsum_le : 1 + (∫ θ₀, (‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)) ^ 36 ∂P) +
      (∫ θ₀, ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 36 ∂P) ≤ C_mom :=
    add_le_add (add_le_add_right hu36_le 1) hs36_le
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hK6 : K_bad ^ 6 ≤ (K_bad + 1) ^ 6 := pow_le_pow_left₀ hK_nn (by linarith) 6
  have h729 : (729 : ℝ) ≤ 4 ^ 6 := by norm_num
  have hC6 : C_mom ≤ (C_mom + 1) ^ 6 :=
    (by linarith : C_mom ≤ C_mom + 1).trans (le_self_pow₀ (by linarith : 1 ≤ C_mom + 1) (by omega))
  calc K_bad ^ 6 * 729 * (1 + (∫ θ₀, (‖outerWeights θ₀‖ / Real.sqrt (n₁ : ℝ)) ^ 36 ∂P) +
          ∫ θ₀, ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 36 ∂P)
      ≤ K_bad ^ 6 * 729 * C_mom := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (K_bad + 1) ^ 6 * 4 ^ 6 * (C_mom + 1) ^ 6 :=
        mul_le_mul (mul_le_mul hK6 h729 (by positivity) (by positivity)) hC6 hC_pos.le
          (by positivity)
    _ = M₁₂ ^ 6 := by dsimp only [M₁₂]; rw [mul_pow, mul_pow]

private lemma setIntegral_le_measureReal_rpow_mul_integral_pow_six {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g μ) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hg6 : Integrable (fun ω ↦ g ω ^ 6) μ) :
    ∫ ω in s, g ω ∂μ ≤
      (μ.real s) ^ (5 / 6 : ℝ) * (∫ ω, g ω ^ 6 ∂μ) ^ (1 / 6 : ℝ) := by
  have hpq : (6 / 5 : ℝ).HolderConjugate 6 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let ind : Ω → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hind_nn : ∀ ω, 0 ≤ ind ω := fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hind_lp : MemLp ind (ENNReal.ofReal (6 / 5 : ℝ)) μ :=
    memLp_indicator_const _ hs.nullMeasurableSet 1 (Or.inr (measure_ne_top μ s))
  have hg_lp : MemLp g (ENNReal.ofReal (6 : ℝ)) μ := by
    have hp0 : ENNReal.ofReal (6 : ℝ) ≠ 0 := by norm_num
    rw [← memLp_norm_rpow_iff hg_meas hp0 ENNReal.ofReal_ne_top,
      ENNReal.div_self hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by norm_num),
      memLp_one_iff_integrable]
    exact hg6.congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (hg_nn ω), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast])
  have hmul_eq : ∀ ω, s.indicator g ω = ind ω * g ω := fun ω ↦ by
    dsimp [ind]; by_cases hω : ω ∈ s <;> simp [hω]
  have hind_rpow : ∀ ω, ind ω ^ (6 / 5 : ℝ) = ind ω := fun ω ↦ by
    dsimp [ind]; by_cases hω : ω ∈ s <;> simp [hω]
  have hg_rpow : ∀ ω, g ω ^ (6 : ℝ) = g ω ^ 6 := fun ω ↦ by simp
  calc ∫ ω in s, g ω ∂μ
      = ∫ ω, ind ω * g ω ∂μ := by
        rw [← integral_indicator hs]; exact integral_congr_ae (Filter.Eventually.of_forall hmul_eq)
    _ ≤ (∫ ω, ind ω ^ (6 / 5 : ℝ) ∂μ) ^ (1 / (6 / 5 : ℝ)) *
          (∫ ω, g ω ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (Filter.Eventually.of_forall hind_nn) (Filter.Eventually.of_forall hg_nn) hind_lp hg_lp
    _ = (μ.real s) ^ (5 / 6 : ℝ) * (∫ ω, g ω ^ 6 ∂μ) ^ (1 / 6 : ℝ) := by
        simp_rw [hind_rpow, hg_rpow]
        have hind_int : ∫ ω, ind ω ∂μ = μ.real s := by
          dsimp [ind]; rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
        rw [hind_int, show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num]

private lemma measureReal_subset_union4_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S E₁ E₂ E₃ E₄ : Set Ω}
    (hsub : S ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) :
    μ.real S ≤ μ.real E₁ + μ.real E₂ + μ.real E₃ + μ.real E₄ := by
  have hm : μ S ≤ μ E₁ + μ E₂ + μ E₃ + μ E₄ := by
    have u1 := measure_union_le (μ := μ) E₁ (E₂ ∪ (E₃ ∪ E₄))
    have u2 := measure_union_le (μ := μ) E₂ (E₃ ∪ E₄)
    have u3 := measure_union_le (μ := μ) E₃ E₄
    refine (measure_mono hsub).trans (u1.trans ?_)
    calc μ E₁ + μ (E₂ ∪ (E₃ ∪ E₄)) ≤ μ E₁ + (μ E₂ + μ (E₃ ∪ E₄)) := by gcongr
      _ ≤ μ E₁ + (μ E₂ + (μ E₃ + μ E₄)) := by gcongr
      _ = μ E₁ + μ E₂ + μ E₃ + μ E₄ := by abel
  have hfin12 : μ E₁ + μ E₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ E₁, measure_ne_top μ E₂⟩
  have hfin123 : μ E₁ + μ E₂ + μ E₃ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfin12, measure_ne_top μ E₃⟩
  have hfin1234 : μ E₁ + μ E₂ + μ E₃ + μ E₄ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin123, measure_ne_top μ E₄⟩
  rw [Measure.real_def]
  refine (ENNReal.toReal_mono hfin1234 hm).trans_eq ?_
  rw [ENNReal.toReal_add hfin123 (measure_ne_top μ E₄),
    ENNReal.toReal_add hfin12 (measure_ne_top μ E₃),
    ENNReal.toReal_add (measure_ne_top μ E₁) (measure_ne_top μ E₂)]; rfl

private lemma rpow_five_sixths_add4_le {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d) ^ (5 / 6 : ℝ) ≤
      4 * (a ^ (5 / 6 : ℝ) + b ^ (5 / 6 : ℝ) + c ^ (5 / 6 : ℝ) + d ^ (5 / 6 : ℝ)) := by
  let m := max (max a b) (max c d)
  have hm : 0 ≤ m := ha.trans ((le_max_left a b).trans (le_max_left _ _))
  have hsum : a + b + c + d ≤ 4 * m := by
    linarith [(le_max_left a b).trans (le_max_left _ (max c d)),
      (le_max_right a b).trans (le_max_left _ (max c d)),
      (le_max_left c d).trans (le_max_right (max a b) _),
      (le_max_right c d).trans (le_max_right (max a b) _)]
  have hpow : (a + b + c + d) ^ (5 / 6 : ℝ) ≤ 4 * m ^ (5 / 6 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hsum (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) hm]
    have h4_le : (4 : ℝ) ^ (5 / 6 : ℝ) ≤ 4 := by
      conv_rhs => rw [← Real.rpow_one 4]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hm _)
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have ha' := Real.rpow_nonneg ha (5 / 6 : ℝ); have hb' := Real.rpow_nonneg hb (5 / 6 : ℝ)
  have hc' := Real.rpow_nonneg hc (5 / 6 : ℝ); have hd' := Real.rpow_nonneg hd (5 / 6 : ℝ)
  rcases max_cases (max a b) (max c d) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
  · rcases max_cases a b with ⟨hm2, _⟩ | ⟨hm2, _⟩
    · rw [show m = a from hm_eq.trans hm2]; linarith
    · rw [show m = b from hm_eq.trans hm2]; linarith
  · rcases max_cases c d with ⟨hm2, _⟩ | ⟨hm2, _⟩
    · rw [show m = c from hm_eq.trans hm2]; linarith
    · rw [show m = d from hm_eq.trans hm2]; linarith

/-- **Bad-event tail probability bound**: under `0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)` and
`5 ≤ r`, `(gaussianInitMeasure n₀ n₁).real (goodInitEvent Φ Φ' 𝒳 y n₁ r)ᶜ` decays at least as fast
as `exp(-n₁) + 1 / n₁^{r / 2 - 1} + n / n₁^{r / 2} + C / n₁^{⌈r⌉ / 2}` for all `1 ≤ n₁`. -/
theorem measureReal_compl_goodInitEvent_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) {r : ℝ} (hr : 5 ≤ r) :
    ∃ C_ntk > 0, ∀ {n₁ : ℕ}, 1 ≤ n₁ →
      (gaussianInitMeasure n₀ n₁).real (goodInitEvent Φ Φ' 𝒳 y n₁ r)ᶜ ≤
        Real.exp (-(n₁ : ℝ)) + 1 / (n₁ : ℝ) ^ (r / 2 - 1) +
          (n : ℝ) / (n₁ : ℝ) ^ (r / 2) +
          (2 / symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ Nat.ceil r *
            (C_ntk / (n₁ : ℝ) ^ ((Nat.ceil r : ℝ) / 2)) := by
  have hp : 1 ≤ Nat.ceil r := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by linarith : (0 : ℝ) < r)).ne'
  obtain ⟨C_ntk, hC_pos, hC_ntk⟩ :=
    measureReal_frobenius_empiricalNTKMatrix_sub_gt_le (n₀ := n₀) hΦ hlam hp
  refine ⟨C_ntk, hC_pos, fun {n₁} hn₁ ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let E₁ : Set (ParamSpace n₀ n₁) := {θ₀ | 5 < ‖outerWeights θ₀‖ ^ 2 / (n₁ : ℝ)}
  let E₂ : Set (ParamSpace n₀ n₁) :=
    {θ₀ | Real.sqrt (r * Real.log (n₁ : ℝ)) < outerInfNorm (outerWeights θ₀)}
  let E₃ : Set (ParamSpace n₀ n₁) :=
    {θ₀ | Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖ <
      ‖shallowNetVec Φ 𝒳 θ₀ - y‖}
  let E₄ : Set (ParamSpace n₀ n₁) :=
    {θ₀ | symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2 <
      ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖}
  have hsub : (goodInitEvent Φ Φ' 𝒳 y n₁ r)ᶜ ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := fun θ₀ hθ₀ ↦ by
    rw [Set.mem_compl_iff, mem_goodInitEvent_iff] at hθ₀
    by_cases h1 : ‖outerWeights θ₀‖ ^ 2 / (n₁ : ℝ) ≤ 5
    · by_cases h2 : outerInfNorm (outerWeights θ₀) ≤ Real.sqrt (r * Real.log (n₁ : ℝ))
      · by_cases h3 : ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ≤
            Real.sqrt ((n : ℝ) * r * Real.log (n₁ : ℝ)) * funcSupNorm Φ + ‖y‖
        · by_cases h4 : ‖empiricalNTKMatrix Φ Φ' 𝒳 θ₀ - limitingNTKMatrix Φ Φ' 𝒳‖ ≤
              symmLamMin (limitingNTKMatrix Φ Φ' 𝒳) / 2
          · exact False.elim (hθ₀ ⟨h1, h2, h3, h4⟩)
          · exact Or.inr (Or.inr (Or.inr (lt_of_not_ge h4)))
        · exact Or.inr (Or.inr (Or.inl (lt_of_not_ge h3)))
      · exact Or.inr (Or.inl (lt_of_not_ge h2))
    · exact Or.inl (lt_of_not_ge h1)
  have hE₁ : P.real E₁ ≤ Real.exp (-(n₁ : ℝ)) := by
    have h1 := measureReal_norm_outerWeights_sq_div_gt_le (n₀ := n₀) hn₁ (γ := 1) zero_lt_one
    have h5 : (2 : ℝ) * 1 + 2 * Real.sqrt 1 + 1 = 5 := by norm_num
    simpa only [E₁, h5, neg_one_mul] using h1
  have hE₂ : P.real E₂ ≤ 1 / (n₁ : ℝ) ^ (r / 2 - 1) := by
    simpa only [E₂, mul_one] using
      measureReal_outerInfNorm_gt_le (n₀ := n₀) hn₁ (by linarith : 0 ≤ r) zero_lt_one
  have hE₃ : P.real E₃ ≤ (n : ℝ) / (n₁ : ℝ) ^ (r / 2) :=
    measureReal_norm_shallowNetVec_sub_gt_le hΦ 𝒳 y hn₁ (by linarith : 0 ≤ r)
  have hE₄ : P.real E₄ ≤ (2 / symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ Nat.ceil r *
      (C_ntk / (n₁ : ℝ) ^ ((Nat.ceil r : ℝ) / 2)) := by
    simpa only [E₄, one_mul] using hC_ntk hn₁ (γ := 1) zero_lt_one
  exact (measureReal_subset_union4_le (μ := P) hsub).trans
    (add_le_add (add_le_add (add_le_add hE₁ hE₂) hE₃) hE₄)

/-- **Bad-event integral bound**: applying `(6 / 5, 6)`-Hölder on `(goodInitEvent ...)^c` against
the uniform width-free $L^{12}$ bound yields an explicit constant `a₂ > 0` independent of `n₁` and
`t` achieving the `n₁^{-r / 4} (1 + t^8)` tail rate for every `5 ≤ r` and `1 ≤ n₁`. -/
theorem integral_compl_goodInitEvent_linearization_sq_le (hn₀ : 1 ≤ n₀) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳))
    (x : EuclideanSpace ℝ (Fin n₀)) {r : ℝ} (hr : 5 ≤ r) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ {n₁ : ℕ}, 1 ≤ n₁ → ∀ {t : ℝ}, 0 ≤ t →
      ∫ θ₀ in (goodInitEvent Φ Φ' 𝒳 y n₁ r)ᶜ,
        |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
          linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2
          ∂(gaussianInitMeasure n₀ n₁) ≤
        r * (a₂ * (n₀ : ℝ) /
          ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ r * (n₁ : ℝ) ^ (r / 4)) *
          (1 + t ^ 8)) := by
  set lam : ℝ := symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)
  obtain ⟨M₁₂, hM_pos, hM₁₂⟩ := integral_linearization_sq_pow_six_le hn₀ hΦ x 𝒳 y
  obtain ⟨C_ntk, hC_pos, htail⟩ := measureReal_compl_goodInitEvent_le (n₀ := n₀) hΦ 𝒳 y hlam hr
  let m₁ : ℕ := Nat.ceil (r / 4)
  have hm₁_pos : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by linarith : (0 : ℝ) < r / 4)).ne'
  set B₁ : ℝ := ((6 / 5 : ℝ) * (m₁ : ℝ)) ^ m₁
  set B₂ : ℝ := 1
  set B₃ : ℝ := (n : ℝ) ^ (5 / 6 : ℝ)
  set B₄ : ℝ := ((2 / lam) ^ Nat.ceil r * C_ntk) ^ (5 / 6 : ℝ)
  set C_tail : ℝ := 4 * (B₁ + B₂ + B₃ + B₄) * M₁₂ + 1
  have hC_tail_pos : 0 < C_tail := by dsimp [C_tail, B₁, B₂, B₃, B₄]; positivity
  set a₂ : ℝ := C_tail * lam ^ r / r
  have hr_pos : 0 < r := by linarith
  refine ⟨a₂, by dsimp [a₂]; positivity, fun {n₁} hn₁ {t} ht ↦ ?_⟩
  let P := gaussianInitMeasure n₀ n₁
  let S := (goodInitEvent Φ Φ' 𝒳 y n₁ r)ᶜ
  have hS_meas : MeasurableSet S := (measurableSet_goodInitEvent hΦ 𝒳 y n₁ r).compl
  obtain ⟨hg6_int, hg6_le⟩ := hM₁₂ (n₁ := n₁) hn₁ ht
  have hg_meas : AEStronglyMeasurable (fun θ₀ : ParamSpace n₀ n₁ ↦
      |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2) P :=
    (integrable_linearization_sq hΦ x 𝒳 y ht).aestronglyMeasurable
  have hholder := setIntegral_le_measureReal_rpow_mul_integral_pow_six hS_meas hg_meas
    (fun _ ↦ sq_nonneg _) hg6_int
  have hmom_sixth : (∫ θ₀, (|shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2) ^ 6 ∂P) ^ (1 / 6 : ℝ) ≤
      M₁₂ * (1 + t ^ 8) := by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hg6_le
      (by positivity)).trans_eq ?_
    have hbase_nn : 0 ≤ M₁₂ * (1 + t ^ 8) := by positivity
    rw [← mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
      show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hn₁_one : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₁_pos : (0 : ℝ) < n₁ := by positivity
  have hprob_rpow : (P.real S) ^ (5 / 6 : ℝ) ≤
      (4 * (B₁ + B₂ + B₃ + B₄)) / (n₁ : ℝ) ^ (r / 4) := by
    have hp_le := htail hn₁
    set p₁ := Real.exp (-(n₁ : ℝ))
    set p₂ := 1 / (n₁ : ℝ) ^ (r / 2 - 1)
    set p₃ := (n : ℝ) / (n₁ : ℝ) ^ (r / 2)
    set p₄ := (2 / lam) ^ Nat.ceil r * (C_ntk / (n₁ : ℝ) ^ ((Nat.ceil r : ℝ) / 2))
    have hpreal_nn : 0 ≤ P.real S := by rw [Measure.real_def]; exact ENNReal.toReal_nonneg
    have h1 := (Real.rpow_le_rpow hpreal_nn hp_le (by positivity)).trans
      (rpow_five_sixths_add4_le (Real.exp_pos _).le (by dsimp [p₂]; positivity)
        (by dsimp [p₃]; positivity) (by dsimp [p₄]; positivity))
    have hb₁ : p₁ ^ (5 / 6 : ℝ) ≤ B₁ / (n₁ : ℝ) ^ (r / 4) := by
      dsimp [p₁, B₁]
      rw [← Real.exp_mul, le_div_iff₀ (Real.rpow_pos_of_pos hn₁_pos _)]
      have hm₁_pos_r : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁_pos
      have hexp_step : ((5 / 6 : ℝ) * (n₁ : ℝ) / (m₁ : ℝ)) ^ m₁ ≤
          Real.exp ((5 / 6 : ℝ) * (n₁ : ℝ)) := by
        have hbase : (5 / 6 : ℝ) * (n₁ : ℝ) / (m₁ : ℝ) ≤
            Real.exp ((5 / 6 : ℝ) * (n₁ : ℝ) / (m₁ : ℝ)) := by
          linarith [Real.add_one_le_exp ((5 / 6 : ℝ) * (n₁ : ℝ) / (m₁ : ℝ))]
        refine (pow_le_pow_left₀ (by positivity) hbase m₁).trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1; field_simp [hm₁_pos_r.ne']
      have hr_le_m₁ : (n₁ : ℝ) ^ (r / 4) ≤ (n₁ : ℝ) ^ m₁ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn₁_one (Nat.le_ceil _)
      have hpow_n₁ : (n₁ : ℝ) ^ m₁ ≤
          ((6 / 5 : ℝ) * (m₁ : ℝ)) ^ m₁ * Real.exp ((5 / 6 : ℝ) * (n₁ : ℝ)) := by
        rw [show (n₁ : ℝ) ^ m₁ = ((6 / 5 : ℝ) * (m₁ : ℝ)) ^ m₁ *
            (((5 / 6 : ℝ) * (n₁ : ℝ) / (m₁ : ℝ)) ^ m₁) by
            rw [← mul_pow]; congr 1; field_simp [hm₁_pos_r.ne']]
        exact mul_le_mul_of_nonneg_left hexp_step (by positivity)
      have hprod_exp : Real.exp (-(n₁ : ℝ) * (5 / 6 : ℝ)) *
          Real.exp ((5 / 6 : ℝ) * (n₁ : ℝ)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc Real.exp (-(n₁ : ℝ) * (5 / 6 : ℝ)) * (n₁ : ℝ) ^ (r / 4)
          ≤ Real.exp (-(n₁ : ℝ) * (5 / 6 : ℝ)) *
              (((6 / 5 : ℝ) * (m₁ : ℝ)) ^ m₁ * Real.exp ((5 / 6 : ℝ) * (n₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left (hr_le_m₁.trans hpow_n₁) (Real.exp_pos _).le
        _ = ((6 / 5 : ℝ) * (m₁ : ℝ)) ^ m₁ *
              (Real.exp (-(n₁ : ℝ) * (5 / 6 : ℝ)) * Real.exp ((5 / 6 : ℝ) * (n₁ : ℝ))) := by ring
        _ = ((6 / 5 : ℝ) * (m₁ : ℝ)) ^ m₁ := by rw [hprod_exp, mul_one]
    have hb₂ : p₂ ^ (5 / 6 : ℝ) ≤ B₂ / (n₁ : ℝ) ^ (r / 4) := by
      dsimp [p₂, B₂]
      rw [one_div, Real.inv_rpow (Real.rpow_nonneg hn₁_pos.le _), ← Real.rpow_mul hn₁_pos.le,
        ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn₁_pos _)
        (Real.rpow_le_rpow_of_exponent_le hn₁_one (by linarith))
    have hb₃ : p₃ ^ (5 / 6 : ℝ) ≤ B₃ / (n₁ : ℝ) ^ (r / 4) := by
      dsimp [p₃, B₃]
      rw [Real.div_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hn₁_pos.le _),
        ← Real.rpow_mul hn₁_pos.le]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (Real.rpow_pos_of_pos hn₁_pos _) (Real.rpow_le_rpow_of_exponent_le hn₁_one (by linarith))
    have hb₄ : p₄ ^ (5 / 6 : ℝ) ≤ B₄ / (n₁ : ℝ) ^ (r / 4) := by
      dsimp [p₄, B₄]
      rw [(mul_div_assoc ((2 / lam) ^ Nat.ceil r) C_ntk _).symm,
        Real.div_rpow (by positivity) (Real.rpow_nonneg hn₁_pos.le _), ← Real.rpow_mul hn₁_pos.le]
      have hr_ceil : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn₁_pos _)
        (Real.rpow_le_rpow_of_exponent_le hn₁_one (by linarith))
    refine h1.trans ?_
    calc 4 * (p₁ ^ (5 / 6 : ℝ) + p₂ ^ (5 / 6 : ℝ) + p₃ ^ (5 / 6 : ℝ) + p₄ ^ (5 / 6 : ℝ))
        ≤ 4 * (B₁ / (n₁ : ℝ) ^ (r / 4) + B₂ / (n₁ : ℝ) ^ (r / 4) +
            B₃ / (n₁ : ℝ) ^ (r / 4) + B₄ / (n₁ : ℝ) ^ (r / 4)) := by gcongr
      _ = (4 * (B₁ + B₂ + B₃ + B₄)) / (n₁ : ℝ) ^ (r / 4) := by ring
  have hprod := hholder.trans (mul_le_mul hprob_rpow hmom_sixth
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) (by positivity))
  refine hprod.trans ?_
  have hn₀_one : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hcoef_le : 4 * (B₁ + B₂ + B₃ + B₄) * M₁₂ ≤ C_tail * (n₀ : ℝ) :=
    (by dsimp [C_tail]; linarith : 4 * (B₁ + B₂ + B₃ + B₄) * M₁₂ ≤ C_tail).trans
      (le_mul_of_one_le_right hC_tail_pos.le hn₀_one)
  have hlam_r_pos : 0 < lam ^ r := Real.rpow_pos_of_pos hlam r
  have hrhs_eq : r * (a₂ * (n₀ : ℝ) / (lam ^ r * (n₁ : ℝ) ^ (r / 4)) * (1 + t ^ 8)) =
      (C_tail * (n₀ : ℝ)) / (n₁ : ℝ) ^ (r / 4) * (1 + t ^ 8) := by
    dsimp [a₂]
    field_simp [hr_pos.ne', hlam_r_pos.ne', (Real.rpow_pos_of_pos hn₁_pos (r / 4)).ne']
  rw [hrhs_eq, show (4 * (B₁ + B₂ + B₃ + B₄)) / (n₁ : ℝ) ^ (r / 4) * (M₁₂ * (1 + t ^ 8)) =
      (4 * (B₁ + B₂ + B₃ + B₄) * M₁₂) / (n₁ : ℝ) ^ (r / 4) * (1 + t ^ 8) by ring]
  gcongr

end EventIntegrals

/-! ### 4. Nonlinear-to-Linear $L^2$ and Squared $2$-Wasserstein Convergence -/

section QuasiMain

/-- Full-space $L^2$ linearization bound: under
`IsBoundedLipActivation Φ Φ'`, `0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)`, and `5 ≤ r`, there
exist `a₁, a₂ > 0` independent of `n₁` and `t` controlling the expected squared discrepancy
between `shallowNet Φ x (paramFlow ... t)` and `linearizedNet Φ Φ' x · (linParamFlow ... t)`
whenever `IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r` holds. -/
theorem integral_shallowNet_sub_linearizedNet_sq_le {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳))
    (x : EuclideanSpace ℝ (Fin n₀)) {r : ℝ} (hr : 5 ≤ r) :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∀ {n₁ : ℕ},
      IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r → ∀ {t : ℝ}, 0 ≤ t →
        ∫ θ₀, |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
            linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ^ 2
            ∂(gaussianInitMeasure n₀ n₁) ≤
          r * (a₁ * Real.log (n₁ : ℝ) /
              ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) +
            a₂ * (n₀ : ℝ) /
              ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ r * (n₁ : ℝ) ^ (r / 4)) *
              (1 + t ^ 8)) := by
  obtain ⟨a₁, ha₁_pos, hgood⟩ := integral_goodInitEvent_linearization_sq_le hn₀ hΦ 𝒳 y hlam x
  obtain ⟨a₂, ha₂_pos, hbad⟩ :=
    integral_compl_goodInitEvent_linearization_sq_le hn₀ hΦ 𝒳 y hlam x hr
  refine ⟨a₁, a₂, ha₁_pos, ha₂_pos, fun {n₁} hover {t} ht ↦ ?_⟩
  rw [← integral_add_compl (measurableSet_goodInitEvent hΦ 𝒳 y n₁ r)
    (integrable_linearization_sq hΦ x 𝒳 y ht)]
  exact (add_le_add (hgood hover ht) (hbad hover.one_le_n₁ ht)).trans_eq (by ring)

/-- Nonlinear-to-linear squared $2$-Wasserstein bound:
under `1 ≤ n₀`, bounded-Lipschitz activation regularity `IsBoundedLipActivation Φ Φ'`,
`0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)`, and `5 ≤ r`, there exist `a₁, a₂ > 0` independent of
`n₁` and `t` such that whenever `IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r` holds and `0 ≤ t`,
$$\mathcal{W}_2^2\bigl(f(x; \theta_t), f^{\mathrm{lin}}(x; \overline{\theta}_t)\bigr) \le
r \left(\frac{a_1 \log n_1}{(\lambda_{\min}^\infty)^3 n_1 n_0} +
\frac{a_2 n_0}{(\lambda_{\min}^\infty)^r n_1^{r / 4}} (1 + t^8)\right).$$ -/
theorem quasi_main_convergence {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (hlam : 0 < symmLamMin (limitingNTKMatrix Φ Φ' 𝒳))
    (x : EuclideanSpace ℝ (Fin n₀)) {r : ℝ} (hr : 5 ≤ r) :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∀ {n₁ : ℕ},
      IsOverparametrizedRegime Φ Φ' 𝒳 y n₁ r → ∀ {t : ℝ}, 0 ≤ t →
        TauCeti.wassersteinEDist 2
          ((gaussianInitMeasure n₀ n₁).map
            (fun θ₀ ↦ shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t)))
          ((gaussianInitMeasure n₀ n₁).map
            (fun θ₀ ↦ linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t))) ^ (2 : ℝ) ≤
        ENNReal.ofReal (r * (a₁ * Real.log (n₁ : ℝ) /
            ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ 3 * (n₁ : ℝ) * (n₀ : ℝ)) +
          a₂ * (n₀ : ℝ) /
            ((symmLamMin (limitingNTKMatrix Φ Φ' 𝒳)) ^ r * (n₁ : ℝ) ^ (r / 4)) *
            (1 + t ^ 8))) := by
  obtain ⟨a₁, a₂, ha₁_pos, ha₂_pos, hint_le⟩ :=
    integral_shallowNet_sub_linearizedNet_sq_le hn₀ hΦ 𝒳 y hlam x hr
  refine ⟨a₁, a₂, ha₁_pos, ha₂_pos, fun {n₁} hover {t} ht ↦ ?_⟩
  have hwass := wasserstein_two_sq_map_le_integral
    (memLp_shallowNet_paramFlow_two (n₁ := n₁) hΦ x 𝒳 y ht)
    (memLp_linearizedNet_linParamFlow_two (n₁ := n₁) hΦ x 𝒳 y ht)
  simp only [Real.norm_eq_abs] at hwass
  exact hwass.trans (ENNReal.ofReal_le_ofReal (hint_le hover ht))

end QuasiMain

end Papers.arxiv_2509_24544
