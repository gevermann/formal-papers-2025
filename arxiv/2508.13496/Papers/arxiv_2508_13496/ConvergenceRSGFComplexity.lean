module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13496.ConvergenceRSGF
public import Papers.arxiv_2508_13496.ConvergenceRSGFProof

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sample Complexity and `(δ, ε)`-Goldstein Stationarity for `RS-GF`

Formalizes the level-bounded uniform lower bound, sublevel threshold condition, and
`Õ(d^{5/2} δ^{-1} ε^{-4})` sample complexity for `(δ, ε)`-approximate Goldstein stationarity of
Algorithm 1 (`RS-GF`) in Xia, Lin, and Deng (`arXiv:2508.13496`) under standard Lean axioms.

## Main declarations

* `rsgfSublevelLowerBound`, `rsgfScaledConst`: horizon-independent step-factor lower bounds on
  compact `2 Δ`-sublevel sets exhibiting explicit `d^{-5/4} δ^{1/2}` scaling.
* `rsgfSublevelLowerBound_le_rsgfUniformFactor`: pointwise domination of `rsgfUniformFactor` on a
  sublevel set of modulus bound `M`.
* `rsgf_goldstein_stationary_of_threshold`: high-probability `(δ, ε)`-Goldstein stationarity of the
  minimum-gradient iterate under the threshold `2 * Δ * log(2 T / p) / (C_Q * √T) ≤ ε ^ 2`.
* `rsgf_goldstein_stationary_sample_complexity`, `rsgf_exists_horizon_sample_complexity`,
  `exists_rsgf_complexity_horizon`: explicit `Õ(d^{5/2} δ^{-1} ε^{-4})` sample complexity and
  existential horizon theorems (`2 * T` function evaluations).
* `rsgf_literal_goldstein_stationary_of_threshold`,
  `rsgf_literal_goldstein_stationary_sample_complexity`,
  `rsgf_literal_exists_horizon_sample_complexity`: identical bounds for the literal displayed
  schedule `rsgfStepSizeLiteral` across all dimensions `1 ≤ finrank ℝ E`.

## Source correspondence

`main.tex` (`arXiv:2508.13496`): Section 4.1
(`\label{thm:result_sgd}`) and Appendix D.3 (`\label{sec:sgd}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set TauCeti
  TauCeti.Probability Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Level-Bounded Uniform Lower Bound, Goldstein Stationarity, and Sample Complexity -/

/-- Closed-form lower bound on `rsgfUniformFactor` over a sublevel set where
`α x + β x (max (3 * δ) (Δ + δ)) ≤ M`, exhibiting explicit `d^{-5/4} δ^{1/2}` scaling. -/
def rsgfSublevelLowerBound (d : ℕ) (c δ Δ M : ℝ) : ℝ :=
  min (Δ / (4 * (d : ℝ) * (M + 1) ^ 2))
    (min (Real.sqrt 6 / (48 * Real.sqrt (Real.sqrt (2 * Real.pi))) *
        (Δ / (Real.sqrt (d : ℝ) * M ^ 2)))
      (Real.sqrt (Δ * δ / (c * M)) / (M * (d : ℝ) ^ (5 / 4 : ℝ))))

/-- Pointwise evaluation formula for `rsgfSublevelLowerBound`. -/
@[simp]
theorem rsgfSublevelLowerBound_apply (d : ℕ) (c δ Δ M : ℝ) :
    rsgfSublevelLowerBound d c δ Δ M =
      min (Δ / (4 * (d : ℝ) * (M + 1) ^ 2))
        (min (Real.sqrt 6 / (48 * Real.sqrt (Real.sqrt (2 * Real.pi))) *
            (Δ / (Real.sqrt (d : ℝ) * M ^ 2)))
          (Real.sqrt (Δ * δ / (c * M)) / (M * (d : ℝ) ^ (5 / 4 : ℝ)))) := by rfl

/-- Dimension- and smoothing-radius-independent constant `c₀(c, Δ, M)` such that
`c₀ * d^{-5/4} * √δ ≤ rsgfSublevelLowerBound d c δ Δ M` whenever `1 ≤ d` and `0 < δ ≤ 1`. -/
def rsgfScaledConst (c Δ M : ℝ) : ℝ :=
  min (Δ / (4 * (M + 1) ^ 2))
    (min (Real.sqrt 6 / (48 * Real.sqrt (Real.sqrt (2 * Real.pi))) * (Δ / M ^ 2))
      (Real.sqrt (Δ / (c * M)) / M))

/-- Pointwise evaluation formula for `rsgfScaledConst`. -/
@[simp]
theorem rsgfScaledConst_apply (c Δ M : ℝ) :
    rsgfScaledConst c Δ M =
      min (Δ / (4 * (M + 1) ^ 2))
        (min (Real.sqrt 6 / (48 * Real.sqrt (Real.sqrt (2 * Real.pi))) * (Δ / M ^ 2))
          (Real.sqrt (Δ / (c * M)) / M)) := by rfl

section SampleComplexity

/-- Strict positivity of `rsgfScaledConst`. -/
theorem rsgfScaledConst_pos {c Δ M : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hM : 0 < M) :
    0 < rsgfScaledConst c Δ M := by
  rw [rsgfScaledConst_apply]
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Strict positivity of `rsgfSublevelLowerBound`. -/
theorem rsgfSublevelLowerBound_pos {d : ℕ} (h1 : 1 ≤ d) {c δ Δ M : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hΔ : 0 < Δ) (hM : 0 < M) :
    0 < rsgfSublevelLowerBound d c δ Δ M := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  rw [rsgfSublevelLowerBound_apply]
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Explicit `d^{-5/4} δ^{1/2}` lower bound on `rsgfSublevelLowerBound` for all `1 ≤ d` and
`0 < δ` (the factor `max 1 √δ` equals `1` throughout the smoothing regime `0 < δ ≤ 1`). -/
theorem rsgfScaledConst_le_rsgfSublevelLowerBound {d : ℕ} (h1 : 1 ≤ d) {c δ Δ M : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hΔ : 0 < Δ) (hM : 0 < M) :
    (rsgfScaledConst c Δ M / max 1 (Real.sqrt δ)) *
        ((d : ℝ) ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) ≤
      rsgfSublevelLowerBound d c δ Δ M := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 h1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hmax_ge1 : (1 : ℝ) ≤ max 1 (Real.sqrt δ) := le_max_left _ _
  have hmax_pos : 0 < max 1 (Real.sqrt δ) := by linarith
  have hδ_ratio : Real.sqrt δ / max 1 (Real.sqrt δ) ≤ 1 :=
    (div_le_one hmax_pos).2 (le_max_right _ _)
  have hd_pow1 : (d : ℝ) ^ (-(5 / 4 : ℝ)) ≤ (d : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hd_pow2 : (d : ℝ) ^ (-(5 / 4 : ℝ)) ≤ (Real.sqrt (d : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hd_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  rw [rsgfSublevelLowerBound_apply]
  refine le_min ?_ (le_min ?_ ?_)
  · have hc0 : rsgfScaledConst c Δ M ≤ Δ / (4 * (M + 1) ^ 2) := min_le_left _ _
    have hmul : (d : ℝ) ^ (-(5 / 4 : ℝ)) * (Real.sqrt δ / max 1 (Real.sqrt δ)) ≤ (d : ℝ)⁻¹ :=
      (mul_le_of_le_one_right (by positivity) hδ_ratio).trans hd_pow1
    calc (rsgfScaledConst c Δ M / max 1 (Real.sqrt δ)) * ((d : ℝ) ^ (-(5 / 4 : ℝ)) * Real.sqrt δ)
        = rsgfScaledConst c Δ M *
            ((d : ℝ) ^ (-(5 / 4 : ℝ)) * (Real.sqrt δ / max 1 (Real.sqrt δ))) := by ring
      _ ≤ (Δ / (4 * (M + 1) ^ 2)) * (d : ℝ)⁻¹ :=
          mul_le_mul hc0 hmul (by positivity) (by positivity)
      _ = Δ / (4 * (d : ℝ) * (M + 1) ^ 2) := by field_simp
  · have hc0 : rsgfScaledConst c Δ M ≤
        Real.sqrt 6 / (48 * Real.sqrt (Real.sqrt (2 * Real.pi))) * (Δ / M ^ 2) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmul : (d : ℝ) ^ (-(5 / 4 : ℝ)) * (Real.sqrt δ / max 1 (Real.sqrt δ)) ≤
        (Real.sqrt (d : ℝ))⁻¹ :=
      (mul_le_of_le_one_right (by positivity) hδ_ratio).trans hd_pow2
    calc (rsgfScaledConst c Δ M / max 1 (Real.sqrt δ)) * ((d : ℝ) ^ (-(5 / 4 : ℝ)) * Real.sqrt δ)
        = rsgfScaledConst c Δ M *
            ((d : ℝ) ^ (-(5 / 4 : ℝ)) * (Real.sqrt δ / max 1 (Real.sqrt δ))) := by ring
      _ ≤ (Real.sqrt 6 / (48 * Real.sqrt (Real.sqrt (2 * Real.pi))) * (Δ / M ^ 2)) *
            (Real.sqrt (d : ℝ))⁻¹ :=
          mul_le_mul hc0 hmul (by positivity) (by positivity)
      _ = Real.sqrt 6 / (48 * Real.sqrt (Real.sqrt (2 * Real.pi))) *
            (Δ / (Real.sqrt (d : ℝ) * M ^ 2)) := by
          rw [mul_assoc, ← div_eq_mul_inv, div_div, mul_comm (M ^ 2)]
  · have hc0 : rsgfScaledConst c Δ M ≤ Real.sqrt (Δ / (c * M)) / M :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq_mul : Real.sqrt (Δ / (c * M)) * Real.sqrt δ = Real.sqrt (Δ * δ / (c * M)) := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    calc (rsgfScaledConst c Δ M / max 1 (Real.sqrt δ)) * ((d : ℝ) ^ (-(5 / 4 : ℝ)) * Real.sqrt δ)
        ≤ rsgfScaledConst c Δ M * ((d : ℝ) ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_right
            (div_le_self (rsgfScaledConst_pos hc hΔ hM).le hmax_ge1) (by positivity)
      _ ≤ (Real.sqrt (Δ / (c * M)) / M) * ((d : ℝ) ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_right hc0 (by positivity)
      _ = (Real.sqrt (Δ / (c * M)) * Real.sqrt δ) / (M * (d : ℝ) ^ (5 / 4 : ℝ)) := by
          rw [Real.rpow_neg hd_pos.le]; ring
      _ = Real.sqrt (Δ * δ / (c * M)) / (M * (d : ℝ) ^ (5 / 4 : ℝ)) := by rw [hsq_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise lower bound comparing `rsgfSublevelLowerBound` against `rsgfUniformFactor` whenever
`α x + β x (max (3 * δ) (Δ + δ)) ≤ M`. -/
theorem rsgfSublevelLowerBound_le_rsgfUniformFactor (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ M : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ) (hM : 0 < M)
    (hmod_pos : ∀ x, 0 < α x + β x δ) {x : E}
    (hxM : α x + β x (max (3 * δ) (Δ + δ)) ≤ M) :
    rsgfSublevelLowerBound (Module.finrank ℝ E) c δ Δ M ≤ rsgfUniformFactor c δ Δ α β x := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 h1
  have hd_pos : 0 < d := by linarith
  have hβ_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ max (3 * δ) (Δ + δ)) : α x + β x r ≤ M := by
    have hmono := hf.monotoneOn_beta x (mem_Ici.2 hr0) (mem_Ici.2 (hr0.trans hr)) hr
    linarith
  have hc1_le : α x + β x δ ≤ M := hβ_le hδ.le (le_trans (by linarith) (le_max_left _ _))
  have hc2_le : α x + β x (2 * δ) ≤ M :=
    hβ_le (by positivity) (le_trans (by linarith) (le_max_left _ _))
  have hc3_le : α x + β x (3 * δ) ≤ M := hβ_le (by positivity) (le_max_left _ _)
  have hcΔ_le : α x + β x (Δ + δ) ≤ M := hβ_le (by positivity) (le_max_right _ _)
  have hc1_pos : 0 < α x + β x δ := hmod_pos x
  have hc2_pos : 0 < α x + β x (2 * δ) := mod_two_pos hf hδ hmod_pos x
  have hc3_pos : 0 < α x + β x (3 * δ) := mod_three_pos hf hδ hmod_pos x
  rw [rsgfSublevelLowerBound_apply, rsgfUniformFactor_apply]
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · refine div_le_div_of_nonneg_left hΔ.le (by positivity) ?_
    have hsq : (α x + β x (3 * δ) + 1) ^ 2 ≤ (M + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  · have hσ_eq : Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) =
        4 * Real.sqrt (Real.sqrt (2 * Real.pi)) * Real.sqrt d * (α x + β x (2 * δ)) := by
      rw [estimatorSigmaSq_def,
        show 16 * Real.sqrt (2 * Real.pi) * d * (α x + β x (2 * δ)) ^ 2 =
          (4 * Real.sqrt (Real.sqrt (2 * Real.pi)) * Real.sqrt d * (α x + β x (2 * δ))) ^ 2 by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hd_pos.le]
          ring,
        Real.sqrt_sq (by positivity)]
    have hσ_pos : 0 < Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) :=
      Real.sqrt_pos.2 (estimatorSigmaSq_pos h1 hf hδ hmod_pos x)
    have hden_le : Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) * (α x + β x δ) ≤
        4 * Real.sqrt (Real.sqrt (2 * Real.pi)) * Real.sqrt d * M ^ 2 := by
      rw [hσ_eq]
      have hprod : (α x + β x (2 * δ)) * (α x + β x δ) ≤ M ^ 2 := by nlinarith
      calc 4 * Real.sqrt (Real.sqrt (2 * Real.pi)) * Real.sqrt d * (α x + β x (2 * δ)) *
            (α x + β x δ)
          = (4 * Real.sqrt (Real.sqrt (2 * Real.pi)) * Real.sqrt d) *
              ((α x + β x (2 * δ)) * (α x + β x δ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
    calc Real.sqrt 6 / (48 * Real.sqrt (Real.sqrt (2 * Real.pi))) * (Δ / (Real.sqrt d * M ^ 2))
        = Real.sqrt 6 / 12 *
            (Δ / (4 * Real.sqrt (Real.sqrt (2 * Real.pi)) * Real.sqrt d * M ^ 2)) := by ring
      _ ≤ Real.sqrt 6 / 12 *
            (Δ / (Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) *
              (α x + β x δ))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hΔ.le (by positivity) hden_le) (by positivity)
  · have hℓ_pos := localSmoothness_pos h1 hf (zero_lt_one.trans_le hc) hδ hΔ.le hmod_pos x
    have hℓ_le : localSmoothness c δ α β x Δ ≤ c * Real.sqrt d * M / δ := by
      rw [localSmoothness_def]
      have hsum : 2 * α x + β x δ + β x (Δ + δ) ≤ 2 * M := by linarith
      calc c * Real.sqrt d * (2 * α x + β x δ + β x (Δ + δ)) / (2 * δ)
          ≤ c * Real.sqrt d * (2 * M) / (2 * δ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
              (by positivity)
        _ = c * Real.sqrt d * M / δ := by field_simp [hδ.ne']
    have hpow : d ^ (5 / 4 : ℝ) = d * Real.sqrt (Real.sqrt d) := by
      calc d ^ (5 / 4 : ℝ)
          = d ^ ((1 : ℝ) + (1 / 2 : ℝ) * (1 / 2 : ℝ)) := by norm_num
        _ = d ^ (1 : ℝ) * d ^ ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := Real.rpow_add hd_pos _ _
        _ = d * Real.sqrt (Real.sqrt d) := by
            rw [Real.rpow_one, Real.rpow_mul hd_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hsq_le : Real.sqrt (Δ * δ / (c * M)) / Real.sqrt (Real.sqrt d) ≤
        Real.sqrt (Δ / localSmoothness c δ α β x Δ) := by
      rw [← Real.sqrt_div (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [show Δ * δ / (c * M) / Real.sqrt d = Δ / (c * Real.sqrt d * M / δ) by
        field_simp [hδ.ne', (by linarith : (0 : ℝ) < c).ne', hM.ne',
          (Real.sqrt_pos.2 hd_pos).ne']]
      exact div_le_div_of_nonneg_left hΔ.le hℓ_pos hℓ_le
    calc Real.sqrt (Δ * δ / (c * M)) / (M * d ^ (5 / 4 : ℝ))
        = (1 / (d * M)) * (Real.sqrt (Δ * δ / (c * M)) / Real.sqrt (Real.sqrt d)) := by
          rw [hpow]; ring
      _ ≤ (1 / (d * (α x + β x (3 * δ)))) * Real.sqrt (Δ / localSmoothness c δ α β x Δ) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_left hc3_le hd_pos.le))
            hsq_le (by positivity) (by positivity)

/-- For all `T : ℕ` and `1 ≤ finrank ℝ E`, the literal step factor `rsgfStepFactorLiteral`
dominates `rsgfStepFactor` pointwise because the extra `d` factor shrinks the local-smoothness
radius. -/
theorem rsgfStepFactor_le_rsgfStepFactorLiteral (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    rsgfStepFactor c δ Δ T α β x ≤ rsgfStepFactorLiteral c δ Δ T α β x := by
  rw [rsgfStepFactor_apply, rsgfStepFactorLiteral_apply]
  refine min_le_min_left _ (min_le_min_left _ ?_)
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set rad := Δ / ((α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ))
  set rad_lit := Δ / (d * (α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ))
  have hc3 : 0 < α x + β x (3 * δ) := mod_three_pos hf hδ hmod_pos x
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 h1
  have hrad_nn : 0 ≤ rad := by positivity
  have hrad_lit_nn : 0 ≤ rad_lit := by positivity
  have hrad_le : rad_lit ≤ rad := by
    dsimp only [rad_lit, rad]
    by_cases hT0 : T = 0
    · subst hT0; simp
    · have hT_pos : (0 : ℝ) < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
      rw [show d * (α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ) =
        d * ((α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ)) by ring]
      exact div_le_div_of_nonneg_left hΔ.le (by positivity)
        (le_mul_of_one_le_left (by positivity) hd1)
  have hℓ_pos := localSmoothness_pos h1 hf (zero_lt_one.trans_le hc) hδ hrad_lit_nn hmod_pos x
  have hℓ_le := monotoneOn_localSmoothness hf (zero_le_one.trans hc) hδ x hrad_lit_nn hrad_nn
    hrad_le
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hΔ.le hℓ_pos hℓ_le)) (by positivity)

/-- For every `1 ≤ T` and `0 < Δ`, the horizon-independent factor `rsgfUniformFactor` lower-bounds
`rsgfStepFactorLiteral` pointwise. -/
theorem rsgfUniformFactor_le_rsgfStepFactorLiteral (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ) (hT : 1 ≤ T)
    (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    rsgfUniformFactor c δ Δ α β x ≤ rsgfStepFactorLiteral c δ Δ T α β x :=
  (rsgfUniformFactor_le_rsgfStepFactor h1 hf hc hδ hΔ hT hmod_pos x).trans
    (rsgfStepFactor_le_rsgfStepFactorLiteral h1 hf hc hδ hΔ hmod_pos x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma exists_sublevel_modulus_bound {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ f_star Δ : ℝ} (hδ : 0 < δ)
    (hlev : IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f)) :
    ∃ M > 0, ∀ z : E, NonsmoothOptimization.ballSmoothedFun δ f z ≤ f_star + 2 * Δ →
      α z + β z (max (3 * δ) (Δ + δ)) ≤ M := by
  set Q : Set E := {z : E | NonsmoothOptimization.ballSmoothedFun δ f z ≤ f_star + 2 * Δ}
  have hfδ_cont : Continuous (NonsmoothOptimization.ballSmoothedFun δ f) :=
    (contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ).continuous
  have hQ_cpt : IsCompact Q :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le hfδ_cont continuous_const)
      (isLevelBounded_iff.1 hlev _)
  have hφ_cont : Continuous (fun z : E ↦ α z + β z (max (3 * δ) (Δ + δ))) :=
    hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦
      le_trans (by positivity) (le_max_left _ _))
  obtain ⟨B, hB⟩ := hQ_cpt.exists_bound_of_continuousOn hφ_cont.continuousOn
  refine ⟨max B 0 + 1, by positivity, fun z hz ↦ ?_⟩
  have hle : α z + β z (max (3 * δ) (Δ + δ)) ≤ B :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB z hz)
  linarith [le_max_left B 0]

private lemma rsgf_goldstein_stationary_of_convergence
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ : ℝ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hlev : IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f))
    (stepFactor : ℕ → E → ℝ) (stepSize : ℝ → ℕ → E → ℝ)
    (hfactor_ge : ∀ {T : ℕ}, 1 ≤ T → ∀ z, rsgfUniformFactor c δ Δ α β z ≤ stepFactor T z)
    (hstep_pos : ∀ {p : ℝ} {T : ℕ}, p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T → ∀ z, 0 < stepSize p T z)
    (hconv : ∀ {p : ℝ} {T : ℕ}, p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T →
      let fδ := ballSmoothedFun δ f; let x := rsgfIter f δ (stepSize p T) x₀
      let η_step := fun k ω ↦ stepSize p T (x k ω)
      let C_path := fun ω ↦ (∑ k ∈ Finset.range T, stepFactor T (x k ω)) / T
      1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        (∑ k ∈ Finset.range T, η_step k ω * ‖gradient fδ (x k ω)‖ ^ 2) /
          (∑ k ∈ Finset.range T, η_step k ω) ≤
          2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_path ω * Real.sqrt (T : ℝ))}) :
    ∃ M > 0, let C_Q := rsgfSublevelLowerBound (Module.finrank ℝ E) c δ Δ M; 0 < C_Q ∧
      (∀ z : E, ballSmoothedFun δ f z ≤ f_star + 2 * Δ → C_Q ≤ rsgfUniformFactor c δ Δ α β z) ∧
      ∀ {ε p : ℝ} {T : ℕ}, 0 < ε → p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T →
        2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_Q * Real.sqrt (T : ℝ)) ≤ ε ^ 2 →
        let x := rsgfIter f δ (stepSize p T) x₀
        let fδ := ballSmoothedFun δ f
        1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
          ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
            ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)} := by
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  obtain ⟨M, hM_pos, hM⟩ := exists_sublevel_modulus_bound hf hδ hlev
  set C_Q := rsgfSublevelLowerBound (Module.finrank ℝ E) c δ Δ M
  have hCQ_pos : 0 < C_Q :=
    rsgfSublevelLowerBound_pos h1 (zero_lt_one.trans_le hc) hδ hΔ_pos hM_pos
  have hCQ_le (z : E) (hz : NonsmoothOptimization.ballSmoothedFun δ f z ≤ f_star + 2 * Δ) :
      C_Q ≤ rsgfUniformFactor c δ Δ α β z :=
    rsgfSublevelLowerBound_le_rsgfUniformFactor h1 hf hc hδ hΔ_pos hM_pos hmod_pos (hM z hz)
  refine ⟨M, hM_pos, hCQ_pos, hCQ_le, fun {ε p T} hε hp hT hthresh ↦ ?_⟩
  dsimp only
  have hmain := hconv hp hT
  refine hmain.trans (measureReal_mono fun ω ⟨hsub, havg⟩ ↦ ⟨hsub, ?_⟩)
  set x := rsgfIter f δ (stepSize p T) x₀
  set fδ := NonsmoothOptimization.ballSmoothedFun δ f
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hCpath_ge : C_Q ≤ (∑ k ∈ Finset.range T, stepFactor T (x k ω)) / (T : ℝ) := by
    rw [le_div_iff₀ hT_pos]
    calc C_Q * (T : ℝ) = ∑ _k ∈ Finset.range T, C_Q := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ Finset.range T, stepFactor T (x k ω) :=
          Finset.sum_le_sum fun k hk ↦
            (hCQ_le (x k ω) (by linarith [hsub k (Finset.mem_range.1 hk)])).trans
              (hfactor_ge hT (x k ω))
  have havg_le_eps : (∑ k ∈ Finset.range T, stepSize p T (x k ω) *
        ‖gradient fδ (x k ω)‖ ^ 2) /
      (∑ k ∈ Finset.range T, stepSize p T (x k ω)) ≤ ε ^ 2 := by
    have hlog_pos : 0 < Real.log (2 * (T : ℝ) / p) := by linarith [half_lt_log_two_mul_div hp hT]
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
    exact havg.trans <| (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hCpath_ge hsqrt_pos.le)).trans hthresh
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.range T)
    (fun j ↦ ‖gradient fδ (x j ω)‖) (Finset.nonempty_range_iff.2 (by omega))
  have hη_pos (j : ℕ) : 0 < stepSize p T (x j ω) := hstep_pos hp hT (x j ω)
  have hη_sum_pos : 0 < ∑ j ∈ Finset.range T, stepSize p T (x j ω) :=
    Finset.sum_pos (fun j _ ↦ hη_pos j) (Finset.nonempty_range_iff.2 (by omega))
  have hmin_sq : ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 := by
    have hsum_le : (∑ j ∈ Finset.range T, stepSize p T (x j ω)) * ‖gradient fδ (x k ω)‖ ^ 2 ≤
        ∑ j ∈ Finset.range T, stepSize p T (x j ω) * ‖gradient fδ (x j ω)‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hk_min j hj) 2) (hη_pos j).le
    exact ((le_div_iff₀ hη_sum_pos).2 (by linarith)).trans havg_le_eps
  have hmin_le : ‖gradient fδ (x k ω)‖ ≤ ε := by nlinarith [norm_nonneg (gradient fδ (x k ω))]
  exact ⟨k, Finset.mem_range.1 hk_mem, fun j hj ↦ hk_min j (Finset.mem_range.2 hj), hmin_sq,
    isApproxGoldsteinStationary_of_norm_gradient_ballSmoothedFun_le hf hδ hmin_le⟩

private lemma rsgf_sample_complexity_of_threshold
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    {c δ f_star Δ : ℝ} {x₀ : E} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (stepSize : ℝ → ℕ → E → ℝ)
    (hthresh : ∃ M > 0,
      let C_Q := rsgfSublevelLowerBound (Module.finrank ℝ E) c δ Δ M; 0 < C_Q ∧
      (∀ z : E, ballSmoothedFun δ f z ≤ f_star + 2 * Δ → C_Q ≤ rsgfUniformFactor c δ Δ α β z) ∧
      ∀ {ε p : ℝ} {T : ℕ}, 0 < ε → p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T →
        2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_Q * Real.sqrt (T : ℝ)) ≤ ε ^ 2 →
        let x := rsgfIter f δ (stepSize p T) x₀
        let fδ := ballSmoothedFun δ f
        1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
          ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
            ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)}) :
    ∃ C_poly > 0, ∀ {ε p : ℝ} {T : ℕ}, 0 < ε → p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T →
      C_poly * (Module.finrank ℝ E : ℝ) ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 *
          (Real.log (2 * (T : ℝ) / p)) ^ 2 ≤ (T : ℝ) →
      let x := rsgfIter f δ (stepSize p T) x₀
      let fδ := ballSmoothedFun δ f
      1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
          ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)} := by
  obtain ⟨M, hM_pos, _, _, hmain⟩ := hthresh
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 (by omega)
  set c₀ := rsgfScaledConst c Δ M / max 1 (Real.sqrt δ)
  have hc₀_pos : 0 < c₀ :=
    div_pos (rsgfScaledConst_pos (zero_lt_one.trans_le hc) hΔ_pos hM_pos)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨(2 * Δ / c₀) ^ 2, by positivity, fun {ε p T} hε hp hT hT_bound ↦ ?_⟩
  apply hmain hε hp hT
  have hlog_pos : 0 < Real.log (2 * (T : ℝ) / p) := by linarith [half_lt_log_two_mul_div hp hT]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hC_ge := rsgfScaledConst_le_rsgfSublevelLowerBound h1 (zero_lt_one.trans_le hc) hδ hΔ_pos
    hM_pos
  have hpow_sq : (d ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) ^ 2 = (d ^ (5 / 2 : ℝ) * δ⁻¹)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt hδ.le, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
      mul_inv, inv_inv, show (-(5 / 4 : ℝ)) * (2 : ℕ) = -(5 / 2 : ℝ) by norm_num,
      Real.rpow_neg hd_pos.le]
  have hden_sq : (c₀ * (d ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) * Real.sqrt (T : ℝ)) ^ 2 =
      c₀ ^ 2 * (d ^ (5 / 2 : ℝ) * δ⁻¹)⁻¹ * (T : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hT_pos.le, hpow_sq]
  have hsq_le : (2 * Δ * Real.log (2 * (T : ℝ) / p) /
      (c₀ * (d ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) * Real.sqrt (T : ℝ))) ^ 2 ≤ (ε ^ 2) ^ 2 := by
    rw [div_pow, hden_sq, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hT_bound
      (by positivity : 0 ≤ c₀ ^ 2 * (d ^ (5 / 2 : ℝ) * δ⁻¹)⁻¹ * (ε ^ 2) ^ 2)
    have hlhs : c₀ ^ 2 * (d ^ (5 / 2 : ℝ) * δ⁻¹)⁻¹ * (ε ^ 2) ^ 2 *
        ((2 * Δ / c₀) ^ 2 * d ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 *
          Real.log (2 * (T : ℝ) / p) ^ 2) =
        (2 * Δ * Real.log (2 * (T : ℝ) / p)) ^ 2 := by
      field_simp [hc₀_pos.ne', (Real.rpow_pos_of_pos hd_pos _).ne', hδ.ne', hε.ne']
    linarith
  have hbound : 2 * Δ * Real.log (2 * (T : ℝ) / p) /
      (c₀ * (d ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) * Real.sqrt (T : ℝ)) ≤ ε ^ 2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hC_ge hsqrtT_pos.le)).trans hbound

/-- **Sublevel Threshold & Approximate Goldstein Stationarity (`thm:result_sgd`)**: Under
`IsLevelBounded (ballSmoothedFun δ f)`, there exists an explicit sublevel modulus bound `M > 0`
yielding a horizon-independent step-factor lower bound `C_Q = rsgfSublevelLowerBound d c δ Δ M > 0`
such that for any `ε > 0`, `p ∈ (0, 1)`, and `T ≥ 1` meeting
`2 * Δ * log(2 T / p) / (C_Q * √T) ≤ ε ^ 2`, with probability at least `1 - p`, all `T` iterates
stay in the `2 Δ`-sublevel set and the empirical minimum-gradient iterate achieves
`‖∇ f_δ(x_k)‖ ^ 2 ≤ ε ^ 2` and `(δ, ε)`-approximate Goldstein stationarity. -/
theorem rsgf_goldstein_stationary_of_threshold
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ : ℝ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ NonsmoothOptimization.ballSmoothedFun δ f z)
    (hΔ_init : NonsmoothOptimization.ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hlev : IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f)) :
    ∃ M > 0, let C_Q := rsgfSublevelLowerBound (Module.finrank ℝ E) c δ Δ M; 0 < C_Q ∧
      (∀ z : E, ballSmoothedFun δ f z ≤ f_star + 2 * Δ → C_Q ≤ rsgfUniformFactor c δ Δ α β z) ∧
      ∀ {ε p : ℝ} {T : ℕ}, 0 < ε → p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T →
        2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_Q * Real.sqrt (T : ℝ)) ≤ ε ^ 2 →
        let x := rsgfIter f δ (rsgfStepSize c δ Δ p T α β) x₀
        let fδ := ballSmoothedFun δ f
        1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
          ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
            ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)} :=
  rsgf_goldstein_stationary_of_convergence h1 hf hmod_pos hc hδ hΔ_pos hlev
    (fun T z ↦ rsgfStepFactor c δ Δ T α β z) (fun p T z ↦ rsgfStepSize c δ Δ p T α β z)
    (fun hT z ↦ rsgfUniformFactor_le_rsgfStepFactor h1 hf hc hδ hΔ_pos hT hmod_pos z)
    (fun hp hT z ↦ rsgfStepSize_pos h1 hf hc hδ hΔ_pos hp hT hmod_pos z)
    (fun hp hT ↦
      rsgf_high_prob_convergence h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init hp hT)

/-- **Literal-Schedule Sublevel Threshold & Approximate Goldstein Stationarity (`thm:result_sgd`)**:
Counterpart of `rsgf_goldstein_stationary_of_threshold` for the literal displayed step-size
schedule `rsgfStepSizeLiteral` across all dimensions `1 ≤ finrank ℝ E`. -/
theorem rsgf_literal_goldstein_stationary_of_threshold
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ : ℝ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ NonsmoothOptimization.ballSmoothedFun δ f z)
    (hΔ_init : NonsmoothOptimization.ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hlev : IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f)) :
    ∃ M > 0, let C_Q := rsgfSublevelLowerBound (Module.finrank ℝ E) c δ Δ M; 0 < C_Q ∧
      (∀ z : E, ballSmoothedFun δ f z ≤ f_star + 2 * Δ → C_Q ≤ rsgfUniformFactor c δ Δ α β z) ∧
      ∀ {ε p : ℝ} {T : ℕ}, 0 < ε → p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T →
        2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_Q * Real.sqrt (T : ℝ)) ≤ ε ^ 2 →
        let x := rsgfIter f δ (rsgfStepSizeLiteral c δ Δ p T α β) x₀
        let fδ := ballSmoothedFun δ f
        1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
          ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
            ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)} :=
  rsgf_goldstein_stationary_of_convergence h1 hf hmod_pos hc hδ hΔ_pos hlev
    (fun T z ↦ rsgfStepFactorLiteral c δ Δ T α β z)
    (fun p T z ↦ rsgfStepSizeLiteral c δ Δ p T α β z)
    (fun hT z ↦ rsgfUniformFactor_le_rsgfStepFactorLiteral h1 hf hc hδ hΔ_pos hT hmod_pos z)
    (fun hp hT z ↦ rsgfStepSizeLiteral_pos h1 hf hc hδ hΔ_pos hp hT hmod_pos z)
    (fun hp hT ↦
      rsgf_high_prob_convergence_literal h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init hp hT)

/-- **Sample Complexity `Õ(d^{5/2} δ^{-1} ε^{-4})` for `(δ, ε)`-Goldstein Stationarity
(`thm:result_sgd`)**: Under `IsLevelBounded (ballSmoothedFun δ f)`, there exists an explicit
sublevel constant `C_poly > 0` (independent of `(d, δ, ε, p, T)` for `δ ≤ 1`) such that whenever
`T ≥ C_poly * d^{5/2} * δ^{-1} * ε^{-4} * (log (2 T / p))^2` (which requires `2 * T` function
evaluations), with probability at least `1 - p` all iterates stay in the `2 Δ`-sublevel set and
the minimum-gradient iterate is `(δ, ε)`-approximate Goldstein stationary. -/
theorem rsgf_goldstein_stationary_sample_complexity
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ : ℝ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ NonsmoothOptimization.ballSmoothedFun δ f z)
    (hΔ_init : NonsmoothOptimization.ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hlev : IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f)) :
    ∃ C_poly > 0, ∀ {ε p : ℝ} {T : ℕ}, 0 < ε → p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T →
      C_poly * (Module.finrank ℝ E : ℝ) ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 *
          (Real.log (2 * (T : ℝ) / p)) ^ 2 ≤ (T : ℝ) →
      let x := rsgfIter f δ (rsgfStepSize c δ Δ p T α β) x₀
      let fδ := ballSmoothedFun δ f
      1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
          ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)} :=
  rsgf_sample_complexity_of_threshold h1 hc hδ hΔ_pos (fun p T ↦ rsgfStepSize c δ Δ p T α β)
    (rsgf_goldstein_stationary_of_threshold h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init hlev)

/-- **Literal-Schedule Sample Complexity `Õ(d^{5/2} δ^{-1} ε^{-4})` (`thm:result_sgd`)**: For
all dimensions `1 ≤ finrank ℝ E`, the literal displayed step-size schedule `rsgfStepSizeLiteral`
achieves the same `Õ(d^{5/2} δ^{-1} ε^{-4})` sample complexity for `(δ, ε)`-approximate Goldstein
stationarity. -/
theorem rsgf_literal_goldstein_stationary_sample_complexity
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ : ℝ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ NonsmoothOptimization.ballSmoothedFun δ f z)
    (hΔ_init : NonsmoothOptimization.ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hlev : IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f)) :
    ∃ C_poly > 0, ∀ {ε p : ℝ} {T : ℕ}, 0 < ε → p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T →
      C_poly * (Module.finrank ℝ E : ℝ) ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 *
          (Real.log (2 * (T : ℝ) / p)) ^ 2 ≤ (T : ℝ) →
      let x := rsgfIter f δ (rsgfStepSizeLiteral c δ Δ p T α β) x₀
      let fδ := ballSmoothedFun δ f
      1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
          ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)} :=
  rsgf_sample_complexity_of_threshold h1 hc hδ hΔ_pos
    (fun p T ↦ rsgfStepSizeLiteral c δ Δ p T α β)
    (rsgf_literal_goldstein_stationary_of_threshold h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init
      hlev)

/-- Explicit `Õ(d^{5/2} δ^{-1} ε^{-4})` horizon threshold `T₀` achieving squared-gradient
accuracy `ε ^ 2`. -/
theorem exists_rsgf_complexity_horizon {Δ C_Q p ε : ℝ} (hΔ : 0 < Δ) (hCQ : 0 < C_Q)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    let K := 2 * Δ / (C_Q * ε ^ 2)
    let L_K := Real.log (2 / p) + 2 * max 0 (Real.log (4 * K))
    let T₀ := max 1 (Nat.ceil ((2 * K * L_K) ^ 2))
    1 ≤ T₀ ∧ ∀ ⦃T : ℕ⦄, T₀ ≤ T →
      2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_Q * Real.sqrt (T : ℝ)) ≤ ε ^ 2 := by
  dsimp only; set K := 2 * Δ / (C_Q * ε ^ 2); have hK_pos : 0 < K := by dsimp [K]; positivity
  set L_K := Real.log (2 / p) + 2 * max 0 (Real.log (4 * K))
  have hLK_pos : 0 < L_K := by
    have h1lt : 1 < 2 / p := (one_lt_div hp.1).2 (by linarith [hp.2])
    dsimp [L_K]; linarith [Real.log_pos h1lt, le_max_left (0 : ℝ) (Real.log (4 * K))]
  refine ⟨le_max_left 1 _, fun {T} hTT₀ ↦ ?_⟩
  have hT1 : 1 ≤ T := (le_max_left 1 _).trans hTT₀
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  set x := Real.sqrt T; have hx_pos : 0 < x := Real.sqrt_pos.2 hT_pos
  have hx_ge : 2 * K * L_K ≤ x := (Real.sqrt_sq (by positivity)).symm.trans_le <|
    Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right 1 _).trans hTT₀)))
  have h4K_pos : 0 < 4 * K := mul_pos (by norm_num) hK_pos
  have hu_pos : 0 < x / (4 * K) := div_pos hx_pos h4K_pos
  have hdecomp : 2 * (T : ℝ) / p = (2 / p) * ((4 * K) ^ 2 * (x / (4 * K)) ^ 2) := by
    dsimp [x]; field_simp [hp.1.ne', hK_pos.ne']; rw [Real.sq_sqrt hT_pos.le]
  have hlog_eq : Real.log (2 * (T : ℝ) / p) =
      Real.log (2 / p) + 2 * Real.log (4 * K) + 2 * Real.log (x / (4 * K)) := by
    rw [hdecomp, Real.log_mul (div_pos two_pos hp.1).ne'
        (mul_ne_zero (pow_ne_zero 2 h4K_pos.ne') (pow_ne_zero 2 hu_pos.ne')),
      Real.log_mul (pow_ne_zero 2 h4K_pos.ne') (pow_ne_zero 2 hu_pos.ne'),
      Real.log_pow, Real.log_pow]; ring
  have hlog_u : Real.log (x / (4 * K)) ≤ x / (4 * K) :=
    (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have h2u : 2 * (x / (4 * K)) = x / (2 * K) := by ring
  have hlog_le : Real.log (2 * (T : ℝ) / p) ≤ L_K + x / (2 * K) := by
    rw [hlog_eq]; dsimp [L_K]; linarith [le_max_right (0 : ℝ) (Real.log (4 * K))]
  have hK_log : K * Real.log (2 * (T : ℝ) / p) ≤ x := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hK_pos.le
    have hsimp : K * (L_K + x / (2 * K)) = K * L_K + x / 2 := by field_simp [hK_pos.ne']
    linarith
  rw [div_le_iff₀ (by positivity), show 2 * Δ * Real.log (2 * (T : ℝ) / p) =
    (C_Q * ε ^ 2) * (K * Real.log (2 * (T : ℝ) / p)) by dsimp [K]; field_simp [hCQ.ne', hε.ne']]
  exact (mul_le_mul_of_nonneg_left hK_log (by positivity)).trans_eq (by dsimp [x]; ring)

private lemma rsgf_exists_horizon_of_threshold
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    {c δ f_star Δ : ℝ} {x₀ : E} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (stepSize : ℝ → ℕ → E → ℝ)
    (hthresh : ∃ M > 0,
      let C_Q := rsgfSublevelLowerBound (Module.finrank ℝ E) c δ Δ M; 0 < C_Q ∧
      (∀ z : E, ballSmoothedFun δ f z ≤ f_star + 2 * Δ → C_Q ≤ rsgfUniformFactor c δ Δ α β z) ∧
      ∀ {ε p : ℝ} {T : ℕ}, 0 < ε → p ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ T →
        2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_Q * Real.sqrt (T : ℝ)) ≤ ε ^ 2 →
        let x := rsgfIter f δ (stepSize p T) x₀
        let fδ := ballSmoothedFun δ f
        1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
          ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
            ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)}) :
    let d : ℝ := Module.finrank ℝ E; let s := max 1 (Real.sqrt δ)
    ∃ C_comp > 0, ∀ {ε p : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 → p ∈ Set.Ioo (0 : ℝ) 1 → ∃ T, 1 ≤ T ∧
      ((2 * T : ℕ) : ℝ) ≤ C_comp * s ^ 2 * d ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 * (1 +
        Real.log (2 / p) + max 0 (Real.log (s * d ^ (5 / 4 : ℝ) * (Real.sqrt δ)⁻¹ * ε⁻¹))) ^ 2 ∧
      let x := rsgfIter f δ (stepSize p T) x₀
      let fδ := ballSmoothedFun δ f
      1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
          ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)} := by
  dsimp only
  obtain ⟨M, hM_pos, hCQ_pos, _, hmain⟩ := hthresh
  set C_Q := rsgfSublevelLowerBound (Module.finrank ℝ E) c δ Δ M
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set c₀ : ℝ := rsgfScaledConst c Δ M
  have hc₀_pos : 0 < c₀ := rsgfScaledConst_pos (zero_lt_one.trans_le hc) hΔ_pos hM_pos
  set C_L : ℝ := 4 + 2 * max 0 (Real.log (8 * Δ / c₀))
  set C_T : ℝ := (4 * Δ / c₀) * C_L
  set C_comp : ℝ := 2 * (C_T ^ 2 + 1)
  refine ⟨C_comp, by dsimp [C_comp]; positivity, fun {ε p} hε hp ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1; have hε_le1 : ε ≤ 1 := hε.2
  set K := 2 * Δ / (C_Q * ε ^ 2)
  set L_K := Real.log (2 / p) + 2 * max 0 (Real.log (4 * K))
  set T : ℕ := max 1 (Nat.ceil ((2 * K * L_K) ^ 2))
  obtain ⟨hT1, hT_eps⟩ := exists_rsgf_complexity_horizon hΔ_pos hCQ_pos hp hε_pos
  set s_δ : ℝ := max 1 (Real.sqrt δ)
  set V : ℝ := s_δ * d ^ (5 / 4 : ℝ) * (Real.sqrt δ)⁻¹ * ε⁻¹
  set U : ℝ := V * ε⁻¹
  set Λ : ℝ := 1 + Real.log (2 / p) + max 0 (Real.log V)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 h1; have hd_pos : 0 < d := by linarith
  have hsqrt_δ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsδ_ge1 : (1 : ℝ) ≤ s_δ := le_max_left _ _
  have hsδ_ratio : 1 ≤ s_δ * (Real.sqrt δ)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hsqrt_δ_pos]; exact le_max_right _ _
  have hd_54 : 1 ≤ d ^ (5 / 4 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
  have hε_inv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).2 hε_le1
  have hV_ge_ε : ε⁻¹ ≤ V := by
    have h12 : 1 ≤ s_δ * (Real.sqrt δ)⁻¹ * d ^ (5 / 4 : ℝ) := (one_mul (1 : ℝ)).symm.trans_le
      (mul_le_mul hsδ_ratio hd_54 zero_le_one (by positivity))
    rw [show V = s_δ * (Real.sqrt δ)⁻¹ * d ^ (5 / 4 : ℝ) * ε⁻¹ by dsimp [V]; ring]
    exact le_mul_of_one_le_left (by positivity) h12
  have hV_ge1 : 1 ≤ V := hε_inv1.trans hV_ge_ε
  have hU_le_V2 : U ≤ V ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hV_ge_ε (by positivity)
  have hU_ge1 : 1 ≤ U := (one_mul (1 : ℝ)).symm.trans_le
    (mul_le_mul hV_ge1 hε_inv1 zero_le_one (by positivity))
  have hlog2p_pos : 0 < Real.log (2 / p) := Real.log_pos ((one_lt_div hp.1).2 (by linarith [hp.2]))
  have hΛ_ge1 : 1 ≤ Λ := by dsimp [Λ]; linarith [le_max_left (0 : ℝ) (Real.log V)]
  have hCQ_lb :=
    rsgfScaledConst_le_rsgfSublevelLowerBound h1 (zero_lt_one.trans_le hc) hδ hΔ_pos hM_pos
  have hK_eq_prod : (c₀ / s_δ) * (d ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) * U = c₀ * ε⁻¹ ^ 2 := by
    have hd_mul : d ^ (-(5 / 4 : ℝ)) * d ^ (5 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hd_pos]; norm_num
    calc (c₀ / s_δ) * (d ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) * U
        = c₀ * (s_δ⁻¹ * s_δ) * (d ^ (-(5 / 4 : ℝ)) * d ^ (5 / 4 : ℝ)) *
            (Real.sqrt δ * (Real.sqrt δ)⁻¹) * ε⁻¹ ^ 2 := by dsimp [U, V]; ring
      _ = c₀ * ε⁻¹ ^ 2 := by
          rw [inv_mul_cancel₀ (by linarith), hd_mul, mul_inv_cancel₀ hsqrt_δ_pos.ne']; ring
  have hK_le : K ≤ (2 * Δ / c₀) * U := by
    dsimp [K]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hCQ_lb (sq_nonneg ε))).trans_eq ?_
    rw [div_eq_iff (by positivity)]
    calc 2 * Δ = (2 * Δ / c₀) * (c₀ * ε⁻¹ ^ 2 * ε ^ 2) := by field_simp [hc₀_pos.ne', hε_pos.ne']
      _ = (2 * Δ / c₀) * U * ((c₀ / s_δ) * (d ^ (-(5 / 4 : ℝ)) * Real.sqrt δ) * ε ^ 2) := by
          rw [← hK_eq_prod]; ring
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hlog4K_le :
      max 0 (Real.log (4 * K)) ≤ max 0 (Real.log (8 * Δ / c₀)) + 2 * max 0 (Real.log V) := by
    have h4K : 4 * K ≤ (8 * Δ / c₀) * V ^ 2 := by
      have hKU := mul_le_mul_of_nonneg_left (hK_le.trans (mul_le_mul_of_nonneg_left hU_le_V2
        (by positivity))) (by norm_num : (0 : ℝ) ≤ 4)
      exact hKU.trans_eq (by ring)
    have hlog_mono : Real.log (4 * K) ≤ Real.log (8 * Δ / c₀) + 2 * Real.log V := by
      calc Real.log (4 * K) ≤ Real.log ((8 * Δ / c₀) * V ^ 2) := Real.log_le_log (by positivity) h4K
        _ = Real.log (8 * Δ / c₀) + Real.log (V ^ 2) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (8 * Δ / c₀) + 2 * Real.log V := by rw [Real.log_pow]; norm_num
    exact max_le (by positivity)
      (hlog_mono.trans (add_le_add (le_max_right 0 _)
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) zero_le_two)))
  have hLK_le : L_K ≤ C_L * Λ := by
    have h2' := le_mul_of_one_le_right
      (mul_nonneg zero_le_two (le_max_left 0 (Real.log (8 * Δ / c₀)))) hΛ_ge1
    dsimp [L_K, C_L, Λ] at h2' ⊢; linarith [hlog2p_pos, le_max_left (0 : ℝ) (Real.log V)]
  have hLK_nn : 0 ≤ L_K := by dsimp [L_K]; positivity
  have h2KL_le : 2 * K * L_K ≤ C_T * U * Λ :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hK_le zero_le_two) hLK_le hLK_nn
      (by positivity)).trans_eq (by dsimp [C_T]; ring)
  have hT_le : (T : ℝ) ≤ (C_T ^ 2 + 1) * U ^ 2 * Λ ^ 2 := by
    have hT_ceil : (T : ℝ) ≤ (2 * K * L_K) ^ 2 + 1 := by
      dsimp [T]; push_cast
      exact max_le (le_add_of_nonneg_left (sq_nonneg _)) (Nat.ceil_lt_add_one (sq_nonneg _)).le
    have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hK_pos.le) hLK_nn) h2KL_le 2
    have h1_le : 1 ≤ U ^ 2 * Λ ^ 2 := (one_mul (1 : ℝ)).symm.trans_le
      (mul_le_mul (one_le_pow₀ (n := 2) hU_ge1) (one_le_pow₀ (n := 2) hΛ_ge1) zero_le_one
        (by positivity))
    exact (hT_ceil.trans (add_le_add hsq h1_le)).trans_eq (by ring)
  have hU2_eq : U ^ 2 = s_δ ^ 2 * d ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 := by
    have hd_sq : (d ^ (5 / 4 : ℝ)) ^ 2 = d ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    have hδ_inv : ((Real.sqrt δ)⁻¹) ^ 2 = δ⁻¹ := by rw [inv_pow, Real.sq_sqrt hδ.le]
    dsimp [U, V]; rw [mul_pow, mul_pow, mul_pow, mul_pow, hd_sq, hδ_inv]; ring
  have h2T_le : ((2 * T : ℕ) : ℝ) ≤
      C_comp * s_δ ^ 2 * d ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 * Λ ^ 2 := by
    calc ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) := by push_cast; ring
      _ ≤ 2 * ((C_T ^ 2 + 1) * U ^ 2 * Λ ^ 2) := mul_le_mul_of_nonneg_left hT_le zero_le_two
      _ = C_comp * s_δ ^ 2 * d ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 * Λ ^ 2 := by
          rw [hU2_eq]; dsimp [C_comp]; ring
  exact ⟨T, hT1, h2T_le, hmain hε_pos hp hT1 (hT_eps le_rfl)⟩

/-- **Combined Horizon & Sample Complexity `Õ(d^{5/2} δ^{-1} ε^{-4})` (`thm:result_sgd`)**:
under `IsLevelBounded (ballSmoothedFun δ f)`, there exists an `(ε, p)`-independent sublevel
constant `C_comp > 0` such that for all `ε ∈ (0, 1]` and `p ∈ (0, 1)`, there exists an explicit
horizon `T ≥ 1` with `2 * T ≤ C_comp * (max 1 √δ)² * d^{5/2} * δ⁻¹ * ε⁻⁴ * log_factor²`
function evaluations achieving `(δ, ε)`-approximate Goldstein stationarity with probability at
least `1 - p` (where `max 1 √δ = 1` for `δ ≤ 1`). -/
theorem rsgf_exists_horizon_sample_complexity
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ : ℝ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ NonsmoothOptimization.ballSmoothedFun δ f z)
    (hΔ_init : NonsmoothOptimization.ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hlev : IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f)) :
    let d : ℝ := Module.finrank ℝ E; let s := max 1 (Real.sqrt δ)
    ∃ C_comp > 0, ∀ {ε p : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 → p ∈ Set.Ioo (0 : ℝ) 1 → ∃ T, 1 ≤ T ∧
      ((2 * T : ℕ) : ℝ) ≤ C_comp * s ^ 2 * d ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 * (1 +
        Real.log (2 / p) + max 0 (Real.log (s * d ^ (5 / 4 : ℝ) * (Real.sqrt δ)⁻¹ * ε⁻¹))) ^ 2 ∧
      let x := rsgfIter f δ (rsgfStepSize c δ Δ p T α β) x₀
      let fδ := ballSmoothedFun δ f
      1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
          ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)} :=
  rsgf_exists_horizon_of_threshold h1 hc hδ hΔ_pos (fun p T ↦ rsgfStepSize c δ Δ p T α β)
    (rsgf_goldstein_stationary_of_threshold h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init hlev)

/-- **Literal-Schedule Combined Horizon & Sample Complexity `Õ(d^{5/2} δ^{-1} ε^{-4})`
(`thm:result_sgd`)**: For all dimensions `1 ≤ finrank ℝ E`, the literal displayed step-size
schedule `rsgfStepSizeLiteral` admits an `(ε, p)`-independent sublevel constant `C_comp > 0` and
explicit horizon `T ≥ 1` with `2 * T ≤ C_comp * (max 1 √δ)² * d^{5/2} * δ⁻¹ * ε⁻⁴ * log_factor²`
function evaluations achieving `(δ, ε)`-approximate Goldstein stationarity with probability at
least `1 - p`. -/
theorem rsgf_literal_exists_horizon_sample_complexity
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {c δ f_star Δ : ℝ} {x₀ : E}
    (hmod_pos : ∀ x, 0 < α x + β x δ) (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ_pos : 0 < Δ)
    (hf_low : ∀ z, f_star ≤ NonsmoothOptimization.ballSmoothedFun δ f z)
    (hΔ_init : NonsmoothOptimization.ballSmoothedFun δ f x₀ - f_star ≤ Δ)
    (hlev : IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f)) :
    let d : ℝ := Module.finrank ℝ E; let s := max 1 (Real.sqrt δ)
    ∃ C_comp > 0, ∀ {ε p : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 → p ∈ Set.Ioo (0 : ℝ) 1 → ∃ T, 1 ≤ T ∧
      ((2 * T : ℕ) : ℝ) ≤ C_comp * s ^ 2 * d ^ (5 / 2 : ℝ) * δ⁻¹ * ε⁻¹ ^ 4 * (1 +
        Real.log (2 / p) + max 0 (Real.log (s * d ^ (5 / 4 : ℝ) * (Real.sqrt δ)⁻¹ * ε⁻¹))) ^ 2 ∧
      let x := rsgfIter f δ (rsgfStepSizeLiteral c δ Δ p T α β) x₀
      let fδ := ballSmoothedFun δ f
      1 - p ≤ (sphereStreamMeasure E).real {ω | (∀ k < T, fδ (x k ω) - f_star ≤ 2 * Δ) ∧
        ∃ k < T, (∀ j < T, ‖gradient fδ (x k ω)‖ ≤ ‖gradient fδ (x j ω)‖) ∧
          ‖gradient fδ (x k ω)‖ ^ 2 ≤ ε ^ 2 ∧ IsApproxGoldsteinStationary f δ ε (x k ω)} :=
  rsgf_exists_horizon_of_threshold h1 hc hδ hΔ_pos
    (fun p T ↦ rsgfStepSizeLiteral c δ Δ p T α β)
    (rsgf_literal_goldstein_stationary_of_threshold h1 hf hmod_pos hc hδ hΔ_pos hf_low hΔ_init
      hlev)

end SampleComplexity

end Papers.arxiv_2508_13496

end
