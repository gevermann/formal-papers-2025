module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15296.Verification
public import Papers.arxiv_2512_15296.SupercriticalSolution
public import Papers.arxiv_2512_15296.SubcriticalHJB
public import Papers.arxiv_2512_15296.ThresholdSDE
public import PaperLib.Probability.FunctionalLimit.Donsker

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit Subcritical Value Function, Optimal Threshold Policy, and Non-Vacuity Witnesses

This module completes Section 3 of Claudia Ceci and Luca Semerari,
*"Explicit Solution to a government debt reduction problem: a stochastic control approach"*
(`arXiv:2512.15296v1`, CC BY 4.0):

1. **Proposition 3.6 (`subcritical_valueFunction_eq`, `subcritical_valueFunction_eq_of_bounded`)**:
   In the subcritical regime `0 < α < 1`, `m ≥ 2`, `k > 0`, `C > 0`, and `λ > λ_m`, combining
   HJB optimality (`SubcriticalHJB`), strong existence of the threshold feedback policy
   (`ThresholdSDE`), and the verification theorem (`Verification`) proves that the value function
   coincides with `subcriticalValue` on `(0, ∞)` and is attained by the admissible threshold
   feedback strategy `u^*_t = -U₁` for `X_t^{u^*, x} ≤ b` and `u^*_t = U₂` for `X_t^{u^*, x} > b`.
2. **Remark 3.7 (`subcritical_valueFunction_eq_zero_cost`,
   `subcritical_valueFunction_eq_zero_cost_of_bounded`)**:
   At zero intervention cost `k = 0`, the switching threshold collapses to `b = 0`, the value
   function equals `C ζ₂ x^m`, and the constant maximum surplus policy `u^*_t ≡ U₂` is optimal.
3. **Non-vacuity witnesses (`subcritical_nonvacuity_witness`, `supercritical_nonvacuity_witness`)**:
   Explicit instantiations on canonical Wiener space `Ω = ℕ → C([0, 1], ℝ)` using the paper's
   Table 1 baseline parametrization (`r = 0.1, g₀ = 0.02, σ = 0.25, U₁ = U₂ = 1, α = 0.5, λ = 8,
   m = 2, C = 1, k = 0.1`) and a supercritical parametrization (`α = 2`), verifying that all
   standing hypotheses of Propositions 3.3 and 3.6 are simultaneously satisfied.

## Main declarations

* `Papers.arxiv_2512_15296.subcritical_valueFunction_eq_of_bounded`
* `Papers.arxiv_2512_15296.subcritical_valueFunction_eq`
* `Papers.arxiv_2512_15296.subcritical_valueFunction_eq_zero_cost_of_bounded`
* `Papers.arxiv_2512_15296.subcritical_valueFunction_eq_zero_cost`
* `Papers.arxiv_2512_15296.subcritical_nonvacuity_witness`
* `Papers.arxiv_2512_15296.supercritical_nonvacuity_witness`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Proposition 3.6 (`\label{propvfun}`, Eqs. `\eqref{vf2}`–`\eqref{b}`, lines 724–775):
    `subcritical_valueFunction_eq`, `subcritical_valueFunction_eq_of_bounded`.
  * Remark 3.7 (lines 1219–1221): `subcritical_valueFunction_eq_zero_cost`,
    `subcritical_valueFunction_eq_zero_cost_of_bounded`.
  * Section 4, Table 1 (`\label{tab:baseline_params}`, lines 1231–1250):
    `subcritical_nonvacuity_witness`.

## Formalization notes

* Proposition 2.6(iv) is not used in `subcritical_valueFunction_eq`: switch
  monotonicity `y ↦ y V'(y)` is proved directly from the closed-form branches in
  `SubcriticalHJB.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2512_15296

private lemma linearGdpGrowth_isBoundedGrowthRate {g₀ α : ℝ} (U₁ : ℝ) {U₂ : ℝ}
    (hα : 0 < α) (hgBar₁ : g₀ - α * U₂ < 0) :
    IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) (g₀ - α * U₂) (max (g₀ + α * U₁) 1) := by
  refine ⟨measurable_linearGdpGrowth g₀ α, hgBar₁, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun u hu ↦ ?_⟩
  have hmem := linearGdpGrowth_mem_Icc (g₀ := g₀) hα hu
  exact ⟨hmem.1, hmem.2.trans (le_max_left _ _)⟩

/-! ### 1. Subcritical explicit value function and optimal threshold policy (Proposition 3.6) -/

/-- **Proposition 3.6 (`IsBoundedGrowthRate` variant)** (`\label{propvfun}`, lines 724–775):
In the subcritical regime `0 < α < 1`, `m ≥ 2`, `C > 0`, `k > 0`, `U₁ > 0`, `U₂ > 0`, `r ≥ 0`,
`σ > 0`, and `λ > λ_m` under any growth-rate bounds `(ḡ₁, ḡ₂)` for `g(u) = g₀ - α u`, there
exists an admissible feedback policy `u_opt ∈ 𝒰` satisfying `u_opt_t = u^*(X_t^{u_opt, x})`
almost surely, and `v(x) = subcriticalValue ... x = J(x, u_opt)` for every `x > 0`. -/
theorem subcritical_valueFunction_eq_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r g₀ σ U₁ U₂ α gBar₁ gBar₂ C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) {x : ℝ} (hx : 0 < x) :
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    let V := subcriticalValue r g₀ σ U₁ U₂ α C k lam m
    ∃ u_opt : ℝ≥0 → Ω → ℝ, IsAdmissiblePolicy ℱ U₁ U₂ u_opt ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        u_opt t ω =
          subcriticalFeedback U₁ U₂ b (debtRatio W r σ (linearGdpGrowth g₀ α) x u_opt t ω)) ∧
      valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam x =
        V x ∧
      costFunctional W P r σ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam x u_opt =
        valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α)
          (fun y v ↦ C * y ^ m + k * v) lam x := by
  intro b V
  have hb_pos : 0 < b := subcriticalThreshold_pos_of_bounded hr hσ hU₁ hU₂ hα0 hα1 hg hC hk hm hlam
  have hU_lt : -U₁ < U₂ := by linarith
  have hU_le : -U₁ ≤ U₂ := hU_lt.le
  obtain ⟨hlam0, _⟩ := quad_of_bounded hr hU₁ hU₂ hα0 hα1 hg hm hlam
  have hm1 : 1 ≤ m := by linarith
  have hh_meas : Measurable (fun y : ℝ ↦ C * y ^ m) :=
    measurable_const.mul (measurable_id.pow_const m)
  have hh_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ C * y ^ m :=
    fun y hy ↦ mul_nonneg hC.le (Real.rpow_nonneg hy.le m)
  have hh_bound : ∀ y : ℝ, 0 < y → C * y ^ m ≤ C * (1 + y ^ m) :=
    fun y _ ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le
  have hf := separableCost_hasPolynomialCostBound (U₂ := U₂) hU₁.le hk.le hh_meas hh_nonneg
    hh_bound
  have hC' : 0 < C + k * max U₁ U₂ := by positivity
  obtain ⟨C₁, hC₁, hw_bound⟩ :=
    subcriticalValue_polyBound_of_bounded hr hσ hU₁ hU₂ hα0 hα1 hg hC hk hm hlam
  have hhjb (y : ℝ) (hy : 0 < y) :=
    subcriticalValue_solves_hjb_of_bounded hr hσ hU₁ hU₂ hα0 hα1 hg hC hk hm hlam hy
  obtain ⟨u_opt, hu_opt_adm, hu_opt_eq⟩ :=
    exists_admissible_threshold_feedback hW hcW hWp r g₀ σ U₁ U₂ α b x hσ hU_lt hα1 hb_pos hx
  have hu_opt_eq' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      u_opt t ω =
        subcriticalFeedback U₁ U₂ b (debtRatio W r σ (linearGdpGrowth g₀ α) x u_opt t ω) :=
    hu_opt_eq.mono fun ω hω t ↦ by simpa only [subcriticalFeedback_apply] using hω t
  have hres := verification_eq_valueFunction_of_feedback hW hcW hWp hr hU_le hg hC' hm1 hf hlam0
    hlam hC₁ (contDiffOn_subcriticalValue_of_bounded hr hσ hU₁ hU₂ hα0 hα1 hg hC hk hm hlam)
    (measurable_subcriticalValue r g₀ σ U₁ U₂ α C k lam m) hw_bound
    (fun y hy ↦ (hhjb y hy).2.2.symm.le) (uStar := subcriticalFeedback U₁ U₂ b)
    (fun y hy ↦ (hhjb y hy).2.1) hx hu_opt_adm hu_opt_eq'
  exact ⟨u_opt, hu_opt_adm, hu_opt_eq', hres.1.symm, hres.2⟩

/-- **Proposition 3.6** (`\label{propvfun}`, Eqs. `\eqref{vf2}`–`\eqref{b}`, lines 724–775):
In the subcritical regime `0 < α < 1` and `m ≥ 2` with `ḡ₁ = g₀ - α U₂ < 0`, `λ > λ_m`, `C > 0`,
and `k > 0`, the value function coincides on `(0, ∞)` with `subcriticalValue`, and the threshold
feedback strategy `u^*_t = -U₁` for `X_t^{u^*, x} ≤ b` and `u^*_t = U₂` for `X_t^{u^*, x} > b`
is admissible and optimal. -/
theorem subcritical_valueFunction_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) {x : ℝ} (hx : 0 < x) :
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    let V := subcriticalValue r g₀ σ U₁ U₂ α C k lam m
    ∃ u_opt : ℝ≥0 → Ω → ℝ, IsAdmissiblePolicy ℱ U₁ U₂ u_opt ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        u_opt t ω =
          subcriticalFeedback U₁ U₂ b (debtRatio W r σ (linearGdpGrowth g₀ α) x u_opt t ω)) ∧
      valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam x =
        V x ∧
      costFunctional W P r σ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam x u_opt =
        valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α)
          (fun y v ↦ C * y ^ m + k * v) lam x := by
  have hg := linearGdpGrowth_isBoundedGrowthRate U₁ hα0 hgBar₁
  exact subcritical_valueFunction_eq_of_bounded hW hcW hWp hr hσ hU₁ hU₂ hα0 hα1 hg hC hk hm
    hlam hx

/-! ### 2. Zero-cost specialization (Remark 3.7) -/

/-- **Remark 3.7 (`IsBoundedGrowthRate` variant)** (lines 1219–1221): When `k = 0`, the switching
threshold vanishes (`b = 0`), the value function reduces to `v(x) = C ζ₂ x^m`, and the constant
maximum surplus control `u^*_t ≡ U₂` is optimal. -/
theorem subcritical_valueFunction_eq_zero_cost_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r g₀ σ U₁ U₂ α gBar₁ gBar₂ C lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    (hC : 0 < C) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) {x : ℝ} (hx : 0 < x) :
    let μ₂ := r - g₀ - (1 - α) * U₂
    subcriticalThreshold r g₀ σ U₁ U₂ α C 0 lam m = 0 ∧
      valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y _ ↦ C * y ^ m) lam x =
        C * particularCoeff μ₂ σ lam m * x ^ m ∧
      costFunctional W P r σ (linearGdpGrowth g₀ α) (fun y _ ↦ C * y ^ m) lam x (fun _ _ ↦ U₂) =
        valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y _ ↦ C * y ^ m) lam x := by
  intro μ₂
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hU_le : -U₁ ≤ U₂ := by linarith
  obtain ⟨hlam0, hquad₁⟩ := quad_of_bounded hr hU₁ hU₂ hα0 hα1 hg hm hlam
  set ζ₂ := particularCoeff μ₂ σ lam m
  let w : ℝ → ℝ := fun z ↦ C * ζ₂ * z ^ m
  have hh_meas : Measurable (fun y : ℝ ↦ C * y ^ m) :=
    measurable_const.mul (measurable_id.pow_const m)
  have hh_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ C * y ^ m :=
    fun y hy ↦ mul_nonneg hC.le (Real.rpow_nonneg hy.le m)
  have hh_bound : ∀ y : ℝ, 0 < y → C * y ^ m ≤ C * (1 + y ^ m) :=
    fun y _ ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le
  have hf : HasPolynomialCostBound U₁ U₂ C m (fun y _ ↦ C * y ^ m) := by
    have hsep := separableCost_hasPolynomialCostBound (U₂ := U₂) hU₁.le (le_rfl : (0 : ℝ) ≤ 0)
      hh_meas hh_nonneg hh_bound
    have heq : (fun y (v : ℝ) ↦ C * y ^ m + (0 : ℝ) * v) = fun y _ ↦ C * y ^ m := by
      ext y v; ring
    simpa [heq] using hsep
  have hw_c2 : ContDiffOn ℝ 2 w (Ioi 0) :=
    contDiffOn_const.mul (fun z hz ↦ (Real.contDiffAt_rpow_const (Or.inl hz.ne')).contDiffWithinAt)
  have hw_meas : Measurable w := measurable_const.mul (measurable_id.pow_const m)
  let C₁ : ℝ := |C * ζ₂| + 1
  have hC₁ : 0 < C₁ := by positivity
  have hw_bound : ∀ y : ℝ, 0 < y → |w y| ≤ C₁ * (1 + y ^ m) := by
    intro y hy
    have hypow : 0 ≤ y ^ m := Real.rpow_nonneg hy.le m
    dsimp [w]
    rw [abs_mul, abs_of_nonneg hypow]
    calc |C * ζ₂| * y ^ m ≤ C₁ * y ^ m :=
          mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) hypow
      _ ≤ C₁ * (1 + y ^ m) := mul_le_mul_of_nonneg_left (by linarith) hC₁.le
  have hhjb (y : ℝ) (hy : 0 < y) :=
    subcritical_zero_cost_solves_hjb_of_bounded hr hσ hU₁ hU₂ hα0 hα1 hg hC hm hlam hy
  have hres := verification_eq_valueFunction_of_feedback hW hcW hWp hr hU_le hg hC hm1 hf hlam0
    hlam hC₁ hw_c2 hw_meas hw_bound (fun y hy ↦ (hhjb y hy).2.2.2.2.symm.le)
    (uStar := fun _ ↦ U₂) (fun y hy ↦ (hhjb y hy).2.2.2.1) hx
    (isAdmissiblePolicy_const ℱ ⟨hU_le, le_rfl⟩) (.of_forall fun _ _ ↦ rfl)
  exact ⟨subcriticalThreshold_zero_cost r g₀ σ U₁ U₂ α C lam hm0, hres.1.symm, hres.2⟩

/-- **Remark 3.7** (lines 1219–1221): When `k = 0`, `b = 0`, `v(x) = C ζ₂ x^m`, and `u^* ≡ U₂`
is optimal under `ḡ₁ = g₀ - α U₂ < 0`. -/
theorem subcritical_valueFunction_eq_zero_cost {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r g₀ σ U₁ U₂ α C lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) {x : ℝ} (hx : 0 < x) :
    let μ₂ := r - g₀ - (1 - α) * U₂
    subcriticalThreshold r g₀ σ U₁ U₂ α C 0 lam m = 0 ∧
      valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y _ ↦ C * y ^ m) lam x =
        C * particularCoeff μ₂ σ lam m * x ^ m ∧
      costFunctional W P r σ (linearGdpGrowth g₀ α) (fun y _ ↦ C * y ^ m) lam x (fun _ _ ↦ U₂) =
        valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y _ ↦ C * y ^ m) lam x := by
  have hg := linearGdpGrowth_isBoundedGrowthRate U₁ hα0 hgBar₁
  exact subcritical_valueFunction_eq_zero_cost_of_bounded hW hcW hWp hr hσ hU₁ hU₂ hα0 hα1 hg hC
    hm hlam hx

/-! ### 3. Standing-hypothesis non-vacuity witnesses -/

/-- **Non-vacuity witness for Proposition 3.6** (Table 1 baseline scenario, `main.tex:1231–1250`):
On canonical Wiener space `Ω = ℕ → C([0, 1], ℝ)` with baseline parameters
`r = 1/10, g₀ = 1/50, σ = 1/4, U₁ = 1, U₂ = 1, α = 1/2, λ = 8, m = 2, C = 1, k = 1/10`,
all standing hypotheses of Proposition 3.6 hold simultaneously, `b > 0`, and the value function
at `x = 1` equals `subcriticalValue` and is attained by an admissible threshold policy `u_opt`. -/
theorem subcritical_nonvacuity_witness :
    let r : ℝ := 1 / 10
    let g₀ : ℝ := 1 / 50
    let σ : ℝ := 1 / 4
    let U₁ : ℝ := 1
    let U₂ : ℝ := 1
    let α : ℝ := 1 / 2
    let lam : ℝ := 8
    let m : ℝ := 2
    let C : ℝ := 1
    let k : ℝ := 1 / 10
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (u_opt : ℝ≥0 → Ω → ℝ),
      IsFilteredPreBrownianReal ℱ W P ∧ IsStronglyPredictable ℱ W ∧
      0 ≤ r ∧ 0 < σ ∧ 0 < U₁ ∧ 0 < U₂ ∧ 0 < α ∧ α < 1 ∧ g₀ - α * U₂ < 0 ∧
      0 < C ∧ 0 < k ∧ 2 ≤ m ∧ growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam ∧
      0 < subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ∧
      IsAdmissiblePolicy ℱ U₁ U₂ u_opt ∧
      valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam 1 =
        subcriticalValue r g₀ σ U₁ U₂ α C k lam m 1 ∧
      costFunctional W P r σ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam 1 u_opt =
        valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α)
          (fun y v ↦ C * y ^ m + k * v) lam 1 := by
  let r : ℝ := 1 / 10
  let g₀ : ℝ := 1 / 50
  let σ : ℝ := 1 / 4
  let U₁ : ℝ := 1
  let U₂ : ℝ := 1
  let α : ℝ := 1 / 2
  let lam : ℝ := 8
  let m : ℝ := 2
  let C : ℝ := 1
  let k : ℝ := 1 / 10
  let Ω := ℕ → C(unitInterval, ℝ)
  let hm_w : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm_w
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm_w
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hWp : IsStronglyPredictable ℱ W :=
    (Filtration.stronglyAdapted_natural hm_w).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess
  have hgBar₁ : g₀ - α * U₂ < 0 := by norm_num
  have hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam := by
    rw [growthRateUpperBound_def]; norm_num
  have hb : 0 < subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m :=
    (subcriticalThreshold_pos (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) hgBar₁ zero_lt_one (by norm_num) le_rfl hlam).1
  obtain ⟨u_opt, hu_adm, _, hv, hJ⟩ := subcritical_valueFunction_eq hW hcW hWp
    (r := r) (g₀ := g₀) (σ := σ) (U₁ := U₁) (U₂ := U₂) (α := α) (C := C) (k := k) (lam := lam)
    (m := m) (x := 1) (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    (by norm_num) hgBar₁ zero_lt_one (by norm_num) le_rfl hlam zero_lt_one
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, u_opt, hW, hWp, by norm_num, by norm_num,
    zero_lt_one, zero_lt_one, by norm_num, by norm_num, hgBar₁, zero_lt_one, by norm_num, le_rfl,
    hlam, hb, hu_adm, hv, hJ⟩

/-- **Non-vacuity witness for Proposition 3.3**: On canonical Wiener space `Ω = ℕ → C([0, 1], ℝ)`
with supercritical parameters
`r = 1/10, g₀ = 1/50, σ = 1/4, U₁ = 1, U₂ = 1, α = 2, λ = 10, m = 2, C = 1, k = 1/10`,
all standing hypotheses of Proposition 3.3 hold simultaneously and `v(1) = supercriticalValue ... 1`
is attained by the constant deficit policy `u^*_t ≡ -U₁`. -/
theorem supercritical_nonvacuity_witness :
    let r : ℝ := 1 / 10
    let g₀ : ℝ := 1 / 50
    let σ : ℝ := 1 / 4
    let U₁ : ℝ := 1
    let U₂ : ℝ := 1
    let α : ℝ := 2
    let lam : ℝ := 10
    let m : ℝ := 2
    let C : ℝ := 1
    let k : ℝ := 1 / 10
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      IsFilteredPreBrownianReal ℱ W P ∧ IsStronglyPredictable ℱ W ∧
      0 ≤ r ∧ σ ≠ 0 ∧ 0 ≤ U₁ ∧ -U₁ ≤ U₂ ∧ 1 < α ∧
      IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) (g₀ - α * U₂) (g₀ + α * U₁) ∧
      0 < C ∧ 1 ≤ m ∧ 0 ≤ k ∧ growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam ∧
      valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam 1 =
        supercriticalValue r g₀ σ U₁ α C k lam m 1 ∧
      costFunctional W P r σ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam 1
          (fun _ _ ↦ -U₁) =
        valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α)
          (fun y v ↦ C * y ^ m + k * v) lam 1 := by
  let r : ℝ := 1 / 10
  let g₀ : ℝ := 1 / 50
  let σ : ℝ := 1 / 4
  let U₁ : ℝ := 1
  let U₂ : ℝ := 1
  let α : ℝ := 2
  let lam : ℝ := 10
  let m : ℝ := 2
  let C : ℝ := 1
  let k : ℝ := 1 / 10
  let Ω := ℕ → C(unitInterval, ℝ)
  let hm_w : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm_w
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm_w
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hWp : IsStronglyPredictable ℱ W :=
    (Filtration.stronglyAdapted_natural hm_w).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess
  have hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) (g₀ - α * U₂) (g₀ + α * U₁) :=
    ⟨measurable_linearGdpGrowth g₀ α, by norm_num, by norm_num,
      fun u hu ↦ linearGdpGrowth_mem_Icc (g₀ := g₀) (by norm_num) hu⟩
  have hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam := by
    rw [growthRateUpperBound_def]; norm_num
  obtain ⟨hv, hJ⟩ := supercritical_valueFunction_eq hW hcW hWp
    (r := r) (g₀ := g₀) (σ := σ) (U₁ := U₁) (U₂ := U₂) (α := α) (gBar₁ := g₀ - α * U₂)
    (gBar₂ := g₀ + α * U₁) (C := C) (m := m) (k := k) (lam := lam) (x := 1)
    (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num) hg zero_lt_one
    (by norm_num) (by norm_num) hlam zero_lt_one
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, hWp, by norm_num, by norm_num,
    zero_le_one, by norm_num, by norm_num, hg, zero_lt_one, by norm_num, by norm_num, hlam,
    hv, hJ⟩

end Papers.arxiv_2512_15296
