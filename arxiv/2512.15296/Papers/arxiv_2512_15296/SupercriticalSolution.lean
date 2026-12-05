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
public import Papers.arxiv_2512_15296.LinearODE

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Explicit Solution in the Supercritical Regime (`α > 1`)

This module formalizes the explicit solution to the sovereign debt-to-GDP stochastic control
problem in the supercritical regime `α > 1` (Section 3, Lemma 3.2, Proposition 3.3, and the `k = 0`
remark of Ceci and Semerari, `arXiv:2512.15296v1`, CC BY 4.0):

1. **Candidate value function (`supercriticalValue`)**:
   `V(x) = C ζ x^m - k U₁ / λ` where `ζ = particularCoeff (r - g₀ + (1 - α) U₁) σ lam m`,
   together with measurability and `C^2((0, ∞))` regularity.
2. **Positivity and polynomial growth (`supercriticalCoeff_pos`, `supercriticalValue_polyBound`)**:
   under `IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂` and `λ > λ_m`, the drift
   satisfies `r - g₀ + (1 - α) U₁ ≤ r - gBar₁ + U₁`, yielding `ζ > 0` and
   `|V(y)| ≤ C₁ (1 + y^m)`.
3. **Hamilton–Jacobi–Bellman verification (`supercriticalValue_solves_hjb`)**: on `(0, ∞)`,
   `ℒ^v V(y) + C y^m + k v - λ V(y) ≥ 0` for every `v ∈ [-U₁, U₂]` with equality at `v = -U₁`
   when `α > 1`, `C > 0`, `k ≥ 0`, `m > 0`.
4. **Explicit value function and optimal control (`supercritical_valueFunction_eq`,
   `supercritical_valueFunction_eq_zero_cost`)**: applying Theorem 3.1
   (`verification_eq_valueFunction_of_feedback`) shows `v(x) = V(x) = J(x, -U₁)` for all `x > 0`,
   specializing to `v(x) = C ζ x^m` when `k = 0`.

## Main declarations

* `Papers.arxiv_2512_15296.supercriticalValue`
* `Papers.arxiv_2512_15296.supercriticalCoeff_pos`
* `Papers.arxiv_2512_15296.supercriticalValue_polyBound`
* `Papers.arxiv_2512_15296.supercriticalValue_solves_hjb`
* `Papers.arxiv_2512_15296.supercritical_valueFunction_eq`
* `Papers.arxiv_2512_15296.supercritical_valueFunction_eq_zero_cost`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Eq. `\eqref{hjbbanale}`–`\eqref{hjbbanale2}` and Lemma 3.2 (`\label{lemma1}`, lines
    575–606): `supercriticalValue`, `supercriticalCoeff_pos`,
    `supercriticalValue_solves_hjb`.
  * Proposition 3.3 (lines 610–612): `supercritical_valueFunction_eq`.
  * Remark on `k = 0` (line 614): `supercritical_valueFunction_eq_zero_cost`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2512_15296

/-! ### 1. Candidate supercritical value function and regularity -/

/-- Candidate value function `V(x) = C ζ x^m - k U₁ / λ` for the supercritical regime `α > 1`
(Lemma 3.2), with effective drift `μ₁ = r - g₀ + (1 - α) U₁`. -/
def supercriticalValue (r g₀ σ U₁ α C k lam m x : ℝ) : ℝ :=
  particularSol (r - g₀ + (1 - α) * U₁) σ U₁ C k lam m x

/-- Unapplied definitional unfolding of `supercriticalValue`. -/
theorem supercriticalValue_def (r g₀ σ U₁ α C k lam m : ℝ) :
    supercriticalValue r g₀ σ U₁ α C k lam m =
      particularSol (r - g₀ + (1 - α) * U₁) σ U₁ C k lam m := by
  rfl

/-- Pointwise evaluation lemma for `supercriticalValue`. -/
@[simp]
theorem supercriticalValue_apply (r g₀ σ U₁ α C k lam m x : ℝ) :
    supercriticalValue r g₀ σ U₁ α C k lam m x =
      C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * x ^ m - k * U₁ / lam := by
  rfl

/-- `supercriticalValue` is Borel measurable on `ℝ`. -/
theorem measurable_supercriticalValue (r g₀ σ U₁ α C k lam m : ℝ) :
    Measurable (supercriticalValue r g₀ σ U₁ α C k lam m) := by
  have heq : supercriticalValue r g₀ σ U₁ α C k lam m = fun x : ℝ ↦
      C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * x ^ m - k * U₁ / lam := by
    ext x
    exact supercriticalValue_apply r g₀ σ U₁ α C k lam m x
  rw [heq]
  exact (measurable_const.mul (measurable_id.pow_const m)).sub measurable_const

/-- `supercriticalValue` is `C^2` on `(0, ∞)`. -/
theorem contDiffOn_supercriticalValue (r g₀ σ U₁ α C k lam m : ℝ) :
    ContDiffOn ℝ 2 (supercriticalValue r g₀ σ U₁ α C k lam m) (Ioi 0) := by
  have heq : supercriticalValue r g₀ σ U₁ α C k lam m =
      generalHjbSol (r - g₀ + (1 - α) * U₁) σ (-k * U₁) C lam m 0 0 := by
    ext x
    rw [supercriticalValue_apply, generalHjbSol_def]
    ring
  rw [heq]
  exact contDiffOn_generalHjbSol _ σ (-k * U₁) C lam m 0 0

/-! ### 2. Coefficient positivity and polynomial growth bound -/

/-- Under `IsBoundedGrowthRate` for `linearGdpGrowth g₀ α` and `-U₁ ≤ U₂`, the effective drift at
`u = -U₁` satisfies `r - g₀ + (1 - α) U₁ ≤ r - gBar₁ + U₁`. -/
theorem supercriticalDrift_le {r g₀ U₁ U₂ α gBar₁ gBar₂ : ℝ} (hU : -U₁ ≤ U₂)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂) :
    r - g₀ + (1 - α) * U₁ ≤ r - gBar₁ + U₁ := by
  have hmem : linearGdpGrowth g₀ α (-U₁) ∈ Icc gBar₁ gBar₂ :=
    hg.2.2.2 (-U₁) ⟨le_rfl, hU⟩
  rw [linearGdpGrowth_apply] at hmem
  linarith [hmem.1]

/-- The Euler–Cauchy characteristic denominator at exponent `m` with drift `r - g₀ + (1 - α) U₁`
is strictly negative whenever `λ > λ_m` and `m ≥ 0`. -/
theorem supercriticalDenom_neg {r g₀ σ U₁ U₂ α gBar₁ gBar₂ lam m : ℝ} (hU : -U₁ ≤ U₂)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂) (hm : 0 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    (1 / 2) * σ ^ 2 * (m - 1) * m + (r - g₀ + (1 - α) * U₁) * m - lam < 0 := by
  have hdrift := supercriticalDrift_le (r := r) hU hg
  have hmul : (r - g₀ + (1 - α) * U₁) * m ≤ (r - gBar₁ + U₁) * m :=
    mul_le_mul_of_nonneg_right hdrift hm
  rw [growthRateUpperBound_def] at hlam
  linarith

/-- Positivity of the supercritical particular coefficient `ζ` under Assumption 2.2 and
`λ > λ_m`. -/
theorem supercriticalCoeff_pos {r g₀ σ U₁ U₂ α gBar₁ gBar₂ lam m : ℝ} (hU : -U₁ ≤ U₂)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂) (hm : 0 < m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    0 < particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m :=
  particularCoeff_pos (supercriticalDenom_neg hU hg hm.le hlam)

/-- Polynomial growth bound `|V(y)| ≤ C₁ (1 + y^m)` on `(0, ∞)` for `supercriticalValue`. -/
theorem supercriticalValue_polyBound (r g₀ σ U₁ α C k lam m : ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ y : ℝ, 0 < y →
      |supercriticalValue r g₀ σ U₁ α C k lam m y| ≤ C₁ * (1 + y ^ m) := by
  let ζ := particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m
  let C₁ : ℝ := |C * ζ| + |k * U₁ / lam| + 1
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁, fun y hy ↦ ?_⟩
  rw [supercriticalValue_apply]
  have hypow : 0 ≤ y ^ m := Real.rpow_nonneg hy.le m
  have hle1 : |C * ζ| ≤ C₁ := by dsimp [C₁]; linarith [abs_nonneg (k * U₁ / lam)]
  have hle2 : |k * U₁ / lam| ≤ C₁ := by dsimp [C₁]; linarith [abs_nonneg (C * ζ)]
  calc |C * ζ * y ^ m - k * U₁ / lam|
      ≤ |C * ζ * y ^ m| + |k * U₁ / lam| := abs_sub _ _
    _ = |C * ζ| * y ^ m + |k * U₁ / lam| := by
        rw [abs_mul, abs_of_nonneg hypow]
    _ ≤ C₁ * y ^ m + C₁ := add_le_add (mul_le_mul_of_nonneg_right hle1 hypow) hle2
    _ = C₁ * (1 + y ^ m) := by ring

/-! ### 3. Derivative formula and HJB equation for `α > 1` -/

private lemma deriv_supercriticalValue {r g₀ σ U₁ α C k lam m y : ℝ} (hy : 0 < y) :
    deriv (supercriticalValue r g₀ σ U₁ α C k lam m) y =
      C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * m * y ^ (m - 1) := by
  have heq : supercriticalValue r g₀ σ U₁ α C k lam m = fun z : ℝ ↦
      C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * z ^ m - k * U₁ / lam := by
    ext z
    exact supercriticalValue_apply r g₀ σ U₁ α C k lam m z
  rw [heq]
  exact ((hasDerivAt_const_mul_rpow hy).sub_const (k * U₁ / lam)).deriv

private lemma mul_deriv_supercriticalValue {r g₀ σ U₁ α C k lam m y : ℝ} (hy : 0 < y) :
    y * deriv (supercriticalValue r g₀ σ U₁ α C k lam m) y =
      C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * m * y ^ m := by
  rw [deriv_supercriticalValue hy]
  have hpow : y * y ^ (m - 1) = y ^ m := by
    calc y * y ^ (m - 1) = y ^ (1 : ℝ) * y ^ (m - 1) := by rw [Real.rpow_one]
      _ = y ^ (1 + (m - 1)) := (Real.rpow_add hy 1 (m - 1)).symm
      _ = y ^ m := by ring_nf
  calc y * (C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * m * y ^ (m - 1))
      = C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * m * (y * y ^ (m - 1)) := by ring
    _ = C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * m * y ^ m := by rw [hpow]

private lemma growthRateUpperBound_pos {r σ U₁ gBar₁ m : ℝ} (hr : 0 ≤ r) (hU₁ : 0 ≤ U₁)
    (hgBar₁ : gBar₁ < 0) (hm : 1 ≤ m) :
    0 < growthRateUpperBound r σ U₁ gBar₁ m := by
  have hm0 : 0 < m := by linarith
  have h1 : 0 < m * (r - gBar₁ + U₁) := mul_pos hm0 (by linarith)
  have h2 : 0 ≤ (1 / 2) * m * (m - 1) * σ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) (sq_nonneg σ)
  rw [growthRateUpperBound_def]
  linarith

/-- **Supercritical HJB verification** (Lemma 3.2 & Eq. `\eqref{hjb+h}`, lines 575–606): for
`α > 1` and `y > 0`, `V = supercriticalValue` satisfies `ℒ^v V(y) + C y^m + k v - λ V(y) ≥ 0`
for all `v ∈ [-U₁, U₂]`, attains `0` at `v = -U₁`, and hence solves the HJB equation
`inf_{v ∈ [-U₁, U₂]} {ℒ^v V(y) + C y^m + k v - λ V(y)} = 0`. -/
theorem supercriticalValue_solves_hjb {r g₀ σ U₁ U₂ α gBar₁ gBar₂ C k lam m y : ℝ}
    (hy : 0 < y) (hσ : σ ≠ 0) (hlam0 : 0 < lam) (hα : 1 < α) (hC : 0 < C) (hm : 0 < m)
    (hk : 0 ≤ k) (hU : -U₁ ≤ U₂)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    let V := supercriticalValue r g₀ σ U₁ α C k lam m
    (∀ v ∈ Icc (-U₁) U₂,
      0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v V y + (C * y ^ m + k * v) - lam * V y) ∧
    (markovGenerator r σ (linearGdpGrowth g₀ α) (-U₁) V y +
      (C * y ^ m + k * (-U₁)) - lam * V y = 0) ∧
    sInf ((fun v ↦ markovGenerator r σ (linearGdpGrowth g₀ α) v V y +
      (C * y ^ m + k * v) - lam * V y) '' Icc (-U₁) U₂) = 0 := by
  intro V
  set μ₁ := r - g₀ + (1 - α) * U₁
  set ζ := particularCoeff μ₁ σ lam m
  have hden_neg : (1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam < 0 :=
    supercriticalDenom_neg hU hg hm.le hlam
  have hode : (1 / 2) * σ ^ 2 * y ^ 2 * deriv (deriv V) y + μ₁ * y * deriv V y -
      lam * V y + C * y ^ m - k * U₁ = 0 := by
    have hsol := particularSol_solves_ode (μ := μ₁) (σ := σ) (U₁ := U₁) (C := C) (k := k)
      (lam := lam) (m := m) hσ hlam0 hy hden_neg.ne
    simpa only [V, supercriticalValue_def] using hsol
  have hid (v : ℝ) :
      markovGenerator r σ (linearGdpGrowth g₀ α) v V y + (C * y ^ m + k * v) - lam * V y =
        ((1 / 2) * σ ^ 2 * y ^ 2 * deriv (deriv V) y + μ₁ * y * deriv V y -
          lam * V y + C * y ^ m - k * U₁) +
        (v + U₁) * (k + (α - 1) * (y * deriv V y)) := by
    rw [markovGenerator_def, linearGdpGrowth_apply]
    dsimp [μ₁]
    ring
  have hζ_pos : 0 < ζ := supercriticalCoeff_pos hU hg hm hlam
  have hyV' : 0 < y * deriv V y := by
    rw [mul_deriv_supercriticalValue hy]
    exact mul_pos (mul_pos (mul_pos hC hζ_pos) hm) (Real.rpow_pos_of_pos hy m)
  have hslope : 0 ≤ k + (α - 1) * (y * deriv V y) := by
    have hprod : 0 ≤ (α - 1) * (y * deriv V y) :=
      mul_nonneg (sub_pos.mpr hα).le hyV'.le
    linarith
  have hpt (v : ℝ) (hv : v ∈ Icc (-U₁) U₂) :
      0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v V y + (C * y ^ m + k * v) - lam * V y := by
    rw [hid v, hode, zero_add]
    exact mul_nonneg (by linarith [hv.1]) hslope
  have hmin : markovGenerator r σ (linearGdpGrowth g₀ α) (-U₁) V y +
      (C * y ^ m + k * (-U₁)) - lam * V y = 0 := by
    rw [hid (-U₁), hode]
    ring
  refine ⟨hpt, hmin, ?_⟩
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨-U₁, ⟨le_rfl, hU⟩, hmin⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hpt v hv
  · refine le_csInf ⟨0, ⟨-U₁, ⟨le_rfl, hU⟩, hmin⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hpt v hv

/-! ### 4. Supercritical value function and optimal control (Proposition 3.3) -/

/-- **Proposition 3.3** (lines 610–612): In the supercritical regime `α > 1` with running cost
`f(y, v) = C y^m + k v` (`C > 0`, `m ≥ 1`, `k ≥ 0`) and linear GDP growth `g(v) = g₀ - α v`,
the value function coincides on `(0, ∞)` with `supercriticalValue`,
`v(x) = C ζ x^m - k U₁ / λ`, and the constant deficit policy `u^*_t ≡ -U₁` is optimal. -/
theorem supercritical_valueFunction_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r g₀ σ U₁ U₂ α : ℝ} (hr : 0 ≤ r) (hσ : σ ≠ 0) (hU₁ : 0 ≤ U₁) (hU : -U₁ ≤ U₂)
    (hα : 1 < α) {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    {C m k lam : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hk : 0 ≤ k)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) {x : ℝ} (hx : 0 < x) :
    valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam x =
        supercriticalValue r g₀ σ U₁ α C k lam m x ∧
      costFunctional W P r σ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v) lam x
          (fun _ _ ↦ -U₁) =
        valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y v ↦ C * y ^ m + k * v)
          lam x := by
  have hm0 : 0 < m := by linarith
  have hlam0 : 0 < lam :=
    (growthRateUpperBound_pos hr hU₁ hg.2.1 hm).trans hlam
  have hh_meas : Measurable (fun y : ℝ ↦ C * y ^ m) :=
    measurable_const.mul (measurable_id.pow_const m)
  have hh_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ C * y ^ m :=
    fun y hy ↦ mul_nonneg hC.le (Real.rpow_nonneg hy.le m)
  have hh_bound : ∀ y : ℝ, 0 < y → C * y ^ m ≤ C * (1 + y ^ m) :=
    fun y _ ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le
  have hf := separableCost_hasPolynomialCostBound (U₂ := U₂) hU₁ hk hh_meas hh_nonneg hh_bound
  have hC' : 0 < C + k * max U₁ U₂ := by positivity
  obtain ⟨C₁, hC₁, hw_bound⟩ := supercriticalValue_polyBound r g₀ σ U₁ α C k lam m
  have hhjb (y : ℝ) (hy : 0 < y) :=
    supercriticalValue_solves_hjb (r := r) (g₀ := g₀) (U₂ := U₂) (C := C) (k := k)
      hy hσ hlam0 hα hC hm0 hk hU hg hlam
  have hres := verification_eq_valueFunction_of_feedback hW hcW hWp hr hU hg hC' hm hf hlam0 hlam
    hC₁ (contDiffOn_supercriticalValue r g₀ σ U₁ α C k lam m)
    (measurable_supercriticalValue r g₀ σ U₁ α C k lam m) hw_bound
    (fun y hy ↦ (hhjb y hy).2.2.symm.le) (uStar := fun _ ↦ -U₁)
    (fun y hy ↦ (hhjb y hy).2.1) hx (isAdmissiblePolicy_const ℱ ⟨le_rfl, hU⟩)
    (.of_forall fun _ _ ↦ rfl)
  exact ⟨hres.1.symm, hres.2⟩

/-- **Remark on zero intervention cost (`k = 0`)** (line 614): when `k = 0`, Proposition 3.3
specializes to `v(x) = C ζ x^m` with constant optimal deficit policy `u^*_t ≡ -U₁`. -/
theorem supercritical_valueFunction_eq_zero_cost {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {r g₀ σ U₁ U₂ α : ℝ} (hr : 0 ≤ r) (hσ : σ ≠ 0) (hU₁ : 0 ≤ U₁) (hU : -U₁ ≤ U₂)
    (hα : 1 < α) {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    {C m lam : ℝ} (hC : 0 < C) (hm : 1 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) {x : ℝ} (hx : 0 < x) :
    valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y _ ↦ C * y ^ m) lam x =
        C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * x ^ m ∧
      costFunctional W P r σ (linearGdpGrowth g₀ α) (fun y _ ↦ C * y ^ m) lam x (fun _ _ ↦ -U₁) =
        valueFunction ℱ W P r σ U₁ U₂ (linearGdpGrowth g₀ α) (fun y _ ↦ C * y ^ m) lam x := by
  have h0 := supercritical_valueFunction_eq hW hcW hWp hr hσ hU₁ hU hα hg hC hm
    (le_rfl : (0 : ℝ) ≤ 0) hlam hx
  have hf_eq : (fun y (v : ℝ) ↦ C * y ^ m + (0 : ℝ) * v) = fun y _ ↦ C * y ^ m := by
    ext y v
    ring
  rw [hf_eq, supercriticalValue_apply, zero_mul, zero_div, sub_zero] at h0
  exact h0

end Papers.arxiv_2512_15296
