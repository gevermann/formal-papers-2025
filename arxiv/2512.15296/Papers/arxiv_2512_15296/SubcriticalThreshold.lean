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

public import Papers.arxiv_2512_15296.Model
public import Papers.arxiv_2512_15296.LinearODE

/-!
# Subcritical Switching Threshold, Branches, and Coefficient Signs

This module defines the explicit switching threshold `b`, smooth-pasting coefficients `A₁` and
`A₂`, left and right HJB branches, candidate value function `V`, and threshold feedback control
`u*` in the subcritical regime `0 < α < 1` (Section 3, Eqs. (3.19)–(3.23), Proposition 3.6, and
Remark 3.7 of Ceci and Semerari, `arXiv:2512.15296v1`, CC BY 4.0):

1. **Definitions and basic API (`subcriticalThreshold`, `subcriticalCoeff₁`,
   `subcriticalCoeff₂`, `subcriticalLeftBranch`, `subcriticalRightBranch`, `subcriticalValue`,
   `subcriticalFeedback`)**: explicit formulas via `charRootPos`, `charRootNeg`, `particularCoeff`,
   and `generalHjbSol`, together with unfolding lemmas, `C^2((0, ∞))` branch regularity, and
   measurability.
2. **Threshold positivity and coefficient signs (`subcriticalThreshold_pos`,
   `subcriticalThreshold_pos_of_bounded`, `subcriticalCoeffs_neg`)**: proves `b > 0` and
   `A₁ < 0`, `A₂ < 0` using the repaired particular-solution coefficient `particularCoeff`.

## Main declarations

* `Papers.arxiv_2512_15296.subcriticalThreshold`,
  `Papers.arxiv_2512_15296.subcriticalThreshold_zero_cost`
* `Papers.arxiv_2512_15296.subcriticalCoeff₁`,
  `Papers.arxiv_2512_15296.subcriticalCoeff₂`
* `Papers.arxiv_2512_15296.subcriticalLeftBranch`,
  `Papers.arxiv_2512_15296.subcriticalRightBranch`
* `Papers.arxiv_2512_15296.subcriticalValue`,
  `Papers.arxiv_2512_15296.subcriticalFeedback`
* `Papers.arxiv_2512_15296.subcriticalThreshold_pos`,
  `Papers.arxiv_2512_15296.subcriticalThreshold_pos_of_bounded`
* `Papers.arxiv_2512_15296.subcriticalCoeff₁_mul_rpow_eq`,
  `Papers.arxiv_2512_15296.subcriticalCoeff₂_mul_rpow_eq`
* `Papers.arxiv_2512_15296.subcriticalCoeffs_neg`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Eqs. `\eqref{ramo1}`–`\eqref{gamma}` and Proposition 3.6 (`\label{propvfun}`, lines 639–1043).
  * Remark 3.7 (lines 1219–1221): `subcriticalThreshold_zero_cost`.

## Formalization notes

* Uses the repaired particular-solution coefficient `particularCoeff μ σ lam m` (`μ m` instead of
  the printed `μ (m - 1)` typo in Lemma 3.4 / Eq. `\eqref{gamma}`, `main.tex:710`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Definitions and basic API -/

/-- Closed-form switching threshold `b` in the subcritical regime `0 < α < 1`. -/
def subcriticalThreshold (r g₀ σ U₁ U₂ α C k lam m : ℝ) : ℝ :=
  let μ₁ := r - g₀ + (1 - α) * U₁
  let μ₂ := r - g₀ - (1 - α) * U₂
  let γ₂ := charRootPos μ₁ σ lam
  let bg₁ := charRootNeg μ₂ σ lam
  let ζ₁ := particularCoeff μ₁ σ lam m
  let ζ₂ := particularCoeff μ₂ σ lam m
  (bg₁ * γ₂ * k * (U₁ + U₂) /
    (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂))) ^ (1 / m)

/-- Unfolding lemma for `subcriticalThreshold`. -/
theorem subcriticalThreshold_def (r g₀ σ U₁ U₂ α C k lam m : ℝ) :
    subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m =
      (charRootNeg (r - g₀ - (1 - α) * U₂) σ lam *
          charRootPos (r - g₀ + (1 - α) * U₁) σ lam * k * (U₁ + U₂) /
        (C * lam * (charRootNeg (r - g₀ - (1 - α) * U₂) σ lam - m) *
          (charRootPos (r - g₀ + (1 - α) * U₁) σ lam - m) *
          (particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m -
            particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m))) ^ (1 / m) := by
  rfl

/-- At zero intervention cost `k = 0` and positive exponent `m > 0`, `subcriticalThreshold = 0`. -/
theorem subcriticalThreshold_zero_cost (r g₀ σ U₁ U₂ α C lam : ℝ) {m : ℝ} (hm : 0 < m) :
    subcriticalThreshold r g₀ σ U₁ U₂ α C 0 lam m = 0 := by
  rw [subcriticalThreshold_def]
  simp only [mul_zero, zero_mul, zero_div, one_div]
  exact Real.zero_rpow (inv_ne_zero hm.ne')

/-- Smooth-pasting coefficient `A₁` on the lower branch `(0, b]`. -/
def subcriticalCoeff₁ (r g₀ σ U₁ U₂ α C k lam m : ℝ) : ℝ :=
  let μ₁ := r - g₀ + (1 - α) * U₁
  let μ₂ := r - g₀ - (1 - α) * U₂
  let γ₂ := charRootPos μ₁ σ lam
  let bg₁ := charRootNeg μ₂ σ lam
  let ζ₁ := particularCoeff μ₁ σ lam m
  let ζ₂ := particularCoeff μ₂ σ lam m
  let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  (C * (ζ₁ - ζ₂) * b ^ m * (m - bg₁) + (bg₁ / lam) * k * (U₁ + U₂)) /
    (b ^ γ₂ * (bg₁ - γ₂))

/-- Unfolding lemma for `subcriticalCoeff₁`. -/
theorem subcriticalCoeff₁_def (r g₀ σ U₁ U₂ α C k lam m : ℝ) :
    subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m =
      (C * (particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m -
          particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m) *
          subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ^ m *
          (m - charRootNeg (r - g₀ - (1 - α) * U₂) σ lam) +
        (charRootNeg (r - g₀ - (1 - α) * U₂) σ lam / lam) * k * (U₁ + U₂)) /
        (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ^
            charRootPos (r - g₀ + (1 - α) * U₁) σ lam *
          (charRootNeg (r - g₀ - (1 - α) * U₂) σ lam -
            charRootPos (r - g₀ + (1 - α) * U₁) σ lam)) := by
  rfl

/-- Smooth-pasting coefficient `A₂` on the upper branch `(b, ∞)`. -/
def subcriticalCoeff₂ (r g₀ σ U₁ U₂ α C k lam m : ℝ) : ℝ :=
  let μ₁ := r - g₀ + (1 - α) * U₁
  let μ₂ := r - g₀ - (1 - α) * U₂
  let γ₂ := charRootPos μ₁ σ lam
  let bg₁ := charRootNeg μ₂ σ lam
  let ζ₁ := particularCoeff μ₁ σ lam m
  let ζ₂ := particularCoeff μ₂ σ lam m
  let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  (C * (ζ₁ - ζ₂) * b ^ m * (m - γ₂) + (γ₂ / lam) * k * (U₁ + U₂)) /
    (b ^ bg₁ * (bg₁ - γ₂))

/-- Unfolding lemma for `subcriticalCoeff₂`. -/
theorem subcriticalCoeff₂_def (r g₀ σ U₁ U₂ α C k lam m : ℝ) :
    subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m =
      (C * (particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m -
          particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m) *
          subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ^ m *
          (m - charRootPos (r - g₀ + (1 - α) * U₁) σ lam) +
        (charRootPos (r - g₀ + (1 - α) * U₁) σ lam / lam) * k * (U₁ + U₂)) /
        (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ^
            charRootNeg (r - g₀ - (1 - α) * U₂) σ lam *
          (charRootNeg (r - g₀ - (1 - α) * U₂) σ lam -
            charRootPos (r - g₀ + (1 - α) * U₁) σ lam)) := by
  rfl

/-- Left branch `f₁(x) = A₁ x^{γ₂} + C ζ₁ x^m - k U₁ / λ` defined via `generalHjbSol`. -/
def subcriticalLeftBranch (r g₀ σ U₁ U₂ α C k lam m x : ℝ) : ℝ :=
  generalHjbSol (r - g₀ + (1 - α) * U₁) σ (-k * U₁) C lam m 0
    (subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m) x

/-- Unapplied definitional unfolding of `subcriticalLeftBranch`. -/
theorem subcriticalLeftBranch_def (r g₀ σ U₁ U₂ α C k lam m : ℝ) :
    subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m =
      generalHjbSol (r - g₀ + (1 - α) * U₁) σ (-k * U₁) C lam m 0
        (subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m) := by
  rfl

/-- Pointwise evaluation lemma for `subcriticalLeftBranch`. -/
@[simp]
theorem subcriticalLeftBranch_apply (r g₀ σ U₁ U₂ α C k lam m x : ℝ) :
    subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m x =
      subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m *
          x ^ charRootPos (r - g₀ + (1 - α) * U₁) σ lam +
        C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * x ^ m - k * U₁ / lam := by
  rw [subcriticalLeftBranch_def, generalHjbSol_def]
  ring

/-- Right branch `f₂(x) = A₂ x^{bg₁} + C ζ₂ x^m + k U₂ / λ` defined via `generalHjbSol`. -/
def subcriticalRightBranch (r g₀ σ U₁ U₂ α C k lam m x : ℝ) : ℝ :=
  generalHjbSol (r - g₀ - (1 - α) * U₂) σ (k * U₂) C lam m
    (subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m) 0 x

/-- Unapplied definitional unfolding of `subcriticalRightBranch`. -/
theorem subcriticalRightBranch_def (r g₀ σ U₁ U₂ α C k lam m : ℝ) :
    subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m =
      generalHjbSol (r - g₀ - (1 - α) * U₂) σ (k * U₂) C lam m
        (subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m) 0 := by
  rfl

/-- Pointwise evaluation lemma for `subcriticalRightBranch`. -/
@[simp]
theorem subcriticalRightBranch_apply (r g₀ σ U₁ U₂ α C k lam m x : ℝ) :
    subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m x =
      subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m *
          x ^ charRootNeg (r - g₀ - (1 - α) * U₂) σ lam +
        C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * x ^ m + k * U₂ / lam := by
  rw [subcriticalRightBranch_def, generalHjbSol_def]
  ring

/-- `subcriticalLeftBranch` is `C^2` on `(0, ∞)`. -/
theorem contDiffOn_subcriticalLeftBranch (r g₀ σ U₁ U₂ α C k lam m : ℝ) :
    ContDiffOn ℝ 2 (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m) (Ioi 0) := by
  rw [subcriticalLeftBranch_def]
  exact contDiffOn_generalHjbSol _ σ (-k * U₁) C lam m 0 _

/-- `subcriticalRightBranch` is `C^2` on `(0, ∞)`. -/
theorem contDiffOn_subcriticalRightBranch (r g₀ σ U₁ U₂ α C k lam m : ℝ) :
    ContDiffOn ℝ 2 (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m) (Ioi 0) := by
  rw [subcriticalRightBranch_def]
  exact contDiffOn_generalHjbSol _ σ (k * U₂) C lam m _ 0

/-- Candidate value function in the subcritical regime `0 < α < 1`. -/
def subcriticalValue (r g₀ σ U₁ U₂ α C k lam m x : ℝ) : ℝ :=
  let μ₁ := r - g₀ + (1 - α) * U₁
  let μ₂ := r - g₀ - (1 - α) * U₂
  let γ₂ := charRootPos μ₁ σ lam
  let bg₁ := charRootNeg μ₂ σ lam
  let ζ₁ := particularCoeff μ₁ σ lam m
  let ζ₂ := particularCoeff μ₂ σ lam m
  let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  let A₁ := subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m
  let A₂ := subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m
  if x ≤ b then A₁ * x ^ γ₂ + C * ζ₁ * x ^ m - k * U₁ / lam
  else A₂ * x ^ bg₁ + C * ζ₂ * x ^ m + k * U₂ / lam

/-- Unapplied definitional unfolding of `subcriticalValue`. -/
theorem subcriticalValue_def (r g₀ σ U₁ U₂ α C k lam m : ℝ) :
    subcriticalValue r g₀ σ U₁ U₂ α C k lam m = fun x ↦
      if x ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m then
        subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m *
            x ^ charRootPos (r - g₀ + (1 - α) * U₁) σ lam +
          C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * x ^ m - k * U₁ / lam
      else
        subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m *
            x ^ charRootNeg (r - g₀ - (1 - α) * U₂) σ lam +
          C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * x ^ m + k * U₂ / lam := by
  rfl

/-- Pointwise evaluation lemma for `subcriticalValue`. -/
@[simp]
theorem subcriticalValue_apply (r g₀ σ U₁ U₂ α C k lam m x : ℝ) :
    subcriticalValue r g₀ σ U₁ U₂ α C k lam m x =
      if x ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m then
        subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m *
            x ^ charRootPos (r - g₀ + (1 - α) * U₁) σ lam +
          C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * x ^ m - k * U₁ / lam
      else
        subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m *
            x ^ charRootNeg (r - g₀ - (1 - α) * U₂) σ lam +
          C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * x ^ m + k * U₂ / lam := by
  rfl

/-- For `x ≤ b`, `subcriticalValue` agrees with `subcriticalLeftBranch`. -/
theorem subcriticalValue_eq_leftBranch_of_le {r g₀ σ U₁ U₂ α C k lam m x : ℝ}
    (hx : x ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m) :
    subcriticalValue r g₀ σ U₁ U₂ α C k lam m x =
      subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m x := by
  simp [hx]

/-- For `b < x`, `subcriticalValue` agrees with `subcriticalRightBranch`. -/
theorem subcriticalValue_eq_rightBranch_of_gt {r g₀ σ U₁ U₂ α C k lam m x : ℝ}
    (hx : subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m < x) :
    subcriticalValue r g₀ σ U₁ U₂ α C k lam m x =
      subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m x := by
  simp [hx.not_ge]

/-- `subcriticalValue` is Borel measurable on `ℝ`. -/
theorem measurable_subcriticalValue (r g₀ σ U₁ U₂ α C k lam m : ℝ) :
    Measurable (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) := by
  rw [subcriticalValue_def]
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · exact ((measurable_const.mul (measurable_id.pow_const _)).add
      (measurable_const.mul (measurable_id.pow_const m))).sub measurable_const
  · exact ((measurable_const.mul (measurable_id.pow_const _)).add
      (measurable_const.mul (measurable_id.pow_const m))).add measurable_const

/-- Candidate threshold feedback policy `u*(x) = -U₁` for `x ≤ b` and `U₂` for `x > b`. -/
def subcriticalFeedback (U₁ U₂ b x : ℝ) : ℝ :=
  if x ≤ b then -U₁ else U₂

/-- Unapplied definitional unfolding of `subcriticalFeedback`. -/
theorem subcriticalFeedback_def (U₁ U₂ b : ℝ) :
    subcriticalFeedback U₁ U₂ b = fun x ↦ if x ≤ b then -U₁ else U₂ := by
  rfl

/-- Pointwise evaluation lemma for `subcriticalFeedback`. -/
@[simp]
theorem subcriticalFeedback_apply (U₁ U₂ b x : ℝ) :
    subcriticalFeedback U₁ U₂ b x = if x ≤ b then -U₁ else U₂ := by
  rfl

/-- `subcriticalFeedback` is Borel measurable on `ℝ`. -/
theorem measurable_subcriticalFeedback (U₁ U₂ b : ℝ) :
    Measurable (subcriticalFeedback U₁ U₂ b) := by
  rw [subcriticalFeedback_def]
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- When `-U₁ ≤ U₂`, `subcriticalFeedback` takes values in `[-U₁, U₂]`. -/
theorem subcriticalFeedback_mem_Icc {U₁ U₂ : ℝ} (hU : -U₁ ≤ U₂) (b x : ℝ) :
    subcriticalFeedback U₁ U₂ b x ∈ Icc (-U₁) U₂ := by
  rw [subcriticalFeedback_apply]
  split_ifs
  · exact ⟨le_rfl, hU⟩
  · exact ⟨hU, le_rfl⟩

/-! ### 2. Threshold positivity, coefficient signs, and algebraic identities -/

/-- Under standing subcritical parameters and `λ > λ_m`, `λ > 0` and the lower-branch
characteristic quadratic at `m` is strictly negative. -/
theorem quad_of_standing {r g₀ σ U₁ U₂ α lam m : ℝ}
    (hr : 0 ≤ r) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    0 < lam ∧ (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0 := by
  rw [growthRateUpperBound_def] at hlam
  have hm0 : 0 < m := by linarith
  have hlam0 : 0 < lam := by
    have ht1 : 0 < m * (r - (g₀ - α * U₂) + U₁) := mul_pos hm0 (by linarith)
    have ht2 : 0 ≤ (1 / 2) * m * (m - 1) * σ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) (sq_nonneg σ)
    linarith
  have hμ₁_lt : r - g₀ + (1 - α) * U₁ < r - (g₀ - α * U₂) + U₁ := by nlinarith
  exact ⟨hlam0, by nlinarith⟩

/-- Under `IsBoundedGrowthRate` and `λ > λ_m`, `λ > 0` and the lower-branch characteristic
quadratic at `m` is strictly negative. -/
theorem quad_of_bounded {r g₀ σ U₁ U₂ α gBar₁ gBar₂ lam m : ℝ}
    (hr : 0 ≤ r) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    0 < lam ∧ (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0 := by
  rw [growthRateUpperBound_def] at hlam
  have hm0 : 0 < m := by linarith
  have hg_low : gBar₁ ≤ g₀ - α * U₂ := by
    have hmem := hg.2.2.2 U₂ ⟨by linarith, le_rfl⟩
    rw [linearGdpGrowth_apply] at hmem
    exact hmem.1
  have hlam0 : 0 < lam := by
    have ht1 : 0 < m * (r - gBar₁ + U₁) := mul_pos hm0 (by linarith [hg.2.1])
    have ht2 : 0 ≤ (1 / 2) * m * (m - 1) * σ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) (sq_nonneg σ)
    linarith
  have hμ₁_lt : r - g₀ + (1 - α) * U₁ < r - gBar₁ + U₁ := by nlinarith
  exact ⟨hlam0, by nlinarith⟩

/-- Characteristic root and particular coefficient inequalities from the quadratic bound. -/
theorem subcritical_roots_of_quad {r g₀ σ U₁ U₂ α lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1) (hm : 2 ≤ m)
    (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    let μ₁ := r - g₀ + (1 - α) * U₁
    let μ₂ := r - g₀ - (1 - α) * U₂
    charRootNeg μ₂ σ lam < 0 ∧ m < charRootPos μ₁ σ lam ∧
      0 < particularCoeff μ₂ σ lam m ∧
      particularCoeff μ₂ σ lam m < particularCoeff μ₁ σ lam m ∧
      (1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam < 0 ∧
      (1 / 2) * σ ^ 2 * (m - 1) * m + μ₂ * m - lam < 0 := by
  intro μ₁ μ₂
  have hm0 : 0 < m := by linarith
  have hμ₂_lt_μ₁ : μ₂ < μ₁ := by dsimp [μ₁, μ₂]; nlinarith
  have hquad₂ : (1 / 2) * σ ^ 2 * m * (m - 1) + μ₂ * m - lam < 0 := by nlinarith
  have hden₁ : (1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam < 0 := by linarith
  have hden₂ : (1 / 2) * σ ^ 2 * (m - 1) * m + μ₂ * m - lam < 0 := by linarith
  have hζ_lt : particularCoeff μ₂ σ lam m < particularCoeff μ₁ σ lam m := by
    rw [particularCoeff_def, particularCoeff_def]
    set d₁ := (1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam
    set d₂ := (1 / 2) * σ ^ 2 * (m - 1) * m + μ₂ * m - lam
    have hd₂₁ : d₂ < d₁ := by dsimp [d₁, d₂]; nlinarith
    have hinv := one_div_lt_one_div_of_lt (by linarith : 0 < -d₁) (by linarith : -d₁ < -d₂)
    linarith
  exact ⟨charRootNeg_lt_zero μ₂ hσ.ne' hlam0, charRootPos_gt_of_quad_neg hσ.ne' hquad₁,
    particularCoeff_pos hden₂, hζ_lt, hden₁, hden₂⟩

/-- Positivity of `b` and formula for `b^m` under the quadratic bound. -/
theorem subcriticalThreshold_pos_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    let μ₁ := r - g₀ + (1 - α) * U₁
    let μ₂ := r - g₀ - (1 - α) * U₂
    let γ₂ := charRootPos μ₁ σ lam
    let bg₁ := charRootNeg μ₂ σ lam
    let ζ₁ := particularCoeff μ₁ σ lam m
    let ζ₂ := particularCoeff μ₂ σ lam m
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    0 < b ∧ b ^ m = bg₁ * γ₂ * k * (U₁ + U₂) /
        (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂)) := by
  intro μ₁ μ₂ γ₂ bg₁ ζ₁ ζ₂ b
  obtain ⟨hbg₁, hγ₂, _, hζ, _, _⟩ :=
    subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  have hm0 : 0 < m := by linarith
  have hnum : bg₁ * γ₂ * k * (U₁ + U₂) < 0 := by
    have h1 : bg₁ * γ₂ < 0 := mul_neg_of_neg_of_pos hbg₁ (by linarith)
    have h2 : 0 < k * (U₁ + U₂) := mul_pos hk (by linarith)
    nlinarith
  have hden : C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂) < 0 := by
    have h12 : C * lam * ((bg₁ - m) * (γ₂ - m)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hC hlam0) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    have h123 : C * lam * ((bg₁ - m) * (γ₂ - m)) * (ζ₁ - ζ₂) < 0 :=
      mul_neg_of_neg_of_pos h12 (sub_pos.mpr hζ)
    linarith
  set arg := bg₁ * γ₂ * k * (U₁ + U₂) / (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂))
  have harg : 0 < arg := div_pos_of_neg_of_neg hnum hden
  refine ⟨by dsimp [b]; rw [subcriticalThreshold_def]; exact Real.rpow_pos_of_pos harg _, ?_⟩
  dsimp [b]
  rw [subcriticalThreshold_def]
  change (arg ^ (1 / m)) ^ m = arg
  rw [← Real.rpow_mul harg.le, one_div_mul_cancel hm0.ne', Real.rpow_one]

/-- Positivity of the switching threshold `b` and explicit formula for `b^m`. -/
theorem subcriticalThreshold_pos {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    let μ₁ := r - g₀ + (1 - α) * U₁
    let μ₂ := r - g₀ - (1 - α) * U₂
    let γ₂ := charRootPos μ₁ σ lam
    let bg₁ := charRootNeg μ₂ σ lam
    let ζ₁ := particularCoeff μ₁ σ lam m
    let ζ₂ := particularCoeff μ₂ σ lam m
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    0 < b ∧ b ^ m = bg₁ * γ₂ * k * (U₁ + U₂) /
        (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂)) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

/-- `IsBoundedGrowthRate` variant of `subcriticalThreshold_pos`. -/
theorem subcriticalThreshold_pos_of_bounded {r g₀ σ U₁ U₂ α gBar₁ gBar₂ C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    0 < subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_bounded hr hU₁ hU₂ hα0 hα1 hg hm hlam
  exact (subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁).1

private lemma subcriticalCoeff₁_alg {C ζ₁ ζ₂ γ₂ bg₁ m k U₁ U₂ lam bγ : ℝ}
    (hC : C ≠ 0) (hlam : lam ≠ 0) (hbgm : bg₁ - m ≠ 0) (hγm : γ₂ - m ≠ 0)
    (hζ : ζ₁ - ζ₂ ≠ 0) (hbgγ : bg₁ - γ₂ ≠ 0) (hγbg : γ₂ - bg₁ ≠ 0) (hbγ : bγ ≠ 0) :
    (C * (ζ₁ - ζ₂) *
        (bg₁ * γ₂ * k * (U₁ + U₂) / (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂))) *
        (m - bg₁) + (bg₁ / lam) * k * (U₁ + U₂)) / (bγ * (bg₁ - γ₂)) * bγ =
      -(k * (U₁ + U₂) * (-bg₁) * m) / (lam * (γ₂ - m) * (γ₂ - bg₁)) := by
  field_simp
  ring

private lemma subcriticalCoeff₂_alg {C ζ₁ ζ₂ γ₂ bg₁ m k U₁ U₂ lam bbg : ℝ}
    (hC : C ≠ 0) (hlam : lam ≠ 0) (hbgm : bg₁ - m ≠ 0) (hmbg : m - bg₁ ≠ 0)
    (hγm : γ₂ - m ≠ 0) (hζ : ζ₁ - ζ₂ ≠ 0) (hbgγ : bg₁ - γ₂ ≠ 0)
    (hγbg : γ₂ - bg₁ ≠ 0) (hbbg : bbg ≠ 0) :
    (C * (ζ₁ - ζ₂) *
        (bg₁ * γ₂ * k * (U₁ + U₂) / (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂))) *
        (m - γ₂) + (γ₂ / lam) * k * (U₁ + U₂)) / (bbg * (bg₁ - γ₂)) * bbg =
      -(k * (U₁ + U₂) * γ₂ * m) / (lam * (m - bg₁) * (γ₂ - bg₁)) := by
  field_simp
  ring

/-- Factored identity for `A₁ * b^{γ₂}` under the quadratic bound. -/
theorem subcriticalCoeff₁_mul_rpow_eq_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m *
        subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ^
          charRootPos (r - g₀ + (1 - α) * U₁) σ lam =
      -(k * (U₁ + U₂) * (-charRootNeg (r - g₀ - (1 - α) * U₂) σ lam) * m) /
        (lam * (charRootPos (r - g₀ + (1 - α) * U₁) σ lam - m) *
          (charRootPos (r - g₀ + (1 - α) * U₁) σ lam -
            charRootNeg (r - g₀ - (1 - α) * U₂) σ lam)) := by
  set γ₂ := charRootPos (r - g₀ + (1 - α) * U₁) σ lam
  set bg₁ := charRootNeg (r - g₀ - (1 - α) * U₂) σ lam
  set b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨hbg₁, hγ₂, _, hζ, _, _⟩ :=
    subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  obtain ⟨hb_pos, hb_pow⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  rw [subcriticalCoeff₁_def]
  change ((C * (particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m -
      particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m) * b ^ m * (m - bg₁) +
      (bg₁ / lam) * k * (U₁ + U₂)) / (b ^ γ₂ * (bg₁ - γ₂))) * b ^ γ₂ = _
  rw [hb_pow]
  exact subcriticalCoeff₁_alg hC.ne' hlam0.ne' (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (Real.rpow_pos_of_pos hb_pos γ₂).ne'

/-- Factored identity for `A₂ * b^{bg₁}` under the quadratic bound. -/
theorem subcriticalCoeff₂_mul_rpow_eq_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m *
        subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ^
          charRootNeg (r - g₀ - (1 - α) * U₂) σ lam =
      -(k * (U₁ + U₂) * charRootPos (r - g₀ + (1 - α) * U₁) σ lam * m) /
        (lam * (m - charRootNeg (r - g₀ - (1 - α) * U₂) σ lam) *
          (charRootPos (r - g₀ + (1 - α) * U₁) σ lam -
            charRootNeg (r - g₀ - (1 - α) * U₂) σ lam)) := by
  set γ₂ := charRootPos (r - g₀ + (1 - α) * U₁) σ lam
  set bg₁ := charRootNeg (r - g₀ - (1 - α) * U₂) σ lam
  set b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨hbg₁, hγ₂, _, hζ, _, _⟩ :=
    subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  obtain ⟨hb_pos, hb_pow⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  rw [subcriticalCoeff₂_def]
  change ((C * (particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m -
      particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m) * b ^ m * (m - γ₂) +
      (γ₂ / lam) * k * (U₁ + U₂)) / (b ^ bg₁ * (bg₁ - γ₂))) * b ^ bg₁ = _
  rw [hb_pow]
  exact subcriticalCoeff₂_alg hC.ne' hlam0.ne' (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (Real.rpow_pos_of_pos hb_pos bg₁).ne'

/-- Simplified factored identity for `A₁ * b^{γ₂}`. -/
theorem subcriticalCoeff₁_mul_rpow_eq {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m *
        subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ^
          charRootPos (r - g₀ + (1 - α) * U₁) σ lam =
      -(k * (U₁ + U₂) * (-charRootNeg (r - g₀ - (1 - α) * U₂) σ lam) * m) /
        (lam * (charRootPos (r - g₀ + (1 - α) * U₁) σ lam - m) *
          (charRootPos (r - g₀ + (1 - α) * U₁) σ lam -
            charRootNeg (r - g₀ - (1 - α) * U₂) σ lam)) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcriticalCoeff₁_mul_rpow_eq_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

/-- Simplified factored identity for `A₂ * b^{bg₁}`. -/
theorem subcriticalCoeff₂_mul_rpow_eq {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m *
        subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ^
          charRootNeg (r - g₀ - (1 - α) * U₂) σ lam =
      -(k * (U₁ + U₂) * charRootPos (r - g₀ + (1 - α) * U₁) σ lam * m) /
        (lam * (m - charRootNeg (r - g₀ - (1 - α) * U₂) σ lam) *
          (charRootPos (r - g₀ + (1 - α) * U₁) σ lam -
            charRootNeg (r - g₀ - (1 - α) * U₂) σ lam)) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcriticalCoeff₂_mul_rpow_eq_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

/-- Strict negativity of `A₁` and `A₂` under the quadratic bound. -/
theorem subcriticalCoeffs_neg_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m < 0 ∧
      subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m < 0 := by
  set μ₁ := r - g₀ + (1 - α) * U₁
  set μ₂ := r - g₀ - (1 - α) * U₂
  set γ₂ := charRootPos μ₁ σ lam
  set bg₁ := charRootNeg μ₂ σ lam
  set b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨hbg₁, hγ₂, _, _, _, _⟩ := subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have h1 := subcriticalCoeff₁_mul_rpow_eq_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have h2 := subcriticalCoeff₂_mul_rpow_eq_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hm0 : 0 < m := by linarith
  have hprod₁_neg : subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m * b ^ γ₂ < 0 := by
    change _ * _ = -(k * (U₁ + U₂) * (-bg₁) * m) / (lam * (γ₂ - m) * (γ₂ - bg₁)) at h1
    rw [h1]
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos hk (by linarith)) (by linarith)) hm0))
      (mul_pos (mul_pos hlam0 (by linarith)) (by linarith))
  have hprod₂_neg : subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m * b ^ bg₁ < 0 := by
    change _ * _ = -(k * (U₁ + U₂) * γ₂ * m) / (lam * (m - bg₁) * (γ₂ - bg₁)) at h2
    rw [h2]
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos hk (by linarith)) (by linarith)) hm0))
      (mul_pos (mul_pos hlam0 (by linarith)) (by linarith))
  exact ⟨neg_of_mul_neg_left hprod₁_neg (Real.rpow_pos_of_pos hb_pos γ₂).le,
    neg_of_mul_neg_left hprod₂_neg (Real.rpow_pos_of_pos hb_pos bg₁).le⟩

/-- Strict negativity of the smooth-pasting coefficients `A₁ < 0` and `A₂ < 0`. -/
theorem subcriticalCoeffs_neg {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m < 0 ∧
      subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m < 0 := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcriticalCoeffs_neg_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

end Papers.arxiv_2512_15296
