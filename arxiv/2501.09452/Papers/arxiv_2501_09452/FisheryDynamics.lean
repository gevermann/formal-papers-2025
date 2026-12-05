/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. A. Otero, P. M. Suarez, C. Tasis, "Mid-term bio-economic optimization of
   multi-species fisheries", arXiv:2501.09452, https://arxiv.org/abs/2501.09452v1, DOI:
   https://doi.org/10.1016/j.apm.2018.09.032. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Multi-Species Bio-Economic Fishery Models and Optimal Control Formulation

Formalizes Section 2 and the multi-dimensional problem formulation of Section 3.1 of
L. Bayón, P. Fortuny Ayuso, P. J. García-Nieto, J. A. Otero, P. M. Suárez, and C. Tasis,
*Mid-term bio-economic optimization of multi-species fisheries* (`arXiv:2501.09452`,
*Applied Mathematical Modelling* 66 (2019), 548–561):

- Biological growth laws: Verhulst logistic growth, its unique maximum sustainable yield
  (`x_MSY = k / 2`), and the modified logistic and Gompertz generalizations.
- Economic revenue model: downward-sloping linear harvest price, stock-dependent power harvest
  cost, instantaneous net revenue, exact partial derivatives verifying natural economic
  monotonicity (`∂p/∂h < 0`, `∂c/∂h > 0`, `∂c/∂x < 0`), control concavity, and joint concavity
  in `(x, h)` for quadratic cost exponent `α = 2`.
- Multi-species interaction model: pairwise and triple power-law coupling `g_i` on arbitrary
  species dimension `n`, specialization to the three-species model and classical Lotka–Volterra
  reductions, and `C¹` regularity on the positive orthant.
- Finite-horizon fixed-endpoint optimal control problem (`Problem (18)`) on
  `EuclideanSpace ℝ (Fin n)` bridged directly to `Dynamics.IsPiecewiseAdmissibleProcess` and
  `Dynamics.bolzaCost`, instantiated on the three-species base case of Section 4.

## Main declarations

- `Papers.arxiv_2501_09452.logisticGrowth`,
  `Papers.arxiv_2501_09452.isMaxOn_logisticGrowth_half`,
  `Papers.arxiv_2501_09452.isMaxOn_logisticGrowth_half_Icc`,
  `Papers.arxiv_2501_09452.eq_half_of_isMaxOn_logisticGrowth`,
  `Papers.arxiv_2501_09452.strictConcaveOn_logisticGrowth`,
  `Papers.arxiv_2501_09452.modifiedLogisticGrowth`,
  `Papers.arxiv_2501_09452.gompertzGrowth`.
- `Papers.arxiv_2501_09452.harvestPrice`, `Papers.arxiv_2501_09452.harvestCost`,
  `Papers.arxiv_2501_09452.speciesRevenue`,
  `Papers.arxiv_2501_09452.speciesRevenue_eq_price_mul_sub_cost`,
  `Papers.arxiv_2501_09452.deriv_harvestPrice_lt_zero`,
  `Papers.arxiv_2501_09452.deriv_harvestCost_harvest_pos`,
  `Papers.arxiv_2501_09452.deriv_harvestCost_stock_lt_zero`,
  `Papers.arxiv_2501_09452.concaveOn_speciesRevenue_harvest`,
  `Papers.arxiv_2501_09452.strictConcaveOn_speciesRevenue_harvest`,
  `Papers.arxiv_2501_09452.concaveOn_speciesRevenue_sq`.
- `Papers.arxiv_2501_09452.MultiSpeciesParams`,
  `Papers.arxiv_2501_09452.speciesCoupling`,
  `Papers.arxiv_2501_09452.speciesCoupling_fin_three`,
  `Papers.arxiv_2501_09452.contDiffOn_speciesCoupling`,
  `Papers.arxiv_2501_09452.speciesGrowthRHS`.
- `Papers.arxiv_2501_09452.FisheryEconomics`,
  `Papers.arxiv_2501_09452.FisheryProblem`,
  `Papers.arxiv_2501_09452.discountedRevenue`,
  `Papers.arxiv_2501_09452.fisheryProfit`,
  `Papers.arxiv_2501_09452.fisheryProfit_eq_neg_bolzaCost`,
  `Papers.arxiv_2501_09452.inverseHarvestRate`,
  `Papers.arxiv_2501_09452.controlBox`,
  `Papers.arxiv_2501_09452.IsAdmissibleFisheryProcess`,
  `Papers.arxiv_2501_09452.baseCaseProblem`,
  `Papers.arxiv_2501_09452.baseCaseProblem_isWellPosed`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`):
  - Section 2.1 (`\label{Log1}`–`\label{Log3}`, `x_MSY = k / 2`):
    `logisticGrowth`, `isMaxOn_logisticGrowth_half`, `modifiedLogisticGrowth`, `gompertzGrowth`.
  - Section 2.2: `singleSpeciesRHS`.
  - Section 2.3:
    `harvestPrice`, `harvestCost`, `speciesRevenue`, `deriv_harvestPrice_lt_zero`,
    `deriv_harvestCost_harvest_pos`, `deriv_harvestCost_stock_lt_zero`.
  - Section 2.4 (`\label{DYN}`, `\label{SD1}`–`\label{SD3}`):
    `lotkaVolterraGrowth`, `energyConversionRate`, `MultiSpeciesParams`, `speciesCoupling`,
    `speciesCoupling_fin_three`, `speciesGrowthRHS`.
  - Section 2.5, Section 3.1, and Section 4.1
    (Tables I–II): `FisheryEconomics`, `FisheryProblem`, `discountedRevenue`,
    `fisheryProfit`, `inverseHarvestRate`, `IsAdmissibleFisheryProcess`, `baseCaseProblem`,
    `baseCaseProblem_isWellPosed`.

## Formalization notes

None in the model equations of Section 2; see `## Formalization Notes` in
`Papers/arxiv_2501_09452/README.md` for statement discrepancies in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set

/-! ### Biological growth models and maximum sustainable yield -/

section BiologicalGrowth

/-- Verhulst simple logistic growth function `r * x * (1 - x / k)`. -/
noncomputable def logisticGrowth (r k x : ℝ) : ℝ := r * x * (1 - x / k)

lemma logisticGrowth_def (r k : ℝ) :
    logisticGrowth r k = fun x ↦ r * x * (1 - x / k) := rfl

@[simp, grind =]
lemma logisticGrowth_apply (r k x : ℝ) :
    logisticGrowth r k x = r * x * (1 - x / k) := rfl

lemma logisticGrowth_zero (r k : ℝ) : logisticGrowth r k 0 = 0 := by simp

lemma logisticGrowth_self (r : ℝ) {k : ℝ} (hk : k ≠ 0) :
    logisticGrowth r k k = 0 := by simp [hk]

/-- Logistic growth is strictly positive on `(0, k)` whenever `0 < r` and `0 < k`. -/
theorem logisticGrowth_pos_of_mem_Ioo {r k x : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hx : x ∈ Ioo 0 k) : 0 < logisticGrowth r k x := by
  have h1 : 0 < 1 - x / k := sub_pos.mpr ((div_lt_one hk).mpr hx.2)
  exact mul_pos (mul_pos hr hx.1) h1

/-- Logistic growth is negative above carrying capacity `k` whenever `0 < r` and `0 < k`. -/
theorem logisticGrowth_neg_of_gt {r k x : ℝ} (hr : 0 < r) (hk : 0 < k) (hx : k < x) :
    logisticGrowth r k x < 0 := by
  have h1 : 1 - x / k < 0 := sub_neg.mpr ((one_lt_div hk).mpr hx)
  exact mul_neg_of_pos_of_neg (mul_pos hr (hk.trans hx)) h1

/-- Derivative of `logisticGrowth r k` at `x` is `r * (1 - 2 * x / k)` for `k ≠ 0`. -/
theorem hasDerivAt_logisticGrowth (r : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (logisticGrowth r k) (r * (1 - 2 * x / k)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ r * y) r x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul r
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y / k) (-(k⁻¹)) x := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / k) k⁻¹ x := by
      simpa only [one_div] using (hasDerivAt_id' x).div_const k
    simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).fun_sub hdiv
  have hm : HasDerivAt (logisticGrowth r k) (r * (1 - x / k) + r * x * -(k⁻¹)) x := by
    simpa only [logisticGrowth_def] using h1.fun_mul h2
  convert hm using 1
  field_simp [hk]
  ring

/-- `logisticGrowth r k` is `C¹` on `ℝ`. -/
theorem contDiff_logisticGrowth (r k : ℝ) : ContDiff ℝ 1 (logisticGrowth r k) := by
  have heq : logisticGrowth r k = fun x ↦ r * x * (1 - x / k) := rfl
  rw [heq]
  exact (contDiff_const.mul contDiff_id).mul (contDiff_const.sub (contDiff_id.div_const k))

/-- Maximum sustainable yield value `logisticGrowth r k (k / 2) = r * k / 4` (`k ≠ 0`). -/
theorem logisticGrowth_half_eq (r : ℝ) {k : ℝ} (hk : k ≠ 0) :
    logisticGrowth r k (k / 2) = r * k / 4 := by
  simp only [logisticGrowth_apply]
  field_simp [hk]
  ring

private lemma logisticGrowth_half_sub (r : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    logisticGrowth r k (k / 2) - logisticGrowth r k x = (r / k) * (x - k / 2) ^ 2 := by
  simp only [logisticGrowth_apply]
  field_simp [hk]
  ring

/-- **Maximum sustainable yield (MSY) bound.** For `0 ≤ r` and `0 < k`, `logisticGrowth r k`
attains its global upper bound at `x_MSY = k / 2`. -/
theorem logisticGrowth_le_half {r k : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (x : ℝ) :
    logisticGrowth r k x ≤ logisticGrowth r k (k / 2) := by
  have hdiff := logisticGrowth_half_sub r hk.ne' x
  have hnn : 0 ≤ (r / k) * (x - k / 2) ^ 2 := mul_nonneg (div_nonneg hr hk.le) (sq_nonneg _)
  linarith

/-- Global maximum sustainable yield at `x_MSY = k / 2`. -/
theorem isMaxOn_logisticGrowth_half {r k : ℝ} (hr : 0 ≤ r) (hk : 0 < k) :
    IsMaxOn (logisticGrowth r k) univ (k / 2) :=
  fun x _ ↦ logisticGrowth_le_half hr hk x

/-- Constrained maximum sustainable yield on `[xMin, xMax]` whenever `k / 2 ∈ [xMin, xMax]`. -/
theorem isMaxOn_logisticGrowth_half_Icc {r k xMin xMax : ℝ} (hr : 0 ≤ r) (hk : 0 < k)
    (hlo : xMin ≤ k / 2) (hhi : k / 2 ≤ xMax) :
    k / 2 ∈ Icc xMin xMax ∧ IsMaxOn (logisticGrowth r k) (Icc xMin xMax) (k / 2) :=
  ⟨⟨hlo, hhi⟩, fun x _ ↦ logisticGrowth_le_half hr hk x⟩

/-- Uniqueness of the MSY maximizer `k / 2` when `0 < r` and `0 < k`. -/
theorem eq_half_of_isMaxOn_logisticGrowth {r k x₀ : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hmax : IsMaxOn (logisticGrowth r k) univ x₀) : x₀ = k / 2 := by
  have hle : logisticGrowth r k (k / 2) ≤ logisticGrowth r k x₀ := hmax (mem_univ _)
  have hdiff := logisticGrowth_half_sub r hk.ne' x₀
  have hrk : 0 < r / k := div_pos hr hk
  have hsq : (x₀ - k / 2) ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Strict concavity of `logisticGrowth r k` on `ℝ` for `0 < r` and `0 < k`. -/
theorem strictConcaveOn_logisticGrowth {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    StrictConcaveOn ℝ univ (logisticGrowth r k) := by
  have hanti : StrictAnti (deriv (logisticGrowth r k)) := by
    intro x y hxy
    rw [(hasDerivAt_logisticGrowth r hk.ne' x).deriv,
      (hasDerivAt_logisticGrowth r hk.ne' y).deriv]
    have hlt : 2 * x / k < 2 * y / k := div_lt_div_of_pos_right (by linarith) hk
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hlt 1) hr
  exact hanti.strictConcaveOn_univ_of_deriv (contDiff_logisticGrowth r k).continuous

/-- Modified logistic growth function `r * x ^ γ * (1 - x / k)` (`γ > 1`). -/
noncomputable def modifiedLogisticGrowth (r k γ x : ℝ) : ℝ :=
  r * x ^ γ * (1 - x / k)

lemma modifiedLogisticGrowth_def (r k γ : ℝ) :
    modifiedLogisticGrowth r k γ = fun x ↦ r * x ^ γ * (1 - x / k) := rfl

@[simp, grind =]
lemma modifiedLogisticGrowth_apply (r k γ x : ℝ) :
    modifiedLogisticGrowth r k γ x = r * x ^ γ * (1 - x / k) := rfl

/-- Modified logistic growth is positive on `(0, k)` for `0 < r` and `0 < k`. -/
theorem modifiedLogisticGrowth_pos_of_mem_Ioo {r k γ x : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hx : x ∈ Ioo 0 k) : 0 < modifiedLogisticGrowth r k γ x := by
  have h1 : 0 < 1 - x / k := sub_pos.mpr ((div_lt_one hk).mpr hx.2)
  exact mul_pos (mul_pos hr (Real.rpow_pos_of_pos hx.1 γ)) h1

/-- Gompertz growth function `r * x * log (k / x)` (`0 < x`, `0 < k`). -/
noncomputable def gompertzGrowth (r k x : ℝ) : ℝ :=
  r * x * Real.log (k / x)

lemma gompertzGrowth_def (r k : ℝ) :
    gompertzGrowth r k = fun x ↦ r * x * Real.log (k / x) := rfl

@[simp, grind =]
lemma gompertzGrowth_apply (r k x : ℝ) :
    gompertzGrowth r k x = r * x * Real.log (k / x) := rfl

/-- Gompertz growth is positive on `(0, k)` for `0 < r`. -/
theorem gompertzGrowth_pos_of_mem_Ioo {r k x : ℝ} (hr : 0 < r)
    (hx : x ∈ Ioo 0 k) : 0 < gompertzGrowth r k x := by
  have hdiv : 1 < k / x := (one_lt_div hx.1).mpr hx.2
  exact mul_pos (mul_pos hr hx.1) (Real.log_pos hdiv)

/-- Single-species harvesting state right-hand side `logisticGrowth r k x - h`. -/
noncomputable def singleSpeciesRHS (r k x h : ℝ) : ℝ := logisticGrowth r k x - h

lemma singleSpeciesRHS_def (r k : ℝ) :
    singleSpeciesRHS r k = fun x h ↦ logisticGrowth r k x - h := rfl

@[simp, grind =]
lemma singleSpeciesRHS_apply (r k x h : ℝ) :
    singleSpeciesRHS r k x h = logisticGrowth r k x - h := rfl

end BiologicalGrowth

/-! ### Economic model: price, cost, net revenue, monotonicity, and concavity -/

section EconomicModel

/-- Harvest market price function `p(h) = p₀ - p₁ * h`. -/
def harvestPrice (p₀ p₁ h : ℝ) : ℝ := p₀ - p₁ * h

lemma harvestPrice_def (p₀ p₁ : ℝ) :
    harvestPrice p₀ p₁ = fun h ↦ p₀ - p₁ * h := rfl

@[simp, grind =]
lemma harvestPrice_apply (p₀ p₁ h : ℝ) :
    harvestPrice p₀ p₁ h = p₀ - p₁ * h := rfl

/-- Stock-dependent harvest cost function `c(x, h) = c * h ^ α / x`. -/
noncomputable def harvestCost (c α x h : ℝ) : ℝ := c * h ^ α / x

lemma harvestCost_def (c α : ℝ) :
    harvestCost c α = fun x h ↦ c * h ^ α / x := rfl

@[simp, grind =]
lemma harvestCost_apply (c α x h : ℝ) :
    harvestCost c α x h = c * h ^ α / x := rfl

/-- Instantaneous net harvest revenue `π(x, h) = p₀ * h - p₁ * h ^ 2 - c * h ^ α / x`. -/
noncomputable def speciesRevenue (p₀ p₁ c α x h : ℝ) : ℝ :=
  p₀ * h - p₁ * h ^ 2 - c * h ^ α / x

lemma speciesRevenue_def (p₀ p₁ c α : ℝ) :
    speciesRevenue p₀ p₁ c α = fun x h ↦ p₀ * h - p₁ * h ^ 2 - c * h ^ α / x := rfl

@[simp, grind =]
lemma speciesRevenue_apply (p₀ p₁ c α x h : ℝ) :
    speciesRevenue p₀ p₁ c α x h = p₀ * h - p₁ * h ^ 2 - c * h ^ α / x := rfl

/-- Equivalence `π(x, h) = p(h) * h - c(x, h)`. -/
theorem speciesRevenue_eq_price_mul_sub_cost (p₀ p₁ c α x h : ℝ) :
    speciesRevenue p₀ p₁ c α x h =
      harvestPrice p₀ p₁ h * h - harvestCost c α x h := by
  simp only [speciesRevenue_apply, harvestPrice_apply, harvestCost_apply]
  ring

/-- Derivative of price `p(h)` with respect to harvest `h` is `-p₁`. -/
theorem hasDerivAt_harvestPrice (p₀ p₁ h : ℝ) :
    HasDerivAt (harvestPrice p₀ p₁) (-p₁) h := by
  have hm : HasDerivAt (fun v : ℝ ↦ p₁ * v) p₁ h := by
    simpa only [mul_one] using (hasDerivAt_id' h).const_mul p₁
  have hs : HasDerivAt (harvestPrice p₀ p₁) (0 - p₁) h := by
    simpa only [harvestPrice_def] using (hasDerivAt_const h p₀).fun_sub hm
  simpa only [zero_sub] using hs

/-- Natural price condition `∂p/∂h < 0` when `0 < p₁`. -/
theorem deriv_harvestPrice_lt_zero (p₀ : ℝ) {p₁ : ℝ} (hp₁ : 0 < p₁) (h : ℝ) :
    deriv (harvestPrice p₀ p₁) h < 0 := by
  rw [(hasDerivAt_harvestPrice p₀ p₁ h).deriv]
  linarith

/-- Derivative of `h ↦ harvestCost c α x h` at `h` (`h ≠ 0 ∨ 1 ≤ α`). -/
theorem hasDerivAt_harvestCost_harvest (c α x h : ℝ) (hh : h ≠ 0 ∨ 1 ≤ α) :
    HasDerivAt (fun v ↦ harvestCost c α x v) (c * α * h ^ (α - 1) / x) h := by
  have hd := (((Real.hasDerivAt_rpow_const hh).const_mul c).div_const x)
  convert hd using 1
  · ext v; simp [harvestCost_apply]
  · ring

/-- Natural cost monotonicity in harvest `∂c/∂h > 0` for `0 < c`, `0 < α`, `0 < x`, `0 < h`. -/
theorem deriv_harvestCost_harvest_pos {c α x h : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hx : 0 < x) (hh : 0 < h) :
    0 < deriv (fun v ↦ harvestCost c α x v) h := by
  rw [(hasDerivAt_harvestCost_harvest c α x h (Or.inl hh.ne')).deriv]
  exact div_pos (mul_pos (mul_pos hc hα) (Real.rpow_pos_of_pos hh (α - 1))) hx

/-- Derivative of `x ↦ harvestCost c α x h` at `x ≠ 0`. -/
theorem hasDerivAt_harvestCost_stock (c α : ℝ) {x : ℝ} (hx : x ≠ 0) (h : ℝ) :
    HasDerivAt (fun y ↦ harvestCost c α y h) (-(c * h ^ α / x ^ 2)) x := by
  have hd := ((hasDerivAt_id' x).inv hx).const_mul (c * h ^ α)
  convert hd using 1
  · ext y; simp [harvestCost_apply, div_eq_mul_inv]
  · ring

/-- Natural cost monotonicity in stock `∂c/∂x < 0` for `0 < c`, `0 < x`, `0 < h`. -/
theorem deriv_harvestCost_stock_lt_zero {c : ℝ} (hc : 0 < c) (α : ℝ) {x h : ℝ}
    (hx : 0 < x) (hh : 0 < h) :
    deriv (fun y ↦ harvestCost c α y h) x < 0 := by
  rw [(hasDerivAt_harvestCost_stock c α hx.ne' h).deriv]
  have hpos : 0 < c * h ^ α / x ^ 2 :=
    div_pos (mul_pos hc (Real.rpow_pos_of_pos hh α)) (sq_pos_of_pos hx)
  linarith

/-- Partial derivative of revenue `π(x, h)` with respect to stock `x ≠ 0`. -/
theorem hasDerivAt_speciesRevenue_stock (p₀ p₁ c α : ℝ) {x : ℝ} (hx : x ≠ 0) (h : ℝ) :
    HasDerivAt (fun y ↦ speciesRevenue p₀ p₁ c α y h) (c * h ^ α / x ^ 2) x := by
  have hc := (hasDerivAt_const x (p₀ * h - p₁ * h ^ 2)).fun_sub
    (hasDerivAt_harvestCost_stock c α hx h)
  simpa only [zero_sub, neg_neg, speciesRevenue_apply, harvestCost_apply] using hc

/-- Partial derivative of revenue `π(x, h)` with respect to harvest `h` (`h ≠ 0 ∨ 1 ≤ α`). -/
theorem hasDerivAt_speciesRevenue_harvest (p₀ p₁ c α x h : ℝ) (hh : h ≠ 0 ∨ 1 ≤ α) :
    HasDerivAt (fun v ↦ speciesRevenue p₀ p₁ c α x v)
      (p₀ - 2 * p₁ * h - c * α * h ^ (α - 1) / x) h := by
  have ha : HasDerivAt (fun v : ℝ ↦ p₀ * v) p₀ h := by
    simpa only [mul_one] using (hasDerivAt_id' h).const_mul p₀
  have hb : HasDerivAt (fun v : ℝ ↦ p₁ * v ^ 2) (2 * p₁ * h) h := by
    have hsq := (hasDerivAt_pow 2 h).const_mul p₁
    convert hsq using 1
    ring
  have h1 := ha.fun_sub hb
  simpa only [speciesRevenue_apply, harvestCost_apply] using
    h1.fun_sub (hasDerivAt_harvestCost_harvest c α x h hh)

/-- Joint `C¹` regularity of `(x, h) ↦ speciesRevenue p₀ p₁ c α x h` on `(0, ∞) × ℝ` when
`1 ≤ α`. -/
theorem contDiffOn_speciesRevenue_prod (p₀ p₁ c : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ speciesRevenue p₀ p₁ c α q.1 q.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hrpow : ContDiff ℝ 1 (fun u : ℝ ↦ u ^ α) :=
    Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hα)
  have hfst : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.1) := contDiff_fst
  have hsnd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.2) := contDiff_snd
  have hlin : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ p₀ * q.2 - p₁ * q.2 ^ 2)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    ((contDiff_const.mul hsnd).sub (contDiff_const.mul (hsnd.pow 2))).contDiffOn
  have hcost : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ c * q.2 ^ α / q.1)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    (contDiff_const.mul (hrpow.comp hsnd)).contDiffOn.div hfst.contDiffOn fun q hq ↦ hq.1.ne'
  exact (hlin.sub hcost).congr fun q _ ↦ rfl

/-- Concavity of `h ↦ speciesRevenue p₀ p₁ c α x h` on `[0, ∞)` when `0 ≤ p₁`, `0 ≤ c`,
`1 ≤ α`, and `0 < x`. -/
theorem concaveOn_speciesRevenue_harvest {p₀ p₁ c α x : ℝ} (hp₁ : 0 ≤ p₁) (hc : 0 ≤ c)
    (hα : 1 ≤ α) (hx : 0 < x) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun h ↦ speciesRevenue p₀ p₁ c α x h) := by
  have h1 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun h ↦ p₀ * h) :=
    (LinearMap.mul ℝ ℝ p₀).concaveOn (convex_Ici 0)
  have h2 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun h ↦ -(p₁ * h ^ 2)) :=
    ((convexOn_pow 2).smul hp₁).neg
  have h3 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun h ↦ -(c / x * h ^ α)) :=
    ((convexOn_rpow hα).smul (div_nonneg hc hx.le)).neg
  have hsum := (h1.add h2).add h3
  convert hsum using 1
  ext h
  simp only [speciesRevenue_apply, Pi.add_apply]
  ring

/-- Strict concavity of `h ↦ speciesRevenue p₀ p₁ c α x h` on `[0, ∞)` when `0 < p₁`, `0 ≤ c`,
`1 ≤ α`, and `0 < x`. -/
theorem strictConcaveOn_speciesRevenue_harvest {p₀ p₁ c α x : ℝ} (hp₁ : 0 < p₁) (hc : 0 ≤ c)
    (hα : 1 ≤ α) (hx : 0 < x) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun h ↦ speciesRevenue p₀ p₁ c α x h) := by
  have hquad : StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun h ↦ p₀ * h - p₁ * h ^ 2) := by
    have h1 : ConcaveOn ℝ univ (fun h : ℝ ↦ p₀ * h) :=
      (LinearMap.mul ℝ ℝ p₀).concaveOn convex_univ
    have h2 : StrictConcaveOn ℝ univ (fun h : ℝ ↦ -(p₁ * h ^ 2)) := by
      have hderiv : StrictAnti (deriv fun h : ℝ ↦ -(p₁ * h ^ 2)) := by
        intro u v huv
        have hd (w : ℝ) : HasDerivAt (fun z : ℝ ↦ -(p₁ * z ^ 2)) (-2 * p₁ * w) w := by
          convert ((hasDerivAt_pow 2 w).const_mul p₁).neg using 1
          ring
        rw [(hd u).deriv, (hd v).deriv]
        nlinarith
      have hcont : Continuous (fun h : ℝ ↦ -(p₁ * h ^ 2)) :=
        (continuous_const.mul (continuous_pow 2)).neg
      exact hderiv.strictConcaveOn_univ_of_deriv hcont
    exact (h1.add_strictConcaveOn h2).subset (subset_univ _) (convex_Ici 0)
  have hcost : ConcaveOn ℝ (Ici (0 : ℝ)) (fun h ↦ -(c / x * h ^ α)) :=
    ((convexOn_rpow hα).smul (div_nonneg hc hx.le)).neg
  convert hquad.add_concaveOn hcost using 1
  ext h
  simp only [speciesRevenue_apply, Pi.add_apply]
  ring

/-- Joint concavity of `(x, h) ↦ speciesRevenue p₀ p₁ c 2 x h` on `(0, ∞) × ℝ` when
`0 ≤ p₁` and `0 ≤ c` (from perspective convexity of `h ^ 2 / x`). -/
theorem concaveOn_speciesRevenue_sq {p₀ p₁ c : ℝ} (hp₁ : 0 ≤ p₁) (hc : 0 ≤ c) :
    ConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
      (fun q : ℝ × ℝ ↦ speciesRevenue p₀ p₁ c 2 q.1 q.2) := by
  refine ⟨(convex_Ioi 0).prod convex_univ, ?_⟩
  rintro ⟨x₁, h₁⟩ hx₁ ⟨x₂, h₂⟩ hx₂ a b ha hb hab
  have hx₁p : 0 < x₁ := hx₁.1
  have hx₂p : 0 < x₂ := hx₂.1
  have hcomb_pos : 0 < a * x₁ + b * x₂ := by
    rcases eq_or_lt_of_le ha with rfl | hap
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]
      exact hx₂p
    · exact add_pos_of_pos_of_nonneg (mul_pos hap hx₁p) (mul_nonneg hb hx₂p.le)
  have hpersp : (a * h₁ + b * h₂) ^ 2 / (a * x₁ + b * x₂) ≤
      a * (h₁ ^ 2 / x₁) + b * (h₂ ^ 2 / x₂) := by
    rw [div_le_iff₀ hcomb_pos]
    have hdiff :
        (a * (h₁ ^ 2 / x₁) + b * (h₂ ^ 2 / x₂)) * (a * x₁ + b * x₂) - (a * h₁ + b * h₂) ^ 2 =
          a * b * (h₁ * x₂ - h₂ * x₁) ^ 2 / (x₁ * x₂) := by
      field_simp [hx₁p.ne', hx₂p.ne']
      rw [show a = 1 - b by linarith]
      ring
    have hnn : 0 ≤ a * b * (h₁ * x₂ - h₂ * x₁) ^ 2 / (x₁ * x₂) :=
      div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (mul_pos hx₁p hx₂p).le
    linarith
  have hquad : (a * h₁ + b * h₂) ^ 2 ≤ a * h₁ ^ 2 + b * h₂ ^ 2 := by
    have hdiff : a * h₁ ^ 2 + b * h₂ ^ 2 - (a * h₁ + b * h₂) ^ 2 =
        a * b * (h₁ - h₂) ^ 2 := by
      rw [show a = 1 - b by linarith]
      ring
    have hnn : 0 ≤ a * b * (h₁ - h₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, speciesRevenue_apply, Real.rpow_two]
  have h1 : c * (a * h₁ + b * h₂) ^ 2 / (a * x₁ + b * x₂) ≤
      a * (c * h₁ ^ 2 / x₁) + b * (c * h₂ ^ 2 / x₂) := by
    have hm := mul_le_mul_of_nonneg_left hpersp hc
    calc c * (a * h₁ + b * h₂) ^ 2 / (a * x₁ + b * x₂)
      _ = c * ((a * h₁ + b * h₂) ^ 2 / (a * x₁ + b * x₂)) := by ring
      _ ≤ c * (a * (h₁ ^ 2 / x₁) + b * (h₂ ^ 2 / x₂)) := hm
      _ = a * (c * h₁ ^ 2 / x₁) + b * (c * h₂ ^ 2 / x₂) := by ring
  have h2 : p₁ * (a * h₁ + b * h₂) ^ 2 ≤ a * (p₁ * h₁ ^ 2) + b * (p₁ * h₂ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hquad hp₁]
  linarith

end EconomicModel

/-! ### Multi-species interaction model and optimal control problem -/

section MultiSpeciesModel

/-- Classical linear Lotka–Volterra per-capita interaction growth `(∑ j, a i j * x j) * x i`. -/
noncomputable def lotkaVolterraGrowth {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (∑ j : Fin n, a i j * x j) * x i

/-- Energy conversion rate `m_{ji} = -a_{ji} / a_{ij}` from prey `i` to predator `j`. -/
noncomputable def energyConversionRate {n : ℕ} (a : Fin n → Fin n → ℝ) (j i : Fin n) : ℝ :=
  -(a j i / a i j)

/-- Parameters of the `n`-species logistic and nonlinear pairwise/triple interaction model. -/
@[ext]
structure MultiSpeciesParams (n : ℕ) where
  /-- Intrinsic logistic growth rates `r_i`. -/
  r : Fin n → ℝ
  /-- Carrying capacities `k_i`. -/
  k : Fin n → ℝ
  /-- Pairwise interaction coefficients `c_{ij}`. -/
  c₂ : Fin n → Fin n → ℝ
  /-- Self-catalysis exponents `β_{ij}` in pairwise terms. -/
  β₂ : Fin n → Fin n → ℝ
  /-- Partner convexity exponents `γ_{ij}` in pairwise terms. -/
  γ₂ : Fin n → Fin n → ℝ
  /-- Triple interaction coefficients `c_{ijk}` (`j < k`, `j ≠ i ≠ k`). -/
  c₃ : Fin n → Fin n → Fin n → ℝ
  /-- Self-catalysis exponents `β_{ijk}` in triple terms. -/
  β₃ : Fin n → Fin n → Fin n → ℝ
  /-- Partner convexity exponents `γ_{ijk}` in triple terms. -/
  γ₃ : Fin n → Fin n → Fin n → ℝ

/-- Positivity of biological intrinsic growth rates and carrying capacities. -/
def MultiSpeciesParams.IsPositive {n : ℕ} (M : MultiSpeciesParams n) : Prop :=
  ∀ i : Fin n, 0 < M.r i ∧ 0 < M.k i

/-- Pure inter-species competition condition (`c_{ij} ≥ 0`, `c_{ijk} ≥ 0`). -/
def MultiSpeciesParams.IsPureCompetition {n : ℕ} (M : MultiSpeciesParams n) : Prop :=
  (∀ i j : Fin n, j ≠ i → 0 ≤ M.c₂ i j) ∧
    (∀ i j k : Fin n, j < k → j ≠ i → k ≠ i → 0 ≤ M.c₃ i j k)

/-- Predator-prey sign condition: predators have nonpositive interaction coefficients and prey have
nonnegative interaction coefficients. -/
def MultiSpeciesParams.IsPredatorPrey {n : ℕ} (M : MultiSpeciesParams n)
    (isPredator : Fin n → Bool) : Prop :=
  ∀ i : Fin n,
    (isPredator i = true →
      (∀ j : Fin n, j ≠ i → M.c₂ i j ≤ 0) ∧
      (∀ j k : Fin n, j < k → j ≠ i → k ≠ i → M.c₃ i j k ≤ 0)) ∧
    (isPredator i = false →
      (∀ j : Fin n, j ≠ i → 0 ≤ M.c₂ i j) ∧
      (∀ j k : Fin n, j < k → j ≠ i → k ≠ i → 0 ≤ M.c₃ i j k))

/-- Multi-species nonlinear coupling function `g_i(x)` of Equation `(14)`. -/
noncomputable def speciesCoupling {n : ℕ} (M : MultiSpeciesParams n)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
    M.c₂ i j * (x i) ^ (M.β₂ i j) * (x j) ^ (M.γ₂ i j)) +
  ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
    M.c₃ i j k * (x i) ^ (M.β₃ i j k) * (x j) ^ (M.γ₃ i j k) * (x k) ^ (M.γ₃ i k j)

lemma speciesCoupling_def {n : ℕ} (M : MultiSpeciesParams n) :
    speciesCoupling M = fun x i ↦
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        M.c₂ i j * (x i) ^ (M.β₂ i j) * (x j) ^ (M.γ₂ i j)) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
        M.c₃ i j k * (x i) ^ (M.β₃ i j k) * (x j) ^ (M.γ₃ i j k) * (x k) ^ (M.γ₃ i k j) :=
  rfl

@[simp, grind =]
lemma speciesCoupling_apply {n : ℕ} (M : MultiSpeciesParams n) (x : Fin n → ℝ) (i : Fin n) :
    speciesCoupling M x i =
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        M.c₂ i j * (x i) ^ (M.β₂ i j) * (x j) ^ (M.γ₂ i j)) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
        M.c₃ i j k * (x i) ^ (M.β₃ i j k) * (x j) ^ (M.γ₃ i j k) * (x k) ^ (M.γ₃ i k j) :=
  rfl

/-- Exact three-species expansion of `speciesCoupling` matching Equations `(15)`–`(17)`. -/
theorem speciesCoupling_fin_three (M : MultiSpeciesParams 3) (x : Fin 3 → ℝ) :
    speciesCoupling M x 0 =
      M.c₂ 0 1 * (x 0) ^ (M.β₂ 0 1) * (x 1) ^ (M.γ₂ 0 1) +
      M.c₂ 0 2 * (x 0) ^ (M.β₂ 0 2) * (x 2) ^ (M.γ₂ 0 2) +
      M.c₃ 0 1 2 * (x 0) ^ (M.β₃ 0 1 2) * (x 1) ^ (M.γ₃ 0 1 2) * (x 2) ^ (M.γ₃ 0 2 1) ∧
    speciesCoupling M x 1 =
      M.c₂ 1 0 * (x 1) ^ (M.β₂ 1 0) * (x 0) ^ (M.γ₂ 1 0) +
      M.c₂ 1 2 * (x 1) ^ (M.β₂ 1 2) * (x 2) ^ (M.γ₂ 1 2) +
      M.c₃ 1 0 2 * (x 1) ^ (M.β₃ 1 0 2) * (x 0) ^ (M.γ₃ 1 0 2) * (x 2) ^ (M.γ₃ 1 2 0) ∧
    speciesCoupling M x 2 =
      M.c₂ 2 0 * (x 2) ^ (M.β₂ 2 0) * (x 0) ^ (M.γ₂ 2 0) +
      M.c₂ 2 1 * (x 2) ^ (M.β₂ 2 1) * (x 1) ^ (M.γ₂ 2 1) +
      M.c₃ 2 0 1 * (x 2) ^ (M.β₃ 2 0 1) * (x 0) ^ (M.γ₃ 2 0 1) * (x 1) ^ (M.γ₃ 2 1 0) := by
  simp only [speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_three, Fin.lt_def]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Classical pairwise quadratic reduction when `β₂ = γ₂ = 1` and `c₃ = 0`. -/
theorem speciesCoupling_classical_pairwise {n : ℕ} (M : MultiSpeciesParams n)
    (hβ : ∀ i j, M.β₂ i j = 1) (hγ : ∀ i j, M.γ₂ i j = 1)
    (hc₃ : ∀ i j k, M.c₃ i j k = 0) (x : Fin n → ℝ) (i : Fin n) :
    speciesCoupling M x i =
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), M.c₂ i j * x j) * x i := by
  simp only [speciesCoupling_apply, hβ, hγ, hc₃, Real.rpow_one, zero_mul, Finset.sum_const_zero,
    add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma contDiffAt_coord_rpow {n : ℕ} (j : Fin n) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x j ≠ 0) :
    ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (y j) ^ p) x := by
  have hproj : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) j).contDiff
  exact (Real.contDiffAt_rpow_const_of_ne hx).comp x hproj.contDiffAt

/-- `C¹` regularity of `speciesCoupling M · i` on the positive stock orthant `{x | ∀ j, 0 < x j}`.
-/
theorem contDiffOn_speciesCoupling {n : ℕ} (M : MultiSpeciesParams n) (i : Fin n) :
    ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ speciesCoupling M x.ofLp i)
      {x : EuclideanSpace ℝ (Fin n) | ∀ j, 0 < x j} := by
  intro x hx
  have hpair : ∀ j : Fin n,
      ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
        M.c₂ i j * (y i) ^ (M.β₂ i j) * (y j) ^ (M.γ₂ i j)) x := fun j ↦
    ((contDiffAt_const.mul (contDiffAt_coord_rpow i (M.β₂ i j) (hx i).ne')).mul
      (contDiffAt_coord_rpow j (M.γ₂ i j) (hx j).ne'))
  have htriple : ∀ j k : Fin n,
      ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
        M.c₃ i j k * (y i) ^ (M.β₃ i j k) * (y j) ^ (M.γ₃ i j k) * (y k) ^ (M.γ₃ i k j)) x :=
    fun j k ↦
      (((contDiffAt_const.mul (contDiffAt_coord_rpow i (M.β₃ i j k) (hx i).ne')).mul
        (contDiffAt_coord_rpow j (M.γ₃ i j k) (hx j).ne')).mul
        (contDiffAt_coord_rpow k (M.γ₃ i k j) (hx k).ne'))
  have hsum₂ : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        M.c₂ i j * (y i) ^ (M.β₂ i j) * (y j) ^ (M.γ₂ i j)) x :=
    ContDiffAt.sum fun j _ ↦ hpair j
  have hsum₃ : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
        M.c₃ i j k * (y i) ^ (M.β₃ i j k) * (y j) ^ (M.γ₃ i j k) *
          (y k) ^ (M.γ₃ i k j)) x :=
    ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ htriple j k
  have htot := (hsum₂.add hsum₃).contDiffWithinAt (s := {x | ∀ j, 0 < x j})
  simpa only [speciesCoupling_apply] using htot

/-- Multi-species harvesting state ODE right-hand side `f_{l,i}(x_i) - g_i(x) - h_i`
(Equation `(13)`). -/
noncomputable def speciesGrowthRHS {n : ℕ} (M : MultiSpeciesParams n)
    (x h : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    logisticGrowth (M.r i) (M.k i) (x i) - speciesCoupling M x.ofLp i - h i

lemma speciesGrowthRHS_def {n : ℕ} (M : MultiSpeciesParams n) :
    speciesGrowthRHS M = fun x h ↦
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
        logisticGrowth (M.r i) (M.k i) (x i) - speciesCoupling M x.ofLp i - h i := rfl

@[simp, grind =]
lemma speciesGrowthRHS_apply {n : ℕ} (M : MultiSpeciesParams n)
    (x h : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    speciesGrowthRHS M x h i =
      logisticGrowth (M.r i) (M.k i) (x i) - speciesCoupling M x.ofLp i - h i := rfl

/-- Economic parameters `(p₀, p₁, c, α)` for `n` harvested species. -/
@[ext]
structure FisheryEconomics (n : ℕ) where
  /-- Base stock price `p_{0,i}`. -/
  p₀ : Fin n → ℝ
  /-- Demand slope `p_{1,i}`. -/
  p₁ : Fin n → ℝ
  /-- Cost coefficient `c_i`. -/
  c : Fin n → ℝ
  /-- Harvest cost exponent `α_i`. -/
  α : Fin n → ℝ

/-- Positivity of all economic parameters `(p₀, p₁, c, α)`. -/
def FisheryEconomics.IsPositive {n : ℕ} (E : FisheryEconomics n) : Prop :=
  ∀ i : Fin n, 0 < E.p₀ i ∧ 0 < E.p₁ i ∧ 0 < E.c i ∧ 0 < E.α i

/-- Complete specification of the multi-species finite-horizon fixed-endpoint fishery control
problem (`Problem (18)`). -/
@[ext]
structure FisheryProblem (n : ℕ) where
  /-- Biological multi-species interaction parameters. -/
  bio : MultiSpeciesParams n
  /-- Economic price and cost parameters. -/
  econ : FisheryEconomics n
  /-- Optimization horizon `T`. -/
  horizon : ℝ
  /-- Economic discount rate `δ`. -/
  δ : ℝ
  /-- Fixed initial stock vector `x₀`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Fixed terminal target stock vector `x_T`. -/
  xT : EuclideanSpace ℝ (Fin n)
  /-- Coordinatewise harvest lower bounds `h_{i,min}`. -/
  hMin : EuclideanSpace ℝ (Fin n)
  /-- Coordinatewise harvest upper bounds `h_{i,max}`. -/
  hMax : EuclideanSpace ℝ (Fin n)

/-- Standing well-posedness assumptions for a `FisheryProblem n`. -/
def FisheryProblem.IsWellPosed {n : ℕ} (P : FisheryProblem n) : Prop :=
  0 < P.horizon ∧ 0 < P.δ ∧ P.bio.IsPositive ∧ P.econ.IsPositive ∧
    (∀ i : Fin n, 1 ≤ P.econ.α i) ∧ (∀ i : Fin n, P.hMin i ≤ P.hMax i)

/-- Instantaneous discounted total profit `(∑ i, π_i(x_i, h_i)) * exp (-δ * t)`. -/
noncomputable def discountedRevenue {n : ℕ} (E : FisheryEconomics n) (δ t : ℝ)
    (x h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, speciesRevenue (E.p₀ i) (E.p₁ i) (E.c i) (E.α i) (x i) (h i)) *
    Real.exp (-δ * t)

lemma discountedRevenue_def {n : ℕ} (E : FisheryEconomics n) (δ : ℝ) :
    discountedRevenue E δ = fun t x h ↦
      (∑ i : Fin n, speciesRevenue (E.p₀ i) (E.p₁ i) (E.c i) (E.α i) (x i) (h i)) *
        Real.exp (-δ * t) := rfl

@[simp, grind =]
lemma discountedRevenue_apply {n : ℕ} (E : FisheryEconomics n) (δ t : ℝ)
    (x h : EuclideanSpace ℝ (Fin n)) :
    discountedRevenue E δ t x h =
      (∑ i : Fin n, speciesRevenue (E.p₀ i) (E.p₁ i) (E.c i) (E.α i) (x i) (h i)) *
        Real.exp (-δ * t) := rfl

/-- Total discounted profit functional `∫₀ᵀ ∑ i, π_i(x_i(t), h_i(t)) e^{-δt} dt`. -/
noncomputable def fisheryProfit {n : ℕ} (E : FisheryEconomics n) (δ T : ℝ)
    (x h : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in (0 : ℝ)..T, discountedRevenue E δ t (x t) (h t)

lemma fisheryProfit_def {n : ℕ} (E : FisheryEconomics n) (δ T : ℝ)
    (x h : ℝ → EuclideanSpace ℝ (Fin n)) :
    fisheryProfit E δ T x h = ∫ t in (0 : ℝ)..T, discountedRevenue E δ t (x t) (h t) := rfl

/-- Exact negation bridge between `fisheryProfit` (maximization) and `Dynamics.bolzaCost`
(minimization with zero terminal cost). -/
theorem fisheryProfit_eq_neg_bolzaCost {n : ℕ} (E : FisheryEconomics n) (δ T : ℝ)
    (x h : ℝ → EuclideanSpace ℝ (Fin n)) :
    fisheryProfit E δ T x h =
      -bolzaCost (fun t y v ↦ -discountedRevenue E δ t y v) (fun _ ↦ 0) 0 T x h := by
  simp only [fisheryProfit_def, bolzaCost_apply, intervalIntegral.integral_neg, add_zero, neg_neg]

/-- Inverse dynamics harvesting map `G_i(x, ẋ_i) = f_{l,i}(x_i) - g_i(x) - ẋ_i` solving the
state ODE for the control `h_i`. -/
noncomputable def inverseHarvestRate {n : ℕ} (M : MultiSpeciesParams n)
    (x : EuclideanSpace ℝ (Fin n)) (dx : ℝ) (i : Fin n) : ℝ :=
  logisticGrowth (M.r i) (M.k i) (x i) - speciesCoupling M x.ofLp i - dx

lemma inverseHarvestRate_def {n : ℕ} (M : MultiSpeciesParams n) :
    inverseHarvestRate M = fun x dx i ↦
      logisticGrowth (M.r i) (M.k i) (x i) - speciesCoupling M x.ofLp i - dx := rfl

@[simp, grind =]
lemma inverseHarvestRate_apply {n : ℕ} (M : MultiSpeciesParams n)
    (x : EuclideanSpace ℝ (Fin n)) (dx : ℝ) (i : Fin n) :
    inverseHarvestRate M x dx i =
      logisticGrowth (M.r i) (M.k i) (x i) - speciesCoupling M x.ofLp i - dx := rfl

/-- Equivalence `h_i = inverseHarvestRate M x dx i ↔ dx = speciesGrowthRHS M x h i`. -/
theorem eq_inverseHarvestRate_iff {n : ℕ} (M : MultiSpeciesParams n)
    (x h : EuclideanSpace ℝ (Fin n)) (dx : ℝ) (i : Fin n) :
    h i = inverseHarvestRate M x dx i ↔ dx = speciesGrowthRHS M x h i := by
  simp only [inverseHarvestRate_apply, speciesGrowthRHS_apply]
  constructor <;> intro eq <;> linarith

/-- Rectangular box constraint set `∏ i, [h_{i,min}, h_{i,max}]` in `EuclideanSpace ℝ (Fin n)`.
-/
def controlBox {n : ℕ} (hMin hMax : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∀ i : Fin n, hMin i ≤ u i ∧ u i ≤ hMax i}

lemma controlBox_def {n : ℕ} (hMin hMax : EuclideanSpace ℝ (Fin n)) :
    controlBox hMin hMax = {u | ∀ i : Fin n, hMin i ≤ u i ∧ u i ≤ hMax i} := rfl

@[simp, grind =]
lemma mem_controlBox_iff {n : ℕ} {hMin hMax u : EuclideanSpace ℝ (Fin n)} :
    u ∈ controlBox hMin hMax ↔ ∀ i : Fin n, hMin i ≤ u i ∧ u i ≤ hMax i :=
  Iff.rfl

/-- Convexity of `controlBox hMin hMax` in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_controlBox {n : ℕ} (hMin hMax : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (controlBox hMin hMax) := by
  intro u hu v hv a b ha hb hab i
  have hui := hu i
  have hvi := hv i
  have hmin_eq : hMin i = a * hMin i + b * hMin i := by linear_combination hMin i * hab.symm
  have hmax_eq : hMax i = a * hMax i + b * hMax i := by linear_combination hMax i * hab.symm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hui.1 ha, mul_le_mul_of_nonneg_left hvi.1 hb],
    by linarith [mul_le_mul_of_nonneg_left hui.2 ha, mul_le_mul_of_nonneg_left hvi.2 hb]⟩

/-- Admissible trajectory-control pair for `P : FisheryProblem n`: a piecewise admissible control
process on `EuclideanSpace ℝ (Fin n)` with `x(0) = x₀`, `x(T) = xT`, and `u(t) ∈ controlBox`. -/
def IsAdmissibleFisheryProcess {n : ℕ} (P : FisheryProblem n)
    (x u : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsPiecewiseAdmissibleProcess (fun _ y v ↦ speciesGrowthRHS P.bio y v)
    (fun t y v ↦ -discountedRevenue P.econ P.δ t y v)
    (controlBox P.hMin P.hMax) 0 P.horizon P.x₀ x u ∧
    x P.horizon = P.xT

lemma isAdmissibleFisheryProcess_def {n : ℕ} (P : FisheryProblem n)
    (x u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleFisheryProcess P x u =
      (IsPiecewiseAdmissibleProcess (fun _ y v ↦ speciesGrowthRHS P.bio y v)
        (fun t y v ↦ -discountedRevenue P.econ P.δ t y v)
        (controlBox P.hMin P.hMax) 0 P.horizon P.x₀ x u ∧
        x P.horizon = P.xT) := rfl

@[simp, grind =]
lemma isAdmissibleFisheryProcess_iff {n : ℕ} {P : FisheryProblem n}
    {x u : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsAdmissibleFisheryProcess P x u ↔
      IsPiecewiseAdmissibleProcess (fun _ y v ↦ speciesGrowthRHS P.bio y v)
        (fun t y v ↦ -discountedRevenue P.econ P.δ t y v)
        (controlBox P.hMin P.hMax) 0 P.horizon P.x₀ x u ∧
        x P.horizon = P.xT := Iff.rfl

/-- A piecewise-`C¹` state trajectory `x` paired with
`u t i = inverseHarvestRate P.bio (x t) (deriv x t i) i` yields an
`IsAdmissibleFisheryProcess` whenever `u t ∈ controlBox` and the revenue integrand is
interval-integrable. -/
theorem IsAdmissibleFisheryProcess.of_isPiecewiseC1On {n : ℕ} {P : FisheryProblem n}
    (hT : 0 ≤ P.horizon) {x u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_init : x 0 = P.x₀) (hx_term : x P.horizon = P.xT)
    (hx_pw : TauCeti.IsPiecewiseC1On x 0 P.horizon)
    (hu_mem : ∀ t ∈ Icc 0 P.horizon, u t ∈ controlBox P.hMin P.hMax)
    (hL_int : IntervalIntegrable (fun t ↦ -discountedRevenue P.econ P.δ t (x t) (u t))
      volume 0 P.horizon)
    {F : Finset ℝ}
    (hode : ∀ t ∈ Ioo 0 P.horizon \ (F : Set ℝ),
      ∀ i : Fin n, u t i = inverseHarvestRate P.bio (x t) (deriv x t i) i) :
    IsAdmissibleFisheryProcess P x u := by
  refine ⟨IsPiecewiseAdmissibleProcess.of_isPiecewiseC1On hT hx_init hx_pw hu_mem hL_int
    (F := F) fun t ht ↦ ?_, hx_term⟩
  ext i
  exact (eq_inverseHarvestRate_iff P.bio (x t) (u t) (deriv x t i) i).mp (hode t ht i)

end MultiSpeciesModel

/-! ### Three-species base-case parameters and well-posedness (Section 4, Tables I–II) -/

section BaseCaseInstance

/-- Three-species biological interaction parameters from Table II of Section 4.1. -/
noncomputable def baseCaseParams : MultiSpeciesParams 3 where
  r := ![0.5, 0.3, 0.2]
  k := ![1000, 700, 600]
  c₂ := fun i j ↦
    match i.val, j.val with
    | 0, 1 => 2e-4
    | 0, 2 => 3e-5
    | 1, 0 => 1e-5
    | 1, 2 => 2e-5
    | 2, 0 => 1e-4
    | 2, 1 => 1e-4
    | _, _ => 0
  β₂ := fun i j ↦ if i.val = 0 ∧ j.val = 2 then 1.2 else 1.0
  γ₂ := fun i j ↦
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then
      1.1 + (if i.val = 1 ∧ j.val = 2 then 0.1 else 0)
    else 1.0
  c₃ := fun i j k ↦
    match i.val, j.val, k.val with
    | 0, 1, 2 => 1e-8
    | 1, 0, 2 => 1e-7
    | _, _, _ => 0
  β₃ := fun i j k ↦
    match i.val, j.val, k.val with
    | 0, 1, 2 => 0.9
    | 1, 0, 2 => 1.0
    | _, _, _ => 0
  γ₃ := fun i j k ↦
    match i.val, j.val, k.val with
    | 0, 1, 2 => 1.1
    | 0, 2, 1 => 1.2
    | 1, 0, 2 => 1.0
    | 1, 2, 0 => 1.0
    | _, _, _ => 0

/-- Three-species economic price and cost parameters from Table I of Section 4.1. -/
noncomputable def baseCaseEconomics : FisheryEconomics 3 where
  p₀ := ![0.9, 1.9, 2.8]
  p₁ := ![0.01, 0.02, 0.03]
  c := ![75, 85, 60]
  α := ![1.1, 1.2, 1.4]

/-- Complete three-species mid-term bio-economic optimization problem of Example 1
(`T = 10`, `δ = 0.05`, `x₀ = (150, 250, 150)`, `x_T = (500, 500, 200)`, `u_i ∈ [0, 25]`). -/
noncomputable def baseCaseProblem : FisheryProblem 3 where
  bio := baseCaseParams
  econ := baseCaseEconomics
  horizon := 10
  δ := 0.05
  x₀ := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![150, 250, 150]
  xT := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![500, 500, 200]
  hMin := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 0]
  hMax := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![25, 25, 25]

/-- `baseCaseProblem` satisfies all standing well-posedness assumptions (`IsWellPosed`). -/
theorem baseCaseProblem_isWellPosed : baseCaseProblem.IsWellPosed := by
  refine ⟨by norm_num [baseCaseProblem], by norm_num [baseCaseProblem], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [baseCaseProblem, baseCaseParams]
  · intro i; fin_cases i <;> norm_num [baseCaseProblem, baseCaseEconomics]
  · intro i; fin_cases i <;> norm_num [baseCaseProblem, baseCaseEconomics]
  · intro i; fin_cases i <;> norm_num [baseCaseProblem]

/-- `baseCaseParams` is a pure inter-species competition model (`c_{ij} ≥ 0`, `c_{ijk} ≥ 0`). -/
theorem baseCaseParams_isPureCompetition : baseCaseParams.IsPureCompetition := by
  refine ⟨fun i j _ ↦ ?_, fun i j k _ _ _ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [baseCaseParams]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [baseCaseParams]

/-- Every species in `baseCaseEconomics` has strictly concave harvest revenue on `[0, ∞)` at any
positive stock level `0 < x`. -/
theorem baseCase_speciesRevenue_strictConcaveOn (i : Fin 3) {x : ℝ} (hx : 0 < x) :
    StrictConcaveOn ℝ (Ici (0 : ℝ))
      (fun h ↦ speciesRevenue (baseCaseEconomics.p₀ i) (baseCaseEconomics.p₁ i)
        (baseCaseEconomics.c i) (baseCaseEconomics.α i) x h) := by
  have hecon := baseCaseProblem_isWellPosed.2.2.2.1 i
  have hα := baseCaseProblem_isWellPosed.2.2.2.2.1 i
  exact strictConcaveOn_speciesRevenue_harvest hecon.2.1 hecon.2.2.1.le hα hx

end BaseCaseInstance

end Papers.arxiv_2501_09452
