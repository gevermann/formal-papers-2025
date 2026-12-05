module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14876.Model
public import Papers.arxiv_2509_14876.ExamplesCore

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_14876.AlleePopulation
import Papers.arxiv_2509_14876.EquilibriumDichotomy
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# CES Production, Section 4 Numerical Simulations, and Capital Blow-Up

Formalization of the CES production example, Section 4 stable and blow-up numerical regimes,
Case II convergence without Inada conditions, and capital blow-up effect from Section 4 of
Wang and Shikhman (*"Ramsey model of optimal growth with Allee effect"*, `arXiv:2509.14876v1`),
under standard Lean axioms:

1. **CES production (`cesProd`)**:
   Verification of `NeoclassicalProduction`, derivative and strict concavity of
   `f(k) = (α * k ^ τ + (1 - α)) ^ (1 / τ)`, sharp Ramsey steady-state existence for
   `0 < τ < 1` (`y > α ^ (1 / τ)`) and `τ < 0` (`0 < y < α ^ (1 / τ)`), Solow steady-state
   existence for `0 < τ < 1` (`m > α ^ (1 / τ)`), and the explicit formula
   `avgMinusMarg_cesProd_eq`.
2. **Section 4 simulation parameters and steady-state comparisons**:
   Definitions `section4CESProd`, `section4RamseyParams`, `section4StableAlleeParams`, and
   `section4BlowupAlleeParams`, existence of Solow and Ramsey steady states in both regimes,
   `k_{∞, 0} < k_{∞, -r}`, `c_{∞, 0} < c_{∞, -r}`, `D_x < 0`, and Case II convergence
   `section4_ramsey_tendsto_steadyState_caseII`.
3. **Capital blow-up effect**:
   General divergence theorem `capital_tendsto_atTop_of_r_gt_delta` when `R.δ < A.r` and
   `L t₀ < A.N`, specialized to `section4_blowup`.

## Source correspondence

* `AIMS_template.tex`: Section 4, CES numerical simulations and
  blow-up effect.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2509_14876

/-! ## Section 4: CES Production, Simulation Regimes, and Blow-Up Effect -/

private def cesF (α τ K L : ℝ) : ℝ :=
  if 0 < τ then
    if 0 ≤ K ∧ 0 ≤ L then (α * K ^ τ + (1 - α) * L ^ τ) ^ (1 / τ) else 0
  else
    if 0 < K ∧ 0 < L then (α * K ^ τ + (1 - α) * L ^ τ) ^ (1 / τ) else 0

private theorem cesF_one_of_pos {α τ k : ℝ} (hk : 0 < k) :
    cesF α τ k 1 = (α * k ^ τ + (1 - α)) ^ (1 / τ) := by
  by_cases hτ : 0 < τ <;> simp [cesF, hτ, hk, hk.le]

private theorem ces_core_homog {α τ a K L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0)
    (ha : 0 < a) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    (α * (a * K) ^ τ + (1 - α) * (a * L) ^ τ) ^ (1 / τ) =
      a * (α * K ^ τ + (1 - α) * L ^ τ) ^ (1 / τ) := by
  have hsum : 0 ≤ α * K ^ τ + (1 - α) * L ^ τ :=
    add_nonneg (mul_nonneg hα0.le (rpow_nonneg hK _))
      (mul_nonneg (sub_nonneg.mpr hα1.le) (rpow_nonneg hL _))
  rw [Real.mul_rpow ha.le hK, Real.mul_rpow ha.le hL,
    show α * (a ^ τ * K ^ τ) + (1 - α) * (a ^ τ * L ^ τ) =
      a ^ τ * (α * K ^ τ + (1 - α) * L ^ τ) by ring,
    Real.mul_rpow (rpow_nonneg ha.le _) hsum, ← Real.rpow_mul ha.le,
    mul_one_div_cancel hτ0, Real.rpow_one]

private theorem ces_split_mul {α τ k : ℝ} (hk : 0 < k) :
    α * k ^ τ + (1 - α) = k ^ τ * (α + (1 - α) * k ^ (-τ)) := by
  have hpow : k ^ τ * k ^ (-τ) = 1 := by rw [← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero]
  linear_combination -(1 - α) * hpow

private theorem ces_perCapita_neg_eq {α τ k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0)
    (hτ : ¬ 0 < τ) (hk : 0 ≤ k) :
    cesF α τ k 1 = k * (α + (1 - α) * k ^ (-τ)) ^ (1 / τ) := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · simp [cesF, hτ]
  · rw [cesF_one_of_pos hk_pos, ces_split_mul hk_pos,
      Real.mul_rpow (rpow_pos_of_pos hk_pos _).le (add_nonneg hα0.le
        (mul_nonneg (sub_nonneg.mpr hα1.le) (rpow_nonneg hk_pos.le _))),
      ← Real.rpow_mul hk_pos.le, mul_one_div_cancel hτ0, Real.rpow_one]

private theorem ces_deriv_eq_neg_rpow {α τ k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0)
    (hk : 0 < k) :
    α * (α * k ^ τ + (1 - α)) ^ (1 / τ - 1) * k ^ (τ - 1) =
      α * (α + (1 - α) * k ^ (-τ)) ^ (1 / τ - 1) := by
  rw [ces_split_mul hk, Real.mul_rpow (rpow_pos_of_pos hk _).le
    (add_pos hα0 (mul_pos (sub_pos.mpr hα1) (rpow_pos_of_pos hk _))).le]
  have hk_comb : (k ^ τ) ^ (1 / τ - 1) * k ^ (τ - 1) = 1 := by
    rw [← Real.rpow_mul hk.le, ← Real.rpow_add hk,
      show τ * (1 / τ - 1) + (τ - 1) = 0 by field_simp [hτ0]; ring, Real.rpow_zero]
  linear_combination α * (α + (1 - α) * k ^ (-τ)) ^ (1 / τ - 1) * hk_comb

private theorem ces_hasDerivAt_aux {α τ k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0)
    (hk : 0 < k) :
    HasDerivAt (fun x : ℝ ↦ cesF α τ x 1)
      (α * (α * k ^ τ + (1 - α)) ^ (1 / τ - 1) * k ^ (τ - 1)) k := by
  have hg_pos : 0 < α * k ^ τ + (1 - α) :=
    add_pos (mul_pos hα0 (rpow_pos_of_pos hk _)) (sub_pos.mpr hα1)
  have h1 : HasDerivAt (fun x : ℝ ↦ α * x ^ τ + (1 - α)) (α * (τ * k ^ (τ - 1))) k :=
    ((Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_mul α).add_const (1 - α)
  have hd : HasDerivAt (fun x : ℝ ↦ (α * x ^ τ + (1 - α)) ^ (1 / τ))
      (α * (α * k ^ τ + (1 - α)) ^ (1 / τ - 1) * k ^ (τ - 1)) k := by
    refine (h1.rpow_const (Or.inl hg_pos.ne')).congr_deriv ?_
    calc
      _ = (1 / τ * τ) * (α * (α * k ^ τ + (1 - α)) ^ (1 / τ - 1) * k ^ (τ - 1)) := by ring
      _ = _ := by rw [one_div_mul_cancel hτ0, one_mul]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hk] with x hx; exact cesF_one_of_pos hx

private theorem ces_deriv2_hasDerivAt_aux {α τ k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0)
    (hk : 0 < k) :
    HasDerivAt (fun x : ℝ ↦ α * (α + (1 - α) * x ^ (-τ)) ^ (1 / τ - 1))
      (-(α * (1 - α) * (1 - τ) * (α + (1 - α) * k ^ (-τ)) ^ (1 / τ - 2) *
        k ^ (-τ - 1))) k := by
  have hh_pos : 0 < α + (1 - α) * k ^ (-τ) :=
    add_pos hα0 (mul_pos (sub_pos.mpr hα1) (rpow_pos_of_pos hk _))
  have h1 : HasDerivAt (fun x : ℝ ↦ α + (1 - α) * x ^ (-τ))
      ((1 - α) * ((-τ) * k ^ (-τ - 1))) k :=
    ((Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_mul (1 - α)).const_add α
  refine ((h1.rpow_const (Or.inl hh_pos.ne')).const_mul α).congr_deriv ?_
  have hcoeff : (1 / τ - 1) * (-τ) = -(1 - τ) := by field_simp [hτ0]
  rw [show (1 : ℝ) / τ - 1 - 1 = 1 / τ - 2 by ring]
  linear_combination α * (1 - α) * (α + (1 - α) * k ^ (-τ)) ^ (1 / τ - 2) * k ^ (-τ - 1) * hcoeff

private theorem ces_deriv_eventuallyEq {α τ k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0)
    (hk : 0 < k) :
    (deriv fun x : ℝ ↦ cesF α τ x 1) =ᶠ[𝓝 k]
      fun x : ℝ ↦ α * (α + (1 - α) * x ^ (-τ)) ^ (1 / τ - 1) := by
  filter_upwards [Ioi_mem_nhds hk] with x hx
  rw [(ces_hasDerivAt_aux hα0 hα1 hτ0 hx).deriv]
  exact ces_deriv_eq_neg_rpow hα0 hα1 hτ0 hx

/-- Constant elasticity of substitution (CES) constant-returns-to-scale production function
`F(K, L) = (α * K ^ τ + (1 - α) * L ^ τ) ^ (1 / τ)` for `0 < α < 1`, `τ ≠ 0`, `τ < 1`. -/
def cesProd (α τ : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0) (hτ1 : τ < 1) :
    NeoclassicalProduction where
  F := cesF α τ
  homog_one := by
    intro a K L ha hK hL
    by_cases hτ : 0 < τ
    · simp only [cesF, hτ, ↓reduceIte, mul_nonneg ha.le hK, mul_nonneg ha.le hL, hK, hL, and_self]
      exact ces_core_homog hα0 hα1 hτ0 ha hK hL
    · by_cases hKL : 0 < K ∧ 0 < L
      · simp only [cesF, hτ, ↓reduceIte, mul_pos ha hKL.1, mul_pos ha hKL.2, hKL.1, hKL.2,
          and_self]
        exact ces_core_homog hα0 hα1 hτ0 ha hK hL
      · have haKL : ¬(0 < a * K ∧ 0 < a * L) := fun ⟨h1, h2⟩ ↦
          hKL ⟨pos_of_mul_pos_right h1 ha.le, pos_of_mul_pos_right h2 ha.le⟩
        simp [cesF, hτ, hKL, haKL]
  continuousOn_perCapita := by
    by_cases hτ : 0 < τ
    · have hbase : Continuous (fun k : ℝ ↦ α * k ^ τ + (1 - α)) :=
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hτ.le)).add continuous_const
      have hcont : ContinuousOn (fun k : ℝ ↦ (α * k ^ τ + (1 - α)) ^ (1 / τ)) (Ici 0) :=
        hbase.continuousOn.rpow_const fun k hk ↦ Or.inl (by
          have h1 : 0 ≤ α * k ^ τ := mul_nonneg hα0.le (rpow_nonneg (mem_Ici.mp hk) _)
          linarith [sub_pos.mpr hα1])
      exact hcont.congr fun k hk ↦ by simp [cesF, hτ, mem_Ici.mp hk]
    · have hτ_neg : τ < 0 := lt_of_le_of_ne (not_lt.mp hτ) hτ0
      have hpow : Continuous (fun k : ℝ ↦ α + (1 - α) * k ^ (-τ)) :=
        continuous_const.add (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (neg_pos.mpr hτ_neg).le))
      have hcont : ContinuousOn (fun k : ℝ ↦ k * (α + (1 - α) * k ^ (-τ)) ^ (1 / τ)) (Ici 0) :=
        continuousOn_id.mul (hpow.continuousOn.rpow_const fun k hk ↦ Or.inl (by
          have h1 : 0 ≤ (1 - α) * k ^ (-τ) :=
            mul_nonneg (sub_nonneg.mpr hα1.le) (rpow_nonneg (mem_Ici.mp hk) _)
          linarith))
      exact hcont.congr fun k hk ↦ ces_perCapita_neg_eq hα0 hα1 hτ0 hτ (mem_Ici.mp hk)
  nonneg_zero := by dsimp only [cesF]; split_ifs <;> positivity
  differentiableOn_perCapita := fun _ hk ↦
    (ces_hasDerivAt_aux hα0 hα1 hτ0 (mem_Ioi.mp hk)).differentiableAt.differentiableWithinAt
  deriv_pos := by
    intro k hk; rw [(ces_hasDerivAt_aux hα0 hα1 hτ0 hk).deriv]
    exact mul_pos (mul_pos hα0 (rpow_pos_of_pos (add_pos (mul_pos hα0 (rpow_pos_of_pos hk _))
      (sub_pos.mpr hα1)) _)) (rpow_pos_of_pos hk _)
  differentiableOn_deriv := DifferentiableOn.congr (fun _ hk ↦
    (ces_deriv2_hasDerivAt_aux hα0 hα1 hτ0 (mem_Ioi.mp hk)).differentiableAt
      |>.differentiableWithinAt) fun _ hk ↦
    (ces_deriv_eventuallyEq hα0 hα1 hτ0 (mem_Ioi.mp hk)).eq_of_nhds
  deriv2_neg := by
    intro k hk
    rw [((ces_deriv2_hasDerivAt_aux hα0 hα1 hτ0 hk).congr_of_eventuallyEq
      (ces_deriv_eventuallyEq hα0 hα1 hτ0 hk)).deriv]
    exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos (mul_pos hα0 (sub_pos.mpr hα1))
      (sub_pos.mpr hτ1)) (rpow_pos_of_pos (add_pos hα0 (mul_pos (sub_pos.mpr hα1)
      (rpow_pos_of_pos hk _))) _)) (rpow_pos_of_pos hk _))

/-- Per-capita output of `cesProd` for `k > 0`:
`f(k) = (α * k ^ τ + (1 - α)) ^ (1 / τ)`. -/
theorem perCapitaOutput_cesProd_of_pos {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ0 : τ ≠ 0) (hτ1 : τ < 1) {k : ℝ} (hk : 0 < k) :
    perCapitaOutput (cesProd α τ hα0 hα1 hτ0 hτ1) k = (α * k ^ τ + (1 - α)) ^ (1 / τ) := by
  rw [perCapitaOutput_apply]; exact cesF_one_of_pos hk

/-- Pointwise derivative of `perCapitaOutput (cesProd ...)` for `k > 0`:
`f'(k) = α * (α * k ^ τ + (1 - α)) ^ (1 / τ - 1) * k ^ (τ - 1)`. -/
theorem hasDerivAt_cesProd {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0) (hτ1 : τ < 1)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (perCapitaOutput (cesProd α τ hα0 hα1 hτ0 hτ1))
      (α * (α * k ^ τ + (1 - α)) ^ (1 / τ - 1) * k ^ (τ - 1)) k := by
  refine (ces_hasDerivAt_aux (α := α) (τ := τ) hα0 hα1 hτ0 hk).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hk] with x hx
  rw [perCapitaOutput_cesProd_of_pos hα0 hα1 hτ0 hτ1 hx, cesF_one_of_pos hx]

/-- Value of `deriv (perCapitaOutput (cesProd ...)) k` for `k > 0`. -/
theorem deriv_perCapitaOutput_cesProd {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ0 : τ ≠ 0) (hτ1 : τ < 1) {k : ℝ} (hk : 0 < k) :
    deriv (perCapitaOutput (cesProd α τ hα0 hα1 hτ0 hτ1)) k =
      α * (α * k ^ τ + (1 - α)) ^ (1 / τ - 1) * k ^ (τ - 1) :=
  (hasDerivAt_cesProd hα0 hα1 hτ0 hτ1 hk).deriv

/-- Strict negativity of `f''(k)` for `cesProd` on `(0, ∞)`. -/
theorem deriv2_perCapitaOutput_cesProd_neg {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ0 : τ ≠ 0) (hτ1 : τ < 1) {k : ℝ} (hk : 0 < k) :
    deriv (deriv (perCapitaOutput (cesProd α τ hα0 hα1 hτ0 hτ1))) k < 0 :=
  deriv2_perCapitaOutput_neg (cesProd α τ hα0 hα1 hτ0 hτ1) hk

private theorem ces_alpha_pow_rel {α τ : ℝ} (hα0 : 0 < α) (hτ0 : τ ≠ 0) (hτ1 : τ < 1) :
    α * α ^ (1 / τ - 1) = α ^ (1 / τ) ∧ (α ^ (1 / τ - 1)) ^ (τ / (1 - τ)) = α :=
  ⟨by conv_lhs => arg 1; rw [← Real.rpow_one α]
      rw [← Real.rpow_add hα0, add_sub_cancel],
   by rw [← Real.rpow_mul hα0.le,
     show (1 / τ - 1) * (τ / (1 - τ)) = 1 by field_simp [hτ0, (sub_pos.mpr hτ1).ne'],
     Real.rpow_one]⟩

/-- When `τ < 0`, the CES marginal product is strictly bounded above by `α ^ (1 / τ)` on
`(0, ∞)`. -/
theorem deriv_perCapitaOutput_cesProd_lt_of_neg {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ_neg : τ < 0) {k : ℝ} (hk : 0 < k) :
    deriv (perCapitaOutput (cesProd α τ hα0 hα1 hτ_neg.ne (hτ_neg.trans zero_lt_one))) k <
      α ^ (1 / τ) := by
  rw [deriv_perCapitaOutput_cesProd _ _ _ _ hk, ces_deriv_eq_neg_rpow hα0 hα1 hτ_neg.ne hk]
  have hexp_neg : 1 / τ - 1 < 0 := by linarith [div_neg_of_pos_of_neg zero_lt_one hτ_neg]
  have hlt_base : α < α + (1 - α) * k ^ (-τ) := by
    linarith [mul_pos (sub_pos.mpr hα1) (rpow_pos_of_pos hk (-τ))]
  linarith [mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hα0 hlt_base hexp_neg) hα0,
    (ces_alpha_pow_rel hα0 hτ_neg.ne (hτ_neg.trans zero_lt_one)).1]

private theorem existsUnique_ramseySteadyState_cesProd_aux {α τ y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0) (hτ1 : τ < 1)
    (hy0 : 0 < y) (h_alpha_lt : α < (y / α) ^ (τ / (1 - τ))) :
    ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput (cesProd α τ hα0 hα1 hτ0 hτ1)) k = y := by
  set P := cesProd α τ hα0 hα1 hτ0 hτ1
  set w := ((y / α) ^ (τ / (1 - τ)) - α) / (1 - α)
  have hw_pos : 0 < w := div_pos (sub_pos.mpr h_alpha_lt) (sub_pos.mpr hα1)
  set k := w ^ (-1 / τ)
  have hk_pos : 0 < k := rpow_pos_of_pos hw_pos _
  have hderiv_k : deriv (perCapitaOutput P) k = y := by
    rw [deriv_perCapitaOutput_cesProd hα0 hα1 hτ0 hτ1 hk_pos,
      ces_deriv_eq_neg_rpow hα0 hα1 hτ0 hk_pos,
      show k ^ (-τ) = w by
        rw [← Real.rpow_mul hw_pos.le, show (-1 / τ) * (-τ) = 1 by field_simp [hτ0],
          Real.rpow_one],
      show α + (1 - α) * w = (y / α) ^ (τ / (1 - τ)) by
        dsimp [w]; field_simp [(sub_pos.mpr hα1).ne']; ring,
      ← Real.rpow_mul (div_pos hy0 hα0).le,
      show (τ / (1 - τ)) * (1 / τ - 1) = 1 by field_simp [hτ0, (sub_pos.mpr hτ1).ne'],
      Real.rpow_one, mul_div_cancel₀ _ hα0.ne']
  exact ⟨k, ⟨hk_pos, hderiv_k⟩, fun _ ⟨hk', heq⟩ ↦
    eq_of_deriv_perCapitaOutput_eq P hk' hk_pos heq hderiv_k⟩

/-- When `0 < τ < 1`, for every `y > α ^ (1 / τ)`, there exists a unique `k > 0` solving
`deriv (perCapitaOutput (cesProd ...)) k = y`. -/
theorem existsUnique_ramseySteadyState_cesProd_of_pos {α τ y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hy : α ^ (1 / τ) < y) :
    ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput (cesProd α τ hα0 hα1 hτ0.ne' hτ1)) k = y := by
  have hy0 : 0 < y := (rpow_pos_of_pos hα0 _).trans hy
  obtain ⟨h1, h2⟩ := ces_alpha_pow_rel hα0 hτ0.ne' hτ1
  have hlt1 : α ^ (1 / τ - 1) < y / α := by rw [lt_div_iff₀ hα0, mul_comm, h1]; exact hy
  have hlt2 := Real.rpow_lt_rpow (rpow_pos_of_pos hα0 _).le hlt1 (div_pos hτ0 (sub_pos.mpr hτ1))
  rw [h2] at hlt2
  exact existsUnique_ramseySteadyState_cesProd_aux hα0 hα1 hτ0.ne' hτ1 hy0 hlt2

/-- When `τ < 0`, for every `y ∈ (0, α ^ (1 / τ))`, there exists a unique `k > 0` solving
`deriv (perCapitaOutput (cesProd ...)) k = y`. -/
theorem existsUnique_ramseySteadyState_cesProd_of_neg {α τ y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ_neg : τ < 0) (hy0 : 0 < y) (hy : y < α ^ (1 / τ)) :
    ∃! k : ℝ, 0 < k ∧
      deriv (perCapitaOutput (cesProd α τ hα0 hα1 hτ_neg.ne (hτ_neg.trans zero_lt_one))) k = y := by
  have hτ1 : τ < 1 := hτ_neg.trans zero_lt_one
  obtain ⟨h1, h2⟩ := ces_alpha_pow_rel hα0 hτ_neg.ne hτ1
  have hlt1 : y / α < α ^ (1 / τ - 1) := by rw [div_lt_iff₀ hα0, mul_comm, h1]; exact hy
  have hlt2 := Real.rpow_lt_rpow_of_neg (div_pos hy0 hα0) hlt1
    (div_neg_of_neg_of_pos hτ_neg (sub_pos.mpr hτ1))
  rw [h2] at hlt2
  exact existsUnique_ramseySteadyState_cesProd_aux hα0 hα1 hτ_neg.ne hτ1 hy0 hlt2

/-- Sharp existence and uniqueness of modified golden-rule steady states for CES production:
`y > α ^ (1 / τ)` when `0 < τ < 1`, and `0 < y < α ^ (1 / τ)` when `τ < 0`. -/
theorem existsUnique_ramseySteadyState_cesProd {α τ y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0) (hτ1 : τ < 1)
    (hy : if 0 < τ then α ^ (1 / τ) < y else 0 < y ∧ y < α ^ (1 / τ)) :
    ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput (cesProd α τ hα0 hα1 hτ0 hτ1)) k = y := by
  by_cases hτ : 0 < τ
  · simp only [hτ, ↓reduceIte] at hy
    exact existsUnique_ramseySteadyState_cesProd_of_pos hα0 hα1 hτ hτ1 hy
  · simp only [hτ, ↓reduceIte] at hy
    exact existsUnique_ramseySteadyState_cesProd_of_neg hα0 hα1
      (lt_of_le_of_ne (not_lt.mp hτ) hτ0) hy.1 hy.2

/-- Domain-parameterized existence and uniqueness of `k_{∞, ν}` for CES production. -/
theorem existsUnique_ramseySteadyState_cesProd_params {α τ : ℝ} (R : RamseyParams) (ν : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0) (hτ1 : τ < 1)
    (hy : if 0 < τ then α ^ (1 / τ) < R.ρ + R.δ + ν
      else 0 < R.ρ + R.δ + ν ∧ R.ρ + R.δ + ν < α ^ (1 / τ)) :
    ∃! k : ℝ, 0 < k ∧ deriv (perCapitaOutput (cesProd α τ hα0 hα1 hτ0 hτ1)) k = R.ρ + R.δ + ν :=
  existsUnique_ramseySteadyState_cesProd hα0 hα1 hτ0 hτ1 hy

/-- When `0 < τ < 1`, for every `m > α ^ (1 / τ)`, there exists a unique `k > 0` solving
`perCapitaOutput (cesProd ...) k / k = m`. -/
theorem existsUnique_solowSteadyState_cesProd_of_pos {α τ m : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hm : α ^ (1 / τ) < m) :
    ∃! k : ℝ, 0 < k ∧ perCapitaOutput (cesProd α τ hα0 hα1 hτ0.ne' hτ1) k / k = m := by
  have hm0 : 0 < m := (rpow_pos_of_pos hα0 _).trans hm
  have h_alpha_lt : α < m ^ τ := by
    have h1 := Real.rpow_lt_rpow (rpow_pos_of_pos hα0 _).le hm hτ0
    rwa [← Real.rpow_mul hα0.le, one_div_mul_cancel hτ0.ne', Real.rpow_one] at h1
  set P := cesProd α τ hα0 hα1 hτ0.ne' hτ1
  set w := (m ^ τ - α) / (1 - α)
  have hw_pos : 0 < w := div_pos (sub_pos.mpr h_alpha_lt) (sub_pos.mpr hα1)
  set k := w ^ (-1 / τ)
  have hk_pos : 0 < k := rpow_pos_of_pos hw_pos _
  have hdiv_k : perCapitaOutput P k / k = m := by
    have hu_pos : 0 < α + (1 - α) * k ^ (-τ) :=
      add_pos hα0 (mul_pos (sub_pos.mpr hα1) (rpow_pos_of_pos hk_pos _))
    rw [perCapitaOutput_cesProd_of_pos hα0 hα1 hτ0.ne' hτ1 hk_pos, ces_split_mul hk_pos,
      Real.mul_rpow (rpow_pos_of_pos hk_pos _).le hu_pos.le,
      ← Real.rpow_mul hk_pos.le, mul_one_div_cancel hτ0.ne', Real.rpow_one,
      mul_div_cancel_left₀ _ hk_pos.ne',
      show k ^ (-τ) = w by
        rw [← Real.rpow_mul hw_pos.le, show (-1 / τ) * (-τ) = 1 by field_simp [hτ0.ne'],
          Real.rpow_one],
      show α + (1 - α) * w = m ^ τ by dsimp [w]; field_simp [(sub_pos.mpr hα1).ne']; ring,
      ← Real.rpow_mul hm0.le, mul_one_div_cancel hτ0.ne', Real.rpow_one]
  exact ⟨k, ⟨hk_pos, hdiv_k⟩, fun _ ⟨hk', heq⟩ ↦
    eq_of_perCapitaOutput_div_eq P hk' hk_pos heq hdiv_k⟩

/-- Section 4 CES production function (`α = 0.3, τ = 0.01`). -/
def section4CESProd : NeoclassicalProduction :=
  cesProd (3 / 10) (1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Section 4 Ramsey economy parameters (`ρ = 0.02, δ = 0.075, σ = 0.01`). -/
@[expose] def section4RamseyParams : RamseyParams :=
  ⟨2 / 100, 75 / 1000, 1 / 100, by norm_num, by norm_num, by norm_num⟩

/-- Section 4 stable Allee population parameters (`r = 0.025, N = 1, M = 2`). -/
@[expose] def section4StableAlleeParams : AlleeParams :=
  ⟨25 / 1000, 1, 2, by norm_num, by norm_num, by norm_num⟩

/-- Section 4 blow-up Allee population parameters (`r = 0.085 > δ = 0.075, N = 1, M = 2`). -/
@[expose] def section4BlowupAlleeParams : AlleeParams :=
  ⟨85 / 1000, 1, 2, by norm_num, by norm_num, by norm_num⟩

/-- Parameter inequality `(0.3) ^ (1 / 0.01) < ρ + δ - r < ρ + δ` for Section 4. -/
theorem section4_param_ineq :
    (3 / 10 : ℝ) ^ (1 / (1 / 100 : ℝ)) <
        section4RamseyParams.ρ + section4RamseyParams.δ - section4StableAlleeParams.r ∧
      section4RamseyParams.ρ + section4RamseyParams.δ - section4StableAlleeParams.r <
        section4RamseyParams.ρ + section4RamseyParams.δ := by
  rw [show (3 / 10 : ℝ) ^ (1 / (1 / 100 : ℝ)) = (3 / 10 : ℝ) ^ (100 : ℕ) by norm_num]
  dsimp [section4RamseyParams, section4StableAlleeParams]; norm_num

/-- Existence of the Allee extinction steady state `k_{∞, -r}` for Section 4. -/
theorem section4_exists_ramseySteadyState_neg_r :
    ∃ k > 0, deriv (perCapitaOutput section4CESProd) k =
      section4RamseyParams.ρ + section4RamseyParams.δ + (-section4StableAlleeParams.r) :=
  (existsUnique_ramseySteadyState_cesProd_of_pos (α := 3 / 10) (τ := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [section4_param_ineq.1])).exists

/-- Existence of the saturation steady state `k_{∞, 0}` for Section 4. -/
theorem section4_exists_ramseySteadyState_zero :
    ∃ k > 0, deriv (perCapitaOutput section4CESProd) k =
      section4RamseyParams.ρ + section4RamseyParams.δ + 0 :=
  (existsUnique_ramseySteadyState_cesProd_of_pos (α := 3 / 10) (τ := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [section4_param_ineq.1, section4_param_ineq.2])).exists

/-- Existence of the Allee extinction Solow steady state for Section 4. -/
theorem section4_exists_solowSteadyState_neg_r :
    ∃ k > 0, perCapitaOutput section4CESProd k / k =
      section4RamseyParams.δ + (-section4StableAlleeParams.r) := by
  refine (existsUnique_solowSteadyState_cesProd_of_pos (α := 3 / 10) (τ := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_).exists
  rw [show (3 / 10 : ℝ) ^ (1 / (1 / 100 : ℝ)) = (3 / 10 : ℝ) ^ (100 : ℕ) by norm_num]
  dsimp [section4RamseyParams, section4StableAlleeParams]; norm_num

/-- Existence of the saturation Solow steady state for Section 4. -/
theorem section4_exists_solowSteadyState_zero :
    ∃ k > 0, perCapitaOutput section4CESProd k / k = section4RamseyParams.δ + 0 := by
  refine (existsUnique_solowSteadyState_cesProd_of_pos (α := 3 / 10) (τ := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_).exists
  rw [show (3 / 10 : ℝ) ^ (1 / (1 / 100 : ℝ)) = (3 / 10 : ℝ) ^ (100 : ℕ) by norm_num]
  dsimp [section4RamseyParams]; norm_num

/-- In Section 4's stable regime (`r = 0.025 < δ = 0.075`), any interior Ramsey–Allee trajectory
on `[0, ∞)` with `0 < c 0`, transversality, and `k t → k_inf` converges to the modified
golden-rule steady state (Case II). -/
theorem section4_ramsey_tendsto_steadyState_caseII
    {k c L : ℝ → ℝ}
    (hsol : IsRamseyAlleeSolOn section4CESProd section4RamseyParams
      section4StableAlleeParams k c L 0)
    (hc0 : 0 < c 0) (htrans : SatisfiesTransversality section4RamseyParams k c)
    {k_inf : ℝ} (hk_lim : Tendsto k atTop (𝓝 k_inf)) :
    let n_inf : ℝ :=
      if L 0 < section4StableAlleeParams.N then -section4StableAlleeParams.r else 0
    k_inf = ramseySteadyState section4CESProd section4RamseyParams.ρ
      section4RamseyParams.δ n_inf ∧
      Tendsto c atTop (𝓝 (perCapitaOutput section4CESProd k_inf -
        (section4RamseyParams.δ + n_inf) * k_inf)) := by
  refine ramsey_tendsto_steadyState_caseII_of_exists hsol ?_ ?_ hc0 htrans hk_lim
  · split_ifs
    · exact section4_exists_solowSteadyState_neg_r
    · exact section4_exists_solowSteadyState_zero
  · split_ifs
    · exact section4_exists_ramseySteadyState_neg_r
    · exact section4_exists_ramseySteadyState_zero

/-- In the Section 4 stable regime (`r = 0.025 < δ = 0.075`), `k_{∞, 0} < k_{∞, -r}`. -/
theorem section4_steadyState_capital_lt :
    ramseySteadyState section4CESProd section4RamseyParams.ρ section4RamseyParams.δ 0 <
      ramseySteadyState section4CESProd section4RamseyParams.ρ section4RamseyParams.δ
        (-section4StableAlleeParams.r) :=
  ramseySteadyState_lt_of_lt section4CESProd section4_exists_ramseySteadyState_neg_r
    section4_exists_ramseySteadyState_zero (neg_lt_zero.mpr section4StableAlleeParams.r_pos)

/-- In the Section 4 stable regime (`r = 0.025 < δ = 0.075`), `c_{∞, 0} < c_{∞, -r}`. -/
theorem section4_steadyState_consumption_lt :
    ramseySteadyConsumption section4CESProd section4RamseyParams 0 <
      ramseySteadyConsumption section4CESProd section4RamseyParams
        (-section4StableAlleeParams.r) :=
  ramseySteadyConsumption_zero_lt_neg_r section4CESProd section4RamseyParams
    section4StableAlleeParams section4_exists_ramseySteadyState_neg_r
    section4_exists_ramseySteadyState_zero

/-- At any `k > 0` where CES marginal product equals `y`, `avgMinusMarg` equals
`(y / α) ^ (1 / (1 - τ)) - y`. -/
theorem avgMinusMarg_cesProd_eq {α τ y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : τ ≠ 0) (hτ1 : τ < 1) {k : ℝ} (hk : 0 < k)
    (hderiv : deriv (perCapitaOutput (cesProd α τ hα0 hα1 hτ0 hτ1)) k = y) :
    avgMinusMarg (cesProd α τ hα0 hα1 hτ0 hτ1) k = (y / α) ^ (1 / (1 - τ)) - y := by
  set u := α + (1 - α) * k ^ (-τ)
  have hu_pos : 0 < u := add_pos hα0 (mul_pos (sub_pos.mpr hα1) (rpow_pos_of_pos hk _))
  have h_avg : perCapitaOutput (cesProd α τ hα0 hα1 hτ0 hτ1) k / k = u ^ (1 / τ) := by
    rw [perCapitaOutput_cesProd_of_pos hα0 hα1 hτ0 hτ1 hk, ces_split_mul hk,
      Real.mul_rpow (rpow_pos_of_pos hk _).le hu_pos.le, ← Real.rpow_mul hk.le,
      mul_one_div_cancel hτ0, Real.rpow_one, mul_div_cancel_left₀ _ hk.ne']
  have hy_eq : y = α * u ^ (1 / τ - 1) := by
    rw [← hderiv, deriv_perCapitaOutput_cesProd hα0 hα1 hτ0 hτ1 hk,
      ces_deriv_eq_neg_rpow hα0 hα1 hτ0 hk]
  have h_rpow : (y / α) ^ (1 / (1 - τ)) = u ^ (1 / τ) := by
    rw [hy_eq, mul_div_cancel_left₀ _ hα0.ne', ← Real.rpow_mul hu_pos.le,
      show (1 / τ - 1) * (1 / (1 - τ)) = 1 / τ by field_simp [hτ0, (sub_pos.mpr hτ1).ne']]
  rw [avgMinusMarg_apply, h_avg, hderiv, h_rpow]

/-- When `0 < τ < 1` and `α ^ (1 / τ) < ρ + δ - r`, `h(k_{∞, -r}) < h(k_{∞, 0})`. -/
theorem cesProd_of_pos_dx_neg {α τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (R : RamseyParams) (A : AlleeParams) (hy : α ^ (1 / τ) < R.ρ + R.δ - A.r) :
    avgMinusMarg (cesProd α τ hα0 hα1 hτ0.ne' hτ1)
        (ramseySteadyState (cesProd α τ hα0 hα1 hτ0.ne' hτ1) R.ρ R.δ (-A.r)) <
      avgMinusMarg (cesProd α τ hα0 hα1 hτ0.ne' hτ1)
        (ramseySteadyState (cesProd α τ hα0 hα1 hτ0.ne' hτ1) R.ρ R.δ 0) := by
  set P := cesProd α τ hα0 hα1 hτ0.ne' hτ1
  let φ : ℝ → ℝ := fun y ↦ (y / α) ^ (1 / (1 - τ)) - y
  have hd : ∀ y ∈ Ioi (α ^ (1 / τ)),
      HasDerivAt φ ((1 / (1 - τ)) * (y / α) ^ (1 / (1 - τ) - 1) * (1 / α) - 1) y := fun y hy ↦
    ((((hasDerivAt_id' y).div_const α).rpow_const (p := 1 / (1 - τ))
      (Or.inl (div_pos ((rpow_pos_of_pos hα0 _).trans hy) hα0).ne')).sub
      (hasDerivAt_id' y)).congr_deriv (by ring)
  have hφ_mono : StrictMonoOn φ (Ioi (α ^ (1 / τ))) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Ioi] at hy; rw [(hd y hy).deriv]
    obtain ⟨h1, h2⟩ := ces_alpha_pow_rel hα0 hτ0.ne' hτ1
    have hlt1 : α ^ (1 / τ - 1) < y / α := by rw [lt_div_iff₀ hα0, mul_comm, h1]; exact hy
    have hlt2 := Real.rpow_lt_rpow (rpow_pos_of_pos hα0 _).le hlt1 (div_pos hτ0 (sub_pos.mpr hτ1))
    rw [h2] at hlt2
    have hp1 : 1 < (y / α) ^ (τ / (1 - τ)) * (1 / α) := by
      have hmul := mul_lt_mul_of_pos_right hlt2 (one_div_pos.mpr hα0)
      rwa [one_div, mul_inv_cancel₀ hα0.ne', ← one_div] at hmul
    have hm := mul_lt_mul' (one_lt_one_div (sub_pos.mpr hτ1) (sub_lt_self 1 hτ0)).le hp1
      zero_le_one (one_div_pos.mpr (sub_pos.mpr hτ1))
    rw [one_mul, ← show (1 : ℝ) / (1 - τ) - 1 = τ / (1 - τ) by
      field_simp [(sub_pos.mpr hτ1).ne']; ring, ← mul_assoc] at hm
    linarith
  have hy1 : α ^ (1 / τ) < R.ρ + R.δ + (-A.r) := by linarith
  have hy2 : α ^ (1 / τ) < R.ρ + R.δ + 0 := by linarith [A.r_pos]
  have hs1 := ramseySteadyState_spec_of_exists P
    (existsUnique_ramseySteadyState_cesProd_of_pos hα0 hα1 hτ0 hτ1 hy1).exists
  have hs2 := ramseySteadyState_spec_of_exists P
    (existsUnique_ramseySteadyState_cesProd_of_pos hα0 hα1 hτ0 hτ1 hy2).exists
  rw [avgMinusMarg_cesProd_eq hα0 hα1 hτ0.ne' hτ1 hs1.1 hs1.2,
    avgMinusMarg_cesProd_eq hα0 hα1 hτ0.ne' hτ1 hs2.1 hs2.2]
  exact hφ_mono hy1 hy2 (by linarith [A.r_pos])

/-- In Section 4's stable regime, `h(k_{∞, -r}) < h(k_{∞, 0})`. -/
theorem section4_steadyState_dx_neg :
    avgMinusMarg section4CESProd
        (ramseySteadyState section4CESProd section4RamseyParams.ρ section4RamseyParams.δ
          (-section4StableAlleeParams.r)) <
      avgMinusMarg section4CESProd
        (ramseySteadyState section4CESProd section4RamseyParams.ρ section4RamseyParams.δ 0) :=
  cesProd_of_pos_dx_neg (α := 3 / 10) (τ := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) section4RamseyParams section4StableAlleeParams section4_param_ineq.1

/-- In Section 4's stable regime, the consumption-to-capital ratio difference `D_x < 0`. -/
theorem section4_steadyStateRatioDiff_neg :
    ramseySteadyConsumption section4CESProd section4RamseyParams (-section4StableAlleeParams.r) /
        ramseySteadyState section4CESProd section4RamseyParams.ρ section4RamseyParams.δ
          (-section4StableAlleeParams.r) -
      ramseySteadyConsumption section4CESProd section4RamseyParams 0 /
        ramseySteadyState section4CESProd section4RamseyParams.ρ section4RamseyParams.δ 0 < 0 := by
  rw [steadyStateRatioDiff_eq_avgMinusMarg_sub section4CESProd section4RamseyParams
    section4StableAlleeParams section4_exists_ramseySteadyState_neg_r
    section4_exists_ramseySteadyState_zero, sub_neg]
  exact section4_steadyState_dx_neg

/-- **Capital Blow-Up Theorem**: When `R.δ < A.r` and `L t₀ < A.N`, capital per labour along any
Ramsey–Allee trajectory satisfying `c(t) ≤ f(k(t))` diverges to `+∞` as `t → +∞`. -/
theorem capital_tendsto_atTop_of_r_gt_delta
    (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams) (hdr : R.δ < A.r)
    {k c L : ℝ → ℝ} {t₀ : ℝ} (hL0_lt : L t₀ < A.N) (hsol : IsRamseyAlleeSolOn P R A k c L t₀)
    (hc_le : ∀ t ≥ t₀, c t ≤ perCapitaOutput P (k t)) : Tendsto k atTop atTop := by
  rcases (isRamseyAlleeSolOn_iff P R A k c L t₀).mp hsol with ⟨hL_sol, hkC, _, hk_pos, _, hk_deriv,
    _⟩
  have hn_tendsto : Tendsto (fun t : ℝ ↦ R.δ + alleeGrowthRate A (L t)) atTop (𝓝 (R.δ - A.r)) := by
    rw [← show R.δ + alleeGrowthRate A 0 = R.δ - A.r by rw [alleeGrowthRate_zero]; ring]
    exact (continuous_const.add (continuous_alleeGrowthRate A)).continuousAt.tendsto.comp
      (tendsto_alleePopulation_of_lt_N hL_sol hL0_lt)
  let μ : ℝ := (A.r - R.δ) / 2
  have hμ_pos : 0 < μ := div_pos (sub_pos.mpr hdr) zero_lt_two
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((hn_tendsto.eventually
    (gt_mem_nhds (by change R.δ - A.r < -((A.r - R.δ) / 2); linarith))).mono fun _ h ↦ h.le)
  set T := max t₀ T₁; have ht₀T : t₀ ≤ T := le_max_left t₀ T₁
  have hk_exp : ∀ t ≥ T, k T * Real.exp (μ * (t - T)) ≤ k t := fun t ht ↦ by
    have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht
      (hkC.mono fun _ hx ↦ ht₀T.trans hx.1) continuousOn_const intervalIntegrable_const
      (f' := fun s ↦ perCapitaOutput P (k s) - (R.δ + alleeGrowthRate A (L s)) * k s - c s)
      (q := fun _ ↦ -μ) (fun s hs ↦ hk_deriv s (lt_of_le_of_lt ht₀T hs.1)) fun s hs ↦ by
        have h1 : c s ≤ perCapitaOutput P (k s) := hc_le s (ht₀T.trans hs.1.le)
        have h2 : R.δ + alleeGrowthRate A (L s) ≤ -μ := hT₁ s ((le_max_right t₀ T₁).trans hs.1.le)
        have h4 : 0 ≤ (-μ - (R.δ + alleeGrowthRate A (L s))) * k s :=
          mul_nonneg (by linarith) (hk_pos s (ht₀T.trans hs.1.le)).le
        linarith
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hcmp
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop T |>.mono hk_exp)
    (tendsto_const_nhds.pos_mul_atTop (hk_pos T ht₀T)
      (Real.tendsto_exp_atTop.comp (tendsto_const_nhds.pos_mul_atTop hμ_pos
        (tendsto_atTop_add_const_right atTop (-T) tendsto_id))))

/-- Specialization of `capital_tendsto_atTop_of_r_gt_delta` to Section 4 blow-up parameters. -/
theorem section4_blowup {k c L : ℝ → ℝ} {t₀ : ℝ}
    (hL0_lt : L t₀ < section4BlowupAlleeParams.N)
    (hsol : IsRamseyAlleeSolOn section4CESProd section4RamseyParams
      section4BlowupAlleeParams k c L t₀)
    (hc_le : ∀ t ≥ t₀, c t ≤ perCapitaOutput section4CESProd (k t)) :
    Tendsto k atTop atTop :=
  capital_tendsto_atTop_of_r_gt_delta section4CESProd section4RamseyParams
    section4BlowupAlleeParams (by dsimp [section4RamseyParams, section4BlowupAlleeParams]; norm_num)
    hL0_lt hsol hc_le

end Papers.arxiv_2509_14876

end
