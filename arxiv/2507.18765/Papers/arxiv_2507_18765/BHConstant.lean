module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Greyson-Gaito, Sabrina H.
   Streipert, Gail S. K. Wolkowicz, "Adding a fecundity-survival trade-off to a discrete
   population model with maturation delay", arXiv:2507.18765 (v2),
   https://arxiv.org/abs/2507.18765, DOI: https://doi.org/10.1016/j.mbs.2026.109767. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18765.ModelDefs
public import Papers.arxiv_2507_18765.GeneralModel
public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Dynamics.DifferenceEquation.SpectralInstability
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# BH-Constant Delay Model: Existence Intervals, Derivative Behavior, and Global Stability

This module formalizes Section 3.1 and Appendices B–G of Greyson-Gaito, Streipert, and Wolkowicz,
*Adding a fecundity-survival trade-off to a discrete population model with maturation delay*
(`arXiv:2507.18765v2`), proved under standard Lean axioms.

## Main declarations

- Linearization and Clark $\ell^1$ stability bound:
  `Papers.«arxiv-2507.18765».bhConstQ`, `Papers.«arxiv-2507.18765».bhConstStepLinear`,
  `Papers.«arxiv-2507.18765».hasDerivAt_bevHoltSurv_mul_id_bhConstQ`,
  `Papers.«arxiv-2507.18765».hasFDerivAt_bhConstStep`,
  `Papers.«arxiv-2507.18765».hasFDerivAt_bhConstStep_equil`,
  `Papers.«arxiv-2507.18765».hasFDerivAt_delayStateMap_bhConstStep_equil`,
  `Papers.«arxiv-2507.18765».bhConstQ_equil_add_mConst_eq`,
  `Papers.«arxiv-2507.18765».bhConstQ_equil_add_mConst_lt_one`, and
  `Papers.«arxiv-2507.18765».sum_abs_bhConstStepLinear_equil_lt_one`.
- Critical thresholds and derivative analysis of $m(\tau)$ and $N^*_+(\tau)$:
  `Papers.«arxiv-2507.18765».bhPeakValue`, `Papers.«arxiv-2507.18765».bhTauHat`,
  `Papers.«arxiv-2507.18765».mConstRealDeriv`, `Papers.«arxiv-2507.18765».bhCriticalPBar`,
  `Papers.«arxiv-2507.18765».hasDerivAt_mConstReal`,
  `Papers.«arxiv-2507.18765».hasDerivAt_bhConstEquilReal`,
  `Papers.«arxiv-2507.18765».mConstReal_strictMonoOn`,
  `Papers.«arxiv-2507.18765».mConstReal_strictAntiOn`,
  `Papers.«arxiv-2507.18765».bhConstEquilReal_strictMonoOn`,
  `Papers.«arxiv-2507.18765».bhConstEquilReal_strictAntiOn`,
  `Papers.«arxiv-2507.18765».deriv_bhConstEquilReal_lt_zero_iff`,
  `Papers.«arxiv-2507.18765».deriv_bhConstEquilReal_eq_zero_iff`,
  `Papers.«arxiv-2507.18765».deriv_bhConstEquilReal_gt_zero_iff`, and
  `Papers.«arxiv-2507.18765».tendsto_bhConstEquilReal_atTop`.
- Disproofs (`Erratum 3`, `Erratum 4`) and sharp repairs:
  `Papers.«arxiv-2507.18765».bhNstarex_counterexample`,
  `Papers.«arxiv-2507.18765».bhNstarex_counterexample_m0_nonneg`,
  `Papers.«arxiv-2507.18765».bhNstarex_counterexample_m_ge_one`,
  `Papers.«arxiv-2507.18765».bhNstarex_nonpersist_of_peak_le`,
  `Papers.«arxiv-2507.18765».bhNstarex_exists_real_interval`,
  `Papers.«arxiv-2507.18765».bhNstarex_interval_unique`,
  `Papers.«arxiv-2507.18765».bhNstarex_sign_cases`, and
  `Papers.«arxiv-2507.18765».bhThmexNstar_counterexample_tauHat_neg`.
- Local and global stability and non-vacuity witness:
  `Papers.«arxiv-2507.18765».bhConst_zero_gas_of_lt`,
  `Papers.«arxiv-2507.18765».bhConst_posEquil_las`,
  `Papers.«arxiv-2507.18765».bhConst_posEquil_gas`,
  `Papers.«arxiv-2507.18765».bhConst_stability_exchange`,
  `Papers.«arxiv-2507.18765».bhConst_zero_las_eventually`, and
  `Papers.«arxiv-2507.18765».bhConst_nonvacuity_witness`.

## Source correspondence

Corresponds to `arXiv:2507.18765v2`, Section 3.1 and Appendices B–G:
- `\eqref{EqT1BH}` and `\eqref{T1C1Nstar}`: `bhConstStep_eq_bhConstEquil`, `bhConstQ`,
  `hasFDerivAt_bhConstStep_equil`.
- Theorem `\ref{Nstarex}` and Appendix `\ref{Thm:Nstarex}`: `bhNstarex_counterexample`,
  `bhNstarex_counterexample_m0_nonneg`, `bhNstarex_counterexample_m_ge_one`,
  `bhNstarex_nonpersist_of_peak_le`, `bhNstarex_exists_real_interval`, `bhNstarex_sign_cases`.
- Theorem `\ref{ThmexNstar}`, Appendix `\ref{proofThmexNstar}`, and Remark (L472–484):
  `bhThmexNstar_counterexample_tauHat_neg`, `hasDerivAt_bhConstEquilReal`,
  `bhConstEquilReal_strictMonoOn`, `bhConstEquilReal_strictAntiOn`, `bhCriticalPBar`,
  `deriv_bhConstEquilReal_lt_zero_iff`, `deriv_bhConstEquilReal_eq_zero_iff`,
  `deriv_bhConstEquilReal_gt_zero_iff`, `tendsto_bhConstEquilReal_atTop`.
- Theorem `\ref{thm:N0GAS}`: `bhConst_zero_gas_of_lt`.
- Theorem `\ref{thm:NstarLAS}` and Appendix `\ref{A:NstarLAS}`: `bhConst_posEquil_las`.
- Theorem `\ref{thm:NstarGAS}` and Appendix `\ref{A:NstarGAS}`: `bhConst_posEquil_gas`.
- Remark (L541): `bhConst_stability_exchange`.
- Theorem `\ref{thm:N0LAS}` and Appendix `\ref{A:thmN0LAS}`: `bhConst_zero_las_eventually`.

See `README.md#formalization-notes` for documented discrepancies and repairs in
Theorem `\ref{Nstarex}` (`bhNstarex_counterexample`, `bhNstarex_counterexample_m0_nonneg`,
`bhNstarex_counterexample_m_ge_one`) and Theorem `\ref{ThmexNstar}`
(`bhThmexNstar_counterexample_tauHat_neg`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2507_18765

/-! ### 1. Linearization and Clark $\ell^1$ criterion for `bhConstStep` -/

section Linearization

/-- Mature-density derivative coefficient $Q(x) = \frac{1 + \alpha}{(1 + \alpha + \beta x)^2}$
for the Beverton–Holt survival term $x \mapsto p(x) x$. -/
noncomputable def bhConstQ (α β x : ℝ) : ℝ :=
  (1 + α) / (1 + α + β * x) ^ 2

/-- Definitional characterization of `bhConstQ`. -/
theorem bhConstQ_def (α β x : ℝ) :
    bhConstQ α β x = (1 + α) / (1 + α + β * x) ^ 2 := rfl

/-- Evaluation formula for `bhConstQ`. -/
@[simp, grind =]
theorem bhConstQ_apply (α β x : ℝ) :
    bhConstQ α β x = (1 + α) / (1 + α + β * x) ^ 2 := rfl

/-- Value of `bhConstQ` at zero density when `1 + α ≠ 0`. -/
theorem bhConstQ_zero {α : ℝ} (hα : 1 + α ≠ 0) (β : ℝ) :
    bhConstQ α β 0 = 1 / (1 + α) := by
  rw [bhConstQ_apply, mul_zero, add_zero]
  field_simp [hα]

/-- Positivity of `bhConstQ α β x` when `0 < 1 + α` and `1 + α + β * x ≠ 0`. -/
theorem bhConstQ_pos {α β x : ℝ} (hα : 0 < 1 + α) (hden : 1 + α + β * x ≠ 0) :
    0 < bhConstQ α β x :=
  div_pos hα (sq_pos_of_ne_zero hden)

/-- Linearized step functional of `bhConstStep` with mature coefficient `q` and delayed
immature coefficient `m`. -/
noncomputable def bhConstStepLinear (τ : ℕ) (q m : ℝ) : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
  q • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ) +
    m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0

/-- Definitional characterization of `bhConstStepLinear`. -/
theorem bhConstStepLinear_def (τ : ℕ) (q m : ℝ) :
    bhConstStepLinear τ q m =
      q • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ) +
        m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0 := rfl

/-- Evaluation formula for `bhConstStepLinear`. -/
@[simp, grind =]
theorem bhConstStepLinear_apply (τ : ℕ) (q m : ℝ) (v : Fin (τ + 1) → ℝ) :
    bhConstStepLinear τ q m v = q * v (Fin.last τ) + m * v 0 := by
  simp [bhConstStepLinear, smul_eq_mul]

/-- Nonnegativity of basis evaluations of `bhConstStepLinear τ q m` when `0 ≤ q` and `0 ≤ m`. -/
theorem bhConstStepLinear_single_nonneg (τ : ℕ) {q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m)
    (i : Fin (τ + 1)) :
    0 ≤ bhConstStepLinear τ q m (Pi.single i 1) := by
  rw [bhConstStepLinear_apply]
  refine add_nonneg (mul_nonneg hq ?_) (mul_nonneg hm ?_)
  · by_cases h : Fin.last τ = i <;> simp [h]
  · by_cases h : (0 : Fin (τ + 1)) = i <;> simp [h]

/-- Exact Clark $\ell^1$ norm formula $\sum_{i=0}^{\tau} |L(e_i)| = q + m$ for non-negative
coefficients `q ≥ 0` and `m ≥ 0`, uniformly across all `τ : ℕ` (including `τ = 0`). -/
theorem sum_abs_bhConstStepLinear (τ : ℕ) {q m : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) :
    ∑ i : Fin (τ + 1), |bhConstStepLinear τ q m (Pi.single i 1)| = q + m := by
  have hsum_single : (∑ i : Fin (τ + 1), Pi.single i (1 : ℝ)) = fun _ ↦ 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc ∑ i : Fin (τ + 1), |bhConstStepLinear τ q m (Pi.single i 1)|
      = ∑ i : Fin (τ + 1), bhConstStepLinear τ q m (Pi.single i 1) :=
          Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (bhConstStepLinear_single_nonneg τ hq hm i)
    _ = bhConstStepLinear τ q m (∑ i : Fin (τ + 1), Pi.single i 1) := (map_sum _ _ _).symm
    _ = bhConstStepLinear τ q m (fun _ ↦ 1) := by rw [hsum_single]
    _ = q + m := by simp

/-- Derivative of `y ↦ bevHoltSurv α β y * y` expressed via `bhConstQ α β x` where
`1 + α + β * x ≠ 0`. -/
theorem hasDerivAt_bevHoltSurv_mul_id_bhConstQ {α β x : ℝ} (hden : 1 + α + β * x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ bevHoltSurv α β y * y) (bhConstQ α β x) x := by
  refine ((hasDerivAt_bevHoltSurv hden).mul (hasDerivAt_id x)).congr_deriv ?_
  rw [bevHoltSurv_apply, bhConstQ_apply]
  simp only [id_eq]
  field_simp [hden]
  ring

/-- Fréchet derivative of `bhConstStep` at any constant state `fun _ ↦ xstar` away from
`1 + α + β * xstar = 0`. -/
theorem hasFDerivAt_bhConstStep (a b K pBar α β : ℝ) (τ : ℕ) {xstar : ℝ}
    (hden : 1 + α + β * xstar ≠ 0) :
    HasFDerivAt (bhConstStep a b K pBar α β τ)
      (bhConstStepLinear τ (bhConstQ α β xstar) (mConst a b K pBar τ)) (fun _ ↦ xstar) := by
  let pLast : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ)
  let pZero : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0
  have hlast : HasFDerivAt
      (fun x : Fin (τ + 1) → ℝ ↦ bevHoltSurv α β (x (Fin.last τ)) * x (Fin.last τ))
      (bhConstQ α β xstar • pLast) (fun _ ↦ xstar) := by
    convert (hasDerivAt_bevHoltSurv_mul_id_bhConstQ hden).comp_hasFDerivAt (fun _ ↦ xstar)
      pLast.hasFDerivAt using 1
    ext v; simp [pLast]
  change HasFDerivAt (fun x : Fin (τ + 1) → ℝ ↦
      bevHoltSurv α β (x (Fin.last τ)) * x (Fin.last τ) + mConst a b K pBar τ * x 0)
    (bhConstStepLinear τ (bhConstQ α β xstar) (mConst a b K pBar τ)) (fun _ ↦ xstar)
  exact (hlast.add (pZero.hasFDerivAt.const_smul (mConst a b K pBar τ))).congr_fderiv (by
    ext v; simp [bhConstStepLinear_apply, pLast, pZero, smul_eq_mul])

/-- Denominator identity `1 + α + β * bhConstEquil a b K pBar α β τ = 1 / (1 - mConst ...)`
when `0 < β` and `mConst a b K pBar τ < 1`. -/
theorem one_add_alpha_add_beta_bhConstEquil_eq (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) :
    1 + α + β * bhConstEquil a b K pBar α β τ = 1 / (1 - mConst a b K pBar τ) := by
  rw [bhConstEquil_apply]; field_simp [hβ.ne', (sub_pos.mpr hm).ne']; ring

/-- Fixed-point identity for `bhConstStep` at `fun _ ↦ bhConstEquil a b K pBar α β τ` when
`0 < β` and `mConst a b K pBar τ < 1`. -/
theorem bhConstStep_eq_bhConstEquil (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) :
    bhConstStep a b K pBar α β τ (fun _ ↦ bhConstEquil a b K pBar α β τ) =
      bhConstEquil a b K pBar α β τ := by
  rw [bhConstStep_apply, bevHoltSurv_apply,
    one_add_alpha_add_beta_bhConstEquil_eq a b K pBar α hβ τ hm, one_div_one_div]
  ring

/-- Exact formula `bhConstQ α β (bhConstEquil ...) = (1 + α) * (1 - mConst ...) ^ 2` when
`0 < β` and `mConst a b K pBar τ < 1`. -/
theorem bhConstQ_equil_eq (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) :
    bhConstQ α β (bhConstEquil a b K pBar α β τ) =
      (1 + α) * (1 - mConst a b K pBar τ) ^ 2 := by
  rw [bhConstQ_apply, one_add_alpha_add_beta_bhConstEquil_eq a b K pBar α hβ τ hm]
  field_simp [(sub_pos.mpr hm).ne']

/-- Exact Clark $\ell^1$ sum identity at the positive equilibrium:
`bhConstQ α β N^* + mConst ... = 1 - (1 - mConst ...) * ((1 + α) * mConst ... - α)`. -/
theorem bhConstQ_equil_add_mConst_eq (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) :
    bhConstQ α β (bhConstEquil a b K pBar α β τ) + mConst a b K pBar τ =
      1 - (1 - mConst a b K pBar τ) * ((1 + α) * mConst a b K pBar τ - α) := by
  rw [bhConstQ_equil_eq a b K pBar α hβ τ hm]; ring

/-- Strict Clark $\ell^1$ bound `bhConstQ α β (bhConstEquil ...) + mConst ... < 1` when
`0 < β`, `mConst < 1`, and `α < (1 + α) * mConst`. -/
theorem bhConstQ_equil_add_mConst_lt_one (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) (hpers : α < (1 + α) * mConst a b K pBar τ) :
    bhConstQ α β (bhConstEquil a b K pBar α β τ) + mConst a b K pBar τ < 1 := by
  rw [bhConstQ_equil_add_mConst_eq a b K pBar α hβ τ hm]
  have h1m : 0 < 1 - mConst a b K pBar τ := sub_pos.mpr hm
  have hpm : 0 < (1 + α) * mConst a b K pBar τ - α := sub_pos.mpr hpers
  nlinarith

/-- Fréchet derivative of `bhConstStep` at `fun _ ↦ bhConstEquil a b K pBar α β τ` under the
positive equilibrium persistence conditions `0 < α`, `0 < β`, `mConst < 1`, and
`α < (1 + α) * mConst`. -/
theorem hasFDerivAt_bhConstStep_equil (a b K pBar : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (τ : ℕ) (hm : mConst a b K pBar τ < 1) (hpers : α < (1 + α) * mConst a b K pBar τ) :
    HasFDerivAt (bhConstStep a b K pBar α β τ)
      (bhConstStepLinear τ (bhConstQ α β (bhConstEquil a b K pBar α β τ))
        (mConst a b K pBar τ))
      (fun _ ↦ bhConstEquil a b K pBar α β τ) := by
  have hpos := (bhConstEquil_pos_iff a b K pBar α hβ τ hm).mpr hpers
  exact hasFDerivAt_bhConstStep a b K pBar α β τ (by nlinarith : 0 < 1 + α + β * _).ne'

/-- Fréchet derivative of `Dynamics.delayStateMap (bhConstStep ...)` at the positive equilibrium
`fun _ ↦ bhConstEquil a b K pBar α β τ`. -/
theorem hasFDerivAt_delayStateMap_bhConstStep_equil (a b K pBar : ℝ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (τ : ℕ) (hm : mConst a b K pBar τ < 1)
    (hpers : α < (1 + α) * mConst a b K pBar τ) :
    HasFDerivAt (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ))
      (Matrix.mulVecLin (Matrix.delayRowCompanionMatrix
        fun i ↦ bhConstStepLinear τ (bhConstQ α β (bhConstEquil a b K pBar α β τ))
          (mConst a b K pBar τ) (Pi.single i 1))).toContinuousLinearMap
      (fun _ ↦ bhConstEquil a b K pBar α β τ) :=
  Dynamics.hasFDerivAt_delayStateMap
    (hasFDerivAt_bhConstStep_equil a b K pBar hα hβ τ hm hpers)

/-- Exact Clark $\ell^1$ sum and strict `< 1` bound for the linearized step functional at the
positive equilibrium `bhConstEquil a b K pBar α β τ`. -/
theorem sum_abs_bhConstStepLinear_equil_lt_one (a b K pBar : ℝ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (τ : ℕ) (hm : mConst a b K pBar τ < 1)
    (hpers : α < (1 + α) * mConst a b K pBar τ) :
    (∑ i : Fin (τ + 1),
        |bhConstStepLinear τ (bhConstQ α β (bhConstEquil a b K pBar α β τ))
          (mConst a b K pBar τ) (Pi.single i 1)| =
        bhConstQ α β (bhConstEquil a b K pBar α β τ) + mConst a b K pBar τ) ∧
      ∑ i : Fin (τ + 1),
        |bhConstStepLinear τ (bhConstQ α β (bhConstEquil a b K pBar α β τ))
          (mConst a b K pBar τ) (Pi.single i 1)| < 1 := by
  have hm_pos : 0 < mConst a b K pBar τ := by nlinarith
  have hq_nn : 0 ≤ bhConstQ α β (bhConstEquil a b K pBar α β τ) := by
    rw [bhConstQ_equil_eq a b K pBar α hβ τ hm]; positivity
  have hsum := sum_abs_bhConstStepLinear τ hq_nn hm_pos.le
  exact ⟨hsum, by rw [hsum]; exact bhConstQ_equil_add_mConst_lt_one a b K pBar α hβ τ hm hpers⟩

private lemma bevHolt_zero_lt_one_sub_of_mul_lt {α m : ℝ} (hα : 0 < α)
    (hlt : (1 + α) * m < α) : bevHoltSurv α 1 0 < 1 - m := by
  have h1α : 0 < 1 + α := by linarith
  rw [bevHoltSurv_zero, lt_sub_iff_add_lt, one_div]
  calc (1 + α)⁻¹ + m = (1 + (1 + α) * m) / (1 + α) := by field_simp [h1α.ne']
    _ < (1 + α) / (1 + α) := div_lt_div_of_pos_right (by linarith) h1α
    _ = 1 := div_self h1α.ne'

/-- Below the persistence threshold `(1 + α) * mConst ... < α`, `0` is the unique nonnegative
diagonal fixed point of `bhConstStep`. -/
theorem bhConstStep_eq_zero_iff_of_lt (a b K pBar : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (τ : ℕ) (hlt : (1 + α) * mConst a b K pBar τ < α) {x : ℝ} (hx : 0 ≤ x) :
    bhConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔ x = 0 := by
  have hp0 : bevHoltSurv α β 0 < 1 - mConst a b K pBar τ := by
    simpa [bevHoltSurv_zero] using bevHolt_zero_lt_one_sub_of_mul_lt hα hlt
  exact constDelayStep_eq_zero_iff_of_lt (isMatureSurvival_bevHoltSurv hα hβ) hp0 τ hx

/-- Above the persistence threshold `α < (1 + α) * mConst ...` with `mConst < 1`,
`bhConstEquil` is the unique positive diagonal fixed point of `bhConstStep`. -/
theorem bhConstStep_pos_diag_eq_iff (a b K pBar : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (τ : ℕ) (hm : mConst a b K pBar τ < 1) {x : ℝ} (hx : 0 < x) :
    bhConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔ x = bhConstEquil a b K pBar α β τ := by
  rw [bhConstStep_diag_eq_iff a b K pBar hα hβ τ hm hx.le]
  exact ⟨fun h ↦ h.resolve_left hx.ne', fun h ↦ Or.inr h⟩

end Linearization

/-! ### 2. Critical thresholds, derivatives, and monotonicity of `mConstReal` and
`bhConstEquilReal` -/

section CriticalThresholdsAndCalculus

/-- Global peak value $\left(\frac{a P}{b(P + K)}\right)^{P/K} \frac{a K}{P + K}$ of $m(\tau)$
over $\tau \in \mathbb{R}$, where $P = -\ln \overline{p}$. -/
noncomputable def bhPeakValue (a b K pBar : ℝ) : ℝ :=
  let P : ℝ := -Real.log pBar
  ((a * P / (b * (P + K))) ^ (P / K)) * (a * K / (P + K))

/-- Definitional characterization of `bhPeakValue`. -/
theorem bhPeakValue_def (a b K pBar : ℝ) :
    bhPeakValue a b K pBar =
      let P : ℝ := -Real.log pBar
      ((a * P / (b * (P + K))) ^ (P / K)) * (a * K / (P + K)) := rfl

/-- Evaluation formula for `bhPeakValue`. -/
@[simp, grind =]
theorem bhPeakValue_apply (a b K pBar : ℝ) :
    bhPeakValue a b K pBar =
      ((a * (-Real.log pBar) / (b * (-Real.log pBar + K))) ^ (-Real.log pBar / K)) *
        (a * K / (-Real.log pBar + K)) := rfl

/-- Positivity of `bhPeakValue a b K pBar` when `0 < a`, `0 < b`, `0 < K`, and
`0 < pBar < 1`. -/
theorem bhPeakValue_pos {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) :
    0 < bhPeakValue a b K pBar := by
  have hP : 0 < -Real.log pBar := neg_pos.mpr (Real.log_neg hp0 hp1)
  rw [bhPeakValue_apply]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos ha hP) (mul_pos hb (by linarith))) _)
    (div_pos (mul_pos ha hK) (by linarith))

/-- Critical delay $\widehat{\tau} = \frac{1}{K} \ln\left(\frac{b P + b K}{a e^K P}\right)$
where $m(\tau)$ (and $N^*_+(\tau)$ when $m(\tau) < 1$) attains its extremum. -/
noncomputable def bhTauHat (a b K pBar : ℝ) : ℝ :=
  let P : ℝ := -Real.log pBar
  (1 / K) * Real.log ((b * P + b * K) / (a * Real.exp K * P))

/-- Definitional characterization of `bhTauHat`. -/
theorem bhTauHat_def (a b K pBar : ℝ) :
    bhTauHat a b K pBar =
      let P : ℝ := -Real.log pBar
      (1 / K) * Real.log ((b * P + b * K) / (a * Real.exp K * P)) := rfl

/-- Evaluation formula for `bhTauHat`. -/
@[simp, grind =]
theorem bhTauHat_apply (a b K pBar : ℝ) :
    bhTauHat a b K pBar =
      (1 / K) * Real.log
        ((b * (-Real.log pBar) + b * K) / (a * Real.exp K * (-Real.log pBar))) := rfl

/-- Explicit derivative $m'(\tau) = \overline{p}^{\tau + 1}(b K e^{-K(\tau + 1)} +
g(\tau)\ln \overline{p})$ of `mConstReal a b K pBar` at `τ : ℝ`. -/
noncomputable def mConstRealDeriv (a b K pBar τ : ℝ) : ℝ :=
  pBar ^ (τ + 1) * (b * K * Real.exp (-K * (τ + 1)) + growthRate a b K τ * Real.log pBar)

/-- Definitional characterization of `mConstRealDeriv`. -/
theorem mConstRealDeriv_def (a b K pBar τ : ℝ) :
    mConstRealDeriv a b K pBar τ =
      pBar ^ (τ + 1) *
        (b * K * Real.exp (-K * (τ + 1)) + growthRate a b K τ * Real.log pBar) := rfl

/-- Evaluation formula for `mConstRealDeriv`. -/
@[simp, grind =]
theorem mConstRealDeriv_apply (a b K pBar τ : ℝ) :
    mConstRealDeriv a b K pBar τ =
      pBar ^ (τ + 1) *
        (b * K * Real.exp (-K * (τ + 1)) + growthRate a b K τ * Real.log pBar) := rfl

/-- Critical immature survival threshold $\overline{p}_c(\tau) =
\exp\bigl(-b K / (a e^{K(\tau + 1)} - b)\bigr)$ separating increasing and decreasing regimes of
$N^*_+(\tau)$. -/
noncomputable def bhCriticalPBar (a b K τ : ℝ) : ℝ :=
  Real.exp (-b * K / (a * Real.exp (K * (τ + 1)) - b))

/-- Definitional characterization of `bhCriticalPBar`. -/
theorem bhCriticalPBar_def (a b K τ : ℝ) :
    bhCriticalPBar a b K τ = Real.exp (-b * K / (a * Real.exp (K * (τ + 1)) - b)) := rfl

/-- Evaluation formula for `bhCriticalPBar`. -/
@[simp, grind =]
theorem bhCriticalPBar_apply (a b K τ : ℝ) :
    bhCriticalPBar a b K τ = Real.exp (-b * K / (a * Real.exp (K * (τ + 1)) - b)) := rfl

/-- Global continuity of `mConstReal a b K pBar` when `0 < pBar`. -/
theorem continuous_mConstReal (a b K : ℝ) {pBar : ℝ} (hp : 0 < pBar) :
    Continuous (mConstReal a b K pBar) := by
  have hg : Continuous (growthRate a b K) :=
    continuous_const.sub (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const))))
  have hpow : Continuous (fun τ : ℝ ↦ pBar ^ (τ + 1)) := by
    have hfun : (fun τ : ℝ ↦ pBar ^ (τ + 1)) = fun τ : ℝ ↦ Real.exp (Real.log pBar * (τ + 1)) :=
      funext fun τ ↦ Real.rpow_def_of_pos hp (τ + 1)
    rw [hfun]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const))
  exact hg.mul hpow

/-- Derivative of `mConstReal a b K pBar` at any `τ : ℝ` when `0 < pBar`. -/
theorem hasDerivAt_mConstReal (a b K : ℝ) {pBar : ℝ} (hp : 0 < pBar) (τ : ℝ) :
    HasDerivAt (mConstReal a b K pBar) (mConstRealDeriv a b K pBar τ) τ := by
  have hg := hasDerivAt_growthRate a b K τ
  have hpow : HasDerivAt (fun t : ℝ ↦ pBar ^ (t + 1)) (pBar ^ (τ + 1) * Real.log pBar) τ := by
    have h := (Real.hasStrictDerivAt_const_rpow hp (τ + 1)).hasDerivAt.comp τ
      ((hasDerivAt_id τ).add_const 1)
    simpa only [mul_one, Function.comp_def, id_eq] using h
  refine (hg.mul hpow).congr_deriv ?_; rw [mConstRealDeriv_apply]; ring

/-- Factored form of `mConstRealDeriv a b K pBar τ` exhibiting the sign factor
`b * (P + K) - a * P * Real.exp (K * (τ + 1))` where `P = -Real.log pBar`. -/
theorem mConstRealDeriv_eq_factor (a b K pBar τ : ℝ) :
    mConstRealDeriv a b K pBar τ =
      pBar ^ (τ + 1) * Real.exp (-K * (τ + 1)) *
        (b * (-Real.log pBar + K) - a * (-Real.log pBar) * Real.exp (K * (τ + 1))) := by
  have hexp : Real.exp (-K * (τ + 1)) * Real.exp (K * (τ + 1)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [mConstRealDeriv_apply, growthRate_apply]
  linear_combination -pBar ^ (τ + 1) * a * Real.log pBar * hexp

/-- Equivalent factored form of `mConstRealDeriv a b K pBar τ` in terms of `Real.log pBar`. -/
theorem mConstRealDeriv_eq_factor_log (a b K pBar τ : ℝ) :
    mConstRealDeriv a b K pBar τ =
      pBar ^ (τ + 1) * Real.exp (-K * (τ + 1)) *
        (b * K + (a * Real.exp (K * (τ + 1)) - b) * Real.log pBar) := by
  rw [mConstRealDeriv_eq_factor]; ring

private lemma mul_pos_iff_pos_right {A B : ℝ} (hA : 0 < A) : A * B < 0 ↔ B < 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hA h⟩

private lemma exp_mul_bhTauHat_add_one {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) :
    Real.exp (K * (bhTauHat a b K pBar + 1)) =
      b * (-Real.log pBar + K) / (a * (-Real.log pBar)) := by
  have hP : 0 < -Real.log pBar := neg_pos.mpr (Real.log_neg hp0 hp1)
  rw [bhTauHat_apply, mul_add, mul_one, ← mul_assoc, mul_one_div_cancel hK.ne', one_mul,
    Real.exp_add, Real.exp_log (div_pos (by positivity) (by positivity))]
  field_simp [ha.ne', hP.ne', (Real.exp_pos K).ne']

private lemma mConstRealDeriv_pos_iff {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) (τ : ℝ) :
    0 < mConstRealDeriv a b K pBar τ ↔ τ < bhTauHat a b K pBar := by
  have hP : 0 < -Real.log pBar := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hpref : 0 < pBar ^ (τ + 1) * Real.exp (-K * (τ + 1)) :=
    mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.exp_pos _)
  rw [mConstRealDeriv_eq_factor, mul_pos_iff_of_pos_left hpref, sub_pos]
  calc a * (-Real.log pBar) * Real.exp (K * (τ + 1)) < b * (-Real.log pBar + K)
      ↔ Real.exp (K * (τ + 1)) < b * (-Real.log pBar + K) / (a * (-Real.log pBar)) :=
          (lt_div_iff₀' (mul_pos ha hP)).symm
    _ ↔ Real.exp (K * (τ + 1)) < Real.exp (K * (bhTauHat a b K pBar + 1)) := by
          rw [exp_mul_bhTauHat_add_one ha hb hK hp0 hp1]
    _ ↔ K * (τ + 1) < K * (bhTauHat a b K pBar + 1) := Real.exp_lt_exp
    _ ↔ τ < bhTauHat a b K pBar := by
          rw [mul_lt_mul_iff_right₀ hK]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma mConstRealDeriv_neg_iff {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) (τ : ℝ) :
    mConstRealDeriv a b K pBar τ < 0 ↔ bhTauHat a b K pBar < τ := by
  have hP : 0 < -Real.log pBar := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hpref : 0 < pBar ^ (τ + 1) * Real.exp (-K * (τ + 1)) :=
    mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.exp_pos _)
  rw [mConstRealDeriv_eq_factor, mul_pos_iff_pos_right hpref, sub_lt_zero]
  calc b * (-Real.log pBar + K) < a * (-Real.log pBar) * Real.exp (K * (τ + 1))
      ↔ b * (-Real.log pBar + K) / (a * (-Real.log pBar)) < Real.exp (K * (τ + 1)) :=
          (div_lt_iff₀' (mul_pos ha hP)).symm
    _ ↔ Real.exp (K * (bhTauHat a b K pBar + 1)) < Real.exp (K * (τ + 1)) := by
          rw [exp_mul_bhTauHat_add_one ha hb hK hp0 hp1]
    _ ↔ K * (bhTauHat a b K pBar + 1) < K * (τ + 1) := Real.exp_lt_exp
    _ ↔ bhTauHat a b K pBar < τ := by
          rw [mul_lt_mul_iff_right₀ hK]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict monotonicity of `mConstReal a b K pBar` on `(-∞, bhTauHat]`. -/
theorem mConstReal_strictMonoOn {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) :
    StrictMonoOn (mConstReal a b K pBar) (Set.Iic (bhTauHat a b K pBar)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_mConstReal a b K hp0).continuousOn
    fun τ hτ ↦ ?_
  rw [interior_Iic] at hτ
  rw [(hasDerivAt_mConstReal a b K hp0 τ).deriv]
  exact (mConstRealDeriv_pos_iff ha hb hK hp0 hp1 τ).mpr hτ

/-- Strict antitonicity of `mConstReal a b K pBar` on `[bhTauHat, ∞)`. -/
theorem mConstReal_strictAntiOn {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) :
    StrictAntiOn (mConstReal a b K pBar) (Set.Ici (bhTauHat a b K pBar)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_mConstReal a b K hp0).continuousOn
    fun τ hτ ↦ ?_
  rw [interior_Ici] at hτ
  rw [(hasDerivAt_mConstReal a b K hp0 τ).deriv]
  exact (mConstRealDeriv_neg_iff ha hb hK hp0 hp1 τ).mpr hτ

/-- Exact global maximum value `mConstReal a b K pBar (bhTauHat a b K pBar) = bhPeakValue`. -/
theorem mConstReal_at_bhTauHat {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) :
    mConstReal a b K pBar (bhTauHat a b K pBar) = bhPeakValue a b K pBar := by
  set P : ℝ := -Real.log pBar
  have hP : 0 < P := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hexp_neg : Real.exp (-K * (bhTauHat a b K pBar + 1)) = a * P / (b * (P + K)) := by
    rw [show -K * (bhTauHat a b K pBar + 1) = -(K * (bhTauHat a b K pBar + 1)) by ring,
      Real.exp_neg, exp_mul_bhTauHat_add_one ha hb hK hp0 hp1, inv_div]
  have hgrowth : growthRate a b K (bhTauHat a b K pBar) = a * K / (P + K) := by
    rw [growthRate_apply, hexp_neg]; field_simp [hb.ne', (by linarith : P + K ≠ 0)]; ring
  have hp_pow : pBar ^ (bhTauHat a b K pBar + 1) = (a * P / (b * (P + K))) ^ (P / K) := by
    have harg : Real.log (a * P / (b * (P + K))) * (P / K) =
        Real.log pBar * (bhTauHat a b K pBar + 1) := by
      rw [← hexp_neg, Real.log_exp]; field_simp [hK.ne']; dsimp [P]; ring
    rw [Real.rpow_def_of_pos hp0,
      Real.rpow_def_of_pos (div_pos (mul_pos ha hP) (mul_pos hb (by linarith))), harg]
  rw [mConstReal_apply, hgrowth, hp_pow, bhPeakValue_apply]; dsimp [P]; ring

/-- Global upper bound `mConstReal a b K pBar τ ≤ bhPeakValue a b K pBar` for every `τ : ℝ`. -/
theorem mConstReal_le_bhPeakValue {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) (τ : ℝ) :
    mConstReal a b K pBar τ ≤ bhPeakValue a b K pBar := by
  rw [← mConstReal_at_bhTauHat ha hb hK hp0 hp1]
  rcases le_total τ (bhTauHat a b K pBar) with hle | hge
  · exact (mConstReal_strictMonoOn ha hb hK hp0 hp1).monotoneOn hle le_rfl hle
  · exact (mConstReal_strictAntiOn ha hb hK hp0 hp1).antitoneOn le_rfl hge hge

/-- Divergence `mConstReal a b K pBar τ → -∞` as `τ → -∞`. -/
theorem tendsto_mConstReal_atBot (a : ℝ) {b K pBar : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) :
    Tendsto (mConstReal a b K pBar) atBot atBot := by
  have hlog : Real.log pBar < 0 := Real.log_neg hp0 hp1
  have hexpK : Tendsto (fun τ : ℝ ↦ Real.exp (-K * (τ + 1))) atBot atTop :=
    Real.tendsto_exp_atTop.comp <| tendsto_atTop.mpr fun M ↦
      eventually_atBot.mpr ⟨(-M) / K - 1, fun τ hτ ↦ by
        have hKmul : (τ + 1) * K ≤ -M := (le_div_iff₀ hK).mp (by linarith)
        linarith⟩
  have hneg_g : Tendsto (fun τ : ℝ ↦ b * Real.exp (-K * (τ + 1)) - a) atBot atTop :=
    (hexpK.const_mul_atTop hb).atTop_add tendsto_const_nhds
  have hp_tend : Tendsto (fun τ : ℝ ↦ pBar ^ (τ + 1)) atBot atTop := by
    have harg : Tendsto (fun τ : ℝ ↦ Real.log pBar * (τ + 1)) atBot atTop :=
      tendsto_atTop.mpr fun M ↦ eventually_atBot.mpr ⟨M / Real.log pBar - 1, fun τ hτ ↦ by
        have hLmul : M ≤ (τ + 1) * Real.log pBar := (le_div_iff_of_neg hlog).mp (by linarith)
        linarith⟩
    have hfun : (fun τ : ℝ ↦ Real.exp (Real.log pBar * (τ + 1))) = fun τ : ℝ ↦ pBar ^ (τ + 1) :=
      funext fun τ ↦ (Real.rpow_def_of_pos hp0 (τ + 1)).symm
    rw [← hfun]; exact Real.tendsto_exp_atTop.comp harg
  have hprod : Tendsto (fun τ : ℝ ↦ -mConstReal a b K pBar τ) atBot atTop := by
    have hfun : (fun τ : ℝ ↦ (b * Real.exp (-K * (τ + 1)) - a) * pBar ^ (τ + 1)) =
        fun τ : ℝ ↦ -mConstReal a b K pBar τ := funext fun τ ↦ by
      rw [mConstReal_apply, growthRate_apply]; ring
    rw [← hfun]; exact hneg_g.atTop_mul_atTop₀ hp_tend
  exact (tendsto_neg_atTop_atBot.comp hprod).congr fun τ ↦ neg_neg _

/-- Derivative of `bhConstEquilReal a b K pBar α β` at any `τ : ℝ` where `0 < pBar`, `β ≠ 0`,
and `mConstReal a b K pBar τ ≠ 1`. -/
theorem hasDerivAt_bhConstEquilReal (a b K : ℝ) {pBar : ℝ} (hp : 0 < pBar) (α : ℝ) {β : ℝ}
    (hβ : β ≠ 0) {τ : ℝ} (hm : mConstReal a b K pBar τ ≠ 1) :
    HasDerivAt (bhConstEquilReal a b K pBar α β)
      (mConstRealDeriv a b K pBar τ / (β * (1 - mConstReal a b K pBar τ) ^ 2)) τ := by
  have hm_deriv := hasDerivAt_mConstReal a b K hp τ
  have hnum : HasDerivAt (fun t : ℝ ↦ (1 + α) * mConstReal a b K pBar t - α)
      ((1 + α) * mConstRealDeriv a b K pBar τ) τ := (hm_deriv.const_mul (1 + α)).sub_const α
  have hden : HasDerivAt (fun t : ℝ ↦ β * (1 - mConstReal a b K pBar t))
      (β * (-mConstRealDeriv a b K pBar τ)) τ :=
    (((hasDerivAt_const τ (1 : ℝ)).sub hm_deriv).const_mul β).congr_deriv (by ring)
  have hne : β * (1 - mConstReal a b K pBar τ) ≠ 0 := mul_ne_zero hβ (sub_ne_zero.mpr hm.symm)
  change HasDerivAt (fun t : ℝ ↦ ((1 + α) * mConstReal a b K pBar t - α) /
    (β * (1 - mConstReal a b K pBar t))) _ τ
  refine (hnum.div hden hne).congr_deriv ?_
  have h1m : 1 - mConstReal a b K pBar τ ≠ 0 := sub_ne_zero.mpr hm.symm
  field_simp [hβ, h1m]; ring

/-- Strict monotonicity of `bhConstEquilReal a b K pBar α β` on
`{τ ≤ bhTauHat | mConstReal < 1}`. -/
theorem bhConstEquilReal_strictMonoOn {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (bhConstEquilReal a b K pBar α β)
      {τ : ℝ | τ ≤ bhTauHat a b K pBar ∧ mConstReal a b K pBar τ < 1} := by
  intro τ₁ h₁ τ₂ h₂ hlt
  have hm_lt := mConstReal_strictMonoOn ha hb hK hp0 hp1 h₁.1 h₂.1 hlt
  have h1m₁ : 0 < 1 - mConstReal a b K pBar τ₁ := sub_pos.mpr h₁.2
  have h1m₂ : 0 < 1 - mConstReal a b K pBar τ₂ := sub_pos.mpr h₂.2
  rw [bhConstEquilReal_apply, bhConstEquilReal_apply,
    div_lt_div_iff₀ (mul_pos hβ h1m₁) (mul_pos hβ h1m₂)]
  have hdiff : 0 < β * (mConstReal a b K pBar τ₂ - mConstReal a b K pBar τ₁) :=
    mul_pos hβ (sub_pos.mpr hm_lt)
  linarith

/-- Strict antitonicity of `bhConstEquilReal a b K pBar α β` on
`{τ ≥ bhTauHat | mConstReal < 1}`. -/
theorem bhConstEquilReal_strictAntiOn {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (bhConstEquilReal a b K pBar α β)
      {τ : ℝ | bhTauHat a b K pBar ≤ τ ∧ mConstReal a b K pBar τ < 1} := by
  intro τ₁ h₁ τ₂ h₂ hlt
  have hm_lt := mConstReal_strictAntiOn ha hb hK hp0 hp1 h₁.1 h₂.1 hlt
  have h1m₁ : 0 < 1 - mConstReal a b K pBar τ₁ := sub_pos.mpr h₁.2
  have h1m₂ : 0 < 1 - mConstReal a b K pBar τ₂ := sub_pos.mpr h₂.2
  rw [bhConstEquilReal_apply, bhConstEquilReal_apply,
    div_lt_div_iff₀ (mul_pos hβ h1m₂) (mul_pos hβ h1m₁)]
  have hdiff : 0 < β * (mConstReal a b K pBar τ₁ - mConstReal a b K pBar τ₂) :=
    mul_pos hβ (sub_pos.mpr hm_lt)
  linarith

private lemma a_exp_sub_b_pos_of_growthRate_pos {a b K τ : ℝ} (hg : 0 < growthRate a b K τ) :
    0 < a * Real.exp (K * (τ + 1)) - b := by
  rw [growthRate_apply] at hg
  have hexp : Real.exp (-K * (τ + 1)) * Real.exp (K * (τ + 1)) = 1 := by
    rw [← Real.exp_add]; simp
  have hmul : 0 < (a - b * Real.exp (-K * (τ + 1))) * Real.exp (K * (τ + 1)) :=
    mul_pos hg (Real.exp_pos _)
  linear_combination hmul - b * hexp

private lemma deriv_bhConstEquilReal_factor {a b K pBar α β τ : ℝ} (hp : 0 < pBar) (hβ : 0 < β)
    (hm : mConstReal a b K pBar τ < 1) :
    deriv (bhConstEquilReal a b K pBar α β) τ =
      (pBar ^ (τ + 1) * Real.exp (-K * (τ + 1)) / (β * (1 - mConstReal a b K pBar τ) ^ 2)) *
        (b * K + (a * Real.exp (K * (τ + 1)) - b) * Real.log pBar) := by
  rw [(hasDerivAt_bhConstEquilReal a b K hp α hβ.ne' hm.ne).deriv,
    mConstRealDeriv_eq_factor_log]
  ring

private lemma deriv_bhConstEquilReal_factor_pos {pBar K β m : ℝ} (hp : 0 < pBar) (hβ : 0 < β)
    (hm : m < 1) (τ : ℝ) :
    0 < pBar ^ (τ + 1) * Real.exp (-K * (τ + 1)) / (β * (1 - m) ^ 2) :=
  div_pos (mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _))
    (mul_pos hβ (sq_pos_of_ne_zero (sub_pos.mpr hm).ne'))

/-- Equivalence $\frac{\partial N^*_+}{\partial \tau} < 0 \iff \overline{p} < \overline{p}_c(\tau)$
when $g(\tau) > 0$ and $m(\tau) < 1$. -/
theorem deriv_bhConstEquilReal_lt_zero_iff {a b K pBar α β τ : ℝ} (hg : 0 < growthRate a b K τ)
    (hp : 0 < pBar) (hβ : 0 < β) (hm : mConstReal a b K pBar τ < 1) :
    deriv (bhConstEquilReal a b K pBar α β) τ < 0 ↔ pBar < bhCriticalPBar a b K τ := by
  have hD := a_exp_sub_b_pos_of_growthRate_pos hg
  have hA := deriv_bhConstEquilReal_factor_pos (K := K) hp hβ hm τ
  rw [deriv_bhConstEquilReal_factor hp hβ hm, mul_pos_iff_pos_right hA, bhCriticalPBar_apply,
    ← Real.log_lt_iff_lt_exp hp]
  constructor <;> intro h
  · exact (lt_div_iff₀' hD).mpr (by linarith)
  · have hmul := (lt_div_iff₀' hD).mp h; linarith

/-- Equivalence $\frac{\partial N^*_+}{\partial \tau} = 0 \iff \overline{p} = \overline{p}_c(\tau)$
when $g(\tau) > 0$ and $m(\tau) < 1$. -/
theorem deriv_bhConstEquilReal_eq_zero_iff {a b K pBar α β τ : ℝ} (hg : 0 < growthRate a b K τ)
    (hp : 0 < pBar) (hβ : 0 < β) (hm : mConstReal a b K pBar τ < 1) :
    deriv (bhConstEquilReal a b K pBar α β) τ = 0 ↔ pBar = bhCriticalPBar a b K τ := by
  have hD := a_exp_sub_b_pos_of_growthRate_pos hg
  have hA := deriv_bhConstEquilReal_factor_pos (K := K) hp hβ hm τ
  rw [deriv_bhConstEquilReal_factor hp hβ hm, mul_eq_zero, or_iff_right hA.ne',
    bhCriticalPBar_apply]
  constructor <;> intro h
  · have hlog : Real.log pBar = -b * K / (a * Real.exp (K * (τ + 1)) - b) :=
      (eq_div_iff hD.ne').mpr (by linarith)
    rw [← Real.exp_log hp, hlog]
  · rw [h, Real.log_exp]; field_simp [hD.ne']; ring

/-- Equivalence $\frac{\partial N^*_+}{\partial \tau} > 0 \iff \overline{p}_c(\tau) < \overline{p}$
when $g(\tau) > 0$ and $m(\tau) < 1$. -/
theorem deriv_bhConstEquilReal_gt_zero_iff {a b K pBar α β τ : ℝ} (hg : 0 < growthRate a b K τ)
    (hp : 0 < pBar) (hβ : 0 < β) (hm : mConstReal a b K pBar τ < 1) :
    0 < deriv (bhConstEquilReal a b K pBar α β) τ ↔ bhCriticalPBar a b K τ < pBar := by
  have hD := a_exp_sub_b_pos_of_growthRate_pos hg
  have hA := deriv_bhConstEquilReal_factor_pos (K := K) hp hβ hm τ
  rw [deriv_bhConstEquilReal_factor hp hβ hm, mul_pos_iff_of_pos_left hA, bhCriticalPBar_apply]
  calc 0 < b * K + (a * Real.exp (K * (τ + 1)) - b) * Real.log pBar
      ↔ -b * K / (a * Real.exp (K * (τ + 1)) - b) < Real.log pBar := by
          constructor <;> intro h
          · exact (div_lt_iff₀' hD).mpr (by linarith)
          · have hmul := (div_lt_iff₀' hD).mp h; linarith
    _ ↔ Real.exp (-b * K / (a * Real.exp (K * (τ + 1)) - b)) < pBar := by
          rw [← Real.exp_lt_exp, Real.exp_log hp]

/-- Asymptotic limit `bhConstEquilReal a b K pBar α β τ → -α / β` as `τ → ∞`. -/
theorem tendsto_bhConstEquilReal_atTop (a b : ℝ) {K pBar : ℝ} (hK : 0 < K) (hp0 : 0 < pBar)
    (hp1 : pBar < 1) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    Tendsto (bhConstEquilReal a b K pBar α β) atTop (𝓝 (-α / β)) := by
  have hm := tendsto_mConstReal_atTop a b hK hp0 hp1
  have hnum : Tendsto (fun τ : ℝ ↦ (1 + α) * mConstReal a b K pBar τ - α) atTop (𝓝 (-α)) := by
    simpa only [mul_zero, zero_sub] using (hm.const_mul (1 + α)).sub_const α
  have hden : Tendsto (fun τ : ℝ ↦ β * (1 - mConstReal a b K pBar τ)) atTop (𝓝 β) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hm).const_mul β
  exact hnum.div hden hβ

end CriticalThresholdsAndCalculus

/-! ### 3. Disproofs (`Erratum 3`, `Erratum 4`) and sharp repairs -/

section ExistenceAndErrata

private lemma witness_params_one_quarter :
    let pBar : ℝ := Real.exp (-1 / 4)
    (0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 1 * Real.exp (-1) < (1 : ℝ) ∧
      0 < pBar ∧ pBar < 1 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ)) ∧
    (∀ τ : ℝ, 0 ≤ τ → 0 < mConstReal 1 1 1 pBar τ ∧ mConstReal 1 1 1 pBar τ < 1) ∧
    (1 : ℝ) / (1 + 1) < bhPeakValue 1 1 1 pBar ∧
    mConstReal 1 1 1 pBar 0 < (1 : ℝ) / (1 + 1) ∧
    0 < bhTauHat 1 1 1 pBar := by
  intro pBar
  have hp0 : 0 < pBar := Real.exp_pos _
  have hp1 : pBar < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hab : 1 * Real.exp (-1) < (1 : ℝ) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hm_bounds : ∀ τ : ℝ, 0 ≤ τ →
      0 < mConstReal 1 1 1 pBar τ ∧ mConstReal 1 1 1 pBar τ < 1 := fun τ hτ ↦ by
    refine ⟨mConstReal_pos zero_lt_one zero_lt_one hab hp0 hτ, ?_⟩
    rw [mConstReal_apply]
    have hg1 := growthRate_lt_self (a := (1 : ℝ)) (K := (1 : ℝ)) zero_lt_one τ
    have hg0 := growthRate_pos zero_lt_one zero_lt_one hab hτ
    have hp_lt := constImmatureSurv_lt_one hp0 hp1 hτ
    have hp_pos := constImmatureSurv_pos hp0 τ
    rw [constImmatureSurv_apply] at hp_lt hp_pos
    nlinarith
  have hP : -Real.log pBar = 1 / 4 := by dsimp [pBar]; rw [Real.log_exp]; ring
  have hpeak : (1 : ℝ) / (1 + 1) < bhPeakValue 1 1 1 pBar := by
    rw [bhPeakValue_apply, hP]
    rw [show (1 * (1 / 4) / (1 * (1 / 4 + 1)) : ℝ) = 1 / 5 by norm_num,
      show ((1 / 4 : ℝ) / 1) = 1 / 4 by norm_num,
      show (1 * 1 / (1 / 4 + 1) : ℝ) = 4 / 5 by norm_num]
    have hpow_mul : ((1 / 5 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 1 / 5 := by
      rw [← Real.rpow_natCast ((1 / 5 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpow4 : (1 / 2 : ℝ) ^ (4 : ℕ) < ((1 / 5 : ℝ) ^ (1 / 4 : ℝ) * (4 / 5)) ^ (4 : ℕ) := by
      rw [mul_pow, hpow_mul]; norm_num
    have hlt := lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow4
    linarith
  have hm0_lt : mConstReal 1 1 1 pBar 0 < (1 : ℝ) / (1 + 1) := by
    rw [mConstReal_apply, growthRate_apply]
    have hexp_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv_lt : Real.exp (-1 : ℝ) < 37 / 100 := by
      rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos 1)]; linarith
    have hinv_gt : (25 / 68 : ℝ) < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]; linarith
    have hfac : 1 - Real.exp (-1 * (0 + 1 : ℝ)) < 16 / 25 := by
      rw [show (-1 * (0 + 1 : ℝ)) = -1 by ring]; linarith
    have hfac_nn : 0 ≤ 1 - Real.exp (-1 * (0 + 1 : ℝ)) := by
      rw [show (-1 * (0 + 1 : ℝ)) = -1 by ring]
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    have hp_pow4 : (pBar ^ (0 + 1 : ℝ)) ^ (4 : ℕ) = Real.exp (-1 : ℝ) := by
      dsimp [pBar]; rw [zero_add, Real.rpow_one, ← Real.exp_nat_mul]; norm_num
    have hm4_lt : ((1 - 1 * Real.exp (-1 * (0 + 1 : ℝ))) * pBar ^ (0 + 1 : ℝ)) ^ (4 : ℕ) <
        (1 / 2 : ℝ) ^ (4 : ℕ) := by
      rw [one_mul, mul_pow, hp_pow4]
      have hfac4 : (1 - Real.exp (-1 * (0 + 1 : ℝ))) ^ (4 : ℕ) < (16 / 25 : ℝ) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ hfac hfac_nn (by decide)
      calc (1 - Real.exp (-1 * (0 + 1 : ℝ))) ^ (4 : ℕ) * Real.exp (-1 : ℝ)
          < (16 / 25 : ℝ) ^ (4 : ℕ) * (37 / 100) :=
            mul_lt_mul hfac4 hinv_lt.le (Real.exp_pos _) (by positivity)
        _ < (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hlt := lt_of_pow_lt_pow_left₀ 4 (by norm_num) hm4_lt
    linarith
  have htau_hat : 0 < bhTauHat 1 1 1 pBar := by
    rw [bhTauHat_apply, hP]
    have h3e : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have harg : 1 < (1 * (1 / 4) + 1 * 1) / (1 * Real.exp 1 * (1 / 4)) := by
      rw [one_lt_div (by positivity)]; linarith
    have hlog := Real.log_pos harg
    linarith
  exact ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, hab, hp0, hp1, zero_lt_one, zero_lt_one⟩,
    hm_bounds, hpeak, hm0_lt, htau_hat⟩

/-- Disproof of the existence-interval claim when $\widehat{\tau} < 0$: at
`a = 3, b = 3, K = 1, pBar = Real.exp (-1), α = 13 / 5, β = 1`, all standing assumptions and
`0 < mConstReal ... τ < 1` (`τ ≥ 0`) hold, `α / (1 + α) < bhPeakValue` and `m(0) < α / (1 + α)`,
yet `bhTauHat < 0` and `bhConstEquilReal ... τ ≤ 0` for all `τ ≥ 0`, so no persistence interval
`(τ₁, τ₂) ⊆ (0, ∞)` exists. -/
theorem bhNstarex_counterexample :
    let a : ℝ := 3
    let b : ℝ := 3
    let K : ℝ := 1
    let pBar : ℝ := Real.exp (-1)
    let α : ℝ := 13 / 5
    let β : ℝ := 1
    (0 < a ∧ 0 < b ∧ 0 < K ∧ b * Real.exp (-K) < a ∧ 0 < pBar ∧ pBar < 1 ∧ 0 < α ∧ 0 < β) ∧
      (∀ τ : ℝ, 0 ≤ τ → 0 < mConstReal a b K pBar τ ∧ mConstReal a b K pBar τ < 1) ∧
      α / (1 + α) < bhPeakValue a b K pBar ∧
      mConstReal a b K pBar 0 < α / (1 + α) ∧
      bhTauHat a b K pBar < 0 ∧
      (∀ τ : ℝ, 0 ≤ τ → bhConstEquilReal a b K pBar α β τ ≤ 0) ∧
      ¬ ∃ τ₁ τ₂ : ℝ, 0 < τ₁ ∧ τ₁ < τ₂ ∧
        ∀ τ : ℝ, 0 ≤ τ → (0 < bhConstEquilReal a b K pBar α β τ ↔ τ ∈ Set.Ioo τ₁ τ₂) := by
  intro a b K pBar α β
  have hp0 : 0 < pBar := Real.exp_pos (-1)
  have hp1 : pBar < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hab : b * Real.exp (-K) < a := by
    have h1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [a, b, K]; linarith
  have hm_formula : ∀ τ : ℝ, mConstReal a b K pBar τ =
      3 * Real.exp (-(τ + 1)) * (1 - Real.exp (-(τ + 1))) := fun τ ↦ by
    have hpow : pBar ^ (τ + 1) = Real.exp (-(τ + 1)) := by
      dsimp [pBar]; rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]; ring_nf
    rw [mConstReal_apply, growthRate_apply, hpow]; dsimp [a, b, K]; ring_nf
  have hm_bounds : ∀ τ : ℝ, 0 ≤ τ →
      0 < mConstReal a b K pBar τ ∧ mConstReal a b K pBar τ < 1 := fun τ hτ ↦ by
    rw [hm_formula τ]
    have hu_pos : 0 < Real.exp (-(τ + 1)) := Real.exp_pos _
    have hu_lt : Real.exp (-(τ + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact ⟨mul_pos (mul_pos (by norm_num) hu_pos) (by linarith),
      by nlinarith [sq_nonneg (Real.exp (-(τ + 1)) - 1 / 2)]⟩
  have hP : -Real.log pBar = 1 := by simp [pBar]
  have hpeak : α / (1 + α) < bhPeakValue a b K pBar := by
    rw [bhPeakValue_apply, hP]; dsimp [a, b, K, α]; norm_num
  have hm0_lt : mConstReal a b K pBar 0 < α / (1 + α) := by
    rw [hm_formula 0]
    have hexp_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hu_lt : Real.exp (-1 : ℝ) < 10 / 27 := by
      rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos 1)]; linarith
    have hu_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
    have hsq : (7 / 54 : ℝ) ^ 2 < (Real.exp (-1 : ℝ) - 1 / 2) ^ 2 := by
      have hsub : (7 / 54 : ℝ) < 1 / 2 - Real.exp (-1 : ℝ) := by linarith
      nlinarith
    have hbound : 3 * Real.exp (-(0 + 1)) * (1 - Real.exp (-(0 + 1))) < 170 / 243 := by
      rw [show -(0 + 1 : ℝ) = -1 by ring]; nlinarith
    have hcmp : (170 / 243 : ℝ) < α / (1 + α) := by dsimp [α]; norm_num
    linarith
  have htau_hat : bhTauHat a b K pBar < 0 := by
    rw [bhTauHat_apply, hP]
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have harg_lt : (b * 1 + b * K) / (a * Real.exp K * 1) < 1 := by
      dsimp [a, b, K]; rw [div_lt_one (by positivity)]; linarith
    have hlog_neg := Real.log_neg (by dsimp [a, b, K]; positivity) harg_lt
    dsimp [K]; linarith
  have hβ_pos : 0 < β := by dsimp [β]; norm_num
  have hnonpos : ∀ τ : ℝ, 0 ≤ τ → bhConstEquilReal a b K pBar α β τ ≤ 0 := fun τ hτ ↦ by
    have hm_le : mConstReal a b K pBar τ ≤ mConstReal a b K pBar 0 :=
      (mConstReal_strictAntiOn (by dsimp [a]; norm_num) (by dsimp [b]; norm_num)
        (by dsimp [K]; norm_num) hp0 hp1).antitoneOn htau_hat.le (htau_hat.le.trans hτ) hτ
    have hm_lt : mConstReal a b K pBar τ < α / (1 + α) := hm_le.trans_lt hm0_lt
    have hpers : ¬ α < (1 + α) * mConstReal a b K pBar τ := by
      have h1α : 0 < 1 + α := by dsimp [α]; norm_num
      have hlt' := (lt_div_iff₀' h1α).mp hm_lt
      linarith
    exact not_lt.mp ((bhConstEquilReal_pos_iff a b K pBar α hβ_pos τ
      (hm_bounds τ hτ).2).not.mpr hpers)
  refine ⟨⟨by dsimp [a]; norm_num, by dsimp [b]; norm_num, by dsimp [K]; norm_num, hab, hp0, hp1,
      by dsimp [α]; norm_num, hβ_pos⟩,
    hm_bounds, hpeak, hm0_lt, htau_hat, hnonpos, ?_⟩
  rintro ⟨τ₁, τ₂, hτ₁_pos, hτ₁₂, hiff⟩
  have hmid_pos : 0 ≤ (τ₁ + τ₂) / 2 := by linarith
  have heq_pos := (hiff ((τ₁ + τ₂) / 2) hmid_pos).mpr ⟨by linarith, by linarith⟩
  linarith [hnonpos ((τ₁ + τ₂) / 2) hmid_pos]

/-- Counterexample refuting the literal condition `m(0) ≥ 0 → τ₁ ≤ 0` on `(0, τ₂)` (`0 < τ₂`)
at `a = 1, b = 1, K = 1, pBar = Real.exp (-1 / 4), α = 1, β = 1`. -/
theorem bhNstarex_counterexample_m0_nonneg :
    let a : ℝ := 1
    let b : ℝ := 1
    let K : ℝ := 1
    let pBar : ℝ := Real.exp (-1 / 4)
    let α : ℝ := 1
    let β : ℝ := 1
    (0 < a ∧ 0 < b ∧ 0 < K ∧ b * Real.exp (-K) < a ∧ 0 < pBar ∧ pBar < 1 ∧ 0 < α ∧ 0 < β) ∧
      (∀ τ : ℝ, 0 ≤ τ → 0 < mConstReal a b K pBar τ ∧ mConstReal a b K pBar τ < 1) ∧
      α / (1 + α) < bhPeakValue a b K pBar ∧
      0 ≤ mConstReal a b K pBar 0 ∧
      mConstReal a b K pBar 0 < α / (1 + α) ∧
      0 < bhTauHat a b K pBar ∧
      ¬ ∃ τ₁ τ₂ : ℝ, τ₁ ≤ 0 ∧ 0 < τ₂ ∧
        ∀ τ : ℝ, 0 < τ → τ < τ₂ → 0 < bhConstEquilReal a b K pBar α β τ := by
  intro a b K pBar α β
  obtain ⟨hpars, hm_bounds, hpeak, hm0_lt, htau_hat⟩ := witness_params_one_quarter
  refine ⟨hpars, hm_bounds, hpeak, (hm_bounds 0 le_rfl).1.le, hm0_lt, htau_hat, ?_⟩
  rintro ⟨τ₁, τ₂, _, hτ₂_pos, hpos_on⟩
  have hev : ∀ᶠ τ in 𝓝[Set.Ioi 0] 0, mConstReal a b K pBar τ < α / (1 + α) :=
    (continuous_mConstReal a b K hpars.2.2.2.2.1).continuousAt.continuousWithinAt.eventually
      (Iio_mem_nhds hm0_lt)
  have hIoo : Set.Ioo (0 : ℝ) τ₂ ∈ 𝓝[Set.Ioi 0] 0 :=
    Filter.mem_of_superset
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hτ₂_pos)))
      fun _ ht ↦ ⟨ht.1, ht.2⟩
  obtain ⟨τ, hm_lt, hτ_pos, hτ_lt⟩ := (hev.and hIoo).exists
  have hpos_τ := hpos_on τ hτ_pos hτ_lt
  have hnot_pers : ¬ α < (1 + α) * mConstReal a b K pBar τ := by
    have hlt' := (lt_div_iff₀' (by dsimp [α]; norm_num : (0 : ℝ) < 1 + α)).mp hm_lt
    linarith
  exact hnot_pers ((bhConstEquilReal_pos_iff a b K pBar α hpars.2.2.2.2.2.2.2 τ
    (hm_bounds τ hτ_pos.le).2).mp hpos_τ)

/-- Witness showing the necessity of the guard `mConstReal ... τ < 1` for positivity of
`bhConstEquilReal`: at `a = 4, b = 1, K = 1, pBar = 1 / 2, α = 1, β = 1, τ = 0`, all
standing assumptions and `α / (1 + α) < mConstReal ... 0` hold, yet `1 < mConstReal ... 0` and
`bhConstEquilReal ... 0 < 0`. -/
theorem bhNstarex_counterexample_m_ge_one :
    let a : ℝ := 4
    let b : ℝ := 1
    let K : ℝ := 1
    let pBar : ℝ := 1 / 2
    let α : ℝ := 1
    let β : ℝ := 1
    (0 < a ∧ 0 < b ∧ 0 < K ∧ b * Real.exp (-K) < a ∧ 0 < pBar ∧ pBar < 1 ∧ 0 < α ∧ 0 < β) ∧
      α / (1 + α) < mConstReal a b K pBar 0 ∧
      1 < mConstReal a b K pBar 0 ∧
      bhConstEquilReal a b K pBar α β 0 < 0 := by
  intro a b K pBar α β
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hm_gt : (3 / 2 : ℝ) < mConstReal a b K pBar 0 := by
    rw [mConstReal_apply, growthRate_apply]; dsimp [a, b, K, pBar]; norm_num; linarith
  have heq_neg : bhConstEquilReal a b K pBar α β 0 < 0 := by
    rw [bhConstEquilReal_apply]; dsimp [a, b, K, pBar, α, β] at *
    exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  refine ⟨⟨by dsimp [a]; norm_num, by dsimp [b]; norm_num, by dsimp [K]; norm_num,
      by dsimp [a, b, K]; linarith, by dsimp [pBar]; norm_num, by dsimp [pBar]; norm_num,
      by dsimp [α]; norm_num, by dsimp [β]; norm_num⟩, ?_, by linarith, heq_neg⟩
  dsimp [α]; linarith

/-- Sharp extinction/non-persistence repair: when `bhPeakValue a b K pBar ≤ α / (1 + α)`, for
every `τ : ℝ`, `mConstReal a b K pBar τ ≤ α / (1 + α)` and `bhConstEquilReal ... τ ≤ 0`, and
for every `τ : ℕ`, `bhConstStep` has no positive diagonal fixed point. -/
theorem bhNstarex_nonpersist_of_peak_le {a b K pBar α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hK : 0 < K) (hp0 : 0 < pBar) (hp1 : pBar < 1) (hα : 0 < α) (hβ : 0 < β)
    (hpeak : bhPeakValue a b K pBar ≤ α / (1 + α)) :
    (∀ τ : ℝ, mConstReal a b K pBar τ ≤ α / (1 + α) ∧
        mConstReal a b K pBar τ < 1 ∧
        bhConstEquilReal a b K pBar α β τ ≤ 0) ∧
      (∀ τ : ℕ, ∀ x : ℝ, 0 < x → bhConstStep a b K pBar α β τ (fun _ ↦ x) ≠ x) := by
  have h1α : 0 < 1 + α := by linarith
  have hfrac_lt : α / (1 + α) < 1 := (div_lt_one h1α).mpr (by linarith)
  have hm_real : ∀ τ : ℝ, mConstReal a b K pBar τ ≤ α / (1 + α) ∧
      mConstReal a b K pBar τ < 1 ∧ bhConstEquilReal a b K pBar α β τ ≤ 0 := fun τ ↦ by
    have hm_le := (mConstReal_le_bhPeakValue ha hb hK hp0 hp1 τ).trans hpeak
    have hm_lt1 := hm_le.trans_lt hfrac_lt
    have hpers : ¬ α < (1 + α) * mConstReal a b K pBar τ := by
      have hmul := (le_div_iff₀' h1α).mp hm_le; linarith
    have heq_le := not_lt.mp ((bhConstEquilReal_pos_iff a b K pBar α hβ τ hm_lt1).not.mpr hpers)
    exact ⟨hm_le, hm_lt1, heq_le⟩
  refine ⟨hm_real, fun τ x hx hfix ↦ ?_⟩
  have hm_nat : mConst a b K pBar τ ≤ α / (1 + α) := by
    rw [mConst_eq_mConstReal a b K hp0 τ]; exact (hm_real τ).1
  have hp_lt : bevHoltSurv α β x < 1 / (1 + α) := by
    simpa [bevHoltSurv_zero] using (isMatureSurvival_bevHoltSurv hα hβ).lt_eval_zero hx
  have hsum_lt : bevHoltSurv α β x + mConst a b K pBar τ < 1 := by
    have h1 : 1 / (1 + α) + α / (1 + α) = 1 := by field_simp [h1α.ne']
    linarith
  rw [bhConstStep_apply] at hfix; nlinarith

/-- Sharp existence of the real persistence interval `(τ₁, τ₂)` around `bhTauHat` whenever
`α / (1 + α) < bhPeakValue a b K pBar`. -/
theorem bhNstarex_exists_real_interval {a b K pBar α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hK : 0 < K) (hp0 : 0 < pBar) (hp1 : pBar < 1) (hα : 0 < α) (hβ : 0 < β)
    (hpeak : α / (1 + α) < bhPeakValue a b K pBar) :
    ∃ τ₁ τ₂ : ℝ,
      τ₁ < bhTauHat a b K pBar ∧
      bhTauHat a b K pBar < τ₂ ∧
      mConstReal a b K pBar τ₁ = α / (1 + α) ∧
      mConstReal a b K pBar τ₂ = α / (1 + α) ∧
      (∀ τ : ℝ, α / (1 + α) < mConstReal a b K pBar τ ↔ τ ∈ Set.Ioo τ₁ τ₂) ∧
      (∀ τ : ℝ, mConstReal a b K pBar τ < 1 →
        (0 < bhConstEquilReal a b K pBar α β τ ↔ τ ∈ Set.Ioo τ₁ τ₂)) := by
  set τHat := bhTauHat a b K pBar
  set L := α / (1 + α)
  have h1α : 0 < 1 + α := by linarith
  have hL_pos : 0 < L := div_pos hα h1α
  have hcont := continuous_mConstReal a b K hp0
  have hm_peak : L < mConstReal a b K pBar τHat := by rwa [mConstReal_at_bhTauHat ha hb hK hp0 hp1]
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp
    ((tendsto_atBot.mp (tendsto_mConstReal_atBot a hb hK hp0 hp1)) (L - 1))
  let a₀ : ℝ := min R₁ (τHat - 1)
  have ha₀_lt : a₀ < τHat := (min_le_right R₁ (τHat - 1)).trans_lt (by linarith)
  have hma₀_lt : mConstReal a b K pBar a₀ < L :=
    (hR₁ a₀ (min_le_left R₁ (τHat - 1))).trans_lt (by linarith)
  obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ := intermediate_value_Icc ha₀_lt.le hcont.continuousOn
    ⟨hma₀_lt.le, hm_peak.le⟩
  have hτ₁_lt : τ₁ < τHat := lt_of_le_of_ne hτ₁_mem.2 fun heq ↦ by
    subst heq; exact lt_irrefl _ (hτ₁_eq ▸ hm_peak)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    ((tendsto_mConstReal_atTop a b hK hp0 hp1).eventually (Iio_mem_nhds hL_pos))
  let b₀ : ℝ := max R₂ (τHat + 1)
  have hb₀_gt : τHat < b₀ := lt_of_lt_of_le (by linarith) (le_max_right R₂ (τHat + 1))
  have hmb₀_lt : mConstReal a b K pBar b₀ < L := hR₂ b₀ (le_max_left R₂ (τHat + 1))
  obtain ⟨τ₂, hτ₂_mem, hτ₂_eq⟩ := intermediate_value_Icc' hb₀_gt.le hcont.continuousOn
    ⟨hmb₀_lt.le, hm_peak.le⟩
  have hτ₂_gt : τHat < τ₂ := lt_of_le_of_ne hτ₂_mem.1 fun heq ↦ by
    subst heq; exact lt_irrefl _ (hτ₂_eq ▸ hm_peak)
  have hiff_m : ∀ τ : ℝ, L < mConstReal a b K pBar τ ↔ τ ∈ Set.Ioo τ₁ τ₂ := fun τ ↦ by
    constructor
    · intro hlt
      constructor
      · by_contra! hle
        have hmono := (mConstReal_strictMonoOn ha hb hK hp0 hp1).monotoneOn
          (hle.trans hτ₁_lt.le) hτ₁_lt.le hle
        linarith
      · by_contra! hle
        have hanti := (mConstReal_strictAntiOn ha hb hK hp0 hp1).antitoneOn
          hτ₂_gt.le (hτ₂_gt.le.trans hle) hle
        linarith
    · rintro ⟨h1, h2⟩
      rcases le_total τ τHat with hle | hge
      · linarith [mConstReal_strictMonoOn ha hb hK hp0 hp1 hτ₁_lt.le hle h1]
      · linarith [mConstReal_strictAntiOn ha hb hK hp0 hp1 hge hτ₂_gt.le h2]
  refine ⟨τ₁, τ₂, hτ₁_lt, hτ₂_gt, hτ₁_eq, hτ₂_eq, hiff_m, fun τ hm_lt ↦ ?_⟩
  rw [bhConstEquilReal_pos_iff a b K pBar α hβ τ hm_lt, ← hiff_m τ]
  exact (div_lt_iff₀' h1α).symm

/-- Uniqueness of the endpoints `(τ₁, τ₂)` satisfying `τ₁ < τ₂` and the persistence-interval
equivalence `α / (1 + α) < mConstReal a b K pBar τ ↔ τ ∈ Set.Ioo τ₁ τ₂`. -/
theorem bhNstarex_interval_unique {a b K pBar α τ₁ τ₂ τ₁' τ₂' : ℝ}
    (h₁₂ : τ₁ < τ₂) (h₁₂' : τ₁' < τ₂')
    (hiff : ∀ τ : ℝ, α / (1 + α) < mConstReal a b K pBar τ ↔ τ ∈ Set.Ioo τ₁ τ₂)
    (hiff' : ∀ τ : ℝ, α / (1 + α) < mConstReal a b K pBar τ ↔ τ ∈ Set.Ioo τ₁' τ₂') :
    τ₁ = τ₁' ∧ τ₂ = τ₂' := by
  have heq : Set.Ioo τ₁ τ₂ = Set.Ioo τ₁' τ₂' := by ext τ; rw [← hiff τ, hiff' τ]
  have h1 : τ₁ = τ₁' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hz_lt := lt_min h₁₂ hlt
      have hz_l := min_le_left τ₂ τ₁'; have hz_r := min_le_right τ₂ τ₁'
      have hz' : (τ₁ + min τ₂ τ₁') / 2 ∈ Set.Ioo τ₁' τ₂' := heq ▸ ⟨by linarith, by linarith⟩
      linarith [hz'.1]
    · have hz_lt := lt_min h₁₂' hgt
      have hz_l := min_le_left τ₂' τ₁; have hz_r := min_le_right τ₂' τ₁
      have hz : (τ₁' + min τ₂' τ₁) / 2 ∈ Set.Ioo τ₁ τ₂ := heq.symm ▸ ⟨by linarith, by linarith⟩
      linarith [hz.1]
  have h2 : τ₂ = τ₂' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm_l := le_max_left τ₁ τ₂; have hm_r := le_max_right τ₁ τ₂
      have hm_lt := max_lt (h1 ▸ h₁₂') hlt
      have hz : (max τ₁ τ₂ + τ₂') / 2 ∈ Set.Ioo τ₁ τ₂ := by
        rw [heq, ← h1]; exact ⟨by linarith, by linarith⟩
      linarith [hz.2]
    · have hm_l := le_max_left τ₁' τ₂'; have hm_r := le_max_right τ₁' τ₂'
      have hm_lt := max_lt (h1.symm ▸ h₁₂) hgt
      have hz' : (max τ₁' τ₂' + τ₂) / 2 ∈ Set.Ioo τ₁' τ₂' := by
        rw [← heq, h1]; exact ⟨by linarith, by linarith⟩
      linarith [hz'.2]
  exact ⟨h1, h2⟩

/-- Sharp sign classification of the persistence endpoints `(τ₁, τ₂)` at `τ = 0` relative to
`bhTauHat`:
1. `m(0) < α / (1 + α)` and `0 < bhTauHat` implies `0 < τ₁` and `Set.Ioo τ₁ τ₂ ⊆ Set.Ioi 0`.
2. `m(0) < α / (1 + α)` and `bhTauHat ≤ 0` implies `τ₂ < 0` (so `τ₂ ≤ 0`).
3. `α / (1 + α) < m(0)` implies `τ₁ < 0` and `0 < τ₂`.
4. `α / (1 + α) ≤ m(0)` and `0 < bhTauHat` implies `τ₁ ≤ 0` and `0 < τ₂`.
5. `α / (1 + α) = m(0)` and `bhTauHat ≤ 0` implies `τ₁ < 0` and `τ₂ = 0`. -/
theorem bhNstarex_sign_cases {a b K pBar α τ₁ τ₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1)
    (hτ₁ : τ₁ < bhTauHat a b K pBar) (hτ₂ : bhTauHat a b K pBar < τ₂)
    (hm₁ : mConstReal a b K pBar τ₁ = α / (1 + α))
    (hm₂ : mConstReal a b K pBar τ₂ = α / (1 + α))
    (hiff : ∀ τ : ℝ, α / (1 + α) < mConstReal a b K pBar τ ↔ τ ∈ Set.Ioo τ₁ τ₂) :
    (mConstReal a b K pBar 0 < α / (1 + α) → 0 < bhTauHat a b K pBar →
        0 < τ₁ ∧ Set.Ioo τ₁ τ₂ ⊆ Set.Ioi 0) ∧
      (mConstReal a b K pBar 0 < α / (1 + α) → bhTauHat a b K pBar ≤ 0 →
        τ₂ < 0 ∧ τ₂ ≤ 0) ∧
      (α / (1 + α) < mConstReal a b K pBar 0 → τ₁ < 0 ∧ 0 < τ₂) ∧
      (α / (1 + α) ≤ mConstReal a b K pBar 0 → 0 < bhTauHat a b K pBar →
        τ₁ ≤ 0 ∧ 0 < τ₂) ∧
      (α / (1 + α) = mConstReal a b K pBar 0 → bhTauHat a b K pBar ≤ 0 →
        τ₁ < 0 ∧ τ₂ = 0) := by
  have hm0_not_mem : mConstReal a b K pBar 0 < α / (1 + α) →
      (0 : ℝ) ∉ Set.Ioo τ₁ τ₂ := fun hm0 hmem ↦ lt_irrefl _ (hm0.trans ((hiff 0).mpr hmem))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm0 hhat
    have h0_le : 0 ≤ τ₁ := by by_contra! hneg; exact hm0_not_mem hm0 ⟨hneg, hhat.trans hτ₂⟩
    have h0_lt : 0 < τ₁ := lt_of_le_of_ne h0_le fun heq ↦ by
      subst heq; exact lt_irrefl _ (hm₁ ▸ hm0)
    exact ⟨h0_lt, fun _ ht ↦ h0_lt.trans ht.1⟩
  · intro hm0 hhat
    have h2_le : τ₂ ≤ 0 := by
      by_contra! hpos; exact hm0_not_mem hm0 ⟨hτ₁.trans_le hhat, hpos⟩
    have h2_lt : τ₂ < 0 := lt_of_le_of_ne h2_le fun heq ↦ by
      subst heq; exact lt_irrefl _ (hm₂ ▸ hm0)
    exact ⟨h2_lt, h2_lt.le⟩
  · intro hm0; exact (hiff 0).mp hm0
  · intro hm0 hhat
    rcases eq_or_lt_of_le hm0 with heq | hlt
    · have hinj := (mConstReal_strictMonoOn ha hb hK hp0 hp1).injOn
      exact ⟨(hinj hτ₁.le hhat.le (hm₁.trans heq)).le, hhat.trans hτ₂⟩
    · have hmem := (hiff 0).mp hlt; exact ⟨hmem.1.le, hmem.2⟩
  · intro heq hhat
    have hinj := (mConstReal_strictAntiOn ha hb hK hp0 hp1).injOn
    exact ⟨hτ₁.trans_le hhat, hinj hτ₂.le hhat (hm₂.trans heq)⟩

/-- Counterexample refuting $\widehat{\tau} > 0$ under all standing assumptions, assumption `(A)`,
and existence of `bhConstEquil > 0`: at `a = 1, b = 1, K = 1, pBar = Real.exp (-1), α = 1 / 10,
β = 1, τ = 0`, all hypotheses hold while `bhTauHat < 0`. -/
theorem bhThmexNstar_counterexample_tauHat_neg :
    let a : ℝ := 1
    let b : ℝ := 1
    let K : ℝ := 1
    let pBar : ℝ := Real.exp (-1)
    let α : ℝ := 1 / 10
    let β : ℝ := 1
    let τ : ℕ := 0
    (0 < a ∧ 0 < b ∧ 0 < K ∧ b * Real.exp (-K) < a ∧ 0 < pBar ∧ pBar < 1 ∧ 0 < α ∧ 0 < β) ∧
      (fun _ : Fin (τ + 1) ↦ (1 : ℝ)) ∈ nontrivialNonneg τ ∧
      0 < mConst a b K pBar τ ∧
      mConst a b K pBar τ < 1 ∧
      0 < bhConstEquil a b K pBar α β τ ∧
      bhTauHat a b K pBar < 0 := by
  intro a b K pBar α β τ
  have hp0 : 0 < pBar := Real.exp_pos (-1)
  have hp1 : pBar < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hab : b * Real.exp (-K) < a := by
    have h1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [a, b, K]; linarith
  have hm_pos : 0 < mConst a b K pBar τ :=
    mConst_pos (by dsimp [b]; norm_num) (by dsimp [K]; norm_num) hab hp0 τ
  have hm_lt : mConst a b K pBar τ < 1 := by
    rw [mConst_apply]
    have hg0 := growthRate_pos_nat (a := a) (b := b) (K := K) (by dsimp [b]; norm_num)
      (by dsimp [K]; norm_num) hab τ
    have hg1 := growthRate_lt_self (a := a) (b := b) (K := K) (by dsimp [b]; norm_num) τ
    have hp_lt := constImmatureSurvNat_lt_one hp0 hp1 τ
    have hp_pos := constImmatureSurvNat_pos hp0 τ
    rw [constImmatureSurvNat_apply] at hp_lt hp_pos
    nlinarith
  have heq_pos : 0 < bhConstEquil a b K pBar α β τ := by
    rw [bhConstEquil_pos_iff a b K pBar α (by dsimp [β]; norm_num) τ hm_lt]
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h3e : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos 1)]; linarith
    have hinv_gt : (1 / 3 : ℝ) < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]; linarith
    have hm_gt : (1 / 6 : ℝ) < mConst a b K pBar τ := by
      rw [mConst_apply, growthRate_apply]; dsimp [a, b, K, pBar, τ]; norm_num; nlinarith
    rw [mConst_apply, growthRate_apply] at hm_gt
    dsimp [α]; linarith
  have htau_hat : bhTauHat a b K pBar < 0 := by
    have hP : -Real.log pBar = 1 := by simp [pBar]
    rw [bhTauHat_apply, hP]
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have harg_lt : (b * 1 + b * K) / (a * Real.exp K * 1) < 1 := by
      dsimp [a, b, K]; rw [div_lt_one (by positivity)]; linarith
    have hlog_neg := Real.log_neg (by dsimp [a, b, K]; positivity) harg_lt
    dsimp [K]; linarith
  refine ⟨⟨by dsimp [a]; norm_num, by dsimp [b]; norm_num, by dsimp [K]; norm_num, hab, hp0, hp1,
      by dsimp [α]; norm_num, by dsimp [β]; norm_num⟩,
    ⟨fun _ ↦ zero_le_one, ⟨0, zero_lt_one⟩⟩, hm_pos, hm_lt, heq_pos, htau_hat⟩

end ExistenceAndErrata

/-! ### 4. Extinction, local and global stability, and non-vacuity witness -/

section GlobalAndLocalStability

/-- Extinction regime (`thm:N0GAS`): when `0 ≤ mConst a b K pBar τ` and
`(1 + α) * mConst a b K pBar τ < α`, `0` is the unique nonnegative equilibrium and is both
globally asymptotically stable on `nonnegOrthant τ` and unconditionally locally asymptotically
stable. -/
theorem bhConst_zero_gas_of_lt {a b K pBar α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (τ : ℕ)
    (hm_nn : 0 ≤ mConst a b K pBar τ) (hlt : (1 + α) * mConst a b K pBar τ < α) :
    (∀ x : ℝ, 0 ≤ x → (bhConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔ x = 0)) ∧
      (∀ x ∈ nonnegOrthant τ,
        Dynamics.delayStateMap (bhConstStep a b K pBar α β τ) x = x ↔ x = 0) ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0 ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) 0 := by
  have hp0 : bevHoltSurv α β 0 < 1 - mConst a b K pBar τ := by
    simpa [bevHoltSurv_zero] using bevHolt_zero_lt_one_sub_of_mul_lt hα hlt
  have huniq_scalar : ∀ x : ℝ, 0 ≤ x →
      (bhConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔ x = 0) :=
    fun _ hx ↦ bhConstStep_eq_zero_iff_of_lt a b K pBar hα hβ τ hlt hx
  refine ⟨huniq_scalar, ?_,
    constDelay_zero_gas_of_lt (isMatureSurvival_bevHoltSurv hα hβ) hm_nn hp0 τ,
    constDelay_zero_las_of_lt (isMatureSurvival_bevHoltSurv hα hβ)
      (continuousAt_bevHoltSurv_zero hα β) hm_nn hp0 τ⟩
  intro x hx
  constructor
  · intro hfix
    have hconst : x = fun _ ↦ x 0 := by
      have hcoord : ∀ j : ℕ, (hj : j < τ + 1) → x ⟨j, hj⟩ = x 0 := fun j hj ↦ by
        induction j with
        | zero => rfl
        | succ j ih =>
          have hstep := congrFun hfix (Fin.castSucc ⟨j, by omega⟩)
          rw [Dynamics.delayStateMap_apply_castSucc] at hstep
          have hstep' : x ⟨j + 1, hj⟩ = x ⟨j, by omega⟩ := hstep
          exact hstep'.trans (ih (by omega))
      ext i; exact hcoord i.1 i.2
    have hx0 : bhConstStep a b K pBar α β τ (fun _ ↦ x 0) = x 0 := by
      have hlast := congrFun hfix (Fin.last τ)
      rw [Dynamics.delayStateMap_apply_last] at hlast
      calc bhConstStep a b K pBar α β τ (fun _ ↦ x 0)
          = bhConstStep a b K pBar α β τ x := congrArg _ hconst.symm
        _ = x (Fin.last τ) := hlast
        _ = x 0 := congrFun hconst (Fin.last τ)
    rw [hconst, (huniq_scalar (x 0) (hx 0)).mp hx0]; rfl
  · rintro rfl; exact delayStateMap_constDelayStep_zero _ _ _

/-- Positive-equilibrium local stability and zero instability (`thm:NstarLAS`): when
`mConst a b K pBar τ < 1` and `α < (1 + α) * mConst a b K pBar τ`, `bhConstEquil > 0` is the
unique positive equilibrium, is locally asymptotically stable under
`delayStateMap (bhConstStep ...)`, and `0` is Lyapunov unstable (both relative to
`nonnegOrthant τ` and unconditionally). -/
theorem bhConst_posEquil_las {a b K pBar α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) (hpers : α < (1 + α) * mConst a b K pBar τ) :
    0 < bhConstEquil a b K pBar α β τ ∧
      bhConstStep a b K pBar α β τ (fun _ ↦ bhConstEquil a b K pBar α β τ) =
        bhConstEquil a b K pBar α β τ ∧
      (∀ x : ℝ, 0 < x →
        (bhConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔
          x = bhConstEquil a b K pBar α β τ)) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ))
        (fun _ ↦ bhConstEquil a b K pBar α β τ) ∧
      ¬ Dynamics.IsDiscreteLyapunovStableIn
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0 ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) 0 := by
  have heq_pos := (bhConstEquil_pos_iff a b K pBar α hβ τ hm).mpr hpers
  have hfix := bhConstStep_eq_bhConstEquil a b K pBar α hβ τ hm
  have huniq : ∀ x : ℝ, 0 < x →
      (bhConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔ x = bhConstEquil a b K pBar α β τ) :=
    fun _ hx ↦ bhConstStep_pos_diag_eq_iff a b K pBar hα hβ τ hm hx
  have hlas := Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStateMap_of_sum_abs_lt_one
    hfix (hasFDerivAt_bhConstStep_equil a b K pBar hα hβ τ hm hpers)
    (sum_abs_bhConstStepLinear_equil_lt_one a b K pBar hα hβ τ hm hpers).2
  have hp0 : 1 - mConst a b K pBar τ < bevHoltSurv α β 0 := by
    rw [bevHoltSurv_zero, sub_lt_iff_lt_add, one_div]
    have h1α : 0 < 1 + α := by linarith
    calc (1 : ℝ) = (1 + α) / (1 + α) := (div_self h1α.ne').symm
      _ < (1 + (1 + α) * mConst a b K pBar τ) / (1 + α) :=
          div_lt_div_of_pos_right (by linarith) h1α
      _ = (1 + α)⁻¹ + mConst a b K pBar τ := by field_simp [h1α.ne']
  exact ⟨heq_pos, hfix, huniq, hlas,
    constDelay_zero_unstable_of_gt (isMatureSurvival_bevHoltSurv hα hβ) hp0 τ,
    constDelay_zero_not_lyapunovStable_of_gt (isMatureSurvival_bevHoltSurv hα hβ) hp0 τ⟩

/-- Global asymptotic stability of `fun _ ↦ bhConstEquil a b K pBar α β τ` on
`nontrivialNonneg τ` (`thm:NstarGAS`), proved via `delayOrbitOf_pos_of_nontrivial` and
`Dynamics.tendsto_of_eventually_monotone_delay` on `Set.Ioi 0` combined with
`bhConst_posEquil_las`. -/
theorem bhConst_posEquil_gas {a b K pBar α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) (hpers : α < (1 + α) * mConst a b K pBar τ) :
    0 < bhConstEquil a b K pBar α β τ ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ))
        (nontrivialNonneg τ) (fun _ ↦ bhConstEquil a b K pBar α β τ) := by
  set xstar := bhConstEquil a b K pBar α β τ
  set m := mConst a b K pBar τ
  have hm_pos : 0 < m := by nlinarith
  obtain ⟨heq_pos, hfix, _, hlas, _, _⟩ := bhConst_posEquil_las hα hβ τ hm hpers
  have hlyap : Dynamics.IsDiscreteLyapunovStableIn
      (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ))
      (nontrivialNonneg τ) (fun _ ↦ xstar) :=
    hlas.isDiscreteLyapunovStable.isDiscreteLyapunovStableIn (nontrivialNonneg τ)
  have hsurv := isMatureSurvival_bevHoltSurv hα hβ
  have hcont : ContinuousOn (bhConstStep a b K pBar α β τ)
      (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ioi (0 : ℝ)) :=
    continuousOn_constDelayStep (hsurv.continuousOn.mono Set.Ioi_subset_Ici_self) m τ
  have hmono : MonotoneOn (bhConstStep a b K pBar α β τ)
      (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ioi (0 : ℝ)) := by
    intro u hu v hv huv
    have hmul1 := (bevHoltSurv_mul_id_strictMonoOn hα hβ).monotoneOn
      (Set.Ioi_subset_Ici_self (hu _ trivial)) (Set.Ioi_subset_Ici_self (hv _ trivial))
      (huv (Fin.last τ))
    have hmul2 : m * u 0 ≤ m * v 0 := mul_le_mul_of_nonneg_left (huv 0) hm_pos.le
    simp only [bhConstStep_apply]; exact add_le_add hmul1 hmul2
  have hpxstar : bevHoltSurv α β xstar = 1 - m := by
    rw [bevHoltSurv_apply, one_add_alpha_add_beta_bhConstEquil_eq a b K pBar α hβ τ hm,
      one_div_one_div]
  have hdiag : ∀ u ∈ Set.Ioi (0 : ℝ), u ≠ xstar →
      (u - xstar) * (bhConstStep a b K pBar α β τ (fun _ ↦ u) - u) < 0 := fun u hu hne ↦ by
    have hu_pos : 0 < u := hu
    have hrew : bhConstStep a b K pBar α β τ (fun _ ↦ u) - u =
        (bevHoltSurv α β u - bevHoltSurv α β xstar) * u := by
      rw [bhConstStep_apply, hpxstar]; ring
    rw [hrew]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt)
        (mul_pos (sub_pos.mpr (hsurv.strictAntiOn_Ioi hu_pos heq_pos hlt)) hu_pos)
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt)
        (mul_neg_of_neg_of_pos (sub_neg.mpr (hsurv.strictAntiOn_Ioi heq_pos hu_pos hgt)) hu_pos)
  refine ⟨heq_pos, hlyap, fun init hinit ↦ ?_⟩
  rw [tendsto_delayStateMap_iff_tendsto_delayOrbit_of_step]
  let y : ℕ → ℝ := Dynamics.delayOrbit (bhConstStep a b K pBar α β τ) init
  have hy_eq : ∀ n : ℕ, y n = delayOrbitOf (bevHoltSurv α β) (fun _ _ ↦ m) τ init n := fun n ↦ by
    have hstep : delayStep (bevHoltSurv α β) (fun _ _ ↦ m) τ = bhConstStep a b K pBar α β τ :=
      funext fun x ↦ (bhConstStep_def a b K pBar α β τ x).symm
    change Dynamics.delayOrbit (bhConstStep a b K pBar α β τ) init n =
      Dynamics.delayOrbit (delayStep (bevHoltSurv α β) (fun _ _ ↦ m) τ) init n
    rw [hstep]
  have hy_init : ∀ j < τ + 1, y (2 * τ + 1 + j) ∈ Set.Ioi (0 : ℝ) := fun j _ ↦ by
    rw [hy_eq]
    exact delayOrbitOf_pos_of_nontrivial (fun _ hx ↦ bevHoltSurv_pos hα hβ.le hx)
      (fun _ _ ↦ hm_pos) hinit (by omega)
  exact Dynamics.tendsto_of_eventually_monotone_delay (Nat.succ_pos τ) Set.ordConnected_Ioi
    heq_pos hcont hmono hfix hdiag hy_init fun n _ ↦ Dynamics.delayOrbit_add _ init n

/-- Transcritical stability exchange across `(τ₁, τ₂)`: for `τ < τ₁` or `τ₂ < τ`, `0` is the
unique nonnegative equilibrium and is GAS on `nonnegOrthant τ` (and LAS); for `τ ∈ (τ₁, τ₂)` with
`mConst < 1`, `bhConstEquil > 0` is GAS on `nontrivialNonneg τ` (and LAS) while `0` is unstable. -/
theorem bhConst_stability_exchange {a b K pBar α β τ₁ τ₂ : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) (hp0 : 0 < pBar) (hp1 : pBar < 1) (hα : 0 < α) (hβ : 0 < β)
    (hτ₁ : τ₁ < bhTauHat a b K pBar) (hτ₂ : bhTauHat a b K pBar < τ₂)
    (hiff : ∀ τ : ℝ, α / (1 + α) < mConstReal a b K pBar τ ↔ τ ∈ Set.Ioo τ₁ τ₂) (τ : ℕ) :
    (((τ : ℝ) < τ₁ ∨ τ₂ < (τ : ℝ)) →
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0 ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) 0) ∧
      ((τ : ℝ) ∈ Set.Ioo τ₁ τ₂ → mConst a b K pBar τ < 1 →
        0 < bhConstEquil a b K pBar α β τ ∧
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ))
          (nontrivialNonneg τ) (fun _ ↦ bhConstEquil a b K pBar α β τ) ∧
        ¬ Dynamics.IsDiscreteLyapunovStableIn
            (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0) := by
  have h1α : 0 < 1 + α := by linarith
  have ha : 0 < a := (mul_pos hb (Real.exp_pos (-K))).trans hab
  constructor
  · intro houtside
    have hm_nn : 0 ≤ mConst a b K pBar τ := (mConst_pos hb hK hab hp0 τ).le
    have hτ₁_le : mConstReal a b K pBar τ₁ ≤ α / (1 + α) :=
      not_lt.mp ((hiff τ₁).not.mpr fun h ↦ lt_irrefl _ h.1)
    have hτ₂_le : mConstReal a b K pBar τ₂ ≤ α / (1 + α) :=
      not_lt.mp ((hiff τ₂).not.mpr fun h ↦ lt_irrefl _ h.2)
    have hstrict : mConst a b K pBar τ < α / (1 + α) := by
      rw [mConst_eq_mConstReal a b K hp0 τ]
      rcases houtside with hlt | hgt
      · exact (mConstReal_strictMonoOn ha hb hK hp0 hp1
          (hlt.le.trans hτ₁.le) hτ₁.le hlt).trans_le hτ₁_le
      · exact (mConstReal_strictAntiOn ha hb hK hp0 hp1
          hτ₂.le (hτ₂.le.trans hgt.le) hgt).trans_le hτ₂_le
    have hlt_mul : (1 + α) * mConst a b K pBar τ < α := (lt_div_iff₀' h1α).mp hstrict
    have hres := bhConst_zero_gas_of_lt hα hβ τ hm_nn hlt_mul
    exact ⟨hres.2.2.1, hres.2.2.2⟩
  · intro hmem hm_lt1
    have hm_gt : α / (1 + α) < mConst a b K pBar τ := by
      rw [mConst_eq_mConstReal a b K hp0 τ]; exact (hiff τ).mpr hmem
    have hpers : α < (1 + α) * mConst a b K pBar τ := (div_lt_iff₀' h1α).mp hm_gt
    have hlas := bhConst_posEquil_las hα hβ τ hm_lt1 hpers
    have hgas := bhConst_posEquil_gas hα hβ τ hm_lt1 hpers
    exact ⟨hgas.1, hgas.2, hlas.2.2.2.2.1⟩

/-- Ultimate local and global asymptotic stability of `0` (`thm:N0LAS`): under standing
parameters, there exists `τc : ℕ` with `bhTauHat a b K pBar < τc` such that for all `τ ≥ τc`,
`0 < mConst a b K pBar τ < α / (1 + α)`, `0` is locally asymptotically stable, and `0` is
globally asymptotically stable on `nonnegOrthant τ`. -/
theorem bhConst_zero_las_eventually {a b K pBar α β : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) (hp0 : 0 < pBar) (hp1 : pBar < 1) (hα : 0 < α) (hβ : 0 < β) :
    ∃ τc : ℕ, bhTauHat a b K pBar < (τc : ℝ) ∧
      ∀ τ ≥ τc,
        0 < mConst a b K pBar τ ∧
        mConst a b K pBar τ < α / (1 + α) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) 0 ∧
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0 := by
  have h1α : 0 < 1 + α := by linarith
  have hL_pos : 0 < α / (1 + α) := div_pos hα h1α
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_mConstReal_atTop a b hK hp0 hp1).eventually (Iio_mem_nhds hL_pos))
  let M : ℝ := max R (max (bhTauHat a b K pBar) 0)
  let τc : ℕ := Nat.floor M + 1
  have hM_lt : M < (τc : ℝ) := by dsimp [τc]; push_cast; exact Nat.lt_floor_add_one M
  refine ⟨τc, (le_max_left _ _ |>.trans (le_max_right R _)).trans_lt hM_lt, fun τ hτ ↦ ?_⟩
  have hm_pos : 0 < mConst a b K pBar τ := mConst_pos hb hK hab hp0 τ
  have hm_lt : mConst a b K pBar τ < α / (1 + α) := by
    rw [mConst_eq_mConstReal a b K hp0 τ]
    exact hR τ ((le_max_left R _).trans_lt (hM_lt.trans_le (Nat.cast_le.mpr hτ))).le
  have hres := bhConst_zero_gas_of_lt hα hβ τ hm_pos.le ((lt_div_iff₀' h1α).mp hm_lt)
  exact ⟨hm_pos, hm_lt, hres.2.2.2, hres.2.2.1⟩

/-- Concrete non-vacuity witness at `a = 1, b = 1, K = 1, pBar = Real.exp (-1 / 4), α = 1, β = 1`
exhibiting two positive bifurcation thresholds `0 < τ₁ < bhTauHat < τ₂` (`τ₁ < 1 < τ₂`),
extinction GAS at `τ = 0`, positive-equilibrium GAS on `nontrivialNonneg 1` and zero
instability at `τ = 1`, and eventual extinction GAS for all `τ ≥ τc`. -/
theorem bhConst_nonvacuity_witness :
    let a : ℝ := 1
    let b : ℝ := 1
    let K : ℝ := 1
    let pBar : ℝ := Real.exp (-1 / 4)
    let α : ℝ := 1
    let β : ℝ := 1
    (0 < a ∧ 0 < b ∧ 0 < K ∧ b * Real.exp (-K) < a ∧ 0 < pBar ∧ pBar < 1 ∧ 0 < α ∧ 0 < β) ∧
      (∃ τ₁ τ₂ : ℝ, 0 < τ₁ ∧ τ₁ < bhTauHat a b K pBar ∧ bhTauHat a b K pBar < τ₂ ∧
        τ₁ < 1 ∧ 1 < τ₂ ∧
        (∀ τ : ℝ, α / (1 + α) < mConstReal a b K pBar τ ↔ τ ∈ Set.Ioo τ₁ τ₂)) ∧
      (Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β 0)) (nonnegOrthant 0) 0 ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β 0)) 0) ∧
      (0 < bhConstEquil a b K pBar α β 1 ∧
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β 1))
          (nontrivialNonneg 1) (fun _ ↦ bhConstEquil a b K pBar α β 1) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (Dynamics.delayStateMap (bhConstStep a b K pBar α β 1))
          (fun _ ↦ bhConstEquil a b K pBar α β 1) ∧
        ¬ Dynamics.IsDiscreteLyapunovStableIn
            (Dynamics.delayStateMap (bhConstStep a b K pBar α β 1)) (nonnegOrthant 1) 0) ∧
      (∃ τc : ℕ, bhTauHat a b K pBar < (τc : ℝ) ∧
        ∀ τ ≥ τc,
          0 < mConst a b K pBar τ ∧ mConst a b K pBar τ < α / (1 + α) ∧
          Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) 0 ∧
          Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
            (Dynamics.delayStateMap (bhConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0) := by
  intro a b K pBar α β
  dsimp only [a, b, K, pBar, α, β]
  obtain ⟨⟨ha, hb, hK, hab, hp0, hp1, hα, hβ⟩, hm_bounds, hpeak, hm0_lt, hhat_pos⟩ :=
    witness_params_one_quarter
  obtain ⟨τ₁, τ₂, hτ₁, hτ₂, hm₁, hm₂, hiff, _⟩ :=
    bhNstarex_exists_real_interval ha hb hK hp0 hp1 hα hβ hpeak
  have hτ₁_pos : 0 < τ₁ :=
    ((bhNstarex_sign_cases ha hb hK hp0 hp1 hτ₁ hτ₂ hm₁ hm₂ hiff).1 hm0_lt hhat_pos).1
  have hm1_gt : (1 : ℝ) / (1 + 1) < mConst 1 1 1 (Real.exp (-1 / 4)) 1 := by
    have hexp_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv_lt : Real.exp (-1 : ℝ) < 37 / 100 := by
      rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos 1)]; linarith
    have hinv_gt : (25 / 68 : ℝ) < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]; linarith
    have hexp2 : Real.exp (-2 : ℝ) < (37 / 100) * (37 / 100) := by
      rw [show (-2 : ℝ) = (-1) + (-1) by ring, Real.exp_add]
      exact mul_lt_mul hinv_lt hinv_lt.le (Real.exp_pos _) (by positivity)
    have hp_sq : ((Real.exp (-1 / 4 : ℝ)) ^ (1 + 1 : ℕ)) ^ (2 : ℕ) = Real.exp (-1 : ℝ) := by
      rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
    have hm1_sq : (1 / 2 : ℝ) ^ (2 : ℕ) < (mConst 1 1 1 (Real.exp (-1 / 4)) 1) ^ (2 : ℕ) := by
      rw [mConst_apply, growthRate_apply, mul_pow, hp_sq]
      rw [show -1 * ((1 : ℕ) + 1 : ℝ) = -2 by norm_num]
      have hg_sq : (86 / 100 : ℝ) ^ (2 : ℕ) < (1 - 1 * Real.exp (-2 : ℝ)) ^ (2 : ℕ) := by
        have h1 : (86 / 100 : ℝ) < 1 - 1 * Real.exp (-2 : ℝ) := by linarith
        nlinarith
      calc (1 / 2 : ℝ) ^ (2 : ℕ) < (86 / 100 : ℝ) ^ (2 : ℕ) * (25 / 68) := by norm_num
        _ < (1 - 1 * Real.exp (-2 : ℝ)) ^ (2 : ℕ) * Real.exp (-1 : ℝ) :=
            mul_lt_mul hg_sq hinv_gt.le (by positivity) (by positivity)
    have hm1_pos := mConst_pos hb hK hab hp0 1
    nlinarith
  have hm1_real : (1 : ℝ) / (1 + 1) < mConstReal 1 1 1 (Real.exp (-1 / 4)) 1 := by
    rw [mConst_eq_mConstReal 1 1 1 hp0 1] at hm1_gt
    exact_mod_cast hm1_gt
  have hm1_mem : (1 : ℝ) ∈ Set.Ioo τ₁ τ₂ := (hiff 1).mp hm1_real
  have hm1_lt : mConst 1 1 1 (Real.exp (-1 / 4)) 1 < 1 := by
    rw [mConst_eq_mConstReal 1 1 1 hp0 1]; exact_mod_cast (hm_bounds 1 zero_le_one).2
  have hm0_mul : (1 + 1) * mConst 1 1 1 (Real.exp (-1 / 4)) 0 < (1 : ℝ) := by
    rw [mConst_eq_mConstReal 1 1 1 hp0 0]
    exact_mod_cast (lt_div_iff₀' (by norm_num : (0 : ℝ) < 1 + 1)).mp hm0_lt
  have h1_mul : (1 : ℝ) < (1 + 1) * mConst 1 1 1 (Real.exp (-1 / 4)) 1 :=
    (div_lt_iff₀' (by norm_num : (0 : ℝ) < 1 + 1)).mp hm1_gt
  have hgas0 := bhConst_zero_gas_of_lt hα hβ 0 (mConst_pos hb hK hab hp0 0).le hm0_mul
  have hlas1 := bhConst_posEquil_las hα hβ 1 hm1_lt h1_mul
  have hgas1 := bhConst_posEquil_gas hα hβ 1 hm1_lt h1_mul
  exact ⟨⟨ha, hb, hK, hab, hp0, hp1, hα, hβ⟩,
    ⟨τ₁, τ₂, hτ₁_pos, hτ₁, hτ₂, hm1_mem.1, hm1_mem.2, hiff⟩,
    ⟨hgas0.2.2.1, hgas0.2.2.2⟩,
    ⟨hgas1.1, hgas1.2, hlas1.2.2.2.1, hlas1.2.2.2.2.1⟩,
    bhConst_zero_las_eventually hb hK hab hp0 hp1 hα hβ⟩

end GlobalAndLocalStability

end Papers.arxiv_2507_18765
