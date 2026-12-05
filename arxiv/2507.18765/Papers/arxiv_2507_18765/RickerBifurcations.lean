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
public import PaperLib.Dynamics.DifferenceEquation.SpectralInstability
public import PaperLib.Analysis.Complex.UnitDiskStability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Linearization, Period-Doubling, and Neimark–Sacker Bifurcations for Ricker-Constant

This module formalizes the linearization, characteristic polynomial, period-doubling bifurcation
analysis, and Neimark–Sacker bifurcation analysis of the Ricker-Constant delayed population model
from Greyson-Gaito, Streipert, and Wolkowicz, *Adding a fecundity-survival trade-off to a discrete
population model with maturation delay* (`arXiv:2507.18765v2`, Section 3.2 and Appendices J–K),
proved under standard Lean axioms.

## Main declarations

- Linearization and characteristic polynomial at `rickerConstEquil`:
  `Papers.«arxiv-2507.18765».rickerCoeffA`, `Papers.«arxiv-2507.18765».rickerCharpoly`,
  `Papers.«arxiv-2507.18765».rickerStepLinear`,
  `Papers.«arxiv-2507.18765».hasFDerivAt_rickerConstStep`,
  `Papers.«arxiv-2507.18765».hasFDerivAt_delayStateMap_rickerConstStep`,
  `Papers.«arxiv-2507.18765».rickerCharpoly_eval_one_pos`,
  `Papers.«arxiv-2507.18765».rickerCharpoly_eval_one_zero_iff`.
- Period-doubling bifurcation and nonexistence for even delays:
  `Papers.«arxiv-2507.18765».rickerPeriodDoublingA`,
  `Papers.«arxiv-2507.18765».periodD_odd_exists_unique`,
  `Papers.«arxiv-2507.18765».periodD_odd_hasDerivAt_eval_neg_one`,
  `Papers.«arxiv-2507.18765».periodD_odd_supercritical_root_lt_neg_one`,
  `Papers.«arxiv-2507.18765».periodD_odd_supercritical_not_lyapunovStable`,
  `Papers.«arxiv-2507.18765».periodD_even_eval_neg_one_neg`,
  `Papers.«arxiv-2507.18765».periodD_even_not_eigenvalue_neg_one`.
- Neimark–Sacker counterexamples and sharp repairs:
  `Papers.«arxiv-2507.18765».periodNS_counterexample_tau_zero`,
  `Papers.«arxiv-2507.18765».periodNS_nonunique_tau_six`,
  `Papers.«arxiv-2507.18765».periodNS_counterexample_tau_six`,
  `Papers.«arxiv-2507.18765».periodNS_exists_even_ge_two`,
  `Papers.«arxiv-2507.18765».periodNS_unique_tau_two`.

## Source correspondence

Corresponds to `arXiv:2507.18765v2`, Section 3.2 and Appendices J–K:
- Jacobian and `\eqref{charact}`: `rickerCoeffA`, `rickerCharpoly`, `rickerStepLinear`,
  `hasFDerivAt_rickerConstStep`, `hasFDerivAt_delayStateMap_rickerConstStep`.
- Period-doubling bifurcation (`\label{thm:PeriodD}` and Appendix `\label{A:thmPeriodD}`):
  `periodD_odd_exists_unique`, `periodD_odd_hasDerivAt_eval_neg_one`,
  `periodD_odd_supercritical_not_lyapunovStable`, `periodD_even_eval_neg_one_neg`,
  `periodD_even_not_eigenvalue_neg_one`.
- Neimark–Sacker bifurcation (`\label{thm:PeriodNS}` and Appendix `\label{A:thmPeriodNS}`):
  `periodNS_counterexample_tau_zero`, `periodNS_nonunique_tau_six`,
  `periodNS_counterexample_tau_six`, `periodNS_exists_even_ge_two`, `periodNS_unique_tau_two`.

See `README.md#formalization-notes` for `thm:PeriodNS` (falsity at $\tau = 0$, non-uniqueness
at even $\tau \ge 6$ such as $\tau = 6$, and the sharp repair for even $\tau \ge 2$ and $\tau = 2$).
-/

@[expose] public section

open Filter Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2507_18765

/-! ### 1. Linearization and Characteristic Polynomial at `rickerConstEquil` -/

section Linearization

/-- Jacobian coefficient $A(m, \alpha) = (1 - m)(1 + \alpha + \ln(1 - m))$ of the
Ricker-Constant delay model evaluated at the positive equilibrium $N^*_+$. -/
noncomputable def rickerCoeffA (m α : ℝ) : ℝ :=
  (1 - m) * (1 + α + Real.log (1 - m))

/-- Definitional characterization of `rickerCoeffA`. -/
theorem rickerCoeffA_def (m α : ℝ) :
    rickerCoeffA m α = (1 - m) * (1 + α + Real.log (1 - m)) := rfl

/-- Evaluation formula for `rickerCoeffA`. -/
@[simp, grind =]
theorem rickerCoeffA_apply (m α : ℝ) :
    rickerCoeffA m α = (1 - m) * (1 + α + Real.log (1 - m)) := rfl

/-- Characteristic polynomial $P(\lambda) = \lambda^{\tau + 1} - A(m, \alpha) \lambda^\tau - m$ of
the Ricker-Constant delay system linearized at the positive equilibrium $N^*_+$. -/
noncomputable def rickerCharpoly (τ : ℕ) (m α : ℝ) : ℝ[X] :=
  X ^ (τ + 1) - C (rickerCoeffA m α) * X ^ τ - C m

/-- Definitional characterization of `rickerCharpoly`. -/
theorem rickerCharpoly_def (τ : ℕ) (m α : ℝ) :
    rickerCharpoly τ m α = X ^ (τ + 1) - C (rickerCoeffA m α) * X ^ τ - C m := rfl

/-- Evaluation formula for `rickerCharpoly`. -/
@[simp, grind =]
theorem rickerCharpoly_apply (τ : ℕ) (m α : ℝ) :
    rickerCharpoly τ m α = X ^ (τ + 1) - C (rickerCoeffA m α) * X ^ τ - C m := rfl

/-- Monicity of `rickerCharpoly τ m α` for every `τ : ℕ`. -/
theorem rickerCharpoly_monic (τ : ℕ) (m α : ℝ) : (rickerCharpoly τ m α).Monic := by
  rw [rickerCharpoly_apply, sub_sub, sub_eq_add_neg]
  have hnat : (C (rickerCoeffA m α) * X ^ τ + C m : ℝ[X]).natDegree <
      (X ^ (τ + 1) : ℝ[X]).natDegree := by
    rw [natDegree_X_pow]
    refine (natDegree_add_le _ _).trans_lt ?_
    rw [natDegree_C, max_eq_left (Nat.zero_le _)]
    have hmul : (C (rickerCoeffA m α) * X ^ τ : ℝ[X]).natDegree ≤ τ :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add, natDegree_X_pow])
    exact hmul.trans_lt (Nat.lt_succ_self τ)
  have hdeg : (-(C (rickerCoeffA m α) * X ^ τ + C m : ℝ[X])).degree <
      (X ^ (τ + 1) : ℝ[X]).degree := by
    rw [degree_neg]
    exact degree_lt_degree hnat
  exact (monic_X_pow (τ + 1)).add_of_left hdeg

/-- Linearized step functional of `rickerConstStep` at the positive equilibrium. -/
noncomputable def rickerStepLinear (τ : ℕ) (m α : ℝ) : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
  rickerCoeffA m α •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ) +
    m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0

/-- Definitional characterization of `rickerStepLinear`. -/
theorem rickerStepLinear_def (τ : ℕ) (m α : ℝ) :
    rickerStepLinear τ m α =
      rickerCoeffA m α •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ) +
        m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0 := rfl

/-- Evaluation formula for `rickerStepLinear`. -/
@[simp, grind =]
theorem rickerStepLinear_apply (τ : ℕ) (m α : ℝ) (v : Fin (τ + 1) → ℝ) :
    rickerStepLinear τ m α v = rickerCoeffA m α * v (Fin.last τ) + m * v 0 := by
  simp [rickerStepLinear, smul_eq_mul]

/-- Basis-vector representation of `rickerStepLinear` uniformly for all `τ : ℕ`. -/
theorem rickerStepLinear_single_eq (τ : ℕ) (m α : ℝ) :
    (fun i : Fin (τ + 1) ↦ rickerStepLinear τ m α (Pi.single i 1)) =
      m • Pi.single 0 1 + rickerCoeffA m α • Pi.single (Fin.last τ) 1 := by
  ext i
  simp only [rickerStepLinear_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rcases eq_or_ne (Fin.last τ) i with h1 | h1 <;> rcases eq_or_ne (0 : Fin (τ + 1)) i with h0 | h0
  · simp [h1, h0, add_comm]
  · simp [h1, h0, Ne.symm h0]
  · simp [h1, h0, Ne.symm h1]
  · simp [h1, h0, Ne.symm h1, Ne.symm h0]

/-- At positive delay `0 < τ`, the `0`-th basis evaluation of `rickerStepLinear` equals `m`. -/
theorem rickerStepLinear_single_zero_of_pos {τ : ℕ} (hτ : 0 < τ) (m α : ℝ) :
    rickerStepLinear τ m α (Pi.single 0 1) = m := by
  have hne : (Fin.last τ : Fin (τ + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [rickerStepLinear_apply, hne]

/-- At positive delay `0 < τ`, the last basis evaluation of `rickerStepLinear` equals
`rickerCoeffA m α`. -/
theorem rickerStepLinear_single_last_of_pos {τ : ℕ} (hτ : 0 < τ) (m α : ℝ) :
    rickerStepLinear τ m α (Pi.single (Fin.last τ) 1) = rickerCoeffA m α := by
  have hne : (0 : Fin (τ + 1)) ≠ Fin.last τ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [rickerStepLinear_apply, hne]

/-- Interior basis evaluations (`0 < i.1 < τ`) of `rickerStepLinear` vanish. -/
theorem rickerStepLinear_single_mid {τ : ℕ} (m α : ℝ) {i : Fin (τ + 1)}
    (hi0 : 0 < i.1) (hiτ : i.1 < τ) :
    rickerStepLinear τ m α (Pi.single i 1) = 0 := by
  have hne0 : (0 : Fin (τ + 1)) ≠ i := fun h ↦ by subst h; simp at hi0
  have hneτ : (Fin.last τ : Fin (τ + 1)) ≠ i := fun h ↦ by subst h; simp at hiτ
  simp [rickerStepLinear_apply, hne0, hneτ]

/-- At zero delay `τ = 0`, the unique basis evaluation of `rickerStepLinear` equals
`rickerCoeffA m α + m`. -/
theorem rickerStepLinear_zero_delay (m α : ℝ) :
    rickerStepLinear 0 m α (Pi.single 0 1) = rickerCoeffA m α + m := by
  simp [rickerStepLinear_apply]

/-- Uniform characteristic-polynomial identity for the companion matrix of `rickerStepLinear`
across all `τ : ℕ` (including `τ = 0`). -/
theorem delayRowCompanionMatrix_rickerStepLinear_charpoly (τ : ℕ) (m α : ℝ) :
    (Matrix.delayRowCompanionMatrix
      (fun i : Fin (τ + 1) ↦ rickerStepLinear τ m α (Pi.single i 1))).charpoly =
      rickerCharpoly τ m α := by
  rw [rickerStepLinear_single_eq, Matrix.delayRowCompanionMatrix_twoTerm_charpoly,
    rickerCharpoly_apply]

/-- Fixed-point identity for `rickerConstStep` at `fun _ ↦ rickerConstEquil a b K pBar α β τ`. -/
theorem rickerConstStep_eq_rickerConstEquil (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) :
    rickerConstStep a b K pBar α β τ (fun _ ↦ rickerConstEquil a b K pBar α β τ) =
      rickerConstEquil a b K pBar α β τ :=
  (rickerConstStep_diag_eq_iff a b K pBar α hβ τ hm _).mpr (Or.inr rfl)

/-- Fréchet derivative of `rickerConstStep` at the positive equilibrium
`fun _ ↦ rickerConstEquil a b K pBar α β τ`. -/
theorem hasFDerivAt_rickerConstStep (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm_lt : mConst a b K pBar τ < 1) :
    HasFDerivAt (rickerConstStep a b K pBar α β τ)
      (rickerStepLinear τ (mConst a b K pBar τ) α)
      (fun _ ↦ rickerConstEquil a b K pBar α β τ) := by
  let m := mConst a b K pBar τ
  let xstar := rickerConstEquil a b K pBar α β τ
  have h1m : 0 < 1 - m := sub_pos.mpr hm_lt
  have hlog : -α - β * xstar = Real.log (1 - m) := by
    change -α - β * ((-Real.log (1 - m) - α) / β) = Real.log (1 - m); field_simp [hβ.ne']; ring
  have hexp : Real.exp (-α - β * xstar) = 1 - m := by rw [hlog, Real.exp_log h1m]
  have hd_surv : HasDerivAt (fun y : ℝ ↦ rickerSurv α β y * y) (rickerCoeffA m α) xstar := by
    refine ((hasDerivAt_rickerSurv α β xstar).mul (hasDerivAt_id xstar)).congr_deriv ?_
    have h1bx : 1 - β * xstar = 1 + α + Real.log (1 - m) := by linarith
    calc (-β * Real.exp (-α - β * xstar)) * xstar + rickerSurv α β xstar * 1
        = Real.exp (-α - β * xstar) * (1 - β * xstar) := by rw [rickerSurv_apply]; ring
      _ = rickerCoeffA m α := by rw [hexp, h1bx]; rfl
  let pLast : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ)
  let pZero : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0
  have hlast : HasFDerivAt
      (fun x : Fin (τ + 1) → ℝ ↦ rickerSurv α β (x (Fin.last τ)) * x (Fin.last τ))
      (rickerCoeffA m α • pLast) (fun _ ↦ xstar) := by
    have hc := hd_surv.comp_hasFDerivAt (fun _ ↦ xstar) pLast.hasFDerivAt
    exact hc.congr_fderiv (by ext v; simp [smul_eq_mul])
  exact (hlast.add (pZero.hasFDerivAt.const_smul m)).congr_fderiv (by
    ext v; simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      rickerStepLinear_apply, pLast, pZero, ContinuousLinearMap.proj_apply]; rfl)

/-- Fréchet derivative of the delay state-space embedding `Dynamics.delayStateMap
(rickerConstStep ...)` at the positive equilibrium `fun _ ↦ rickerConstEquil a b K pBar α β τ`. -/
theorem hasFDerivAt_delayStateMap_rickerConstStep (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β)
    (τ : ℕ) (hm_lt : mConst a b K pBar τ < 1) :
    HasFDerivAt (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ))
      (Matrix.mulVecLin (Matrix.delayRowCompanionMatrix
        fun i ↦ rickerStepLinear τ (mConst a b K pBar τ) α (Pi.single i 1))).toContinuousLinearMap
      (fun _ ↦ rickerConstEquil a b K pBar α β τ) :=
  Dynamics.hasFDerivAt_delayStateMap (hasFDerivAt_rickerConstStep a b K pBar α hβ τ hm_lt)

/-- Evaluation of `rickerCharpoly τ m α` at `1`. -/
theorem rickerCharpoly_eval_one (τ : ℕ) (m α : ℝ) :
    (rickerCharpoly τ m α).eval 1 = (m - 1) * (α + Real.log (1 - m)) := by
  simp only [rickerCharpoly_apply, rickerCoeffA_apply, eval_sub, eval_pow, eval_X, eval_mul,
    eval_C, one_pow, mul_one]; ring

/-- Positivity of `(rickerCharpoly τ m α).eval 1` inside the positive-equilibrium window
`1 - Real.exp (-α) < m < 1`. -/
theorem rickerCharpoly_eval_one_pos (τ : ℕ) {m α : ℝ} (hm_lo : 1 - Real.exp (-α) < m)
    (hm_hi : m < 1) :
    0 < (rickerCharpoly τ m α).eval 1 := by
  rw [rickerCharpoly_eval_one]
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
  have hlog : Real.log (1 - m) < -α := (Real.log_lt_iff_lt_exp h1m).mpr (by linarith)
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- Characterization of `(rickerCharpoly τ m α).eval 1 = 0` under the guard `m < 1`:
`1` is a root iff `m = 1 - Real.exp (-α)`. -/
theorem rickerCharpoly_eval_one_zero_iff (τ : ℕ) {m α : ℝ} (hm_hi : m < 1) :
    (rickerCharpoly τ m α).eval 1 = 0 ↔ m = 1 - Real.exp (-α) := by
  rw [rickerCharpoly_eval_one, mul_eq_zero]
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
  have hne : m - 1 ≠ 0 := by linarith
  simp only [hne, false_or]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [show 1 - m = Real.exp (-α) by linarith, Real.log_exp]; ring⟩
  have hlog : Real.log (1 - m) = -α := by linarith
  have hexp : 1 - m = Real.exp (-α) := by rw [← Real.exp_log h1m, hlog]
  linarith

end Linearization

/-! ### 2. Period-Doubling Bifurcation (`thm:PeriodD`) -/

section PeriodDoubling

/-- Evaluation of `rickerCharpoly τ m α` at `-1` for odd `τ`. -/
theorem rickerCharpoly_eval_neg_one_odd {τ : ℕ} (hτ : Odd τ) (m α : ℝ) :
    (rickerCharpoly τ m α).eval (-1) = (1 - m) * (2 + α + Real.log (1 - m)) := by
  have hodd : (-1 : ℝ) ^ τ = -1 := hτ.neg_one_pow
  have heven : (-1 : ℝ) ^ (τ + 1) = 1 := by rw [pow_succ, hodd]; ring
  simp only [rickerCharpoly_apply, rickerCoeffA_apply, eval_sub, eval_pow, eval_X, eval_mul,
    eval_C, hodd, heven]; ring

/-- Evaluation of `rickerCharpoly τ m α` at `-1` for even `τ`. -/
theorem rickerCharpoly_eval_neg_one_even {τ : ℕ} (hτ : Even τ) (m α : ℝ) :
    (rickerCharpoly τ m α).eval (-1) = (m - 1) * (1 + α + Real.log (1 - m)) - (1 + m) := by
  have heven : (-1 : ℝ) ^ τ = 1 := hτ.neg_one_pow
  have hodd : (-1 : ℝ) ^ (τ + 1) = -1 := by rw [pow_succ, heven]; ring
  simp only [rickerCharpoly_apply, rickerCoeffA_apply, eval_sub, eval_pow, eval_X, eval_mul,
    eval_C, heven, hodd]; ring

/-- Critical egg-production parameter $a^* = \frac{1 - e^{-2 - \alpha}}{\overline{p}^{\tau + 1}} +
b e^{-K(\tau + 1)}$ at which period-doubling occurs for odd delay $\tau$. -/
noncomputable def rickerPeriodDoublingA (b K pBar α : ℝ) (τ : ℕ) : ℝ :=
  (1 - Real.exp (-2 - α)) / pBar ^ (τ + 1) + b * Real.exp (-K * (τ + 1))

/-- Definitional characterization of `rickerPeriodDoublingA`. -/
theorem rickerPeriodDoublingA_def (b K pBar α : ℝ) (τ : ℕ) :
    rickerPeriodDoublingA b K pBar α τ =
      (1 - Real.exp (-2 - α)) / pBar ^ (τ + 1) + b * Real.exp (-K * (τ + 1)) := rfl

/-- Evaluation formula for `rickerPeriodDoublingA`. -/
@[simp, grind =]
theorem rickerPeriodDoublingA_apply (b K pBar α : ℝ) (τ : ℕ) :
    rickerPeriodDoublingA b K pBar α τ =
      (1 - Real.exp (-2 - α)) / pBar ^ (τ + 1) + b * Real.exp (-K * (τ + 1)) := rfl

/-- Positivity of `rickerPeriodDoublingA` under positive model parameters. -/
theorem rickerPeriodDoublingA_pos {b K pBar α : ℝ} (hb : 0 < b) (hp : 0 < pBar) (hα : 0 < α)
    (τ : ℕ) :
    0 < rickerPeriodDoublingA b K pBar α τ := by
  have hexp : Real.exp (-2 - α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [rickerPeriodDoublingA_apply]; positivity

/-- Value of `mConst` at `rickerPeriodDoublingA`. -/
theorem mConst_rickerPeriodDoublingA (b K : ℝ) {pBar : ℝ} (hp : pBar ≠ 0) (α : ℝ) (τ : ℕ) :
    mConst (rickerPeriodDoublingA b K pBar α τ) b K pBar τ = 1 - Real.exp (-2 - α) := by
  have hpow : pBar ^ (τ + 1) ≠ 0 := pow_ne_zero (τ + 1) hp
  simp only [mConst_apply, growthRate_apply, rickerPeriodDoublingA_apply]; field_simp [hpow]; ring

/-- `mConst (rickerPeriodDoublingA ...)` lies strictly inside `(1 - Real.exp (-α), 1)` for
`α > 0`. -/
theorem mConst_rickerPeriodDoublingA_mem (b K : ℝ) {pBar : ℝ} (hp : pBar ≠ 0) (α : ℝ) (τ : ℕ) :
    1 - Real.exp (-α) < mConst (rickerPeriodDoublingA b K pBar α τ) b K pBar τ ∧
      mConst (rickerPeriodDoublingA b K pBar α τ) b K pBar τ < 1 := by
  rw [mConst_rickerPeriodDoublingA b K hp α τ]
  have h1 : Real.exp (-2 - α) < Real.exp (-α) := Real.exp_lt_exp.mpr (by linarith)
  exact ⟨by linarith, by linarith [Real.exp_pos (-2 - α)]⟩

/-- **Period-doubling bifurcation for odd delay**: for every odd
`τ : ℕ`, `b, pBar, α > 0`, and `K : ℝ`, there exists a unique `aStar > 0` satisfying
`1 - Real.exp (-α) < mConst aStar b K pBar τ < 1` at which `-1` is a root of
`rickerCharpoly τ (mConst aStar b K pBar τ) α` (namely `rickerPeriodDoublingA b K pBar α τ`). -/
theorem periodD_odd_exists_unique {τ : ℕ} (hτ : Odd τ) {b K pBar α : ℝ}
    (hb : 0 < b) (hp0 : 0 < pBar) (hα : 0 < α) :
    ∃! aStar : ℝ, 0 < aStar ∧
      1 - Real.exp (-α) < mConst aStar b K pBar τ ∧ mConst aStar b K pBar τ < 1 ∧
      Polynomial.aeval (-1 : ℝ) (rickerCharpoly τ (mConst aStar b K pBar τ) α) = 0 := by
  refine ⟨rickerPeriodDoublingA b K pBar α τ, ?_, ?_⟩
  · have hmem := mConst_rickerPeriodDoublingA_mem b K hp0.ne' α τ
    refine ⟨rickerPeriodDoublingA_pos hb hp0 hα τ, hmem.1, hmem.2, ?_⟩
    change (rickerCharpoly τ _ α).eval (-1) = 0
    rw [rickerCharpoly_eval_neg_one_odd hτ, mConst_rickerPeriodDoublingA b K hp0.ne' α τ,
      show 1 - (1 - Real.exp (-2 - α)) = Real.exp (-2 - α) by ring, Real.log_exp]; ring
  · rintro a ⟨_, _, hm_lt, haeval⟩
    change (rickerCharpoly τ (mConst a b K pBar τ) α).eval (-1) = 0 at haeval
    rw [rickerCharpoly_eval_neg_one_odd hτ, mul_eq_zero] at haeval
    have h1m : 0 < 1 - mConst a b K pBar τ := sub_pos.mpr hm_lt
    have h2 : 2 + α + Real.log (1 - mConst a b K pBar τ) = 0 := haeval.resolve_left (by linarith)
    have hlog : Real.log (1 - mConst a b K pBar τ) = -2 - α := by linarith
    have hm_eq : mConst a b K pBar τ = 1 - Real.exp (-2 - α) := by
      have hexp : 1 - mConst a b K pBar τ = Real.exp (-2 - α) := by rw [← Real.exp_log h1m, hlog]
      linarith
    have hpow : pBar ^ (τ + 1) ≠ 0 := (pow_pos hp0 (τ + 1)).ne'
    simp only [mConst_apply, growthRate_apply] at hm_eq
    rw [rickerPeriodDoublingA_apply]; field_simp [hpow]; ring_nf at hm_eq ⊢; linarith

/-- **Transversality of the period-doubling crossing**: at `aStar = rickerPeriodDoublingA b K pBar
α τ` for odd `τ`, the derivative with respect to `a` of `(rickerCharpoly τ (mConst a b K pBar τ)
α).eval (-1)` equals `-pBar ^ (τ + 1) < 0`. -/
theorem periodD_odd_hasDerivAt_eval_neg_one {τ : ℕ} (hτ : Odd τ) (b K : ℝ) {pBar : ℝ}
    (hp0 : 0 < pBar) (α : ℝ) :
    let aStar := rickerPeriodDoublingA b K pBar α τ
    HasDerivAt (fun a : ℝ ↦ (rickerCharpoly τ (mConst a b K pBar τ) α).eval (-1))
      (-pBar ^ (τ + 1)) aStar ∧ -pBar ^ (τ + 1) < 0 := by
  intro aStar
  have hfun : (fun a : ℝ ↦ (rickerCharpoly τ (mConst a b K pBar τ) α).eval (-1)) =
      fun a : ℝ ↦ (1 - mConst a b K pBar τ) * (2 + α + Real.log (1 - mConst a b K pBar τ)) :=
    funext fun a ↦ rickerCharpoly_eval_neg_one_odd hτ (mConst a b K pBar τ) α
  have hm_eq : 1 - mConst aStar b K pBar τ = Real.exp (-2 - α) := by
    change 1 - mConst (rickerPeriodDoublingA b K pBar α τ) b K pBar τ = Real.exp (-2 - α)
    rw [mConst_rickerPeriodDoublingA b K hp0.ne' α τ]; ring
  have h1m_ne : 1 - mConst aStar b K pBar τ ≠ 0 := by rw [hm_eq]; exact (Real.exp_pos _).ne'
  have hm_deriv : HasDerivAt (fun a : ℝ ↦ mConst a b K pBar τ) (pBar ^ (τ + 1)) aStar := by
    have h1 : HasDerivAt (fun a : ℝ ↦ growthRate a b K τ) 1 aStar := by
      simpa [growthRate_apply] using (hasDerivAt_id aStar).sub_const (b * Real.exp (-K * (τ + 1)))
    simpa [mConst_apply] using h1.mul_const (pBar ^ (τ + 1))
  have hu_deriv : HasDerivAt (fun a : ℝ ↦ 1 - mConst a b K pBar τ) (-pBar ^ (τ + 1)) aStar :=
    hm_deriv.const_sub 1
  have hlog_deriv : HasDerivAt (fun a : ℝ ↦ Real.log (1 - mConst a b K pBar τ))
      ((-pBar ^ (τ + 1)) / (1 - mConst aStar b K pBar τ)) aStar := by
    have hc := (Real.hasDerivAt_log h1m_ne).comp aStar hu_deriv
    change HasDerivAt (fun a : ℝ ↦ Real.log (1 - mConst a b K pBar τ)) _ aStar at hc
    exact hc.congr_deriv (by ring)
  have hfac_deriv : HasDerivAt (fun a : ℝ ↦ 2 + α + Real.log (1 - mConst a b K pBar τ))
      ((-pBar ^ (τ + 1)) / (1 - mConst aStar b K pBar τ)) aStar := by
    simpa using hlog_deriv.const_add (2 + α)
  have hval : 2 + α + Real.log (1 - mConst aStar b K pBar τ) = 0 := by
    rw [hm_eq, Real.log_exp]; ring
  refine ⟨?_, by linarith [pow_pos hp0 (τ + 1)]⟩
  rw [hfun]; exact (hu_deriv.mul hfac_deriv).congr_deriv (by
    rw [hval, mul_zero, zero_add, mul_div_cancel₀ _ h1m_ne])

/-- For odd `τ` and supercritical `m ∈ (1 - Real.exp (-2 - α), 1)`, `rickerCharpoly τ m α` has
a real root `μ < -1`. -/
theorem periodD_odd_supercritical_root_lt_neg_one {τ : ℕ} (hτ : Odd τ) {m α : ℝ}
    (hm_lo : 1 - Real.exp (-2 - α) < m) (hm_hi : m < 1) :
    ∃ μ : ℝ, μ < -1 ∧ (rickerCharpoly τ m α).eval μ = 0 := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
  have hlog : Real.log (1 - m) < -2 - α := (Real.log_lt_iff_lt_exp h1m).mpr (by linarith)
  have heval_neg1 : (rickerCharpoly τ m α).eval (-1) < 0 := by
    rw [rickerCharpoly_eval_neg_one_odd hτ]; exact mul_neg_of_pos_of_neg h1m (by linarith)
  set A := rickerCoeffA m α; set R : ℝ := -(max 2 (|A| + |m| + 2))
  have hR_neg_le : 2 ≤ -R := by dsimp [R]; linarith [le_max_left 2 (|A| + |m| + 2)]
  have hR_bound : |A| + |m| + 2 ≤ -R := by dsimp [R]; linarith [le_max_right 2 (|A| + |m| + 2)]
  have hτ_pos : 1 ≤ τ := by rcases hτ with ⟨k, rfl⟩; omega
  have hpow_ge : 2 ≤ (-R) ^ τ :=
    (show (2 : ℝ) ≤ (-R) ^ 1 by simpa using hR_neg_le).trans
      (pow_le_pow_right₀ (by linarith) hτ_pos)
  have heval_R : 0 < (rickerCharpoly τ m α).eval R := by
    have hpow_odd : R ^ τ = -((-R) ^ τ) := by
      calc R ^ τ = ((-1 : ℝ) * (-R)) ^ τ := by ring_nf
        _ = (-1 : ℝ) ^ τ * (-R) ^ τ := mul_pow _ _ _
        _ = -((-R) ^ τ) := by rw [hτ.neg_one_pow]; ring
    have hrew : (rickerCharpoly τ m α).eval R = (-R) ^ τ * (-R + A) - m := by
      simp only [rickerCharpoly_apply, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      rw [pow_succ, hpow_odd]; ring
    have hlin : |m| + 2 ≤ -R + A := by linarith [neg_le_abs A]
    have hprod : 2 * (|m| + 2) ≤ (-R) ^ τ * (-R + A) := by nlinarith [abs_nonneg m]
    rw [hrew]; linarith [le_abs_self m, abs_nonneg m]
  have hcont : ContinuousOn (fun x : ℝ ↦ (rickerCharpoly τ m α).eval x) (Set.Icc R (-1)) := by
    simp only [rickerCharpoly_apply, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    exact (((continuous_pow (τ + 1)).sub (continuous_const.mul (continuous_pow τ))).sub
      continuous_const).continuousOn
  obtain ⟨μ, hμ_mem, hμ_zero⟩ :=
    intermediate_value_Icc' (by linarith : R ≤ -1) hcont ⟨heval_neg1.le, heval_R.le⟩
  exact ⟨μ, lt_of_le_of_ne hμ_mem.2 fun h1 ↦ by rw [h1] at hμ_zero; linarith, hμ_zero⟩

/-- Supercritical period-doubling instability for odd `τ`: whenever
`1 - Real.exp (-2 - α) < mConst a b K pBar τ < 1`, the positive equilibrium
`fun _ ↦ rickerConstEquil a b K pBar α β τ` is not discrete-time Lyapunov stable under
`Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)`. -/
theorem periodD_odd_supercritical_not_lyapunovStable {τ : ℕ} (hτ : Odd τ)
    {a b K pBar α β : ℝ} (hβ : 0 < β)
    (hm_lo : 1 - Real.exp (-2 - α) < mConst a b K pBar τ) (hm_hi : mConst a b K pBar τ < 1) :
    ¬ Dynamics.IsDiscreteLyapunovStable
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ))
        (fun _ ↦ rickerConstEquil a b K pBar α β τ) := by
  obtain ⟨μ, hμ_lt, hμ_root⟩ := periodD_odd_supercritical_root_lt_neg_one hτ hm_lo hm_hi
  have hμℂ : Polynomial.aeval (μ : ℂ) (rickerCharpoly τ (mConst a b K pBar τ) α) = 0 := by
    change Polynomial.aeval (algebraMap ℝ ℂ μ) _ = 0
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id, hμ_root, map_zero]
  have hnorm : 1 < ‖(μ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [neg_le_abs μ]
  have hchar : X ^ (τ + 1) - ∑ i : Fin (τ + 1),
      C (rickerStepLinear τ (mConst a b K pBar τ) α (Pi.single i 1)) * X ^ i.1 =
      rickerCharpoly τ (mConst a b K pBar τ) α := by
    rw [← Matrix.delayRowCompanionMatrix_charpoly,
      delayRowCompanionMatrix_rickerStepLinear_charpoly]
  exact Dynamics.not_isDiscreteLyapunovStable_delayStateMap_of_charpoly_root_norm_gt_one
    (rickerConstStep_eq_rickerConstEquil a b K pBar α hβ τ hm_hi)
    (hasFDerivAt_rickerConstStep a b K pBar α hβ τ hm_hi) ⟨(μ : ℂ), by rwa [hchar], hnorm⟩

/-- **No period-doubling bifurcation for even delay**: for every even
`τ : ℕ`, `α > 0`, and `1 - Real.exp (-α) < m < 1`, `(rickerCharpoly τ m α).eval (-1) < 0`. -/
theorem periodD_even_eval_neg_one_neg {τ : ℕ} (hτ : Even τ) {m α : ℝ} (hα : 0 < α)
    (hm_lo : 1 - Real.exp (-α) < m) (hm_hi : m < 1) : (rickerCharpoly τ m α).eval (-1) < 0 := by
  rw [rickerCharpoly_eval_neg_one_even hτ]
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi; set u := -Real.log (1 - m)
  have hu : Real.exp (-u) = 1 - m := by dsimp [u]; rw [neg_neg, Real.exp_log h1m]
  have hexp_bound : u - 1 - α ≤ Real.exp (u - 2 - α) :=
    by linarith [Real.add_one_le_exp (u - 2 - α)]
  have hpsi : (m - 1) * (1 + α + Real.log (1 - m)) ≤ Real.exp (-2 - α) := by
    calc (m - 1) * (1 + α + Real.log (1 - m)) = Real.exp (-u) * (u - 1 - α) := by
          rw [hu]; dsimp [u]; ring
      _ ≤ Real.exp (-u) * Real.exp (u - 2 - α) :=
          mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos _).le
      _ = Real.exp (-2 - α) := by rw [← Real.exp_add]; ring_nf
  have : Real.exp (-2 - α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith

/-- For even `τ` and `1 - Real.exp (-α) < m < 1` (`α > 0`), `-1` is not a root of
`rickerCharpoly τ m α`. -/
theorem periodD_even_aeval_neg_one_ne_zero {τ : ℕ} (hτ : Even τ) {m α : ℝ} (hα : 0 < α)
    (hm_lo : 1 - Real.exp (-α) < m) (hm_hi : m < 1) :
    Polynomial.aeval (-1 : ℝ) (rickerCharpoly τ m α) ≠ 0 :=
  (periodD_even_eval_neg_one_neg hτ hα hm_lo hm_hi).ne

/-- For even `τ`, `α > 0`, and `1 - Real.exp (-α) < mConst a b K pBar τ < 1`, `-1` is not an
eigenvalue (over `ℝ` or `ℂ`) of the Jacobian companion matrix of `delayStateMap
(rickerConstStep ...)` at `rickerConstEquil`. -/
theorem periodD_even_not_eigenvalue_neg_one {τ : ℕ} (hτ : Even τ) {a b K pBar α : ℝ}
    (hα : 0 < α)
    (hm_lo : 1 - Real.exp (-α) < mConst a b K pBar τ) (hm_hi : mConst a b K pBar τ < 1) :
    let J := Matrix.delayRowCompanionMatrix
      fun i ↦ rickerStepLinear τ (mConst a b K pBar τ) α (Pi.single i 1)
    (∀ v : Fin (τ + 1) → ℝ, v ≠ 0 → J *ᵥ v ≠ (-1 : ℝ) • v) ∧
      (∀ v : Fin (τ + 1) → ℂ, v ≠ 0 → J.map (algebraMap ℝ ℂ) *ᵥ v ≠ (-1 : ℂ) • v) := by
  intro J
  have hne := (periodD_even_eval_neg_one_neg hτ hα hm_lo hm_hi).ne
  have hchar : J.charpoly = rickerCharpoly τ (mConst a b K pBar τ) α :=
    delayRowCompanionMatrix_rickerStepLinear_charpoly τ (mConst a b K pBar τ) α
  refine ⟨fun v hv hmul ↦ ?_, fun v hv hmul ↦ ?_⟩
  · have hdet : (Matrix.scalar (Fin (τ + 1)) (-1 : ℝ) - J).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨v, hv, by rw [Matrix.sub_mulVec, show Matrix.scalar (Fin (τ + 1)) (-1 : ℝ) *ᵥ v =
        (-1 : ℝ) • v by rw [Matrix.scalar_apply]; ext i; rw [Matrix.mulVec_diagonal]; rfl,
        hmul, sub_self]⟩
    rw [← Matrix.eval_charpoly J (-1), hchar] at hdet; exact hne hdet
  · have hdet : (Matrix.scalar (Fin (τ + 1)) (-1 : ℂ) - J.map (algebraMap ℝ ℂ)).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨v, hv, by rw [Matrix.sub_mulVec, show Matrix.scalar (Fin (τ + 1)) (-1 : ℂ) *ᵥ v =
        (-1 : ℂ) • v by rw [Matrix.scalar_apply]; ext i; rw [Matrix.mulVec_diagonal]; rfl,
        hmul, sub_self]⟩
    rw [← Matrix.eval_charpoly (J.map (algebraMap ℝ ℂ)) (-1), Matrix.charpoly_map] at hdet
    have hcast : (J.charpoly.map (algebraMap ℝ ℂ)).eval (-1) =
        algebraMap ℝ ℂ (J.charpoly.eval (-1)) := by
      rw [show (-1 : ℂ) = algebraMap ℝ ℂ (-1 : ℝ) by simp, Polynomial.eval_map_algebraMap]
      change Polynomial.aeval (algebraMap ℝ ℂ (-1 : ℝ)) J.charpoly = _
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id]
    have hreal : (rickerCharpoly τ (mConst a b K pBar τ) α).eval (-1) = 0 := by
      rw [← hchar]; rw [hcast] at hdet; exact (algebraMap ℝ ℂ).injective (by simpa using hdet)
    exact hne hreal

end PeriodDoubling

/-! ### 3. Unit-Circle Spectral Helpers -/

section UnitCircleHelpers

private noncomputable def ucB (τ : ℕ) (θ : ℝ) : ℝ :=
  -Real.sin θ / Real.sin (τ * θ)

private noncomputable def ucA (τ : ℕ) (θ : ℝ) : ℝ :=
  Real.sin ((τ + 1) * θ) / Real.sin (τ * θ)

private noncomputable def ucPhi (τ : ℕ) (θ : ℝ) : ℝ :=
  ucA τ θ / (1 - ucB τ θ) - 1 - Real.log (1 - ucB τ θ)

private lemma norm_exp_I_mul (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show Complex.exp (Complex.I * (θ : ℂ)) =
    (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I by
    rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl]
  have hsq : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ ^ 2 = 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma aeval_exp_I_mul_rickerCharpoly {τ : ℕ} {θ α : ℝ}
    (hsin : Real.sin (τ * θ) ≠ 0) (hm_lt : ucB τ θ < 1) (hA_neg : ucA τ θ < 0)
    (hphi : ucPhi τ θ = α) :
    1 - Real.exp (-α) < ucB τ θ ∧ ucB τ θ < 1 ∧ rickerCoeffA (ucB τ θ) α = ucA τ θ ∧
      Polynomial.aeval (Complex.exp (Complex.I * (θ : ℂ)))
        (rickerCharpoly τ (ucB τ θ) α) = 0 := by
  have h1m : 0 < 1 - ucB τ θ := sub_pos.mpr hm_lt
  have hratio_neg : ucA τ θ / (1 - ucB τ θ) < 0 := div_neg_of_neg_of_pos hA_neg h1m
  have hlog_lt : Real.log (1 - ucB τ θ) < -α := by dsimp [ucPhi] at hphi; linarith
  have hm_lo : 1 - Real.exp (-α) < ucB τ θ := by
    have := (Real.log_lt_iff_lt_exp h1m).mp hlog_lt; linarith
  have hcoeff : rickerCoeffA (ucB τ θ) α = ucA τ θ := by
    rw [rickerCoeffA_apply, show 1 + α + Real.log (1 - ucB τ θ) =
      ucA τ θ / (1 - ucB τ θ) by dsimp [ucPhi] at hphi; linarith]
    exact mul_div_cancel₀ _ h1m.ne'
  refine ⟨hm_lo, hm_lt, hcoeff, ?_⟩
  rw [rickerCharpoly_apply, hcoeff]
  simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap]
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hzτ : z ^ τ = Complex.exp (Complex.I * ((τ * θ : ℝ) : ℂ)) := by
    dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hbase : z - (ucA τ θ : ℂ) -
      (ucB τ θ : ℂ) * Complex.exp (-Complex.I * ((τ * θ : ℝ) : ℂ)) = 0 := by
    rw [show z = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I by
        dsimp [z]; rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl,
      show Complex.exp (-Complex.I * ((τ * θ : ℝ) : ℂ)) =
        (Real.cos (τ * θ) : ℂ) - (Real.sin (τ * θ) : ℂ) * Complex.I by
        rw [show -Complex.I * ((τ * θ : ℝ) : ℂ) = (-((τ * θ : ℝ) : ℂ)) * Complex.I by ring,
          Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring]
    apply Complex.ext
    · simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero]
      have hsin_add : Real.sin ((τ + 1) * θ) =
          Real.sin (τ * θ) * Real.cos θ + Real.cos (τ * θ) * Real.sin θ := by
        rw [show ((τ : ℝ) + 1) * θ = τ * θ + θ by ring, Real.sin_add]
      dsimp [ucA, ucB]; field_simp [hsin]; linarith
    · simp only [Complex.zero_im, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_im, Complex.ofReal_re, Complex.I_re, mul_one, mul_zero,
        sub_zero, zero_add]; dsimp [ucB]; field_simp [hsin]; ring
  have hmul := congrArg (· * Complex.exp (Complex.I * ((τ * θ : ℝ) : ℂ))) hbase
  have hexp_cancel : Complex.exp (-Complex.I * ((τ * θ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((τ * θ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * ((τ * θ : ℝ) : ℂ) +
      Complex.I * ((τ * θ : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
  rwa [zero_mul, sub_mul, sub_mul, mul_assoc, hexp_cancel, mul_one, ← hzτ, ← pow_succ'] at hmul

private lemma rickerCharpoly_unitCircle_cos_eq {τ : ℕ} {m α θ : ℝ}
    (hz : Polynomial.aeval (Complex.exp (Complex.I * (θ : ℂ))) (rickerCharpoly τ m α) = 0) :
    2 * rickerCoeffA m α * Real.cos θ = 1 + (rickerCoeffA m α) ^ 2 - m ^ 2 := by
  rw [rickerCharpoly_apply] at hz
  simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap] at hz
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hzτ : z ^ τ = Complex.exp (Complex.I * ((τ * θ : ℝ) : ℂ)) := by
    dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_inv : Complex.exp (Complex.I * ((τ * θ : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((τ * θ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * ((τ * θ : ℝ) : ℂ) +
      -Complex.I * ((τ * θ : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
  have hmul := congrArg (· * Complex.exp (-Complex.I * ((τ * θ : ℝ) : ℂ))) hz
  rw [zero_mul, sub_mul, sub_mul, pow_succ', mul_assoc, hzτ, hexp_inv, mul_one,
    mul_assoc (rickerCoeffA m α : ℂ), hexp_inv, mul_one] at hmul
  have hnormSq := congrArg Complex.normSq (sub_eq_zero.mp hmul)
  have hlhs : Complex.normSq (z - (rickerCoeffA m α : ℂ)) =
      1 - 2 * rickerCoeffA m α * Real.cos θ + (rickerCoeffA m α) ^ 2 := by
    rw [show z = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I by
      dsimp [z]; rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.sub_im,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]; nlinarith [Real.cos_sq_add_sin_sq θ]
  have hrhs : Complex.normSq ((m : ℂ) * Complex.exp (-Complex.I * ((τ * θ : ℝ) : ℂ))) = m ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      show -Complex.I * ((τ * θ : ℝ) : ℂ) = Complex.I * ((-(τ * θ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul (-(τ * θ))]; ring
  linarith

private lemma sin_add_even_nat_mul_pi {τ : ℕ} (hτ : Even τ) (x : ℝ) :
    Real.sin ((τ : ℝ) * Real.pi + x) = Real.sin x := by
  rcases hτ with ⟨k, rfl⟩
  rw [show ((k + k : ℕ) : ℝ) * Real.pi + x = x + (k : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi]

private lemma sin_even_nat_mul_pi_sub {τ : ℕ} (hτ : Even τ) (x : ℝ) :
    Real.sin ((τ : ℝ) * Real.pi - x) = -Real.sin x := by
  rw [Real.sin_nat_mul_pi_sub x τ, hτ.neg_one_pow, one_mul]

private lemma sin_pi_div_twelve_pos : 0 < Real.sin (Real.pi / 12) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

end UnitCircleHelpers

/-! ### 4. Neimark–Sacker Bifurcation Analysis & Erratum (`thm:PeriodNS`) -/

section NeimarkSacker

/-- **Counterexample at zero delay `τ = 0` (`τ` even)**: for `τ = 0` and real parameters with
`0 < α`, `0 < β`, and `1 - Real.exp (-α) < mConst a b K pBar 0 < 1`, the `1 × 1` Jacobian at
`rickerConstEquil` has unique eigenvalue `rickerCoeffA m α + m ∈ (1 - Real.exp (-1), 1) ⊆ (0, 1)`.
Consequently, `rickerConstEquil` is always discrete-time locally asymptotically stable, and
`rickerCharpoly 0 m α` admits no unit-circle or non-real complex roots. -/
theorem periodNS_counterexample_tau_zero {a b K pBar α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hm_lo : 1 - Real.exp (-α) < mConst a b K pBar 0) (hm_hi : mConst a b K pBar 0 < 1) :
    let m := mConst a b K pBar 0
    let J := Matrix.delayRowCompanionMatrix fun i : Fin 1 ↦ rickerStepLinear 0 m α (Pi.single i 1)
    (1 - Real.exp (-1) < rickerCoeffA m α + m ∧ rickerCoeffA m α + m < 1) ∧
      J.IsSchurStable ∧ Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 0))
        (fun _ ↦ rickerConstEquil a b K pBar α β 0) ∧
      (∀ z : ℂ, Polynomial.aeval z (rickerCharpoly 0 m α) = 0 → ‖z‖ < 1 ∧ z.im = 0) := by
  intro m J
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi; set u : ℝ := -Real.log (1 - m) - α
  have hu_pos : 0 < u := by
    have := (Real.log_lt_iff_lt_exp h1m).mpr (by linarith); dsimp [u]; linarith
  have hexp_u : Real.exp (-α - u) = 1 - m := by
    rw [show -α - u = Real.log (1 - m) by dsimp [u]; ring, Real.exp_log h1m]
  have heig_eq : rickerCoeffA m α + m = 1 - u * Real.exp (-α - u) := by
    rw [rickerCoeffA_apply, hexp_u, show 1 + α + Real.log (1 - m) = 1 - u by dsimp [u]; ring]; ring
  have hlt1 : rickerCoeffA m α + m < 1 := by
    rw [heig_eq]; linarith [mul_pos hu_pos (Real.exp_pos (-α - u))]
  have hgt_exp : 1 - Real.exp (-1) < rickerCoeffA m α + m := by
    have hadd : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have hmul1 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith : -α - u < -u)) hu_pos
    have hmul2 : u * Real.exp (-u) ≤ Real.exp (-1) := by
      calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hadd (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    rw [heig_eq]; linarith
  have habs : |rickerCoeffA m α + m| < 1 := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact abs_lt.mpr ⟨by linarith, hlt1⟩
  have hJ00 : J 0 0 = rickerCoeffA m α + m := by
    change Matrix.delayRowCompanionMatrix
      (fun i : Fin (0 + 1) ↦ rickerStepLinear 0 m α (Pi.single i 1)) (Fin.last 0) 0 = _
    rw [Matrix.delayRowCompanionMatrix_last, rickerStepLinear_zero_delay]
  have hJ_stab : J.IsSchurStable := by rw [Matrix.isSchurStable_fin_one_iff, hJ00]; exact habs
  refine ⟨⟨hgt_exp, hlt1⟩, hJ_stab, Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    ((Dynamics.delayStateMap_const_eq_iff _ _).mpr
      (rickerConstStep_eq_rickerConstEquil a b K pBar α hβ 0 hm_hi))
    (hasFDerivAt_delayStateMap_rickerConstStep a b K pBar α hβ 0 hm_hi) hJ_stab, fun z hz ↦ ?_⟩
  have hz_eq : z = ((rickerCoeffA m α + m : ℝ) : ℂ) := by
    rw [rickerCharpoly_apply] at hz
    simp only [zero_add, pow_one, pow_zero, mul_one, map_sub, aeval_X, aeval_C,
      Complex.coe_algebraMap] at hz; push_cast; linear_combination hz
  rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im]; exact ⟨habs, rfl⟩

private lemma exists_ucPhi_eq_of_bounds {τ : ℕ} {θ₀ θCap θR α c : ℝ}
    (hθ₀_lt_Cap : θ₀ < θCap) (hCap_le : θCap ≤ θR) (hα : 0 < α)
    (hsin_neg : ∀ θ ∈ Set.Icc θ₀ θR, Real.sin (τ * θ) < 0)
    (hB_pos : ∀ θ ∈ Set.Ioc θ₀ θR, 0 < 1 - ucB τ θ)
    (h1mB_zero : 1 - ucB τ θ₀ = 0) (hphi_R : ucPhi τ θR < 0)
    (hratio_ge : ∀ θ ∈ Set.Ioc θ₀ θCap, -c ≤ ucA τ θ / (1 - ucB τ θ)) :
    ∃ θ ∈ Set.Ioo θ₀ θR, ucPhi τ θ = α := by
  have hθ₀_lt_θR : θ₀ < θR := hθ₀_lt_Cap.trans_le hCap_le
  have h1mB_cont : ContinuousAt (fun θ : ℝ ↦ 1 - ucB τ θ) θ₀ := continuousAt_const.sub
    ((Real.continuous_sin.continuousAt.neg).div (Real.continuous_sin.continuousAt.comp
      (continuousAt_const.mul continuousAt_id)) (hsin_neg θ₀ ⟨le_rfl, hθ₀_lt_θR.le⟩).ne)
  set ε : ℝ := Real.exp (-(c + 2 + α))
  obtain ⟨δc, hδc_pos, hδc⟩ := Metric.continuousAt_iff.mp h1mB_cont ε (Real.exp_pos _)
  set θ₁ : ℝ := θ₀ + min (δc / 2) ((θCap - θ₀) / 2)
  have hθ₁_gt : θ₀ < θ₁ := by
    dsimp [θ₁]; linarith [lt_min (half_pos hδc_pos) (half_pos (sub_pos.mpr hθ₀_lt_Cap))]
  have hθ₁_lt_Cap : θ₁ < θCap := by dsimp [θ₁]; linarith [min_le_right (δc / 2) ((θCap - θ₀) / 2)]
  have h1mB_θ₁_pos : 0 < 1 - ucB τ θ₁ := hB_pos θ₁ ⟨hθ₁_gt, (hθ₁_lt_Cap.trans_le hCap_le).le⟩
  have h1mB_θ₁_lt : 1 - ucB τ θ₁ < ε := by
    have h1 := hδc (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hθ₁_gt)]; dsimp [θ₁]
                       linarith [min_le_left (δc / 2) ((θCap - θ₀) / 2)])
    rwa [h1mB_zero, Real.dist_eq, sub_zero, abs_of_pos h1mB_θ₁_pos] at h1
  have hphi_θ₁ : α < ucPhi τ θ₁ := by
    have hlog := (Real.log_lt_iff_lt_exp h1mB_θ₁_pos).mpr h1mB_θ₁_lt
    have hrat := hratio_ge θ₁ ⟨hθ₁_gt, hθ₁_lt_Cap.le⟩; dsimp [ucPhi] at hlog ⊢; linarith
  have hphi_cont : ContinuousOn (ucPhi τ) (Set.Icc θ₁ θR) := by
    have hsin_cont : ContinuousOn (fun θ : ℝ ↦ Real.sin ((τ : ℝ) * θ)) (Set.Icc θ₁ θR) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    have h1mB_contOn : ContinuousOn (fun θ : ℝ ↦ 1 - ucB τ θ) (Set.Icc θ₁ θR) :=
      continuousOn_const.sub ((Real.continuous_sin.neg.continuousOn).div hsin_cont fun θ hθ ↦
        (hsin_neg θ ⟨by linarith [hθ.1, hθ₁_gt], hθ.2⟩).ne)
    have hA_cont : ContinuousOn (ucA τ) (Set.Icc θ₁ θR) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).div
        hsin_cont fun θ hθ ↦ (hsin_neg θ ⟨by linarith [hθ.1, hθ₁_gt], hθ.2⟩).ne
    exact ((hA_cont.div h1mB_contOn fun θ hθ ↦
        (hB_pos θ ⟨hθ₁_gt.trans_le hθ.1, hθ.2⟩).ne').sub continuousOn_const).sub
      (h1mB_contOn.log fun θ hθ ↦ (hB_pos θ ⟨hθ₁_gt.trans_le hθ.1, hθ.2⟩).ne')
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc'
    (hθ₁_lt_Cap.trans_le hCap_le).le hphi_cont ⟨(hphi_R.trans hα).le, hphi_θ₁.le⟩
  exact ⟨θ, ⟨hθ₁_gt.trans_le hθ_mem.1,
    lt_of_le_of_ne hθ_mem.2 fun heq ↦ by rw [heq] at hθ_eq; linarith⟩, hθ_eq⟩

private lemma exists_aStar_of_ucPhi_eq {τ : ℕ} {θ α b pBar : ℝ} (hb : 0 < b) (K : ℝ)
    (hp0 : 0 < pBar) (hα : 0 < α) (hsin : Real.sin (τ * θ) ≠ 0) (hm_lt : ucB τ θ < 1)
    (hA_neg : ucA τ θ < 0) (hphi : ucPhi τ θ = α) :
    ∃ aStar > 0, mConst aStar b K pBar τ = ucB τ θ ∧
      1 - Real.exp (-α) < mConst aStar b K pBar τ ∧ mConst aStar b K pBar τ < 1 ∧
      Polynomial.aeval (Complex.exp (Complex.I * (θ : ℂ)))
        (rickerCharpoly τ (mConst aStar b K pBar τ) α) = 0 := by
  set aStar := ucB τ θ / pBar ^ (τ + 1) + b * Real.exp (-K * ((τ : ℝ) + 1))
  obtain ⟨hm_lo, _, _, haeval⟩ := aeval_exp_I_mul_rickerCharpoly hsin hm_lt hA_neg hphi
  have hm_eq : mConst aStar b K pBar τ = ucB τ θ := by
    have hpow := (pow_pos hp0 (τ + 1)).ne'
    simp only [mConst_apply, growthRate_apply, aStar]; field_simp [hpow]; ring
  have hm_pos : 0 < ucB τ θ := by
    have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  exact ⟨aStar, by dsimp [aStar]; positivity, hm_eq, by rwa [hm_eq], by rwa [hm_eq], by rwa [hm_eq]⟩

/-- **Sharp existence repair for even delays `τ ≥ 2`**: for every even `τ ≥ 2`, `b, pBar, α > 0`,
and `K : ℝ`, there exist `aStar > 0` with `1 - Real.exp (-α) < mConst aStar b K pBar τ < 1` and
`θ ∈ Set.Ioo (τ * Real.pi / (τ + 1)) ((2 * τ - 1) * Real.pi / (2 * τ)) ⊆ Set.Ioo 0 Real.pi`
such that `Complex.exp (Complex.I * θ)` is a non-real unit-circle root of
`rickerCharpoly τ (mConst aStar b K pBar τ) α`. -/
theorem periodNS_exists_even_ge_two {τ : ℕ} (hτ : Even τ) (hτ2 : 2 ≤ τ) {b K pBar α : ℝ}
    (hb : 0 < b) (hp0 : 0 < pBar) (hα : 0 < α) :
    ∃ aStar > 0,
      1 - Real.exp (-α) < mConst aStar b K pBar τ ∧ mConst aStar b K pBar τ < 1 ∧
      ∃ θ ∈ Set.Ioo ((τ : ℝ) * Real.pi / (τ + 1)) ((2 * (τ : ℝ) - 1) * Real.pi / (2 * τ)),
        θ ∈ Set.Ioo 0 Real.pi ∧
        Polynomial.aeval (Complex.exp (Complex.I * (θ : ℂ)))
          (rickerCharpoly τ (mConst aStar b K pBar τ) α) = 0 := by
  have hpi := Real.pi_pos; have hτR2 : (2 : ℝ) ≤ τ := by exact_mod_cast hτ2
  set θ₀ : ℝ := (τ : ℝ) * Real.pi / (τ + 1); set θR : ℝ := (2 * (τ : ℝ) - 1) * Real.pi / (2 * τ)
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
  have hθ₀_lt_θR : θ₀ < θR := by
    dsimp [θ₀, θR]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hθR_lt_pi : θR < Real.pi := by dsimp [θR]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hpi_sub_θ₀ : Real.pi - θ₀ = Real.pi / (τ + 1) := by
    dsimp [θ₀]; field_simp [show (τ : ℝ) + 1 ≠ 0 by linarith]; ring
  have hpi_sub_θR : Real.pi - θR = Real.pi / (2 * τ) := by
    dsimp [θR]; field_simp [show (τ : ℝ) ≠ 0 by linarith]; ring
  have hsin_neg : ∀ θ ∈ Set.Icc θ₀ θR, Real.sin (τ * θ) < 0 := by
    intro θ hθ; set δ := Real.pi - θ
    have hδ_lo : Real.pi / (2 * τ) ≤ δ := by dsimp [δ]; linarith [hθ.2]
    have hδ_hi : δ ≤ Real.pi / (τ + 1) := by dsimp [δ]; linarith [hθ.1]
    have hτδ_lt_pi : (τ : ℝ) * δ < Real.pi :=
      (mul_le_mul_of_nonneg_left hδ_hi (by linarith)).trans_lt
        (by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; linarith)
    rw [show (τ : ℝ) * θ = (τ : ℝ) * Real.pi - (τ : ℝ) * δ by dsimp [δ]; ring,
      sin_even_nat_mul_pi_sub hτ, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi
      (mul_pos (by linarith) (lt_of_lt_of_le (by positivity) hδ_lo)) hτδ_lt_pi
  have h1mB_pos : ∀ θ ∈ Set.Ioc θ₀ θR, 0 < 1 - ucB τ θ := by
    intro θ hθ; have hsn := hsin_neg θ ⟨hθ.1.le, hθ.2⟩; set δ := Real.pi - θ
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hθ.2.trans_lt hθR_lt_pi]
    have hδ_lt : δ < Real.pi / (τ + 1) := by dsimp [δ]; linarith [hθ.1]
    have hδ_lt_half : δ < Real.pi / 2 := by
      have : Real.pi / ((τ : ℝ) + 1) ≤ Real.pi / 3 := by gcongr; linarith
      linarith
    have hτδ_ge_half : Real.pi / 2 ≤ (τ : ℝ) * δ := by
      have h1 : Real.pi / (2 * (τ : ℝ)) ≤ δ := by dsimp [δ]; linarith [hθ.2]
      calc Real.pi / 2 = (τ : ℝ) * (Real.pi / (2 * τ)) := by
            field_simp [show (τ : ℝ) ≠ 0 by linarith]
        _ ≤ (τ : ℝ) * δ := mul_le_mul_of_nonneg_left h1 (by linarith)
    have hτ1δ : ((τ : ℝ) + 1) * δ < Real.pi := by
      have := mul_lt_mul_of_pos_left hδ_lt (by linarith : (0 : ℝ) < τ + 1)
      rwa [mul_div_cancel₀ _ (by linarith)] at this
    have hlt_sin : Real.sin δ < Real.sin ((τ : ℝ) * δ) := by
      rw [← Real.sin_pi_sub ((τ : ℝ) * δ)]
      exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    have hsum_neg : Real.sin ((τ : ℝ) * θ) + Real.sin θ < 0 := by
      rw [show (τ : ℝ) * θ = (τ : ℝ) * Real.pi - (τ : ℝ) * δ by dsimp [δ]; ring,
        sin_even_nat_mul_pi_sub hτ, show θ = Real.pi - δ by dsimp [δ]; ring, Real.sin_pi_sub]
      linarith
    rw [show 1 - ucB τ θ = (Real.sin ((τ : ℝ) * θ) + Real.sin θ) / Real.sin ((τ : ℝ) * θ) by
      dsimp [ucB]; field_simp [hsn.ne]; ring]
    exact div_pos_of_neg_of_neg hsum_neg hsn
  have hA_neg : ∀ θ ∈ Set.Ioc θ₀ θR, ucA τ θ < 0 := by
    intro θ hθ; have hsn := hsin_neg θ ⟨hθ.1.le, hθ.2⟩
    have harg_lt : ((τ : ℝ) + 1) * (θ - θ₀) < Real.pi := by
      have hval : ((τ : ℝ) + 1) * (θR - θ₀) = Real.pi - ((τ : ℝ) + 1) * Real.pi / (2 * τ) := by
        dsimp [θR, θ₀]; field_simp [show (τ : ℝ) ≠ 0 by linarith, show (τ : ℝ) + 1 ≠ 0 by linarith]
        ring
      have : 0 < ((τ : ℝ) + 1) * Real.pi / (2 * τ) := by positivity
      nlinarith [hθ.2]
    rw [show ucA τ θ = Real.sin (((τ : ℝ) + 1) * θ) / Real.sin ((τ : ℝ) * θ) by rfl,
      show ((τ : ℝ) + 1) * θ = (τ : ℝ) * Real.pi + ((τ : ℝ) + 1) * (θ - θ₀) by
        dsimp [θ₀]; field_simp [show (τ : ℝ) + 1 ≠ 0 by linarith]; ring, sin_add_even_nat_mul_pi hτ]
    exact div_neg_of_pos_of_neg
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) (sub_pos.mpr hθ.1)) harg_lt) hsn
  have hphi_θR : ucPhi τ θR < 0 := by
    set δR := Real.pi / (2 * τ)
    have hθR_eq : θR = Real.pi - δR := by dsimp [δR]; linarith
    have hδR_pos : 0 < δR := by dsimp [δR]; positivity
    have hδR_le : δR ≤ Real.pi / 4 := by dsimp [δR]; gcongr; linarith
    have hsin_τθR : Real.sin ((τ : ℝ) * θR) = -1 := by
      rw [hθR_eq, show (τ : ℝ) * (Real.pi - δR) = (τ : ℝ) * Real.pi - Real.pi / 2 by
        dsimp [δR]; field_simp [show (τ : ℝ) ≠ 0 by linarith],
        sin_even_nat_mul_pi_sub hτ, Real.sin_pi_div_two]
    have hB_eq : ucB τ θR = Real.sin δR := by
      dsimp [ucB]; rw [hsin_τθR, hθR_eq, Real.sin_pi_sub]; ring
    have hA_eq : ucA τ θR = -Real.cos δR := by
      dsimp [ucA]; rw [hsin_τθR, show ((τ : ℝ) + 1) * θR = (τ : ℝ) * Real.pi + (Real.pi / 2 - δR) by
        rw [hθR_eq]; dsimp [δR]; field_simp [show (τ : ℝ) ≠ 0 by linarith]; ring,
        sin_add_even_nat_mul_pi hτ, Real.sin_pi_div_two_sub]; ring
    have h1mB_posR : 0 < 1 - Real.sin δR := by rw [← hB_eq]; exact h1mB_pos θR ⟨hθ₀_lt_θR, le_rfl⟩
    have hsin_le_cos : Real.sin δR ≤ Real.cos δR := by
      rw [← Real.cos_pi_div_two_sub]
      rcases eq_or_lt_of_le (by linarith : δR ≤ Real.pi / 2 - δR) with h_eq | h_lt
      · rw [← h_eq]
      · exact (Real.strictAntiOn_cos ⟨hδR_pos.le, by linarith⟩ ⟨by linarith, by linarith⟩ h_lt).le
    have hlog_bound : -Real.log (1 - Real.sin δR) ≤ 1 / (1 - Real.sin δR) - 1 := by
      simpa [one_div, Real.log_inv] using Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mB_posR)
    have hfrac_le : (1 - Real.cos δR) / (1 - Real.sin δR) ≤ 1 :=
      (div_le_one h1mB_posR).mpr (by linarith)
    dsimp [ucPhi]; rw [hA_eq, hB_eq]
    have hcomb : -Real.cos δR / (1 - Real.sin δR) + 1 / (1 - Real.sin δR) =
        (1 - Real.cos δR) / (1 - Real.sin δR) := by ring
    linarith
  set θCap := min θR (θ₀ + Real.pi / (2 * (τ + 1)))
  have hθ₀_lt_Cap : θ₀ < θCap :=
    lt_min hθ₀_lt_θR (by linarith [show 0 < Real.pi / (2 * ((τ : ℝ) + 1)) by positivity])
  have hratio_ge : ∀ θ ∈ Set.Ioc θ₀ θCap,
      -(1 / Real.sin (Real.pi / 12)) ≤ ucA τ θ / (1 - ucB τ θ) := by
    intro θ hθ; have hsn := hsin_neg θ ⟨hθ.1.le, hθ.2.trans (min_le_left _ _)⟩
    set h := θ - θ₀; set δ := Real.pi - θ
    have hh_le : θ - θ₀ ≤ Real.pi / (2 * (τ + 1)) := by linarith [hθ.2.trans (min_le_right _ _)]
    have hδ_ge : Real.pi / (2 * (τ + 1)) ≤ δ := by
      have h2 : Real.pi / ((τ : ℝ) + 1) = 2 * (Real.pi / (2 * (τ + 1))) := by
        field_simp [show (τ : ℝ) + 1 ≠ 0 by linarith]
      dsimp [δ]; linarith
    have hδ_lt : δ < Real.pi / (τ + 1) := by dsimp [δ]; linarith [hθ.1]
    have hnum_eq : Real.sin (((τ : ℝ) + 1) * θ) =
        2 * Real.sin (((τ : ℝ) + 1) * h / 2) * Real.cos (((τ : ℝ) + 1) * h / 2) := by
      rw [show ((τ : ℝ) + 1) * θ = (τ : ℝ) * Real.pi + ((τ : ℝ) + 1) * h by
        dsimp [h, θ₀]; field_simp [show (τ : ℝ) + 1 ≠ 0 by linarith]; ring,
        sin_add_even_nat_mul_pi hτ, ← Real.sin_two_mul]; congr 1; ring
    have hden_eq : Real.sin ((τ : ℝ) * θ) + Real.sin θ =
        -2 * Real.sin (((τ : ℝ) + 1) * h / 2) * Real.sin (((τ : ℝ) - 1) * δ / 2) := by
      rw [show (τ : ℝ) * θ = (τ : ℝ) * Real.pi - (τ : ℝ) * δ by dsimp [δ]; ring,
        sin_even_nat_mul_pi_sub hτ, ← Real.sin_pi_sub ((τ : ℝ) * δ),
        show θ = Real.pi - δ by dsimp [δ]; ring, Real.sin_pi_sub δ,
        show -Real.sin (Real.pi - (τ : ℝ) * δ) + Real.sin δ =
          -(Real.sin (Real.pi - (τ : ℝ) * δ) - Real.sin δ) by ring, Real.sin_sub_sin,
        show (Real.pi - (τ : ℝ) * δ - δ) / 2 = ((τ : ℝ) + 1) * h / 2 by
          dsimp [h, δ, θ₀]; field_simp [show (τ : ℝ) + 1 ≠ 0 by linarith]; ring,
        show (Real.pi - (τ : ℝ) * δ + δ) / 2 = Real.pi / 2 - ((τ : ℝ) - 1) * δ / 2 by ring,
        Real.cos_pi_div_two_sub]; ring
    have hhalf_pos : 0 < ((τ : ℝ) + 1) * h / 2 :=
      div_pos (mul_pos (by linarith) (sub_pos.mpr hθ.1)) zero_lt_two
    have hhalf_le : ((τ : ℝ) + 1) * h / 2 ≤ Real.pi / 4 := by
      have hm := mul_le_mul_of_nonneg_left hh_le (by linarith : (0 : ℝ) ≤ τ + 1)
      rw [show ((τ : ℝ) + 1) * (Real.pi / (2 * (τ + 1))) = Real.pi / 2 by
        field_simp [show (τ : ℝ) + 1 ≠ 0 by linarith]] at hm
      change ((τ : ℝ) + 1) * (θ - θ₀) / 2 ≤ Real.pi / 4; linarith
    have hsin_h_pos := Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith)
    have harg_lo : Real.pi / 12 ≤ ((τ : ℝ) - 1) * δ / 2 := by
      have hcoef : (1 : ℝ) / 3 ≤ ((τ : ℝ) - 1) / (τ + 1) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have hm := mul_le_mul_of_nonneg_right hδ_ge (by linarith : (0 : ℝ) ≤ τ - 1)
      have h1 : Real.pi / 6 ≤ ((τ : ℝ) - 1) / (τ + 1) * (Real.pi / 2) := by nlinarith
      rw [show ((τ : ℝ) - 1) / (τ + 1) * (Real.pi / 2) = (Real.pi / (2 * (τ + 1))) * (τ - 1) by
        field_simp [show (τ : ℝ) + 1 ≠ 0 by linarith]] at h1; linarith
    have harg_hi : ((τ : ℝ) - 1) * δ / 2 ≤ Real.pi / 2 := by
      have hm := mul_le_mul_of_nonneg_left hδ_lt.le (by linarith : (0 : ℝ) ≤ τ - 1)
      have hlt : ((τ : ℝ) - 1) * (Real.pi / (τ + 1)) < Real.pi := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; linarith
      linarith
    have hsin_d_ge : Real.sin (Real.pi / 12) ≤ Real.sin (((τ : ℝ) - 1) * δ / 2) := by
      rcases eq_or_lt_of_le harg_lo with heq | hlt
      · rw [heq]
      · exact (Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, harg_hi⟩ hlt).le
    have hsin_d_pos := sin_pi_div_twelve_pos.trans_le hsin_d_ge
    have hratio_eq : ucA τ θ / (1 - ucB τ θ) =
        -Real.cos (((τ : ℝ) + 1) * h / 2) / Real.sin (((τ : ℝ) - 1) * δ / 2) := by
      dsimp [ucA, ucB]
      rw [show 1 - -Real.sin θ / Real.sin ((τ : ℝ) * θ) =
          (Real.sin ((τ : ℝ) * θ) + Real.sin θ) / Real.sin ((τ : ℝ) * θ) by
          field_simp [hsn.ne]; ring, div_div_div_cancel_right₀ hsn.ne, hnum_eq, hden_eq]
      field_simp [hsin_h_pos.ne', hsin_d_pos.ne']
    rw [hratio_eq, neg_div, neg_le_neg_iff]
    exact div_le_div₀ zero_le_one (Real.cos_le_one _) sin_pi_div_twelve_pos hsin_d_ge
  have h1mB_θ₀ : 1 - ucB τ θ₀ = 0 := by
    have hsn₀ := (hsin_neg θ₀ ⟨le_rfl, hθ₀_lt_θR.le⟩).ne
    have hτθ₀ : Real.sin ((τ : ℝ) * θ₀) = -Real.sin θ₀ := by
      rw [show (τ : ℝ) * θ₀ = (τ : ℝ) * Real.pi - θ₀ by
        dsimp [θ₀]; field_simp [show (τ : ℝ) + 1 ≠ 0 by linarith]; ring, sin_even_nat_mul_pi_sub hτ]
    have hsinθ₀ : Real.sin θ₀ ≠ 0 := fun h0 ↦ hsn₀ (by rw [hτθ₀, h0, neg_zero])
    dsimp [ucB]; rw [hτθ₀]; field_simp [hsinθ₀]; ring
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_ucPhi_eq_of_bounds hθ₀_lt_Cap (min_le_left _ _) hα
    hsin_neg h1mB_pos h1mB_θ₀ hphi_θR hratio_ge
  have hθ_Ioc : θ ∈ Set.Ioc θ₀ θR := ⟨hθ_mem.1, hθ_mem.2.le⟩
  obtain ⟨aStar, haStar_pos, _, hm_lo, hm_hi, haeval⟩ := exists_aStar_of_ucPhi_eq hb K hp0 hα
    (hsin_neg θ ⟨hθ_mem.1.le, hθ_mem.2.le⟩).ne (sub_pos.mp (h1mB_pos θ hθ_Ioc))
    (hA_neg θ hθ_Ioc) hθ_eq
  exact ⟨aStar, haStar_pos, hm_lo, hm_hi, θ, hθ_mem,
    ⟨hθ₀_pos.trans hθ_mem.1, hθ_mem.2.trans hθR_lt_pi⟩, haeval⟩

private lemma tau_six_ucPhi_lt_zero : ucPhi 6 (7 * Real.pi / 12) < 0 := by
  set θR : ℝ := 7 * Real.pi / 12
  have hsin6 : Real.sin (6 * θR) = -1 := by
    simpa using show Real.sin (((6 : ℕ) : ℝ) * θR) = -1 by
      rw [show ((6 : ℕ) : ℝ) * θR = (4 : ℕ) * Real.pi - Real.pi / 2 by dsimp [θR]; ring,
        sin_even_nat_mul_pi_sub (by decide : Even 4), Real.sin_pi_div_two]
  have hsin7 : Real.sin ((6 + 1) * θR) = Real.sin (Real.pi / 12) := by
    simpa using show Real.sin ((((6 : ℕ) : ℝ) + 1) * θR) = Real.sin (Real.pi / 12) by
      rw [show (((6 : ℕ) : ℝ) + 1) * θR = (4 : ℕ) * Real.pi + Real.pi / 12 by dsimp [θR]; ring,
        sin_add_even_nat_mul_pi (by decide : Even 4)]
  have hsinθR : Real.sin θR = Real.cos (Real.pi / 12) := by
    rw [show θR = Real.pi / 2 + Real.pi / 12 by dsimp [θR]; ring, Real.sin_add,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hcos_eq : Real.cos (Real.pi / 12) = (√2 * √3 + √2) / 4 := by
    rw [show Real.pi / 12 = Real.pi / 4 - Real.pi / 6 by ring, Real.cos_sub,
      Real.cos_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_four, Real.sin_pi_div_six]; ring
  have hsin_eq : Real.sin (Real.pi / 12) = (√2 * √3 - √2) / 4 := by
    rw [show Real.pi / 12 = Real.pi / 4 - Real.pi / 6 by ring, Real.sin_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_six, Real.cos_pi_div_four, Real.sin_pi_div_six]; ring
  have hs2_lo : (141 / 100 : ℝ) < √2 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hs2_hi : √2 < (1415 / 1000 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hs3_lo : (173 / 100 : ℝ) < √3 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 3) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hs3_hi : √3 < (1733 / 1000 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hcos_gt : 15 / 16 < Real.cos (Real.pi / 12) := by rw [hcos_eq]; nlinarith
  have hcos_lt : Real.cos (Real.pi / 12) < 31 / 32 := by rw [hcos_eq]; nlinarith
  have hsin_gt : 1 / 4 < Real.sin (Real.pi / 12) := by rw [hsin_eq]; nlinarith
  have hB_eq : ucB 6 θR = Real.cos (Real.pi / 12) := by dsimp [ucB]; rw [hsin6, hsinθR]; ring
  have hA_eq : ucA 6 θR = -Real.sin (Real.pi / 12) := by dsimp [ucA]; rw [hsin6, hsin7]; ring
  have hrat_lt : ucA 6 θR / (1 - ucB 6 θR) < -4 := by
    rw [hA_eq, hB_eq, neg_div, neg_lt_neg_iff, lt_div_iff₀ (by linarith)]; linarith
  have hlog_gt : -(5 * Real.log 2) < Real.log (1 - ucB 6 θR) := by
    rw [hB_eq]; have h1 := Real.log_lt_log (by norm_num)
      (by norm_num; linarith : (2 : ℝ)⁻¹ ^ 5 < 1 - Real.cos (Real.pi / 12))
    rw [Real.log_pow, Real.log_inv] at h1; linarith
  dsimp [ucPhi]; linarith [Real.log_two_lt_d9]

/-- **Non-uniqueness of Neimark–Sacker crossings at `τ = 6` (parametric)**: for all
`b, pBar, α > 0` and `K : ℝ`, there exist two distinct egg-production parameters `a₂, a₃ > 0`
(`a₂ ≠ a₃`) inside the positive-equilibrium window `1 - Real.exp (-α) < mConst aᵢ b K pBar 6 < 1`
together with angles `θ₂ ∈ Set.Ioo (4 * Real.pi / 7) (7 * Real.pi / 12)` and
`θ₃ ∈ Set.Ioo (6 * Real.pi / 7) (11 * Real.pi / 12)` such that `Complex.exp (Complex.I * θᵢ)` is
a non-real unit-circle root of `rickerCharpoly 6 (mConst aᵢ b K pBar 6) α`. -/
theorem periodNS_nonunique_tau_six {b K pBar α : ℝ}
    (hb : 0 < b) (hp0 : 0 < pBar) (hα : 0 < α) :
    ∃ a₂ > 0, ∃ a₃ > 0, a₂ ≠ a₃ ∧
      1 - Real.exp (-α) < mConst a₂ b K pBar 6 ∧ mConst a₂ b K pBar 6 < 1 ∧
      1 - Real.exp (-α) < mConst a₃ b K pBar 6 ∧ mConst a₃ b K pBar 6 < 1 ∧
      ∃ θ₂ ∈ Set.Ioo (4 * Real.pi / 7) (7 * Real.pi / 12),
        ∃ θ₃ ∈ Set.Ioo (6 * Real.pi / 7) (11 * Real.pi / 12),
          Polynomial.aeval (Complex.exp (Complex.I * (θ₂ : ℂ)))
            (rickerCharpoly 6 (mConst a₂ b K pBar 6) α) = 0 ∧
          Polynomial.aeval (Complex.exp (Complex.I * (θ₃ : ℂ)))
            (rickerCharpoly 6 (mConst a₃ b K pBar 6) α) = 0 := by
  have hpi := Real.pi_pos
  obtain ⟨a₃, ha₃_pos, hm₃_lo, hm₃_hi, θ₃, hθ₃_Ioo, _, haeval₃⟩ :=
    periodNS_exists_even_ge_two (by decide : Even 6) (by decide : 2 ≤ 6) hb hp0 hα
  have hθ₃_mem : θ₃ ∈ Set.Ioo (6 * Real.pi / 7) (11 * Real.pi / 12) :=
    ⟨by linarith [hθ₃_Ioo.1], by linarith [hθ₃_Ioo.2]⟩
  set θ₀ : ℝ := 4 * Real.pi / 7; set θR : ℝ := 7 * Real.pi / 12
  have hθ₀_lt_θR : θ₀ < θR := by dsimp [θ₀, θR]; linarith
  have hsin_neg : ∀ θ ∈ Set.Icc θ₀ θR, Real.sin ((6 : ℕ) * θ) < 0 := by
    intro θ hθ; set δ := Real.pi - θ; set γ := 6 * δ - 2 * Real.pi
    have h1 : 5 * Real.pi / 12 ≤ δ := by dsimp [δ, θR] at *; linarith [hθ.2]
    have h2 : δ ≤ 3 * Real.pi / 7 := by dsimp [δ, θ₀] at *; linarith [hθ.1]
    rw [show ((6 : ℕ) : ℝ) * θ = (4 : ℕ) * Real.pi - γ by dsimp [γ, δ]; ring,
      sin_even_nat_mul_pi_sub (by decide : Even 4), neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by dsimp [γ]; linarith) (by dsimp [γ]; linarith)
  have h1mB_pos : ∀ θ ∈ Set.Ioc θ₀ θR, 0 < 1 - ucB 6 θ := by
    intro θ hθ; have hsn : Real.sin (6 * θ) < 0 := by simpa using hsin_neg θ ⟨hθ.1.le, hθ.2⟩
    set δ := Real.pi - θ; set γ := 6 * δ - 2 * Real.pi
    have h1 : 5 * Real.pi / 12 ≤ δ := by dsimp [δ, θR] at *; linarith [hθ.2]
    have h2 : δ < 3 * Real.pi / 7 := by dsimp [δ, θ₀] at *; linarith [hθ.1]
    have hlt_sin : Real.sin δ < Real.sin γ := by
      rw [← Real.sin_pi_sub γ]
      exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
        ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩ (by dsimp [γ]; linarith)
    have hsum_neg : Real.sin (6 * θ) + Real.sin θ < 0 := by
      rw [show (6 : ℝ) * θ = (4 : ℕ) * Real.pi - γ by dsimp [γ, δ]; ring,
        sin_even_nat_mul_pi_sub (by decide : Even 4), show θ = Real.pi - δ by dsimp [δ]; ring,
        Real.sin_pi_sub]; linarith
    rw [show 1 - ucB 6 θ = (Real.sin (6 * θ) + Real.sin θ) / Real.sin (6 * θ) by
      dsimp [ucB]; field_simp [hsn.ne]; ring]
    exact div_pos_of_neg_of_neg hsum_neg hsn
  have hA_neg : ∀ θ ∈ Set.Ioc θ₀ θR, ucA 6 θ < 0 := by
    intro θ hθ; have hsn := hsin_neg θ ⟨hθ.1.le, hθ.2⟩
    rw [show ucA 6 θ = Real.sin (((6 : ℕ) + 1) * θ) / Real.sin ((6 : ℕ) * θ) by rfl,
      show (((6 : ℕ) : ℝ) + 1) * θ = (4 : ℕ) * Real.pi + (7 * θ - 4 * Real.pi) by ring,
      sin_add_even_nat_mul_pi (by decide : Even 4)]
    exact div_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi
      (by dsimp [θ₀] at *; linarith [hθ.1]) (by dsimp [θR] at *; linarith [hθ.2])) hsn
  have hsin24_pos : 0 < Real.sin (Real.pi / 24) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hratio_ge : ∀ θ ∈ Set.Ioc θ₀ θR,
      -(1 / Real.sin (Real.pi / 24)) ≤ ucA 6 θ / (1 - ucB 6 θ) := by
    intro θ hθ; have hsn : Real.sin (6 * θ) < 0 := by simpa using hsin_neg θ ⟨hθ.1.le, hθ.2⟩
    set h := θ - θ₀; set δ := Real.pi - θ; set γ := 6 * δ - 2 * Real.pi
    have hnum_eq : Real.sin ((6 + 1) * θ) =
        2 * Real.sin (7 * h / 2) * Real.cos (7 * h / 2) := by
      rw [show ((6 : ℝ) + 1) * θ = (4 : ℕ) * Real.pi + 7 * h by dsimp [h, θ₀]; ring,
        sin_add_even_nat_mul_pi (by decide : Even 4), ← Real.sin_two_mul]; congr 1; ring
    have hden_eq : Real.sin (6 * θ) + Real.sin θ =
        -2 * Real.sin (7 * h / 2) * Real.sin ((5 * δ - 2 * Real.pi) / 2) := by
      rw [show (6 : ℝ) * θ = (4 : ℕ) * Real.pi - γ by dsimp [γ, δ]; ring,
        sin_even_nat_mul_pi_sub (by decide : Even 4), ← Real.sin_pi_sub γ,
        show θ = Real.pi - δ by dsimp [δ]; ring, Real.sin_pi_sub δ,
        show -Real.sin (Real.pi - γ) + Real.sin δ = -(Real.sin (Real.pi - γ) - Real.sin δ) by ring,
        Real.sin_sub_sin, show (Real.pi - γ - δ) / 2 = 7 * h / 2 by dsimp [γ, δ, h, θ₀]; ring,
        show (Real.pi - γ + δ) / 2 = Real.pi / 2 - (5 * δ - 2 * Real.pi) / 2 by dsimp [γ]; ring,
        Real.cos_pi_div_two_sub]; ring
    have hsin_h_pos : 0 < Real.sin (7 * h / 2) := Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos (by norm_num) (sub_pos.mpr hθ.1)) zero_lt_two)
      (by dsimp [h, θ₀, θR] at *; linarith [hθ.2])
    have harg_lo : Real.pi / 24 ≤ (5 * δ - 2 * Real.pi) / 2 := by
      dsimp [δ, θR] at *; linarith [hθ.2]
    have harg_hi : (5 * δ - 2 * Real.pi) / 2 ≤ Real.pi / 2 := by
      dsimp [δ, θ₀] at *; linarith [hθ.1]
    have hsin_d_ge : Real.sin (Real.pi / 24) ≤ Real.sin ((5 * δ - 2 * Real.pi) / 2) := by
      rcases eq_or_lt_of_le harg_lo with heq | hlt
      · rw [heq]
      · exact (Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, harg_hi⟩ hlt).le
    have hsin_d_pos := hsin24_pos.trans_le hsin_d_ge
    have hratio_eq : ucA 6 θ / (1 - ucB 6 θ) =
        -Real.cos (7 * h / 2) / Real.sin ((5 * δ - 2 * Real.pi) / 2) := by
      dsimp [ucA, ucB]
      rw [show 1 - -Real.sin θ / Real.sin (6 * θ) =
          (Real.sin (6 * θ) + Real.sin θ) / Real.sin (6 * θ) by field_simp [hsn.ne]; ring,
        div_div_div_cancel_right₀ hsn.ne, hnum_eq, hden_eq]
      field_simp [hsin_h_pos.ne', hsin_d_pos.ne']
    rw [hratio_eq, neg_div, neg_le_neg_iff]
    exact div_le_div₀ zero_le_one (Real.cos_le_one _) hsin24_pos hsin_d_ge
  have h1mB_θ₀ : 1 - ucB 6 θ₀ = 0 := by
    have hsn₀ : Real.sin (6 * θ₀) ≠ 0 := by simpa using (hsin_neg θ₀ ⟨le_rfl, hθ₀_lt_θR.le⟩).ne
    have h6θ₀ : Real.sin (6 * θ₀) = -Real.sin θ₀ := by
      rw [show (6 : ℝ) * θ₀ = (4 : ℕ) * Real.pi - θ₀ by dsimp [θ₀]; ring,
        sin_even_nat_mul_pi_sub (by decide : Even 4)]
    have hsinθ₀ : Real.sin θ₀ ≠ 0 := fun h0 ↦ hsn₀ (by rw [h6θ₀, h0, neg_zero])
    dsimp [ucB]; rw [h6θ₀]; field_simp [hsinθ₀]; ring
  obtain ⟨θ₂, hθ₂_Ioo, hθ₂_eq⟩ := exists_ucPhi_eq_of_bounds hθ₀_lt_θR le_rfl hα
    hsin_neg h1mB_pos h1mB_θ₀ tau_six_ucPhi_lt_zero hratio_ge
  have hθ₂_Ioc : θ₂ ∈ Set.Ioc θ₀ θR := ⟨hθ₂_Ioo.1, hθ₂_Ioo.2.le⟩
  obtain ⟨a₂, ha₂_pos, hm₂_eq, hm₂_lo, hm₂_hi, haeval₂'⟩ := exists_aStar_of_ucPhi_eq hb K hp0 hα
    (hsin_neg θ₂ ⟨hθ₂_Ioo.1.le, hθ₂_Ioo.2.le⟩).ne (sub_pos.mp (h1mB_pos θ₂ hθ₂_Ioc))
    (hA_neg θ₂ hθ₂_Ioc) hθ₂_eq
  have ha_ne : a₂ ≠ a₃ := by
    intro ha_eq; have hm_eq : mConst a₂ b K pBar 6 = mConst a₃ b K pBar 6 := by rw [ha_eq]
    have hcos₂ := rickerCharpoly_unitCircle_cos_eq haeval₂'
    have hcos₃ := rickerCharpoly_unitCircle_cos_eq haeval₃
    have hA₂_neg : rickerCoeffA (mConst a₂ b K pBar 6) α < 0 := by
      have h1m₂ : 0 < 1 - ucB 6 θ₂ := sub_pos.mpr (by rwa [← hm₂_eq])
      rw [hm₂_eq, rickerCoeffA_apply, show 1 + α + Real.log (1 - ucB 6 θ₂) =
        ucA 6 θ₂ / (1 - ucB 6 θ₂) by dsimp [ucPhi] at hθ₂_eq; linarith,
        mul_div_cancel₀ _ h1m₂.ne']; exact hA_neg θ₂ hθ₂_Ioc
    rw [hm_eq] at hcos₂ hA₂_neg
    have hcos_eq : Real.cos θ₂ = Real.cos θ₃ :=
      mul_left_cancel₀ (by linarith only [hA₂_neg]) (hcos₂.trans hcos₃.symm)
    have hθ_eq := Real.injOn_cos ⟨by dsimp [θ₀] at *; linarith [hθ₂_Ioo.1],
      by dsimp [θR] at *; linarith [hθ₂_Ioo.2]⟩
      ⟨by linarith [hθ₃_mem.1], by linarith [hθ₃_mem.2]⟩ hcos_eq
    have hθ₂_lt : θ₂ < 7 * Real.pi / 12 := hθ₂_Ioo.2
    have hθ₃_gt : 6 * Real.pi / 7 < θ₃ := hθ₃_mem.1
    rw [hθ_eq] at hθ₂_lt; linarith only [hθ₂_lt, hθ₃_gt, hpi]
  exact ⟨a₂, ha₂_pos, a₃, ha₃_pos, ha_ne, hm₂_lo, hm₂_hi, hm₃_lo, hm₃_hi,
    θ₂, hθ₂_Ioo, θ₃, hθ₃_mem, haeval₂', haeval₃⟩

/-- **Counterexample to uniqueness at `τ = 6` (`τ` even, concrete witness)**: for `τ = 6` and
`(b, K, pBar, α) = (1, 1, 1 / 2, 1 / 2)`, there exist two distinct parameters `0 < a₂ < a₃`
satisfying `1 * Real.exp (-1) < aᵢ` (`growthRate aᵢ 1 1 0 > 0`) and `1 - Real.exp (-1 / 2) <
mConst aᵢ 1 1 (1 / 2) 6 < 1`, at both of which `rickerCharpoly 6 (mConst aᵢ 1 1 (1 / 2) 6) (1 / 2)`
admits a non-real unit-circle complex root `Complex.exp (Complex.I * θᵢ)` (`θᵢ ∈ Set.Ioo 0
Real.pi`). -/
theorem periodNS_counterexample_tau_six :
    ∃ a₂ a₃ : ℝ, 0 < a₂ ∧ a₂ < a₃ ∧
      (1 : ℝ) * Real.exp (-1) < a₂ ∧ (1 : ℝ) * Real.exp (-1) < a₃ ∧
      1 - Real.exp (-(1 / 2 : ℝ)) < mConst a₂ 1 1 (1 / 2) 6 ∧
      mConst a₂ 1 1 (1 / 2) 6 < 1 ∧
      1 - Real.exp (-(1 / 2 : ℝ)) < mConst a₃ 1 1 (1 / 2) 6 ∧
      mConst a₃ 1 1 (1 / 2) 6 < 1 ∧
      (∃ θ₂ ∈ Set.Ioo 0 Real.pi,
        Polynomial.aeval (Complex.exp (Complex.I * (θ₂ : ℂ)))
          (rickerCharpoly 6 (mConst a₂ 1 1 (1 / 2) 6) (1 / 2)) = 0) ∧
      (∃ θ₃ ∈ Set.Ioo 0 Real.pi,
        Polynomial.aeval (Complex.exp (Complex.I * (θ₃ : ℂ)))
          (rickerCharpoly 6 (mConst a₃ 1 1 (1 / 2) 6) (1 / 2)) = 0) := by
  have hpi := Real.pi_pos
  obtain ⟨a₂, ha₂_pos, a₃, ha₃_pos, ha_ne, hm₂_lo, hm₂_hi, hm₃_lo, hm₃_hi,
      θ₂, hθ₂, θ₃, hθ₃, haeval₂, haeval₃⟩ :=
    periodNS_nonunique_tau_six (b := 1) (K := 1) (pBar := 1 / 2) (α := 1 / 2)
      zero_lt_one (by norm_num) (by norm_num)
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have hm_gt : ∀ a : ℝ, 1 - Real.exp (-(1 / 2 : ℝ)) < mConst a 1 1 (1 / 2) 6 →
      (1 : ℝ) * Real.exp (-1) < a := fun a hm ↦ by
    have hm13 : 1 / 3 < mConst a 1 1 (1 / 2) 6 := by linarith
    simp only [mConst_apply, growthRate_apply] at hm13; norm_num at hm13
    have h42 : 42 < a := by linarith [Real.exp_pos (-7 : ℝ)]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hθ₂_Ioo : θ₂ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  have hθ₃_Ioo : θ₃ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hθ₃.1], by linarith [hθ₃.2]⟩
  rcases lt_or_gt_of_ne ha_ne with hlt | hgt
  · exact ⟨a₂, a₃, ha₂_pos, hlt, hm_gt a₂ hm₂_lo, hm_gt a₃ hm₃_lo,
      hm₂_lo, hm₂_hi, hm₃_lo, hm₃_hi, ⟨θ₂, hθ₂_Ioo, haeval₂⟩, ⟨θ₃, hθ₃_Ioo, haeval₃⟩⟩
  · exact ⟨a₃, a₂, ha₃_pos, hgt, hm_gt a₃ hm₃_lo, hm_gt a₂ hm₂_lo,
      hm₃_lo, hm₃_hi, hm₂_lo, hm₂_hi, ⟨θ₃, hθ₃_Ioo, haeval₃⟩, ⟨θ₂, hθ₂_Ioo, haeval₂⟩⟩

private noncomputable def rickerCubicJuryFn (α m : ℝ) : ℝ :=
  Real.log (1 - m) + 1 / m + 2 + α

private lemma rickerCubicJuryFn_strictAntiOn (α : ℝ) :
    StrictAntiOn (rickerCubicJuryFn α) (Set.Ioo 0 1) := by
  intro x hx y hy hxy; dsimp [rickerCubicJuryFn]
  have hlog : Real.log (1 - y) < Real.log (1 - x) :=
    Real.log_lt_log (by linarith [hy.2]) (by linarith)
  have hinv : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx.1 hxy
  linarith

private lemma one_half_lt_of_rickerCubicJuryFn_eq_zero {α m : ℝ} (hα : 0 < α)
    (hm_pos : 0 < m) (hm_hi : m < 1) (hfn : rickerCubicJuryFn α m = 0) :
    1 / 2 < m := by
  have hhalf : 0 < rickerCubicJuryFn α (1 / 2) := by
    dsimp [rickerCubicJuryFn]; rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith [Real.log_two_lt_d9]
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith
  · linarith [rickerCubicJuryFn_strictAntiOn α ⟨hm_pos, hm_hi⟩ ⟨by norm_num, by norm_num⟩ hlt]

private lemma rickerCharpoly_two_hasRootsInUnitDisk_iff {α m : ℝ} (hα : 0 < α)
    (hm_lo : 1 - Real.exp (-α) < m) (hm_hi : m < 1) :
    (rickerCharpoly 2 m α).HasRootsInUnitDisk ↔ 0 < rickerCubicJuryFn α m := by
  rw [show rickerCharpoly 2 m α =
      X ^ 3 + C (-rickerCoeffA m α) * X ^ 2 + C (0 : ℝ) * X + C (-m) by
    rw [rickerCharpoly_apply, map_neg, map_neg, C_0, zero_mul, add_zero]; ring,
    Polynomial.hasRootsInUnitDisk_cubic_iff]
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
  have hm_pos : 0 < m := by
    have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  have hlog_lt : Real.log (1 - m) < -α := (Real.log_lt_iff_lt_exp h1m).mpr (by linarith)
  have hc1 : 0 < 1 + -rickerCoeffA m α + 0 + -m := by
    have h1 := rickerCharpoly_eval_one_pos 2 hm_lo hm_hi
    rwa [rickerCharpoly_eval_one, show (m - 1) * (α + Real.log (1 - m)) =
      1 + -rickerCoeffA m α + 0 + -m by rw [rickerCoeffA_apply]; ring] at h1
  have hc2 : -1 + -rickerCoeffA m α + -m < 0 := by
    have h2 := periodD_even_eval_neg_one_neg (by decide : Even 2) hα hm_lo hm_hi
    rwa [rickerCharpoly_eval_neg_one_even (by decide : Even 2),
      show (m - 1) * (1 + α + Real.log (1 - m)) - (1 + m) =
        -1 + -rickerCoeffA m α + -m by rw [rickerCoeffA_apply]; ring] at h2
  have hc3 : |-m| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  simp only [sub_zero, hc1, hc2, hc3, true_and, neg_mul_neg, neg_sq]
  have h1m2 : 1 - m ^ 2 = (1 - m) * (1 + m) := by ring
  constructor
  · intro habs
    have hneg : -(m * rickerCoeffA m α) < 1 - m ^ 2 := lt_of_le_of_lt (neg_le_abs _) habs
    rw [rickerCoeffA_apply, h1m2] at hneg
    have hrew : (1 + 1 / m) * (m * (1 - m)) = (1 - m) * (1 + m) := by
      field_simp [hm_pos.ne']; ring
    have hdiv : -(1 + α + Real.log (1 - m)) < 1 + 1 / m :=
      lt_of_mul_lt_mul_right (by linarith) (mul_pos hm_pos h1m).le
    dsimp [rickerCubicJuryFn]; linarith
  · intro hfn
    by_cases hsign : 0 ≤ 1 + α + Real.log (1 - m)
    · have hA_nn : 0 ≤ rickerCoeffA m α := by rw [rickerCoeffA_apply]; exact mul_nonneg h1m.le hsign
      have hA_lt : rickerCoeffA m α < 1 - m := by rw [rickerCoeffA_apply]; nlinarith
      have hmA_lt := mul_lt_mul_of_pos_left hA_lt hm_pos
      rw [abs_of_nonneg (mul_nonneg hm_pos.le hA_nn)]; nlinarith
    · push Not at hsign
      have hA_neg : rickerCoeffA m α < 0 := by
        rw [rickerCoeffA_apply]; exact mul_neg_of_pos_of_neg h1m hsign
      rw [abs_of_neg (mul_neg_of_pos_of_neg hm_pos hA_neg), rickerCoeffA_apply, h1m2]
      have hdiv : -(1 + α + Real.log (1 - m)) < 1 + 1 / m := by
        dsimp [rickerCubicJuryFn] at hfn; linarith
      have hmul := mul_lt_mul_of_pos_right hdiv (mul_pos hm_pos h1m)
      have hrew : (1 + 1 / m) * (m * (1 - m)) = (1 - m) * (1 + m) := by
        field_simp [hm_pos.ne']; ring
      linarith

private lemma rickerCharpoly_two_factor_roots {α m : ℝ} (hα : 0 < α)
    (hm_pos : 0 < m) (hm_hi : m < 1) (hfn : rickerCubicJuryFn α m = 0) :
    let θ := Real.arccos (-1 / (2 * m))
    1 / 2 < m ∧ θ ∈ Set.Ioo (Real.pi / 2) Real.pi ∧
      rickerCharpoly 2 m α = (X - C m) * (X ^ 2 + C (1 / m) * X + 1) ∧
      Polynomial.aeval (Complex.exp (Complex.I * (θ : ℂ))) (rickerCharpoly 2 m α) = 0 ∧
      Polynomial.aeval (Complex.exp (-Complex.I * (θ : ℂ))) (rickerCharpoly 2 m α) = 0 ∧
      ¬ (Matrix.delayRowCompanionMatrix
          fun i : Fin 3 ↦ rickerStepLinear 2 m α (Pi.single i 1)).IsSchurStable := by
  intro θ
  have hm_half := one_half_lt_of_rickerCubicJuryFn_eq_zero hα hm_pos hm_hi hfn
  have harg_gt : -1 < -1 / (2 * m) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have harg_neg : -1 / (2 * m) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hθ_mem : θ ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨by
    dsimp [θ]; rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ harg_neg,
    Real.arccos_lt_pi.mpr harg_gt⟩
  have hcosθ : Real.cos θ = -1 / (2 * m) := Real.cos_arccos harg_gt.le (by linarith)
  have hA_eq : rickerCoeffA m α = m - 1 / m := by
    rw [rickerCoeffA_apply, show 1 + α + Real.log (1 - m) = -(1 + 1 / m) by
      dsimp [rickerCubicJuryFn] at hfn; linarith]; field_simp [hm_pos.ne']; ring
  have hfac : rickerCharpoly 2 m α = (X - C m) * (X ^ 2 + C (1 / m) * X + 1) := by
    rw [rickerCharpoly_apply, hA_eq]
    have hmul : C (1 / m) * C m = 1 := by rw [← map_mul, one_div_mul_cancel hm_pos.ne', map_one]
    calc X ^ (2 + 1) - C (m - 1 / m) * X ^ 2 - C m
        = X ^ 3 - C m * X ^ 2 + C (1 / m) * X ^ 2 - C (1 / m) * C m * X + X - C m := by
            rw [map_sub, hmul, one_mul]; ring
      _ = (X - C m) * (X ^ 2 + C (1 / m) * X + 1) := by ring
  have hroot_quad : ∀ ε : ℝ, ε ^ 2 = 1 →
      Polynomial.aeval (Complex.exp (Complex.I * ((ε * θ : ℝ) : ℂ)))
        (X ^ 2 + C (1 / m) * X + 1) = 0 := by
    intro ε hε
    simp only [map_add, map_mul, map_pow, map_one, aeval_X, aeval_C, Complex.coe_algebraMap]
    rw [show Complex.exp (Complex.I * ((ε * θ : ℝ) : ℂ)) =
      (Real.cos (ε * θ) : ℂ) + (Real.sin (ε * θ) : ℂ) * Complex.I by
      rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl]
    have hcos_e : Real.cos (ε * θ) = Real.cos θ := by
      rcases sq_eq_one_iff.mp hε with rfl | rfl <;> simp
    have h0re : 2 * Real.cos (ε * θ) ^ 2 + 1 / m * Real.cos (ε * θ) = 0 := by
      rw [hcos_e, hcosθ]; field_simp [hm_pos.ne']; ring
    have h0im : 2 * Real.cos (ε * θ) + 1 / m = 0 := by
      rw [hcos_e, hcosθ]; field_simp [hm_pos.ne']; ring
    have hsc : 1 - (Real.cos (ε * θ) ^ 2 + Real.sin (ε * θ) ^ 2) = 0 := by
      linarith [Real.cos_sq_add_sin_sq (ε * θ)]
    apply Complex.ext
    · simp only [Complex.zero_re, Complex.add_re, Complex.one_re, pow_two, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
        Complex.add_im, Complex.mul_im, mul_one]; linear_combination h0re + hsc
    · simp only [Complex.zero_im, Complex.add_im, Complex.one_im, pow_two, Complex.mul_im,
        Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, Complex.I_re, mul_one, mul_zero,
        Complex.add_re, Complex.mul_re]; linear_combination Real.sin (ε * θ) * h0im
  have hroot_pos : Polynomial.aeval (Complex.exp (Complex.I * (θ : ℂ)))
      (rickerCharpoly 2 m α) = 0 := by
    rw [hfac, map_mul]; exact mul_eq_zero_of_right _ (by simpa using hroot_quad 1 (by norm_num))
  have hroot_neg : Polynomial.aeval (Complex.exp (-Complex.I * (θ : ℂ)))
      (rickerCharpoly 2 m α) = 0 := by
    rw [hfac, map_mul]; refine mul_eq_zero_of_right _ ?_
    simpa [show Complex.I * (((-1 : ℝ) * θ : ℝ) : ℂ) = -Complex.I * (θ : ℂ) by
      push_cast; ring] using hroot_quad (-1) (by norm_num)
  have hnot_stab : ¬ (Matrix.delayRowCompanionMatrix
      fun i : Fin 3 ↦ rickerStepLinear 2 m α (Pi.single i 1)).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
      delayRowCompanionMatrix_rickerStepLinear_charpoly, Polynomial.hasRootsInUnitDisk_iff]
    intro hdisk; have hlt := hdisk _ hroot_pos; rw [norm_exp_I_mul] at hlt; exact lt_irrefl 1 hlt
  exact ⟨hm_half, hθ_mem, hfac, hroot_pos, hroot_neg, hnot_stab⟩

private lemma rickerCharpoly_two_unit_circle_iff_juryFn_zero {α m : ℝ} (hα : 0 < α)
    (hm_lo : 1 - Real.exp (-α) < m) (hm_hi : m < 1) :
    (∃ z : ℂ, ‖z‖ = 1 ∧ Polynomial.aeval z (rickerCharpoly 2 m α) = 0) ↔
      rickerCubicJuryFn α m = 0 := by
  have hm_pos : 0 < m := by
    have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
  constructor
  · rintro ⟨z, hz_norm, hz_root⟩
    by_cases him : z.im = 0
    · have hre_sq : z.re ^ 2 = 1 := by
        have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz_norm]; norm_num
        rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hn; exact hn
      rcases sq_eq_one_iff.mp hre_sq with h1 | h1
      · have hz1 : z = 1 := Complex.ext h1 him; subst hz1
        have hpos := rickerCharpoly_eval_one_pos 2 hm_lo hm_hi
        rw [rickerCharpoly_eval_one] at hpos
        rw [rickerCharpoly_apply, rickerCoeffA_apply] at hz_root
        simp only [one_pow, map_sub, map_pow, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap,
          mul_one] at hz_root; norm_cast at hz_root; linarith
      · have hz1 : z = -1 := Complex.ext (by simpa using h1) (by simpa using him); subst hz1
        have hneg := periodD_even_eval_neg_one_neg (by decide : Even 2) hα hm_lo hm_hi
        rw [rickerCharpoly_eval_neg_one_even (by decide : Even 2)] at hneg
        rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, rickerCharpoly_apply,
          rickerCoeffA_apply] at hz_root
        simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap] at hz_root
        norm_cast at hz_root; norm_num at hz_root; linarith
    · set c := z.re; set s := z.im
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz_norm]; norm_num
        simpa [Complex.normSq_apply, c, s, sq] using hn
      have hz2 : z ^ 2 = ((2 * c : ℝ) : ℂ) * z - 1 := by
        rw [← Complex.re_add_im z]; apply Complex.ext
        · simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.sub_re,
            Complex.one_re, Complex.add_im, Complex.mul_im, mul_one, zero_add]; linarith [hcs]
        · simp only [pow_two, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
            Complex.mul_re, mul_one, zero_add, Complex.sub_im, Complex.one_im]; ring
      have hlin : ((4 * c ^ 2 - 1 - 2 * rickerCoeffA m α * c : ℝ) : ℂ) * z +
          ((-2 * c + rickerCoeffA m α - m : ℝ) : ℂ) = 0 := by
        rw [rickerCharpoly_apply] at hz_root
        simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap] at hz_root
        have hz3 : z ^ 3 = ((4 * c ^ 2 - 1 : ℝ) : ℂ) * z - ((2 * c : ℝ) : ℂ) := by
          calc z ^ 3 = z * z ^ 2 := by ring
            _ = z * (((2 * c : ℝ) : ℂ) * z - 1) := by rw [hz2]
            _ = ((2 * c : ℝ) : ℂ) * (z ^ 2) - z := by ring
            _ = ((2 * c : ℝ) : ℂ) * (((2 * c : ℝ) : ℂ) * z - 1) - z := by rw [hz2]
            _ = ((4 * c ^ 2 - 1 : ℝ) : ℂ) * z - ((2 * c : ℝ) : ℂ) := by push_cast; ring
        rw [hz3, hz2] at hz_root; push_cast at hz_root ⊢; linear_combination hz_root
      have him0 : 4 * c ^ 2 - 1 - 2 * rickerCoeffA m α * c = 0 := by
        have h := congrArg Complex.im hlin
        simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right him
      have hre0 : -2 * c + rickerCoeffA m α - m = 0 := by
        have h := congrArg Complex.re hlin
        simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] at h
        rw [him0, zero_mul, zero_add] at h; exact h
      have hmA : -m * rickerCoeffA m α = 1 - m ^ 2 := by
        have hsq : (2 * c) * (2 * c - rickerCoeffA m α) - 1 = 0 := by linarith [him0]
        rw [show 2 * c = rickerCoeffA m α - m by linarith] at hsq; linarith
      rw [rickerCoeffA_apply] at hmA
      have hdiv : -(1 + α + Real.log (1 - m)) = 1 + 1 / m := by
        have hrew : (1 + 1 / m) * (m * (1 - m)) = 1 - m ^ 2 := by field_simp [hm_pos.ne']; ring
        exact mul_right_cancel₀ (mul_pos hm_pos h1m).ne' (by linarith)
      dsimp [rickerCubicJuryFn]; linarith
  · intro hfn
    exact ⟨Complex.exp (Complex.I * ((Real.arccos (-1 / (2 * m)) : ℝ) : ℂ)),
      norm_exp_I_mul _, (rickerCharpoly_two_factor_roots hα hm_pos hm_hi hfn).2.2.2.1⟩

/-- **Sharp stability-transition and uniqueness theorem for `τ = 2`**: for all positive
`b, pBar, α, β > 0` and `K : ℝ`, there exists a unique `aStar > 0` with
`mStar := mConst aStar b K pBar 2 ∈ (1 - Real.exp (-α), 1)` where the cubic Jury determinant
vanishes (`Real.log (1 - mStar) + 1 / mStar + 2 + α = 0`, forcing `1 / 2 < mStar < 1`). Across the
positive-equilibrium window `1 - Real.exp (-α) < mConst a b K pBar 2 < 1`:
1. If `a < aStar`, the Jacobian at `rickerConstEquil` is Schur stable and `rickerConstEquil` is
   discrete-time locally asymptotically stable.
2. At `a = aStar`, `rickerCharpoly 2 mStar α` factors as `(X - C mStar) * (X ^ 2 + C (1 / mStar)
   * X + 1)`, has non-real unit-circle conjugate roots `Complex.exp (± Complex.I * θStar)` for
   `θStar = Real.arccos (-1 / (2 * mStar)) ∈ Set.Ioo (Real.pi / 2) Real.pi`, and the Jacobian is
   not Schur stable.
3. If `aStar < a`, `rickerCharpoly 2 (mConst a b K pBar 2) α` has a complex root `μ` with
   `1 < ‖μ‖`, and `rickerConstEquil` is not discrete-time Lyapunov stable.
4. `aStar` is the unique value in the positive-equilibrium window at which `rickerCharpoly 2
   (mConst a b K pBar 2) α` has any unit-circle complex root. -/
theorem periodNS_unique_tau_two {b K pBar α β : ℝ}
    (hb : 0 < b) (hp0 : 0 < pBar) (hα : 0 < α) (hβ : 0 < β) :
    ∃! aStar : ℝ, 0 < aStar ∧
      1 - Real.exp (-α) < mConst aStar b K pBar 2 ∧ mConst aStar b K pBar 2 < 1 ∧
      (∃ z : ℂ, ‖z‖ = 1 ∧
        Polynomial.aeval z (rickerCharpoly 2 (mConst aStar b K pBar 2) α) = 0) ∧
      ((∀ a : ℝ, 1 - Real.exp (-α) < mConst a b K pBar 2 → a < aStar →
          let J := Matrix.delayRowCompanionMatrix
            fun i : Fin 3 ↦ rickerStepLinear 2 (mConst a b K pBar 2) α (Pi.single i 1)
          J.IsSchurStable ∧
            Dynamics.IsDiscreteLocallyAsymptoticallyStable
              (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 2))
              (fun _ ↦ rickerConstEquil a b K pBar α β 2)) ∧
        (let mStar := mConst aStar b K pBar 2
         let θStar := Real.arccos (-1 / (2 * mStar))
         1 / 2 < mStar ∧ θStar ∈ Set.Ioo (Real.pi / 2) Real.pi ∧
           rickerCharpoly 2 mStar α =
             (X - C mStar) * (X ^ 2 + C (1 / mStar) * X + 1) ∧
           Polynomial.aeval (Complex.exp (Complex.I * (θStar : ℂ)))
             (rickerCharpoly 2 mStar α) = 0 ∧
           Polynomial.aeval (Complex.exp (-Complex.I * (θStar : ℂ)))
             (rickerCharpoly 2 mStar α) = 0 ∧
           ¬ (Matrix.delayRowCompanionMatrix
               fun i : Fin 3 ↦ rickerStepLinear 2 mStar α (Pi.single i 1)).IsSchurStable) ∧
        (∀ a : ℝ, aStar < a → mConst a b K pBar 2 < 1 →
          (∃ μ : ℂ, 1 < ‖μ‖ ∧
            Polynomial.aeval μ (rickerCharpoly 2 (mConst a b K pBar 2) α) = 0) ∧
          ¬ Dynamics.IsDiscreteLyapunovStable
              (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 2))
              (fun _ ↦ rickerConstEquil a b K pBar α β 2))) := by
  have hanti := rickerCubicJuryFn_strictAntiOn α
  set mL : ℝ := 1 - Real.exp (-α)
  have hmL_pos : 0 < mL := by
    have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith); dsimp [mL]; linarith
  have hmL_lt : mL < 1 := by dsimp [mL]; linarith [Real.exp_pos (-α)]
  have hfn_mL : 0 < rickerCubicJuryFn α mL := by
    dsimp [rickerCubicJuryFn, mL]
    rw [show 1 - (1 - Real.exp (-α)) = Real.exp (-α) by ring, Real.log_exp]
    linarith [show (0 : ℝ) < 1 / (1 - Real.exp (-α)) by positivity]
  set mR : ℝ := 1 - Real.exp (-(1 / mL + 3 + α))
  have hmL_lt_mR : mL < mR := by
    dsimp [mL, mR]; have h1 : 1 / mL > 1 := one_lt_one_div hmL_pos hmL_lt
    linarith [Real.exp_lt_exp.mpr (by linarith : -(1 / mL + 3 + α) < -α)]
  have hmR_lt : mR < 1 := by dsimp [mR]; linarith [Real.exp_pos (-(1 / mL + 3 + α))]
  have hfn_mR : rickerCubicJuryFn α mR < 0 := by
    dsimp [rickerCubicJuryFn]
    rw [show 1 - mR = Real.exp (-(1 / mL + 3 + α)) by dsimp [mR]; ring, Real.log_exp]
    linarith [one_div_lt_one_div_of_lt hmL_pos hmL_lt_mR]
  have hcont : ContinuousOn (rickerCubicJuryFn α) (Set.Icc mL mR) :=
    (((continuousOn_const.sub continuousOn_id).log fun m hm ↦ by dsimp; linarith [hm.2, hmR_lt]).add
      (continuousOn_const.div continuousOn_id fun m hm ↦ by dsimp; linarith [hm.1, hmL_pos])).add
        continuousOn_const |>.add continuousOn_const
  obtain ⟨mStar, hmStar_mem, hmStar_zero⟩ :=
    intermediate_value_Icc' hmL_lt_mR.le hcont ⟨hfn_mR.le, hfn_mL.le⟩
  have hmStar_lo : mL < mStar :=
    lt_of_le_of_ne hmStar_mem.1 fun heq ↦ by rw [← heq] at hmStar_zero; linarith
  have hmStar_lt : mStar < 1 := hmStar_mem.2.trans_lt hmR_lt
  have hmStar_pos : 0 < mStar := hmL_pos.trans hmStar_lo
  set aStar := mStar / pBar ^ (2 + 1) + b * Real.exp (-K * ((2 : ℕ) + 1 : ℝ))
  have hmStar_eq : mConst aStar b K pBar 2 = mStar := by
    have hpow : pBar ^ (2 + 1) ≠ 0 := (pow_pos hp0 (2 + 1)).ne'
    simp only [mConst_apply, growthRate_apply, aStar]; field_simp [hpow]; ring
  have hm_lt_iff : ∀ a : ℝ, mConst a b K pBar 2 < mStar ↔ a < aStar := fun a ↦ by
    have hpow := pow_pos hp0 (2 + 1)
    rw [← hmStar_eq]; simp only [mConst_apply, growthRate_apply]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  refine ⟨aStar, ?_, ?_⟩
  · refine ⟨by dsimp [aStar]; positivity, by rwa [hmStar_eq], by rwa [hmStar_eq], ?_, ?_, ?_, ?_⟩
    · rw [hmStar_eq]
      exact (rickerCharpoly_two_unit_circle_iff_juryFn_zero hα hmStar_lo hmStar_lt).mpr hmStar_zero
    · intro a hm_lo ha_lt J
      have hm_hi : mConst a b K pBar 2 < 1 := ((hm_lt_iff a).mpr ha_lt).trans hmStar_lt
      have hfn_pos : 0 < rickerCubicJuryFn α (mConst a b K pBar 2) := by
        rw [← hmStar_zero]
        exact hanti ⟨hmL_pos.trans hm_lo, hm_hi⟩ ⟨hmStar_pos, hmStar_lt⟩ ((hm_lt_iff a).mpr ha_lt)
      have hdisk := (rickerCharpoly_two_hasRootsInUnitDisk_iff hα hm_lo hm_hi).mpr hfn_pos
      have hJ_stab : J.IsSchurStable := by
        rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk]
        dsimp [J]; rwa [delayRowCompanionMatrix_rickerStepLinear_charpoly]
      exact ⟨hJ_stab, Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
        ((Dynamics.delayStateMap_const_eq_iff _ _).mpr
          (rickerConstStep_eq_rickerConstEquil a b K pBar α hβ 2 hm_hi))
        (hasFDerivAt_delayStateMap_rickerConstStep a b K pBar α hβ 2 hm_hi) hJ_stab⟩
    · dsimp only; rw [hmStar_eq]
      exact rickerCharpoly_two_factor_roots hα hmStar_pos hmStar_lt hmStar_zero
    · intro a ha_gt hm_hi
      have hm_gt : mStar < mConst a b K pBar 2 := by
        have hpow := pow_pos hp0 (2 + 1)
        rw [← hmStar_eq]; simp only [mConst_apply, growthRate_apply]; nlinarith
      have hm_lo : mL < mConst a b K pBar 2 := hmStar_lo.trans hm_gt
      have hfn_neg : rickerCubicJuryFn α (mConst a b K pBar 2) < 0 := by
        rw [← hmStar_zero]; exact hanti ⟨hmStar_pos, hmStar_lt⟩ ⟨hmL_pos.trans hm_lo, hm_hi⟩ hm_gt
      have hnot_disk : ¬ (rickerCharpoly 2 (mConst a b K pBar 2) α).HasRootsInUnitDisk := by
        rw [rickerCharpoly_two_hasRootsInUnitDisk_iff hα hm_lo hm_hi]; linarith
      rw [Polynomial.hasRootsInUnitDisk_iff] at hnot_disk; push Not at hnot_disk
      obtain ⟨μ, hμ_root, hμ_ge⟩ := hnot_disk
      have hμ_ne_one : ‖μ‖ ≠ 1 := fun heq ↦ by
        have hz := (rickerCharpoly_two_unit_circle_iff_juryFn_zero hα hm_lo hm_hi).mp
          ⟨μ, heq, hμ_root⟩; linarith
      have hμ_gt : 1 < ‖μ‖ := lt_of_le_of_ne hμ_ge hμ_ne_one.symm
      have hchar : X ^ (2 + 1) - ∑ i : Fin (2 + 1),
          C (rickerStepLinear 2 (mConst a b K pBar 2) α (Pi.single i 1)) * X ^ i.1 =
          rickerCharpoly 2 (mConst a b K pBar 2) α := by
        rw [← Matrix.delayRowCompanionMatrix_charpoly,
          delayRowCompanionMatrix_rickerStepLinear_charpoly]
      exact ⟨⟨μ, hμ_gt, hμ_root⟩,
        Dynamics.not_isDiscreteLyapunovStable_delayStateMap_of_charpoly_root_norm_gt_one
          (rickerConstStep_eq_rickerConstEquil a b K pBar α hβ 2 hm_hi)
          (hasFDerivAt_rickerConstStep a b K pBar α hβ 2 hm_hi) ⟨μ, by rwa [hchar], hμ_gt⟩⟩
  · rintro a ⟨_, hm_lo, hm_hi, hunit, _⟩
    have hzero := (rickerCharpoly_two_unit_circle_iff_juryFn_zero hα hm_lo hm_hi).mp hunit
    have hm_eq : mConst a b K pBar 2 = mStar := by
      rcases lt_trichotomy (mConst a b K pBar 2) mStar with hlt | heq | hgt
      · linarith [hanti ⟨hmL_pos.trans hm_lo, hm_hi⟩ ⟨hmStar_pos, hmStar_lt⟩ hlt]
      · exact heq
      · linarith [hanti ⟨hmStar_pos, hmStar_lt⟩ ⟨hmL_pos.trans hm_lo, hm_hi⟩ hgt]
    rw [← hmStar_eq] at hm_eq; simp only [mConst_apply, growthRate_apply] at hm_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (a - aStar) * pBar ^ (2 + 1) = 0)).resolve_right (pow_pos hp0 (2 + 1)).ne')

end NeimarkSacker

end Papers.arxiv_2507_18765
