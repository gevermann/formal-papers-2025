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
public import Papers.arxiv_2507_18765.RickerBifurcations
public import Papers.arxiv_2507_18765.BHConstant
public import PaperLib.Dynamics.DifferenceEquation.SpectralInstability
public import PaperLib.Analysis.Complex.UnitDiskStability

import Papers.arxiv_2507_18765.GeneralModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ricker-Constant Delay Population Model: Threshold Dynamics, Monotonicity, and Errata

This module formalizes the threshold dynamics, remark inequalities, local stability of the positive
equilibrium, and delay-dependent monotonicity analysis for the Ricker-Constant discrete delay
population model (`\eqref{EqT1R}`) from Greyson-Gaito, Streipert, and Wolkowicz, *Adding a
fecundity-survival trade-off to a discrete population model with maturation delay*
(`arXiv:2507.18765v2`, Section 3.2 and Appendix H), together with disproofs and sharp repairs of two
source claims (`Erratum 5` and `Erratum 6`), proved under standard Lean axioms.

## Main declarations

- Equilibrium trichotomy, extinction, and critical delay:
  `Papers.«arxiv-2507.18765».rickerConst_zero_gas_of_lt`,
  `Papers.«arxiv-2507.18765».rickerConst_posEquil_and_zero_unstable`,
  `Papers.«arxiv-2507.18765».rickerConst_equil_trichotomy`,
  `Papers.«arxiv-2507.18765».rickerConst_eventually_subthreshold`.
- Equivalence inequalities for the positive-equilibrium stability window:
  `Papers.«arxiv-2507.18765».rickerConst_mConst_window_iff_a`,
  `Papers.«arxiv-2507.18765».rickerConst_mConst_window_iff_pBar_pow`.
- Positive equilibrium local stability, Clark-condition sharpness, odd-delay instability, and
  `Erratum 5` counterexamples (`\label{thm:GASNstar}`):
  `Papers.«arxiv-2507.18765».rickerConst_beta_mul_equil_lt_two_iff`,
  `Papers.«arxiv-2507.18765».rickerConst_posEquil_las_of_lt`,
  `Papers.«arxiv-2507.18765».rickerGasNstar_counterexample_tau_zero`,
  `Papers.«arxiv-2507.18765».rickerGasNstar_counterexample_tau_two`,
  `Papers.«arxiv-2507.18765».rickerConst_clark_sum_ge_one_of_ge`,
  `Papers.«arxiv-2507.18765».rickerConst_posEquil_unstable_of_odd_gt`.
- Delay-profile monotonicity (`rickerTauR`), `Erratum 6` counterexample, and sharp threshold repair:
  `Papers.«arxiv-2507.18765».rickerTauR`,
  `Papers.«arxiv-2507.18765».hasDerivAt_mConstReal_factor`,
  `Papers.«arxiv-2507.18765».mConstReal_strictMonoOn_rickerTauR`,
  `Papers.«arxiv-2507.18765».mConstReal_strictAntiOn_rickerTauR`,
  `Papers.«arxiv-2507.18765».rickerTauThreshold_counterexample`,
  `Papers.«arxiv-2507.18765».rickerTauThreshold_subcritical_gas`,
  `Papers.«arxiv-2507.18765».rickerTauThreshold_repaired`.

## Source correspondence

Corresponds to `arXiv:2507.18765v2`, Section 3.2 and Appendix H:
- Corollary `\ref{cor:N0GASR}`: `rickerConst_zero_gas_of_lt`,
  `rickerConst_posEquil_and_zero_unstable`, `rickerConst_equil_trichotomy`.
- Unlabelled extinction-delay corollary: `rickerConst_eventually_subthreshold`.
- Remark on equivalent parameter intervals: `rickerConst_mConst_window_iff_a`,
  `rickerConst_mConst_window_iff_pBar_pow`.
- Theorem `\ref{thm:GASNstar}` and Appendix `\ref{A:GASNstarR}` (disproof and sharp repair):
  `rickerConst_posEquil_las_of_lt`, `rickerGasNstar_counterexample_tau_zero`,
  `rickerGasNstar_counterexample_tau_two`, `rickerConst_clark_sum_ge_one_of_ge`,
  `rickerConst_posEquil_unstable_of_odd_gt`.
- Derivative sign of $m(\tau)$ and unlabelled $\tau_r$-threshold theorem (disproof and sharp
  repair): `rickerTauR`, `hasDerivAt_mConstReal_factor`, `mConstReal_strictMonoOn_rickerTauR`,
  `mConstReal_strictAntiOn_rickerTauR`, `rickerTauThreshold_counterexample`,
  `rickerTauThreshold_subcritical_gas`, `rickerTauThreshold_repaired`.

See `README.md#formalization-notes` for the documented discrepancies and sharp repairs of
`\ref{thm:GASNstar}` (disproved at $\tau = 0$ and $\tau = 2$) and the unlabelled $\tau_r$-threshold
theorem (`rickerTauThreshold_counterexample`, `rickerTauThreshold_repaired`).
-/

@[expose] public section

open Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2507_18765

/-! ### 1. Equilibrium Trichotomy and Critical Extinction Delay (`cor:N0GASR`) -/

section ExtinctionAndTrichotomy

/-- When `mConst a b K pBar τ ≤ 1 - Real.exp (-α)` (`0 < β`), `0` is the unique nonnegative
diagonal fixed point of `rickerConstStep a b K pBar α β τ`. -/
theorem rickerConstStep_diag_eq_zero_iff_of_le {a b K pBar α β : ℝ} (hβ : 0 < β)
    (τ : ℕ) (hle : mConst a b K pBar τ ≤ 1 - Real.exp (-α)) {x : ℝ} (hx : 0 ≤ x) :
    rickerConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔ x = 0 := by
  have hm_lt : mConst a b K pBar τ < 1 := by linarith [Real.exp_pos (-α)]
  rw [rickerConstStep_diag_eq_iff a b K pBar α hβ τ hm_lt x]
  constructor
  · rintro (rfl | rfl)
    · rfl
    · have hnp : rickerConstEquil a b K pBar α β τ ≤ 0 := by
        by_contra! hpos
        have hgt := (rickerConstEquil_pos_iff a b K pBar α hβ τ hm_lt).mp hpos
        linarith
      exact le_antisymm hnp hx
  · intro hx0
    exact Or.inl hx0

/-- Below the persistence threshold (`0 ≤ mConst a b K pBar τ < 1 - Real.exp (-α)` with
`0 < α, 0 < β`), `0` is the unique nonnegative equilibrium of `rickerConstStep`, is
unconditionally discrete-time locally asymptotically stable, and is globally asymptotically stable
on `nonnegOrthant τ`. -/
theorem rickerConst_zero_gas_of_lt {a b K pBar α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (τ : ℕ) (hm_nn : 0 ≤ mConst a b K pBar τ)
    (hm_lt : mConst a b K pBar τ < 1 - Real.exp (-α)) :
    (∀ x : ℝ, 0 ≤ x → (rickerConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔ x = 0)) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) 0 ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0 := by
  have hsurv : IsMatureSurvival (rickerSurv α β) := isMatureSurvival_rickerSurv hα hβ
  have hp0 : rickerSurv α β 0 < 1 - mConst a b K pBar τ := by
    rw [rickerSurv_zero]
    linarith
  refine ⟨fun x hx ↦ rickerConstStep_diag_eq_zero_iff_of_le hβ τ hm_lt.le hx, ?_, ?_⟩
  · exact constDelay_zero_las_of_lt hsurv (continuousAt_rickerSurv_zero α β) hm_nn hp0 τ
  · exact constDelay_zero_gas_of_lt hsurv hm_nn hp0 τ

/-- Above the persistence threshold (`1 - Real.exp (-α) < mConst a b K pBar τ < 1` with
`0 < α, 0 < β`), `rickerConstEquil a b K pBar α β τ > 0` is the unique positive equilibrium of
`rickerConstStep`, and `0` is Lyapunov unstable relative to `nonnegOrthant τ` (and unconditionally).
-/
theorem rickerConst_posEquil_and_zero_unstable {a b K pBar α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (τ : ℕ) (hm_lo : 1 - Real.exp (-α) < mConst a b K pBar τ)
    (hm_hi : mConst a b K pBar τ < 1) :
    (0 < rickerConstEquil a b K pBar α β τ ∧
      ∃! xstar : ℝ, 0 < xstar ∧
        rickerConstStep a b K pBar α β τ (fun _ ↦ xstar) = xstar) ∧
      ¬ Dynamics.IsDiscreteLyapunovStableIn
          (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0 ∧
      ¬ Dynamics.IsDiscreteLyapunovStable
          (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) 0 := by
  have hsurv : IsMatureSurvival (rickerSurv α β) := isMatureSurvival_rickerSurv hα hβ
  have hp0 : 1 - mConst a b K pBar τ < rickerSurv α β 0 := by
    rw [rickerSurv_zero]
    linarith
  have heq_pos : 0 < rickerConstEquil a b K pBar α β τ :=
    (rickerConstEquil_pos_iff a b K pBar α hβ τ hm_hi).mpr hm_lo
  have huniq : ∃! xstar : ℝ, 0 < xstar ∧
      rickerConstStep a b K pBar α β τ (fun _ ↦ xstar) = xstar := by
    refine ⟨rickerConstEquil a b K pBar α β τ,
      ⟨heq_pos, rickerConstStep_eq_rickerConstEquil a b K pBar α hβ τ hm_hi⟩, ?_⟩
    rintro x ⟨hx_pos, hx_fix⟩
    rcases (rickerConstStep_diag_eq_iff a b K pBar α hβ τ hm_hi x).mp hx_fix with rfl | hEq
    · exact absurd rfl hx_pos.ne'
    · exact hEq
  exact ⟨⟨heq_pos, huniq⟩,
    constDelay_zero_unstable_of_gt hsurv hp0 τ,
    constDelay_zero_not_lyapunovStable_of_gt hsurv hp0 τ⟩

/-- **Equilibrium and extinction trichotomy**: for the Ricker-Constant model with
`0 < α`, `0 < β`, `0 ≤ m(τ)`, and `m(τ) < 1`:
1. If `1 - Real.exp (-α) < m(τ)`, then `rickerConstEquil ... > 0` is the unique positive
   equilibrium and `0` is not Lyapunov stable relative to `nonnegOrthant τ`.
2. If `m(τ) < 1 - Real.exp (-α)`, then `0` is the unique nonnegative equilibrium, unconditionally
   locally asymptotically stable, and globally asymptotically stable on `nonnegOrthant τ`. -/
theorem rickerConst_equil_trichotomy {a b K pBar α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (τ : ℕ)
    (hm_nn : 0 ≤ mConst a b K pBar τ) (hm_lt : mConst a b K pBar τ < 1) :
    (1 - Real.exp (-α) < mConst a b K pBar τ →
      (0 < rickerConstEquil a b K pBar α β τ ∧
        ∃! xstar : ℝ, 0 < xstar ∧
          rickerConstStep a b K pBar α β τ (fun _ ↦ xstar) = xstar) ∧
        ¬ Dynamics.IsDiscreteLyapunovStableIn
            (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0) ∧
    (mConst a b K pBar τ < 1 - Real.exp (-α) →
      (∀ x : ℝ, 0 ≤ x → (rickerConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔ x = 0)) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) 0 ∧
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0) :=
  ⟨fun hgt ↦
    let h := rickerConst_posEquil_and_zero_unstable hα hβ τ hgt hm_lt
    ⟨h.1, h.2.1⟩,
   fun hlt ↦ rickerConst_zero_gas_of_lt hα hβ τ hm_nn hlt⟩

/-- **Critical extinction delay corollary**: under `0 < b`, `0 < K`, `b * Real.exp (-K) < a`,
`0 < pBar < 1`, `0 < α`, and `0 < β`, there exists `τc : ℕ` such that for all `τ ≥ τc`,
`0 < mConst a b K pBar τ < 1 - Real.exp (-α)` and `0` is globally asymptotically stable on
`nonnegOrthant τ`. -/
theorem rickerConst_eventually_subthreshold {a b K pBar α β : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) (hp0 : 0 < pBar) (hp1 : pBar < 1) (hα : 0 < α) (hβ : 0 < β) :
    ∃ τc : ℕ, ∀ τ ≥ τc,
      0 < mConst a b K pBar τ ∧
      mConst a b K pBar τ < 1 - Real.exp (-α) ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0 := by
  have hsurv : IsMatureSurvival (rickerSurv α β) := isMatureSurvival_rickerSurv hα hβ
  have hp_lt : rickerSurv α β 0 < 1 := by
    rw [rickerSurv_zero, Real.exp_lt_one_iff]
    linarith
  obtain ⟨τc, hτc⟩ := constDelay_zero_gas_eventually_of_p_zero_lt_one hsurv hp_lt hb hK hab hp0 hp1
  let ε : ℝ := 1 - Real.exp (-α)
  have hε_pos : 0 < ε := by
    have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [ε]
    linarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_mConstReal_atTop a b hK hp0 hp1).eventually (Iio_mem_nhds hε_pos))
  refine ⟨max τc (Nat.ceil (max R 0)), fun τ hτ ↦ ?_⟩
  have h1 := hτc τ ((le_max_left _ _).trans hτ)
  have hR_le : R ≤ (τ : ℝ) :=
    (le_max_left R 0).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hτ)))
  have hm_lt : mConst a b K pBar τ < 1 - Real.exp (-α) := by
    rw [mConst_eq_mConstReal a b K hp0 τ]
    exact hR τ hR_le
  exact ⟨h1.1, hm_lt, h1.2.2⟩

end ExtinctionAndTrichotomy

/-! ### 2. Equivalent Parameter-Window Inequalities (Remark) -/

section RemarkInequalities

/-- Lower-threshold equivalence for `a`: `1 - Real.exp (-α) < mConst a b K pBar τ` iff
`(1 - Real.exp (-α)) / pBar ^ (τ + 1) + b * Real.exp (-K * (τ + 1)) < a` (when `0 < pBar`). -/
theorem rickerConst_mConst_gt_iff_a {b K pBar α : ℝ} (hp : 0 < pBar) (τ : ℕ) (a : ℝ) :
    1 - Real.exp (-α) < mConst a b K pBar τ ↔
      (1 - Real.exp (-α)) / pBar ^ (τ + 1) + b * Real.exp (-K * (τ + 1)) < a := by
  have hpow : 0 < pBar ^ (τ + 1) := pow_pos hp (τ + 1)
  rw [mConst_apply, growthRate_apply, div_add' _ _ _ hpow.ne', div_lt_iff₀ hpow]
  constructor <;> intro h <;> linarith

/-- Upper-threshold equivalence for `a`: `mConst a b K pBar τ < 1 - Real.exp (-α - 2)` iff
`a < (1 - Real.exp (-α - 2)) / pBar ^ (τ + 1) + b * Real.exp (-K * (τ + 1))` (when `0 < pBar`).
-/
theorem rickerConst_mConst_lt_iff_a {b K pBar α : ℝ} (hp : 0 < pBar) (τ : ℕ) (a : ℝ) :
    mConst a b K pBar τ < 1 - Real.exp (-α - 2) ↔
      a < (1 - Real.exp (-α - 2)) / pBar ^ (τ + 1) + b * Real.exp (-K * (τ + 1)) := by
  have hpow : 0 < pBar ^ (τ + 1) := pow_pos hp (τ + 1)
  rw [mConst_apply, growthRate_apply, div_add' _ _ _ hpow.ne', lt_div_iff₀ hpow]
  constructor <;> intro h <;> linarith

/-- Equivalence between the Ricker-Constant stability window
`1 - Real.exp (-α) < mConst a b K pBar τ < 1 - Real.exp (-α - 2)` and the corresponding open
interval for the egg-production potential `a`. -/
theorem rickerConst_mConst_window_iff_a {b K pBar α : ℝ} (hp : 0 < pBar) (τ : ℕ) (a : ℝ) :
    (1 - Real.exp (-α) < mConst a b K pBar τ ∧ mConst a b K pBar τ < 1 - Real.exp (-α - 2)) ↔
      ((1 - Real.exp (-α)) / pBar ^ (τ + 1) + b * Real.exp (-K * (τ + 1)) < a ∧
        a < (1 - Real.exp (-α - 2)) / pBar ^ (τ + 1) + b * Real.exp (-K * (τ + 1))) :=
  and_congr (rickerConst_mConst_gt_iff_a hp τ a) (rickerConst_mConst_lt_iff_a hp τ a)

/-- Equivalence between the Ricker-Constant stability window
`1 - Real.exp (-α) < mConst a b K pBar τ < 1 - Real.exp (-α - 2)` and the corresponding open
interval for `pBar ^ (τ + 1)` when `0 < growthRate a b K τ`. -/
theorem rickerConst_mConst_window_iff_pBar_pow {a b K pBar α : ℝ} {τ : ℕ}
    (hg : 0 < growthRate a b K τ) :
    (1 - Real.exp (-α) < mConst a b K pBar τ ∧ mConst a b K pBar τ < 1 - Real.exp (-α - 2)) ↔
      ((1 - Real.exp (-α)) / growthRate a b K τ < pBar ^ (τ + 1) ∧
        pBar ^ (τ + 1) < (1 - Real.exp (-α - 2)) / growthRate a b K τ) := by
  simp only [mConst_apply, div_lt_iff₀ hg, lt_div_iff₀ hg, mul_comm (growthRate a b K τ)]

end RemarkInequalities

/-! ### 3. Local Stability of Positive Equilibrium, `Erratum 5`, and Sharp Repairs -/

section PositiveEquilStabilityAndErratum5

/-- Under `0 < β` and `mConst a b K pBar τ < 1`, the Clark stability condition
`β * rickerConstEquil a b K pBar α β τ < 2` is equivalent to
`mConst a b K pBar τ < 1 - Real.exp (-α - 2)`. -/
theorem rickerConst_beta_mul_equil_lt_two_iff {a b K pBar α β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm_lt : mConst a b K pBar τ < 1) :
    β * rickerConstEquil a b K pBar α β τ < 2 ↔
      mConst a b K pBar τ < 1 - Real.exp (-α - 2) := by
  have h1m : 0 < 1 - mConst a b K pBar τ := sub_pos.mpr hm_lt
  rw [rickerConstEquil_apply, mul_div_cancel₀ _ hβ.ne']
  have hlog : -α - 2 < Real.log (1 - mConst a b K pBar τ) ↔
      Real.exp (-α - 2) < 1 - mConst a b K pBar τ := Real.lt_log_iff_exp_lt h1m
  constructor <;> intro h
  · have := hlog.mp (by linarith)
    linarith
  · have := hlog.mpr (by linarith)
    linarith

/-- Under `0 < β` and `mConst a b K pBar τ < 1`, `2 < β * rickerConstEquil a b K pBar α β τ` is
equivalent to `1 - Real.exp (-α - 2) < mConst a b K pBar τ`. -/
theorem rickerConst_beta_mul_equil_gt_two_iff {a b K pBar α β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm_lt : mConst a b K pBar τ < 1) :
    2 < β * rickerConstEquil a b K pBar α β τ ↔
      1 - Real.exp (-α - 2) < mConst a b K pBar τ := by
  have h1m : 0 < 1 - mConst a b K pBar τ := sub_pos.mpr hm_lt
  rw [rickerConstEquil_apply, mul_div_cancel₀ _ hβ.ne']
  have hlog : Real.log (1 - mConst a b K pBar τ) < -α - 2 ↔
      1 - mConst a b K pBar τ < Real.exp (-α - 2) := Real.log_lt_iff_lt_exp h1m
  constructor <;> intro h
  · have := hlog.mp (by linarith)
    linarith
  · have := hlog.mpr (by linarith)
    linarith

/-- Under `0 < β` and `mConst a b K pBar τ < 1`, `2 ≤ β * rickerConstEquil a b K pBar α β τ` is
equivalent to `1 - Real.exp (-α - 2) ≤ mConst a b K pBar τ`. -/
theorem rickerConst_beta_mul_equil_ge_two_iff {a b K pBar α β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm_lt : mConst a b K pBar τ < 1) :
    2 ≤ β * rickerConstEquil a b K pBar α β τ ↔
      1 - Real.exp (-α - 2) ≤ mConst a b K pBar τ := by
  rw [← not_lt, ← not_lt, rickerConst_beta_mul_equil_lt_two_iff hβ τ hm_lt]

/-- Exact Clark $\ell^1$ sum equality for positive delays `0 < τ`:
`∑ i : Fin (τ + 1), |rickerStepLinear τ m α (Pi.single i 1)| = |rickerCoeffA m α| + |m|`. -/
theorem rickerStepLinear_sum_abs_eq_of_pos {τ : ℕ} (hτ : 0 < τ) (m α : ℝ) :
    ∑ i : Fin (τ + 1), |rickerStepLinear τ m α (Pi.single i 1)| =
      |rickerCoeffA m α| + |m| := by
  have hne : (0 : Fin (τ + 1)) ≠ Fin.last τ := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  let S₁ : Finset (Fin (τ + 1)) := Finset.univ.erase 0
  let S₂ : Finset (Fin (τ + 1)) := S₁.erase (Fin.last τ)
  have h0_mem : (0 : Fin (τ + 1)) ∈ (Finset.univ : Finset (Fin (τ + 1))) := Finset.mem_univ 0
  have hlast_mem : Fin.last τ ∈ S₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hmid : ∑ i ∈ S₂, |rickerStepLinear τ m α (Pi.single i 1)| = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_last : i ≠ Fin.last τ := (Finset.mem_erase.mp hi).1
    have hi_zero : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ hi_zero (Fin.ext h0)
    have hiτ : i.1 < τ := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
      fun hτeq ↦ hi_last (Fin.ext hτeq)
    rw [rickerStepLinear_single_mid m α hi0 hiτ, abs_zero]
  rw [← Finset.add_sum_erase Finset.univ _ h0_mem,
    ← Finset.add_sum_erase S₁ _ hlast_mem, hmid, add_zero,
    rickerStepLinear_single_zero_of_pos hτ m α,
    rickerStepLinear_single_last_of_pos hτ m α, add_comm]

/-- Uniform Clark $\ell^1$ sum bound for all delays `τ : ℕ` (including `τ = 0`):
`∑ i : Fin (τ + 1), |rickerStepLinear τ m α (Pi.single i 1)| ≤ |rickerCoeffA m α| + |m|`. -/
theorem rickerStepLinear_sum_abs_le (τ : ℕ) (m α : ℝ) :
    ∑ i : Fin (τ + 1), |rickerStepLinear τ m α (Pi.single i 1)| ≤
      |rickerCoeffA m α| + |m| := by
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · rw [Fin.sum_univ_one, rickerStepLinear_zero_delay]
    exact abs_add_le _ _
  · exact (rickerStepLinear_sum_abs_eq_of_pos hτ m α).le

private lemma abs_coeffA_add_abs_eq_sub_of_le {m α : ℝ} (hm_nn : 0 ≤ m)
    (hm_lo : 1 - Real.exp (-α) < m) (hm_hi : m < 1)
    (hle : -α - Real.log (1 - m) ≤ 1) :
    |rickerCoeffA m α| + |m| = 1 - (1 - m) * (-α - Real.log (1 - m)) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
  have hlog : Real.log (1 - m) < -α := (Real.log_lt_iff_lt_exp h1m).mpr (by linarith)
  have hfac_nn : 0 ≤ 1 + α + Real.log (1 - m) := by linarith
  have hA_nn : 0 ≤ rickerCoeffA m α := by
    rw [rickerCoeffA_apply]
    exact mul_nonneg h1m.le hfac_nn
  rw [abs_of_nonneg hA_nn, abs_of_nonneg hm_nn, rickerCoeffA_apply]
  ring

private lemma abs_coeffA_add_abs_eq_add_of_gt {m α : ℝ} (hm_nn : 0 ≤ m)
    (hm_hi : m < 1) (hgt : 1 < -α - Real.log (1 - m)) :
    |rickerCoeffA m α| + |m| = 1 + (1 - m) * (-α - Real.log (1 - m) - 2) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
  have hfac_neg : 1 + α + Real.log (1 - m) < 0 := by linarith
  have hA_neg : rickerCoeffA m α < 0 := by
    rw [rickerCoeffA_apply]
    exact mul_neg_of_pos_of_neg h1m hfac_neg
  rw [abs_of_neg hA_neg, abs_of_nonneg hm_nn, rickerCoeffA_apply]
  ring

/-- Inside the positive-equilibrium window `1 - Real.exp (-α) < m < 1` with `0 ≤ m`,
`|rickerCoeffA m α| + |m| < 1` holds iff `m < 1 - Real.exp (-α - 2)`. -/
theorem rickerConst_abs_coeffA_add_abs_lt_one_iff {m α : ℝ} (hm_nn : 0 ≤ m)
    (hm_lo : 1 - Real.exp (-α) < m) (hm_hi : m < 1) :
    |rickerCoeffA m α| + |m| < 1 ↔ m < 1 - Real.exp (-α - 2) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
  have hlog : Real.log (1 - m) < -α := (Real.log_lt_iff_lt_exp h1m).mpr (by linarith)
  let u : ℝ := -α - Real.log (1 - m)
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hthresh : u < 2 ↔ m < 1 - Real.exp (-α - 2) := by
    have hexp : -α - 2 < Real.log (1 - m) ↔ Real.exp (-α - 2) < 1 - m :=
      Real.lt_log_iff_exp_lt h1m
    dsimp [u]
    constructor <;> intro h
    · have := hexp.mp (by linarith)
      linarith
    · have := hexp.mpr (by linarith)
      linarith
  rw [← hthresh]
  rcases le_or_gt u 1 with hu_le | hu_gt
  · rw [abs_coeffA_add_abs_eq_sub_of_le hm_nn hm_lo hm_hi hu_le]
    have hprod : 0 < (1 - m) * u := mul_pos h1m hu_pos
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  · rw [abs_coeffA_add_abs_eq_add_of_gt hm_nn hm_hi hu_gt]
    constructor <;> intro h
    · nlinarith
    · nlinarith

/-- Inside the positive-equilibrium window `1 - Real.exp (-α) < m < 1` with `0 ≤ m`, Clark's
$\ell^1$ sum satisfies `1 ≤ |rickerCoeffA m α| + |m|` iff `1 - Real.exp (-α - 2) ≤ m`. -/
theorem rickerConst_abs_coeffA_add_abs_ge_one_iff {m α : ℝ} (hm_nn : 0 ≤ m)
    (hm_lo : 1 - Real.exp (-α) < m) (hm_hi : m < 1) :
    1 ≤ |rickerCoeffA m α| + |m| ↔ 1 - Real.exp (-α - 2) ≤ m := by
  rw [← not_lt, ← not_lt, rickerConst_abs_coeffA_add_abs_lt_one_iff hm_nn hm_lo hm_hi]

/-- Inside the positive-equilibrium window `1 - Real.exp (-α) < m < 1` with `0 ≤ m`, Clark's
$\ell^1$ sum satisfies `1 < |rickerCoeffA m α| + |m|` iff `1 - Real.exp (-α - 2) < m`. -/
theorem rickerConst_abs_coeffA_add_abs_gt_one_iff {m α : ℝ} (hm_nn : 0 ≤ m)
    (hm_lo : 1 - Real.exp (-α) < m) (hm_hi : m < 1) :
    1 < |rickerCoeffA m α| + |m| ↔ 1 - Real.exp (-α - 2) < m := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm_hi
  have hlog : Real.log (1 - m) < -α := (Real.log_lt_iff_lt_exp h1m).mpr (by linarith)
  let u : ℝ := -α - Real.log (1 - m)
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hthresh : 2 < u ↔ 1 - Real.exp (-α - 2) < m := by
    have hexp : Real.log (1 - m) < -α - 2 ↔ 1 - m < Real.exp (-α - 2) :=
      Real.log_lt_iff_lt_exp h1m
    dsimp [u]
    constructor <;> intro h
    · have := hexp.mp (by linarith)
      linarith
    · have := hexp.mpr (by linarith)
      linarith
  rw [← hthresh]
  rcases le_or_gt u 1 with hu_le | hu_gt
  · rw [abs_coeffA_add_abs_eq_sub_of_le hm_nn hm_lo hm_hi hu_le]
    have hprod : 0 < (1 - m) * u := mul_pos h1m hu_pos
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [abs_coeffA_add_abs_eq_add_of_gt hm_nn hm_hi hu_gt]
    constructor <;> intro h
    · nlinarith
    · nlinarith

/-- **Local asymptotic stability of the positive equilibrium for all delays `τ : ℕ`**: when
`0 < α`, `0 < β`, and `1 - Real.exp (-α) < mConst a b K pBar τ < 1 - Real.exp (-α - 2)`,
`rickerConstEquil a b K pBar α β τ > 0` is discrete-time locally asymptotically stable under
`Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)`. -/
theorem rickerConst_posEquil_las_of_lt {a b K pBar α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (τ : ℕ) (hm_lo : 1 - Real.exp (-α) < mConst a b K pBar τ)
    (hm_hi : mConst a b K pBar τ < 1 - Real.exp (-α - 2)) :
    0 < rickerConstEquil a b K pBar α β τ ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ))
        (fun _ ↦ rickerConstEquil a b K pBar α β τ) := by
  have hexp_pos : 0 < Real.exp (-α - 2) := Real.exp_pos _
  have hm_lt_one : mConst a b K pBar τ < 1 := by linarith
  have hexp_alpha : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm_nn : 0 ≤ mConst a b K pBar τ := by linarith
  have heq_pos : 0 < rickerConstEquil a b K pBar α β τ :=
    (rickerConstEquil_pos_iff a b K pBar α hβ τ hm_lt_one).mpr hm_lo
  have hsum_lt : ∑ i : Fin (τ + 1),
      |rickerStepLinear τ (mConst a b K pBar τ) α (Pi.single i 1)| < 1 :=
    (rickerStepLinear_sum_abs_le τ (mConst a b K pBar τ) α).trans_lt
      ((rickerConst_abs_coeffA_add_abs_lt_one_iff hm_nn hm_lo hm_lt_one).mpr hm_hi)
  refine ⟨heq_pos, Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStateMap_of_sum_abs_lt_one
    (rickerConstStep_eq_rickerConstEquil a b K pBar α hβ τ hm_lt_one)
    (hasFDerivAt_rickerConstStep a b K pBar α hβ τ hm_lt_one) hsum_lt⟩

/-- **Even-delay supercritical stability counterexample at `τ = 0`**: the concrete parameter tuple
`(a, b, K, pBar, α, β, τ) = (1, 1 / 100, 1, 99 / 100, 1, 1, 0)` satisfies all standing model
assumptions, `1 - Real.exp (-α - 2) < m(0) < 1`, and `2 < β * N^*_+(0)`, yet the positive
equilibrium is discrete-time locally asymptotically stable. -/
theorem rickerGasNstar_counterexample_tau_zero :
    let a : ℝ := 1
    let b : ℝ := 1 / 100
    let K : ℝ := 1
    let pBar : ℝ := 99 / 100
    let α : ℝ := 1
    let β : ℝ := 1
    0 < a ∧ 0 < b ∧ 0 < K ∧ b * Real.exp (-K) < a ∧ 0 < pBar ∧ pBar < 1 ∧ 0 < α ∧ 0 < β ∧
      1 - Real.exp (-α) < mConst a b K pBar 0 ∧
      1 - Real.exp (-α - 2) < mConst a b K pBar 0 ∧
      mConst a b K pBar 0 < 1 ∧
      0 < rickerConstEquil a b K pBar α β 0 ∧
      2 < β * rickerConstEquil a b K pBar α β 0 ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 0))
        (fun _ ↦ rickerConstEquil a b K pBar α β 0) := by
  intro a b K pBar α β
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_neg1_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hexp_neg1_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_neg3_gt : (1 / 27 : ℝ) < Real.exp (-1 - 2) := by
    have h3 : Real.exp 3 < 27 := by
      have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hpow]
      have h0 := (Real.exp_pos (1 : ℝ)).le
      have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith
      nlinarith
    rw [show (-1 - 2 : ℝ) = -(3 : ℝ) by norm_num, Real.exp_neg, ← one_div,
      lt_div_iff₀ (Real.exp_pos 3)]
    linarith
  have hm_lt1 : mConst a b K pBar 0 < 1 := by
    simp only [mConst_apply, growthRate_apply, a, b, K, pBar]
    norm_num
    nlinarith
  have hm_gt : 1 - Real.exp (-α - 2) < mConst a b K pBar 0 := by
    simp only [mConst_apply, growthRate_apply, a, b, K, pBar, α]
    norm_num
    nlinarith
  have hm_lo : 1 - Real.exp (-α) < mConst a b K pBar 0 := by
    have hexp_ord : Real.exp (-α - 2) < Real.exp (-α) :=
      Real.exp_lt_exp.mpr (by dsimp [α]; linarith)
    linarith
  have hab : b * Real.exp (-K) < a := by
    dsimp [a, b, K]
    nlinarith
  have heq_pos : 0 < rickerConstEquil a b K pBar α β 0 :=
    (rickerConstEquil_pos_iff a b K pBar α (by norm_num) 0 hm_lt1).mpr hm_lo
  have hgt2 : 2 < β * rickerConstEquil a b K pBar α β 0 :=
    (rickerConst_beta_mul_equil_gt_two_iff (by norm_num) 0 hm_lt1).mpr hm_gt
  have hlas := (periodNS_counterexample_tau_zero (a := a) (b := b) (K := K) (pBar := pBar)
    (α := α) (β := β) zero_lt_one zero_lt_one hm_lo hm_lt1).2.2.1
  exact ⟨by norm_num, by norm_num, by norm_num, hab, by norm_num, by norm_num, by norm_num,
    by norm_num, hm_lo, hm_gt, hm_lt1, heq_pos, hgt2, hlas⟩

/-- **Even-delay supercritical stability counterexample at `τ = 2`**: the concrete parameter tuple
`(α, β, K, b, pBar, τ) = (1, 1, 1, 1 / 100, 99 / 100, 2)` with
`a = (24 / 25) / (99 / 100) ^ 3 + (1 / 100) * Real.exp (-3)` satisfies all standing assumptions,
`m(2) = 24 / 25 ∈ (1 - Real.exp (-3), 1)`, and `2 < β * N^*_+(2)`, yet the `3 × 3` companion
matrix is Schur stable and the positive equilibrium is discrete-time locally asymptotically stable.
-/
theorem rickerGasNstar_counterexample_tau_two :
    let α : ℝ := 1
    let β : ℝ := 1
    let K : ℝ := 1
    let b : ℝ := 1 / 100
    let pBar : ℝ := 99 / 100
    let a : ℝ := (24 / 25) / pBar ^ 3 + b * Real.exp (-3)
    0 < a ∧ 0 < b ∧ 0 < K ∧ b * Real.exp (-K) < a ∧ 0 < pBar ∧ pBar < 1 ∧ 0 < α ∧ 0 < β ∧
      mConst a b K pBar 2 = 24 / 25 ∧
      1 - Real.exp (-α) < mConst a b K pBar 2 ∧
      1 - Real.exp (-α - 2) < mConst a b K pBar 2 ∧
      mConst a b K pBar 2 < 1 ∧
      0 < rickerConstEquil a b K pBar α β 2 ∧
      2 < β * rickerConstEquil a b K pBar α β 2 ∧
      (Matrix.delayRowCompanionMatrix
        fun i : Fin 3 ↦ rickerStepLinear 2 (mConst a b K pBar 2) α (Pi.single i 1)).IsSchurStable ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 2))
        (fun _ ↦ rickerConstEquil a b K pBar α β 2) := by
  intro α β K b pBar a
  have hexp3_lt25 : Real.exp 3 < 25 := by
    have h1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have h0 := (Real.exp_pos (1 : ℝ)).le
    have hsq : Real.exp 1 ^ 2 < (272 / 100 : ℝ) ^ 2 := by nlinarith
    have hcub : Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 := by nlinarith
    linarith [show (272 / 100 : ℝ) ^ 3 < 25 by norm_num]
  have hexp_neg3_gt : (1 / 25 : ℝ) < Real.exp (-1 - 2) := by
    rw [show (-1 - 2 : ℝ) = -(3 : ℝ) by norm_num, Real.exp_neg, ← one_div,
      lt_div_iff₀ (Real.exp_pos 3)]
    linarith
  have hm_eq : mConst a b K pBar 2 = 24 / 25 := by
    simp only [mConst_apply, growthRate_apply, a, b, K, pBar]
    norm_num
  have hab : b * Real.exp (-K) < a := by
    have hexp_lt1 : Real.exp (-K) < 1 := Real.exp_lt_one_iff.mpr (by dsimp [K]; norm_num)
    have h1 : b * Real.exp (-K) < 1 / 100 := by dsimp [b]; nlinarith
    have h2 : (24 / 25 : ℝ) < (24 / 25) / pBar ^ 3 := by
      dsimp [pBar]
      norm_num
    have h3 : 0 < b * Real.exp (-3) := mul_pos (by norm_num) (Real.exp_pos _)
    dsimp [a]
    linarith
  have ha_pos : 0 < a := (mul_pos (by norm_num) (Real.exp_pos (-K))).trans hab
  have hm_gt : 1 - Real.exp (-α - 2) < mConst a b K pBar 2 := by
    rw [hm_eq]
    dsimp [α]
    linarith
  have hm_lt1 : mConst a b K pBar 2 < 1 := by rw [hm_eq]; norm_num
  have hm_lo : 1 - Real.exp (-α) < mConst a b K pBar 2 := by
    have hexp_ord : Real.exp (-α - 2) < Real.exp (-α) :=
      Real.exp_lt_exp.mpr (by dsimp [α]; linarith)
    linarith
  have heq_pos : 0 < rickerConstEquil a b K pBar α β 2 :=
    (rickerConstEquil_pos_iff a b K pBar α (by norm_num) 2 hm_lt1).mpr hm_lo
  have hgt2 : 2 < β * rickerConstEquil a b K pBar α β 2 :=
    (rickerConst_beta_mul_equil_gt_two_iff (by norm_num) 2 hm_lt1).mpr hm_gt
  have hlog25_gt2 : 2 < Real.log 25 := by
    have hexp2 : Real.exp 2 < 25 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hpow : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hpow]
      nlinarith [Real.exp_pos (1 : ℝ)]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  have hlog25_lt : Real.log 25 < 5 * Real.log 2 := by
    have h1 : Real.log 25 < Real.log (2 ^ 5) := Real.log_lt_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h1
  have h5log2_lt : 5 * Real.log 2 < 35 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog_eq : Real.log (1 - (24 / 25 : ℝ)) = -Real.log 25 := by
    rw [show (1 - 24 / 25 : ℝ) = (25 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hA_eq : rickerCoeffA (24 / 25) 1 = (1 / 25) * (2 - Real.log 25) := by
    rw [rickerCoeffA_apply, hlog_eq]
    ring
  have hA_neg : rickerCoeffA (24 / 25) 1 < 0 := by
    rw [hA_eq]
    nlinarith
  have hpoly_disk : (rickerCharpoly 2 (mConst a b K pBar 2) α).HasRootsInUnitDisk := by
    rw [hm_eq]
    change (rickerCharpoly 2 (24 / 25) 1).HasRootsInUnitDisk
    have hrew : rickerCharpoly 2 (24 / 25) 1 =
        X ^ 3 + C (-rickerCoeffA (24 / 25) 1) * X ^ 2 + C (0 : ℝ) * X + C (-(24 / 25 : ℝ)) := by
      rw [rickerCharpoly_apply, map_neg, map_neg, C_0, zero_mul, add_zero]
      ring
    rw [hrew, Polynomial.hasRootsInUnitDisk_cubic_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hA_eq]; linarith
    · rw [hA_eq]; linarith
    · norm_num
    · have hprod_neg : -(24 / 25 : ℝ) * -rickerCoeffA (24 / 25) 1 - 0 < 0 := by nlinarith
      rw [abs_of_neg hprod_neg, hA_eq]
      linarith
  have hJ_stab :
      (Matrix.delayRowCompanionMatrix
        fun i : Fin 3 ↦
          rickerStepLinear 2 (mConst a b K pBar 2) α (Pi.single i 1)).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
      delayRowCompanionMatrix_rickerStepLinear_charpoly]
    exact hpoly_disk
  have hlas := Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    ((Dynamics.delayStateMap_const_eq_iff _ _).mpr
      (rickerConstStep_eq_rickerConstEquil a b K pBar α zero_lt_one 2 hm_lt1))
    (hasFDerivAt_delayStateMap_rickerConstStep a b K pBar α zero_lt_one 2 hm_lt1) hJ_stab
  exact ⟨ha_pos, by norm_num, by norm_num, hab, by norm_num, by norm_num, by norm_num,
    by norm_num, hm_eq, hm_lo, hm_gt, hm_lt1, heq_pos, hgt2, hJ_stab, hlas⟩

/-- **Clark-condition sharpness criterion**: when `0 < α` and
`1 - Real.exp (-α - 2) ≤ mConst a b K pBar τ < 1`, Clark's $\ell^1$ sum fails to be `< 1`
(and is strictly `> 1` when `1 - Real.exp (-α - 2) < mConst a b K pBar τ`), matching the exact
sum of `rickerStepLinear` basis norms for all `0 < τ`. -/
theorem rickerConst_clark_sum_ge_one_of_ge {a b K pBar α : ℝ} (hα : 0 < α) (τ : ℕ)
    (hm_lo : 1 - Real.exp (-α - 2) ≤ mConst a b K pBar τ) (hm_hi : mConst a b K pBar τ < 1) :
    1 ≤ |rickerCoeffA (mConst a b K pBar τ) α| + |mConst a b K pBar τ| ∧
      (1 - Real.exp (-α - 2) < mConst a b K pBar τ →
        1 < |rickerCoeffA (mConst a b K pBar τ) α| + |mConst a b K pBar τ|) ∧
      (0 < τ →
        1 ≤ ∑ i : Fin (τ + 1), |rickerStepLinear τ (mConst a b K pBar τ) α (Pi.single i 1)|) := by
  have hexp_ord : Real.exp (-α - 2) < Real.exp (-α) := Real.exp_lt_exp.mpr (by linarith)
  have hm_pers : 1 - Real.exp (-α) < mConst a b K pBar τ := by linarith
  have hexp_alpha : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm_nn : 0 ≤ mConst a b K pBar τ := by linarith
  have hge := (rickerConst_abs_coeffA_add_abs_ge_one_iff hm_nn hm_pers hm_hi).mpr hm_lo
  refine ⟨hge, fun hgt ↦ (rickerConst_abs_coeffA_add_abs_gt_one_iff hm_nn hm_pers hm_hi).mpr hgt,
    fun hτ ↦ ?_⟩
  rwa [rickerStepLinear_sum_abs_eq_of_pos hτ]

/-- **Odd-delay supercritical instability**: when `τ` is odd, `0 < β`, and
`1 - Real.exp (-α - 2) < mConst a b K pBar τ < 1`, `rickerConstEquil a b K pBar α β τ` is
not discrete-time Lyapunov stable under `Dynamics.delayStateMap (rickerConstStep ...)`. -/
theorem rickerConst_posEquil_unstable_of_odd_gt {τ : ℕ} (hτ : Odd τ) {a b K pBar α β : ℝ}
    (hβ : 0 < β) (hm_lo : 1 - Real.exp (-α - 2) < mConst a b K pBar τ)
    (hm_hi : mConst a b K pBar τ < 1) :
    ¬ Dynamics.IsDiscreteLyapunovStable
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ))
        (fun _ ↦ rickerConstEquil a b K pBar α β τ) :=
  periodD_odd_supercritical_not_lyapunovStable hτ hβ
    (by rwa [show (-2 - α : ℝ) = -α - 2 by ring]) hm_hi

/-- **Sharp `τ = 2` stability-transition corollary**: for `τ = 2`
and positive `b, pBar, α, β > 0`, there is a unique critical `aStar > 0` inside the
positive-equilibrium window below which `rickerConstEquil` is locally asymptotically stable and
above which `rickerConstEquil` is not Lyapunov stable. -/
theorem rickerConst_tau_two_threshold {b K pBar α β : ℝ} (hb : 0 < b) (hp0 : 0 < pBar)
    (hα : 0 < α) (hβ : 0 < β) :
    ∃! aStar : ℝ, 0 < aStar ∧
      1 - Real.exp (-α) < mConst aStar b K pBar 2 ∧ mConst aStar b K pBar 2 < 1 ∧
      (∃ z : ℂ, ‖z‖ = 1 ∧
        Polynomial.aeval z (rickerCharpoly 2 (mConst aStar b K pBar 2) α) = 0) ∧
      ((∀ a : ℝ, 1 - Real.exp (-α) < mConst a b K pBar 2 → a < aStar →
          Dynamics.IsDiscreteLocallyAsymptoticallyStable
            (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 2))
            (fun _ ↦ rickerConstEquil a b K pBar α β 2)) ∧
        (∀ a : ℝ, aStar < a → mConst a b K pBar 2 < 1 →
          ¬ Dynamics.IsDiscreteLyapunovStable
            (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 2))
            (fun _ ↦ rickerConstEquil a b K pBar α β 2))) := by
  obtain ⟨aStar, haStar_spec, _⟩ := periodNS_unique_tau_two (K := K) hb hp0 hα hβ
  refine ⟨aStar, ⟨haStar_spec.1, haStar_spec.2.1, haStar_spec.2.2.1, haStar_spec.2.2.2.1,
    fun a hm ha ↦ (haStar_spec.2.2.2.2.1 a hm ha).2,
    fun a ha hm ↦ (haStar_spec.2.2.2.2.2.2 a ha hm).2⟩, ?_⟩
  rintro a ⟨_, hm_lo, hm_hi, _, ha_las, ha_unst⟩
  have hm_mono : ∀ {x y : ℝ}, x < y → mConst x b K pBar 2 < mConst y b K pBar 2 := by
    intro x y hxy
    have hpow : 0 < pBar ^ (2 + 1) := pow_pos hp0 3
    simp only [mConst_apply, growthRate_apply]
    nlinarith
  let mid : ℝ := (a + aStar) / 2
  rcases lt_trichotomy a aStar with hlt | heq | hgt
  · have hmid_lo : 1 - Real.exp (-α) < mConst mid b K pBar 2 :=
      hm_lo.trans (hm_mono (by dsimp [mid]; linarith))
    have hmid_hi : mConst mid b K pBar 2 < 1 :=
      (hm_mono (by dsimp [mid]; linarith)).trans haStar_spec.2.2.1
    have hlas := (haStar_spec.2.2.2.2.1 mid hmid_lo (by dsimp [mid]; linarith)).2
    have hunst := ha_unst mid (by dsimp [mid]; linarith) hmid_hi
    exact absurd hlas.isDiscreteLyapunovStable hunst
  · exact heq
  · have hmid_lo : 1 - Real.exp (-α) < mConst mid b K pBar 2 :=
      haStar_spec.2.1.trans (hm_mono (by dsimp [mid]; linarith))
    have hmid_hi : mConst mid b K pBar 2 < 1 :=
      (hm_mono (by dsimp [mid]; linarith)).trans hm_hi
    have hlas := ha_las mid hmid_lo (by dsimp [mid]; linarith)
    have hunst := (haStar_spec.2.2.2.2.2.2 mid (by dsimp [mid]; linarith) hmid_hi).2
    exact absurd hlas.isDiscreteLyapunovStable hunst

end PositiveEquilStabilityAndErratum5

/-! ### 4. Delay-Profile Monotonicity (`rickerTauR`), `Erratum 6`, and Sharp Threshold Repairs -/

section MonotonicityAndErratum6

/-- Critical delay maximizing `mConstReal a b K pBar`:
$\tau_r = \frac{1}{K}\ln\left(\frac{b(P + K)}{aP}\right) - 1$, where $P = -\ln(\overline{p})$. -/
noncomputable def rickerTauR (a b K pBar : ℝ) : ℝ :=
  (1 / K) * Real.log ((b * (-Real.log pBar + K)) / (a * (-Real.log pBar))) - 1

/-- Definitional characterization of `rickerTauR`. -/
theorem rickerTauR_def (a b K pBar : ℝ) :
    rickerTauR a b K pBar =
      (1 / K) * Real.log ((b * (-Real.log pBar + K)) / (a * (-Real.log pBar))) - 1 := rfl

/-- Pointwise evaluation formula for `rickerTauR`. -/
@[simp, grind =]
theorem rickerTauR_apply (a b K pBar : ℝ) :
    rickerTauR a b K pBar =
      (1 / K) * Real.log ((b * (-Real.log pBar + K)) / (a * (-Real.log pBar))) - 1 := rfl

/-- Factored derivative of `mConstReal a b K pBar` with respect to real delay `τ` when
`0 < pBar`. -/
theorem hasDerivAt_mConstReal_factor {a b K pBar : ℝ} (hp0 : 0 < pBar) (τ : ℝ) :
    HasDerivAt (mConstReal a b K pBar)
      (pBar ^ (τ + 1) * Real.exp (-K * (τ + 1)) *
        (b * (-Real.log pBar + K) - a * (-Real.log pBar) * Real.exp (K * (τ + 1)))) τ :=
  (hasDerivAt_mConstReal a b K hp0 τ).congr_deriv (mConstRealDeriv_eq_factor a b K pBar τ)

/-- Sign characterization of `deriv (mConstReal a b K pBar) τ` relative to `rickerTauR`:
positive for `τ < rickerTauR`, zero at `τ = rickerTauR`, and negative for `τ > rickerTauR`. -/
theorem deriv_mConstReal_sign {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) (τ : ℝ) :
    (τ < rickerTauR a b K pBar → 0 < deriv (mConstReal a b K pBar) τ) ∧
      (τ = rickerTauR a b K pBar → deriv (mConstReal a b K pBar) τ = 0) ∧
      (rickerTauR a b K pBar < τ → deriv (mConstReal a b K pBar) τ < 0) := by
  have hP_pos : 0 < -Real.log pBar := neg_pos.mpr (Real.log_neg hp0 hp1)
  have hnum_pos : 0 < b * (-Real.log pBar + K) := mul_pos hb (add_pos hP_pos hK)
  have hden_pos : 0 < a * (-Real.log pBar) := mul_pos ha hP_pos
  have hrat_pos : 0 < (b * (-Real.log pBar + K)) / (a * (-Real.log pBar)) :=
    div_pos hnum_pos hden_pos
  have hpref_pos : 0 < pBar ^ (τ + 1) * Real.exp (-K * (τ + 1)) :=
    mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.exp_pos _)
  have hderiv : deriv (mConstReal a b K pBar) τ =
      pBar ^ (τ + 1) * Real.exp (-K * (τ + 1)) *
        (b * (-Real.log pBar + K) - a * (-Real.log pBar) * Real.exp (K * (τ + 1))) :=
    (hasDerivAt_mConstReal_factor hp0 τ).deriv
  have hlog_eq : K * (rickerTauR a b K pBar + 1) =
      Real.log ((b * (-Real.log pBar + K)) / (a * (-Real.log pBar))) := by
    rw [rickerTauR_apply]
    field_simp [hK.ne']
    ring
  rw [hderiv]
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hk_lt : K * (τ + 1) < Real.log ((b * (-Real.log pBar + K)) / (a * (-Real.log pBar))) := by
      rw [← hlog_eq]
      exact mul_lt_mul_of_pos_left (by linarith) hK
    have hexp_lt : Real.exp (K * (τ + 1)) <
        (b * (-Real.log pBar + K)) / (a * (-Real.log pBar)) :=
      (Real.lt_log_iff_exp_lt hrat_pos).mp hk_lt
    have hmul_lt := (lt_div_iff₀' hden_pos).mp hexp_lt
    exact mul_pos hpref_pos (sub_pos.mpr hmul_lt)
  · have hk_eq : K * (τ + 1) = Real.log ((b * (-Real.log pBar + K)) / (a * (-Real.log pBar))) := by
      rw [heq, hlog_eq]
    have hexp_eq : Real.exp (K * (τ + 1)) =
        (b * (-Real.log pBar + K)) / (a * (-Real.log pBar)) := by
      rw [hk_eq, Real.exp_log hrat_pos]
    have hmul_eq : a * (-Real.log pBar) * Real.exp (K * (τ + 1)) = b * (-Real.log pBar + K) := by
      rw [hexp_eq, mul_div_cancel₀ _ hden_pos.ne']
    rw [hmul_eq, sub_self, mul_zero]
  · have hk_gt : Real.log ((b * (-Real.log pBar + K)) / (a * (-Real.log pBar))) < K * (τ + 1) := by
      rw [← hlog_eq]
      exact mul_lt_mul_of_pos_left (by linarith) hK
    have hexp_gt : (b * (-Real.log pBar + K)) / (a * (-Real.log pBar)) <
        Real.exp (K * (τ + 1)) :=
      (Real.log_lt_iff_lt_exp hrat_pos).mp hk_gt
    have hmul_gt := (div_lt_iff₀' hden_pos).mp hexp_gt
    exact mul_neg_of_pos_of_neg hpref_pos (sub_neg.mpr hmul_gt)

/-- **Strict monotonicity on `(-∞, rickerTauR]`**: for `a, b, K > 0` and `0 < pBar < 1`,
`mConstReal a b K pBar` is strictly increasing on `Set.Iic (rickerTauR a b K pBar)`. -/
theorem mConstReal_strictMonoOn_rickerTauR {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hK : 0 < K) (hp0 : 0 < pBar) (hp1 : pBar < 1) :
    StrictMonoOn (mConstReal a b K pBar) (Set.Iic (rickerTauR a b K pBar)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuous_mConstReal a b K hp0).continuousOn ?_
  intro τ hτ
  rw [interior_Iic] at hτ
  exact (deriv_mConstReal_sign ha hb hK hp0 hp1 τ).1 hτ

/-- **Strict antitonicity on `[rickerTauR, ∞)`**: for `a, b, K > 0` and `0 < pBar < 1`,
`mConstReal a b K pBar` is strictly decreasing on `Set.Ici (rickerTauR a b K pBar)`. -/
theorem mConstReal_strictAntiOn_rickerTauR {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hK : 0 < K) (hp0 : 0 < pBar) (hp1 : pBar < 1) :
    StrictAntiOn (mConstReal a b K pBar) (Set.Ici (rickerTauR a b K pBar)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_mConstReal a b K hp0).continuousOn ?_
  intro τ hτ
  rw [interior_Ici] at hτ
  exact (deriv_mConstReal_sign ha hb hK hp0 hp1 τ).2.2 hτ

/-- Global maximum property of `rickerTauR`: `mConstReal a b K pBar τ ≤ mConstReal a b K pBar
(rickerTauR a b K pBar)` for all `τ : ℝ`. -/
theorem mConstReal_le_at_rickerTauR {a b K pBar : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) (τ : ℝ) :
    mConstReal a b K pBar τ ≤ mConstReal a b K pBar (rickerTauR a b K pBar) := by
  rcases le_total τ (rickerTauR a b K pBar) with hle | hge
  · exact (mConstReal_strictMonoOn_rickerTauR ha hb hK hp0 hp1).monotoneOn hle le_rfl hle
  · exact (mConstReal_strictAntiOn_rickerTauR ha hb hK hp0 hp1).antitoneOn le_rfl hge hge

/-- **Sub-peak persistence counterexample on `[0, rickerTauR)`**: the concrete tuple
`(a, b, K, pBar, α, β) = (1, 2, 1, Real.exp (-1 / 10), 1 / 2, 1)` satisfies all standing
assumptions (`b * Real.exp (-K) < a`, `0 < m(s) < 1` for all `s ≥ 0`), `0 < rickerTauR`,
`m(0) < 1 - Real.exp (-α) < m(rickerTauR)`, and `∀ s ≥ 0, m(s) < 1 - Real.exp (-α - 2)` (so
`β * N^*_+ < 2` whenever `N^*_+` exists), yet at `τ = 1 ∈ [0, rickerTauR)`,
`1 - Real.exp (-α) < m(1)`, `rickerConstEquil ... 1 > 0` already exists, and `0` is neither
Lyapunov stable nor globally asymptotically stable on `nonnegOrthant 1`. -/
theorem rickerTauThreshold_counterexample :
    let a : ℝ := 1
    let b : ℝ := 2
    let K : ℝ := 1
    let pBar : ℝ := Real.exp (-1 / 10)
    let α : ℝ := 1 / 2
    let β : ℝ := 1
    0 < a ∧ 0 < b ∧ 0 < K ∧ b * Real.exp (-K) < a ∧ 0 < pBar ∧ pBar < 1 ∧ 0 < α ∧ 0 < β ∧
      (∀ s : ℝ, 0 ≤ s → 0 < mConstReal a b K pBar s ∧ mConstReal a b K pBar s < 1) ∧
      0 < rickerTauR a b K pBar ∧
      (1 : ℝ) ∈ Set.Ico 0 (rickerTauR a b K pBar) ∧
      mConstReal a b K pBar 0 < 1 - Real.exp (-α) ∧
      1 - Real.exp (-α) < mConstReal a b K pBar (rickerTauR a b K pBar) ∧
      (∀ s : ℝ, 0 ≤ s → mConstReal a b K pBar s < 1 - Real.exp (-α - 2)) ∧
      1 - Real.exp (-α) < mConst a b K pBar 1 ∧
      mConst a b K pBar 1 < 1 ∧
      0 < rickerConstEquil a b K pBar α β 1 ∧
      β * rickerConstEquil a b K pBar α β 1 < 2 ∧
      rickerConstStep a b K pBar α β 1 (fun _ ↦ rickerConstEquil a b K pBar α β 1) =
        rickerConstEquil a b K pBar α β 1 ∧
      ¬ Dynamics.IsDiscreteLyapunovStableIn
          (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 1)) (nonnegOrthant 1) 0 ∧
      ¬ Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 1)) (nonnegOrthant 1) 0 := by
  intro a b K pBar α β
  have hp0 : 0 < pBar := Real.exp_pos _
  have hp1 : pBar < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hab : b * Real.exp (-K) < a := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp_neg1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    dsimp [a, b, K]
    linarith
  have hm_all : ∀ s : ℝ, 0 ≤ s → 0 < mConstReal a b K pBar s ∧ mConstReal a b K pBar s < 1 :=
    fun s hs ↦ by
      refine ⟨mConstReal_pos (by norm_num) zero_lt_one hab hp0 hs, ?_⟩
      rw [mConstReal_apply]
      have hg : growthRate a b K s < 1 := growthRate_lt_self (by norm_num) s
      have hp_pow_pos : 0 < pBar ^ (s + 1) := Real.rpow_pos_of_pos hp0 _
      have hp_pow_lt : pBar ^ (s + 1) < 1 := Real.rpow_lt_one hp0.le hp1 (by linarith)
      nlinarith
  have hlogp : -Real.log pBar = 1 / 10 := by
    dsimp [pBar]
    rw [Real.log_exp]
    ring
  have htr_eq : rickerTauR a b K pBar = Real.log 22 - 1 := by
    rw [rickerTauR_apply, hlogp]
    dsimp [a, b, K]
    norm_num
  have htr_gt1 : 1 < rickerTauR a b K pBar := by
    rw [htr_eq]
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp2 : Real.exp 2 < 22 := by
      have hpow : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hpow]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hlog22 : 2 < Real.log 22 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
    linarith
  have htr_pos : 0 < rickerTauR a b K pBar := by linarith
  have hm0_lt : mConstReal a b K pBar 0 < 1 - Real.exp (-α) := by
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp_neg1 : 1 / 3 < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
      linarith
    have hexp_half : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hexp_neghalf : Real.exp (-α) < 2 / 3 := by
      rw [show -α = -(1 / 2 : ℝ) by norm_num [α], Real.exp_neg, ← one_div,
        div_lt_iff₀ (Real.exp_pos _)]
      linarith
    have hm0_le : mConstReal a b K pBar 0 < 1 / 3 := by
      rw [mConstReal_apply, growthRate_apply]
      dsimp [a, b, K, pBar]
      norm_num
      have h1 : 1 - 2 * Real.exp (-1 : ℝ) < 1 / 3 := by linarith
      have h2 : 0 < 1 - 2 * Real.exp (-1 : ℝ) := by linarith [hab]
      have h3 : Real.exp (-(1 / 10 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith [Real.exp_pos (-(1 / 10 : ℝ))]
    linarith
  have hm_upper_all : ∀ s : ℝ, 0 ≤ s → mConstReal a b K pBar s < 1 - Real.exp (-α - 2) := by
    have h56_lt : (5 / 6 : ℝ) < 1 - Real.exp (-α - 2) := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hexp_half : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      have hexp2 : (4 : ℝ) < Real.exp 2 := by
        have hpow : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [hpow]
        nlinarith
      have hexp52 : (6 : ℝ) < Real.exp (5 / 2) := by
        have hsum : Real.exp (5 / 2 : ℝ) = Real.exp 2 * Real.exp (1 / 2) := by
          rw [← Real.exp_add]
          norm_num
        rw [hsum]
        nlinarith
      have hexp_neg52 : Real.exp (-α - 2) < 1 / 6 := by
        rw [show -α - 2 = -(5 / 2 : ℝ) by norm_num [α], Real.exp_neg, ← one_div,
          div_lt_iff₀ (Real.exp_pos _)]
        linarith
      linarith
    intro s hs
    rcases le_or_gt s 1 with hs1 | hs1
    · have hg_le : growthRate a b K s ≤ growthRate a b K 1 :=
        (growthRate_strictMono (by norm_num) zero_lt_one).monotone hs1
      have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hexp2_lt : Real.exp 2 < 9 := by
        have hpow : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [hpow]
        nlinarith [Real.exp_pos (1 : ℝ)]
      have hexp_neg2 : 1 / 9 < Real.exp (-2 : ℝ) := by
        rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 2)]
        linarith
      have hg1_lt : growthRate a b K 1 < 7 / 9 := by
        rw [growthRate_apply]
        dsimp [a, b, K]
        norm_num
        linarith
      have hp_pow_lt : pBar ^ (s + 1) < 1 := Real.rpow_lt_one hp0.le hp1 (by linarith)
      have hg_pos : 0 < growthRate a b K s := growthRate_pos (by norm_num) zero_lt_one hab hs
      have hm_lt56 : mConstReal a b K pBar s < 5 / 6 := by
        rw [mConstReal_apply]
        have h1 : growthRate a b K s * pBar ^ (s + 1) < growthRate a b K s * 1 :=
          mul_lt_mul_of_pos_left hp_pow_lt hg_pos
        linarith
      exact hm_lt56.trans h56_lt
    · have hg_lt1 : growthRate a b K s < 1 := growthRate_lt_self (by norm_num) s
      have hp_pow_pos : 0 < pBar ^ (s + 1) := Real.rpow_pos_of_pos hp0 _
      have hp_pow_le : pBar ^ (s + 1) ≤ pBar ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
      have hexp_15 : (6 / 5 : ℝ) < Real.exp (1 / 5) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 5 : ℝ) ≠ 0)]
      have hp2_lt : pBar ^ (2 : ℝ) < 5 / 6 := by
        dsimp [pBar]
        rw [← Real.exp_mul, show (-1 / 10 : ℝ) * 2 = -(1 / 5 : ℝ) by norm_num, Real.exp_neg,
          ← one_div, div_lt_iff₀ (Real.exp_pos _)]
        linarith
      have hm_lt56 : mConstReal a b K pBar s < 5 / 6 := by
        rw [mConstReal_apply]
        have h1 : growthRate a b K s * pBar ^ (s + 1) < 1 * pBar ^ (s + 1) :=
          mul_lt_mul_of_pos_right hg_lt1 hp_pow_pos
        linarith
      exact hm_lt56.trans h56_lt
  have hm1_lo : 1 - Real.exp (-α) < mConst a b K pBar 1 := by
    have hexp_neghalf : (1 / 2 : ℝ) ≤ Real.exp (-α) := by
      have h1 := Real.add_one_le_exp (-α)
      dsimp [α] at h1 ⊢
      linarith
    have hexp_neg15 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
    have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    have hexp2 : (7 : ℝ) < Real.exp 2 := by
      have hpow : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hpow]
      nlinarith
    have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 7 := by
      rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos 2)]
      linarith
    have hm1_eq : mConst a b K pBar 1 = (1 - 2 * Real.exp (-2 : ℝ)) * Real.exp (-1 / 5 : ℝ) := by
      rw [mConst_apply, growthRate_apply]
      dsimp [a, b, K, pBar]
      rw [show (-1 : ℝ) * ((1 : ℕ) + 1 : ℝ) = -2 by norm_num, ← Real.exp_nat_mul]
      norm_num
    have h1 : 5 / 7 < 1 - 2 * Real.exp (-2 : ℝ) := by linarith
    rw [hm1_eq]
    nlinarith
  have hm1_lt1 : mConst a b K pBar 1 < 1 := by
    rw [mConst_eq_mConstReal a b K hp0 1, Nat.cast_one]
    exact (hm_all 1 (by norm_num)).2
  have hm_peak : 1 - Real.exp (-α) < mConstReal a b K pBar (rickerTauR a b K pBar) := by
    have hm1_real : 1 - Real.exp (-α) < mConstReal a b K pBar 1 := by
      simpa only [mConst_eq_mConstReal a b K hp0 1, Nat.cast_one] using hm1_lo
    have hmono := mConstReal_strictMonoOn_rickerTauR (by norm_num) (by norm_num)
      zero_lt_one hp0 hp1 htr_gt1.le (le_rfl : rickerTauR a b K pBar ≤ rickerTauR a b K pBar)
      htr_gt1
    exact hm1_real.trans hmono
  have hα_pos : 0 < α := by norm_num [α]
  have hβ_pos : 0 < β := by norm_num [β]
  have htrich := rickerConst_posEquil_and_zero_unstable hα_pos hβ_pos 1 hm1_lo hm1_lt1
  have heq_pos : 0 < rickerConstEquil a b K pBar α β 1 := htrich.1.1
  have heq_fix : rickerConstStep a b K pBar α β 1 (fun _ ↦ rickerConstEquil a b K pBar α β 1) =
      rickerConstEquil a b K pBar α β 1 :=
    rickerConstStep_eq_rickerConstEquil a b K pBar α zero_lt_one 1 hm1_lt1
  have hm1_lt2 : mConst a b K pBar 1 < 1 - Real.exp (-α - 2) := by
    rw [mConst_eq_mConstReal a b K hp0 1, Nat.cast_one]
    exact hm_upper_all 1 (by norm_num)
  have hlt2 : β * rickerConstEquil a b K pBar α β 1 < 2 :=
    (rickerConst_beta_mul_equil_lt_two_iff (by norm_num) 1 hm1_lt1).mpr hm1_lt2
  have hnot_lyap : ¬ Dynamics.IsDiscreteLyapunovStableIn
      (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 1)) (nonnegOrthant 1) 0 :=
    htrich.2.1
  have hnot_gas : ¬ Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (Dynamics.delayStateMap (rickerConstStep a b K pBar α β 1)) (nonnegOrthant 1) 0 :=
    fun hgas ↦ hnot_lyap hgas.isDiscreteLyapunovStableIn
  exact ⟨by norm_num, by norm_num, by norm_num, hab, hp0, hp1, by norm_num, by norm_num,
    hm_all, htr_pos, ⟨by norm_num, htr_gt1⟩, hm0_lt, hm_peak, hm_upper_all, hm1_lo, hm1_lt1,
    heq_pos, hlt2, heq_fix, hnot_lyap, hnot_gas⟩

/-- **Sharp global-extinction repair when the peak stays below threshold**: if
`mConstReal a b K pBar (rickerTauR a b K pBar) < 1 - Real.exp (-α)` (with `b * Real.exp (-K) < a`,
`0 < b, K, α, β`, `0 < pBar < 1`), then for every delay `τ : ℕ`, `0 < mConst a b K pBar τ < 1 -
Real.exp (-α)`, and `0` is both unconditionally locally asymptotically stable and globally
asymptotically stable on `nonnegOrthant τ`. -/
theorem rickerTauThreshold_subcritical_gas {a b K pBar α β : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) (hp0 : 0 < pBar) (hp1 : pBar < 1) (hα : 0 < α) (hβ : 0 < β)
    (hsub : mConstReal a b K pBar (rickerTauR a b K pBar) < 1 - Real.exp (-α)) :
    ∀ τ : ℕ, 0 < mConst a b K pBar τ ∧ mConst a b K pBar τ < 1 - Real.exp (-α) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) 0 ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0 := by
  have ha : 0 < a := (mul_pos hb (Real.exp_pos (-K))).trans hab
  intro τ
  have hm_pos : 0 < mConst a b K pBar τ := mConst_pos hb hK hab hp0 τ
  have hm_le : mConst a b K pBar τ ≤ mConstReal a b K pBar (rickerTauR a b K pBar) := by
    rw [mConst_eq_mConstReal a b K hp0 τ]
    exact mConstReal_le_at_rickerTauR ha hb hK hp0 hp1 τ
  have hm_lt : mConst a b K pBar τ < 1 - Real.exp (-α) := hm_le.trans_lt hsub
  have hgas := rickerConst_zero_gas_of_lt hα hβ τ hm_pos.le hm_lt
  exact ⟨hm_pos, hm_lt, hgas.2.1, hgas.2.2⟩

/-- **Sharp two-threshold repair of the `τ_r`-threshold theorem**: when `0 < rickerTauR a b K pBar`
and `mConstReal a b K pBar 0 ≤ 1 - Real.exp (-α) < mConstReal a b K pBar (rickerTauR a b K pBar)`,
there exist unique threshold delays `0 ≤ τ₁ < rickerTauR a b K pBar < τ₂` (with `0 < τ₁` when
`mConstReal a b K pBar 0 < 1 - Real.exp (-α)`) at which `mConstReal a b K pBar τᵢ = 1 - Real.exp
(-α)` such that for every `τ : ℕ`:
- Outside `[τ₁, τ₂]` (`(τ : ℝ) < τ₁ ∨ τ₂ < (τ : ℝ)`), `mConst a b K pBar τ < 1 - Real.exp (-α)`,
  and `0` is unconditionally LAS and GAS on `nonnegOrthant τ`.
- Strictly between `τ₁` and `τ₂` (`τ₁ < (τ : ℝ) < τ₂`), `1 - Real.exp (-α) < mConst a b K pBar τ`
  and `0` is not Lyapunov stable relative to `nonnegOrthant τ`; whenever `mConst a b K pBar τ < 1`,
  `rickerConstEquil ... τ > 0` exists as the unique positive equilibrium, and if additionally
  `mConst a b K pBar τ < 1 - Real.exp (-α - 2)` (equivalently `β * N^*_+(τ) < 2`), then
  `rickerConstEquil ... τ` is locally asymptotically stable. -/
theorem rickerTauThreshold_repaired {a b K pBar α β : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) (hp0 : 0 < pBar) (hp1 : pBar < 1) (hα : 0 < α) (hβ : 0 < β)
    (htr_pos : 0 < rickerTauR a b K pBar)
    (hm0_le : mConstReal a b K pBar 0 ≤ 1 - Real.exp (-α))
    (hm_peak : 1 - Real.exp (-α) < mConstReal a b K pBar (rickerTauR a b K pBar)) :
    ∃ τ₁ τ₂ : ℝ,
      0 ≤ τ₁ ∧ τ₁ < rickerTauR a b K pBar ∧ rickerTauR a b K pBar < τ₂ ∧
      mConstReal a b K pBar τ₁ = 1 - Real.exp (-α) ∧
      mConstReal a b K pBar τ₂ = 1 - Real.exp (-α) ∧
      (mConstReal a b K pBar 0 < 1 - Real.exp (-α) → 0 < τ₁) ∧
      (∀ s : ℝ, s ≤ rickerTauR a b K pBar → mConstReal a b K pBar s = 1 - Real.exp (-α) →
        s = τ₁) ∧
      (∀ s : ℝ, rickerTauR a b K pBar ≤ s → mConstReal a b K pBar s = 1 - Real.exp (-α) →
        s = τ₂) ∧
      (∀ τ : ℕ, ((τ : ℝ) < τ₁ ∨ τ₂ < (τ : ℝ)) →
        0 < mConst a b K pBar τ ∧ mConst a b K pBar τ < 1 - Real.exp (-α) ∧
        Dynamics.IsDiscreteLocallyAsymptoticallyStable
          (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) 0 ∧
        Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0) ∧
      (∀ τ : ℕ, τ₁ < (τ : ℝ) → (τ : ℝ) < τ₂ →
        1 - Real.exp (-α) < mConst a b K pBar τ ∧
        ¬ Dynamics.IsDiscreteLyapunovStableIn
          (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ)) (nonnegOrthant τ) 0 ∧
        (mConst a b K pBar τ < 1 →
          0 < rickerConstEquil a b K pBar α β τ ∧
          rickerConstStep a b K pBar α β τ (fun _ ↦ rickerConstEquil a b K pBar α β τ) =
            rickerConstEquil a b K pBar α β τ ∧
          (mConst a b K pBar τ < 1 - Real.exp (-α - 2) →
            Dynamics.IsDiscreteLocallyAsymptoticallyStable
              (Dynamics.delayStateMap (rickerConstStep a b K pBar α β τ))
              (fun _ ↦ rickerConstEquil a b K pBar α β τ)))) := by
  have ha : 0 < a := (mul_pos hb (Real.exp_pos (-K))).trans hab
  have hcont := continuous_mConstReal a b K hp0
  have hmono := mConstReal_strictMonoOn_rickerTauR ha hb hK hp0 hp1
  have hanti := mConstReal_strictAntiOn_rickerTauR ha hb hK hp0 hp1
  let thr : ℝ := 1 - Real.exp (-α)
  have hthr_pos : 0 < thr := by
    have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [thr]
    linarith
  obtain ⟨τ₁, hτ₁_mem, hτ₁_eq⟩ := intermediate_value_Icc htr_pos.le hcont.continuousOn
    ⟨hm0_le, hm_peak.le⟩
  have hτ₁_lt : τ₁ < rickerTauR a b K pBar :=
    lt_of_le_of_ne hτ₁_mem.2 fun heq ↦ by
      rw [heq] at hτ₁_eq
      linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_mConstReal_atTop a b hK hp0 hp1).eventually (Iio_mem_nhds hthr_pos))
  let R : ℝ := max R₀ (rickerTauR a b K pBar + 1)
  have htr_le_R : rickerTauR a b K pBar ≤ R :=
    le_trans (by linarith) (le_max_right R₀ (rickerTauR a b K pBar + 1))
  have hmR_lt : mConstReal a b K pBar R < thr := hR₀ R (le_max_left _ _)
  obtain ⟨τ₂, hτ₂_mem, hτ₂_eq⟩ := intermediate_value_Icc' htr_le_R hcont.continuousOn
    ⟨hmR_lt.le, hm_peak.le⟩
  have hτ₂_gt : rickerTauR a b K pBar < τ₂ :=
    lt_of_le_of_ne hτ₂_mem.1 fun heq ↦ by
      rw [← heq] at hτ₂_eq
      linarith
  refine ⟨τ₁, τ₂, hτ₁_mem.1, hτ₁_lt, hτ₂_gt, hτ₁_eq, hτ₂_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm0_lt
    exact lt_of_le_of_ne hτ₁_mem.1 fun heq ↦ by
      rw [← heq] at hτ₁_eq
      linarith
  · intro s hs hseq
    rcases lt_trichotomy s τ₁ with hlt | heq | hgt
    · linarith [hmono hs hτ₁_lt.le hlt]
    · exact heq
    · linarith [hmono hτ₁_lt.le hs hgt]
  · intro s hs hseq
    rcases lt_trichotomy s τ₂ with hlt | heq | hgt
    · linarith [hanti hs hτ₂_gt.le hlt]
    · exact heq
    · linarith [hanti hτ₂_gt.le hs hgt]
  · intro τ hτ
    have hm_pos : 0 < mConst a b K pBar τ := mConst_pos hb hK hab hp0 τ
    have hm_lt : mConst a b K pBar τ < 1 - Real.exp (-α) := by
      rw [mConst_eq_mConstReal a b K hp0 τ]
      rcases hτ with hlt | hgt
      · exact (hmono (hlt.trans hτ₁_lt).le hτ₁_lt.le hlt).trans_eq hτ₁_eq
      · exact (hanti hτ₂_gt.le (hτ₂_gt.trans hgt).le hgt).trans_eq hτ₂_eq
    have hgas := rickerConst_zero_gas_of_lt hα hβ τ hm_pos.le hm_lt
    exact ⟨hm_pos, hm_lt, hgas.2.1, hgas.2.2⟩
  · intro τ hτ1 hτ2
    have hm_gt : 1 - Real.exp (-α) < mConst a b K pBar τ := by
      rw [mConst_eq_mConstReal a b K hp0 τ]
      rcases le_or_gt (τ : ℝ) (rickerTauR a b K pBar) with hle | hgt
      · exact hτ₁_eq.symm.trans_lt (hmono hτ₁_lt.le hle hτ1)
      · exact hτ₂_eq.symm.trans_lt (hanti hgt.le hτ₂_gt.le hτ2)
    have hsurv : IsMatureSurvival (rickerSurv α β) := isMatureSurvival_rickerSurv hα hβ
    have hp0_gt : 1 - mConst a b K pBar τ < rickerSurv α β 0 := by
      rw [rickerSurv_zero]
      linarith
    refine ⟨hm_gt, constDelay_zero_unstable_of_gt hsurv hp0_gt τ, fun hm_lt1 ↦ ?_⟩
    have heq_pos : 0 < rickerConstEquil a b K pBar α β τ :=
      (rickerConstEquil_pos_iff a b K pBar α hβ τ hm_lt1).mpr hm_gt
    have heq_fix : rickerConstStep a b K pBar α β τ
        (fun _ ↦ rickerConstEquil a b K pBar α β τ) = rickerConstEquil a b K pBar α β τ :=
      rickerConstStep_eq_rickerConstEquil a b K pBar α hβ τ hm_lt1
    exact ⟨heq_pos, heq_fix, fun hm_lt2 ↦
      (rickerConst_posEquil_las_of_lt hα hβ τ hm_gt hm_lt2).2⟩

end MonotonicityAndErratum6

end Papers.arxiv_2507_18765
