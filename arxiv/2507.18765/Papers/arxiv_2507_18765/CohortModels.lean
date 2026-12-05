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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cohort-Density-Dependent Models: BH-BH Global Dynamics and Ricker-Ricker No Period Doubling

This module formalizes the mathematical analysis of Scenario (ii) (cohort-density-dependent
immature survival) from Greyson-Gaito, Streipert, and Wolkowicz, *Adding a fecundity-survival
trade-off to a discrete population model with maturation delay* (`arXiv:2507.18765v2`,
Sections 4.1–4.2 and Appendices L–M), proved under standard Lean axioms.

## Main declarations

- BH-BH structural, continuity, and monotonicity properties:
  `Papers.«arxiv-2507.18765».bhBHStep_zero`,
  `Papers.«arxiv-2507.18765».bhBHStep_nonneg`,
  `Papers.«arxiv-2507.18765».delayStateMap_bhBHStep_mapsTo_nonnegOrthant`,
  `Papers.«arxiv-2507.18765».delayOrbitOf_bhBHStep_nonneg`,
  `Papers.«arxiv-2507.18765».delayOrbitOf_bhBHStep_pos_of_nontrivial`,
  `Papers.«arxiv-2507.18765».continuousOn_bhImmRate_Ici`,
  `Papers.«arxiv-2507.18765».continuousOn_bhBHStep_nonnegOrthant`,
  `Papers.«arxiv-2507.18765».continuousOn_bhBHStep_pi_Ioi`,
  `Papers.«arxiv-2507.18765».monotoneOn_bhBHStep_pi_Ici`,
  `Papers.«arxiv-2507.18765».monotoneOn_bhBHStep_pi_Ioi`.
- Equilibria classification (`lem:BHBHinequlity`):
  `Papers.«arxiv-2507.18765».delayStateMap_fixedPt_iff`,
  `Papers.«arxiv-2507.18765».bhBH_fixedPt_zero_iff_of_le`,
  `Papers.«arxiv-2507.18765».bhBH_fixedPt_iff_of_lt`,
  `Papers.«arxiv-2507.18765».bhBH_existsUnique_posEquil_of_lt`.
- Extinction stability and global asymptotic stability (`T2N0` and 0-GAS):
  `Papers.«arxiv-2507.18765».hasFDerivAt_bhBHStep_zero`,
  `Papers.«arxiv-2507.18765».bhBH_zero_las_of_lt`,
  `Papers.«arxiv-2507.18765».bhBH_zero_lasIn_of_lt`,
  `Papers.«arxiv-2507.18765».bhBH_zero_lyapunovStableIn_of_le`,
  `Papers.«arxiv-2507.18765».bhBH_zero_lyapunovStableIn_of_eq`,
  `Papers.«arxiv-2507.18765».bhBH_zero_gas_of_le`.
- Positive equilibrium local and global asymptotic stability (`thm:GASNstarBH`):
  `Papers.«arxiv-2507.18765».hasFDerivAt_bhBHStep_posEquil`,
  `Papers.«arxiv-2507.18765».bhBH_posEquil_clark_bound`,
  `Papers.«arxiv-2507.18765».bhBH_posEquil_las`,
  `Papers.«arxiv-2507.18765».bhBH_zero_unstable_of_gt`,
  `Papers.«arxiv-2507.18765».bhBH_posEquil_gas`,
  `Papers.«arxiv-2507.18765».bhBH_posEquil_gas_posOrthant`.
- Ricker-Ricker trivial-equilibrium linearization and non-period-doubling (`thm:RR_PD`):
  `Papers.«arxiv-2507.18765».rickerRickerZeroJacobian`,
  `Papers.«arxiv-2507.18765».hasFDerivAt_rickerRickerMap_zero`,
  `Papers.«arxiv-2507.18765».rickerRickerZeroJacobian_not_eigenvalue_neg_one_of_nonneg`,
  `Papers.«arxiv-2507.18765».rickerRickerZeroJacobian_not_eigenvalue_neg_one`,
  `Papers.«arxiv-2507.18765».rickerRicker_no_period_doubling_at_zero`.
- Non-vacuity witness: `Papers.«arxiv-2507.18765».cohortModels_nonvacuity_witness`.

## Source correspondence

Corresponds to `arXiv:2507.18765v2`, Sections 4.1–4.2 and Appendices L–M:
- Section 4.1 (`\eqref{EqT2BH}`, `\eqref{eq:mtaudenBH}`, `\eqref{IniC2}`): structural,
  nonnegativity, strict positivity, continuity, and monotonicity theorems for `bhBHStep`.
- Lemma `\ref{lem:BHBHinequlity}`: `bhBH_fixedPt_zero_iff_of_le`,
  `bhBH_fixedPt_iff_of_lt`, `bhBH_existsUnique_posEquil_of_lt`.
- Lemma `\ref{T2N0}`: `bhBH_zero_las_of_lt`, `bhBH_zero_lasIn_of_lt`,
  `bhBH_zero_lyapunovStableIn_of_eq`.
- Section 4.1 unlabelled `0`-GAS theorem: `bhBH_zero_gas_of_le`.
- Section 4.1 unlabelled `N^*_+` LAS lemma: `bhBH_posEquil_clark_bound`, `bhBH_posEquil_las`.
- Theorem `\ref{thm:GASNstarBH}` and Appendix `\ref{A:thmGASNstarBH}`: `bhBH_posEquil_gas`,
  `bhBH_posEquil_gas_posOrthant`.
- Theorem `\ref{thm:RR_PD}` and Appendix `\ref{A:thmRR_PD}`: `rickerRickerZeroJacobian`,
  `hasFDerivAt_rickerRickerMap_zero`, `rickerRickerZeroJacobian_not_eigenvalue_neg_one`,
  `rickerRicker_no_period_doubling_at_zero`.
-/

@[expose] public section

open Filter Polynomial
open scoped Topology Matrix

namespace Papers.arxiv_2507_18765

/-! ### 1. BH-BH structural, invariance, continuity, and monotonicity properties -/

section BHBHStructural

/-- Zero history vector is annihilated by `bhBHStep`. -/
@[grind =]
theorem bhBHStep_zero (a b K D C α β : ℝ) (τ : ℕ) :
    bhBHStep a b K D C α β τ 0 = 0 := by
  simp

/-- Zero history vector is a fixed point of `delayStateMap (bhBHStep ...)`. -/
theorem delayStateMap_bhBHStep_zero (a b K D C α β : ℝ) (τ : ℕ) :
    Dynamics.delayStateMap (bhBHStep a b K D C α β τ) 0 = 0 :=
  (Dynamics.delayStateMap_const_eq_iff (bhBHStep a b K D C α β τ) 0).mpr
    (bhBHStep_zero a b K D C α β τ)

/-- Nonnegativity of `bhBHStep` on `nonnegOrthant τ` for nonnegative parameters (`0 < D`, `0 ≤ C`,
`0 < α`, `0 ≤ β`, `0 ≤ growthRate a b K τ`). -/
theorem bhBHStep_nonneg {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (hα : 0 < α) (hβ : 0 ≤ β)
    {τ : ℕ} (hg : 0 ≤ growthRate a b K τ) {x : Fin (τ + 1) → ℝ}
    (hx : x ∈ nonnegOrthant τ) :
    0 ≤ bhBHStep a b K D C α β τ x := by
  rw [bhBHStep_apply]
  have h1 : 0 ≤ bevHoltSurv α β (x (Fin.last τ)) * x (Fin.last τ) :=
    mul_nonneg (bevHoltSurv_pos hα hβ (hx _)).le (hx _)
  have h2 : 0 ≤ bhImmRate a b K D C τ (x 0) * x 0 :=
    mul_nonneg (mul_nonneg (bhImmSurv_pos hD hC τ hg (hx 0)).le hg) (hx 0)
  exact add_nonneg h1 h2

/-- Forward invariance of `nonnegOrthant τ` under `Dynamics.delayStateMap (bhBHStep ...)`. -/
theorem delayStateMap_bhBHStep_mapsTo_nonnegOrthant {a b K D C α β : ℝ}
    (hD : 0 < D) (hC : 0 ≤ C) (hα : 0 < α) (hβ : 0 ≤ β) {τ : ℕ}
    (hg : 0 ≤ growthRate a b K τ) :
    Set.MapsTo (Dynamics.delayStateMap (bhBHStep a b K D C α β τ))
      (nonnegOrthant τ) (nonnegOrthant τ) := by
  intro x hx i
  rw [Dynamics.delayStateMap_apply]
  split_ifs with h
  · exact hx ⟨i.1 + 1, h⟩
  · exact bhBHStep_nonneg hD hC hα hβ hg hx

/-- Nonnegative initial histories generate nonnegative BH-BH orbits for all `k : ℕ`. -/
theorem delayOrbitOf_bhBHStep_nonneg {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 ≤ β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ) (k : ℕ) :
    0 ≤ delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ init k :=
  delayOrbitOf_nonneg
    (fun _ hx ↦ (bevHoltSurv_pos hα hβ hx).le)
    (fun _ hx ↦ mul_nonneg (bhImmSurv_pos hD hC τ hg hx).le hg)
    hinit k

/-- Every nontrivial nonnegative initial history produces a strictly positive BH-BH orbit for all
`k > 2 * τ` when `0 < D`, `0 ≤ C`, `0 < α`, `0 ≤ β`, and `0 < growthRate a b K τ`. -/
theorem delayOrbitOf_bhBHStep_pos_of_nontrivial {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 ≤ β) {τ : ℕ} (hg : 0 < growthRate a b K τ)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nontrivialNonneg τ)
    {k : ℕ} (hk : 2 * τ < k) :
    0 < delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ init k :=
  delayOrbitOf_pos_of_nontrivial
    (fun _ hx ↦ bevHoltSurv_pos hα hβ hx)
    (fun _ hx ↦ bhImmRate_pos hD hC τ hg hx)
    hinit hk

/-- State-space image of any `init ∈ nontrivialNonneg τ` enters `posOrthant τ` after `2 * τ + 1`
iterations of `Dynamics.delayStateMap (bhBHStep ...)`. -/
theorem iterate_delayStateMap_bhBHStep_mem_posOrthant {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 ≤ β) {τ : ℕ} (hg : 0 < growthRate a b K τ)
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nontrivialNonneg τ) :
    (Dynamics.delayStateMap (bhBHStep a b K D C α β τ))^[2 * τ + 1] init ∈ posOrthant τ := by
  intro i
  rw [Dynamics.iterate_delayStateMap_eq_delayOrbit]
  change 0 < delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ init (2 * τ + 1 + i.1)
  exact delayOrbitOf_bhBHStep_pos_of_nontrivial hD hC hα hβ hg hinit (by omega)

/-- Continuity of `bhImmRate a b K D C τ` on `[0, ∞)` under `0 < D`, `0 ≤ C`,
`0 ≤ growthRate a b K τ`. -/
theorem continuousOn_bhImmRate_Ici {a b K D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (τ : ℕ)
    (hg : 0 ≤ growthRate a b K τ) :
    ContinuousOn (bhImmRate a b K D C τ) (Set.Ici 0) := by
  have hden_cont : Continuous fun x : ℝ ↦
      D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hsurv_cont : ContinuousOn (bhImmSurv a b K D C τ) (Set.Ici 0) :=
    continuousOn_const.div hden_cont.continuousOn fun x hx ↦
      (bhImmDenom_pos hD hC τ hg hx).ne'
  change ContinuousOn (fun x ↦ bhImmSurv a b K D C τ x * growthRate a b K τ) (Set.Ici 0)
  exact hsurv_cont.mul continuousOn_const

/-- Continuity of `bhBHStep` on `Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ici (0 : ℝ)`. -/
theorem continuousOn_bhBHStep_pi_Ici {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 ≤ growthRate a b K τ) :
    ContinuousOn (bhBHStep a b K D C α β τ)
      (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ici (0 : ℝ)) := by
  let S : Set (Fin (τ + 1) → ℝ) := Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ici (0 : ℝ)
  have hlast : ContinuousOn (fun x : Fin (τ + 1) → ℝ ↦ x (Fin.last τ)) S :=
    (continuous_apply (Fin.last τ)).continuousOn
  have hzero : ContinuousOn (fun x : Fin (τ + 1) → ℝ ↦ x 0) S :=
    (continuous_apply (0 : Fin (τ + 1))).continuousOn
  have hp_cont : ContinuousOn (bevHoltSurv α β) (Set.Ici 0) :=
    (isMatureSurvival_bevHoltSurv hα hβ).continuousOn
  have hp_comp : ContinuousOn (fun x : Fin (τ + 1) → ℝ ↦ bevHoltSurv α β (x (Fin.last τ))) S :=
    hp_cont.comp hlast fun x hx ↦ hx (Fin.last τ) (Set.mem_univ _)
  have hm_comp : ContinuousOn (fun x : Fin (τ + 1) → ℝ ↦ bhImmRate a b K D C τ (x 0)) S :=
    (continuousOn_bhImmRate_Ici hD hC τ hg).comp hzero fun x hx ↦ hx 0 (Set.mem_univ _)
  change ContinuousOn (fun x : Fin (τ + 1) → ℝ ↦
    bevHoltSurv α β (x (Fin.last τ)) * x (Fin.last τ) + bhImmRate a b K D C τ (x 0) * x 0) S
  exact (hp_comp.mul hlast).add (hm_comp.mul hzero)

/-- Continuity of `bhBHStep` on `nonnegOrthant τ`. -/
theorem continuousOn_bhBHStep_nonnegOrthant {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 ≤ growthRate a b K τ) :
    ContinuousOn (bhBHStep a b K D C α β τ) (nonnegOrthant τ) := by
  rw [nonnegOrthant_eq_pi]
  exact continuousOn_bhBHStep_pi_Ici hD hC hα hβ τ hg

/-- Continuity of `bhBHStep` on `Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ioi (0 : ℝ)`. -/
theorem continuousOn_bhBHStep_pi_Ioi {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 ≤ growthRate a b K τ) :
    ContinuousOn (bhBHStep a b K D C α β τ)
      (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ioi (0 : ℝ)) :=
  (continuousOn_bhBHStep_pi_Ici hD hC hα hβ τ hg).mono
    (Set.pi_mono fun _ _ ↦ Set.Ioi_subset_Ici_self)

/-- Continuity of `Dynamics.delayStateMap (bhBHStep ...)` on `nonnegOrthant τ`. -/
theorem continuousOn_delayStateMap_bhBHStep_nonnegOrthant {a b K D C α β : ℝ}
    (hD : 0 < D) (hC : 0 ≤ C) (hα : 0 < α) (hβ : 0 < β) (τ : ℕ)
    (hg : 0 ≤ growthRate a b K τ) :
    ContinuousOn (Dynamics.delayStateMap (bhBHStep a b K D C α β τ)) (nonnegOrthant τ) := by
  have hstep := continuousOn_bhBHStep_nonnegOrthant hD hC hα hβ τ hg
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [Dynamics.delayStateMap_apply]
  split_ifs with h
  · exact (continuous_apply (⟨i.1 + 1, h⟩ : Fin (τ + 1))).continuousOn
  · exact hstep

/-- Componentwise monotonicity of `bhBHStep` on
`Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ici (0 : ℝ)`. -/
theorem monotoneOn_bhBHStep_pi_Ici {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 ≤ growthRate a b K τ) :
    MonotoneOn (bhBHStep a b K D C α β τ)
      (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [bhBHStep_apply]
  have hp_le : bevHoltSurv α β (x (Fin.last τ)) * x (Fin.last τ) ≤
      bevHoltSurv α β (y (Fin.last τ)) * y (Fin.last τ) :=
    (bevHoltSurv_mul_id_strictMonoOn hα hβ).monotoneOn
      (hx (Fin.last τ) (Set.mem_univ _)) (hy (Fin.last τ) (Set.mem_univ _)) (hxy (Fin.last τ))
  have hm_le : bhImmRate a b K D C τ (x 0) * x 0 ≤ bhImmRate a b K D C τ (y 0) * y 0 := by
    rcases eq_or_lt_of_le hg with hg0 | hg_pos
    · rw [bhImmRate_apply, bhImmRate_apply, ← hg0]; simp
    · exact (bhImmRate_mul_id_strictMonoOn hD hC τ hg_pos).monotoneOn
        (hx 0 (Set.mem_univ _)) (hy 0 (Set.mem_univ _)) (hxy 0)
  exact add_le_add hp_le hm_le

/-- Componentwise monotonicity of `bhBHStep` on `nonnegOrthant τ`. -/
theorem monotoneOn_bhBHStep_nonnegOrthant {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 ≤ growthRate a b K τ) :
    MonotoneOn (bhBHStep a b K D C α β τ) (nonnegOrthant τ) := by
  rw [nonnegOrthant_eq_pi]
  exact monotoneOn_bhBHStep_pi_Ici hD hC hα hβ τ hg

/-- Componentwise monotonicity of `bhBHStep` on
`Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ioi (0 : ℝ)`. -/
theorem monotoneOn_bhBHStep_pi_Ioi {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 ≤ growthRate a b K τ) :
    MonotoneOn (bhBHStep a b K D C α β τ)
      (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ioi (0 : ℝ)) :=
  (monotoneOn_bhBHStep_pi_Ici hD hC hα hβ τ hg).mono
    (Set.pi_mono fun _ _ ↦ Set.Ioi_subset_Ici_self)

end BHBHStructural

/-! ### 2. Classification of nonnegative equilibria (`lem:BHBHinequlity`) -/

section EquilibriaClassification

/-- Fixed points of `Dynamics.delayStateMap F` are precisely the constant vectors `fun _ ↦ u`
whose scalar value `u` satisfies `F (fun _ ↦ u) = u`. -/
theorem delayStateMap_fixedPt_iff {α : Type*} {τ : ℕ} (F : (Fin (τ + 1) → α) → α)
    (x : Fin (τ + 1) → α) :
    Dynamics.delayStateMap F x = x ↔ ∃ u : α, x = (fun _ ↦ u) ∧ F (fun _ ↦ u) = u := by
  constructor
  · intro hx
    have hconst : ∀ k : ℕ, (hk : k < τ + 1) → x ⟨k, hk⟩ = x 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k < τ + 1 := by omega
        let i : Fin τ := ⟨k, by omega⟩
        have hshift := congrFun hx i.castSucc
        rw [Dynamics.delayStateMap_apply_castSucc] at hshift
        have hsucc : i.succ = ⟨k + 1, hk⟩ := rfl
        have hcast : i.castSucc = ⟨k, hk'⟩ := rfl
        rw [hsucc, hcast] at hshift
        exact hshift.trans (ih hk')
    have hx_eq : x = fun _ ↦ x 0 := by
      ext i
      exact hconst i.1 i.isLt
    refine ⟨x 0, hx_eq, ?_⟩
    have hlast := congrFun hx (Fin.last τ)
    rw [Dynamics.delayStateMap_apply_last, hx_eq] at hlast
    exact hlast
  · rintro ⟨u, rfl, hu⟩
    exact (Dynamics.delayStateMap_const_eq_iff F u).mpr hu

/-- When `growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α)`, `0` is the unique fixed
point of `Dynamics.delayStateMap (bhBHStep ...)` in `nonnegOrthant τ`. -/
theorem bhBH_fixedPt_zero_iff_of_le {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (hα : 0 < α)
    (hβ : 0 < β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hle : growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α))
    {x : Fin (τ + 1) → ℝ} (hx : x ∈ nonnegOrthant τ) :
    Dynamics.delayStateMap (bhBHStep a b K D C α β τ) x = x ↔ x = 0 := by
  rw [delayStateMap_fixedPt_iff]
  constructor
  · rintro ⟨u, rfl, hu⟩
    have hu0 : u = 0 :=
      (bhBHStep_diag_eq_zero_iff_of_not_cond hD hC hα hβ τ hg hle (hx 0)).mp hu
    subst hu0
    rfl
  · rintro rfl
    exact ⟨0, rfl, bhBHStep_zero a b K D C α β τ⟩

/-- Existence and uniqueness of the trivial equilibrium `0` in `nonnegOrthant τ` when
`growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α)`. -/
theorem bhBH_existsUnique_zero_of_le {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (hα : 0 < α)
    (hβ : 0 < β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hle : growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α)) :
    ∃! x : Fin (τ + 1) → ℝ,
      x ∈ nonnegOrthant τ ∧ Dynamics.delayStateMap (bhBHStep a b K D C α β τ) x = x := by
  refine ⟨0, ⟨zero_mem_nonnegOrthant τ, delayStateMap_bhBHStep_zero a b K D C α β τ⟩, ?_⟩
  rintro x ⟨hx, hfix⟩
  exact (bhBH_fixedPt_zero_iff_of_le hD hC hα hβ hg hle hx).mp hfix

/-- When `1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)`, the fixed points of
`Dynamics.delayStateMap (bhBHStep ...)` in `nonnegOrthant τ` are precisely `0` and the constant
state `fun _ ↦ bhBHEquil a b K D C α β τ`. -/
theorem bhBH_fixedPt_iff_of_lt {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C) (hα : 0 < α)
    (hβ : 0 < β) {τ : ℕ} (hg : 0 < growthRate a b K τ)
    (hlt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1))
    {x : Fin (τ + 1) → ℝ} (hx : x ∈ nonnegOrthant τ) :
    Dynamics.delayStateMap (bhBHStep a b K D C α β τ) x = x ↔
      x = 0 ∨ x = fun _ ↦ bhBHEquil a b K D C α β τ := by
  have heq_pos : 0 < bhBHEquil a b K D C α β τ := bhBHEquil_pos hD hC hα hβ τ hg hlt
  rw [delayStateMap_fixedPt_iff]
  constructor
  · rintro ⟨u, rfl, hu⟩
    rcases (bhBHStep_diag_eq_iff_of_cond hD hC hα hβ τ hg hlt (hx 0)).mp hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl, bhBHStep_zero a b K D C α β τ⟩
    · exact ⟨bhBHEquil a b K D C α β τ, rfl,
        (bhBHStep_diag_eq_iff_of_cond hD hC hα hβ τ hg hlt heq_pos.le).mpr (Or.inr rfl)⟩

/-- When `1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)`, `bhBHEquil` is strictly
positive and `fun _ ↦ bhBHEquil a b K D C α β τ` is the unique equilibrium in both
`nontrivialNonneg τ` and `posOrthant τ`. -/
theorem bhBH_existsUnique_posEquil_of_lt {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hα : 0 < α) (hβ : 0 < β) {τ : ℕ} (hg : 0 < growthRate a b K τ)
    (hlt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)) :
    0 < bhBHEquil a b K D C α β τ ∧
      (∃! x : Fin (τ + 1) → ℝ,
        x ∈ nontrivialNonneg τ ∧ Dynamics.delayStateMap (bhBHStep a b K D C α β τ) x = x) ∧
      (∃! x : Fin (τ + 1) → ℝ,
        x ∈ posOrthant τ ∧ Dynamics.delayStateMap (bhBHStep a b K D C α β τ) x = x) := by
  have heq_pos : 0 < bhBHEquil a b K D C α β τ := bhBHEquil_pos hD hC hα hβ τ hg hlt
  have hpos_mem : (fun _ : Fin (τ + 1) ↦ bhBHEquil a b K D C α β τ) ∈ posOrthant τ :=
    fun _ ↦ heq_pos
  have hnt_mem : (fun _ : Fin (τ + 1) ↦ bhBHEquil a b K D C α β τ) ∈ nontrivialNonneg τ :=
    posOrthant_subset_nontrivialNonneg τ hpos_mem
  have hfix : Dynamics.delayStateMap (bhBHStep a b K D C α β τ)
      (fun _ ↦ bhBHEquil a b K D C α β τ) = fun _ ↦ bhBHEquil a b K D C α β τ :=
    (bhBH_fixedPt_iff_of_lt hD hC hα hβ hg hlt
      (posOrthant_subset_nonnegOrthant τ hpos_mem)).mpr (Or.inr rfl)
  refine ⟨heq_pos, ⟨fun _ ↦ bhBHEquil a b K D C α β τ, ⟨hnt_mem, hfix⟩, ?_⟩,
      ⟨fun _ ↦ bhBHEquil a b K D C α β τ, ⟨hpos_mem, hfix⟩, ?_⟩⟩
  · rintro x ⟨hx_nt, hx_fix⟩
    rcases (bhBH_fixedPt_iff_of_lt hD hC hα hβ hg hlt
        (nontrivialNonneg_subset_nonnegOrthant τ hx_nt)).mp hx_fix with rfl | rfl
    · obtain ⟨i, hi⟩ := hx_nt.2
      exact absurd hi (lt_irrefl 0)
    · rfl
  · rintro x ⟨hx_pos, hx_fix⟩
    rcases (bhBH_fixedPt_iff_of_lt hD hC hα hβ hg hlt
        (posOrthant_subset_nonnegOrthant τ hx_pos)).mp hx_fix with rfl | rfl
    · exact absurd (hx_pos 0) (lt_irrefl 0)
    · rfl

end EquilibriaClassification

/-! ### 3. Extinction local and Lyapunov stability (`T2N0`) -/

section ExtinctionStability

private lemma sum_abs_proj_pair_le {τ : ℕ} {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    let pLast : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ)
    let pZero : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0
    ∑ i : Fin (τ + 1), |(c1 • pLast + c2 • pZero) (Pi.single i 1)| ≤ c1 + c2 := by
  intro pLast pZero
  have hsum_single : ∀ j : Fin (τ + 1),
      ∑ i : Fin (τ + 1), |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) j| = 1 := by
    intro j
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ j) h)).trans (by simp)
    rw [Pi.single_eq_of_ne hij.symm, abs_zero]
  have hterm : ∀ i : Fin (τ + 1),
      |(c1 • pLast + c2 • pZero) (Pi.single i 1)| ≤
        c1 * |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) (Fin.last τ)| +
          c2 * |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) 0| := fun i ↦ by
    have hLi : (c1 • pLast + c2 • pZero) (Pi.single i 1) =
        c1 * (Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) (Fin.last τ) +
          c2 * (Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) 0 := by
      simp [pLast, pZero, smul_eq_mul]
    rw [hLi]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hc1]
    · rw [abs_mul, abs_of_nonneg hc2]
  calc ∑ i : Fin (τ + 1), |(c1 • pLast + c2 • pZero) (Pi.single i 1)|
      ≤ ∑ i : Fin (τ + 1),
          (c1 * |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) (Fin.last τ)| +
            c2 * |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) 0|) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = c1 * (∑ i : Fin (τ + 1), |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) (Fin.last τ)|) +
          c2 * (∑ i : Fin (τ + 1), |(Pi.single i (1 : ℝ) : Fin (τ + 1) → ℝ) 0|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = c1 + c2 := by rw [hsum_single (Fin.last τ), hsum_single 0]; ring

/-- Derivative of `t ↦ bevHoltSurv α β t * t` away from the denominator singularity. -/
theorem hasDerivAt_bevHoltSurv_mul_id {α β x : ℝ} (hden : 1 + α + β * x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ bevHoltSurv α β t * t) ((1 + α) / (1 + α + β * x) ^ 2) x := by
  have h := (hasDerivAt_bevHoltSurv hden).mul (hasDerivAt_id x)
  refine h.congr_deriv ?_
  change -β / (1 + α + β * x) ^ 2 * x + bevHoltSurv α β x * 1 = (1 + α) / (1 + α + β * x) ^ 2
  rw [bevHoltSurv_apply]
  field_simp [hden]
  ring

/-- Derivative of `t ↦ bhImmRate a b K D C τ t * t` away from the denominator singularity. -/
theorem hasDerivAt_bhImmRate_mul_id (a b K D C : ℝ) (τ : ℕ) {x : ℝ}
    (hden : D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ bhImmRate a b K D C τ t * t)
      (D ^ 2 * growthRate a b K τ * (1 + D) ^ (τ + 1) /
        (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x) ^ 2) x := by
  have hfun : (fun t : ℝ ↦ bhImmRate a b K D C τ t * t) =
      fun t : ℝ ↦ (D * growthRate a b K τ * t) /
        (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * t) := by
    ext t
    rw [bhImmRate_apply, bhImmSurv_apply]
    ring
  rw [hfun]
  have hnum : HasDerivAt (fun t : ℝ ↦ D * growthRate a b K τ * t) (D * growthRate a b K τ) x := by
    simpa using (hasDerivAt_id x).const_mul (D * growthRate a b K τ)
  have hdenom : HasDerivAt
      (fun t : ℝ ↦ D * (1 + D) ^ (τ + 1) +
        ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * t)
      (((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * t)
        (((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ) x := by
      simpa using (hasDerivAt_id x).const_mul (((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ)
    simpa using h1.const_add (D * (1 + D) ^ (τ + 1))
  exact (hnum.div hdenom hden).congr_deriv (by ring)

/-- Fréchet derivative of `bhBHStep` at any constant vector `fun _ ↦ x` away from the two
denominator singularities. -/
theorem hasFDerivAt_bhBHStep_diag {a b K D C α β : ℝ} (τ : ℕ) {x : ℝ}
    (hden1 : 1 + α + β * x ≠ 0)
    (hden2 : D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x ≠ 0) :
    HasFDerivAt (bhBHStep a b K D C α β τ)
      (((1 + α) / (1 + α + β * x) ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ) +
        (D ^ 2 * growthRate a b K τ * (1 + D) ^ (τ + 1) /
          (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x) ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0)
      (fun _ ↦ x) := by
  let pLast : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ)
  let pZero : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0
  have h1 : HasFDerivAt
      (fun y : Fin (τ + 1) → ℝ ↦ bevHoltSurv α β (y (Fin.last τ)) * y (Fin.last τ))
      (((1 + α) / (1 + α + β * x) ^ 2) • pLast) (fun _ ↦ x) := by
    have hc := (hasDerivAt_bevHoltSurv_mul_id hden1).comp_hasFDerivAt
      (fun _ : Fin (τ + 1) ↦ x) (pLast.hasFDerivAt (x := fun _ ↦ x))
    exact hc.congr_fderiv (by ext v; simp [pLast, smul_eq_mul])
  have h2 : HasFDerivAt (fun y : Fin (τ + 1) → ℝ ↦ bhImmRate a b K D C τ (y 0) * y 0)
      ((D ^ 2 * growthRate a b K τ * (1 + D) ^ (τ + 1) /
        (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x) ^ 2) •
        pZero) (fun _ ↦ x) := by
    have hc := (hasDerivAt_bhImmRate_mul_id a b K D C τ hden2).comp_hasFDerivAt
      (fun _ : Fin (τ + 1) ↦ x) (pZero.hasFDerivAt (x := fun _ ↦ x))
    exact hc.congr_fderiv (by ext v; simp [pZero, smul_eq_mul])
  change HasFDerivAt (fun y : Fin (τ + 1) → ℝ ↦
    bevHoltSurv α β (y (Fin.last τ)) * y (Fin.last τ) + bhImmRate a b K D C τ (y 0) * y 0) _ _
  exact h1.add h2

/-- Fréchet derivative of `bhBHStep` at `0 : Fin (τ + 1) → ℝ` when `0 < D` and `0 < α`. -/
theorem hasFDerivAt_bhBHStep_zero (a b K : ℝ) {D : ℝ} (hD : 0 < D) (C : ℝ) {α : ℝ} (hα : 0 < α)
    (β : ℝ) (τ : ℕ) :
    HasFDerivAt (bhBHStep a b K D C α β τ)
      ((1 / (1 + α)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ) +
        (growthRate a b K τ / (1 + D) ^ (τ + 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0)
      0 := by
  have h1α : 1 + α + β * (0 : ℝ) ≠ 0 := by linarith
  have hpow : 0 < (1 + D) ^ (τ + 1) := pow_pos (by linarith) (τ + 1)
  have hDpow : D * (1 + D) ^ (τ + 1) +
      ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * (0 : ℝ) ≠ 0 := by
    rw [mul_zero, add_zero]
    exact (mul_pos hD hpow).ne'
  have hf := hasFDerivAt_bhBHStep_diag (a := a) (b := b) (K := K) (D := D) (C := C)
    (α := α) (β := β) τ h1α hDpow
  have hc1 : (1 + α) / (1 + α + β * (0 : ℝ)) ^ 2 = 1 / (1 + α) := by
    have h1 : (1 + α : ℝ) ≠ 0 := by linarith
    simp only [mul_zero, add_zero]
    field_simp [h1]
  have hc2 : D ^ 2 * growthRate a b K τ * (1 + D) ^ (τ + 1) /
      (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * (0 : ℝ)) ^ 2 =
      growthRate a b K τ / (1 + D) ^ (τ + 1) := by
    simp only [mul_zero, add_zero]
    field_simp [hD.ne', hpow.ne']
  rw [hc1, hc2] at hf
  exact hf

/-- Strict extinction threshold (`T2N0`, strict inequality case): when `0 < D`, `0 < α`,
`0 ≤ growthRate a b K τ`, and `growthRate a b K τ / (1 + D) ^ (τ + 1) < 1 - 1 / (1 + α)`, the
trivial equilibrium `0` is locally asymptotically stable under `delayStateMap (bhBHStep ...)`. -/
theorem bhBH_zero_las_of_lt {a b K D : ℝ} (hD : 0 < D) (C : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hlt : growthRate a b K τ / (1 + D) ^ (τ + 1) < 1 - 1 / (1 + α)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (Dynamics.delayStateMap (bhBHStep a b K D C α β τ)) 0 := by
  let pLast : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ)
  let pZero : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0
  let p₀ : ℝ := 1 / (1 + α)
  let m₀ : ℝ := growthRate a b K τ / (1 + D) ^ (τ + 1)
  let L : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ := p₀ • pLast + m₀ • pZero
  have hF : HasFDerivAt (bhBHStep a b K D C α β τ) L (fun _ : Fin (τ + 1) ↦ (0 : ℝ)) :=
    hasFDerivAt_bhBHStep_zero a b K hD C hα β τ
  have hp₀_nn : 0 ≤ p₀ := by dsimp [p₀]; positivity
  have hm₀_nn : 0 ≤ m₀ := div_nonneg hg (pow_nonneg (by linarith) (τ + 1))
  have hle : ∑ i : Fin (τ + 1), |L (Pi.single i 1)| ≤ p₀ + m₀ :=
    sum_abs_proj_pair_le hp₀_nn hm₀_nn
  have hsum : ∑ i : Fin (τ + 1), |L (Pi.single i 1)| < 1 :=
    hle.trans_lt (add_lt_of_lt_sub_left hlt)
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStateMap_of_sum_abs_lt_one
    (bhBHStep_zero a b K D C α β τ) hF hsum

/-- Relative local asymptotic stability of `0` in `nonnegOrthant τ` under the strict extinction
threshold (`T2N0`, strict inequality case). -/
theorem bhBH_zero_lasIn_of_lt {a b K D : ℝ} (hD : 0 < D) (C : ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hlt : growthRate a b K τ / (1 + D) ^ (τ + 1) < 1 - 1 / (1 + α)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (Dynamics.delayStateMap (bhBHStep a b K D C α β τ)) (nonnegOrthant τ) 0 :=
  (bhBH_zero_las_of_lt hD C hα β hg hlt).isDiscreteLocallyAsymptoticallyStableIn (nonnegOrthant τ)

/-- Nonexpansive box bound `‖(delayStateMap (bhBHStep ...))^[n] x‖ ≤ ‖x‖` on `nonnegOrthant τ`
whenever `growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α)`. -/
theorem norm_iterate_delayStateMap_bhBHStep_le {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 ≤ β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hle : growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α))
    {x : Fin (τ + 1) → ℝ} (hx : x ∈ nonnegOrthant τ) (n : ℕ) :
    ‖(Dynamics.delayStateMap (bhBHStep a b K D C α β τ))^[n] x‖ ≤ ‖x‖ := by
  let mBar : ℝ := growthRate a b K τ / (1 + D) ^ (τ + 1)
  have hp_nn : ∀ z ≥ 0, 0 ≤ bevHoltSurv α β z := fun _ hz ↦ (bevHoltSurv_pos hα hβ hz).le
  have hp_le : ∀ z ≥ 0, bevHoltSurv α β z ≤ bevHoltSurv α β 0 := fun z hz ↦ by
    rw [bevHoltSurv_zero, bevHoltSurv_apply]
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hm_nn : ∀ z ≥ 0, 0 ≤ bhImmRate a b K D C τ z :=
    fun _ hz ↦ mul_nonneg (bhImmSurv_pos hD hC τ hg hz).le hg
  have hm_le : ∀ z ≥ 0, bhImmRate a b K D C τ z ≤ mBar := fun z hz ↦ by
    rw [bhImmRate_apply, mul_comm]
    calc growthRate a b K τ * bhImmSurv a b K D C τ z
        ≤ growthRate a b K τ * (1 / (1 + D) ^ (τ + 1)) :=
          mul_le_mul_of_nonneg_left (bhImmSurv_le_zero hD hC τ hg hz) hg
      _ = mBar := by rw [mul_one_div]
  have hsum : bevHoltSurv α β 0 + mBar ≤ 1 := by
    rw [bevHoltSurv_zero]
    exact add_le_of_le_sub_left hle
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty x ≤ ‖x‖ := by
    refine Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ ?_
    exact (le_abs_self (x i)).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
  rw [Dynamics.iterate_delayStateMap_eq_delayOrbit]
  change |delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ x (n + i.1)| ≤ ‖x‖
  have hnn : 0 ≤ delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ x (n + i.1) :=
    delayOrbitOf_bhBHStep_nonneg hD hC hα hβ hg hx (n + i.1)
  rw [abs_of_nonneg hnn]
  exact (delayOrbitOf_le_initMax_of_add_le_one hp_nn hp_le hm_nn hm_le hsum hx (n + i.1)).trans
    hsup_le

/-- Lyapunov stability of `0` relative to `nonnegOrthant τ` whenever
`growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α)`. -/
theorem bhBH_zero_lyapunovStableIn_of_le {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 ≤ β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hle : growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α)) :
    Dynamics.IsDiscreteLyapunovStableIn
      (Dynamics.delayStateMap (bhBHStep a b K D C α β τ)) (nonnegOrthant τ) 0 := by
  rw [Dynamics.isDiscreteLyapunovStableIn_iff_norm]
  intro ε hε
  refine ⟨ε, hε, fun x hx hx_norm n ↦ ?_⟩
  rw [sub_zero] at hx_norm ⊢
  exact (norm_iterate_delayStateMap_bhBHStep_le hD hC hα hβ hg hle hx n).trans_lt hx_norm

/-- Lyapunov stability of `0` relative to `nonnegOrthant τ` at the critical threshold
`growthRate a b K τ / (1 + D) ^ (τ + 1) = 1 - 1 / (1 + α)` (`T2N0`, equality case). -/
theorem bhBH_zero_lyapunovStableIn_of_eq {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 ≤ β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (heq : growthRate a b K τ / (1 + D) ^ (τ + 1) = 1 - 1 / (1 + α)) :
    Dynamics.IsDiscreteLyapunovStableIn
      (Dynamics.delayStateMap (bhBHStep a b K D C α β τ)) (nonnegOrthant τ) 0 :=
  bhBH_zero_lyapunovStableIn_of_le hD hC hα hβ hg heq.le

end ExtinctionStability

/-! ### 4. Global asymptotic stability of `0` under `growthRate/(1+D)^(τ+1) ≤ 1 - 1/(1+α)` -/

section ExtinctionGAS

/-- Global asymptotic stability of `0` on `nonnegOrthant τ` for the BH-BH model whenever
`growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α)`. -/
theorem bhBH_zero_gas_of_le {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (hα : 0 < α)
    (hβ : 0 < β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hle : growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α)) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (Dynamics.delayStateMap (bhBHStep a b K D C α β τ)) (nonnegOrthant τ) 0 := by
  refine ⟨bhBH_zero_lyapunovStableIn_of_le hD hC hα hβ.le hg hle, fun init hinit ↦ ?_⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty init
  let I : Set ℝ := Set.Icc 0 M
  have hM_nn : 0 ≤ M := (hinit 0).trans (Finset.le_sup' init (Finset.mem_univ (0 : Fin (τ + 1))))
  have h0_mem : (0 : ℝ) ∈ I := ⟨le_rfl, hM_nn⟩
  have hI_sub : I ⊆ Set.Ici (0 : ℝ) := Set.Icc_subset_Ici_self
  have hpi_sub : (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ I) ⊆
      Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ici (0 : ℝ) :=
    Set.pi_mono fun _ _ ↦ hI_sub
  have hcont : ContinuousOn (bhBHStep a b K D C α β τ)
      (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ I) :=
    (continuousOn_bhBHStep_pi_Ici hD hC hα hβ τ hg).mono hpi_sub
  have hmono : MonotoneOn (bhBHStep a b K D C α β τ)
      (Set.pi Set.univ fun _ : Fin (τ + 1) ↦ I) :=
    (monotoneOn_bhBHStep_pi_Ici hD hC hα hβ τ hg).mono hpi_sub
  have hfix : bhBHStep a b K D C α β τ (fun _ ↦ 0) = 0 := bhBHStep_zero a b K D C α β τ
  have hdiag : ∀ u ∈ I, u ≠ 0 →
      (u - 0) * (bhBHStep a b K D C α β τ (fun _ ↦ u) - u) < 0 := by
    intro u hu hu0
    have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hbh : bevHoltSurv α β u < 1 / (1 + α) := by
      simp only [bevHoltSurv_apply]
      exact one_div_lt_one_div_of_lt (by linarith) (by nlinarith)
    have himm : bhImmRate a b K D C τ u ≤ growthRate a b K τ / (1 + D) ^ (τ + 1) := by
      rw [bhImmRate_apply, div_eq_mul_one_div, mul_comm (growthRate a b K τ)]
      exact mul_le_mul_of_nonneg_right (bhImmSurv_le_zero hD hC τ hg hu.1) hg
    have hsum : bevHoltSurv α β u + bhImmRate a b K D C τ u < 1 := by linarith
    have hstep_lt : bhBHStep a b K D C α β τ (fun _ ↦ u) - u < 0 := by
      rw [bhBHStep_apply]
      nlinarith
    rw [sub_zero]
    exact mul_neg_of_pos_of_neg hu_pos hstep_lt
  have hinit_I : ∀ i : Fin (τ + 1), init i ∈ I :=
    fun i ↦ ⟨hinit i, Finset.le_sup' init (Finset.mem_univ i)⟩
  have htend_orbit :
      Tendsto (Dynamics.delayOrbit (bhBHStep a b K D C α β τ) init) atTop (𝓝 0) :=
    Dynamics.tendsto_delayOrbit_of_monotone (Nat.succ_pos τ) Set.ordConnected_Icc h0_mem
      hcont hmono hfix hdiag hinit_I
  exact (tendsto_delayStateMap_iff_tendsto_delayOrbit_of_step
    (bhBHStep a b K D C α β τ) init 0).mpr htend_orbit

/-- Scalar orbit convergence `delayOrbitOf ... init → 0` under `growthRate / (1 + D)^(τ+1) ≤
1 - 1 / (1 + α)`. -/
theorem delayOrbitOf_bhBHStep_tendsto_zero_of_le {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hle : growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α))
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nonnegOrthant τ) :
    Tendsto (delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ init) atTop (𝓝 0) :=
  (tendsto_delayStateMap_iff_tendsto_delayOrbit (bevHoltSurv α β) (bhImmRate a b K D C) τ
    init 0).mp ((bhBH_zero_gas_of_le hD hC hα hβ hg hle).tendsto hinit)

end ExtinctionGAS

/-! ### 5. Positive equilibrium local and global asymptotic stability (`thm:GASNstarBH`) -/

section PositiveEquilibriumGAS

/-- Fréchet derivative of `bhBHStep` at the constant positive equilibrium state
`fun _ ↦ bhBHEquil a b K D C α β τ`. -/
theorem hasFDerivAt_bhBHStep_posEquil {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 < growthRate a b K τ)
    (hlt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)) :
    let xstar := bhBHEquil a b K D C α β τ
    let denom2 := D * (1 + D) ^ (τ + 1) +
      ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * xstar
    HasFDerivAt (bhBHStep a b K D C α β τ)
      (((1 + α) / (1 + α + β * xstar) ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ) +
        (D ^ 2 * growthRate a b K τ * (1 + D) ^ (τ + 1) / denom2 ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0)
      (fun _ ↦ xstar) := by
  intro xstar denom2
  have hx_pos : 0 < xstar := bhBHEquil_pos hD hC hα hβ τ hg hlt
  have hden1 : 1 + α + β * xstar ≠ 0 := by nlinarith
  have hden2 : denom2 ≠ 0 := (bhImmDenom_pos hD hC.le τ hg.le hx_pos.le).ne'
  exact hasFDerivAt_bhBHStep_diag τ hden1 hden2

/-- Exact Clark $\ell^1$ contraction estimate at the positive equilibrium `bhBHEquil`:
the sum of the two partial derivatives is strictly bounded above by
`1 - β * xstar / (1 + α + β * xstar) ^ 2 < 1`. -/
theorem bhBH_posEquil_clark_bound {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 < growthRate a b K τ)
    (hlt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)) :
    let xstar := bhBHEquil a b K D C α β τ
    let denom2 := D * (1 + D) ^ (τ + 1) +
      ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * xstar
    let c1 := (1 + α) / (1 + α + β * xstar) ^ 2
    let c2 := D ^ 2 * growthRate a b K τ * (1 + D) ^ (τ + 1) / denom2 ^ 2
    0 < c1 ∧ 0 < c2 ∧
      c1 + c2 < 1 - β * xstar / (1 + α + β * xstar) ^ 2 ∧
      c1 + c2 < 1 := by
  intro xstar denom2 c1 c2
  have hx_pos : 0 < xstar := bhBHEquil_pos hD hC hα hβ τ hg hlt
  have hden1_pos : 0 < 1 + α + β * xstar := by nlinarith
  have hden2_pos : 0 < denom2 := bhImmDenom_pos hD hC.le τ hg.le hx_pos.le
  have hpow : 1 < (1 + D) ^ (τ + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero τ)
  have hc1_pos : 0 < c1 := by dsimp [c1]; positivity
  have hc2_pos : 0 < c2 := div_pos (by positivity) (sq_pos_of_pos hden2_pos)
  have hfix : bhBHStep a b K D C α β τ (fun _ ↦ xstar) = xstar :=
    (bhBHStep_diag_eq_iff_of_cond hD hC hα hβ τ hg hlt hx_pos.le).mpr (Or.inr rfl)
  have heq_rates : bevHoltSurv α β xstar + bhImmRate a b K D C τ xstar = 1 := by
    rw [bhBHStep_apply] at hfix
    have hmul : (bevHoltSurv α β xstar + bhImmRate a b K D C τ xstar - 1) * xstar = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h0 | hx0
    · linarith
    · exact absurd hx0 hx_pos.ne'
  have himm_eq : D * growthRate a b K τ / denom2 = 1 - 1 / (1 + α + β * xstar) := by
    rw [bevHoltSurv_apply, bhImmRate_apply, bhImmSurv_apply] at heq_rates
    have hrew : D / denom2 * growthRate a b K τ = D * growthRate a b K τ / denom2 := by ring
    linarith
  have himm_pos : 0 < D * growthRate a b K τ / denom2 := div_pos (mul_pos hD hg) hden2_pos
  have hfrac_lt : D * (1 + D) ^ (τ + 1) / denom2 < 1 := by
    rw [div_lt_one hden2_pos]
    have hextra : 0 < ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * xstar :=
      mul_pos (mul_pos (mul_pos (sub_pos.mpr hpow) hC) hg) hx_pos
    exact lt_add_of_pos_right (D * (1 + D) ^ (τ + 1)) hextra
  have hc2_eq : c2 = (D * (1 + D) ^ (τ + 1) / denom2) * (D * growthRate a b K τ / denom2) := by
    dsimp only [c2]
    field_simp [hden2_pos.ne']
  have hc2_lt : c2 < 1 - 1 / (1 + α + β * xstar) := by
    rw [hc2_eq, ← himm_eq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hfrac_lt himm_pos
  have hid : c1 + (1 - 1 / (1 + α + β * xstar)) =
      1 - β * xstar / (1 + α + β * xstar) ^ 2 := by
    dsimp [c1]
    field_simp [hden1_pos.ne']
    ring
  have hsub_pos : 0 < β * xstar / (1 + α + β * xstar) ^ 2 := by positivity
  refine ⟨hc1_pos, hc2_pos, by linarith, by linarith⟩

/-- Local asymptotic stability of the unique positive equilibrium `fun _ ↦ bhBHEquil ...` when
`1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)`. -/
theorem bhBH_posEquil_las {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C) (hα : 0 < α)
    (hβ : 0 < β) (τ : ℕ) (hg : 0 < growthRate a b K τ)
    (hlt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (Dynamics.delayStateMap (bhBHStep a b K D C α β τ))
      (fun _ ↦ bhBHEquil a b K D C α β τ) := by
  let xstar := bhBHEquil a b K D C α β τ
  let denom2 := D * (1 + D) ^ (τ + 1) +
    ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * xstar
  let c1 := (1 + α) / (1 + α + β * xstar) ^ 2
  let c2 := D ^ 2 * growthRate a b K τ * (1 + D) ^ (τ + 1) / denom2 ^ 2
  let pLast : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) (Fin.last τ)
  let pZero : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0
  let L : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ := c1 • pLast + c2 • pZero
  obtain ⟨hc1_pos, hc2_pos, _, hclark⟩ := bhBH_posEquil_clark_bound hD hC hα hβ τ hg hlt
  have hF : HasFDerivAt (bhBHStep a b K D C α β τ) L (fun _ ↦ xstar) :=
    hasFDerivAt_bhBHStep_posEquil hD hC hα hβ τ hg hlt
  have hx_pos : 0 < xstar := bhBHEquil_pos hD hC hα hβ τ hg hlt
  have hfix : bhBHStep a b K D C α β τ (fun _ ↦ xstar) = xstar :=
    (bhBHStep_diag_eq_iff_of_cond hD hC hα hβ τ hg hlt hx_pos.le).mpr (Or.inr rfl)
  have hle : ∑ i : Fin (τ + 1), |L (Pi.single i 1)| ≤ c1 + c2 :=
    sum_abs_proj_pair_le hc1_pos.le hc2_pos.le
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStateMap_of_sum_abs_lt_one
    hfix hF (hle.trans_lt hclark)

/-- Instability of `0` relative to `nonnegOrthant τ` when
`1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)`. -/
theorem bhBH_zero_unstable_of_gt {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (hα : 0 < α)
    (hβ : 0 < β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hgt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn
        (Dynamics.delayStateMap (bhBHStep a b K D C α β τ)) (nonnegOrthant τ) 0 := by
  let p₀ : ℝ := 1 / (1 + α)
  let m₀ : ℝ := growthRate a b K τ / (1 + D) ^ (τ + 1)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hm₀_pos : 0 < m₀ := by
    have h1 : 0 < 1 - 1 / (1 + α) := by
      have : 1 / (1 + α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    exact h1.trans hgt
  have hpm_gt : 1 < p₀ + m₀ := lt_add_of_sub_left_lt hgt
  let η : ℝ := min ((p₀ + m₀ - 1) / 3) (min (p₀ / 2) (m₀ / 2))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (half_pos hp₀_pos) (half_pos hm₀_pos))
  let q : ℝ := (p₀ - η) + (m₀ - η)
  have hq_gt_one : 1 < q := by
    have hη_le : η ≤ (p₀ + m₀ - 1) / 3 := min_le_left _ _
    dsimp [q]; linarith
  have hp_cont0 : ContinuousAt (bevHoltSurv α β) 0 := continuousAt_bevHoltSurv_zero hα β
  have hm_cont0 : ContinuousWithinAt (bhImmRate a b K D C τ) (Set.Ici 0) 0 :=
    continuousOn_bhImmRate_Ici hD hC τ hg 0 (Set.mem_Ici.mpr le_rfl)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhds_iff.mp
    (hp_cont0 (Ioo_mem_nhds (by rw [bevHoltSurv_zero]; linarith : p₀ - η < bevHoltSurv α β 0)
      (by rw [bevHoltSurv_zero]; linarith : bevHoltSurv α β 0 < p₀ + η)))
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.mem_nhdsWithin_iff.mp
    (hm_cont0 (Ioo_mem_nhds
      (by rw [bhImmRate_zero a b K hD C τ]; linarith : m₀ - η < bhImmRate a b K D C τ 0)
      (by rw [bhImmRate_zero a b K hD C τ]; linarith : bhImmRate a b K D C τ 0 < m₀ + η)))
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos hε₂_pos
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := (Dynamics.isDiscreteLyapunovStableIn_iff_norm.mp hstab) ε₀ hε₀_pos
  let c : ℝ := min δ ε₀ / 2
  have hc_pos : 0 < c := half_pos (lt_min hδ_pos hε₀_pos)
  let x₀ : Fin (τ + 1) → ℝ := fun _ ↦ c
  have hx₀_mem : x₀ ∈ nonnegOrthant τ := fun _ ↦ hc_pos.le
  have hx₀_norm : ‖x₀ - 0‖ < δ := by
    rw [sub_zero]
    have hle : ‖x₀‖ ≤ c := (pi_norm_le_iff_of_nonneg hc_pos.le).mpr fun _ ↦ by
      simp [x₀, Real.norm_eq_abs, abs_of_nonneg hc_pos.le]
    dsimp [c] at hle; linarith [min_le_left δ ε₀]
  let y : ℕ → ℝ := delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ x₀
  have hy_nn : ∀ n : ℕ, 0 ≤ y n := delayOrbitOf_bhBHStep_nonneg hD hC hα hβ.le hg hx₀_mem
  have hy_lt : ∀ n : ℕ, y n < ε₀ := fun n ↦ by
    have hnorm := hδ x₀ hx₀_mem hx₀_norm n
    rw [sub_zero] at hnorm
    have hy_eq : y n = (Dynamics.delayStateMap (bhBHStep a b K D C α β τ))^[n] x₀ 0 := by
      have hiter := Dynamics.iterate_delayStateMap_eq_delayOrbit (bhBHStep a b K D C α β τ) x₀ n 0
      rw [Fin.val_zero, add_zero,
        show bhBHStep a b K D C α β τ = delayStep (bevHoltSurv α β) (bhImmRate a b K D C) τ from
          funext (bhBHStep_def a b K D C α β τ)] at hiter
      exact (delayOrbitOf_apply (bevHoltSurv α β) (bhImmRate a b K D C) τ x₀ n).trans hiter.symm
    have hle : y n ≤ ‖(Dynamics.delayStateMap (bhBHStep a b K D C α β τ))^[n] x₀‖ := by
      let z : Fin (τ + 1) → ℝ := (Dynamics.delayStateMap (bhBHStep a b K D C α β τ))^[n] x₀
      change y n ≤ ‖z‖
      rw [hy_eq]
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm z (0 : Fin (τ + 1)))
    exact hle.trans_lt hnorm
  have hp_lo : ∀ n : ℕ, p₀ - η ≤ bevHoltSurv α β (y n) := fun n ↦ by
    have hdist : dist (y n) 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy_nn n)]
      exact (hy_lt n).trans_le (min_le_left ε₁ ε₂)
    exact (hε₁ (Metric.mem_ball.mpr hdist)).1.le
  have hm_lo : ∀ n : ℕ, m₀ - η ≤ bhImmRate a b K D C τ (y n) := fun n ↦ by
    have hdist : dist (y n) 0 < ε₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy_nn n)]
      exact (hy_lt n).trans_le (min_le_right ε₁ ε₂)
    exact (hε₂ ⟨Metric.mem_ball.mpr hdist, hy_nn n⟩).1.le
  have hblock : ∀ k : ℕ, ∀ r : ℕ, k * (τ + 1) ≤ r → q ^ k * c ≤ y r := by
    intro k
    induction k with
    | zero =>
      intro r h0r
      clear h0r
      rw [pow_zero, one_mul]
      induction r using Nat.strong_induction_on with
      | ind r ihr =>
        by_cases hr : r < τ + 1
        · change c ≤ delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ x₀ r
          rw [delayOrbitOf_lt _ _ _ _ hr]
        · have hrm : r = (r - (τ + 1)) + (τ + 1) := by omega
          have hstep := delayOrbitOf_add (bevHoltSurv α β) (bhImmRate a b K D C) τ x₀ (r - (τ + 1))
          rw [← hrm] at hstep
          change y r = bevHoltSurv α β (y (r - (τ + 1) + τ)) * y (r - (τ + 1) + τ) +
            bhImmRate a b K D C τ (y (r - (τ + 1))) * y (r - (τ + 1)) at hstep
          have ih1 : c ≤ y (r - (τ + 1) + τ) := ihr (r - (τ + 1) + τ) (by omega)
          have ih2 : c ≤ y (r - (τ + 1)) := ihr (r - (τ + 1)) (by omega)
          have h1 : (p₀ - η) * c ≤
              bevHoltSurv α β (y (r - (τ + 1) + τ)) * y (r - (τ + 1) + τ) :=
            mul_le_mul (hp_lo _) ih1 hc_pos.le (bevHoltSurv_pos hα hβ.le (hy_nn _)).le
          have h2 : (m₀ - η) * c ≤ bhImmRate a b K D C τ (y (r - (τ + 1))) * y (r - (τ + 1)) :=
            mul_le_mul (hm_lo _) ih2 hc_pos.le
              (mul_nonneg (bhImmSurv_pos hD hC τ hg (hy_nn _)).le hg)
          have hqc : c ≤ q * c := by nlinarith
          linarith
    | succ k ih =>
      intro r hr
      have hmul_eq : (k + 1) * (τ + 1) = k * (τ + 1) + (τ + 1) := by ring
      rw [hmul_eq] at hr
      let n : ℕ := r - (τ + 1)
      have hn1 : k * (τ + 1) ≤ n := by omega
      have hn2 : k * (τ + 1) ≤ n + τ := by omega
      have hrm : r = n + (τ + 1) := by omega
      have hstep := delayOrbitOf_add (bevHoltSurv α β) (bhImmRate a b K D C) τ x₀ n
      rw [← hrm] at hstep
      change y r = bevHoltSurv α β (y (n + τ)) * y (n + τ) +
        bhImmRate a b K D C τ (y n) * y n at hstep
      have hpow_nn : 0 ≤ q ^ k * c := mul_nonneg (pow_nonneg (zero_lt_one.trans hq_gt_one).le k)
        hc_pos.le
      have h1 : (p₀ - η) * (q ^ k * c) ≤ bevHoltSurv α β (y (n + τ)) * y (n + τ) :=
        mul_le_mul (hp_lo _) (ih (n + τ) hn2) hpow_nn (bevHoltSurv_pos hα hβ.le (hy_nn _)).le
      have h2 : (m₀ - η) * (q ^ k * c) ≤ bhImmRate a b K D C τ (y n) * y n :=
        mul_le_mul (hm_lo _) (ih n hn1) hpow_nn
          (mul_nonneg (bhImmSurv_pos hD hC τ hg (hy_nn _)).le hg)
      calc q ^ (k + 1) * c = q * (q ^ k * c) := by rw [pow_succ']; ring
        _ = (p₀ - η) * (q ^ k * c) + (m₀ - η) * (q ^ k * c) := by dsimp [q]; ring
        _ ≤ bevHoltSurv α β (y (n + τ)) * y (n + τ) + bhImmRate a b K D C τ (y n) * y n :=
            add_le_add h1 h2
        _ = y r := hstep.symm
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop
    (ε₀ / c)).exists
  have hbig : ε₀ < q ^ K * c := (div_lt_iff₀ hc_pos).mp hK
  have hle : q ^ K * c ≤ y (K * (τ + 1)) := hblock K (K * (τ + 1)) le_rfl
  linarith [hy_lt (K * (τ + 1))]

/-- Unconditional Lyapunov instability of `0` when
`1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)`. -/
theorem bhBH_zero_not_lyapunovStable_of_gt {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) {τ : ℕ} (hg : 0 ≤ growthRate a b K τ)
    (hgt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)) :
    ¬ Dynamics.IsDiscreteLyapunovStable
        (Dynamics.delayStateMap (bhBHStep a b K D C α β τ)) 0 :=
  fun h ↦ bhBH_zero_unstable_of_gt hD hC hα hβ hg hgt (h.isDiscreteLyapunovStableIn _)

/-- Global asymptotic stability of `fun _ ↦ bhBHEquil a b K D C α β τ` in `nontrivialNonneg τ`
(`thm:GASNstarBH`) whenever `1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)`. -/
theorem bhBH_posEquil_gas {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C) (hα : 0 < α)
    (hβ : 0 < β) (τ : ℕ) (hg : 0 < growthRate a b K τ)
    (hlt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (Dynamics.delayStateMap (bhBHStep a b K D C α β τ))
      (nontrivialNonneg τ)
      (fun _ ↦ bhBHEquil a b K D C α β τ) := by
  refine ⟨(bhBH_posEquil_las hD hC hα hβ τ hg hlt).isDiscreteLyapunovStable
      |>.isDiscreteLyapunovStableIn (nontrivialNonneg τ), fun init hinit ↦ ?_⟩
  let xstar := bhBHEquil a b K D C α β τ
  have hx_pos : 0 < xstar := bhBHEquil_pos hD hC hα hβ τ hg hlt
  have hfix : bhBHStep a b K D C α β τ (fun _ ↦ xstar) = xstar :=
    (bhBHStep_diag_eq_iff_of_cond hD hC hα hβ τ hg hlt hx_pos.le).mpr (Or.inr rfl)
  have heq_rates : bhImmRate a b K D C τ xstar = 1 - bevHoltSurv α β xstar := by
    rw [bhBHStep_apply] at hfix
    have hmul : (bevHoltSurv α β xstar + bhImmRate a b K D C τ xstar - 1) * xstar = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h0 | hx0
    · linarith
    · exact absurd hx0 hx_pos.ne'
  have hp_anti : StrictAntiOn (bevHoltSurv α β) (Set.Ioi 0) :=
    (isMatureSurvival_bevHoltSurv hα hβ).strictAntiOn_Ioi
  have hm_anti : StrictAntiOn (bhImmRate a b K D C τ) (Set.Ici 0) :=
    bhImmRate_strictAntiOn hD hC τ hg
  have hdiag : ∀ u ∈ Set.Ioi (0 : ℝ), u ≠ xstar →
      (u - xstar) * (bhBHStep a b K D C α β τ (fun _ ↦ u) - u) < 0 := by
    intro u hu hu_ne
    have hu_pos : 0 < u := hu
    have hrew : bhBHStep a b K D C α β τ (fun _ ↦ u) - u =
        (bhImmRate a b K D C τ u - (1 - bevHoltSurv α β u)) * u := by
      rw [bhBHStep_apply]
      ring
    rw [hrew]
    rcases lt_or_gt_of_ne hu_ne with hlt_u | hgt_u
    · have hp_lt : bevHoltSurv α β xstar < bevHoltSurv α β u := hp_anti hu_pos hx_pos hlt_u
      have hm_lt : bhImmRate a b K D C τ xstar < bhImmRate a b K D C τ u :=
        hm_anti hu_pos.le hx_pos.le hlt_u
      have hpos : 0 < bhImmRate a b K D C τ u - (1 - bevHoltSurv α β u) := by linarith
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt_u) (mul_pos hpos hu_pos)
    · have hp_lt : bevHoltSurv α β u < bevHoltSurv α β xstar := hp_anti hx_pos hu_pos hgt_u
      have hm_lt : bhImmRate a b K D C τ u < bhImmRate a b K D C τ xstar :=
        hm_anti hx_pos.le hu_pos.le hgt_u
      have hneg : bhImmRate a b K D C τ u - (1 - bevHoltSurv α β u) < 0 := by linarith
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt_u) (mul_neg_of_neg_of_pos hneg hu_pos)
  let y : ℕ → ℝ := Dynamics.delayOrbit (bhBHStep a b K D C α β τ) init
  have hinit_pos : ∀ j < τ + 1, y (2 * τ + 1 + j) ∈ Set.Ioi (0 : ℝ) := by
    intro j hj
    change 0 < delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ init (2 * τ + 1 + j)
    exact delayOrbitOf_bhBHStep_pos_of_nontrivial hD hC.le hα hβ.le hg hinit (by omega)
  have hrec : ∀ n ≥ 2 * τ + 1,
      y (n + (τ + 1)) = bhBHStep a b K D C α β τ fun i ↦ y (n + i.1) :=
    fun n _ ↦ Dynamics.delayOrbit_add (bhBHStep a b K D C α β τ) init n
  have htend : Tendsto y atTop (𝓝 xstar) :=
    Dynamics.tendsto_of_eventually_monotone_delay (Nat.succ_pos τ) Set.ordConnected_Ioi hx_pos
      (continuousOn_bhBHStep_pi_Ioi hD hC.le hα hβ τ hg.le)
      (monotoneOn_bhBHStep_pi_Ioi hD hC.le hα hβ τ hg.le)
      hfix hdiag hinit_pos hrec
  exact (tendsto_delayStateMap_iff_tendsto_delayOrbit_of_step
    (bhBHStep a b K D C α β τ) init xstar).mpr htend

/-- Global asymptotic stability of `fun _ ↦ bhBHEquil a b K D C α β τ` on `posOrthant τ`. -/
theorem bhBH_posEquil_gas_posOrthant {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C) (hα : 0 < α)
    (hβ : 0 < β) (τ : ℕ) (hg : 0 < growthRate a b K τ)
    (hlt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (Dynamics.delayStateMap (bhBHStep a b K D C α β τ))
      (posOrthant τ)
      (fun _ ↦ bhBHEquil a b K D C α β τ) :=
  (bhBH_posEquil_gas hD hC hα hβ τ hg hlt).mono (posOrthant_subset_nontrivialNonneg τ)

/-- Scalar orbit convergence `delayOrbitOf ... init → bhBHEquil ...` from any nontrivial
nonnegative initial history when `1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)`. -/
theorem delayOrbitOf_bhBHStep_tendsto_posEquil_of_lt {a b K D C α β : ℝ} (hD : 0 < D)
    (hC : 0 < C) (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 < growthRate a b K τ)
    (hlt : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1))
    {init : Fin (τ + 1) → ℝ} (hinit : init ∈ nontrivialNonneg τ) :
    Tendsto (delayOrbitOf (bevHoltSurv α β) (bhImmRate a b K D C) τ init) atTop
      (𝓝 (bhBHEquil a b K D C α β τ)) :=
  (tendsto_delayStateMap_iff_tendsto_delayOrbit (bevHoltSurv α β) (bhImmRate a b K D C) τ
    init (bhBHEquil a b K D C α β τ)).mp
    ((bhBH_posEquil_gas hD hC hα hβ τ hg hlt).tendsto hinit)

end PositiveEquilibriumGAS

/-! ### 6. Ricker–Ricker trivial-equilibrium Jacobian and non-period-doubling (`thm:RR_PD`) -/

section RickerRickerNoPeriodDoubling

/-- Jacobian matrix of `rickerRickerMap a b K α β D C τ` at the trivial equilibrium `0`, covering
uniformly both `τ = 0` (where the `1 × 1` entry is `exp (-α) + exp (-D) * growthRate a b K 0`)
and positive delays `τ ≥ 1`. -/
noncomputable def rickerRickerZeroJacobian (a b K α D : ℝ) (τ : ℕ) :
    Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℝ :=
  Matrix.of fun i j ↦
    if τ = 0 then
      Real.exp (-α) + Real.exp (-D) * growthRate a b K 0
    else if i.1 = 0 then
      (if j.1 = 0 then Real.exp (-α) else 0) + (if j.1 = τ then Real.exp (-D) else 0)
    else if i.1 = 1 then
      if j.1 = 0 then growthRate a b K τ * Real.exp (-D) else 0
    else
      if j.1 + 1 = i.1 then Real.exp (-D) else 0

/-- Definitional characterization of `rickerRickerZeroJacobian`. -/
theorem rickerRickerZeroJacobian_def (a b K α D : ℝ) (τ : ℕ) :
    rickerRickerZeroJacobian a b K α D τ =
      Matrix.of fun i j ↦
        if τ = 0 then
          Real.exp (-α) + Real.exp (-D) * growthRate a b K 0
        else if i.1 = 0 then
          (if j.1 = 0 then Real.exp (-α) else 0) + (if j.1 = τ then Real.exp (-D) else 0)
        else if i.1 = 1 then
          if j.1 = 0 then growthRate a b K τ * Real.exp (-D) else 0
        else
          if j.1 + 1 = i.1 then Real.exp (-D) else 0 := rfl

/-- Entrywise evaluation formula for `rickerRickerZeroJacobian`. -/
@[simp, grind =]
theorem rickerRickerZeroJacobian_apply (a b K α D : ℝ) (τ : ℕ) (i j : Fin (τ + 1)) :
    rickerRickerZeroJacobian a b K α D τ i j =
      if τ = 0 then
        Real.exp (-α) + Real.exp (-D) * growthRate a b K 0
      else if i.1 = 0 then
        (if j.1 = 0 then Real.exp (-α) else 0) + (if j.1 = τ then Real.exp (-D) else 0)
      else if i.1 = 1 then
        if j.1 = 0 then growthRate a b K τ * Real.exp (-D) else 0
      else
        if j.1 + 1 = i.1 then Real.exp (-D) else 0 := rfl

/-- Zero-delay specialization (`1 × 1` entry) of `rickerRickerZeroJacobian`. -/
theorem rickerRickerZeroJacobian_zero_delay (a b K α D : ℝ) (i j : Fin 1) :
    rickerRickerZeroJacobian a b K α D 0 i j =
      Real.exp (-α) + Real.exp (-D) * growthRate a b K 0 := by
  simp

private lemma hasDerivAt_rickerSurv_mul_id_zero (α β : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rickerSurv α β t * t) (Real.exp (-α)) 0 := by
  refine ((hasDerivAt_rickerSurv α β 0).mul (hasDerivAt_id 0)).congr_deriv ?_
  simp [rickerSurv_apply]

private lemma hasDerivAt_rickerCohortStep_zero (D C : ℝ) :
    HasDerivAt (rickerCohortStep D C) (Real.exp (-D)) 0 :=
  (hasDerivAt_rickerCohortStep D C 0).congr_deriv (by simp)

private lemma hasDerivAt_rickerCohortStep_mul_const_zero (D C c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rickerCohortStep D C (c * t)) (c * Real.exp (-D)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h0 : HasDerivAt (rickerCohortStep D C) (Real.exp (-D)) (c * 0) := by
    simpa using hasDerivAt_rickerCohortStep_zero D C
  exact (h0.comp (0 : ℝ) hlin).congr_deriv (by ring)

private lemma sum_ite_val_mul {τ : ℕ} {R : Type*} [Semiring R] (m : ℕ) (k : Fin (τ + 1))
    (hm : k.1 = m) (c : R) (v : Fin (τ + 1) → R) :
    ∑ j : Fin (τ + 1), (if j.1 = m then c else 0) * v j = c * v k := by
  refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ k) h)).trans (by simp [hm])
  have hne : j.1 ≠ m := fun h ↦ hj (Fin.ext (h.trans hm.symm))
  simp [hne]

private lemma hasFDerivAt_rickerSurv_zero_coord {τ : ℕ} (α β : ℝ) :
    HasFDerivAt (fun x : Fin (τ + 1) → ℝ ↦ rickerSurv α β (x 0) * x 0)
      (Real.exp (-α) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0) 0 := by
  let p0 : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) 0
  have hc := (hasDerivAt_rickerSurv_mul_id_zero α β).comp_hasFDerivAt (0 : Fin (τ + 1) → ℝ)
    (p0.hasFDerivAt (x := 0))
  exact hc.congr_fderiv (by ext v; simp [p0, smul_eq_mul])

private lemma hasFDerivAt_rickerCohortStep_coord {τ : ℕ} (D C c : ℝ) (k : Fin (τ + 1)) :
    HasFDerivAt (fun x : Fin (τ + 1) → ℝ ↦ rickerCohortStep D C (c * x k))
      ((c * Real.exp (-D)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) k) 0 := by
  let pk : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) k
  have hc := (hasDerivAt_rickerCohortStep_mul_const_zero D C c).comp_hasFDerivAt
    (0 : Fin (τ + 1) → ℝ) (pk.hasFDerivAt (x := 0))
  exact hc.congr_fderiv (by ext v; simp [pk, smul_eq_mul])

/-- Fréchet differentiability of `rickerRickerMap a b K α β D C τ` at `0 : Fin (τ + 1) → ℝ`,
with Fréchet derivative equal to `(Matrix.mulVecLin (rickerRickerZeroJacobian a b K α D τ))`
uniformly for all `τ : ℕ` (including `τ = 0`). -/
theorem hasFDerivAt_rickerRickerMap_zero (a b K α β D C : ℝ) (τ : ℕ) :
    HasFDerivAt (rickerRickerMap a b K α β D C τ)
      (Matrix.mulVecLin (rickerRickerZeroJacobian a b K α D τ)).toContinuousLinearMap 0 := by
  let J := rickerRickerZeroJacobian a b K α D τ
  let M : (Fin (τ + 1) → ℝ) →L[ℝ] (Fin (τ + 1) → ℝ) :=
    (Matrix.mulVecLin J).toContinuousLinearMap
  let pProj : Fin (τ + 1) → (Fin (τ + 1) → ℝ) →L[ℝ] ℝ := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (τ + 1) ↦ ℝ) k
  change HasFDerivAt (rickerRickerMap a b K α β D C τ) M 0
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  have hproj : ∀ L : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ,
      (∀ v : Fin (τ + 1) → ℝ, (J *ᵥ v) i = L v) → (pProj i).comp M = L := fun L hL ↦ by
    ext v; exact hL v
  by_cases hτ : τ = 0
  · subst hτ
    have hfun : (fun x : Fin 1 → ℝ ↦ rickerRickerMap a b K α β D C 0 x i) =
        fun x ↦ rickerSurv α β (x 0) * x 0 +
          rickerCohortStep D C (growthRate a b K 0 * x 0) :=
      funext fun x ↦ rickerRickerMap_zero_delay a b K α β D C x i
    have hcomp : (pProj i).comp M =
        Real.exp (-α) • pProj 0 + (growthRate a b K 0 * Real.exp (-D)) • pProj 0 := by
      refine hproj _ fun v ↦ ?_
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      simp only [J, rickerRickerZeroJacobian_zero_delay, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, pProj, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [hfun, hcomp]
    exact (hasFDerivAt_rickerSurv_zero_coord α β).add
      (hasFDerivAt_rickerCohortStep_coord D C (growthRate a b K 0) 0)
  · by_cases hi0 : i.1 = 0
    · have hfun : (fun x : Fin (τ + 1) → ℝ ↦ rickerRickerMap a b K α β D C τ x i) =
          fun x ↦ rickerSurv α β (x 0) * x 0 +
            rickerCohortStep D C (1 * x (Fin.last τ)) := by
        ext x; rw [rickerRickerMap_apply]; simp [hτ, hi0]
      have hcomp : (pProj i).comp M =
          Real.exp (-α) • pProj 0 + (1 * Real.exp (-D)) • pProj (Fin.last τ) := by
        refine hproj _ fun v ↦ ?_
        simp only [Matrix.mulVec, dotProduct, J, rickerRickerZeroJacobian_apply, hτ, ↓reduceIte,
          hi0, add_mul, Finset.sum_add_distrib]
        have hs1 := sum_ite_val_mul 0 (0 : Fin (τ + 1)) (Fin.val_zero _) (Real.exp (-α)) v
        have hs2 := sum_ite_val_mul τ (Fin.last τ) (Fin.val_last τ) (Real.exp (-D)) v
        rw [hs1, hs2]; simp [pProj, smul_eq_mul]
      rw [hfun, hcomp]
      exact (hasFDerivAt_rickerSurv_zero_coord α β).add
        (hasFDerivAt_rickerCohortStep_coord D C 1 (Fin.last τ))
    · by_cases hi1 : i.1 = 1
      · have hfun : (fun x : Fin (τ + 1) → ℝ ↦ rickerRickerMap a b K α β D C τ x i) =
            fun x ↦ rickerCohortStep D C (growthRate a b K τ * x 0) := by
          ext x; rw [rickerRickerMap_apply]; simp [hτ, hi1]
        have hcomp : (pProj i).comp M = (growthRate a b K τ * Real.exp (-D)) • pProj 0 := by
          refine hproj _ fun v ↦ ?_
          rw [Matrix.mulVec, dotProduct]
          simp_rw [J, rickerRickerZeroJacobian_apply]
          simp only [hτ, ↓reduceIte, hi0]; simp only [hi1, ↓reduceIte]
          rw [sum_ite_val_mul 0 (0 : Fin (τ + 1)) (Fin.val_zero _)
            (growthRate a b K τ * Real.exp (-D)) v]
          simp [pProj, smul_eq_mul]
        rw [hfun, hcomp]
        exact hasFDerivAt_rickerCohortStep_coord D C (growthRate a b K τ) 0
      · let k : Fin (τ + 1) := ⟨i.1 - 1, by omega⟩
        have hfun : (fun x : Fin (τ + 1) → ℝ ↦ rickerRickerMap a b K α β D C τ x i) =
            fun x ↦ rickerCohortStep D C (1 * x k) := by
          ext x; rw [rickerRickerMap_apply]; simp [hτ, hi0, hi1]; rfl
        have hcomp : (pProj i).comp M = (1 * Real.exp (-D)) • pProj k := by
          refine hproj _ fun v ↦ ?_
          simp only [Matrix.mulVec, dotProduct, J, rickerRickerZeroJacobian_apply, hτ, ↓reduceIte,
            hi0, hi1]
          have hcond : ∀ j : Fin (τ + 1), (j.1 + 1 = i.1) ↔ (j.1 = k.1) := fun j ↦ by
            dsimp [k]; omega
          simp_rw [hcond]; rw [sum_ite_val_mul k.1 k rfl (Real.exp (-D)) v]
          simp [pProj, smul_eq_mul]
        rw [hfun, hcomp]
        exact hasFDerivAt_rickerCohortStep_coord D C 1 k

private lemma eq_zero_of_rickerRickerZeroJacobian_mulVec_neg_one
    {a b K α D : ℝ} {τ : ℕ} (hτ : Even τ) (hg : 0 ≤ growthRate a b K τ)
    {v : Fin (τ + 1) → ℂ}
    (hv : (rickerRickerZeroJacobian a b K α D τ).map (algebraMap ℝ ℂ) *ᵥ v = (-1 : ℂ) • v) :
    v = 0 := by
  let J := rickerRickerZeroJacobian a b K α D τ
  let Jℂ : Matrix (Fin (τ + 1)) (Fin (τ + 1)) ℂ := J.map (algebraMap ℝ ℂ)
  change Jℂ *ᵥ v = (-1 : ℂ) • v at hv
  by_cases hτ0 : τ = 0
  · subst hτ0
    have h0 := congrFun hv 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h0
    simp only [Jℂ, Matrix.map_apply, J, rickerRickerZeroJacobian_zero_delay,
      Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, neg_one_mul] at h0
    have hcoef_eq :
        ((1 + Real.exp (-α) + Real.exp (-D) * growthRate a b K 0 : ℝ) : ℂ) * v 0 = 0 := by
      simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul] at h0 ⊢
      linear_combination h0
    have hcoef_pos : 0 < 1 + Real.exp (-α) + Real.exp (-D) * growthRate a b K 0 := by
      have hg0 : 0 ≤ growthRate a b K 0 := by simpa using hg
      positivity
    have hv0 : v 0 = 0 :=
      (mul_eq_zero.mp hcoef_eq).resolve_left (Complex.ofReal_ne_zero.mpr hcoef_pos.ne')
    ext i; fin_cases i; exact hv0
  · have hτ_pos : 1 ≤ τ := Nat.pos_of_ne_zero hτ0
    let E : ℂ := (Real.exp (-D) : ℂ)
    let G : ℂ := (growthRate a b K τ : ℂ)
    have hv_rec : ∀ m : ℕ, 1 ≤ m → (hm : m < τ + 1) →
        v ⟨m, hm⟩ = (-1 : ℂ) ^ m * E ^ m * G * v 0 := by
      intro m
      induction m with
      | zero => intro hm0; omega
      | succ m ih =>
        intro _ hm
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
        · let i₁ : Fin (τ + 1) := ⟨1, hm⟩
          have h1 := congrFun hv i₁
          have hi₁_0 : i₁.1 ≠ 0 := by dsimp [i₁]; omega
          have hi₁_1 : i₁.1 = 1 := rfl
          have hsum : (Jℂ *ᵥ v) i₁ = (G * E) * v 0 := by
            rw [Matrix.mulVec, dotProduct]
            simp_rw [Jℂ, Matrix.map_apply, J, rickerRickerZeroJacobian_apply]
            simp only [hτ0, ↓reduceIte, hi₁_0]
            simp only [hi₁_1, ↓reduceIte, Complex.coe_algebraMap]
            have hite : ∀ j : Fin (τ + 1),
                ((if j.1 = 0 then growthRate a b K τ * Real.exp (-D) else 0 : ℝ) : ℂ) =
                  if j.1 = 0 then G * E else 0 := fun j ↦ by split_ifs <;> simp [G, E]
            simp_rw [hite]
            exact sum_ite_val_mul 0 (0 : Fin (τ + 1)) (Fin.val_zero _)
              (G * E) v
          have hneg : ((-1 : ℂ) • v) i₁ = -v i₁ := by simp
          rw [hsum, hneg] at h1
          have hvi : v i₁ = -(G * E * v 0) := by linear_combination h1
          calc v i₁ = -(G * E * v 0) := hvi
            _ = (-1 : ℂ) ^ 1 * E ^ 1 * G * v 0 := by ring
        · let i : Fin (τ + 1) := ⟨m + 1, hm⟩
          let k : Fin (τ + 1) := ⟨m, by omega⟩
          have hi_0 : i.1 ≠ 0 := by dsimp [i]; omega
          have hi_1 : i.1 ≠ 1 := by dsimp [i]; omega
          have hi_row := congrFun hv i
          have hsum : (Jℂ *ᵥ v) i = E * v k := by
            simp only [Jℂ, Matrix.mulVec, dotProduct, Matrix.map_apply, J,
              rickerRickerZeroJacobian_apply, hτ0, ↓reduceIte, hi_0, hi_1, Complex.coe_algebraMap]
            have hite : ∀ j : Fin (τ + 1),
                ((if j.1 + 1 = i.1 then Real.exp (-D) else 0 : ℝ) : ℂ) =
                  if j.1 = k.1 then E else 0 := fun j ↦ by
              have hcond : (j.1 + 1 = i.1) ↔ (j.1 = k.1) := by dsimp [i, k]; omega
              simp only [hcond]; split_ifs <;> simp [E]
            simp_rw [hite]; exact sum_ite_val_mul k.1 k rfl E v
          have hneg : ((-1 : ℂ) • v) i = -v i := by simp
          rw [hsum, hneg] at hi_row
          have hvi : v i = -(E * v k) := by linear_combination hi_row
          rw [hvi, ih hm_pos (by omega), pow_succ, pow_succ]; ring
    have hlast : v (Fin.last τ) = E ^ τ * G * v 0 := by
      have hrec := hv_rec τ hτ_pos (Nat.lt_succ_self τ)
      have hlast_eq : (Fin.last τ : Fin (τ + 1)) = ⟨τ, Nat.lt_succ_self τ⟩ := rfl
      rw [hlast_eq, hrec, hτ.neg_one_pow, one_mul]
    have h0 := congrFun hv 0
    have hsum0 : (Jℂ *ᵥ v) 0 = (Real.exp (-α) : ℂ) * v 0 + E * v (Fin.last τ) := by
      simp only [Jℂ, Matrix.mulVec, dotProduct, Matrix.map_apply, J,
        rickerRickerZeroJacobian_apply, hτ0, ↓reduceIte, Fin.val_zero, Complex.coe_algebraMap]
      have hsplit : ∀ j : Fin (τ + 1),
          (((if j.1 = 0 then Real.exp (-α) else 0) +
              (if j.1 = τ then Real.exp (-D) else 0) : ℝ) : ℂ) * v j =
            (if j.1 = 0 then (Real.exp (-α) : ℂ) else 0) * v j +
              (if j.1 = τ then E else 0) * v j := fun j ↦ by
        split_ifs <;> simp [E]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [sum_ite_val_mul 0 (0 : Fin (τ + 1)) (Fin.val_zero _) (Real.exp (-α) : ℂ) v,
        sum_ite_val_mul τ (Fin.last τ) (Fin.val_last τ) E v]
    have hneg0 : ((-1 : ℂ) • v) 0 = -v 0 := by simp
    rw [hsum0, hneg0, hlast] at h0
    have h0_eq : (Real.exp (-α) : ℂ) * v 0 +
        (Real.exp (-D) : ℂ) * ((Real.exp (-D) : ℂ) ^ τ * (growthRate a b K τ : ℂ) * v 0) =
        -v 0 := h0
    have hcoef_eq :
        ((1 + Real.exp (-α) + Real.exp (-D) ^ (τ + 1) * growthRate a b K τ : ℝ) : ℂ) * v 0 =
          0 := by
      simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [pow_succ']; linear_combination h0_eq
    have hcoef_pos :
        0 < 1 + Real.exp (-α) + Real.exp (-D) ^ (τ + 1) * growthRate a b K τ := by positivity
    have hv0 : v 0 = 0 :=
      (mul_eq_zero.mp hcoef_eq).resolve_left (Complex.ofReal_ne_zero.mpr hcoef_pos.ne')
    ext i
    rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi_pos
    · have hi_eq : i = 0 := Fin.ext hi0.symm
      rw [hi_eq, hv0, Pi.zero_apply]
    · have hrec := hv_rec i.1 hi_pos i.isLt
      have hi_eq : i = ⟨i.1, i.isLt⟩ := rfl
      rw [hi_eq, hrec, hv0, mul_zero, Pi.zero_apply]

/-- When `Even τ` and `0 ≤ growthRate a b K τ`, `-1` is neither a real eigenvalue, nor a complex
eigenvalue, nor a root (over `ℝ` or `ℂ`) of the characteristic polynomial of
`rickerRickerZeroJacobian a b K α D τ`. -/
theorem rickerRickerZeroJacobian_not_eigenvalue_neg_one_of_nonneg
    (a b K α D : ℝ) {τ : ℕ} (hτ : Even τ) (hg : 0 ≤ growthRate a b K τ) :
    let J := rickerRickerZeroJacobian a b K α D τ
    (∀ v : Fin (τ + 1) → ℝ, v ≠ 0 → J *ᵥ v ≠ (-1 : ℝ) • v) ∧
      (∀ v : Fin (τ + 1) → ℂ, v ≠ 0 → J.map (algebraMap ℝ ℂ) *ᵥ v ≠ (-1 : ℂ) • v) ∧
      Polynomial.aeval (-1 : ℝ) J.charpoly ≠ 0 ∧
      Polynomial.aeval (-1 : ℂ) J.charpoly ≠ 0 := by
  intro J
  have hℂ : ∀ v : Fin (τ + 1) → ℂ, v ≠ 0 → J.map (algebraMap ℝ ℂ) *ᵥ v ≠ (-1 : ℂ) • v :=
    fun v hv hmul ↦ hv (eq_zero_of_rickerRickerZeroJacobian_mulVec_neg_one hτ hg hmul)
  have hℝ : ∀ v : Fin (τ + 1) → ℝ, v ≠ 0 → J *ᵥ v ≠ (-1 : ℝ) • v := by
    intro v hv hmul
    let vℂ : Fin (τ + 1) → ℂ := fun i ↦ (v i : ℂ)
    have hvℂ_ne : vℂ ≠ 0 := fun h0 ↦ hv (by
      ext i; exact Complex.ofReal_eq_zero.mp (congrFun h0 i))
    have hmulℂ : J.map (algebraMap ℝ ℂ) *ᵥ vℂ = (-1 : ℂ) • vℂ := by
      ext i
      have hi := congrFun hmul i
      have hcast : ((J *ᵥ v) i : ℂ) = (((-1 : ℝ) • v) i : ℂ) := congrArg (algebraMap ℝ ℂ) hi
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, vℂ, Complex.coe_algebraMap] using hcast
    exact hℂ vℂ hvℂ_ne hmulℂ
  have hcharℂ : Polynomial.aeval (-1 : ℂ) J.charpoly ≠ 0 := by
    intro hroot
    have hdet : (Matrix.scalar (Fin (τ + 1)) (-1 : ℂ) - J.map (algebraMap ℝ ℂ)).det = 0 := by
      rw [← Matrix.eval_charpoly (J.map (algebraMap ℝ ℂ)) (-1), Matrix.charpoly_map]
      change (J.charpoly.map (algebraMap ℝ ℂ)).eval (-1) = 0
      rwa [Polynomial.eval_map_algebraMap]
    obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hmul : J.map (algebraMap ℝ ℂ) *ᵥ v = (-1 : ℂ) • v := by
      have hscal : Matrix.scalar (Fin (τ + 1)) (-1 : ℂ) *ᵥ v = (-1 : ℂ) • v := by
        rw [Matrix.scalar_apply]; ext i; rw [Matrix.mulVec_diagonal]; rfl
      rw [Matrix.sub_mulVec, hscal, sub_eq_zero] at hzero
      exact hzero.symm
    exact hℂ v hv hmul
  have hcharℝ : Polynomial.aeval (-1 : ℝ) J.charpoly ≠ 0 := by
    intro hroot
    have hrootℂ : Polynomial.aeval (-1 : ℂ) J.charpoly = 0 := by
      rw [show (-1 : ℂ) = algebraMap ℝ ℂ (-1 : ℝ) by simp, Polynomial.aeval_algebraMap_apply]
      change algebraMap ℝ ℂ (Polynomial.aeval (-1 : ℝ) J.charpoly) = 0
      rw [hroot, map_zero]
    exact hcharℂ hrootℂ
  exact ⟨hℝ, hℂ, hcharℝ, hcharℂ⟩

/-- Under `0 ≤ b`, `0 < K`, `b * Real.exp (-K) < a`, and `Even τ`, `-1` is neither a real/complex
eigenvalue nor a characteristic-polynomial root of `rickerRickerZeroJacobian a b K α D τ`. -/
theorem rickerRickerZeroJacobian_not_eigenvalue_neg_one
    {a b K : ℝ} (hb : 0 ≤ b) (hK : 0 < K) (hab : b * Real.exp (-K) < a)
    (α D : ℝ) {τ : ℕ} (hτ : Even τ) :
    let J := rickerRickerZeroJacobian a b K α D τ
    (∀ v : Fin (τ + 1) → ℝ, v ≠ 0 → J *ᵥ v ≠ (-1 : ℝ) • v) ∧
      (∀ v : Fin (τ + 1) → ℂ, v ≠ 0 → J.map (algebraMap ℝ ℂ) *ᵥ v ≠ (-1 : ℂ) • v) ∧
      Polynomial.aeval (-1 : ℝ) J.charpoly ≠ 0 ∧
      Polynomial.aeval (-1 : ℂ) J.charpoly ≠ 0 :=
  rickerRickerZeroJacobian_not_eigenvalue_neg_one_of_nonneg a b K α D hτ
    (growthRate_pos_of_nonneg hb hK hab (Nat.cast_nonneg τ)).le

/-- **No period-doubling bifurcation at the trivial equilibrium for even delay** (`thm:RR_PD`):
for fixed `0 ≤ b`, `0 < K`, `α, β, D, C : ℝ`, and `Even τ`, for every `a > 0` satisfying the
standing condition `b * Real.exp (-K) < a`, `0 < growthRate a b K τ`, `rickerRickerMap` preserves
`nonnegOrthant τ` and fixes `0`, `HasFDerivAt (rickerRickerMap ...) ... 0` holds, and `-1` is
neither a real/complex eigenvalue nor a root of the characteristic polynomial of the
linearization `rickerRickerZeroJacobian a b K α D τ`. -/
theorem rickerRicker_no_period_doubling_at_zero {b K : ℝ} (hb : 0 ≤ b) (hK : 0 < K)
    (α β D C : ℝ) {τ : ℕ} (hτ : Even τ) :
    ∀ a : ℝ, 0 < a → b * Real.exp (-K) < a →
      0 < growthRate a b K τ ∧
      rickerRickerMap a b K α β D C τ 0 = 0 ∧
      Set.MapsTo (rickerRickerMap a b K α β D C τ) (nonnegOrthant τ) (nonnegOrthant τ) ∧
      HasFDerivAt (rickerRickerMap a b K α β D C τ)
        (Matrix.mulVecLin (rickerRickerZeroJacobian a b K α D τ)).toContinuousLinearMap 0 ∧
      (∀ v : Fin (τ + 1) → ℝ, v ≠ 0 →
        rickerRickerZeroJacobian a b K α D τ *ᵥ v ≠ (-1 : ℝ) • v) ∧
      (∀ v : Fin (τ + 1) → ℂ, v ≠ 0 →
        (rickerRickerZeroJacobian a b K α D τ).map (algebraMap ℝ ℂ) *ᵥ v ≠ (-1 : ℂ) • v) ∧
      Polynomial.aeval (-1 : ℝ) (rickerRickerZeroJacobian a b K α D τ).charpoly ≠ 0 ∧
      Polynomial.aeval (-1 : ℂ) (rickerRickerZeroJacobian a b K α D τ).charpoly ≠ 0 := by
  intro a _ hab
  have hg : 0 < growthRate a b K τ := growthRate_pos_of_nonneg hb hK hab (Nat.cast_nonneg τ)
  obtain ⟨hℝ, hℂ, hcharℝ, hcharℂ⟩ :=
    rickerRickerZeroJacobian_not_eigenvalue_neg_one hb hK hab α D hτ
  exact ⟨hg, rickerRickerMap_zero a b K α β D C τ,
    fun _ hx ↦ rickerRickerMap_nonneg α β D C hg.le hx,
    hasFDerivAt_rickerRickerMap_zero a b K α β D C τ,
    hℝ, hℂ, hcharℝ, hcharℂ⟩

end RickerRickerNoPeriodDoubling

/-! ### 7. Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness jointly instantiating:
1. BH-BH extinction local and global asymptotic stability in the strict regime (`<`);
2. BH-BH critical extinction Lyapunov and global asymptotic stability in the equality regime (`=`);
3. BH-BH positive-equilibrium local and global asymptotic stability (with instability of `0`);
4. Ricker-Ricker non-period-doubling at `0` for even delays `τ = 0` and `τ = 2`. -/
theorem cohortModels_nonvacuity_witness :
    (Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (bhBHStep 1 1 1 1 1 1 1 1)) 0 ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (bhBHStep 1 1 1 1 1 1 1 1)) (nonnegOrthant 1) 0) ∧
    (Dynamics.IsDiscreteLyapunovStableIn
        (Dynamics.delayStateMap (bhBHStep (2 + Real.exp (-2)) 1 1 1 1 1 1 1))
        (nonnegOrthant 1) 0 ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (bhBHStep (2 + Real.exp (-2)) 1 1 1 1 1 1 1))
        (nonnegOrthant 1) 0) ∧
    (0 < bhBHEquil 4 1 1 1 1 1 1 1 ∧
      ¬ Dynamics.IsDiscreteLyapunovStableIn
          (Dynamics.delayStateMap (bhBHStep 4 1 1 1 1 1 1 1)) (nonnegOrthant 1) 0 ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (Dynamics.delayStateMap (bhBHStep 4 1 1 1 1 1 1 1))
        (fun _ ↦ bhBHEquil 4 1 1 1 1 1 1 1) ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (Dynamics.delayStateMap (bhBHStep 4 1 1 1 1 1 1 1))
        (nontrivialNonneg 1) (fun _ ↦ bhBHEquil 4 1 1 1 1 1 1 1)) ∧
    ((HasFDerivAt (rickerRickerMap 1 1 1 1 1 1 1 0)
        (Matrix.mulVecLin (rickerRickerZeroJacobian 1 1 1 1 1 0)).toContinuousLinearMap 0 ∧
      Polynomial.aeval (-1 : ℝ) (rickerRickerZeroJacobian 1 1 1 1 1 0).charpoly ≠ 0 ∧
      Polynomial.aeval (-1 : ℂ) (rickerRickerZeroJacobian 1 1 1 1 1 0).charpoly ≠ 0) ∧
    (HasFDerivAt (rickerRickerMap 1 1 1 1 1 1 1 2)
        (Matrix.mulVecLin (rickerRickerZeroJacobian 1 1 1 1 1 2)).toContinuousLinearMap 0 ∧
      Polynomial.aeval (-1 : ℝ) (rickerRickerZeroJacobian 1 1 1 1 1 2).charpoly ≠ 0 ∧
      Polynomial.aeval (-1 : ℂ) (rickerRickerZeroJacobian 1 1 1 1 1 2).charpoly ≠ 0)) := by
  have hexp1 : (1 : ℝ) * Real.exp (-1) < 1 := by
    have h : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hexp2_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos (-2)
  have hexp2_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hg1 : 0 < growthRate 1 1 1 (1 : ℕ) :=
    growthRate_pos zero_lt_one zero_lt_one hexp1 (Nat.cast_nonneg 1)
  have hlt1 : growthRate 1 1 1 (1 : ℕ) / (1 + 1 : ℝ) ^ ((1 : ℕ) + 1) < 1 - 1 / (1 + 1) := by
    rw [growthRate_apply, show (-1 : ℝ) * ((1 : ℕ) + 1) = -2 by norm_num]; norm_num; linarith
  have h1_gas := bhBH_zero_gas_of_le zero_lt_one zero_le_one zero_lt_one zero_lt_one hg1.le hlt1.le
  have h1_las := bhBH_zero_las_of_lt zero_lt_one 1 zero_lt_one 1 hg1.le hlt1
  have hg_eq : growthRate (2 + Real.exp (-2)) 1 1 (1 : ℕ) = 2 := by
    rw [growthRate_apply, show (-1 : ℝ) * ((1 : ℕ) + 1) = -2 by norm_num]; ring
  have h_eq : growthRate (2 + Real.exp (-2)) 1 1 (1 : ℕ) / (1 + 1 : ℝ) ^ ((1 : ℕ) + 1) =
      1 - 1 / (1 + 1) := by rw [hg_eq]; norm_num
  have h2_lyap := bhBH_zero_lyapunovStableIn_of_eq zero_lt_one zero_le_one zero_lt_one zero_le_one
    (by rw [hg_eq]; norm_num) h_eq
  have h2_gas := bhBH_zero_gas_of_le zero_lt_one zero_le_one zero_lt_one zero_lt_one
    (by rw [hg_eq]; norm_num) h_eq.le
  have hexp4 : (1 : ℝ) * Real.exp (-1) < 4 := by linarith
  have hg4 : 0 < growthRate 4 1 1 (1 : ℕ) :=
    growthRate_pos zero_lt_one zero_lt_one hexp4 (Nat.cast_nonneg 1)
  have hgt4 : 1 - 1 / (1 + 1 : ℝ) < growthRate 4 1 1 (1 : ℕ) / (1 + 1 : ℝ) ^ ((1 : ℕ) + 1) := by
    rw [growthRate_apply, show (-1 : ℝ) * ((1 : ℕ) + 1) = -2 by norm_num]; norm_num; linarith
  have h4_pos := bhBHEquil_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one 1 hg4 hgt4
  have h4_unst := bhBH_zero_unstable_of_gt zero_lt_one zero_le_one zero_lt_one zero_lt_one
    hg4.le hgt4
  have h4_las := bhBH_posEquil_las zero_lt_one zero_lt_one zero_lt_one zero_lt_one 1 hg4 hgt4
  have h4_gas := bhBH_posEquil_gas zero_lt_one zero_lt_one zero_lt_one zero_lt_one 1 hg4 hgt4
  obtain ⟨_, _, _, hf0, _, _, hcr0, hcc0⟩ :=
    rickerRicker_no_period_doubling_at_zero (b := 1) (K := 1) zero_le_one zero_lt_one
      1 1 1 1 (by decide : Even 0) 1 zero_lt_one hexp1
  obtain ⟨_, _, _, hf2, _, _, hcr2, hcc2⟩ :=
    rickerRicker_no_period_doubling_at_zero (b := 1) (K := 1) zero_le_one zero_lt_one
      1 1 1 1 (by decide : Even 2) 1 zero_lt_one hexp1
  exact ⟨⟨h1_las, h1_gas⟩, ⟨h2_lyap, h2_gas⟩, ⟨h4_pos, h4_unst, h4_las, h4_gas⟩,
    ⟨⟨hf0, hcr0, hcc0⟩, ⟨hf2, hcr2, hcc2⟩⟩⟩

end Witnesses

end Papers.arxiv_2507_18765
