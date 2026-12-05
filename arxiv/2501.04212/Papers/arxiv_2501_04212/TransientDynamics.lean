module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2501_04212.StationarySolutions

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transient Free-Boundary Dynamics, Global Well-Posedness, and Long-Time Behavior

This module formalizes Section 3 of Junde Wu, Hao Xu, and Yuehong Zhuang,
*Analysis of a nonlinear free boundary problem modeling the radial growth of two-layer tumors*
(`arXiv:2501.04212v1`):

- `canonicalNutrientProfile`, `canonicalNutrientProfile_isEllipticNutrientProfile`, and
  `eqOn_canonicalNutrientProfile_of_isElliptic`: the unique spatial elliptic nutrient profile at
  any `σ₀ < σ̄` and `R > 0`.
- `isTransientTumorSol_iff_ode_le` and `isTransientTumorSol_iff_ode_gt`: equivalence of
  `IsTransientTumorSol` with the reduced radial ODE `(3.2)` (`σ₀ < σ̄ ≤ σ_Q`) and `(3.3)`
  (`σ_Q < σ̄`).
- `thm3_1`: global existence, uniqueness, and lower bound of `(3.4)` under `(A1)`–`(A3)` and
  `σ₀ < σ̄`.
- `errata_thm3_1_eq3_4_counterexample` and `thm3_1_upper_bound_repaired`: concrete counterexample
  showing `(3.4)`'s upper bound fails when `σ₀ < σ̄ < σ_Q` and `g(σ̄) + ν < 0`, together with the
  unconditional and conditional sharp upper bounds.
- `thm3_2` and `thm3_2_exponential_convergence`: complete three-regime global asymptotic stability
  (`σ̄ ≤ σ̃`, `σ̃ < σ̄ ≤ σ^*`, `σ^* < σ̄`) and exponential convergence for all `σ̃ < σ̄`.
- `cor3_3_i`, `errata_cor3_3_ii_boundary_disproof`, `errata_cor3_3_ii_counterexample`, and
  `cor3_3_ii`: finite-time transition between one-layer and two-layer states, boundary
  disproof at `t = T` for the `R₀ < R_c` transition, and the sharp repaired transition result.

## Source correspondence

- `main.tex`, Section 3 (`(3.1)`–`(3.4)`, Corollary 3.3).

## Formalization Notes

- In `(3.4)`, the upper bound `R(t) ≤ R₀ e^{g(σ̄) t / 3}` fails under `(A1)`–`(A3)` when
  `σ₀ < σ̄ < σ_Q` and `g(σ̄) + ν < 0` (`errata_thm3_1_eq3_4_counterexample`); it holds
  unconditionally with exponent `max (-ν / 3) (g(σ̄) / 3)` and with `g(σ̄) / 3` whenever
  `0 ≤ g(σ̄) + ν` (`thm3_1_upper_bound_repaired`).
- In Corollary 3.3(ii), continuity of `R` implies `R(T) = R_c`, so the two-layer state `R(t) > R_c`
  holds on `(T, +∞)` rather than `[T, +∞)` (`errata_cor3_3_ii_boundary_disproof`, `cor3_3_ii`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Interval RealInnerProductSpace

namespace Papers.arxiv_2501_04212

/-! ### 1. Canonical Elliptic Nutrient Profile -/

/-- Canonical spatial elliptic nutrient profile at radius `R > 0` for `σ₀ < σ̄`: quiescent profile
`V(·, R)` for `σ̄ ≤ σ_Q`, one-layer proliferating profile `W(·, R)` for `σ_Q < σ̄` and `R ≤ R_c`,
and composite two-layer profile `Σ(·, ρ(R))` for `σ_Q < σ̄` and `R > R_c`. -/
noncomputable def canonicalNutrientProfile (f h : ℝ → ℝ) (σ₀ σQ σBar R r : ℝ) : ℝ :=
  if σBar ≤ σQ then quiescentProfile h σ₀ σBar R r
  else if R ≤ criticalRadius f σ₀ σQ σBar then oneLayerProfile f σ₀ σBar R r
  else twoLayerProfile f h σ₀ σQ (twoLayerCoreRadius f h σ₀ σQ σBar R) r

/-- Definitional unfolding of `canonicalNutrientProfile`. -/
theorem canonicalNutrientProfile_def (f h : ℝ → ℝ) (σ₀ σQ σBar R r : ℝ) :
    canonicalNutrientProfile f h σ₀ σQ σBar R r =
      if σBar ≤ σQ then quiescentProfile h σ₀ σBar R r
      else if R ≤ criticalRadius f σ₀ σQ σBar then oneLayerProfile f σ₀ σBar R r
      else twoLayerProfile f h σ₀ σQ (twoLayerCoreRadius f h σ₀ σQ σBar R) r := by rfl

/-- Branch formula for `canonicalNutrientProfile` when `σ̄ ≤ σ_Q`. -/
theorem canonicalNutrientProfile_of_le_sigmaQ (f h : ℝ → ℝ) {σ₀ σQ σBar R r : ℝ}
    (hle : σBar ≤ σQ) :
    canonicalNutrientProfile f h σ₀ σQ σBar R r = quiescentProfile h σ₀ σBar R r :=
  ite_eq_left hle

/-- Branch formula for `canonicalNutrientProfile` when `σ_Q < σ̄` and `R ≤ R_c`. -/
theorem canonicalNutrientProfile_of_le_criticalRadius (f h : ℝ → ℝ) {σ₀ σQ σBar R r : ℝ}
    (hQBar : σQ < σBar) (hR : R ≤ criticalRadius f σ₀ σQ σBar) :
    canonicalNutrientProfile f h σ₀ σQ σBar R r = oneLayerProfile f σ₀ σBar R r :=
  (ite_eq_right (not_le_of_gt hQBar)).trans (ite_eq_left hR)

/-- Branch formula for `canonicalNutrientProfile` when `σ_Q < σ̄` and `R_c < R`. -/
theorem canonicalNutrientProfile_of_gt_criticalRadius (f h : ℝ → ℝ) {σ₀ σQ σBar R r : ℝ}
    (hQBar : σQ < σBar) (hR : criticalRadius f σ₀ σQ σBar < R) :
    canonicalNutrientProfile f h σ₀ σQ σBar R r =
      twoLayerProfile f h σ₀ σQ (twoLayerCoreRadius f h σ₀ σQ σBar R) r :=
  (ite_eq_right (not_le_of_gt hQBar)).trans (ite_eq_right (not_le_of_gt hR))

/-- For any `(A1)`, `σ₀ < σ_Q`, `σ₀ < σ̄`, and `R > 0`, `canonicalNutrientProfile` is a valid
solution of the elliptic two-phase nutrient boundary value problem on `[0, R]`. -/
theorem canonicalNutrientProfile_isEllipticNutrientProfile {f h : ℝ → ℝ}
    {σ₀ σQ σBar R : ℝ} (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ)
    (hBar : σ₀ < σBar) (hR : 0 < R) :
    IsEllipticNutrientProfile f h σ₀ σQ σBar R
      (canonicalNutrientProfile f h σ₀ σQ σBar R) := by
  rcases le_or_gt σBar σQ with hle | hQBar
  · refine (quiescentProfile_isEllipticNutrientProfile_of_le hA1 hBar hle hR).congr hR.le
      fun r _ ↦ canonicalNutrientProfile_of_le_sigmaQ f h hle
  · rcases le_or_gt R (criticalRadius f σ₀ σQ σBar) with hR_le | hR_gt
    · have h0 : σQ ≤ quiescentProfile f σ₀ σBar R 0 := by
        simpa [oneLayerProfile_def] using
          (sigmaQ_le_oneLayerProfile_zero_iff hA1.isConsumptionRate_f hQ hQBar hR).mpr hR_le
      refine (quiescentProfile_f_isEllipticNutrientProfile hA1 hQ hQBar hR h0).congr hR.le
        fun r _ ↦ (canonicalNutrientProfile_of_le_criticalRadius f h hQBar hR_le).trans
          (oneLayerProfile_def f σ₀ σBar R r)
    · set ρ := twoLayerCoreRadius f h σ₀ σQ σBar R
      have hρ_pos : 0 < ρ := twoLayerCoreRadius_pos_of_gt hA1 hQ hQBar hR_gt
      have hρ_lt : ρ < R := twoLayerCoreRadius_lt_self hA1 hQ hQBar hR_gt.le
      have hBar_eq : twoLayerProfile f h σ₀ σQ ρ R = σBar := by
        rw [twoLayerProfile_of_gt f h σ₀ σQ hρ_lt]
        have h1 := twoLayerScaledProfile_at_one hA1 hQ hQBar hR_gt.le
        rwa [twoLayerScaledProfile_eq_proliferating, one_mul] at h1
      refine (twoLayerProfile_isEllipticNutrientProfile hA1 hQ hρ_pos hρ_lt hBar_eq).congr hR.le
        fun r _ ↦ canonicalNutrientProfile_of_gt_criticalRadius f h hQBar hR_gt

/-- Any solution `w` of the elliptic nutrient BVP on `[0, R]` (`R > 0`, `σ₀ < σ̄`) coincides with
`canonicalNutrientProfile` on `[0, R]`. -/
theorem eqOn_canonicalNutrientProfile_of_isElliptic {f h w : ℝ → ℝ}
    {σ₀ σQ σBar R : ℝ} (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ)
    (hBar : σ₀ < σBar) (hR : 0 < R)
    (hw : IsEllipticNutrientProfile f h σ₀ σQ σBar R w) :
    EqOn w (canonicalNutrientProfile f h σ₀ σQ σBar R) (Icc 0 R) := by
  have hclass := eqOn_of_isEllipticNutrientProfile hA1 hQ hBar hR hw
  rcases le_or_gt σBar σQ with hle | hQBar
  · intro r hr
    exact (hclass.1 hle).1 hr |>.trans (canonicalNutrientProfile_of_le_sigmaQ f h hle).symm
  · rcases le_or_gt σQ (w 0) with h0 | h0
    · have heq := (hclass.2.1 hQBar h0).1
      have hW0 : σQ ≤ oneLayerProfile f σ₀ σBar R 0 := by
        rw [oneLayerProfile_def, ← heq (left_mem_Icc.mpr hR.le)]; exact h0
      have hR_le : R ≤ criticalRadius f σ₀ σQ σBar :=
        (sigmaQ_le_oneLayerProfile_zero_iff hA1.isConsumptionRate_f hQ hQBar hR).mp hW0
      intro r hr
      exact (heq hr).trans <|
        (oneLayerProfile_def f σ₀ σBar R r).symm.trans
          (canonicalNutrientProfile_of_le_criticalRadius f h hQBar hR_le).symm
    · obtain ⟨⟨ρ, ⟨hρ_mem, hwρ⟩, _⟩, htwo⟩ := hclass.2.2 hQBar h0
      obtain ⟨heq, hBar_eq⟩ := htwo ρ hρ_mem hwρ
      have hProf : proliferatingProfile f h σ₀ σQ ρ R = σBar := by
        rwa [← twoLayerProfile_of_gt f h σ₀ σQ hρ_mem.2]
      have hshoot : twoLayerRadius f h σ₀ σQ σBar ρ = R := by
        rw [twoLayerRadius_def]
        exact (eq_shootRadius_of_eq hA1.isConsumptionRate_f hQ hQBar hρ_mem.1.le
          (quiescentFlux_nonneg_of hA1 hQ ρ hρ_mem.1.le) hρ_mem.2.le
          (by simpa [proliferatingProfile_def] using hProf)).symm
      have hρ_eq : ρ = twoLayerCoreRadius f h σ₀ σQ σBar R := by
        rw [← hshoot]; exact (twoLayerCoreRadius_twoLayerRadius hA1 hQ hQBar hρ_mem.1.le).symm
      have hR_gt : criticalRadius f σ₀ σQ σBar < R := by
        rw [← hshoot, ← twoLayerRadius_zero_eq (f := f) (h := h) σ₀ σQ σBar]
        exact strictMonoOn_twoLayerRadius hA1 hQ hQBar self_mem_Ici hρ_mem.1.le hρ_mem.1
      intro r hr
      exact (heq hr).trans <| by
        rw [hρ_eq]; exact (canonicalNutrientProfile_of_gt_criticalRadius f h hQBar hR_gt).symm

/-! ### 2. ODE Equivalences for `IsTransientTumorSol` -/

private lemma setIntegral_sq_mul_const_Ioc {ν R : ℝ} (hR : 0 < R) :
    ∫ r in Ioc 0 R, ν * r ^ 2 = ν / 3 * R ^ 3 := by
  have h1 : ∫ r in Ioc 0 R, ν * r ^ 2 = ∫ r in (0 : ℝ)..R, ν * r ^ 2 :=
    (intervalIntegral.integral_of_le hR.le).symm
  rw [h1, intervalIntegral.integral_const_mul, integral_pow]; ring

private lemma spatial_rhs_of_elliptic_le {f h g w : ℝ → ℝ} {σ₀ σQ σBar ν R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hBar : σ₀ < σBar)
    (hle : σBar ≤ σQ) (hR : 0 < R) (hw : IsEllipticNutrientProfile f h σ₀ σQ σBar R w) :
    ((∫ r in {r ∈ Ioo 0 R | σQ < w r}, g (w r) * r ^ 2) -
      (∫ r in {r ∈ Ioo 0 R | w r ≤ σQ}, ν * r ^ 2)) / R ^ 2 = -(ν / 3) * R := by
  have hle_Q := ((eqOn_of_isEllipticNutrientProfile hA1 hQ hBar hR hw).1 hle).2
  have hS1 : {r ∈ Ioo 0 R | σQ < w r} = ∅ := by
    ext r; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hr; exact (hle_Q r (Ioo_subset_Icc_self hr)).2
  have hS2 : {r ∈ Ioo 0 R | w r ≤ σQ} = Ioo 0 R := by
    ext r; simp only [mem_sep_iff, and_iff_left_iff_imp]
    intro hr; exact (hle_Q r (Ioo_subset_Icc_self hr)).2
  rw [hS1, hS2, setIntegral_empty, zero_sub,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, setIntegral_sq_mul_const_Ioc hR]
  field_simp [hR.ne']

/-- Reduction of `IsTransientTumorSol` in the quiescent regime `σ₀ < σ̄ ≤ σ_Q` to the linear
ODE `R'(t) = -(ν / 3) R(t)` on `(0, +∞)` and the quiescent spatial profile `V(·, R(t))`. -/
theorem isTransientTumorSol_iff_ode_le {f h : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σQ σBar ν R₀ : ℝ} {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hBar : σ₀ < σBar)
    (hle : σBar ≤ σQ) :
    IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R ↔
      (∀ t ∈ Ici (0 : ℝ), 0 < R t) ∧ ContinuousOn R (Ici 0) ∧ R 0 = R₀ ∧
        (∀ t ∈ Ici (0 : ℝ),
          EqOn (fun r ↦ σ r t) (quiescentProfile h σ₀ σBar (R t)) (Icc 0 (R t))) ∧
        ∀ t ∈ Ioi (0 : ℝ), HasDerivAt R (-(ν / 3) * R t) t := by
  refine ⟨fun hsol ↦ ?_, fun ⟨hRpos, hcont, h0, heq, hode⟩ ↦ ?_⟩
  · refine ⟨hsol.R_pos, hsol.continuousOn_R, hsol.R_zero, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact ((eqOn_of_isEllipticNutrientProfile hA1 hQ hBar (hsol.R_pos t ht)
        (hsol.nutrient_profile t ht)).1 hle).1
    · have ht0 : t ∈ Ici (0 : ℝ) := ht.le
      have hrhs := spatial_rhs_of_elliptic_le (g := g) (ν := ν) hA1 hQ hBar hle
        (hsol.R_pos t ht0) (hsol.nutrient_profile t ht0)
      simpa only [hrhs] using hsol.radius_ode t ht
  · have hell : ∀ t ∈ Ici (0 : ℝ),
        IsEllipticNutrientProfile f h σ₀ σQ σBar (R t) (fun r ↦ σ r t) := fun t ht ↦
      (quiescentProfile_isEllipticNutrientProfile_of_le hA1 hBar hle (hRpos t ht)).congr
        (hRpos t ht).le (heq t ht)
    refine ⟨hRpos, hcont, h0, hell, fun t ht ↦ ?_⟩
    have ht0 : t ∈ Ici (0 : ℝ) := ht.le
    have hrhs := spatial_rhs_of_elliptic_le (g := g) (ν := ν) hA1 hQ hBar hle
      (hRpos t ht0) (hell t ht0)
    rw [hrhs]
    exact hode t ht

private lemma isTransientTumorSol_eq_exp_of_le {f h g : ℝ → ℝ}
    {σ₀ σQ σBar ν R₀ : ℝ} {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hBar : σ₀ < σBar)
    (hle : σBar ≤ σQ) (hsol : IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R) :
    ∀ t ∈ Ici (0 : ℝ), R t = R₀ * Real.exp (-(ν / 3) * t) := by
  have hode := ((isTransientTumorSol_iff_ode_le g hA1 hQ hBar hle).mp hsol).2.2.2.2
  let φ : ℝ → ℝ := fun t ↦ R t * Real.exp (ν / 3 * t)
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    hsol.continuousOn_R.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)
      ).continuousOn)
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt φ 0 t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (ν / 3 * s))
        (Real.exp (ν / 3 * t) * (ν / 3)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (ν / 3)).exp
    exact ((hode t ht).mul he).congr_deriv (by ring)
  have hφ_mono : MonotoneOn φ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_cont
      (fun t ht ↦
        (hφ_deriv t (by rwa [interior_Ici] at ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hφ_deriv t ht).deriv])
  have hφ_anti : AntitoneOn φ (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hφ_cont
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hφ_deriv t ht).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  intro t ht
  have hconst : φ t = φ 0 := le_antisymm (hφ_anti le_rfl ht ht) (hφ_mono le_rfl ht ht)
  have hexp0 : φ 0 = R₀ := by simp [φ, hsol.R_zero]
  rw [hexp0] at hconst
  calc R t = φ t * Real.exp (-(ν / 3) * t) := by
        dsimp [φ]; rw [mul_assoc, ← Real.exp_add, show ν / 3 * t + -(ν / 3) * t = 0 by ring,
          Real.exp_zero, mul_one]
    _ = R₀ * Real.exp (-(ν / 3) * t) := by rw [hconst]

private lemma spatial_rhs_of_elliptic_gt {f h g w : ℝ → ℝ} {σ₀ σQ σBar ν R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) (hR : 0 < R)
    (hw : IsEllipticNutrientProfile f h σ₀ σQ σBar R w) :
    ((∫ r in {r ∈ Ioo 0 R | σQ < w r}, g (w r) * r ^ 2) -
      (∫ r in {r ∈ Ioo 0 R | w r ≤ σQ}, ν * r ^ 2)) / R ^ 2 =
      R * tumorGrowthFunc f h g σ₀ σQ σBar ν R := by
  have hBar : σ₀ < σBar := hQ.trans hQBar
  have heq := eqOn_canonicalNutrientProfile_of_isElliptic hA1 hQ hBar hR hw
  rcases le_or_gt R (criticalRadius f σ₀ σQ σBar) with hR_le | hR_gt
  · have h_one : EqOn w (oneLayerProfile f σ₀ σBar R) (Icc 0 R) := fun r hr ↦
      (heq hr).trans (canonicalNutrientProfile_of_le_criticalRadius f h hQBar hR_le)
    have h0_ge : σQ ≤ oneLayerProfile f σ₀ σBar R 0 :=
      (sigmaQ_le_oneLayerProfile_zero_iff hA1.isConsumptionRate_f hQ hQBar hR).mpr hR_le
    have hgt : ∀ r ∈ Ioo 0 R, σQ < w r := fun r hr ↦ by
      rw [h_one (Ioo_subset_Icc_self hr)]
      exact h0_ge.trans_lt (strictMonoOn_oneLayerProfile_r hA1.isConsumptionRate_f hBar hR
        (left_mem_Icc.mpr hR.le) (Ioo_subset_Icc_self hr) hr.1)
    have hS1 : {r ∈ Ioo 0 R | σQ < w r} = Ioo 0 R := by
      ext r; simp only [mem_sep_iff, and_iff_left_iff_imp]; exact hgt r
    have hS2 : {r ∈ Ioo 0 R | w r ≤ σQ} = ∅ := by
      ext r; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_le]
      exact hgt r
    have hint : ∫ r in Ioo 0 R, g (w r) * r ^ 2 =
        ∫ r in (0 : ℝ)..R, g (oneLayerProfile f σ₀ σBar R r) * r ^ 2 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
      rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        rw [h_one (Ioc_subset_Icc_self hr)]
    rw [hS1, hS2, setIntegral_empty, sub_zero, hint, tumorGrowthFunc_of_le hR_le,
      oneLayerGrowthFunc_def]
    field_simp [hR.ne']
  · set ρ := twoLayerCoreRadius f h σ₀ σQ σBar R
    have hρ0 : 0 < ρ := twoLayerCoreRadius_pos_of_gt hA1 hQ hQBar hR_gt
    have hρR : ρ < R := twoLayerCoreRadius_lt_self hA1 hQ hQBar hR_gt.le
    have h_two : EqOn w (twoLayerProfile f h σ₀ σQ ρ) (Icc 0 R) := fun r hr ↦
      (heq hr).trans (canonicalNutrientProfile_of_gt_criticalRadius f h hQBar hR_gt)
    have hS1 : {r ∈ Ioo 0 R | σQ < w r} = Ioo ρ R := by
      ext r; simp only [mem_Ioo]
      refine ⟨fun ⟨⟨hr0, hrR⟩, hwr⟩ ↦ ?_, fun ⟨hρr, hrR⟩ ↦ ?_⟩
      · rw [h_two ⟨hr0.le, hrR.le⟩] at hwr
        exact ⟨(sigmaQ_lt_twoLayerProfile_iff hA1 hQ hρ0 hρR r ⟨hr0.le, hrR.le⟩).mp hwr, hrR⟩
      · have hr0 : 0 < r := hρ0.trans hρr
        refine ⟨⟨hr0, hrR⟩, ?_⟩
        rw [h_two ⟨hr0.le, hrR.le⟩]
        exact (sigmaQ_lt_twoLayerProfile_iff hA1 hQ hρ0 hρR r ⟨hr0.le, hrR.le⟩).mpr hρr
    have hS2 : {r ∈ Ioo 0 R | w r ≤ σQ} = Ioc 0 ρ := by
      ext r; simp only [mem_Ioo, mem_Ioc]
      refine ⟨fun ⟨⟨hr0, hrR⟩, hwr⟩ ↦ ?_, fun ⟨hr0, hrρ⟩ ↦ ?_⟩
      · rw [h_two ⟨hr0.le, hrR.le⟩] at hwr
        exact ⟨hr0, (twoLayerProfile_le_sigmaQ_iff hA1 hQ hρ0 hρR r ⟨hr0.le, hrR.le⟩).mp hwr⟩
      · have hrR : r < R := hrρ.trans_lt hρR
        refine ⟨⟨hr0, hrR⟩, ?_⟩
        rw [h_two ⟨hr0.le, hrR.le⟩]
        exact (twoLayerProfile_le_sigmaQ_iff hA1 hQ hρ0 hρR r ⟨hr0.le, hrR.le⟩).mpr hrρ
    have hint1 : ∫ r in Ioo ρ R, g (w r) * r ^ 2 =
        ∫ r in ρ..R, g (twoLayerProfile f h σ₀ σQ ρ r) * r ^ 2 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρR.le]
      rw [intervalIntegral.integral_of_le hρR.le, intervalIntegral.integral_of_le hρR.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        rw [h_two ⟨(hρ0.trans hr.1).le, hr.2⟩]
    rw [hS1, hS2, hint1, setIntegral_sq_mul_const_Ioc hρ0, tumorGrowthFunc_of_gt hR_gt,
      twoLayerGrowthFunc_def]
    dsimp only [ρ]
    field_simp [hR.ne']

/-- Reduction of `IsTransientTumorSol` in the proliferating/two-layer regime `σ_Q < σ̄` to the
scalar autonomous ODE `(3.3)`: `R'(t) = R(t) F(R(t))` on `(0, +∞)` paired with
`canonicalNutrientProfile`. -/
theorem isTransientTumorSol_iff_ode_gt {f h : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σQ σBar ν R₀ : ℝ} {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R ↔
      (∀ t ∈ Ici (0 : ℝ), 0 < R t) ∧ ContinuousOn R (Ici 0) ∧ R 0 = R₀ ∧
        (∀ t ∈ Ici (0 : ℝ),
          EqOn (fun r ↦ σ r t) (canonicalNutrientProfile f h σ₀ σQ σBar (R t))
            (Icc 0 (R t))) ∧
        ∀ t ∈ Ioi (0 : ℝ),
          HasDerivAt R (R t * tumorGrowthFunc f h g σ₀ σQ σBar ν (R t)) t := by
  have hBar : σ₀ < σBar := hQ.trans hQBar
  refine ⟨fun hsol ↦ ?_, fun ⟨hRpos, hcont, h0, heq, hode⟩ ↦ ?_⟩
  · refine ⟨hsol.R_pos, hsol.continuousOn_R, hsol.R_zero, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact eqOn_canonicalNutrientProfile_of_isElliptic hA1 hQ hBar (hsol.R_pos t ht)
        (hsol.nutrient_profile t ht)
    · have ht0 : t ∈ Ici (0 : ℝ) := ht.le
      have hrhs := spatial_rhs_of_elliptic_gt (g := g) (ν := ν) hA1 hQ hQBar
        (hsol.R_pos t ht0) (hsol.nutrient_profile t ht0)
      simpa only [hrhs] using hsol.radius_ode t ht
  · have hell : ∀ t ∈ Ici (0 : ℝ),
        IsEllipticNutrientProfile f h σ₀ σQ σBar (R t) (fun r ↦ σ r t) := fun t ht ↦
      (canonicalNutrientProfile_isEllipticNutrientProfile hA1 hQ hBar
        (hRpos t ht)).congr (hRpos t ht).le (heq t ht)
    refine ⟨hRpos, hcont, h0, hell, fun t ht ↦ ?_⟩
    have ht0 : t ∈ Ici (0 : ℝ) := ht.le
    have hrhs := spatial_rhs_of_elliptic_gt (g := g) (ν := ν) hA1 hQ hQBar
      (hRpos t ht0) (hell t ht0)
    rw [hrhs]
    exact hode t ht

/-! ### 3. Global Existence, Uniqueness, and Bounds (`thm3_1`, Erratum 2) -/

private lemma exists_global_log_ode_sol {F : ℝ → ℝ} {L u₀ : ℝ} (hL : 0 ≤ L)
    (hFc : ContinuousOn F (Ioi 0)) (hFb : ∀ r > 0, |F r| ≤ L) :
    ∃ u : ℝ → ℝ, u 0 = u₀ ∧ ContinuousOn u (Ici 0) ∧
      ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (F (Real.exp (u t))) t := by
  let rhs : ℝ → ℝ → ℝ := fun _ x ↦ F (Real.exp x)
  have hF_cont_R : Continuous (fun x : ℝ ↦ F (Real.exp x)) :=
    hFc.comp_continuous Real.continuous_exp fun x ↦ Real.exp_pos x
  have hrhs_cont : Continuous (uncurry rhs) := hF_cont_R.comp continuous_snd
  have hstep : ∀ y : ℝ, ∃ α : ℝ → ℝ, Continuous α ∧ α 0 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt α (F (Real.exp (α s))) (Icc 0 1) s := fun y ↦ by
    obtain ⟨α, hα_cont, hα0, -, hα_deriv⟩ :=
      ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
        (E := ℝ) (f := rhs) (tmin := 0) (tmax := 1) (t₀ := 0) (a := L + 1) (L := L) (x₀ := y)
        ⟨le_rfl, zero_le_one⟩ (by linarith) hL
        (by rw [sub_zero, sub_self, max_eq_left zero_le_one, mul_one]; linarith)
        hrhs_cont.continuousOn (fun _ _ x _ ↦ by
          rw [Real.norm_eq_abs]; exact hFb (Real.exp x) (Real.exp_pos x))
    exact ⟨α, hα_cont, hα0, hα_deriv⟩
  let nextPair : ℝ → ℝ × (ℝ → ℝ) := fun y ↦
    let h := hstep y
    let α := h.choose
    (α 1, α)
  let stateSeq : ℕ → ℝ := Nat.rec u₀ (fun _ y ↦ (nextPair y).1)
  let seg : ℕ → ℝ → ℝ := fun n ↦ (nextPair (stateSeq n)).2
  have hseg_0 : ∀ n, seg n 0 = stateSeq n := fun n ↦ (hstep (stateSeq n)).choose_spec.2.1
  have hseg_1 : ∀ n, seg n 1 = stateSeq (n + 1) := fun _ ↦ rfl
  have hseg_glue : ∀ n, seg (n + 1) 0 = seg n 1 := fun n ↦ (hseg_0 (n + 1)).trans (hseg_1 n).symm
  have hseg_deriv : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (seg n) (F (Real.exp (seg n s))) (Icc 0 1) s :=
    fun n ↦ (hstep (stateSeq n)).choose_spec.2.2
  let u : ℝ → ℝ := fun t ↦ seg ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ))
  have hu_on_Icc : ∀ n : ℕ, ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      u t = seg n (t - (n : ℝ)) := by
    intro n t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : ⌊((n + 1 : ℕ) : ℝ)⌋₊ = n + 1 := Nat.floor_natCast (n + 1)
      have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      simp only [u, hfl, sub_self, hseg_glue, hsub]
    · have hfl : ⌊t⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) ht.1)).mpr
        ⟨ht.1, by simpa using hlt⟩
      simp only [u, hfl]
  have hu_deriv_Icc : ∀ n : ℕ, ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivWithinAt u (F (Real.exp (u t))) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := by
    intro n t ht
    have hs : t - (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
    have hshift : HasDerivWithinAt (fun r ↦ r - (n : ℝ)) 1
        (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t :=
      ((hasDerivAt_id' t).sub_const (n : ℝ)).hasDerivWithinAt
    have hmaps : MapsTo (fun r ↦ r - (n : ℝ))
        (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) (Icc 0 1) :=
      fun r hr ↦ ⟨by linarith [hr.1], by push_cast at hr; linarith [hr.2]⟩
    have hcomp : HasDerivWithinAt (fun r ↦ seg n (r - (n : ℝ)))
        (F (Real.exp (seg n (t - (n : ℝ))))) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := by
      have h1 := (hseg_deriv n (t - (n : ℝ)) hs).scomp t hshift hmaps
      simpa only [Function.comp_def, one_smul] using h1
    rw [hu_on_Icc n t ht]
    exact hcomp.congr (fun r hr ↦ hu_on_Icc n r hr) (hu_on_Icc n t ht)
  have hu0 : u 0 = u₀ := by
    have h := hu_on_Icc 0 0 (by norm_num)
    simpa [hseg_0 0, stateSeq] using h
  have hu_deriv_pos : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (F (Real.exp (u t))) t := fun t ht ↦ by
    let n : ℕ := ⌊t⌋₊
    have ht_lo : (n : ℝ) ≤ t := Nat.floor_le ht.le
    have ht_hi : t < ((n + 1 : ℕ) : ℝ) := by simpa using Nat.lt_floor_add_one t
    rcases eq_or_lt_of_le ht_lo with hEq | hgt
    · have hn_pos : 0 < n := by
        by_contra hn0; have : n = 0 := Nat.eq_zero_of_not_pos hn0
        rw [this, Nat.cast_zero] at hEq; linarith [mem_Ioi.mp ht]
      let m : ℕ := n - 1
      have hm_succ : m + 1 = n := Nat.sub_add_cancel hn_pos
      have hleft : HasDerivWithinAt u (F (Real.exp (u t))) (Iic t) t := by
        have ht_m : t ∈ Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
          rw [hm_succ]; exact ⟨by nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le n 1)], hEq.ge⟩
        have hmlt : (m : ℝ) < t := by
          rw [← hEq]; exact Nat.cast_lt.mpr (by omega)
        have hnhds : Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∈ 𝓝[Iic t] t := by
          rw [hm_succ, hEq]
          exact mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds hmlt))
            fun r hr ↦ ⟨hr.2.le, hr.1⟩
        exact (hu_deriv_Icc m t ht_m).mono_of_mem_nhdsWithin hnhds
      have hright : HasDerivWithinAt u (F (Real.exp (u t))) (Ici t) t := by
        have hnhds : Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ∈ 𝓝[Ici t] t :=
          mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht_hi))
            fun r hr ↦ ⟨ht_lo.trans hr.1, hr.2.le⟩
        exact (hu_deriv_Icc n t ⟨ht_lo, ht_hi.le⟩).mono_of_mem_nhdsWithin hnhds
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · exact (hu_deriv_Icc n t ⟨ht_lo, ht_hi.le⟩).hasDerivAt (Icc_mem_nhds hgt ht_hi)
  have hu_cont : ContinuousOn u (Ici 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
    · have h0_mem : (0 : ℝ) ∈ Icc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) := by simp
      have hnhds : Icc ((0 : ℕ) : ℝ) ((0 + 1 : ℕ) : ℝ) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
        simp only [Nat.cast_zero, zero_add, Nat.cast_one]
        exact mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds one_pos))
          fun r hr ↦ ⟨hr.1, hr.2.le⟩
      exact ((hu_deriv_Icc 0 0 h0_mem).mono_of_mem_nhdsWithin hnhds).continuousWithinAt
    · exact (hu_deriv_pos t hpos).continuousAt.continuousWithinAt
  exact ⟨u, hu0, hu_cont, hu_deriv_pos⟩

private lemma hasDerivWithinAt_zero_of_hasDerivAt_Ioi {R v : ℝ → ℝ}
    (hRc : ContinuousOn R (Ici 0)) (hRpos : ∀ t ∈ Ici (0 : ℝ), 0 < R t)
    (hvc : ContinuousOn v (Ioi 0)) (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt R (v (R t)) t) :
    HasDerivWithinAt R (v (R 0)) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hcomp : ContinuousWithinAt (fun t ↦ v (R t)) (Ici 0) 0 :=
    (hvc (R 0) (hRpos 0 le_rfl)).comp (hRc 0 le_rfl) fun t ht ↦ hRpos t ht
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcomp ε hε
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm (by simpa using hs.2))
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope R (fun t ↦ v (R t)) hs_pos
    (hRc.mono (Icc_subset_Icc_left le_rfl |>.trans Icc_subset_Ici_self))
    (fun t ht ↦ hd t ht.1)
  rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hdist
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans hdist
  have hbc := hball hc.1.le hc_dist
  rw [slope_def_field, ← hsl]; exact hbc

private lemma isOneSidedLipschitzOn_tumorGrowth {f h : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σQ σTilde σBar ν : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hA2 : ConditionA2 g σ₀ σTilde) (hA3 : ConditionA3 g σ₀ σQ σTilde ν)
    (hQBar : σQ < σBar) :
    ODE.IsOneSidedLipschitzOn (fun r ↦ r * tumorGrowthFunc f h g σ₀ σQ σBar ν r)
      (g σBar / 3) (Ioi 0) := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hanti := strictAntiOn_tumorGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
  have hsym : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), y ≤ x →
      (x * tumorGrowthFunc f h g σ₀ σQ σBar ν x -
        y * tumorGrowthFunc f h g σ₀ σQ σBar ν y) * (x - y) ≤
      (g σBar / 3) * (x - y) ^ 2 := by
    intro x hx y hy hyx
    have hFy_le : tumorGrowthFunc f h g σ₀ σQ σBar ν y ≤ g σBar / 3 :=
      (tumorGrowthFunc_bounds g ν y hA1 hA2 hA3 hQ hQBar hy).2
    have hFxy : tumorGrowthFunc f h g σ₀ σQ σBar ν x ≤
        tumorGrowthFunc f h g σ₀ σQ σBar ν y := hanti.antitoneOn hy hx hyx
    have hdiff : x * tumorGrowthFunc f h g σ₀ σQ σBar ν x -
        y * tumorGrowthFunc f h g σ₀ σQ σBar ν y ≤ (x - y) * (g σBar / 3) := by
      have h1 : x * (tumorGrowthFunc f h g σ₀ σQ σBar ν x -
          tumorGrowthFunc f h g σ₀ σQ σBar ν y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mem_Ioi.mp hx).le (sub_nonpos.mpr hFxy)
      have h2 : (x - y) * tumorGrowthFunc f h g σ₀ σQ σBar ν y ≤ (x - y) * (g σBar / 3) :=
        mul_le_mul_of_nonneg_left hFy_le (sub_nonneg.mpr hyx)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff (sub_nonneg.mpr hyx)
    linarith [show (x - y) * (g σBar / 3) * (x - y) = (g σBar / 3) * (x - y) ^ 2 by ring]
  rw [ODE.isOneSidedLipschitzOn_iff]
  intro x hx y hy
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  rcases le_total y x with hyx | hxy
  · simpa only [mul_comm (x - y) _] using hsym x hx y hy hyx
  · have h1 := hsym y hy x hx hxy
    rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring] at h1
    linarith [show (y * tumorGrowthFunc f h g σ₀ σQ σBar ν y -
        x * tumorGrowthFunc f h g σ₀ σQ σBar ν x) * (y - x) =
      (x - y) * (x * tumorGrowthFunc f h g σ₀ σQ σBar ν x -
        y * tumorGrowthFunc f h g σ₀ σQ σBar ν y) by ring]

private lemma exp_bound_aux {R φ : ℝ → ℝ} {c : ℝ}
    (hRc : ContinuousOn R (Ici 0)) (hRd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt R (R t * φ t) t) :
    ContinuousOn (fun t ↦ R t * Real.exp (-c * t)) (Ici 0) ∧
    ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ R t * Real.exp (-c * t)) (R t * Real.exp (-c * t) * (φ t - c)) t :=
  ⟨hRc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun t ht ↦ by
      have he : HasDerivAt (fun x ↦ Real.exp (-c * x)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id' t).const_mul (-c)).exp
      exact ((hRd t ht).mul he).congr_deriv (by ring)⟩

private lemma exp_lower_bound_of_ge {R φ : ℝ → ℝ} {c : ℝ}
    (hRc : ContinuousOn R (Ici 0)) (hRnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ R t)
    (hRd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt R (R t * φ t) t)
    (hφ : ∀ t ∈ Ioi (0 : ℝ), c ≤ φ t) :
    ∀ t ∈ Ici (0 : ℝ), R 0 * Real.exp (c * t) ≤ R t := by
  obtain ⟨hc, hd⟩ := exp_bound_aux (c := c) hRc hRd
  have hmono : MonotoneOn (fun t ↦ R t * Real.exp (-c * t)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
      (fun t ht ↦ (hd t (by rwa [interior_Ici] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hd t ht).deriv]
        exact mul_nonneg (mul_nonneg (hRnn t ht.le) (Real.exp_pos _).le) (sub_nonneg.mpr (hφ t ht))
  intro t ht
  have h0t := hmono le_rfl ht ht; simp only [mul_zero, Real.exp_zero, mul_one] at h0t
  calc R 0 * Real.exp (c * t) ≤ (R t * Real.exp (-c * t)) * Real.exp (c * t) :=
        mul_le_mul_of_nonneg_right h0t (Real.exp_pos _).le
    _ = R t := by
        rw [mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, mul_one]

private lemma exp_upper_bound_of_le {R φ : ℝ → ℝ} {c : ℝ}
    (hRc : ContinuousOn R (Ici 0)) (hRnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ R t)
    (hRd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt R (R t * φ t) t)
    (hφ : ∀ t ∈ Ioi (0 : ℝ), φ t ≤ c) :
    ∀ t ∈ Ici (0 : ℝ), R t ≤ R 0 * Real.exp (c * t) := by
  obtain ⟨hc, hd⟩ := exp_bound_aux (c := c) hRc hRd
  have hanti : AntitoneOn (fun t ↦ R t * Real.exp (-c * t)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hc
      (fun t ht ↦ by rw [interior_Ici] at ht; exact (hd t ht).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hRnn t ht.le) (Real.exp_pos _).le)
          (sub_nonpos.mpr (hφ t ht))
  intro t ht
  have h0t := hanti le_rfl ht ht; simp only [mul_zero, Real.exp_zero, mul_one] at h0t
  calc R t = (R t * Real.exp (-c * t)) * Real.exp (c * t) := by
        rw [mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ R 0 * Real.exp (c * t) := mul_le_mul_of_nonneg_right h0t (Real.exp_pos _).le

/-- Global well-posedness and exponential lower bound for the transient free boundary problem:
under `(A1)`–`(A3)`, `σ₀ < σ̄`, and `R₀ > 0`, there exists a unique global-in-time transient
solution `(σ, R)` on `t ≥ 0`, and every solution satisfies `R₀ exp(-ν t / 3) ≤ R(t)`. -/
theorem thm3_1 {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν R₀ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hBar : σ₀ < σBar) (hR₀ : 0 < R₀) :
    (∃ (σ : ℝ → ℝ → ℝ) (R : ℝ → ℝ),
      IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R) ∧
    (∀ (σ₁ σ₂ : ℝ → ℝ → ℝ) (R₁ R₂ : ℝ → ℝ),
      IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ₁ R₁ →
      IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ₂ R₂ →
      EqOn R₁ R₂ (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ), EqOn (fun r ↦ σ₁ r t) (fun r ↦ σ₂ r t) (Icc 0 (R₁ t))) ∧
    (∀ (σ : ℝ → ℝ → ℝ) (R : ℝ → ℝ),
      IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R →
      ∀ t ∈ Ici (0 : ℝ), R₀ * Real.exp (-(ν / 3) * t) ≤ R t) := by
  have hQ := hA3.sigma0_lt_sigmaQ
  rcases le_or_gt σBar σQ with hle | hQBar
  · let R : ℝ → ℝ := fun t ↦ R₀ * Real.exp (-(ν / 3) * t)
    let σ : ℝ → ℝ → ℝ := fun r t ↦ quiescentProfile h σ₀ σBar (R t) r
    have hRpos : ∀ t ∈ Ici (0 : ℝ), 0 < R t := fun t _ ↦ mul_pos hR₀ (Real.exp_pos _)
    have hRcont : ContinuousOn R (Ici 0) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
    have hR0 : R 0 = R₀ := by simp [R]
    have hRode : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt R (-(ν / 3) * R t) t := fun t _ ↦ by
      have he : HasDerivAt (fun s ↦ Real.exp (-(ν / 3) * s))
          (Real.exp (-(ν / 3) * t) * (-(ν / 3))) t := by
        simpa using ((hasDerivAt_id' t).const_mul (-(ν / 3))).exp
      exact (he.const_mul R₀).congr_deriv (by dsimp [R]; ring)
    have hex : IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R :=
      (isTransientTumorSol_iff_ode_le g hA1 hQ hBar hle).mpr
        ⟨hRpos, hRcont, hR0, fun _ _ _ _ ↦ rfl, hRode⟩
    refine ⟨⟨σ, R, hex⟩, fun σ₁ σ₂ R₁ R₂ h1 h2 ↦ ?_, fun σ₁ R₁ h1 t ht ↦ ?_⟩
    · have heqR : EqOn R₁ R₂ (Ici 0) := fun t ht ↦
        (isTransientTumorSol_eq_exp_of_le hA1 hQ hBar hle h1 t ht).trans
          (isTransientTumorSol_eq_exp_of_le hA1 hQ hBar hle h2 t ht).symm
      have heqσ₁ := ((isTransientTumorSol_iff_ode_le g hA1 hQ hBar hle).mp h1).2.2.2.1
      have heqσ₂ := ((isTransientTumorSol_iff_ode_le g hA1 hQ hBar hle).mp h2).2.2.2.1
      refine ⟨heqR, fun t ht r hr ↦ ?_⟩
      have hrt : r ∈ Icc 0 (R₂ t) := by rw [← heqR ht]; exact hr
      exact (heqσ₁ t ht hr).trans (by rw [heqR ht]; exact (heqσ₂ t ht hrt).symm)
    · exact (isTransientTumorSol_eq_exp_of_le hA1 hQ hBar hle h1 t ht).ge
  · set F := tumorGrowthFunc f h g σ₀ σQ σBar ν
    set L : ℝ := |ν / 3| + |g σBar / 3|
    have hL : 0 ≤ L := by positivity
    have hFc : ContinuousOn F (Ioi 0) := continuousOn_tumorGrowthFunc g ν hA1 hA2 hQ hQBar
    have hFb : ∀ r > 0, |F r| ≤ L := fun r hr ↦ by
      have hbd := tumorGrowthFunc_bounds g ν r hA1 hA2 hA3 hQ hQBar hr
      change -(ν / 3) ≤ F r ∧ F r ≤ g σBar / 3 at hbd
      dsimp [L]
      exact abs_le.mpr ⟨by linarith [neg_le_neg (le_abs_self (ν / 3)), abs_nonneg (g σBar / 3)],
        by linarith [le_abs_self (g σBar / 3), abs_nonneg (ν / 3)]⟩
    have hex_sol : ∃ (σ : ℝ → ℝ → ℝ) (R : ℝ → ℝ),
        IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R := by
      obtain ⟨u, hu0, hu_cont, hu_deriv⟩ :=
        exists_global_log_ode_sol hL hFc hFb (u₀ := Real.log R₀)
      let R : ℝ → ℝ := fun t ↦ Real.exp (u t)
      let σ : ℝ → ℝ → ℝ := fun r t ↦ canonicalNutrientProfile f h σ₀ σQ σBar (R t) r
      refine ⟨σ, R, (isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mpr
        ⟨fun t _ ↦ Real.exp_pos _, Real.continuous_exp.comp_continuousOn hu_cont,
          by dsimp [R]; rw [hu0, Real.exp_log hR₀], fun _ _ _ _ ↦ rfl, fun t ht ↦ ?_⟩⟩
      exact ((hu_deriv t ht).exp).congr_deriv (by dsimp [R])
    have huniq : ∀ (σ₁ σ₂ : ℝ → ℝ → ℝ) (R₁ R₂ : ℝ → ℝ),
        IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ₁ R₁ →
        IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ₂ R₂ →
        EqOn R₁ R₂ (Ici 0) ∧
          ∀ t ∈ Ici (0 : ℝ), EqOn (fun r ↦ σ₁ r t) (fun r ↦ σ₂ r t) (Icc 0 (R₁ t)) := by
      intro σ₁ σ₂ R₁ R₂ h1 h2
      let v : ℝ → ℝ := fun r ↦ r * F r
      have hvc : ContinuousOn v (Ioi 0) := continuousOn_id.mul hFc
      have ho1 := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp h1).2.2.2.2
      have ho2 := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp h2).2.2.2.2
      have hd1_0 := hasDerivWithinAt_zero_of_hasDerivAt_Ioi h1.continuousOn_R h1.R_pos hvc ho1
      have hd2_0 := hasDerivWithinAt_zero_of_hasDerivAt_Ioi h2.continuousOn_R h2.R_pos hvc ho2
      have hd1_all : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt R₁ (v (R₁ t)) (Ici t) t := fun t ht ↦
        (eq_or_lt_of_le ht).elim (fun h0 ↦ h0 ▸ hd1_0) fun hpos ↦ (ho1 t hpos).hasDerivWithinAt
      have hd2_all : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt R₂ (v (R₂ t)) (Ici t) t := fun t ht ↦
        (eq_or_lt_of_le ht).elim (fun h0 ↦ h0 ▸ hd2_0) fun hpos ↦ (ho2 t hpos).hasDerivWithinAt
      have heqR : EqOn R₁ R₂ (Ici 0) :=
        ODE.solution_unique_of_isOneSidedLipschitzOn_Ici
          (v := fun _ ↦ v) (s := fun _ ↦ Ioi 0) (L := g σBar / 3) (t₀ := 0)
          (fun _ _ ↦ isOneSidedLipschitzOn_tumorGrowth g hA1 hA2 hA3 hQBar)
          h1.continuousOn_R hd1_all h1.R_pos h2.continuousOn_R hd2_all h2.R_pos
          (h1.R_zero.trans h2.R_zero.symm)
      have heqσ₁ := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp h1).2.2.2.1
      have heqσ₂ := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp h2).2.2.2.1
      refine ⟨heqR, fun t ht r hr ↦ ?_⟩
      have hrt : r ∈ Icc 0 (R₂ t) := by rw [← heqR ht]; exact hr
      exact (heqσ₁ t ht hr).trans (by rw [heqR ht]; exact (heqσ₂ t ht hrt).symm)
    refine ⟨hex_sol, huniq, fun σ R hsol t ht ↦ ?_⟩
    have ho := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp hsol).2.2.2.2
    have hlb := exp_lower_bound_of_ge (R := R) (φ := fun s ↦ F (R s)) (c := -(ν / 3))
      hsol.continuousOn_R (fun s hs ↦ (hsol.R_pos s hs).le) ho
      (fun s hs ↦ (tumorGrowthFunc_bounds g ν (R s) hA1 hA2 hA3 hQ hQBar
        (hsol.R_pos s hs.le)).1) t ht
    rwa [hsol.R_zero] at hlb

/-- Erratum 2 counterexample showing that the literal upper bound `R(t) ≤ R₀ exp(g(σ̄) t / 3)`
from `(3.4)` fails under `(A1)`–`(A3)` and `σ₀ < σ̄` whenever `σ₀ < σ̄ < σ_Q` and `g(σ̄) + ν < 0`
(here with `f(s) = s`, `h(s) = s / 2`, `g(s) = s - 2`, `σ₀ = 0`, `σ_Q = 1`, `σ̃ = 2`, `ν = 1`,
`σ̄ = 1 / 2`, `R₀ = 1` at `t = 1`). -/
theorem errata_thm3_1_eq3_4_counterexample :
    let f := linearConsumption 1 0
    let h := linearConsumption (1 / 2) 0
    let g := linearProliferation 1 2
    let σ₀ : ℝ := 0
    let σQ : ℝ := 1
    let σTilde : ℝ := 2
    let ν : ℝ := 1
    let σBar : ℝ := 1 / 2
    let R₀ : ℝ := 1
    let R : ℝ → ℝ := fun t ↦ R₀ * Real.exp (-(ν / 3) * t)
    let σ : ℝ → ℝ → ℝ := fun r t ↦ quiescentProfile h σ₀ σBar (R t) r
    ConditionA1 f h σ₀ σQ ∧ ConditionA2 g σ₀ σTilde ∧ ConditionA3 g σ₀ σQ σTilde ν ∧
      σ₀ < σBar ∧ σBar < σQ ∧ 0 < R₀ ∧
      IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R ∧
      R₀ * Real.exp (g σBar * 1 / 3) < R 1 := by
  dsimp only
  have hA1 : ConditionA1 (linearConsumption 1 0) (linearConsumption (1 / 2) 0) 0 1 :=
    conditionA1_linear (by norm_num) (by norm_num) (by norm_num)
  have hA2 : ConditionA2 (linearProliferation 1 2) 0 2 :=
    conditionA2_linear (by norm_num) (by norm_num)
  have hA3 : ConditionA3 (linearProliferation 1 2) 0 1 2 1 :=
    conditionA3_linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let R : ℝ → ℝ := fun t ↦ 1 * Real.exp (-(1 / 3 : ℝ) * t)
  let σ : ℝ → ℝ → ℝ := fun r t ↦ quiescentProfile (linearConsumption (1 / 2) 0) 0 (1 / 2) (R t) r
  have hsol : IsTransientTumorSol (linearConsumption 1 0) (linearConsumption (1 / 2) 0)
      (linearProliferation 1 2) 0 1 (1 / 2) 1 1 σ R := by
    refine (isTransientTumorSol_iff_ode_le (linearProliferation 1 2) hA1
      zero_lt_one (by norm_num) (by norm_num)).mpr
      ⟨fun _ _ ↦ mul_pos one_pos (Real.exp_pos _), ?_, by dsimp [R]; simp, fun _ _ _ _ ↦ rfl,
        fun t _ ↦ ?_⟩
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
    · have he : HasDerivAt (fun s ↦ Real.exp (-(1 / 3 : ℝ) * s))
          (Real.exp (-(1 / 3 : ℝ) * t) * (-(1 / 3 : ℝ))) t := by
        simpa using ((hasDerivAt_id' t).const_mul (-(1 / 3 : ℝ))).exp
      exact (he.const_mul 1).congr_deriv (by dsimp [R]; ring)
  refine ⟨hA1, hA2, hA3, by norm_num, by norm_num, zero_lt_one, hsol, ?_⟩
  simp only [linearProliferation_apply, one_mul]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-- Repaired upper exponential bound for `(3.4)`: unconditionally
`R(t) ≤ R₀ exp(max (-ν / 3) (g(σ̄) / 3) t)` for all `t ≥ 0`, and the sharp `(3.4)` bound
`R(t) ≤ R₀ exp(g(σ̄) t / 3)` holds whenever `0 ≤ g(σ̄) + ν` (including automatically for all
`σ_Q ≤ σ̄`). -/
theorem thm3_1_upper_bound_repaired {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν R₀ : ℝ}
    {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hBar : σ₀ < σBar)
    (hsol : IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R) :
    (∀ t ∈ Ici (0 : ℝ), R t ≤ R₀ * Real.exp (max (-(ν / 3)) (g σBar / 3) * t)) ∧
      (0 ≤ g σBar + ν → ∀ t ∈ Ici (0 : ℝ), R t ≤ R₀ * Real.exp (g σBar / 3 * t)) ∧
      (σQ ≤ σBar → ∀ t ∈ Ici (0 : ℝ), R t ≤ R₀ * Real.exp (g σBar / 3 * t)) := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hR₀ : 0 < R₀ := hsol.R_zero ▸ hsol.R_pos 0 le_rfl
  have h_cond : 0 ≤ g σBar + ν → ∀ t ∈ Ici (0 : ℝ), R t ≤ R₀ * Real.exp (g σBar / 3 * t) := by
    intro hgn t ht
    rcases le_or_gt σBar σQ with hle | hQBar
    · rw [isTransientTumorSol_eq_exp_of_le hA1 hQ hBar hle hsol t ht]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR₀.le
      exact mul_le_mul_of_nonneg_right (by linarith) ht
    · have ho := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp hsol).2.2.2.2
      have hub := exp_upper_bound_of_le (R := R)
        (φ := fun s ↦ tumorGrowthFunc f h g σ₀ σQ σBar ν (R s)) (c := g σBar / 3)
        hsol.continuousOn_R (fun s hs ↦ (hsol.R_pos s hs).le) ho
        (fun s hs ↦ (tumorGrowthFunc_bounds g ν (R s) hA1 hA2 hA3 hQ hQBar
          (hsol.R_pos s hs.le)).2) t ht
      rwa [hsol.R_zero] at hub
  have h_uncond : ∀ t ∈ Ici (0 : ℝ),
      R t ≤ R₀ * Real.exp (max (-(ν / 3)) (g σBar / 3) * t) := by
    intro t ht
    rcases le_or_gt σBar σQ with hle | hQBar
    · rw [isTransientTumorSol_eq_exp_of_le hA1 hQ hBar hle hsol t ht]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)) hR₀.le
    · have hgn : 0 ≤ g σBar + ν := by
        have hm := hA2.strictMonoOn_g.monotoneOn (hQ.le) hBar.le hQBar.le
        linarith [hA3.g_sigmaQ_add_nu_nonneg]
      calc R t ≤ R₀ * Real.exp (g σBar / 3 * t) := h_cond hgn t ht
        _ ≤ R₀ * Real.exp (max (-(ν / 3)) (g σBar / 3) * t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)) hR₀.le
  refine ⟨h_uncond, h_cond, fun hQ_le t ht ↦ h_cond ?_ t ht⟩
  have hm := hA2.strictMonoOn_g.monotoneOn hQ.le (hQ.le.trans hQ_le) hQ_le
  linarith [hA3.g_sigmaQ_add_nu_nonneg]

/-! ### 4. Long-Time Asymptotic Behavior (`thm3_2`, Exponential Rate) -/

private lemma tumorGrowthFunc_neg_of_le_sigmaTilde {f h : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σQ σTilde σBar ν r : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hA2 : ConditionA2 g σ₀ σTilde) (hA3 : ConditionA3 g σ₀ σQ σTilde ν)
    (hQBar : σQ < σBar) (hle : σBar ≤ σTilde) (hr : 0 < r) :
    tumorGrowthFunc f h g σ₀ σQ σBar ν r < 0 := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hanti := strictAntiOn_tumorGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
  have hlim := tumorGrowthFunc_pos_at_zero g ν hA1 hA2 hQ hQBar
  have hhalf_le : tumorGrowthFunc f h g σ₀ σQ σBar ν (r / 2) ≤ g σBar / 3 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (half_pos hr))] with s hs hsr
    exact (hanti.antitoneOn hs (half_pos hr) hsr.le)
  have hg_nonpos : g σBar ≤ 0 := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hA2.g_at_tilde.le
    · exact (hA2.g_neg_of_lt (hQ.trans hQBar).le hlt).le
  have hlt_half : tumorGrowthFunc f h g σ₀ σQ σBar ν r <
      tumorGrowthFunc f h g σ₀ σQ σBar ν (r / 2) :=
    hanti (half_pos hr) hr (half_lt_self hr)
  linarith

private lemma tendsto_stationaryRadius_of_gt_sigmaTilde {f h g : ℝ → ℝ}
    {σ₀ σQ σTilde σBar ν R₀ : ℝ} {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hT : σTilde < σBar)
    (hsol : IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R) :
    Tendsto R atTop (𝓝 (stationaryRadius f h g σ₀ σQ σBar ν)) := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hQBar : σQ < σBar := hA3.sigmaQ_lt_sigmaTilde.trans hT
  set Rs := stationaryRadius f h g σ₀ σQ σBar ν
  set F := tumorGrowthFunc f h g σ₀ σQ σBar ν
  obtain ⟨hRs_pos, hFRs⟩ := stationaryRadius_root hA1 hA2 hA3 hT
  have hRs_pos' : 0 < Rs := hRs_pos
  have hFRs' : F Rs = 0 := hFRs
  have hanti := strictAntiOn_tumorGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
  have hode := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp hsol).2.2.2.2
  let W : ℝ → ℝ := fun t ↦ (R t - Rs) ^ 2
  have hW_cont : ContinuousOn W (Ici 0) := (hsol.continuousOn_R.sub continuousOn_const).pow 2
  have hW_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt W (2 * (R t - Rs) * (R t * F (R t))) t := fun t ht ↦ by
    have h1 := ((hode t ht).sub_const Rs).pow 2
    exact h1.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have hW_anti : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hW_cont
      (fun t ht ↦ by rw [interior_Ici] at ht; exact (hW_deriv t ht).hasDerivWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hRt := hsol.R_pos t ht.le
    rcases lt_trichotomy (R t) Rs with hlt | heq | hgt
    · have hF_pos : 0 < F (R t) := hFRs' ▸ hanti hRt hRs_pos' hlt
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hRt hF_pos).le
    · simp [heq]
    · have hF_neg : F (R t) < 0 := hFRs' ▸ hanti hRs_pos' hRt hgt
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_neg_of_pos_of_neg hRt hF_neg).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min ε (Rs / 2)
  have hδ_pos : 0 < δ := lt_min hε (half_pos hRs_pos')
  have hδ_lt_Rs : δ < Rs := (min_le_right _ _).trans_lt (half_lt_self hRs_pos')
  have hhit : ∃ t₀ ≥ (0 : ℝ), W t₀ < δ ^ 2 := by
    by_contra hnot; push Not at hnot
    have hne_Rs : ∀ t ≥ (0 : ℝ), R t ≠ Rs := fun t ht heq ↦ by
      have h0 : W t = 0 := by simp [W, heq]
      linarith [hnot t ht, sq_pos_of_pos hδ_pos]
    have hconst_sign : (∀ t ≥ (0 : ℝ), Rs + δ ≤ R t) ∨ (∀ t ≥ (0 : ℝ), R t ≤ Rs - δ) := by
      rcases lt_or_gt_of_ne (hne_Rs 0 le_rfl) with hlt0 | hgt0
      · refine Or.inr fun t ht ↦ ?_
        have hlt_t : R t < Rs := by
          by_contra hge; push Not at hge
          obtain ⟨s, hs, hrs⟩ := intermediate_value_Icc ht
            (hsol.continuousOn_R.mono Icc_subset_Ici_self) ⟨hlt0.le, hge⟩
          exact hne_Rs s hs.1 hrs
        have hW_eq : W t = (Rs - R t) ^ 2 := by dsimp [W]; ring
        have hsq : δ ^ 2 ≤ (Rs - R t) ^ 2 := by linarith [hnot t ht, hW_eq]
        nlinarith [sub_pos.mpr hlt_t]
      · refine Or.inl fun t ht ↦ ?_
        have hgt_t : Rs < R t := by
          by_contra hle; push Not at hle
          obtain ⟨s, hs, hrs⟩ := intermediate_value_Icc' ht
            (hsol.continuousOn_R.mono Icc_subset_Ici_self) ⟨hle, hgt0.le⟩
          exact hne_Rs s hs.1 hrs
        have hsq : δ ^ 2 ≤ (R t - Rs) ^ 2 := hnot t ht
        nlinarith [sub_pos.mpr hgt_t]
    rcases hconst_sign with h_above | h_below
    · have hF_neg : F (Rs + δ) < 0 :=
        hFRs' ▸ hanti hRs_pos' (add_pos hRs_pos' hδ_pos) (lt_add_of_pos_right Rs hδ_pos)
      set c := 2 * δ * (Rs + δ) * (-F (Rs + δ))
      have hc : 0 < c :=
        mul_pos (mul_pos (mul_pos two_pos hδ_pos) (add_pos hRs_pos' hδ_pos))
          (neg_pos.mpr hF_neg)
      have hdec : ∀ t ∈ Ioi (0 : ℝ), deriv W t ≤ -c := fun t ht ↦ by
        rw [(hW_deriv t ht).deriv]
        have hRt := h_above t ht.le
        have hFt : F (R t) ≤ F (Rs + δ) :=
          hanti.antitoneOn (add_pos hRs_pos' hδ_pos) (hsol.R_pos t ht.le) hRt
        have h1 : 2 * δ ≤ 2 * (R t - Rs) := by linarith
        have h2 : (Rs + δ) * (-F (Rs + δ)) ≤ R t * (-F (R t)) :=
          mul_le_mul hRt (neg_le_neg hFt) (neg_nonneg.mpr hF_neg.le) (by linarith)
        have h3 := mul_le_mul h1 h2
          (mul_nonneg (add_pos hRs_pos' hδ_pos).le (neg_nonneg.mpr hF_neg.le))
          (by linarith [h1, hδ_pos])
        dsimp [c]; linarith
      let T := W 0 / c + 1
      have hT : 0 < T := add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hc.le) one_pos
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W (deriv W) hT
        (hW_cont.mono Icc_subset_Ici_self)
        (fun t ht ↦ (hW_deriv t ht.1).congr_deriv (hW_deriv t ht.1).deriv.symm)
      have hWT : W T ≤ W 0 - c * T := by
        have hle := hdec ξ hξ.1
        rw [hslope, sub_zero, div_le_iff₀ hT] at hle; linarith
      have hcT : c * T = W 0 + c := by dsimp [T]; field_simp [hc.ne']
      have hneg : W T < 0 := by linarith
      exact hneg.not_ge (sq_nonneg _)
    · have hF_pos : 0 < F (Rs - δ) :=
        hFRs' ▸ hanti (sub_pos.mpr hδ_lt_Rs) hRs_pos' (sub_lt_self Rs hδ_pos)
      have hR₀_pos : 0 < R₀ := hsol.R_zero ▸ hsol.R_pos 0 le_rfl
      have hR_ge : ∀ t ≥ (0 : ℝ), R₀ ≤ R t := fun t ht ↦ by
        have hWt : W t ≤ W 0 := hW_anti le_rfl ht ht
        have hlt_t : R t < Rs := by linarith [h_below t ht]
        have hlt_0 : R 0 < Rs := by linarith [h_below 0 le_rfl]
        have hsq : (Rs - R t) ^ 2 ≤ (Rs - R₀) ^ 2 := by
          simpa [W, hsol.R_zero, show (R t - Rs) ^ 2 = (Rs - R t) ^ 2 by ring,
            show (R 0 - Rs) ^ 2 = (Rs - R 0) ^ 2 by ring] using hWt
        nlinarith [sub_pos.mpr hlt_t, sub_pos.mpr (hsol.R_zero ▸ hlt_0 : R₀ < Rs)]
      set c := 2 * δ * R₀ * F (Rs - δ)
      have hc : 0 < c :=
        mul_pos (mul_pos (mul_pos two_pos hδ_pos) hR₀_pos) hF_pos
      have hdec : ∀ t ∈ Ioi (0 : ℝ), deriv W t ≤ -c := fun t ht ↦ by
        rw [(hW_deriv t ht).deriv]
        have hRt_up := h_below t ht.le
        have hRt_lo := hR_ge t ht.le
        have hFt : F (Rs - δ) ≤ F (R t) :=
          hanti.antitoneOn (hsol.R_pos t ht.le) (sub_pos.mpr hδ_lt_Rs) hRt_up
        have h1 : 2 * δ ≤ 2 * (Rs - R t) := by linarith
        have h2 : R₀ * F (Rs - δ) ≤ R t * F (R t) :=
          mul_le_mul hRt_lo hFt hF_pos.le (hsol.R_pos t ht.le).le
        have h3 := mul_le_mul h1 h2 (mul_nonneg hR₀_pos.le hF_pos.le) (by linarith [h1, hδ_pos])
        dsimp [c]; linarith
      let T := W 0 / c + 1
      have hT : 0 < T := add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hc.le) one_pos
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W (deriv W) hT
        (hW_cont.mono Icc_subset_Ici_self)
        (fun t ht ↦ (hW_deriv t ht.1).congr_deriv (hW_deriv t ht.1).deriv.symm)
      have hWT : W T ≤ W 0 - c * T := by
        have hle := hdec ξ hξ.1
        rw [hslope, sub_zero, div_le_iff₀ hT] at hle; linarith
      have hcT : c * T = W 0 + c := by dsimp [T]; field_simp [hc.ne']
      have hneg : W T < 0 := by linarith
      exact hneg.not_ge (sq_nonneg _)
  obtain ⟨t₀, ht₀, hWt₀⟩ := hhit
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hWt : (R t - Rs) ^ 2 < δ ^ 2 := (hW_anti ht₀ (ht₀.trans ht) ht).trans_lt hWt₀
  rw [Real.dist_eq]
  exact ((sq_lt_sq₀ (abs_nonneg _) hδ_pos.le).mp (by simpa [sq_abs] using hWt)).trans_le
    (min_le_left _ _)

/-- Global asymptotic stability of the radial tumor dynamics in all three external-nutrient regimes:
- `(i)` if `σ₀ < σ̄ ≤ σ̃`, `R(t) → 0` as `t → +∞` (tumor disappearance);
- `(ii)` if `σ̃ < σ̄ ≤ σ^*`, `R(t) → R_s ∈ (0, R_c]` (one-layer proliferating steady state);
- `(iii)` if `σ^* < σ̄`, `R(t) → R_s > R_c` and `ρ(R(t)) → ρ(R_s) > 0` (two-layer steady state
  with quiescent core). -/
theorem thm3_2 {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν R₀ : ℝ}
    {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hBar : σ₀ < σBar)
    (hsol : IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R) :
    (σBar ≤ σTilde → Tendsto R atTop (𝓝 0)) ∧
    ((σTilde < σBar ∧ σBar ≤ criticalNutrient f g σ₀ σQ) →
      Tendsto R atTop (𝓝 (stationaryRadius f h g σ₀ σQ σBar ν))) ∧
    (criticalNutrient f g σ₀ σQ < σBar →
      Tendsto R atTop (𝓝 (stationaryRadius f h g σ₀ σQ σBar ν)) ∧
      Tendsto (fun t ↦ twoLayerCoreRadius f h σ₀ σQ σBar (R t)) atTop
        (𝓝 (twoLayerCoreRadius f h σ₀ σQ σBar (stationaryRadius f h g σ₀ σQ σBar ν)))) := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hQT := hA3.sigmaQ_lt_sigmaTilde
  have hT_star := sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT
  refine ⟨fun hle ↦ ?_, fun ⟨hT, _⟩ ↦ tendsto_stationaryRadius_of_gt_sigmaTilde
      hA1 hA2 hA3 hT hsol, fun h_gt ↦ ?_⟩
  · rcases le_or_gt σBar σQ with hleQ | hQBar
    · have hexp_zero : Tendsto (fun t : ℝ ↦ R₀ * Real.exp (-(ν / 3) * t)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ ↦ -(ν / 3) * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith [hA3.nu_pos])
        simpa [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul R₀
      exact hexp_zero.congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦
        (isTransientTumorSol_eq_exp_of_le hA1 hQ hBar hleQ hsol t ht).symm)
    · set F := tumorGrowthFunc f h g σ₀ σQ σBar ν
      have hanti := strictAntiOn_tumorGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
      have hode := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp hsol).2.2.2.2
      have hR_anti : AntitoneOn R (Ici 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hsol.continuousOn_R
          (fun t ht ↦ by rw [interior_Ici] at ht; exact (hode t ht).hasDerivWithinAt)
          fun t ht ↦ by
            rw [interior_Ici] at ht
            exact mul_nonpos_of_nonneg_of_nonpos (hsol.R_pos t ht.le).le
              (tumorGrowthFunc_neg_of_le_sigmaTilde g hA1 hA2 hA3 hQBar hle
                (hsol.R_pos t ht.le)).le
      rw [Metric.tendsto_atTop]; intro ε hε
      have hhit : ∃ t₀ ≥ (0 : ℝ), R t₀ < ε := by
        by_contra hnot; push Not at hnot
        have hc : F ε < 0 := tumorGrowthFunc_neg_of_le_sigmaTilde g hA1 hA2 hA3 hQBar hle hε
        have hub : ∀ t ∈ Ici (0 : ℝ), R t ≤ R₀ * Real.exp (F ε * t) := by
          have hub' := exp_upper_bound_of_le (R := R) (φ := fun s ↦ F (R s)) (c := F ε)
            hsol.continuousOn_R (fun s hs ↦ (hsol.R_pos s hs).le) hode
            fun s hs ↦ hanti.antitoneOn hε (hsol.R_pos s hs.le) (hnot s hs.le)
          rwa [hsol.R_zero] at hub'
        have hlin : Tendsto (fun t : ℝ ↦ F ε * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg hc
        have hexp_zero : Tendsto (fun t : ℝ ↦ R₀ * Real.exp (F ε * t)) atTop (𝓝 0) := by
          simpa [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul R₀
        obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hexp_zero ε hε
        have hT_nn := le_max_right T₀ 0
        have h1 := hT₀ (max T₀ 0) (le_max_left _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (mul_nonneg (hsol.R_zero ▸ hsol.R_pos 0 le_rfl).le (Real.exp_pos _).le)] at h1
        linarith [hnot (max T₀ 0) hT_nn, hub (max T₀ 0) hT_nn]
      obtain ⟨t₀, ht₀, hRt₀⟩ := hhit
      refine ⟨t₀, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hsol.R_pos t (ht₀.trans ht))]
      exact (hR_anti ht₀ (ht₀.trans ht) ht).trans_lt hRt₀
  · have hT : σTilde < σBar := hT_star.trans h_gt
    have hQBar : σQ < σBar := hQT.trans hT
    have hR_lim := tendsto_stationaryRadius_of_gt_sigmaTilde hA1 hA2 hA3 hT hsol
    refine ⟨hR_lim, ?_⟩
    have hRc_lt : criticalRadius f σ₀ σQ σBar < stationaryRadius f h g σ₀ σQ σBar ν :=
      (thm2_5 hA1 hA2 hA3 hBar).1 h_gt |>.1
    have hc_at : ContinuousAt (twoLayerCoreRadius f h σ₀ σQ σBar)
        (stationaryRadius f h g σ₀ σQ σBar ν) :=
      (continuousOn_twoLayerCoreRadius hA1 hQ hQBar).continuousAt (Ici_mem_nhds hRc_lt)
    exact hc_at.tendsto.comp hR_lim

private lemma exp_conv_of_two_sided_slope {F R : ℝ → ℝ} {Rs δ c₀ : ℝ}
    (hRs : 0 < Rs) (hFRs : F Rs = 0) (hδ : δ ∈ Ioo 0 (Rs / 2)) (hc₀ : 0 < c₀)
    (h_left : ∀ r ∈ Icc (Rs - δ) Rs, c₀ * (Rs - r) ≤ F r - F Rs)
    (h_right : ∀ r ∈ Icc Rs (Rs + δ), c₀ * (r - Rs) ≤ F Rs - F r)
    (hR_cont : ContinuousOn R (Ici 0)) (hR_lim : Tendsto R atTop (𝓝 Rs))
    (hode : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt R (R t * F (R t)) t) :
    ∃ C > 0, ∃ c > 0, ∀ t ∈ Ici (0 : ℝ), |R t - Rs| ≤ C * Real.exp (-c * t) := by
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hR_lim δ hδ.1
  set T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h_near : ∀ s ∈ Ici (0 : ℝ), |R (s + T) - Rs| < δ := fun s hs ↦ by
    simpa [Real.dist_eq] using hT₀ (s + T) (le_trans (le_max_left _ _) (le_add_of_nonneg_left hs))
  set μ : ℝ := c₀ * Rs
  have hμ : 0 < μ := mul_pos hc₀ hRs
  let W : ℝ → ℝ := fun s ↦ (R (s + T) - Rs) ^ 2 * Real.exp (μ * s)
  have hW_cont : ContinuousOn W (Ici 0) :=
    (((hR_cont.comp (continuous_id.add continuous_const).continuousOn
      fun s (hs : s ∈ Ici (0 : ℝ)) ↦ add_nonneg hs hT_pos.le).sub continuousOn_const).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hW_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt W (Real.exp (μ * s) * (R (s + T) - Rs) *
        (2 * R (s + T) * F (R (s + T)) + μ * (R (s + T) - Rs))) s := fun s hs ↦ by
    have hdR := (hode (s + T) (add_pos hs hT_pos)).comp_add_const s T
    have hd1 : HasDerivAt (fun x ↦ (R (x + T) - Rs) ^ 2)
        (2 * (R (s + T) - Rs) * (R (s + T) * F (R (s + T)))) s :=
      ((hdR.sub_const Rs).pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hd2 : HasDerivAt (fun x ↦ Real.exp (μ * x)) (μ * Real.exp (μ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul μ).exp
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hW_anti : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hW_cont
      (fun s hs ↦ by rw [interior_Ici] at hs; exact (hW_deriv s hs).hasDerivWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have h_abs := h_near s hs.le
    have hR_half : Rs / 2 ≤ R (s + T) := by linarith [(abs_lt.mp h_abs).1, hδ.2]
    have h_fac : (R (s + T) - Rs) *
        (2 * R (s + T) * F (R (s + T)) + μ * (R (s + T) - Rs)) ≤ 0 := by
      rcases le_or_gt (R (s + T)) Rs with hle | hgt
      · have hF_ge : c₀ * (Rs - R (s + T)) ≤ F (R (s + T)) := by
          linarith [h_left (R (s + T)) ⟨by linarith [(abs_lt.mp h_abs).1], hle⟩]
        have h1 : μ * (Rs - R (s + T)) ≤ 2 * R (s + T) * F (R (s + T)) :=
          (by dsimp [μ]; ring : μ * (Rs - R (s + T)) = Rs * (c₀ * (Rs - R (s + T)))).le.trans
            (mul_le_mul (by linarith) hF_ge (mul_nonneg hc₀.le (sub_nonneg.mpr hle))
              (by linarith [hRs, hR_half]))
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
      · have hF_le : F (R (s + T)) ≤ -c₀ * (R (s + T) - Rs) := by
          linarith [h_right (R (s + T)) ⟨hgt.le, by linarith [(abs_lt.mp h_abs).2]⟩]
        have h1 : 2 * R (s + T) * F (R (s + T)) ≤ -μ * (R (s + T) - Rs) :=
          (mul_le_mul_of_nonneg_left hF_le (by linarith [hRs, hR_half])).trans <|
            (by ring : 2 * R (s + T) * (-c₀ * (R (s + T) - Rs)) =
              -(2 * R (s + T)) * (c₀ * (R (s + T) - Rs))).le.trans <|
            (mul_le_mul_of_nonneg_right (by linarith : -(2 * R (s + T)) ≤ -Rs)
              (mul_nonneg hc₀.le (sub_nonneg.mpr hgt.le))).trans_eq
              (by dsimp [μ]; ring)
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) (by linarith)
    rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h_fac
  set c : ℝ := μ / 2; have hc : 0 < c := half_pos hμ
  obtain ⟨M, _, hM_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT_pos.le⟩
    (((hR_cont.mono Icc_subset_Ici_self).sub continuousOn_const).abs.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
  set B : ℝ := max (δ * Real.exp (c * T)) (|R M - Rs| * Real.exp (c * M))
  refine ⟨B, lt_max_of_lt_left (mul_pos hδ.1 (Real.exp_pos _)), c, hc, fun t ht ↦ ?_⟩
  rcases le_or_gt t T with htT | hTt
  · have hm : |R t - Rs| * Real.exp (c * t) ≤ |R M - Rs| * Real.exp (c * M) := hM_max ⟨ht, htT⟩
    have h1 := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-c * t)).le
    rw [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · set s := t - T; have hs : s ∈ Ici (0 : ℝ) := sub_nonneg.mpr hTt.le
    have hWs : W s ≤ W 0 := hW_anti self_mem_Ici hs hs
    have hW0 : W 0 ≤ δ ^ 2 := by
      have h0 := h_near 0 self_mem_Ici; rw [zero_add] at h0
      simpa [W, sq_abs] using pow_le_pow_left₀ (abs_nonneg (R T - Rs)) h0.le 2
    have hsq : (R t - Rs) ^ 2 ≤ (δ * Real.exp (-c * s)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (hWs.trans hW0) (Real.exp_pos (-(μ * s))).le
      have hexp1 : W s * Real.exp (-(μ * s)) = (R t - Rs) ^ 2 := by
        dsimp [W, s]; rw [sub_add_cancel, mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]
      have hexp2 : δ ^ 2 * Real.exp (-(μ * s)) = (δ * Real.exp (-c * s)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; dsimp [c]; ring
      linarith
    have h_tail : |R t - Rs| ≤ δ * Real.exp (-c * s) :=
      abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg hδ.1.le (Real.exp_pos _).le))
    have hexp : Real.exp (-c * s) = Real.exp (c * T) * Real.exp (-c * t) := by
      rw [← Real.exp_add]; congr 1; dsimp [s]; ring
    rw [hexp, ← mul_assoc] at h_tail
    exact h_tail.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Global exponential convergence `|R(t) - R_s| ≤ C exp(-c t)` whenever `σ̃ < σ̄`. -/
theorem thm3_2_exponential_convergence {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν R₀ : ℝ}
    {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hT : σTilde < σBar)
    (hsol : IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R) :
    ∃ C > 0, ∃ c > 0, ∀ t ∈ Ici (0 : ℝ),
      |R t - stationaryRadius f h g σ₀ σQ σBar ν| ≤ C * Real.exp (-c * t) := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hQBar : σQ < σBar := hA3.sigmaQ_lt_sigmaTilde.trans hT
  set Rs := stationaryRadius f h g σ₀ σQ σBar ν
  set Rc := criticalRadius f σ₀ σQ σBar
  set F := tumorGrowthFunc f h g σ₀ σQ σBar ν
  obtain ⟨hRs_pos, hFRs⟩ := stationaryRadius_root hA1 hA2 hA3 hT
  have hRs_pos' : 0 < Rs := hRs_pos; have hFRs' : F Rs = 0 := hFRs
  have hR_lim : Tendsto R atTop (𝓝 Rs) :=
    tendsto_stationaryRadius_of_gt_sigmaTilde hA1 hA2 hA3 hT hsol
  have hode := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp hsol).2.2.2.2
  by_cases heq : σBar = criticalNutrient f g σ₀ σQ
  · have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
    have hFRc : F Rc = 0 := by
      dsimp only [F, Rc]
      rw [tumorGrowthFunc_of_le le_rfl,
        oneLayerGrowthFunc_at_criticalRadius hA1.isConsumptionRate_f hQ hQBar, heq]
      exact criticalGrowthFunc_criticalNutrient hA1.isConsumptionRate_f hA2 hQ
        hA3.sigmaQ_lt_sigmaTilde
    have hRs_eq : Rs = Rc := (strictAntiOn_tumorGrowthFunc g ν hA1 hA2 hA3 hQ hQBar).injOn
      hRs_pos' hRc_pos (hFRs'.trans hFRc.symm)
    obtain ⟨δ, hδ, c₀, hc₀, h_left, h_right⟩ :=
      tumorGrowthFunc_linear_at_criticalRadius g ν hA1 hA2 hA3 hQBar
    change ∃ C > 0, ∃ c > 0, ∀ t ∈ Ici (0 : ℝ), |R t - Rs| ≤ C * Real.exp (-c * t)
    rw [hRs_eq] at hRs_pos' hFRs' hR_lim ⊢
    exact exp_conv_of_two_sided_slope hRs_pos' hFRs' hδ hc₀ h_left h_right hsol.continuousOn_R
      hR_lim hode
  · have hF_deriv : HasDerivAt F (deriv F Rs) Rs ∧ deriv F Rs < 0 := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hRs_le : Rs ≤ Rc := ((thm2_5 hA1 hA2 hA3 (hQ.trans hQBar)).2.1 ⟨hT, hlt.le⟩).1.2
        have hFc_neg : oneLayerGrowthFunc f g σ₀ σBar Rc < 0 := by
          rw [oneLayerGrowthFunc_at_criticalRadius hA1.isConsumptionRate_f hQ hQBar]
          exact (criticalGrowthFunc_neg_iff hA1.isConsumptionRate_f hA2 hQ
            hA3.sigmaQ_lt_sigmaTilde hQBar).mpr hlt
        have hRs_lt : Rs < Rc := lt_of_le_of_ne hRs_le fun h_eq ↦ by
          have hF1 : oneLayerGrowthFunc f g σ₀ σBar Rs = 0 := by
            rwa [← tumorGrowthFunc_of_le hRs_le]
          rw [h_eq] at hF1; linarith
        obtain ⟨hd, hneg⟩ := hasDerivAt_tumorGrowthFunc_of_lt_Rc g ν Rs hA1 hA2 hQ hQBar
          hRs_pos' hRs_lt
        exact ⟨hd.deriv ▸ hd, hd.deriv ▸ hneg⟩
      · have hRc_lt : Rc < Rs := ((thm2_5 hA1 hA2 hA3 (hQ.trans hQBar)).1 hgt).1
        obtain ⟨hd, hneg⟩ := hasDerivAt_tumorGrowthFunc_of_gt_Rc g ν Rs hA1 hA2 hA3 hQ hQBar
          hRc_lt
        exact ⟨hd.deriv ▸ hd, hd.deriv ▸ hneg⟩
    set c₀ := -deriv F Rs / 2; have hc₀ : 0 < c₀ := half_pos (neg_pos.mpr hF_deriv.2)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp hF_deriv.1) c₀ hc₀
    set δ := min (δ₁ / 2) (Rs / 4)
    have hδ : δ ∈ Ioo 0 (Rs / 2) :=
      ⟨lt_min (half_pos hδ₁) (by positivity), (min_le_right _ _).trans_lt (by linarith)⟩
    have h_sl : ∀ r ∈ Icc (Rs - δ) (Rs + δ), r ≠ Rs → (F r - F Rs) / (r - Rs) ≤ -c₀ :=
      fun r hr hne ↦ by
        have hdist : dist r Rs < δ₁ := by
          rw [Real.dist_eq, abs_lt]; have hδ_le : δ ≤ δ₁ / 2 := min_le_left _ _
          exact ⟨by linarith [hr.1, hδ_le, hδ₁], by linarith [hr.2, hδ_le, hδ₁]⟩
        have hb := hball hne hdist; rw [Real.dist_eq, slope_def_field, abs_lt] at hb
        dsimp [c₀] at *; linarith [hb.2]
    refine exp_conv_of_two_sided_slope hRs_pos' hFRs' hδ hc₀ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      hsol.continuousOn_R hR_lim hode
    · rcases eq_or_lt_of_le hr.2 with rfl | hlt; · simp
      have hs := (div_le_iff_of_neg (sub_neg.mpr hlt)).mp
        (h_sl r ⟨hr.1, hr.2.trans (le_add_of_nonneg_right hδ.1.le)⟩ hlt.ne); linarith
    · rcases eq_or_lt_of_le hr.1 with rfl | hgt; · simp
      have hs := (div_le_iff₀ (sub_pos.mpr hgt)).mp
        (h_sl r ⟨(sub_le_self Rs hδ.1.le).trans hr.1, hr.2⟩ hgt.ne'); linarith

/-! ### 5. Layer-Structure Transition (`cor3_3_i`, Erratum 3, `cor3_3_ii`) -/

/-- Transition from two-layer proliferating-quiescent state to one-layer proliferating state when
`σ_Q < σ̄ < σ^*` and `R₀ > R_c`: there exists a unique `T > 0` such that `R(t) > R_c` (with
positive quiescent core `ρ(R(t)) > 0`) on `(0, T)`, `R(T) = R_c`, and `R(t) ∈ (0, R_c]` for all
`t ≥ T`. -/
theorem cor3_3_i {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν R₀ : ℝ}
    {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν)
    (hQBar : σQ < σBar) (hLt : σBar < criticalNutrient f g σ₀ σQ)
    (hR₀ : criticalRadius f σ₀ σQ σBar < R₀)
    (hsol : IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R) :
    let Rc := criticalRadius f σ₀ σQ σBar
    ∃! T > 0,
      (∀ t ∈ Ioo 0 T, Rc < R t ∧ 0 < twoLayerCoreRadius f h σ₀ σQ σBar (R t)) ∧
      R T = Rc ∧ ∀ t ∈ Ici T, R t ∈ Ioc 0 Rc := by
  have hQ := hA3.sigma0_lt_sigmaQ
  have hBar : σ₀ < σBar := hQ.trans hQBar
  set Rc := criticalRadius f σ₀ σQ σBar
  set F := tumorGrowthFunc f h g σ₀ σQ σBar ν
  have hRc_pos : 0 < Rc := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  have hanti := strictAntiOn_tumorGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
  have hFRc_neg : F Rc < 0 := by
    dsimp only [F, Rc]
    rw [tumorGrowthFunc_of_le le_rfl,
      oneLayerGrowthFunc_at_criticalRadius hA1.isConsumptionRate_f hQ hQBar]
    exact (criticalGrowthFunc_neg_iff hA1.isConsumptionRate_f hA2 hQ
      hA3.sigmaQ_lt_sigmaTilde hQBar).mpr hLt
  have h_lim_lt : ∃ t₁ ∈ Ici (0 : ℝ), R t₁ < Rc := by
    rcases le_or_gt σBar σTilde with hle | hT
    · have hlim := (thm3_2 hA1 hA2 hA3 hBar hsol).1 hle
      obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hlim Rc hRc_pos
      refine ⟨max t₁ 0, le_max_right _ _, ?_⟩
      have h1 := ht₁ (max t₁ 0) (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_pos (hsol.R_pos _ (le_max_right _ _))] at h1
      exact h1
    · have hlim := (thm3_2 hA1 hA2 hA3 hBar hsol).2.1 ⟨hT, hLt.le⟩
      set Rs := stationaryRadius f h g σ₀ σQ σBar ν
      have hRs_mem := ((thm2_5 hA1 hA2 hA3 hBar).2.1 ⟨hT, hLt.le⟩).1
      have hFRs0 : oneLayerGrowthFunc f g σ₀ σBar Rs = 0 := by
        have := ((thm2_5 hA1 hA2 hA3 hBar).2.1 ⟨hT, hLt.le⟩).2.1
        rwa [tumorGrowthFunc_of_le hRs_mem.2] at this
      have hRs_lt : Rs < Rc := lt_of_le_of_ne hRs_mem.2 fun heq ↦ by
        rw [heq, ← tumorGrowthFunc_of_le le_rfl] at hFRs0; linarith
      obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hlim (Rc - Rs) (sub_pos.mpr hRs_lt)
      refine ⟨max t₁ 0, le_max_right _ _, ?_⟩
      have h1 := ht₁ (max t₁ 0) (le_max_left _ _)
      rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
  let S : Set ℝ := {t ∈ Ici (0 : ℝ) | R t ≤ Rc}
  have hS_ne : S.Nonempty := ⟨h_lim_lt.choose, h_lim_lt.choose_spec.1, h_lim_lt.choose_spec.2.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  have hS_closed : IsClosed S :=
    hsol.continuousOn_R.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  let T : ℝ := sInf S
  have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 ↦ by
    have hR0_le : R 0 ≤ Rc := h0 ▸ hT_mem.2
    rw [hsol.R_zero] at hR0_le; linarith
  have h_before : ∀ t ∈ Ioo 0 T, Rc < R t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact (csInf_le hS_bdd ⟨ht.1.le, hle⟩).not_gt ht.2
  have hRT_ge : Rc ≤ R T := by
    have hcont_left : ContinuousWithinAt R (Ioo 0 T) T :=
      (hsol.continuousOn_R T hT_mem.1).mono fun _ hx ↦ hx.1.le
    have hne : (𝓝[Ioo 0 T] T).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hT_pos]; infer_instance
    exact ge_of_tendsto hcont_left (eventually_nhdsWithin_of_forall fun t ht ↦ (h_before t ht).le)
  have hRT : R T = Rc := le_antisymm hT_mem.2 hRT_ge
  have h_after : ∀ t ∈ Ici T, R t ∈ Ioc 0 Rc := by
    let y : ℝ → ℝ := fun s ↦ R (T + s)
    let y' : ℝ → ℝ := fun s ↦ R (T + s) * F (R (T + s))
    have hode := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp hsol).2.2.2.2
    have hyd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Ici s) s := fun s hs ↦ by
      have hsT : T + s ∈ Ioi (0 : ℝ) :=
        mem_Ioi.mpr (add_pos_of_pos_of_nonneg hT_pos (mem_Ici.mp hs))
      have hd := (hode (T + s) hsT).comp s ((hasDerivAt_id' s).const_add T)
      rw [mul_one] at hd
      exact hd.hasDerivWithinAt
    have hyc : ContinuousOn y (Ici 0) := hsol.continuousOn_R.comp
      (continuous_const.add continuous_id).continuousOn fun s hs ↦
      mem_Ici.mpr (add_pos_of_pos_of_nonneg hT_pos (mem_Ici.mp hs)).le
    have hdec : ∀ s ∈ Ici (0 : ℝ), Rc < y s → y' s ≤ 0 := fun s hs hgt ↦ by
      have hRs_pos := hsol.R_pos (T + s)
        (mem_Ici.mpr (add_pos_of_pos_of_nonneg hT_pos (mem_Ici.mp hs)).le)
      have hFs : F (y s) < 0 := hFRc_neg.trans' (hanti hRc_pos hRs_pos hgt)
      exact mul_nonpos_of_nonneg_of_nonpos hRs_pos.le hFs.le
    have hle_after := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hyc hyd
      (by simpa [y] using hRT.le) hdec
    intro t ht
    refine ⟨hsol.R_pos t (hT_pos.le.trans ht), ?_⟩
    simpa [y, add_sub_cancel] using hle_after (t - T) (sub_nonneg.mpr ht)
  refine ⟨T, ⟨hT_pos, fun t ht ↦ ⟨h_before t ht,
      twoLayerCoreRadius_pos_of_gt hA1 hQ hQBar (h_before t ht)⟩, hRT, h_after⟩,
    fun T' ⟨hT'0, hT'1, hT'eq, hT'2⟩ ↦ ?_⟩
  rcases lt_trichotomy T' T with hlt | rfl | hgt
  · linarith [h_before T' ⟨hT'0, hlt⟩, hT'eq]
  · rfl
  · let m := (T + T') / 2
    have hm1 : m ∈ Ioo 0 T' := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm2 : m ∈ Ici T := mem_Ici.mpr (by dsimp [m]; linarith)
    linarith [(hT'1 m hm1).1, (h_after m hm2).2]

/-- Erratum 3 boundary disproof: no `T > 0` can satisfy `R(t) ≤ R_c` for `t ∈ (0, T)` and
`R_c < R(t)` for `t ∈ [T, +∞)` because continuity of `R` from the left forces `R(T) ≤ R_c`. -/
theorem errata_cor3_3_ii_boundary_disproof {f h g : ℝ → ℝ} {σ₀ σQ σBar ν R₀ : ℝ}
    {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hsol : IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R) :
    let Rc := criticalRadius f σ₀ σQ σBar
    ¬ ∃ T > 0, (∀ t ∈ Ioo 0 T, R t ≤ Rc) ∧ (∀ t ∈ Ici T, Rc < R t) := by
  rintro Rc ⟨T, hT, h_le, h_gt⟩
  have hcont : ContinuousWithinAt R (Ioo 0 T) T :=
    (hsol.continuousOn_R T hT.le).mono fun _ hx ↦ hx.1.le
  have hne : (𝓝[Ioo 0 T] T).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hT]; infer_instance
  have hRT_le : R T ≤ Rc := le_of_tendsto hcont (eventually_nhdsWithin_of_forall h_le)
  linarith [h_gt T le_rfl]

private lemma shellSolZero_ge_quad {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {r : ℝ} (hHat : σ₀ < σHat) (hr : 0 ≤ r) :
    σHat + f σHat / 6 * r ^ 2 ≤ shellSolZero f σ₀ σHat r := by
  rw [shellSolZero_eq_integral hf σHat hr]
  have hm := intervalIntegral.integral_mono_on (μ := volume) hr
    ((by fun_prop : ContinuousOn (fun α : ℝ ↦ (f σHat / 3) * α) (Icc 0 r)
      ).intervalIntegrable_of_Icc (μ := volume) hr)
    (((continuousOn_zeroVolterraRHS_shellSolZero hf σHat).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hr) fun α hα ↦ by
      rw [zeroVolterraRHS_def]
      have hc_u : ContinuousOn
          (fun u : ℝ ↦ u ^ 2 * fExt f σ₀ (shellSolZero f σ₀ σHat (α * u))) (Icc 0 1) :=
        (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn
          ((continuousOn_shellSolZero hf σHat).comp
            (continuous_const.mul continuous_id).continuousOn fun u hu ↦ mul_nonneg hα.1 hu.1))
      have hin := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        ((by fun_prop : ContinuousOn (fun u : ℝ ↦ u ^ 2 * f σHat) (Icc 0 1)
          ).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hc_u.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun u hu ↦ by
          have hge := shellSolZero_ge_sigmaHat hf hHat.le (mul_nonneg hα.1 hu.1)
          rw [fExt_eq_of_ge (hHat.le.trans hge)]
          exact mul_le_mul_of_nonneg_left
            (hf.strictMonoOn.monotoneOn hHat.le (hHat.le.trans hge) hge) (sq_nonneg u)
      rw [intervalIntegral.integral_mul_const, integral_pow] at hin
      calc (f σHat / 3) * α = α * (f σHat / 3) := by ring
        _ ≤ α * _ := mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) hin) hα.1
  have heval : ∫ α in (0 : ℝ)..r, (f σHat / 3) * α = f σHat / 6 * r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith

/-- Non-vacuous concrete counterexample for Erratum 3 under `(A1)`–`(A3)` and `σ^* < σ̄`,
`0 < R₀ < R_c < R_s` (`f(s) = s`, `h(s) = s / 2`, `g(s) = s - 2`, `σ₀ = 0`, `σ_Q = 1`, `σ̃ = 2`,
`ν = 1`, `σ̄ = shellSolZero f 0 1 8`, `R_c = 8`, `R₀ = 1`). -/
theorem errata_cor3_3_ii_counterexample :
    let f := linearConsumption 1 0
    let h := linearConsumption (1 / 2) 0
    let g := linearProliferation 1 2
    let σ₀ : ℝ := 0
    let σQ : ℝ := 1
    let σTilde : ℝ := 2
    let ν : ℝ := 1
    let σBar := shellSolZero f σ₀ σQ 8
    let R₀ : ℝ := 1
    let Rc := criticalRadius f σ₀ σQ σBar
    ∃ (σ : ℝ → ℝ → ℝ) (R : ℝ → ℝ),
      ConditionA1 f h σ₀ σQ ∧ ConditionA2 g σ₀ σTilde ∧ ConditionA3 g σ₀ σQ σTilde ν ∧
      criticalNutrient f g σ₀ σQ < σBar ∧ 0 < R₀ ∧ R₀ < Rc ∧
      Rc < stationaryRadius f h g σ₀ σQ σBar ν ∧
      IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R ∧
      ¬ ∃ T > 0, (∀ t ∈ Ioo 0 T, R t ≤ Rc) ∧ (∀ t ∈ Ici T, Rc < R t) := by
  dsimp only
  let f := linearConsumption 1 0; let h := linearConsumption (1 / 2) 0
  let g := linearProliferation 1 2; let σBar := shellSolZero f 0 1 8
  have hA1 : ConditionA1 f h 0 1 := conditionA1_linear (by norm_num) (by norm_num) (by norm_num)
  have hA2 : ConditionA2 g 0 2 := conditionA2_linear (by norm_num) (by norm_num)
  have hA3 : ConditionA3 g 0 1 2 1 :=
    conditionA3_linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQBar : (1 : ℝ) < σBar := by
    have hq := shellSolZero_ge_quad hA1.isConsumptionRate_f 1 zero_lt_one
      (by norm_num : (0 : ℝ) ≤ 8)
    simp only [f, linearConsumption_apply, sub_zero, one_mul] at hq; dsimp [σBar]; linarith
  have hRc_eq : criticalRadius f 0 1 σBar = 8 := (eq_criticalRadius_of_eq
    hA1.isConsumptionRate_f zero_lt_one hQBar (by norm_num : (0 : ℝ) ≤ 8) rfl).symm
  have h_star : criticalNutrient f g 0 1 < σBar := by
    rw [← criticalGrowthFunc_pos_iff hA1.isConsumptionRate_f hA2 zero_lt_one one_lt_two hQBar,
      criticalGrowthFunc_def]
    have hRc0 := (criticalRadius_pos hA1.isConsumptionRate_f zero_lt_one hQBar).le
    have hc_int : ContinuousOn (fun s ↦ g (criticalScaledProfile f 0 1 σBar s) * s ^ 2)
        (Icc 0 1) := by
      have hcs : ContinuousOn (criticalScaledProfile f 0 1 σBar) (Icc 0 1) :=
        ((continuousOn_shellSolZero hA1.isConsumptionRate_f 1).comp
          (by fun_prop : Continuous (fun s : ℝ ↦ s * criticalRadius f 0 1 σBar)).continuousOn
          fun s (hs : s ∈ Icc (0 : ℝ) 1) ↦ mul_nonneg hs.1 hRc0).congr fun s _ ↦ by
            rw [Function.comp_apply, criticalScaledProfile_def]
      exact (hA2.contDiffOn_g.continuousOn.comp hcs fun s hs ↦ by
        rw [criticalScaledProfile_def]
        exact zero_le_one.trans (shellSolZero_ge_sigmaHat hA1.isConsumptionRate_f zero_le_one
          (mul_nonneg hs.1 hRc0))).mul (continuousOn_id.pow 2)
    have hi1 : IntervalIntegrable (fun s ↦ g (criticalScaledProfile f 0 1 σBar s) * s ^ 2)
        volume 0 (1 / 2) :=
      (hc_int.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun s ↦ g (criticalScaledProfile f 0 1 σBar s) * s ^ 2)
        volume (1 / 2) 1 :=
      (hc_int.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have h_add := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h_lo : -(1 / 24 : ℝ) ≤
        ∫ s in (0 : ℝ)..(1 / 2), g (criticalScaledProfile f 0 1 σBar s) * s ^ 2 := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        ((by fun_prop : ContinuousOn (fun s : ℝ ↦ (-1 : ℝ) * s ^ 2) (Icc 0 (1 / 2))
          ).intervalIntegrable_of_Icc (by norm_num)) hi1 fun s hs ↦ by
          have hge := shellSolZero_ge_sigmaHat hA1.isConsumptionRate_f zero_le_one
            (mul_nonneg hs.1 hRc0)
          rw [criticalScaledProfile_def]; dsimp only [g]
          have hg1 : (-1 : ℝ) ≤ linearProliferation 1 2
              (shellSolZero f 0 1 (s * criticalRadius f 0 1 σBar)) := by
            rw [linearProliferation_apply]; linarith
          exact mul_le_mul_of_nonneg_right hg1 (sq_nonneg s)
      rw [intervalIntegral.integral_const_mul, integral_pow] at hm; norm_num at hm; linarith
    have h_hi : (7 / 24 : ℝ) ≤
        ∫ s in (1 / 2 : ℝ)..1, g (criticalScaledProfile f 0 1 σBar s) * s ^ 2 := by
      have h4 : (3 : ℝ) ≤ shellSolZero f 0 1 4 := by
        have hq :=
          shellSolZero_ge_quad hA1.isConsumptionRate_f 1 zero_lt_one (by norm_num : (0 : ℝ) ≤ 4)
        simp only [f, linearConsumption_apply, sub_zero, one_mul] at hq; linarith
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        ((by fun_prop : ContinuousOn (fun s : ℝ ↦ (1 : ℝ) * s ^ 2) (Icc (1 / 2) 1)
          ).intervalIntegrable_of_Icc (by norm_num)) hi2 fun s hs ↦ by
          have hs8 : 4 ≤ s * criticalRadius f 0 1 σBar := by rw [hRc_eq]; linarith [hs.1]
          have hmono := (strictMonoOn_shellSolZero hA1.isConsumptionRate_f zero_lt_one).monotoneOn
            (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4)) (mem_Ici.mpr (by linarith [hs8])) hs8
          rw [criticalScaledProfile_def]; dsimp only [g]
          have hg1 : (1 : ℝ) ≤ linearProliferation 1 2
              (shellSolZero f 0 1 (s * criticalRadius f 0 1 σBar)) := by
            rw [linearProliferation_apply]; linarith
          exact mul_le_mul_of_nonneg_right hg1 (sq_nonneg s)
      rw [intervalIntegral.integral_const_mul, integral_pow] at hm; norm_num at hm; linarith
    linarith
  have hBar0 : (0 : ℝ) < σBar := zero_lt_one.trans hQBar
  obtain ⟨σ, R, hsol⟩ := (thm3_1 hA1 hA2 hA3 hBar0 zero_lt_one).1
  refine ⟨σ, R, hA1, hA2, hA3, h_star, zero_lt_one, by rw [hRc_eq]; norm_num,
    ((thm2_5 hA1 hA2 hA3 hBar0).1 h_star).1, hsol, errata_cor3_3_ii_boundary_disproof hsol⟩

/-- Sharp repaired transition from one-layer proliferating state to two-layer
proliferating-quiescent state when `σ^* < σ̄` and `R₀ < R_c`: there exists a unique `T > 0` such
that `R(t) ∈ (0, R_c]` for `t ∈ [0, T)`, `R(T) = R_c`, and `R(t) > R_c` (with positive quiescent
core `ρ(R(t)) > 0`) for all `t > T`. -/
theorem cor3_3_ii {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν R₀ : ℝ}
    {σ : ℝ → ℝ → ℝ} {R : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν)
    (h_star : criticalNutrient f g σ₀ σQ < σBar)
    (hR₀_lt : R₀ < criticalRadius f σ₀ σQ σBar)
    (hsol : IsTransientTumorSol f h g σ₀ σQ σBar ν R₀ σ R) :
    let Rc := criticalRadius f σ₀ σQ σBar
    ∃! T > 0,
      (∀ t ∈ Ico 0 T, R t ∈ Ioc 0 Rc) ∧ R T = Rc ∧
      ∀ t ∈ Ioi T, Rc < R t ∧ 0 < twoLayerCoreRadius f h σ₀ σQ σBar (R t) := by
  have hQ := hA3.sigma0_lt_sigmaQ; have hQT := hA3.sigmaQ_lt_sigmaTilde
  have hT : σTilde < σBar :=
    (sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT).trans h_star
  have hQBar : σQ < σBar := hQT.trans hT; have hBar : σ₀ < σBar := hQ.trans hQBar
  set Rc := criticalRadius f σ₀ σQ σBar; set Rs := stationaryRadius f h g σ₀ σQ σBar ν
  set F := tumorGrowthFunc f h g σ₀ σQ σBar ν
  have hRc_pos : 0 < Rc := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  have hRc_lt_Rs : Rc < Rs := ((thm2_5 hA1 hA2 hA3 hBar).1 h_star).1
  have hFRs0 : F Rs = 0 := ((thm2_5 hA1 hA2 hA3 hBar).1 h_star).2.1
  have hanti := strictAntiOn_tumorGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
  have hFRc_pos : 0 < F Rc := hFRs0 ▸ hanti hRc_pos (hRc_pos.trans hRc_lt_Rs) hRc_lt_Rs
  have hR_lim := ((thm3_2 hA1 hA2 hA3 hBar hsol).2.2 h_star).1
  have h_lim_gt : ∃ t₁ ∈ Ici (0 : ℝ), Rc < R t₁ := by
    obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hR_lim (Rs - Rc) (sub_pos.mpr hRc_lt_Rs)
    refine ⟨max t₁ 0, le_max_right _ _, ?_⟩
    have h1 := ht₁ (max t₁ 0) (le_max_left _ _); rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  let S : Set ℝ := {t ∈ Ici (0 : ℝ) | Rc ≤ R t}
  have hS_ne : S.Nonempty := ⟨h_lim_gt.choose, h_lim_gt.choose_spec.1, h_lim_gt.choose_spec.2.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  have hS_closed : IsClosed S :=
    hsol.continuousOn_R.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  let T : ℝ := sInf S
  have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 ↦ by
    have hR0_ge : Rc ≤ R 0 := h0 ▸ hT_mem.2; rw [hsol.R_zero] at hR0_ge; linarith
  have h_before : ∀ t ∈ Ico 0 T, R t ∈ Ioc 0 Rc := fun t ht ↦
    ⟨hsol.R_pos t ht.1, (not_le.mp fun hle ↦ (csInf_le hS_bdd ⟨ht.1, hle⟩).not_gt ht.2).le⟩
  have hRT_le : R T ≤ Rc := by
    have hne : (𝓝[Ico 0 T] T).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hT_pos]; infer_instance
    exact le_of_tendsto ((hsol.continuousOn_R T hT_mem.1).mono Ico_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun t ht ↦ (h_before t ht).2)
  have hRT : R T = Rc := le_antisymm hRT_le hT_mem.2
  have hode := ((isTransientTumorSol_iff_ode_gt g hA1 hQ hQBar).mp hsol).2.2.2.2
  have hslopeT : Tendsto (slope R T) (𝓝[>] T) (𝓝 (Rc * F Rc)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hRT ▸ hode T hT_pos)).mono_left
      (nhdsWithin_mono T fun _ (hs : T < _) ↦ ne_of_gt hs)
  obtain ⟨ε, hε, hball_slope⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslopeT (Rc * F Rc)
    (mul_pos hRc_pos hFRc_pos)
  have h_after : ∀ t ∈ Ioi T, Rc < R t ∧ 0 < twoLayerCoreRadius f h σ₀ σQ σBar (R t) :=
    fun t ht ↦ by
    let δ := min ((t - T) / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr ht)) (half_pos hε)
    have hδ_lt_t : δ < t - T := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr ht))
    have hTδ_gt : Rc < R (T + δ) := by
      have hb := hball_slope (by linarith : T < T + δ) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hε))
      rw [Real.dist_eq, slope_def_field, add_sub_cancel_left, hRT] at hb
      have hpos_sl : 0 < (R (T + δ) - Rc) / δ := by linarith [(abs_lt.mp hb).1]
      linarith [(div_pos_iff_of_pos_right hδ_pos).mp hpos_sl]
    let y : ℝ → ℝ := fun s ↦ -R (T + δ + s)
    let y' : ℝ → ℝ := fun s ↦ -(R (T + δ + s) * F (R (T + δ + s)))
    have hyd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Ici 0) s := fun s hs ↦ by
      have hd := ((hode (T + δ + s) (mem_Ioi.mpr (by linarith [mem_Ici.mp hs, hT_pos, hδ_pos]))
        ).comp s ((hasDerivAt_id' s).const_add (T + δ))).neg
      rw [mul_one] at hd; exact hd.hasDerivWithinAt
    have hdec : ∀ s ∈ Ici (0 : ℝ), -Rc ≤ y s → y' s < 0 := fun s hs hge ↦ by
      have hRs_pos := hsol.R_pos (T + δ + s)
        (mem_Ici.mpr (by linarith [mem_Ici.mp hs, hT_pos, hδ_pos]))
      have hR_le : R (T + δ + s) ≤ Rc := by dsimp [y] at hge; linarith
      exact neg_lt_zero.mpr (mul_pos hRs_pos
        (hFRc_pos.trans_le (hanti.antitoneOn hRs_pos hRc_pos hR_le)))
    have hlt_after := ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici hyd
      (by dsimp [y]; rw [add_zero]; linarith) hdec
    have hRt_gt : Rc < R t := by
      have h1 := hlt_after (t - (T + δ)) (mem_Ici.mpr (by linarith))
      dsimp [y] at h1; rw [show T + δ + (t - (T + δ)) = t by ring] at h1; linarith
    exact ⟨hRt_gt, twoLayerCoreRadius_pos_of_gt hA1 hQ hQBar hRt_gt⟩
  refine ⟨T, ⟨hT_pos, h_before, hRT, h_after⟩, fun T' ⟨hT'0, hT'1, hT'eq, hT'2⟩ ↦ ?_⟩
  rcases lt_trichotomy T' T with hlt | rfl | hgt
  · let m := (T' + T) / 2
    linarith [(hT'2 m (mem_Ioi.mpr (by dsimp [m]; linarith))).1,
      (h_before m ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩).2]
  · rfl
  · let m := (T + T') / 2
    linarith [(h_after m (mem_Ioi.mpr (by dsimp [m]; linarith))).1,
      (hT'1 m ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩).2]

end Papers.arxiv_2501_04212
