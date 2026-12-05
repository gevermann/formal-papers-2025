module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Marco Marin, Emeric Roulley,
   "Filamentation near monotone zonal vortex caps", arXiv:2505.12197,
   https://arxiv.org/abs/2505.12197. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12197/README.md.
-/

public import Papers.arxiv_2505_12197.CaprinoMarchioro
public import Papers.arxiv_2505_12197.ZonalFlow

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Biot–Savart Velocity Bounds and Unconditional `L^∞` Stability

Proofs of the Biot–Savart `L^∞` velocity bound for bounded vorticities and vortex caps, together
with the unconditional `L^∞` velocity perturbation estimates near monotone zonal profiles in
`L^∞(𝕊²)` and monotone zonal vortex caps (`Lemma \ref{lem convol}`(ii)–(iii)).

## Main declarations

* `Papers.arxiv_2505_12197.orthoGradChart_streamFunction_norm_le`: chart Biot–Savart velocity
  bound `‖∇^⊥ G[ω](θ, φ)‖ ≤ 2 √(2 / π) √(‖ω‖_{L^∞} ‖ω‖_{L^1})` (`Lemma \ref{lem convol}`(ii)).
* `Papers.arxiv_2505_12197.vortexCap_velocity_norm_le`: global uniform velocity bound
  `‖u(t, x)‖ ≤ 2 √2 (M + 2 |γ|)` for vortex cap solutions on all of `𝕊²`
  (`Lemma \ref{lem convol}`(ii)).
* `Papers.arxiv_2505_12197.velocity_diff_norm_le_of_monotone_zonal`,
  `Papers.arxiv_2505_12197.velocity_diff_norm_lt_of_monotone_zonal`: unconditional `L^∞(𝕊²)`
  velocity perturbation bounds for general `BarotropicSolution`s near monotone zonal profiles
  (`Lemma \ref{lem convol}`(iii)).
* `Papers.arxiv_2505_12197.velocity_diff_norm_le_vortexCap`,
  `Papers.arxiv_2505_12197.velocity_diff_chart_norm_le_vortexCap`: unconditional global and
  chart velocity perturbation bounds for vortex cap solutions (`Lemma \ref{lem convol}`(iii)).

## Source correspondence

* `main.tex` (`arXiv:2505.12197`):
  - Section 2.2: Lemma 2.3(ii)–(iii).

## Formalization Notes

None in this module; see `Papers/arxiv_2505_12197/README.md` (`## Formalization Notes`).

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12197

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology InnerProductSpace

/-! ### 1. Biot–Savart Velocity Bounds (`Lemma \ref{lem convol}`(ii)) -/

private lemma abs_integral_inner_div_norm_sq_mul_le {ω : UnitSphere2 → ℝ} (hω : Measurable ω)
    (hω_top : eLpNorm ω ∞ sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) :
    |∫ y : UnitSphere2,
        (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ /
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
        ∂sphereSurfaceMeasure| ≤
      ∫ y : UnitSphere2,
        |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
        ∂sphereSurfaceMeasure := by
  let M : ℝ := (eLpNorm ω ∞ sphereSurfaceMeasure).toReal
  have hnorm_le :
      |∫ y : UnitSphere2,
        (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ /
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
        ∂sphereSurfaceMeasure| ≤
      ∫ y : UnitSphere2,
        ‖(⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ /
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y‖
        ∂sphereSurfaceMeasure := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y : UnitSphere2 ↦
        (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ /
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y)
      (μ := sphereSurfaceMeasure)
  have hint_lhs :
      Integrable
        (fun y : UnitSphere2 ↦
          ‖(⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ /
            ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y‖)
        sphereSurfaceMeasure := by
    refine Integrable.mono' ((integrable_inv_norm x).const_mul M)
      (Measurable.mul (by fun_prop) hω).norm.aestronglyMeasurable ?_
    filter_upwards [ae_abs_le_eLpNorm_top_toReal hω hω_top,
      compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton x)] with y hy hyne
    rw [mem_compl_iff, mem_singleton_iff] at hyne
    have hd_pos : 0 < ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyne (Subtype.ext h.symm))
    simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hd_pos)]
    set d : ℝ := ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
    have hcs : |⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ| ≤ d :=
      le_trans (abs_real_inner_le_norm _ _)
        (by simpa using mul_le_mul_of_nonneg_left hv hd_pos.le)
    have hfrac : d / d ^ 2 = 1 / d := by field_simp [hd_pos.ne']
    calc
      (|⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ| / d ^ 2) * |ω y|
        ≤ (d / d ^ 2) * M :=
          mul_le_mul (div_le_div_of_nonneg_right hcs (sq_nonneg d)) hy
            (abs_nonneg _) (by positivity)
      _ = M * (1 / d) := by rw [hfrac]; ring
  have hint_rhs :
      Integrable
        (fun y : UnitSphere2 ↦
          |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
        sphereSurfaceMeasure := by
    refine Integrable.mono' ((integrable_inv_norm x).const_mul M)
      ((continuous_abs.measurable.comp hω).div (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_abs_le_eLpNorm_top_toReal hω hω_top] with y hy
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_norm, div_eq_mul_inv, one_div]
    exact mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr (norm_nonneg _))
  calc
    |∫ y : UnitSphere2,
        (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ /
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
        ∂sphereSurfaceMeasure|
      ≤ ∫ y : UnitSphere2,
          ‖(⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ /
            ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y‖
          ∂sphereSurfaceMeasure := hnorm_le
    _ ≤ ∫ y : UnitSphere2,
          |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure := by
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton x)] with y hyne
        rw [mem_compl_iff, mem_singleton_iff] at hyne
        have hd_pos : 0 < ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyne (Subtype.ext h.symm))
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hd_pos)]
        set d : ℝ := ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
        have hcs : |⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ| ≤ d :=
          le_trans (abs_real_inner_le_norm _ _)
            (by simpa using mul_le_mul_of_nonneg_left hv hd_pos.le)
        have hfrac : d / d ^ 2 = 1 / d := by field_simp [hd_pos.ne']
        calc
          (|⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ| / d ^ 2) * |ω y|
            ≤ (d / d ^ 2) * |ω y| :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hcs (sq_nonneg d)) (abs_nonneg _)
          _ = |ω y| / d := by rw [hfrac]; ring

/-- Biot–Savart `L^∞` velocity bound (`Lemma \ref{lem convol}`(ii)):
`‖∇^⊥ G[ω](θ, φ)‖ ≤ 2 √(2 / π) √(‖ω‖_{L^∞} ‖ω‖_{L^1})`. -/
theorem orthoGradChart_streamFunction_norm_le {ω : UnitSphere2 → ℝ} (hω : Measurable ω)
    (hω_top : eLpNorm ω ∞ sphereSurfaceMeasure ≠ ⊤)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    ‖orthoGradChart (fun θ' φ' ↦ streamFunction ω (sphereChart1 θ' φ')) θ φ‖ ≤
      2 * Real.sqrt (2 / Real.pi) *
        Real.sqrt
          ((eLpNorm ω ∞ sphereSurfaceMeasure).toReal *
            (eLpNorm ω 1 sphereSurfaceMeasure).toReal) := by
  have hd_theta := hasDerivAt_streamFunction_curve hω hω_top
    (fun θ' ↦ hasDerivAt_sphereChart1_theta θ' φ)
    (continuous_unitVecTheta_theta φ)
    (fun θ' ↦ (unitVecTheta_norm θ' φ).le) θ
  have hd_phi := hasDerivAt_streamFunction_curve hω hω_top
    (fun φ' ↦ hasDerivAt_sphereChart1_phi θ φ')
    (continuous_unitVecPhi.const_smul (Real.sin θ))
    (fun φ' ↦ by
      rw [norm_smul, unitVecPhi_norm, mul_one, Real.norm_eq_abs]
      exact Real.abs_sin_le_one θ) φ
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  set x : UnitSphere2 := sphereChart1 θ φ
  have ha_le :
      |-((Real.sin θ)⁻¹ * deriv (fun φ' ↦ streamFunction ω (sphereChart1 θ φ')) φ)| ≤
      (1 / (2 * Real.pi)) *
        ∫ y : UnitSphere2,
          |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure := by
    rw [hd_phi.deriv]
    have hpull :
        (∫ y : UnitSphere2,
          (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)),
            Real.sin θ • unitVecPhi φ⟫_ℝ /
            ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
          ∂sphereSurfaceMeasure) =
        Real.sin θ *
          ∫ y : UnitSphere2,
            (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), unitVecPhi φ⟫_ℝ /
              ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
            ∂sphereSurfaceMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [inner_smul_right]; ring
    have heq :
        -((Real.sin θ)⁻¹ *
            ((1 / (2 * Real.pi)) *
              (Real.sin θ *
                ∫ y : UnitSphere2,
                  (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)),
                      unitVecPhi φ⟫_ℝ /
                    ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
                  ∂sphereSurfaceMeasure))) =
        -(1 / (2 * Real.pi)) *
          ∫ y : UnitSphere2,
            (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), unitVecPhi φ⟫_ℝ /
              ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
            ∂sphereSurfaceMeasure := by
      field_simp [hsin_ne, Real.pi_pos.ne']
    rw [hpull, heq, abs_mul, abs_neg, abs_div, abs_one,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_inner_div_norm_sq_mul_le hω hω_top x (unitVecPhi_norm φ).le) (by positivity)
  have hb_le :
      |deriv (fun θ' ↦ streamFunction ω (sphereChart1 θ' φ)) θ| ≤
      (1 / (2 * Real.pi)) *
        ∫ y : UnitSphere2,
          |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure := by
    rw [hd_theta.deriv, abs_mul, abs_div, abs_one, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_inner_div_norm_sq_mul_le hω hω_top x (unitVecTheta_norm θ φ).le) (by positivity)
  have habs_meas : Measurable (fun y ↦ |ω y|) := continuous_abs.measurable.comp hω
  have hpot := chordalInvConv_norm_le (f := fun y ↦ |ω y|) habs_meas
    (by
      have heq :
          eLpNorm (fun y ↦ |ω y|) ∞ sphereSurfaceMeasure =
            eLpNorm ω ∞ sphereSurfaceMeasure := by
        rw [eLpNorm_exponent_top habs_meas.aestronglyMeasurable,
          eLpNorm_exponent_top hω.aestronglyMeasurable]
        simp only [eLpNormEssSup, Real.eNorm_eq_ofReal_abs, abs_abs]
      rwa [heq]) x
  have hpot_nonneg :
      0 ≤ ∫ y : UnitSphere2,
        |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
        ∂sphereSurfaceMeasure :=
    integral_nonneg fun _ ↦ by positivity
  rw [abs_of_nonneg hpot_nonneg] at hpot
  have htop_abs :
      (eLpNorm (fun y ↦ |ω y|) ∞ sphereSurfaceMeasure).toReal =
      (eLpNorm ω ∞ sphereSurfaceMeasure).toReal := by
    congr 1
    rw [eLpNorm_exponent_top habs_meas.aestronglyMeasurable,
      eLpNorm_exponent_top hω.aestronglyMeasurable]
    simp only [eLpNormEssSup, Real.eNorm_eq_ofReal_abs, abs_abs]
  have hone_abs :
      (eLpNorm (fun y ↦ |ω y|) 1 sphereSurfaceMeasure).toReal =
      (eLpNorm ω 1 sphereSurfaceMeasure).toReal := by
    congr 1
    rw [eLpNorm_one_eq_lintegral_eNorm habs_meas.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hω.aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs, abs_abs]
  rw [htop_abs, hone_abs] at hpot
  rw [orthoGradChart_def]
  calc
    ‖(-((Real.sin θ)⁻¹ * deriv (fun φ' ↦ streamFunction ω (sphereChart1 θ φ')) φ)) •
          unitVecTheta θ φ +
        deriv (fun θ' ↦ streamFunction ω (sphereChart1 θ' φ)) θ • unitVecPhi φ‖
      ≤ ‖(-((Real.sin θ)⁻¹ * deriv (fun φ' ↦ streamFunction ω (sphereChart1 θ φ')) φ)) •
            unitVecTheta θ φ‖ +
          ‖deriv (fun θ' ↦ streamFunction ω (sphereChart1 θ' φ)) θ • unitVecPhi φ‖ :=
          norm_add_le _ _
    _ = |-((Real.sin θ)⁻¹ * deriv (fun φ' ↦ streamFunction ω (sphereChart1 θ φ')) φ)| * 1 +
          |deriv (fun θ' ↦ streamFunction ω (sphereChart1 θ' φ)) θ| * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            unitVecTheta_norm, unitVecPhi_norm]
    _ ≤ (1 / Real.pi) *
          ∫ y : UnitSphere2,
            |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
            ∂sphereSurfaceMeasure := by
          have hhalf :
              (1 / (2 * Real.pi)) *
                  (∫ y : UnitSphere2,
                    |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
                    ∂sphereSurfaceMeasure) +
                (1 / (2 * Real.pi)) *
                  (∫ y : UnitSphere2,
                    |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
                    ∂sphereSurfaceMeasure) =
              (1 / Real.pi) *
                ∫ y : UnitSphere2,
                  |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
                  ∂sphereSurfaceMeasure := by ring
          linarith
    _ ≤ (1 / Real.pi) *
          (2 * Real.sqrt (2 * Real.pi) *
            Real.sqrt
              ((eLpNorm ω ∞ sphereSurfaceMeasure).toReal *
                (eLpNorm ω 1 sphereSurfaceMeasure).toReal)) :=
          mul_le_mul_of_nonneg_left hpot (by positivity)
    _ = 2 * Real.sqrt (2 / Real.pi) *
          Real.sqrt
            ((eLpNorm ω ∞ sphereSurfaceMeasure).toReal *
              (eLpNorm ω 1 sphereSurfaceMeasure).toReal) := by
          have hpi_pos : 0 < Real.pi := Real.pi_pos
          have hsq :
              ((1 / Real.pi) * (2 * Real.sqrt (2 * Real.pi))) ^ 2 =
              (2 * Real.sqrt (2 / Real.pi)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (by positivity)]
            field_simp [hpi_pos.ne']
          have h1_nonneg : 0 ≤ (1 / Real.pi) * (2 * Real.sqrt (2 * Real.pi)) := by positivity
          have h2_nonneg : 0 ≤ 2 * Real.sqrt (2 / Real.pi) := by positivity
          have hcoeff :
              (1 / Real.pi) * (2 * Real.sqrt (2 * Real.pi)) = 2 * Real.sqrt (2 / Real.pi) := by
            nlinarith [sq_nonneg ((1 / Real.pi) * (2 * Real.sqrt (2 * Real.pi)) -
              2 * Real.sqrt (2 / Real.pi))]
          rw [← mul_assoc, hcoeff]

private lemma abs_coordThree_le_one (x : UnitSphere2) :
    |(x : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := by
  have h := PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)
  rw [Real.norm_eq_abs] at h
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  linarith

/-- Global uniform velocity bound `‖u(t, x)‖ ≤ 2 √2 (M + 2 |γ|)` for vortex cap solutions on
all of `UnitSphere2`, including the poles (`Lemma \ref{lem convol}`(ii)). -/
theorem vortexCap_velocity_norm_le {γ : ℝ} (sol : VortexCapSolution γ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x : UnitSphere2, |sol.absVort0 x| ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (x : UnitSphere2) :
    ‖sol.velocity t x‖ ≤ 2 * Real.sqrt 2 * (M + 2 * |γ|) := by
  have hvort_meas : Measurable (sol.vort t) :=
    (sol.measurable_absVort ht).add (by fun_prop)
  have habs_bdd : ∀ y : UnitSphere2, |sol.absVort t y| ≤ M := by
    intro y
    obtain ⟨y₀, hy₀⟩ := (sol.bijective_flow t ht).2 y
    rw [← hy₀, sol.absVort_flow_eq ht y₀]
    exact hbound y₀
  have hvort_bdd : ∀ y : UnitSphere2, |sol.vort t y| ≤ M + 2 * |γ| := by
    intro y
    rw [VortexCapSolution.vort_def]
    calc
      |sol.absVort t y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2|
        ≤ |sol.absVort t y| + |2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2| := abs_add_le _ _
      _ = |sol.absVort t y| + 2 * |γ| * |(y : EuclideanSpace ℝ (Fin 3)) 2| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ M + 2 * |γ| * 1 := by
          gcongr
          · exact habs_bdd y
          · exact abs_coordThree_le_one y
      _ = M + 2 * |γ| := by ring
  have hvort_top : eLpNorm (sol.vort t) ∞ sphereSurfaceMeasure ≤ ENNReal.ofReal (M + 2 * |γ|) := by
    rw [eLpNorm_exponent_top hvort_meas.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun y ↦ ?_)
    simpa [Real.norm_eq_abs] using hvort_bdd y
  have hvort_top_ne : eLpNorm (sol.vort t) ∞ sphereSurfaceMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvort_top
  have hLinf_le : (eLpNorm (sol.vort t) ∞ sphereSurfaceMeasure).toReal ≤ M + 2 * |γ| :=
    ((ENNReal.toReal_le_toReal hvort_top_ne ENNReal.ofReal_ne_top).mpr hvort_top).trans
      (by simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ M + 2 * |γ|)])
  have hL1_le :
      (eLpNorm (sol.vort t) 1 sphereSurfaceMeasure).toReal ≤ 4 * Real.pi * (M + 2 * |γ|) := by
    have hint : Integrable (sol.vort t) sphereSurfaceMeasure :=
      Integrable.of_bound hvort_meas.aestronglyMeasurable (M + 2 * |γ|)
        (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hvort_bdd y)
    rw [eLpNorm_one_toReal_eq hvort_meas]
    calc
      ∫ y : UnitSphere2, |sol.vort t y| ∂sphereSurfaceMeasure
        ≤ ∫ _ : UnitSphere2, (M + 2 * |γ|) ∂sphereSurfaceMeasure :=
          integral_mono hint.abs (integrable_const _) hvort_bdd
      _ = 4 * Real.pi * (M + 2 * |γ|) := by
          rw [integral_const, Measure.real_def, sphereSurfaceMeasure_univ,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [VortexCapSolution.velocity_def]
  calc
    ‖biotSavartSphere (sol.vort t) x‖
      ≤ Real.sqrt (2 / Real.pi) *
          Real.sqrt
            ((eLpNorm (sol.vort t) ∞ sphereSurfaceMeasure).toReal *
              (eLpNorm (sol.vort t) 1 sphereSurfaceMeasure).toReal) :=
        biotSavartSphere_norm_le hvort_meas hvort_top_ne x
    _ ≤ Real.sqrt (2 / Real.pi) *
          Real.sqrt ((M + 2 * |γ|) * (4 * Real.pi * (M + 2 * |γ|))) := by
        gcongr
    _ = 2 * Real.sqrt 2 * (M + 2 * |γ|) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hsq :
            (2 / Real.pi) * ((M + 2 * |γ|) * (4 * Real.pi * (M + 2 * |γ|))) =
            (2 * (M + 2 * |γ|)) ^ 2 * 2 := by
          field_simp [Real.pi_pos.ne']; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring

/-! ### 2. General `L^∞(𝕊²)` Velocity Perturbation Bounds (`Lemma \ref{lem convol}`(iii)) -/

private lemma memLp_two_gamma_coordThree (γ : ℝ) :
    MemLp (fun y : UnitSphere2 ↦ 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) ∞
      sphereSurfaceMeasure :=
  MemLp.of_bound (by fun_prop : Measurable fun y : UnitSphere2 ↦
      2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2).aestronglyMeasurable
    (2 * |γ|) (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      nlinarith [abs_coordThree_le_one y, abs_nonneg γ])

private lemma eLpNorm_absVort0_top_ne_top {γ : ℝ} (sol : BarotropicSolution γ)
    (hsol_top : eLpNorm sol.vort0 ∞ sphereSurfaceMeasure ≠ ⊤) :
    eLpNorm sol.absVort0 ∞ sphereSurfaceMeasure ≠ ⊤ := by
  have heq : sol.absVort0 =
      sol.vort0 - fun y : UnitSphere2 ↦ 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2 := by
    ext y; dsimp only [Pi.sub_apply]; rw [BarotropicSolution.vort0_def]; ring
  have hmem0 : MemLp sol.vort0 ∞ sphereSurfaceMeasure := lt_top_iff_ne_top.mpr hsol_top
  rw [heq]
  exact (hmem0.sub (memLp_two_gamma_coordThree γ)).eLpNorm_ne_top

private lemma eLpNorm_vort_top_ne_top {γ : ℝ} (sol : BarotropicSolution γ)
    (hsol_top : eLpNorm sol.vort0 ∞ sphereSurfaceMeasure ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (sol.vort t) ∞ sphereSurfaceMeasure ≠ ⊤ := by
  have habs_top : eLpNorm (sol.absVort t) ∞ sphereSurfaceMeasure ≠ ⊤ := by
    rw [sol.eLpNorm_absVort_eq ∞ ht]
    exact eLpNorm_absVort0_top_ne_top sol hsol_top
  have hmem_abs : MemLp (sol.absVort t) ∞ sphereSurfaceMeasure := lt_top_iff_ne_top.mpr habs_top
  have heq : sol.vort t =
      sol.absVort t + fun y : UnitSphere2 ↦ 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2 := by
    ext y; exact sol.vort_def t y
  rw [heq]
  exact (hmem_abs.add (memLp_two_gamma_coordThree γ)).eLpNorm_ne_top

private lemma bddAbove_sqrt_eLpNorm_vort_sub {γ : ℝ} {f : ℝ → ℝ}
    (hf_top : eLpNorm (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2))
      ∞ sphereSurfaceMeasure ≠ ⊤)
    (sol : BarotropicSolution γ) (hsol_top : eLpNorm sol.vort0 ∞ sphereSurfaceMeasure ≠ ⊤) :
    BddAbove ((fun t : ℝ ↦
      Real.sqrt (eLpNorm (fun y : UnitSphere2 ↦
        sol.vort t y - (f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
          2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2))
        ∞ sphereSurfaceMeasure).toReal) '' Set.Ici (0 : ℝ)) := by
  let ζs : UnitSphere2 → ℝ := fun y ↦ f ((y : EuclideanSpace ℝ (Fin 3)) 2)
  have habs0_top : eLpNorm sol.absVort0 ∞ sphereSurfaceMeasure ≠ ⊤ :=
    eLpNorm_absVort0_top_ne_top sol hsol_top
  refine ⟨Real.sqrt (eLpNorm sol.absVort0 ∞ sphereSurfaceMeasure +
    eLpNorm ζs ∞ sphereSurfaceMeasure).toReal, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  have hdiff_eq : (fun y : UnitSphere2 ↦
      sol.vort t y - (f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
        2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)) = sol.absVort t - ζs := by
    ext y; dsimp only [Pi.sub_apply, ζs]; rw [BarotropicSolution.vort_def]; ring
  rw [hdiff_eq]
  have hle : eLpNorm (sol.absVort t - ζs) ∞ sphereSurfaceMeasure ≤
      eLpNorm sol.absVort0 ∞ sphereSurfaceMeasure + eLpNorm ζs ∞ sphereSurfaceMeasure := by
    calc
      eLpNorm (sol.absVort t - ζs) ∞ sphereSurfaceMeasure
        ≤ eLpNorm (sol.absVort t) ∞ sphereSurfaceMeasure +
            eLpNorm ζs ∞ sphereSurfaceMeasure := eLpNorm_sub_le le_top
      _ = eLpNorm sol.absVort0 ∞ sphereSurfaceMeasure +
            eLpNorm ζs ∞ sphereSurfaceMeasure := by rw [sol.eLpNorm_absVort_eq ∞ ht]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨habs0_top, hf_top⟩) hle

/-- Unconditional `L^∞(𝕊²)` velocity perturbation bound (`Lemma \ref{lem convol}`(iii)):
near any monotone zonal profile `ω_⋆(y) = f(y₃) + 2γ y₃` in `L^∞(𝕊²)`, every general
`BarotropicSolution` with bounded initial vorticity sufficiently `L¹`-close to `ω_⋆` satisfies
`‖u(t, x) - u_⋆(x)‖ ≤ ε √‖ω(t) - ω_⋆‖_{L^∞}` for all `t ≥ 0` and all `x ∈ 𝕊²`. -/
theorem velocity_diff_norm_le_of_monotone_zonal {γ : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_mono : Monotone f ∨ Antitone f)
    (hf_top : eLpNorm (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2))
      ∞ sphereSurfaceMeasure ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, ∀ sol : BarotropicSolution γ,
      eLpNorm sol.vort0 ∞ sphereSurfaceMeasure ≠ ⊤ →
      (∫ x : UnitSphere2,
        |sol.vort0 x - (f ((x : EuclideanSpace ℝ (Fin 3)) 2) +
          2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) < δ₁ →
      ∀ t ≥ 0, ∀ x : UnitSphere2,
        ‖sol.velocity t x -
          biotSavartSphere (fun y : UnitSphere2 ↦
            f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
            2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) x‖ ≤
          ε * Real.sqrt
            (eLpNorm (fun y : UnitSphere2 ↦
              sol.vort t y - (f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
                2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2))
              ∞ sphereSurfaceMeasure).toReal := by
  let ζs : UnitSphere2 → ℝ := fun y ↦ f ((y : EuclideanSpace ℝ (Fin 3)) 2)
  let ωs : UnitSphere2 → ℝ := fun y ↦
    f ((y : EuclideanSpace ℝ (Fin 3)) 2) + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2
  have hζs_meas : Measurable ζs := hf_meas.comp (by fun_prop)
  have hωs_meas : Measurable ωs := hζs_meas.add (by fun_prop)
  have hζs_mem_top : MemLp ζs ∞ sphereSurfaceMeasure := lt_top_iff_ne_top.mpr hf_top
  have hωs_mem_top : MemLp ωs ∞ sphereSurfaceMeasure :=
    hζs_mem_top.add (memLp_two_gamma_coordThree γ)
  have hf_L3 : eLpNorm ζs (ENNReal.ofReal 3) sphereSurfaceMeasure ≠ ⊤ :=
    (hζs_mem_top.mono_exponent le_top).eLpNorm_ne_top
  let ε' : ℝ := (Real.pi / 2) * ε ^ 2
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    caprino_marchioro_l1_stability (γ := γ) (p := 3) (by norm_num) hf_meas hf_mono hf_L3 hε'
  refine ⟨δ₁, hδ₁_pos, fun sol hsol_top hinit t ht x ↦ ?_⟩
  have hsol_mem_top : MemLp sol.vort0 ∞ sphereSurfaceMeasure := lt_top_iff_ne_top.mpr hsol_top
  have hsol_L3 : eLpNorm sol.vort0 (ENNReal.ofReal 3) sphereSurfaceMeasure ≠ ⊤ :=
    (hsol_mem_top.mono_exponent le_top).eLpNorm_ne_top
  have hL1_lt :
      (∫ y : UnitSphere2, |sol.vort t y - ωs y| ∂sphereSurfaceMeasure) < ε' :=
    (hδ₁ sol hsol_L3 hinit).1 t ht
  have hvort_t_top : eLpNorm (sol.vort t) ∞ sphereSurfaceMeasure ≠ ⊤ :=
    eLpNorm_vort_top_ne_top sol hsol_top ht
  let diff : UnitSphere2 → ℝ := fun y ↦ sol.vort t y - ωs y
  have hdiff_meas : Measurable diff := (sol.measurable_vort ht).sub hωs_meas
  have hdiff_top : eLpNorm diff ∞ sphereSurfaceMeasure ≠ ⊤ :=
    (MemLp.sub (lt_top_iff_ne_top.mpr hvort_t_top) hωs_mem_top).eLpNorm_ne_top
  have hvel_sub : sol.velocity t x - biotSavartSphere ωs x = biotSavartSphere diff x := by
    rw [BarotropicSolution.velocity_def]
    exact (biotSavartSphere_sub_of_top (sol.measurable_vort ht) hωs_meas hvort_t_top
      hωs_mem_top.eLpNorm_ne_top x).symm
  have hL1_eq : (eLpNorm diff 1 sphereSurfaceMeasure).toReal < ε' := by
    rw [eLpNorm_one_toReal_eq hdiff_meas]
    exact hL1_lt
  rw [hvel_sub]
  calc
    ‖biotSavartSphere diff x‖
      ≤ Real.sqrt (2 / Real.pi) *
          Real.sqrt ((eLpNorm diff ∞ sphereSurfaceMeasure).toReal *
            (eLpNorm diff 1 sphereSurfaceMeasure).toReal) :=
        biotSavartSphere_norm_le hdiff_meas hdiff_top x
    _ ≤ Real.sqrt (2 / Real.pi) *
          Real.sqrt ((eLpNorm diff ∞ sphereSurfaceMeasure).toReal * ε') := by
        gcongr
    _ = ε * Real.sqrt (eLpNorm diff ∞ sphereSurfaceMeasure).toReal := by
        dsimp only [ε']
        rw [← Real.sqrt_mul (by positivity)]
        have hsq :
            (2 / Real.pi) * ((eLpNorm diff ∞ sphereSurfaceMeasure).toReal *
              ((Real.pi / 2) * ε ^ 2)) =
            ε ^ 2 * (eLpNorm diff ∞ sphereSurfaceMeasure).toReal := by
          field_simp [Real.pi_pos.ne']
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le]

/-- Strict supremum `L^∞(𝕊²)` velocity perturbation bound (`Lemma \ref{lem convol}`(iii),
matching `main.tex:429` literally): whenever `ω₀ ≠ ω_⋆` a.e. (i.e. `0 < ‖ω₀ - ω_⋆‖_{L^∞}`),
`sup_{t ≥ 0} sup_{x ∈ 𝕊²} ‖u(t, x) - u_⋆(x)‖ < ε · sup_{t ≥ 0} √‖ω(t) - ω_⋆‖_{L^∞}`. -/
theorem velocity_diff_norm_lt_of_monotone_zonal {γ : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_mono : Monotone f ∨ Antitone f)
    (hf_top : eLpNorm (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2))
      ∞ sphereSurfaceMeasure ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, ∀ sol : BarotropicSolution γ,
      eLpNorm sol.vort0 ∞ sphereSurfaceMeasure ≠ ⊤ →
      0 < (eLpNorm (fun y : UnitSphere2 ↦
        sol.vort0 y - (f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
          2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2))
        ∞ sphereSurfaceMeasure).toReal →
      (∫ x : UnitSphere2,
        |sol.vort0 x - (f ((x : EuclideanSpace ℝ (Fin 3)) 2) +
          2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) < δ₁ →
      (∀ t ≥ 0, ∀ x : UnitSphere2,
        ‖sol.velocity t x -
          biotSavartSphere (fun y : UnitSphere2 ↦
            f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
            2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) x‖ <
          ε * sSup ((fun t : ℝ ↦
            Real.sqrt (eLpNorm (fun y : UnitSphere2 ↦
              sol.vort t y - (f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
                2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2))
              ∞ sphereSurfaceMeasure).toReal) '' Set.Ici (0 : ℝ))) ∧
      sSup ((fun t : ℝ ↦
        sSup (Set.range fun x : UnitSphere2 ↦
          ‖sol.velocity t x -
            biotSavartSphere (fun y : UnitSphere2 ↦
              f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
              2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) x‖)) '' Set.Ici (0 : ℝ)) <
        ε * sSup ((fun t : ℝ ↦
          Real.sqrt (eLpNorm (fun y : UnitSphere2 ↦
            sol.vort t y - (f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
              2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2))
            ∞ sphereSurfaceMeasure).toReal) '' Set.Ici (0 : ℝ)) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    velocity_diff_norm_le_of_monotone_zonal (γ := γ) hf_meas hf_mono hf_top (half_pos hε)
  refine ⟨δ₁, hδ₁_pos, fun sol hsol_top hne0 hinit ↦ ?_⟩
  let ωs : UnitSphere2 → ℝ := fun y ↦
    f ((y : EuclideanSpace ℝ (Fin 3)) 2) + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2
  let S_rhs : Set ℝ :=
    (fun t : ℝ ↦
      Real.sqrt (eLpNorm (fun y : UnitSphere2 ↦ sol.vort t y - ωs y)
        ∞ sphereSurfaceMeasure).toReal) '' Set.Ici (0 : ℝ)
  have hBdd_rhs : BddAbove S_rhs := bddAbove_sqrt_eLpNorm_vort_sub hf_top sol hsol_top
  have hsup_pos : 0 < sSup S_rhs := by
    have hv0 : (fun y : UnitSphere2 ↦ sol.vort 0 y - ωs y) =
        fun y : UnitSphere2 ↦ sol.vort0 y - ωs y := by
      ext y; rw [BarotropicSolution.vort_zero]
    have h0_mem : Real.sqrt (eLpNorm (fun y : UnitSphere2 ↦ sol.vort0 y - ωs y)
        ∞ sphereSurfaceMeasure).toReal ∈ S_rhs := ⟨0, le_rfl, by dsimp only; rw [hv0]⟩
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr hne0) (le_csSup hBdd_rhs h0_mem)
  have hpt_half : ∀ t ≥ 0, ∀ x : UnitSphere2,
      ‖sol.velocity t x - biotSavartSphere ωs x‖ ≤ (ε / 2) * sSup S_rhs := fun t ht x ↦
    (hδ₁ sol hsol_top hinit t ht x).trans
      (mul_le_mul_of_nonneg_left (le_csSup hBdd_rhs ⟨t, ht, rfl⟩) (by positivity))
  have hstrict : (ε / 2) * sSup S_rhs < ε * sSup S_rhs := by nlinarith
  refine ⟨fun t ht x ↦ lt_of_le_of_lt (hpt_half t ht x) hstrict, ?_⟩
  have hsup_le :
      sSup ((fun t : ℝ ↦
        sSup (Set.range fun x : UnitSphere2 ↦
          ‖sol.velocity t x - biotSavartSphere ωs x‖)) '' Set.Ici (0 : ℝ)) ≤
        (ε / 2) * sSup S_rhs := by
    refine csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact csSup_le ⟨_, ⟨northPole, rfl⟩⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hpt_half t ht x
  exact lt_of_le_of_lt hsup_le hstrict

/-! ### 3. Unconditional Vortex-Cap Velocity Perturbation Corollaries -/

/-- Unconditional global `L^∞(𝕊²)` velocity perturbation bound for vortex cap solutions
near any monotone zonal vortex cap (`Lemma \ref{lem convol}`(iii)). -/
theorem velocity_diff_norm_le_vortexCap {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, ∀ sol : VortexCapSolution γ,
      (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ₁ →
      ∀ t ≥ 0, ∀ x : UnitSphere2,
        ‖sol.velocity t x -
          biotSavartSphere (fun y : UnitSphere2 ↦
            cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) x‖ ≤
          ε * Real.sqrt
            (eLpNorm (fun y : UnitSphere2 ↦ sol.absVort t y - cap.profile y)
              ∞ sphereSurfaceMeasure).toReal := by
  obtain ⟨f, hf_meas, hf_mono, hf_bdd, hf_eq⟩ :=
    zonalVortexCap_exists_monotone_coordThree cap (cap.strictMono_or_strictAnti_of_isMonotone hmono)
  have hf_top : eLpNorm (fun x : UnitSphere2 ↦ f ((x : EuclideanSpace ℝ (Fin 3)) 2))
      ∞ sphereSurfaceMeasure ≠ ⊤ :=
    (MemLp.of_bound (hf_meas.comp (by fun_prop)).aestronglyMeasurable
      (∑ k : Fin cap.numZones, |cap.omega k|)
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)).eLpNorm_ne_top
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    velocity_diff_norm_le_of_monotone_zonal (γ := γ) hf_meas hf_mono hf_top hε
  refine ⟨δ₁, hδ₁_pos, fun sol hinit t ht x ↦ ?_⟩
  let bsol : BarotropicSolution γ := sol.toBarotropicSolution
  have hsol_top : eLpNorm bsol.vort0 ∞ sphereSurfaceMeasure ≠ ⊤ := by
    have habs0_mem : MemLp bsol.absVort0 ∞ sphereSurfaceMeasure :=
      MemLp.of_bound bsol.measurable_absVort0.aestronglyMeasurable
        (∑ k : Fin sol.numRegions, |sol.omega k|)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          change |sol.absVort 0 y| ≤ _
          rw [VortexCapSolution.absVort_def]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
          by_cases hk : y ∈ sol.region 0 k <;> simp [hk])
    have heq : bsol.vort0 =
        bsol.absVort0 + fun y : UnitSphere2 ↦ 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2 := by
      ext y; exact bsol.vort0_def y
    rw [heq]
    exact (habs0_mem.add (memLp_two_gamma_coordThree γ)).eLpNorm_ne_top
  have hinit' :
      (∫ y : UnitSphere2,
        |bsol.vort0 y - (f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
          2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)| ∂sphereSurfaceMeasure) < δ₁ := by
    refine lt_of_eq_of_lt (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)) hinit
    dsimp only
    rw [BarotropicSolution.vort0_def, ← hf_eq y]
    change |sol.absVort0 y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2 -
      (cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)| = _
    congr 1; ring
  have hres := hδ₁ bsol hsol_top hinit' t ht x
  have hprof_eq : (fun y : UnitSphere2 ↦
      f ((y : EuclideanSpace ℝ (Fin 3)) 2) + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) =
      fun y : UnitSphere2 ↦ cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2 := by
    ext y; rw [hf_eq y]
  have hdiff_eq : (fun y : UnitSphere2 ↦
      bsol.vort t y - (f ((y : EuclideanSpace ℝ (Fin 3)) 2) +
        2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)) =
      fun y : UnitSphere2 ↦ sol.absVort t y - cap.profile y := by
    ext y; rw [BarotropicSolution.vort_def, ← hf_eq y]
    change sol.absVort t y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2 -
      (cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) = _
    ring
  rw [hprof_eq, hdiff_eq] at hres
  exact hres

/-- Unconditional chart `L^∞` velocity perturbation bound for vortex cap solutions away from the
poles (`Lemma \ref{lem convol}`(iii)). -/
theorem velocity_diff_chart_norm_le_vortexCap {γ : ℝ} {cap : ZonalVortexCap}
    (hmono : cap.IsMonotone γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, ∀ sol : VortexCapSolution γ,
      (∫ x : UnitSphere2, |sol.absVort0 x - cap.profile x| ∂sphereSurfaceMeasure) < δ₁ →
      ∀ t ≥ 0, ∀ θ ∈ Ioo (0 : ℝ) Real.pi, ∀ φ : ℝ,
        ‖sol.velocity t (sphereChart1 θ φ) - zonalChartVelocity γ cap θ φ‖ ≤
          ε * Real.sqrt
            (eLpNorm (fun y : UnitSphere2 ↦ sol.absVort t y - cap.profile y)
              ∞ sphereSurfaceMeasure).toReal := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := velocity_diff_norm_le_vortexCap hmono hε
  refine ⟨δ₁, hδ₁_pos, fun sol hinit t ht θ hθ φ ↦ ?_⟩
  have hchart :
      zonalChartVelocity γ cap θ φ =
        biotSavartSphere (fun y : UnitSphere2 ↦
          cap.profile y + 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2) (sphereChart1 θ φ) := by
    rw [zonalChartVelocity_eq hθ φ, ← zonalBiotSavart_eq hθ φ]
  rw [hchart]
  exact hδ₁ sol hinit t ht (sphereChart1 θ φ)

end Papers.arxiv_2505_12197
