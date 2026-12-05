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

public import Papers.arxiv_2505_12197.PotentialBounds

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Biot–Savart Velocity Bounds, Chart Agreement, and Angular Momentum Conservation

`L^p` (`p > 2`) and `L^∞` integrability and supremum estimates for the global chart-free spherical
Biot–Savart operator `biotSavartSphere`, linearity, agreement with the colatitude-longitude
orthogonal gradient `orthoGradChart (streamFunction ω)`, zonal vanishing and antisymmetry of the
vertical velocity component, and conservation of the vertical angular momentum
`∫_{𝕊²} x₃ ζ(t, x) dσ(x)` for general Lagrangian `BarotropicSolution`s.

## Main declarations

* `Papers.arxiv_2505_12197.norm_crossProduct_le_norm_sub`: sharp chordal bound
  `‖x × y‖ ≤ ‖x - y‖` on `UnitSphere2`.
* `Papers.arxiv_2505_12197.integrable_inv_norm_rpow`,
  `Papers.arxiv_2505_12197.integral_inv_norm_rpow_eq`: integrability and exact closed-form value
  of `∫_{𝕊²} ‖x - y‖^(-q) dσ(y)` for `q < 2`.
* `Papers.arxiv_2505_12197.biotSavartSphere_integrable_of_Lp`,
  `Papers.arxiv_2505_12197.exists_biotSavartSphere_norm_le_of_Lp`: Hölder `L^p` (`p > 2`)
  integrability and uniform supremum bound on `biotSavartSphere`.
* `Papers.arxiv_2505_12197.biotSavartSphere_integrable_of_top`,
  `Papers.arxiv_2505_12197.biotSavartSphere_norm_le`: `L^∞ ∩ L¹` bound
  `‖biotSavartSphere ω x‖ ≤ √(2 / π) √(‖ω‖_{L^∞} ‖ω‖_{L¹})`.
* `Papers.arxiv_2505_12197.biotSavartSphere_add`,
  `Papers.arxiv_2505_12197.biotSavartSphere_sub`,
  `Papers.arxiv_2505_12197.biotSavartSphere_const_mul`: linearity of `biotSavartSphere` (plus
  `L^p` and `L^∞` corollaries).
* `Papers.arxiv_2505_12197.biotSavartSphere_eq_orthoGradChart`: agreement of `biotSavartSphere`
  with `orthoGradChart (streamFunction ω)` away from the poles.
* `Papers.arxiv_2505_12197.biotSavartSphere_zonal_coordThree_eq_zero`,
  `Papers.arxiv_2505_12197.integral_mul_biotSavartSphere_coordThree_eq_zero`: zonal vanishing
  and skew-symmetry of the third component of `biotSavartSphere`.
* `Papers.arxiv_2505_12197.integral_coordThree_mul_absVort_eq`,
  `Papers.arxiv_2505_12197.integral_coordThree_mul_vort_eq`: conservation of angular momentum
  for general `BarotropicSolution`s with `L^p` (`p > 2`) initial absolute vorticity.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12197

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology InnerProductSpace

/-! ### 1. Cross-Product Chordal Bound and Inverse Power Integrals on `𝕊²` -/

private def sphereIsoEquiv (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    UnitSphere2 ≃ᵐ UnitSphere2 where
  toEquiv :=
    { toFun := Subtype.map R fun _ hy ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hy ⊢; simpa using hy
      invFun := Subtype.map R.symm fun _ hy ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hy ⊢; simpa using hy
      left_inv := fun y ↦ Subtype.ext (R.symm_apply_apply y)
      right_inv := fun y ↦ Subtype.ext (R.apply_symm_apply y) }
  measurable_toFun := (R.continuous.subtype_map fun _ hy ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hy ⊢; simpa using hy).measurable
  measurable_invFun := (R.symm.continuous.subtype_map fun _ hy ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hy ⊢; simpa using hy).measurable

private lemma sphereIsoEquiv_measurePreserving
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (sphereIsoEquiv R) sphereSurfaceMeasure sphereSurfaceMeasure :=
  linearIsometryEquiv_measurePreserving R

private lemma abs_coordThree_le_one (x : UnitSphere2) :
    |(x : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := by
  have h := PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)
  rw [Real.norm_eq_abs] at h
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  linarith

private lemma norm_sub_rotNorthTo (x y : UnitSphere2) :
    ‖(x : EuclideanSpace ℝ (Fin 3)) -
        ((sphereIsoEquiv (rotNorthTo x) y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ =
      ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
  change ‖(x : EuclideanSpace ℝ (Fin 3)) - rotNorthTo x (y : EuclideanSpace ℝ (Fin 3))‖ = _
  rw [← rotNorthTo_northPole x, ← map_sub, (rotNorthTo x).norm_map]

/-- Sharp chordal cross-product bound `‖x × y‖ ≤ ‖x - y‖` on the unit sphere `UnitSphere2`. -/
theorem norm_crossProduct_le_norm_sub (x y : UnitSphere2) :
    ‖WithLp.toLp 2
      (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
        (y : EuclideanSpace ℝ (Fin 3)).ofLp)‖ ≤
    ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
  have hx := unitSphere2_coord_sq_sum x
  have hy := unitSphere2_coord_sq_sum y
  set x0 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 0
  set x1 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 1
  set x2 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 2
  set y0 : ℝ := (y : EuclideanSpace ℝ (Fin 3)) 0
  set y1 : ℝ := (y : EuclideanSpace ℝ (Fin 3)) 1
  set y2 : ℝ := (y : EuclideanSpace ℝ (Fin 3)) 2
  have hcross_sq :
      ‖WithLp.toLp 2
        (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
          (y : EuclideanSpace ℝ (Fin 3)).ofLp)‖ ^ 2 =
      (x1 * y2 - x2 * y1) ^ 2 + (x2 * y0 - x0 * y2) ^ 2 + (x0 * y1 - x1 * y0) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, crossProduct, LinearMap.mk₂_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rfl
  have hsub_sq :
      ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      (x0 - y0) ^ 2 + (x1 - y1) ^ 2 + (x2 - y2) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rfl
  have hle_sq :
      ‖WithLp.toLp 2
        (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
          (y : EuclideanSpace ℝ (Fin 3)).ofLp)‖ ^ 2 ≤
      ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
    rw [hcross_sq, hsub_sq]
    have hlag :
        (x1 * y2 - x2 * y1) ^ 2 + (x2 * y0 - x0 * y2) ^ 2 + (x0 * y1 - x1 * y0) ^ 2 =
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) -
          (x0 * y0 + x1 * y1 + x2 * y2) ^ 2 := by ring
    have hsub :
        (x0 - y0) ^ 2 + (x1 - y1) ^ 2 + (x2 - y2) ^ 2 =
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) -
          2 * (x0 * y0 + x1 * y1 + x2 * y2) := by ring
    rw [hlag, hsub, hx, hy]
    nlinarith [sq_nonneg (1 - (x0 * y0 + x1 * y1 + x2 * y2))]
  nlinarith [norm_nonneg (WithLp.toLp 2
    (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp (y : EuclideanSpace ℝ (Fin 3)).ofLp)),
    norm_nonneg ((x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)))]

private lemma norm_biotSavartIntegrand_le (ω : UnitSphere2 → ℝ) (x y : UnitSphere2) :
    ‖(ω y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
        WithLp.toLp 2
          (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
            (y : EuclideanSpace ℝ (Fin 3)).ofLp)‖ ≤
      |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_norm]
  set d : ℝ := ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
  by_cases hd : d = 0
  · simp [hd]
  · calc
      |ω y| / d ^ 2 *
          ‖WithLp.toLp 2
            (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
              (y : EuclideanSpace ℝ (Fin 3)).ofLp)‖
        ≤ |ω y| / d ^ 2 * d :=
          mul_le_mul_of_nonneg_left (norm_crossProduct_le_norm_sub x y) (by positivity)
      _ = |ω y| / d := by field_simp [hd]

private lemma intervalIntegrable_two_sub_rpow {q : ℝ} (hq2 : q < 2) :
    IntervalIntegrable (fun z : ℝ ↦ (2 * (1 - z)) ^ (-q / 2)) volume (-1) 1 := by
  have hbase : IntervalIntegrable (fun u : ℝ ↦ u ^ (-q / 2)) volume (1 - (-1)) (1 - 1) :=
    intervalIntegral.intervalIntegrable_rpow' (r := -q / 2) (by linarith)
  have hsub : IntervalIntegrable (fun z : ℝ ↦ (2 : ℝ) ^ (-q / 2) * (1 - z) ^ (-q / 2))
      volume (-1) 1 := by
    simpa using (hbase.comp_sub_left (c := (1 : ℝ))).const_mul ((2 : ℝ) ^ (-q / 2))
  refine hsub.congr fun z hz ↦ ?_
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), mem_Ioc] at hz
  exact (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith [hz.2])).symm

/-- Integrability of `y ↦ ‖x - y‖ ^ (-q)` on `UnitSphere2` for `q < 2`. -/
theorem integrable_inv_norm_rpow (x : UnitSphere2) {q : ℝ} (hq2 : q < 2) :
    Integrable
      (fun y : UnitSphere2 ↦
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ (-q))
      sphereSurfaceMeasure := by
  let eR := sphereIsoEquiv (rotNorthTo x)
  rw [← (sphereIsoEquiv_measurePreserving (rotNorthTo x)).integrable_comp_emb
    eR.measurableEmbedding]
  have hint_np :
      Integrable (fun y : UnitSphere2 ↦ (2 * (1 - (y : EuclideanSpace ℝ (Fin 3)) 2)) ^ (-q / 2))
        sphereSurfaceMeasure :=
    integrable_zonal_coordThree (by fun_prop) (intervalIntegrable_two_sub_rpow hq2)
  refine hint_np.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton northPole)] with y _
  dsimp only [Function.comp_apply, eR]
  rw [norm_sub_rotNorthTo x y, ← norm_northPole_sub_sq y, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

/-- Exact `x`-independent value of `∫_{𝕊²} ‖x - y‖^(-q) dσ(y)` for `q < 2`. -/
theorem integral_inv_norm_rpow_eq (x : UnitSphere2) {q : ℝ} (hq2 : q < 2) :
    ∫ y : UnitSphere2,
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ (-q)
        ∂sphereSurfaceMeasure =
      2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2) := by
  let eR := sphereIsoEquiv (rotNorthTo x)
  rw [← (sphereIsoEquiv_measurePreserving (rotNorthTo x)).integral_comp']
  have hcongr :
      ∀ᵐ y ∂sphereSurfaceMeasure,
        ‖(x : EuclideanSpace ℝ (Fin 3)) - ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ ^
            (-q) =
          (2 * (1 - (y : EuclideanSpace ℝ (Fin 3)) 2)) ^ (-q / 2) := by
    filter_upwards [compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton northPole)] with y _
    rw [norm_sub_rotNorthTo x y, ← norm_northPole_sub_sq y, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  rw [integral_congr_ae hcongr,
    integral_zonal_coordThree (g := fun z ↦ (2 * (1 - z)) ^ (-q / 2)) (by fun_prop)]
  have hfactor : (∫ z in (-1 : ℝ)..1, (2 * (1 - z)) ^ (-q / 2)) =
      (2 : ℝ) ^ (-q / 2) * ∫ z in (-1 : ℝ)..1, (1 - z) ^ (-q / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), mem_Icc] at hz
    exact Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith [hz.2])
  have hsub : (∫ z in (-1 : ℝ)..1, (1 - z) ^ (-q / 2)) = ∫ u in (0 : ℝ)..2, u ^ (-q / 2) := by
    have h := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u ^ (-q / 2))
      (a := (-1 : ℝ)) (b := 1) 1
    norm_num at h; exact h
  have hrpow : (∫ u in (0 : ℝ)..2, u ^ (-q / 2)) = (2 : ℝ) ^ (1 - q / 2) / (1 - q / 2) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -q / 2)),
      Real.zero_rpow (by linarith : -q / 2 + 1 ≠ 0), sub_zero]
    have hexp : -q / 2 + 1 = 1 - q / 2 := by ring
    rw [hexp]
  rw [hfactor, hsub, hrpow]
  have h2pow : (2 : ℝ) ^ (-q / 2) * (2 : ℝ) ^ (1 - q / 2) = (2 : ℝ) ^ (1 - q) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  calc
    2 * Real.pi * ((2 : ℝ) ^ (-q / 2) * ((2 : ℝ) ^ (1 - q / 2) / (1 - q / 2)))
      = 2 * Real.pi * ((2 : ℝ) ^ (-q / 2) * (2 : ℝ) ^ (1 - q / 2)) / (1 - q / 2) := by ring
    _ = 2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2) := by rw [h2pow]

/-! ### 2. `L^p` (`p > 2`) and `L^∞` Biot–Savart Estimates and Linearity -/

private lemma integrable_and_bound_abs_div_norm_of_Lp {ω : UnitSphere2 → ℝ} (hω : Measurable ω)
    {p : ℝ} (hp : 2 < p)
    (hωp : eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2) :
    let q : ℝ := p / (p - 1)
    Integrable
        (fun y : UnitSphere2 ↦
          |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
        sphereSurfaceMeasure ∧
      (∫ y : UnitSphere2,
          |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure) ≤
        (2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2)) ^ (1 / q) *
          (eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure).toReal := by
  intro q
  have hp0 : 0 < p := by linarith
  have hq2 : q < 2 := by
    dsimp only [q]; rw [div_lt_iff₀ (by linarith : 0 < p - 1)]; linarith
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
    dsimp only [q]
    have hp1_ne : p - 1 ≠ 0 := by linarith
    field_simp [hp0.ne', hp1_ne]; ring
  let f : UnitSphere2 → ℝ≥0∞ := fun y ↦ ‖ω y‖ₑ
  let g : UnitSphere2 → ℝ≥0∞ := fun y ↦
    ‖(‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)⁻¹‖ₑ
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq sphereSurfaceMeasure hpq
    hω.eNorm.aemeasurable ((by fun_prop : Continuous fun y : UnitSphere2 ↦
      ‖(x : EuclideanSpace ℝ (Fin 3)) -
        (y : EuclideanSpace ℝ (Fin 3))‖).measurable.inv.eNorm).aemeasurable
  have hfp : (∫⁻ y : UnitSphere2, f y ^ p ∂sphereSurfaceMeasure) ^ (1 / p) =
      eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hω.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hgq_eq : (∫⁻ y : UnitSphere2, g y ^ q ∂sphereSurfaceMeasure) =
      ENNReal.ofReal (2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2)) := by
    have hcongr : (fun y : UnitSphere2 ↦ g y ^ q) =ᵐ[sphereSurfaceMeasure] fun y : UnitSphere2 ↦
        ENNReal.ofReal
          (‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ (-q)) := by
      filter_upwards [compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton x)] with y hy
      rw [mem_compl_iff, mem_singleton_iff] at hy
      have hd_pos : 0 < ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (Subtype.ext h.symm))
      dsimp only [g]
      rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hd_pos.le),
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hd_pos), Real.inv_rpow hd_pos.le,
        Real.rpow_neg hd_pos.le]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_inv_norm_rpow x hq2)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      integral_inv_norm_rpow_eq x hq2]
  have hconst_pos : 0 < 2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2) := by
    have : 0 < 1 - q / 2 := by linarith
    positivity
  have hprod_eq :
      (fun y : UnitSphere2 ↦
          ‖|ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖‖ₑ) =
        f * g := by
    ext y; dsimp only [f, g, Pi.mul_apply]
    rw [div_eq_mul_inv, eNorm_mul, Real.eNorm_eq_ofReal (abs_nonneg _),
      Real.eNorm_eq_ofReal_abs (ω y)]
  have hlint_le :
      (∫⁻ y : UnitSphere2,
          ‖|ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖‖ₑ
          ∂sphereSurfaceMeasure) ≤
        eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure *
          ENNReal.ofReal ((2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2)) ^ (1 / q)) := by
    rw [hprod_eq]
    calc
      ∫⁻ y : UnitSphere2, (f * g) y ∂sphereSurfaceMeasure
        ≤ (∫⁻ y : UnitSphere2, f y ^ p ∂sphereSurfaceMeasure) ^ (1 / p) *
            (∫⁻ y : UnitSphere2, g y ^ q ∂sphereSurfaceMeasure) ^ (1 / q) := hholder
      _ = eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure *
            ENNReal.ofReal ((2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2)) ^ (1 / q)) := by
          rw [hfp, hgq_eq, ENNReal.ofReal_rpow_of_pos hconst_pos]
  have hint : Integrable
      (fun y : UnitSphere2 ↦
        |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
      sphereSurfaceMeasure :=
    ⟨((continuous_abs.measurable.comp hω).div (by fun_prop)).aestronglyMeasurable,
      lt_of_le_of_lt hlint_le (ENNReal.mul_lt_top hωp.lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) (norm_nonneg _))
    hint.aestronglyMeasurable]
  have heq : (∫⁻ y : UnitSphere2, ENNReal.ofReal
        (|ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
        ∂sphereSurfaceMeasure) =
      ∫⁻ y : UnitSphere2,
        ‖|ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖‖ₑ
        ∂sphereSurfaceMeasure :=
    lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal (div_nonneg (abs_nonneg _) (norm_nonneg _))).symm
  rw [heq]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hωp ENNReal.ofReal_ne_top) hlint_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hconst_pos.le _)] at htr
  linarith

private lemma measurable_biotSavartIntegrand {ω : UnitSphere2 → ℝ} (hω : Measurable ω)
    (x : UnitSphere2) :
    Measurable
      (fun y : UnitSphere2 ↦
        (ω y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
          WithLp.toLp 2
            (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
              (y : EuclideanSpace ℝ (Fin 3)).ofLp)) := by
  have hpi : Continuous (fun y : UnitSphere2 ↦
      crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp (y : EuclideanSpace ℝ (Fin 3)).ofLp) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> simp only [crossProduct, LinearMap.mk₂_apply] <;> fun_prop
  have hcross := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp hpi
  exact (hω.div (by fun_prop)).smul hcross.measurable

/-- Integrability of the global Biot–Savart kernel integrand for `ω ∈ L^p(𝕊²)` with `p > 2`. -/
theorem biotSavartSphere_integrable_of_Lp {ω : UnitSphere2 → ℝ} (hω : Measurable ω)
    {p : ℝ} (hp : 2 < p)
    (hωp : eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2) :
    Integrable
      (fun y : UnitSphere2 ↦
        (ω y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
          WithLp.toLp 2
            (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
              (y : EuclideanSpace ℝ (Fin 3)).ofLp))
      sphereSurfaceMeasure :=
  Integrable.mono' (integrable_and_bound_abs_div_norm_of_Lp hω hp hωp x).1
    (measurable_biotSavartIntegrand hω x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ norm_biotSavartIntegrand_le ω x y)

/-- Uniform `L^∞` bound on the global Biot–Savart velocity for `ω ∈ L^p(𝕊²)` with `p > 2`. -/
theorem exists_biotSavartSphere_norm_le_of_Lp {p : ℝ} (hp : 2 < p) :
    ∃ C > 0, ∀ {ω : UnitSphere2 → ℝ}, Measurable ω →
      eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ →
      ∀ x : UnitSphere2,
        ‖biotSavartSphere ω x‖ ≤
          C * (eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure).toReal := by
  let q : ℝ := p / (p - 1)
  have hq2 : q < 2 := by dsimp only [q]; rw [div_lt_iff₀ (by linarith : 0 < p - 1)]; linarith
  have hconst_pos : 0 < 2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2) := by
    have : 0 < 1 - q / 2 := by linarith
    positivity
  refine ⟨(1 / (2 * Real.pi)) * (2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2)) ^ (1 / q),
    by positivity, ?_⟩
  intro ω hω hωp x
  obtain ⟨hint_dom, hbound⟩ := integrable_and_bound_abs_div_norm_of_Lp hω hp hωp x
  have hint_bs := biotSavartSphere_integrable_of_Lp hω hp hωp x
  rw [biotSavartSphere_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hstep1 := le_trans (norm_integral_le_integral_norm _)
    (integral_mono_ae hint_bs.norm hint_dom
      (Filter.Eventually.of_forall fun y ↦ norm_biotSavartIntegrand_le ω x y))
  have h1 := mul_le_mul_of_nonneg_left (le_trans hstep1 hbound)
    (by positivity : 0 ≤ 1 / (2 * Real.pi))
  simpa [q, mul_assoc] using h1

/-- Integrability of the global Biot–Savart kernel integrand for `ω ∈ L^∞(𝕊²)`. -/
theorem biotSavartSphere_integrable_of_top {ω : UnitSphere2 → ℝ} (hω : Measurable ω)
    (hω_top : eLpNorm ω ∞ sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2) :
    Integrable
      (fun y : UnitSphere2 ↦
        (ω y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
          WithLp.toLp 2
            (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
              (y : EuclideanSpace ℝ (Fin 3)).ofLp))
      sphereSurfaceMeasure := by
  refine Integrable.mono'
    ((integrable_inv_norm x).const_mul (eLpNorm ω ∞ sphereSurfaceMeasure).toReal)
    (measurable_biotSavartIntegrand hω x).aestronglyMeasurable ?_
  filter_upwards [ae_abs_le_eLpNorm_top_toReal hω hω_top] with y hy
  refine le_trans (norm_biotSavartIntegrand_le ω x y) ?_
  rw [one_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr (norm_nonneg _))

/-- `L^∞ ∩ L¹` bound on the global Biot–Savart velocity:
`‖biotSavartSphere ω x‖ ≤ √(2 / π) √(‖ω‖_{L^∞} ‖ω‖_{L¹})`. -/
theorem biotSavartSphere_norm_le {ω : UnitSphere2 → ℝ} (hω : Measurable ω)
    (hω_top : eLpNorm ω ∞ sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2) :
    ‖biotSavartSphere ω x‖ ≤
      Real.sqrt (2 / Real.pi) *
        Real.sqrt
          ((eLpNorm ω ∞ sphereSurfaceMeasure).toReal *
            (eLpNorm ω 1 sphereSurfaceMeasure).toReal) := by
  have habs_meas : Measurable (fun y : UnitSphere2 ↦ |ω y|) := continuous_abs.measurable.comp hω
  have heLp_abs : ∀ r : ℝ≥0∞,
      eLpNorm (fun y : UnitSphere2 ↦ |ω y|) r sphereSurfaceMeasure =
        eLpNorm ω r sphereSurfaceMeasure := fun r ↦ by
    simpa [Real.norm_eq_abs] using MeasureTheory.eLpNorm_norm ω hω.aestronglyMeasurable (p := r)
  have hconv := chordalInvConv_norm_le habs_meas (by rwa [heLp_abs ∞]) x
  rw [heLp_abs ∞, heLp_abs 1, abs_of_nonneg (integral_nonneg fun _ ↦
    div_nonneg (abs_nonneg _) (norm_nonneg _))] at hconv
  have hint_abs : Integrable (fun y : UnitSphere2 ↦
      |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
      sphereSurfaceMeasure := by
    refine Integrable.mono'
      ((integrable_inv_norm x).const_mul (eLpNorm ω ∞ sphereSurfaceMeasure).toReal)
      (habs_meas.div (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_abs_le_eLpNorm_top_toReal hω hω_top] with y hy
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_norm, one_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr (norm_nonneg _))
  have hint_bs := biotSavartSphere_integrable_of_top hω hω_top x
  rw [biotSavartSphere_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hstep1 := le_trans (norm_integral_le_integral_norm _)
    (integral_mono_ae hint_bs.norm hint_abs
      (Filter.Eventually.of_forall fun y ↦ norm_biotSavartIntegrand_le ω x y))
  have hconst : (1 / (2 * Real.pi)) * (2 * Real.sqrt (2 * Real.pi)) = Real.sqrt (2 / Real.pi) := by
    have hsq : ((1 / (2 * Real.pi)) * (2 * Real.sqrt (2 * Real.pi))) ^ 2 =
        (Real.sqrt (2 / Real.pi)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_pos.ne']
    have h1 : 0 ≤ (1 / (2 * Real.pi)) * (2 * Real.sqrt (2 * Real.pi)) := by positivity
    have h2 : 0 ≤ Real.sqrt (2 / Real.pi) := by positivity
    nlinarith [sq_nonneg ((1 / (2 * Real.pi)) * (2 * Real.sqrt (2 * Real.pi)) -
      Real.sqrt (2 / Real.pi))]
  calc
    (1 / (2 * Real.pi)) * ‖∫ y : UnitSphere2,
        (ω y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
          WithLp.toLp 2 (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
            (y : EuclideanSpace ℝ (Fin 3)).ofLp) ∂sphereSurfaceMeasure‖
      ≤ (1 / (2 * Real.pi)) * (2 * Real.sqrt (2 * Real.pi) *
          Real.sqrt ((eLpNorm ω ∞ sphereSurfaceMeasure).toReal *
            (eLpNorm ω 1 sphereSurfaceMeasure).toReal)) :=
        mul_le_mul_of_nonneg_left (le_trans hstep1 hconv) (by positivity)
    _ = Real.sqrt (2 / Real.pi) * Real.sqrt ((eLpNorm ω ∞ sphereSurfaceMeasure).toReal *
          (eLpNorm ω 1 sphereSurfaceMeasure).toReal) := by
        rw [← mul_assoc, hconst]

/-- Additivity of `biotSavartSphere` for integrable Biot–Savart integrands. -/
theorem biotSavartSphere_add {ω₁ ω₂ : UnitSphere2 → ℝ} {x : UnitSphere2}
    (h1 : Integrable (fun y : UnitSphere2 ↦
      (ω₁ y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
        WithLp.toLp 2 (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
          (y : EuclideanSpace ℝ (Fin 3)).ofLp)) sphereSurfaceMeasure)
    (h2 : Integrable (fun y : UnitSphere2 ↦
      (ω₂ y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
        WithLp.toLp 2 (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
          (y : EuclideanSpace ℝ (Fin 3)).ofLp)) sphereSurfaceMeasure) :
    biotSavartSphere (fun y ↦ ω₁ y + ω₂ y) x =
      biotSavartSphere ω₁ x + biotSavartSphere ω₂ x := by
  simp only [biotSavartSphere_def]
  rw [← smul_add, ← integral_add h1 h2]
  congr 1; ext y; simp [add_div, add_smul]

/-- Subtractivity of `biotSavartSphere` for integrable Biot–Savart integrands. -/
theorem biotSavartSphere_sub {ω₁ ω₂ : UnitSphere2 → ℝ} {x : UnitSphere2}
    (h1 : Integrable (fun y : UnitSphere2 ↦
      (ω₁ y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
        WithLp.toLp 2 (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
          (y : EuclideanSpace ℝ (Fin 3)).ofLp)) sphereSurfaceMeasure)
    (h2 : Integrable (fun y : UnitSphere2 ↦
      (ω₂ y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
        WithLp.toLp 2 (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
          (y : EuclideanSpace ℝ (Fin 3)).ofLp)) sphereSurfaceMeasure) :
    biotSavartSphere (fun y ↦ ω₁ y - ω₂ y) x =
      biotSavartSphere ω₁ x - biotSavartSphere ω₂ x := by
  simp only [biotSavartSphere_def]
  rw [← smul_sub, ← integral_sub h1 h2]
  congr 1; ext y; simp [sub_div, sub_smul]

/-- Scalar homogeneity of `biotSavartSphere`. -/
theorem biotSavartSphere_const_mul (c : ℝ) (ω : UnitSphere2 → ℝ) (x : UnitSphere2) :
    biotSavartSphere (fun y ↦ c * ω y) x = c • biotSavartSphere ω x := by
  simp only [biotSavartSphere_def]
  rw [smul_comm]
  congr 1
  rw [← integral_smul]
  congr 1; ext y; simp [mul_div_assoc, mul_smul]

/-- Additivity of `biotSavartSphere` for `L^p` (`p > 2`) vorticities. -/
theorem biotSavartSphere_add_of_Lp {ω₁ ω₂ : UnitSphere2 → ℝ} (h1 : Measurable ω₁)
    (h2 : Measurable ω₂) {p : ℝ} (hp : 2 < p)
    (hp1 : eLpNorm ω₁ (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤)
    (hp2 : eLpNorm ω₂ (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2) :
    biotSavartSphere (fun y ↦ ω₁ y + ω₂ y) x =
      biotSavartSphere ω₁ x + biotSavartSphere ω₂ x :=
  biotSavartSphere_add (biotSavartSphere_integrable_of_Lp h1 hp hp1 x)
    (biotSavartSphere_integrable_of_Lp h2 hp hp2 x)

/-- Subtractivity of `biotSavartSphere` for `L^p` (`p > 2`) vorticities. -/
theorem biotSavartSphere_sub_of_Lp {ω₁ ω₂ : UnitSphere2 → ℝ} (h1 : Measurable ω₁)
    (h2 : Measurable ω₂) {p : ℝ} (hp : 2 < p)
    (hp1 : eLpNorm ω₁ (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤)
    (hp2 : eLpNorm ω₂ (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2) :
    biotSavartSphere (fun y ↦ ω₁ y - ω₂ y) x =
      biotSavartSphere ω₁ x - biotSavartSphere ω₂ x :=
  biotSavartSphere_sub (biotSavartSphere_integrable_of_Lp h1 hp hp1 x)
    (biotSavartSphere_integrable_of_Lp h2 hp hp2 x)

/-- Additivity of `biotSavartSphere` for `L^∞` vorticities. -/
theorem biotSavartSphere_add_of_top {ω₁ ω₂ : UnitSphere2 → ℝ} (h1 : Measurable ω₁)
    (h2 : Measurable ω₂) (ht1 : eLpNorm ω₁ ∞ sphereSurfaceMeasure ≠ ⊤)
    (ht2 : eLpNorm ω₂ ∞ sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2) :
    biotSavartSphere (fun y ↦ ω₁ y + ω₂ y) x =
      biotSavartSphere ω₁ x + biotSavartSphere ω₂ x :=
  biotSavartSphere_add (biotSavartSphere_integrable_of_top h1 ht1 x)
    (biotSavartSphere_integrable_of_top h2 ht2 x)

/-- Subtractivity of `biotSavartSphere` for `L^∞` vorticities. -/
theorem biotSavartSphere_sub_of_top {ω₁ ω₂ : UnitSphere2 → ℝ} (h1 : Measurable ω₁)
    (h2 : Measurable ω₂) (ht1 : eLpNorm ω₁ ∞ sphereSurfaceMeasure ≠ ⊤)
    (ht2 : eLpNorm ω₂ ∞ sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2) :
    biotSavartSphere (fun y ↦ ω₁ y - ω₂ y) x =
      biotSavartSphere ω₁ x - biotSavartSphere ω₂ x :=
  biotSavartSphere_sub (biotSavartSphere_integrable_of_top h1 ht1 x)
    (biotSavartSphere_integrable_of_top h2 ht2 x)

/-! ### 3. Chart Agreement `biotSavartSphere = orthoGradChart (streamFunction ω)` -/

private lemma hasDerivAt_sphereChart1_theta (θ φ : ℝ) :
    HasDerivAt (fun θ' ↦ (sphereChart1 θ' φ : EuclideanSpace ℝ (Fin 3))) (unitVecTheta θ φ) θ := by
  have hpi : HasDerivAt (fun θ' ↦ Geometry.Sphere.colatUnitRadial θ' φ)
      (Geometry.Sphere.colatUnitTheta θ φ) θ := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
    · exact (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
    · exact Real.hasDerivAt_cos θ
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hpi)

private lemma hasDerivAt_sphereChart1_phi (θ φ : ℝ) :
    HasDerivAt (fun φ' ↦ (sphereChart1 θ φ' : EuclideanSpace ℝ (Fin 3)))
      (Real.sin θ • unitVecPhi φ) φ := by
  have hpi : HasDerivAt (fun φ' ↦ Geometry.Sphere.colatUnitRadial θ φ')
      (Real.sin θ • Geometry.Sphere.colatUnitPhi φ) φ := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
    · exact (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
    · change HasDerivAt (fun _ ↦ Real.cos θ) (Real.sin θ * 0) φ
      simpa using hasDerivAt_const φ (Real.cos θ)
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ hpi).congr_deriv
    (by
      rw [map_smul]
      rfl)

private lemma neg_crossProduct_sphereChart1 (θ φ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    -(WithLp.toLp 2
      (crossProduct (sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)).ofLp y.ofLp)) =
    (-⟪(sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)) - y, unitVecPhi φ⟫_ℝ) • unitVecTheta θ φ +
      ⟪(sphereChart1 θ φ : EuclideanSpace ℝ (Fin 3)) - y, unitVecTheta θ φ⟫_ℝ • unitVecPhi φ := by
  have hsc_p := Real.sin_sq_add_cos_sq φ
  ext i
  rw [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    eucl3_inner, eucl3_inner]
  fin_cases i
  · change -(Real.sin θ * Real.sin φ * y 2 - Real.cos θ * y 1) =
      -((Real.sin θ * Real.cos φ - y 0) * -Real.sin φ +
          (Real.sin θ * Real.sin φ - y 1) * Real.cos φ + (Real.cos θ - y 2) * 0) *
        (Real.cos θ * Real.cos φ) +
      ((Real.sin θ * Real.cos φ - y 0) * (Real.cos θ * Real.cos φ) +
          (Real.sin θ * Real.sin φ - y 1) * (Real.cos θ * Real.sin φ) +
          (Real.cos θ - y 2) * -Real.sin θ) * (-Real.sin φ)
    linear_combination (Real.sin θ * Real.cos θ * Real.sin φ - y 1 * Real.cos θ) * hsc_p
  · change -(Real.cos θ * y 0 - Real.sin θ * Real.cos φ * y 2) =
      -((Real.sin θ * Real.cos φ - y 0) * -Real.sin φ +
          (Real.sin θ * Real.sin φ - y 1) * Real.cos φ + (Real.cos θ - y 2) * 0) *
        (Real.cos θ * Real.sin φ) +
      ((Real.sin θ * Real.cos φ - y 0) * (Real.cos θ * Real.cos φ) +
          (Real.sin θ * Real.sin φ - y 1) * (Real.cos θ * Real.sin φ) +
          (Real.cos θ - y 2) * -Real.sin θ) * Real.cos φ
    linear_combination (y 0 * Real.cos θ - Real.sin θ * Real.cos θ * Real.cos φ) * hsc_p
  · change -(Real.sin θ * Real.cos φ * y 1 - Real.sin θ * Real.sin φ * y 0) =
      -((Real.sin θ * Real.cos φ - y 0) * -Real.sin φ +
          (Real.sin θ * Real.sin φ - y 1) * Real.cos φ + (Real.cos θ - y 2) * 0) *
        (-Real.sin θ) +
      ((Real.sin θ * Real.cos φ - y 0) * (Real.cos θ * Real.cos φ) +
          (Real.sin θ * Real.sin φ - y 1) * (Real.cos θ * Real.sin φ) +
          (Real.cos θ - y 2) * -Real.sin θ) * 0
    ring

/-- Agreement of the global Biot–Savart operator with the colatitude-longitude orthogonal gradient
of the stream function away from the poles. -/
theorem biotSavartSphere_eq_orthoGradChart {ω : UnitSphere2 → ℝ} (hω : Measurable ω)
    (hω_top : eLpNorm ω ∞ sphereSurfaceMeasure ≠ ⊤) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    biotSavartSphere ω (sphereChart1 θ φ) =
      orthoGradChart (fun θ' φ' ↦ streamFunction ω (sphereChart1 θ' φ')) θ φ := by
  set x : UnitSphere2 := sphereChart1 θ φ
  have hd_theta := hasDerivAt_streamFunction_curve hω hω_top
    (γ := fun θ' ↦ sphereChart1 θ' φ) (γ' := fun θ' ↦ unitVecTheta θ' φ)
    (fun θ' ↦ hasDerivAt_sphereChart1_theta θ' φ) (continuous_unitVecTheta_theta φ)
    (fun θ' ↦ by rw [unitVecTheta_norm]) θ
  have hd_phi := hasDerivAt_streamFunction_curve hω hω_top
    (γ := fun φ' ↦ sphereChart1 θ φ') (γ' := fun φ' ↦ Real.sin θ • unitVecPhi φ')
    (fun φ' ↦ hasDerivAt_sphereChart1_phi θ φ') (continuous_unitVecPhi.const_smul (Real.sin θ))
    (fun φ' ↦ by
      rw [norm_smul, Real.norm_eq_abs, unitVecPhi_norm, mul_one]
      exact Real.abs_sin_le_one θ) φ
  rw [orthoGradChart_def, hd_theta.deriv, hd_phi.deriv]
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hphi_simp :
      (∫ y : UnitSphere2,
          (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)),
              Real.sin θ • unitVecPhi φ⟫_ℝ /
            ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
          ∂sphereSurfaceMeasure) =
        Real.sin θ * ∫ y : UnitSphere2,
          (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), unitVecPhi φ⟫_ℝ /
            ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
          ∂sphereSurfaceMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [inner_smul_right]; ring)
  rw [hphi_simp]
  have hcoeff_phi :
      -((Real.sin θ)⁻¹ * ((1 / (2 * Real.pi)) * (Real.sin θ *
        ∫ y : UnitSphere2,
          (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), unitVecPhi φ⟫_ℝ /
            ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
          ∂sphereSurfaceMeasure))) =
      (1 / (2 * Real.pi)) * ∫ y : UnitSphere2,
        ((-⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), unitVecPhi φ⟫_ℝ) /
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
        ∂sphereSurfaceMeasure := by
    have hneg :
        (∫ y : UnitSphere2,
            ((-⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), unitVecPhi φ⟫_ℝ) /
              ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
            ∂sphereSurfaceMeasure) =
          -(∫ y : UnitSphere2,
              (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), unitVecPhi φ⟫_ℝ /
                ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
              ∂sphereSurfaceMeasure) := by
      rw [← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hneg]; field_simp [hsin_ne]
  rw [hcoeff_phi]
  have hint_inner : ∀ (v : EuclideanSpace ℝ (Fin 3)), ‖v‖ = 1 →
      Integrable (fun y : UnitSphere2 ↦
        (⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ /
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y)
        sphereSurfaceMeasure := by
    intro v hv
    refine Integrable.mono'
      ((integrable_inv_norm x).const_mul (eLpNorm ω ∞ sphereSurfaceMeasure).toReal)
      ((Measurable.div (by fun_prop) (by fun_prop)).mul hω).aestronglyMeasurable ?_
    filter_upwards [ae_abs_le_eLpNorm_top_toReal hω hω_top] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_norm, one_div]
    set d : ℝ := ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
    by_cases hd : d = 0
    · simp [hd]
    · have hcs : |⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ| ≤ d := by
        simpa [hv] using abs_real_inner_le_norm
          ((x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))) v
      calc
        |⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ| / d ^ 2 * |ω y|
          ≤ (d / d ^ 2) * (eLpNorm ω ∞ sphereSurfaceMeasure).toReal :=
            mul_le_mul (div_le_div_of_nonneg_right hcs (by positivity)) hy (abs_nonneg _)
              (by positivity)
        _ = (eLpNorm ω ∞ sphereSurfaceMeasure).toReal * d⁻¹ := by field_simp [hd]
  have hint1 : Integrable (fun y : UnitSphere2 ↦
      ((-⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), unitVecPhi φ⟫_ℝ /
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y) •
        unitVecTheta θ φ) sphereSurfaceMeasure :=
    (((hint_inner (unitVecPhi φ) (unitVecPhi_norm φ)).neg).smul_const (unitVecTheta θ φ)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.neg_apply]; congr 1; ring)
  have hint2 : Integrable (fun y : UnitSphere2 ↦
      ((⟪(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), unitVecTheta θ φ⟫_ℝ /
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y) •
        unitVecPhi φ) sphereSurfaceMeasure :=
    (hint_inner (unitVecTheta θ φ) (unitVecTheta_norm θ φ)).smul_const (unitVecPhi φ)
  rw [biotSavartSphere_def, neg_smul, ← smul_neg, ← integral_neg, mul_smul, mul_smul, ← smul_add,
    ← integral_smul_const, ← integral_smul_const, ← integral_add hint1 hint2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← smul_neg, neg_crossProduct_sphereChart1 θ φ y, smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-! ### 4. Zonal Vanishing and Antisymmetry of the Vertical Velocity Component -/

private def meridianReflAux (x0 x1 r2 : ℝ) (hr2_pos : 0 < r2) (hr2_eq : r2 = x0 ^ 2 + x1 ^ 2) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let a : ℝ := (x0 ^ 2 - x1 ^ 2) / r2
  let b : ℝ := (2 * x0 * x1) / r2
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun y ↦ WithLp.toLp 2 ![a * y 0 + b * y 1, b * y 0 - a * y 1, y 2]
      map_add' := fun y z ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]; field_simp [hr2_pos.ne']; nlinarith [hr2_eq]
  have hinner : ∀ y z : EuclideanSpace ℝ (Fin 3), ⟪f y, f z⟫_ℝ = ⟪y, z⟫_ℝ := by
    intro y z; rw [eucl3_inner, eucl3_inner]
    change (a * y 0 + b * y 1) * (a * z 0 + b * z 1) +
        (b * y 0 - a * y 1) * (b * z 0 - a * z 1) + y 2 * z 2 =
      y 0 * z 0 + y 1 * z 1 + y 2 * z 2
    linear_combination (y 0 * z 0 + y 1 * z 1) * hab
  (f.isometryOfInner hinner).toLinearIsometryEquiv rfl

private lemma meridianReflAux_apply (x0 x1 r2 : ℝ) (hr2_pos : 0 < r2)
    (hr2_eq : r2 = x0 ^ 2 + x1 ^ 2) (y : EuclideanSpace ℝ (Fin 3)) :
    meridianReflAux x0 x1 r2 hr2_pos hr2_eq y =
      WithLp.toLp 2 ![((x0 ^ 2 - x1 ^ 2) / r2) * y 0 + ((2 * x0 * x1) / r2) * y 1,
        ((2 * x0 * x1) / r2) * y 0 - ((x0 ^ 2 - x1 ^ 2) / r2) * y 1, y 2] := by
  ext i
  dsimp only [meridianReflAux, LinearIsometry.coe_toLinearIsometryEquiv]
  rw [LinearMap.coe_isometryOfInner]
  fin_cases i <;> rfl

/-- The vertical component of the Biot–Savart velocity of any zonal function `y ↦ g (y₃)`
vanishes identically on `UnitSphere2`. -/
theorem biotSavartSphere_zonal_coordThree_eq_zero (g : ℝ → ℝ) (x : UnitSphere2) :
    (biotSavartSphere (fun y : UnitSphere2 ↦ g ((y : EuclideanSpace ℝ (Fin 3)) 2)) x) 2 = 0 := by
  let F : UnitSphere2 → EuclideanSpace ℝ (Fin 3) := fun y ↦
    (g ((y : EuclideanSpace ℝ (Fin 3)) 2) /
      ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
        WithLp.toLp 2
          (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
            (y : EuclideanSpace ℝ (Fin 3)).ofLp)
  rw [biotSavartSphere_def]
  change (-(1 / (2 * Real.pi)) • ∫ y : UnitSphere2, F y ∂sphereSurfaceMeasure) 2 = 0
  by_cases hInt : Integrable F sphereSurfaceMeasure
  · rw [PiLp.smul_apply, smul_eq_mul]
    have hcoord : (∫ y : UnitSphere2, F y ∂sphereSurfaceMeasure) 2 =
        ∫ y : UnitSphere2, (F y) 2 ∂sphereSurfaceMeasure := by
      simpa using ((EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).integral_comp_comm hInt).symm
    rw [hcoord]
    suffices h0 : (∫ y : UnitSphere2, (F y) 2 ∂sphereSurfaceMeasure) = 0 by rw [h0, mul_zero]
    set x0 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 0
    set x1 : ℝ := (x : EuclideanSpace ℝ (Fin 3)) 1
    by_cases hr0 : x0 ^ 2 + x1 ^ 2 = 0
    · have hx0 : x0 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
      have hx1 : x1 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      change (g ((y : EuclideanSpace ℝ (Fin 3)) 2) /
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) *
        (x0 * (y : EuclideanSpace ℝ (Fin 3)) 1 - x1 * (y : EuclideanSpace ℝ (Fin 3)) 0) = 0
      rw [hx0, hx1]; ring
    · have hr2_pos : 0 < x0 ^ 2 + x1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
      let R := meridianReflAux x0 x1 (x0 ^ 2 + x1 ^ 2) hr2_pos rfl
      let eR := sphereIsoEquiv R
      have hRx : R (x : EuclideanSpace ℝ (Fin 3)) = (x : EuclideanSpace ℝ (Fin 3)) := by
        ext i; rw [meridianReflAux_apply]
        fin_cases i
        · change ((x0 ^ 2 - x1 ^ 2) / (x0 ^ 2 + x1 ^ 2)) * x0 +
            ((2 * x0 * x1) / (x0 ^ 2 + x1 ^ 2)) * x1 = x0
          field_simp [hr2_pos.ne']; ring
        · change ((2 * x0 * x1) / (x0 ^ 2 + x1 ^ 2)) * x0 -
            ((x0 ^ 2 - x1 ^ 2) / (x0 ^ 2 + x1 ^ 2)) * x1 = x1
          field_simp [hr2_pos.ne']; ring
        · rfl
      have hneg : ∀ y : UnitSphere2, (F (eR y)) 2 = -((F y) 2) := by
        intro y
        have hdist : ‖(x : EuclideanSpace ℝ (Fin 3)) -
            ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ =
            ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
          change ‖(x : EuclideanSpace ℝ (Fin 3)) - R (y : EuclideanSpace ℝ (Fin 3))‖ = _
          conv_lhs => rw [← hRx, ← map_sub, R.norm_map]
        have hy2 : ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)) 2 =
            (y : EuclideanSpace ℝ (Fin 3)) 2 := by
          change (R (y : EuclideanSpace ℝ (Fin 3))) 2 = _; rw [meridianReflAux_apply]; rfl
        have hcross2 : crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
              ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)).ofLp 2 =
            -(crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
              (y : EuclideanSpace ℝ (Fin 3)).ofLp 2) := by
          change x0 * (R (y : EuclideanSpace ℝ (Fin 3))) 1 -
              x1 * (R (y : EuclideanSpace ℝ (Fin 3))) 0 =
            -(x0 * (y : EuclideanSpace ℝ (Fin 3)) 1 - x1 * (y : EuclideanSpace ℝ (Fin 3)) 0)
          rw [meridianReflAux_apply]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hr2_pos.ne']; ring
        change (g (((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)) 2) /
            ‖(x : EuclideanSpace ℝ (Fin 3)) -
              ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ ^ 2) *
          crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
            ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3)).ofLp 2 =
          -((g ((y : EuclideanSpace ℝ (Fin 3)) 2) /
              ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) *
            crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
              (y : EuclideanSpace ℝ (Fin 3)).ofLp 2)
        rw [hy2, hdist, hcross2]; ring
      have hself : (∫ y : UnitSphere2, (F y) 2 ∂sphereSurfaceMeasure) =
          -(∫ y : UnitSphere2, (F y) 2 ∂sphereSurfaceMeasure) := by
        calc
          ∫ y : UnitSphere2, (F y) 2 ∂sphereSurfaceMeasure
            = ∫ y : UnitSphere2, (F (eR y)) 2 ∂sphereSurfaceMeasure :=
              ((sphereIsoEquiv_measurePreserving R).integral_comp' (fun y ↦ (F y) 2)).symm
          _ = ∫ y : UnitSphere2, -((F y) 2) ∂sphereSurfaceMeasure :=
              integral_congr_ae (Filter.Eventually.of_forall hneg)
          _ = -(∫ y : UnitSphere2, (F y) 2 ∂sphereSurfaceMeasure) := integral_neg _
      linarith
  · rw [integral_undef hInt, smul_zero]; rfl

private lemma integrable_of_eLpNorm_ne_top {ω : UnitSphere2 → ℝ} {p : ℝ} (hp : 2 < p)
    (hωp : eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) :
    Integrable ω sphereSurfaceMeasure := by
  have hmemLp : MemLp ω (ENNReal.ofReal p) sphereSurfaceMeasure := lt_top_iff_ne_top.mpr hωp
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  exact memLp_one_iff_integrable.mp (hmemLp.mono_exponent h1le)

/-- Skew-symmetry of the third component of `biotSavartSphere`:
`∫_{𝕊²} ω(x) (biotSavartSphere ω x)₃ dσ(x) = 0` for `ω ∈ L^p(𝕊²)` (`p > 2`). -/
theorem integral_mul_biotSavartSphere_coordThree_eq_zero {ω : UnitSphere2 → ℝ}
    (hω : Measurable ω) {p : ℝ} (hp : 2 < p)
    (hωp : eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤) :
    ∫ x : UnitSphere2, ω x * (biotSavartSphere ω x) 2 ∂sphereSurfaceMeasure = 0 := by
  let K : UnitSphere2 → UnitSphere2 → ℝ := fun x y ↦
    ω x * ω y *
      (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp (y : EuclideanSpace ℝ (Fin 3)).ofLp 2 /
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2)
  have hcoord : ∀ x : UnitSphere2, ω x * (biotSavartSphere ω x) 2 =
      -(1 / (2 * Real.pi)) * ∫ y : UnitSphere2, K x y ∂sphereSurfaceMeasure := by
    intro x
    have hInt := biotSavartSphere_integrable_of_Lp hω hp hωp x
    rw [biotSavartSphere_def, PiLp.smul_apply, smul_eq_mul]
    have hproj : (∫ y : UnitSphere2,
        (ω y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) •
          WithLp.toLp 2 (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
            (y : EuclideanSpace ℝ (Fin 3)).ofLp) ∂sphereSurfaceMeasure) 2 =
        ∫ y : UnitSphere2,
          (ω y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) *
            crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp (y : EuclideanSpace ℝ (Fin 3)).ofLp 2
          ∂sphereSurfaceMeasure := by
      simpa using ((EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).integral_comp_comm hInt).symm
    rw [hproj, mul_left_comm, ← integral_const_mul]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [K]; ring)
  simp_rw [hcoord, integral_const_mul]
  suffices hJ : (∫ x : UnitSphere2, ∫ y : UnitSphere2, K x y ∂sphereSurfaceMeasure
      ∂sphereSurfaceMeasure) = 0 by rw [hJ, mul_zero]
  have hK_le : ∀ x y : UnitSphere2, ‖K x y‖ ≤
      |ω x| * (|ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖) := by
    intro x y; dsimp only [K]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_norm]
    have hc2 : |crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
        (y : EuclideanSpace ℝ (Fin 3)).ofLp 2| ≤
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
      have hproj := PiLp.norm_apply_le (WithLp.toLp 2
        (crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp (y : EuclideanSpace ℝ (Fin 3)).ofLp))
        (2 : Fin 3)
      rw [Real.norm_eq_abs] at hproj
      exact le_trans hproj (norm_crossProduct_le_norm_sub x y)
    set d : ℝ := ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
    by_cases hd : d = 0
    · simp [hd]
    · calc
        |ω x| * |ω y| * (|crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
            (y : EuclideanSpace ℝ (Fin 3)).ofLp 2| / d ^ 2)
          ≤ |ω x| * |ω y| * (d / d ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc2 (by positivity))
              (by positivity)
        _ = |ω x| * (|ω y| / d) := by field_simp [hd]
  have hK_meas : Measurable (Function.uncurry K) := by
    have hcross2 : Measurable (fun z : UnitSphere2 × UnitSphere2 ↦
        crossProduct (z.1 : EuclideanSpace ℝ (Fin 3)).ofLp
          (z.2 : EuclideanSpace ℝ (Fin 3)).ofLp 2) := by
      change Measurable (fun z : UnitSphere2 × UnitSphere2 ↦
        (z.1 : EuclideanSpace ℝ (Fin 3)) 0 * (z.2 : EuclideanSpace ℝ (Fin 3)) 1 -
          (z.1 : EuclideanSpace ℝ (Fin 3)) 1 * (z.2 : EuclideanSpace ℝ (Fin 3)) 0)
      fun_prop
    exact ((hω.comp measurable_fst).mul (hω.comp measurable_snd)).mul (hcross2.div (by fun_prop))
  have hK_prod :
      Integrable (Function.uncurry K) (sphereSurfaceMeasure.prod sphereSurfaceMeasure) := by
    rw [MeasureTheory.integrable_prod_iff hK_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x ↦
      Integrable.mono' ((integrable_and_bound_abs_div_norm_of_Lp hω hp hωp x).1.const_mul |ω x|)
        (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ hK_le x y), ?_⟩
    let q : ℝ := p / (p - 1)
    let B : ℝ := (2 * Real.pi * (2 : ℝ) ^ (1 - q) / (1 - q / 2)) ^ (1 / q) *
      (eLpNorm ω (ENNReal.ofReal p) sphereSurfaceMeasure).toReal
    refine Integrable.mono' ((integrable_of_eLpNorm_ne_top hp hωp).abs.mul_const B)
      (hK_meas.norm.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    obtain ⟨hdom, hbound⟩ := integrable_and_bound_abs_div_norm_of_Lp hω hp hωp x
    have hK_int := Integrable.mono' (hdom.const_mul |ω x|)
      (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ hK_le x y)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc
      ∫ y : UnitSphere2, ‖K x y‖ ∂sphereSurfaceMeasure
        ≤ ∫ y : UnitSphere2,
            |ω x| * (|ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
            ∂sphereSurfaceMeasure :=
          integral_mono_ae hK_int.norm (hdom.const_mul |ω x|)
            (Filter.Eventually.of_forall fun y ↦ hK_le x y)
      _ = |ω x| * ∫ y : UnitSphere2,
            |ω y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
            ∂sphereSurfaceMeasure := integral_const_mul _ _
      _ ≤ |ω x| * B := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  have hK_anti : ∀ x y : UnitSphere2, K x y = -K y x := by
    intro x y; dsimp only [K]
    have hcross_anti : crossProduct (x : EuclideanSpace ℝ (Fin 3)).ofLp
          (y : EuclideanSpace ℝ (Fin 3)).ofLp 2 =
        -crossProduct (y : EuclideanSpace ℝ (Fin 3)).ofLp
          (x : EuclideanSpace ℝ (Fin 3)).ofLp 2 := by
      change (x : EuclideanSpace ℝ (Fin 3)) 0 * (y : EuclideanSpace ℝ (Fin 3)) 1 -
          (x : EuclideanSpace ℝ (Fin 3)) 1 * (y : EuclideanSpace ℝ (Fin 3)) 0 =
        -((y : EuclideanSpace ℝ (Fin 3)) 0 * (x : EuclideanSpace ℝ (Fin 3)) 1 -
          (y : EuclideanSpace ℝ (Fin 3)) 1 * (x : EuclideanSpace ℝ (Fin 3)) 0)
      ring
    rw [hcross_anti, norm_sub_rev (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3))]
    ring
  have hswap := MeasureTheory.integral_integral_swap hK_prod
  have hneg :
      (∫ y : UnitSphere2, ∫ x : UnitSphere2, K x y ∂sphereSurfaceMeasure ∂sphereSurfaceMeasure) =
        -(∫ y : UnitSphere2, ∫ x : UnitSphere2, K y x ∂sphereSurfaceMeasure
            ∂sphereSurfaceMeasure) := by
    calc
      ∫ y : UnitSphere2, ∫ x : UnitSphere2, K x y ∂sphereSurfaceMeasure ∂sphereSurfaceMeasure
        = ∫ y : UnitSphere2, ∫ x : UnitSphere2, -K y x ∂sphereSurfaceMeasure
            ∂sphereSurfaceMeasure :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦
            integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hK_anti x y))
      _ = ∫ y : UnitSphere2, -(∫ x : UnitSphere2, K y x ∂sphereSurfaceMeasure)
            ∂sphereSurfaceMeasure :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ integral_neg _)
      _ = -(∫ y : UnitSphere2, ∫ x : UnitSphere2, K y x ∂sphereSurfaceMeasure
            ∂sphereSurfaceMeasure) := integral_neg _
  linarith

/-! ### 5. Conservation of Angular Momentum for General `BarotropicSolution`s -/

private lemma continuous_flow_at {γ : ℝ} (sol : BarotropicSolution γ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (sol.flow t) :=
  sol.continuousOn_flow.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨ht, trivial⟩

private lemma integral_comp_flow {γ : ℝ} (sol : BarotropicSolution γ) {t : ℝ} (ht : 0 ≤ t)
    (f : UnitSphere2 → ℝ) :
    ∫ x : UnitSphere2, f (sol.flow t x) ∂sphereSurfaceMeasure =
      ∫ y : UnitSphere2, f y ∂sphereSurfaceMeasure := by
  let e : UnitSphere2 ≃ UnitSphere2 := Equiv.ofBijective (sol.flow t) (sol.bijective_flow t ht)
  have hcont : Continuous e := continuous_flow_at sol ht
  let m : UnitSphere2 ≃ᵐ UnitSphere2 := hcont.homeoOfEquivCompactToT2.toMeasurableEquiv
  have hmp : MeasurePreserving m sphereSurfaceMeasure sphereSurfaceMeasure :=
    sol.measurePreserving_flow t ht
  exact hmp.integral_comp' f

private lemma eLpNorm_two_gamma_coordThree_ne_top (γ : ℝ) (r : ℝ≥0∞) :
    eLpNorm (fun y : UnitSphere2 ↦ 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
      r sphereSurfaceMeasure ≠ ⊤ := by
  have hmem : MemLp (fun y : UnitSphere2 ↦ 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
      r sphereSurfaceMeasure := by
    refine MemLp.of_bound (by fun_prop) (2 * |γ|) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_coordThree_le_one y, abs_nonneg γ]
  exact hmem.eLpNorm_ne_top

private lemma eLpNorm_vort_le_of_Lp {γ : ℝ} (sol : BarotropicSolution γ) {p : ℝ} (hp : 2 < p)
    (hLp : eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (sol.vort t) (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤ ∧
      (eLpNorm (sol.vort t) (ENNReal.ofReal p) sphereSurfaceMeasure).toReal ≤
        (eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure).toReal +
          (eLpNorm (fun y : UnitSphere2 ↦ 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
            (ENNReal.ofReal p) sphereSurfaceMeasure).toReal := by
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hz_ne := eLpNorm_two_gamma_coordThree_ne_top γ (ENNReal.ofReal p)
  have htri : eLpNorm (sol.vort t) (ENNReal.ofReal p) sphereSurfaceMeasure ≤
      eLpNorm (sol.absVort t) (ENNReal.ofReal p) sphereSurfaceMeasure +
        eLpNorm (fun y : UnitSphere2 ↦ 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
          (ENNReal.ofReal p) sphereSurfaceMeasure :=
    MeasureTheory.eLpNorm_add_le h1le
  rw [sol.eLpNorm_absVort_eq (ENNReal.ofReal p) ht] at htri
  have hsum_ne := ENNReal.add_ne_top.mpr ⟨hLp, hz_ne⟩
  refine ⟨ne_top_of_le_ne_top hsum_ne htri, ?_⟩
  have htr := ENNReal.toReal_mono hsum_ne htri
  rwa [ENNReal.toReal_add hLp hz_ne] at htr

/-- Conservation of vertical angular momentum `∫_{𝕊²} x₃ ζ(t, x) dσ(x) = ∫_{𝕊²} x₃ ζ₀(x) dσ(x)`
for any general Lagrangian `BarotropicSolution` with initial absolute vorticity in `L^p(𝕊²)`
(`p > 2`). -/
theorem integral_coordThree_mul_absVort_eq {γ : ℝ} (sol : BarotropicSolution γ)
    {p : ℝ} (hp : 2 < p)
    (hLp : eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * sol.absVort t x ∂sphereSurfaceMeasure =
      ∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * sol.absVort0 x
        ∂sphereSurfaceMeasure := by
  let I : ℝ → ℝ := fun s ↦
    ∫ x : UnitSphere2, (sol.flow s x : EuclideanSpace ℝ (Fin 3)) 2 * sol.absVort0 x
      ∂sphereSurfaceMeasure
  have hI_eq : ∀ {s : ℝ}, 0 ≤ s →
      (∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * sol.absVort s x
          ∂sphereSurfaceMeasure) = I s := by
    intro s hs
    rw [← integral_comp_flow sol hs]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [sol.absVort_flow_eq s hs x])
  have hI0 : I 0 = ∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * sol.absVort0 x
      ∂sphereSurfaceMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [sol.flow_zero x])
  have habs_int : Integrable (fun x : UnitSphere2 ↦ |sol.absVort0 x|) sphereSurfaceMeasure :=
    (integrable_of_eLpNorm_ne_top hp hLp).abs
  have hproj2 : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) :=
    (EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).continuous
  have hI_cont : ContinuousOn I (Set.Ici (0 : ℝ)) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun x ↦ |sol.absVort0 x|) ?_ ?_
      habs_int ?_
    · intro s hs
      exact ((hproj2.comp (continuous_subtype_val.comp (continuous_flow_at sol hs))).measurable.mul
        sol.measurable_absVort0).aestronglyMeasurable
    · intro s _; refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_coordThree_le_one (sol.flow s x),
        abs_nonneg (sol.absVort0 x)]
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hflow_x : ContinuousOn (fun s : ℝ ↦ sol.flow s x) (Set.Ici (0 : ℝ)) :=
        sol.continuousOn_flow.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hs ↦ ⟨hs, trivial⟩
      exact ((hproj2.comp continuous_subtype_val).comp_continuousOn hflow_x).mul
        continuousOn_const
  obtain ⟨C, hC_pos, hC⟩ := exists_biotSavartSphere_norm_le_of_Lp hp
  let Mvel : ℝ := C * ((eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure).toReal +
    (eLpNorm (fun y : UnitSphere2 ↦ 2 * γ * (y : EuclideanSpace ℝ (Fin 3)) 2)
      (ENNReal.ofReal p) sphereSurfaceMeasure).toReal)
  have hvel_bound : ∀ {s : ℝ}, 0 ≤ s → ∀ y : UnitSphere2, ‖sol.velocity s y‖ ≤ Mvel := by
    intro s hs y
    obtain ⟨hv_ne, hv_le⟩ := eLpNorm_vort_le_of_Lp sol hp hLp hs
    exact le_trans (hC (sol.measurable_vort hs) hv_ne y)
      (mul_le_mul_of_nonneg_left hv_le hC_pos.le)
  have hI_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt I 0 s := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    let F : ℝ → UnitSphere2 → ℝ := fun r x ↦
      (sol.flow r x : EuclideanSpace ℝ (Fin 3)) 2 * sol.absVort0 x
    let F' : ℝ → UnitSphere2 → ℝ := fun r x ↦
      (sol.velocity r (sol.flow r x)) 2 * sol.absVort0 x
    have hball_pos : ∀ r ∈ Metric.ball s (s / 2), 0 ≤ r := by
      intro r hr; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; linarith
    have hdiff_pt : ∀ r ∈ Metric.ball s (s / 2), ∀ x : UnitSphere2,
        HasDerivAt (fun u ↦ F u x) (F' r x) r := by
      intro r hr x
      have hfl : HasDerivAt (fun u ↦ (sol.flow u x : EuclideanSpace ℝ (Fin 3)))
          (sol.velocity r (sol.flow r x)) r := sol.hasDerivAt_flow r (hball_pos r hr) x
      have hcoord_d : HasDerivAt (fun u ↦ (sol.flow u x : EuclideanSpace ℝ (Fin 3)) 2)
          ((sol.velocity r (sol.flow r x)) 2) r :=
        (EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt r hfl
      exact hcoord_d.mul_const (sol.absVort0 x)
    have hF_meas : ∀ r ∈ Metric.ball s (s / 2), Measurable (F r) := fun r hr ↦
      (hproj2.comp (continuous_subtype_val.comp
        (continuous_flow_at sol (hball_pos r hr)))).measurable.mul sol.measurable_absVort0
    have hF'_meas : Measurable (F' s) := by
      let δ : ℕ → ℝ := fun n ↦ (s / 2) / ((n : ℝ) + 2)
      have hδ_pos : ∀ n : ℕ, 0 < δ n := fun _ ↦ by dsimp only [δ]; positivity
      have hδ_mem : ∀ n : ℕ, s + δ n ∈ Metric.ball s (s / 2) := by
        intro n; rw [Metric.mem_ball, Real.dist_eq]
        have hsub : s + δ n - s = δ n := by ring
        rw [hsub, abs_of_pos (hδ_pos n)]
        dsimp only [δ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; nlinarith
      have hδ_tendsto : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [δ, div_eq_mul_inv] using h1.const_mul (s / 2)
      refine measurable_of_tendsto_metrizable
        (f := fun (n : ℕ) (x : UnitSphere2) ↦ (δ n)⁻¹ * (F (s + δ n) x - F s x))
        (fun n ↦ measurable_const.mul ((hF_meas _ (hδ_mem n)).sub
          (hF_meas s (Metric.mem_ball_self (half_pos hs_pos))))) ?_
      rw [tendsto_pi_nhds]
      intro x
      have hd := (hasDerivAt_iff_tendsto_slope.mp
        (hdiff_pt s (Metric.mem_ball_self (half_pos hs_pos)) x)).comp
        (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hδ_tendsto.const_add s,
          Filter.Eventually.of_forall fun n ↦ ne_of_gt (by linarith [hδ_pos n])⟩)
      exact hd.congr fun n ↦ by simp [slope_def_field, div_eq_inv_mul]
    have hF_int : Integrable (F s) sphereSurfaceMeasure :=
      Integrable.mono' habs_int
        (hF_meas s (Metric.mem_ball_self (half_pos hs_pos))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
          nlinarith [abs_coordThree_le_one (sol.flow s x), abs_nonneg (sol.absVort0 x)])
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s (half_pos hs_pos))
      (Filter.eventually_of_mem (Metric.ball_mem_nhds s (half_pos hs_pos))
        fun r hr ↦ (hF_meas r hr).aestronglyMeasurable)
      hF_int hF'_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x r hr ↦ by
        dsimp only [F']; rw [Real.norm_eq_abs, abs_mul]
        have hv2 : |(sol.velocity r (sol.flow r x)) 2| ≤ Mvel := by
          have hp2 := PiLp.norm_apply_le (sol.velocity r (sol.flow r x)) (2 : Fin 3)
          rw [Real.norm_eq_abs] at hp2
          exact le_trans hp2 (hvel_bound (hball_pos r hr) _)
        exact mul_le_mul_of_nonneg_right hv2 (abs_nonneg _))
      (habs_int.const_mul Mvel)
      (Filter.Eventually.of_forall fun x r hr ↦ hdiff_pt r hr x)
    have hderiv_val : (∫ x : UnitSphere2, F' s x ∂sphereSurfaceMeasure) = 0 := by
      have hrew : (∫ x : UnitSphere2, F' s x ∂sphereSurfaceMeasure) =
          ∫ y : UnitSphere2, sol.absVort s y * (sol.velocity s y) 2 ∂sphereSurfaceMeasure := by
        conv_rhs => rw [← integral_comp_flow sol hs_pos.le]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [F']; rw [sol.absVort_flow_eq s hs_pos.le x]; ring)
      rw [hrew]
      have hv_split : ∀ y : UnitSphere2,
          (sol.velocity s y) 2 = (biotSavartSphere (sol.absVort s) y) 2 := by
        intro y
        have h1 := biotSavartSphere_integrable_of_Lp (sol.measurable_absVort s hs_pos.le) hp
          (by rwa [sol.eLpNorm_absVort_eq (ENNReal.ofReal p) hs_pos.le]) y
        have h2 := biotSavartSphere_integrable_of_top
          (ω := fun z : UnitSphere2 ↦ 2 * γ * (z : EuclideanSpace ℝ (Fin 3)) 2)
          (by fun_prop) (eLpNorm_two_gamma_coordThree_ne_top γ ∞) y
        have hadd : sol.velocity s y = biotSavartSphere (sol.absVort s) y +
            biotSavartSphere (fun z : UnitSphere2 ↦ 2 * γ * (z : EuclideanSpace ℝ (Fin 3)) 2) y :=
          biotSavartSphere_add h1 h2
        rw [hadd, PiLp.add_apply,
          biotSavartSphere_zonal_coordThree_eq_zero (fun z ↦ 2 * γ * z) y, add_zero]
      rw [integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by rw [hv_split y])]
      exact integral_mul_biotSavartSphere_coordThree_eq_zero (sol.measurable_absVort s hs_pos.le)
        hp (by rwa [sol.eLpNorm_absVort_eq (ENNReal.ofReal p) hs_pos.le])
    rw [hderiv_val] at hparam
    exact hparam.2
  rw [hI_eq ht, ← hI0]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope I (fun _ ↦ (0 : ℝ)) ht_pos
      (hI_cont.mono fun _ h ↦ h.1) hI_deriv
    have hsub := (div_eq_zero_iff.mp hc.symm).resolve_right (by linarith : t - 0 ≠ 0)
    linarith

/-- Conservation of vertical angular momentum for relative vorticity `ω(t, x) = ζ(t, x) + 2γ x₃`:
`∫_{𝕊²} x₃ ω(t, x) dσ(x) = ∫_{𝕊²} x₃ ω₀(x) dσ(x)`. -/
theorem integral_coordThree_mul_vort_eq {γ : ℝ} (sol : BarotropicSolution γ)
    {p : ℝ} (hp : 2 < p)
    (hLp : eLpNorm sol.absVort0 (ENNReal.ofReal p) sphereSurfaceMeasure ≠ ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * sol.vort t x ∂sphereSurfaceMeasure =
      ∫ x : UnitSphere2, (x : EuclideanSpace ℝ (Fin 3)) 2 * sol.vort0 x ∂sphereSurfaceMeasure := by
  have h1 : Integrable (fun x : UnitSphere2 ↦
      (x : EuclideanSpace ℝ (Fin 3)) 2 * sol.absVort t x) sphereSurfaceMeasure :=
    (integrable_of_eLpNorm_ne_top hp
      (by rwa [sol.eLpNorm_absVort_eq (ENNReal.ofReal p) ht])).bdd_mul (c := (1 : ℝ)) (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_coordThree_le_one x)
  have h0 : Integrable (fun x : UnitSphere2 ↦
      (x : EuclideanSpace ℝ (Fin 3)) 2 * sol.absVort0 x) sphereSurfaceMeasure :=
    (integrable_of_eLpNorm_ne_top hp hLp).bdd_mul (c := (1 : ℝ))
      (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_coordThree_le_one x)
  have hrot : Integrable (fun x : UnitSphere2 ↦
      (x : EuclideanSpace ℝ (Fin 3)) 2 * (2 * γ * (x : EuclideanSpace ℝ (Fin 3)) 2))
      sphereSurfaceMeasure :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  simp_rw [BarotropicSolution.vort_def, BarotropicSolution.vort0_def, mul_add]
  rw [integral_add h1 hrot, integral_add h0 hrot,
    integral_coordThree_mul_absVort_eq sol hp hLp ht]

end Papers.arxiv_2505_12197
