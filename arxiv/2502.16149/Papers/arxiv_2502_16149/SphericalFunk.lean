module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Kumar, Hemangi Madhusudan Shah,
   Bankteshwar Tiwari, "The Funk-Finsler Structure in the Constant Curvature Spaces",
   arXiv:2502.16149, https://arxiv.org/abs/2502.16149. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_16149/README.md.
-/

public import Papers.arxiv_2502_16149.Defs
public import PaperLib.Geometry.SpaceForm.RadialArea.Sphere
public import PaperLib.Geometry.WeakFinsler.FunkDistance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean, Hyperbolic, and Spherical Funk Metrics and Appendix §6

Formalization of §3 (`eqn0.1`, `eqn0.2`, `Remark 3.2`, `thm3.1`, `thm1.1`) and Appendix §6
(`sec6`) of Kumar–Shah–Tiwari (`arXiv:2502.16149v1`): closed-form exit points and Funk distance on
`diskE r`, Klein ball realization, spherical gnomonic chart and geodesic line-integral formulas,
unified Papadopoulos–Yamada–Funk distance, and its Busemann–Mayer directional derivative recovery.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2502_16149

/-! ### Private Helpers -/

private lemma sSup_ofReal_Ico {t₀ : ℝ} (ht₀ : 0 < t₀) :
    sSup ((fun t : ℝ ↦ ENNReal.ofReal t) '' Ico 0 t₀) = ENNReal.ofReal t₀ := by
  refine le_antisymm (sSup_le fun _ ⟨t, ht, h⟩ ↦ h ▸ ENNReal.ofReal_le_ofReal ht.2.le) ?_
  by_contra hlt; obtain ⟨b, hb_gt, hb⟩ := exists_between (not_le.mp hlt)
  lift b to ℝ≥0 using (hb.trans_le le_top).ne
  have hbt : (b : ℝ) < t₀ :=
    (ENNReal.ofReal_lt_ofReal_iff ht₀).mp (ENNReal.ofReal_coe_nnreal.symm ▸ hb)
  exact (ENNReal.ofReal_coe_nnreal ▸ (le_sSup (Set.mem_image_of_mem _
    (show (b : ℝ) ∈ Ico 0 t₀ from ⟨NNReal.coe_nonneg b, hbt⟩)) :
    ENNReal.ofReal (b : ℝ) ≤ _)).not_gt hb_gt

private lemma norm_add_smul_sq (x v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖x + t • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]; ring

private lemma one_add_norm_sq_sub_inner_sq_pos {x ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    0 < 1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2 := by
  have hcs : ⟪x, ξ⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [hξ] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2
  linarith

private noncomputable def liftCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := SpaceForm.sphereEquatorialLift
      map_add' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp [SpaceForm.sphereEquatorialLift_def, Fin.snoc]
      map_smul' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp [SpaceForm.sphereEquatorialLift_def, Fin.snoc] }

private lemma liftCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    liftCLM x = SpaceForm.sphereEquatorialLift x := rfl
private lemma inner_lift_northPole_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪SpaceForm.sphereEquatorialLift x, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫ = 0 := by
  simpa [SpaceForm.SphereSpace.coe_val_northPole] using
    SpaceForm.inner_sphereEquatorialLift_northPole (c := 1) x
private lemma inner_northPole_lift_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single (Fin.last 2) (1 : ℝ), SpaceForm.sphereEquatorialLift x⟫ = 0 := by
  rw [real_inner_comm]; exact inner_lift_northPole_fin2 x
private lemma norm_sq_lift_add_northPole (x : EuclideanSpace ℝ (Fin 2)) :
    ‖SpaceForm.sphereEquatorialLift x + EuclideanSpace.single (Fin.last 2) (1 : ℝ)‖ ^ 2 =
      1 + ‖x‖ ^ 2 := by
  rw [norm_add_sq_real, SpaceForm.norm_sphereEquatorialLift, inner_lift_northPole_fin2,
    PiLp.norm_single, norm_one]; ring
private lemma sqrt_one_add_div_sq {a b : ℝ} (hb : 0 < b) :
    Real.sqrt (1 + (a / b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / b := by
  rw [div_pow, one_add_div (pow_ne_zero 2 hb.ne'), add_comm (b ^ 2), Real.sqrt_div (by positivity),
    Real.sqrt_sq hb.le]

private lemma arctan_sub_arctan_of_pos {u v : ℝ} (huv : 0 < 1 + u * v) :
    Real.arctan u - Real.arctan v = Real.arctan ((u - v) / (1 + u * v)) := by
  set α := Real.arctan u; set β := Real.arctan v
  have hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩
  have hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan v, Real.arctan_lt_pi_div_two v⟩
  have hcos_pos : 0 < Real.cos (α - β) := by
    rw [Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan,
      show 1 / Real.sqrt (1 + u ^ 2) * (1 / Real.sqrt (1 + v ^ 2)) +
        u / Real.sqrt (1 + u ^ 2) * (v / Real.sqrt (1 + v ^ 2)) =
        (1 + u * v) / (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) by ring]
    exact div_pos huv (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (by positivity)))
  have hθ_mem : α - β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩ <;> push Not at hle
    · have h1 := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(α - β)) (by linarith)
        (by linarith [hα.1, hβ.2, Real.pi_pos])
      rw [Real.cos_neg] at h1; linarith
    · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hα.2, hβ.1, Real.pi_pos])]
  have htan : Real.tan (α - β) = (u - v) / (1 + u * v) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.cos_arctan, Real.cos_arctan,
      Real.sin_arctan, Real.sin_arctan]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + u ^ 2)).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 1 + v ^ 2)).ne']
  rw [← htan]; exact (Real.arctan_tan hθ_mem.1 hθ_mem.2).symm

/-! ### 1. Euclidean Funk Metric and Boundary Exit Point (`eqn0.1`) -/

/-- Closed-form drift evaluation `β_ε(x, ξ) = (1 + ε r²) ⟨x, ξ⟩ / ((r² - ‖x‖²)(1 + ε ‖x‖²))`. -/
theorem betaForm_eq (ε r : ℝ) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    betaForm ε r x ξ = (1 + ε * r ^ 2) * ⟪x, ξ⟫ / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ε * ‖x‖ ^ 2)) := by
  rw [betaForm_apply, betaVec_def, real_inner_smul_left]; ring

/-- **Euclidean Funk metric (`eqn0.1`)**: at `ε = 0`, `funkFinsler 0 r x ξ` equals the classic
Euclidean Funk Finsler norm on `diskE r`. -/
theorem funkFinsler_zero_eq {r : ℝ} (_hr : 0 < r) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) : funkFinsler 0 r x ξ =
      (Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) + ⟪x, ξ⟫) / (r ^ 2 - ‖x‖ ^ 2) := by
  rw [funkFinsler_eq hx ξ, alphaNorm_eq hx ξ, betaForm_eq]
  simp only [zero_mul, add_zero, mul_one, one_mul, add_div]

private lemma diskE_quadratic_factor {r : ℝ} {x v : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hv : v ≠ 0) :
    let A := ‖v‖ ^ 2; let B := ⟪x, v⟫; let C := r ^ 2 - ‖x‖ ^ 2; let Δ := C * A + B ^ 2
    let t₁ := (-B - Real.sqrt Δ) / A; let t₂ := (-B + Real.sqrt Δ) / A
    0 < A ∧ 0 < C ∧ 0 < Δ ∧ t₁ < 0 ∧ 0 < t₂ ∧
      (∀ t : ℝ, ‖x + t • v‖ ^ 2 - r ^ 2 = A * (t - t₁) * (t - t₂)) ∧
      A * t₂ ^ 2 + 2 * B * t₂ - C = 0 := by
  intro A B C Δ t₁ t₂
  have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hv); have hC := sub_norm_sq_pos hx
  have hΔ : 0 < Δ := add_pos_of_pos_of_nonneg (mul_pos hC hA) (sq_nonneg B)
  have hsqrt_gt : |B| < Real.sqrt Δ := by
    rw [← Real.sqrt_sq (abs_nonneg B), sq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) (by dsimp only [Δ]; linarith [mul_pos hC hA])
  have ht₁ : t₁ < 0 := div_neg_of_neg_of_pos (by linarith [(abs_lt.mp hsqrt_gt).1]) hA
  have ht₂ : 0 < t₂ := div_pos (by linarith [(abs_lt.mp hsqrt_gt).2]) hA
  have hΔsq : Real.sqrt Δ ^ 2 = C * A + B ^ 2 := Real.sq_sqrt hΔ.le
  refine ⟨hA, hC, hΔ, ht₁, ht₂, fun t ↦ ?_, ?_⟩
  · rw [norm_add_smul_sq]; dsimp only [A, B, C, t₁, t₂]
    rw [show A * (t - (-B - Real.sqrt Δ) / A) * (t - (-B + Real.sqrt Δ) / A) =
      A * t ^ 2 + 2 * B * t + (B ^ 2 - Real.sqrt Δ ^ 2) / A by field_simp [hA.ne']; ring, hΔsq]
    field_simp [hA.ne']; ring
  · dsimp only [t₂]
    rw [show A * ((-B + Real.sqrt Δ) / A) ^ 2 + 2 * B * ((-B + Real.sqrt Δ) / A) - C =
      (Real.sqrt Δ ^ 2 - B ^ 2 - C * A) / A by field_simp [hA.ne']; ring, hΔsq]; ring

/-- Closed-form radial extent `Convex.radialExtent (diskE r) x (y - x)` for `x ∈ diskE r`,
`x ≠ y`. -/
theorem radialExtent_diskE_sub {r : ℝ} (hr : 0 < r) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hxy : x ≠ y) : Convex.radialExtent (diskE r) x (y - x) = ENNReal.ofReal
      ((-⟪x, y - x⟫ + Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖y - x‖ ^ 2 + ⟪x, y - x⟫ ^ 2)) /
        ‖y - x‖ ^ 2) := by
  obtain ⟨hA, _, _, _, ht₂, hfac, _⟩ := diskE_quadratic_factor hx (sub_ne_zero.mpr hxy.symm)
  set t₂ := (-⟪x, y - x⟫ +
    Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖y - x‖ ^ 2 + ⟪x, y - x⟫ ^ 2)) / ‖y - x‖ ^ 2
  have hset : {t : ℝ | 0 ≤ t ∧ x + t • (y - x) ∈ diskE r} = Ico 0 t₂ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; refine and_congr_right fun _ ↦ ?_
    rw [mem_diskE_sq_iff hr.le, ← sub_lt_zero, hfac t, mul_neg_iff]
    have hpos : 0 < ‖y - x‖ ^ 2 * (t - (-⟪x, y - x⟫ -
        Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖y - x‖ ^ 2 + ⟪x, y - x⟫ ^ 2)) / ‖y - x‖ ^ 2) :=
      mul_pos hA (by linarith)
    exact ⟨by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exacts [sub_lt_zero.mp h2, absurd hpos h1.not_gt],
      fun ht2 ↦ Or.inl ⟨hpos, sub_lt_zero.mpr ht2⟩⟩
  rw [Convex.radialExtent_def, hset, sSup_ofReal_Ico ht₂]

/-- Closed-form boundary exit point `Convex.boundaryExitPt (diskE r) x y` for `x ∈ diskE r`,
`x ≠ y`. -/
theorem boundaryExitPt_diskE {r : ℝ} (hr : 0 < r) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hxy : x ≠ y) : Convex.boundaryExitPt (diskE r) x y = x + ((-⟪x, y - x⟫ +
      Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖y - x‖ ^ 2 + ⟪x, y - x⟫ ^ 2)) / ‖y - x‖ ^ 2) • (y - x) := by
  obtain ⟨_, _, _, _, ht₂, _, _⟩ := diskE_quadratic_factor hx (sub_ne_zero.mpr hxy.symm)
  rw [Convex.boundaryExitPt_def, radialExtent_diskE_sub hr hx hxy, ENNReal.toReal_ofReal ht₂.le]

/-- The exit point `Convex.boundaryExitPt (diskE r) x y` lies on the sphere `‖a‖ = r`. -/
theorem norm_boundaryExitPt_diskE {r : ℝ} (hr : 0 < r) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hxy : x ≠ y) : ‖Convex.boundaryExitPt (diskE r) x y‖ = r := by
  obtain ⟨_, _, _, _, _, _, hzero⟩ := diskE_quadratic_factor hx (sub_ne_zero.mpr hxy.symm)
  rw [boundaryExitPt_diskE hr hx hxy]; refine (sq_eq_sq₀ (norm_nonneg _) hr.le).mp ?_
  rw [norm_add_smul_sq]; linarith

/-- For `x ∈ diskE r` and `x ≠ y`, the Euclidean ray `x → y` exits `diskE r`. -/
theorem not_euclideanRay_subset_diskE {r : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hxy : x ≠ y) : ¬ (Convex.euclideanRay x y ⊆ diskE r) := by
  have hr : 0 < r := (norm_nonneg x).trans_lt (mem_diskE_iff.mp hx)
  intro hsub; have ha := hsub (Convex.boundaryExitPt_mem_euclideanRay (diskE r) x y)
  rw [mem_diskE_iff, norm_boundaryExitPt_diskE hr hx hxy] at ha; exact lt_irrefl r ha

/-- The exit point `Convex.boundaryExitPt (diskE r) x y` belongs to `frontier (diskE r)`. -/
theorem boundaryExitPt_diskE_mem_frontier {r : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hy : y ∈ diskE r) (hxy : x ≠ y) :
    Convex.boundaryExitPt (diskE r) x y ∈ frontier (diskE r) :=
  Convex.boundaryExitPt_mem_frontier (isOpen_diskE r) (convex_diskE r) hx hy
    (not_euclideanRay_subset_diskE hx hxy)

/-- Any point `a` on `Convex.euclideanRay x y` with `‖a‖ = r` equals
`Convex.boundaryExitPt (diskE r) x y` (and forces `x ≠ y`). -/
theorem eq_boundaryExitPt_diskE_of_mem_euclideanRay {r : ℝ} {x y a : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hy : y ∈ diskE r) (hray : a ∈ Convex.euclideanRay x y) (ha : ‖a‖ = r) :
    a = Convex.boundaryExitPt (diskE r) x y ∧ x ≠ y := by
  have hr : 0 < r := (norm_nonneg x).trans_lt (mem_diskE_iff.mp hx)
  have hxy : x ≠ y := by
    rintro rfl; rw [Convex.euclideanRay_self, mem_singleton_iff] at hray
    linarith [mem_diskE_iff.mp hx, hray ▸ ha]
  have ha_fr : a ∈ frontier (diskE r) := by
    rw [diskE_def, frontier_ball 0 hr.ne', Metric.mem_sphere, dist_zero_right]; exact ha
  have hsing := Convex.euclideanRay_inter_frontier_eq_singleton (isOpen_diskE r) (convex_diskE r)
    hx hy (not_euclideanRay_subset_diskE hx hxy)
  exact ⟨mem_singleton_iff.mp (hsing ▸ ⟨hray, ha_fr⟩), hxy⟩

/-- On `diskE r`, `Metric.funkDist (diskE r) x y = Real.log (‖x - a‖ / ‖y - a‖)` for `x ≠ y`. -/
theorem funkDist_diskE_eq {r : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hxy : x ≠ y) : Metric.funkDist (diskE r) x y = Real.log
      (‖x - Convex.boundaryExitPt (diskE r) x y‖ / ‖y - Convex.boundaryExitPt (diskE r) x y‖) :=
  Metric.funkDist_of_not_euclideanRay_subset hxy (not_euclideanRay_subset_diskE hx hxy)

/-! ### 2. Hyperbolic Klein Ball and Remark 3.2(i) (`eqn0.2`) -/

/-- Closed-form expression for `funkFinsler (-1) r x ξ` on `diskE r`. -/
theorem funkFinsler_neg_one_eq {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) : funkFinsler (-1) r x ξ =
      Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) / (r ^ 2 - ‖x‖ ^ 2) +
        (1 - r ^ 2) * ⟪x, ξ⟫ / ((r ^ 2 - ‖x‖ ^ 2) * (1 - ‖x‖ ^ 2)) := by
  rw [funkFinsler_eq hx ξ, alphaNorm_eq hx ξ, betaForm_eq]; ring_nf

/-- On the unit ball `‖x‖ < 1`, `TauCeti.kleinBallMetric x ξ ξ = constCurvNorm (-1) x ξ ^ 2`. -/
theorem kleinBallMetric_eq_constCurvNorm {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.kleinBallMetric x ξ ξ = constCurvNorm (-1) x ξ ^ 2 := by
  have h1 : 0 < 1 + (-1 : ℝ) * ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hcs : ⟪x, ξ⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2
  rw [constCurvNorm_eq h1 ξ, div_pow, Real.sq_sqrt (by nlinarith [sq_nonneg ⟪x, ξ⟫]),
    show 1 + (-1 : ℝ) * ‖x‖ ^ 2 = 1 - ‖x‖ ^ 2 by ring, TauCeti.kleinBallMetric_self]
  field_simp [(by linarith : 1 - ‖x‖ ^ 2 ≠ 0)]; ring

/-- Remark 3.2(i): for `0 < r < 1`, the Klein hyperbolic open ball of radius
`(1/2) log ((1 + r) / (1 - r))` centered at `origin` coincides with `diskE r`. -/
theorem mem_kleinBall_ball_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (w : TauCeti.KleinBall (EuclideanSpace ℝ (Fin 2))) : w ∈ Metric.ball TauCeti.KleinBall.origin
      ((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) ↔ w.toBall.1 ∈ diskE r := by
  set R : ℝ := (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))
  have h1r : 0 < 1 - r := sub_pos.mpr hr1; have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hR_pos : 0 < R := mul_pos (by positivity) (Real.log_pos ((one_lt_div h1r).mpr (by linarith)))
  have hcosh_R : Real.cosh R = 1 / Real.sqrt (1 - r ^ 2) := by
    refine (sq_eq_sq₀ (Real.cosh_pos R).le (by positivity)).mp ?_
    have hexp2 : Real.exp (2 * R) = (1 + r) / (1 - r) := by
      rw [show 2 * R = Real.log ((1 + r) / (1 - r)) by dsimp only [R]; ring]
      exact Real.exp_log (by positivity)
    have hexpn2 : Real.exp (-2 * R) = (1 - r) / (1 + r) := by
      rw [show (-2 : ℝ) * R = -(2 * R) by ring, Real.exp_neg, hexp2, inv_div]
    rw [Real.cosh_eq, div_pow, add_sq,
      show Real.exp R ^ 2 = Real.exp (2 * R) by rw [← Real.exp_nat_mul]; ring_nf,
      show Real.exp (-R) ^ 2 = Real.exp (-2 * R) by rw [← Real.exp_nat_mul]; ring_nf,
      show 2 * Real.exp R * Real.exp (-R) = 2 by rw [mul_assoc, ← Real.exp_add]; simp,
      hexp2, hexpn2, div_pow, one_pow, Real.sq_sqrt h1r2.le]
    field_simp [h1r.ne', (show 0 < 1 + r by linarith).ne']; ring
  have hlt : dist w TauCeti.KleinBall.origin < R ↔
      Real.cosh (dist w TauCeti.KleinBall.origin) < Real.cosh R := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hR_pos]
  have hcosh_w : Real.cosh (dist w TauCeti.KleinBall.origin) =
      1 / Real.sqrt (1 - ‖w.toBall.1‖ ^ 2) := by rw [TauCeti.KleinBall.cosh_dist]; simp
  rw [Metric.mem_ball, hlt, hcosh_w, hcosh_R,
    one_div_lt_one_div (Real.sqrt_pos.mpr w.one_sub_norm_sq_pos) (Real.sqrt_pos.mpr h1r2),
    Real.sqrt_lt_sqrt_iff h1r2.le, sub_lt_sub_iff_left, mem_diskE_sq_iff hr0.le]

/-- Theorem `eqn0.2` (`main.tex:249-252`): `r_hyp = (e² - 1) / (e² + 1)` gives unit hyperbolic
radius `1`, satisfies `IsAdmissibleRadius (-1) r_hyp`, and gives `funkFinsler` on the Klein unit
hyperbolic disc. -/
theorem eqn0_2_radius : let r_hyp : ℝ := (Real.exp 2 - 1) / (Real.exp 2 + 1)
    (1 / 2 : ℝ) * Real.log ((1 + r_hyp) / (1 - r_hyp)) = 1 ∧ IsAdmissibleRadius (-1) r_hyp ∧
      ∀ x ∈ diskE r_hyp, ∀ ξ : EuclideanSpace ℝ (Fin 2), funkFinsler (-1) r_hyp x ξ =
        Real.sqrt ((r_hyp ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) / (r_hyp ^ 2 - ‖x‖ ^ 2) +
          (1 - r_hyp ^ 2) * ⟪x, ξ⟫ / ((r_hyp ^ 2 - ‖x‖ ^ 2) * (1 - ‖x‖ ^ 2)) := by
  intro r_hyp; have he2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
  have hden : 0 < Real.exp 2 + 1 := by linarith
  have hratio : (1 + r_hyp) / (1 - r_hyp) = Real.exp 2 := by
    dsimp only [r_hyp]; field_simp [hden.ne']; ring
  refine ⟨by rw [hratio, Real.log_exp]; norm_num,
    isAdmissibleRadius_iff.mpr ⟨Or.inl rfl, div_pos (by linarith) hden,
      fun _ ↦ ((div_lt_one hden).mpr (by linarith)).le⟩, fun _ hx ξ ↦ funkFinsler_neg_one_eq hx ξ⟩

private lemma kleinBall_sinh_dist_chord {a u : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hs : 0 < s) (ha : ‖a‖ < 1) (hz : ‖a - s • u‖ < 1)
    (wz wa : TauCeti.KleinBall (EuclideanSpace ℝ (Fin 2)))
    (hwz : wz.toBall.1 = a - s • u) (hwa : wa.toBall.1 = a) : Real.sinh (dist wz wa) =
      s * Real.sqrt ((1 - ‖a‖ ^ 2) * ‖u‖ ^ 2 + ⟪u, a⟫ ^ 2) /
        Real.sqrt ((1 - ‖a - s • u‖ ^ 2) * (1 - ‖a‖ ^ 2)) := by
  have ha1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz1 : 0 < 1 - ‖a - s • u‖ ^ 2 := by nlinarith [norm_nonneg (a - s • u)]
  have hQ : 0 ≤ (1 - ‖a‖ ^ 2) * ‖u‖ ^ 2 + ⟪u, a⟫ ^ 2 := by positivity
  refine (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr dist_nonneg) (by positivity)).mp ?_
  have hsq := Real.cosh_sq_sub_sinh_sq (dist wz wa)
  have hcosh := TauCeti.KleinBall.cosh_dist wz wa; rw [hwz, hwa] at hcosh
  have hnum : (1 - ⟪a - s • u, a⟫) ^ 2 - (1 - ‖a - s • u‖ ^ 2) * (1 - ‖a‖ ^ 2) =
      s ^ 2 * ((1 - ‖a‖ ^ 2) * ‖u‖ ^ 2 + ⟪u, a⟫ ^ 2) := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs, real_inner_comm a u]
    ring
  rw [show Real.sinh (dist wz wa) ^ 2 = Real.cosh (dist wz wa) ^ 2 - 1 by linarith, hcosh,
    div_pow, Real.sq_sqrt (mul_pos hz1 ha1).le, div_sub_one (mul_pos hz1 ha1).ne', hnum,
    div_pow, mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt (mul_pos hz1 ha1).le]

/-- **Papadopoulos–Yamada hyperbolic Funk distance formula (`main.tex`, §1/§3)**: for
`0 < r < 1`, `x, y ∈ diskE r`, and `a` on `Convex.euclideanRay x y` with `‖a‖ = r`,
`log (sinh d_H(x, a) / sinh d_H(y, a)) =
log (‖x - a‖ / ‖y - a‖) + (1/2) log ((1 - ‖y‖²) / (1 - ‖x‖²))`. -/
theorem hyperbolic_funk_ratio_eq {r : ℝ} (hr1 : r < 1) {x y a : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hy : y ∈ diskE r) (hray : a ∈ Convex.euclideanRay x y) (ha : ‖a‖ = r)
    {wx wy wa : TauCeti.KleinBall (EuclideanSpace ℝ (Fin 2))}
    (hwx : wx.toBall.1 = x) (hwy : wy.toBall.1 = y) (hwa : wa.toBall.1 = a) :
    Real.log (Real.sinh (dist wx wa) / Real.sinh (dist wy wa)) =
      Real.log (‖x - a‖ / ‖y - a‖) + (1 / 2 : ℝ) * Real.log ((1 - ‖y‖ ^ 2) / (1 - ‖x‖ ^ 2)) := by
  obtain ⟨rfl, hxy⟩ := eq_boundaryExitPt_diskE_of_mem_euclideanRay hx hy hray ha
  set b := Convex.boundaryExitPt (diskE r) x y
  set t := (Convex.radialExtent (diskE r) x (y - x)).toReal
  have ht1 := Convex.one_lt_toReal_radialExtent_sub (isOpen_diskE r) (convex_diskE r) hx hy
    (not_euclideanRay_subset_diskE hx hxy)
  have hb_eq : b = x + t • (y - x) := Convex.boundaryExitPt_def (diskE r) x y
  have hx_eq : x = b - t • (y - x) := by rw [hb_eq]; abel
  have hy_eq : y = b - (t - 1) • (y - x) := by rw [hb_eq, sub_smul, one_smul]; abel
  have h1b : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b, ha.symm ▸ hr1]
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x, (mem_diskE_iff.mp hx).trans hr1]
  have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y, (mem_diskE_iff.mp hy).trans hr1]
  have hQ_pos : 0 < (1 - ‖b‖ ^ 2) * ‖y - x‖ ^ 2 + ⟪y - x, b⟫ ^ 2 := add_pos_of_pos_of_nonneg
    (mul_pos h1b (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)))) (sq_nonneg _)
  have hsx := kleinBall_sinh_dist_chord (zero_lt_one.trans ht1) (ha.symm ▸ hr1)
    (hx_eq ▸ (mem_diskE_iff.mp hx).trans hr1) wx wa (hwx.trans hx_eq) hwa
  have hsy := kleinBall_sinh_dist_chord (sub_pos.mpr ht1) (ha.symm ▸ hr1)
    (hy_eq ▸ (mem_diskE_iff.mp hy).trans hr1) wy wa (hwy.trans hy_eq) hwa
  rw [← hx_eq] at hsx; rw [← hy_eq] at hsy
  have hratio_xy : ‖x - b‖ / ‖y - b‖ = t / (t - 1) := by
    rw [Convex.norm_sub_boundaryExitPt_left, Convex.norm_sub_boundaryExitPt_right (isOpen_diskE r)
        (convex_diskE r) hx hy (not_euclideanRay_subset_diskE hx hxy),
      mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))]
  have hratio_sinh : Real.sinh (dist wx wa) / Real.sinh (dist wy wa) =
      (‖x - b‖ / ‖y - b‖) * Real.sqrt ((1 - ‖y‖ ^ 2) / (1 - ‖x‖ ^ 2)) := by
    rw [hsx, hsy, Real.sqrt_mul h1x.le, Real.sqrt_mul h1y.le, Real.sqrt_div h1y.le, hratio_xy]
    dsimp only [t]
    field_simp [(Real.sqrt_pos.mpr hQ_pos).ne', (Real.sqrt_pos.mpr h1b).ne',
      (Real.sqrt_pos.mpr h1x).ne', (Real.sqrt_pos.mpr h1y).ne', (sub_pos.mpr ht1).ne']
  have hratio_pos : 0 < ‖x - b‖ / ‖y - b‖ := by
    rw [hratio_xy]; exact div_pos (zero_lt_one.trans ht1) (sub_pos.mpr ht1)
  rw [hratio_sinh, Real.log_mul hratio_pos.ne' (Real.sqrt_pos.mpr (div_pos h1y h1x)).ne',
    Real.log_sqrt (div_nonneg h1y.le h1x.le)]; ring

/-! ### 3. Spherical Gnomonic Chart, Remark 3.2(ii), and Appendix §6 (`sec6`) -/

/-- The inverse northern gnomonic chart `φ : ℝ² → S²(1)` (`eqn03.1`). -/
noncomputable def sphericalMap (x : EuclideanSpace ℝ (Fin 2)) : SpaceForm.SphereSpace 2 1 :=
  SpaceForm.sphereGnomonicNorthInv x

/-- Definitional formula for `sphericalMap`. -/
theorem sphericalMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    sphericalMap x = SpaceForm.sphereGnomonicNorthInv x := by rfl

/-- Evaluation lemma for `sphericalMap`. -/
@[simp, grind =] theorem sphericalMap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sphericalMap x = SpaceForm.sphereGnomonicNorthInv x := by rfl

/-- Ambient Euclidean vector formula (`eqn03.1`) for `sphericalMap`. -/
theorem sphericalMap_val_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ((sphericalMap x).val : EuclideanSpace ℝ (Fin 3)) = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ •
      (SpaceForm.sphereEquatorialLift x + EuclideanSpace.single (Fin.last 2) 1) := by
  rw [sphericalMap_apply, SpaceForm.coe_sphereGnomonicNorthInv]

/-- Coordinatewise `eqn03.1` formula for `sphericalMap`. -/
theorem sphericalMap_val_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ((sphericalMap x).val : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2
      ![x 0 / Real.sqrt (1 + ‖x‖ ^ 2), x 1 / Real.sqrt (1 + ‖x‖ ^ 2),
        1 / Real.sqrt (1 + ‖x‖ ^ 2)] := by
  rw [sphericalMap_val_eq]; ext i; fin_cases i <;>
    simp [SpaceForm.sphereEquatorialLift_def, Fin.snoc, div_eq_inv_mul, mul_comm]

/-- Spherical distance from `northPole` to `sphericalMap x` equals `Real.arctan ‖x‖`. -/
theorem dist_northPole_sphericalMap (x : EuclideanSpace ℝ (Fin 2)) :
    dist (SpaceForm.SphereSpace.northPole : SpaceForm.SphereSpace 2 1) (sphericalMap x) =
      Real.arctan ‖x‖ := by
  rw [SpaceForm.SphereSpace.dist_eq_of_pos one_pos, Real.sqrt_one, div_one,
    SpaceForm.SphereSpace.coe_val_northPole, sphericalMap_val_eq, real_inner_smul_right,
    inner_add_right, inner_northPole_lift_fin2, zero_add, real_inner_self_eq_norm_sq,
    PiLp.norm_single, norm_one, one_pow, mul_one, ← one_div, ← Real.cos_arctan ‖x‖,
    Real.arccos_cos (Real.arctan_nonneg.mpr (norm_nonneg x))
      ((Real.arctan_lt_pi_div_two ‖x‖).le.trans (by linarith [Real.pi_pos]))]

/-- Chart image characterization (`Remark 3.2(ii)`):
`sphericalMap x ∈ Metric.ball northPole (arctan r) ↔ x ∈ diskE r`. -/
theorem mem_sphere_ball_iff_mem_diskE (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : sphericalMap x ∈
      Metric.ball (SpaceForm.SphereSpace.northPole : SpaceForm.SphereSpace 2 1) (Real.arctan r) ↔
      x ∈ diskE r := by
  rw [Metric.mem_ball, dist_comm, dist_northPole_sphericalMap, Real.arctan_strictMono.lt_iff_lt,
    mem_diskE_iff]

/-- Radius bound `0 < arctan r ≤ π / 4` when `0 < r ≤ 1`. -/
theorem arctan_le_pi_div_four {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < Real.arctan r ∧ Real.arctan r ≤ Real.pi / 4 :=
  ⟨Real.arctan_pos.mpr hr0, (Real.arctan_mono hr1).trans_eq Real.arctan_one⟩

/-- Closed-form expression for `funkFinsler 1 r x ξ` on `diskE r`. -/
theorem funkFinsler_one_eq {r : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (ξ : EuclideanSpace ℝ (Fin 2)) : funkFinsler 1 r x ξ =
      Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖ξ‖ ^ 2 + ⟪x, ξ⟫ ^ 2) / (r ^ 2 - ‖x‖ ^ 2) +
        (1 + r ^ 2) * ⟪x, ξ⟫ / ((r ^ 2 - ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2)) := by
  rw [funkFinsler_eq hx ξ, alphaNorm_eq hx ξ, betaForm_eq]; ring_nf

/-- Remark 3.2(ii): for `0 < r < 1`, `diskE r` corresponds via `sphericalMap` to the spherical
geodesic disc of radius `arctan r < π / 4`, carrying `funkFinsler 1 r`. -/
theorem remark3_2_spherical {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.arctan r < Real.pi / 4 ∧ IsAdmissibleRadius 1 r ∧
      (∀ x, sphericalMap x ∈ Metric.ball
        (SpaceForm.SphereSpace.northPole : SpaceForm.SphereSpace 2 1) (Real.arctan r) ↔
        x ∈ diskE r) ∧
      ∀ x ∈ diskE r, ∀ ξ, funkFinsler 1 r x ξ = alphaNorm r x ξ + betaForm 1 r x ξ :=
  ⟨(Real.arctan_strictMono hr1).trans_eq Real.arctan_one,
    isAdmissibleRadius_iff.mpr ⟨Or.inr (Or.inr rfl), hr0, fun _ ↦ hr1.le⟩,
    mem_sphere_ball_iff_mem_diskE r, fun _ hx _ ↦ funkFinsler_eq hx _⟩

private lemma hasFDerivAt_sphericalMap_val (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ((sphericalMap z).val : EuclideanSpace ℝ (Fin 3)))
      (ContinuousLinearMap.smulRight
        ((-(Real.sqrt (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2))⁻¹) • innerSL ℝ x)
        (SpaceForm.sphereEquatorialLift x + EuclideanSpace.single (Fin.last 2) 1) +
        (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • liftCLM) x := by
  have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hw : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hs
  have hnorm_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖z‖ ^ 2) = fun z ↦ 1 + ⟪z, z⟫ from
      funext fun z ↦ by rw [real_inner_self_eq_norm_sq]]
    refine ((hasFDerivAt_const (1 : ℝ) x).add
      ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x))).congr_fderiv (ContinuousLinearMap.ext
        fun v ↦ by simp only [zero_add, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
          innerSL_apply_apply ℝ, smul_eq_mul, real_inner_comm v x, id_eq]; ring)
  have hinv_sqrt : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t)⁻¹)
      (-(2 * Real.sqrt (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2))⁻¹) (1 + ‖x‖ ^ 2) := by
    refine ((Real.hasDerivAt_sqrt hs.ne').inv hw.ne').congr_deriv ?_
    rw [show -(1 / (2 * Real.sqrt (1 + ‖x‖ ^ 2))) / Real.sqrt (1 + ‖x‖ ^ 2) ^ 2 =
      -(2 * Real.sqrt (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2))⁻¹ by
      rw [Real.sq_sqrt hs.le]; field_simp [hw.ne', hs.ne']]
  have hc : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹)
      ((-(Real.sqrt (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2))⁻¹) • innerSL ℝ x) x := by
    refine (hinv_sqrt.comp_hasFDerivAt x hnorm_sq).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply ℝ, smul_eq_mul]; field_simp [hw.ne', hs.ne']
  have hL : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      SpaceForm.sphereEquatorialLift z + EuclideanSpace.single (Fin.last 2) (1 : ℝ)) liftCLM x :=
    (liftCLM.hasFDerivAt.add (hasFDerivAt_const _ x)).congr_fderiv (by simp)
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((sphericalMap z).val : EuclideanSpace ℝ (Fin 3))) =
      fun z ↦ (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • (SpaceForm.sphereEquatorialLift z +
        EuclideanSpace.single (Fin.last 2) (1 : ℝ)) from funext sphericalMap_val_eq]
  exact (hc.smul hL).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; abel)

/-- **Pullback of the ambient Euclidean metric under `sphericalMap` (`eqn2.5.11811`)**:
`φ* ‖·‖ = constCurvNorm 1`. -/
theorem pullback_euclidean_sphericalMap (x ξ : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.pullback (fun z ↦ ((sphericalMap z).val : EuclideanSpace ℝ (Fin 3)))
      (fun _ v ↦ ‖v‖) x ξ = constCurvNorm 1 x ξ := by
  have hs : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hw : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr hs
  rw [FinslerGeometry.pullback_apply, (hasFDerivAt_sphericalMap_val x).fderiv,
    constCurvNorm_eq (by positivity : 0 < 1 + (1 : ℝ) * ‖x‖ ^ 2)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply ℝ,
    liftCLM_apply, one_mul]
  set w := Real.sqrt (1 + ‖x‖ ^ 2)
  set L := SpaceForm.sphereEquatorialLift x + EuclideanSpace.single (Fin.last 2) (1 : ℝ)
  have hL_inner : ⟪L, SpaceForm.sphereEquatorialLift ξ⟫ = ⟪x, ξ⟫ := by
    dsimp only [L]; rw [inner_add_left, SpaceForm.inner_sphereEquatorialLift,
      inner_northPole_lift_fin2, add_zero]
  have hquad : ‖(-(w * (1 + ‖x‖ ^ 2))⁻¹ * ⟪x, ξ⟫) • L +
      w⁻¹ • SpaceForm.sphereEquatorialLift ξ‖ ^ 2 =
      ((1 + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2) / (1 + ‖x‖ ^ 2) ^ 2 := by
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left,
      real_inner_smul_right, mul_pow, sq_abs, hL_inner, SpaceForm.norm_sphereEquatorialLift]
    dsimp only [L, w]; rw [norm_sq_lift_add_northPole]
    field_simp [hw.ne', hs.ne']; rw [Real.sq_sqrt hs.le]; ring
  have hnn : 0 ≤ (1 + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2 := by
    have hcs : ⟪x, ξ⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2
    nlinarith [sq_nonneg ‖ξ‖]
  rw [← Real.sqrt_sq (norm_nonneg _), smul_eq_mul, hquad, Real.sqrt_div hnn, Real.sqrt_sq hs.le]

/-- Spherical arc-length integrand along a Euclidean line `x + t • ξ` (`‖ξ‖ = 1`)
(`main.tex:695`). -/
theorem spherical_arc_integrand {x ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    let k := Real.sqrt (1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2)
    FinslerGeometry.pullback (fun z ↦ ((sphericalMap z).val : EuclideanSpace ℝ (Fin 3)))
      (fun _ v ↦ ‖v‖) (x + t • ξ) ξ = k / (k ^ 2 + (t + ⟪x, ξ⟫) ^ 2) ∧
      constCurvNorm 1 (x + t • ξ) ξ = k / (k ^ 2 + (t + ⟪x, ξ⟫) ^ 2) := by
  intro k; have hk_sq : k ^ 2 = 1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2 :=
    Real.sq_sqrt (one_add_norm_sq_sub_inner_sq_pos hξ).le
  have hconst : constCurvNorm 1 (x + t • ξ) ξ = k / (k ^ 2 + (t + ⟪x, ξ⟫) ^ 2) := by
    rw [constCurvNorm_eq (by positivity : 0 < 1 + (1 : ℝ) * ‖x + t • ξ‖ ^ 2), one_mul, one_mul,
      norm_add_smul_sq, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ,
      show (1 + (‖x‖ ^ 2 + 2 * t * ⟪x, ξ⟫ + t ^ 2 * 1 ^ 2)) * 1 ^ 2 - (⟪x, ξ⟫ + t * 1 ^ 2) ^ 2 =
        1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2 by ring,
      show 1 + (‖x‖ ^ 2 + 2 * t * ⟪x, ξ⟫ + t ^ 2 * 1 ^ 2) = k ^ 2 + (t + ⟪x, ξ⟫) ^ 2 by
        rw [hk_sq]; ring]
  exact ⟨(pullback_euclidean_sphericalMap (x + t • ξ) ξ).trans hconst, hconst⟩

/-- Exact arc-length integral of `constCurvNorm 1` along `t ↦ x + t • ξ` (`main.tex:699-702`). -/
theorem spherical_line_integral {x ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t₁ t₂ : ℝ) :
    let k := Real.sqrt (1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2)
    ∫ t in t₁..t₂, constCurvNorm 1 (x + t • ξ) ξ =
      Real.arctan ((t₂ + ⟪x, ξ⟫) / k) - Real.arctan ((t₁ + ⟪x, ξ⟫) / k) := by
  intro k; have hk_pos : 0 < k := Real.sqrt_pos.mpr (one_add_norm_sq_sub_inner_sq_pos hξ)
  have hderiv : ∀ t ∈ uIcc t₁ t₂, HasDerivAt (fun s ↦ Real.arctan ((s + ⟪x, ξ⟫) / k))
      (constCurvNorm 1 (x + t • ξ) ξ) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s + ⟪x, ξ⟫) / k) (1 / k) t := by
      simpa using ((hasDerivAt_id t).add (hasDerivAt_const t ⟪x, ξ⟫)).div_const k
    refine hlin.arctan.congr_deriv ?_; have hk_ne : k ≠ 0 := hk_pos.ne'
    rw [(spherical_arc_integrand hξ t).2]
    exact ((fun (a : ℝ) (ha : a ≠ 0) ↦ (by
      have hden : (a ^ 2 + (t + ⟪x, ξ⟫) ^ 2) ≠ 0 :=
        (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr ha) (sq_nonneg _)).ne'
      field_simp [ha, hden] : 1 / (1 + ((t + ⟪x, ξ⟫) / a) ^ 2) * (1 / a) =
        a / (a ^ 2 + (t + ⟪x, ξ⟫) ^ 2))) k hk_ne)
  have hint : IntervalIntegrable (fun t ↦ constCurvNorm 1 (x + t • ξ) ξ) volume t₁ t₂ :=
    (Continuous.continuousOn (by
      rw [show (fun t ↦ constCurvNorm 1 (x + t • ξ) ξ) =
        fun t ↦ k / (k ^ 2 + (t + ⟪x, ξ⟫) ^ 2) from funext fun t ↦ (spherical_arc_integrand hξ t).2]
      fun_prop (disch := intro t; positivity))).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma sphericalMap_inner_line {x ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t₁ t₂ : ℝ) :
    let k := Real.sqrt (1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2)
    ⟪((sphericalMap (x + t₁ • ξ)).val : EuclideanSpace ℝ (Fin 3)),
      ((sphericalMap (x + t₂ • ξ)).val : EuclideanSpace ℝ (Fin 3))⟫ =
      (k ^ 2 + (t₁ + ⟪x, ξ⟫) * (t₂ + ⟪x, ξ⟫)) /
        (Real.sqrt (1 + ‖x + t₁ • ξ‖ ^ 2) * Real.sqrt (1 + ‖x + t₂ • ξ‖ ^ 2)) := by
  intro k; have hk_sq : k ^ 2 = 1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2 :=
    Real.sq_sqrt (one_add_norm_sq_sub_inner_sq_pos hξ).le
  simp only [sphericalMap_val_eq, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, SpaceForm.inner_sphereEquatorialLift, inner_lift_northPole_fin2,
    inner_northPole_lift_fin2, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow,
    add_zero, zero_add, hξ, real_inner_comm ξ x, hk_sq]; ring

/-- Spherical geodesic distance along `t ↦ x + t • ξ` (`‖ξ‖ = 1`, `t₁ ≤ t₂`) equals the arc-length
integral difference of arctangents, and matches `main.tex:702` when `1 + ⟨p, q⟩ > 0`. -/
theorem spherical_dist_line {x ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : let k := Real.sqrt (1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2)
    dist (sphericalMap (x + t₁ • ξ)) (sphericalMap (x + t₂ • ξ)) =
      Real.arctan ((t₂ + ⟪x, ξ⟫) / k) - Real.arctan ((t₁ + ⟪x, ξ⟫) / k) ∧
      (0 < k ^ 2 + (t₁ + ⟪x, ξ⟫) * (t₂ + ⟪x, ξ⟫) →
        dist (sphericalMap (x + t₁ • ξ)) (sphericalMap (x + t₂ • ξ)) =
          Real.arctan (((t₂ - t₁) * k) / (k ^ 2 + (t₁ + ⟪x, ξ⟫) * (t₂ + ⟪x, ξ⟫)))) := by
  intro k; have hk_pos : 0 < k := Real.sqrt_pos.mpr (one_add_norm_sq_sub_inner_sq_pos hξ)
  have hk_sq : k ^ 2 = 1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2 :=
    Real.sq_sqrt (one_add_norm_sq_sub_inner_sq_pos hξ).le
  set θ₁ := Real.arctan ((t₁ + ⟪x, ξ⟫) / k); set θ₂ := Real.arctan ((t₂ + ⟪x, ξ⟫) / k)
  have hsqrt_t : ∀ t : ℝ, Real.sqrt (1 + ((t + ⟪x, ξ⟫) / k) ^ 2) =
      Real.sqrt (1 + ‖x + t • ξ‖ ^ 2) / k := fun t ↦ by
    rw [← Real.sqrt_div (by positivity)]; congr 1
    rw [div_pow, one_add_div (sq_pos_of_pos hk_pos).ne', norm_add_smul_sq, hξ, one_pow, mul_one,
      hk_sq]
    congr 1; ring
  have hcos_θ : ∀ t : ℝ, Real.cos (Real.arctan ((t + ⟪x, ξ⟫) / k)) =
      k / Real.sqrt (1 + ‖x + t • ξ‖ ^ 2) := fun t ↦ by
    rw [Real.cos_arctan, hsqrt_t t, one_div, inv_div]
  have hsin_θ : ∀ t : ℝ, Real.sin (Real.arctan ((t + ⟪x, ξ⟫) / k)) =
      (t + ⟪x, ξ⟫) / Real.sqrt (1 + ‖x + t • ξ‖ ^ 2) := fun t ↦ by
    rw [Real.sin_arctan, hsqrt_t t]
    field_simp [hk_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + ‖x + t • ξ‖ ^ 2)).ne']
  have hcos_sub : Real.cos (θ₂ - θ₁) =
      ⟪((sphericalMap (x + t₁ • ξ)).val : EuclideanSpace ℝ (Fin 3)),
        ((sphericalMap (x + t₂ • ξ)).val : EuclideanSpace ℝ (Fin 3))⟫ := by
    rw [Real.cos_sub, hcos_θ t₂, hcos_θ t₁, hsin_θ t₂, hsin_θ t₁, sphericalMap_inner_line hξ t₁ t₂]
    ring
  have hdist : dist (sphericalMap (x + t₁ • ξ)) (sphericalMap (x + t₂ • ξ)) = θ₂ - θ₁ := by
    rw [SpaceForm.SphereSpace.dist_eq_of_pos one_pos, Real.sqrt_one, div_one, ← hcos_sub,
      Real.arccos_cos (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith)
        hk_pos.le))) (by linarith [Real.arctan_lt_pi_div_two ((t₂ + ⟪x, ξ⟫) / k),
        Real.neg_pi_div_two_lt_arctan ((t₁ + ⟪x, ξ⟫) / k)])]
  refine ⟨hdist, fun hpos ↦ ?_⟩
  have huv : 0 < 1 + ((t₂ + ⟪x, ξ⟫) / k) * ((t₁ + ⟪x, ξ⟫) / k) := by
    rw [show 1 + ((t₂ + ⟪x, ξ⟫) / k) * ((t₁ + ⟪x, ξ⟫) / k) =
        (k ^ 2 + (t₁ + ⟪x, ξ⟫) * (t₂ + ⟪x, ξ⟫)) / k ^ 2 by field_simp [hk_pos.ne']]
    exact div_pos hpos (sq_pos_of_pos hk_pos)
  rw [hdist, arctan_sub_arctan_of_pos huv]; congr 1
  field_simp [hk_pos.ne', hpos.ne', huv.ne']; ring

private lemma dist_sphericalMap_lt_pi_div_two {r : ℝ} (hr1 : r ≤ 1)
    {z a : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ diskE r) (ha : ‖a‖ = r) :
    0 < 1 + ⟪z, a⟫ ∧ dist (sphericalMap z) (sphericalMap a) < Real.pi / 2 := by
  have hz_lt : ‖z‖ < r := mem_diskE_iff.mp hz
  have hza_lt : |⟪z, a⟫| < 1 :=
    (abs_real_inner_le_norm z a).trans_lt (by nlinarith [norm_nonneg z, ha])
  have h1 : 0 < 1 + ⟪z, a⟫ := by linarith [(abs_lt.mp hza_lt).1]
  have hcos : 0 < Real.cos (dist (sphericalMap z) (sphericalMap a)) := by
    rw [show dist (sphericalMap z) (sphericalMap a) =
        Real.sqrt 1 * dist (sphericalMap z) (sphericalMap a) by simp,
      SpaceForm.SphereSpace.cos_sqrt_mul_dist one_pos, sphericalMap_val_eq, sphericalMap_val_eq,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, SpaceForm.inner_sphereEquatorialLift, inner_lift_northPole_fin2,
      inner_northPole_lift_fin2, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow]
    have h1' : 0 < ⟪z, a⟫ + 1 := by linarith
    simpa only [add_zero, zero_add] using mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
      (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) h1')
  refine ⟨h1, by_contra fun hge ↦ ?_⟩; push Not at hge
  have hle := SpaceForm.SphereSpace.dist_le_pi_div_sqrt (c := 1) one_pos
    (sphericalMap z) (sphericalMap a)
  rw [Real.sqrt_one, div_one] at hle
  linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (hle.trans (by linarith [Real.pi_pos]))]

private lemma exit_ray_geometry {r : ℝ} (hr1 : r ≤ 1) {x y a : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hy : y ∈ diskE r) (hray : a ∈ Convex.euclideanRay x y) (ha : ‖a‖ = r) :
    let ξ := ‖y - x‖⁻¹ • (y - x); let k := Real.sqrt (1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2)
    let A := ‖a - x‖ + ⟪x, ξ⟫
    a = Convex.boundaryExitPt (diskE r) x y ∧ x ≠ y ∧ ‖ξ‖ = 1 ∧ 0 < ‖y - x‖ ∧
      x + ‖y - x‖ • ξ = y ∧ x + ‖a - x‖ • ξ = a ∧ ‖a - x‖ - ‖y - x‖ = ‖a - y‖ ∧
      ‖y - x‖ ≤ ‖a - x‖ ∧ 0 < 1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2 ∧ k ^ 2 = 1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2 ∧
      0 < ‖x - a‖ ∧ 0 < ‖y - a‖ ∧ 0 < 1 + ‖x‖ ^ 2 + ‖a - x‖ * ⟪x, ξ⟫ ∧
      0 < k ^ 2 + A ^ 2 - A * ‖a - y‖ := by
  intro ξ k A; obtain ⟨rfl, hxy⟩ := eq_boundaryExitPt_diskE_of_mem_euclideanRay hx hy hray ha
  set b := Convex.boundaryExitPt (diskE r) x y
  set t := (Convex.radialExtent (diskE r) x (y - x)).toReal
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hξ : ‖ξ‖ = 1 := by
    dsimp only [ξ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyx_pos.le), inv_mul_cancel₀ hyx_pos.ne']
  have ht1 := Convex.one_lt_toReal_radialExtent_sub (isOpen_diskE r) (convex_diskE r) hx hy
    (not_euclideanRay_subset_diskE hx hxy)
  have hbx_norm : ‖b - x‖ = t * ‖y - x‖ := by
    rw [norm_sub_rev]; exact Convex.norm_sub_boundaryExitPt_left (diskE r) x y
  have hby_norm : ‖b - y‖ = (t - 1) * ‖y - x‖ := by
    rw [norm_sub_rev]; exact Convex.norm_sub_boundaryExitPt_right (isOpen_diskE r) (convex_diskE r)
      hx hy (not_euclideanRay_subset_diskE hx hxy)
  have hdiff : ‖b - x‖ - ‖y - x‖ = ‖b - y‖ := by rw [hbx_norm, hby_norm]; ring
  have hy_pt : x + ‖y - x‖ • ξ = y := by
    dsimp only [ξ]; rw [smul_smul, mul_inv_cancel₀ hyx_pos.ne', one_smul]; abel
  have hb_pt : x + ‖b - x‖ • ξ = b := by
    dsimp only [ξ]; conv_rhs => rw [show b = x + t • (y - x) from Convex.boundaryExitPt_def ..]
    rw [hbx_norm, smul_smul]; congr 1; field_simp [hyx_pos.ne']
  have hk_pos := one_add_norm_sq_sub_inner_sq_pos (x := x) hξ
  have hk_sq : k ^ 2 = 1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2 := Real.sq_sqrt hk_pos.le
  have hdx : 0 < 1 + ‖x‖ ^ 2 + ‖b - x‖ * ⟪x, ξ⟫ := by
    have h1 := (dist_sphericalMap_lt_pi_div_two hr1 hx ha).1
    have heq : 1 + ⟪x, b⟫ = 1 + ‖x‖ ^ 2 + ‖b - x‖ * ⟪x, ξ⟫ := by
      conv_lhs => rw [← hb_pt, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    linarith
  have hdy : 0 < k ^ 2 + A ^ 2 - A * ‖b - y‖ := by
    have h1 := (dist_sphericalMap_lt_pi_div_two hr1 hy ha).1
    have heq : 1 + ⟪y, b⟫ = k ^ 2 + A ^ 2 - A * ‖b - y‖ := by
      conv_lhs =>
        rw [← hy_pt, ← hb_pt]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hξ, one_pow]
      rw [hk_sq, ← hdiff]; dsimp only [A, b]; simp_rw [real_inner_comm ξ x]; ring
    linarith
  exact ⟨rfl, hxy, hξ, hyx_pos, hy_pt, hb_pt, hdiff,
    by rw [hbx_norm]; exact le_mul_of_one_le_left hyx_pos.le ht1.le, hk_pos, hk_sq,
    Convex.norm_sub_boundaryExitPt_left_pos (isOpen_diskE r) (convex_diskE r) hx hy
      (not_euclideanRay_subset_diskE hx hxy),
    Convex.norm_sub_boundaryExitPt_right_pos (isOpen_diskE r) (convex_diskE r) hx hy
      (not_euclideanRay_subset_diskE hx hxy), hdx, hdy⟩

/-- Appendix §6 tangent identities (`main.tex:707, 711`) for `0 < r ≤ 1`. -/
theorem tan_spherical_dist_exit {r : ℝ} (hr1 : r ≤ 1) {x y a : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hy : y ∈ diskE r) (hray : a ∈ Convex.euclideanRay x y) (ha : ‖a‖ = r) :
    let ξ := ‖y - x‖⁻¹ • (y - x); let k := Real.sqrt (1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2)
    let A := ‖a - x‖ + ⟪x, ξ⟫
    Real.tan (dist (sphericalMap x) (sphericalMap a)) =
        k * ‖a - x‖ / (1 + ‖x‖ ^ 2 + ‖a - x‖ * ⟪x, ξ⟫) ∧
      Real.tan (dist (sphericalMap y) (sphericalMap a)) =
        k * ‖a - y‖ / (k ^ 2 + A ^ 2 - A * ‖a - y‖) := by
  intro ξ k A; obtain ⟨rfl, _, hξ, _, hy_pt, ha_pt, hdiff, ht_ya, _, hk_sq, _, _, hdx, hdy⟩ :=
    exit_ray_geometry hr1 hx hy hray ha
  set b := Convex.boundaryExitPt (diskE r) x y
  have hden_x : k ^ 2 + (0 + ⟪x, ξ⟫) * (‖b - x‖ + ⟪x, ξ⟫) = 1 + ‖x‖ ^ 2 + ‖b - x‖ * ⟪x, ξ⟫ := by
    rw [hk_sq]; ring
  have hden_y : k ^ 2 + (‖y - x‖ + ⟪x, ξ⟫) * (‖b - x‖ + ⟪x, ξ⟫) = k ^ 2 + A ^ 2 - A * ‖b - y‖ := by
    dsimp only [A]; rw [← hdiff]; ring
  have hd_x := (spherical_dist_line (x := x) hξ (norm_nonneg (b - x))).2 (by rw [hden_x]; exact hdx)
  have hd_y := (spherical_dist_line (x := x) hξ ht_ya).2 (by rw [hden_y]; exact hdy)
  simp only [zero_smul, add_zero] at hd_x
  rw [ha_pt, sub_zero, hden_x] at hd_x; rw [hy_pt, ha_pt, hden_y, hdiff] at hd_y
  exact ⟨by rw [hd_x, Real.tan_arctan, mul_comm], by rw [hd_y, Real.tan_arctan, mul_comm]⟩

private lemma sin_of_tan_eq {θ T : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    (hT : Real.tan θ = T) : Real.sin θ = T / Real.sqrt (1 + T ^ 2) := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  have h1T : 1 + T ^ 2 = (Real.cos θ ^ 2)⁻¹ := by
    rw [← hT, Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'),
      Real.cos_sq_add_sin_sq, one_div]
  rw [h1T, Real.sqrt_inv, Real.sqrt_sq hcos_pos.le, div_inv_eq_mul, ← hT, Real.tan_eq_sin_div_cos,
    div_mul_cancel₀ _ hcos_pos.ne']

/-- Appendix §6 sine identities (`eqn xa`, `eqn ya` in `main.tex:720-725`) for `0 < r ≤ 1`. -/
theorem sin_spherical_dist_exit {r : ℝ} (hr1 : r ≤ 1) {x y a : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hy : y ∈ diskE r) (hray : a ∈ Convex.euclideanRay x y) (ha : ‖a‖ = r) :
    let ξ := ‖y - x‖⁻¹ • (y - x); let k := Real.sqrt (1 + ‖x‖ ^ 2 - ⟪x, ξ⟫ ^ 2)
    let A := ‖a - x‖ + ⟪x, ξ⟫
    let lam := ‖a - x‖ ^ 2 + 1 + ‖x‖ ^ 2 + 2 * ‖a - x‖ * ⟪x, ξ⟫
    Real.sin (dist (sphericalMap x) (sphericalMap a)) =
        k * ‖a - x‖ / Real.sqrt (k ^ 2 * ‖a - x‖ ^ 2 + (1 + ‖x‖ ^ 2 + ‖a - x‖ * ⟪x, ξ⟫) ^ 2) ∧
      Real.sin (dist (sphericalMap x) (sphericalMap a)) =
        k * ‖a - x‖ / (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt lam) ∧
      Real.sin (dist (sphericalMap y) (sphericalMap a)) =
        k * ‖a - y‖ / Real.sqrt (k ^ 2 * ‖a - y‖ ^ 2 + (k ^ 2 + A ^ 2 - A * ‖a - y‖) ^ 2) ∧
      Real.sin (dist (sphericalMap y) (sphericalMap a)) =
        k * ‖a - y‖ / (Real.sqrt (1 + ‖y‖ ^ 2) * Real.sqrt lam) := by
  intro ξ k A lam; obtain ⟨htan_x, htan_y⟩ := tan_spherical_dist_exit hr1 hx hy hray ha
  obtain ⟨rfl, _, hξ, _, hy_pt, _, hdiff, _, _, hk_sq, _, _, hdx, hdy⟩ :=
    exit_ray_geometry hr1 hx hy hray ha
  set b := Convex.boundaryExitPt (diskE r) x y
  have hsin_x := sin_of_tan_eq dist_nonneg (dist_sphericalMap_lt_pi_div_two hr1 hx ha).2 htan_x
  have hsin_y := sin_of_tan_eq dist_nonneg (dist_sphericalMap_lt_pi_div_two hr1 hy ha).2 htan_y
  rw [sqrt_one_add_div_sq hdx, div_div_div_cancel_right₀ hdx.ne', mul_pow] at hsin_x
  rw [sqrt_one_add_div_sq hdy, div_div_div_cancel_right₀ hdy.ne', mul_pow] at hsin_y
  have hid_x : k ^ 2 * ‖b - x‖ ^ 2 + (1 + ‖x‖ ^ 2 + ‖b - x‖ * ⟪x, ξ⟫) ^ 2 =
      (1 + ‖x‖ ^ 2) * lam := by rw [hk_sq]; dsimp only [lam]; ring
  have hid_y : k ^ 2 * ‖b - y‖ ^ 2 + (k ^ 2 + A ^ 2 - A * ‖b - y‖) ^ 2 =
      (1 + ‖y‖ ^ 2) * lam := by
    have hy_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ‖y - x‖ * ⟪x, ξ⟫ + ‖y - x‖ ^ 2 := by
      conv_lhs => rw [← hy_pt, norm_add_smul_sq, hξ, one_pow, mul_one]
    rw [hy_sq, hk_sq]; dsimp only [A, lam]; rw [← hdiff]; ring
  exact ⟨hsin_x, by rw [hsin_x, hid_x, Real.sqrt_mul (by positivity)],
    hsin_y, by rw [hsin_y, hid_y, Real.sqrt_mul (by positivity)]⟩

/-- **Papadopoulos–Yamada spherical Funk distance formula (`main.tex:317, 730`)**: for
`0 < r ≤ 1`, `x, y ∈ diskE r`, and `a` on `Convex.euclideanRay x y` with `‖a‖ = r`,
`log (sin d_s(x, a) / sin d_s(y, a)) =
log (‖x - a‖ / ‖y - a‖) + (1/2) log ((1 + ‖y‖²) / (1 + ‖x‖²))`. -/
theorem spherical_funk_dist_eq {r : ℝ} (hr1 : r ≤ 1) {x y a : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hy : y ∈ diskE r) (hray : a ∈ Convex.euclideanRay x y) (ha : ‖a‖ = r) :
    Real.log (Real.sin (dist (sphericalMap x) (sphericalMap a)) /
        Real.sin (dist (sphericalMap y) (sphericalMap a))) =
      Real.log (‖x - a‖ / ‖y - a‖) + (1 / 2 : ℝ) * Real.log ((1 + ‖y‖ ^ 2) / (1 + ‖x‖ ^ 2)) := by
  obtain ⟨_, hsx, _, hsy⟩ := sin_spherical_dist_exit hr1 hx hy hray ha
  obtain ⟨rfl, _, hξ, _, _, ha_pt, _, _, hk_pos, _, hax_pos, hay_pos, _, _⟩ :=
    exit_ray_geometry hr1 hx hy hray ha
  set b := Convex.boundaryExitPt (diskE r) x y; set ξ := ‖y - x‖⁻¹ • (y - x)
  set lam := ‖b - x‖ ^ 2 + 1 + ‖x‖ ^ 2 + 2 * ‖b - x‖ * ⟪x, ξ⟫
  have hlam_pos : 0 < lam := by
    have heq : lam = 1 + ‖b‖ ^ 2 := by
      conv_rhs => rw [← ha_pt, norm_add_smul_sq, hξ, one_pow, mul_one]
      dsimp only [lam, ξ]; ring
    rw [heq]; positivity
  have h1x : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h1y : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hratio : Real.sin (dist (sphericalMap x) (sphericalMap b)) /
      Real.sin (dist (sphericalMap y) (sphericalMap b)) =
      (‖x - b‖ / ‖y - b‖) * Real.sqrt ((1 + ‖y‖ ^ 2) / (1 + ‖x‖ ^ 2)) := by
    rw [hsx, hsy, norm_sub_rev b x, norm_sub_rev b y, Real.sqrt_div h1y.le]
    field_simp [(Real.sqrt_pos.mpr hk_pos).ne', (Real.sqrt_pos.mpr hlam_pos).ne',
      (Real.sqrt_pos.mpr h1x).ne', (Real.sqrt_pos.mpr h1y).ne', hay_pos.ne']
  rw [hratio, Real.log_mul (div_pos hax_pos hay_pos).ne' (Real.sqrt_pos.mpr (div_pos h1y h1x)).ne',
    Real.log_sqrt (div_nonneg h1y.le h1x.le)]; ring

/-! ### 4. Unified Busemann–Mayer Directional Derivative, Theorem 3.1, and Theorem 1.1 -/

/-- Unified Papadopoulos–Yamada–Funk distance (`ε ∈ {-1, 0, 1}`) on `diskE r`:
`log (‖x - a‖ / ‖y - a‖) + (1/2) log ((1 + ε ‖y‖²) / (1 + ε ‖x‖²))` for `x ≠ y`, `0` at `x = y`. -/
noncomputable def papadopoulosYamadaFunkDist (ε r : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = y then 0 else
    Real.log (‖x - Convex.boundaryExitPt (diskE r) x y‖ /
      ‖y - Convex.boundaryExitPt (diskE r) x y‖) +
      (1 / 2 : ℝ) * Real.log ((1 + ε * ‖y‖ ^ 2) / (1 + ε * ‖x‖ ^ 2))

/-- Definitional formula for `papadopoulosYamadaFunkDist`. -/
theorem papadopoulosYamadaFunkDist_def (ε r : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    papadopoulosYamadaFunkDist ε r x y = if x = y then 0 else Real.log (‖x -
      Convex.boundaryExitPt (diskE r) x y‖ / ‖y - Convex.boundaryExitPt (diskE r) x y‖) +
      (1 / 2 : ℝ) * Real.log ((1 + ε * ‖y‖ ^ 2) / (1 + ε * ‖x‖ ^ 2)) := by rfl

/-- Evaluation formula for `papadopoulosYamadaFunkDist`. -/
@[simp, grind =] theorem papadopoulosYamadaFunkDist_apply (ε r : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : papadopoulosYamadaFunkDist ε r x y = if x = y then 0 else
      Real.log (‖x - Convex.boundaryExitPt (diskE r) x y‖ /
        ‖y - Convex.boundaryExitPt (diskE r) x y‖) +
        (1 / 2 : ℝ) * Real.log ((1 + ε * ‖y‖ ^ 2) / (1 + ε * ‖x‖ ^ 2)) := by rfl

/-- Diagonal vanishing of `papadopoulosYamadaFunkDist`. -/
theorem papadopoulosYamadaFunkDist_self (ε r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    papadopoulosYamadaFunkDist ε r x x = 0 := by simp

/-- Off-diagonal formula for `papadopoulosYamadaFunkDist`. -/
theorem papadopoulosYamadaFunkDist_of_ne {ε r : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) : papadopoulosYamadaFunkDist ε r x y = Real.log (‖x -
      Convex.boundaryExitPt (diskE r) x y‖ / ‖y - Convex.boundaryExitPt (diskE r) x y‖) +
      (1 / 2 : ℝ) * Real.log ((1 + ε * ‖y‖ ^ 2) / (1 + ε * ‖x‖ ^ 2)) := by simp [hxy]

/-- At `ε = 0`, `papadopoulosYamadaFunkDist 0 r` equals `Metric.funkDist (diskE r)` on `diskE r`. -/
theorem papadopoulosYamadaFunkDist_zero_eq_funkDist {r : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) : papadopoulosYamadaFunkDist 0 r x y = Metric.funkDist (diskE r) x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [papadopoulosYamadaFunkDist_of_ne hxy, funkDist_diskE_eq hx hxy]; simp

/-- At `ε = -1` (`0 < r < 1`), `papadopoulosYamadaFunkDist (-1) r` equals the hyperbolic
Papadopoulos–Yamada `sinh` log-ratio. -/
theorem papadopoulosYamadaFunkDist_neg_one_eq_sinh_log {r : ℝ} (hr1 : r < 1)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hy : y ∈ diskE r) (hxy : x ≠ y)
    {wx wy wa : TauCeti.KleinBall (EuclideanSpace ℝ (Fin 2))} (hwx : wx.toBall.1 = x)
    (hwy : wy.toBall.1 = y) (hwa : wa.toBall.1 = Convex.boundaryExitPt (diskE r) x y) :
    papadopoulosYamadaFunkDist (-1) r x y =
      Real.log (Real.sinh (dist wx wa) / Real.sinh (dist wy wa)) := by
  have hr : 0 < r := (norm_nonneg x).trans_lt (mem_diskE_iff.mp hx)
  rw [papadopoulosYamadaFunkDist_of_ne hxy, hyperbolic_funk_ratio_eq hr1 hx hy
    (Convex.boundaryExitPt_mem_euclideanRay (diskE r) x y) (norm_boundaryExitPt_diskE hr hx hxy)
    hwx hwy hwa]; ring_nf

/-- At `ε = 1` (`0 < r ≤ 1`), `papadopoulosYamadaFunkDist 1 r` equals the spherical
Papadopoulos–Yamada `sin` log-ratio. -/
theorem papadopoulosYamadaFunkDist_one_eq_sin_log {r : ℝ} (hr1 : r ≤ 1)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hy : y ∈ diskE r) (hxy : x ≠ y) :
    papadopoulosYamadaFunkDist 1 r x y = Real.log (Real.sin (dist (sphericalMap x)
        (sphericalMap (Convex.boundaryExitPt (diskE r) x y))) /
      Real.sin (dist (sphericalMap y) (sphericalMap (Convex.boundaryExitPt (diskE r) x y)))) := by
  have hr : 0 < r := (norm_nonneg x).trans_lt (mem_diskE_iff.mp hx)
  rw [papadopoulosYamadaFunkDist_of_ne hxy, spherical_funk_dist_eq hr1 hx hy
    (Convex.boundaryExitPt_mem_euclideanRay (diskE r) x y) (norm_boundaryExitPt_diskE hr hx hxy)]
  ring_nf

private noncomputable def exitRaySlope (r : ℝ) (x w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-⟪x, w⟫ + Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖w‖ ^ 2 + ⟪x, w⟫ ^ 2)) / ‖w‖ ^ 2

private lemma exitRaySlope_pos {r : ℝ} {x w : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hw : w ≠ 0) : 0 < exitRaySlope r x w := by
  have hC := sub_norm_sq_pos hx; have hA : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hsqrt : |⟪x, w⟫| < Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * ‖w‖ ^ 2 + ⟪x, w⟫ ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos hC hA])
  exact div_pos (by linarith [(abs_lt.mp hsqrt).2]) hA

private lemma inv_exitRaySlope_eq {r : ℝ} {x w : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskE r) (hw : w ≠ 0) :
    (exitRaySlope r x w)⁻¹ = alphaNorm r x w + ⟪x, w⟫ / (r ^ 2 - ‖x‖ ^ 2) := by
  have hC := sub_norm_sq_pos hx; have hA : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  set Δ := (r ^ 2 - ‖x‖ ^ 2) * ‖w‖ ^ 2 + ⟪x, w⟫ ^ 2
  have hΔ : 0 < Δ := add_pos_of_pos_of_nonneg (mul_pos hC hA) (sq_nonneg _)
  have hnum_ne : -⟪x, w⟫ + Real.sqrt Δ ≠ 0 := fun h0 ↦ by
    have hpos := exitRaySlope_pos hx hw
    dsimp only [exitRaySlope] at hpos; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  rw [exitRaySlope, inv_div, alphaNorm_eq hx w, ← add_div]
  refine (div_eq_div_iff hnum_ne hC.ne').mpr ?_
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  linarith [show ‖w‖ ^ 2 * (r ^ 2 - ‖x‖ ^ 2) = Δ - ⟪x, w⟫ ^ 2 by dsimp only [Δ]; ring,
    show (Real.sqrt Δ + ⟪x, w⟫) * (-⟪x, w⟫ + Real.sqrt Δ) = Real.sqrt Δ ^ 2 - ⟪x, w⟫ ^ 2 by ring]

private lemma exitRaySlope_smul {r : ℝ} {x w : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 < t) :
    exitRaySlope r x (t • w) = exitRaySlope r x w / t := by
  dsimp only [exitRaySlope]
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_pow,
    show (r ^ 2 - ‖x‖ ^ 2) * (t ^ 2 * ‖w‖ ^ 2) + t ^ 2 * ⟪x, w⟫ ^ 2 =
      t ^ 2 * ((r ^ 2 - ‖x‖ ^ 2) * ‖w‖ ^ 2 + ⟪x, w⟫ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]; field_simp [ht.ne']

private lemma hasDerivAt_log_eps_factor {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ0 : γ 0 = x) (hγd : HasDerivAt γ ξ 0) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log ((1 + ε * ‖γ t‖ ^ 2) / (1 + ε * ‖x‖ ^ 2)))
      (ε * ⟪x, ξ⟫ / (1 + ε * ‖x‖ ^ 2)) 0 := by
  have h1eps := one_add_eps_norm_sq_pos hεr hx
  have hnorm : HasDerivAt (fun t ↦ ‖γ t‖ ^ 2) (2 * ⟪x, ξ⟫) 0 := by
    rw [show (fun t ↦ ‖γ t‖ ^ 2) = fun t ↦ ⟪γ t, γ t⟫ from
      funext fun t ↦ (real_inner_self_eq_norm_sq _).symm]
    refine (hγd.inner ℝ hγd).congr_deriv ?_; rw [hγ0, real_inner_comm ξ x]; ring
  have hq : HasDerivAt (fun t ↦ (1 + ε * ‖γ t‖ ^ 2) / (1 + ε * ‖x‖ ^ 2))
      (2 * ε * ⟪x, ξ⟫ / (1 + ε * ‖x‖ ^ 2)) 0 := by
    refine (((hasDerivAt_const 0 (1 : ℝ)).add (hnorm.const_mul ε)).div_const _).congr_deriv ?_
    simp; ring
  have hq0 : (1 + ε * ‖γ 0‖ ^ 2) / (1 + ε * ‖x‖ ^ 2) = 1 := by rw [hγ0, div_self h1eps.ne']
  refine ((hq.log (by rw [hq0]; exact one_ne_zero)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [hq0, div_one]; ring

/-- **Unified Busemann–Mayer directional derivative (`main.tex:323-325`)**: along any curve `γ`
with `γ 0 = x` and `HasDerivAt γ ξ 0` (`ξ ≠ 0`), the right-hand derivative of
`t ↦ papadopoulosYamadaFunkDist ε r x (γ t)` at `t = 0` on `Set.Ici 0` equals
`funkFinsler ε r x ξ`. -/
theorem hasDerivWithinAt_papadopoulosYamadaFunkDist {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ0 : γ 0 = x) (hγd : HasDerivAt γ ξ 0) :
    HasDerivWithinAt (fun t ↦ papadopoulosYamadaFunkDist ε r x (γ t))
      (funkFinsler ε r x ξ) (Set.Ici 0) 0 := by
  have hr : 0 < r := (norm_nonneg x).trans_lt (mem_diskE_iff.mp hx)
  have hd_pos := sub_norm_sq_pos hx; have h1eps := one_add_eps_norm_sq_pos hεr hx
  let f₁ : ℝ → ℝ := fun t ↦ if γ t = x then 0 else Real.log
    (‖x - Convex.boundaryExitPt (diskE r) x (γ t)‖ /
      ‖γ t - Convex.boundaryExitPt (diskE r) x (γ t)‖)
  let f₂ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log ((1 + ε * ‖γ t‖ ^ 2) / (1 + ε * ‖x‖ ^ 2))
  have heq : (fun t ↦ papadopoulosYamadaFunkDist ε r x (γ t)) = fun t ↦ f₁ t + f₂ t := by
    ext t; by_cases htx : x = γ t <;> simp [papadopoulosYamadaFunkDist_apply, f₁, f₂, htx, Ne.symm]
  have hf₂_deriv := hasDerivAt_log_eps_factor hεr hx hγ0 hγd
  have hf₁_deriv : HasDerivWithinAt f₁ (alphaNorm r x ξ + ⟪x, ξ⟫ / (r ^ 2 - ‖x‖ ^ 2))
      (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext t; simp [lt_iff_le_and_ne, ne_comm]]
    have hf₁_0 : f₁ 0 = 0 := by simp [f₁, hγ0]
    rw [show slope f₁ 0 = fun t ↦ f₁ t / t from funext fun t ↦ by
      simp [slope, hf₁_0, div_eq_inv_mul]]
    have hmem_disk : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ diskE r :=
      (hγd.continuousAt.eventually ((isOpen_diskE r).mem_nhds (hγ0.symm ▸ hx))).filter_mono
        nhdsWithin_le_nhds
    have hv_tend : Tendsto (slope γ 0) (𝓝[>] 0) (𝓝 ξ) :=
      (hasDerivAt_iff_tendsto_slope.mp hγd).mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
    have hs_cont : ContinuousAt (exitRaySlope r x) ξ :=
      ((continuous_const.inner continuous_id).neg.add ((continuous_const.mul
        (continuous_norm.pow 2)).add ((continuous_const.inner continuous_id).pow 2)).sqrt
        ).continuousAt.div (continuous_norm.pow 2).continuousAt
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
    have hs_tend : Tendsto (fun t ↦ exitRaySlope r x (slope γ 0 t)) (𝓝[>] 0)
        (𝓝 (exitRaySlope r x ξ)) := hs_cont.tendsto.comp hv_tend
    have hs_pos0 := exitRaySlope_pos hx hξ
    have hinv_tend : Tendsto (fun t ↦ (exitRaySlope r x (slope γ 0 t))⁻¹) (𝓝[>] 0)
        (𝓝 (exitRaySlope r x ξ)⁻¹) := hs_tend.inv₀ hs_pos0.ne'
    let u : ℝ → ℝ := fun t ↦ -t / exitRaySlope r x (slope γ 0 t)
    have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      have ht_tend : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝 0) :=
        (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
      simpa [u, div_eq_mul_inv] using ht_tend.mul hinv_tend
    have hlog1 : Tendsto (fun z : ℝ ↦ Real.log (1 + z) / z) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) 1 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).log
          (by norm_num : (1 : ℝ) + 0 ≠ 0)
      have hslope : (fun z : ℝ ↦ Real.log (1 + z) / z) =
          slope (fun z : ℝ ↦ Real.log (1 + z)) 0 := by
        ext z; simp [slope, div_eq_inv_mul]
      exact hslope ▸ hasDerivAt_iff_tendsto_slope.mp hd
    have hu_ev_ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, hs_tend.eventually (lt_mem_nhds hs_pos0)] with t ht hs
      exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hs).ne
    have hprod : Tendsto (fun t ↦ (Real.log (1 + u t) / u t) *
        (exitRaySlope r x (slope γ 0 t))⁻¹) (𝓝[>] 0) (𝓝 (1 * (exitRaySlope r x ξ)⁻¹)) :=
      (hlog1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend
        hu_ev_ne)).mul hinv_tend
    rw [one_mul, inv_exitRaySlope_eq hx hξ] at hprod; refine hprod.congr' ?_
    have h_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < exitRaySlope r x (slope γ 0 t) := by
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < exitRaySlope r x ξ / 2 :=
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (half_pos hs_pos0))
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), exitRaySlope r x ξ / 2 < exitRaySlope r x (slope γ 0 t) :=
        hs_tend.eventually (lt_mem_nhds (half_lt_self hs_pos0))
      filter_upwards [h1, h2] with t ht1 ht2; linarith
    filter_upwards [self_mem_nhdsWithin, hmem_disk, hv_tend.eventually_ne hξ,
      hs_tend.eventually (lt_mem_nhds hs_pos0), h_small] with t ht hγt hvt hst hlt_s
    have hγtx : γ t ≠ x := fun he ↦ hvt (by simp [slope, he, hγ0])
    have hsl : γ t - x = t • slope γ 0 t := by simp [slope, hγ0, smul_smul, ht.ne']
    have htau : (Convex.radialExtent (diskE r) x (γ t - x)).toReal =
        exitRaySlope r x (slope γ 0 t) / t := by
      rw [radialExtent_diskE_sub hr hx hγtx.symm, ENNReal.toReal_ofReal]
      · change exitRaySlope r x (γ t - x) = _; rw [hsl, exitRaySlope_smul ht]
      · exact (exitRaySlope_pos hx (sub_ne_zero.mpr hγtx)).le
    have hsub_ne : exitRaySlope r x (slope γ 0 t) / t - 1 ≠ 0 :=
      (sub_pos.mpr ((one_lt_div ht).mpr hlt_s)).ne'
    have h1u_ne : 1 + u t ≠ 0 := by
      dsimp only [u]; rw [one_add_div hst.ne']; exact (div_pos (by linarith) hst).ne'
    have hsub_ne' : exitRaySlope r x (slope γ 0 t) - t ≠ 0 := (sub_pos.mpr hlt_s).ne'
    have hf1_eq : f₁ t = -Real.log (1 + u t) := by
      dsimp only [f₁]
      rw [ite_eq_right_iff.mpr fun h ↦ (hγtx h).elim, Convex.norm_sub_boundaryExitPt_left,
        Convex.norm_sub_boundaryExitPt_right (isOpen_diskE r) (convex_diskE r) hx hγt
          (not_euclideanRay_subset_diskE hx hγtx.symm),
        mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hγtx)), htau,
        show (exitRaySlope r x (slope γ 0 t) / t) /
          (exitRaySlope r x (slope γ 0 t) / t - 1) = (1 + u t)⁻¹ by
          dsimp only [u]
          rw [one_add_div hst.ne', inv_div, div_sub_one ht.ne', div_div_div_cancel_right₀ ht.ne',
            show exitRaySlope r x (slope γ 0 t) + -t = exitRaySlope r x (slope γ 0 t) - t by ring],
        Real.log_inv]
    rw [hf1_eq]
    have hu_ne : u t ≠ 0 := (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hst).ne
    dsimp only [u]; field_simp [ht.ne', hst.ne', hu_ne]
  rw [heq]; refine (hf₁_deriv.add hf₂_deriv.hasDerivWithinAt).congr_deriv ?_
  rw [funkFinsler_eq hx ξ, betaForm_eq, add_assoc]; congr 1
  rw [div_add_div _ _ hd_pos.ne' h1eps.ne', div_eq_div_iff (mul_ne_zero hd_pos.ne' h1eps.ne')
    (mul_ne_zero hd_pos.ne' h1eps.ne')]; ring

/-- Right-hand Busemann–Mayer slope limit `papadopoulosYamadaFunkDist ε r x (γ t) / t → F_ε(x, ξ)`
as `t → 0⁺`. -/
theorem tendsto_papadopoulosYamadaFunkDist_div {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x ξ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (hξ : ξ ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ0 : γ 0 = x) (hγd : HasDerivAt γ ξ 0) :
    Tendsto (fun t ↦ papadopoulosYamadaFunkDist ε r x (γ t) / t) (𝓝[>] 0)
      (𝓝 (funkFinsler ε r x ξ)) := by
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_papadopoulosYamadaFunkDist hεr hx hξ hγ0 hγd)
  rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext t; simp [lt_iff_le_and_ne, ne_comm]] at hd
  have heq : slope (fun t ↦ papadopoulosYamadaFunkDist ε r x (γ t)) 0 =
      fun t ↦ papadopoulosYamadaFunkDist ε r x (γ t) / t := by
    ext t; simp [slope, hγ0, div_eq_inv_mul]
  exact heq ▸ hd

/-- Smoothness (`C^∞`) of the potential function `potentialFn ε r` on `diskE r`. -/
theorem contDiffOn_potentialFn {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) :
    ContDiffOn ℝ ∞ (potentialFn ε r) (diskE r) := by
  have hnorm : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) :=
    (show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫ from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm) ▸ contDiff_id.inner ℝ contDiff_id
  have hq : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ε * ‖x‖ ^ 2) / (r ^ 2 - ‖x‖ ^ 2)) (diskE r) :=
    ((contDiff_const.add (contDiff_const.mul hnorm)).contDiffOn).div
      (contDiff_const.sub hnorm).contDiffOn fun _ hx ↦ (sub_norm_sq_pos hx).ne'
  have hlog : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.log ((1 + ε * ‖x‖ ^ 2) / (r ^ 2 - ‖x‖ ^ 2))) (diskE r) :=
    hq.log fun _ hx ↦ (div_pos (one_add_eps_norm_sq_pos hεr hx) (sub_norm_sq_pos hx)).ne'
  rw [show potentialFn ε r = _ from funext (potentialFn_def ε r)]
  exact contDiffOn_const.mul hlog

/-- Closedness (`dβ_ε = 0`) of the `1`-form `betaForm ε r` on `diskE r`: its exterior derivative
vanishes (`∂_u (β_ε(·, v)) = ∂_v (β_ε(·, u))`). -/
theorem betaForm_closed {ε r : ℝ} (hεr : IsAdmissibleRadius ε r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskE r) (u v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ betaForm ε r z v) x u = fderiv ℝ (fun z ↦ betaForm ε r z u) x v := by
  have hcd : ContDiffAt ℝ 2 (potentialFn ε r) x :=
    ((contDiffOn_potentialFn hεr).contDiffAt ((isOpen_diskE r).mem_nhds hx)).of_le (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (potentialFn ε r)) x :=
    (hcd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hderiv_eq : ∀ w z', fderiv ℝ (fun z ↦ betaForm ε r z w) x z' =
      fderiv ℝ (fderiv ℝ (potentialFn ε r)) x z' w := fun w z' ↦ by
    have hev : (fun z ↦ betaForm ε r z w) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ (potentialFn ε r) z w := by
      filter_upwards [(isOpen_diskE r).mem_nhds hx] with z hz
      rw [(hasFDerivAt_potentialFn hεr hz).fderiv, betaForm_apply, innerSL_apply_apply ℝ]
    rw [hev.fderiv_eq]
    exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv) z'
  rw [hderiv_eq v u, hderiv_eq u v]; exact (hcd.isSymmSndFDerivAt (by simp)).eq u v

/-- **Theorem 3.1 (`thm3.1`, `main.tex:282-288`)**: on a spherical geodesic disc of radius
`arctan r ≤ π / 4` (`0 < r ≤ 1`), the Funk–Finsler structure `funkFinsler 1 r` is a smooth Randers
metric `α + β₁` with `‖β₁‖²_α < 1`, exact/closed `1`-form `β₁ = df`, and Busemann–Mayer
derivative recovery from the spherical Papadopoulos–Yamada–Funk distance. -/
theorem thm3_1 {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsAdmissibleRadius 1 r ∧ (0 < Real.arctan r ∧ Real.arctan r ≤ Real.pi / 4) ∧
      (∀ x, sphericalMap x ∈ Metric.ball
        (SpaceForm.SphereSpace.northPole : SpaceForm.SphereSpace 2 1) (Real.arctan r) ↔
        x ∈ diskE r) ∧
      (∀ x ∈ diskE r, ∀ ξ, funkFinsler 1 r x ξ = alphaNorm r x ξ + betaForm 1 r x ξ) ∧
      (∀ x ∈ diskE r, FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec 1 r x) < 1) ∧
      (∀ x ∈ diskE r, HasFDerivAt (potentialFn 1 r) (innerSL ℝ (betaVec 1 r x)) x ∧
        ∀ u v, fderiv ℝ (fun z ↦ betaForm 1 r z v) x u =
          fderiv ℝ (fun z ↦ betaForm 1 r z u) x v) ∧
      FinslerGeometry.IsSmoothFinslerMetricOn (funkFinsler 1 r) (diskE r) ∧
      (∀ x ∈ diskE r, ∀ ξ ≠ 0, ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2), γ 0 = x →
        HasDerivAt γ ξ 0 → HasDerivWithinAt (fun t ↦ papadopoulosYamadaFunkDist 1 r x (γ t))
          (funkFinsler 1 r x ξ) (Set.Ici 0) 0) := by
  have h1r : IsAdmissibleRadius 1 r :=
    isAdmissibleRadius_iff.mpr ⟨Or.inr (Or.inr rfl), hr0, fun _ ↦ hr1⟩
  refine ⟨h1r, arctan_le_pi_div_four hr0 hr1, mem_sphere_ball_iff_mem_diskE r,
    fun _ hx _ ↦ funkFinsler_eq hx _, fun _ hx ↦ covectorNormSq_alphaMat_betaVec_lt_one h1r hx,
    fun _ hx ↦ ⟨hasFDerivAt_potentialFn h1r hx, betaForm_closed h1r hx⟩,
    isSmoothFinslerMetricOn_funkFinsler h1r, fun _ hx _ hξ _ hγ0 hγd ↦
      hasDerivWithinAt_papadopoulosYamadaFunkDist h1r hx hξ hγ0 hγd⟩

/-- **Theorem 1.1 (`thm1.1`, `main.tex:96-100`, `sb2`)**: for every admissible `(ε, r)`
(`ε ∈ {-1, 0, 1}`, `0 < r`, `r ≤ 1` when `ε = ±1`), `funkFinsler ε r` on `diskE r` is a smooth
Randers metric `α + β_ε` with positive-definite `alphaMat r`, `‖β_ε‖²_α < 1`, exact/closed
`1`-form `β_ε = df`, and Busemann–Mayer recovery from `papadopoulosYamadaFunkDist ε r`. -/
theorem thm1_1 {ε r : ℝ} (hεr : IsAdmissibleRadius ε r) :
    (∀ x ∈ diskE r, (alphaMat r x).PosDef ∧
        FinslerGeometry.covectorNormSq (alphaMat r x) (betaVec ε r x) < 1) ∧
      (∀ x ∈ diskE r, ∀ ξ, funkFinsler ε r x ξ = alphaNorm r x ξ + betaForm ε r x ξ) ∧
      (∀ x ∈ diskE r, HasFDerivAt (potentialFn ε r) (innerSL ℝ (betaVec ε r x)) x ∧
        ∀ u v, fderiv ℝ (fun z ↦ betaForm ε r z v) x u =
          fderiv ℝ (fun z ↦ betaForm ε r z u) x v) ∧
      FinslerGeometry.IsSmoothFinslerMetricOn (alphaNorm r) (diskE r) ∧
      FinslerGeometry.IsSmoothFinslerMetricOn (funkFinsler ε r) (diskE r) ∧
      (∀ x ∈ diskE r, ∀ ξ ≠ 0, ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2), γ 0 = x →
        HasDerivAt γ ξ 0 → HasDerivWithinAt (fun t ↦ papadopoulosYamadaFunkDist ε r x (γ t))
          (funkFinsler ε r x ξ) (Set.Ici 0) 0) :=
  ⟨fun _ hx ↦ ⟨alphaMat_posDef hx, covectorNormSq_alphaMat_betaVec_lt_one hεr hx⟩,
    fun _ hx _ ↦ funkFinsler_eq hx _,
    fun _ hx ↦ ⟨hasFDerivAt_potentialFn hεr hx, betaForm_closed hεr hx⟩,
    isSmoothFinslerMetricOn_alphaNorm r, isSmoothFinslerMetricOn_funkFinsler hεr,
    fun _ hx _ hξ _ hγ0 hγd ↦ hasDerivWithinAt_papadopoulosYamadaFunkDist hεr hx hξ hγ0 hγd⟩

end Papers.arxiv_2502_16149
end
