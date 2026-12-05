module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaro Kabata, Shigeki Matsutani, Yuta
   Ogata, "Visualization of curvature on curve and surface by tangential angle parametrization",
   arXiv:2508.13708, https://arxiv.org/abs/2508.13708. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_13708.SurfaceOfRevolution
public import Papers.arxiv_2508_13708.TangentialAngle

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Examples and Formula Discrepancy in `arXiv:2508.13708`

Formalization of the four analytical curve and surface examples from Sections 2 and 3 of Yutaro
Kabata, Shigeki Matsutani, and Yuta Ogata, "Visualization of curvature on curve and surface by
tangential angle parametrization" (`arXiv:2508.13708`), together with the counterexample for the
second surface-of-revolution formula in Section 3, proved under standard Lean axioms:

1. **Elastica curve**: `elasticaCurve`, `elasticaArcLength`, smoothness on `Ioo (-1) 1`, speed
   `(√(1 - x ^ 4))⁻¹`, signed curvature `2 * x`, inflection at `x = 0`, general tangential angle
   `arcsin (x ^ 2)`, inverse parameters on `Ioo 0 1` and `Ioo (-1) 0`, and
   `deriv_norm_sq_deriv_generalAngleReparam`.
2. **Euler spiral**: `eulerSpiral`, unit speed, signed curvature `s`,
   inflection at `s = 0`, tangential angle `s ^ 2 / 2`, inverse arc lengths `±√(2 * θ)`, and
   `deriv_norm_sq_deriv_comp_arcLengthOfAngle`.
3. **Shifted Euler spiral surface**: `shiftedEulerSpiral`, global
   radial positivity via Fresnel cosine estimates, parabolic line at `s = 0`, elliptic and
   hyperbolic regions, and `deriv_norm_sq_deriv_theta_surfaceOfRevolution`.
4. **Shifted `κ(s) = 1 + s²` surface and formula discrepancy**:
   `shiftedCubicSpiral`, radial lower bound `1 ≤ shiftedCubicSpiral s 0`, vertex/ridge at
   `s = 0`, inverse arc length via `example27Radius`, and `erratum_section3_example2_formula`.
-/

@[expose] public section

namespace Papers.arxiv_2508_13708

open Filter MeasureTheory Real Set
open scoped ContDiff EuclideanSpace RealInnerProductSpace Topology

/-! ### Private Calculus and Geometry Helpers -/

section ExampleHelpers

private lemma norm_sq_fin2_ex (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

private lemma planarCross_fin2_ex (v w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross v w = v 0 * w 1 - v 1 * w 0 := by
  rw [EuclideanGeometry.planarCross_eq_inner_rot90, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

private lemma hasDerivAt_fin2_toLp_ex {f₀ f₁ : ℝ → ℝ} {f₀' f₁' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f₀', f₁']) t := by
  rw [show (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f₀ s • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        f₁ s • WithLp.toLp 2 ![0, 1] from by ext s i; fin_cases i <;> simp]
  convert (h₀.smul_const (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).add
    (h₁.smul_const (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
  ext i; fin_cases i <;> simp

private lemma hasStrictDerivAt_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ → E} {c s : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J) (hs : s ∈ J)
    (hρ : ContinuousOn ρ J) :
    HasStrictDerivAt (fun x ↦ ∫ u in c..x, ρ u) (ρ s) s :=
  intervalIntegral.integral_hasStrictDerivAt_right
    ((hρ.mono (hJ_conv.ordConnected.uIcc_subset hc hs)).intervalIntegrable)
    (hρ.stronglyMeasurableAtFilter hJ_open s hs) (hρ.continuousAt (hJ_open.mem_nhds hs))

private lemma contDiffOn_intervalIntegral_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ → E} {c : ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hc : c ∈ J) (hρ : ContDiffOn ℝ ∞ ρ J) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ u in c..x, ρ u) J :=
  (contDiffOn_infty_iff_deriv_of_isOpen hJ_open).mpr
    ⟨fun s hs ↦ (hasStrictDerivAt_intervalIntegral_of_continuousOn (s := s)
      hJ_open hJ_conv hc hs hρ.continuousOn).hasDerivAt.differentiableAt.differentiableWithinAt,
      hρ.congr fun s hs ↦ (hasStrictDerivAt_intervalIntegral_of_continuousOn (s := s)
        hJ_open hJ_conv hc hs hρ.continuousOn).hasDerivAt.deriv⟩

private lemma contDiffOn_fin2_toLp_ex {f₀ f₁ : ℝ → ℝ} {J : Set ℝ}
    (h₀ : ContDiffOn ℝ ∞ f₀ J) (h₁ : ContDiffOn ℝ ∞ f₁ J) :
    ContDiffOn ℝ ∞ (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) J := by
  rw [show (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f₀ s • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        f₁ s • WithLp.toLp 2 ![0, 1] from by ext s i; fin_cases i <;> simp]
  exact (h₀.smul contDiffOn_const).add (h₁.smul contDiffOn_const)

private lemma differentiableAt_fin2_toLp_ex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} {t : E} (h₀ : DifferentiableAt ℝ f₀ t) (h₁ : DifferentiableAt ℝ f₁ t) :
    DifferentiableAt ℝ (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) t := by
  rw [show (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f₀ s • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        f₁ s • WithLp.toLp 2 ![0, 1] from by ext s i; fin_cases i <;> simp]
  exact (h₀.smul_const (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).add
    (h₁.smul_const (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)))

private lemma planarRot_apply_basisZero_ex (φ : ℝ) :
    EuclideanGeometry.planarRot φ (WithLp.toLp 2 ![1, 0]) =
      WithLp.toLp 2 ![Real.cos φ, Real.sin φ] := by
  ext i; fin_cases i <;> simp

end ExampleHelpers

/-! ### Section 1: Elastica Example (`Ioo (-1 : ℝ) 1`, `Ioo 0 1`, `Ioo (-1) 0`) -/

section ElasticaExample

/-- The elastica profile curve `x ↦ (x, ∫ t in 0..x, t² / √(1 - t⁴))` on `(-1, 1)`. -/
noncomputable def elasticaCurve (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, ∫ t in (0 : ℝ)..x, t ^ 2 / √(1 - t ^ 4)]

/-- Definitional unfolding of `elasticaCurve`. -/
theorem elasticaCurve_def (x : ℝ) :
    elasticaCurve x = WithLp.toLp 2 ![x, ∫ t in (0 : ℝ)..x, t ^ 2 / √(1 - t ^ 4)] := rfl

/-- Coordinate evaluation of `elasticaCurve`. -/
@[simp, grind =]
theorem elasticaCurve_apply (x : ℝ) (i : Fin 2) :
    elasticaCurve x i = ![x, ∫ t in (0 : ℝ)..x, t ^ 2 / √(1 - t ^ 4)] i := rfl

/-- The lemniscate arc-length integral `x ↦ ∫ t in 0..x, (√(1 - t⁴))⁻¹` of the elastica. -/
noncomputable def elasticaArcLength (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (√(1 - t ^ 4))⁻¹

/-- Definitional unfolding of `elasticaArcLength`. -/
theorem elasticaArcLength_def (x : ℝ) :
    elasticaArcLength x = ∫ t in (0 : ℝ)..x, (√(1 - t ^ 4))⁻¹ := rfl

private lemma sq_lt_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : x ^ 2 < 1 := by
  nlinarith [hx.1, hx.2]

private lemma one_sub_pow_four_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 4 := by
  have hx2 : x ^ 2 < 1 := sq_lt_one_of_mem_Ioo hx; nlinarith [sq_nonneg x]

private lemma contDiffOn_elasticaIntegrand :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ 2 / √(1 - t ^ 4)) (Ioo (-1) 1) := fun t ht ↦
  ((by fun_prop : ContDiffAt ℝ ∞ (fun u : ℝ ↦ u ^ 2) t).div
    ((by fun_prop : ContDiffAt ℝ ∞ (fun u : ℝ ↦ 1 - u ^ 4) t).sqrt (one_sub_pow_four_pos ht).ne')
    (Real.sqrt_ne_zero'.mpr (one_sub_pow_four_pos ht))).contDiffWithinAt

/-- Smoothness (`C^∞`) of `elasticaCurve` on `Ioo (-1) 1`. -/
theorem contDiffOn_elasticaCurve : ContDiffOn ℝ ∞ elasticaCurve (Ioo (-1) 1) := by
  rw [show elasticaCurve = fun x ↦ (WithLp.toLp 2
      ![x, ∫ t in (0 : ℝ)..x, t ^ 2 / √(1 - t ^ 4)] : EuclideanSpace ℝ (Fin 2)) from
    funext elasticaCurve_def]
  exact contDiffOn_fin2_toLp_ex contDiffOn_id
    (contDiffOn_intervalIntegral_top isOpen_Ioo (convex_Ioo (-1 : ℝ) 1)
      ⟨by norm_num, by norm_num⟩ contDiffOn_elasticaIntegrand)

/-- First derivative of `elasticaCurve` at `x ∈ Ioo (-1) 1`. -/
theorem hasDerivAt_elasticaCurve {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt elasticaCurve (WithLp.toLp 2 ![1, x ^ 2 / √(1 - x ^ 4)]) x := by
  rw [show elasticaCurve = fun u : ℝ ↦ (WithLp.toLp 2
      ![u, ∫ t in (0 : ℝ)..u, t ^ 2 / √(1 - t ^ 4)] : EuclideanSpace ℝ (Fin 2)) from
    funext elasticaCurve_def]
  exact hasDerivAt_fin2_toLp_ex (hasDerivAt_id x)
    (hasStrictDerivAt_intervalIntegral_of_continuousOn isOpen_Ioo
      (convex_Ioo (-1 : ℝ) 1) ⟨by norm_num, by norm_num⟩ hx
      contDiffOn_elasticaIntegrand.continuousOn).hasDerivAt

/-- Speed `‖deriv elasticaCurve x‖ = (√(1 - x ^ 4))⁻¹` on `Ioo (-1) 1`. -/
theorem norm_deriv_elasticaCurve {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    ‖deriv elasticaCurve x‖ = (√(1 - x ^ 4))⁻¹ := by
  have hpos := one_sub_pow_four_pos hx
  have hsqrt_ne := Real.sqrt_ne_zero'.mpr hpos
  rw [(hasDerivAt_elasticaCurve hx).deriv]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_fin2_ex]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hsqrt_ne]; rw [Real.sq_sqrt hpos.le]; ring

/-- Regularity of `elasticaCurve` on `Ioo (-1) 1`. -/
theorem isRegularCurveOn_elasticaCurve : IsRegularCurveOn elasticaCurve (Ioo (-1) 1) :=
  isRegularCurveOn_iff.mpr fun x hx ↦ by
    rw [← norm_ne_zero_iff, norm_deriv_elasticaCurve hx]
    exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (one_sub_pow_four_pos hx))

/-- Derivative of the lemniscate arc-length function `elasticaArcLength` on `Ioo (-1) 1`. -/
theorem hasDerivAt_elasticaArcLength {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt elasticaArcLength (‖deriv elasticaCurve x‖) x := by
  rw [show elasticaArcLength = fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, (√(1 - t ^ 4))⁻¹ from
    funext elasticaArcLength_def, norm_deriv_elasticaCurve hx]
  exact (hasStrictDerivAt_intervalIntegral_of_continuousOn
    isOpen_Ioo (convex_Ioo (-1 : ℝ) 1) ⟨by norm_num, by norm_num⟩ hx
    (ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop))
      fun t ht ↦ Real.sqrt_ne_zero'.mpr (one_sub_pow_four_pos ht))).hasDerivAt

private lemma hasDerivAt_elasticaSlope {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ u ^ 2 / √(1 - u ^ 4))
      (2 * t / ((1 - t ^ 4) * √(1 - t ^ 4))) t := by
  have hpos := one_sub_pow_four_pos ht
  have hsqrt_ne := Real.sqrt_ne_zero'.mpr hpos
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 4) (-(4 * t ^ 3)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 4 t) using 1; ring
  have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1; ring
  refine (hnum.div (hinner.sqrt hpos.ne') hsqrt_ne).congr_deriv ?_
  field_simp [hsqrt_ne, hpos.ne']; rw [Real.sq_sqrt hpos.le]; ring

/-- Planar signed curvature of `elasticaCurve` at `x ∈ Ioo (-1) 1` equals `2 * x`. -/
theorem planarSignedCurvature_elasticaCurve {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    EuclideanGeometry.planarSignedCurvature elasticaCurve x = 2 * x := by
  have hpos := one_sub_pow_four_pos hx
  have hsqrt_ne := Real.sqrt_ne_zero'.mpr hpos
  have hev : deriv elasticaCurve =ᶠ[𝓝 x]
      fun u ↦ (WithLp.toLp 2 ![1, u ^ 2 / √(1 - u ^ 4)] : EuclideanSpace ℝ (Fin 2)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun u hu ↦ (hasDerivAt_elasticaCurve hu).deriv
  have hd2 : deriv (deriv elasticaCurve) x =
      WithLp.toLp 2 ![0, 2 * x / ((1 - x ^ 4) * √(1 - x ^ 4))] := by
    rw [hev.deriv_eq, (hasDerivAt_fin2_toLp_ex (hasDerivAt_const x (1 : ℝ))
      (hasDerivAt_elasticaSlope hx)).deriv]
  rw [EuclideanGeometry.planarSignedCurvature_def, norm_deriv_elasticaCurve hx,
    (hasDerivAt_elasticaCurve hx).deriv, hd2, planarCross_fin2_ex]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ((√(1 - x ^ 4))⁻¹) ^ 3 = ((√(1 - x ^ 4)) ^ 2 * √(1 - x ^ 4))⁻¹ by ring,
    Real.sq_sqrt hpos.le]
  field_simp [hsqrt_ne, hpos.ne']; ring

/-- Inflection-point characterization of `elasticaCurve` on `Ioo (-1) 1`: `x = 0` is the unique
inflection point. -/
theorem isInflectionPoint_elasticaCurve {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    IsInflectionPoint elasticaCurve x ↔ x = 0 := by
  rw [isInflectionPoint_iff, and_iff_right (isRegularCurveOn_elasticaCurve x hx),
    planarSignedCurvature_elasticaCurve hx]; simp

/-- Positivity-side inflection freedom of `elasticaCurve` on `Ioo 0 1`. -/
theorem hasNoInflectionsOn_elasticaCurve_pos : HasNoInflectionsOn elasticaCurve (Ioo 0 1) :=
  hasNoInflectionsOn_iff.mpr fun x hx ↦ by
    rw [planarSignedCurvature_elasticaCurve ⟨by linarith [hx.1], hx.2⟩]; linarith [hx.1]

/-- Negativity-side inflection freedom of `elasticaCurve` on `Ioo (-1) 0`. -/
theorem hasNoInflectionsOn_elasticaCurve_neg : HasNoInflectionsOn elasticaCurve (Ioo (-1) 0) :=
  hasNoInflectionsOn_iff.mpr fun x hx ↦ by
    rw [planarSignedCurvature_elasticaCurve ⟨hx.1, by linarith [hx.2]⟩]; linarith [hx.2]

private lemma generalTangentialAngle_elasticaCurve_eq {c x : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    generalTangentialAngle elasticaCurve c x = Real.arcsin (x ^ 2) - Real.arcsin (c ^ 2) := by
  rw [generalTangentialAngle_def]
  have hsub := (convex_Ioo (-1 : ℝ) 1).ordConnected.uIcc_subset hc hx
  have hderiv : ∀ t ∈ uIcc c x, HasDerivAt (fun u : ℝ ↦ Real.arcsin (u ^ 2))
      (EuclideanGeometry.planarSignedCurvature elasticaCurve t * ‖deriv elasticaCurve t‖) t :=
    fun t ht ↦ by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1; ring
      rw [planarSignedCurvature_elasticaCurve (hsub ht), norm_deriv_elasticaCurve (hsub ht)]
      refine ((Real.hasDerivAt_arcsin (by linarith [sq_nonneg t])
        (sq_lt_one_of_mem_Ioo (hsub ht)).ne).comp (h := fun u : ℝ ↦ u ^ 2) t hsq).congr_deriv ?_
      rw [show 1 - (t ^ 2) ^ 2 = 1 - t ^ 4 by ring]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 * t / √(1 - t ^ 4)) (uIcc c x) :=
    (ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop))
      fun t ht ↦ Real.sqrt_ne_zero'.mpr (one_sub_pow_four_pos ht)).mono hsub
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.congr fun t ht ↦ by
    rw [planarSignedCurvature_elasticaCurve (hsub ht), norm_deriv_elasticaCurve (hsub ht)]; ring
    ).intervalIntegrable

private lemma sin_arcsin_sq_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Real.sin (Real.arcsin (x ^ 2)) = x ^ 2 :=
  Real.sin_arcsin (by linarith [sq_nonneg x]) (sq_lt_one_of_mem_Ioo hx).le

/-- General tangential angle of `elasticaCurve` based at `0`: `ϑ(x) = arcsin(x²)` on
`Ioo (-1) 1`. -/
theorem generalTangentialAngle_elasticaCurve {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    generalTangentialAngle elasticaCurve 0 x = Real.arcsin (x ^ 2) := by
  rw [generalTangentialAngle_elasticaCurve_eq ⟨by norm_num, by norm_num⟩ hx]; simp

/-- Positive-branch inverse relation `√(sin ϑ(x)) = x` for `elasticaCurve` on `Ioo 0 1`. -/
theorem sqrt_sin_generalTangentialAngle_elasticaCurve_pos {x : ℝ} (hx : x ∈ Ioo 0 1) :
    √(Real.sin (generalTangentialAngle elasticaCurve 0 x)) = x := by
  have hx1 : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  rw [generalTangentialAngle_elasticaCurve hx1, sin_arcsin_sq_of_mem_Ioo hx1, Real.sqrt_sq hx.1.le]

/-- Negative-branch inverse relation `-√(sin ϑ(x)) = x` for `elasticaCurve` on `Ioo (-1) 0`. -/
theorem neg_sqrt_sin_generalTangentialAngle_elasticaCurve_neg {x : ℝ} (hx : x ∈ Ioo (-1) 0) :
    -√(Real.sin (generalTangentialAngle elasticaCurve 0 x)) = x := by
  have hx1 : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  rw [generalTangentialAngle_elasticaCurve hx1, sin_arcsin_sq_of_mem_Ioo hx1,
    Real.sqrt_sq_eq_abs, abs_of_neg hx.2, neg_neg]

private lemma sin_add_arcsin_elasticaCurve {J : Set ℝ} (hJ : J ⊆ Ioo (-1 : ℝ) 1)
    {c θ : ℝ} (hc : c ∈ J) (hθ : θ ∈ generalTangentialAngle elasticaCurve c '' J) :
    Real.sin (θ + Real.arcsin (c ^ 2)) =
      generalArcParamOfAngle elasticaCurve c J θ ^ 2 := by
  have hx := hJ (generalArcParamOfAngle_mem_of_mem_image hθ)
  have hangle := generalTangentialAngle_generalArcParamOfAngle hθ
  rw [generalTangentialAngle_elasticaCurve_eq (hJ hc) hx] at hangle
  rw [show θ + Real.arcsin (c ^ 2) =
    Real.arcsin (generalArcParamOfAngle elasticaCurve c J θ ^ 2) by linarith]
  exact sin_arcsin_sq_of_mem_Ioo hx

/-- Explicit inverse parameter `t(ϑ) = √(sin(ϑ + arcsin(c²)))` for `elasticaCurve` on `Ioo 0 1`. -/
theorem generalArcParamOfAngle_elasticaCurve_pos {c θ : ℝ} (hc : c ∈ Ioo 0 1)
    (hθ : θ ∈ generalTangentialAngle elasticaCurve c '' Ioo 0 1) :
    generalArcParamOfAngle elasticaCurve c (Ioo 0 1) θ =
      √(Real.sin (θ + Real.arcsin (c ^ 2))) := by
  have hx : generalArcParamOfAngle elasticaCurve c (Ioo 0 1) θ ∈ Ioo (0 : ℝ) 1 :=
    generalArcParamOfAngle_mem_of_mem_image hθ
  rw [sin_add_arcsin_elasticaCurve (fun (_ : ℝ) (h : _ ∈ Ioo (0 : ℝ) 1) ↦ ⟨by linarith [h.1], h.2⟩)
    hc hθ, Real.sqrt_sq hx.1.le]

/-- Explicit inverse parameter `t(ϑ) = -√(sin(ϑ + arcsin(c²)))` for `elasticaCurve` on
`Ioo (-1) 0`. -/
theorem generalArcParamOfAngle_elasticaCurve_neg {c θ : ℝ} (hc : c ∈ Ioo (-1) 0)
    (hθ : θ ∈ generalTangentialAngle elasticaCurve c '' Ioo (-1) 0) :
    generalArcParamOfAngle elasticaCurve c (Ioo (-1) 0) θ =
      -√(Real.sin (θ + Real.arcsin (c ^ 2))) := by
  have hx : generalArcParamOfAngle elasticaCurve c (Ioo (-1) 0) θ ∈ Ioo (-1 : ℝ) 0 :=
    generalArcParamOfAngle_mem_of_mem_image hθ
  rw [sin_add_arcsin_elasticaCurve
    (fun (_ : ℝ) (h : _ ∈ Ioo (-1 : ℝ) 0) ↦ ⟨h.1, by linarith [h.2]⟩) hc hθ,
    Real.sqrt_sq_eq_abs, abs_of_neg hx.2, neg_neg]

private lemma deriv_norm_sq_deriv_elastica_aux {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) (hJ_sub : J ⊆ Ioo (-1 : ℝ) 1) {c θ : ℝ} (hc : c ∈ J)
    (hno : HasNoInflectionsOn elasticaCurve J)
    (hθ : θ ∈ generalTangentialAngle elasticaCurve c '' J) :
    deriv (fun u ↦ ‖deriv (elasticaCurve ∘ generalArcParamOfAngle elasticaCurve c J) u‖ ^ 2) θ =
      -Real.cos (θ + Real.arcsin (c ^ 2)) / (4 * Real.sin (θ + Real.arcsin (c ^ 2)) ^ 2) := by
  rw [deriv_norm_sq_deriv_generalAngleReparam hJ_open hJ_conv hc
    ((contDiffOn_elasticaCurve.of_le (by norm_num)).mono hJ_sub)
    (fun t ht ↦ isRegularCurveOn_elasticaCurve t (hJ_sub ht)) hno hθ]
  set x := generalArcParamOfAngle elasticaCurve c J θ
  have hxJ := generalArcParamOfAngle_mem_of_mem_image hθ
  have hx1 := hJ_sub hxJ
  have hdκ : deriv (EuclideanGeometry.planarSignedCurvature elasticaCurve) x = 2 := by
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx1)
      fun u hu ↦ planarSignedCurvature_elasticaCurve hu)]; simp
  rw [planarSignedCurvature_elasticaCurve hx1, norm_deriv_elasticaCurve hx1, hdκ]
  have hangle := generalTangentialAngle_generalArcParamOfAngle hθ
  rw [generalTangentialAngle_elasticaCurve_eq (hJ_sub hc) hx1] at hangle
  set α := θ + Real.arcsin (c ^ 2)
  have hα : α = Real.arcsin (x ^ 2) := by linarith
  have hsin : Real.sin α = x ^ 2 := hα ▸ sin_arcsin_sq_of_mem_Ioo hx1
  have hsqrt_cos : √(1 - x ^ 4) = Real.cos α := by
    rw [show 1 - x ^ 4 = Real.cos α ^ 2 by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← hsin, Real.cos_sq']]
    exact Real.sqrt_sq (hα ▸ Real.cos_nonneg_of_mem_Icc (Real.arcsin_mem_Icc (x ^ 2)))
  have hx_ne : x ≠ 0 := by
    have hno_x := hno x hxJ
    rw [planarSignedCurvature_elasticaCurve hx1] at hno_x
    exact right_ne_zero_of_mul hno_x
  rw [hsqrt_cos, show (2 * x) ^ 4 = 16 * (x ^ 2) ^ 2 by ring, ← hsin]
  have hsin_ne : Real.sin α ≠ 0 := by rw [hsin]; exact pow_ne_zero 2 hx_ne
  field_simp [hsin_ne]; ring

/-- Speed-variation derivative identity for `elasticaCurve` on `Ioo 0 1` under the general
tangential-angle reparametrization. -/
theorem deriv_norm_sq_deriv_elasticaCurve_pos {c θ : ℝ} (hc : c ∈ Ioo 0 1)
    (hθ : θ ∈ generalTangentialAngle elasticaCurve c '' Ioo 0 1) :
    deriv (fun u ↦
        ‖deriv (elasticaCurve ∘ generalArcParamOfAngle elasticaCurve c (Ioo 0 1)) u‖ ^ 2) θ =
      -Real.cos (θ + Real.arcsin (c ^ 2)) / (4 * Real.sin (θ + Real.arcsin (c ^ 2)) ^ 2) :=
  deriv_norm_sq_deriv_elastica_aux isOpen_Ioo (convex_Ioo 0 1)
    (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩) hc hasNoInflectionsOn_elasticaCurve_pos hθ

/-- Speed-variation derivative identity for `elasticaCurve` on `Ioo (-1) 0` under the general
tangential-angle reparametrization. -/
theorem deriv_norm_sq_deriv_elasticaCurve_neg {c θ : ℝ} (hc : c ∈ Ioo (-1) 0)
    (hθ : θ ∈ generalTangentialAngle elasticaCurve c '' Ioo (-1) 0) :
    deriv (fun u ↦
        ‖deriv (elasticaCurve ∘ generalArcParamOfAngle elasticaCurve c (Ioo (-1) 0)) u‖ ^ 2) θ =
      -Real.cos (θ + Real.arcsin (c ^ 2)) / (4 * Real.sin (θ + Real.arcsin (c ^ 2)) ^ 2) :=
  deriv_norm_sq_deriv_elastica_aux isOpen_Ioo (convex_Ioo (-1) 0)
    (fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩) hc hasNoInflectionsOn_elasticaCurve_neg hθ

end ElasticaExample

/-! ### Section 2: Euler Spiral Example -/

section EulerSpiralExample

/-- The Euler spiral `s ↦ (∫ t in 0..s, cos(t²/2), ∫ t in 0..s, sin(t²/2))` parametrized by
arc length `s : ℝ`. -/
noncomputable def eulerSpiral (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![∫ t in (0 : ℝ)..s, Real.cos (t ^ 2 / 2),
    ∫ t in (0 : ℝ)..s, Real.sin (t ^ 2 / 2)]

/-- Definitional unfolding of `eulerSpiral`. -/
theorem eulerSpiral_def (s : ℝ) :
    eulerSpiral s = WithLp.toLp 2 ![∫ t in (0 : ℝ)..s, Real.cos (t ^ 2 / 2),
      ∫ t in (0 : ℝ)..s, Real.sin (t ^ 2 / 2)] := rfl

/-- Coordinate evaluation of `eulerSpiral`. -/
@[simp, grind =]
theorem eulerSpiral_apply (s : ℝ) (i : Fin 2) :
    eulerSpiral s i = ![∫ t in (0 : ℝ)..s, Real.cos (t ^ 2 / 2),
      ∫ t in (0 : ℝ)..s, Real.sin (t ^ 2 / 2)] i := rfl

/-- Smoothness (`C^∞`) of `eulerSpiral` on `ℝ`. -/
theorem contDiff_eulerSpiral : ContDiff ℝ ∞ eulerSpiral := by
  rw [← contDiffOn_univ, show eulerSpiral = fun s : ℝ ↦ (WithLp.toLp 2
      ![∫ t in (0 : ℝ)..s, Real.cos (t ^ 2 / 2),
        ∫ t in (0 : ℝ)..s, Real.sin (t ^ 2 / 2)] : EuclideanSpace ℝ (Fin 2)) from
    funext eulerSpiral_def]
  exact contDiffOn_fin2_toLp_ex
    (contDiffOn_intervalIntegral_top isOpen_univ convex_univ (mem_univ 0)
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦ Real.cos (t ^ 2 / 2)).contDiffOn)
    (contDiffOn_intervalIntegral_top isOpen_univ convex_univ (mem_univ 0)
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦ Real.sin (t ^ 2 / 2)).contDiffOn)

/-- Derivative of `eulerSpiral` at `s : ℝ`: `(cos(s²/2), sin(s²/2))`. -/
theorem hasDerivAt_eulerSpiral (s : ℝ) :
    HasDerivAt eulerSpiral (WithLp.toLp 2 ![Real.cos (s ^ 2 / 2), Real.sin (s ^ 2 / 2)]) s := by
  rw [show eulerSpiral = fun u : ℝ ↦ (WithLp.toLp 2 ![∫ t in (0 : ℝ)..u, Real.cos (t ^ 2 / 2),
      ∫ t in (0 : ℝ)..u, Real.sin (t ^ 2 / 2)] : EuclideanSpace ℝ (Fin 2)) from
    funext eulerSpiral_def]
  exact hasDerivAt_fin2_toLp_ex
    (hasStrictDerivAt_intervalIntegral_of_continuousOn isOpen_univ convex_univ
      (mem_univ 0) (mem_univ s)
      (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (t ^ 2 / 2)).continuousOn).hasDerivAt
    (hasStrictDerivAt_intervalIntegral_of_continuousOn isOpen_univ convex_univ
      (mem_univ 0) (mem_univ s)
      (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (t ^ 2 / 2)).continuousOn).hasDerivAt

/-- `eulerSpiral` is parametrized by arc length (`HasUnitSpeedOn eulerSpiral univ`). -/
theorem hasUnitSpeedOn_eulerSpiral : HasUnitSpeedOn eulerSpiral univ := by
  rw [hasUnitSpeedOn_iff]; intro s _; rw [(hasDerivAt_eulerSpiral s).deriv]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_fin2_ex]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sq_add_sin_sq, one_pow]

/-- Planar signed curvature of `eulerSpiral` at `s : ℝ` equals `s`. -/
theorem planarSignedCurvature_eulerSpiral (s : ℝ) :
    EuclideanGeometry.planarSignedCurvature eulerSpiral s = s := by
  set u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦
    one_ne_zero (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h : (1 : ℝ) = 0)
  have hvel : deriv eulerSpiral =ᶠ[𝓝 s]
      fun t : ℝ ↦ (1 : ℝ) • EuclideanGeometry.planarRot (t ^ 2 / 2) u₀ :=
    EventuallyEq.of_eq (funext fun t ↦ by
      rw [(hasDerivAt_eulerSpiral t).deriv, one_smul, planarRot_apply_basisZero_ex])
  have hcurv := EuclideanGeometry.planarSignedCurvature_eq_deriv_angle_div_norm hvel
    (differentiableAt_const (1 : ℝ)) ((differentiableAt_id.pow 2).div_const 2) zero_lt_one hu₀_ne
  have hd_angle : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
    convert (hasDerivAt_pow 2 s).div_const 2 using 1; simp
  rw [hcurv, hd_angle.deriv, hasUnitSpeedOn_eulerSpiral s (mem_univ s), div_one]

/-- Inflection-point characterization of `eulerSpiral`: `s = 0` is the unique inflection point. -/
theorem isInflectionPoint_eulerSpiral (s : ℝ) :
    IsInflectionPoint eulerSpiral s ↔ s = 0 := by
  rw [isInflectionPoint_iff,
    and_iff_right (hasUnitSpeedOn_eulerSpiral.deriv_ne_zero (mem_univ s)),
    planarSignedCurvature_eulerSpiral]

/-- `eulerSpiral` has no inflections on `Ioi 0`. -/
theorem hasNoInflectionsOn_eulerSpiral_pos : HasNoInflectionsOn eulerSpiral (Ioi 0) :=
  hasNoInflectionsOn_iff.mpr fun s hs ↦ by
    rw [planarSignedCurvature_eulerSpiral]; exact ne_of_gt hs

/-- `eulerSpiral` has no inflections on `Iio 0`. -/
theorem hasNoInflectionsOn_eulerSpiral_neg : HasNoInflectionsOn eulerSpiral (Iio 0) :=
  hasNoInflectionsOn_iff.mpr fun s hs ↦ by
    rw [planarSignedCurvature_eulerSpiral]; exact ne_of_lt hs

private lemma tangentialAngle_eulerSpiral_eq (c s : ℝ) :
    tangentialAngle eulerSpiral c s = s ^ 2 / 2 - c ^ 2 / 2 := by
  rw [tangentialAngle_def]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
    rw [planarSignedCurvature_eulerSpiral]; convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring)
    (ContinuousOn.congr (f := fun t : ℝ ↦ t) continuousOn_id
      fun t _ ↦ planarSignedCurvature_eulerSpiral t).intervalIntegrable

/-- Tangential angle of `eulerSpiral` based at `0`: `θ(s) = s² / 2`. -/
theorem tangentialAngle_eulerSpiral (s : ℝ) :
    tangentialAngle eulerSpiral 0 s = s ^ 2 / 2 := by
  rw [tangentialAngle_eulerSpiral_eq 0 s]; ring

/-- Inverse arc-length parameter of `eulerSpiral` on `Ioi 0`: `s(θ) = √(2 * θ)` for `0 < θ`. -/
theorem arcLengthOfAngle_eulerSpiral_pos {θ : ℝ} (hθ : 0 < θ) :
    arcLengthOfAngle eulerSpiral 0 (Ioi 0) θ = √(2 * θ) := by
  rw [arcLengthOfAngle_def]
  nth_rw 1 [← show tangentialAngle eulerSpiral 0 √(2 * θ) = θ by
    rw [tangentialAngle_eulerSpiral, Real.sq_sqrt (by linarith)]; ring]
  exact (StrictMonoOn.injOn fun x hx y hy hxy ↦ by
    rw [tangentialAngle_eulerSpiral, tangentialAngle_eulerSpiral]
    nlinarith [hx.out, hy.out]).leftInvOn_invFunOn (Real.sqrt_pos.mpr (by linarith))

/-- Inverse arc-length parameter of `eulerSpiral` on `Iio 0`: `s(θ) = -√(2 * θ)` for `0 < θ`. -/
theorem arcLengthOfAngle_eulerSpiral_neg {θ : ℝ} (hθ : 0 < θ) :
    arcLengthOfAngle eulerSpiral 0 (Iio 0) θ = -√(2 * θ) := by
  rw [arcLengthOfAngle_def]
  nth_rw 1 [← show tangentialAngle eulerSpiral 0 (-√(2 * θ)) = θ by
    rw [tangentialAngle_eulerSpiral, neg_sq, Real.sq_sqrt (by linarith)]; ring]
  exact (StrictAntiOn.injOn fun x hx y hy hxy ↦ by
    rw [tangentialAngle_eulerSpiral, tangentialAngle_eulerSpiral]
    nlinarith [hx.out, hy.out]).leftInvOn_invFunOn
      (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith)))

private lemma deriv_norm_sq_deriv_eulerSpiral_branch {J : Set ℝ} {σ θ : ℝ} (hσ : σ ^ 2 = 1)
    (hθ : 0 < θ) (hbranch : ∀ u : ℝ, 0 < u → arcLengthOfAngle eulerSpiral 0 J u = σ * √(2 * u)) :
    deriv (fun u ↦ ‖deriv (eulerSpiral ∘ arcLengthOfAngle eulerSpiral 0 J) u‖ ^ 2) θ =
      -(1 / (2 * θ ^ 2)) := by
  have hspeed_ev : (fun u ↦ ‖deriv (eulerSpiral ∘ arcLengthOfAngle eulerSpiral 0 J) u‖ ^ 2)
      =ᶠ[𝓝 θ] fun u : ℝ ↦ (2 * u)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds (hθ : θ ∈ Ioi (0 : ℝ))] with u (hu : u ∈ Ioi (0 : ℝ))
    have hcomp_eq : (eulerSpiral ∘ arcLengthOfAngle eulerSpiral 0 J) =ᶠ[𝓝 u]
        (eulerSpiral ∘ fun v : ℝ ↦ σ * √(2 * v)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun v hv ↦ by
        simp only [Function.comp_apply, hbranch v hv]
    have hψd : HasDerivAt (fun v : ℝ ↦ σ * √(2 * v)) (σ * (2 / (2 * √(2 * u)))) u :=
      ((by simpa using (hasDerivAt_id u).const_mul 2 :
        HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u).sqrt (by linarith [hu.out])).const_mul σ
    have hgd := (hasDerivAt_eulerSpiral (σ * √(2 * u))).scomp u hψd
    have hnorm_u : ‖(WithLp.toLp 2 ![Real.cos ((σ * √(2 * u)) ^ 2 / 2),
        Real.sin ((σ * √(2 * u)) ^ 2 / 2)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← (hasDerivAt_eulerSpiral (σ * √(2 * u))).deriv]
      exact hasUnitSpeedOn_eulerSpiral (σ * √(2 * u)) (mem_univ _)
    rw [hcomp_eq.deriv_eq, hgd.deriv, norm_smul, hnorm_u, mul_one, Real.norm_eq_abs, sq_abs,
      mul_pow, hσ, one_mul, div_pow, mul_pow, Real.sq_sqrt (by linarith [hu.out])]
    field_simp [hu.out.ne']
  have h2θ : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
  rw [hspeed_ev.deriv_eq]
  convert (h2θ.inv (by linarith)).deriv using 1; ring

/-- Speed-variation derivative identity for `eulerSpiral` on `Ioi 0` based at `0`. -/
theorem deriv_norm_sq_deriv_eulerSpiral_pos {θ : ℝ} (hθ : 0 < θ) :
    deriv (fun u ↦ ‖deriv (eulerSpiral ∘ arcLengthOfAngle eulerSpiral 0 (Ioi 0)) u‖ ^ 2) θ =
      -(1 / (2 * θ ^ 2)) :=
  deriv_norm_sq_deriv_eulerSpiral_branch (by norm_num : (1 : ℝ) ^ 2 = 1) hθ fun u hu ↦ by
    simpa using arcLengthOfAngle_eulerSpiral_pos hu

/-- Speed-variation derivative identity for `eulerSpiral` on `Iio 0` based at `0`. -/
theorem deriv_norm_sq_deriv_eulerSpiral_neg {θ : ℝ} (hθ : 0 < θ) :
    deriv (fun u ↦ ‖deriv (eulerSpiral ∘ arcLengthOfAngle eulerSpiral 0 (Iio 0)) u‖ ^ 2) θ =
      -(1 / (2 * θ ^ 2)) :=
  deriv_norm_sq_deriv_eulerSpiral_branch (by norm_num : (-1 : ℝ) ^ 2 = 1) hθ fun u hu ↦ by
    simpa using arcLengthOfAngle_eulerSpiral_neg hu

private lemma deriv_norm_sq_deriv_eulerSpiral_of_mem {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {c θ : ℝ} (hc : c ∈ J)
    (hno : HasNoInflectionsOn eulerSpiral J)
    (hθ : θ ∈ tangentialAngle eulerSpiral c '' J) :
    deriv (fun u ↦ ‖deriv (eulerSpiral ∘ arcLengthOfAngle eulerSpiral c J) u‖ ^ 2) θ =
      -(1 / (2 * (θ + c ^ 2 / 2) ^ 2)) := by
  rw [deriv_norm_sq_deriv_comp_arcLengthOfAngle hJ_open hJ_conv hc
    (contDiff_eulerSpiral.of_le (by norm_num)).contDiffOn
    (fun s _ ↦ hasUnitSpeedOn_eulerSpiral s (mem_univ s)) hno hθ]
  set s := arcLengthOfAngle eulerSpiral c J θ
  have hsJ := arcLengthOfAngle_mem_of_mem_image hθ
  have hdκ : deriv (EuclideanGeometry.planarSignedCurvature eulerSpiral) s = 1 := by
    rw [(EventuallyEq.of_eq (funext planarSignedCurvature_eulerSpiral) :
      EuclideanGeometry.planarSignedCurvature eulerSpiral =ᶠ[𝓝 s] id).deriv_eq, deriv_id]
  rw [planarSignedCurvature_eulerSpiral s, hdκ]
  have hangle := tangentialAngle_arcLengthOfAngle hθ
  rw [tangentialAngle_eulerSpiral_eq c s] at hangle
  have hs_sq : s ^ 2 = 2 * (θ + c ^ 2 / 2) := by linarith
  have hs_ne : s ≠ 0 := by simpa [planarSignedCurvature_eulerSpiral] using hno s hsJ
  have hsum_ne : θ + c ^ 2 / 2 ≠ 0 := fun h0 ↦
    hs_ne (sq_eq_zero_iff.mp (by rw [h0, mul_zero] at hs_sq; exact hs_sq))
  rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]; field_simp [hsum_ne]

/-- Instantiation of `deriv_norm_sq_deriv_comp_arcLengthOfAngle` on `eulerSpiral` for any base
point `c ∈ Ioi 0`. -/
theorem deriv_norm_sq_deriv_eulerSpiral_Ioi {c θ : ℝ} (hc : c ∈ Ioi 0)
    (hθ : θ ∈ tangentialAngle eulerSpiral c '' Ioi 0) :
    deriv (fun u ↦ ‖deriv (eulerSpiral ∘ arcLengthOfAngle eulerSpiral c (Ioi 0)) u‖ ^ 2) θ =
      -(1 / (2 * (θ + c ^ 2 / 2) ^ 2)) :=
  deriv_norm_sq_deriv_eulerSpiral_of_mem isOpen_Ioi (convex_Ioi 0) hc
    hasNoInflectionsOn_eulerSpiral_pos hθ

/-- Instantiation of `deriv_norm_sq_deriv_comp_arcLengthOfAngle` on `eulerSpiral` for any base
point `c ∈ Iio 0`. -/
theorem deriv_norm_sq_deriv_eulerSpiral_Iio {c θ : ℝ} (hc : c ∈ Iio 0)
    (hθ : θ ∈ tangentialAngle eulerSpiral c '' Iio 0) :
    deriv (fun u ↦ ‖deriv (eulerSpiral ∘ arcLengthOfAngle eulerSpiral c (Iio 0)) u‖ ^ 2) θ =
      -(1 / (2 * (θ + c ^ 2 / 2) ^ 2)) :=
  deriv_norm_sq_deriv_eulerSpiral_of_mem isOpen_Iio (convex_Iio 0) hc
    hasNoInflectionsOn_eulerSpiral_neg hθ

end EulerSpiralExample

/-! ### Section 3: Shifted Euler Spiral Surface of Revolution -/

section ShiftedEulerSurfaceExample

/-- The shifted Euler spiral `s ↦ eulerSpiral s + (2, 0)` used as the profile curve of the
shifted Euler spiral surface of revolution. -/
noncomputable def shiftedEulerSpiral (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  eulerSpiral s + WithLp.toLp 2 ![2, 0]

/-- Definitional unfolding of `shiftedEulerSpiral`. -/
theorem shiftedEulerSpiral_def (s : ℝ) :
    shiftedEulerSpiral s = eulerSpiral s + WithLp.toLp 2 ![2, 0] := rfl

/-- Coordinate evaluation of `shiftedEulerSpiral`. -/
@[simp, grind =]
theorem shiftedEulerSpiral_apply (s : ℝ) (i : Fin 2) :
    shiftedEulerSpiral s i = eulerSpiral s i + ![2, 0] i := rfl

/-- Smoothness (`C^∞`) of `shiftedEulerSpiral` on `ℝ`. -/
theorem contDiff_shiftedEulerSpiral : ContDiff ℝ ∞ shiftedEulerSpiral :=
  (funext shiftedEulerSpiral_def ▸ (contDiff_eulerSpiral.add contDiff_const))

/-- Derivative of `shiftedEulerSpiral` at `s : ℝ`: `(cos(s²/2), sin(s²/2))`. -/
theorem hasDerivAt_shiftedEulerSpiral (s : ℝ) :
    HasDerivAt shiftedEulerSpiral
      (WithLp.toLp 2 ![Real.cos (s ^ 2 / 2), Real.sin (s ^ 2 / 2)]) s := by
  simpa [funext shiftedEulerSpiral_def] using
    (hasDerivAt_eulerSpiral s).add_const (WithLp.toLp 2 ![2, 0])

/-- `shiftedEulerSpiral` has unit speed (`HasUnitSpeedOn shiftedEulerSpiral univ`). -/
theorem hasUnitSpeedOn_shiftedEulerSpiral : HasUnitSpeedOn shiftedEulerSpiral univ := by
  rw [hasUnitSpeedOn_iff]; intro s _
  rw [funext shiftedEulerSpiral_def, deriv_add_const]
  exact hasUnitSpeedOn_eulerSpiral s (mem_univ s)

/-- Planar signed curvature of `shiftedEulerSpiral` at `s : ℝ` equals `s`. -/
theorem planarSignedCurvature_shiftedEulerSpiral (s : ℝ) :
    EuclideanGeometry.planarSignedCurvature shiftedEulerSpiral s = s := by
  rw [show shiftedEulerSpiral = fun u : ℝ ↦
      WithLp.toLp 2 ![2, 0] + EuclideanGeometry.planarRot 0 (eulerSpiral u) from by
      ext u i; simp [shiftedEulerSpiral_apply, add_comm],
    EuclideanGeometry.planarSignedCurvature_const_add_planarRot, planarSignedCurvature_eulerSpiral]

private lemma one_lt_sqrt_pi : (1 : ℝ) < √π := by
  simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi] : (1 : ℝ) < π)

private lemma integral_cos_sq_div_two_nonneg_of_le_sqrt_pi {r : ℝ}
    (hr0 : 0 ≤ r) (hrπ : r ≤ √π) :
    0 ≤ ∫ t in (0 : ℝ)..r, Real.cos (t ^ 2 / 2) := by
  refine intervalIntegral.integral_nonneg hr0 fun t ht ↦ ?_
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · linarith [sq_nonneg t, Real.pi_pos]
  · have htsq : t ^ 2 ≤ (√π) ^ 2 := sq_le_sq' (by linarith [ht.1]) (ht.2.trans hrπ)
    rw [Real.sq_sqrt Real.pi_pos.le] at htsq
    linarith

private lemma integral_cos_sq_div_two_le_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ t in (0 : ℝ)..r, Real.cos (t ^ 2 / 2) ≤ 1 := by
  have hle := intervalIntegral.integral_mono_on hr0
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (t ^ 2 / 2)).intervalIntegrable
      (μ := volume) 0 r)
    ((by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable (μ := volume) 0 r)
    fun t _ ↦ Real.cos_le_one (t ^ 2 / 2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle; linarith

private lemma integral_cos_sq_div_two_lt_two_of_Icc_one_sqrt_pi {r : ℝ}
    (hr1 : 1 ≤ r) (hrπ : r ≤ √π) :
    ∫ t in (0 : ℝ)..r, Real.cos (t ^ 2 / 2) < 2 := by
  have hcos : Continuous fun t : ℝ ↦ Real.cos (t ^ 2 / 2) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcos.intervalIntegrable (μ := volume) 0 1)
    (hcos.intervalIntegrable (μ := volume) 1 r)).symm
  have hI1 := integral_cos_sq_div_two_le_of_le_one zero_le_one le_rfl
  have hmono : ∫ t in (1 : ℝ)..r, Real.cos (t ^ 2 / 2) ≤
      ∫ t in (1 : ℝ)..r, t * Real.cos (t ^ 2 / 2) := by
    refine intervalIntegral.integral_mono_on hr1 (hcos.intervalIntegrable 1 r)
      ((by fun_prop : Continuous fun t : ℝ ↦ t * Real.cos (t ^ 2 / 2)).intervalIntegrable 1 r)
      fun t ht ↦ le_mul_of_one_le_left (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [sq_nonneg t, Real.pi_pos], ?_⟩) ht.1
    have htsq := sq_le_sq' (by linarith [ht.1]) (ht.2.trans hrπ)
    rw [Real.sq_sqrt Real.pi_pos.le] at htsq; linarith
  have hftc : ∫ t in (1 : ℝ)..r, t * Real.cos (t ^ 2 / 2) =
      Real.sin (r ^ 2 / 2) - Real.sin (1 / 2) := by
    convert intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      have hu : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact ((Real.hasDerivAt_sin (t ^ 2 / 2)).comp t hu).congr_deriv (mul_comm _ _))
      ((by fun_prop : Continuous fun t : ℝ ↦ t * Real.cos (t ^ 2 / 2)).intervalIntegrable 1 r)
      using 1
    norm_num
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  linarith [Real.sin_le_one (r ^ 2 / 2)]

private lemma abs_integral_even_of_neg {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t) (s : ℝ) :
    |∫ t in (0 : ℝ)..s, f t| = |∫ t in (0 : ℝ)..(-s), f t| := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) f
  simp_rw [heven, neg_zero] at hcomp
  rw [hcomp, intervalIntegral.integral_symm (-s) 0, abs_neg]

private lemma abs_integral_cos_sub_le {a b : ℝ} (hab : a ≤ b) {φ F w w' : ℝ → ℝ}
    (hF : ∀ t ∈ uIcc a b, HasDerivAt F (Real.cos (φ t) - Real.sin (φ t) * w' t) t)
    (hw : ∀ t ∈ uIcc a b, HasDerivAt w (w' t) t)
    (hw'_nonneg : ∀ t ∈ Icc a b, 0 ≤ w' t)
    (hF_cont : ContinuousOn (fun t ↦ Real.cos (φ t) - Real.sin (φ t) * w' t) (uIcc a b))
    (hw'_cont : ContinuousOn w' (uIcc a b)) (hφ_cont : ContinuousOn φ (uIcc a b)) :
    |(∫ t in a..b, Real.cos (φ t)) - (F b - F a)| ≤ w b - w a := by
  have hftc_F := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF_cont.intervalIntegrable
  have hftc_w := intervalIntegral.integral_eq_sub_of_hasDerivAt hw hw'_cont.intervalIntegrable
  have hrem_int : IntervalIntegrable (fun t ↦ Real.sin (φ t) * w' t) volume a b :=
    ((Real.continuous_sin.comp_continuousOn hφ_cont).mul hw'_cont).intervalIntegrable
  have hsub := intervalIntegral.integral_sub (a := a) (b := b) (μ := volume)
    (f := fun t ↦ Real.cos (φ t)) (g := fun t ↦ Real.sin (φ t) * w' t)
    (Real.continuous_cos.comp_continuousOn hφ_cont).intervalIntegrable hrem_int
  have hle := intervalIntegral.integral_mono_on hab hrem_int hw'_cont.intervalIntegrable
    fun t ht ↦ mul_le_of_le_one_left (hw'_nonneg t ht) (Real.sin_le_one _)
  have hge : -(w b - w a) ≤ ∫ t in a..b, Real.sin (φ t) * w' t := by
    rw [← hftc_w, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hab hw'_cont.intervalIntegrable.neg hrem_int
      fun t ht ↦ ?_
    change -w' t ≤ Real.sin (φ t) * w' t; rw [← neg_one_mul]
    exact mul_le_mul_of_nonneg_right (Real.neg_one_le_sin _) (hw'_nonneg t ht)
  rw [abs_le]; constructor <;> linarith

private lemma abs_integral_cos_sq_div_two_lt_two_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    |∫ t in (0 : ℝ)..r, Real.cos (t ^ 2 / 2)| < 2 := by
  have h1π := one_lt_sqrt_pi
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [abs_of_nonneg (integral_cos_sq_div_two_nonneg_of_le_sqrt_pi hr (hr1.trans h1π.le))]
    linarith [integral_cos_sq_div_two_le_of_le_one hr hr1]
  rcases le_or_gt r √π with hrπ | hrπ
  · rw [abs_of_nonneg (integral_cos_sq_div_two_nonneg_of_le_sqrt_pi hr hrπ)]
    exact integral_cos_sq_div_two_lt_two_of_Icc_one_sqrt_pi hr1.le hrπ
  · have hcos : Continuous fun t : ℝ ↦ Real.cos (t ^ 2 / 2) := by fun_prop
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcos.intervalIntegrable (μ := volume) 0 √π)
      (hcos.intervalIntegrable (μ := volume) √π r)).symm
    have hIπ_nonneg := integral_cos_sq_div_two_nonneg_of_le_sqrt_pi (Real.sqrt_nonneg π) le_rfl
    have hIπ_lt := integral_cos_sq_div_two_lt_two_of_Icc_one_sqrt_pi h1π.le le_rfl
    have hw'_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹ ^ 2) (uIcc √π r) :=
      uIcc_of_le hrπ.le ▸
        (ContinuousOn.inv₀ (continuousOn_id' _) fun t ht ↦ by dsimp; linarith [ht.1]).pow 2
    have htail := abs_integral_cos_sub_le hrπ.le
      (φ := fun t : ℝ ↦ t ^ 2 / 2) (F := fun u : ℝ ↦ Real.sin (u ^ 2 / 2) / u)
      (w := fun u : ℝ ↦ -u⁻¹) (w' := fun t : ℝ ↦ t⁻¹ ^ 2)
      (fun t ht ↦ by
        rw [uIcc_of_le hrπ.le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht.1
        have hu : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        refine (((Real.hasDerivAt_sin (t ^ 2 / 2)).comp t hu).congr_deriv (mul_comm _ _)).div
          (hasDerivAt_id t) ht_pos.ne' |>.congr_deriv ?_
        dsimp only [Function.comp_def, id_eq]; field_simp [ht_pos.ne'])
      (fun t ht ↦ by
        rw [uIcc_of_le hrπ.le] at ht
        convert (hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)).neg using 1; ring)
      (fun t _ ↦ sq_nonneg t⁻¹)
      (ContinuousOn.sub (by fun_prop)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (t ^ 2 / 2)).continuousOn.mul hw'_cont))
      hw'_cont (by fun_prop)
    rw [Real.sq_sqrt Real.pi_pos.le, Real.sin_pi_div_two, one_div] at htail
    have hr_pos : 0 < r := by linarith
    have hlead : |Real.sin (r ^ 2 / 2) / r| ≤ r⁻¹ := by
      rw [abs_div, abs_of_pos hr_pos, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hr_pos.le) (Real.abs_sin_le_one _)
    have htwo_div_lt : 2 * (√π)⁻¹ < 2 := by simpa [div_eq_mul_inv] using div_lt_self two_pos h1π
    rw [abs_lt]; constructor <;> linarith [(abs_le.mp htail).1, (abs_le.mp htail).2,
      (abs_le.mp hlead).1, (abs_le.mp hlead).2]

private lemma abs_integral_cos_sq_div_two_lt_two (s : ℝ) :
    |∫ t in (0 : ℝ)..s, Real.cos (t ^ 2 / 2)| < 2 := by
  rcases le_total 0 s with hs | hs
  · exact abs_integral_cos_sq_div_two_lt_two_of_nonneg hs
  · rw [abs_integral_even_of_neg (fun t ↦ by rw [neg_sq])]
    exact abs_integral_cos_sq_div_two_lt_two_of_nonneg (neg_nonneg.mpr hs)

/-- Global radial positivity of `shiftedEulerSpiral`: `0 < shiftedEulerSpiral s 0` for all
`s : ℝ`. -/
theorem shiftedEulerSpiral_fst_pos (s : ℝ) : 0 < shiftedEulerSpiral s 0 := by
  simp only [shiftedEulerSpiral_apply, eulerSpiral_apply, Matrix.cons_val_zero]
  linarith [(abs_lt.mp (abs_integral_cos_sq_div_two_lt_two s)).1]

/-- Parabolic-line characterization on `shiftedEulerSpiral`: `(0, u)` is a parabolic point for
every `u : ℝ`. -/
theorem isParabolicPoint_shiftedEulerSpiral_zero (u : ℝ) :
    IsParabolicPoint shiftedEulerSpiral 0 u :=
  fact_inflection_parabolic (shiftedEulerSpiral_fst_pos 0).ne'
    (hasUnitSpeedOn_shiftedEulerSpiral.deriv_ne_zero (mem_univ 0))
    (planarSignedCurvature_shiftedEulerSpiral 0) u

/-- Vanishing of `ParametricSurface.gaussCurvature` along the parabolic circle `s = 0` of
`surfaceOfRevolutionMap shiftedEulerSpiral`. -/
theorem gaussCurvature_shiftedEulerSpiral_zero (u : ℝ) :
    ParametricSurface.gaussCurvature (surfaceOfRevolutionMap shiftedEulerSpiral)
      (WithLp.toLp 2 ![0, u]) = 0 := by
  rw [← isParabolicPoint_iff_gaussCurvature_eq_zero
    ((contDiff_shiftedEulerSpiral.of_le (by norm_num)).contDiffAt)
    (shiftedEulerSpiral_fst_pos _).ne'
    (hasUnitSpeedOn_shiftedEulerSpiral.deriv_ne_zero (mem_univ _))]
  exact isParabolicPoint_shiftedEulerSpiral_zero u

private lemma gaussianCurvature_shiftedEulerSpiral_eq (s u : ℝ) :
    gaussianCurvature shiftedEulerSpiral s u =
      s * (Real.sin (s ^ 2 / 2) / shiftedEulerSpiral s 0) := by
  rw [gaussianCurvature_eq (shiftedEulerSpiral_fst_pos s).ne'
    (hasUnitSpeedOn_shiftedEulerSpiral.deriv_ne_zero (mem_univ s)),
    planarSignedCurvature_shiftedEulerSpiral,
    hasUnitSpeedOn_shiftedEulerSpiral s (mem_univ s), mul_one,
    (hasDerivAt_shiftedEulerSpiral s).deriv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Elliptic region (`0 < gaussianCurvature`) of the shifted Euler spiral surface of revolution
for `s ∈ Ioo 0 √(2 * π)`. -/
theorem gaussianCurvature_shiftedEulerSpiral_pos {s : ℝ} (hs : s ∈ Ioo 0 √(2 * π)) (u : ℝ) :
    0 < gaussianCurvature shiftedEulerSpiral s u := by
  rw [gaussianCurvature_shiftedEulerSpiral_eq]
  have hsq := sq_lt_sq' (by linarith [hs.1, Real.sqrt_nonneg (2 * π)]) hs.2
  rw [Real.sq_sqrt (by positivity)] at hsq
  exact mul_pos hs.1 (div_pos
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (sq_pos_of_ne_zero hs.1.ne') two_pos) (by linarith))
    (shiftedEulerSpiral_fst_pos s))

/-- Hyperbolic region (`gaussianCurvature < 0`) of the shifted Euler spiral surface of
revolution for `s ∈ Ioo (-√(2 * π)) 0`. -/
theorem gaussianCurvature_shiftedEulerSpiral_neg {s : ℝ} (hs : s ∈ Ioo (-√(2 * π)) 0) (u : ℝ) :
    gaussianCurvature shiftedEulerSpiral s u < 0 := by
  rw [gaussianCurvature_shiftedEulerSpiral_eq]
  have hsq := sq_lt_sq' hs.1 (by linarith [hs.2, Real.sqrt_nonneg (2 * π)])
  rw [Real.sq_sqrt (by positivity)] at hsq
  exact mul_neg_of_neg_of_pos hs.2 (div_pos
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (sq_pos_of_ne_zero hs.2.ne) two_pos) (by linarith))
    (shiftedEulerSpiral_fst_pos s))

private lemma gaussCurvature_shiftedEulerSpiral_eq (s u : ℝ) :
    ParametricSurface.gaussCurvature (surfaceOfRevolutionMap shiftedEulerSpiral)
      (WithLp.toLp 2 ![s, u]) = gaussianCurvature shiftedEulerSpiral s u :=
  gaussCurvature_surfaceOfRevolutionMap
    ((contDiff_shiftedEulerSpiral.of_le (by norm_num)).contDiffAt)
    (shiftedEulerSpiral_fst_pos _).ne'
    (hasUnitSpeedOn_shiftedEulerSpiral.deriv_ne_zero (mem_univ _))

/-- Positive `ParametricSurface.gaussCurvature` on the elliptic region `s ∈ Ioo 0 √(2 * π)` of
`surfaceOfRevolutionMap shiftedEulerSpiral`. -/
theorem gaussCurvature_shiftedEulerSpiral_pos {s : ℝ} (hs : s ∈ Ioo 0 √(2 * π)) (u : ℝ) :
    0 < ParametricSurface.gaussCurvature (surfaceOfRevolutionMap shiftedEulerSpiral)
      (WithLp.toLp 2 ![s, u]) :=
  gaussCurvature_shiftedEulerSpiral_eq s u ▸ gaussianCurvature_shiftedEulerSpiral_pos hs u

/-- Negative `ParametricSurface.gaussCurvature` on the hyperbolic region `s ∈ Ioo (-√(2 * π)) 0`
of `surfaceOfRevolutionMap shiftedEulerSpiral`. -/
theorem gaussCurvature_shiftedEulerSpiral_neg {s : ℝ} (hs : s ∈ Ioo (-√(2 * π)) 0) (u : ℝ) :
    ParametricSurface.gaussCurvature (surfaceOfRevolutionMap shiftedEulerSpiral)
      (WithLp.toLp 2 ![s, u]) < 0 :=
  gaussCurvature_shiftedEulerSpiral_eq s u ▸ gaussianCurvature_shiftedEulerSpiral_neg hs u

private lemma hasNoInflectionsOn_shiftedEulerSpiral_pos :
    HasNoInflectionsOn shiftedEulerSpiral (Ioi 0) :=
  hasNoInflectionsOn_iff.mpr fun s hs ↦ by
    rw [planarSignedCurvature_shiftedEulerSpiral]; exact ne_of_gt hs

private lemma hasNoInflectionsOn_shiftedEulerSpiral_neg :
    HasNoInflectionsOn shiftedEulerSpiral (Iio 0) :=
  hasNoInflectionsOn_iff.mpr fun s hs ↦ by
    rw [planarSignedCurvature_shiftedEulerSpiral]; exact ne_of_lt hs

private lemma tangentialAngle_shiftedEulerSpiral_eq (c s : ℝ) :
    tangentialAngle shiftedEulerSpiral c s = s ^ 2 / 2 - c ^ 2 / 2 := by
  rw [tangentialAngle_def]
  simp_rw [planarSignedCurvature_shiftedEulerSpiral]
  rw [← tangentialAngle_eulerSpiral_eq c s, tangentialAngle_def]
  simp_rw [planarSignedCurvature_eulerSpiral]

/-- Regularity (`normalCross ≠ 0`) of the tangential-angle surface parametrization of
`shiftedEulerSpiral` on `Ioi 0` for any base point `c ∈ Ioi 0`. -/
theorem normalCross_surfaceOfRevolutionAngle_shiftedEulerSpiral_Ioi {c θ : ℝ} (hc : c ∈ Ioi 0)
    (hθ : θ ∈ tangentialAngle shiftedEulerSpiral c '' Ioi 0) (u : ℝ) :
    ParametricSurface.normalCross
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          surfaceOfRevolutionAngle shiftedEulerSpiral c (Ioi 0) (q 0) (q 1))
        (WithLp.toLp 2 ![θ, u]) ≠ 0 :=
  normalCross_surfaceOfRevolutionAngle_ne_zero isOpen_Ioi (convex_Ioi 0) hc
    ((contDiff_shiftedEulerSpiral.of_le (by norm_num)).contDiffOn)
    (fun s _ ↦ hasUnitSpeedOn_shiftedEulerSpiral s (mem_univ s))
    hasNoInflectionsOn_shiftedEulerSpiral_pos hθ (shiftedEulerSpiral_fst_pos _).ne' u

/-- Regularity (`normalCross ≠ 0`) of the tangential-angle surface parametrization of
`shiftedEulerSpiral` on `Iio 0` for any base point `c ∈ Iio 0`. -/
theorem normalCross_surfaceOfRevolutionAngle_shiftedEulerSpiral_Iio {c θ : ℝ} (hc : c ∈ Iio 0)
    (hθ : θ ∈ tangentialAngle shiftedEulerSpiral c '' Iio 0) (u : ℝ) :
    ParametricSurface.normalCross
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          surfaceOfRevolutionAngle shiftedEulerSpiral c (Iio 0) (q 0) (q 1))
        (WithLp.toLp 2 ![θ, u]) ≠ 0 :=
  normalCross_surfaceOfRevolutionAngle_ne_zero isOpen_Iio (convex_Iio 0) hc
    ((contDiff_shiftedEulerSpiral.of_le (by norm_num)).contDiffOn)
    (fun s _ ↦ hasUnitSpeedOn_shiftedEulerSpiral s (mem_univ s))
    hasNoInflectionsOn_shiftedEulerSpiral_neg hθ (shiftedEulerSpiral_fst_pos _).ne' u

private lemma deriv_norm_sq_deriv_theta_shiftedEulerSpiral_of_mem {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {c θ : ℝ} (hc : c ∈ J)
    (hno : HasNoInflectionsOn shiftedEulerSpiral J)
    (hθ : θ ∈ tangentialAngle shiftedEulerSpiral c '' J) (u : ℝ) :
    deriv (fun φ ↦
        ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral c J ψ u) φ‖ ^ 2) θ =
      -(1 / (2 * (θ + c ^ 2 / 2) ^ 2)) := by
  rw [deriv_norm_sq_deriv_theta_surfaceOfRevolution hJ_open hJ_conv hc
    ((contDiff_shiftedEulerSpiral.of_le (by norm_num)).contDiffOn)
    (fun s _ ↦ hasUnitSpeedOn_shiftedEulerSpiral s (mem_univ s)) hno hθ u]
  set s := arcLengthOfAngle shiftedEulerSpiral c J θ
  have hsJ := arcLengthOfAngle_mem_of_mem_image hθ
  have hdκ : deriv (fun t ↦ principalCurvature₁ shiftedEulerSpiral t u) s = 1 := by
    rw [(EventuallyEq.of_eq (funext fun t ↦ by
      rw [principalCurvature₁_eq (hasUnitSpeedOn_shiftedEulerSpiral.deriv_ne_zero (mem_univ t)),
        planarSignedCurvature_shiftedEulerSpiral]; rfl) :
      (fun t ↦ principalCurvature₁ shiftedEulerSpiral t u) =ᶠ[𝓝 s] id).deriv_eq, deriv_id]
  rw [principalCurvature₁_eq (hasUnitSpeedOn_shiftedEulerSpiral.deriv_ne_zero (mem_univ s)),
    planarSignedCurvature_shiftedEulerSpiral, hdκ]
  have hangle := tangentialAngle_arcLengthOfAngle hθ
  rw [tangentialAngle_shiftedEulerSpiral_eq c s] at hangle
  have hs_sq : s ^ 2 = 2 * (θ + c ^ 2 / 2) := by linarith
  have hs_ne : s ≠ 0 := by simpa [planarSignedCurvature_shiftedEulerSpiral] using hno s hsJ
  have hsum_ne : θ + c ^ 2 / 2 ≠ 0 := fun h0 ↦
    hs_ne (sq_eq_zero_iff.mp (by rw [h0, mul_zero] at hs_sq; exact hs_sq))
  rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]; field_simp [hsum_ne]

/-- Instantiation of `deriv_norm_sq_deriv_theta_surfaceOfRevolution` on `shiftedEulerSpiral` over
`Ioi 0` for any base point `c ∈ Ioi 0`. -/
theorem deriv_norm_sq_deriv_theta_shiftedEulerSpiral_Ioi {c θ : ℝ} (hc : c ∈ Ioi 0)
    (hθ : θ ∈ tangentialAngle shiftedEulerSpiral c '' Ioi 0) (u : ℝ) :
    deriv (fun φ ↦
        ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral c (Ioi 0) ψ u) φ‖ ^ 2) θ =
      -(1 / (2 * (θ + c ^ 2 / 2) ^ 2)) :=
  deriv_norm_sq_deriv_theta_shiftedEulerSpiral_of_mem isOpen_Ioi (convex_Ioi 0) hc
    hasNoInflectionsOn_shiftedEulerSpiral_pos hθ u

/-- Instantiation of `deriv_norm_sq_deriv_theta_surfaceOfRevolution` on `shiftedEulerSpiral` over
`Iio 0` for any base point `c ∈ Iio 0`. -/
theorem deriv_norm_sq_deriv_theta_shiftedEulerSpiral_Iio {c θ : ℝ} (hc : c ∈ Iio 0)
    (hθ : θ ∈ tangentialAngle shiftedEulerSpiral c '' Iio 0) (u : ℝ) :
    deriv (fun φ ↦
        ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral c (Iio 0) ψ u) φ‖ ^ 2) θ =
      -(1 / (2 * (θ + c ^ 2 / 2) ^ 2)) :=
  deriv_norm_sq_deriv_theta_shiftedEulerSpiral_of_mem isOpen_Iio (convex_Iio 0) hc
    hasNoInflectionsOn_shiftedEulerSpiral_neg hθ u

private lemma surfaceOfRevolutionAngle_shiftedEulerSpiral_branch_ev {J : Set ℝ} {σ θ : ℝ}
    (hσ : σ ^ 2 = 1) (hθ : 0 < θ) (u : ℝ)
    (hinj : ∀ c : ℝ, Set.InjOn (tangentialAngle shiftedEulerSpiral c) J)
    (hmem : ∀ v : ℝ, 0 < v → σ * √(2 * v) ∈ J) :
    (fun q : EuclideanSpace ℝ (Fin 2) ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral 0 J (q 0) (q 1)) =ᶠ[𝓝 (WithLp.toLp 2 ![θ, u])]
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral σ J (q 0) (q 1)) ∘
        fun q : EuclideanSpace ℝ (Fin 2) ↦ q - WithLp.toLp 2 ![1 / 2, 0] := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < q 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  filter_upwards [hopen.mem_nhds (by simpa using hθ)] with q (hq : 0 < q 0)
  set s := σ * √(2 * q 0)
  have hs : s ∈ J := hmem (q 0) hq
  have hsq : s ^ 2 / 2 = q 0 := by rw [mul_pow, hσ, one_mul, Real.sq_sqrt (by linarith)]; ring
  have harc : arcLengthOfAngle shiftedEulerSpiral 0 J (q 0) =
      arcLengthOfAngle shiftedEulerSpiral σ J (q 0 - 1 / 2) := by
    rw [arcLengthOfAngle_def, arcLengthOfAngle_def]
    nth_rw 1 [← show tangentialAngle shiftedEulerSpiral 0 s = q 0 by
      rw [tangentialAngle_shiftedEulerSpiral_eq 0 s]; linarith]
    nth_rw 1 [← show tangentialAngle shiftedEulerSpiral σ s = q 0 - 1 / 2 by
      rw [tangentialAngle_shiftedEulerSpiral_eq σ s, hsq, hσ]]
    exact (hinj 0).leftInvOn_invFunOn hs |>.trans ((hinj σ).leftInvOn_invFunOn hs).symm
  simp only [Function.comp_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero]
  rw [surfaceOfRevolutionAngle_def, surfaceOfRevolutionAngle_def, harc]

private lemma surfaceOfRevolutionAngle_shiftedEulerSpiral_pos_ev {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    (fun q : EuclideanSpace ℝ (Fin 2) ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral 0 (Ioi 0) (q 0) (q 1)) =ᶠ[𝓝 (WithLp.toLp 2
          ![θ, u])]
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral 1 (Ioi 0) (q 0) (q 1)) ∘
        fun q : EuclideanSpace ℝ (Fin 2) ↦ q - WithLp.toLp 2 ![1 / 2, 0] :=
  surfaceOfRevolutionAngle_shiftedEulerSpiral_branch_ev (by norm_num : (1 : ℝ) ^ 2 = 1) hθ u
    (fun _ ↦ StrictMonoOn.injOn fun _ hx _ hy _ ↦ by
      rw [tangentialAngle_shiftedEulerSpiral_eq, tangentialAngle_shiftedEulerSpiral_eq]
      nlinarith [hx.out, hy.out]) fun _ _ ↦ by simpa using Real.sqrt_pos.mpr (by linarith)

private lemma surfaceOfRevolutionAngle_shiftedEulerSpiral_neg_ev {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    (fun q : EuclideanSpace ℝ (Fin 2) ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral 0 (Iio 0) (q 0) (q 1)) =ᶠ[𝓝 (WithLp.toLp 2
          ![θ, u])]
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral (-1) (Iio 0) (q 0) (q 1)) ∘
        fun q : EuclideanSpace ℝ (Fin 2) ↦ q - WithLp.toLp 2 ![1 / 2, 0] :=
  surfaceOfRevolutionAngle_shiftedEulerSpiral_branch_ev (by norm_num : (-1 : ℝ) ^ 2 = 1) hθ u
    (fun _ ↦ StrictAntiOn.injOn fun _ hx _ hy _ ↦ by
      rw [tangentialAngle_shiftedEulerSpiral_eq, tangentialAngle_shiftedEulerSpiral_eq]
      nlinarith [hx.out, hy.out])
    fun _ _ ↦ by simpa using neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))

private lemma normalCross_shiftedEulerSpiral_zero_branch {J : Set ℝ} {σ θ u : ℝ}
    (hJ_open : IsOpen J) (hJ_conv : Convex ℝ J) (hσJ : σ ∈ J)
    (hno : HasNoInflectionsOn shiftedEulerSpiral J)
    (hϑ1 : θ - 1 / 2 ∈ tangentialAngle shiftedEulerSpiral σ '' J)
    (hev : (fun q : EuclideanSpace ℝ (Fin 2) ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral 0 J (q 0) (q 1)) =ᶠ[𝓝 (WithLp.toLp 2 ![θ, u])]
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral σ J (q 0) (q 1)) ∘
        fun q : EuclideanSpace ℝ (Fin 2) ↦ q - WithLp.toLp 2 ![1 / 2, 0])
    (hnc1 : ParametricSurface.normalCross (fun q : EuclideanSpace ℝ (Fin 2) ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral σ J (q 0) (q 1))
        (WithLp.toLp 2 ![θ - 1 / 2, u]) ≠ 0) :
    ParametricSurface.normalCross
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          surfaceOfRevolutionAngle shiftedEulerSpiral 0 J (q 0) (q 1))
        (WithLp.toLp 2 ![θ, u]) ≠ 0 := by
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ, u]
  set τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ q - WithLp.toLp 2 ![1 / 2, 0]
  set φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ WithLp.toLp 2 ![arcLengthOfAngle shiftedEulerSpiral σ J (q 0), q 1]
  have hτp : τ p = WithLp.toLp 2 ![θ - 1 / 2, u] := by ext i; fin_cases i <;> simp [p, τ]
  have hψd := hasDerivAt_arcLengthOfAngle hJ_open hJ_conv hσJ
    ((contDiff_shiftedEulerSpiral.of_le (by norm_num)).contDiffOn)
    (fun s _ ↦ hasUnitSpeedOn_shiftedEulerSpiral.isRegularCurveOn s (mem_univ s)) hno hϑ1
  have hφd : DifferentiableAt ℝ φ (τ p) := differentiableAt_fin2_toLp_ex (by
    convert hψd.differentiableAt.comp (τ p)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt using 1; rfl)
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt
  have hσd := (hasFDerivAt_surfaceOfRevolutionMap (p := φ (τ p))
    ((contDiff_shiftedEulerSpiral.of_le (by norm_num : (2 : ℕ∞) ≤ ∞)).contDiffAt.differentiableAt
      (by norm_num))).differentiableAt
  rw [show ParametricSurface.normalCross (fun q : EuclideanSpace ℝ (Fin 2) ↦
      surfaceOfRevolutionAngle shiftedEulerSpiral 0 J (q 0) (q 1)) p =
      ParametricSurface.normalCross ((surfaceOfRevolutionMap shiftedEulerSpiral ∘ φ) ∘ τ) p by
      simp only [ParametricSurface.normalCross_def, ParametricSurface.paramTangent_def,
        hev.fderiv_eq]; rfl,
    ParametricSurface.normalCross_comp (hσd.comp (τ p) hφd) (differentiableAt_id.sub_const _),
    show (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ τ p)).det = 1 by
      rw [fderiv_sub_const, fderiv_fun_id]
      change (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis LinearMap.id).det = 1
      rw [LinearMap.toMatrix_id, Matrix.det_one],
    one_smul, hτp]
  exact hnc1

private lemma deriv_norm_sq_shiftedEulerSpiral_zero_branch {J : Set ℝ} {σ θ : ℝ}
    (hθ : 0 < θ) (u : ℝ)
    (hev : ∀ φ : ℝ, 0 < φ →
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
          surfaceOfRevolutionAngle shiftedEulerSpiral 0 J (q 0) (q 1)) =ᶠ[𝓝 (WithLp.toLp 2 ![φ, u])]
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          surfaceOfRevolutionAngle shiftedEulerSpiral σ J (q 0) (q 1)) ∘
          fun q : EuclideanSpace ℝ (Fin 2) ↦ q - WithLp.toLp 2 ![1 / 2, 0])
    (hderiv1 : deriv (fun φ ↦ ‖deriv (fun ψ ↦
        surfaceOfRevolutionAngle shiftedEulerSpiral σ J ψ u) φ‖ ^ 2) (θ - 1 / 2) =
      -(1 / (2 * θ ^ 2))) :
    deriv (fun φ ↦
        ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral 0 J ψ u) φ‖ ^ 2) θ =
      -(1 / (2 * θ ^ 2)) := by
  have h2 : (fun φ ↦ ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral 0 J ψ u) φ‖ ^ 2)
      =ᶠ[𝓝 θ] fun φ ↦
        ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral σ J ψ u) (φ - 1 / 2)‖ ^ 2 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hθ : θ ∈ Ioi (0 : ℝ)))
      fun φ (hφ : φ ∈ Ioi (0 : ℝ)) ↦ by
        have h1 : (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral 0 J ψ u) =ᶠ[𝓝 φ]
            fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral σ J (ψ - 1 / 2) u :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hφ) fun ψ (hψ : ψ ∈ Ioi (0 : ℝ)) ↦ by
            simpa using (hev ψ hψ).self_of_nhds
        dsimp only
        rw [h1.deriv_eq, deriv_comp_sub_const
          (f := fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral σ J ψ u)]
  rw [h2.deriv_eq, deriv_comp_sub_const
    (f := fun α ↦ ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral σ J ψ u) α‖ ^ 2),
    hderiv1]

private lemma mem_image_tangentialAngle_shiftedEulerSpiral_one {θ : ℝ} (hθ : 0 < θ) :
    θ - 1 / 2 ∈ tangentialAngle shiftedEulerSpiral 1 '' Ioi 0 :=
  ⟨√(2 * θ), Real.sqrt_pos.mpr (by linarith), by
    rw [tangentialAngle_shiftedEulerSpiral_eq, Real.sq_sqrt (by linarith)]; ring⟩

private lemma mem_image_tangentialAngle_shiftedEulerSpiral_neg_one {θ : ℝ} (hθ : 0 < θ) :
    θ - 1 / 2 ∈ tangentialAngle shiftedEulerSpiral (-1) '' Iio 0 :=
  ⟨-√(2 * θ), neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith)), by
    rw [tangentialAngle_shiftedEulerSpiral_eq, neg_sq, Real.sq_sqrt (by linarith)]; ring⟩

/-- Regularity (`normalCross ≠ 0`) of the tangential-angle surface parametrization of
`shiftedEulerSpiral` on `Ioi 0` based at `c = 0` for `0 < θ`. -/
theorem normalCross_surfaceOfRevolutionAngle_shiftedEulerSpiral_pos {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    ParametricSurface.normalCross
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          surfaceOfRevolutionAngle shiftedEulerSpiral 0 (Ioi 0) (q 0) (q 1))
        (WithLp.toLp 2 ![θ, u]) ≠ 0 :=
  normalCross_shiftedEulerSpiral_zero_branch isOpen_Ioi (convex_Ioi 0)
    (by norm_num) hasNoInflectionsOn_shiftedEulerSpiral_pos
    (mem_image_tangentialAngle_shiftedEulerSpiral_one hθ)
    (surfaceOfRevolutionAngle_shiftedEulerSpiral_pos_ev hθ u)
    (normalCross_surfaceOfRevolutionAngle_shiftedEulerSpiral_Ioi (by norm_num)
      (mem_image_tangentialAngle_shiftedEulerSpiral_one hθ) u)

/-- Regularity (`normalCross ≠ 0`) of the tangential-angle surface parametrization of
`shiftedEulerSpiral` on `Iio 0` based at `c = 0` for `0 < θ`. -/
theorem normalCross_surfaceOfRevolutionAngle_shiftedEulerSpiral_neg {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    ParametricSurface.normalCross
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          surfaceOfRevolutionAngle shiftedEulerSpiral 0 (Iio 0) (q 0) (q 1))
        (WithLp.toLp 2 ![θ, u]) ≠ 0 :=
  normalCross_shiftedEulerSpiral_zero_branch isOpen_Iio (convex_Iio 0)
    (by norm_num) hasNoInflectionsOn_shiftedEulerSpiral_neg
    (mem_image_tangentialAngle_shiftedEulerSpiral_neg_one hθ)
    (surfaceOfRevolutionAngle_shiftedEulerSpiral_neg_ev hθ u)
    (normalCross_surfaceOfRevolutionAngle_shiftedEulerSpiral_Iio (by norm_num)
      (mem_image_tangentialAngle_shiftedEulerSpiral_neg_one hθ) u)

/-- Speed-variation derivative identity on `shiftedEulerSpiral` over `Ioi 0` based at `c = 0`. -/
theorem deriv_norm_sq_deriv_theta_shiftedEulerSpiral_pos {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    deriv (fun φ ↦
        ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral 0 (Ioi 0) ψ u) φ‖ ^ 2) θ =
      -(1 / (2 * θ ^ 2)) := by
  refine deriv_norm_sq_shiftedEulerSpiral_zero_branch hθ u
    (fun φ hφ ↦ surfaceOfRevolutionAngle_shiftedEulerSpiral_pos_ev hφ u) ?_
  rw [deriv_norm_sq_deriv_theta_shiftedEulerSpiral_Ioi (by norm_num)
    (mem_image_tangentialAngle_shiftedEulerSpiral_one hθ) u]; norm_num

/-- Speed-variation derivative identity on `shiftedEulerSpiral` over `Iio 0` based at `c = 0`. -/
theorem deriv_norm_sq_deriv_theta_shiftedEulerSpiral_neg {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    deriv (fun φ ↦
        ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedEulerSpiral 0 (Iio 0) ψ u) φ‖ ^ 2) θ =
      -(1 / (2 * θ ^ 2)) := by
  refine deriv_norm_sq_shiftedEulerSpiral_zero_branch hθ u
    (fun φ hφ ↦ surfaceOfRevolutionAngle_shiftedEulerSpiral_neg_ev hφ u) ?_
  rw [deriv_norm_sq_deriv_theta_shiftedEulerSpiral_Iio (by norm_num)
    (mem_image_tangentialAngle_shiftedEulerSpiral_neg_one hθ) u]; norm_num

end ShiftedEulerSurfaceExample

/-! ### Section 4: Shifted `κ(s) = 1 + s²` Surface of Revolution and Formula Discrepancy -/

section ShiftedCubicSurfaceAndErratum

/-- The shifted unit-speed profile curve `s ↦ ((∫ t in 0..s, cos(t + t³/3)) + 2, ∫ t in 0..s,
sin(t + t³/3))` with signed curvature `κ(s) = 1 + s²`. -/
noncomputable def shiftedCubicSpiral (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(∫ t in (0 : ℝ)..s, Real.cos (t + t ^ 3 / 3)) + 2,
    ∫ t in (0 : ℝ)..s, Real.sin (t + t ^ 3 / 3)]

/-- Definitional unfolding of `shiftedCubicSpiral`. -/
theorem shiftedCubicSpiral_def (s : ℝ) :
    shiftedCubicSpiral s =
      WithLp.toLp 2 ![(∫ t in (0 : ℝ)..s, Real.cos (t + t ^ 3 / 3)) + 2,
        ∫ t in (0 : ℝ)..s, Real.sin (t + t ^ 3 / 3)] := rfl

/-- Coordinate evaluation of `shiftedCubicSpiral`. -/
@[simp, grind =]
theorem shiftedCubicSpiral_apply (s : ℝ) (i : Fin 2) :
    shiftedCubicSpiral s i =
      ![(∫ t in (0 : ℝ)..s, Real.cos (t + t ^ 3 / 3)) + 2,
        ∫ t in (0 : ℝ)..s, Real.sin (t + t ^ 3 / 3)] i := rfl

/-- Smoothness (`C^∞`) of `shiftedCubicSpiral` on `ℝ`. -/
theorem contDiff_shiftedCubicSpiral : ContDiff ℝ ∞ shiftedCubicSpiral := by
  rw [← contDiffOn_univ, funext shiftedCubicSpiral_def]
  exact contDiffOn_fin2_toLp_ex
    ((contDiffOn_intervalIntegral_top isOpen_univ convex_univ (mem_univ 0)
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦ Real.cos (t + t ^ 3 / 3)).contDiffOn).add
      contDiffOn_const)
    (contDiffOn_intervalIntegral_top isOpen_univ convex_univ (mem_univ 0)
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦ Real.sin (t + t ^ 3 / 3)).contDiffOn)

/-- Derivative of `shiftedCubicSpiral` at `s : ℝ`: `(cos(s + s³/3), sin(s + s³/3))`. -/
theorem hasDerivAt_shiftedCubicSpiral (s : ℝ) :
    HasDerivAt shiftedCubicSpiral
      (WithLp.toLp 2 ![Real.cos (s + s ^ 3 / 3), Real.sin (s + s ^ 3 / 3)]) s := by
  rw [funext shiftedCubicSpiral_def]
  exact hasDerivAt_fin2_toLp_ex
    ((hasStrictDerivAt_intervalIntegral_of_continuousOn isOpen_univ convex_univ (mem_univ 0)
      (mem_univ s) (by fun_prop : Continuous fun t : ℝ ↦
        Real.cos (t + t ^ 3 / 3)).continuousOn).hasDerivAt.add_const 2)
    (hasStrictDerivAt_intervalIntegral_of_continuousOn isOpen_univ convex_univ (mem_univ 0)
      (mem_univ s) (by fun_prop : Continuous fun t : ℝ ↦
        Real.sin (t + t ^ 3 / 3)).continuousOn).hasDerivAt

/-- `shiftedCubicSpiral` has unit speed (`HasUnitSpeedOn shiftedCubicSpiral univ`). -/
theorem hasUnitSpeedOn_shiftedCubicSpiral : HasUnitSpeedOn shiftedCubicSpiral univ := by
  rw [hasUnitSpeedOn_iff]; intro s _; rw [(hasDerivAt_shiftedCubicSpiral s).deriv]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_sq_fin2_ex]; simp [Real.cos_sq_add_sin_sq]

/-- Planar signed curvature of `shiftedCubicSpiral` at `s : ℝ` equals `1 + s ^ 2`. -/
theorem planarSignedCurvature_shiftedCubicSpiral (s : ℝ) :
    EuclideanGeometry.planarSignedCurvature shiftedCubicSpiral s = 1 + s ^ 2 := by
  set u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦
    one_ne_zero (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h : (1 : ℝ) = 0)
  have hcurv := EuclideanGeometry.planarSignedCurvature_eq_deriv_angle_div_norm
    (EventuallyEq.of_eq (funext fun t ↦ by
      rw [(hasDerivAt_shiftedCubicSpiral t).deriv, one_smul, planarRot_apply_basisZero_ex]) :
      deriv shiftedCubicSpiral =ᶠ[𝓝 s]
        fun t : ℝ ↦ (1 : ℝ) • EuclideanGeometry.planarRot (t + t ^ 3 / 3) u₀)
    (differentiableAt_const (1 : ℝ))
    (differentiableAt_id.add ((differentiableAt_id.pow 3).div_const 3)) zero_lt_one hu₀_ne
  rw [hcurv, (show HasDerivAt (fun t : ℝ ↦ t + t ^ 3 / 3) (1 + s ^ 2) s by
    convert (hasDerivAt_id' s).add ((hasDerivAt_pow 3 s).div_const 3) using 1; ring).deriv,
    hasUnitSpeedOn_shiftedCubicSpiral s (mem_univ s), div_one]

/-- `shiftedCubicSpiral` has no inflections on `univ`. -/
theorem hasNoInflectionsOn_shiftedCubicSpiral : HasNoInflectionsOn shiftedCubicSpiral univ :=
  hasNoInflectionsOn_iff.mpr fun s _ ↦ by
    rw [planarSignedCurvature_shiftedCubicSpiral]; positivity

private lemma abs_integral_cos_cubic_le_one_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    |∫ t in (0 : ℝ)..r, Real.cos (t + t ^ 3 / 3)| ≤ 1 := by
  have hden : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := fun t ↦ by
    convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t) using 1; ring
  have htail := abs_integral_cos_sub_le hr
    (φ := fun t : ℝ ↦ t + t ^ 3 / 3) (F := fun u : ℝ ↦ Real.sin (u + u ^ 3 / 3) / (1 + u ^ 2))
    (w := fun u : ℝ ↦ -(1 + u ^ 2)⁻¹) (w' := fun t : ℝ ↦ 2 * t / (1 + t ^ 2) ^ 2)
    (fun t _ ↦ by
      have hangle : HasDerivAt (fun u : ℝ ↦ u + u ^ 3 / 3) (1 + t ^ 2) t := by
        convert (hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
      have hnum := ((Real.hasDerivAt_sin (t + t ^ 3 / 3)).comp
        (h := fun u : ℝ ↦ u + u ^ 3 / 3) t hangle).congr_deriv (mul_comm _ _)
      have hden_ne : 1 + t ^ 2 ≠ 0 := by positivity
      refine (hnum.div (hden t) hden_ne).congr_deriv ?_
      dsimp only [Function.comp_def]; field_simp [hden_ne])
    (fun t _ ↦ by convert ((hden t).inv (by positivity)).neg using 1; ring)
    (fun t ht ↦ div_nonneg (mul_nonneg zero_le_two ht.1) (sq_nonneg _))
    (ContinuousOn.sub (by fun_prop)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (t + t ^ 3 / 3)).continuousOn.mul
        (ContinuousOn.div (f := fun t : ℝ ↦ 2 * t) (g := fun t : ℝ ↦ (1 + t ^ 2) ^ 2)
          (by fun_prop) (by fun_prop) fun _ _ ↦ by positivity)))
    (ContinuousOn.div (f := fun t : ℝ ↦ 2 * t) (g := fun t : ℝ ↦ (1 + t ^ 2) ^ 2)
      (by fun_prop) (by fun_prop) fun _ _ ↦ by positivity)
    (by fun_prop)
  rw [show Real.sin ((0 : ℝ) + 0 ^ 3 / 3) / (1 + 0 ^ 2) = 0 by simp, sub_zero,
    show -((1 + (0 : ℝ) ^ 2)⁻¹) = -1 by norm_num] at htail
  have hlead : |Real.sin (r + r ^ 3 / 3) / (1 + r ^ 2)| ≤ (1 + r ^ 2)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + r ^ 2), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  rw [abs_le]; constructor <;> linarith [(abs_le.mp htail).1, (abs_le.mp htail).2,
    (abs_le.mp hlead).1, (abs_le.mp hlead).2]

private lemma abs_integral_cos_cubic_le_one (s : ℝ) :
    |∫ t in (0 : ℝ)..s, Real.cos (t + t ^ 3 / 3)| ≤ 1 := by
  rcases le_total 0 s with hs | hs
  · exact abs_integral_cos_cubic_le_one_of_nonneg hs
  · rw [abs_integral_even_of_neg fun t ↦ by
      rw [show -t + (-t) ^ 3 / 3 = -(t + t ^ 3 / 3) by ring, Real.cos_neg]]
    exact abs_integral_cos_cubic_le_one_of_nonneg (neg_nonneg.mpr hs)

/-- Global radial lower bound `1 ≤ shiftedCubicSpiral s 0` for all `s : ℝ`. -/
theorem one_le_shiftedCubicSpiral_fst (s : ℝ) : 1 ≤ shiftedCubicSpiral s 0 := by
  simp only [shiftedCubicSpiral_apply, Matrix.cons_val_zero]
  linarith [(abs_le.mp (abs_integral_cos_cubic_le_one s)).1]

/-- Global radial positivity `0 < shiftedCubicSpiral s 0` for all `s : ℝ`. -/
theorem shiftedCubicSpiral_fst_pos (s : ℝ) : 0 < shiftedCubicSpiral s 0 := by
  linarith [one_le_shiftedCubicSpiral_fst s]

/-- Vertex characterization of `shiftedCubicSpiral`: `s = 0` is the unique vertex point. -/
theorem isVertexPoint_shiftedCubicSpiral (s : ℝ) :
    IsVertexPoint shiftedCubicSpiral s ↔ s = 0 := by
  have hdκ : deriv (EuclideanGeometry.planarSignedCurvature shiftedCubicSpiral) s = 2 * s := by
    rw [(EventuallyEq.of_eq (funext planarSignedCurvature_shiftedCubicSpiral) :
      EuclideanGeometry.planarSignedCurvature shiftedCubicSpiral =ᶠ[𝓝 s] _).deriv_eq]
    exact (show HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * s) s by
      convert (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s) using 1; ring).deriv
  rw [isVertexPoint_iff,
    and_iff_right (hasUnitSpeedOn_shiftedCubicSpiral.deriv_ne_zero (mem_univ s)), hdκ]; simp

/-- Ridge-line characterization on `shiftedCubicSpiral`: `(s, u)` is a ridge point if and only
if `s = 0` (via `fact_vertex_ridge`). -/
theorem isRidgePoint_shiftedCubicSpiral (s u : ℝ) :
    IsRidgePoint shiftedCubicSpiral s u ↔ s = 0 := by
  rw [← fact_vertex_ridge isOpen_univ (mem_univ s)
    hasUnitSpeedOn_shiftedCubicSpiral.isRegularCurveOn u, isVertexPoint_shiftedCubicSpiral]

private lemma tangentialAngle_shiftedCubicSpiral_eq (c s : ℝ) :
    tangentialAngle shiftedCubicSpiral c s = (s + s ^ 3 / 3) - (c + c ^ 3 / 3) := by
  rw [tangentialAngle_def]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
    rw [planarSignedCurvature_shiftedCubicSpiral]
    convert (hasDerivAt_id' t).add ((hasDerivAt_pow 3 t).div_const 3) using 1; ring)
    (ContinuousOn.congr (f := fun t : ℝ ↦ 1 + t ^ 2) (by fun_prop)
      fun t _ ↦ planarSignedCurvature_shiftedCubicSpiral t).intervalIntegrable

/-- Tangential angle of `shiftedCubicSpiral` based at `0`: `θ(s) = s + s³ / 3`. -/
theorem tangentialAngle_shiftedCubicSpiral (s : ℝ) :
    tangentialAngle shiftedCubicSpiral 0 s = s + s ^ 3 / 3 := by
  rw [tangentialAngle_shiftedCubicSpiral_eq 0 s]; ring

private lemma sqrt_nine_sq_add_four_gt_ex (θ : ℝ) : |3 * θ| < √(9 * θ ^ 2 + 4) :=
  abs_lt.mpr (abs_lt_of_sq_lt_sq'
    (by rw [Real.sq_sqrt (by positivity)]; nlinarith) (Real.sqrt_nonneg _))

private lemma example27Radius_cubic_eq (θ : ℝ) :
    example27Radius θ + (1 / 3 : ℝ) * example27Radius θ ^ 3 = θ := by
  set q := √(9 * θ ^ 2 + 4) - 3 * θ
  have hq_pos : 0 < q :=
    sub_pos.mpr ((le_abs_self (3 * θ)).trans_lt (sqrt_nine_sq_add_four_gt_ex θ))
  set a : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  set b : ℝ := q ^ (1 / 3 : ℝ)
  have ha_pos := Real.rpow_pos_of_pos two_pos (1 / 3)
  have hb_pos := Real.rpow_pos_of_pos hq_pos (1 / 3)
  have hrpow2 : ∀ {x : ℝ}, 0 < x → x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 := fun hx ↦ by
    rw [show (2 / 3 : ℝ) = 1 / 3 + 1 / 3 by norm_num, Real.rpow_add hx, sq]
  have ha3 : a ^ 3 = 2 := by rw [← Real.rpow_natCast a 3, ← Real.rpow_mul two_pos.le]; norm_num
  have hb3 : b ^ 3 = q := by rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hq_pos.le]; norm_num
  have hr_eq : example27Radius θ = a / b - b / a := by
    rw [example27Radius_def]
    change -(a * q ^ (2 / 3 : ℝ) - 2) / ((2 : ℝ) ^ (2 / 3 : ℝ) * b) = a / b - b / a
    rw [hrpow2 two_pos, hrpow2 hq_pos]
    change -(a * b ^ 2 - 2) / (a ^ 2 * b) = a / b - b / a
    rw [← ha3]; field_simp [ha_pos.ne', hb_pos.ne']; ring
  have h_inv_q : 2 / q = (√(9 * θ ^ 2 + 4) + 3 * θ) / 2 := by
    have hsq : (√(9 * θ ^ 2 + 4)) ^ 2 = 9 * θ ^ 2 + 4 := Real.sq_sqrt (by positivity)
    field_simp [hq_pos.ne']; nlinarith
  rw [hr_eq, show (a / b - b / a) + (1 / 3 : ℝ) * (a / b - b / a) ^ 3 =
      (1 / 3 : ℝ) * (a ^ 3 / b ^ 3 - b ^ 3 / a ^ 3) from by
    field_simp [ha_pos.ne', hb_pos.ne']; ring, ha3, hb3, h_inv_q]
  simp only [q]; ring

/-- Exact inverse arc-length identity `arcLengthOfAngle shiftedCubicSpiral 0 univ θ =
example27Radius θ` for all `θ : ℝ`. -/
theorem arcLengthOfAngle_shiftedCubicSpiral (θ : ℝ) :
    arcLengthOfAngle shiftedCubicSpiral 0 univ θ = example27Radius θ := by
  nth_rw 1 [← show tangentialAngle shiftedCubicSpiral 0 (example27Radius θ) = θ by
    rw [tangentialAngle_shiftedCubicSpiral]; linarith [example27Radius_cubic_eq θ]]
  exact arcLengthOfAngle_tangentialAngle isOpen_univ convex_univ (mem_univ 0)
    (contDiff_shiftedCubicSpiral.of_le (by norm_num)).contDiffOn
    hasUnitSpeedOn_shiftedCubicSpiral.isRegularCurveOn hasNoInflectionsOn_shiftedCubicSpiral
    (mem_univ (example27Radius θ))

/-- Surjectivity of `tangentialAngle shiftedCubicSpiral c` onto `univ`. -/
theorem mem_image_tangentialAngle_shiftedCubicSpiral (c θ : ℝ) :
    θ ∈ tangentialAngle shiftedCubicSpiral c '' univ :=
  ⟨example27Radius (θ + c + c ^ 3 / 3), mem_univ _, by
    rw [tangentialAngle_shiftedCubicSpiral_eq]
    linarith [example27Radius_cubic_eq (θ + c + c ^ 3 / 3)]⟩

/-- Regularity (`normalCross ≠ 0`) of the tangential-angle surface parametrization of
`shiftedCubicSpiral` over `univ` for any base point `c : ℝ` and angle `θ : ℝ`. -/
theorem normalCross_surfaceOfRevolutionAngle_shiftedCubicSpiral (c θ u : ℝ) :
    ParametricSurface.normalCross
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          surfaceOfRevolutionAngle shiftedCubicSpiral c univ (q 0) (q 1))
        (WithLp.toLp 2 ![θ, u]) ≠ 0 :=
  normalCross_surfaceOfRevolutionAngle_ne_zero isOpen_univ convex_univ (mem_univ c)
    ((contDiff_shiftedCubicSpiral.of_le (by norm_num)).contDiffOn)
    hasUnitSpeedOn_shiftedCubicSpiral hasNoInflectionsOn_shiftedCubicSpiral
    (mem_image_tangentialAngle_shiftedCubicSpiral c θ) (shiftedCubicSpiral_fst_pos _).ne' u

/-- Instantiation of `deriv_norm_sq_deriv_theta_surfaceOfRevolution` on `shiftedCubicSpiral`
over `univ` for any base point `c : ℝ`. -/
theorem deriv_norm_sq_deriv_theta_shiftedCubicSpiral (c θ u : ℝ) :
    deriv (fun φ ↦
        ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedCubicSpiral c univ ψ u) φ‖ ^ 2) θ =
      -(4 * arcLengthOfAngle shiftedCubicSpiral c univ θ /
        (1 + arcLengthOfAngle shiftedCubicSpiral c univ θ ^ 2) ^ 4) := by
  rw [deriv_norm_sq_deriv_theta_surfaceOfRevolution isOpen_univ convex_univ (mem_univ c)
    (contDiff_shiftedCubicSpiral.of_le (by norm_num)).contDiffOn
    hasUnitSpeedOn_shiftedCubicSpiral hasNoInflectionsOn_shiftedCubicSpiral
    (mem_image_tangentialAngle_shiftedCubicSpiral c θ) u]
  set s := arcLengthOfAngle shiftedCubicSpiral c univ θ
  have hdκ₁ : deriv (fun t ↦ principalCurvature₁ shiftedCubicSpiral t u) s = 2 * s := by
    rw [(EventuallyEq.of_eq (funext fun t ↦ by
      rw [principalCurvature₁_eq (hasUnitSpeedOn_shiftedCubicSpiral.deriv_ne_zero (mem_univ t)),
        planarSignedCurvature_shiftedCubicSpiral]) :
      (fun t ↦ principalCurvature₁ shiftedCubicSpiral t u) =ᶠ[𝓝 s] fun t ↦ 1 + t ^ 2).deriv_eq]
    exact (show HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s by
      convert (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s) using 1; ring).deriv
  rw [principalCurvature₁_eq (hasUnitSpeedOn_shiftedCubicSpiral.deriv_ne_zero (mem_univ s)),
    planarSignedCurvature_shiftedCubicSpiral, hdκ₁]; ring

/-- Speed-variation derivative identity on `shiftedCubicSpiral` based at `c = 0`, expressed
explicitly in terms of `example27Radius θ`. -/
theorem deriv_norm_sq_deriv_theta_shiftedCubicSpiral_zero (θ u : ℝ) :
    deriv (fun φ ↦
        ‖deriv (fun ψ ↦ surfaceOfRevolutionAngle shiftedCubicSpiral 0 univ ψ u) φ‖ ^ 2) θ =
      -(4 * example27Radius θ / (1 + example27Radius θ ^ 2) ^ 4) := by
  rw [deriv_norm_sq_deriv_theta_shiftedCubicSpiral 0 θ u, arcLengthOfAngle_shiftedCubicSpiral]

/-- Radial-scaling profile curve `θ ↦ example27Radius θ • (cos θ + 2, sin θ)` whose signed
curvature at `θ = 0` is `2 / 9` and whose first coordinate vanishes at `θ = 0`. -/
noncomputable def section3Example2FormulaCurve (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  example27Radius θ • WithLp.toLp 2 ![Real.cos θ + 2, Real.sin θ]

/-- Definitional unfolding of `section3Example2FormulaCurve`. -/
theorem section3Example2FormulaCurve_def (θ : ℝ) :
    section3Example2FormulaCurve θ =
      example27Radius θ • WithLp.toLp 2 ![Real.cos θ + 2, Real.sin θ] := rfl

private lemma differentiable_example27Radius_ex : Differentiable ℝ example27Radius := fun θ ↦ by
  rw [show example27Radius = fun x : ℝ ↦
      -((2 : ℝ) ^ (1 / 3 : ℝ) * (√(9 * x ^ 2 + 4) - 3 * x) ^ (2 / 3 : ℝ) - 2) /
        ((2 : ℝ) ^ (2 / 3 : ℝ) * (√(9 * x ^ 2 + 4) - 3 * x) ^ (1 / 3 : ℝ)) from
    funext example27Radius_def]
  have hq : DifferentiableAt ℝ (fun x : ℝ ↦ √(9 * x ^ 2 + 4) - 3 * x) θ :=
    ((by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ 9 * x ^ 2 + 4) θ).sqrt
      (by positivity)).sub (by fun_prop)
  have hq_pos : 0 < √(9 * θ ^ 2 + 4) - 3 * θ :=
    sub_pos.mpr ((le_abs_self (3 * θ)).trans_lt (sqrt_nine_sq_add_four_gt_ex θ))
  exact ((((hq.hasDerivAt.rpow_const (p := (2 / 3 : ℝ))
    (Or.inl hq_pos.ne')).differentiableAt.const_mul ((2 : ℝ) ^ (1 / 3 : ℝ))).sub_const 2).neg).div
    ((hq.hasDerivAt.rpow_const (p := (1 / 3 : ℝ))
      (Or.inl hq_pos.ne')).differentiableAt.const_mul ((2 : ℝ) ^ (2 / 3 : ℝ)))
    (mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' (Real.rpow_pos_of_pos hq_pos _).ne')

private lemma hasDerivAt_example27Radius_ex (θ : ℝ) :
    HasDerivAt example27Radius (1 / (1 + example27Radius θ ^ 2)) θ := by
  have hd := differentiable_example27Radius_ex θ
  have hpoly : HasDerivAt (fun x ↦ example27Radius x + (1 / 3 : ℝ) * example27Radius x ^ 3)
      ((1 + example27Radius θ ^ 2) * deriv example27Radius θ) θ := by
    convert hd.hasDerivAt.add ((hd.hasDerivAt.pow 3).const_mul (1 / 3 : ℝ)) using 1; ring
  rw [funext example27Radius_cubic_eq] at hpoly
  have h1 := hpoly.unique (hasDerivAt_id θ)
  have hpos : (1 + example27Radius θ ^ 2 : ℝ) ≠ 0 := by positivity
  exact (show deriv example27Radius θ = 1 / (1 + example27Radius θ ^ 2) by
    field_simp [hpos]; linarith) ▸ hd.hasDerivAt

/-- Counterexample for the radial-scaling curve formula `section3Example2FormulaCurve`:
`section3Example2FormulaCurve 0 0 = 0` (so the curve meets the axis of revolution at `θ = 0`,
causing `normalCross` of the generated surface of revolution to vanish there), and its planar
signed curvature at `θ = 0` is `2 / 9` rather than `κ(0) = 1 + 0² = 1`. -/
theorem erratum_section3_example2_formula :
    section3Example2FormulaCurve 0 0 = 0 ∧
      EuclideanGeometry.planarSignedCurvature section3Example2FormulaCurve 0 = 2 / 9 := by
  have hr0 : example27Radius 0 = 0 :=
    (mul_eq_zero.mp (by linarith [example27Radius_cubic_eq 0] :
      example27Radius 0 * (1 + (1 / 3 : ℝ) * example27Radius 0 ^ 2) = 0)).resolve_right
      (by positivity)
  refine ⟨by simp [section3Example2FormulaCurve_def, hr0], ?_⟩
  have hr' : ∀ θ, deriv example27Radius θ = (1 + example27Radius θ ^ 2)⁻¹ := fun θ ↦ by
    simpa [one_div] using (hasDerivAt_example27Radius_ex θ).deriv
  have hr'0 : deriv example27Radius 0 = 1 := by simp [hr', hr0]
  have hr''0 : HasDerivAt (deriv example27Radius) 0 0 := by
    rw [show deriv example27Radius = fun θ ↦ (1 + example27Radius θ * example27Radius θ)⁻¹ from
      funext fun θ ↦ by rw [hr' θ, sq]]
    convert (((hasDerivAt_example27Radius_ex 0).mul
      (hasDerivAt_example27Radius_ex 0)).const_add 1).inv (by simp [hr0]) using 1; simp [hr0]
  have hγ_d : ∀ θ, HasDerivAt section3Example2FormulaCurve
      (WithLp.toLp 2
        ![deriv example27Radius θ * (Real.cos θ + 2) - example27Radius θ * Real.sin θ,
          deriv example27Radius θ * Real.sin θ + example27Radius θ * Real.cos θ]) θ := fun θ ↦ by
    rw [show section3Example2FormulaCurve = fun x ↦ (WithLp.toLp 2
        ![example27Radius x * (Real.cos x + 2), example27Radius x * Real.sin x] :
        EuclideanSpace ℝ (Fin 2)) from by
      ext x i; fin_cases i <;> simp [section3Example2FormulaCurve_def]]
    refine hasDerivAt_fin2_toLp_ex
      (((hasDerivAt_example27Radius_ex θ).mul ((Real.hasDerivAt_cos θ).add_const 2)).congr_deriv
        (by rw [(hasDerivAt_example27Radius_ex θ).deriv]; ring))
      (((hasDerivAt_example27Radius_ex θ).mul (Real.hasDerivAt_sin θ)).congr_deriv
        (by rw [(hasDerivAt_example27Radius_ex θ).deriv]))
  have hγ'0 : deriv section3Example2FormulaCurve 0 = WithLp.toLp 2 ![3, 0] := by
    rw [(hγ_d 0).deriv]; ext i; fin_cases i
    · simp [hr0, hr'0]; norm_num
    · simp [hr0, hr'0]
  have hdd0 : HasDerivAt (fun θ ↦
      deriv example27Radius θ * (Real.cos θ + 2) - example27Radius θ * Real.sin θ) 0 0 := by
    convert (hr''0.mul ((Real.hasDerivAt_cos 0).add_const 2)).sub
      ((hasDerivAt_example27Radius_ex 0).mul (Real.hasDerivAt_sin 0)) using 1; simp [hr0, hr'0]
  have hdd1 : HasDerivAt (fun θ ↦
      deriv example27Radius θ * Real.sin θ + example27Radius θ * Real.cos θ) 2 0 := by
    convert (hr''0.mul (Real.hasDerivAt_sin 0)).add
      ((hasDerivAt_example27Radius_ex 0).mul (Real.hasDerivAt_cos 0)) using 1
    simp [hr0, hr'0]; norm_num
  have hγ''0 : deriv (deriv section3Example2FormulaCurve) 0 = WithLp.toLp 2 ![0, 2] := by
    rw [show deriv section3Example2FormulaCurve = fun θ ↦ (WithLp.toLp 2
        ![deriv example27Radius θ * (Real.cos θ + 2) - example27Radius θ * Real.sin θ,
          deriv example27Radius θ * Real.sin θ + example27Radius θ * Real.cos θ] :
        EuclideanSpace ℝ (Fin 2)) from funext fun θ ↦ (hγ_d θ).deriv]
    exact (hasDerivAt_fin2_toLp_ex hdd0 hdd1).deriv
  have hnorm3 : ‖(WithLp.toLp 2 ![3, 0] : EuclideanSpace ℝ (Fin 2))‖ = 3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [norm_sq_fin2_ex]; simp
  rw [EuclideanGeometry.planarSignedCurvature_def, hγ'0, hγ''0, planarCross_fin2_ex, hnorm3]
  norm_num

end ShiftedCubicSurfaceAndErratum

end Papers.arxiv_2508_13708

end
