module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.KupradzeTensor
public import PaperLib.Analysis.PlanarElasticScattering.RellichLemma.Scalar
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem
public import TauCeti.MeasureTheory.Integral.PolarCoord
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Helmholtz Radiation Conditions, Green's Identity, and Exterior Uniqueness Bridge

Helper submodule for `Papers.arxiv_2503_17535.InverseScattering` providing the 2D outgoing
and incoming Sommerfeld radiation conditions, complex conjugation equivalence, planar Green's
second identity on disks and annuli, and the exterior radiation-to-decay bridge via the scalar
Rellich lemma.

## Main declarations

- `Papers.arxiv_2503_17535.IsOutgoingSommerfeld`,
  `Papers.arxiv_2503_17535.IsIncomingSommerfeld`,
  `Papers.arxiv_2503_17535.conj_isIncomingSommerfeld_iff`: 2D outgoing and incoming Sommerfeld
  radiation predicates and conjugation equivalence.
- `Papers.arxiv_2503_17535.centeredPolarPt`, `Papers.arxiv_2503_17535.radialDerivCentered`,
  `Papers.arxiv_2503_17535.planarGreenSecondIdentityCenteredAnnulus`,
  `Papers.arxiv_2503_17535.planarGreenSecondIdentityAnnulus`,
  `Papers.arxiv_2503_17535.planarGreenSecondIdentityClosedBall`: centered polar coordinates,
  centered radial derivatives, and planar Green's second identity on annuli and closed disks.
- `Papers.arxiv_2503_17535.exterior_helmholtz_zero_of_zero_flux`,
  `Papers.arxiv_2503_17535.entire_helmholtz_radiation_to_decay`,
  `Papers.arxiv_2503_17535.exterior_homogeneous_helmholtz_eq_zero`: exterior radiation-to-decay
  and uniqueness bridges for 2D Helmholtz fields.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Real RealInnerProductSpace Topology

/-! ### Sommerfeld Radiation Conditions and Differential Operators -/

/-- Outgoing 2D Sommerfeld radiation condition:
`√‖x‖ * ‖∂_r u(x) - i k u(x)‖ → 0` as `‖x‖ → ∞`. -/
def IsOutgoingSommerfeld (k : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  Tendsto
    (fun x ↦ Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u x - Complex.I * (k : ℂ) * u x‖)
    (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)

/-- Definitional unfolding of `IsOutgoingSommerfeld`. -/
lemma isOutgoingSommerfeld_def (k : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsOutgoingSommerfeld k u ↔
      Tendsto
        (fun x ↦ Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u x - Complex.I * (k : ℂ) * u x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) :=
  Iff.rfl

/-- Characterization of `IsOutgoingSommerfeld`. -/
@[simp, grind =] lemma isOutgoingSommerfeld_iff (k : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsOutgoingSommerfeld k u ↔
      Tendsto
        (fun x ↦ Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u x - Complex.I * (k : ℂ) * u x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) :=
  Iff.rfl

/-- Incoming 2D Sommerfeld radiation condition:
`√‖x‖ * ‖∂_r w(x) + i k w(x)‖ → 0` as `‖x‖ → ∞`. -/
def IsIncomingSommerfeld (k : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  Tendsto
    (fun x ↦ Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar w x + Complex.I * (k : ℂ) * w x‖)
    (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)

/-- Definitional unfolding of `IsIncomingSommerfeld`. -/
lemma isIncomingSommerfeld_def (k : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsIncomingSommerfeld k w ↔
      Tendsto
        (fun x ↦ Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar w x + Complex.I * (k : ℂ) * w x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) :=
  Iff.rfl

/-- Characterization of `IsIncomingSommerfeld`. -/
@[simp, grind =] lemma isIncomingSommerfeld_iff (k : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsIncomingSommerfeld k w ↔
      Tendsto
        (fun x ↦ Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar w x + Complex.I * (k : ℂ) * w x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) :=
  Iff.rfl

/-- Radial derivative commutes with complex conjugation on `ℝ^2`. -/
lemma radialDerivScalar_star (w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.radialDerivScalar (fun y ↦ star (w y)) x =
      star (Elasticity.radialDerivScalar w x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Elasticity.radialDerivScalar_of_ne_zero _ hx, Elasticity.radialDerivScalar_of_ne_zero _ hx]
    exact DFunLike.congr_fun
      (Complex.conjCLE.comp_fderiv : fderiv ℝ (Complex.conjCLE ∘ w) x = _) (‖x‖⁻¹ • x)

/-- Planar Laplacian commutes with complex conjugation on `ℝ^2`. -/
lemma planarScalarLaplacian_star (w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun y ↦ star (w y)) x =
      star (Elasticity.planarScalarLaplacian w x) := by
  have hp (j : Fin 2) :
      Elasticity.planarPartial j (fun y ↦ star (w y)) =
        fun y ↦ star (Elasticity.planarPartial j w y) :=
    funext fun y ↦ Elasticity.planarPartial_star j w y
  rw [Elasticity.planarScalarLaplacian_def, hp 0, hp 1, Elasticity.planarPartial_star,
    Elasticity.planarPartial_star, Elasticity.planarScalarLaplacian_def]
  simp

/-- Coordinate partial derivatives are invariant under left translation `w ↦ f (z₀ + w)`. -/
lemma planarPartial_comp_add_left (i : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (z₀ y : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial i (fun w ↦ f (z₀ + w)) y =
      Elasticity.planarPartial i f (z₀ + y) := by
  rw [Elasticity.planarPartial_def, Elasticity.planarPartial_def, fderiv_comp_add_left]

/-- Planar scalar Laplacian is invariant under left translation `w ↦ f (z₀ + w)`. -/
lemma planarScalarLaplacian_comp_add_left (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (z₀ y : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun w ↦ f (z₀ + w)) y =
      Elasticity.planarScalarLaplacian f (z₀ + y) := by
  have hp (j : Fin 2) :
      Elasticity.planarPartial j (fun w ↦ f (z₀ + w)) =
        fun w ↦ Elasticity.planarPartial j f (z₀ + w) :=
    funext fun w ↦ planarPartial_comp_add_left j f z₀ w
  rw [Elasticity.planarScalarLaplacian_def, hp 0, hp 1, planarPartial_comp_add_left,
    planarPartial_comp_add_left, Elasticity.planarScalarLaplacian_def]

/-- Linearity of `planarScalarLaplacian` under differences of `C^2` functions. -/
lemma planarScalarLaplacian_sub {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun y ↦ u₁ y - u₂ y) x =
      Elasticity.planarScalarLaplacian u₁ x - Elasticity.planarScalarLaplacian u₂ x := by
  have hp (j : Fin 2) :
      Elasticity.planarPartial j (fun y ↦ u₁ y - u₂ y) =
        fun y ↦ Elasticity.planarPartial j u₁ y - Elasticity.planarPartial j u₂ y :=
    funext fun y ↦ Elasticity.planarPartial_sub j
      (hu₁.differentiable (by norm_num) y) (hu₂.differentiable (by norm_num) y)
  simp only [Elasticity.planarScalarLaplacian_def, hp 0, hp 1]
  rw [Elasticity.planarPartial_sub 0
      ((hu₁.contDiffAt.of_le le_rfl).differentiableAt_planarPartial 0)
      ((hu₂.contDiffAt.of_le le_rfl).differentiableAt_planarPartial 0),
    Elasticity.planarPartial_sub 1
      ((hu₁.contDiffAt.of_le le_rfl).differentiableAt_planarPartial 1)
      ((hu₂.contDiffAt.of_le le_rfl).differentiableAt_planarPartial 1)]
  ring

/-- Difference of two `C^2` outgoing Sommerfeld fields satisfies the outgoing Sommerfeld
condition. -/
lemma isOutgoingSommerfeld_sub {k : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hr₁ : IsOutgoingSommerfeld k u₁) (hr₂ : IsOutgoingSommerfeld k u₂) :
    IsOutgoingSommerfeld k (fun y ↦ u₁ y - u₂ y) := by
  rw [isOutgoingSommerfeld_def]
  have hlim : Tendsto (fun x ↦
      Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u₁ x - Complex.I * (k : ℂ) * u₁ x‖ +
      Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar u₂ x - Complex.I * (k : ℂ) * u₂ x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 (0 + 0)) := hr₁.add hr₂
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by positivity) ?_ hlim
  filter_upwards with x
  have hdr : Elasticity.radialDerivScalar (fun y ↦ u₁ y - u₂ y) x =
      Elasticity.radialDerivScalar u₁ x - Elasticity.radialDerivScalar u₂ x := by
    by_cases hx : x = 0
    · subst hx; simp
    · rw [Elasticity.radialDerivScalar_of_ne_zero _ hx,
        Elasticity.radialDerivScalar_of_ne_zero u₁ hx,
        Elasticity.radialDerivScalar_of_ne_zero u₂ hx,
        fderiv_fun_sub (hu₁.differentiable (by norm_num) x) (hu₂.differentiable (by norm_num) x)]
      rfl
  have htri : ‖Elasticity.radialDerivScalar (fun y ↦ u₁ y - u₂ y) x -
      Complex.I * (k : ℂ) * (u₁ x - u₂ x)‖ ≤
      ‖Elasticity.radialDerivScalar u₁ x - Complex.I * (k : ℂ) * u₁ x‖ +
      ‖Elasticity.radialDerivScalar u₂ x - Complex.I * (k : ℂ) * u₂ x‖ := by
    rw [hdr, show Elasticity.radialDerivScalar u₁ x - Elasticity.radialDerivScalar u₂ x -
        Complex.I * (k : ℂ) * (u₁ x - u₂ x) =
        (Elasticity.radialDerivScalar u₁ x - Complex.I * (k : ℂ) * u₁ x) -
        (Elasticity.radialDerivScalar u₂ x - Complex.I * (k : ℂ) * u₂ x) by ring]
    exact norm_sub_le _ _
  nlinarith [Real.sqrt_nonneg ‖x‖]

/-- Continuity of the planar Laplacian of a `C^2` function `w : EuclideanSpace ℝ (Fin 2) → ℂ`. -/
lemma continuous_planarScalarLaplacian {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw : ContDiff ℝ 2 w) : Continuous (Elasticity.planarScalarLaplacian w) := by
  rw [show Elasticity.planarScalarLaplacian w = fun x ↦
      Elasticity.planarPartial 0 (Elasticity.planarPartial 0 w) x +
        Elasticity.planarPartial 1 (Elasticity.planarPartial 1 w) x from
    funext (Elasticity.planarScalarLaplacian_def w)]
  have hc (j : Fin 2) : Continuous (Elasticity.planarPartial j (Elasticity.planarPartial j w)) :=
    (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.comp
      (((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.comp
        (hw.fderiv_right (m := 1) (by norm_num))).continuous_fderiv
        (one_ne_zero : (1 : ℕ∞ω) ≠ 0))
  exact (hc 0).add (hc 1)

/-- For any real wavenumber `k : ℝ`, complex conjugation exchanges incoming and outgoing 2D
Sommerfeld radiation: `x ↦ star (w x)` is outgoing if and only if `w` is incoming. -/
theorem conj_isIncomingSommerfeld_iff (k : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsOutgoingSommerfeld k (fun x ↦ star (w x)) ↔ IsIncomingSommerfeld k w := by
  rw [isOutgoingSommerfeld_def, isIncomingSommerfeld_def]
  have heq : (fun x ↦ Real.sqrt ‖x‖ *
      ‖Elasticity.radialDerivScalar (fun y ↦ star (w y)) x - Complex.I * (k : ℂ) * star (w x)‖) =
      fun x ↦ Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar w x + Complex.I * (k : ℂ) * w x‖ := by
    ext x
    congr 1
    rw [radialDerivScalar_star, ← norm_star]
    congr 1
    simp only [Complex.star_def, map_sub, map_mul, starRingEnd_self_apply, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  rw [heq]

/-! ### Planar Green's Second Identity on Annuli and Disks -/

private noncomputable def toComplexCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  invFun z := Elasticity.planarRealVecMk z.re z.im
  left_inv x := Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)
  right_inv z := Complex.ext (by simp) (by simp)
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring
  continuous_toFun := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).continuous
    fun_prop
  continuous_invFun := by
    have heq : (fun z : ℂ ↦ Elasticity.planarRealVecMk z.re z.im) =
        fun z : ℂ ↦ z.re • Elasticity.planarBasis 0 + z.im • Elasticity.planarBasis 1 := by
      ext z i; fin_cases i <;> simp
    rw [heq]
    fun_prop

private lemma toComplexCLE_symm_apply (z : ℂ) :
    toComplexCLE.symm z = Elasticity.planarRealVecMk z.re z.im := rfl

private lemma norm_toComplexCLE (x : EuclideanSpace ℝ (Fin 2)) :
    ‖toComplexCLE x‖ = ‖x‖ := by
  have hsq : ‖toComplexCLE x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖(x 0 : ℂ) + (x 1 : ℂ) * Complex.I‖ ^ 2 = ‖x‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma toComplexCLE_symm_circleMap (r θ : ℝ) :
    toComplexCLE.symm (circleMap 0 r θ) = Elasticity.polarPt r θ := by
  rw [toComplexCLE_symm_apply]
  ext i
  fin_cases i <;>
    simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma volume_preserving_toComplexCLE_symm :
    MeasurePreserving toComplexCLE.symm volume volume := by
  have hcomp := (PiLp.volume_preserving_toLp (Fin 2)).comp Complex.volume_preserving_equiv_pi
  convert hcomp using 1
  ext z i
  fin_cases i <;> rfl

private noncomputable def dxFormC : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp Complex.reCLM)

private noncomputable def dyFormC : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp Complex.imCLM)

private lemma fderiv_comp_toComplexCLE_symm_one (f : EuclideanSpace ℝ (Fin 2) → ℂ) (z : ℂ) :
    fderiv ℝ (fun w ↦ f (toComplexCLE.symm w)) z 1 =
      Elasticity.planarPartial 0 f (toComplexCLE.symm z) := by
  have h1 : toComplexCLE.symm 1 = Elasticity.planarBasis 0 := by
    rw [toComplexCLE_symm_apply]; ext i; fin_cases i <;> simp
  exact (DFunLike.congr_fun toComplexCLE.symm.comp_right_fderiv 1).trans
    (by simp [h1, Elasticity.planarPartial_def])

private lemma fderiv_comp_toComplexCLE_symm_I (f : EuclideanSpace ℝ (Fin 2) → ℂ) (z : ℂ) :
    fderiv ℝ (fun w ↦ f (toComplexCLE.symm w)) z Complex.I =
      Elasticity.planarPartial 1 f (toComplexCLE.symm z) := by
  have hI : toComplexCLE.symm Complex.I = Elasticity.planarBasis 1 := by
    rw [toComplexCLE_symm_apply]; ext i; fin_cases i <;> simp
  exact (DFunLike.congr_fun toComplexCLE.symm.comp_right_fderiv Complex.I).trans
    (by simp [hI, Elasticity.planarPartial_def])

private lemma radialDerivScalar_polarPt_eq (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Elasticity.radialDerivScalar f (Elasticity.polarPt r θ) =
      (Real.cos θ : ℂ) * fderiv ℝ (fun w ↦ f (toComplexCLE.symm w)) (circleMap 0 r θ) 1 +
        (Real.sin θ : ℂ) *
          fderiv ℝ (fun w ↦ f (toComplexCLE.symm w)) (circleMap 0 r θ) Complex.I := by
  have hpol_ne : Elasticity.polarPt r θ ≠ 0 := fun h0 ↦ by
    have hn := Elasticity.norm_polarPt hr.le θ
    rw [h0, norm_zero] at hn
    linarith
  have hunit : ‖Elasticity.polarPt r θ‖⁻¹ • Elasticity.polarPt r θ =
      Real.cos θ • Elasticity.planarBasis 0 + Real.sin θ • Elasticity.planarBasis 1 := by
    rw [Elasticity.norm_polarPt hr.le θ]
    exact Elasticity.euclideanRealFinTwo_ext
      (by simp [inv_mul_cancel_left₀ hr.ne'])
      (by simp [inv_mul_cancel_left₀ hr.ne'])
  rw [Elasticity.radialDerivScalar_of_ne_zero f hpol_ne, hunit, map_add, map_smul, map_smul,
    Complex.real_smul, Complex.real_smul, ← Elasticity.planarPartial_def,
    ← Elasticity.planarPartial_def, ← toComplexCLE_symm_circleMap r θ,
    fderiv_comp_toComplexCLE_symm_one, fderiv_comp_toComplexCLE_symm_I]

/-- Centered polar coordinate point `z₀ + polarPt r θ ∈ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def centeredPolarPt (z₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  z₀ + Elasticity.polarPt r θ

/-- Definitional unfolding of `centeredPolarPt`. -/
lemma centeredPolarPt_def (z₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    centeredPolarPt z₀ r θ = z₀ + Elasticity.polarPt r θ := rfl

/-- Coordinate evaluation of `centeredPolarPt`. -/
@[simp, grind =] lemma centeredPolarPt_apply (z₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ)
    (i : Fin 2) : centeredPolarPt z₀ r θ i = z₀ i + Elasticity.polarPt r θ i := rfl

/-- At `z₀ = 0`, `centeredPolarPt 0 r θ` reduces to `Elasticity.polarPt r θ`. -/
@[simp, grind =] lemma centeredPolarPt_zero (r θ : ℝ) :
    centeredPolarPt 0 r θ = Elasticity.polarPt r θ := by
  rw [centeredPolarPt_def, zero_add]

/-- Euclidean distance from `centeredPolarPt z₀ r θ` to the center `z₀` equals `r` for `r ≥ 0`. -/
lemma norm_centeredPolarPt_sub (z₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖centeredPolarPt z₀ r θ - z₀‖ = r := by
  rw [centeredPolarPt_def, add_sub_cancel_left, Elasticity.norm_polarPt hr θ]

/-- `2π`-periodicity of `centeredPolarPt z₀ r θ` in `θ`. -/
lemma centeredPolarPt_add_two_pi (z₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    centeredPolarPt z₀ r (θ + 2 * π) = centeredPolarPt z₀ r θ := by
  rw [centeredPolarPt_def, centeredPolarPt_def, Elasticity.polarPt_add_two_pi]

/-- Continuity of `(r, θ) ↦ centeredPolarPt z₀ r θ` on `ℝ × ℝ`. -/
lemma continuous_centeredPolarPt (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun p : ℝ × ℝ ↦ centeredPolarPt z₀ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ centeredPolarPt z₀ p.1 p.2) =
      fun p : ℝ × ℝ ↦ z₀ + Elasticity.polarPt p.1 p.2 :=
    funext fun p ↦ centeredPolarPt_def z₀ p.1 p.2
  rw [heq]
  exact continuous_const.add Elasticity.continuous_polarPt

/-- Centered radial directional derivative of `v` with respect to center `z₀`, defined as the
origin radial derivative of the translated field `y ↦ v (z₀ + y)` evaluated at `x - z₀`. -/
noncomputable def radialDerivCentered (z₀ : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Elasticity.radialDerivScalar (fun y ↦ v (z₀ + y)) (x - z₀)

/-- Definitional unfolding of `radialDerivCentered`. -/
lemma radialDerivCentered_def (z₀ : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivCentered z₀ v x = Elasticity.radialDerivScalar (fun y ↦ v (z₀ + y)) (x - z₀) :=
  rfl

/-- Evaluation lemma for `radialDerivCentered`. -/
@[simp, grind =] lemma radialDerivCentered_apply (z₀ : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivCentered z₀ v x = Elasticity.radialDerivScalar (fun y ↦ v (z₀ + y)) (x - z₀) :=
  rfl

/-- At `z₀ = 0`, `radialDerivCentered 0 v x` reduces to `Elasticity.radialDerivScalar v x`. -/
lemma radialDerivCentered_zero (v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivCentered 0 v x = Elasticity.radialDerivScalar v x := by
  simp

/-- Evaluation of `radialDerivCentered` at a shifted point `z₀ + y`. -/
lemma radialDerivCentered_eq_radialDerivScalar_add (z₀ : EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → ℂ) (y : EuclideanSpace ℝ (Fin 2)) :
    radialDerivCentered z₀ v (z₀ + y) =
      Elasticity.radialDerivScalar (fun w ↦ v (z₀ + w)) y := by
  rw [radialDerivCentered_def, add_sub_cancel_left]

/-- On `r > 0`, `radialDerivCentered z₀ v (centeredPolarPt z₀ r θ)` agrees with the radial
derivative `deriv (fun ρ ↦ v (centeredPolarPt z₀ ρ θ)) r`. -/
lemma radialDerivCentered_centeredPolarPt (z₀ : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2) → ℂ} {r θ : ℝ} (hr : 0 < r)
    (hv : DifferentiableAt ℝ v (centeredPolarPt z₀ r θ)) :
    radialDerivCentered z₀ v (centeredPolarPt z₀ r θ) =
      deriv (fun ρ ↦ v (centeredPolarPt z₀ ρ θ)) r := by
  rw [radialDerivCentered_def, centeredPolarPt_def, add_sub_cancel_left]
  have hv_shift : DifferentiableAt ℝ (fun y ↦ v (z₀ + y)) (Elasticity.polarPt r θ) :=
    hv.comp (Elasticity.polarPt r θ) ((differentiableAt_const z₀).add differentiableAt_id)
  simpa only [centeredPolarPt_def] using Elasticity.radialDerivScalar_polarPt hr hv_shift

private lemma toComplexCLE_symm_circleMap_add (z₀ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    toComplexCLE.symm (circleMap (toComplexCLE z₀) r θ) = centeredPolarPt z₀ r θ := by
  rw [show circleMap (toComplexCLE z₀) r θ = toComplexCLE z₀ + circleMap 0 r θ by
      simp [circleMap],
    map_add, toComplexCLE.symm_apply_apply, toComplexCLE_symm_circleMap, centeredPolarPt_def]

private lemma radialDerivCentered_polarPt_eq (z₀ : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    radialDerivCentered z₀ f (centeredPolarPt z₀ r θ) =
      (Real.cos θ : ℂ) * fderiv ℝ (fun w ↦ f (toComplexCLE.symm w))
          (circleMap (toComplexCLE z₀) r θ) 1 +
        (Real.sin θ : ℂ) * fderiv ℝ (fun w ↦ f (toComplexCLE.symm w))
          (circleMap (toComplexCLE z₀) r θ) Complex.I := by
  rw [centeredPolarPt_def, radialDerivCentered_eq_radialDerivScalar_add,
    radialDerivScalar_polarPt_eq (fun y ↦ f (z₀ + y)) hr θ]
  have hcomp : (fun w ↦ f (z₀ + toComplexCLE.symm w)) =
      fun w ↦ f (toComplexCLE.symm (toComplexCLE z₀ + w)) := by
    ext w
    rw [map_add, toComplexCLE.symm_apply_apply]
  have hfd : fderiv ℝ (fun w ↦ f (toComplexCLE.symm (toComplexCLE z₀ + w))) (circleMap 0 r θ) =
      fderiv ℝ (fun w ↦ f (toComplexCLE.symm w)) (circleMap (toComplexCLE z₀) r θ) := by
    rw [show circleMap (toComplexCLE z₀) r θ = toComplexCLE z₀ + circleMap 0 r θ by
      simp [circleMap]]
    exact fderiv_comp_add_left (f := fun w ↦ f (toComplexCLE.symm w)) (toComplexCLE z₀)
  rw [hcomp, hfd]

/-- Planar Green's second identity on the centered closed annulus
`{x : ℝ^2 | a ≤ ‖x - z₀‖ ∧ ‖x - z₀‖ ≤ b}` (`0 ≤ a ≤ b`) under local `C^2` regularity on the
closed annulus. -/
theorem planarGreenSecondIdentityCenteredAnnulus
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} (z₀ : EuclideanSpace ℝ (Fin 2))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | a ≤ ‖x - z₀‖ ∧ ‖x - z₀‖ ≤ b},
      ContDiffAt ℝ 2 f x)
    (hg : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | a ≤ ‖x - z₀‖ ∧ ‖x - z₀‖ ≤ b},
      ContDiffAt ℝ 2 g x) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | a ≤ ‖x - z₀‖ ∧ ‖x - z₀‖ ≤ b},
      (g x * Elasticity.planarScalarLaplacian f x - f x * Elasticity.planarScalarLaplacian g x) =
    (∫ θ in -π..π, (b : ℂ) * (g (centeredPolarPt z₀ b θ) *
      radialDerivCentered z₀ f (centeredPolarPt z₀ b θ) -
      f (centeredPolarPt z₀ b θ) * radialDerivCentered z₀ g (centeredPolarPt z₀ b θ))) -
    (∫ θ in -π..π, (a : ℂ) * (g (centeredPolarPt z₀ a θ) *
      radialDerivCentered z₀ f (centeredPolarPt z₀ a θ) -
      f (centeredPolarPt z₀ a θ) * radialDerivCentered z₀ g (centeredPolarPt z₀ a θ))) := by
  let z₀C : ℂ := toComplexCLE z₀
  let annE : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | a ≤ ‖x - z₀‖ ∧ ‖x - z₀‖ ≤ b}
  let annC : Set ℂ := {z : ℂ | a ≤ ‖z - z₀C‖ ∧ ‖z - z₀C‖ ≤ b}
  let fc : ℂ → ℂ := fun z ↦ f (toComplexCLE.symm z)
  let gc : ℂ → ℂ := fun z ↦ g (toComplexCLE.symm z)
  have hpre : toComplexCLE.symm ⁻¹' annE = annC := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, annE, annC, z₀C]
    have hnorm : ‖toComplexCLE.symm z - z₀‖ = ‖z - toComplexCLE z₀‖ := by
      rw [← norm_toComplexCLE (toComplexCLE.symm z - z₀), map_sub,
        toComplexCLE.apply_symm_apply]
    rw [hnorm]
  have hfc : ∀ z ∈ annC, ContDiffAt ℝ 2 fc z := fun z hz ↦
    (hf _ (hpre.symm ▸ hz : z ∈ toComplexCLE.symm ⁻¹' annE)).comp z
      toComplexCLE.symm.contDiff.contDiffAt
  have hgc : ∀ z ∈ annC, ContDiffAt ℝ 2 gc z := fun z hz ↦
    (hg _ (hpre.symm ▸ hz : z ∈ toComplexCLE.symm ⁻¹' annE)).comp z
      toComplexCLE.symm.contDiff.contDiffAt
  let p : ℂ → ℂ := fun z ↦ -(gc z * fderiv ℝ fc z Complex.I - fc z * fderiv ℝ gc z Complex.I)
  let q : ℂ → ℂ := fun z ↦ gc z * fderiv ℝ fc z 1 - fc z * fderiv ℝ gc z 1
  let ωForm : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ := fun z ↦ p z • dxFormC + q z • dyFormC
  have hdir : ∀ {h : ℂ → ℂ} {z : ℂ}, ContDiffAt ℝ 2 h z →
      ∀ v : ℂ, ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ h w v) z := fun hh _ ↦
    (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hp_cd : ∀ z ∈ annC, ContDiffAt ℝ 1 p z := fun z hz ↦
    (((hgc z hz).of_le (by norm_num)).mul (hdir (hfc z hz) Complex.I) |>.sub
      (((hfc z hz).of_le (by norm_num)).mul (hdir (hgc z hz) Complex.I))).neg
  have hq_cd : ∀ z ∈ annC, ContDiffAt ℝ 1 q z := fun z hz ↦
    ((hgc z hz).of_le (by norm_num)).mul (hdir (hfc z hz) 1) |>.sub
      (((hfc z hz).of_le (by norm_num)).mul (hdir (hgc z hz) 1))
  have hω_cd : ∀ z ∈ annC, ContDiffAt ℝ 1 ωForm z := fun z hz ↦
    ((hp_cd z hz).smul contDiffAt_const).add ((hq_cd z hz).smul contDiffAt_const)
  have hstokes := TauCeti.integral_extDeriv_annulus z₀C ha hab hω_cd
  have hext : ∀ z ∈ annC, extDeriv ωForm z ![1, Complex.I] =
      g (toComplexCLE.symm z) * Elasticity.planarScalarLaplacian f (toComplexCLE.symm z) -
      f (toComplexCLE.symm z) * Elasticity.planarScalarLaplacian g (toComplexCLE.symm z) := by
    intro z hz
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt
      ((hω_cd z hz).differentiableAt one_ne_zero)]
    have h1_eq : (fun w ↦ ωForm w (fun _ ↦ (1 : ℂ))) = p := by
      ext w; simp [ωForm, dxFormC, dyFormC]
    have hI_eq : (fun w ↦ ωForm w (fun _ ↦ Complex.I)) = q := by
      ext w; simp [ωForm, dxFormC, dyFormC]
    rw [h1_eq, hI_eq]
    have hf1 := (hfc z hz).differentiableAt (by norm_num)
    have hg1 := (hgc z hz).differentiableAt (by norm_num)
    have hf_dx := (hdir (hfc z hz) 1).differentiableAt one_ne_zero
    have hg_dx := (hdir (hgc z hz) 1).differentiableAt one_ne_zero
    have hf_dy := (hdir (hfc z hz) Complex.I).differentiableAt one_ne_zero
    have hg_dy := (hdir (hgc z hz) Complex.I).differentiableAt one_ne_zero
    have hq_d : HasFDerivAt q ((gc z • fderiv ℝ (fun w ↦ fderiv ℝ fc w 1) z +
        fderiv ℝ fc z 1 • fderiv ℝ gc z) - (fc z • fderiv ℝ (fun w ↦ fderiv ℝ gc w 1) z +
        fderiv ℝ gc z 1 • fderiv ℝ fc z)) z :=
      (hg1.hasFDerivAt.mul hf_dx.hasFDerivAt).sub (hf1.hasFDerivAt.mul hg_dx.hasFDerivAt)
    have hp_d : HasFDerivAt p (-((gc z • fderiv ℝ (fun w ↦ fderiv ℝ fc w Complex.I) z +
        fderiv ℝ fc z Complex.I • fderiv ℝ gc z) -
        (fc z • fderiv ℝ (fun w ↦ fderiv ℝ gc w Complex.I) z +
        fderiv ℝ gc z Complex.I • fderiv ℝ fc z))) z :=
      ((hg1.hasFDerivAt.mul hf_dy.hasFDerivAt).sub (hf1.hasFDerivAt.mul hg_dy.hasFDerivAt)).neg
    rw [hq_d.fderiv, hp_d.fderiv]
    simp only [neg_apply, sub_apply, add_apply, smul_apply, smul_eq_mul]
    have hlap (h : EuclideanSpace ℝ (Fin 2) → ℂ) :
        fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ h (toComplexCLE.symm u)) w 1) z 1 +
          fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ h (toComplexCLE.symm u)) w Complex.I) z
            Complex.I = Elasticity.planarScalarLaplacian h (toComplexCLE.symm z) := by
      rw [Elasticity.planarScalarLaplacian_def,
        show (fun w ↦ fderiv ℝ (fun u ↦ h (toComplexCLE.symm u)) w 1) =
          fun w ↦ Elasticity.planarPartial 0 h (toComplexCLE.symm w)
          from funext (fderiv_comp_toComplexCLE_symm_one h),
        show (fun w ↦ fderiv ℝ (fun u ↦ h (toComplexCLE.symm u)) w Complex.I) =
          fun w ↦ Elasticity.planarPartial 1 h (toComplexCLE.symm w)
          from funext (fderiv_comp_toComplexCLE_symm_I h),
        fderiv_comp_toComplexCLE_symm_one, fderiv_comp_toComplexCLE_symm_I]
    linear_combination g (toComplexCLE.symm z) * hlap f - f (toComplexCLE.symm z) * hlap g
  have hbnd : ∀ r : ℝ, 0 ≤ r →
      (∫ θ in -π..π, ωForm (circleMap z₀C r θ) (fun _ ↦ circleMap 0 r θ * Complex.I)) =
      ∫ θ in -π..π, (r : ℂ) * (g (centeredPolarPt z₀ r θ) *
        radialDerivCentered z₀ f (centeredPolarPt z₀ r θ) -
        f (centeredPolarPt z₀ r θ) * radialDerivCentered z₀ g (centeredPolarPt z₀ r θ)) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp [ωForm, dxFormC, dyFormC]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hre : (circleMap 0 r θ * Complex.I).re = -r * Real.sin θ := by
        rw [Complex.mul_I_re, circleMap_zero_im]
        ring
      have him : (circleMap 0 r θ * Complex.I).im = r * Real.cos θ := by
        rw [Complex.mul_I_im, circleMap_zero_re]
      have hω_eval : ωForm (circleMap z₀C r θ) (fun _ ↦ circleMap 0 r θ * Complex.I) =
          (-r * Real.sin θ : ℝ) • p (circleMap z₀C r θ) +
            (r * Real.cos θ : ℝ) • q (circleMap z₀C r θ) := by
        simp only [ωForm, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          dxFormC, dyFormC, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
          ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
          Complex.ofRealCLM_apply, Complex.real_smul, hre, him]
        ring
      rw [hω_eval, radialDerivCentered_polarPt_eq z₀ f hr_pos θ,
        radialDerivCentered_polarPt_eq z₀ g hr_pos θ]
      dsimp only [p, q, fc, gc, z₀C]
      rw [toComplexCLE_symm_circleMap_add z₀ r θ, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
  rw [hbnd b (ha.trans hab), hbnd a ha] at hstokes
  rw [← volume_preserving_toComplexCLE_symm.setIntegral_preimage_emb
    toComplexCLE.symm.toHomeomorph.measurableEmbedding _ _, hpre]
  exact (setIntegral_congr_fun (by measurability) fun z hz ↦ (hext z hz).symm).trans hstokes

/-- Planar Green's second identity on the closed annulus `{x : ℝ^2 | a ≤ ‖x‖ ≤ b}` (`0 ≤ a ≤ b`).
-/
theorem planarGreenSecondIdentityAnnulus
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b},
      (g x * Elasticity.planarScalarLaplacian f x - f x * Elasticity.planarScalarLaplacian g x) =
    (∫ θ in -π..π, (b : ℂ) * (g (Elasticity.polarPt b θ) *
      Elasticity.radialDerivScalar f (Elasticity.polarPt b θ) -
      f (Elasticity.polarPt b θ) * Elasticity.radialDerivScalar g (Elasticity.polarPt b θ))) -
    (∫ θ in -π..π, (a : ℂ) * (g (Elasticity.polarPt a θ) *
      Elasticity.radialDerivScalar f (Elasticity.polarPt a θ) -
      f (Elasticity.polarPt a θ) * Elasticity.radialDerivScalar g (Elasticity.polarPt a θ))) := by
  have h := planarGreenSecondIdentityCenteredAnnulus (0 : EuclideanSpace ℝ (Fin 2)) ha hab
    (fun _ _ ↦ hf.contDiffAt) (fun _ _ ↦ hg.contDiffAt)
  simpa only [sub_zero, centeredPolarPt_zero, radialDerivCentered_zero] using h

/-- Planar Green's second identity on the closed disk `Metric.closedBall 0 R` (`0 ≤ R`). -/
theorem planarGreenSecondIdentityClosedBall
    {f g : EuclideanSpace ℝ (Fin 2) → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      (g x * Elasticity.planarScalarLaplacian f x - f x * Elasticity.planarScalarLaplacian g x) =
    ∫ θ in -π..π, (R : ℂ) * (g (Elasticity.polarPt R θ) *
      Elasticity.radialDerivScalar f (Elasticity.polarPt R θ) -
      f (Elasticity.polarPt R θ) * Elasticity.radialDerivScalar g (Elasticity.polarPt R θ)) := by
  have hset : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ ‖x‖ ∧ ‖x‖ ≤ R} := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right, norm_nonneg]
  rw [hset, planarGreenSecondIdentityAnnulus le_rfl hR hf hg]
  simp

/-! ### Radiation-to-Decay Bridge and Boundary Pairing Vanishing -/

private lemma polarPt_notMem_closedBall {R M : ℝ} (hR : 0 ≤ R) (hM : M < R) (θ : ℝ) :
    Elasticity.polarPt R θ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) M := by
  intro hmem
  rw [Metric.mem_closedBall, dist_zero_right, Elasticity.norm_polarPt hR] at hmem
  linarith

/-- Continuity of `θ ↦ radialDerivScalar v (polarPt R θ)` on `ℝ` for `C^2` fields `v` and `R > 0`.
-/
lemma continuous_radialDerivScalar_polarPt {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hv : ContDiff ℝ 2 v) {R : ℝ} (hR : 0 < R) :
    Continuous (fun θ : ℝ ↦ Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)) := by
  have heq : (fun θ : ℝ ↦ Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)) =
      fun θ ↦ (Real.cos θ : ℂ) * Elasticity.planarPartial 0 v (Elasticity.polarPt R θ) +
        (Real.sin θ : ℂ) * Elasticity.planarPartial 1 v (Elasticity.polarPt R θ) := by
    ext θ
    have hne : Elasticity.polarPt R θ ≠ 0 := fun h0 ↦ by
      have hn := Elasticity.norm_polarPt hR.le θ
      rw [h0, norm_zero] at hn
      linarith
    have hunit : ‖Elasticity.polarPt R θ‖⁻¹ • Elasticity.polarPt R θ =
        Real.cos θ • Elasticity.planarBasis 0 + Real.sin θ • Elasticity.planarBasis 1 := by
      rw [Elasticity.norm_polarPt hR.le θ]
      exact Elasticity.euclideanRealFinTwo_ext
        (by simp [inv_mul_cancel_left₀ hR.ne'])
        (by simp [inv_mul_cancel_left₀ hR.ne'])
    rw [Elasticity.radialDerivScalar_of_ne_zero v hne, hunit, map_add, map_smul, map_smul,
      Complex.real_smul, Complex.real_smul, ← Elasticity.planarPartial_def,
      ← Elasticity.planarPartial_def]
  rw [heq]
  have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt R θ) :=
    Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
  have hc0 := (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 0)).continuous.comp
    ((hv.continuous_fderiv (by norm_num)).comp hc_pol)
  have hc1 := (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 1)).continuous.comp
    ((hv.continuous_fderiv (by norm_num)).comp hc_pol)
  exact ((Complex.continuous_ofReal.comp Real.continuous_cos).mul hc0).add
    ((Complex.continuous_ofReal.comp Real.continuous_sin).mul hc1)

/-- Continuity of `θ ↦ radialDerivCentered z₀ v (centeredPolarPt z₀ R θ)` on `ℝ` for fields
that are locally `C^2` along the circle `‖x - z₀‖ = R` (`R > 0`). -/
lemma continuous_radialDerivCentered_polarPt (z₀ : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2) → ℂ} {R : ℝ} (hR : 0 < R)
    (hv : ∀ θ : ℝ, ContDiffAt ℝ 2 v (centeredPolarPt z₀ R θ)) :
    Continuous (fun θ : ℝ ↦ radialDerivCentered z₀ v (centeredPolarPt z₀ R θ)) := by
  have heq : (fun θ : ℝ ↦ radialDerivCentered z₀ v (centeredPolarPt z₀ R θ)) =
      fun θ ↦ (Real.cos θ : ℂ) * Elasticity.planarPartial 0 v (centeredPolarPt z₀ R θ) +
        (Real.sin θ : ℂ) * Elasticity.planarPartial 1 v (centeredPolarPt z₀ R θ) := by
    ext θ
    rw [centeredPolarPt_def, radialDerivCentered_eq_radialDerivScalar_add]
    have hne : Elasticity.polarPt R θ ≠ 0 := fun h0 ↦ by
      have hn := Elasticity.norm_polarPt hR.le θ
      rw [h0, norm_zero] at hn
      linarith
    have hunit : ‖Elasticity.polarPt R θ‖⁻¹ • Elasticity.polarPt R θ =
        Real.cos θ • Elasticity.planarBasis 0 + Real.sin θ • Elasticity.planarBasis 1 := by
      rw [Elasticity.norm_polarPt hR.le θ]
      exact Elasticity.euclideanRealFinTwo_ext
        (by simp [inv_mul_cancel_left₀ hR.ne'])
        (by simp [inv_mul_cancel_left₀ hR.ne'])
    rw [Elasticity.radialDerivScalar_of_ne_zero _ hne, hunit, map_add, map_smul, map_smul,
      Complex.real_smul, Complex.real_smul, ← Elasticity.planarPartial_def,
      ← Elasticity.planarPartial_def, planarPartial_comp_add_left,
      planarPartial_comp_add_left, ← centeredPolarPt_def]
  rw [heq]
  have hc_pol : Continuous (fun θ : ℝ ↦ centeredPolarPt z₀ R θ) :=
    (continuous_centeredPolarPt z₀).comp (continuous_const.prodMk continuous_id)
  have hpart (j : Fin 2) :
      Continuous (fun θ : ℝ ↦ Elasticity.planarPartial j v (centeredPolarPt z₀ R θ)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hfd : ContinuousAt (fderiv ℝ v) (centeredPolarPt z₀ R θ) :=
      ((hv θ).fderiv_right (m := 1) (by norm_num)).continuousAt
    have hp_at : ContinuousAt (Elasticity.planarPartial j v) (centeredPolarPt z₀ R θ) :=
      ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.continuousAt).comp
        hfd
    exact hp_at.comp hc_pol.continuousAt
  exact ((Complex.continuous_ofReal.comp Real.continuous_cos).mul (hpart 0)).add
    ((Complex.continuous_ofReal.comp Real.continuous_sin).mul (hpart 1))

private lemma circle_radiation_integral_split (k : ℝ) {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hv : ContDiff ℝ 2 v) {R : ℝ} (hR : 0 < R) :
    ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
      Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2 =
      (∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)‖ ^ 2) +
      k ^ 2 * (∫ θ in -π..π, R * ‖v (Elasticity.polarPt R θ)‖ ^ 2) -
      2 * k * (∫ θ in -π..π, R * (star (v (Elasticity.polarPt R θ)) *
        Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)).im) := by
  have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt R θ) :=
    Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
  have hcr := continuous_radialDerivScalar_polarPt hv hR
  have hI1 : IntervalIntegrable (fun θ : ℝ ↦ R * ‖Elasticity.radialDerivScalar v
      (Elasticity.polarPt R θ)‖ ^ 2) volume (-π) π :=
    (continuous_const.mul (hcr.norm.pow 2)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun θ : ℝ ↦ k ^ 2 * R * ‖v (Elasticity.polarPt R θ)‖ ^ 2)
      volume (-π) π :=
    (continuous_const.mul ((hv.continuous.comp hc_pol).norm.pow 2)).intervalIntegrable _ _
  have hI3 : IntervalIntegrable (fun θ : ℝ ↦ 2 * k * (R * (star (v (Elasticity.polarPt R θ)) *
      Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)).im)) volume (-π) π :=
    (continuous_const.mul (continuous_const.mul
      (Complex.continuous_im.comp ((Complex.continuous_conj.comp
        (hv.continuous.comp hc_pol)).mul hcr)))).intervalIntegrable _ _
  have hpt : ∀ θ : ℝ, R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
      Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2 =
      R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)‖ ^ 2 +
        k ^ 2 * R * ‖v (Elasticity.polarPt R θ)‖ ^ 2 -
        2 * k * (R * (star (v (Elasticity.polarPt R θ)) *
          Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)).im) := by
    intro θ
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_sub (hI1.add hI2) hI3,
    intervalIntegral.integral_add hI1 hI2]
  have h2_eq : ∫ θ in -π..π, k ^ 2 * R * ‖v (Elasticity.polarPt R θ)‖ ^ 2 =
      k ^ 2 * ∫ θ in -π..π, R * ‖v (Elasticity.polarPt R θ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    ring
  have h3_eq : ∫ θ in -π..π, 2 * k * (R * (star (v (Elasticity.polarPt R θ)) *
      Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)).im) =
      2 * k * ∫ θ in -π..π, R * (star (v (Elasticity.polarPt R θ)) *
        Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)).im :=
    intervalIntegral.integral_const_mul _ _
  rw [h2_eq, h3_eq]

private lemma tendsto_circle_radiation_integral_zero {k : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hv : ContDiff ℝ 2 v) (hrad : IsOutgoingSommerfeld k v) :
    Tendsto (fun R : ℝ ↦ ∫ θ in -π..π,
      R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos_rad : 0 < Real.sqrt (ε / (2 * (2 * π))) :=
    Real.sqrt_pos.mpr (div_pos hε (by positivity))
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp
    (hrad (Metric.ball_mem_nhds (0 : ℝ) hpos_rad))
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨max M 0 + 1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith [le_max_right M 0]
  have hM_lt : M < R := by linarith [le_max_left M 0]
  have hpt : ∀ θ : ℝ, R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
      Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2 ≤ ε / (2 * (2 * π)) := by
    intro θ
    have hball := hsub (fun hmemK ↦ polarPt_notMem_closedBall hR_pos.le hM_lt θ (hM hmemK))
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
      Elasticity.norm_polarPt hR_pos.le,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg _))] at hball
    have hsq : (Real.sqrt R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖) ^ 2 ≤
        (Real.sqrt (ε / (2 * (2 * π)))) ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg
        (Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
          Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)))]
    rw [mul_pow, Real.sq_sqrt hR_pos.le, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt R θ) :=
    Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
  have hcr := continuous_radialDerivScalar_polarPt hv hR_pos
  have hint : IntervalIntegrable (fun θ : ℝ ↦
      R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2) volume (-π) π :=
    ((continuous_const.mul ((hcr.sub (continuous_const.mul (hv.continuous.comp hc_pol))).norm.pow
      2))).intervalIntegrable _ _
  have hnn : 0 ≤ ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
      Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
      mul_nonneg hR_pos.le (sq_nonneg _)
  have hle : ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
      Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2 ≤ ε / 2 := by
    calc ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
          Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2
        ≤ ∫ _ in -π..π, ε / (2 * (2 * π)) :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint
            intervalIntegrable_const fun θ _ ↦ hpt θ
      _ = (π - -π) * (ε / (2 * (2 * π))) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]
      _ = ε / 2 := by field_simp [Real.pi_ne_zero]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private lemma circle_im_flux_eq {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hv : ContDiff ℝ 2 v)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Complex.imCLM (∫ θ in -π..π, (ρ : ℂ) * (star (v (Elasticity.polarPt ρ θ)) *
      Elasticity.radialDerivScalar v (Elasticity.polarPt ρ θ) -
      v (Elasticity.polarPt ρ θ) *
        Elasticity.radialDerivScalar (fun y ↦ star (v y)) (Elasticity.polarPt ρ θ))) =
      2 * ∫ θ in -π..π, ρ * (star (v (Elasticity.polarPt ρ θ)) *
        Elasticity.radialDerivScalar v (Elasticity.polarPt ρ θ)).im := by
  have hstar_cd : ContDiff ℝ 2 (fun x ↦ star (v x)) := Complex.conjCLE.contDiff.comp hv
  have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt ρ θ) :=
    Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (ρ : ℂ) * (star (v (Elasticity.polarPt ρ θ)) *
      Elasticity.radialDerivScalar v (Elasticity.polarPt ρ θ) -
      v (Elasticity.polarPt ρ θ) *
        Elasticity.radialDerivScalar (fun y ↦ star (v y)) (Elasticity.polarPt ρ θ)))
      volume (-π) π :=
    (continuous_const.mul (((Complex.continuous_conj.comp (hv.continuous.comp hc_pol)).mul
      (continuous_radialDerivScalar_polarPt hv hρ)).sub ((hv.continuous.comp hc_pol).mul
      (continuous_radialDerivScalar_polarPt hstar_cd hρ)))).intervalIntegrable _ _
  rw [← Complex.imCLM.intervalIntegral_comp_comm hint]
  have hpt : ∀ θ : ℝ, Complex.imCLM ((ρ : ℂ) * (star (v (Elasticity.polarPt ρ θ)) *
      Elasticity.radialDerivScalar v (Elasticity.polarPt ρ θ) -
      v (Elasticity.polarPt ρ θ) *
        Elasticity.radialDerivScalar (fun y ↦ star (v y)) (Elasticity.polarPt ρ θ))) =
      2 * (ρ * (star (v (Elasticity.polarPt ρ θ)) *
        Elasticity.radialDerivScalar v (Elasticity.polarPt ρ θ)).im) := by
    intro θ
    rw [radialDerivScalar_star]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ, intervalIntegral.integral_const_mul]

private lemma bddAbove_circle_norm_sq_of_exterior_helmholtz {k R₀ : ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hv : ContDiff ℝ 2 v)
    (hhelm : ∀ x, R₀ < ‖x‖ → Elasticity.planarScalarLaplacian v x + (k ^ 2 : ℂ) * v x = 0)
    (hrad : IsOutgoingSommerfeld k v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R₀ + 1 ≤ R →
      ∫ θ in -π..π, R * ‖v (Elasticity.polarPt R θ)‖ ^ 2 ≤ C := by
  let R₁ : ℝ := R₀ + 1
  have hR₁_pos : 0 < R₁ := by linarith
  have hstar_cd : ContDiff ℝ 2 (fun x ↦ star (v x)) := Complex.conjCLE.contDiff.comp hv
  have hflux_const : ∀ R : ℝ, R₁ ≤ R →
      (∫ θ in -π..π, R * (star (v (Elasticity.polarPt R θ)) *
        Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)).im) =
      (∫ θ in -π..π, R₁ * (star (v (Elasticity.polarPt R₁ θ)) *
        Elasticity.radialDerivScalar v (Elasticity.polarPt R₁ θ)).im) := by
    intro R hR
    have hgreen := planarGreenSecondIdentityAnnulus (f := v) (g := fun x ↦ star (v x))
      hR₁_pos.le hR hv hstar_cd
    have hvol0 : ∫ x in {x : EuclideanSpace ℝ (Fin 2) | R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R},
        (star (v x) * Elasticity.planarScalarLaplacian v x -
          v x * Elasticity.planarScalarLaplacian (fun y ↦ star (v y)) x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have h1 := hhelm x (by linarith [hx.1])
      have h2 := congrArg star h1
      rw [planarScalarLaplacian_star]
      simp only [Complex.star_def, map_add, map_mul, map_zero, map_pow, Complex.conj_ofReal] at h2 ⊢
      linear_combination starRingEnd ℂ (v x) * h1 - v x * h2
    rw [hvol0, eq_comm, sub_eq_zero] at hgreen
    have him := congrArg Complex.imCLM hgreen
    rw [circle_im_flux_eq hv (lt_of_lt_of_le hR₁_pos hR), circle_im_flux_eq hv hR₁_pos] at him
    linarith
  let F₁ : ℝ := ∫ θ in -π..π, R₁ * (star (v (Elasticity.polarPt R₁ θ)) *
    Elasticity.radialDerivScalar v (Elasticity.polarPt R₁ θ)).im
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp
    (tendsto_circle_radiation_integral_zero hv hrad)) 1 zero_lt_one
  let S_img := (fun p : ℝ × ℝ ↦ ‖v (Elasticity.polarPt p.1 p.2)‖ ^ 2) ''
    (Icc R₁ (max R₁ M) ×ˢ Icc (-π) π)
  let B₀ : ℝ := (2 * π) * (max R₁ M * (sSup S_img + 1))
  refine ⟨max (max B₀ 0) ((1 + 2 * k * |F₁|) / k ^ 2), by positivity, fun R hR ↦ ?_⟩
  by_cases hRM : M ≤ R
  · have hrad_le : ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2 ≤ 1 := by
      have hd := hM R hRM
      rw [Real.dist_eq, sub_zero] at hd
      exact (abs_lt.mp hd).2.le
    have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos hR
    have hsplit := circle_radiation_integral_split k hv hR_pos
    have hnn1 : 0 ≤ ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar v
        (Elasticity.polarPt R θ)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
        mul_nonneg hR_pos.le (sq_nonneg _)
    rw [hflux_const R hR] at hsplit
    have hbound : k ^ 2 * (∫ θ in -π..π, R * ‖v (Elasticity.polarPt R θ)‖ ^ 2) ≤
        1 + 2 * k * |F₁| := by nlinarith [hk.le, le_abs_self F₁]
    rw [← le_div_iff₀' (sq_pos_of_pos hk)] at hbound
    exact le_trans hbound (le_max_right _ _)
  · have hle_M : R ≤ max R₁ M := le_trans (le_of_not_ge hRM) (le_max_right _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos hR
    have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt R θ) :=
      Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
    have hint : IntervalIntegrable (fun θ : ℝ ↦ R * ‖v (Elasticity.polarPt R θ)‖ ^ 2)
        volume (-π) π :=
      (continuous_const.mul ((hv.continuous.comp hc_pol).norm.pow 2)).intervalIntegrable _ _
    have hS_bdd : BddAbove S_img :=
      ((isCompact_Icc.prod isCompact_Icc).image
        ((hv.continuous.comp Elasticity.continuous_polarPt).norm.pow 2)).bddAbove
    have hpt_le : ∀ θ ∈ Icc (-π) π, R * ‖v (Elasticity.polarPt R θ)‖ ^ 2 ≤
        max R₁ M * (sSup S_img + 1) := by
      intro θ hθ
      have hmem : ‖v (Elasticity.polarPt R θ)‖ ^ 2 ∈ S_img := ⟨(R, θ), ⟨⟨hR, hle_M⟩, hθ⟩, rfl⟩
      have h1 : ‖v (Elasticity.polarPt R θ)‖ ^ 2 ≤ sSup S_img + 1 :=
        le_trans (le_csSup hS_bdd hmem) (by linarith)
      have h2 : 0 ≤ sSup S_img + 1 := by linarith [sq_nonneg ‖v (Elasticity.polarPt R θ)‖]
      exact mul_le_mul hle_M h1 (sq_nonneg _) (by positivity)
    have hint_le : ∫ θ in -π..π, R * ‖v (Elasticity.polarPt R θ)‖ ^ 2 ≤ B₀ := by
      calc ∫ θ in -π..π, R * ‖v (Elasticity.polarPt R θ)‖ ^ 2
          ≤ ∫ _ in -π..π, max R₁ M * (sSup S_img + 1) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint
              intervalIntegrable_const hpt_le
        _ = B₀ := by
          simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, B₀]
          ring
    exact le_trans hint_le (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma sq_intervalIntegral_two_pi_le {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (2 * π))
    (hf2 : IntervalIntegrable (fun θ ↦ f θ ^ 2) volume 0 (2 * π)) :
    (∫ θ in (0 : ℝ)..(2 * π), f θ) ^ 2 ≤
      (2 * π) * ∫ θ in (0 : ℝ)..(2 * π), f θ ^ 2 := by
  let I : ℝ := ∫ θ in (0 : ℝ)..(2 * π), f θ
  let L : ℝ := 2 * π
  have hI1 := hf2.const_mul (L ^ 2)
  have hI2 := hf.const_mul (2 * L * I)
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), (L * f θ - I) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ sq_nonneg _
  have hexp : ∫ θ in (0 : ℝ)..(2 * π), (L * f θ - I) ^ 2 =
      L ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), f θ ^ 2) - 2 * L * I * I + L * I ^ 2 := by
    rw [intervalIntegral.integral_congr
        (fun θ _ ↦ (by ring : (L * f θ - I) ^ 2 = L ^ 2 * f θ ^ 2 - 2 * L * I * f θ + I ^ 2)),
      intervalIntegral.integral_add (hI1.sub hI2) intervalIntegrable_const,
      intervalIntegral.integral_sub hI1 hI2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hfac : L * (L * (∫ θ in (0 : ℝ)..(2 * π), f θ ^ 2) - I ^ 2) =
      L ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), f θ ^ 2) - 2 * L * I * I + L * I ^ 2 := by ring
  rw [← hfac] at hnn
  linarith [nonneg_of_mul_nonneg_right hnn Real.two_pi_pos]

/-- Exterior radiation-to-decay bridge: any globally `C^2` field solving `Δv + k^2 v = 0` outside a
ball `{x | R₀ < ‖x‖}` (`k > 0`, `R₀ ≥ 0`) with zero radial energy flux across exterior circles and
outgoing Sommerfeld radiation vanishes identically on `{x | R₀ < ‖x‖}` and satisfies
`√‖x‖ * ‖v x‖ → 0` at infinity. -/
theorem exterior_helmholtz_zero_of_zero_flux {k R₀ : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hv : ContDiff ℝ 2 v)
    (hhelm : ∀ x, R₀ < ‖x‖ → Elasticity.planarScalarLaplacian v x + (k ^ 2 : ℂ) * v x = 0)
    (hrad : IsOutgoingSommerfeld k v)
    (hflux : ∀ R : ℝ, R₀ < R →
      ∫ θ in -π..π, R * (star (v (Elasticity.polarPt R θ)) *
        Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)).im = 0) :
    Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖v x‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ → v x = 0 := by
  have hcircle_L2 : Tendsto (fun R : ℝ ↦ ∫ θ in -π..π, R * ‖v (Elasticity.polarPt R θ)‖ ^ 2)
      atTop (𝓝 0) := by
    have hrad_tend := (tendsto_circle_radiation_integral_zero hv hrad).const_mul (k ^ 2)⁻¹
    rw [mul_zero] at hrad_tend
    refine squeeze_zero' ?_ ?_ hrad_tend
    · filter_upwards [eventually_gt_atTop R₀] with R hR
      exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
        mul_nonneg (lt_of_le_of_lt hR₀ hR).le (sq_nonneg _)
    · filter_upwards [eventually_gt_atTop R₀] with R hR
      have hR_pos : 0 < R := lt_of_le_of_lt hR₀ hR
      have hsplit := circle_radiation_integral_split k hv hR_pos
      have hnn1 : 0 ≤ ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar v
          (Elasticity.polarPt R θ)‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
          mul_nonneg hR_pos.le (sq_nonneg _)
      rw [hflux R hR, mul_zero, sub_zero] at hsplit
      have hle : k ^ 2 * (∫ θ in -π..π, R * ‖v (Elasticity.polarPt R θ)‖ ^ 2) ≤
          ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar v (Elasticity.polarPt R θ) -
            Complex.I * (k : ℂ) * v (Elasticity.polarPt R θ)‖ ^ 2 := by linarith
      rw [← le_div_iff₀' (sq_pos_of_pos hk), div_eq_inv_mul] at hle
      exact hle
  have hmode_dec : ∀ n : ℤ,
      Tendsto (fun R : ℝ ↦ Real.sqrt R * ‖Elasticity.angularMode v n R‖) atTop (𝓝 0) := by
    intro n
    have hsq_tend : Tendsto (fun R : ℝ ↦ (Real.sqrt R * ‖Elasticity.angularMode v n R‖) ^ 2)
        atTop (𝓝 0) := by
      have hlim := hcircle_L2.const_mul (1 / (2 * π))
      rw [mul_zero] at hlim
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hlim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [mul_pow, Real.sq_sqrt hR.le, Elasticity.angularMode_def]
      have hpi : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      have hnorm_pi : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
        rw [norm_inv, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
      rw [norm_mul, hnorm_pi, mul_pow]
      have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt R θ) :=
        Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
      have hint_1 : IntervalIntegrable (fun θ : ℝ ↦
          ‖v (Elasticity.polarPt R θ) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖) volume 0 (2 * π) :=
        ((hv.continuous.comp hc_pol).mul (by fun_prop)).norm.intervalIntegrable _ _
      have hint_2 : IntervalIntegrable (fun θ : ℝ ↦
          ‖v (Elasticity.polarPt R θ) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ ^ 2) volume 0 (2 * π) :=
        (((hv.continuous.comp hc_pol).mul (by fun_prop)).norm.pow 2).intervalIntegrable _ _
      have hcs := sq_intervalIntegral_two_pi_le hint_1 hint_2
      have hnorm_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (a := (0 : ℝ)) (b := 2 * π)
        (f := fun θ ↦ v (Elasticity.polarPt R θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
        (by linarith [Real.pi_pos])
      have h2 : ∫ θ in (0 : ℝ)..(2 * π),
          ‖v (Elasticity.polarPt R θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ ^ 2 =
          ∫ θ in (0 : ℝ)..(2 * π), ‖v (Elasticity.polarPt R θ)‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [norm_mul, show -Complex.I * (n : ℂ) * (θ : ℂ) =
          (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h2] at hcs
      have hnorm_sq := le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2) hcs
      have hper : Function.Periodic (fun θ : ℝ ↦ ‖v (Elasticity.polarPt R θ)‖ ^ 2) (2 * π) :=
        fun θ ↦ by simp [Elasticity.polarPt_add_two_pi]
      have h0 := hper.intervalIntegral_add_eq (-π) 0
      rw [show -π + 2 * π = π by ring, zero_add] at h0
      rw [← h0] at hnorm_sq
      have hstep : R * ((2 * π)⁻¹ ^ 2 * ‖∫ θ in (0 : ℝ)..(2 * π),
          v (Elasticity.polarPt R θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ ^ 2) ≤
          R * ((2 * π)⁻¹ ^ 2 * ((2 * π) * ∫ θ in -π..π, ‖v (Elasticity.polarPt R θ)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sq (by positivity)) hR.le
      have halg : R * ((2 * π)⁻¹ ^ 2 * ((2 * π) *
          ∫ θ in -π..π, ‖v (Elasticity.polarPt R θ)‖ ^ 2)) =
          1 / (2 * π) * (R * ∫ θ in -π..π, ‖v (Elasticity.polarPt R θ)‖ ^ 2) := by
        field_simp [hpi]
      rw [halg, ← intervalIntegral.integral_const_mul R] at hstep
      exact hstep
    simpa only [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      Real.sqrt_zero] using hsq_tend.sqrt
  have hv_ext : ∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ → v x = 0 := by
    have hv_on : ContDiffOn ℝ 2 v {x | R₀ < ‖x‖} := hv.contDiffOn
    have hmode : ∀ (n : ℤ) (r : ℝ), R₀ < r → Elasticity.angularMode v n r = 0 := fun n ↦
      Elasticity.besselODE_eq_zero_of_sqrt_tendsto_zero hk hR₀
        (Elasticity.contDiffOn_angularMode hR₀ hv_on n)
        (fun r hr ↦ Elasticity.angularMode_besselODE hR₀ hv_on hhelm n hr) (hmode_dec n)
    intro x hx
    obtain ⟨θ, hθ⟩ := Elasticity.exists_polarPt x
    rw [← hθ]
    exact Elasticity.eq_zero_of_angularMode_eq_zero
      (hv.continuous.comp
        (Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)))
      (fun n ↦ hmode n ‖x‖ hx) θ
  have hdec : Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖v x‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀)ᶜ,
      Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 R₀, isCompact_closedBall _ _, Subset.rfl⟩,
      fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    dsimp only
    rw [hv_ext x hx, norm_zero, mul_zero]
  exact ⟨hdec, Elasticity.eq_zero_exterior_of_helmholtz_of_sqrt_tendsto_zero hk hR₀
    hv.contDiffOn hhelm hdec⟩

/-- Entire radiation-to-decay bridge via `Elasticity.eq_zero_of_entire_helmholtz_of_sommerfeld`:
every entire `C^2` outgoing Helmholtz solution vanishes everywhere and satisfies
`√‖x‖ * ‖v x‖ → 0` at infinity. -/
theorem entire_helmholtz_radiation_to_decay {k : ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hv : ContDiff ℝ 2 v)
    (hhelm : ∀ x, Elasticity.planarScalarLaplacian v x + (k ^ 2 : ℂ) * v x = 0)
    (hrad : IsOutgoingSommerfeld k v) :
    Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖v x‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), v x = 0 := by
  have hzero := Elasticity.eq_zero_of_entire_helmholtz_of_sommerfeld hk hv hhelm hrad
  refine ⟨tendsto_const_nhds.congr' (Eventually.of_forall fun x ↦ by simp [hzero x]), hzero⟩

/-- Exterior vanishing for compactly supported potential perturbations: any globally `C^2`
outgoing Helmholtz solution of `Δv + k^2(1 + q)v = 0` (`k > 0`, `supp q ⊆ {x | ‖x‖ ≤ R₀}`)
vanishes on `{x | R₀ < ‖x‖}` and satisfies `√‖x‖ * ‖v x‖ → 0` at infinity. -/
theorem exterior_homogeneous_helmholtz_eq_zero {k R₀ : ℝ} {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℂ} (hk : 0 < k) (hR₀ : 0 ≤ R₀)
    (hsupp : Function.support q ⊆ {x | ‖x‖ ≤ R₀}) (hv : ContDiff ℝ 2 v)
    (hpde : ∀ x, Elasticity.planarScalarLaplacian v x + (k ^ 2 : ℂ) * (1 + (q x : ℂ)) * v x = 0)
    (hrad : IsOutgoingSommerfeld k v) :
    Tendsto (fun x ↦ Real.sqrt ‖x‖ * ‖v x‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), R₀ < ‖x‖ → v x = 0 := by
  have hstar_cd : ContDiff ℝ 2 (fun x ↦ star (v x)) := Complex.conjCLE.contDiff.comp hv
  have hhelm_ext : ∀ x, R₀ < ‖x‖ →
      Elasticity.planarScalarLaplacian v x + (k ^ 2 : ℂ) * v x = 0 := by
    intro x hx
    have hq0 : q x = 0 := by_contra fun hne ↦ by
      have hle := hsupp (Function.mem_support.mpr hne)
      simp only [mem_ofPred_eq] at hle
      linarith
    have h1 := hpde x
    rw [hq0, Complex.ofReal_zero, add_zero, mul_one] at h1
    exact h1
  have hflux : ∀ R : ℝ, R₀ < R →
      ∫ θ in -π..π, R * (star (v (Elasticity.polarPt R θ)) *
        Elasticity.radialDerivScalar v (Elasticity.polarPt R θ)).im = 0 := by
    intro R hR
    have hR_pos : 0 < R := lt_of_le_of_lt hR₀ hR
    have hgreen := planarGreenSecondIdentityClosedBall (f := v) (g := fun x ↦ star (v x))
      hR_pos.le hv hstar_cd
    have hvol0 : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        (star (v x) * Elasticity.planarScalarLaplacian v x -
          v x * Elasticity.planarScalarLaplacian (fun y ↦ star (v y)) x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      have h1 := hpde x
      have h2 := congrArg star h1
      rw [planarScalarLaplacian_star]
      simp only [Complex.star_def, map_add, map_mul, map_one, map_zero, map_pow,
        Complex.conj_ofReal] at h2 ⊢
      linear_combination starRingEnd ℂ (v x) * h1 - v x * h2
    rw [hvol0] at hgreen
    have him := congrArg Complex.imCLM hgreen.symm
    rw [circle_im_flux_eq hv hR_pos, map_zero] at him
    linarith
  exact exterior_helmholtz_zero_of_zero_flux hk hR₀ hv hhelm_ext hrad hflux

/-- Vanishing of the Green boundary pairing on `∂B_R` as `R → ∞` for two outgoing `C^2` solutions
of the homogeneous Helmholtz equation outside a disk `Metric.closedBall 0 R₀`. -/
theorem boundary_green_pairing_tendsto_zero {k R₀ : ℝ} {w g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hk : 0 < k) (hR₀ : 0 ≤ R₀) (hw : ContDiff ℝ 2 w) (hg : ContDiff ℝ 2 g)
    (hw_helm : ∀ x, R₀ < ‖x‖ → Elasticity.planarScalarLaplacian w x + (k ^ 2 : ℂ) * w x = 0)
    (hg_helm : ∀ x, R₀ < ‖x‖ → Elasticity.planarScalarLaplacian g x + (k ^ 2 : ℂ) * g x = 0)
    (hw_rad : IsOutgoingSommerfeld k w) (hg_rad : IsOutgoingSommerfeld k g) :
    Tendsto (fun R : ℝ ↦ ∫ θ in -π..π, (R : ℂ) *
      (g (Elasticity.polarPt R θ) * Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
      w (Elasticity.polarPt R θ) * Elasticity.radialDerivScalar g (Elasticity.polarPt R θ)))
      atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁nn, hC₁⟩ :=
    bddAbove_circle_norm_sq_of_exterior_helmholtz hk hR₀ hw hw_helm hw_rad
  obtain ⟨C₂, hC₂nn, hC₂⟩ :=
    bddAbove_circle_norm_sq_of_exterior_helmholtz hk hR₀ hg hg_helm hg_rad
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2 * (C₁ + C₂ + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp
    (tendsto_circle_radiation_integral_zero hw hw_rad)) (η * ε / 2) (by positivity)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp
    (tendsto_circle_radiation_integral_zero hg hg_rad)) (η * ε / 2) (by positivity)
  refine ⟨max (R₀ + 1) (max M₁ M₂), fun R hR ↦ ?_⟩
  have hR_ge : R₀ + 1 ≤ R := le_trans (le_max_left _ _) hR
  have hR_pos : 0 < R := by linarith
  have hI₁ : ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
      Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2 ≤ η * ε / 2 := by
    have hd := hM₁ R (le_trans (le_max_left M₁ M₂) (le_trans (le_max_right _ _) hR))
    rw [Real.dist_eq, sub_zero] at hd
    exact (abs_lt.mp hd).2.le
  have hI₂ : ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar g (Elasticity.polarPt R θ) -
      Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ)‖ ^ 2 ≤ η * ε / 2 := by
    have hd := hM₂ R (le_trans (le_max_right M₁ M₂) (le_trans (le_max_right _ _) hR))
    rw [Real.dist_eq, sub_zero] at hd
    exact (abs_lt.mp hd).2.le
  have hyoung : ∀ a b : ℝ, R * (a * b) ≤ η / 2 * (R * a ^ 2) + (2 * η)⁻¹ * (R * b ^ 2) := by
    intro a b
    have hsq := sq_nonneg (η * a - b)
    have h2η : (2 * η)⁻¹ * (2 * η) = 1 := inv_mul_cancel₀ (by positivity)
    have hbase : a * b ≤ η / 2 * a ^ 2 + (2 * η)⁻¹ * b ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (2 * η)⁻¹)]
    nlinarith [mul_le_mul_of_nonneg_left hbase hR_pos.le]
  have hpt_norm : ∀ θ : ℝ, ‖(R : ℂ) * (g (Elasticity.polarPt R θ) *
      Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
      w (Elasticity.polarPt R θ) *
        Elasticity.radialDerivScalar g (Elasticity.polarPt R θ))‖ ≤
      (η / 2 * (R * ‖g (Elasticity.polarPt R θ)‖ ^ 2) +
        (2 * η)⁻¹ * (R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
          Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2)) +
      (η / 2 * (R * ‖w (Elasticity.polarPt R θ)‖ ^ 2) +
        (2 * η)⁻¹ * (R * ‖Elasticity.radialDerivScalar g (Elasticity.polarPt R θ) -
          Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ)‖ ^ 2)) := by
    intro θ
    have hid : (R : ℂ) * (g (Elasticity.polarPt R θ) *
        Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
        w (Elasticity.polarPt R θ) *
          Elasticity.radialDerivScalar g (Elasticity.polarPt R θ)) =
        (R : ℂ) * (g (Elasticity.polarPt R θ) * (Elasticity.radialDerivScalar w
          (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)) -
        w (Elasticity.polarPt R θ) * (Elasticity.radialDerivScalar g
          (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ))) := by ring
    rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have htri : ‖g (Elasticity.polarPt R θ) * (Elasticity.radialDerivScalar w
        (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)) -
        w (Elasticity.polarPt R θ) * (Elasticity.radialDerivScalar g
        (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ))‖ ≤
        ‖g (Elasticity.polarPt R θ)‖ * ‖Elasticity.radialDerivScalar w
          (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ +
        ‖w (Elasticity.polarPt R θ)‖ * ‖Elasticity.radialDerivScalar g
          (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ)‖ := by
      simpa only [norm_mul] using norm_sub_le
        (g (Elasticity.polarPt R θ) * (Elasticity.radialDerivScalar w
          (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)))
        (w (Elasticity.polarPt R θ) * (Elasticity.radialDerivScalar g
          (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ)))
    have hy₁ := hyoung ‖g (Elasticity.polarPt R θ)‖
      ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖
    have hy₂ := hyoung ‖w (Elasticity.polarPt R θ)‖
      ‖Elasticity.radialDerivScalar g (Elasticity.polarPt R θ) -
        Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ)‖
    nlinarith [mul_le_mul_of_nonneg_left htri hR_pos.le]
  have hc_pol : Continuous (fun θ : ℝ ↦ Elasticity.polarPt R θ) :=
    Elasticity.continuous_polarPt.comp (continuous_const.prodMk continuous_id)
  have hcr₁ := continuous_radialDerivScalar_polarPt hw hR_pos
  have hcr₂ := continuous_radialDerivScalar_polarPt hg hR_pos
  have hg_int : IntervalIntegrable (fun θ : ℝ ↦ R * ‖g (Elasticity.polarPt R θ)‖ ^ 2)
      volume (-π) π :=
    (continuous_const.mul ((hg.continuous.comp hc_pol).norm.pow 2)).intervalIntegrable _ _
  have hw_int : IntervalIntegrable (fun θ : ℝ ↦ R * ‖w (Elasticity.polarPt R θ)‖ ^ 2)
      volume (-π) π :=
    (continuous_const.mul ((hw.continuous.comp hc_pol).norm.pow 2)).intervalIntegrable _ _
  have hr₁_int : IntervalIntegrable (fun θ : ℝ ↦ R * ‖Elasticity.radialDerivScalar w
      (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2)
      volume (-π) π :=
    (continuous_const.mul ((hcr₁.sub (continuous_const.mul
      (hw.continuous.comp hc_pol))).norm.pow 2)).intervalIntegrable _ _
  have hr₂_int : IntervalIntegrable (fun θ : ℝ ↦ R * ‖Elasticity.radialDerivScalar g
      (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ)‖ ^ 2)
      volume (-π) π :=
    (continuous_const.mul ((hcr₂.sub (continuous_const.mul
      (hg.continuous.comp hc_pol))).norm.pow 2)).intervalIntegrable _ _
  have hint_rhs := ((hg_int.const_mul (η / 2)).add (hr₁_int.const_mul (2 * η)⁻¹)).add
    ((hw_int.const_mul (η / 2)).add (hr₂_int.const_mul (2 * η)⁻¹))
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le
    (by linarith [Real.pi_pos]) (ae_of_all _ fun θ _ ↦ hpt_norm θ) hint_rhs
  have hrhs_eq : ∫ θ in -π..π,
      (η / 2 * (R * ‖g (Elasticity.polarPt R θ)‖ ^ 2) +
        (2 * η)⁻¹ * (R * ‖Elasticity.radialDerivScalar w (Elasticity.polarPt R θ) -
          Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2)) +
      (η / 2 * (R * ‖w (Elasticity.polarPt R θ)‖ ^ 2) +
        (2 * η)⁻¹ * (R * ‖Elasticity.radialDerivScalar g (Elasticity.polarPt R θ) -
          Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ)‖ ^ 2)) =
      (η / 2 * (∫ θ in -π..π, R * ‖g (Elasticity.polarPt R θ)‖ ^ 2) +
        (2 * η)⁻¹ * (∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar w
          (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2)) +
      (η / 2 * (∫ θ in -π..π, R * ‖w (Elasticity.polarPt R θ)‖ ^ 2) +
        (2 * η)⁻¹ * (∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar g
          (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ)‖ ^ 2)) := by
    rw [intervalIntegral.integral_add ((hg_int.const_mul (η / 2)).add (hr₁_int.const_mul (2 * η)⁻¹))
        ((hw_int.const_mul (η / 2)).add (hr₂_int.const_mul (2 * η)⁻¹)),
      intervalIntegral.integral_add (hg_int.const_mul (η / 2)) (hr₁_int.const_mul (2 * η)⁻¹),
      intervalIntegral.integral_add (hw_int.const_mul (η / 2)) (hr₂_int.const_mul (2 * η)⁻¹),
      intervalIntegral.integral_const_mul (η / 2), intervalIntegral.integral_const_mul (2 * η)⁻¹,
      intervalIntegral.integral_const_mul (η / 2), intervalIntegral.integral_const_mul (2 * η)⁻¹]
  have hb1 := mul_le_mul_of_nonneg_left (hC₂ R hR_ge) (by positivity : 0 ≤ η / 2)
  have hb2 := mul_le_mul_of_nonneg_left (hC₁ R hR_ge) (by positivity : 0 ≤ η / 2)
  have hb3 : (2 * η)⁻¹ * ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar w
      (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * w (Elasticity.polarPt R θ)‖ ^ 2 ≤
      ε / 4 := by
    calc (2 * η)⁻¹ * _ ≤ (2 * η)⁻¹ * (η * ε / 2) := mul_le_mul_of_nonneg_left hI₁ (by positivity)
      _ = ε / 4 := by field_simp [hη.ne']; ring
  have hb4 : (2 * η)⁻¹ * ∫ θ in -π..π, R * ‖Elasticity.radialDerivScalar g
      (Elasticity.polarPt R θ) - Complex.I * (k : ℂ) * g (Elasticity.polarPt R θ)‖ ^ 2 ≤
      ε / 4 := by
    calc (2 * η)⁻¹ * _ ≤ (2 * η)⁻¹ * (η * ε / 2) := mul_le_mul_of_nonneg_left hI₂ (by positivity)
      _ = ε / 4 := by field_simp [hη.ne']; ring
  have hb12 : η / 2 * C₂ + η / 2 * C₁ < ε / 2 := by
    have hne1 : 2 * (C₁ + C₂ + 1) ≠ 0 := by positivity
    have hne2 : C₁ + C₂ + 1 ≠ 0 := by positivity
    have hsum : η / 2 * C₂ + η / 2 * C₁ = ε / 4 * ((C₁ + C₂) / (C₁ + C₂ + 1)) := by
      dsimp only [η]
      field_simp [hne1, hne2]
      ring
    have hfrac : (C₁ + C₂) / (C₁ + C₂ + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    rw [hsum]
    nlinarith
  rw [dist_zero_right]
  linarith [hnorm_int.trans_eq hrhs_eq]

end Papers.arxiv_2503_17535
