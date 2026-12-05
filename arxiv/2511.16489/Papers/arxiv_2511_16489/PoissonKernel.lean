module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario P. Maletzki,
"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits", arXiv:2511.16489 (v1), https://arxiv.org/abs/2511.16489.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Fourier.Summability.Convergence
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# The Unit-Disk Poisson Kernel, Approximate Identity, and Poisson Integral Formulas

This module formalizes Section 1 of Mario P. Maletzki, *"Embedding $H^\infty(\mathbb{D})$ into
$L^\infty(\mathbb{T})$: a proof without non-tangential limits"* (`arXiv:2511.16489v1`), establishing
the normalized arc-length measure bridge on the unit circle $\mathbb{T}$, the unit-disk Poisson
kernel $P_r(\theta)$ and point-indexed kernel $P_z$, the kernel properties $(i)$--$(v)$, the
approximate-identity convergence $\|P_r \ast f - f\|_1 \to 0$ on $L^1(\mathbb{T})$, the Poisson
integral formula for holomorphic functions on $\overline{\mathbb{D}}$ and via radial dilation on
$\mathbb{D}$, and the repaired Poisson integral formula for real- and complex-valued harmonic
functions on arbitrary disks $D(a, R)$.

## Main declarations

* `measurePreserving_homeomorphCircle'`, `measurePreserving_homeomorphCircle'_symm`,
  `unitCircleLpEquiv`, `unitCircleToLp`,
  `integrable_uniformSphereMeasure_iff_intervalIntegrable`,
  `integral_uniformSphereMeasure_eq_intervalIntegral`,
  `integral_uniformSphereMeasure_eq_intervalIntegral_real`,
  `integral_uniformSphereMeasure_eq_intervalIntegral_complex`: measure-preserving bridge
  between `TauCeti.Probability.uniformSphereMeasure ℂ` on `Circle` and normalized Haar measure on
  `AddCircle (2 * Real.pi)`, the isometric `Lp` equivalence `unitCircleLpEquiv`, and the interval
  integral identity over `[-\pi, \pi]`.
* `unitDiskPoissonKernel`, `unitDiskPoissonKernel_eq_div_norm_sq`,
  `circlePoissonKernel_two_pi_coe_eq_unitDiskPoissonKernel`,
  `diskPoissonKernelAngle`, `diskPoissonKernelCircle`,
  `diskPoissonKernelCircle_eq_poissonKernel`,
  `diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel`,
  `diskPoissonKernelAngle_eq_unitDiskPoissonKernel`,
  `diskPoissonKernelContinuousMap`, `diskPoissonKernelL1`,
  `continuous_diskPoissonKernelL1`, `tendsto_norm_diskPoissonKernelL1_div_sub`:
  the unit-disk Poisson kernel $P_r(\theta)$, point-indexed kernels $P_z(t)$ and $P_z(\zeta)$, and
  norm continuity of $z \mapsto P_z$ in $L^1(\mathbb{T})$.
* `strictAntiOn_unitDiskPoissonKernel_Ioo`,
  `antitoneOn_unitDiskPoissonKernel_Icc`, `unitDiskPoissonKernel_pos`,
  `unitDiskPoissonKernel_nonneg`, `unitDiskPoissonKernel_neg`,
  `intervalIntegral_unitDiskPoissonKernel`,
  `tendsto_sSup_unitDiskPoissonKernel_eq_zero`: monotonicity, positivity, evenness, unit
  mass, and far-field decay of $P_r$.
* `unitCirclePoissonConv`, `unitCirclePoissonConvL1`,
  `norm_unitCirclePoissonConvL1_le`, `tendsto_unitCirclePoissonConvL1`,
  `tendsto_norm_unitCirclePoissonConvL1_sub`: Poisson convolution on $\mathbb{T}$ and the
  approximate identity $\|P_r \ast f - f\|_1 \to 0$ as $r \to 1^-$.
* `holomorphic_poissonIntegral_of_differentiableOn_ball_one_add`,
  `holomorphic_poissonIntegral_of_analyticOnNhd_ball_one_add`,
  `holomorphic_poissonIntegral_radial_dilation`,
  `harmonicContOnCl_poissonIntegral_real`,
  `harmonicContOnCl_poissonIntegral_complex`,
  `harmonicOnNhd_unitDisk_poissonIntegral_radial_dilation`: Poisson integral formulas for
  holomorphic functions on $\overline{\mathbb{D}}$ and via radial dilation on $\mathbb{D}$, together
  with the repaired Poisson integral formula for real- and complex-valued harmonic functions on
  disks $D(a, R)$.

## Source correspondence

* Section 1, circle measure and $L^p(\mathbb{T})$ conventions: `unitCircleLpEquiv`,
  `integrable_uniformSphereMeasure_iff_intervalIntegrable`,
  `integral_uniformSphereMeasure_eq_intervalIntegral`.
* Section 1, definition of $P_r(\theta)$ and $P_z$ (lines 182, 219):
  `unitDiskPoissonKernel`, `unitDiskPoissonKernel_eq_div_norm_sq`,
  `diskPoissonKernelAngle`, `diskPoissonKernelCircle`,
  `diskPoissonKernelL1`, `continuous_diskPoissonKernelL1`.
* Section 1, properties $(i)$--$(v)$ and $L^1(\mathbb{T})$ approximate identity (lines 182--192):
  `strictAntiOn_unitDiskPoissonKernel_Ioo`, `unitDiskPoissonKernel_nonneg`,
  `unitDiskPoissonKernel_neg`, `intervalIntegral_unitDiskPoissonKernel`,
  `tendsto_sSup_unitDiskPoissonKernel_eq_zero`, `unitCirclePoissonConvL1`,
  `tendsto_norm_unitCirclePoissonConvL1_sub`.
* Section 1, `\label{Poisson-har}`, Lemma 1, and radial-dilation remark (lines 200--218):
  `harmonicContOnCl_poissonIntegral_real`,
  `harmonicContOnCl_poissonIntegral_complex`,
  `harmonicOnNhd_unitDisk_poissonIntegral_radial_dilation`,
  `holomorphic_poissonIntegral_of_differentiableOn_ball_one_add`,
  `holomorphic_poissonIntegral_of_analyticOnNhd_ball_one_add`,
  `holomorphic_poissonIntegral_radial_dilation`.

## Formalization Notes

* In Section 1, `\label{Poisson-har}` (lines 200--201 of `arXiv:2511.16489v1`), for a function $u$
  harmonic in $D(a, R)$ and continuous on $\overline{D(a, R)}$ and $z = a + \rho e^{i\sigma} \in
  D(a, R)$, the integrand omits the center $a$ and radius $R$ inside $u(e^{it})$ and should read
  $u(a + R e^{it}) P_{\rho / R}(\sigma - t)$. For example, taking $a = 1$, $R = 1$, and
  $u(w) = \Re(w)$, at $\rho = 0$ the printed right-hand side evaluates to
  $\frac{1}{2\pi}\int_{-\pi}^\pi \cos t\,dt = 0 \ne 1 = u(1)$. Here
  `harmonicContOnCl_poissonIntegral_real` and
  `harmonicContOnCl_poissonIntegral_complex` establish the repaired formula with
  $u(a + R e^{it})$.
-/

public section

noncomputable section

open AddCircle Complex Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2511_16489

/-- Canonical positivity fact `0 < 2 * Real.pi` for periodic analysis on `AddCircle (2 * Real.pi)`.
-/
local instance instFactTwoMulPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Unit-Circle Measure, Isometric `Lp` Bridge, and `[-\pi, \pi]` Interval Integrals -/

/-- The angle-to-circle homeomorphism `AddCircle.homeomorphCircle'` preserves normalized Haar
probability measure on `AddCircle (2 * Real.pi)` onto `uniformSphereMeasure ℂ` on `Circle`. -/
theorem measurePreserving_homeomorphCircle' :
    MeasurePreserving (AddCircle.homeomorphCircle' : AddCircle (2 * Real.pi) → Circle)
      (haarAddCircle (T := 2 * Real.pi)) (uniformSphereMeasure ℂ) :=
  ⟨AddCircle.homeomorphCircle'.measurable, map_homeomorphCircle'_haarAddCircle⟩

/-- The inverse homeomorphism `AddCircle.homeomorphCircle'.symm` preserves `uniformSphereMeasure ℂ`
on `Circle` onto normalized Haar probability measure on `AddCircle (2 * Real.pi)`. -/
theorem measurePreserving_homeomorphCircle'_symm :
    MeasurePreserving (AddCircle.homeomorphCircle'.symm : Circle → AddCircle (2 * Real.pi))
      (uniformSphereMeasure ℂ) (haarAddCircle (T := 2 * Real.pi)) := by
  refine ⟨AddCircle.homeomorphCircle'.symm.measurable, ?_⟩
  rw [← map_homeomorphCircle'_haarAddCircle]
  exact MeasurableEquiv.map_symm_map AddCircle.homeomorphCircle'.toMeasurableEquiv

/-- Canonical linear isometric equivalence between `Lp E p (uniformSphereMeasure ℂ)` on `Circle`
and `Lp E p (haarAddCircle (T := 2 * Real.pi))` induced by `AddCircle.homeomorphCircle'`. -/
def unitCircleLpEquiv (𝕜 E : Type*) {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] :
    Lp E p (uniformSphereMeasure ℂ) ≃ₗᵢ[𝕜] Lp E p (haarAddCircle (T := 2 * Real.pi)) :=
  Lp.compMeasurePreservingₗᵢEquiv (E := E) 𝕜 measurePreserving_homeomorphCircle'
    measurePreserving_homeomorphCircle'_symm
    (Eventually.of_forall fun ζ ↦ AddCircle.homeomorphCircle'.apply_symm_apply ζ)

/-- Explicit `Lp.compMeasurePreservingₗᵢEquiv` definition of `unitCircleLpEquiv`. -/
theorem unitCircleLpEquiv_def (𝕜 E : Type*) {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] :
    unitCircleLpEquiv (p := p) 𝕜 E =
      Lp.compMeasurePreservingₗᵢEquiv (E := E) 𝕜 measurePreserving_homeomorphCircle'
        measurePreserving_homeomorphCircle'_symm
        (Eventually.of_forall fun ζ ↦ AddCircle.homeomorphCircle'.apply_symm_apply ζ) := by
  rw [unitCircleLpEquiv]
  rfl

/-- Pointwise action of `unitCircleLpEquiv` via `MeasureTheory.Lp.compMeasurePreserving`. -/
@[grind =]
theorem unitCircleLpEquiv_apply {𝕜 E : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (f : Lp E p (uniformSphereMeasure ℂ)) :
    unitCircleLpEquiv 𝕜 E f =
      Lp.compMeasurePreserving AddCircle.homeomorphCircle' measurePreserving_homeomorphCircle' f :=
  Lp.compMeasurePreservingₗᵢEquiv_apply 𝕜 measurePreserving_homeomorphCircle'
    measurePreserving_homeomorphCircle'_symm
    (Eventually.of_forall fun ζ ↦ AddCircle.homeomorphCircle'.apply_symm_apply ζ) f

/-- Pointwise action of `(unitCircleLpEquiv 𝕜 E).symm` via
`MeasureTheory.Lp.compMeasurePreserving`. -/
@[grind =]
theorem unitCircleLpEquiv_symm_apply {𝕜 E : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (g : Lp E p (haarAddCircle (T := 2 * Real.pi))) :
    (unitCircleLpEquiv 𝕜 E).symm g =
      Lp.compMeasurePreserving AddCircle.homeomorphCircle'.symm
        measurePreserving_homeomorphCircle'_symm g :=
  Lp.compMeasurePreservingₗᵢEquiv_symm_apply 𝕜 measurePreserving_homeomorphCircle'
    measurePreserving_homeomorphCircle'_symm
    (Eventually.of_forall fun ζ ↦ AddCircle.homeomorphCircle'.apply_symm_apply ζ) g

/-- Almost-everywhere evaluation of `unitCircleLpEquiv` via `AddCircle.homeomorphCircle'`.
-/
theorem coeFn_unitCircleLpEquiv {𝕜 E : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (f : Lp E p (uniformSphereMeasure ℂ)) :
    ⇑(unitCircleLpEquiv 𝕜 E f) =ᵐ[haarAddCircle (T := 2 * Real.pi)]
      ⇑f ∘ AddCircle.homeomorphCircle' :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_homeomorphCircle'
    measurePreserving_homeomorphCircle'_symm
    (Eventually.of_forall fun ζ ↦ AddCircle.homeomorphCircle'.apply_symm_apply ζ) f

/-- Almost-everywhere evaluation of `(unitCircleLpEquiv 𝕜 E).symm` via
`AddCircle.homeomorphCircle'.symm`. -/
theorem coeFn_unitCircleLpEquiv_symm {𝕜 E : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (g : Lp E p (haarAddCircle (T := 2 * Real.pi))) :
    ⇑((unitCircleLpEquiv 𝕜 E).symm g) =ᵐ[uniformSphereMeasure ℂ]
      ⇑g ∘ AddCircle.homeomorphCircle'.symm :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm 𝕜 measurePreserving_homeomorphCircle'
    measurePreserving_homeomorphCircle'_symm
    (Eventually.of_forall fun ζ ↦ AddCircle.homeomorphCircle'.apply_symm_apply ζ) g

/-- Bundled continuous-map-to-`Lp` operator on `Circle` with respect to
`TauCeti.Probability.uniformSphereMeasure ℂ`. -/
def unitCircleToLp (𝕜 E : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SecondCountableTopologyEither (AddCircle (2 * Real.pi)) E] :
    C(Circle, E) →L[𝕜] Lp E p (uniformSphereMeasure ℂ) :=
  let pull : C(Circle, E) →L[𝕜] C(AddCircle (2 * Real.pi), E) :=
    LinearMap.mkContinuous
      { toFun := fun F ↦ F.comp (AddCircle.homeomorphCircle' : C(AddCircle (2 * Real.pi), Circle))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun F ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun _ ↦ F.norm_coe_le_norm _
  (unitCircleLpEquiv 𝕜 E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousMap.toLp p (haarAddCircle (T := 2 * Real.pi)) 𝕜).comp pull)

/-- Explicit definition of `unitCircleToLp`. -/
theorem unitCircleToLp_def (𝕜 E : Type*) (p : ℝ≥0∞) [Fact (1 ≤ p)] [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SecondCountableTopologyEither (AddCircle (2 * Real.pi)) E] (F : C(Circle, E)) :
    unitCircleToLp 𝕜 E p F =
      (unitCircleLpEquiv 𝕜 E).symm
        (ContinuousMap.toLp p (haarAddCircle (T := 2 * Real.pi)) 𝕜
          (F.comp (AddCircle.homeomorphCircle' : C(AddCircle (2 * Real.pi), Circle)))) := by
  rw [unitCircleToLp]
  rfl

@[simp, grind =]
theorem unitCircleLpEquiv_unitCircleToLp {𝕜 E : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SecondCountableTopologyEither (AddCircle (2 * Real.pi)) E] (F : C(Circle, E)) :
    unitCircleLpEquiv 𝕜 E (unitCircleToLp 𝕜 E p F) =
      ContinuousMap.toLp p (haarAddCircle (T := 2 * Real.pi)) 𝕜
        (F.comp (AddCircle.homeomorphCircle' : C(AddCircle (2 * Real.pi), Circle))) := by
  rw [unitCircleToLp_def, LinearIsometryEquiv.apply_symm_apply]

@[simp, grind =]
theorem unitCircleLpEquiv_symm_toLp {𝕜 E : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SecondCountableTopologyEither (AddCircle (2 * Real.pi)) E]
    (G : C(AddCircle (2 * Real.pi), E)) :
    (unitCircleLpEquiv 𝕜 E).symm
        (ContinuousMap.toLp p (haarAddCircle (T := 2 * Real.pi)) 𝕜 G) =
      unitCircleToLp 𝕜 E p
        (G.comp (AddCircle.homeomorphCircle'.symm : C(Circle, AddCircle (2 * Real.pi)))) := by
  apply (unitCircleLpEquiv 𝕜 E).injective
  rw [LinearIsometryEquiv.apply_symm_apply, unitCircleLpEquiv_unitCircleToLp]
  congr 1
  ext x
  exact congrArg G (AddCircle.homeomorphCircle'.symm_apply_apply x).symm

/-- Almost-everywhere evaluation of `unitCircleToLp`. -/
theorem coeFn_unitCircleToLp {𝕜 E : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SecondCountableTopologyEither (AddCircle (2 * Real.pi)) E] (F : C(Circle, E)) :
    ⇑(unitCircleToLp 𝕜 E p F) =ᵐ[uniformSphereMeasure ℂ] F := by
  let G : C(AddCircle (2 * Real.pi), E) :=
    F.comp (AddCircle.homeomorphCircle' : C(AddCircle (2 * Real.pi), Circle))
  have h1 : unitCircleToLp 𝕜 E p F =
      (unitCircleLpEquiv 𝕜 E).symm
        (ContinuousMap.toLp p (haarAddCircle (T := 2 * Real.pi)) 𝕜 G) := by
    apply (unitCircleLpEquiv 𝕜 E).injective
    rw [unitCircleLpEquiv_unitCircleToLp, LinearIsometryEquiv.apply_symm_apply]
  rw [h1]
  refine (coeFn_unitCircleLpEquiv_symm _).trans ?_
  refine (measurePreserving_homeomorphCircle'_symm.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (haarAddCircle (T := 2 * Real.pi)) G)).trans ?_
  exact Eventually.of_forall fun ζ ↦ congrArg F (AddCircle.homeomorphCircle'.apply_symm_apply ζ)

private lemma neg_pi_add_two_pi : -Real.pi + 2 * Real.pi = Real.pi := by ring

private lemma integrable_addCircle_iff_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {F : AddCircle (2 * Real.pi) → E} :
    Integrable F (haarAddCircle (T := 2 * Real.pi)) ↔
      IntervalIntegrable (fun t : ℝ ↦ F (t : AddCircle (2 * Real.pi))) volume
        (-Real.pi) Real.pi := by
  let S : Set ℝ := Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  have mS : MeasurableSet S := measurableSet_Ioc
  have h1 : Integrable F (haarAddCircle (T := 2 * Real.pi)) ↔
      Integrable F (volume : Measure (AddCircle (2 * Real.pi))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_ne_top).symm
  have hmap : Measure.map ((↑) : S → AddCircle (2 * Real.pi)) (Measure.comap Subtype.val volume) =
      (volume : Measure (AddCircle (2 * Real.pi))) := by
    have hcomp : ((↑) : S → AddCircle (2 * Real.pi)) =
        ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘ ((↑) : S → ℝ) := rfl
    rw [hcomp, ← Measure.map_map AddCircle.measurable_mk' measurable_subtype_coe,
      map_comap_subtype_coe mS]
    exact (AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)).map_eq
  have h2 : Integrable F (volume : Measure (AddCircle (2 * Real.pi))) ↔
      Integrable (fun t : S ↦ F (t.1 : AddCircle (2 * Real.pi)))
        (Measure.comap Subtype.val volume) := by
    let e := (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).symm
    have he : (⇑e : S → AddCircle (2 * Real.pi)) = fun t : S ↦ (t.1 : AddCircle (2 * Real.pi)) :=
      rfl
    rw [← hmap, ← he]
    exact integrable_map_equiv e F
  have h3 : Integrable (fun t : S ↦ F (t.1 : AddCircle (2 * Real.pi)))
        (Measure.comap Subtype.val volume) ↔
      Integrable (fun t : ℝ ↦ F (t : AddCircle (2 * Real.pi))) (volume.restrict S) := by
    rw [← map_comap_subtype_coe mS]
    exact ((MeasurableEmbedding.subtype_coe mS).integrable_map_iff
      (g := fun t : ℝ ↦ F (t : AddCircle (2 * Real.pi)))).symm
  have h4 : Integrable (fun t : ℝ ↦ F (t : AddCircle (2 * Real.pi))) (volume.restrict S) ↔
      IntervalIntegrable (fun t : ℝ ↦ F (t : AddCircle (2 * Real.pi))) volume
        (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos]), IntegrableOn]
    simp only [S, neg_pi_add_two_pi]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Integrability of `g : Circle → E` with respect to `uniformSphereMeasure ℂ` is equivalent to
interval integrability of `t ↦ g (Circle.exp t)` over `[-Real.pi, Real.pi]`. -/
theorem integrable_uniformSphereMeasure_iff_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {g : Circle → E} :
    Integrable g (uniformSphereMeasure ℂ) ↔
      IntervalIntegrable (fun t : ℝ ↦ g (Circle.exp t)) volume (-Real.pi) Real.pi := by
  have h0 : Integrable g (uniformSphereMeasure ℂ : Measure Circle) ↔
      Integrable (fun x : AddCircle (2 * Real.pi) ↦ g (AddCircle.homeomorphCircle' x))
        (haarAddCircle (T := 2 * Real.pi)) := by
    have heq : (uniformSphereMeasure ℂ : Measure Circle) =
        Measure.map AddCircle.homeomorphCircle'.toMeasurableEquiv
          (haarAddCircle (T := 2 * Real.pi)) :=
      measurePreserving_homeomorphCircle'.map_eq.symm
    rw [heq]
    exact integrable_map_equiv AddCircle.homeomorphCircle'.toMeasurableEquiv g
  exact h0.trans integrable_addCircle_iff_intervalIntegrable

/-- Normalized arc-length integration bridge on `Circle`: integrating `g : Circle → E` against
`uniformSphereMeasure ℂ` equals `(2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi, g (Circle.exp t)`. -/
theorem integral_uniformSphereMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Circle → E) :
    ∫ ζ : Circle, g ζ ∂(uniformSphereMeasure ℂ) =
      (2 * Real.pi)⁻¹ • ∫ t in -Real.pi..Real.pi, g (Circle.exp t) := by
  let h : AddCircle (2 * Real.pi) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  have hh : haarAddCircle.map h.toMeasurableEquiv = uniformSphereMeasure ℂ :=
    map_homeomorphCircle'_haarAddCircle
  let gs : sphere (0 : ℂ) 1 → E := g
  change ∫ ζ : sphere (0 : ℂ) 1, gs ζ ∂(uniformSphereMeasure ℂ) = _
  rw [← hh, integral_map_equiv h.toMeasurableEquiv gs, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi), neg_pi_add_two_pi]
  rfl

/-- Normalized arc-length integration bridge on `Circle` for real-valued functions. -/
theorem integral_uniformSphereMeasure_eq_intervalIntegral_real (g : Circle → ℝ) :
    ∫ ζ : Circle, g ζ ∂(uniformSphereMeasure ℂ) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi, g (Circle.exp t) := by
  rw [integral_uniformSphereMeasure_eq_intervalIntegral, one_div, smul_eq_mul]

/-- Normalized arc-length integration bridge on `Circle` for complex-valued functions. -/
theorem integral_uniformSphereMeasure_eq_intervalIntegral_complex (g : Circle → ℂ) :
    ∫ ζ : Circle, g ζ ∂(uniformSphereMeasure ℂ) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi, g (Circle.exp t) := by
  rw [integral_uniformSphereMeasure_eq_intervalIntegral, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat, one_div]

/-! ### 2. Unit-Disk Poisson Kernel `P_r(θ)` and Point-Indexed Kernel `P_z` -/

/-- The unit-disk Poisson kernel $P_r(\theta) = \frac{1 - r^2}{1 - 2r\cos\theta + r^2}$. -/
def unitDiskPoissonKernel (r θ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

/-- Explicit rational definition of `unitDiskPoissonKernel`. -/
theorem unitDiskPoissonKernel_def (r θ : ℝ) :
    unitDiskPoissonKernel r θ = (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
  rw [unitDiskPoissonKernel]

private lemma norm_sq_one_sub_mul_exp_ofReal_mul_I (r θ : ℝ) :
    ‖1 - (r : ℂ) * exp ((θ : ℂ) * I)‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have h1 : 1 - (r : ℂ) * exp ((θ : ℂ) * I) =
      ((1 - r * Real.cos θ : ℝ) : ℂ) + ((-(r * Real.sin θ) : ℝ) : ℂ) * I := by
    rw [exp_ofReal_mul_I]
    push_cast
    ring
  rw [h1, ← normSq_eq_norm_sq]
  simp only [normSq_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ

private lemma unitDiskPoissonKernel_denom_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  rw [← norm_sq_one_sub_mul_exp_ofReal_mul_I]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
  have hnorm := congrArg norm h
  simp only [norm_one, norm_mul, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I,
    mul_one] at hnorm
  linarith

/-- Complex-modulus representation
$P_r(\theta) = \frac{1 - |r e^{i\theta}|^2}{|1 - r e^{i\theta}|^2}$ for all
$r, \theta \in \mathbb{R}$. -/
theorem unitDiskPoissonKernel_eq_div_norm_sq (r θ : ℝ) :
    unitDiskPoissonKernel r θ =
      (1 - ‖(r : ℂ) * exp ((θ : ℂ) * I)‖ ^ 2) / ‖1 - (r : ℂ) * exp ((θ : ℂ) * I)‖ ^ 2 := by
  rw [unitDiskPoissonKernel_def, norm_sq_one_sub_mul_exp_ofReal_mul_I, norm_mul, norm_real,
    Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one, sq_abs]

@[simp, grind =]
theorem unitDiskPoissonKernel_zero_left (θ : ℝ) :
    unitDiskPoissonKernel 0 θ = 1 := by
  simp [unitDiskPoissonKernel_def]

@[simp, grind =]
theorem unitDiskPoissonKernel_one_left (θ : ℝ) :
    unitDiskPoissonKernel 1 θ = 0 := by
  simp [unitDiskPoissonKernel_def]

/-- Value of `unitDiskPoissonKernel r` at angle `0` for `r ≠ 1`. -/
theorem unitDiskPoissonKernel_zero_right {r : ℝ} (hr : r ≠ 1) :
    unitDiskPoissonKernel r 0 = (1 + r) / (1 - r) := by
  have hsub : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [unitDiskPoissonKernel_def, Real.cos_zero, mul_one,
    show 1 - 2 * r + r ^ 2 = (1 - r) ^ 2 by ring,
    show 1 - r ^ 2 = (1 + r) * (1 - r) by ring]
  field_simp [hsub]

/-- Periodicity of `unitDiskPoissonKernel r` with period `2 * Real.pi`. -/
theorem periodic_unitDiskPoissonKernel (r : ℝ) :
    Function.Periodic (unitDiskPoissonKernel r) (2 * Real.pi) := fun θ ↦ by
  simp only [unitDiskPoissonKernel_def, Real.cos_add_two_pi]

/-- Bridge to `AddCircle.circlePoissonKernel (T := 2 * Real.pi)` for `|r| < 1`. -/
theorem circlePoissonKernel_two_pi_coe_eq_unitDiskPoissonKernel {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    AddCircle.circlePoissonKernel (T := 2 * Real.pi) r (θ : AddCircle (2 * Real.pi)) =
      (unitDiskPoissonKernel r θ : ℂ) := by
  rw [AddCircle.circlePoissonKernel_coe_eq hr, unitDiskPoissonKernel_def]
  congr 3
  field_simp [Real.pi_ne_zero]

/-- Point-indexed unit-disk Poisson kernel $P_z(t) = \frac{1 - |z|^2}{|e^{it} - z|^2}$ in angular
coordinates $t \in \mathbb{R}$. -/
def diskPoissonKernelAngle (z : ℂ) (t : ℝ) : ℝ :=
  (1 - ‖z‖ ^ 2) / ‖(Circle.exp t : ℂ) - z‖ ^ 2

/-- Explicit definition of `diskPoissonKernelAngle`. -/
theorem diskPoissonKernelAngle_def (z : ℂ) (t : ℝ) :
    diskPoissonKernelAngle z t = (1 - ‖z‖ ^ 2) / ‖(Circle.exp t : ℂ) - z‖ ^ 2 := by
  rw [diskPoissonKernelAngle]

/-- Point-indexed unit-disk Poisson kernel $P_z(\zeta) = \frac{1 - |z|^2}{|\zeta - z|^2}$ on
`Circle`. -/
def diskPoissonKernelCircle (z : ℂ) (ζ : Circle) : ℝ :=
  (1 - ‖z‖ ^ 2) / ‖(ζ : ℂ) - z‖ ^ 2

/-- Explicit definition of `diskPoissonKernelCircle`. -/
theorem diskPoissonKernelCircle_def (z : ℂ) (ζ : Circle) :
    diskPoissonKernelCircle z ζ = (1 - ‖z‖ ^ 2) / ‖(ζ : ℂ) - z‖ ^ 2 := by
  rw [diskPoissonKernelCircle]

@[simp, grind =]
theorem diskPoissonKernelCircle_exp (z : ℂ) (t : ℝ) :
    diskPoissonKernelCircle z (Circle.exp t) = diskPoissonKernelAngle z t := by
  rw [diskPoissonKernelCircle_def, diskPoissonKernelAngle_def]

@[simp, grind =]
theorem diskPoissonKernelCircle_zero (ζ : Circle) :
    diskPoissonKernelCircle 0 ζ = 1 := by
  simp [diskPoissonKernelCircle_def]

@[simp, grind =]
theorem diskPoissonKernelAngle_zero (t : ℝ) :
    diskPoissonKernelAngle 0 t = 1 := by
  simp [diskPoissonKernelAngle_def]

/-- `diskPoissonKernelCircle z ζ` agrees with Mathlib's `poissonKernel 0 z (ζ : ℂ)`. -/
theorem diskPoissonKernelCircle_eq_poissonKernel (z : ℂ) (ζ : Circle) :
    diskPoissonKernelCircle z ζ = poissonKernel 0 z (ζ : ℂ) := by
  simp [diskPoissonKernelCircle_def, poissonKernel_def]

private lemma diskPoissonKernelCircle_mul_exp_eq (r σ t : ℝ) :
    diskPoissonKernelCircle ((r : ℂ) * exp ((σ : ℂ) * I)) (Circle.exp t) =
      unitDiskPoissonKernel r (σ - t) := by
  rw [diskPoissonKernelCircle_def, unitDiskPoissonKernel_eq_div_norm_sq]
  have hr1 : ‖(r : ℂ) * exp ((σ : ℂ) * I)‖ ^ 2 = r ^ 2 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have hr2 : ‖(r : ℂ) * exp (((σ - t : ℝ) : ℂ) * I)‖ ^ 2 = r ^ 2 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have hfac : (Circle.exp t : ℂ) - (r : ℂ) * exp ((σ : ℂ) * I) =
      (Circle.exp t : ℂ) * (1 - (r : ℂ) * exp (((σ - t : ℝ) : ℂ) * I)) := by
    rw [Circle.coe_exp, mul_sub, mul_one, mul_left_comm (exp ((t : ℂ) * I)), ← exp_add]
    congr 3; push_cast; ring
  rw [hr1, hr2, hfac, norm_mul, Circle.norm_coe, one_mul]

/-- Polar-coordinate identity $P_{r e^{i\sigma}}(e^{it}) = P_r(\sigma - t)$ for all
$r, \sigma, t \in \mathbb{R}$ (in particular for $0 \le r$). -/
theorem diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel (r σ t : ℝ) :
    diskPoissonKernelCircle ((r : ℂ) * exp ((σ : ℂ) * I)) (Circle.exp t) =
      unitDiskPoissonKernel r (σ - t) :=
  diskPoissonKernelCircle_mul_exp_eq r σ t

/-- Polar-coordinate identity $P_{r e^{i\sigma}}(t) = P_r(\sigma - t)$ for all
$r, \sigma, t \in \mathbb{R}$ (in particular for $0 \le r$). -/
theorem diskPoissonKernelAngle_eq_unitDiskPoissonKernel (r σ t : ℝ) :
    diskPoissonKernelAngle ((r : ℂ) * exp ((σ : ℂ) * I)) t = unitDiskPoissonKernel r (σ - t) :=
  diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t

private lemma norm_sub_ne_zero_of_mem_unitBall (z : ball (0 : ℂ) 1) (ζ : Circle) :
    (ζ : ℂ) - z.1 ≠ 0 := by
  intro h
  have hz : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  have heq : ‖(ζ : ℂ)‖ = ‖z.1‖ := congrArg norm (sub_eq_zero.mp h)
  rw [Circle.norm_coe] at heq
  linarith

/-- Continuity of `ζ ↦ diskPoissonKernelCircle z ζ` on `Circle` when `‖z‖ < 1`. -/
@[fun_prop]
theorem continuous_diskPoissonKernelCircle {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (diskPoissonKernelCircle z) := by
  rw [funext (diskPoissonKernelCircle_def z)]
  refine continuous_const.div (by fun_prop) fun ζ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
  exact norm_sub_ne_zero_of_mem_unitBall ⟨z, mem_ball_zero_iff.mpr hz⟩ ζ

/-- Bundled continuous complex-valued Poisson kernel `ζ ↦ (diskPoissonKernelCircle z.1 ζ : ℂ)` on
`Circle` for `z ∈ ball (0 : ℂ) 1`. -/
def diskPoissonKernelContinuousMap (z : ball (0 : ℂ) 1) : C(Circle, ℂ) :=
  ⟨fun ζ ↦ (diskPoissonKernelCircle z.1 ζ : ℂ),
    continuous_ofReal.comp (continuous_diskPoissonKernelCircle (mem_ball_zero_iff.mp z.2))⟩

/-- Explicit definition of `diskPoissonKernelContinuousMap`. -/
theorem diskPoissonKernelContinuousMap_def (z : ball (0 : ℂ) 1) :
    diskPoissonKernelContinuousMap z =
      ⟨fun ζ ↦ (diskPoissonKernelCircle z.1 ζ : ℂ),
        continuous_ofReal.comp
          (continuous_diskPoissonKernelCircle (mem_ball_zero_iff.mp z.2))⟩ := by
  rw [diskPoissonKernelContinuousMap]

@[simp, grind =]
theorem diskPoissonKernelContinuousMap_apply (z : ball (0 : ℂ) 1) (ζ : Circle) :
    diskPoissonKernelContinuousMap z ζ = (diskPoissonKernelCircle z.1 ζ : ℂ) := by
  rw [diskPoissonKernelContinuousMap_def]
  rfl

/-- Continuity of `z ↦ diskPoissonKernelContinuousMap z` from `ball (0 : ℂ) 1` into `C(Circle, ℂ)`.
-/
@[fun_prop]
theorem continuous_diskPoissonKernelContinuousMap :
    Continuous diskPoissonKernelContinuousMap := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hsub : Continuous fun p : ball (0 : ℂ) 1 × Circle ↦ (p.2 : ℂ) - p.1.1 :=
    (continuous_subtype_val.comp continuous_snd).sub
      (continuous_subtype_val.comp continuous_fst)
  have hden_ne : ∀ p : ball (0 : ℂ) 1 × Circle, ‖(p.2 : ℂ) - p.1.1‖ ^ 2 ≠ 0 :=
    fun p ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (norm_sub_ne_zero_of_mem_unitBall p.1 p.2))
  have hreal : Continuous fun p : ball (0 : ℂ) 1 × Circle ↦ diskPoissonKernelCircle p.1.1 p.2 := by
    simp_rw [diskPoissonKernelCircle_def]
    refine Continuous.div ?_ (hsub.norm.pow 2) hden_ne
    exact continuous_const.sub (((continuous_subtype_val.comp continuous_fst).norm).pow 2)
  exact continuous_ofReal.comp hreal

/-- Bundled $L^1(\mathbb{T})$ Poisson kernel $P_z \in L^1(\mathbb{T})$ for $z \in \mathbb{D}$. -/
def diskPoissonKernelL1 (z : ball (0 : ℂ) 1) : Lp ℂ 1 (uniformSphereMeasure ℂ) :=
  unitCircleToLp ℂ ℂ 1 (diskPoissonKernelContinuousMap z)

/-- Explicit definition of `diskPoissonKernelL1`. -/
theorem diskPoissonKernelL1_def (z : ball (0 : ℂ) 1) :
    diskPoissonKernelL1 z = unitCircleToLp ℂ ℂ 1 (diskPoissonKernelContinuousMap z) := by
  rw [diskPoissonKernelL1]

/-- Almost-everywhere evaluation of `diskPoissonKernelL1 z` on `Circle`. -/
theorem coeFn_diskPoissonKernelL1 (z : ball (0 : ℂ) 1) :
    ⇑(diskPoissonKernelL1 z) =ᵐ[uniformSphereMeasure ℂ]
      fun ζ : Circle ↦ (diskPoissonKernelCircle z.1 ζ : ℂ) :=
  coeFn_unitCircleToLp (diskPoissonKernelContinuousMap z)

/-- Continuity of `z ↦ diskPoissonKernelL1 z` from `ball (0 : ℂ) 1` into `L^1(\mathbb{T})`. -/
@[fun_prop]
theorem continuous_diskPoissonKernelL1 : Continuous diskPoissonKernelL1 := by
  rw [funext diskPoissonKernelL1_def]
  exact (unitCircleToLp ℂ ℂ 1).continuous.comp continuous_diskPoissonKernelContinuousMap

/-- Radial-dilation $L^1(\mathbb{T})$ convergence: for $0 \le r < 1$ and $\sigma \in \mathbb{R}$,
$\|P_{(r / \rho) e^{i\sigma}} - P_{r e^{i\sigma}}\|_1 \to 0$ as $\rho \to 1^-$. -/
theorem tendsto_norm_diskPoissonKernelL1_div_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : ℝ) :
    Tendsto
      (fun ρ : ℝ ↦
        if h : r < ρ ∧ ρ < 1 then
          ‖diskPoissonKernelL1 ⟨((r / ρ : ℝ) : ℂ) * exp ((σ : ℂ) * I), by
              rw [mem_ball_zero_iff, norm_mul, norm_real,
                Real.norm_of_nonneg (div_nonneg hr0 (hr0.trans_lt h.1).le),
                norm_exp_ofReal_mul_I, mul_one]
              exact (div_lt_one (hr0.trans_lt h.1)).mpr h.1⟩ -
            diskPoissonKernelL1 ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
              rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
                norm_exp_ofReal_mul_I, mul_one]
              exact hr1⟩‖
        else 0)
      (𝓝[<] 1) (𝓝 0) := by
  let z₀ : ball (0 : ℂ) 1 := ⟨(r : ℂ) * exp ((σ : ℂ) * I), by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
      norm_exp_ofReal_mul_I, mul_one]
    exact hr1⟩
  let γ : ℝ → ℂ := fun ρ ↦ ((r / max ρ ((r + 1) / 2) : ℝ) : ℂ) * exp ((σ : ℂ) * I)
  have hγ_mem (ρ : ℝ) : γ ρ ∈ ball (0 : ℂ) 1 := by
    have hm_pos : 0 < max ρ ((r + 1) / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hm_gt : r < max ρ ((r + 1) / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg hr0 hm_pos.le),
      norm_exp_ofReal_mul_I, mul_one]
    exact (div_lt_one hm_pos).mpr hm_gt
  let γB : ℝ → ball (0 : ℂ) 1 := fun ρ ↦ ⟨γ ρ, hγ_mem ρ⟩
  have hγB_cont : Continuous γB := by
    refine Continuous.subtype_mk ?_ hγ_mem
    have hm_ne : ∀ ρ : ℝ, max ρ ((r + 1) / 2) ≠ 0 := fun ρ ↦
      (lt_of_lt_of_le (by linarith) (le_max_right ρ ((r + 1) / 2))).ne'
    exact (continuous_ofReal.comp
      (continuous_const.div (continuous_id.max continuous_const) hm_ne)).mul continuous_const
  have hγB_one : γB 1 = z₀ := by
    ext
    simp only [γB, γ, z₀, max_eq_left (show (r + 1) / 2 ≤ 1 by linarith), div_one]
  have hlim : Tendsto (fun ρ : ℝ ↦ ‖diskPoissonKernelL1 (γB ρ) - diskPoissonKernelL1 z₀‖)
      (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (diskPoissonKernelL1 ∘ γB) := continuous_diskPoissonKernelL1.comp hγB_cont
    have ht1 : Tendsto (diskPoissonKernelL1 ∘ γB) (𝓝[<] (1 : ℝ))
        (𝓝 (diskPoissonKernelL1 (γB 1))) :=
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    rw [hγB_one] at ht1
    exact tendsto_iff_norm_sub_tendsto_zero.mp ht1
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (r + 1) / 2 < 1 by linarith)] with ρ hρ
  have hrρ : r < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  simp only [hrρ, and_self, ↓reduceDIte]
  have hpt : γB ρ = ⟨((r / ρ : ℝ) : ℂ) * exp ((σ : ℂ) * I), by
      rw [mem_ball_zero_iff, norm_mul, norm_real,
        Real.norm_of_nonneg (div_nonneg hr0 (hr0.trans_lt hrρ.1).le),
        norm_exp_ofReal_mul_I, mul_one]
      exact (div_lt_one (hr0.trans_lt hrρ.1)).mpr hrρ.1⟩ := by
    ext
    simp only [γB, γ, max_eq_left hρ.1.le]
  rw [hpt]

/-! ### 3. Properties `(i)`–`(v)` of `P_r` and Approximate Identity for `L¹(𝕋)` -/

/-- Property `(i)` on `[0, \pi]`: for `0 ≤ r < 1`, `unitDiskPoissonKernel r` is antitone on
`Icc 0 Real.pi`. -/
theorem antitoneOn_unitDiskPoissonKernel_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AntitoneOn (unitDiskPoissonKernel r) (Icc 0 Real.pi) := by
  have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
  intro x hx y hy hxy
  rw [unitDiskPoissonKernel_def, unitDiskPoissonKernel_def]
  have hcos : Real.cos y ≤ Real.cos x := Real.antitoneOn_cos hx hy hxy
  have hden_le : 1 - 2 * r * Real.cos x + r ^ 2 ≤ 1 - 2 * r * Real.cos y + r ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left hnum (unitDiskPoissonKernel_denom_pos habs x) hden_le

/-- Property `(i)`: for `0 < r < 1`, `unitDiskPoissonKernel r` is strictly decreasing on
`Ioo 0 Real.pi`. -/
theorem strictAntiOn_unitDiskPoissonKernel_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictAntiOn (unitDiskPoissonKernel r) (Ioo 0 Real.pi) := by
  have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hnum : 0 < 1 - r ^ 2 := by nlinarith
  intro x hx y hy hxy
  rw [unitDiskPoissonKernel_def, unitDiskPoissonKernel_def]
  have hcos : Real.cos y < Real.cos x :=
    Real.strictAntiOn_cos (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
  have hden_lt : 1 - 2 * r * Real.cos x + r ^ 2 < 1 - 2 * r * Real.cos y + r ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left hnum (unitDiskPoissonKernel_denom_pos habs x) hden_lt

/-- Strict positivity of `unitDiskPoissonKernel`: for `|r| < 1` and every `σ : ℝ`,
`0 < unitDiskPoissonKernel r σ`. -/
theorem unitDiskPoissonKernel_pos {r : ℝ} (hr : |r| < 1) (σ : ℝ) :
    0 < unitDiskPoissonKernel r σ := by
  rw [unitDiskPoissonKernel_def]
  exact div_pos (by nlinarith [abs_lt.mp hr]) (unitDiskPoissonKernel_denom_pos hr σ)

/-- Property `(ii)`: for `0 ≤ r < 1` and every `σ : ℝ`, `0 ≤ unitDiskPoissonKernel r σ`. -/
theorem unitDiskPoissonKernel_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (σ : ℝ) :
    0 ≤ unitDiskPoissonKernel r σ :=
  (unitDiskPoissonKernel_pos (abs_lt.mpr ⟨by linarith, hr1⟩) σ).le

/-- Property `(iii)`: evenness `P_r(-σ) = P_r(σ)` for all `r, σ : ℝ`. -/
@[simp, grind =]
theorem unitDiskPoissonKernel_neg (r σ : ℝ) :
    unitDiskPoissonKernel r (-σ) = unitDiskPoissonKernel r σ := by
  simp only [unitDiskPoissonKernel_def, Real.cos_neg]

/-- Continuity of `θ ↦ unitDiskPoissonKernel r θ` on `ℝ` when `|r| < 1`. -/
@[fun_prop]
theorem continuous_unitDiskPoissonKernel {r : ℝ} (hr : |r| < 1) :
    Continuous (unitDiskPoissonKernel r) := by
  rw [funext (unitDiskPoissonKernel_def r)]
  exact continuous_const.div (by fun_prop) fun θ ↦ (unitDiskPoissonKernel_denom_pos hr θ).ne'

/-- Property `(iv)` for `|r| < 1`: normalized integral
$\frac{1}{2\pi} \int_{-\pi}^{\pi} P_r(\sigma)\,d\sigma = 1$. -/
theorem intervalIntegral_unitDiskPoissonKernel_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    (1 / (2 * Real.pi)) * ∫ σ in -Real.pi..Real.pi, unitDiskPoissonKernel r σ = 1 := by
  have hmass := AddCircle.integral_circlePoissonKernel (T := 2 * Real.pi) hr
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi), neg_pi_add_two_pi] at hmass
  have hcongr : (∫ σ in -Real.pi..Real.pi,
      AddCircle.circlePoissonKernel (T := 2 * Real.pi) r (σ : AddCircle (2 * Real.pi))) =
      ((∫ σ in -Real.pi..Real.pi, unitDiskPoissonKernel r σ : ℝ) : ℂ) := by
    simp_rw [circlePoissonKernel_two_pi_coe_eq_unitDiskPoissonKernel hr]
    exact intervalIntegral.integral_ofReal
  rw [hcongr, Complex.real_smul, ← Complex.ofReal_mul] at hmass
  rw [one_div]
  exact Complex.ofReal_injective (hmass.trans Complex.ofReal_one.symm)

/-- Property `(iv)`: for `0 ≤ r < 1`,
$\frac{1}{2\pi} \int_{-\pi}^{\pi} P_r(\sigma)\,d\sigma = 1$. -/
theorem intervalIntegral_unitDiskPoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 / (2 * Real.pi)) * ∫ σ in -Real.pi..Real.pi, unitDiskPoissonKernel r σ = 1 :=
  intervalIntegral_unitDiskPoissonKernel_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hr1⟩)

/-- Supremum evaluation on the far-field arc `{t : ℝ | δ ≤ |t| ∧ |t| ≤ Real.pi}`: for `0 ≤ r < 1`
and `0 ≤ δ ≤ Real.pi`, the supremum of `P_r(t)` over `δ ≤ |t| ≤ π` equals `P_r(δ)`. -/
theorem sSup_unitDiskPoissonKernel_eq {r δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi) :
    sSup (unitDiskPoissonKernel r '' {t : ℝ | δ ≤ |t| ∧ |t| ≤ Real.pi}) =
      unitDiskPoissonKernel r δ := by
  refine IsGreatest.csSup_eq ⟨⟨δ, ⟨by rw [abs_of_nonneg hδ0], by rwa [abs_of_nonneg hδ0]⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have h_abs : unitDiskPoissonKernel r |t| = unitDiskPoissonKernel r t := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, unitDiskPoissonKernel_neg]
  rw [← h_abs]
  exact antitoneOn_unitDiskPoissonKernel_Icc hr0 hr1 ⟨hδ0, hδpi⟩ ⟨abs_nonneg t, ht2⟩ ht1

/-- Property `(v)`: for every `0 < δ`,
$\lim_{r \to 1^-} \sup_{\delta \le |t| \le \pi} P_r(t) = 0$. -/
theorem tendsto_sSup_unitDiskPoissonKernel_eq_zero {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun r : ℝ ↦ sSup (unitDiskPoissonKernel r '' {t : ℝ | δ ≤ |t| ∧ |t| ≤ Real.pi}))
      (𝓝[<] 1) (𝓝 0) := by
  by_cases hδpi : δ ≤ Real.pi
  · have hcos_lt : Real.cos δ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ0.le, hδpi⟩ hδ0
    have hden_one : 1 - 2 * (1 : ℝ) * Real.cos δ + (1 : ℝ) ^ 2 ≠ 0 := by linarith
    have hcont_at : ContinuousAt (fun r : ℝ ↦ unitDiskPoissonKernel r δ) 1 := by
      rw [funext (fun r ↦ unitDiskPoissonKernel_def r δ)]
      exact (continuousAt_const.sub (continuousAt_id.pow 2)).div
        (((continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul
          continuousAt_const)).add (continuousAt_id.pow 2))) hden_one
    have hlim : Tendsto (fun r : ℝ ↦ unitDiskPoissonKernel r δ) (𝓝[<] 1) (𝓝 0) := by
      simpa only [unitDiskPoissonKernel_one_left] using
        hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (sSup_unitDiskPoissonKernel_eq hr.1.le hr.2 hδ0.le hδpi).symm
  · have hempty : {t : ℝ | δ ≤ |t| ∧ |t| ≤ Real.pi} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ⟨ht1, ht2⟩ ↦ hδpi (ht1.trans ht2)
    simp only [hempty, image_empty, Real.sSup_empty]
    exact tendsto_const_nhds

/-- Unbundled Poisson convolution on `Circle`: for `|r| < 1`,
`(P_r * f)(ζ) = ∫ ξ : Circle, f ξ * (poissonKernel 0 (r * ζ) ξ : ℂ) ∂(uniformSphereMeasure ℂ)`,
and `0` for `1 ≤ |r|`. -/
def unitCirclePoissonConv (r : ℝ) (f : Circle → ℂ) (ζ : Circle) : ℂ :=
  if |r| < 1 then
    ∫ ξ : Circle, f ξ * (diskPoissonKernelCircle ((r : ℂ) * (ζ : ℂ)) ξ : ℂ)
      ∂(uniformSphereMeasure ℂ)
  else 0

/-- Explicit definition of `unitCirclePoissonConv`. -/
theorem unitCirclePoissonConv_def (r : ℝ) (f : Circle → ℂ) (ζ : Circle) :
    unitCirclePoissonConv r f ζ =
      if |r| < 1 then
        ∫ ξ : Circle, f ξ * (diskPoissonKernelCircle ((r : ℂ) * (ζ : ℂ)) ξ : ℂ)
          ∂(uniformSphereMeasure ℂ)
      else 0 := by
  rw [unitCirclePoissonConv]

@[simp, grind =]
theorem unitCirclePoissonConv_of_one_le_abs {r : ℝ} (hr : 1 ≤ |r|) (f : Circle → ℂ) (ζ : Circle) :
    unitCirclePoissonConv r f ζ = 0 := by
  rw [unitCirclePoissonConv_def]
  simp [not_lt.mpr hr]

/-- Interval-integral formula on `[-\pi, \pi]` for `unitCirclePoissonConv` when
`0 ≤ r < 1`. -/
theorem unitCirclePoissonConv_exp_eq_intervalIntegral {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Circle → ℂ) (σ : ℝ) :
    unitCirclePoissonConv r f (Circle.exp σ) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
        f (Circle.exp t) * (unitDiskPoissonKernel r (σ - t) : ℂ) := by
  have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  rw [unitCirclePoissonConv_def]
  simp only [habs, ↓reduceIte]
  rw [integral_uniformSphereMeasure_eq_intervalIntegral_complex]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Circle.coe_exp, diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel r σ t]

/-- Pointwise bridge between `unitCirclePoissonConv` on `Circle` and
`AddCircle.circlePoissonMean` on `AddCircle (2 * Real.pi)`. -/
theorem unitCirclePoissonConv_homeomorphCircle'_eq {r : ℝ} {f : Circle → ℂ}
    (hf : Integrable f (uniformSphereMeasure ℂ)) (x : AddCircle (2 * Real.pi)) :
    unitCirclePoissonConv r f (AddCircle.homeomorphCircle' x) =
      AddCircle.circlePoissonMean r (f ∘ AddCircle.homeomorphCircle') x := by
  have hf_add : Integrable (f ∘ AddCircle.homeomorphCircle')
      (haarAddCircle (T := 2 * Real.pi)) :=
    integrable_addCircle_iff_intervalIntegrable.mpr
      (integrable_uniformSphereMeasure_iff_intervalIntegrable.mp hf)
  rw [AddCircle.circlePoissonMean_eq_circleConv r hf_add x]
  by_cases hr : |r| < 1
  · obtain ⟨σ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change unitCirclePoissonConv r f (Circle.exp σ) =
      AddCircle.circleConv (AddCircle.circlePoissonKernel r)
        (f ∘ AddCircle.homeomorphCircle') (σ : AddCircle (2 * Real.pi))
    rw [unitCirclePoissonConv_def]
    simp only [hr, ↓reduceIte]
    rw [integral_uniformSphereMeasure_eq_intervalIntegral,
      AddCircle.circleConv_eq_swap, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi), neg_pi_add_two_pi]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hcoe : (σ : AddCircle (2 * Real.pi)) - (t : AddCircle (2 * Real.pi)) =
        ((σ - t : ℝ) : AddCircle (2 * Real.pi)) := by rw [← QuotientAddGroup.mk_sub]
    rw [hcoe, circlePoissonKernel_two_pi_coe_eq_unitDiskPoissonKernel hr (σ - t),
      Circle.coe_exp, diskPoissonKernelCircle_mul_exp_eq r σ t]
    dsimp only [Function.comp_apply]
    change f (Circle.exp t) * (unitDiskPoissonKernel r (σ - t) : ℂ) =
      (unitDiskPoissonKernel r (σ - t) : ℂ) • f (Circle.exp t)
    rw [smul_eq_mul, mul_comm]
  · rw [unitCirclePoissonConv_of_one_le_abs (not_lt.mp hr)]
    have hzero : AddCircle.circlePoissonKernel (T := 2 * Real.pi) r = 0 :=
      funext (AddCircle.circlePoissonKernel_of_one_le_abs (not_lt.mp hr))
    rw [hzero, AddCircle.circleConv_zero_left, Pi.zero_apply]

/-- Bundled Poisson convolution `(P_r * f)` on `L^1(\mathbb{T})`, transported from
`AddCircle.circlePoissonMeanLp 1 r` via `unitCircleLpEquiv`. -/
def unitCirclePoissonConvL1 (r : ℝ) (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) :
    Lp ℂ 1 (uniformSphereMeasure ℂ) :=
  (unitCircleLpEquiv ℂ ℂ).symm (AddCircle.circlePoissonMeanLp 1 r (unitCircleLpEquiv ℂ ℂ f))

/-- Explicit definition of `unitCirclePoissonConvL1`. -/
theorem unitCirclePoissonConvL1_def (r : ℝ) (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) :
    unitCirclePoissonConvL1 r f =
      (unitCircleLpEquiv ℂ ℂ).symm
        (AddCircle.circlePoissonMeanLp 1 r (unitCircleLpEquiv ℂ ℂ f)) := by
  rw [unitCirclePoissonConvL1]

@[simp, grind =]
theorem unitCircleLpEquiv_unitCirclePoissonConvL1 (r : ℝ)
    (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) :
    unitCircleLpEquiv ℂ ℂ (unitCirclePoissonConvL1 r f) =
      AddCircle.circlePoissonMeanLp 1 r (unitCircleLpEquiv ℂ ℂ f) := by
  rw [unitCirclePoissonConvL1_def, LinearIsometryEquiv.apply_symm_apply]

/-- Almost-everywhere evaluation of `unitCirclePoissonConvL1 r f` on `Circle`: it agrees
almost everywhere with `unitCirclePoissonConv r f`. -/
theorem coeFn_unitCirclePoissonConvL1 (r : ℝ) (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) :
    ⇑(unitCirclePoissonConvL1 r f) =ᵐ[uniformSphereMeasure ℂ]
      unitCirclePoissonConv r f := by
  let fn : Circle → ℂ := ⇑f
  have h1 := coeFn_unitCircleLpEquiv_symm (𝕜 := ℂ)
    (AddCircle.circlePoissonMeanLp 1 r (unitCircleLpEquiv ℂ ℂ f))
  rw [← unitCirclePoissonConvL1_def] at h1
  have h2 := measurePreserving_homeomorphCircle'_symm.quasiMeasurePreserving.ae_eq_comp
    (AddCircle.coeFn_circlePoissonMeanLp 1 r (unitCircleLpEquiv ℂ ℂ f))
  have hf_ae : ⇑(unitCircleLpEquiv ℂ ℂ f) =ᵐ[haarAddCircle (T := 2 * Real.pi)]
      fn ∘ AddCircle.homeomorphCircle' :=
    coeFn_unitCircleLpEquiv (𝕜 := ℂ) f
  have hf_int : Integrable fn (uniformSphereMeasure ℂ) :=
    (Lp.memLp f).integrable le_rfl
  have hg_int : Integrable (unitCircleLpEquiv ℂ ℂ f) (haarAddCircle (T := 2 * Real.pi)) :=
    (Lp.memLp (unitCircleLpEquiv ℂ ℂ f)).integrable le_rfl
  have hmean_eq : ∀ x : AddCircle (2 * Real.pi),
      AddCircle.circlePoissonMean r (unitCircleLpEquiv ℂ ℂ f) x =
        AddCircle.circlePoissonMean r (fn ∘ AddCircle.homeomorphCircle') x := fun x ↦ by
    have hf_comp_int : Integrable (fn ∘ AddCircle.homeomorphCircle')
        (haarAddCircle (T := 2 * Real.pi)) := hg_int.congr hf_ae
    rw [AddCircle.circlePoissonMean_eq_circleConv r hg_int x,
      AddCircle.circlePoissonMean_eq_circleConv r hf_comp_int x,
      AddCircle.circleConv_eq_swap, AddCircle.circleConv_eq_swap]
    exact integral_congr_ae (hf_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  refine (h1.trans h2).trans (Eventually.of_forall fun ζ ↦ ?_)
  let ζc : Circle := ζ
  have hstep := (hmean_eq (AddCircle.homeomorphCircle'.symm ζc)).trans
    (unitCirclePoissonConv_homeomorphCircle'_eq hf_int (AddCircle.homeomorphCircle'.symm ζc)).symm
  exact hstep.trans (congrArg (unitCirclePoissonConv r fn)
    (AddCircle.homeomorphCircle'.apply_symm_apply ζc))

/-- Contractivity of Poisson convolution on $L^1(\mathbb{T})$: $\|P_r \ast f\|_1 \le \|f\|_1$. -/
theorem norm_unitCirclePoissonConvL1_le (r : ℝ) (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) :
    ‖unitCirclePoissonConvL1 r f‖ ≤ ‖f‖ := by
  rw [unitCirclePoissonConvL1_def, LinearIsometryEquiv.norm_map]
  exact (AddCircle.norm_circlePoissonMeanLp_le 1 r (unitCircleLpEquiv ℂ ℂ f)).trans_eq
    (LinearIsometryEquiv.norm_map (unitCircleLpEquiv ℂ ℂ) f)

/-- Approximate identity on $L^1(\mathbb{T})$ (`Tendsto` form): `P_r * f → f` in $L^1(\mathbb{T})$
as `r → 1⁻`. -/
theorem tendsto_unitCirclePoissonConvL1 (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) :
    Tendsto (fun r : ℝ ↦ unitCirclePoissonConvL1 r f) (𝓝[<] 1) (𝓝 f) := by
  have h := ((unitCircleLpEquiv ℂ ℂ).symm.continuous.tendsto
    (unitCircleLpEquiv ℂ ℂ f)).comp
    (AddCircle.tendsto_circlePoissonMeanLp 1 ENNReal.one_ne_top (unitCircleLpEquiv ℂ ℂ f))
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.congr fun r ↦ (unitCirclePoissonConvL1_def r f).symm

/-- Approximate identity on $L^1(\mathbb{T})$ (norm difference form):
$\|P_r \ast f - f\|_1 \to 0$ as $r \to 1^-$. -/
theorem tendsto_norm_unitCirclePoissonConvL1_sub (f : Lp ℂ 1 (uniformSphereMeasure ℂ)) :
    Tendsto (fun r : ℝ ↦ ‖unitCirclePoissonConvL1 r f - f‖) (𝓝[<] 1) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_unitCirclePoissonConvL1 f)

/-! ### 4. Repaired Poisson Formula for Harmonic Functions, Holomorphic Case, and Radial Dilation -/

private lemma circleAverage_eq_intervalIntegral_neg_pi_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) (a : ℂ) (R : ℝ) :
    Real.circleAverage g a R =
      (1 / (2 * Real.pi)) • ∫ t in -Real.pi..Real.pi, g (a + (R : ℂ) * exp ((t : ℂ) * I)) := by
  have hper : Function.Periodic (fun t : ℝ ↦ g (circleMap a R t)) (2 * Real.pi) :=
    fun t ↦ congrArg g (periodic_circleMap a R t)
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [neg_pi_add_two_pi, zero_add] at hshift
  rw [Real.circleAverage_def, ← hshift, one_div]
  rfl

private lemma poissonKernel_disk_polar (a : ℂ) {R ρ : ℝ} (hR : 0 < R) (σ t : ℝ) :
    poissonKernel a (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) (a + (R : ℂ) * exp ((t : ℂ) * I)) =
      unitDiskPoissonKernel (ρ / R) (σ - t) := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [← TauCeti.poissonKernel_inv_mul_sub hR_ne]
  have h1 : (R : ℂ)⁻¹ * (a + (ρ : ℂ) * exp ((σ : ℂ) * I) - a) =
      ((ρ / R : ℝ) : ℂ) * exp ((σ : ℂ) * I) := by
    rw [add_sub_cancel_left]; push_cast; field_simp [hR_ne]
  have h2 : (R : ℂ)⁻¹ * (a + (R : ℂ) * exp ((t : ℂ) * I) - a) = (Circle.exp t : ℂ) := by
    rw [add_sub_cancel_left, Circle.coe_exp]; field_simp [hR_ne]
  rw [h1, h2, ← diskPoissonKernelCircle_eq_poissonKernel]
  exact diskPoissonKernelCircle_mul_exp_eq (ρ / R) σ t

/-- **Poisson integral formula for holomorphic functions on a neighborhood of
$\overline{\mathbb{D}}$** (`DifferentiableOn` form): if $\varepsilon > 0$ and
$f : \mathbb{C} \to \mathbb{C}$ is holomorphic on $D(0, 1 + \varepsilon)$, then for every
$0 \le r < 1$ and $\sigma \in \mathbb{R}$,
$f(r e^{i\sigma}) = \frac{1}{2\pi} \int_{-\pi}^{\pi} f(e^{it}) P_r(\sigma - t)\,dt$. -/
theorem holomorphic_poissonIntegral_of_differentiableOn_ball_one_add {ε : ℝ} (hε : 0 < ε)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 (1 + ε))) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (σ : ℝ) :
    f ((r : ℂ) * exp ((σ : ℂ) * I)) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
        f (exp ((t : ℂ) * I)) * (unitDiskPoissonKernel r (σ - t) : ℂ) := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 + ε) :=
    closedBall_subset_ball (by linarith)
  have hdc : DiffContOnCl ℂ f (ball 0 1) :=
    (hf.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hw : (r : ℂ) * exp ((σ : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
      norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hp := (hdc.circleAverage_poissonKernel_smul hw).symm
  rw [hp, circleAverage_eq_intervalIntegral_neg_pi_pi, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hk := poissonKernel_disk_polar 0 zero_lt_one (ρ := r) σ t
  simp only [zero_add, Complex.ofReal_one, one_mul, div_one] at hk ⊢
  change poissonKernel 0 ((r : ℂ) * exp ((σ : ℂ) * I)) (exp ((t : ℂ) * I)) •
    f (exp ((t : ℂ) * I)) = _
  rw [hk, Complex.real_smul, mul_comm]

/-- **Poisson integral formula for analytic functions on a neighborhood of
$\overline{\mathbb{D}}$** (`AnalyticOnNhd` form): if $\varepsilon > 0$ and
$f : \mathbb{C} \to \mathbb{C}$ is complex-analytic on $D(0, 1 + \varepsilon)$, then for every
$0 \le r < 1$ and $\sigma \in \mathbb{R}$,
$f(r e^{i\sigma}) = \frac{1}{2\pi} \int_{-\pi}^{\pi} f(e^{it}) P_r(\sigma - t)\,dt$. -/
theorem holomorphic_poissonIntegral_of_analyticOnNhd_ball_one_add {ε : ℝ} (hε : 0 < ε)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 (1 + ε))) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (σ : ℝ) :
    f ((r : ℂ) * exp ((σ : ℂ) * I)) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
        f (exp ((t : ℂ) * I)) * (unitDiskPoissonKernel r (σ - t) : ℂ) :=
  holomorphic_poissonIntegral_of_differentiableOn_ball_one_add hε hf.differentiableOn hr0 hr1 σ

/-- **Radial-dilation Poisson integral formula for holomorphic functions on $\mathbb{D}$**: if
$f : \mathbb{C} \to \mathbb{C}$ is holomorphic on $\mathbb{D}$ and $0 \le r < \rho < 1$, then
$z \mapsto f(\rho z)$ is holomorphic on $D(0, 1 / \rho)$ and
$f(r e^{i\sigma}) = \frac{1}{2\pi} \int_{-\pi}^{\pi} f(\rho e^{it}) P_{r / \rho}(\sigma - t)\,dt$.
-/
theorem holomorphic_poissonIntegral_radial_dilation {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r ρ : ℝ} (hr0 : 0 ≤ r) (hrρ : r < ρ) (hρ1 : ρ < 1)
    (σ : ℝ) :
    DifferentiableOn ℂ (fun z ↦ f ((ρ : ℂ) * z)) (ball 0 (1 / ρ)) ∧
      f ((r : ℂ) * exp ((σ : ℂ) * I)) =
        (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
          f ((ρ : ℂ) * exp ((t : ℂ) * I)) * (unitDiskPoissonKernel (r / ρ) (σ - t) : ℂ) := by
  have hρ0 : 0 < ρ := hr0.trans_lt hrρ
  have hdiff : DifferentiableOn ℂ (fun z ↦ f ((ρ : ℂ) * z)) (ball 0 (1 / ρ)) := by
    refine hf.comp (differentiableOn_id.const_mul (ρ : ℂ)) fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    exact (lt_div_iff₀' hρ0).mp hz
  refine ⟨hdiff, ?_⟩
  have hε : 0 < 1 / ρ - 1 := sub_pos.mpr ((one_lt_div hρ0).mpr hρ1)
  have hball : 1 + (1 / ρ - 1) = 1 / ρ := by ring
  have hform := holomorphic_poissonIntegral_of_differentiableOn_ball_one_add hε
    (f := fun z ↦ f ((ρ : ℂ) * z)) (by rwa [hball]) (div_nonneg hr0 hρ0.le)
    ((div_lt_one hρ0).mpr hrρ) σ
  have hlhs : (ρ : ℂ) * (((r / ρ : ℝ) : ℂ) * exp ((σ : ℂ) * I)) =
      (r : ℂ) * exp ((σ : ℂ) * I) := by
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    push_cast; field_simp [hρ_ne]
  rwa [hlhs] at hform

/-- **Poisson integral formula for real-valued harmonic functions on $D(a, R)$**: if
$u : \mathbb{C} \to \mathbb{R}$ is harmonic on $D(a, R)$ and continuous on $\overline{D(a, R)}$,
then for $0 < R$, $0 \le \rho < R$, and $\sigma \in \mathbb{R}$,
$u(a + \rho e^{i\sigma}) =
\frac{1}{2\pi} \int_{-\pi}^{\pi} P_{\rho / R}(\sigma - t) u(a + R e^{it})\,dt$. -/
theorem harmonicContOnCl_poissonIntegral_real {u : ℂ → ℝ} {a : ℂ} {R ρ : ℝ}
    (hu : HarmonicContOnCl u (ball a R)) (hR : 0 < R) (hρ0 : 0 ≤ ρ) (hρR : ρ < R) (σ : ℝ) :
    u (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) =
      (1 / (2 * Real.pi)) • ∫ t in -Real.pi..Real.pi,
        unitDiskPoissonKernel (ρ / R) (σ - t) • u (a + (R : ℂ) * exp ((t : ℂ) * I)) := by
  have hw : a + (ρ : ℂ) * exp ((σ : ℂ) * I) ∈ ball a R := by
    rw [mem_ball, dist_self_add_left, norm_mul, norm_real, Real.norm_of_nonneg hρ0,
      norm_exp_ofReal_mul_I, mul_one]
    exact hρR
  rw [← hu.circleAverage_poissonKernel_smul hw, circleAverage_eq_intervalIntegral_neg_pi_pi]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change poissonKernel a (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) (a + (R : ℂ) * exp ((t : ℂ) * I)) •
    u (a + (R : ℂ) * exp ((t : ℂ) * I)) = _
  rw [poissonKernel_disk_polar a hR σ t]

/-- **Poisson integral formula for complex-valued harmonic functions on $D(a, R)$**: if
$u : \mathbb{C} \to \mathbb{C}$ is harmonic on $D(a, R)$ and continuous on $\overline{D(a, R)}$,
then for $0 < R$, $0 \le \rho < R$, and $\sigma \in \mathbb{R}$,
$u(a + \rho e^{i\sigma}) =
\frac{1}{2\pi} \int_{-\pi}^{\pi} P_{\rho / R}(\sigma - t) u(a + R e^{it})\,dt$. -/
theorem harmonicContOnCl_poissonIntegral_complex {u : ℂ → ℂ} {a : ℂ} {R ρ : ℝ}
    (hu : HarmonicContOnCl u (ball a R)) (hR : 0 < R) (hρ0 : 0 ≤ ρ) (hρR : ρ < R) (σ : ℝ) :
    u (a + (ρ : ℂ) * exp ((σ : ℂ) * I)) =
      (1 / (2 * Real.pi)) • ∫ t in -Real.pi..Real.pi,
        unitDiskPoissonKernel (ρ / R) (σ - t) • u (a + (R : ℂ) * exp ((t : ℂ) * I)) := by
  have hcont_ker : Continuous fun t : ℝ ↦ unitDiskPoissonKernel (ρ / R) (σ - t) :=
    (continuous_unitDiskPoissonKernel (abs_lt.mpr
      ⟨by linarith [div_nonneg hρ0 hR.le], (div_lt_one hR).mpr hρR⟩)).comp (by fun_prop)
  have hcont_u : Continuous fun t : ℝ ↦ u (a + (R : ℂ) * exp ((t : ℂ) * I)) := by
    refine hu.continuousOn_ball.comp_continuous (by fun_prop) fun t ↦ ?_
    rw [mem_closedBall, dist_self_add_left, norm_mul, norm_real, Real.norm_of_nonneg hR.le,
      norm_exp_ofReal_mul_I, mul_one]
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ unitDiskPoissonKernel (ρ / R) (σ - t) • u (a + (R : ℂ) * exp ((t : ℂ) * I)))
      volume (-Real.pi) Real.pi :=
    (hcont_ker.smul hcont_u).intervalIntegrable _ _
  have hre := harmonicContOnCl_poissonIntegral_real (hu.comp_CLM Complex.reCLM) hR hρ0 hρR σ
  have him := harmonicContOnCl_poissonIntegral_real (hu.comp_CLM Complex.imCLM) hR hρ0 hρR σ
  apply Complex.ext
  · rw [Function.comp_apply, Complex.reCLM_apply] at hre
    rw [hre, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint, smul_eq_mul]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.real_smul]
  · rw [Function.comp_apply, Complex.imCLM_apply] at him
    rw [him, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint, smul_eq_mul]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by simp [Complex.real_smul]

/-- **Radial-dilation Poisson integral formula for complex-valued harmonic functions on
$\mathbb{D}$**: if $u : \mathbb{C} \to \mathbb{C}$ is harmonic on $\mathbb{D}$ and
$0 \le r < \rho < 1$, then for every $\sigma \in \mathbb{R}$,
$u(r e^{i\sigma}) = \frac{1}{2\pi} \int_{-\pi}^{\pi} u(\rho e^{it}) P_{r / \rho}(\sigma - t)\,dt$.
-/
theorem harmonicOnNhd_unitDisk_poissonIntegral_radial_dilation {u : ℂ → ℂ}
    (hu : HarmonicOnNhd u (ball 0 1)) {r ρ : ℝ} (hr0 : 0 ≤ r) (hrρ : r < ρ) (hρ1 : ρ < 1)
    (σ : ℝ) :
    u ((r : ℂ) * exp ((σ : ℂ) * I)) =
      (1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
        u ((ρ : ℂ) * exp ((t : ℂ) * I)) * (unitDiskPoissonKernel (r / ρ) (σ - t) : ℂ) := by
  have hρ0 : 0 < ρ := hr0.trans_lt hrρ
  have hu_cl : HarmonicContOnCl u (ball 0 ρ) :=
    HarmonicContOnCl.mk_ball (hu.mono (ball_subset_ball hρ1.le))
      (hu.continuousOn.mono (closedBall_subset_ball hρ1))
  have h := harmonicContOnCl_poissonIntegral_complex hu_cl hρ0 hr0 hrρ σ
  simp only [zero_add, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  rw [h]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _

end Papers.arxiv_2511_16489
