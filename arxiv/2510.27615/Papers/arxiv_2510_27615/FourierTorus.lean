module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
public import PaperLib.Analysis.Fourier.PeriodicSobolev.NegativeOrder
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators

import PaperLib.Analysis.TorusSobolev.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Periodic Torus Calculus, Orthonormal Trigonometric Basis, and Cube Fourier Projection

This module formalizes the geometric $2\pi$-periodic torus $\mathbb{T}^d = (\mathbb{R} /
2\pi\mathbb{Z})^d$, its canonical Lebesgue volume measure `torusMeasure d` of mass $(2\pi)^d$,
spatial differential operators and periodic integration by parts, the real orthonormal
trigonometric basis $\phi_k$, and the cube Fourier projection $\mathcal{P}_K$ acting on both
functions and finite empirical measures from Lyu and Lei (`arXiv:2510.27615v3`), proved in Lean
with standard axioms.

## Main declarations

* `Papers.«arxiv-2510.27615».Torus2Pi`, `Papers.«arxiv-2510.27615».torusMeasure`, and
  `Papers.«arxiv-2510.27615».measurePreserving_unitToTorus2Pi`: the $2\pi$-periodic torus
  `Fin d → AddCircle (2 * Real.pi)` with Lebesgue measure of mass `(2 * Real.pi) ^ d`, linked by a
  measure-preserving equivalence to `UnitAddTorus (Fin d)` under `periodicBoxMeasure d (2 * π)`.
* `Papers.«arxiv-2510.27615».TorusContDiff`, `Papers.«arxiv-2510.27615».torusPartialDeriv`,
  `Papers.«arxiv-2510.27615».torusGrad`, `Papers.«arxiv-2510.27615».torusDiv`,
  `Papers.«arxiv-2510.27615».torusLaplacian`, and
  `Papers.«arxiv-2510.27615».integral_torusPartialDeriv_mul` / `integral_torusDiv_mul` /
  `integral_torusLaplacian_mul`: periodic smoothness, spatial partial derivatives, gradient,
  divergence, Laplacian, and periodic integration-by-parts and Green's identities on `Torus2Pi d`.
* `Papers.«arxiv-2510.27615».realTrig1D`, `Papers.«arxiv-2510.27615».realTrigProd`,
  `Papers.«arxiv-2510.27615».integral_realTrigProd_mul`,
  `Papers.«arxiv-2510.27615».torusContDiff_realTrigProd`,
  `Papers.«arxiv-2510.27615».torusPartialDeriv_realTrigProd`, and
  `Papers.«arxiv-2510.27615».torusLaplacian_realTrigProd`: normalized real trigonometric basis on
  `Torus2Pi d`, $L^2(\mathbb{T}^d)$ orthonormality, uniform pointwise bounds, $C^\infty$
  regularity, and exact partial-derivative and Laplacian eigenmode formulas.
* `Papers.«arxiv-2510.27615».cubeModes`, `Papers.«arxiv-2510.27615».cubeProjFun`,
  `Papers.«arxiv-2510.27615».cubeProjMeasure`, `Papers.«arxiv-2510.27615».cubeProjFun_idem`,
  `Papers.«arxiv-2510.27615».integral_cubeProjFun_mul`,
  `Papers.«arxiv-2510.27615».integral_sub_cubeProjFun_sq_add`,
  `Papers.«arxiv-2510.27615».integral_cubeProjFun_sq_le`,
  `Papers.«arxiv-2510.27615».torusGrad_cubeProjMeasure`, and
  `Papers.«arxiv-2510.27615».cubeProjMeasure_dirac_sum`: cube Fourier projection on functions and
  finite measures, $L^2$ self-adjointness, residual orthogonality, Pythagoras identity, Bessel
  contraction, smoothness, exact gradient assembly, and scaled Dirac-sum evaluation.
* `Papers.«arxiv-2510.27615».realTrigPaper1D`, `Papers.«arxiv-2510.27615».realTrigPaperProd`,
  `Papers.«arxiv-2510.27615».cubeProjPaperFun`,
  `Papers.«arxiv-2510.27615».cubeProjPaperFun_not_idem`, and
  `Papers.«arxiv-2510.27615».integral_sub_cubeProjPaperFun_sq_eq_quarter`: uniformly
  `(2 * π)⁻¹/²`-scaled trigonometric family and verification of its `1 / 2` mode attenuation on
  non-zero modes.

## Source correspondence

* Section 2.1 and Section 3 (`\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d`, periodic integration
  by parts): `Torus2Pi`, `torusMeasure`, `torusPartialDeriv`, `torusGrad`, `torusDiv`,
  `torusLaplacian`, `integral_torusPartialDeriv_mul`, `integral_torusDiv_mul`,
  `integral_torusLaplacian_mul`.
* Section 2.5 (displayed equations in `sec:interpolation`, Eq. `eq:Fourier_mode`, and Algorithm 3
  `alg:interpolate`): `realTrig1D`, `realTrigProd`, `cubeModes`, `cubeTrigCoeff`,
  `cubeMeasureCoeff`, `cubeProjFun`, `cubeProjMeasure`, `integral_realTrig1D_mul`,
  `integral_realTrigProd_mul`, `cubeProjFun_idem`, `integral_cubeProjFun_mul`,
  `integral_cubeProjFun_sq`, `integral_sub_cubeProjFun_sq_add`, `integral_cubeProjFun_sq_le`,
  `torusGrad_cubeProjMeasure`, `cubeMeasureCoeff_dirac_sum`, `cubeProjMeasure_dirac_sum`,
  `torusGrad_cubeProjMeasure_dirac_sum`.

## Formalization notes

* In Section 2.5 (`arXiv:2510.27615v3`, `sec:interpolation`), the displayed formula for $\phi_k(x)$
  prints the prefactor $(2\pi)^{-1/2}$ on all modes $k \in \mathbb{Z}$. On $[-\pi, \pi]$,
  $\int_{-\pi}^\pi \cos^2(kx)\,\mathrm{d}x = \int_{-\pi}^\pi \sin^2(kx)\,\mathrm{d}x = \pi$ for
  $k \neq 0$, so $(2\pi)^{-1/2}$ gives $\|\phi_k\|_{L^2}^2 = 1/2$
  (`integral_realTrigPaper1D_sq_ne_zero`), causing the associated truncation `cubeProjPaperFun` to
  scale `cos(x) / √π` by `1 / 2` (`cubeProjPaperFun_realTrig1D_one`), fail projection idempotence
  (`cubeProjPaperFun_not_idem`), and retain constant $L^2$ error `1 / 4` for all $K \ge 1$
  (`integral_sub_cubeProjPaperFun_sq_eq_quarter`). Normalizing non-zero modes by $\pi^{-1/2}$
  (`realTrig1D`) restores exact $L^2(\mathbb{T}^d)$ orthonormality and projection idempotence.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 1. The $2\pi$-Periodic Torus, Volume Measure, and Spatial Differential Operators -/

section TorusGeometry

/-- Fact instance providing `0 < 2 * π` for `AddCircle (2 * π)` measure and Fourier APIs. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The $d$-dimensional $2\pi$-periodic torus `Torus2Pi d = (ℝ / 2πℤ)^d`. -/
abbrev Torus2Pi (d : ℕ) : Type := Fin d → AddCircle (2 * Real.pi)

/-- Canonical Lebesgue measure on `Torus2Pi d`, equal to the product of Lebesgue measures on each
factor `AddCircle (2 * π)` and having total mass `(2 * π) ^ d`. -/
def torusMeasure (d : ℕ) : Measure (Torus2Pi d) :=
  Measure.pi fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi)))

/-- Definitional unfolding of `torusMeasure`. -/
theorem torusMeasure_def (d : ℕ) :
    torusMeasure d = Measure.pi fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi))) :=
  by rfl

/-- `torusMeasure d` equals the global product `volume` on `Torus2Pi d`. -/
theorem torusMeasure_eq_volume (d : ℕ) :
    torusMeasure d = (volume : Measure (Torus2Pi d)) := by
  rw [torusMeasure_def, MeasureTheory.volume_pi]

/-- Total mass of `torusMeasure d` is `(2 * π) ^ d`. -/
@[simp, grind =]
theorem torusMeasure_univ (d : ℕ) :
    torusMeasure d Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  rw [torusMeasure_def, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    AddCircle.measure_univ, ← ENNReal.ofReal_pow (by positivity)]

/-- `torusMeasure d` is a finite measure. -/
instance isFiniteMeasure_torusMeasure (d : ℕ) : IsFiniteMeasure (torusMeasure d) :=
  ⟨by rw [torusMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Canonical additive equivalence `UnitAddTorus (Fin d) ≃+ Torus2Pi d` scaling by `2 * π`. -/
def unitToTorus2Pi (d : ℕ) : UnitAddTorus (Fin d) ≃+ Torus2Pi d :=
  UnitAddTorus.torusScaledEquiv d (by positivity : (2 * Real.pi) ≠ 0)

/-- Evaluation of `unitToTorus2Pi` on real lift vectors. -/
theorem unitToTorus2Pi_coe (d : ℕ) (x : Fin d → ℝ) :
    unitToTorus2Pi d (fun i ↦ (x i : UnitAddCircle)) =
      fun i ↦ ((2 * Real.pi * x i : ℝ) : AddCircle (2 * Real.pi)) :=
  UnitAddTorus.torusScaledEquiv_coe d (by positivity) x

/-- Evaluation of `(unitToTorus2Pi d).symm` on real lift vectors. -/
theorem unitToTorus2Pi_symm_coe (d : ℕ) (x : Fin d → ℝ) :
    (unitToTorus2Pi d).symm (fun i ↦ (x i : AddCircle (2 * Real.pi))) =
      fun i ↦ (((2 * Real.pi)⁻¹ * x i : ℝ) : UnitAddCircle) :=
  UnitAddTorus.torusScaledEquiv_symm_coe d (by positivity) x

/-- Continuous homeomorphism version of `unitToTorus2Pi d`. -/
def unitToTorus2PiHomeomorph (d : ℕ) : UnitAddTorus (Fin d) ≃ₜ Torus2Pi d where
  toEquiv := (unitToTorus2Pi d).toEquiv
  continuous_toFun := UnitAddTorus.continuous_torusScaledEquiv d (by positivity)
  continuous_invFun := UnitAddTorus.continuous_torusScaledEquiv_symm d (by positivity)

/-- Measurable equivalence version of `unitToTorus2Pi d`. -/
def unitToTorus2PiMeasurableEquiv (d : ℕ) : UnitAddTorus (Fin d) ≃ᵐ Torus2Pi d :=
  (unitToTorus2PiHomeomorph d).toMeasurableEquiv

/-- Evaluation of `unitToTorus2PiMeasurableEquiv` agrees with `unitToTorus2Pi`. -/
@[simp] theorem unitToTorus2PiMeasurableEquiv_apply (d : ℕ) (z : UnitAddTorus (Fin d)) :
    unitToTorus2PiMeasurableEquiv d z = unitToTorus2Pi d z := by rfl

/-- Evaluation of `(unitToTorus2PiMeasurableEquiv d).symm` agrees with `(unitToTorus2Pi d).symm`. -/
@[simp] theorem unitToTorus2PiMeasurableEquiv_symm_apply (d : ℕ) (w : Torus2Pi d) :
    (unitToTorus2PiMeasurableEquiv d).symm w = (unitToTorus2Pi d).symm w := by rfl

/-- `unitToTorus2Pi d` is measure-preserving from `periodicBoxMeasure d (2 * π)` to
`torusMeasure d`. -/
theorem measurePreserving_unitToTorus2Pi (d : ℕ) :
    MeasurePreserving (unitToTorus2Pi d)
      (UnitAddTorus.periodicBoxMeasure d (2 * Real.pi)) (torusMeasure d) := by
  have hm : Measurable (unitToTorus2Pi d) :=
    (UnitAddTorus.continuous_torusScaledEquiv d (by positivity)).measurable
  refine ⟨hm, ?_⟩
  let μ' : Measure (Torus2Pi d) :=
    Measure.map (unitToTorus2Pi d) (UnitAddTorus.periodicBoxMeasure d (2 * Real.pi))
  have hfin : IsFiniteMeasure μ' := by dsimp [μ']; infer_instance
  have hinv : μ'.IsAddLeftInvariant := ⟨fun x ↦ by
    dsimp [μ']
    rw [Measure.map_map (continuous_const_add x).measurable hm]
    let z := (unitToTorus2Pi d).symm x
    have hcomp : ((fun y ↦ x + y) ∘ unitToTorus2Pi d) = (unitToTorus2Pi d ∘ fun w ↦ z + w) := by
      ext w i; simp only [Function.comp_apply, map_add, z, AddEquiv.apply_symm_apply]
    rw [hcomp, ← Measure.map_map hm (continuous_const_add z).measurable]
    congr 1
    rw [UnitAddTorus.periodicBoxMeasure_def,
      Measure.map_smul _ (continuous_const_add z).measurable.aemeasurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self z]⟩
  have hpi : (torusMeasure d).IsAddLeftInvariant := by rw [torusMeasure_eq_volume]; infer_instance
  have h1 := Measure.addHaarMeasure_unique μ' (⊤ : TopologicalSpace.PositiveCompacts _)
  have h2 := Measure.addHaarMeasure_unique (torusMeasure d)
    (⊤ : TopologicalSpace.PositiveCompacts _)
  change μ' = torusMeasure d
  rw [h1, h2]; congr 1; dsimp [μ']
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    UnitAddTorus.periodicBoxMeasure_univ, torusMeasure_univ]

/-- Periodic `L²` change-of-variables formula between `Torus2Pi d` and `UnitAddTorus (Fin d)`. -/
theorem integral_torus2Pi_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (f : Torus2Pi d → E) :
    ∫ x : Torus2Pi d, f x ∂torusMeasure d =
      ∫ z : UnitAddTorus (Fin d), f (unitToTorus2Pi d z)
        ∂UnitAddTorus.periodicBoxMeasure d (2 * Real.pi) :=
  ((measurePreserving_unitToTorus2Pi d).integral_comp
    (unitToTorus2PiMeasurableEquiv d).measurableEmbedding f).symm

/-- Real lift `x ↦ f (fun i ↦ (x i : AddCircle (2 * π)))` of a function on `Torus2Pi d`. -/
def torusLift {E : Type*} {d : ℕ} (f : Torus2Pi d → E) (x : Fin d → ℝ) : E :=
  f fun i ↦ (x i : AddCircle (2 * Real.pi))

/-- Definitional unfolding of `torusLift`. -/
theorem torusLift_def {E : Type*} {d : ℕ} (f : Torus2Pi d → E) (x : Fin d → ℝ) :
    torusLift f x = f fun i ↦ (x i : AddCircle (2 * Real.pi)) := by rfl

/-- The lift `torusLift f` is `2π`-periodic in every coordinate. -/
theorem periodic_torusLift {E : Type*} {d : ℕ} (f : Torus2Pi d → E) (m : Fin d → ℤ)
    (x : Fin d → ℝ) :
    torusLift f (fun i ↦ x i + (m i : ℝ) * (2 * Real.pi)) = torusLift f x := by
  simp only [torusLift]; congr 1; ext i
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
    add_zero]

private theorem continuous_of_continuous_torusLift {E : Type*} [TopologicalSpace E] {d : ℕ}
    {f : Torus2Pi d → E} (hf : Continuous (torusLift f)) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro z
  choose x hx using fun i : Fin d ↦ QuotientAddGroup.mk_surjective (z i)
  have hz : (fun i : Fin d ↦ (x i : AddCircle (2 * Real.pi))) = z := funext hx
  rw [ContinuousAt, tendsto_def]; intro U hU
  have hxU : (torusLift f) ⁻¹' U ∈ nhds x :=
    hf.continuousAt.preimage_mem_nhds (by simpa only [torusLift, hz] using hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hxU
  let W : Fin d → Set (AddCircle (2 * Real.pi)) :=
    fun i ↦ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Metric.ball (x i) ε
  have hW_mem : Set.pi Set.univ W ∈ nhds z :=
    set_pi_mem_nhds Set.finite_univ fun i _ ↦ IsOpen.mem_nhds
      (QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ Metric.isOpen_ball)
      ⟨x i, Metric.mem_ball_self hε, hx i⟩
  refine Filter.mem_of_superset hW_mem fun w hw ↦ ?_
  choose y hy_mem hy_eq using fun i : Fin d ↦ hw i (Set.mem_univ i)
  have hdist : dist y x < ε := (dist_pi_lt_iff hε).2 fun i ↦ Metric.mem_ball.1 (hy_mem i)
  have hyU : torusLift f y ∈ U := hball (Metric.mem_ball.2 hdist)
  change f w ∈ U
  simpa only [torusLift, funext hy_eq] using hyU

/-- Smoothness predicate on `Torus2Pi d`: `ContDiff ℝ n (torusLift f)`. -/
def TorusContDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (n : ℕ∞) (f : Torus2Pi d → E) : Prop :=
  ContDiff ℝ n (torusLift f)

/-- Definitional unfolding of `TorusContDiff`. -/
theorem torusContDiff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (n : ℕ∞) (f : Torus2Pi d → E) :
    TorusContDiff n f ↔ ContDiff ℝ n (torusLift f) := by rfl

/-- Any `TorusContDiff n` function on `Torus2Pi d` is continuous. -/
theorem TorusContDiff.continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {n : ℕ∞} {f : Torus2Pi d → E} (hf : TorusContDiff n f) : Continuous f :=
  continuous_of_continuous_torusLift (ContDiff.continuous hf)

/-- Spatial partial derivative `∂_{x_j} f` on `Torus2Pi d`, computed from `fderiv ℝ (torusLift f)`
along `Pi.single j 1`. -/
def torusPartialDeriv {d : ℕ} (j : Fin d) (f : Torus2Pi d → ℝ) (z : Torus2Pi d) : ℝ :=
  fderiv ℝ (torusLift f) (fun i ↦ (z i).out) (Pi.single j 1)

/-- Definitional unfolding of `torusPartialDeriv`. -/
theorem torusPartialDeriv_def {d : ℕ} (j : Fin d) (f : Torus2Pi d → ℝ) (z : Torus2Pi d) :
    torusPartialDeriv j f z =
      fderiv ℝ (torusLift f) (fun i ↦ (z i).out) (Pi.single j 1) := by rfl

/-- On real lift coordinates `x : Fin d → ℝ`, `torusPartialDeriv j f` agrees with the partial
derivative of `torusLift f` at `x` regardless of quotient representative choice. -/
theorem torusPartialDeriv_coe {d : ℕ} (j : Fin d) (f : Torus2Pi d → ℝ) (x : Fin d → ℝ) :
    torusPartialDeriv j f (fun i ↦ (x i : AddCircle (2 * Real.pi))) =
      fderiv ℝ (torusLift f) x (Pi.single j 1) := by
  have hex : ∀ i : Fin d, ∃ m : ℤ,
      ((x i : AddCircle (2 * Real.pi))).out = x i + (m : ℝ) * (2 * Real.pi) := fun i ↦ by
    have hmem : (x i : AddCircle (2 * Real.pi)).out - x i ∈
        AddSubgroup.zmultiples (2 * Real.pi) := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]; simp
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
    exact ⟨m, by rw [zsmul_eq_mul] at hm; linarith⟩
  choose m hm using hex
  have hfper : Function.Periodic (fderiv ℝ (torusLift f))
      fun i ↦ (m i : ℝ) * (2 * Real.pi) := fun y ↦ by
    rw [← fderiv_comp_add_right]; congr 1; funext w; exact periodic_torusLift f m w
  rw [torusPartialDeriv, show (fun i ↦ (x i : AddCircle (2 * Real.pi)).out) =
      x + fun i ↦ (m i : ℝ) * (2 * Real.pi) from funext hm]
  exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) (hfper x)

/-- Continuity of `torusPartialDeriv j f` when `f` is `C¹` on `Torus2Pi d`. -/
theorem continuous_torusPartialDeriv {d : ℕ} (j : Fin d) {f : Torus2Pi d → ℝ}
    (hf : TorusContDiff 1 f) : Continuous (torusPartialDeriv j f) := by
  refine continuous_of_continuous_torusLift ?_
  rw [show torusLift (torusPartialDeriv j f) =
      fun x ↦ fderiv ℝ (torusLift f) x (Pi.single j 1) from funext (torusPartialDeriv_coe j f)]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).continuous.comp
    (hf.continuous_fderiv (by norm_num))

/-- Spatial gradient `∇f : Torus2Pi d → (Fin d → ℝ)` on `Torus2Pi d`. -/
def torusGrad {d : ℕ} (f : Torus2Pi d → ℝ) (z : Torus2Pi d) (j : Fin d) : ℝ :=
  torusPartialDeriv j f z

/-- Spatial divergence `∇ ⋅ F = ∑ j, ∂_{x_j} (F_j)` of a vector field
`F : Torus2Pi d → Fin d → ℝ`. -/
def torusDiv {d : ℕ} (F : Torus2Pi d → Fin d → ℝ) (z : Torus2Pi d) : ℝ :=
  ∑ j : Fin d, torusPartialDeriv j (fun w ↦ F w j) z

/-- Spatial Laplacian `Δf = ∑ j, ∂_{x_j}(∂_{x_j} f)` on `Torus2Pi d`. -/
def torusLaplacian {d : ℕ} (f : Torus2Pi d → ℝ) (z : Torus2Pi d) : ℝ :=
  ∑ j : Fin d, torusPartialDeriv j (torusPartialDeriv j f) z

/-- Definitional unfolding of `torusGrad`. -/
theorem torusGrad_def {d : ℕ} (f : Torus2Pi d → ℝ) (z : Torus2Pi d) (j : Fin d) :
    torusGrad f z j = torusPartialDeriv j f z := by rfl

/-- Definitional unfolding of `torusDiv`. -/
theorem torusDiv_def {d : ℕ} (F : Torus2Pi d → Fin d → ℝ) (z : Torus2Pi d) :
    torusDiv F z = ∑ j : Fin d, torusPartialDeriv j (fun w ↦ F w j) z := by rfl

/-- Definitional unfolding of `torusLaplacian`. -/
theorem torusLaplacian_def {d : ℕ} (f : Torus2Pi d → ℝ) (z : Torus2Pi d) :
    torusLaplacian f z = ∑ j : Fin d, torusPartialDeriv j (torusPartialDeriv j f) z := by rfl

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  have h : Integrable (fun x ↦ ∑ i ∈ s, g i x) μ ∧
      ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      have h_head := hg a (Finset.mem_insert_self a t)
      obtain ⟨h_tail, h_int⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert hat]
      exact ⟨h_head.add h_tail, by rw [integral_add h_head h_tail, h_int]⟩
  exact h.2

private theorem torusPartialDeriv_eq_deriv_slice {d : ℕ} (j : Fin d) (f : Torus2Pi d → ℝ)
    (hf : TorusContDiff 1 f) (x : Fin d → ℝ) :
    torusPartialDeriv j f (fun i ↦ (x i : AddCircle (2 * Real.pi))) =
      deriv (fun t : ℝ ↦ f (Function.update (fun i ↦ (x i : AddCircle (2 * Real.pi))) j
        (t : AddCircle (2 * Real.pi)))) (x j) := by
  rw [torusPartialDeriv_coe]
  let e : Fin d → ℝ := Pi.single j 1
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - x j) • e) ((1 : ℝ) • e) (x j) :=
    ((hasDerivAt_id' (x j)).sub_const (x j)).smul_const e
  have hline : HasDerivAt (fun t : ℝ ↦ x + (t - x j) • e) e (x j) := by
    convert (hasDerivAt_const (x j) x).add h1 using 1; simp
  have hdiff : DifferentiableAt ℝ (torusLift f) (x + (x j - x j) • e) :=
    hf.differentiable (by norm_num) _
  have hfd : HasFDerivAt (torusLift f) (fderiv ℝ (torusLift f) x) (x + (x j - x j) • e) := by
    convert hdiff.hasFDerivAt using 2; simp
  have hcomp := hfd.comp_hasDerivAt (x j) hline
  have heq : ((torusLift f) ∘ fun t : ℝ ↦ x + (t - x j) • e) =
      fun t : ℝ ↦ f (Function.update (fun i ↦ (x i : AddCircle (2 * Real.pi))) j
        (t : AddCircle (2 * Real.pi))) := by
    ext t; simp only [Function.comp_apply, torusLift, e]; congr 1; ext i
    by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
  rw [heq] at hcomp
  simpa [e] using hcomp.deriv.symm

/-- On a `C¹` periodic function `f` on `Torus2Pi d`, the integral of `torusPartialDeriv j f`
over `Torus2Pi d` vanishes. -/
theorem integral_torusPartialDeriv_eq_zero {d : ℕ} (j : Fin d) (f : Torus2Pi d → ℝ)
    (hf : TorusContDiff 1 f) :
    ∫ z : Torus2Pi d, torusPartialDeriv j f z ∂torusMeasure d = 0 := by
  rcases d with _ | n
  · exact Fin.elim0 j
  · let μ := fun _ : Fin (n + 1) ↦ (volume : Measure (AddCircle (2 * Real.pi)))
    have mp := (MeasureTheory.measurePreserving_piFinSuccAbove μ j).symm
    have hcont_pd : Continuous (torusPartialDeriv j f) := continuous_torusPartialDeriv j hf
    have hint : Integrable (fun p : AddCircle (2 * Real.pi) × Torus2Pi n ↦
        torusPartialDeriv j f (j.insertNth p.1 p.2))
        ((volume : Measure (AddCircle (2 * Real.pi))).prod (torusMeasure n)) := by
      refine (hcont_pd.comp (continuous_pi fun i ↦ ?_)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
      induction i using Fin.succAboveCases j with
      | x => simp only [Fin.insertNth_apply_same]; exact continuous_fst
      | p k =>
        simp only [Fin.insertNth_apply_succAbove]
        exact (continuous_apply k).comp continuous_snd
    rw [torusMeasure_def, ← mp.integral_comp']
    change ∫ p : AddCircle (2 * Real.pi) × Torus2Pi n,
        torusPartialDeriv j f (j.insertNth p.1 p.2)
        ∂((volume : Measure (AddCircle (2 * Real.pi))).prod (torusMeasure n)) = 0
    rw [MeasureTheory.integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    choose x hx using fun i : Fin n ↦ QuotientAddGroup.mk_surjective (y i)
    let x' : Fin (n + 1) → ℝ := j.insertNth 0 x
    have hy : ∀ t : ℝ, j.insertNth (t : AddCircle (2 * Real.pi)) y =
        Function.update (fun i ↦ (x' i : AddCircle (2 * Real.pi))) j
          (t : AddCircle (2 * Real.pi)) := fun t ↦ by
      ext i; induction i using Fin.succAboveCases j with
      | x => simp
      | p k => simp [x', hx k]
    let g : ℝ → ℝ := fun t ↦ f (j.insertNth (t : AddCircle (2 * Real.pi)) y)
    have hg_cd : ContDiff ℝ 1 g := by
      have hg_eq : g = fun t ↦ torusLift f (j.insertNth t x) := by
        ext t; simp only [g, torusLift]; congr 1; ext i
        induction i using Fin.succAboveCases j with
        | x => simp
        | p k => simp [hx k]
      rw [hg_eq]; refine hf.comp (contDiff_pi.2 fun i ↦ ?_)
      induction i using Fin.succAboveCases j with
      | x => simp only [Fin.insertNth_apply_same]; fun_prop
      | p k => simp only [Fin.insertNth_apply_succAbove]; fun_prop
    have hintegrand : ∀ t : ℝ,
        torusPartialDeriv j f (j.insertNth (t : AddCircle (2 * Real.pi)) y) = deriv g t := by
      intro t
      have hx' : (fun i ↦ ((Function.update x' j t i : ℝ) : AddCircle (2 * Real.pi))) =
          j.insertNth (t : AddCircle (2 * Real.pi)) y := by
        rw [hy t]; ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
      have hd := torusPartialDeriv_eq_deriv_slice j f hf (Function.update x' j t)
      have heq_slice : (fun s : ℝ ↦ f (Function.update
          (fun i ↦ (Function.update x' j t i : AddCircle (2 * Real.pi))) j
          (s : AddCircle (2 * Real.pi)))) = g := by
        ext s; simp only [g]; congr 1; rw [hy s]; ext i
        by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
      rw [hx'] at hd; simpa [heq_slice] using hd
    dsimp only
    rw [(AddCircle.integral_preimage (2 * Real.pi) 0
      (fun t : AddCircle (2 * Real.pi) ↦ torusPartialDeriv j f (j.insertNth t y))).symm]
    have hcongr : ∫ t in Set.Ioc 0 (0 + 2 * Real.pi),
          torusPartialDeriv j f (j.insertNth (t : AddCircle (2 * Real.pi)) y) =
        ∫ t in (0 : ℝ)..(0 + 2 * Real.pi), deriv g t := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 0 + 2 * Real.pi)]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ hintegrand t
    rw [hcongr, intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ hg_cd.differentiable (by norm_num) t)
      ((hg_cd.continuous_deriv (by norm_num)).intervalIntegrable _ _)]
    simp [g, AddCircle.coe_period]

/-- Periodic product rule and integration by parts for `torusPartialDeriv`:
`∫ ∂_j f * g = - ∫ f * ∂_j g` for `C¹` functions `f, g` on `Torus2Pi d`. -/
theorem integral_torusPartialDeriv_mul {d : ℕ} (j : Fin d) (f g : Torus2Pi d → ℝ)
    (hf : TorusContDiff 1 f) (hg : TorusContDiff 1 g) :
    ∫ z : Torus2Pi d, torusPartialDeriv j f z * g z ∂torusMeasure d =
      -∫ z : Torus2Pi d, f z * torusPartialDeriv j g z ∂torusMeasure d := by
  have hzero := integral_torusPartialDeriv_eq_zero j (fun z ↦ f z * g z) (ContDiff.mul hf hg)
  have hrule : ∀ z : Torus2Pi d,
      torusPartialDeriv j (fun w ↦ f w * g w) z =
        torusPartialDeriv j f z * g z + f z * torusPartialDeriv j g z := fun z ↦ by
    rw [torusPartialDeriv_def, torusPartialDeriv_def, torusPartialDeriv_def]
    let x := fun i ↦ (z i).out
    have hmul := ((hf.differentiable (by norm_num) x).hasFDerivAt.mul
      (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (torusLift f * torusLift g) x (Pi.single j 1) = _
    rw [hmul]
    simp only [add_apply, smul_apply, smul_eq_mul, torusLift]
    dsimp only [x]
    rw [show (fun i ↦ ((z i).out : AddCircle (2 * Real.pi))) = z from
      funext fun i ↦ QuotientAddGroup.out_eq' (z i)]
    ring
  have hint1 : Integrable (fun z : Torus2Pi d ↦ torusPartialDeriv j f z * g z) (torusMeasure d) :=
    ((continuous_torusPartialDeriv j hf).mul hg.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint2 : Integrable (fun z : Torus2Pi d ↦ f z * torusPartialDeriv j g z) (torusMeasure d) :=
    (hf.continuous.mul (continuous_torusPartialDeriv j hg)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [hrule] at hzero
  rw [integral_add hint1 hint2] at hzero; linarith

/-- Periodic divergence integration by parts:
`∫ torusDiv F * g = - ∑ j, ∫ (F z j) * (torusGrad g z j)`. -/
theorem integral_torusDiv_mul {d : ℕ} (F : Torus2Pi d → Fin d → ℝ) (g : Torus2Pi d → ℝ)
    (hF : ∀ j, TorusContDiff 1 fun z ↦ F z j) (hg : TorusContDiff 1 g) :
    ∫ z : Torus2Pi d, torusDiv F z * g z ∂torusMeasure d =
      -∫ z : Torus2Pi d, ∑ j : Fin d, F z j * torusGrad g z j ∂torusMeasure d := by
  have hint_l : ∀ j ∈ Finset.univ, Integrable
      (fun z : Torus2Pi d ↦ torusPartialDeriv j (fun w ↦ F w j) z * g z) (torusMeasure d) :=
    fun j _ ↦ ((continuous_torusPartialDeriv j (hF j)).mul hg.continuous)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_r : ∀ j ∈ Finset.univ, Integrable
      (fun z : Torus2Pi d ↦ F z j * torusGrad g z j) (torusMeasure d) :=
    fun j _ ↦ ((hF j).continuous.mul (continuous_torusPartialDeriv j hg))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hL : (fun z : Torus2Pi d ↦ torusDiv F z * g z) =
      fun z ↦ ∑ j : Fin d, torusPartialDeriv j (fun w ↦ F w j) z * g z := by
    ext z; simp [torusDiv, Finset.sum_mul]
  rw [hL, integral_sum_finset _ hint_l, integral_sum_finset _ hint_r, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ integral_torusPartialDeriv_mul j (fun w ↦ F w j) g (hF j) hg

/-- Periodic Green's identity for `torusLaplacian`:
`∫ Δf * g = - ∫ ∑ j, ∂_j f * ∂_j g` for `C²` function `f` and `C¹` function `g`. -/
theorem integral_torusLaplacian_mul {d : ℕ} (f g : Torus2Pi d → ℝ)
    (hf : TorusContDiff 2 f) (hg : TorusContDiff 1 g) :
    ∫ z : Torus2Pi d, torusLaplacian f z * g z ∂torusMeasure d =
      -∫ z : Torus2Pi d, ∑ j : Fin d, torusGrad f z j * torusGrad g z j ∂torusMeasure d := by
  have hF : ∀ j, TorusContDiff 1 fun z ↦ torusGrad f z j := fun j ↦ by
    rw [torusContDiff_def, show torusLift (fun z ↦ torusGrad f z j) =
        fun x ↦ fderiv ℝ (torusLift f) x (Pi.single j 1) from funext (torusPartialDeriv_coe j f)]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp
      (ContDiff.fderiv_right (m := 1) hf (by norm_num))
  rw [show torusLaplacian f = torusDiv (torusGrad f) by
    ext z; simp [torusLaplacian, torusDiv, torusGrad]]
  exact integral_torusDiv_mul (torusGrad f) g hF hg

end TorusGeometry

/-! ### 2. Real Orthonormal Trigonometric Basis and Cube Projection $\mathcal{P}_K$ -/

section RealTrigAndCubeProj

/-- One-dimensional real orthonormal trigonometric basis function `φ_k : AddCircle (2 * π) → ℝ`:
* `k = 0`: `(√(2π))⁻¹`
* `k > 0`: `(√π)⁻¹ * cos(k x)`
* `k < 0`: `(√π)⁻¹ * sin(k x)`. -/
def realTrig1D (k : ℤ) (x : AddCircle (2 * Real.pi)) : ℝ :=
  if k = 0 then (Real.sqrt (2 * Real.pi))⁻¹
  else if 0 < k then (Real.sqrt Real.pi)⁻¹ * (fourier (T := 2 * Real.pi) k x).re
  else (Real.sqrt Real.pi)⁻¹ * (fourier (T := 2 * Real.pi) k x).im

/-- Definitional unfolding of `realTrig1D`. -/
theorem realTrig1D_def (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    realTrig1D k x =
      if k = 0 then (Real.sqrt (2 * Real.pi))⁻¹
      else if 0 < k then (Real.sqrt Real.pi)⁻¹ * (fourier (T := 2 * Real.pi) k x).re
      else (Real.sqrt Real.pi)⁻¹ * (fourier (T := 2 * Real.pi) k x).im := by rfl

/-- Pointwise real-coordinate evaluation of `realTrig1D k (x : AddCircle (2 * π))`. -/
theorem realTrig1D_coe (k : ℤ) (x : ℝ) :
    realTrig1D k (x : AddCircle (2 * Real.pi)) =
      if k = 0 then (Real.sqrt (2 * Real.pi))⁻¹
      else if 0 < k then (Real.sqrt Real.pi)⁻¹ * Real.cos ((k : ℝ) * x)
      else (Real.sqrt Real.pi)⁻¹ * Real.sin ((k : ℝ) * x) := by
  have hreim : (fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi))).re =
        Real.cos ((k : ℝ) * x) ∧
      (fourier (T := 2 * Real.pi) k (x : AddCircle (2 * Real.pi))).im =
        Real.sin ((k : ℝ) * x) := by
    rw [fourier_coe_apply]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; positivity
    have harg : (2 * ↑Real.pi * I * ↑k * ↑x / ↑(2 * Real.pi) : ℂ) = ↑((k : ℝ) * x) * I := by
      push_cast; field_simp [hpi]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact ⟨by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero],
      by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]⟩
  simp only [realTrig1D_def, hreim.1, hreim.2]

/-- Continuity of `realTrig1D k`. -/
theorem continuous_realTrig1D (k : ℤ) : Continuous (realTrig1D k) := by
  unfold realTrig1D
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (Complex.continuous_re.comp (fourier k).continuous)
  · exact continuous_const.mul (Complex.continuous_im.comp (fourier k).continuous)

/-- Uniformly `(√(2π))⁻¹`-scaled one-dimensional real trigonometric family assigning prefactor
`(√(2π))⁻¹` to every integer mode (`k = 0`, `k > 0`, and `k < 0`). -/
def realTrigPaper1D (k : ℤ) (x : AddCircle (2 * Real.pi)) : ℝ :=
  if k = 0 then (Real.sqrt (2 * Real.pi))⁻¹
  else if 0 < k then (Real.sqrt (2 * Real.pi))⁻¹ * (fourier (T := 2 * Real.pi) k x).re
  else (Real.sqrt (2 * Real.pi))⁻¹ * (fourier (T := 2 * Real.pi) k x).im

/-- Definitional unfolding of `realTrigPaper1D`. -/
theorem realTrigPaper1D_def (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    realTrigPaper1D k x =
      if k = 0 then (Real.sqrt (2 * Real.pi))⁻¹
      else if 0 < k then (Real.sqrt (2 * Real.pi))⁻¹ * (fourier (T := 2 * Real.pi) k x).re
      else (Real.sqrt (2 * Real.pi))⁻¹ * (fourier (T := 2 * Real.pi) k x).im := by rfl

private theorem integral_fourier_mul_star_twoPi (k l : ℤ) :
    ∫ x : AddCircle (2 * Real.pi),
      fourier (T := 2 * Real.pi) k x * star (fourier (T := 2 * Real.pi) l x) =
      if k = l then (2 * Real.pi : ℂ) else 0 := by
  have horth := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * Real.pi))) l k
  rw [ContinuousMap.inner_toLp, AddCircle.integral_haarAddCircle, real_smul, Complex.ofReal_inv]
    at horth
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  calc ∫ x : AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) k x * star (fourier (T := 2 * Real.pi) l x)
      = ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ x : AddCircle (2 * Real.pi),
            fourier (T := 2 * Real.pi) k x * star (fourier (T := 2 * Real.pi) l x)) := by
        rw [mul_inv_cancel_left₀ hpi]
    _ = ((2 * Real.pi : ℝ) : ℂ) * (if l = k then 1 else 0) := by
        rw [show ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ x : AddCircle (2 * Real.pi),
              fourier (T := 2 * Real.pi) k x * star (fourier (T := 2 * Real.pi) l x) =
            if l = k then 1 else 0 from horth]
    _ = if k = l then (2 * Real.pi : ℂ) else 0 := by
        by_cases hkl : k = l
        · subst hkl; simp
        · simp [hkl, Ne.symm hkl]

private theorem integral_fourier_mul_fourier_twoPi (k l : ℤ) :
    ∫ x : AddCircle (2 * Real.pi),
      fourier (T := 2 * Real.pi) k x * fourier (T := 2 * Real.pi) l x =
      if k = -l then (2 * Real.pi : ℂ) else 0 := by
  have hst : (fun x : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) k x * fourier (T := 2 * Real.pi) l x) =
      fun x ↦ fourier (T := 2 * Real.pi) k x * star (fourier (T := 2 * Real.pi) (-l) x) := by
    ext x; rw [fourier_neg, starRingEnd_apply]; simp
  rw [hst]; exact integral_fourier_mul_star_twoPi k (-l)

private theorem integrable_fourier_mul (k l : ℤ) :
    Integrable (fun x : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) k x * fourier (T := 2 * Real.pi) l x) ∧
    Integrable (fun x : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) k x * star (fourier (T := 2 * Real.pi) l x)) :=
  ⟨((fourier k).continuous.mul (fourier l).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _),
    ((fourier k).continuous.mul (continuous_star.comp (fourier l).continuous))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)⟩

private theorem integral_re_fourier_mul_re_fourier (k l : ℤ) :
    ∫ x : AddCircle (2 * Real.pi),
      (fourier (T := 2 * Real.pi) k x).re * (fourier (T := 2 * Real.pi) l x).re =
      if k = l then (if k = 0 then 2 * Real.pi else Real.pi)
      else if k = -l then Real.pi else 0 := by
  obtain ⟨hint1, hint2⟩ := integrable_fourier_mul k l
  have hpt : (fun x : AddCircle (2 * Real.pi) ↦
      (fourier (T := 2 * Real.pi) k x).re * (fourier (T := 2 * Real.pi) l x).re) =
      fun x ↦ ((fourier (T := 2 * Real.pi) k x * fourier (T := 2 * Real.pi) l x +
        fourier (T := 2 * Real.pi) k x * star (fourier (T := 2 * Real.pi) l x)).re) / 2 := by
    ext x; simp only [Complex.add_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  rw [hpt, integral_div]
  change (∫ x, (fourier k x * fourier l x + fourier k x * star (fourier l x)).re) / 2 = _
  rw [show (∫ x, (fourier k x * fourier l x + fourier k x * star (fourier l x)).re) =
      (∫ x, fourier k x * fourier l x + fourier k x * star (fourier l x)).re from
        Complex.reCLM.integral_comp_comm (hint1.add hint2),
    integral_add hint1 hint2, integral_fourier_mul_fourier_twoPi, integral_fourier_mul_star_twoPi]
  by_cases hkl : k = l
  · subst hkl
    by_cases hk0 : k = 0 <;> [subst hk0; skip]
    · simp
    · simp [hk0, show k ≠ -k from fun h ↦ hk0 (by omega)]
  · by_cases hknl : k = -l <;> [subst hknl; skip] <;> simp [*]

private theorem integral_im_fourier_mul_im_fourier (k l : ℤ) :
    ∫ x : AddCircle (2 * Real.pi),
      (fourier (T := 2 * Real.pi) k x).im * (fourier (T := 2 * Real.pi) l x).im =
      if k = l then (if k = 0 then 0 else Real.pi)
      else if k = -l then -Real.pi else 0 := by
  obtain ⟨hint2, hint1⟩ := integrable_fourier_mul k l
  have hpt : (fun x : AddCircle (2 * Real.pi) ↦
      (fourier (T := 2 * Real.pi) k x).im * (fourier (T := 2 * Real.pi) l x).im) =
      fun x ↦ ((fourier (T := 2 * Real.pi) k x * star (fourier (T := 2 * Real.pi) l x) -
        fourier (T := 2 * Real.pi) k x * fourier (T := 2 * Real.pi) l x).re) / 2 := by
    ext x; simp only [Complex.sub_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  rw [hpt, integral_div]
  change (∫ x, (fourier k x * star (fourier l x) - fourier k x * fourier l x).re) / 2 = _
  rw [show (∫ x, (fourier k x * star (fourier l x) - fourier k x * fourier l x).re) =
      (∫ x, fourier k x * star (fourier l x) - fourier k x * fourier l x).re from
        Complex.reCLM.integral_comp_comm (hint1.sub hint2),
    integral_sub hint1 hint2, integral_fourier_mul_star_twoPi, integral_fourier_mul_fourier_twoPi]
  by_cases hkl : k = l
  · subst hkl
    by_cases hk0 : k = 0 <;> [subst hk0; skip]
    · simp
    · simp [hk0, show k ≠ -k from fun h ↦ hk0 (by omega)]
  · by_cases hknl : k = -l
    · subst hknl; simp [hkl]; ring
    · simp [hkl, hknl]

private theorem integral_re_fourier_mul_im_fourier (k l : ℤ) :
    ∫ x : AddCircle (2 * Real.pi),
      (fourier (T := 2 * Real.pi) k x).re * (fourier (T := 2 * Real.pi) l x).im = 0 := by
  obtain ⟨hint1, hint2⟩ := integrable_fourier_mul k l
  have hpt : (fun x : AddCircle (2 * Real.pi) ↦
      (fourier (T := 2 * Real.pi) k x).re * (fourier (T := 2 * Real.pi) l x).im) =
      fun x ↦ ((fourier (T := 2 * Real.pi) k x * fourier (T := 2 * Real.pi) l x -
        fourier (T := 2 * Real.pi) k x * star (fourier (T := 2 * Real.pi) l x)).im) / 2 := by
    ext x; simp only [Complex.sub_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  rw [hpt, integral_div]
  change (∫ x, (fourier k x * fourier l x - fourier k x * star (fourier l x)).im) / 2 = 0
  rw [show (∫ x, (fourier k x * fourier l x - fourier k x * star (fourier l x)).im) =
      (∫ x, fourier k x * fourier l x - fourier k x * star (fourier l x)).im from
        Complex.imCLM.integral_comp_comm (hint1.sub hint2),
    integral_sub hint1 hint2, integral_fourier_mul_fourier_twoPi,
    integral_fourier_mul_star_twoPi]
  split_ifs <;> simp

private theorem integral_realTrig1D_mul_zero_left {l : ℤ} (hl0 : l ≠ 0) :
    ∫ x : AddCircle (2 * Real.pi), realTrig1D 0 x * realTrig1D l x = 0 := by
  rcases lt_or_gt_of_ne hl0 with hl_neg | hl_pos
  · have hl_not : ¬ (0 < l) := not_lt.2 hl_neg.le
    simp only [realTrig1D, ↓reduceIte, hl0, hl_not, integral_const_mul]
    have h0 : ∫ x : AddCircle (2 * Real.pi), (fourier (T := 2 * Real.pi) l x).im = 0 := by
      simpa [fourier_zero] using integral_re_fourier_mul_im_fourier 0 l
    rw [h0, mul_zero, mul_zero]
  · simp only [realTrig1D, ↓reduceIte, hl0, hl_pos, integral_const_mul]
    have h0 : ∫ x : AddCircle (2 * Real.pi), (fourier (T := 2 * Real.pi) l x).re = 0 := by
      simpa [fourier_zero, hl0, Ne.symm hl0, show (0 : ℤ) ≠ -l from fun e ↦ hl0 (by omega)]
        using integral_re_fourier_mul_re_fourier 0 l
    rw [h0, mul_zero, mul_zero]

/-- Exact 1D $L^2$ orthonormality of the normalized real trigonometric basis `realTrig1D`:
`∫ x : AddCircle (2 * π), realTrig1D k x * realTrig1D l x = if k = l then 1 else 0`. -/
theorem integral_realTrig1D_mul (k l : ℤ) :
    ∫ x : AddCircle (2 * Real.pi), realTrig1D k x * realTrig1D l x =
      if k = l then 1 else 0 := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsq_pi : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = (Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpi_pos.le]
  by_cases hk0 : k = 0 <;> by_cases hl0 : l = 0
  · subst hk0; subst hl0
    simp only [realTrig1D, ↓reduceIte, integral_const, AddCircle.measure_univ,
      ENNReal.toReal_ofReal h2pi_pos.le, smul_eq_mul, Measure.real]
    have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h2pi_pos.le]
    calc 2 * Real.pi * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
        = 2 * Real.pi * (2 * Real.pi)⁻¹ := by rw [hsq]
      _ = 1 := mul_inv_cancel₀ h2pi_pos.ne'
  · subst hk0; simp [Ne.symm hl0, integral_realTrig1D_mul_zero_left hl0]
  · subst hl0
    rw [show (fun x : AddCircle (2 * Real.pi) ↦ realTrig1D k x * realTrig1D 0 x) =
        fun x ↦ realTrig1D 0 x * realTrig1D k x from funext fun _ ↦ mul_comm _ _,
      integral_realTrig1D_mul_zero_left hk0]
    simp [hk0]
  · rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos <;>
      rcases lt_or_gt_of_ne hl0 with hl_neg | hl_pos
    · have hk_not : ¬ (0 < k) := not_lt.2 hk_neg.le
      have hl_not : ¬ (0 < l) := not_lt.2 hl_neg.le
      have hfun : (fun x : AddCircle (2 * Real.pi) ↦ realTrig1D k x * realTrig1D l x) =
          fun x ↦ (Real.pi)⁻¹ * ((fourier k x).im * (fourier l x).im) := by
        ext x; simp only [realTrig1D, hk0, hl0, hk_not, hl_not, ↓reduceIte]
        rw [mul_mul_mul_comm, hsq_pi]
      rw [hfun, integral_const_mul, integral_im_fourier_mul_im_fourier]
      by_cases hkl : k = l <;> [subst hkl; skip]
      · simp [hk0, hpi_pos.ne']
      · simp [hkl, show k ≠ -l by omega]
    · have hk_not : ¬ (0 < k) := not_lt.2 hk_neg.le
      have hfun : (fun x : AddCircle (2 * Real.pi) ↦ realTrig1D k x * realTrig1D l x) =
          fun x ↦ (Real.pi)⁻¹ * ((fourier l x).re * (fourier k x).im) := by
        ext x; simp only [realTrig1D, hk0, hl0, hk_not, hl_pos, ↓reduceIte]
        rw [mul_comm, mul_mul_mul_comm, hsq_pi]
      rw [hfun, integral_const_mul, integral_re_fourier_mul_im_fourier, mul_zero]
      simp [show k ≠ l by omega]
    · have hl_not : ¬ (0 < l) := not_lt.2 hl_neg.le
      have hfun : (fun x : AddCircle (2 * Real.pi) ↦ realTrig1D k x * realTrig1D l x) =
          fun x ↦ (Real.pi)⁻¹ * ((fourier k x).re * (fourier l x).im) := by
        ext x; simp only [realTrig1D, hk0, hl0, hk_pos, hl_not, ↓reduceIte]
        rw [mul_mul_mul_comm, hsq_pi]
      rw [hfun, integral_const_mul, integral_re_fourier_mul_im_fourier, mul_zero]
      simp [show k ≠ l by omega]
    · have hfun : (fun x : AddCircle (2 * Real.pi) ↦ realTrig1D k x * realTrig1D l x) =
          fun x ↦ (Real.pi)⁻¹ * ((fourier k x).re * (fourier l x).re) := by
        ext x; simp only [realTrig1D, hk0, hl0, hk_pos, hl_pos, ↓reduceIte]
        rw [mul_mul_mul_comm, hsq_pi]
      rw [hfun, integral_const_mul, integral_re_fourier_mul_re_fourier]
      by_cases hkl : k = l <;> [subst hkl; skip]
      · simp [hk0, hpi_pos.ne']
      · simp [hkl, show k ≠ -l by omega]

/-- Pointwise relation between `realTrigPaper1D k` and the normalized basis `realTrig1D k`:
on non-zero modes `k ≠ 0`, `realTrigPaper1D k = (√2)⁻¹ * realTrig1D k`. -/
theorem realTrigPaper1D_eq (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    realTrigPaper1D k x = (if k = 0 then 1 else (Real.sqrt 2)⁻¹) * realTrig1D k x := by
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ = (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ := by
    rw [Real.sqrt_mul zero_le_two, mul_inv]
  by_cases hk0 : k = 0
  · subst hk0; simp [realTrigPaper1D, realTrig1D]
  · simp only [realTrigPaper1D, realTrig1D, hk0, ↓reduceIte]; split_ifs <;> rw [hsqrt, mul_assoc]

/-- Exact $L^2$ norm-squared of `realTrigPaper1D k` when `k ≠ 0` is `1 / 2` (rather than `1` for
`realTrig1D k`). -/
theorem integral_realTrigPaper1D_sq_ne_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ x : AddCircle (2 * Real.pi), realTrigPaper1D k x ^ 2 = 1 / 2 := by
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ realTrigPaper1D k x ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * (realTrig1D k x * realTrig1D k x) := by
    ext x; rw [realTrigPaper1D_eq, sq]; simp only [hk, ↓reduceIte]
    rw [mul_mul_mul_comm, hsq2]
  rw [hfun, integral_const_mul, integral_realTrig1D_mul]; simp

/-- Sharp uniform pointwise bound `|realTrig1D k x| ≤ (√π)⁻¹` across all modes `k : ℤ`. -/
theorem abs_realTrig1D_le (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    |realTrig1D k x| ≤ (Real.sqrt Real.pi)⁻¹ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [realTrig1D_coe]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  split_ifs with hk0 hkpos
  · rw [abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))]; gcongr; linarith [Real.pi_pos]
  · rw [abs_mul, abs_of_pos (inv_pos.2 hpi)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hpi.le) (Real.abs_cos_le_one _)
  · rw [abs_mul, abs_of_pos (inv_pos.2 hpi)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hpi.le) (Real.abs_sin_le_one _)

/-- Uniform unit pointwise bound `|realTrig1D k x| ≤ 1` across all modes `k : ℤ`. -/
theorem abs_realTrig1D_le_one (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    |realTrig1D k x| ≤ 1 := by
  refine (abs_realTrig1D_le k x).trans (inv_le_one_of_one_le₀ ?_)
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])

/-- Tensor-product multivariate real orthonormal trigonometric basis function on `Torus2Pi d`:
`realTrigProd k x = ∏ i : Fin d, realTrig1D (k i) (x i)`. -/
def realTrigProd {d : ℕ} (k : Fin d → ℤ) (x : Torus2Pi d) : ℝ :=
  ∏ i : Fin d, realTrig1D (k i) (x i)

/-- Definitional unfolding of `realTrigProd`. -/
theorem realTrigProd_def {d : ℕ} (k : Fin d → ℤ) (x : Torus2Pi d) :
    realTrigProd k x = ∏ i : Fin d, realTrig1D (k i) (x i) := by rfl

/-- Continuity of `realTrigProd k`. -/
theorem continuous_realTrigProd {d : ℕ} (k : Fin d → ℤ) : Continuous (realTrigProd k) := by
  suffices ∀ s : Finset (Fin d), Continuous fun x : Torus2Pi d ↦ ∏ i ∈ s, realTrig1D (k i) (x i)
    from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact ((continuous_realTrig1D (k a)).comp (continuous_apply a)).mul ih

/-- Sharp uniform pointwise bound `|realTrigProd k x| ≤ ((√π)⁻¹) ^ d` on `Torus2Pi d`. -/
theorem abs_realTrigProd_le {d : ℕ} (k : Fin d → ℤ) (x : Torus2Pi d) :
    |realTrigProd k x| ≤ ((Real.sqrt Real.pi)⁻¹) ^ d := by
  rw [realTrigProd_def, Finset.abs_prod]
  suffices ∀ s : Finset (Fin d),
      (∏ i ∈ s, |realTrig1D (k i) (x i)|) ≤ ((Real.sqrt Real.pi)⁻¹) ^ s.card by
    simpa using this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
    exact mul_le_mul (abs_realTrig1D_le (k a) (x a)) ih
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)

/-- Uniform unit pointwise bound `|realTrigProd k x| ≤ 1` on `Torus2Pi d`. -/
theorem abs_realTrigProd_le_one {d : ℕ} (k : Fin d → ℤ) (x : Torus2Pi d) :
    |realTrigProd k x| ≤ 1 := by
  refine (abs_realTrigProd_le k x).trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_))
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])

/-- Multivariate $L^2(\mathbb{T}^d)$ orthonormality of `realTrigProd`:
`∫ x : Torus2Pi d, realTrigProd k x * realTrigProd l x ∂torusMeasure d = if k = l then 1 else 0`. -/
theorem integral_realTrigProd_mul {d : ℕ} (k l : Fin d → ℤ) :
    ∫ x : Torus2Pi d, realTrigProd k x * realTrigProd l x ∂torusMeasure d =
      if k = l then 1 else 0 := by
  have hfun : (fun x : Torus2Pi d ↦ realTrigProd k x * realTrigProd l x) =
      fun x ↦ ∏ i : Fin d, (realTrig1D (k i) (x i) * realTrig1D (l i) (x i)) := by
    ext x; simp [realTrigProd, Finset.prod_mul_distrib]
  rw [hfun, torusMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i y ↦ realTrig1D (k i) y * realTrig1D (l i) y)]
  simp_rw [integral_realTrig1D_mul]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp only [hkl, ↓reduceIte]
    have hex : ∃ i : Fin d, k i ≠ l i := by
      by_contra h; push Not at h; exact hkl (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Cube wavevector index set `cubeModes d K = {k : Fin d → ℤ | ∀ i, |k i| ≤ K}`. -/
def cubeModes (d K : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)

/-- Definitional unfolding of `cubeModes`. -/
theorem cubeModes_def (d K : ℕ) :
    cubeModes d K = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(K : ℤ)) (K : ℤ) := by rfl

/-- Membership characterization for `cubeModes d K`. -/
@[simp, grind =] theorem mem_cubeModes_iff {d K : ℕ} (k : Fin d → ℤ) :
    k ∈ cubeModes d K ↔ ∀ i : Fin d, |k i| ≤ (K : ℤ) := by simp [cubeModes, abs_le]

/-- `cubeModes d K` is closed under negation. -/
theorem neg_mem_cubeModes_iff {d K : ℕ} (k : Fin d → ℤ) :
    -k ∈ cubeModes d K ↔ k ∈ cubeModes d K := by simp [mem_cubeModes_iff]

/-- Cube Fourier interpolation coefficient of a function `f : Torus2Pi d → ℝ`:
`cubeTrigCoeff f k = ∫ x, f x * realTrigProd k x ∂torusMeasure d`. -/
def cubeTrigCoeff {d : ℕ} (f : Torus2Pi d → ℝ) (k : Fin d → ℤ) : ℝ :=
  ∫ x : Torus2Pi d, f x * realTrigProd k x ∂torusMeasure d

/-- Definitional unfolding of `cubeTrigCoeff`. -/
theorem cubeTrigCoeff_def {d : ℕ} (f : Torus2Pi d → ℝ) (k : Fin d → ℤ) :
    cubeTrigCoeff f k = ∫ x : Torus2Pi d, f x * realTrigProd k x ∂torusMeasure d := by rfl

/-- Cube Fourier interpolation coefficient of a measure `μ` on `Torus2Pi d`:
`cubeMeasureCoeff μ k = ∫ x, realTrigProd k x ∂μ`. -/
def cubeMeasureCoeff {d : ℕ} (μ : Measure (Torus2Pi d)) (k : Fin d → ℤ) : ℝ :=
  ∫ x : Torus2Pi d, realTrigProd k x ∂μ

/-- Definitional unfolding of `cubeMeasureCoeff`. -/
theorem cubeMeasureCoeff_def {d : ℕ} (μ : Measure (Torus2Pi d)) (k : Fin d → ℤ) :
    cubeMeasureCoeff μ k = ∫ x : Torus2Pi d, realTrigProd k x ∂μ := by rfl

/-- Cube Fourier projection operator $\mathcal{P}_K$ acting on functions `f : Torus2Pi d → ℝ`. -/
def cubeProjFun {d : ℕ} (K : ℕ) (f : Torus2Pi d → ℝ) (x : Torus2Pi d) : ℝ :=
  ∑ k ∈ cubeModes d K, cubeTrigCoeff f k * realTrigProd k x

/-- Definitional unfolding of `cubeProjFun`. -/
theorem cubeProjFun_def {d : ℕ} (K : ℕ) (f : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    cubeProjFun K f x = ∑ k ∈ cubeModes d K, cubeTrigCoeff f k * realTrigProd k x := by rfl

/-- Cube Fourier projection operator $\mathcal{P}_K$ acting on finite measures `μ` on
`Torus2Pi d`. -/
def cubeProjMeasure {d : ℕ} (K : ℕ) (μ : Measure (Torus2Pi d)) (x : Torus2Pi d) : ℝ :=
  ∑ k ∈ cubeModes d K, cubeMeasureCoeff μ k * realTrigProd k x

/-- Definitional unfolding of `cubeProjMeasure`. -/
theorem cubeProjMeasure_def {d : ℕ} (K : ℕ) (μ : Measure (Torus2Pi d)) (x : Torus2Pi d) :
    cubeProjMeasure K μ x = ∑ k ∈ cubeModes d K, cubeMeasureCoeff μ k * realTrigProd k x := by rfl

/-- Cube Fourier coefficients of the zero function vanish. -/
@[simp, grind =] theorem cubeTrigCoeff_zero {d : ℕ} (k : Fin d → ℤ) :
    cubeTrigCoeff (0 : Torus2Pi d → ℝ) k = 0 := by simp [cubeTrigCoeff]

/-- Cube Fourier projection of the zero function is zero. -/
@[simp, grind =] theorem cubeProjFun_zero {d : ℕ} (K : ℕ) :
    cubeProjFun K (0 : Torus2Pi d → ℝ) = 0 := by ext x; simp [cubeProjFun]

/-- Cube Fourier coefficients of the zero measure vanish. -/
@[simp, grind =] theorem cubeMeasureCoeff_zero {d : ℕ} (k : Fin d → ℤ) :
    cubeMeasureCoeff (0 : Measure (Torus2Pi d)) k = 0 := by simp [cubeMeasureCoeff]

/-- Cube Fourier projection of the zero measure is zero. -/
@[simp, grind =] theorem cubeProjMeasure_zero {d : ℕ} (K : ℕ) :
    cubeProjMeasure K (0 : Measure (Torus2Pi d)) = 0 := by ext x; simp [cubeProjMeasure]

private theorem continuous_sum_realTrigProd {d : ℕ} (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℝ) :
    Continuous fun x : Torus2Pi d ↦ ∑ k ∈ s, c k * realTrigProd k x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]; exact (continuous_const.mul (continuous_realTrigProd a)).add ih

/-- `cubeProjFun K f` is continuous on `Torus2Pi d`. -/
theorem continuous_cubeProjFun {d : ℕ} (K : ℕ) (f : Torus2Pi d → ℝ) :
    Continuous (cubeProjFun K f) :=
  continuous_sum_realTrigProd (cubeModes d K) (cubeTrigCoeff f)

/-- `cubeProjMeasure K μ` is continuous on `Torus2Pi d`. -/
theorem continuous_cubeProjMeasure {d : ℕ} (K : ℕ) (μ : Measure (Torus2Pi d)) :
    Continuous (cubeProjMeasure K μ) :=
  continuous_sum_realTrigProd (cubeModes d K) (cubeMeasureCoeff μ)

/-- `cubeProjFun K` recovers exact basis coefficients on `cubeModes d K`. -/
theorem cubeTrigCoeff_cubeProjFun {d : ℕ} (K : ℕ) (f : Torus2Pi d → ℝ) (m : Fin d → ℤ) :
    cubeTrigCoeff (cubeProjFun K f) m = if m ∈ cubeModes d K then cubeTrigCoeff f m else 0 := by
  have hint : ∀ k ∈ cubeModes d K, Integrable
      (fun x : Torus2Pi d ↦ (cubeTrigCoeff f k * realTrigProd k x) * realTrigProd m x)
      (torusMeasure d) := fun k _ ↦
    ((continuous_const.mul (continuous_realTrigProd k)).mul (continuous_realTrigProd m))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [cubeTrigCoeff_def]; simp only [cubeProjFun_def, Finset.sum_mul]
  rw [integral_sum_finset _ hint]
  have hterm : ∀ k ∈ cubeModes d K,
      ∫ x : Torus2Pi d, cubeTrigCoeff f k * realTrigProd k x * realTrigProd m x ∂torusMeasure d =
        cubeTrigCoeff f k * if k = m then 1 else 0 := fun k _ ↦ by
    rw [show (fun x : Torus2Pi d ↦ cubeTrigCoeff f k * realTrigProd k x * realTrigProd m x) =
        fun x ↦ cubeTrigCoeff f k * (realTrigProd k x * realTrigProd m x) by ext x; ring,
      integral_const_mul, integral_realTrigProd_mul]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ cubeModes d K <;> simp [hm]

/-- Idempotence of the cube Fourier projection operator: `P_K (P_K f) = P_K f`. -/
@[simp, grind =] theorem cubeProjFun_idem {d : ℕ} (K : ℕ) (f : Torus2Pi d → ℝ) :
    cubeProjFun K (cubeProjFun K f) = cubeProjFun K f := by
  ext x; refine Finset.sum_congr rfl fun k hk ↦ ?_; simp [cubeTrigCoeff_cubeProjFun, hk]

private theorem integrable_mul_of_continuous {d : ℕ} {f g : Torus2Pi d → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Continuous g) :
    Integrable (fun x : Torus2Pi d ↦ f x * g x) (torusMeasure d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  simpa only [mul_comm] using hf.bdd_mul hg.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

/-- Multiplication by any basis mode `realTrigProd k` preserves `L¹(torusMeasure d)`
integrability. -/
theorem integrable_mul_realTrigProd {d : ℕ} {f : Torus2Pi d → ℝ}
    (hf : Integrable f (torusMeasure d)) (k : Fin d → ℤ) :
    Integrable (fun x : Torus2Pi d ↦ f x * realTrigProd k x) (torusMeasure d) :=
  integrable_mul_of_continuous hf (continuous_realTrigProd k)

/-- Pairing an integrable function `f` against `cubeProjFun K g` equals the finite inner product
of their cube Fourier coefficients. -/
theorem integral_mul_cubeProjFun {d : ℕ} (K : ℕ) {f : Torus2Pi d → ℝ}
    (hf : Integrable f (torusMeasure d)) (g : Torus2Pi d → ℝ) :
    ∫ x : Torus2Pi d, f x * cubeProjFun K g x ∂torusMeasure d =
      ∑ k ∈ cubeModes d K, cubeTrigCoeff f k * cubeTrigCoeff g k := by
  have hpt : (fun x : Torus2Pi d ↦ f x * cubeProjFun K g x) =
      fun x ↦ ∑ k ∈ cubeModes d K, cubeTrigCoeff g k * (f x * realTrigProd k x) := by
    ext x; rw [cubeProjFun_def K g, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt, integral_sum_finset _ fun k _ ↦ (integrable_mul_realTrigProd hf k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, ← cubeTrigCoeff_def, mul_comm]

/-- $L^2(\mathbb{T}^d)$ self-adjointness of `cubeProjFun K` on integrable functions. -/
theorem integral_cubeProjFun_mul {d : ℕ} (K : ℕ) {f g : Torus2Pi d → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d)) :
    ∫ x : Torus2Pi d, cubeProjFun K f x * g x ∂torusMeasure d =
      ∫ x : Torus2Pi d, f x * cubeProjFun K g x ∂torusMeasure d := by
  rw [show (fun x : Torus2Pi d ↦ cubeProjFun K f x * g x) =
      fun x ↦ g x * cubeProjFun K f x from funext fun _ ↦ mul_comm _ _,
    integral_mul_cubeProjFun K hg f, integral_mul_cubeProjFun K hf g]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Finite Parseval identity for `cubeProjFun K`: the $L^2(\mathbb{T}^d)$ norm-squared of
`cubeProjFun K f` equals the sum of squared cube Fourier coefficients. -/
theorem integral_cubeProjFun_sq {d : ℕ} (K : ℕ) (f : Torus2Pi d → ℝ) :
    ∫ x : Torus2Pi d, (cubeProjFun K f x) ^ 2 ∂torusMeasure d =
      ∑ k ∈ cubeModes d K, (cubeTrigCoeff f k) ^ 2 := by
  have hint : Integrable (cubeProjFun K f) (torusMeasure d) :=
    (continuous_cubeProjFun K f).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [sq]; rw [integral_mul_cubeProjFun K hint f]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [cubeTrigCoeff_cubeProjFun, hk]

/-- The projection residual `f - cubeProjFun K f` is orthogonal to every basis mode
`k ∈ cubeModes d K`. -/
theorem integral_sub_cubeProjFun_mul_realTrigProd {d : ℕ} (K : ℕ) {f : Torus2Pi d → ℝ}
    (hf : Integrable f (torusMeasure d)) {k : Fin d → ℤ} (hk : k ∈ cubeModes d K) :
    ∫ x : Torus2Pi d, (f x - cubeProjFun K f x) * realTrigProd k x ∂torusMeasure d = 0 := by
  have hint_p : Integrable (cubeProjFun K f) (torusMeasure d) :=
    (continuous_cubeProjFun K f).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show (fun x : Torus2Pi d ↦ (f x - cubeProjFun K f x) * realTrigProd k x) =
      fun x ↦ f x * realTrigProd k x - cubeProjFun K f x * realTrigProd k x from
      funext fun _ ↦ sub_mul _ _ _,
    integral_sub (integrable_mul_realTrigProd hf k) (integrable_mul_realTrigProd hint_p k),
    ← cubeTrigCoeff_def, ← cubeTrigCoeff_def, cubeTrigCoeff_cubeProjFun]
  simp [hk]

/-- Orthogonality of the projection residual `f - cubeProjFun K f` against `cubeProjFun K g`. -/
theorem integral_sub_cubeProjFun_mul_cubeProjFun {d : ℕ} (K : ℕ) {f : Torus2Pi d → ℝ}
    (hf : Integrable f (torusMeasure d)) (g : Torus2Pi d → ℝ) :
    ∫ x : Torus2Pi d, (f x - cubeProjFun K f x) * cubeProjFun K g x ∂torusMeasure d = 0 := by
  have hint_res : Integrable (fun x ↦ f x - cubeProjFun K f x) (torusMeasure d) :=
    hf.sub ((continuous_cubeProjFun K f).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hpt : (fun x : Torus2Pi d ↦ (f x - cubeProjFun K f x) * cubeProjFun K g x) =
      fun x ↦ ∑ k ∈ cubeModes d K,
        cubeTrigCoeff g k * ((f x - cubeProjFun K f x) * realTrigProd k x) := by
    ext x; rw [cubeProjFun_def K g, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt, integral_sum_finset _ fun k _ ↦ (integrable_mul_realTrigProd hint_res k).const_mul _]
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [integral_const_mul, integral_sub_cubeProjFun_mul_realTrigProd K hf hk, mul_zero]

private theorem memLp_two_of_continuous {d : ℕ} {g : Torus2Pi d → ℝ} (hg : Continuous g) :
    MemLp g 2 (torusMeasure d) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

/-- $L^2(\mathbb{T}^d)$ Pythagoras identity for `cubeProjFun K`: for `f ∈ L²(torusMeasure d)` and
any `g`, `‖f - P_K g‖² = ‖f - P_K f‖² + ‖P_K f - P_K g‖²`. -/
theorem integral_sub_cubeProjFun_sq_add {d : ℕ} (K : ℕ) {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) (g : Torus2Pi d → ℝ) :
    ∫ x : Torus2Pi d, (f x - cubeProjFun K g x) ^ 2 ∂torusMeasure d =
      (∫ x : Torus2Pi d, (f x - cubeProjFun K f x) ^ 2 ∂torusMeasure d) +
        ∫ x : Torus2Pi d, (cubeProjFun K f x - cubeProjFun K g x) ^ 2 ∂torusMeasure d := by
  let u : Torus2Pi d → ℝ := fun x ↦ f x - cubeProjFun K f x
  let v : Torus2Pi d → ℝ := fun x ↦ cubeProjFun K f x - cubeProjFun K g x
  have hu_mem : MemLp u 2 (torusMeasure d) :=
    hf.sub (memLp_two_of_continuous (continuous_cubeProjFun K f))
  have hv_cont : Continuous v := (continuous_cubeProjFun K f).sub (continuous_cubeProjFun K g)
  have hu_int : Integrable u (torusMeasure d) := hu_mem.integrable one_le_two
  have hu2 : Integrable (fun x ↦ u x ^ 2) (torusMeasure d) := hu_mem.integrable_sq
  have hv2 : Integrable (fun x ↦ v x ^ 2) (torusMeasure d) :=
    (memLp_two_of_continuous hv_cont).integrable_sq
  have hu2v2 : Integrable (fun x ↦ u x ^ 2 + v x ^ 2) (torusMeasure d) := hu2.add hv2
  have huv : Integrable (fun x ↦ 2 * (u x * v x)) (torusMeasure d) :=
    (integrable_mul_of_continuous hu_int hv_cont).const_mul 2
  have horth : ∫ x : Torus2Pi d, u x * v x ∂torusMeasure d = 0 := by
    rw [show (fun x : Torus2Pi d ↦ u x * v x) =
        fun x ↦ u x * cubeProjFun K f x - u x * cubeProjFun K g x from funext fun _ ↦ mul_sub _ _ _,
      integral_sub (integrable_mul_of_continuous hu_int (continuous_cubeProjFun K f))
        (integrable_mul_of_continuous hu_int (continuous_cubeProjFun K g)),
      integral_sub_cubeProjFun_mul_cubeProjFun K (hf.integrable one_le_two) f,
      integral_sub_cubeProjFun_mul_cubeProjFun K (hf.integrable one_le_two) g, sub_self]
  rw [show (fun x : Torus2Pi d ↦ (f x - cubeProjFun K g x) ^ 2) =
      fun x ↦ (u x ^ 2 + v x ^ 2) + 2 * (u x * v x) by ext x; dsimp [u, v]; ring,
    integral_add hu2v2 huv, integral_add hu2 hv2, integral_const_mul, horth, mul_zero, add_zero]

/-- Exact $L^2(\mathbb{T}^d)$ projection residual identity:
`∫ (f - P_K f)² = ∫ f² - ∫ (P_K f)²`. -/
theorem integral_sub_cubeProjFun_sq {d : ℕ} (K : ℕ) {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) :
    ∫ x : Torus2Pi d, (f x - cubeProjFun K f x) ^ 2 ∂torusMeasure d =
      (∫ x : Torus2Pi d, f x ^ 2 ∂torusMeasure d) -
        ∫ x : Torus2Pi d, (cubeProjFun K f x) ^ 2 ∂torusMeasure d := by
  have h := integral_sub_cubeProjFun_sq_add K hf 0
  simp only [cubeProjFun_zero, Pi.zero_apply, sub_zero] at h; linarith

/-- $L^2(\mathbb{T}^d)$ contraction of `cubeProjFun K`: `∫ (P_K f)² ≤ ∫ f²`. -/
theorem integral_cubeProjFun_sq_le {d : ℕ} (K : ℕ) {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) :
    ∫ x : Torus2Pi d, (cubeProjFun K f x) ^ 2 ∂torusMeasure d ≤
      ∫ x : Torus2Pi d, f x ^ 2 ∂torusMeasure d := by
  linarith [integral_sub_cubeProjFun_sq K hf,
    integral_nonneg (μ := torusMeasure d) fun x : Torus2Pi d ↦ sq_nonneg (f x - cubeProjFun K f x)]

/-- Bessel inequality on `cubeModes d K`: the finite sum of squared cube Fourier coefficients is
at most `∫ f²`. -/
theorem sum_cubeTrigCoeff_sq_le {d : ℕ} (K : ℕ) {f : Torus2Pi d → ℝ}
    (hf : MemLp f 2 (torusMeasure d)) :
    ∑ k ∈ cubeModes d K, (cubeTrigCoeff f k) ^ 2 ≤
      ∫ x : Torus2Pi d, f x ^ 2 ∂torusMeasure d := by
  rw [← integral_cubeProjFun_sq]; exact integral_cubeProjFun_sq_le K hf

/-! ### 3. Smoothness, Exact Spatial Derivatives, and Empirical Measure Interpolation -/

/-- `t ↦ realTrig1D k (t : AddCircle (2 * π))` is $C^n$-smooth on `ℝ` for every `n : ℕ∞`. -/
theorem contDiff_realTrig1D_coe (n : ℕ∞) (k : ℤ) :
    ContDiff ℝ n fun t : ℝ ↦ realTrig1D k (t : AddCircle (2 * Real.pi)) := by
  rw [funext (realTrig1D_coe k)]; split_ifs <;> fun_prop

/-- Unified 1D derivative identity across all integer modes `k : ℤ` (`k = 0`, `k > 0`, and
`k < 0`): `d/dt (realTrig1D k (t : AddCircle (2 * π))) = (k : ℝ) * realTrig1D (-k) t`. -/
theorem hasDerivAt_realTrig1D_coe (k : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ realTrig1D k (t : AddCircle (2 * Real.pi)))
      ((k : ℝ) * realTrig1D (-k) (x : AddCircle (2 * Real.pi))) x := by
  rw [funext (realTrig1D_coe k), realTrig1D_coe]
  by_cases hk0 : k = 0
  · subst hk0; simpa using hasDerivAt_const x (Real.sqrt (2 * Real.pi))⁻¹
  · have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) (k : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (k : ℝ)
    rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
    · simp only [hk0, not_lt.2 hk_neg.le, neg_ne_zero.2 hk0, neg_pos.2 hk_neg, ↓reduceIte,
        Int.cast_neg, neg_mul, Real.cos_neg]
      convert hlin.sin.const_mul (Real.sqrt Real.pi)⁻¹ using 1; ring
    · simp only [hk0, hk_pos, neg_ne_zero.2 hk0, not_lt.2 (neg_nonpos.2 hk_pos.le), ↓reduceIte,
        Int.cast_neg, neg_mul, Real.sin_neg]
      convert hlin.cos.const_mul (Real.sqrt Real.pi)⁻¹ using 1; ring

/-- Pointwise `deriv` form of `hasDerivAt_realTrig1D_coe`. -/
theorem deriv_realTrig1D_coe (k : ℤ) (x : ℝ) :
    deriv (fun t : ℝ ↦ realTrig1D k (t : AddCircle (2 * Real.pi))) x =
      (k : ℝ) * realTrig1D (-k) (x : AddCircle (2 * Real.pi)) :=
  (hasDerivAt_realTrig1D_coe k x).deriv

/-- Every tensor-product trigonometric basis function `realTrigProd k` is $C^n$-smooth on
`Torus2Pi d` for all `n : ℕ∞`. -/
theorem torusContDiff_realTrigProd {d : ℕ} (n : ℕ∞) (k : Fin d → ℤ) :
    TorusContDiff n (realTrigProd k) := by
  rw [torusContDiff_def]
  suffices ∀ s : Finset (Fin d), ContDiff ℝ n
      (fun x : Fin d → ℝ ↦ ∏ i ∈ s, realTrig1D (k i) (x i : AddCircle (2 * Real.pi))) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact ((contDiff_realTrig1D_coe n (k a)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a).contDiff).mul ih

/-- Scalar multiplication preserves `TorusContDiff n`. -/
theorem TorusContDiff.const_mul {d : ℕ} {n : ℕ∞} {f : Torus2Pi d → ℝ}
    (c : ℝ) (hf : TorusContDiff n f) :
    TorusContDiff n (fun x ↦ c * f x) :=
  contDiff_const.mul hf

/-- Finite sums preserve `TorusContDiff n`. -/
theorem torusContDiff_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {d : ℕ} {n : ℕ∞} (s : Finset ι) {g : ι → Torus2Pi d → E}
    (hg : ∀ a ∈ s, TorusContDiff n (g a)) :
    TorusContDiff n (fun x ↦ ∑ a ∈ s, g a x) :=
  ContDiff.sum hg

/-- `cubeProjFun K f` is $C^n$-smooth on `Torus2Pi d` for every `n : ℕ∞` and any function `f`. -/
theorem torusContDiff_cubeProjFun {d : ℕ} (n : ℕ∞) (K : ℕ) (f : Torus2Pi d → ℝ) :
    TorusContDiff n (cubeProjFun K f) :=
  torusContDiff_finset_sum (cubeModes d K) fun k _ ↦
    (torusContDiff_realTrigProd n k).const_mul (cubeTrigCoeff f k)

/-- `cubeProjMeasure K μ` is $C^n$-smooth on `Torus2Pi d` for every `n : ℕ∞` and any measure
`μ`. -/
theorem torusContDiff_cubeProjMeasure {d : ℕ} (n : ℕ∞) (K : ℕ) (μ : Measure (Torus2Pi d)) :
    TorusContDiff n (cubeProjMeasure K μ) :=
  torusContDiff_finset_sum (cubeModes d K) fun k _ ↦
    (torusContDiff_realTrigProd n k).const_mul (cubeMeasureCoeff μ k)

/-- Exact partial derivative of `realTrigProd k`: differentiating in coordinate `j` flips the sign
of `k j` and multiplies by `(k j : ℝ)`. -/
@[simp, grind =] theorem torusPartialDeriv_realTrigProd {d : ℕ} (j : Fin d) (k : Fin d → ℤ)
    (z : Torus2Pi d) :
    torusPartialDeriv j (realTrigProd k) z =
      (k j : ℝ) * realTrigProd (Function.update k j (-k j)) z := by
  choose x hx using fun i : Fin d ↦ QuotientAddGroup.mk_surjective (z i)
  have hderiv :=
    torusPartialDeriv_eq_deriv_slice j (realTrigProd k) (torusContDiff_realTrigProd 1 k) x
  rw [funext hx] at hderiv; rw [hderiv]
  let C : ℝ := ∏ i ∈ Finset.univ.erase j, realTrig1D (k i) (z i)
  have hslice : (fun t : ℝ ↦ realTrigProd k (Function.update z j (t : AddCircle (2 * Real.pi)))) =
      fun t : ℝ ↦ realTrig1D (k j) (t : AddCircle (2 * Real.pi)) * C := by
    ext t
    rw [realTrigProd_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [hslice, ((hasDerivAt_realTrig1D_coe (k j) (x j)).mul_const C).deriv, hx j]
  have hprod : realTrigProd (Function.update k j (-k j)) z = realTrig1D (-k j) (z j) * C := by
    rw [realTrigProd_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [hprod]; ring

/-- Scalar linearity of `torusPartialDeriv j` on `C¹` functions. -/
theorem torusPartialDeriv_const_mul {d : ℕ} (j : Fin d) (c : ℝ) {f : Torus2Pi d → ℝ}
    (hf : TorusContDiff 1 f) (z : Torus2Pi d) :
    torusPartialDeriv j (fun x ↦ c * f x) z = c * torusPartialDeriv j f z := by
  rw [torusPartialDeriv_def, torusPartialDeriv_def]
  have hdiff : DifferentiableAt ℝ (torusLift f) (fun i ↦ (z i).out) :=
    hf.differentiable (by norm_num) _
  have hmul : torusLift (fun w ↦ c * f w) = fun y ↦ c * torusLift f y := rfl
  rw [hmul, (hdiff.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]

/-- Finite-sum linearity of `torusPartialDeriv j` on `C¹` functions. -/
theorem torusPartialDeriv_finset_sum {ι : Type*} {d : ℕ} (j : Fin d) (s : Finset ι)
    {g : ι → Torus2Pi d → ℝ} (hg : ∀ a ∈ s, TorusContDiff 1 (g a)) (z : Torus2Pi d) :
    torusPartialDeriv j (fun x ↦ ∑ a ∈ s, g a x) z =
      ∑ a ∈ s, torusPartialDeriv j (g a) z := by
  rw [torusPartialDeriv_def]
  let x := fun i ↦ (z i).out
  have hsum_fderiv : HasFDerivAt (∑ a ∈ s, torusLift (g a))
      (∑ a ∈ s, fderiv ℝ (torusLift (g a)) x) x :=
    HasFDerivAt.sum fun a ha ↦ ((hg a ha).differentiable (by norm_num) x).hasFDerivAt
  rw [show torusLift (fun w ↦ ∑ a ∈ s, g a w) = ∑ a ∈ s, torusLift (g a) by ext y; simp [torusLift],
    hsum_fderiv.fderiv, sum_apply]
  rfl

/-- Exact Laplacian eigenfunction equation on `Torus2Pi d`:
`Δ(realTrigProd k) = -(∑ j, (k j)²) * realTrigProd k`. -/
@[simp, grind =] theorem torusLaplacian_realTrigProd {d : ℕ} (k : Fin d → ℤ) (x : Torus2Pi d) :
    torusLaplacian (realTrigProd k) x = -(∑ j : Fin d, (k j : ℝ) ^ 2) * realTrigProd k x := by
  rw [torusLaplacian_def]
  have hterm : ∀ j : Fin d,
      torusPartialDeriv j (torusPartialDeriv j (realTrigProd k)) x =
        -((k j : ℝ) ^ 2) * realTrigProd k x := fun j ↦ by
    rw [funext (torusPartialDeriv_realTrigProd j k), torusPartialDeriv_const_mul j (k j : ℝ)
      (torusContDiff_realTrigProd 1 (Function.update k j (-k j))) x, torusPartialDeriv_realTrigProd]
    have hupd : Function.update (Function.update k j (-k j)) j (k j) = k := by
      ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
    simp only [Function.update_self, neg_neg, Int.cast_neg, hupd]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]

private theorem torusGrad_sum_realTrigProd {d : ℕ} (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℝ) (x : Torus2Pi d) (j : Fin d) :
    torusGrad (fun y ↦ ∑ k ∈ s, c k * realTrigProd k y) x j =
      ∑ k ∈ s, c k * torusGrad (realTrigProd k) x j := by
  rw [torusGrad_def, torusPartialDeriv_finset_sum j s
    (fun k _ ↦ (torusContDiff_realTrigProd 1 k).const_mul (c k)) x]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [torusPartialDeriv_const_mul j (c k) (torusContDiff_realTrigProd 1 k) x, ← torusGrad_def]

/-- Modewise gradient expansion of `cubeProjFun K f`. -/
theorem torusGrad_cubeProjFun {d : ℕ} (K : ℕ) (f : Torus2Pi d → ℝ) (x : Torus2Pi d) (j : Fin d) :
    torusGrad (cubeProjFun K f) x j =
      ∑ k ∈ cubeModes d K, cubeTrigCoeff f k * torusGrad (realTrigProd k) x j :=
  torusGrad_sum_realTrigProd (cubeModes d K) (cubeTrigCoeff f) x j

/-- Modewise gradient expansion of `cubeProjMeasure K μ`. -/
theorem torusGrad_cubeProjMeasure {d : ℕ} (K : ℕ) (μ : Measure (Torus2Pi d)) (x : Torus2Pi d)
    (j : Fin d) :
    torusGrad (cubeProjMeasure K μ) x j =
      ∑ k ∈ cubeModes d K, cubeMeasureCoeff μ k * torusGrad (realTrigProd k) x j :=
  torusGrad_sum_realTrigProd (cubeModes d K) (cubeMeasureCoeff μ) x j

/-- Explicit closed-form gradient of `cubeProjMeasure K μ` in terms of `realTrigProd`. -/
theorem torusGrad_cubeProjMeasure_eq_sum {d : ℕ} (K : ℕ) (μ : Measure (Torus2Pi d))
    (x : Torus2Pi d) (j : Fin d) :
    torusGrad (cubeProjMeasure K μ) x j =
      ∑ k ∈ cubeModes d K,
        cubeMeasureCoeff μ k * ((k j : ℝ) * realTrigProd (Function.update k j (-k j)) x) := by
  rw [torusGrad_cubeProjMeasure]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [torusGrad_def, torusPartialDeriv_realTrigProd]

private theorem integrable_and_integral_finset_sum_measure {d : ℕ} {ι : Type*} (s : Finset ι)
    (ν : ι → Measure (Torus2Pi d)) {f : Torus2Pi d → ℝ}
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) ∧ ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t hat ih =>
    have h_head := hf a (Finset.mem_insert_self a t)
    obtain ⟨h_tail, h_int⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨by rw [Finset.sum_insert hat]; exact h_head.add_measure h_tail,
      by rw [Finset.sum_insert hat, integral_add_measure h_head h_tail,
        Finset.sum_insert hat, h_int]⟩

/-- Evaluation of `cubeMeasureCoeff` on a scaled empirical Dirac sum
`N⁻¹ • ∑ i, δ_{X i}` yields `(N : ℝ)⁻¹ * ∑ i, realTrigProd k (X i)`. -/
theorem cubeMeasureCoeff_dirac_sum {d : ℕ} (N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → Torus2Pi d) (k : Fin d → ℤ) :
    cubeMeasureCoeff (ENNReal.ofReal (N : ℝ)⁻¹ • ∑ i : ι, Measure.dirac (X i)) k =
      (N : ℝ)⁻¹ * ∑ i : ι, realTrigProd k (X i) := by
  rw [cubeMeasureCoeff_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (Nat.cast_nonneg N)), smul_eq_mul]
  congr 1
  have hint : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (realTrigProd k) (Measure.dirac (X i)) := fun i _ ↦
    integrable_dirac' (continuous_realTrigProd k).stronglyMeasurable (by simp)
  rw [(integrable_and_integral_finset_sum_measure Finset.univ _ hint).2]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_dirac' (realTrigProd k) (X i) (continuous_realTrigProd k).stronglyMeasurable

/-- Series assembly of `cubeProjMeasure K` on a scaled empirical Dirac sum
`N⁻¹ • ∑ i, δ_{X i}`. -/
theorem cubeProjMeasure_dirac_sum {d : ℕ} (K N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → Torus2Pi d) (x : Torus2Pi d) :
    cubeProjMeasure K (ENNReal.ofReal (N : ℝ)⁻¹ • ∑ i : ι, Measure.dirac (X i)) x =
      ∑ k ∈ cubeModes d K, ((N : ℝ)⁻¹ * ∑ i : ι, realTrigProd k (X i)) * realTrigProd k x := by
  rw [cubeProjMeasure_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [cubeMeasureCoeff_dirac_sum]

/-- Gradient assembly of `cubeProjMeasure K` on a scaled empirical Dirac sum
`N⁻¹ • ∑ i, δ_{X i}`. -/
theorem torusGrad_cubeProjMeasure_dirac_sum {d : ℕ} (K N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → Torus2Pi d) (x : Torus2Pi d) (j : Fin d) :
    torusGrad (cubeProjMeasure K
        (ENNReal.ofReal (N : ℝ)⁻¹ • ∑ i : ι, Measure.dirac (X i))) x j =
      ∑ k ∈ cubeModes d K,
        ((N : ℝ)⁻¹ * ∑ i : ι, realTrigProd k (X i)) * torusGrad (realTrigProd k) x j := by
  rw [torusGrad_cubeProjMeasure]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [cubeMeasureCoeff_dirac_sum]

/-- Compatibility between `cubeProjMeasure` and `cubeProjFun` on absolutely continuous measures
`(torusMeasure d).withDensity (fun x ↦ ENNReal.ofReal (f x))` with non-negative integrable density
`f`. -/
theorem cubeProjMeasure_withDensity_eq_cubeProjFun {d : ℕ} (K : ℕ) {f : Torus2Pi d → ℝ}
    (hf_meas : AEMeasurable f (torusMeasure d)) (hf_nonneg : ∀ᵐ x ∂torusMeasure d, 0 ≤ f x) :
    cubeProjMeasure K ((torusMeasure d).withDensity fun x ↦ ENNReal.ofReal (f x)) =
      cubeProjFun K f := by
  ext x; rw [cubeProjMeasure_def, cubeProjFun_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [cubeMeasureCoeff_def, cubeTrigCoeff_def,
    integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hf_nonneg.mono fun y hy ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal hy, smul_eq_mul]

/-! ### 4. Uniform `(√(2π))⁻¹`-Prefactor Discrepancy Witness -/

/-- Tensor-product trigonometric family using `realTrigPaper1D` in every coordinate. -/
def realTrigPaperProd {d : ℕ} (k : Fin d → ℤ) (x : Torus2Pi d) : ℝ :=
  ∏ i : Fin d, realTrigPaper1D (k i) (x i)

/-- Definitional unfolding of `realTrigPaperProd`. -/
theorem realTrigPaperProd_def {d : ℕ} (k : Fin d → ℤ) (x : Torus2Pi d) :
    realTrigPaperProd k x = ∏ i : Fin d, realTrigPaper1D (k i) (x i) := by rfl

/-- Fourier coefficient computed against `realTrigPaperProd`. -/
def cubePaperTrigCoeff {d : ℕ} (f : Torus2Pi d → ℝ) (k : Fin d → ℤ) : ℝ :=
  ∫ x : Torus2Pi d, f x * realTrigPaperProd k x ∂torusMeasure d

/-- Definitional unfolding of `cubePaperTrigCoeff`. -/
theorem cubePaperTrigCoeff_def {d : ℕ} (f : Torus2Pi d → ℝ) (k : Fin d → ℤ) :
    cubePaperTrigCoeff f k = ∫ x : Torus2Pi d, f x * realTrigPaperProd k x ∂torusMeasure d := by
  rfl

/-- Cube Fourier sum assembled with `realTrigPaperProd`. -/
def cubeProjPaperFun {d : ℕ} (K : ℕ) (f : Torus2Pi d → ℝ) (x : Torus2Pi d) : ℝ :=
  ∑ k ∈ cubeModes d K, cubePaperTrigCoeff f k * realTrigPaperProd k x

/-- Definitional unfolding of `cubeProjPaperFun`. -/
theorem cubeProjPaperFun_def {d : ℕ} (K : ℕ) (f : Torus2Pi d → ℝ) (x : Torus2Pi d) :
    cubeProjPaperFun K f x =
      ∑ k ∈ cubeModes d K, cubePaperTrigCoeff f k * realTrigPaperProd k x := by rfl

/-- On `Torus2Pi 1` (`d = 1`) for every cutoff `K ≥ 1`, `cubeProjPaperFun K` scales the unit-norm
first cosine mode `x ↦ realTrig1D 1 (x 0)` (`cos(x_0) / √π`) by `1 / 2` instead of fixing it. -/
theorem cubeProjPaperFun_realTrig1D_one {K : ℕ} (hK : 1 ≤ K) :
    cubeProjPaperFun K (fun x : Torus2Pi 1 ↦ realTrig1D 1 (x 0)) =
      (1 / 2 : ℝ) • fun x : Torus2Pi 1 ↦ realTrig1D 1 (x 0) := by
  let k₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hf_eq : (fun x : Torus2Pi 1 ↦ realTrig1D 1 (x 0)) = realTrigProd k₁ := by
    ext x; simp [realTrigProd, k₁]
  have hpaper_1d : ∀ (k : Fin 1 → ℤ) (x : Torus2Pi 1),
      realTrigPaperProd k x = (if k 0 = 0 then 1 else (Real.sqrt 2)⁻¹) * realTrigProd k x := by
    intro k x; simp [realTrigPaperProd, realTrigProd, realTrigPaper1D_eq]
  have hcoeff : ∀ k : Fin 1 → ℤ,
      cubePaperTrigCoeff (realTrigProd k₁) k = if k = k₁ then (Real.sqrt 2)⁻¹ else 0 := fun k ↦ by
    rw [cubePaperTrigCoeff_def,
      show (fun x : Torus2Pi 1 ↦ realTrigProd k₁ x * realTrigPaperProd k x) =
        fun x ↦ (if k 0 = 0 then 1 else (Real.sqrt 2)⁻¹) * (realTrigProd k₁ x * realTrigProd k x)
        by ext x; rw [hpaper_1d]; ring,
      integral_const_mul, integral_realTrigProd_mul]
    by_cases hk : k = k₁ <;> [subst hk; skip] <;> simp [*, Ne.symm, k₁]
  have hk₁_mem : k₁ ∈ cubeModes 1 K := by
    rw [mem_cubeModes_iff]; intro _; simp only [k₁, abs_one]; exact_mod_cast hK
  ext x; rw [hf_eq, cubeProjPaperFun_def, Pi.smul_apply, smul_eq_mul]; simp_rw [hcoeff]
  rw [Finset.sum_eq_single k₁ (fun k _ hk ↦ by simp [hk]) (fun hnot ↦ (hnot hk₁_mem).elim)]
  simp only [↓reduceIte, hpaper_1d, k₁, one_ne_zero]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]

/-- Failure of projection idempotence for `cubeProjPaperFun K` on `Torus2Pi 1` for every `K ≥ 1`. -/
theorem cubeProjPaperFun_not_idem {K : ℕ} (hK : 1 ≤ K) :
    cubeProjPaperFun K (cubeProjPaperFun K (fun x : Torus2Pi 1 ↦ realTrig1D 1 (x 0))) ≠
      cubeProjPaperFun K (fun x : Torus2Pi 1 ↦ realTrig1D 1 (x 0)) := by
  let f : Torus2Pi 1 → ℝ := fun x ↦ realTrig1D 1 (x 0)
  have hscale : ∀ c : ℝ, cubeProjPaperFun K (c • f) = c • cubeProjPaperFun K f := fun c ↦ by
    ext x; simp only [cubeProjPaperFun_def, cubePaperTrigCoeff_def, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show (fun y : Torus2Pi 1 ↦ c * f y * realTrigPaperProd k y) =
          fun y ↦ c * (f y * realTrigPaperProd k y) from funext fun _ ↦ mul_assoc _ _ _,
        integral_const_mul, mul_assoc]
  have h1 : cubeProjPaperFun K f = (1 / 2 : ℝ) • f := cubeProjPaperFun_realTrig1D_one hK
  intro heq; rw [h1, hscale (1 / 2), h1, smul_smul] at heq
  have hat0 := congrFun heq (fun _ ↦ (0 : ℝ))
  simp only [Pi.smul_apply, smul_eq_mul, f, realTrig1D_coe, one_ne_zero, zero_lt_one,
    ↓reduceIte, mul_zero, Real.cos_zero, mul_one] at hat0
  linarith [inv_pos.2 (Real.sqrt_pos.2 Real.pi_pos)]

/-- Non-vanishing $L^2(\mathbb{T}^1)$ error for `cubeProjPaperFun K`: for every `K ≥ 1`, the
squared $L^2$ error on the smooth mode `x ↦ realTrig1D 1 (x 0)` equals `1 / 4` (so it does not
converge to `0` as `K → ∞`). -/
theorem integral_sub_cubeProjPaperFun_sq_eq_quarter {K : ℕ} (hK : 1 ≤ K) :
    ∫ x : Torus2Pi 1,
        (realTrig1D 1 (x 0) -
          cubeProjPaperFun K (fun y : Torus2Pi 1 ↦ realTrig1D 1 (y 0)) x) ^ 2
        ∂torusMeasure 1 = 1 / 4 := by
  have h1 := cubeProjPaperFun_realTrig1D_one hK
  have hpt : (fun x : Torus2Pi 1 ↦
      (realTrig1D 1 (x 0) -
        cubeProjPaperFun K (fun y : Torus2Pi 1 ↦ realTrig1D 1 (y 0)) x) ^ 2) =
      fun x ↦ (1 / 4 : ℝ) *
        (realTrigProd (fun _ : Fin 1 ↦ (1 : ℤ)) x *
          realTrigProd (fun _ : Fin 1 ↦ (1 : ℤ)) x) := by
    ext x; have hx := congrFun h1 x; simp only [Pi.smul_apply, smul_eq_mul] at hx
    rw [hx, show realTrigProd (fun _ : Fin 1 ↦ (1 : ℤ)) x = realTrig1D 1 (x 0) by
      simp [realTrigProd]]
    ring
  rw [hpt, integral_const_mul, integral_realTrigProd_mul]; simp

end RealTrigAndCubeProj

end Papers.arxiv_2510_27615
