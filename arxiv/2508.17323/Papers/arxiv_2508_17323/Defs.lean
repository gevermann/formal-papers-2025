module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions and Polar–Sphere Bridges for Shallow ReLU Networks on $\mathbb{S}^2$

Formalizes the shared geometric, functional, and spectral carriers for `arXiv:2508.17323v1`
(*Is the Frequency Principle always valid?* by Qijia Zhai) on the canonical unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, connecting intrinsic surface integrals and
solid/spherical harmonics to the polar-coordinate conventions $(\tau, \phi) \in [0, \pi] \times
[0, 2\pi)$ used throughout the paper. All proofs in this module rely only on standard Lean axioms.

## Main declarations

* **Polar geometry and north pole**: `northPole`, `northPoleSphere`,
  `colatSpherePoint_zero_left`, `inner_northPole_colatSpherePoint`, `continuous_colatSpherePoint`.
* **Shallow ReLU networks on $\mathbb{S}^2$**: `shallowReluSphere`, `shallowReluPolar`,
  `normalizeDirection`, `shallowReluSphere_normalizeDirection`,
  `relu_inner_eq_northPole_of_linearIsometryEquiv`.
* **Approximation error and $L^2(\mathbb{S}^2)$ loss**: `sphereError`, `polarError`,
  `polarL2Loss`, `sphereL2Loss`, `polarL2Loss_eq_iterated_phi_tau`,
  `polarL2Loss_eq_sphericalInnerReal`, `integral_sphereError_eq_polar`,
  `sphereL2Loss_eq_polarL2Loss`, `sphereL2Loss_eq_iterated_phi_tau`.
* **Polar spherical harmonics, modal coefficients, and Frequency Principle predicates**:
  `polarHarmonic`, `polarHarmonicCoeff`, `polarHarmonicCoeffReal`, `sphereHarmonicCoeff`,
  `sphereHarmonicCoeff_eq_polarHarmonicCoeff`, `polarHarmonicCoeff_polarHarmonic`,
  `AdheresFPSigned`, `AdheresFPMagnitude`, `ViolatesFP`.

## Source correspondence

* Section 2, `\label{Sec:Preliminaries}` (`sphereharmoic0331.tex`, lines 126–379):
  polar coordinates `\eqref{spherecordinate}`, ReLU network `\eqref{neuralnetwork-sphere}`,
  Remark 1 `\eqref{nnrepresent-sphere}`, $L^2(\mathbb{S}^2)$ loss `\eqref{l2spheredomain}`,
  error function `\eqref{errorxi-sphere}`, spherical harmonics `\eqref{YelljDefPolar}`–
  `\eqref{cuxthetaexpansionPolar}`, and Frequency Principle adherence/violation (lines 344–356).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

private lemma intervalIntegral_swap_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E} (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
  exact (hF.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-! ### 1. Polar Coordinates and the North Pole -/

/-- The north-pole basis vector $e_3 = (0, 0, 1) \in \mathbb{R}^3$. -/
def northPole : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]

/-- Explicit coordinate representation of `northPole`. -/
theorem northPole_def : northPole = WithLp.toLp 2 ![0, 0, 1] := by rfl

/-- First Euclidean coordinate of `northPole`. -/
@[simp, grind =] theorem northPole_zero : northPole 0 = 0 := by rfl

/-- Second Euclidean coordinate of `northPole`. -/
@[simp, grind =] theorem northPole_one : northPole 1 = 0 := by rfl

/-- Third Euclidean coordinate of `northPole`. -/
@[simp, grind =] theorem northPole_two : northPole 2 = 1 := by rfl

/-- Unit Euclidean norm of `northPole`. -/
@[simp] theorem norm_northPole : ‖northPole‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp

/-- The north-pole vector `northPole` is nonzero. -/
theorem northPole_ne_zero : northPole ≠ 0 := by
  intro h
  have h2 : northPole 2 = (0 : EuclideanSpace ℝ (Fin 3)) 2 := congrArg (fun v ↦ v 2) h
  simp at h2

/-- The north pole viewed as a point of the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
def northPoleSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨northPole, by simp⟩

/-- Subtype representation of `northPoleSphere`. -/
theorem northPoleSphere_def : northPoleSphere = ⟨northPole, by simp⟩ := by rfl

/-- Ambient vector coercion of `northPoleSphere`. -/
@[simp] theorem coe_northPoleSphere :
    (northPoleSphere : EuclideanSpace ℝ (Fin 3)) = northPole := by rfl

/-- At colatitude $\tau = 0$, the polar parameterization evaluates to `northPoleSphere`. -/
@[simp, grind =] theorem colatSpherePoint_zero_left (φ : ℝ) :
    SphericalHarmonic.colatSpherePoint 0 φ = northPoleSphere := by
  apply Subtype.ext
  rw [SphericalHarmonic.coe_colatSpherePoint, coe_northPoleSphere]
  ext i; fin_cases i <;> simp

/-- Continuity of the colatitude–azimuth parameterization $(\tau, \phi) \mapsto x(\tau, \phi)$
on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_colatSpherePoint :
    Continuous (fun p : ℝ × ℝ ↦ SphericalHarmonic.colatSpherePoint p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ SphericalHarmonic.colatSpherePoint p.1 p.2) =
      fun p : ℝ × ℝ ↦ SphericalHarmonic.sphereParamSphere p.2 (π / 2 - p.1) := by
    ext1 p; exact SphericalHarmonic.colatSpherePoint_def p.1 p.2
  rw [hfun]
  exact SphericalHarmonic.continuous_sphereParamSphere.comp
    (continuous_snd.prodMk (continuous_const.sub continuous_fst))

/-- Inner product of `northPole` with `SphericalHarmonic.polarPoint3D r τ φ`. -/
@[simp, grind =] theorem inner_northPole_polarPoint3D (r τ φ : ℝ) :
    inner ℝ northPole (SphericalHarmonic.polarPoint3D r τ φ) = r * Real.cos τ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp

/-- Inner product of `northPole` with `colatSpherePoint τ φ` equals $\cos\tau$. -/
@[grind =] theorem inner_northPole_colatSpherePoint (τ φ : ℝ) :
    inner ℝ northPole (SphericalHarmonic.colatSpherePoint τ φ : EuclideanSpace ℝ (Fin 3)) =
      Real.cos τ := by simp

/-! ### 2. Shallow ReLU Networks on $\mathbb{S}^2$ -/

/-- Bias-free shallow ReLU neural network $u(\omega) = \sum_{i=1}^m a_i \mathrm{ReLU}(w_i^\top
\omega)$ on the unit sphere $\mathbb{S}^2$. -/
def shallowReluSphere {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  ∑ i : Fin m, a i * Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3)))

/-- Unapplied function definition of `shallowReluSphere`. -/
theorem shallowReluSphere_def {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3)) :
    shallowReluSphere a w = fun (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      ∑ i : Fin m, a i * Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3))) := by rfl

/-- Pointwise evaluation of `shallowReluSphere`. -/
@[simp, grind =] theorem shallowReluSphere_apply {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    shallowReluSphere a w ω =
      ∑ i : Fin m, a i * Real.relu (inner ℝ (w i) (ω : EuclideanSpace ℝ (Fin 3))) := by rfl

/-- Identification of `shallowReluSphere` with the restriction of `Real.reluRidgeNet` with zero
shifts and zero outer bias. -/
theorem shallowReluSphere_eq_reluRidgeNet {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    shallowReluSphere a w ω = Real.reluRidgeNet a w 0 0 (ω : EuclideanSpace ℝ (Fin 3)) := by
  simp [Real.reluRidgeNet_def]

/-- Continuity of `shallowReluSphere a w` on $\mathbb{S}^2$. -/
theorem continuous_shallowReluSphere {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Continuous (shallowReluSphere a w) := by
  have h : shallowReluSphere a w =
      fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        Real.reluRidgeNet a w 0 0 (ω : EuclideanSpace ℝ (Fin 3)) := by
    ext ω; exact shallowReluSphere_eq_reluRidgeNet a w ω
  rw [h]
  exact (Real.continuous_reluRidgeNet a w 0 0).comp continuous_subtype_val

/-- Polar-coordinate representation $u(\tau, \phi) = u(x(\tau, \phi))$ of a shallow ReLU network
on $\mathbb{S}^2$. -/
def shallowReluPolar {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (τ φ : ℝ) : ℝ :=
  shallowReluSphere a w (SphericalHarmonic.colatSpherePoint τ φ)

/-- Unapplied function definition of `shallowReluPolar`. -/
theorem shallowReluPolar_def {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3)) :
    shallowReluPolar a w =
      fun τ φ ↦ shallowReluSphere a w (SphericalHarmonic.colatSpherePoint τ φ) := by rfl

/-- Pointwise evaluation of `shallowReluPolar`. -/
@[simp, grind =] theorem shallowReluPolar_apply {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) (τ φ : ℝ) :
    shallowReluPolar a w τ φ = shallowReluSphere a w (SphericalHarmonic.colatSpherePoint τ φ) := by
  rfl

/-- Joint continuity of $(\tau, \phi) \mapsto \mathrm{shallowReluPolar}\;a\;w\;\tau\;\phi$. -/
theorem continuous_shallowReluPolar {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun p : ℝ × ℝ ↦ shallowReluPolar a w p.1 p.2) :=
  (continuous_shallowReluSphere a w).comp continuous_colatSpherePoint

/-- Polar-aligned specialization: when all neuron directions equal `northPole`, the network
collapses to $(\sum_i a_i) \mathrm{ReLU}(\cos\tau)$. -/
theorem shallowReluPolar_const_northPole {m : ℕ} (a : Fin m → ℝ) (τ φ : ℝ) :
    shallowReluPolar a (fun _ ↦ northPole) τ φ =
      (∑ i : Fin m, a i) * Real.relu (Real.cos τ) := by
  simp [Finset.sum_mul]

/-- Unit-norm direction normalization mapping $v \neq 0$ to $v / \|v\|$ and $0$ to `northPole`. -/
def normalizeDirection (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if v = 0 then northPole else ‖v‖⁻¹ • v

/-- Unapplied function definition of `normalizeDirection`. -/
theorem normalizeDirection_def :
    normalizeDirection = fun v ↦ if v = 0 then northPole else ‖v‖⁻¹ • v := by rfl

/-- Value of `normalizeDirection` at the zero vector. -/
@[simp, grind =] theorem normalizeDirection_zero : normalizeDirection 0 = northPole := by
  simp [normalizeDirection_def]

/-- Value of `normalizeDirection` on a nonzero vector. -/
theorem normalizeDirection_of_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    normalizeDirection v = ‖v‖⁻¹ • v := by
  simp [normalizeDirection_def, hv]

/-- Every output of `normalizeDirection` has unit Euclidean norm. -/
@[simp] theorem norm_normalizeDirection (v : EuclideanSpace ℝ (Fin 3)) :
    ‖normalizeDirection v‖ = 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [normalizeDirection_of_ne_zero hv, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Positive homogeneity of $\mathrm{ReLU}$ allows absorbing $\|w_i\|$ into the outer weights $a_i$
while replacing each $w_i$ by unit-norm `normalizeDirection (w i)`. -/
theorem shallowReluSphere_normalizeDirection {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    shallowReluSphere a w ω =
      shallowReluSphere (fun i ↦ a i * ‖w i‖) (fun i ↦ normalizeDirection (w i)) ω := by
  simp only [shallowReluSphere_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hw : w i = 0
  · simp [hw, Real.relu_zero]
  · rw [normalizeDirection_of_ne_zero hw, inner_smul_left, RCLike.conj_to_real,
      Real.relu_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg (w i))), mul_assoc,
      mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hw)]

/-- Rotational alignment identity: if an orthogonal linear isometry $R$ maps `northPole` to $w$,
then $\mathrm{ReLU}(\langle w, x \rangle) = \mathrm{ReLU}(\langle e_3, R^{-1} x \rangle)$. -/
theorem relu_inner_eq_northPole_of_linearIsometryEquiv {w x : EuclideanSpace ℝ (Fin 3)}
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (hR : R northPole = w) :
    Real.relu (inner ℝ w x) = Real.relu (inner ℝ northPole (R.symm x)) := by
  rw [← hR, ← R.apply_symm_apply x, R.inner_map_map]; simp

/-! ### 3. Approximation Error and $L^2(\mathbb{S}^2)$ Loss Functional -/

/-- Pointwise residual $D(\omega) = u(\omega) - h(\omega)$ on the unit sphere $\mathbb{S}^2$. -/
def sphereError {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  shallowReluSphere a w ω - h ω

/-- Unapplied function definition of `sphereError`. -/
theorem sphereError_def {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    sphereError a w h = fun ω ↦ shallowReluSphere a w ω - h ω := by rfl

/-- Pointwise evaluation of `sphereError`. -/
@[simp, grind =] theorem sphereError_apply {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereError a w h ω = shallowReluSphere a w ω - h ω := by rfl

/-- Pointwise residual $D(\tau, \phi) = u(\tau, \phi) - h(\tau, \phi)$ in polar coordinates. -/
def polarError {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : ℝ → ℝ → ℝ) (τ φ : ℝ) : ℝ :=
  shallowReluPolar a w τ φ - h τ φ

/-- Unapplied function definition of `polarError`. -/
theorem polarError_def {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : ℝ → ℝ → ℝ) :
    polarError a w h = fun τ φ ↦ shallowReluPolar a w τ φ - h τ φ := by rfl

/-- Pointwise evaluation of `polarError`. -/
@[simp, grind =] theorem polarError_apply {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) (h : ℝ → ℝ → ℝ) (τ φ : ℝ) :
    polarError a w h τ φ = shallowReluPolar a w τ φ - h τ φ := by rfl

/-- Evaluating `sphereError` along `colatSpherePoint` matches `polarError` on the pullback of the
target function. -/
theorem sphereError_colatSpherePoint {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (τ φ : ℝ) :
    sphereError a w h (SphericalHarmonic.colatSpherePoint τ φ) =
      polarError a w (fun τ' φ' ↦ h (SphericalHarmonic.colatSpherePoint τ' φ')) τ φ := by rfl

/-- Polar $L^2(\mathbb{S}^2)$ loss functional
$L = \frac{1}{2} \int_0^\pi (\int_0^{2\pi} D(\tau, \phi)^2 \, d\phi) \sin\tau \, d\tau$. -/
def polarL2Loss {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..π,
    (∫ φ in (0 : ℝ)..(2 * π), (polarError a w h τ φ) ^ 2) * Real.sin τ

/-- Unapplied function definition of `polarL2Loss`. -/
theorem polarL2Loss_def {m : ℕ} :
    polarL2Loss (m := m) = fun a w h ↦ (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..π,
      (∫ φ in (0 : ℝ)..(2 * π), (polarError a w h τ φ) ^ 2) * Real.sin τ := by rfl

/-- Evaluation formula for `polarL2Loss`. -/
@[simp, grind =] theorem polarL2Loss_apply {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) (h : ℝ → ℝ → ℝ) :
    polarL2Loss a w h = (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..π,
      (∫ φ in (0 : ℝ)..(2 * π), (polarError a w h τ φ) ^ 2) * Real.sin τ := by rfl

/-- Intrinsic $L^2(\mathbb{S}^2)$ loss functional
$L = \frac{1}{2} \int_{\mathbb{S}^2} D(\omega)^2 \, d\sigma(\omega)$ with respect to the canonical
surface measure `volume.toSphere`. -/
def sphereL2Loss {m : ℕ} (a : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, (sphereError a w h ω) ^ 2 ∂
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- Unapplied function definition of `sphereL2Loss`. -/
theorem sphereL2Loss_def {m : ℕ} :
    sphereL2Loss (m := m) = fun a w h ↦ (1 / 2 : ℝ) * ∫ ω, (sphereError a w h ω) ^ 2 ∂
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by rfl

/-- Evaluation formula for `sphereL2Loss`. -/
@[simp, grind =] theorem sphereL2Loss_apply {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    sphereL2Loss a w h = (1 / 2 : ℝ) * ∫ ω, (sphereError a w h ω) ^ 2 ∂
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by rfl

/-- Fubini interchange rewriting `polarL2Loss` in the $(\phi, \tau)$ iterated integral order
$\frac{1}{2} \int_0^{2\pi} \int_0^\pi D(\tau, \phi)^2 \sin\tau \, d\tau \, d\phi$ for jointly
continuous polar targets. -/
theorem polarL2Loss_eq_iterated_phi_tau {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) {h : ℝ → ℝ → ℝ}
    (hh : Continuous (Function.uncurry h)) :
    polarL2Loss a w h = (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * π),
      ∫ τ in (0 : ℝ)..π, (polarError a w h τ φ) ^ 2 * Real.sin τ := by
  rw [polarL2Loss_apply]
  congr 1
  simp_rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral_swap_of_continuous ?_ 0 π 0 (2 * π)
  have herr : Continuous (fun p : ℝ × ℝ ↦ polarError a w h p.1 p.2) :=
    (continuous_shallowReluPolar a w).sub hh
  exact (herr.pow 2).mul (Real.continuous_sin.comp continuous_fst)

/-- Representation of `polarL2Loss` via the real spherical $L^2$ inner product
`SphericalHarmonic.sphericalInnerReal`. -/
theorem polarL2Loss_eq_sphericalInnerReal {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) (h : ℝ → ℝ → ℝ) :
    polarL2Loss a w h = (1 / 2 : ℝ) *
      SphericalHarmonic.sphericalInnerReal (fun φ τ ↦ polarError a w h τ φ)
        (fun φ τ ↦ polarError a w h τ φ) := by
  rw [polarL2Loss_apply, SphericalHarmonic.sphericalInnerReal_def]; simp_rw [sq]

/-- Coordinate-free surface integral of `sphereError` equals its polar integral with area element
$\sin\tau \, d\phi \, d\tau$ for any surface-integrable target $h$. -/
theorem integral_sphereError_eq_polar {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hh : Integrable h
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :
    (∫ ω, sphereError a w h ω ∂
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      ∫ τ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π),
          sphereError a w h (SphericalHarmonic.colatSpherePoint τ φ)) * Real.sin τ := by
  have hint : Integrable (sphereError a w h)
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    ((continuous_shallowReluSphere a w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).sub hh
  exact SphericalHarmonic.integral_unitSphere3D_real hint

/-- Equivalence between the intrinsic surface loss `sphereL2Loss` and the polar loss `polarL2Loss`
for continuous targets $h \in C(\mathbb{S}^2, \mathbb{R})$. -/
theorem sphereL2Loss_eq_polarL2Loss {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hh : Continuous h) :
    sphereL2Loss a w h =
      polarL2Loss a w (fun τ φ ↦ h (SphericalHarmonic.colatSpherePoint τ φ)) := by
  rw [sphereL2Loss_apply, polarL2Loss_apply]
  congr 1
  have hcont : Continuous (fun ω ↦ (sphereError a w h ω) ^ 2) :=
    ((continuous_shallowReluSphere a w).sub hh).pow 2
  have hint : Integrable (fun ω ↦ (sphereError a w h ω) ^ 2)
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact SphericalHarmonic.integral_unitSphere3D_real hint

/-- Equivalence between `sphereL2Loss` and the $(\phi, \tau)$ iterated polar integral for
continuous targets $h \in C(\mathbb{S}^2, \mathbb{R})$. -/
theorem sphereL2Loss_eq_iterated_phi_tau {m : ℕ} (a : Fin m → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3))
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hh : Continuous h) :
    sphereL2Loss a w h = (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * π),
      ∫ τ in (0 : ℝ)..π,
        (sphereError a w h (SphericalHarmonic.colatSpherePoint τ φ)) ^ 2 * Real.sin τ := by
  have hh_polar : Continuous
      (Function.uncurry (fun τ φ ↦ h (SphericalHarmonic.colatSpherePoint τ φ))) :=
    hh.comp continuous_colatSpherePoint
  rw [sphereL2Loss_eq_polarL2Loss a w hh, polarL2Loss_eq_iterated_phi_tau a w hh_polar]
  simp_rw [sphereError_colatSpherePoint]

/-! ### 4. Polar Spherical Harmonics, Modal Coefficients, and Frequency Principle Predicates -/

/-- Condon–Shortley complex spherical harmonic $Y_\ell^j(\tau, \phi)$ in the polar-first argument
convention $(\tau, \phi) \in [0, \pi] \times [0, 2\pi)$. -/
def polarHarmonic (ℓ : ℕ) (j : ℤ) (τ φ : ℝ) : ℂ :=
  SphericalHarmonic.sphericalHarmonic ℓ j φ τ

/-- Unapplied function definition of `polarHarmonic`. -/
theorem polarHarmonic_def (ℓ : ℕ) (j : ℤ) :
    polarHarmonic ℓ j = fun τ φ ↦ SphericalHarmonic.sphericalHarmonic ℓ j φ τ := by rfl

/-- Pointwise evaluation of `polarHarmonic` in terms of `SphericalHarmonic.sphericalHarmonic`. -/
@[simp, grind =] theorem polarHarmonic_apply (ℓ : ℕ) (j : ℤ) (τ φ : ℝ) :
    polarHarmonic ℓ j τ φ = SphericalHarmonic.sphericalHarmonic ℓ j φ τ := by rfl

/-- Zonal ($j = 0$) specialization of `polarHarmonic` in terms of `Polynomial.legendre`. -/
theorem polarHarmonic_zero_right (ℓ : ℕ) (τ φ : ℝ) :
    polarHarmonic ℓ 0 τ φ =
      ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
        (Polynomial.legendre ℓ).eval (Real.cos τ) : ℝ) : ℂ) := by simp

/-- Agreement between the ambient 3D spherical harmonic `SphericalHarmonic.sphereHarmonic3D` at
`colatSpherePoint τ φ` and `polarHarmonic ℓ j τ φ` for $\tau \in [0, \pi]$. -/
theorem sphereHarmonic3D_eq_polarHarmonic (ℓ : ℕ) (j : ℤ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 π)
    (φ : ℝ) :
    SphericalHarmonic.sphereHarmonic3D ℓ j (SphericalHarmonic.colatSpherePoint τ φ) =
      polarHarmonic ℓ j τ φ := by
  rw [SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ j hτ φ, polarHarmonic_apply]

/-- Joint continuity of $(\tau, \phi) \mapsto Y_\ell^j(\tau, \phi)$ on $\mathbb{R} \times
\mathbb{R}$. -/
theorem continuous_polarHarmonic (ℓ : ℕ) (j : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ polarHarmonic ℓ j p.1 p.2) := by
  have hfac : (fun p : ℝ × ℝ ↦ polarHarmonic ℓ j p.1 p.2) = fun p : ℝ × ℝ ↦
      SphericalHarmonic.sphericalHarmonic ℓ j 0 p.1 *
        Complex.exp (Complex.I * (j : ℂ) * (p.2 : ℂ)) := by
    ext1 p; simp [SphericalHarmonic.sphericalHarmonic_def]
  rw [hfac]
  exact ((SphericalHarmonic.continuous_sphericalHarmonic_phi ℓ j 0).comp continuous_fst).mul
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))

/-- Polar spherical harmonic expansion coefficient
$\hat{f}_{\ell j} = \int_0^\pi (\int_0^{2\pi} f(\tau, \phi) \overline{Y_\ell^j(\tau, \phi)} \,
d\phi) \sin\tau \, d\tau$. -/
def polarHarmonicCoeff (f : ℝ → ℝ → ℂ) (ℓ : ℕ) (j : ℤ) : ℂ :=
  SphericalHarmonic.sphericalInner (fun φ τ ↦ f τ φ) (SphericalHarmonic.sphericalHarmonic ℓ j)

/-- Definition of `polarHarmonicCoeff` in terms of `SphericalHarmonic.sphericalInner`. -/
theorem polarHarmonicCoeff_def (f : ℝ → ℝ → ℂ) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeff f ℓ j =
      SphericalHarmonic.sphericalInner (fun φ τ ↦ f τ φ)
        (SphericalHarmonic.sphericalHarmonic ℓ j) := by rfl

/-- Explicit polar integral formula for `polarHarmonicCoeff`. -/
@[simp, grind =] theorem polarHarmonicCoeff_apply (f : ℝ → ℝ → ℂ) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeff f ℓ j =
      ∫ τ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π), f τ φ * star (polarHarmonic ℓ j τ φ)) * (Real.sin τ : ℂ) := by
  rw [polarHarmonicCoeff_def, SphericalHarmonic.sphericalInner_def]; rfl

/-- Polar spherical harmonic coefficient of a real-valued function $f : \mathbb{R} \to \mathbb{R}
\to \mathbb{R}$. -/
def polarHarmonicCoeffReal (f : ℝ → ℝ → ℝ) (ℓ : ℕ) (j : ℤ) : ℂ :=
  polarHarmonicCoeff (fun τ φ ↦ (f τ φ : ℂ)) ℓ j

/-- Unapplied function definition of `polarHarmonicCoeffReal`. -/
theorem polarHarmonicCoeffReal_def (f : ℝ → ℝ → ℝ) :
    polarHarmonicCoeffReal f = fun ℓ j ↦ polarHarmonicCoeff (fun τ φ ↦ (f τ φ : ℂ)) ℓ j := by
  rfl

/-- Evaluation of `polarHarmonicCoeffReal` via complexification. -/
@[simp, grind =] theorem polarHarmonicCoeffReal_apply (f : ℝ → ℝ → ℝ) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeffReal f ℓ j = polarHarmonicCoeff (fun τ φ ↦ (f τ φ : ℂ)) ℓ j := by rfl

/-- Intrinsic spherical harmonic coefficient
$\hat{f}_{\ell j} = \int_{\mathbb{S}^2} f(\omega) \overline{Y_\ell^j(\omega)} \, d\sigma(\omega)$
on the unit sphere. -/
def sphereHarmonicCoeff (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
    (ℓ : ℕ) (j : ℤ) : ℂ :=
  ∫ ω, f ω * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) ∂
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- Unapplied function definition of `sphereHarmonicCoeff`. -/
theorem sphereHarmonicCoeff_def (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ) :
    sphereHarmonicCoeff f = fun ℓ j ↦
      ∫ ω, f ω * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rfl

/-- Evaluation formula for `sphereHarmonicCoeff`. -/
@[simp, grind =] theorem sphereHarmonicCoeff_apply
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ) (ℓ : ℕ) (j : ℤ) :
    sphereHarmonicCoeff f ℓ j =
      ∫ ω, f ω * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) ∂
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rfl

/-- Fubini interchange rewriting `polarHarmonicCoeff` in the $(\phi, \tau)$ iterated integral order
$\int_0^{2\pi} \int_0^\pi f(\tau, \phi) \overline{Y_\ell^j(\tau, \phi)} \sin\tau \, d\tau \, d\phi$
for jointly continuous $f$. -/
theorem polarHarmonicCoeff_eq_iterated_phi_tau {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) (ℓ : ℕ) (j : ℤ) :
    polarHarmonicCoeff f ℓ j =
      ∫ φ in (0 : ℝ)..(2 * π),
        ∫ τ in (0 : ℝ)..π,
          f τ φ * star (polarHarmonic ℓ j τ φ) * (Real.sin τ : ℂ) := by
  rw [polarHarmonicCoeff_apply]
  simp_rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral_swap_of_continuous ?_ 0 π 0 (2 * π)
  exact (hf.mul (continuous_star.comp (continuous_polarHarmonic ℓ j))).mul
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst))

/-- Equality between the intrinsic surface harmonic coefficient `sphereHarmonicCoeff` and the polar
coefficient `polarHarmonicCoeff` for any surface-integrable $f : \mathbb{S}^2 \to \mathbb{C}$. -/
theorem sphereHarmonicCoeff_eq_polarHarmonicCoeff
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ}
    (hf : Integrable f
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (ℓ : ℕ) (j : ℤ) :
    sphereHarmonicCoeff f ℓ j =
      polarHarmonicCoeff (fun τ φ ↦ f (SphericalHarmonic.colatSpherePoint τ φ)) ℓ j := by
  rw [sphereHarmonicCoeff_apply, polarHarmonicCoeff_apply]
  have hstar_cont : Continuous
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)) :=
    continuous_star.comp (SphericalHarmonic.sphereHarmonic3D ℓ j).continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hstar_cont.continuousOn
  have hint : Integrable (fun ω ↦ f ω * star (SphericalHarmonic.sphereHarmonic3D ℓ j ω))
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
    (hf.bdd_mul hstar_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hC ω (Set.mem_univ ω))).congr
      (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [SphericalHarmonic.integral_unitSphere3D hint]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ_mem : τ ∈ Set.Icc 0 π := by rwa [Set.uIcc_of_le Real.pi_nonneg] at hτ
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [sphereHarmonic3D_eq_polarHarmonic ℓ j hτ_mem φ]

/-- Orthonormality of `polarHarmonic` under `polarHarmonicCoeff` for $|j| \le \ell$. -/
theorem polarHarmonicCoeff_polarHarmonic {ℓ : ℕ} {j : ℤ} (hj : |j| ≤ (ℓ : ℤ)) (ℓ' : ℕ) (j' : ℤ) :
    polarHarmonicCoeff (polarHarmonic ℓ j) ℓ' j' = if ℓ = ℓ' ∧ j = j' then 1 else 0 := by
  rw [polarHarmonicCoeff_def]
  have hfun : (fun φ τ ↦ polarHarmonic ℓ j τ φ) = SphericalHarmonic.sphericalHarmonic ℓ j := by
    ext φ τ; simp
  rw [hfun]
  by_cases h : ℓ = ℓ' ∧ j = j'
  · rcases h with ⟨rfl, rfl⟩
    simp [SphericalHarmonic.sphericalInner_sphericalHarmonic_self hj]
  · have hne : (ℓ, j) ≠ (ℓ', j') := fun heq ↦ h ⟨Prod.mk.inj heq |>.1, Prod.mk.inj heq |>.2⟩
    simp [h, SphericalHarmonic.sphericalInner_sphericalHarmonic_eq_zero_of_ne hne]

/-- Signed Frequency Principle adherence predicate for real modal decay rates: for $\ell_1 <
\ell_2$, both modes strictly decay ($D_{\ell_1, j} < 0$ and $D_{\ell_2, j} < 0$) and the lower
frequency has strictly larger decay magnitude ($|D_{\ell_2, j}| < |D_{\ell_1, j}|$). -/
def AdheresFPSigned (D : ℕ → ℤ → ℝ) (j : ℤ) (ℓ₁ ℓ₂ : ℕ) : Prop :=
  ℓ₁ < ℓ₂ ∧ D ℓ₁ j < 0 ∧ D ℓ₂ j < 0 ∧ |D ℓ₂ j| < |D ℓ₁ j|

/-- Unapplied definition of `AdheresFPSigned`. -/
theorem adheresFPSigned_def :
    AdheresFPSigned = fun D j ℓ₁ ℓ₂ ↦
      ℓ₁ < ℓ₂ ∧ D ℓ₁ j < 0 ∧ D ℓ₂ j < 0 ∧ |D ℓ₂ j| < |D ℓ₁ j| := by rfl

/-- Equivalence characterization of `AdheresFPSigned`. -/
@[simp, grind =] theorem adheresFPSigned_iff (D : ℕ → ℤ → ℝ) (j : ℤ) (ℓ₁ ℓ₂ : ℕ) :
    AdheresFPSigned D j ℓ₁ ℓ₂ ↔
      ℓ₁ < ℓ₂ ∧ D ℓ₁ j < 0 ∧ D ℓ₂ j < 0 ∧ |D ℓ₂ j| < |D ℓ₁ j| := by rfl

/-- Magnitude Frequency Principle adherence predicate for complex modal evolution rates:
$\ell_1 < \ell_2$ and $\|D_{\ell_2, j}\| < \|D_{\ell_1, j}\|$. -/
def AdheresFPMagnitude (D : ℕ → ℤ → ℂ) (j : ℤ) (ℓ₁ ℓ₂ : ℕ) : Prop :=
  ℓ₁ < ℓ₂ ∧ ‖D ℓ₂ j‖ < ‖D ℓ₁ j‖

/-- Unapplied definition of `AdheresFPMagnitude`. -/
theorem adheresFPMagnitude_def :
    AdheresFPMagnitude = fun D j ℓ₁ ℓ₂ ↦ ℓ₁ < ℓ₂ ∧ ‖D ℓ₂ j‖ < ‖D ℓ₁ j‖ := by rfl

/-- Equivalence characterization of `AdheresFPMagnitude`. -/
@[simp, grind =] theorem adheresFPMagnitude_iff (D : ℕ → ℤ → ℂ) (j : ℤ) (ℓ₁ ℓ₂ : ℕ) :
    AdheresFPMagnitude D j ℓ₁ ℓ₂ ↔ ℓ₁ < ℓ₂ ∧ ‖D ℓ₂ j‖ < ‖D ℓ₁ j‖ := by rfl

/-- Frequency Principle violation predicate for complex modal evolution rates:
$\ell_1 < \ell_2$ and $\|D_{\ell_1, j}\| \le \|D_{\ell_2, j}\|$. -/
def ViolatesFP (D : ℕ → ℤ → ℂ) (j : ℤ) (ℓ₁ ℓ₂ : ℕ) : Prop :=
  ℓ₁ < ℓ₂ ∧ ‖D ℓ₁ j‖ ≤ ‖D ℓ₂ j‖

/-- Unapplied definition of `ViolatesFP`. -/
theorem violatesFP_def :
    ViolatesFP = fun D j ℓ₁ ℓ₂ ↦ ℓ₁ < ℓ₂ ∧ ‖D ℓ₁ j‖ ≤ ‖D ℓ₂ j‖ := by rfl

/-- Equivalence characterization of `ViolatesFP`. -/
@[simp, grind =] theorem violatesFP_iff (D : ℕ → ℤ → ℂ) (j : ℤ) (ℓ₁ ℓ₂ : ℕ) :
    ViolatesFP D j ℓ₁ ℓ₂ ↔ ℓ₁ < ℓ₂ ∧ ‖D ℓ₁ j‖ ≤ ‖D ℓ₂ j‖ := by rfl

/-- Signed Frequency Principle adherence implies magnitude Frequency Principle adherence after
embedding real rates into $\mathbb{C}$. -/
theorem adheresFPSigned_imp_adheresFPMagnitude {D : ℕ → ℤ → ℝ} {j : ℤ} {ℓ₁ ℓ₂ : ℕ}
    (h : AdheresFPSigned D j ℓ₁ ℓ₂) :
    AdheresFPMagnitude (fun ℓ m ↦ (D ℓ m : ℂ)) j ℓ₁ ℓ₂ := by
  rcases h with ⟨hℓ, _, _, habs⟩
  refine ⟨hℓ, ?_⟩
  simpa [Complex.norm_real] using habs

/-- Frequency Principle violation precludes magnitude Frequency Principle adherence on the same
mode pair $(\ell_1, \ell_2)$. -/
theorem not_adheresFPMagnitude_of_violatesFP {D : ℕ → ℤ → ℂ} {j : ℤ} {ℓ₁ ℓ₂ : ℕ}
    (h : ViolatesFP D j ℓ₁ ℓ₂) :
    ¬ AdheresFPMagnitude D j ℓ₁ ℓ₂ := by
  intro hadh; linarith [h.2, hadh.2]


end Papers.arxiv_2508_17323
