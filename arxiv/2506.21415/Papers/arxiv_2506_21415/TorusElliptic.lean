module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, D. A. Kaltsas, P. J. Morrison,
   E. Tassi, G. N. Throumoulopoulos, "Hamiltonian formulation of the quasineutral Vlasov-Poisson
   system", arXiv:2506.21415 (v2), https://arxiv.org/abs/2506.21415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2506_21415.Basic
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Elliptic Operators, Poisson Solver, and Hodge-Leray Projection on $\mathbb{T}^2$

This module develops the Fourier-analytic smoothness bridge, spatial integration-by-parts
identities, non-degeneracy of the $L^2(\mathbb{T}^2)$ pairing, the zero-mean inverse Laplacian
$\mathcal{G} = \Delta^{-1}$, the dimensionless Vlasov-Poisson electrostatic potential solver
$\widehat{\varphi}$, and the planar Hodge decomposition and $L^2$-orthogonal Leray projection
$\Pi$ on $\mathbb{T}^2$ for `arXiv:2506.21415v2`.

## Main declarations

* `Papers.«arxiv-2506.21415».mem_smoothFunctions_ofReal_iff_isSmoothTorus`,
  `Papers.«arxiv-2506.21415».torusPartial_eq_re_lineDeriv`,
  `Papers.«arxiv-2506.21415».mFourierCoeff_torusPartial`: bridge between `IsSmoothTorus`,
  `TauCeti.UnitAddTorus.smoothFunctions`, directional derivatives, and Fourier coefficients.
* `Papers.«arxiv-2506.21415».integral_torusPartial_mul`,
  `Papers.«arxiv-2506.21415».integral_torusGrad_inner`,
  `Papers.«arxiv-2506.21415».integral_torusTensorDiv_inner`,
  `Papers.«arxiv-2506.21415».torusGrad_eq_zero_iff_const`: periodic integration by parts and
  characterization of spatially constant fields on $\mathbb{T}^2$.
* `Papers.«arxiv-2506.21415».torusMean`, `Papers.«arxiv-2506.21415».invLaplacian`,
  `Papers.«arxiv-2506.21415».poissonPotential`: spatial average $(2\pi)^{-2}\int_{\mathbb{T}^2}
  u\,d\bm{q}$, zero-mean inverse Laplacian $\mathcal{G} = \Delta^{-1}$, and electrostatic
  potential operator $\widehat{\varphi}$.
* `Papers.«arxiv-2506.21415».hodgePotential`, `Papers.«arxiv-2506.21415».lerayProj`,
  `Papers.«arxiv-2506.21415».hodge_decomp_unique`,
  `Papers.«arxiv-2506.21415».integral_inner_lerayProj_symm`: planar Hodge decomposition
  $\bm{P} = \partial_{\bm{q}}\Phi + \bm{\pi}$ and $L^2$-self-adjoint Leray projector $\Pi$.

## Source correspondence

* `manuscript.tex:145, 159, 167-174` (`VP_poisson`, `VP_hamiltonian`): doubly-periodic Poisson
  equation $\delta^2 \Lambda \Delta \varphi = n - (2\pi)^{-2}\int n\,d\bm{q}$ and unique
  zero-mean potential solver $\widehat{\varphi}(n)$.
* `manuscript.tex:300, 304-307` (`fs_continuity`, `fs_potential`, `fs_vorticity`): Hodge
  decomposition $\bm{P} = \partial_{\bm{q}}\Phi + \bm{\pi}$, zero-mean inverse Laplacian
  $\mathcal{G} = \Delta^{-1}$, and $L^2$-orthogonal projection $\Pi$ onto divergence-free vector
  fields on $\mathbb{T}^2$.
* `manuscript.tex:328, 340-348`: characterization $\partial_{\bm{q}} n = 0$ of spatially constant
  densities and $L^2$ orthogonality between gradients and divergence-free fields.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

/-! ### 1. Fourier Smoothness Bridge and Integration by Parts on $\mathbb{T}^2$ -/

private lemma two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 :=
  mul_ne_zero two_ne_zero Real.pi_ne_zero

private lemma two_pi_sq_pos : 0 < (2 * Real.pi) ^ 2 := by
  positivity

private lemma torusLaplacian_eq_torusDiv_torusGrad (u : Torus2 → ℝ) (z : Torus2) :
    torusLaplacian u z = torusDiv (torusGrad u) z := by
  simp [torusLaplacian_def, torusDiv_def]

private lemma torusLaplacian_eq_torusDiv_torusGrad_fun (u : Torus2 → ℝ) :
    torusLaplacian u = torusDiv (torusGrad u) :=
  funext (torusLaplacian_eq_torusDiv_torusGrad u)

private lemma isSmoothTorus_re_of_mem_smoothFunctions {f : Torus2 → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    IsSmoothTorus (fun z ↦ (f z).re) := by
  have hF : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) :=
    TauCeti.UnitAddTorus.mem_smoothFunctions.mp hf
  rw [isSmoothTorus_iff]
  have hcoord : ContDiff ℝ ∞ (fun q : Vec2 ↦ fun i : Fin 2 ↦ q i / (2 * Real.pi)) :=
    contDiff_pi.mpr fun i ↦
      ((EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).contDiff).div_const (2 * Real.pi)
  have heq : torusLift (fun z ↦ (f z).re) =
      Complex.reCLM ∘ (fun x : Fin 2 → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) ∘
        fun q : Vec2 ↦ fun i : Fin 2 ↦ q i / (2 * Real.pi) := by
    ext q
    simp [torusLift_apply, toTorus2_def]
  rw [heq]
  exact Complex.reCLM.contDiff.comp (hF.comp hcoord)

/-- A real-valued function on $\mathbb{T}^2$ is smooth (`IsSmoothTorus`) if and only if its
complexification belongs to `TauCeti.UnitAddTorus.smoothFunctions (Fin 2)`. -/
theorem mem_smoothFunctions_ofReal_iff_isSmoothTorus (u : Torus2 → ℝ) :
    (fun z ↦ (u z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) ↔ IsSmoothTorus u := by
  constructor
  · intro hu
    simpa using isSmoothTorus_re_of_mem_smoothFunctions hu
  · intro hu
    rw [isSmoothTorus_iff] at hu
    rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
    let unscale : (Fin 2 → ℝ) → Vec2 := fun x ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ 2 * Real.pi * x i)
    have hunscale : ContDiff ℝ ∞ unscale :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp <|
        contDiff_pi.mpr fun i ↦
          contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i)
    have heq : (fun x : Fin 2 → ℝ ↦ (u (fun i ↦ (x i : UnitAddCircle)) : ℂ)) =
        Complex.ofRealCLM ∘ torusLift u ∘ unscale := by
      ext x
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, torusLift_apply]
      congr 2
      ext i
      rw [toTorus2_apply]
      change (x i : UnitAddCircle) = (((2 * Real.pi * x i) / (2 * Real.pi) : ℝ) : UnitAddCircle)
      rw [mul_div_cancel_left₀ _ two_pi_ne_zero]
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp (hu.comp hunscale)

private lemma integrable_ofReal_of_isSmoothTorus {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    Integrable (fun z ↦ (u z : ℂ)) :=
  TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
    ((mem_smoothFunctions_ofReal_iff_isSmoothTorus u).mpr hu)

/-- Complexified partial derivative $\partial_{q_i} u$ on $\mathbb{T}^2$ equals $(2\pi)^{-1}$ times
the unit-torus directional derivative `UnitAddTorus.lineDeriv` along coordinate $i$. -/
theorem ofReal_torusPartial_eq_lineDeriv {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (i : Fin 2)
    (z : Torus2) :
    (torusPartial i u z : ℂ) =
      ((2 * Real.pi)⁻¹ : ℝ) •
        UnitAddTorus.lineDeriv (fun w ↦ (u w : ℂ)) (Pi.single i 1) z := by
  have hf : (fun w ↦ (u w : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) :=
    (mem_smoothFunctions_ofReal_iff_isSmoothTorus u).mpr hu
  have h1 : HasDerivAt
      (fun t : ℝ ↦ (u (z + toTorus2 (t • EuclideanSpace.single i 1)) : ℂ))
      (torusPartial i u z : ℂ) 0 :=
    (hu.hasDerivAt i z).ofReal_comp
  have hscale : HasDerivAt (fun t : ℝ ↦ t * (2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (2 * Real.pi)⁻¹
  have hline : HasDerivAt
      (fun s : ℝ ↦
        (u (z + fun j ↦ ((s * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j : ℝ) : UnitAddCircle)) : ℂ))
      (UnitAddTorus.lineDeriv (fun w ↦ (u w : ℂ)) (Pi.single i 1) z)
      (0 * (2 * Real.pi)⁻¹) := by
    simpa using UnitAddTorus.hasDerivAt_lineDeriv hf (Pi.single i 1) (z := z)
  have h2 := hline.scomp (0 : ℝ) hscale
  have hfun :
      ((fun s : ℝ ↦
          (u (z + fun j ↦ ((s * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j : ℝ) : UnitAddCircle)) : ℂ)) ∘
        fun t : ℝ ↦ t * (2 * Real.pi)⁻¹) =
      fun t : ℝ ↦ (u (z + toTorus2 (t • EuclideanSpace.single i 1)) : ℂ) := by
    ext t
    simp only [Function.comp_apply]
    congr 2
    ext j
    fin_cases i <;> fin_cases j <;> simp [toTorus2_apply, div_eq_mul_inv, mul_comm]
  rw [hfun] at h2
  exact h1.unique h2

/-- Real-part formula relating `torusPartial i u` to `UnitAddTorus.lineDeriv` along coordinate
$i$. -/
theorem torusPartial_eq_re_lineDeriv {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (i : Fin 2)
    (z : Torus2) :
    torusPartial i u z =
      (2 * Real.pi)⁻¹ *
        (UnitAddTorus.lineDeriv (fun w ↦ (u w : ℂ)) (Pi.single i 1) z).re := by
  have h := congrArg Complex.re (ofReal_torusPartial_eq_lineDeriv hu i z)
  simpa using h

/-- Fourier multiplier identity for spatial partial derivatives on $\mathbb{T}^2$:
$\widehat{\partial_{q_i} u}(\bm{k}) = i k_i \widehat{u}(\bm{k})$. -/
theorem mFourierCoeff_torusPartial {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (i : Fin 2)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ (torusPartial i u z : ℂ)) k =
      Complex.I * (k i : ℂ) * UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) k := by
  have hf : (fun w ↦ (u w : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) :=
    (mem_smoothFunctions_ofReal_iff_isSmoothTorus u).mpr hu
  have hfun : (fun z ↦ (torusPartial i u z : ℂ)) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) •
        UnitAddTorus.lineDeriv (fun w ↦ (u w : ℂ)) (Pi.single i 1) := by
    ext z
    simpa [Complex.real_smul] using ofReal_torusPartial_eq_lineDeriv hu i z
  rw [hfun, UnitAddTorus.mFourierCoeff_smul, UnitAddTorus.mFourierCoeff_lineDeriv hf]
  have hsum : (∑ j : Fin 2, (k j : ℂ) * ((Pi.single i (1 : ℝ) : Fin 2 → ℝ) j : ℂ)) =
      (k i : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast two_pi_ne_zero
  push_cast
  simp only [smul_eq_mul]
  field_simp [hpiC]

/-- Spatial mean $(2\pi)^{-2} \int_{\mathbb{T}^2} u(\bm{q})\,d\bm{q}$ of a scalar field on
$\mathbb{T}^2$. -/
def torusMean (u : Torus2 → ℝ) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * ∫ z, u z ∂torusMeasure

/-- Unfolding identity for `torusMean`. -/
theorem torusMean_def (u : Torus2 → ℝ) :
    torusMean u = ((2 * Real.pi) ^ 2)⁻¹ * ∫ z, u z ∂torusMeasure := by rfl

private lemma torusMean_eq_integral_volume (u : Torus2 → ℝ) :
    torusMean u = ∫ z, u z := by
  rw [torusMean_def, integral_torusMeasure_real, inv_mul_cancel_left₀ two_pi_sq_pos.ne']

private lemma mFourierCoeff_zero_ofReal (u : Torus2 → ℝ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) 0 = (torusMean u : ℂ) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
    UnitAddTorus.mFourier_zero]
  simp [torusMean_eq_integral_volume, integral_complex_ofReal]

private lemma mFourierCoeff_const_ofReal (c : ℝ) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun _ : Torus2 ↦ (c : ℂ)) k =
      if k = 0 then (c : ℂ) else 0 := by
  have hfun : (fun _ : Torus2 ↦ (c : ℂ)) =
      (c : ℂ) • ⇑(UnitAddTorus.mFourier (0 : Fin 2 → ℤ)) := by
    ext z
    simp [UnitAddTorus.mFourier_zero]
  rw [hfun, UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp [hk]

private lemma mFourierCoeff_sub_torusMean {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun w ↦ ((u w - torusMean u : ℝ) : ℂ)) k =
      if k = 0 then 0 else UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) k := by
  have hsub : (fun w ↦ ((u w - torusMean u : ℝ) : ℂ)) =
      (fun w ↦ (u w : ℂ)) + (-1 : ℂ) • fun _ : Torus2 ↦ (torusMean u : ℂ) := by
    ext w
    simp [sub_eq_add_neg]
  rw [hsub, UnitAddTorus.mFourierCoeff_add (integrable_ofReal_of_isSmoothTorus hu)
      ((integrable_ofReal_of_isSmoothTorus (isSmoothTorus_const _)).smul _),
    UnitAddTorus.mFourierCoeff_smul, mFourierCoeff_const_ofReal]
  by_cases hk : k = 0
  · subst hk
    simp [mFourierCoeff_zero_ofReal]
  · simp [hk]

/-- The spatial mean of a constant function $c$ on $\mathbb{T}^2$ equals $c$. -/
@[simp]
theorem torusMean_const (c : ℝ) : torusMean (fun _ ↦ c) = c := by
  rw [torusMean_def, integral_torusMeasure_const, inv_mul_cancel_left₀ two_pi_sq_pos.ne']

/-- Subtracting `torusMean u` yields a function with vanishing integral over $\mathbb{T}^2$. -/
theorem integral_sub_torusMean_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    ∫ z, (u z - torusMean u) ∂torusMeasure = 0 := by
  rw [integral_sub hu.integrable (isSmoothTorus_const _).integrable,
    integral_torusMeasure_const, torusMean_def, mul_inv_cancel_left₀ two_pi_sq_pos.ne', sub_self]

/-- The integral of a partial derivative $\partial_{q_i} u$ of a smooth periodic function over
$\mathbb{T}^2$ vanishes. -/
theorem integral_torusPartial_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (i : Fin 2) :
    ∫ z, torusPartial i u z ∂torusMeasure = 0 := by
  have h0 := mFourierCoeff_torusPartial hu i 0
  rw [mFourierCoeff_zero_ofReal] at h0
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul] at h0
  have hmean : torusMean (torusPartial i u) = 0 := Complex.ofReal_eq_zero.mp h0
  rw [torusMean_def] at hmean
  exact (mul_eq_zero.mp hmean).resolve_left (inv_ne_zero two_pi_sq_pos.ne')

/-- Divergence theorem on $\mathbb{T}^2$: $\int_{\mathbb{T}^2} \partial_{\bm{q}} \cdot \bm{P}\,
d\bm{q} = 0$ for every smooth periodic vector field $\bm{P}$. -/
theorem integral_torusDiv_eq_zero {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    ∫ z, torusDiv P z ∂torusMeasure = 0 := by
  rw [isSmoothTorusVec_iff] at hP
  have hadd := integral_add ((hP 0).torusPartial 0).integrable ((hP 1).torusPartial 1).integrable
  simpa only [torusDiv_def, integral_torusPartial_eq_zero (hP 0) 0,
    integral_torusPartial_eq_zero (hP 1) 1, add_zero] using hadd

/-- The integral of the Laplacian $\Delta u$ of a smooth periodic function over $\mathbb{T}^2$
vanishes. -/
theorem integral_torusLaplacian_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    ∫ z, torusLaplacian u z ∂torusMeasure = 0 := by
  rw [torusLaplacian_eq_torusDiv_torusGrad_fun]
  exact integral_torusDiv_eq_zero hu.torusGrad

/-- The spatial mean of $\partial_{\bm{q}} \cdot \bm{P}$ vanishes for smooth periodic $\bm{P}$. -/
theorem torusMean_torusDiv_eq_zero {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    torusMean (torusDiv P) = 0 := by
  rw [torusMean_def, integral_torusDiv_eq_zero hP, mul_zero]

/-- The spatial mean of $\Delta u$ vanishes for smooth periodic $u$. -/
theorem torusMean_torusLaplacian_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    torusMean (torusLaplacian u) = 0 := by
  rw [torusMean_def, integral_torusLaplacian_eq_zero hu, mul_zero]

/-- Integration by parts for a single coordinate derivative on $\mathbb{T}^2$:
$\int_{\mathbb{T}^2} (\partial_{q_i} u)\,v\,d\bm{q} = -\int_{\mathbb{T}^2} u\,(\partial_{q_i} v)\,
d\bm{q}$. -/
theorem integral_torusPartial_mul {u v : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (hv : IsSmoothTorus v) (i : Fin 2) :
    ∫ z, torusPartial i u z * v z ∂torusMeasure =
      -∫ z, u z * torusPartial i v z ∂torusMeasure := by
  have h0 : ∫ z, torusPartial i (fun w ↦ u w * v w) z ∂torusMeasure = 0 :=
    integral_torusPartial_eq_zero (hu.mul_fun hv) i
  have hleib : (fun z ↦ torusPartial i (fun w ↦ u w * v w) z) =
      fun z ↦ torusPartial i u z * v z + u z * torusPartial i v z := by
    ext z
    exact torusPartial_mul hu hv i z
  rw [hleib, integral_add ((hu.torusPartial i).mul_fun hv).integrable
    (hu.mul_fun (hv.torusPartial i)).integrable] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Gradient-divergence integration by parts on $\mathbb{T}^2$:
$\int_{\mathbb{T}^2} \partial_{\bm{q}} u \cdot \bm{P}\,d\bm{q} = -\int_{\mathbb{T}^2} u\,
(\partial_{\bm{q}} \cdot \bm{P})\,d\bm{q}$. -/
theorem integral_torusGrad_inner {u : Torus2 → ℝ} (hu : IsSmoothTorus u) {P : Torus2 → Vec2}
    (hP : IsSmoothTorusVec P) :
    ∫ z, ⟪torusGrad u z, P z⟫_ℝ ∂torusMeasure =
      -∫ z, u z * torusDiv P z ∂torusMeasure := by
  have h0 : ∫ z, torusDiv (fun w ↦ u w • P w) z ∂torusMeasure = 0 :=
    integral_torusDiv_eq_zero (IsSmoothTorusVec.smul_fun hu hP)
  have hleib : (fun z ↦ torusDiv (fun w ↦ u w • P w) z) =
      fun z ↦ ⟪torusGrad u z, P z⟫_ℝ + u z * torusDiv P z := by
    ext z
    exact torusDiv_smul hu hP z
  rw [hleib, integral_add (hu.torusGrad.inner_fun hP).integrable
    (hu.mul_fun hP.torusDiv).integrable] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- $L^2(\mathbb{T}^2)$ orthogonality between gradients and divergence-free vector fields:
if $\partial_{\bm{q}} \cdot \bm{P} = 0$, then $\int_{\mathbb{T}^2} \partial_{\bm{q}} u \cdot
\bm{P}\,d\bm{q} = 0$. -/
theorem integral_torusGrad_inner_eq_zero_of_divFree {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) (hdiv : ∀ z, torusDiv P z = 0) :
    ∫ z, ⟪torusGrad u z, P z⟫_ℝ ∂torusMeasure = 0 := by
  rw [integral_torusGrad_inner hu hP]
  simp [hdiv]

/-- Integration by parts for the left divergence of a $2 \times 2$ tensor field on
$\mathbb{T}^2$: $\int_{\mathbb{T}^2} \bm{P} \cdot (\partial_{\bm{q}} \cdot \bm{T})\,d\bm{q} =
-\int_{\mathbb{T}^2} \sum_{i,j} (\partial_{q_i} P_j)\,T_{ij}\,d\bm{q}$. -/
theorem integral_torusTensorDiv_inner {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P)
    {T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ} (hT : IsSmoothTorusMat T) :
    ∫ z, ⟪P z, torusTensorDiv T z⟫_ℝ ∂torusMeasure =
      -∫ z, (∑ i : Fin 2, ∑ j : Fin 2, torusPartial i (fun w ↦ P w j) z * T z i j)
        ∂torusMeasure := by
  let Q : Torus2 → Vec2 := fun z ↦
    vec2Mk (P z 0 * T z 0 0 + P z 1 * T z 0 1) (P z 0 * T z 1 0 + P z 1 * T z 1 1)
  have hPs := (isSmoothTorusVec_iff P).mp hP
  have hTs := (isSmoothTorusMat_iff T).mp hT
  have hQ : IsSmoothTorusVec Q := by
    rw [isSmoothTorusVec_iff]
    intro i
    fin_cases i
    · simpa only [Q, Fin.zero_eta, vec2Mk_zero_apply] using
        ((hPs 0).mul_fun (hTs 0 0)).add_fun ((hPs 1).mul_fun (hTs 0 1))
    · simpa only [Q, Fin.mk_one, vec2Mk_one_apply] using
        ((hPs 0).mul_fun (hTs 1 0)).add_fun ((hPs 1).mul_fun (hTs 1 1))
  have h0 : ∫ z, torusDiv Q z ∂torusMeasure = 0 := integral_torusDiv_eq_zero hQ
  let g : Torus2 → ℝ := fun z ↦
    ∑ i : Fin 2, ∑ j : Fin 2, torusPartial i (fun w ↦ P w j) z * T z i j
  have hg : IsSmoothTorus g := by
    have hsum : g = fun z ↦
        (torusPartial 0 (fun w ↦ P w 0) z * T z 0 0 +
          torusPartial 0 (fun w ↦ P w 1) z * T z 0 1) +
        (torusPartial 1 (fun w ↦ P w 0) z * T z 1 0 +
          torusPartial 1 (fun w ↦ P w 1) z * T z 1 1) := by
      ext z
      simp [g, Fin.sum_univ_two]
    rw [hsum]
    exact ((((hPs 0).torusPartial 0).mul_fun (hTs 0 0)).add_fun
      (((hPs 1).torusPartial 0).mul_fun (hTs 0 1))).add_fun
      ((((hPs 0).torusPartial 1).mul_fun (hTs 1 0)).add_fun
        (((hPs 1).torusPartial 1).mul_fun (hTs 1 1)))
  have hdivQ : (fun z ↦ torusDiv Q z) = fun z ↦ ⟪P z, torusTensorDiv T z⟫_ℝ + g z := by
    ext z
    simp only [Q, g, torusDiv_def, vec2Mk_zero_apply, vec2Mk_one_apply,
      torusPartial_add ((hPs 0).mul_fun (hTs 0 0)) ((hPs 1).mul_fun (hTs 0 1)),
      torusPartial_add ((hPs 0).mul_fun (hTs 1 0)) ((hPs 1).mul_fun (hTs 1 1)),
      torusPartial_mul (hPs 0) (hTs 0 0), torusPartial_mul (hPs 1) (hTs 0 1),
      torusPartial_mul (hPs 0) (hTs 1 0), torusPartial_mul (hPs 1) (hTs 1 1),
      inner_vec2_eq, torusTensorDiv_apply, Fin.sum_univ_two]
    ring
  rw [hdivQ, integral_add (hP.inner_fun hT.torusTensorDiv).integrable hg.integrable] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- A smooth scalar field on $\mathbb{T}^2$ has identically vanishing spatial gradient if and only
if it is spatially constant. -/
theorem torusGrad_eq_zero_iff_const {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    (∀ z, torusGrad u z = 0) ↔ ∃ c : ℝ, ∀ z, u z = c := by
  constructor
  · intro hgrad
    refine ⟨torusMean u, fun z ↦ ?_⟩
    have hf : (fun w ↦ (u w : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) :=
      (mem_smoothFunctions_ofReal_iff_isSmoothTorus u).mpr hu
    have hg : (fun _ : Torus2 ↦ (torusMean u : ℂ)) ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin 2) :=
      (mem_smoothFunctions_ofReal_iff_isSmoothTorus _).mpr (isSmoothTorus_const _)
    have heq : (fun w ↦ (u w : ℂ)) = fun _ : Torus2 ↦ (torusMean u : ℂ) := by
      refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq hf hg fun k ↦ ?_
      rw [mFourierCoeff_const_ofReal]
      by_cases hk : k = 0
      · subst hk
        simpa using mFourierCoeff_zero_ofReal u
      · obtain ⟨i, hki⟩ := Function.ne_iff.mp hk
        have hpart : (fun w ↦ (torusPartial i u w : ℂ)) = 0 := by
          ext w
          have hw := congrArg (fun v : Vec2 ↦ v i) (hgrad w)
          simp only [torusGrad_apply, PiLp.zero_apply] at hw
          simp [hw]
        have hcoeff := mFourierCoeff_torusPartial hu i k
        rw [hpart] at hcoeff
        have hzero : UnitAddTorus.mFourierCoeff (0 : Torus2 → ℂ) k = 0 := by
          simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        rw [hzero] at hcoeff
        have hIk : Complex.I * (k i : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hki)
        simp [hk, (mul_eq_zero.mp hcoeff.symm).resolve_left hIk]
    exact Complex.ofReal_injective (congr_fun heq z)
  · rintro ⟨c, hc⟩ z
    have hfun : u = fun _ ↦ c := funext hc
    rw [hfun]
    simp

/-- `torusMeasure` assigns strictly positive measure to every nonempty open subset of
$\mathbb{T}^2$. -/
scoped instance instIsOpenPosMeasureTorusMeasure : torusMeasure.IsOpenPosMeasure := by
  have hvol : (volume : Measure Torus2).IsOpenPosMeasure := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  rw [torusMeasure_def, UnitAddTorus.periodicBoxMeasure_def]
  exact Measure.isOpenPosMeasure_smul volume (ENNReal.ofReal_ne_zero_iff.mpr two_pi_sq_pos)

/-- Non-degeneracy of the scalar $L^2(\mathbb{T}^2)$ pairing on smooth functions: if $u$ is smooth
and orthogonal to every smooth $v$, then $u = 0$ identically. -/
theorem eq_zero_of_integral_mul_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (horth : ∀ v, IsSmoothTorus v → ∫ z, u z * v z ∂torusMeasure = 0) (z : Torus2) :
    u z = 0 := by
  have hself : ∫ w, u w * u w ∂torusMeasure = 0 := horth u hu
  have hnonneg : 0 ≤ᵐ[torusMeasure] fun w ↦ u w * u w :=
    Eventually.of_forall fun w ↦ mul_self_nonneg (u w)
  have hae : (fun w ↦ u w * u w) =ᵐ[torusMeasure] (0 : Torus2 → ℝ) :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (hu.mul_fun hu).integrable).mp hself
  have heq : (fun w ↦ u w * u w) = (0 : Torus2 → ℝ) :=
    ((hu.mul_fun hu).continuous.ae_eq_iff_eq torusMeasure continuous_const).mp hae
  exact mul_self_eq_zero.mp (congr_fun heq z)

/-- Non-degeneracy of the vector $L^2(\mathbb{T}^2; \mathbb{R}^2)$ pairing on smooth vector fields:
if $\bm{P}$ is smooth and orthogonal to every smooth $\bm{Q}$, then $\bm{P} = 0$ identically. -/
theorem eq_zero_of_integral_inner_eq_zero {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P)
    (horth : ∀ Q, IsSmoothTorusVec Q → ∫ z, ⟪P z, Q z⟫_ℝ ∂torusMeasure = 0) (z : Torus2) :
    P z = 0 := by
  have hself : ∫ w, ⟪P w, P w⟫_ℝ ∂torusMeasure = 0 := horth P hP
  have hnonneg : 0 ≤ᵐ[torusMeasure] fun w ↦ ⟪P w, P w⟫_ℝ :=
    Eventually.of_forall fun w ↦ real_inner_self_nonneg
  have hae : (fun w ↦ ⟪P w, P w⟫_ℝ) =ᵐ[torusMeasure] (0 : Torus2 → ℝ) :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (hP.inner_fun hP).integrable).mp hself
  have heq : (fun w ↦ ⟪P w, P w⟫_ℝ) = (0 : Torus2 → ℝ) :=
    ((hP.inner_fun hP).continuous.ae_eq_iff_eq torusMeasure continuous_const).mp hae
  exact inner_self_eq_zero.mp (congr_fun heq z)

/-! ### 2. Zero-Mean Inverse Laplacian $\mathcal{G} = \Delta^{-1}$ and Poisson Solver -/

private lemma mFourierCoeff_torusLaplacian {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ (torusLaplacian u z : ℂ)) k =
      -(((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 : ℝ) : ℂ) *
        UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) k := by
  have h0 : (fun z ↦ (torusLaplacian u z : ℂ)) =
      (fun z ↦ (torusPartial 0 (torusPartial 0 u) z : ℂ)) +
        fun z ↦ (torusPartial 1 (torusPartial 1 u) z : ℂ) := by
    ext z
    simp [torusLaplacian_def]
  rw [h0, UnitAddTorus.mFourierCoeff_add
      (integrable_ofReal_of_isSmoothTorus ((hu.torusPartial 0).torusPartial 0))
      (integrable_ofReal_of_isSmoothTorus ((hu.torusPartial 1).torusPartial 1)),
    mFourierCoeff_torusPartial (hu.torusPartial 0) 0 k,
    mFourierCoeff_torusPartial hu 0 k,
    mFourierCoeff_torusPartial (hu.torusPartial 1) 1 k,
    mFourierCoeff_torusPartial hu 1 k]
  push_cast
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
    UnitAddTorus.mFourierCoeff (fun z ↦ (u z : ℂ)) k * hI

/-- Zero-mean inverse Laplacian $\mathcal{G}[u] = \Delta^{-1} u$ on $\mathbb{T}^2$, defined via the
Fourier multiplier $-|\bm{k}|^{-2}$ on nonzero modes $\bm{k} \in \mathbb{Z}^2 \setminus \{0\}$ and
vanishing zero mode. -/
def invLaplacian (u : Torus2 → ℝ) (z : Torus2) : ℝ :=
  (∑' k : Fin 2 → ℤ,
    (if k = 0 then (0 : ℂ)
     else -(((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
       UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) k) •
      UnitAddTorus.mFourier k z).re

/-- Unfolding identity for `invLaplacian`. -/
theorem invLaplacian_def (u : Torus2 → ℝ) (z : Torus2) :
    invLaplacian u z =
      (∑' k : Fin 2 → ℤ,
        (if k = 0 then (0 : ℂ)
         else -(((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
           UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) k) •
          UnitAddTorus.mFourier k z).re := by rfl

private def invLapCoeff (u : Torus2 → ℝ) (k : Fin 2 → ℤ) : ℂ :=
  if k = 0 then (0 : ℂ)
  else -(((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
    UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) k

private lemma one_le_mode_sq_of_ne_zero {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1r : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hsq : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by nlinarith [sq_abs (k i : ℝ)]
  fin_cases i
  · simp only [Fin.zero_eta] at hsq
    linarith [sq_nonneg (k 1 : ℝ)]
  · simp only [Fin.mk_one] at hsq
    linarith [sq_nonneg (k 0 : ℝ)]

private lemma norm_invLapCoeff_le (u : Torus2 → ℝ) (k : Fin 2 → ℤ) :
    ‖invLapCoeff u k‖ ≤ ‖UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) k‖ := by
  by_cases hk : k = 0
  · simp [invLapCoeff, hk]
  · have hge : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := one_le_mode_sq_of_ne_zero hk
    have hpos : 0 < (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by linarith
    have hinv_le : ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    simp only [invLapCoeff, hk, ↓reduceIte, norm_mul, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hinv_le

private lemma mFourierCoeff_neg_ofReal (u : Torus2 → ℝ) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) (-k) =
      starRingEnd ℂ (UnitAddTorus.mFourierCoeff (fun w ↦ (u w : ℂ)) k) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
  congr 1
  ext w
  simp [smul_eq_mul, UnitAddTorus.mFourier_neg]

private lemma invLapCoeff_neg (u : Torus2 → ℝ) (k : Fin 2 → ℤ) :
    invLapCoeff u (-k) = starRingEnd ℂ (invLapCoeff u k) := by
  by_cases hk : k = 0
  · subst hk
    simp [invLapCoeff]
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp only [invLapCoeff, hk, hnk, ↓reduceIte, Pi.neg_apply, Int.cast_neg, neg_sq,
      mFourierCoeff_neg_ofReal, map_mul, map_neg, map_inv₀, Complex.conj_ofReal]

private lemma ofReal_invLaplacian_eq_tsum (u : Torus2 → ℝ) (z : Torus2) :
    (invLaplacian u z : ℂ) =
      ∑' k : Fin 2 → ℤ, invLapCoeff u k • UnitAddTorus.mFourier k z := by
  set S : ℂ := ∑' k : Fin 2 → ℤ, invLapCoeff u k • UnitAddTorus.mFourier k z
  change (S.re : ℂ) = S
  rw [← Complex.conj_eq_iff_re]
  simp only [S, Complex.conj_tsum]
  rw [← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
  congr 1
  ext k
  simp [Equiv.neg_apply, invLapCoeff_neg, smul_eq_mul, UnitAddTorus.mFourier_neg]

private lemma summable_norm_invLapCoeff_mul_pow {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (m : ℕ) :
    Summable fun k : Fin 2 → ℤ ↦ ‖invLapCoeff u k‖ * ‖k‖ ^ m := by
  have hf : (fun w ↦ (u w : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) :=
    (mem_smoothFunctions_ofReal_iff_isSmoothTorus u).mpr hu
  have hsum := TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf zero_le_one m
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
  have hpow : ‖k‖ ^ m ≤ (1 + 1 * ‖k‖) ^ m := by
    gcongr
    linarith [norm_nonneg k]
  exact mul_le_mul (norm_invLapCoeff_le u k) hpow (by positivity) (by positivity)

private lemma mFourierCoeff_invLaplacian {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ (invLaplacian u z : ℂ)) k = invLapCoeff u k := by
  have hfun : (fun z ↦ (invLaplacian u z : ℂ)) =
      fun z ↦ ∑' n : Fin 2 → ℤ, invLapCoeff u n • UnitAddTorus.mFourier n z :=
    funext (ofReal_invLaplacian_eq_tsum u)
  rw [hfun]
  have hsum : Summable fun n : Fin 2 → ℤ ↦ ‖invLapCoeff u n‖ := by
    simpa using summable_norm_invLapCoeff_mul_pow hu 0
  exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum k

/-- The inverse Laplacian $\mathcal{G}[u]$ of a smooth periodic scalar field is smooth on
$\mathbb{T}^2$. -/
theorem IsSmoothTorus.invLaplacian {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    IsSmoothTorus (Papers.arxiv_2506_21415.invLaplacian u) := by
  rw [← mem_smoothFunctions_ofReal_iff_isSmoothTorus]
  have hfun : (fun z ↦ (Papers.arxiv_2506_21415.invLaplacian u z : ℂ)) =
      fun z ↦ ∑' k : Fin 2 → ℤ, invLapCoeff u k • UnitAddTorus.mFourier k z :=
    funext (ofReal_invLaplacian_eq_tsum u)
  rw [hfun]
  exact TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions
    (summable_norm_invLapCoeff_mul_pow hu)

/-- The inverse Laplacian $\mathcal{G}[u]$ of a smooth periodic function has vanishing integral
over $\mathbb{T}^2$. -/
theorem integral_invLaplacian_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    ∫ z, invLaplacian u z ∂torusMeasure = 0 := by
  have h0 := mFourierCoeff_invLaplacian hu 0
  rw [mFourierCoeff_zero_ofReal] at h0
  simp only [invLapCoeff, ↓reduceIte] at h0
  have hmean : torusMean (invLaplacian u) = 0 := Complex.ofReal_eq_zero.mp h0
  rw [torusMean_def] at hmean
  exact (mul_eq_zero.mp hmean).resolve_left (inv_ne_zero two_pi_sq_pos.ne')

/-- The spatial mean of $\mathcal{G}[u]$ vanishes for smooth periodic $u$. -/
theorem torusMean_invLaplacian_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    torusMean (invLaplacian u) = 0 := by
  rw [torusMean_def, integral_invLaplacian_eq_zero hu, mul_zero]

/-- Applying $\Delta$ to $\mathcal{G}[u]$ recovers the zero-mean part $u - \overline{u}$ of a
smooth periodic function $u$. -/
theorem torusLaplacian_invLaplacian {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (z : Torus2) :
    torusLaplacian (invLaplacian u) z = u z - torusMean u := by
  have hf := (mem_smoothFunctions_ofReal_iff_isSmoothTorus _).mpr hu.invLaplacian.torusLaplacian
  have hg := (mem_smoothFunctions_ofReal_iff_isSmoothTorus (fun w ↦ u w - torusMean u)).mpr
    (hu.sub_fun (isSmoothTorus_const (torusMean u)))
  have heq : (fun w ↦ (torusLaplacian (invLaplacian u) w : ℂ)) =
      fun w ↦ ((u w - torusMean u : ℝ) : ℂ) := by
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq hf hg fun k ↦ ?_
    rw [mFourierCoeff_torusLaplacian hu.invLaplacian k, mFourierCoeff_invLaplacian hu k,
      mFourierCoeff_sub_torusMean hu k]
    by_cases hk : k = 0
    · simp [invLapCoeff, hk]
    · have hpos : 0 < (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 :=
        lt_of_lt_of_le zero_lt_one (one_le_mode_sq_of_ne_zero hk)
      have hneC : (((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      simp only [invLapCoeff, hk, ↓reduceIte]
      field_simp [hneC]
  exact Complex.ofReal_injective (congr_fun heq z)

/-- On zero-mean smooth periodic functions, $\Delta \mathcal{G}[u] = u$. -/
theorem torusLaplacian_invLaplacian_of_integral_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (hmean : ∫ w, u w ∂torusMeasure = 0) (z : Torus2) :
    torusLaplacian (invLaplacian u) z = u z := by
  rw [torusLaplacian_invLaplacian hu z, torusMean_def, hmean, mul_zero, sub_zero]

/-- Applying $\mathcal{G}$ to $\Delta u$ recovers $u - \overline{u}$ for every smooth periodic
function $u$. -/
theorem invLaplacian_torusLaplacian {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (z : Torus2) :
    invLaplacian (torusLaplacian u) z = u z - torusMean u := by
  have hf := (mem_smoothFunctions_ofReal_iff_isSmoothTorus _).mpr hu.torusLaplacian.invLaplacian
  have hg := (mem_smoothFunctions_ofReal_iff_isSmoothTorus (fun w ↦ u w - torusMean u)).mpr
    (hu.sub_fun (isSmoothTorus_const (torusMean u)))
  have heq : (fun w ↦ (invLaplacian (torusLaplacian u) w : ℂ)) =
      fun w ↦ ((u w - torusMean u : ℝ) : ℂ) := by
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq hf hg fun k ↦ ?_
    rw [mFourierCoeff_invLaplacian hu.torusLaplacian k, mFourierCoeff_sub_torusMean hu k]
    by_cases hk : k = 0
    · simp [invLapCoeff, hk]
    · have hpos : 0 < (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 :=
        lt_of_lt_of_le zero_lt_one (one_le_mode_sq_of_ne_zero hk)
      have hneC : (((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      simp only [invLapCoeff, hk, ↓reduceIte, mFourierCoeff_torusLaplacian hu k]
      field_simp [hneC]
  exact Complex.ofReal_injective (congr_fun heq z)

/-- On zero-mean smooth periodic functions, $\mathcal{G}[\Delta u] = u$. -/
theorem invLaplacian_torusLaplacian_of_integral_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (hmean : ∫ w, u w ∂torusMeasure = 0) (z : Torus2) :
    invLaplacian (torusLaplacian u) z = u z := by
  rw [invLaplacian_torusLaplacian hu z, torusMean_def, hmean, mul_zero, sub_zero]

/-- The inverse Laplacian of any spatially constant function vanishes identically. -/
@[simp]
theorem invLaplacian_const (c : ℝ) (z : Torus2) :
    invLaplacian (fun _ ↦ c) z = 0 := by
  have hzero : ∀ k : Fin 2 → ℤ,
      (if k = 0 then (0 : ℂ)
       else -(((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
         UnitAddTorus.mFourierCoeff (fun _ : Torus2 ↦ (c : ℂ)) k) •
        UnitAddTorus.mFourier k z = 0 := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, mFourierCoeff_const_ofReal]
  simp only [invLaplacian_def, hzero, tsum_zero, Complex.zero_re]

/-- Harmonic zero-mean smooth periodic functions on $\mathbb{T}^2$ vanish identically. -/
theorem eq_zero_of_torusLaplacian_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (hmean : ∫ w, u w ∂torusMeasure = 0) (hlap : ∀ z, torusLaplacian u z = 0) (z : Torus2) :
    u z = 0 := by
  rw [← invLaplacian_torusLaplacian_of_integral_eq_zero hu hmean z]
  have hfun : torusLaplacian u = fun _ ↦ 0 := funext hlap
  rw [hfun]
  exact invLaplacian_const 0 z

/-- Scalar homogeneity of `invLaplacian`: $\mathcal{G}[c u] = c\,\mathcal{G}[u]$. -/
theorem invLaplacian_const_mul (c : ℝ) (u : Torus2 → ℝ) (z : Torus2) :
    invLaplacian (fun w ↦ c * u w) z = c * invLaplacian u z := by
  have hfun : (fun w ↦ ((c * u w : ℝ) : ℂ)) = (c : ℂ) • fun w ↦ (u w : ℂ) := by
    ext w
    simp
  have hcoeff : ∀ k : Fin 2 → ℤ, invLapCoeff (fun w ↦ c * u w) k = (c : ℂ) * invLapCoeff u k := by
    intro k
    by_cases hk : k = 0
    · simp [invLapCoeff, hk]
    · simp only [invLapCoeff, hk, ↓reduceIte, hfun, UnitAddTorus.mFourierCoeff_smul, smul_eq_mul]
      ring
  have hcomplex : (invLaplacian (fun w ↦ c * u w) z : ℂ) = (c : ℂ) * (invLaplacian u z : ℂ) := by
    rw [ofReal_invLaplacian_eq_tsum, ofReal_invLaplacian_eq_tsum, ← tsum_mul_left]
    congr 1
    ext k
    simp [hcoeff k, smul_eq_mul, mul_assoc]
  exact Complex.ofReal_injective (by simpa using hcomplex)

/-- Additivity of `invLaplacian` on smooth periodic functions. -/
theorem invLaplacian_add {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (z : Torus2) :
    invLaplacian (fun w ↦ u w + v w) z = invLaplacian u z + invLaplacian v z := by
  have hf := (mem_smoothFunctions_ofReal_iff_isSmoothTorus _).mpr (hu.add_fun hv).invLaplacian
  have hg := (mem_smoothFunctions_ofReal_iff_isSmoothTorus _).mpr
    (hu.invLaplacian.add_fun hv.invLaplacian)
  have heq : (fun w ↦ (invLaplacian (fun y ↦ u y + v y) w : ℂ)) =
      fun w ↦ ((invLaplacian u w + invLaplacian v w : ℝ) : ℂ) := by
    refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq hf hg fun k ↦ ?_
    have hadd : (fun w ↦ ((invLaplacian u w + invLaplacian v w : ℝ) : ℂ)) =
        (fun w ↦ (invLaplacian u w : ℂ)) + fun w ↦ (invLaplacian v w : ℂ) := by
      ext w
      simp
    have huv : (fun w ↦ ((u w + v w : ℝ) : ℂ)) =
        (fun w ↦ (u w : ℂ)) + fun w ↦ (v w : ℂ) := by
      ext w
      simp
    rw [mFourierCoeff_invLaplacian (hu.add_fun hv) k, hadd,
      UnitAddTorus.mFourierCoeff_add (integrable_ofReal_of_isSmoothTorus hu.invLaplacian)
        (integrable_ofReal_of_isSmoothTorus hv.invLaplacian),
      mFourierCoeff_invLaplacian hu k, mFourierCoeff_invLaplacian hv k]
    by_cases hk : k = 0
    · simp [invLapCoeff, hk]
    · simp only [invLapCoeff, hk, ↓reduceIte, huv,
        UnitAddTorus.mFourierCoeff_add (integrable_ofReal_of_isSmoothTorus hu)
          (integrable_ofReal_of_isSmoothTorus hv)]
      ring
  exact Complex.ofReal_injective (congr_fun heq z)

/-- Subtraction linearity of `invLaplacian` on smooth periodic functions. -/
theorem invLaplacian_sub {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (z : Torus2) :
    invLaplacian (fun w ↦ u w - v w) z = invLaplacian u z - invLaplacian v z := by
  have hfun : (fun w ↦ u w - v w) = fun w ↦ u w + (-1 : ℝ) * v w := by
    ext w
    ring
  rw [hfun, invLaplacian_add hu (hv.const_mul (-1)) z, invLaplacian_const_mul]
  ring

/-- Uniqueness of the zero-mean solution to Poisson's equation $\Delta \varphi = u - \overline{u}$
on $\mathbb{T}^2$: any smooth zero-mean solution equals $\mathcal{G}[u]$. -/
theorem eq_invLaplacian_of_torusLaplacian {φ u : Torus2 → ℝ} (hφ : IsSmoothTorus φ)
    (hmean : ∫ w, φ w ∂torusMeasure = 0)
    (hsol : ∀ w, torusLaplacian φ w = u w - torusMean u) (z : Torus2) :
    φ z = invLaplacian u z := by
  have hu_eq : u = fun w ↦ torusLaplacian φ w + torusMean u := by
    ext w
    linarith [hsol w]
  have hu : IsSmoothTorus u := by
    rw [hu_eq]
    exact hφ.torusLaplacian.add_fun (isSmoothTorus_const _)
  rw [← invLaplacian_torusLaplacian_of_integral_eq_zero hφ hmean z]
  have hfun : torusLaplacian φ = fun w ↦ u w - torusMean u := funext hsol
  rw [hfun, invLaplacian_sub hu (isSmoothTorus_const _) z, invLaplacian_const, sub_zero]

/-- Uniqueness of the zero-mean solution to $\Delta \varphi = u$ on $\mathbb{T}^2$. -/
theorem eq_invLaplacian_of_torusLaplacian_eq {φ u : Torus2 → ℝ} (hφ : IsSmoothTorus φ)
    (hmean : ∫ w, φ w ∂torusMeasure = 0) (hsol : ∀ w, torusLaplacian φ w = u w) (z : Torus2) :
    φ z = invLaplacian u z := by
  have hfun : u = torusLaplacian φ := funext fun w ↦ (hsol w).symm
  rw [hfun]
  exact (invLaplacian_torusLaplacian_of_integral_eq_zero hφ hmean z).symm

/-- Symmetry ($L^2$-self-adjointness) of the inverse Laplacian $\mathcal{G}$ on smooth periodic
functions: $\int_{\mathbb{T}^2} \mathcal{G}[u]\,v\,d\bm{q} = \int_{\mathbb{T}^2} u\,
\mathcal{G}[v]\,d\bm{q}$. -/
theorem integral_invLaplacian_mul {u v : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (hv : IsSmoothTorus v) :
    ∫ z, invLaplacian u z * v z ∂torusMeasure =
      ∫ z, u z * invLaplacian v z ∂torusMeasure := by
  have hv_decomp : (fun z ↦ invLaplacian u z * v z) =
      fun z ↦ invLaplacian u z * torusLaplacian (invLaplacian v) z +
        torusMean v * invLaplacian u z := by
    ext z
    have hz := torusLaplacian_invLaplacian hv z
    linarith [congrArg (fun x ↦ invLaplacian u z * x) hz]
  have hu_decomp : (fun z ↦ u z * invLaplacian v z) =
      fun z ↦ invLaplacian v z * torusLaplacian (invLaplacian u) z +
        torusMean u * invLaplacian v z := by
    ext z
    have hz := torusLaplacian_invLaplacian hu z
    linarith [congrArg (fun x ↦ x * invLaplacian v z) hz]
  rw [hv_decomp, integral_add (hu.invLaplacian.mul_fun hv.invLaplacian.torusLaplacian).integrable
      (hu.invLaplacian.const_mul _).integrable,
    integral_const_mul, integral_invLaplacian_eq_zero hu, mul_zero, add_zero]
  rw [hu_decomp, integral_add (hv.invLaplacian.mul_fun hu.invLaplacian.torusLaplacian).integrable
      (hv.invLaplacian.const_mul _).integrable,
    integral_const_mul, integral_invLaplacian_eq_zero hv, mul_zero, add_zero]
  simp only [torusLaplacian_eq_torusDiv_torusGrad]
  have h1 := integral_torusGrad_inner hu.invLaplacian hv.invLaplacian.torusGrad
  have h2 := integral_torusGrad_inner hv.invLaplacian hu.invLaplacian.torusGrad
  have hcomm : (∫ z, ⟪torusGrad (invLaplacian u) z, torusGrad (invLaplacian v) z⟫_ℝ
      ∂torusMeasure) =
      ∫ z, ⟪torusGrad (invLaplacian v) z, torusGrad (invLaplacian u) z⟫_ℝ ∂torusMeasure := by
    congr 1
    ext z
    exact real_inner_comm _ _
  linarith

/-- Electrostatic potential solver $\widehat{\varphi}(n) = (\delta^2 \Lambda)^{-1} \mathcal{G}[n]$
mapping electron density $n$ to the zero-mean solution of the dimensionless Poisson equation. -/
def poissonPotential (δ Λ : ℝ) (n : Torus2 → ℝ) (z : Torus2) : ℝ :=
  (δ ^ 2 * Λ)⁻¹ * invLaplacian n z

/-- Unfolding identity for `poissonPotential`. -/
theorem poissonPotential_def (δ Λ : ℝ) (n : Torus2 → ℝ) (z : Torus2) :
    poissonPotential δ Λ n z = (δ ^ 2 * Λ)⁻¹ * invLaplacian n z := by rfl

/-- Smoothness of the electrostatic potential $\widehat{\varphi}(n)$ for smooth density $n$. -/
theorem IsSmoothTorus.poissonPotential (δ Λ : ℝ) {n : Torus2 → ℝ} (hn : IsSmoothTorus n) :
    IsSmoothTorus (Papers.arxiv_2506_21415.poissonPotential δ Λ n) :=
  hn.invLaplacian.const_mul (δ ^ 2 * Λ)⁻¹

/-- Zero-mean normalization $\int_{\mathbb{T}^2} \widehat{\varphi}(n)\,d\bm{q} = 0$ of the
electrostatic potential solver. -/
theorem integral_poissonPotential_eq_zero (δ Λ : ℝ) {n : Torus2 → ℝ} (hn : IsSmoothTorus n) :
    ∫ z, poissonPotential δ Λ n z ∂torusMeasure = 0 := by
  simp only [poissonPotential_def, integral_const_mul, integral_invLaplacian_eq_zero hn, mul_zero]

/-- For $\delta \neq 0$, $\Lambda \neq 0$, and smooth density $n$, $\widehat{\varphi}(n)$ satisfies
the dimensionless Vlasov-Poisson equation $\delta^2 \Lambda \Delta \widehat{\varphi}(n) =
n - (2\pi)^{-2} \int_{\mathbb{T}^2} n\,d\bm{q}$. -/
theorem poissonPotential_solves_vp_poisson {δ Λ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    {n : Torus2 → ℝ} (hn : IsSmoothTorus n) (z : Torus2) :
    δ ^ 2 * Λ * torusLaplacian (poissonPotential δ Λ n) z =
      n z - ((2 * Real.pi) ^ 2)⁻¹ * ∫ w, n w ∂torusMeasure := by
  have hcoef : δ ^ 2 * Λ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hδ) hΛ
  have hp : poissonPotential δ Λ n = fun w ↦ (δ ^ 2 * Λ)⁻¹ * invLaplacian n w :=
    funext (poissonPotential_def δ Λ n)
  have hlap : torusLaplacian (poissonPotential δ Λ n) z =
      (δ ^ 2 * Λ)⁻¹ * torusLaplacian (invLaplacian n) z := by
    rw [hp, torusLaplacian_def, torusLaplacian_def]
    have h0 : torusPartial 0 (fun w ↦ (δ ^ 2 * Λ)⁻¹ * invLaplacian n w) =
        fun w ↦ (δ ^ 2 * Λ)⁻¹ * torusPartial 0 (invLaplacian n) w :=
      funext (torusPartial_const_mul 0 (δ ^ 2 * Λ)⁻¹ (invLaplacian n))
    have h1 : torusPartial 1 (fun w ↦ (δ ^ 2 * Λ)⁻¹ * invLaplacian n w) =
        fun w ↦ (δ ^ 2 * Λ)⁻¹ * torusPartial 1 (invLaplacian n) w :=
      funext (torusPartial_const_mul 1 (δ ^ 2 * Λ)⁻¹ (invLaplacian n))
    rw [h0, h1, torusPartial_const_mul, torusPartial_const_mul]
    ring
  rw [hlap, torusLaplacian_invLaplacian hn z, torusMean_def, mul_inv_cancel_left₀ hcoef]

/-- Uniqueness of the zero-mean smooth solution to the dimensionless Vlasov-Poisson equation
$\delta^2 \Lambda \Delta \varphi = n - (2\pi)^{-2} \int_{\mathbb{T}^2} n\,d\bm{q}$. -/
theorem eq_poissonPotential_of_vp_poisson {δ Λ : ℝ} (hδ : δ ≠ 0) (hΛ : Λ ≠ 0)
    {φ n : Torus2 → ℝ} (hφ : IsSmoothTorus φ) (hmean : ∫ w, φ w ∂torusMeasure = 0)
    (hsol : ∀ w, δ ^ 2 * Λ * torusLaplacian φ w =
      n w - ((2 * Real.pi) ^ 2)⁻¹ * ∫ y, n y ∂torusMeasure)
    (z : Torus2) :
    φ z = poissonPotential δ Λ n z := by
  have hcoef : δ ^ 2 * Λ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hδ) hΛ
  let scaledN : Torus2 → ℝ := fun w ↦ (δ ^ 2 * Λ)⁻¹ * n w
  have hmean_scaled : torusMean scaledN =
      (δ ^ 2 * Λ)⁻¹ * (((2 * Real.pi) ^ 2)⁻¹ * ∫ y, n y ∂torusMeasure) := by
    simp only [scaledN, torusMean_def, integral_const_mul]
    ring
  have hsol_scaled : ∀ w, torusLaplacian φ w = scaledN w - torusMean scaledN := by
    intro w
    have hw := congrArg (fun x ↦ (δ ^ 2 * Λ)⁻¹ * x) (hsol w)
    simp only [inv_mul_cancel_left₀ hcoef] at hw
    rw [hw, hmean_scaled]
    simp only [scaledN]
    ring
  rw [eq_invLaplacian_of_torusLaplacian hφ hmean hsol_scaled z, poissonPotential_def]
  exact invLaplacian_const_mul (δ ^ 2 * Λ)⁻¹ n z

/-! ### 3. Planar Hodge Decomposition and Leray Projection $\Pi$ on $\mathbb{T}^2$ -/

/-- Zero-mean scalar Hodge potential $\Phi = \mathcal{G}[\partial_{\bm{q}} \cdot \bm{P}]$ of a
planar vector field $\bm{P}$ on $\mathbb{T}^2$. -/
def hodgePotential (P : Torus2 → Vec2) : Torus2 → ℝ :=
  invLaplacian (torusDiv P)

/-- Unfolding identity for `hodgePotential`. -/
theorem hodgePotential_def (P : Torus2 → Vec2) :
    hodgePotential P = invLaplacian (torusDiv P) := by rfl

/-- Planar Leray projection $\Pi(\bm{P}) = \bm{P} - \partial_{\bm{q}} \mathcal{G}[\partial_{\bm{q}}
\cdot \bm{P}]$ onto divergence-free vector fields on $\mathbb{T}^2$. -/
def lerayProj (P : Torus2 → Vec2) (z : Torus2) : Vec2 :=
  P z - torusGrad (hodgePotential P) z

/-- Unfolding identity for `lerayProj`. -/
theorem lerayProj_def (P : Torus2 → Vec2) (z : Torus2) :
    lerayProj P z = P z - torusGrad (hodgePotential P) z := by rfl

/-- Smoothness of the Hodge potential $\Phi = \mathcal{G}[\partial_{\bm{q}} \cdot \bm{P}]$ for a
smooth periodic vector field $\bm{P}$. -/
theorem IsSmoothTorusVec.hodgePotential {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    IsSmoothTorus (Papers.arxiv_2506_21415.hodgePotential P) :=
  hP.torusDiv.invLaplacian

/-- Smoothness of the Leray projection $\Pi(\bm{P})$ for a smooth periodic vector field
$\bm{P}$. -/
theorem IsSmoothTorusVec.lerayProj {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    IsSmoothTorusVec (Papers.arxiv_2506_21415.lerayProj P) :=
  hP.sub hP.hodgePotential.torusGrad

/-- The Hodge potential $\Phi = \mathcal{G}[\partial_{\bm{q}} \cdot \bm{P}]$ of a smooth vector
field has vanishing spatial integral over $\mathbb{T}^2$. -/
theorem integral_hodgePotential_eq_zero {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    ∫ z, hodgePotential P z ∂torusMeasure = 0 :=
  integral_invLaplacian_eq_zero hP.torusDiv

/-- The Leray projection $\Pi(\bm{P})$ of any smooth periodic vector field $\bm{P}$ is
divergence-free: $\partial_{\bm{q}} \cdot \Pi(\bm{P}) = 0$. -/
theorem torusDiv_lerayProj {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) (z : Torus2) :
    torusDiv (lerayProj P) z = 0 := by
  have hfun : lerayProj P = fun w ↦ P w - torusGrad (hodgePotential P) w :=
    funext (lerayProj_def P)
  rw [hfun, torusDiv_sub hP hP.hodgePotential.torusGrad z,
    ← torusLaplacian_eq_torusDiv_torusGrad, hodgePotential_def,
    torusLaplacian_invLaplacian_of_integral_eq_zero hP.torusDiv (integral_torusDiv_eq_zero hP) z,
    sub_self]

/-- Pointwise Hodge decomposition $\bm{P} = \partial_{\bm{q}} \Phi + \Pi(\bm{P})$ on
$\mathbb{T}^2$. -/
theorem hodge_decomp_eq (P : Torus2 → Vec2) (z : Torus2) :
    P z = torusGrad (hodgePotential P) z + lerayProj P z := by
  simp [lerayProj_def]

/-- Uniqueness of the planar Hodge decomposition on $\mathbb{T}^2$: if $\bm{P} = \partial_{\bm{q}}
\Phi + \bm{v}$ with smooth zero-mean $\Phi$ and smooth divergence-free $\bm{v}$, then
$\Phi = \mathrm{hodgePotential}(\bm{P})$ and $\bm{v} = \Pi(\bm{P})$. -/
theorem hodge_decomp_unique {P : Torus2 → Vec2} {Φ : Torus2 → ℝ} {vField : Torus2 → Vec2}
    (hΦ : IsSmoothTorus Φ) (hΦ_mean : ∫ z, Φ z ∂torusMeasure = 0)
    (hv : IsSmoothTorusVec vField) (hdiv : ∀ z, torusDiv vField z = 0)
    (hdecomp : ∀ z, P z = torusGrad Φ z + vField z) :
    Φ = hodgePotential P ∧ vField = lerayProj P := by
  have hP_eq : P = fun w ↦ torusGrad Φ w + vField w := funext hdecomp
  have hlap : ∀ w, torusLaplacian Φ w = torusDiv P w := by
    intro w
    rw [hP_eq, torusDiv_add hΦ.torusGrad hv w, hdiv w, add_zero,
      torusLaplacian_eq_torusDiv_torusGrad]
  have hΦ_eq : Φ = hodgePotential P := by
    ext z
    exact eq_invLaplacian_of_torusLaplacian_eq hΦ hΦ_mean hlap z
  refine ⟨hΦ_eq, ?_⟩
  ext z i
  have hz := congrArg (fun v : Vec2 ↦ v i) (hdecomp z)
  simp only [hΦ_eq, lerayProj_def, PiLp.add_apply, PiLp.sub_apply] at hz ⊢
  linarith

/-- Additivity of the Leray projection $\Pi$ on smooth periodic vector fields. -/
theorem lerayProj_add {P Q : Torus2 → Vec2} (hP : IsSmoothTorusVec P) (hQ : IsSmoothTorusVec Q)
    (z : Torus2) :
    lerayProj (fun w ↦ P w + Q w) z = lerayProj P z + lerayProj Q z := by
  have hpot : hodgePotential (fun w ↦ P w + Q w) =
      fun w ↦ hodgePotential P w + hodgePotential Q w := by
    ext w
    have hdiv : torusDiv (fun y ↦ P y + Q y) = fun y ↦ torusDiv P y + torusDiv Q y :=
      funext (torusDiv_add hP hQ)
    rw [hodgePotential_def, hdiv, invLaplacian_add hP.torusDiv hQ.torusDiv w]
    rfl
  rw [lerayProj_def, hpot, torusGrad_add hP.hodgePotential hQ.hodgePotential z]
  ext i
  simp only [lerayProj_def, PiLp.add_apply, PiLp.sub_apply]
  ring

/-- Subtraction linearity of the Leray projection $\Pi$ on smooth periodic vector fields. -/
theorem lerayProj_sub {P Q : Torus2 → Vec2} (hP : IsSmoothTorusVec P) (hQ : IsSmoothTorusVec Q)
    (z : Torus2) :
    lerayProj (fun w ↦ P w - Q w) z = lerayProj P z - lerayProj Q z := by
  have hpot : hodgePotential (fun w ↦ P w - Q w) =
      fun w ↦ hodgePotential P w - hodgePotential Q w := by
    ext w
    have hdiv : torusDiv (fun y ↦ P y - Q y) = fun y ↦ torusDiv P y - torusDiv Q y :=
      funext (torusDiv_sub hP hQ)
    rw [hodgePotential_def, hdiv, invLaplacian_sub hP.torusDiv hQ.torusDiv w]
    rfl
  rw [lerayProj_def, hpot, torusGrad_sub hP.hodgePotential hQ.hodgePotential z]
  ext i
  simp only [lerayProj_def, PiLp.sub_apply]
  ring

/-- Scalar homogeneity $\Pi(c\,\bm{P}) = c\,\Pi(\bm{P})$ of the Leray projection. -/
theorem lerayProj_const_smul (c : ℝ) (P : Torus2 → Vec2) (z : Torus2) :
    lerayProj (fun w ↦ c • P w) z = c • lerayProj P z := by
  have hpot : hodgePotential (fun w ↦ c • P w) = fun w ↦ c * hodgePotential P w := by
    ext w
    have hdiv : torusDiv (fun y ↦ c • P y) = fun y ↦ c * torusDiv P y :=
      funext (torusDiv_const_smul c P)
    rw [hodgePotential_def, hdiv, invLaplacian_const_mul c (torusDiv P) w]
    rfl
  rw [lerayProj_def, hpot, torusGrad_const_mul]
  ext i
  simp only [lerayProj_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The Leray projection annihilates gradients of smooth periodic scalar fields:
$\Pi(\partial_{\bm{q}} u) = 0$. -/
theorem lerayProj_torusGrad_eq_zero {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (z : Torus2) :
    lerayProj (torusGrad u) z = 0 := by
  have hpot : hodgePotential (torusGrad u) = fun w ↦ u w - torusMean u := by
    ext w
    rw [hodgePotential_def, ← torusLaplacian_eq_torusDiv_torusGrad_fun]
    exact invLaplacian_torusLaplacian hu w
  rw [lerayProj_def, hpot, torusGrad_sub hu (isSmoothTorus_const _) z]
  simp

/-- The Leray projection fixes divergence-free vector fields: if $\partial_{\bm{q}} \cdot \bm{P} =
0$, then $\Pi(\bm{P}) = \bm{P}$. -/
theorem lerayProj_eq_self_of_divFree {P : Torus2 → Vec2} (hdiv : ∀ w, torusDiv P w = 0)
    (z : Torus2) :
    lerayProj P z = P z := by
  have hdiv_eq : torusDiv P = fun _ ↦ 0 := funext hdiv
  have hpot : hodgePotential P = fun _ ↦ 0 := by
    ext w
    rw [hodgePotential_def, hdiv_eq]
    exact invLaplacian_const 0 w
  simp [lerayProj_def, hpot]

/-- Idempotence $\Pi(\Pi(\bm{P})) = \Pi(\bm{P})$ of the Leray projection on smooth periodic vector
fields. -/
theorem lerayProj_idem {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) (z : Torus2) :
    lerayProj (lerayProj P) z = lerayProj P z :=
  lerayProj_eq_self_of_divFree (torusDiv_lerayProj hP) z

/-- $L^2(\mathbb{T}^2)$ projection identity against divergence-free test fields: if
$\partial_{\bm{q}} \cdot \bm{w} = 0$, then $\int_{\mathbb{T}^2} \Pi(\bm{P}) \cdot \bm{w}\,d\bm{q} =
\int_{\mathbb{T}^2} \bm{P} \cdot \bm{w}\,d\bm{q}$. -/
theorem integral_inner_lerayProj_of_divFree {P w : Torus2 → Vec2} (hP : IsSmoothTorusVec P)
    (hw : IsSmoothTorusVec w) (hdiv : ∀ z, torusDiv w z = 0) :
    ∫ z, ⟪lerayProj P z, w z⟫_ℝ ∂torusMeasure =
      ∫ z, ⟪P z, w z⟫_ℝ ∂torusMeasure := by
  have hsub : (fun z ↦ ⟪lerayProj P z, w z⟫_ℝ) =
      fun z ↦ ⟪P z, w z⟫_ℝ - ⟪torusGrad (hodgePotential P) z, w z⟫_ℝ := by
    ext z
    simp [lerayProj_def, inner_sub_left]
  rw [hsub, integral_sub (hP.inner_fun hw).integrable
      (hP.hodgePotential.torusGrad.inner_fun hw).integrable,
    integral_torusGrad_inner_eq_zero_of_divFree hP.hodgePotential hw hdiv, sub_zero]

/-- $L^2(\mathbb{T}^2)$-symmetry (self-adjointness) of the Leray projection $\Pi$:
$\int_{\mathbb{T}^2} \Pi(\bm{P}) \cdot \bm{Q}\,d\bm{q} = \int_{\mathbb{T}^2} \bm{P} \cdot
\Pi(\bm{Q})\,d\bm{q}$. -/
theorem integral_inner_lerayProj_symm {P Q : Torus2 → Vec2} (hP : IsSmoothTorusVec P)
    (hQ : IsSmoothTorusVec Q) :
    ∫ z, ⟪lerayProj P z, Q z⟫_ℝ ∂torusMeasure =
      ∫ z, ⟪P z, lerayProj Q z⟫_ℝ ∂torusMeasure := by
  have h1 : ∫ z, ⟪lerayProj P z, lerayProj Q z⟫_ℝ ∂torusMeasure =
      ∫ z, ⟪Q z, lerayProj P z⟫_ℝ ∂torusMeasure := by
    have hcomm : (∫ z, ⟪lerayProj P z, lerayProj Q z⟫_ℝ ∂torusMeasure) =
        ∫ z, ⟪lerayProj Q z, lerayProj P z⟫_ℝ ∂torusMeasure := by
      congr 1
      ext z
      exact real_inner_comm _ _
    rw [hcomm, integral_inner_lerayProj_of_divFree hQ hP.lerayProj (torusDiv_lerayProj hP)]
  have h2 : ∫ z, ⟪lerayProj P z, lerayProj Q z⟫_ℝ ∂torusMeasure =
      ∫ z, ⟪P z, lerayProj Q z⟫_ℝ ∂torusMeasure :=
    integral_inner_lerayProj_of_divFree hP hQ.lerayProj (torusDiv_lerayProj hQ)
  have hcommQ : (∫ z, ⟪lerayProj P z, Q z⟫_ℝ ∂torusMeasure) =
      ∫ z, ⟪Q z, lerayProj P z⟫_ℝ ∂torusMeasure := by
    congr 1
    ext z
    exact real_inner_comm _ _
  rw [hcommQ, ← h1, h2]

/-- Non-degeneracy of the $L^2(\mathbb{T}^2)$ inner product restricted to smooth divergence-free
vector fields: if $\bm{P}$ is smooth, divergence-free, and orthogonal to every smooth
divergence-free field $\bm{w}$, then $\bm{P} = 0$ identically. -/
theorem eq_zero_of_divFree_integral_inner_eq_zero {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P)
    (hdiv : ∀ z, torusDiv P z = 0)
    (horth : ∀ w, IsSmoothTorusVec w → (∀ z, torusDiv w z = 0) →
      ∫ z, ⟪P z, w z⟫_ℝ ∂torusMeasure = 0)
    (z : Torus2) :
    P z = 0 := by
  have hself : ∫ y, ⟪P y, P y⟫_ℝ ∂torusMeasure = 0 := horth P hP hdiv
  have hnonneg : 0 ≤ᵐ[torusMeasure] fun y ↦ ⟪P y, P y⟫_ℝ :=
    Eventually.of_forall fun y ↦ real_inner_self_nonneg
  have hae : (fun y ↦ ⟪P y, P y⟫_ℝ) =ᵐ[torusMeasure] (0 : Torus2 → ℝ) :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (hP.inner_fun hP).integrable).mp hself
  have heq : (fun y ↦ ⟪P y, P y⟫_ℝ) = (0 : Torus2 → ℝ) :=
    ((hP.inner_fun hP).continuous.ae_eq_iff_eq torusMeasure continuous_const).mp hae
  exact inner_self_eq_zero.mp (congr_fun heq z)

end Papers.arxiv_2506_21415
