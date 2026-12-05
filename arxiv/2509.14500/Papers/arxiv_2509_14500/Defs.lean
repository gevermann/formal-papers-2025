module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Single-Element Plane-Wave Trefftz Carriers and Boundary Matrices

Core definitions and foundational properties for the discontinuous Galerkin plane-wave Trefftz
method on a single planar element, corresponding to Sections 1, 2, and 3 of Joseph Coyle and
Nilima Nigam, *"The whys and hows of conditioning of DG plane wave Trefftz methods: a single
element"*, `arXiv:2509.14500v1`.

## Main declarations

- **Plane-wave Trefftz basis and trigonometric structure**: `planeWave`, `planeWaveComb`,
  `planeWaveSpace`, `dirAngle`, `evenDir`, `polarVec`, `aCoeff`, `bCoeff`, together with the
  homogeneous Helmholtz PDE identity (`laplacian_planeWave_add_sq_mul`), linear independence on
  domains with nonempty interior (`linearIndependent_planeWave`, `finrank_planeWaveSpace`), and
  trigonometric difference/periodicity identities.
- **Piecewise-smooth element boundaries and single-element matrices**: `BoundaryArc`,
  `curveSpeed`, `curveOutwardNormal`, `normalDeriv`, `boundaryLineIntegral`, `massMatrix`,
  `crossMatrix`, `stiffnessMatrix`, `systemMatrix`, disk specializations `diskBoundary`,
  `diskMassMatrix`, `diskCrossMatrix`, `diskStiffnessMatrix`, `diskSystemMatrix`,
  `diskMassGenFun`, `diskCrossGenFun`, `diskStiffnessGenFun`, and `IsCirculantMatrix`.

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Section 1:
  `planeWave`, `planeWaveComb`, `planeWaveSpace`, `laplacian_planeWave_add_sq_mul`,
  `linearIndependent_planeWave`, `finrank_planeWaveSpace`, `massMatrix`, `crossMatrix`,
  `stiffnessMatrix`, `systemMatrix`, `isHermitian_massMatrix`, `isHermitian_stiffnessMatrix`,
  `isHermitian_systemMatrix`.
- `CoyleNigamArxiv_2025.tex`, Section 2: `dirAngle`, `evenDir`, `polarVec`,
  `aCoeff`, `bCoeff`, `polarVec_inner_evenDir_sub`, `normalDeriv_planeWave`, `IsCirculantMatrix`.
- `CoyleNigamArxiv_2025.tex`, Section 3: `diskBoundary`, `diskMassMatrix`, `diskCrossMatrix`,
  `diskStiffnessMatrix`, `diskSystemMatrix`, `diskMassGenFun`, `diskCrossGenFun`,
  `diskStiffnessGenFun`.

## Formalization Notes

- In `CoyleNigamArxiv_2025.tex` (`\label{eq:grad}`, lines 259–260), the normal derivative of
  $\varphi_m(\mathbf{x}) = e^{i \kappa \mathbf{d}_m \cdot (\mathbf{x} - \mathbf{x}_K)}$ along a
  unit vector $\mathbf{n} = (\cos t, \sin t)$ on $|\mathbf{x}| = h$ is written with an extraneous
  factor of $|\mathbf{x}| = h$ as $i \kappa h \varphi_m \cos(\theta_m - t)$. The true Euclidean
  directional derivative proved in `normalDeriv_planeWave` and `normalDeriv_planeWave_evenDir` is
  $i \kappa \varphi_m(\mathbf{x}) (\mathbf{d}_m \cdot \mathbf{n}) =
  i \kappa \varphi_m(\mathbf{x}) \cos(\theta_m - t)$.
- Downstream generating functions `diskCrossGenFun` and `diskStiffnessGenFun` reflect the true
  boundary integrals ($-\kappa h$ and $\kappa^2 h$ scalings rather than $+\kappa h^2$ and
  $\kappa^2 h^3$).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex InnerProductSpace Laplacian MeasureTheory
open scoped BigOperators ComplexConjugate Matrix RealInnerProductSpace

/-! ### 1. Plane-Wave Trefftz Functions and Evenly Spaced Directions -/

/-- Plane-wave Trefftz basis function $\varphi(\mathbf{x}) = e^{i \kappa \mathbf{d} \cdot
(\mathbf{x} - \mathbf{x}_K)}$ on $\mathbb{R}^n$ with wave number `κ`, element center `xK`, and
propagation direction `d`. -/
def planeWave {ι : Type*} [Fintype ι] (κ : ℝ) (xK d x : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (Complex.I * (κ : ℂ) * ((⟪d, x - xK⟫_ℝ : ℝ) : ℂ))

theorem planeWave_def {ι : Type*} [Fintype ι] (κ : ℝ) (xK d x : EuclideanSpace ℝ ι) :
    planeWave κ xK d x = Complex.exp (Complex.I * (κ : ℂ) * ((⟪d, x - xK⟫_ℝ : ℝ) : ℂ)) := by rfl

@[simp]
theorem planeWave_center {ι : Type*} [Fintype ι] (κ : ℝ) (xK d : EuclideanSpace ℝ ι) :
    planeWave κ xK d xK = 1 := by
  simp [planeWave]

theorem planeWave_ne_zero {ι : Type*} [Fintype ι] (κ : ℝ) (xK d x : EuclideanSpace ℝ ι) :
    planeWave κ xK d x ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem norm_planeWave {ι : Type*} [Fintype ι] (κ : ℝ) (xK d x : EuclideanSpace ℝ ι) :
    ‖planeWave κ xK d x‖ = 1 := by
  have h : Complex.I * (κ : ℂ) * ((⟪d, x - xK⟫_ℝ : ℝ) : ℂ) =
      ((κ * ⟪d, x - xK⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [planeWave, h]
  exact Complex.norm_exp_ofReal_mul_I _

theorem star_planeWave {ι : Type*} [Fintype ι] (κ : ℝ) (xK d x : EuclideanSpace ℝ ι) :
    star (planeWave κ xK d x) =
      Complex.exp (-Complex.I * (κ : ℂ) * ((⟪d, x - xK⟫_ℝ : ℝ) : ℂ)) := by
  rw [planeWave, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp

theorem planeWave_mul_star {ι : Type*} [Fintype ι] (κ : ℝ) (xK d₁ d₂ x : EuclideanSpace ℝ ι) :
    planeWave κ xK d₁ x * star (planeWave κ xK d₂ x) =
      Complex.exp (Complex.I * (κ : ℂ) * ((⟪d₁ - d₂, x - xK⟫_ℝ : ℝ) : ℂ)) := by
  rw [planeWave, star_planeWave, ← Complex.exp_add, inner_sub_left]
  congr 1
  push_cast
  ring

theorem planeWave_mul_star_self {ι : Type*} [Fintype ι] (κ : ℝ) (xK d x : EuclideanSpace ℝ ι) :
    planeWave κ xK d x * star (planeWave κ xK d x) = 1 := by
  rw [planeWave_mul_star, sub_self, inner_zero_left]
  simp

@[simp]
theorem planeWave_mul_conj_self {ι : Type*} [Fintype ι] (κ : ℝ) (xK d x : EuclideanSpace ℝ ι) :
    planeWave κ xK d x * conj (planeWave κ xK d x) = 1 := by
  simpa [RCLike.star_def] using planeWave_mul_star_self κ xK d x

/-- Finite linear combination $u_p(\mathbf{x}) = \sum_{\ell=0}^{p-1} \alpha_\ell
\varphi_\ell(\mathbf{x})$ of `p` plane waves. -/
def planeWaveComb {ι : Type*} [Fintype ι] {p : ℕ} (κ : ℝ) (xK : EuclideanSpace ℝ ι)
    (d : Fin p → EuclideanSpace ℝ ι) (α : Fin p → ℂ) (x : EuclideanSpace ℝ ι) : ℂ :=
  ∑ ℓ : Fin p, α ℓ * planeWave κ xK (d ℓ) x

theorem planeWaveComb_def {ι : Type*} [Fintype ι] {p : ℕ} (κ : ℝ) (xK : EuclideanSpace ℝ ι)
    (d : Fin p → EuclideanSpace ℝ ι) (α : Fin p → ℂ) (x : EuclideanSpace ℝ ι) :
    planeWaveComb κ xK d α x = ∑ ℓ : Fin p, α ℓ * planeWave κ xK (d ℓ) x := by rfl

/-- Local plane-wave Trefftz space $V_p(K)$ of restrictions of plane-wave combinations to an
element $K \subseteq \mathbb{R}^n$. -/
def planeWaveSpace {ι : Type*} [Fintype ι] {p : ℕ} (κ : ℝ) (xK : EuclideanSpace ℝ ι)
    (d : Fin p → EuclideanSpace ℝ ι) (K : Set (EuclideanSpace ℝ ι)) : Submodule ℂ (K → ℂ) :=
  Submodule.span ℂ (Set.range fun ℓ : Fin p ↦ K.domRestrict (planeWave κ xK (d ℓ)))

theorem planeWaveSpace_def {ι : Type*} [Fintype ι] {p : ℕ} (κ : ℝ) (xK : EuclideanSpace ℝ ι)
    (d : Fin p → EuclideanSpace ℝ ι) (K : Set (EuclideanSpace ℝ ι)) :
    planeWaveSpace κ xK d K =
      Submodule.span ℂ (Set.range fun ℓ : Fin p ↦ K.domRestrict (planeWave κ xK (d ℓ))) := by rfl

/-- Evenly spaced angle $\theta_m = \frac{2\pi}{p} m$ for $p$ plane-wave directions. -/
def dirAngle (p : ℕ) (m : ℤ) : ℝ :=
  2 * Real.pi * (m : ℝ) / (p : ℝ)

theorem dirAngle_def (p : ℕ) (m : ℤ) :
    dirAngle p m = 2 * Real.pi * (m : ℝ) / (p : ℝ) := by rfl

@[simp]
theorem dirAngle_zero (p : ℕ) : dirAngle p 0 = 0 := by
  simp [dirAngle]

theorem dirAngle_neg (p : ℕ) (m : ℤ) : dirAngle p (-m) = -dirAngle p m := by
  simp [dirAngle]
  ring

theorem dirAngle_sub (p : ℕ) (m ℓ : ℤ) :
    dirAngle p (m - ℓ) = dirAngle p m - dirAngle p ℓ := by
  simp [dirAngle]
  ring

theorem dirAngle_add (p : ℕ) (m ℓ : ℤ) :
    dirAngle p (m + ℓ) = dirAngle p m + dirAngle p ℓ := by
  simp [dirAngle]
  ring

/-- Point $(r \cos t, r \sin t) \in \mathbb{R}^2$ in polar coordinates. -/
def polarVec (r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]

theorem polarVec_def (r t : ℝ) :
    polarVec r t = WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t] := by rfl

@[simp]
theorem polarVec_ofLp_zero (r t : ℝ) : (polarVec r t).ofLp 0 = r * Real.cos t := by rfl

@[simp]
theorem polarVec_ofLp_one (r t : ℝ) : (polarVec r t).ofLp 1 = r * Real.sin t := by rfl

@[simp]
theorem norm_polarVec (r t : ℝ) : ‖polarVec r t‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  have h : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
    calc (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2
        = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h, Real.sqrt_sq_eq_abs]

/-- Evenly spaced unit propagation direction $\mathbf{d}_m = (\cos \theta_m, \sin \theta_m)$. -/
def evenDir (p : ℕ) (m : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  polarVec 1 (dirAngle p m)

theorem evenDir_def (p : ℕ) (m : ℤ) : evenDir p m = polarVec 1 (dirAngle p m) := by rfl

@[simp]
theorem norm_evenDir (p : ℕ) (m : ℤ) : ‖evenDir p m‖ = 1 := by
  simp [evenDir]

/-- Auxiliary sine factor $a(n) = 2 \sin(\theta_n / 2) = 2 \sin(\pi n / p)$. -/
def aCoeff (p : ℕ) (n : ℤ) : ℝ :=
  2 * Real.sin (dirAngle p n / 2)

theorem aCoeff_def (p : ℕ) (n : ℤ) : aCoeff p n = 2 * Real.sin (dirAngle p n / 2) := by rfl

/-- Auxiliary phase-shifted sine factor $b(n, t) = \sin(t - \theta_n / 2)$. -/
def bCoeff (p : ℕ) (n : ℤ) (t : ℝ) : ℝ :=
  Real.sin (t - dirAngle p n / 2)

theorem bCoeff_def (p : ℕ) (n : ℤ) (t : ℝ) :
    bCoeff p n t = Real.sin (t - dirAngle p n / 2) := by rfl

@[simp]
theorem aCoeff_zero (p : ℕ) : aCoeff p 0 = 0 := by
  simp [aCoeff]

theorem aCoeff_neg (p : ℕ) (n : ℤ) : aCoeff p (-n) = -aCoeff p n := by
  simp [aCoeff, dirAngle_neg, neg_div, Real.sin_neg]

/-- Antisymmetry $a(m - \ell) = -a(\ell - m)$. -/
theorem aCoeff_sub_swap (p : ℕ) (m ℓ : ℤ) : aCoeff p (m - ℓ) = -aCoeff p (ℓ - m) := by
  have h : m - ℓ = -(ℓ - m) := by omega
  rw [h, aCoeff_neg]

/-- Half-period sign flip $a(n + p) = -a(n)$. -/
theorem aCoeff_add_period {p : ℕ} (hp : p ≠ 0) (n : ℤ) : aCoeff p (n + p) = -aCoeff p n := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : dirAngle p (n + p) / 2 = dirAngle p n / 2 + Real.pi := by
    simp only [dirAngle, Int.cast_add, Int.cast_natCast]
    field_simp [hpR]
  rw [aCoeff, h, Real.sin_add_pi, aCoeff]
  ring

/-- Half-period sign flip $a(n - p) = -a(n)$. -/
theorem aCoeff_sub_period {p : ℕ} (hp : p ≠ 0) (n : ℤ) : aCoeff p (n - p) = -aCoeff p n := by
  have h := aCoeff_add_period hp (n - p)
  have h1 : n - (p : ℤ) + p = n := sub_add_cancel n p
  rw [h1] at h
  linarith

/-- Half-period sign flip $b(n + p, t) = -b(n, t)$. -/
theorem bCoeff_add_period {p : ℕ} (hp : p ≠ 0) (n : ℤ) (t : ℝ) :
    bCoeff p (n + p) t = -bCoeff p n t := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : t - dirAngle p (n + p) / 2 = (t - dirAngle p n / 2) - Real.pi := by
    simp only [dirAngle, Int.cast_add, Int.cast_natCast]
    field_simp [hpR]
    ring
  rw [bCoeff, h, Real.sin_sub_pi, bCoeff]

/-- Half-period sign flip $b(n - p, t) = -b(n, t)$. -/
theorem bCoeff_sub_period {p : ℕ} (hp : p ≠ 0) (n : ℤ) (t : ℝ) :
    bCoeff p (n - p) t = -bCoeff p n t := by
  have h := bCoeff_add_period hp (n - p) t
  have h1 : n - (p : ℤ) + p = n := sub_add_cancel n p
  rw [h1] at h
  linarith

theorem polarVec_inner (r₁ t₁ r₂ t₂ : ℝ) :
    ⟪polarVec r₁ t₁, polarVec r₂ t₂⟫_ℝ = r₁ * r₂ * Real.cos (t₁ - t₂) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, dotProduct, Pi.star_apply, polarVec_ofLp_zero, polarVec_ofLp_one,
    star_trivial, Real.cos_sub]
  ring

/-- Inner-product factorization $\mathbf{x}(t) \cdot (\mathbf{d}_m - \mathbf{d}_\ell) =
r \, a(m - \ell) \, b(m + \ell, t)$. -/
theorem polarVec_inner_evenDir_sub (p : ℕ) (r t : ℝ) (m ℓ : ℤ) :
    ⟪polarVec r t, evenDir p m - evenDir p ℓ⟫_ℝ =
      r * aCoeff p (m - ℓ) * bCoeff p (m + ℓ) t := by
  rw [inner_sub_right, evenDir, evenDir, polarVec_inner, polarVec_inner]
  have hsub : r * 1 * Real.cos (t - dirAngle p m) - r * 1 * Real.cos (t - dirAngle p ℓ) =
      r * (Real.cos (t - dirAngle p m) - Real.cos (t - dirAngle p ℓ)) := by ring
  rw [hsub, Real.cos_sub_cos, aCoeff, bCoeff]
  have h1 : (t - dirAngle p m + (t - dirAngle p ℓ)) / 2 = t - dirAngle p (m + ℓ) / 2 := by
    rw [dirAngle_add]
    ring
  have h2 : (t - dirAngle p m - (t - dirAngle p ℓ)) / 2 = -(dirAngle p (m - ℓ) / 2) := by
    rw [dirAngle_sub]
    ring
  rw [h1, h2, Real.sin_neg]
  ring

/-! ### 2. Calculus, Normal Derivative, Helmholtz PDE, and PWB Linear Independence -/

/-- Real directional derivative $\nabla u(\mathbf{x}) \cdot \mathbf{n}$ of a complex-valued
function $u : \mathbb{R}^n \to \mathbb{C}$ at `x` along `n`. -/
def normalDeriv {ι : Type*} (u : EuclideanSpace ℝ ι → ℂ)
    (x n : EuclideanSpace ℝ ι) : ℂ :=
  fderiv ℝ u x n

theorem normalDeriv_def {ι : Type*} (u : EuclideanSpace ℝ ι → ℂ)
    (x n : EuclideanSpace ℝ ι) : normalDeriv u x n = fderiv ℝ u x n := by rfl

theorem hasFDerivAt_planeWave {ι : Type*} [Fintype ι] (κ : ℝ) (xK d x : EuclideanSpace ℝ ι) :
    HasFDerivAt (planeWave κ xK d)
      (((Complex.I * (κ : ℂ) * planeWave κ xK d x) • Complex.ofRealCLM).comp
        (innerSL ℝ d)) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - xK)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x :=
    (hasFDerivAt_id x).sub_const xK
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪d, y - xK⟫_ℝ) (innerSL ℝ d) x :=
    (((innerSL ℝ d).hasFDerivAt (x := x - xK)).comp x hsub).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hofR : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦
      Complex.I * (κ : ℂ) * ((⟪d, y - xK⟫_ℝ : ℝ) : ℂ))
      (((Complex.I * (κ : ℂ)) • Complex.ofRealCLM).comp (innerSL ℝ d)) x := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt (x := ⟪d, x - xK⟫_ℝ)).comp x hlin
    simpa [Function.comp_def, ContinuousLinearMap.smul_comp] using
      h1.const_mul (Complex.I * (κ : ℂ))
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.id ℂ ℂ).smulRight
        (Complex.exp (Complex.I * (κ : ℂ) * ((⟪d, x - xK⟫_ℝ : ℝ) : ℂ))) |>.restrictScalars ℝ)
      (Complex.I * (κ : ℂ) * ((⟪d, x - xK⟫_ℝ : ℝ) : ℂ)) :=
    (Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ
  exact (hexp.comp x hofR).congr_fderiv (by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, planeWave]
    ring)

theorem contDiff_planeWave {ι : Type*} [Fintype ι] (κ : ℝ) (xK d : EuclideanSpace ℝ ι)
    {k : WithTop ℕ∞} : ContDiff ℝ k (planeWave κ xK d) := by
  have h : planeWave κ xK d = fun x ↦
      Complex.exp (Complex.I * (κ : ℂ) * Complex.ofRealCLM (innerSL ℝ d (x - xK))) := by
    ext x
    simp [planeWave]
  rw [h]
  fun_prop

/-- Directional derivative $\nabla \varphi(\mathbf{x}) \cdot \mathbf{n} =
i \kappa \varphi(\mathbf{x}) (\mathbf{d} \cdot \mathbf{n})$ (repaired `\label{eq:grad}`). -/
@[simp]
theorem normalDeriv_planeWave {ι : Type*} [Fintype ι] (κ : ℝ)
    (xK d x n : EuclideanSpace ℝ ι) :
    normalDeriv (planeWave κ xK d) x n =
      Complex.I * (κ : ℂ) * planeWave κ xK d x * ((⟪d, n⟫_ℝ : ℝ) : ℂ) := by
  rw [normalDeriv, (hasFDerivAt_planeWave κ xK d x).fderiv]
  simp [mul_assoc]

theorem normalDeriv_planeWave_evenDir (p : ℕ) (κ : ℝ) (xK x : EuclideanSpace ℝ (Fin 2))
    (m : ℤ) (t : ℝ) :
    normalDeriv (planeWave κ xK (evenDir p m)) x (polarVec 1 t) =
      Complex.I * (κ : ℂ) * planeWave κ xK (evenDir p m) x *
        (Real.cos (dirAngle p m - t) : ℂ) := by
  rw [normalDeriv_planeWave, evenDir, polarVec_inner, one_mul, one_mul]

/-- Every unit-direction plane wave satisfies the homogeneous Helmholtz equation
$\Delta \varphi + \kappa^2 \varphi = 0$. -/
theorem laplacian_planeWave_add_sq_mul {ι : Type*} [Fintype ι] (κ : ℝ)
    (xK d : EuclideanSpace ℝ ι) (hd : ‖d‖ = 1) (x : EuclideanSpace ℝ ι) :
    Δ (planeWave κ xK d) x + (κ : ℂ) ^ 2 * planeWave κ xK d x = 0 := by
  let b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := EuclideanSpace.basisFun ι ℝ
  have hfd : ∀ y : EuclideanSpace ℝ ι, fderiv ℝ (planeWave κ xK d) y =
      ((Complex.I * (κ : ℂ) * planeWave κ xK d y) • Complex.ofRealCLM).comp (innerSL ℝ d) :=
    fun y ↦ (hasFDerivAt_planeWave κ xK d y).fderiv
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (planeWave κ xK d)) x := by
    rw [funext hfd]
    have hsmul : DifferentiableAt ℝ
        (fun y ↦ (Complex.I * (κ : ℂ) * planeWave κ xK d y) •
          (Complex.ofRealCLM.comp (innerSL ℝ d))) x :=
      ((contDiff_planeWave κ xK d (k := 2)).differentiable (by decide) x |>.const_mul
        (Complex.I * (κ : ℂ))).smul_const (Complex.ofRealCLM.comp (innerSL ℝ d))
    simpa [ContinuousLinearMap.smul_comp] using hsmul
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff_fd]
  have hsecond : ∀ i : ι,
      fderiv ℝ (fun y ↦ fderiv ℝ (planeWave κ xK d) y (b i)) x (b i) =
        -(κ : ℂ) ^ 2 * planeWave κ xK d x * ((⟪d, b i⟫_ℝ : ℝ) ^ 2 : ℂ) := by
    intro i
    let v := b i
    have hfun : (fun y ↦ fderiv ℝ (planeWave κ xK d) y v) =
        fun y ↦ (Complex.I * (κ : ℂ) * ((⟪d, v⟫_ℝ : ℝ) : ℂ)) * planeWave κ xK d y := by
      ext y
      rw [hfd y]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      ring
    rw [hfun, (((hasFDerivAt_planeWave κ xK d x).const_mul
      (Complex.I * (κ : ℂ) * ((⟪d, v⟫_ℝ : ℝ) : ℂ)))).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((κ : ℂ) ^ 2 * planeWave κ xK d x * ((⟪d, v⟫_ℝ : ℝ) ^ 2)) * hI2
  simp_rw [hsecond, ← Finset.mul_sum]
  have hparseval : ∑ i : ι, ⟪d, b i⟫_ℝ ^ 2 = 1 := by
    have h := b.sum_sq_inner_right d
    have hcomm : ∀ i : ι, ⟪d, b i⟫_ℝ = ⟪b i, d⟫_ℝ := fun i ↦ real_inner_comm _ _
    simp_rw [hcomm]
    simpa [hd] using h
  have hparsevalC : (∑ i : ι, ((⟪d, b i⟫_ℝ : ℝ) ^ 2 : ℂ)) = 1 := by
    exact_mod_cast hparseval
  rw [hparsevalC, mul_one]
  ring

private lemma planeWave_sum_eq_zero_on_open {ι : Type*} [Fintype ι] {p : ℕ}
    {κ : ℝ} (hκ : κ ≠ 0) (xK : EuclideanSpace ℝ ι)
    {d : Fin p → EuclideanSpace ℝ ι} (hd : Function.Injective d)
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∀ (n : ℕ) (s : Finset (Fin p)), s.card = n → ∀ (α : Fin p → ℂ),
      (∀ x ∈ U, ∑ ℓ ∈ s, α ℓ * planeWave κ xK (d ℓ) x = 0) →
      ∀ ℓ ∈ s, α ℓ = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs _ _ ℓ hℓ
    rw [Finset.card_eq_zero.mp hs] at hℓ
    exact absurd hℓ (Finset.notMem_empty ℓ)
  | succ n ih =>
    intro s hs α hzero ℓ hℓ
    by_cases hcard1 : n = 0
    · subst hcard1
      obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hs
      obtain ⟨x₀, hx₀⟩ := hne
      have hx := hzero x₀ hx₀
      rw [Finset.sum_singleton] at hx
      rw [Finset.mem_singleton.mp hℓ]
      exact (mul_eq_zero.mp hx).resolve_right (planeWave_ne_zero κ xK (d m) x₀)
    · have hcard2 : 1 < s.card := by omega
      obtain ⟨m', hm's, hm'ne⟩ := Finset.exists_mem_ne hcard2 ℓ
      have hv_ne : d ℓ - d m' ≠ 0 := sub_ne_zero.mpr (hd.ne hm'ne.symm)
      let v := d ℓ - d m'
      have hfderiv_zero : ∀ x ∈ U,
          ∑ j ∈ s, α j * (Complex.I * (κ : ℂ) * ((⟪d j, v⟫_ℝ : ℝ) : ℂ)) *
            planeWave κ xK (d j) x = 0 := by
        intro x hxU
        have hhd := HasFDerivAt.fun_sum fun j (_ : j ∈ s) ↦
          (hasFDerivAt_planeWave κ xK (d j) x).const_mul (α j)
        have hev : (fun y ↦ ∑ j ∈ s, α j * planeWave κ xK (d j) y) =ᶠ[nhds x] fun _ ↦ (0 : ℂ) :=
          Filter.eventually_of_mem (hU.mem_nhds hxU) hzero
        have hzero_fd : HasFDerivAt (fun y ↦ ∑ j ∈ s, α j * planeWave κ xK (d j) y)
            (0 : EuclideanSpace ℝ ι →L[ℝ] ℂ) x :=
          (hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq hev
        have heq_clm := hhd.unique hzero_fd
        have happly := ContinuousLinearMap.ext_iff.mp heq_clm v
        simp only [sum_apply, zero_apply] at happly
        rw [← happly]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          Complex.ofRealCLM_apply, smul_eq_mul]
        ring
      have hreduced : ∀ x ∈ U, ∑ j ∈ s.erase m',
          (α j * (Complex.I * (κ : ℂ) * ((⟪d j - d m', v⟫_ℝ : ℝ) : ℂ))) *
            planeWave κ xK (d j) x = 0 := by
        intro x hxU
        have h1 := hfderiv_zero x hxU
        have h2 := congrArg ((Complex.I * (κ : ℂ) * ((⟪d m', v⟫_ℝ : ℝ) : ℂ)) * ·) (hzero x hxU)
        simp only [mul_zero, Finset.mul_sum] at h2
        have hdiff := sub_eq_zero.mpr (h1.trans h2.symm)
        rw [← Finset.sum_sub_distrib] at hdiff
        rw [← Finset.add_sum_erase _ _ hm's] at hdiff
        have hm'_term : α m' * (Complex.I * (κ : ℂ) * ((⟪d m', v⟫_ℝ : ℝ) : ℂ)) *
            planeWave κ xK (d m') x -
            Complex.I * (κ : ℂ) * ((⟪d m', v⟫_ℝ : ℝ) : ℂ) *
              (α m' * planeWave κ xK (d m') x) = 0 := by ring
        rw [hm'_term, zero_add] at hdiff
        rw [← hdiff]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sub_left]
        push_cast
        ring
      have hcard_erase : (s.erase m').card = n := by
        rw [Finset.card_erase_of_mem hm's, hs]
        rfl
      have hℓ_mem : ℓ ∈ s.erase m' := Finset.mem_erase.mpr ⟨hm'ne.symm, hℓ⟩
      have hcoeff_zero := ih (s.erase m') hcard_erase _ hreduced ℓ hℓ_mem
      have hinner_ne : ((⟪v, v⟫_ℝ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (inner_self_eq_zero.not.mpr hv_ne)
      have hfactor_ne : Complex.I * (κ : ℂ) * ((⟪v, v⟫_ℝ : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ)) hinner_ne
      exact (mul_eq_zero.mp hcoeff_zero).resolve_right hfactor_ne

/-- Plane-wave basis functions associated with distinct propagation directions and nonzero wave
number `κ ≠ 0` are $\mathbb{C}$-linearly independent on every domain $K \subseteq \mathbb{R}^n$
with nonempty interior (Section 1). -/
theorem linearIndependent_planeWave {ι : Type*} [Fintype ι] {p : ℕ}
    {κ : ℝ} (hκ : κ ≠ 0) (xK : EuclideanSpace ℝ ι)
    {d : Fin p → EuclideanSpace ℝ ι} (hd : Function.Injective d)
    {K : Set (EuclideanSpace ℝ ι)} (hK : (interior K).Nonempty) :
    LinearIndependent ℂ (fun ℓ : Fin p ↦ K.domRestrict (planeWave κ xK (d ℓ))) := by
  rw [Fintype.linearIndependent_iff]
  intro α hsum ℓ
  have hzero : ∀ x ∈ interior K, ∑ j : Fin p, α j * planeWave κ xK (d j) x = 0 := by
    intro x hx
    have hpt := congrFun hsum ⟨x, interior_subset hx⟩
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpt
  exact planeWave_sum_eq_zero_on_open hκ xK hd isOpen_interior hK p Finset.univ
    (Finset.card_fin p) α hzero ℓ (Finset.mem_univ ℓ)

/-- The local plane-wave Trefftz space $V_p(K)$ has dimension `p` whenever `κ ≠ 0`, the directions
are distinct, and `K` has nonempty interior. -/
theorem finrank_planeWaveSpace {ι : Type*} [Fintype ι] {p : ℕ}
    {κ : ℝ} (hκ : κ ≠ 0) (xK : EuclideanSpace ℝ ι)
    {d : Fin p → EuclideanSpace ℝ ι} (hd : Function.Injective d)
    {K : Set (EuclideanSpace ℝ ι)} (hK : (interior K).Nonempty) :
    Module.finrank ℂ (planeWaveSpace κ xK d K) = p := by
  rw [planeWaveSpace, finrank_span_eq_card (linearIndependent_planeWave hκ xK hd hK),
    Fintype.card_fin]

/-! ### 3. Element Boundaries and Single-Element Mass, Cross, Stiffness, and System Matrices -/

/-- A positively oriented $C^1$ arc segment of an element boundary $\partial K \subset
\mathbb{R}^2$. -/
structure BoundaryArc where
  /-- Left parameter endpoint. -/
  a : ℝ
  /-- Right parameter endpoint. -/
  b : ℝ
  /-- Strict parameter ordering `a < b`. -/
  hab : a < b
  /-- Parameterized planar curve $\gamma : \mathbb{R} \to \mathbb{R}^2$. -/
  curve : ℝ → EuclideanSpace ℝ (Fin 2)

/-- Parametric speed $|\gamma'(t)| = \sqrt{x_0'(t)^2 + x_1'(t)^2}$ along a planar curve. -/
def curveSpeed (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.sqrt ((deriv (fun s ↦ (γ s).ofLp 0) t) ^ 2 + (deriv (fun s ↦ (γ s).ofLp 1) t) ^ 2)

theorem curveSpeed_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    curveSpeed γ t =
      Real.sqrt ((deriv (fun s ↦ (γ s).ofLp 0) t) ^ 2 + (deriv (fun s ↦ (γ s).ofLp 1) t) ^ 2) :=
  by rfl

/-- Unit outward normal $(x_1'(t), -x_0'(t)) / |\gamma'(t)|$ to a positively (counterclockwise)
oriented planar boundary curve. -/
def curveOutwardNormal (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (curveSpeed γ t)⁻¹ •
    WithLp.toLp 2 ![deriv (fun s ↦ (γ s).ofLp 1) t, -deriv (fun s ↦ (γ s).ofLp 0) t]

theorem curveOutwardNormal_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    curveOutwardNormal γ t =
      (curveSpeed γ t)⁻¹ •
        WithLp.toLp 2 ![deriv (fun s ↦ (γ s).ofLp 1) t, -deriv (fun s ↦ (γ s).ofLp 0) t] :=
  by rfl

/-- Piecewise line integral $\int_{\partial K} F(\mathbf{x}, \mathbf{n}) \, ds$ over a finite list
of boundary arcs. -/
def boundaryLineIntegral (Γ : List BoundaryArc)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  (Γ.map fun seg ↦ ∫ t in seg.a..seg.b,
    F (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ)).sum

theorem boundaryLineIntegral_def (Γ : List BoundaryArc)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    boundaryLineIntegral Γ F =
      (Γ.map fun seg ↦ ∫ t in seg.a..seg.b,
        F (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ)).sum :=
  by rfl

@[simp]
theorem boundaryLineIntegral_singleton (seg : BoundaryArc)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    boundaryLineIntegral [seg] F =
      ∫ t in seg.a..seg.b,
        F (seg.curve t) (curveOutwardNormal seg.curve t) * (curveSpeed seg.curve t : ℂ) := by
  simp [boundaryLineIntegral]

/-- Single-element boundary mass matrix $[\mathtt{M}]_{m,\ell} =
\int_{\partial K} \varphi_m \overline{\varphi_\ell} \, ds$. -/
def massMatrix {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun m ℓ ↦
    boundaryLineIntegral Γ (fun x _ ↦ planeWave κ xK (d m) x * star (planeWave κ xK (d ℓ) x))

theorem massMatrix_def {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) :
    massMatrix Γ κ xK d = Matrix.of fun m ℓ ↦
      boundaryLineIntegral Γ (fun x _ ↦ planeWave κ xK (d m) x * star (planeWave κ xK (d ℓ) x)) :=
  by rfl

@[simp]
theorem massMatrix_apply {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) (m ℓ : Fin p) :
    massMatrix Γ κ xK d m ℓ =
      boundaryLineIntegral Γ (fun x _ ↦ planeWave κ xK (d m) x * star (planeWave κ xK (d ℓ) x)) :=
  by rfl

/-- Single-element boundary cross matrix $[\mathtt{S}]_{m,\ell} =
\int_{\partial K} (\nabla \varphi_m \cdot \mathbf{n}) \overline{\varphi_\ell} \, ds$. -/
def crossMatrix {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun m ℓ ↦
    boundaryLineIntegral Γ
      (fun x n ↦ normalDeriv (planeWave κ xK (d m)) x n * star (planeWave κ xK (d ℓ) x))

theorem crossMatrix_def {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) :
    crossMatrix Γ κ xK d = Matrix.of fun m ℓ ↦
      boundaryLineIntegral Γ
        (fun x n ↦ normalDeriv (planeWave κ xK (d m)) x n * star (planeWave κ xK (d ℓ) x)) :=
  by rfl

@[simp]
theorem crossMatrix_apply {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) (m ℓ : Fin p) :
    crossMatrix Γ κ xK d m ℓ =
      boundaryLineIntegral Γ
        (fun x n ↦ normalDeriv (planeWave κ xK (d m)) x n * star (planeWave κ xK (d ℓ) x)) :=
  by rfl

/-- Single-element boundary stiffness matrix $[\mathtt{D}]_{m,\ell} =
\int_{\partial K} (\nabla \varphi_m \cdot \mathbf{n})
\overline{(\nabla \varphi_\ell \cdot \mathbf{n})} \, ds$. -/
def stiffnessMatrix {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun m ℓ ↦
    boundaryLineIntegral Γ (fun x n ↦
      normalDeriv (planeWave κ xK (d m)) x n * star (normalDeriv (planeWave κ xK (d ℓ)) x n))

theorem stiffnessMatrix_def {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) :
    stiffnessMatrix Γ κ xK d = Matrix.of fun m ℓ ↦
      boundaryLineIntegral Γ (fun x n ↦
        normalDeriv (planeWave κ xK (d m)) x n * star (normalDeriv (planeWave κ xK (d ℓ)) x n)) :=
  by rfl

@[simp]
theorem stiffnessMatrix_apply {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) (m ℓ : Fin p) :
    stiffnessMatrix Γ κ xK d m ℓ =
      boundaryLineIntegral Γ (fun x n ↦
        normalDeriv (planeWave κ xK (d m)) x n * star (normalDeriv (planeWave κ xK (d ℓ)) x n)) :=
  by rfl

/-- Single-element Trefftz system matrix $\mathtt{SyS} = \kappa^2 \mathtt{M} +
i \kappa (\mathtt{S} - \mathtt{S}^*) + \mathtt{D}$. -/
def systemMatrix {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin p) (Fin p) ℂ :=
  ((κ : ℂ) ^ 2) • massMatrix Γ κ xK d +
    (Complex.I * (κ : ℂ)) • (crossMatrix Γ κ xK d - (crossMatrix Γ κ xK d)ᴴ) +
    stiffnessMatrix Γ κ xK d

theorem systemMatrix_def {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) :
    systemMatrix Γ κ xK d =
      ((κ : ℂ) ^ 2) • massMatrix Γ κ xK d +
        (Complex.I * (κ : ℂ)) • (crossMatrix Γ κ xK d - (crossMatrix Γ κ xK d)ᴴ) +
        stiffnessMatrix Γ κ xK d := by rfl

private lemma star_boundaryLineIntegral (Γ : List BoundaryArc)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) :
    star (boundaryLineIntegral Γ F) =
      boundaryLineIntegral Γ (fun x n ↦ star (F x n)) := by
  induction Γ with
  | nil => simp [boundaryLineIntegral]
  | cons seg rest ih =>
    simp only [boundaryLineIntegral, List.map_cons, List.sum_cons, star_add]
    rw [← boundaryLineIntegral_def, ih, boundaryLineIntegral_def]
    congr 1
    rw [RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp

/-- The boundary mass matrix $\mathtt{M}$ is Hermitian on every element boundary. -/
theorem isHermitian_massMatrix {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) :
    (massMatrix Γ κ xK d).IsHermitian := by
  ext m ℓ
  rw [Matrix.conjTranspose_apply, massMatrix_apply, massMatrix_apply, star_boundaryLineIntegral]
  congr 1
  ext x n
  simp [mul_comm]

/-- The boundary stiffness matrix $\mathtt{D}$ is Hermitian on every element boundary. -/
theorem isHermitian_stiffnessMatrix {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) :
    (stiffnessMatrix Γ κ xK d).IsHermitian := by
  ext m ℓ
  rw [Matrix.conjTranspose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
    star_boundaryLineIntegral]
  congr 1
  ext x n
  simp [mul_comm]

/-- The single-element system matrix $\mathtt{SyS}$ is Hermitian for every real wave number `κ`. -/
theorem isHermitian_systemMatrix {p : ℕ} (Γ : List BoundaryArc) (κ : ℝ)
    (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2)) :
    (systemMatrix Γ κ xK d).IsHermitian := by
  rw [systemMatrix]
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_)
    (isHermitian_stiffnessMatrix Γ κ xK d)
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul] using
      congrArg (((κ : ℂ) ^ 2) • ·) (isHermitian_massMatrix Γ κ xK d).eq
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext m ℓ
    simp
    ring

/-! ### 4. Disk Specializations and Circulant Spectral Operators -/

/-- Counterclockwise circular boundary of the origin-centered disk of radius `h`. -/
def diskBoundary (h : ℝ) : List BoundaryArc :=
  [⟨0, 2 * Real.pi, Real.two_pi_pos, fun t ↦ polarVec h t⟩]

theorem diskBoundary_def (h : ℝ) :
    diskBoundary h = [⟨0, 2 * Real.pi, Real.two_pi_pos, fun t ↦ polarVec h t⟩] := by rfl

/-- Family of `p` evenly spaced unit directions indexed by `Fin p`. -/
def evenDirFin (p : ℕ) : Fin p → EuclideanSpace ℝ (Fin 2) :=
  fun m ↦ evenDir p m.1

theorem evenDirFin_def (p : ℕ) : evenDirFin p = fun m : Fin p ↦ evenDir p m.1 := by rfl

@[simp]
theorem evenDirFin_apply (p : ℕ) (m : Fin p) : evenDirFin p m = evenDir p m.1 := by rfl

/-- Mass matrix $\mathtt{M}^{\mathrm{disk}}$ on the disk of radius `h` centered at the origin. -/
def diskMassMatrix (κ h : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  massMatrix (diskBoundary h) κ 0 (evenDirFin p)

theorem diskMassMatrix_def (κ h : ℝ) (p : ℕ) :
    diskMassMatrix κ h p = massMatrix (diskBoundary h) κ 0 (evenDirFin p) := by rfl

/-- Cross matrix $\mathtt{S}^{\mathrm{disk}}$ on the disk of radius `h` centered at the origin. -/
def diskCrossMatrix (κ h : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  crossMatrix (diskBoundary h) κ 0 (evenDirFin p)

theorem diskCrossMatrix_def (κ h : ℝ) (p : ℕ) :
    diskCrossMatrix κ h p = crossMatrix (diskBoundary h) κ 0 (evenDirFin p) := by rfl

/-- Stiffness matrix $\mathtt{D}^{\mathrm{disk}}$ on the disk of radius `h` centered at the
origin. -/
def diskStiffnessMatrix (κ h : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  stiffnessMatrix (diskBoundary h) κ 0 (evenDirFin p)

theorem diskStiffnessMatrix_def (κ h : ℝ) (p : ℕ) :
    diskStiffnessMatrix κ h p = stiffnessMatrix (diskBoundary h) κ 0 (evenDirFin p) := by rfl

/-- System matrix $\mathtt{SyS}^{\mathrm{disk}}$ on the disk of radius `h` centered at the
origin. -/
def diskSystemMatrix (κ h : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  systemMatrix (diskBoundary h) κ 0 (evenDirFin p)

theorem diskSystemMatrix_def (κ h : ℝ) (p : ℕ) :
    diskSystemMatrix κ h p = systemMatrix (diskBoundary h) κ 0 (evenDirFin p) := by rfl

/-- Generating function $F_{\mathtt{M}}^{\mathrm{disk}}(x) =
2\pi h J_0(2\kappa h \sin(x / 2))$ of $\mathtt{M}^{\mathrm{disk}}$. -/
def diskMassGenFun (κ h x : ℝ) : ℝ :=
  2 * Real.pi * h * Real.besselJ 0 (2 * κ * h * Real.sin (x / 2))

theorem diskMassGenFun_def (κ h x : ℝ) :
    diskMassGenFun κ h x = 2 * Real.pi * h * Real.besselJ 0 (2 * κ * h * Real.sin (x / 2)) :=
  by rfl

/-- Repaired generating function $F_{\mathtt{S}}^{\mathrm{disk}}(x) =
-2\pi \kappa h \sin(x / 2) J_1(2\kappa h \sin(x / 2))$ of $\mathtt{S}^{\mathrm{disk}}$. -/
def diskCrossGenFun (κ h x : ℝ) : ℝ :=
  -2 * Real.pi * κ * h * Real.sin (x / 2) * Real.besselJ 1 (2 * κ * h * Real.sin (x / 2))

theorem diskCrossGenFun_def (κ h x : ℝ) :
    diskCrossGenFun κ h x =
      -2 * Real.pi * κ * h * Real.sin (x / 2) * Real.besselJ 1 (2 * κ * h * Real.sin (x / 2)) :=
  by rfl

/-- Repaired generating function $F_{\mathtt{D}}^{\mathrm{disk}}(x) =
\pi \kappa^2 h [\cos(x) J_0(2\kappa h \sin(x / 2)) + J_2(2\kappa h \sin(x / 2))]$ of
$\mathtt{D}^{\mathrm{disk}}$. -/
def diskStiffnessGenFun (κ h x : ℝ) : ℝ :=
  Real.pi * κ ^ 2 * h *
    (Real.cos x * Real.besselJ 0 (2 * κ * h * Real.sin (x / 2)) +
      Real.besselJ 2 (2 * κ * h * Real.sin (x / 2)))

theorem diskStiffnessGenFun_def (κ h x : ℝ) :
    diskStiffnessGenFun κ h x =
      Real.pi * κ ^ 2 * h *
        (Real.cos x * Real.besselJ 0 (2 * κ * h * Real.sin (x / 2)) +
          Real.besselJ 2 (2 * κ * h * Real.sin (x / 2))) := by rfl

/-- A square matrix `C : Matrix (Fin p) (Fin p) R` is (row-)circulant if `C = Matrix.rowCirculant c`
for some first-row vector `c : Fin p → R`. -/
def IsCirculantMatrix {p : ℕ} {R : Type*} (C : Matrix (Fin p) (Fin p) R) : Prop :=
  ∃ c : Fin p → R, C = Matrix.rowCirculant c

@[simp]
theorem isCirculantMatrix_iff {p : ℕ} {R : Type*} (C : Matrix (Fin p) (Fin p) R) :
    IsCirculantMatrix C ↔ ∃ c : Fin p → R, C = Matrix.rowCirculant c := Iff.rfl

end Papers.arxiv_2509_14500
