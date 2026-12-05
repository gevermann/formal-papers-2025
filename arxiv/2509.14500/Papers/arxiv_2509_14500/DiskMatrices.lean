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

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2509_14500.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Closed-Form Entries, Circulant Symmetry, and Positive Definiteness of Disk Trefftz Matrices

Closed-form Bessel integral formulas, row-circulant generating-function identities, real symmetric
structure, and strict positive definiteness for single-element plane-wave Trefftz matrices on an
origin-centered disk of radius `h > 0` (Sections 3 and 5 of `arXiv:2509.14500v1`).

## Main declarations

- **Circular boundary geometry**: `curveSpeed_polarVec`, `curveOutwardNormal_polarVec`.
- **Closed-form Bessel entries**: `diskMassMatrix_apply`, `diskCrossMatrix_apply`,
  `diskStiffnessMatrix_apply`.
- **Row-circulant generating functions and real symmetry**: `diskMassMatrix_eq_rowCirculant`,
  `diskCrossMatrix_eq_rowCirculant`, `diskStiffnessMatrix_eq_rowCirculant`,
  `diskMassMatrix_im_eq_zero`, `diskCrossMatrix_im_eq_zero`, `diskStiffnessMatrix_im_eq_zero`,
  `isCirculantMatrix_diskMassMatrix`, `isCirculantMatrix_diskCrossMatrix`,
  `isCirculantMatrix_diskStiffnessMatrix`, `isSymm_diskMassMatrix`, `isSymm_diskCrossMatrix`,
  `isSymm_diskStiffnessMatrix`, `isHermitian_diskCrossMatrix`,
  `disk_matrices_real_circulant_isSymm`, `diskSystemMatrix_eq_add`, `diskSystemMatrix_im_eq_zero`,
  `isCirculantMatrix_diskSystemMatrix`, `isSymm_diskSystemMatrix`.
- **Definiteness**: `posSemidef_diskStiffnessMatrix`, `posDef_diskMassMatrix`,
  `posDef_diskSystemMatrix`.

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Section 3, Theorem 3.1:
  `diskMassMatrix_apply`, `diskCrossMatrix_apply`, `diskStiffnessMatrix_apply`.
- `CoyleNigamArxiv_2025.tex`, Section 3, Theorem 3.2 and generating-function
  forms: `diskMassMatrix_eq_rowCirculant`, `diskCrossMatrix_eq_rowCirculant`,
  `diskStiffnessMatrix_eq_rowCirculant`, `disk_matrices_real_circulant_isSymm`,
  `diskSystemMatrix_eq_add`.
- `CoyleNigamArxiv_2025.tex`, Section 5: `posDef_diskMassMatrix`, `posDef_diskSystemMatrix`.

## Formalization Notes

- In `CoyleNigamArxiv_2025.tex` (`\label{eq:Sdiskentry}`, lines 408–409, 428–432),
  $[\mathtt{S}^{\mathrm{disk}}]_{m,\ell}$ is written $+\pi \kappa h^2 a(m - \ell) J_1(\dots)$ due
  to the extraneous $h$ in `\label{eq:grad}` and the odd-$q$ sign in `\label{eq:integralconvertp}`.
  The true boundary integral proved in `diskCrossMatrix_apply` is
  $-\pi \kappa h \, a(m - \ell) J_1(\kappa h a(m - \ell))$.
- In `CoyleNigamArxiv_2025.tex` (`\label{eq:Ddiskentry}`, lines 413–415, 435–450),
  $[\mathtt{D}^{\mathrm{disk}}]_{m,\ell}$ is written with factor $\pi \kappa^2 h^3$ from squaring
  the extraneous $h$ in `\label{eq:grad}`; the true factor proved in `diskStiffnessMatrix_apply` is
  $\pi \kappa^2 h$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex InnerProductSpace MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder Matrix RealInnerProductSpace

/-! ### 1. Boundary Geometry of the Disk -/

private lemma deriv_polarVec_zero (h t : ℝ) :
    deriv (fun s ↦ (polarVec h s).ofLp 0) t = -(h * Real.sin t) := by
  rw [funext (polarVec_ofLp_zero h), ((Real.hasDerivAt_cos t).const_mul h).deriv]; ring

private lemma deriv_polarVec_one (h t : ℝ) :
    deriv (fun s ↦ (polarVec h s).ofLp 1) t = h * Real.cos t := by
  rw [funext (polarVec_ofLp_one h), ((Real.hasDerivAt_sin t).const_mul h).deriv]

/-- The parametric speed along `s ↦ polarVec h s` for `h > 0` equals `h`. -/
theorem curveSpeed_polarVec {h : ℝ} (hh : 0 < h) (t : ℝ) :
    curveSpeed (fun s ↦ polarVec h s) t = h := by
  rw [curveSpeed_def, deriv_polarVec_zero, deriv_polarVec_one,
    show (-(h * Real.sin t)) ^ 2 + (h * Real.cos t) ^ 2 = h ^ 2 by
      linear_combination h ^ 2 * Real.sin_sq_add_cos_sq t,
    Real.sqrt_sq hh.le]

/-- The outward unit normal along `s ↦ polarVec h s` for `h > 0` is `polarVec 1 t`. -/
theorem curveOutwardNormal_polarVec {h : ℝ} (hh : 0 < h) (t : ℝ) :
    curveOutwardNormal (fun s ↦ polarVec h s) t = polarVec 1 t := by
  rw [curveOutwardNormal_def, curveSpeed_polarVec hh t, deriv_polarVec_zero, deriv_polarVec_one,
    polarVec_def]
  ext i; fin_cases i <;> simp [hh.ne']

/-! ### 2. Shifted Jacobi–Anger Integrals and Closed-Form Disk Matrix Entries -/

private lemma integral_exp_sin_sub_phase (n : ℤ) (A β : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((A : ℂ) * Real.sin (t - β) - (n : ℂ) * (t - β)))) =
      2 * (Real.pi : ℂ) * (Real.besselJ n A : ℂ) := by
  let g : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * ((A : ℂ) * Real.sin θ - (n : ℂ) * θ))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp only [g, Real.sin_add_two_pi]
    have hexp : Complex.I * ((A : ℂ) * Real.sin θ - (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * ((A : ℂ) * Real.sin θ - (n : ℂ) * θ) +
          ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcomp : (∫ t in (0 : ℝ)..(2 * Real.pi), g (t - β)) = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    rw [intervalIntegral.integral_comp_sub_right g β,
      show 2 * Real.pi - β = (0 - β) + 2 * Real.pi by ring,
      hg_per.intervalIntegral_add_eq (0 - β) (-Real.pi),
      show (-Real.pi) + 2 * Real.pi = Real.pi by ring]
  have hpi : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc (∫ t in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((A : ℂ) * Real.sin (t - β) - (n : ℂ) * (t - β))))
      = ∫ t in (0 : ℝ)..(2 * Real.pi), g (t - β) :=
        intervalIntegral.integral_congr fun t _ ↦ by simp only [g]; push_cast; rfl
    _ = ∫ θ in (-Real.pi)..Real.pi, g θ := hcomp
    _ = 2 * (Real.pi : ℂ) * (Real.besselJ n A : ℂ) := by
        rw [Real.ofReal_besselJ_intCast, Complex.besselJ_int_eq_integral, mul_inv_cancel_left₀ hpi]

private lemma integral_exp_sin_mul_cos_int (q : ℤ) (A β₁ β₂ : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β₁)) *
        (Real.cos ((q : ℝ) * t - β₂) : ℂ)) =
      (Real.pi : ℂ) * (Real.besselJ q A : ℂ) *
        (((((-1 : ℝ) ^ q : ℝ) : ℂ)) * Complex.exp ((((q : ℝ) * β₁ - β₂ : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-((((q : ℝ) * β₁ - β₂ : ℝ) : ℂ) * Complex.I))) := by
  let γ : ℝ := (q : ℝ) * β₁ - β₂
  let fpos : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * ((A : ℂ) * Real.sin (t - β₁) - ((-q : ℤ) : ℂ) * (t - β₁)))
  let fneg : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * ((A : ℂ) * Real.sin (t - β₁) - (q : ℂ) * (t - β₁)))
  have hcongr : ∀ t : ℝ,
      Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β₁)) * (Real.cos ((q : ℝ) * t - β₂) : ℂ) =
        (Complex.exp ((γ : ℂ) * Complex.I) / 2) * fpos t +
          (Complex.exp (-((γ : ℂ) * Complex.I)) / 2) * fneg t := fun t ↦ by
    rw [Complex.ofReal_cos, Complex.cos, mul_div_assoc', mul_add, ← Complex.exp_add,
      ← Complex.exp_add]
    have h1 : Complex.exp ((γ : ℂ) * Complex.I) / 2 * fpos t =
        Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β₁) +
          (((q : ℝ) * t - β₂ : ℝ) : ℂ) * Complex.I) / 2 := by
      rw [div_mul_eq_mul_div, ← Complex.exp_add]; congr 2; simp only [γ]; push_cast; ring
    have h2 : Complex.exp (-((γ : ℂ) * Complex.I)) / 2 * fneg t =
        Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β₁) +
          -((((q : ℝ) * t - β₂ : ℝ) : ℂ) * Complex.I)) / 2 := by
      rw [div_mul_eq_mul_div, ← Complex.exp_add]; congr 2; simp only [γ]; push_cast; ring
    rw [h1, h2, neg_mul, add_div]
  simp_rw [hcongr]
  have hc_pos : Continuous (fun t ↦ (Complex.exp ((γ : ℂ) * Complex.I) / 2) * fpos t) := by
    dsimp only [fpos]; fun_prop
  have hc_neg : Continuous (fun t ↦ (Complex.exp (-((γ : ℂ) * Complex.I)) / 2) * fneg t) := by
    dsimp only [fneg]; fun_prop
  rw [intervalIntegral.integral_add (hc_pos.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hc_neg.intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_sin_sub_phase (-q) A β₁, integral_exp_sin_sub_phase q A β₁,
    Real.besselJ_neg_int]
  simp only [γ, Complex.ofReal_mul]; ring

private lemma planeWave_mul_star_disk (κ h : ℝ) (p : ℕ) (m ℓ : ℤ) (t : ℝ) :
    planeWave κ 0 (evenDir p m) (polarVec h t) *
        star (planeWave κ 0 (evenDir p ℓ) (polarVec h t)) =
      Complex.exp (Complex.I * ((κ * h * aCoeff p (m - ℓ) : ℝ) : ℂ) *
        (Real.sin (t - dirAngle p (m + ℓ) / 2) : ℂ)) := by
  rw [planeWave_mul_star, sub_zero, real_inner_comm, polarVec_inner_evenDir_sub, bCoeff_def]
  congr 1; push_cast; ring

private lemma star_normalDeriv_evenDir (p : ℕ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (ℓ : ℤ) (t : ℝ) :
    star (normalDeriv (planeWave κ 0 (evenDir p ℓ)) x (polarVec 1 t)) =
      -Complex.I * (κ : ℂ) * star (planeWave κ 0 (evenDir p ℓ) x) *
        (Real.cos (dirAngle p ℓ - t) : ℂ) := by
  rw [normalDeriv_planeWave_evenDir, star_mul, star_mul, star_mul]
  have hI : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hκ : star (κ : ℂ) = (κ : ℂ) := Complex.conj_ofReal κ
  have hc : star (Real.cos (dirAngle p ℓ - t) : ℂ) = (Real.cos (dirAngle p ℓ - t) : ℂ) :=
    Complex.conj_ofReal _
  rw [hI, hκ, hc]; ring

/-- Closed-form Bessel formula for `diskMassMatrix κ h p m ℓ` when `h > 0`. -/
theorem diskMassMatrix_apply {κ h : ℝ} (hh : 0 < h) {p : ℕ} (m ℓ : Fin p) :
    diskMassMatrix κ h p m ℓ =
      ((2 * Real.pi * h * Real.besselJ 0 (κ * h * aCoeff p ((m.1 : ℤ) - ℓ.1)) : ℝ) : ℂ) := by
  let A : ℝ := κ * h * aCoeff p ((m.1 : ℤ) - ℓ.1)
  let β : ℝ := dirAngle p ((m.1 : ℤ) + ℓ.1) / 2
  rw [diskMassMatrix_def, massMatrix_apply, diskBoundary_def, boundaryLineIntegral_singleton]
  simp only [evenDirFin_apply]
  have hcongr : ∀ t : ℝ,
      planeWave κ 0 (evenDir p m.1) (polarVec h t) *
          star (planeWave κ 0 (evenDir p ℓ.1) (polarVec h t)) *
          (curveSpeed (fun s ↦ polarVec h s) t : ℂ) =
        Complex.exp (Complex.I * ((A : ℂ) * Real.sin (t - β) - ((0 : ℤ) : ℂ) * (t - β))) *
          (h : ℂ) := fun t ↦ by
    rw [curveSpeed_polarVec hh t, planeWave_mul_star_disk]; simp [A, β, mul_assoc]
  simp_rw [hcongr]
  rw [intervalIntegral.integral_mul_const, integral_exp_sin_sub_phase 0 A β]
  simp only [Int.cast_zero, A]; push_cast; ring

/-- Closed-form Bessel formula for `diskCrossMatrix κ h p m ℓ` when `h > 0`. -/
theorem diskCrossMatrix_apply {κ h : ℝ} (hh : 0 < h) {p : ℕ} (m ℓ : Fin p) :
    diskCrossMatrix κ h p m ℓ =
      ((-Real.pi * κ * h * aCoeff p ((m.1 : ℤ) - ℓ.1) *
        Real.besselJ 1 (κ * h * aCoeff p ((m.1 : ℤ) - ℓ.1)) : ℝ) : ℂ) := by
  let A : ℝ := κ * h * aCoeff p ((m.1 : ℤ) - ℓ.1)
  let β₁ : ℝ := dirAngle p ((m.1 : ℤ) + ℓ.1) / 2
  let β₂ : ℝ := dirAngle p m.1
  rw [diskCrossMatrix_def, crossMatrix_apply, diskBoundary_def, boundaryLineIntegral_singleton]
  simp only [evenDirFin_apply]
  have hcongr : ∀ t : ℝ,
      normalDeriv (planeWave κ 0 (evenDir p m.1)) (polarVec h t)
          (curveOutwardNormal (fun s ↦ polarVec h s) t) *
          star (planeWave κ 0 (evenDir p ℓ.1) (polarVec h t)) *
          (curveSpeed (fun s ↦ polarVec h s) t : ℂ) =
        (Complex.I * (κ : ℂ) * (h : ℂ)) *
          (Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β₁)) *
            (Real.cos (((1 : ℤ) : ℝ) * t - β₂) : ℂ)) := fun t ↦ by
    rw [curveOutwardNormal_polarVec hh t, curveSpeed_polarVec hh t, normalDeriv_planeWave_evenDir,
      ← Real.cos_neg (dirAngle p m.1 - t), neg_sub]
    have hp := planeWave_mul_star_disk κ h p m.1 ℓ.1 t
    simp only [Int.cast_one, one_mul, A, β₁, β₂] at hp ⊢
    linear_combination (Complex.I * (κ : ℂ) * (h : ℂ) * (Real.cos (t - dirAngle p m.1) : ℂ)) * hp
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const_mul, integral_exp_sin_mul_cos_int 1 A β₁ β₂]
  have hexp : ((((-1 : ℝ) ^ (1 : ℤ) : ℝ) : ℂ)) *
        Complex.exp ((((1 : ℤ) : ℝ) * β₁ - β₂ : ℝ) * Complex.I) +
      Complex.exp (-((((1 : ℤ) : ℝ) * β₁ - β₂ : ℝ) * Complex.I)) =
      -2 * Complex.I * (Real.sin (β₁ - β₂) : ℂ) := by
    simp only [zpow_one, Int.cast_one, one_mul, Complex.ofReal_neg, Complex.ofReal_one]
    have hn : -(((β₁ - β₂ : ℝ) : ℂ) * Complex.I) = ((-(β₁ - β₂) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hn, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_sin]; ring
  have hsin : Real.sin (β₁ - β₂) = -aCoeff p ((m.1 : ℤ) - ℓ.1) / 2 := by
    rw [show β₁ - β₂ = -(dirAngle p ((m.1 : ℤ) - ℓ.1) / 2) by
      simp only [β₁, β₂, dirAngle_add, dirAngle_sub]; ring, Real.sin_neg, aCoeff_def]; ring
  rw [hexp, hsin]; simp only [Int.cast_one, A]; push_cast
  linear_combination ((Real.pi : ℂ) * (κ : ℂ) * (h : ℂ) *
    (aCoeff p ((m.1 : ℤ) - ℓ.1) : ℂ) * (Real.besselJ 1 A : ℂ)) * Complex.I_sq

/-- Closed-form Bessel formula for `diskStiffnessMatrix κ h p m ℓ` when `h > 0`. -/
theorem diskStiffnessMatrix_apply {κ h : ℝ} (hh : 0 < h) {p : ℕ} (m ℓ : Fin p) :
    diskStiffnessMatrix κ h p m ℓ =
      ((Real.pi * κ ^ 2 * h * Real.besselJ 0 (κ * h * aCoeff p ((m.1 : ℤ) - ℓ.1)) *
          Real.cos (2 * (((m.1 : ℤ) - ℓ.1) : ℝ) * Real.pi / p) +
        Real.pi * κ ^ 2 * h * Real.besselJ 2 (κ * h * aCoeff p ((m.1 : ℤ) - ℓ.1)) : ℝ) : ℂ) := by
  let A : ℝ := κ * h * aCoeff p ((m.1 : ℤ) - ℓ.1)
  let β : ℝ := dirAngle p ((m.1 : ℤ) + ℓ.1) / 2
  let c₀ : ℝ := Real.cos (2 * (((m.1 : ℤ) - ℓ.1) : ℝ) * Real.pi / p)
  rw [diskStiffnessMatrix_def, stiffnessMatrix_apply, diskBoundary_def,
    boundaryLineIntegral_singleton]
  simp only [evenDirFin_apply]
  have hcos_prod : ∀ t : ℝ, Real.cos (dirAngle p m.1 - t) * Real.cos (dirAngle p ℓ.1 - t) =
      (c₀ + Real.cos (((2 : ℤ) : ℝ) * t - 2 * β)) / 2 := fun t ↦ by
    have h1 : dirAngle p m.1 - t - (dirAngle p ℓ.1 - t) =
        2 * (((m.1 : ℤ) - ℓ.1) : ℝ) * Real.pi / p := by
      rw [show dirAngle p m.1 - t - (dirAngle p ℓ.1 - t) = dirAngle p ((m.1 : ℤ) - ℓ.1) by
        rw [dirAngle_sub]; ring]
      simp only [dirAngle_def, Int.cast_sub, Int.cast_natCast]; ring
    have h2 : dirAngle p m.1 - t + (dirAngle p ℓ.1 - t) = -(((2 : ℤ) : ℝ) * t - 2 * β) := by
      simp only [β, dirAngle_add, Int.cast_ofNat]; ring
    have hprod := Real.two_mul_cos_mul_cos (dirAngle p m.1 - t) (dirAngle p ℓ.1 - t)
    rw [h1, h2, Real.cos_neg] at hprod; linarith
  let g₁ : ℝ → ℂ := fun t ↦ ((κ ^ 2 * h * c₀ / 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((A : ℂ) * Real.sin (t - β) - ((0 : ℤ) : ℂ) * (t - β)))
  let g₂ : ℝ → ℂ := fun t ↦ ((κ ^ 2 * h / 2 : ℝ) : ℂ) *
    (Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β)) *
      (Real.cos (((2 : ℤ) : ℝ) * t - 2 * β) : ℂ))
  have hcongr : ∀ t : ℝ,
      normalDeriv (planeWave κ 0 (evenDir p m.1)) (polarVec h t)
          (curveOutwardNormal (fun s ↦ polarVec h s) t) *
          star (normalDeriv (planeWave κ 0 (evenDir p ℓ.1)) (polarVec h t)
            (curveOutwardNormal (fun s ↦ polarVec h s) t)) *
          (curveSpeed (fun s ↦ polarVec h s) t : ℂ) = g₁ t + g₂ t := fun t ↦ by
    rw [curveOutwardNormal_polarVec hh t, curveSpeed_polarVec hh t, star_normalDeriv_evenDir,
      normalDeriv_planeWave_evenDir]
    let E : ℂ := Complex.exp (Complex.I * (A : ℂ) * Real.sin (t - β))
    have hpw : planeWave κ 0 (evenDir p m.1) (polarVec h t) *
        star (planeWave κ 0 (evenDir p ℓ.1) (polarVec h t)) = E :=
      planeWave_mul_star_disk κ h p m.1 ℓ.1 t
    have hcosC : ((Real.cos (dirAngle p m.1 - t) : ℂ) * (Real.cos (dirAngle p ℓ.1 - t) : ℂ)) =
        ((c₀ : ℂ) + (Real.cos (((2 : ℤ) : ℝ) * t - 2 * β) : ℂ)) / 2 := by
      exact_mod_cast hcos_prod t
    have hexp0 : Complex.exp (Complex.I * ((A : ℂ) * Real.sin (t - β) - ((0 : ℤ) : ℂ) * (t - β))) =
        E := by simp [E, mul_assoc]
    dsimp only [g₁, g₂]
    rw [hexp0]
    calc Complex.I * (κ : ℂ) * planeWave κ 0 (evenDir p m.1) (polarVec h t) *
            (Real.cos (dirAngle p m.1 - t) : ℂ) *
            (-Complex.I * (κ : ℂ) * star (planeWave κ 0 (evenDir p ℓ.1) (polarVec h t)) *
              (Real.cos (dirAngle p ℓ.1 - t) : ℂ)) * (h : ℂ)
        = (-(Complex.I ^ 2) * (κ : ℂ) ^ 2 * (h : ℂ)) *
            (planeWave κ 0 (evenDir p m.1) (polarVec h t) *
              star (planeWave κ 0 (evenDir p ℓ.1) (polarVec h t))) *
            ((Real.cos (dirAngle p m.1 - t) : ℂ) * (Real.cos (dirAngle p ℓ.1 - t) : ℂ)) := by ring
      _ = ((κ ^ 2 * h * c₀ / 2 : ℝ) : ℂ) * E + ((κ ^ 2 * h / 2 : ℝ) : ℂ) *
            (E * (Real.cos (((2 : ℤ) : ℝ) * t - 2 * β) : ℂ)) := by
          rw [Complex.I_sq, hpw, hcosC]
          simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
            Complex.ofReal_ofNat]
          ring
  simp_rw [hcongr]
  have hc₁ : Continuous g₁ := by dsimp only [g₁]; fun_prop
  have hc₂ : Continuous g₂ := by dsimp only [g₂]; fun_prop
  rw [intervalIntegral.integral_add (hc₁.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hc₂.intervalIntegrable (μ := volume) 0 (2 * Real.pi))]
  dsimp only [g₁, g₂]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_sin_sub_phase 0 A β, integral_exp_sin_mul_cos_int 2 A β (2 * β)]
  have hpow2 : (-1 : ℝ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hpow2]
  simp only [Int.cast_zero, Int.cast_ofNat, sub_self, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero, Complex.ofReal_one, A, c₀]
  push_cast; ring

/-! ### 3. Row-Circulant Generating Functions and Real Symmetric Structure -/

private lemma besselJ_zero_neg (z : ℝ) : Real.besselJ 0 (-z) = Real.besselJ 0 z := by
  simpa using Real.besselJ_int_neg 0 z

private lemma besselJ_one_neg (z : ℝ) : Real.besselJ 1 (-z) = -Real.besselJ 1 z := by
  simpa using Real.besselJ_int_neg 1 z

private lemma besselJ_two_neg (z : ℝ) : Real.besselJ 2 (-z) = Real.besselJ 2 z := by
  simpa using Real.besselJ_int_neg 2 z

private lemma fin_sub_val_cases {p : ℕ} (m ℓ : Fin p) :
    (m.1 ≤ ℓ.1 ∧ (ℓ - m).1 = ℓ.1 - m.1) ∨ (ℓ.1 < m.1 ∧ (ℓ - m).1 = p + ℓ.1 - m.1) := by
  by_cases hle : m.1 ≤ ℓ.1
  · left; refine ⟨hle, ?_⟩
    change (p - m.1 + ℓ.1) % p = ℓ.1 - m.1
    have hlt : ℓ.1 - m.1 < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ℓ.2
    rw [show p - m.1 + ℓ.1 = p + (ℓ.1 - m.1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  · right; refine ⟨Nat.lt_of_not_ge hle, ?_⟩
    change (p - m.1 + ℓ.1) % p = p + ℓ.1 - m.1
    rw [Nat.mod_eq_of_lt (by omega : p - m.1 + ℓ.1 < p)]; omega

private lemma aCoeff_sub_eq_or_neg {p : ℕ} (m ℓ : Fin p) :
    aCoeff p ((m.1 : ℤ) - ℓ.1) = aCoeff p (ℓ - m).1 ∨
      aCoeff p ((m.1 : ℤ) - ℓ.1) = -aCoeff p (ℓ - m).1 := by
  rcases fin_sub_val_cases m ℓ with ⟨_, hval⟩ | ⟨_, hval⟩
  · right; rw [show (m.1 : ℤ) - ℓ.1 = -(((ℓ - m).1 : ℤ)) by omega, aCoeff_neg]
  · left
    rw [show (m.1 : ℤ) - ℓ.1 = -((((ℓ - m).1 : ℤ) - p)) by omega, aCoeff_neg,
      aCoeff_sub_period m.pos.ne', neg_neg]

private lemma cos_sub_eq_cos_dirAngle {p : ℕ} (m ℓ : Fin p) :
    Real.cos (2 * (((m.1 : ℤ) - ℓ.1) : ℝ) * Real.pi / p) =
      Real.cos (dirAngle p (ℓ - m).1) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.pos.ne'
  rcases fin_sub_val_cases m ℓ with ⟨_, hval⟩ | ⟨_, hval⟩
  · have hintR : (((m.1 : ℤ) - ℓ.1) : ℝ) = -(((ℓ - m).1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (m.1 : ℤ) - ℓ.1 = -(((ℓ - m).1 : ℤ)))
    rw [hintR, show 2 * -(((ℓ - m).1 : ℤ) : ℝ) * Real.pi / p = -dirAngle p (ℓ - m).1 by
      rw [dirAngle_def]; ring, Real.cos_neg]
  · have hintR : (((m.1 : ℤ) - ℓ.1) : ℝ) = (p : ℝ) - (((ℓ - m).1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (m.1 : ℤ) - ℓ.1 = (p : ℤ) - ((ℓ - m).1 : ℤ))
    have hang : 2 * ((p : ℝ) - (((ℓ - m).1 : ℤ) : ℝ)) * Real.pi / p =
        2 * Real.pi - dirAngle p (ℓ - m).1 := by rw [dirAngle_def]; field_simp [hpR]
    rw [hintR, hang, Real.cos_two_pi_sub]

/-- Row-circulant generating-function representation of `diskMassMatrix κ h p` for `h > 0`. -/
theorem diskMassMatrix_eq_rowCirculant {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    diskMassMatrix κ h p =
      Matrix.rowCirculant (fun j : Fin p ↦ (diskMassGenFun κ h (dirAngle p j.1) : ℂ)) := by
  ext m ℓ
  rw [diskMassMatrix_apply hh m ℓ, Matrix.rowCirculant_apply, diskMassGenFun_def,
    show 2 * κ * h * Real.sin (dirAngle p (ℓ - m).1 / 2) = κ * h * aCoeff p (ℓ - m).1 by
      rw [aCoeff_def]; ring]
  rcases aCoeff_sub_eq_or_neg m ℓ with ha | ha
  · rw [ha]
  · rw [ha, mul_neg, besselJ_zero_neg]

/-- Row-circulant generating-function representation of `diskCrossMatrix κ h p` for `h > 0`. -/
theorem diskCrossMatrix_eq_rowCirculant {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    diskCrossMatrix κ h p =
      Matrix.rowCirculant (fun j : Fin p ↦ (diskCrossGenFun κ h (dirAngle p j.1) : ℂ)) := by
  ext m ℓ
  rw [diskCrossMatrix_apply hh m ℓ, Matrix.rowCirculant_apply, diskCrossGenFun_def,
    show 2 * κ * h * Real.sin (dirAngle p (ℓ - m).1 / 2) = κ * h * aCoeff p (ℓ - m).1 by
      rw [aCoeff_def]; ring,
    show -2 * Real.pi * κ * h * Real.sin (dirAngle p (ℓ - m).1 / 2) =
      -Real.pi * κ * h * aCoeff p (ℓ - m).1 by rw [aCoeff_def]; ring]
  rcases aCoeff_sub_eq_or_neg m ℓ with ha | ha
  · rw [ha]
  · rw [ha, mul_neg (κ * h), besselJ_one_neg]; congr 1; ring

/-- Row-circulant generating-function representation of `diskStiffnessMatrix κ h p` for `h > 0`. -/
theorem diskStiffnessMatrix_eq_rowCirculant {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    diskStiffnessMatrix κ h p =
      Matrix.rowCirculant (fun j : Fin p ↦ (diskStiffnessGenFun κ h (dirAngle p j.1) : ℂ)) := by
  ext m ℓ
  rw [diskStiffnessMatrix_apply hh m ℓ, Matrix.rowCirculant_apply, diskStiffnessGenFun_def,
    cos_sub_eq_cos_dirAngle m ℓ,
    show 2 * κ * h * Real.sin (dirAngle p (ℓ - m).1 / 2) = κ * h * aCoeff p (ℓ - m).1 by
      rw [aCoeff_def]; ring]
  rcases aCoeff_sub_eq_or_neg m ℓ with ha | ha
  · rw [ha]; congr 1; ring
  · rw [ha, mul_neg (κ * h), besselJ_zero_neg, besselJ_two_neg]; congr 1; ring

/-- Every entry of `diskMassMatrix κ h p` has zero imaginary part when `h > 0`. -/
theorem diskMassMatrix_im_eq_zero {κ h : ℝ} (hh : 0 < h) {p : ℕ} (m ℓ : Fin p) :
    (diskMassMatrix κ h p m ℓ).im = 0 := by
  rw [diskMassMatrix_apply hh m ℓ]; exact Complex.ofReal_im _

/-- Every entry of `diskCrossMatrix κ h p` has zero imaginary part when `h > 0`. -/
theorem diskCrossMatrix_im_eq_zero {κ h : ℝ} (hh : 0 < h) {p : ℕ} (m ℓ : Fin p) :
    (diskCrossMatrix κ h p m ℓ).im = 0 := by
  rw [diskCrossMatrix_apply hh m ℓ]; exact Complex.ofReal_im _

/-- Every entry of `diskStiffnessMatrix κ h p` has zero imaginary part when `h > 0`. -/
theorem diskStiffnessMatrix_im_eq_zero {κ h : ℝ} (hh : 0 < h) {p : ℕ} (m ℓ : Fin p) :
    (diskStiffnessMatrix κ h p m ℓ).im = 0 := by
  rw [diskStiffnessMatrix_apply hh m ℓ]; exact Complex.ofReal_im _

/-- `diskMassMatrix κ h p` is circulant when `h > 0`. -/
theorem isCirculantMatrix_diskMassMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    IsCirculantMatrix (diskMassMatrix κ h p) :=
  (isCirculantMatrix_iff _).mpr ⟨_, diskMassMatrix_eq_rowCirculant hh p⟩

/-- `diskCrossMatrix κ h p` is circulant when `h > 0`. -/
theorem isCirculantMatrix_diskCrossMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    IsCirculantMatrix (diskCrossMatrix κ h p) :=
  (isCirculantMatrix_iff _).mpr ⟨_, diskCrossMatrix_eq_rowCirculant hh p⟩

/-- `diskStiffnessMatrix κ h p` is circulant when `h > 0`. -/
theorem isCirculantMatrix_diskStiffnessMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    IsCirculantMatrix (diskStiffnessMatrix κ h p) :=
  (isCirculantMatrix_iff _).mpr ⟨_, diskStiffnessMatrix_eq_rowCirculant hh p⟩

/-- `diskMassMatrix κ h p` is symmetric when `h > 0`. -/
theorem isSymm_diskMassMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    (diskMassMatrix κ h p).IsSymm := by
  ext m ℓ
  rw [Matrix.transpose_apply, diskMassMatrix_apply hh ℓ m, diskMassMatrix_apply hh m ℓ,
    aCoeff_sub_swap p ℓ.1 m.1, mul_neg, besselJ_zero_neg]

/-- `diskCrossMatrix κ h p` is symmetric when `h > 0`. -/
theorem isSymm_diskCrossMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    (diskCrossMatrix κ h p).IsSymm := by
  ext m ℓ
  rw [Matrix.transpose_apply, diskCrossMatrix_apply hh ℓ m, diskCrossMatrix_apply hh m ℓ,
    aCoeff_sub_swap p ℓ.1 m.1, mul_neg (κ * h), besselJ_one_neg]
  congr 1; ring

/-- `diskStiffnessMatrix κ h p` is symmetric when `h > 0`. -/
theorem isSymm_diskStiffnessMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    (diskStiffnessMatrix κ h p).IsSymm := by
  ext m ℓ
  rw [Matrix.transpose_apply, diskStiffnessMatrix_apply hh ℓ m, diskStiffnessMatrix_apply hh m ℓ,
    aCoeff_sub_swap p ℓ.1 m.1, mul_neg (κ * h), besselJ_zero_neg, besselJ_two_neg,
    show 2 * (((ℓ.1 : ℤ) - m.1) : ℝ) * Real.pi / p =
      -(2 * (((m.1 : ℤ) - ℓ.1) : ℝ) * Real.pi / p) by push_cast; ring,
    Real.cos_neg]

/-- `diskCrossMatrix κ h p` is Hermitian when `h > 0`. -/
theorem isHermitian_diskCrossMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    (diskCrossMatrix κ h p).IsHermitian := by
  ext m ℓ
  have hsymm : diskCrossMatrix κ h p ℓ m = diskCrossMatrix κ h p m ℓ := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (isSymm_diskCrossMatrix hh p).eq m) ℓ
  rw [Matrix.conjTranspose_apply, hsymm, diskCrossMatrix_apply hh m ℓ]; simp

/-- On the origin-centered disk of radius `h > 0` with `p` evenly spaced plane waves, the mass,
cross, and stiffness matrices are real-valued, circulant, and symmetric. -/
theorem disk_matrices_real_circulant_isSymm {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    ((∀ m ℓ, (diskMassMatrix κ h p m ℓ).im = 0) ∧
        IsCirculantMatrix (diskMassMatrix κ h p) ∧ (diskMassMatrix κ h p).IsSymm) ∧
      ((∀ m ℓ, (diskCrossMatrix κ h p m ℓ).im = 0) ∧
        IsCirculantMatrix (diskCrossMatrix κ h p) ∧ (diskCrossMatrix κ h p).IsSymm) ∧
      ((∀ m ℓ, (diskStiffnessMatrix κ h p m ℓ).im = 0) ∧
        IsCirculantMatrix (diskStiffnessMatrix κ h p) ∧ (diskStiffnessMatrix κ h p).IsSymm) :=
  ⟨⟨fun m ℓ ↦ diskMassMatrix_im_eq_zero hh m ℓ,
      isCirculantMatrix_diskMassMatrix hh p, isSymm_diskMassMatrix hh p⟩,
    ⟨fun m ℓ ↦ diskCrossMatrix_im_eq_zero hh m ℓ,
      isCirculantMatrix_diskCrossMatrix hh p, isSymm_diskCrossMatrix hh p⟩,
    ⟨fun m ℓ ↦ diskStiffnessMatrix_im_eq_zero hh m ℓ,
      isCirculantMatrix_diskStiffnessMatrix hh p, isSymm_diskStiffnessMatrix hh p⟩⟩

/-- On the disk (`h > 0`), `diskSystemMatrix κ h p = κ^2 • diskMassMatrix κ h p +
diskStiffnessMatrix κ h p` since `diskCrossMatrix κ h p` is Hermitian. -/
theorem diskSystemMatrix_eq_add {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    diskSystemMatrix κ h p =
      ((κ : ℂ) ^ 2) • diskMassMatrix κ h p + diskStiffnessMatrix κ h p := by
  rw [diskSystemMatrix_def, systemMatrix_def, ← diskMassMatrix_def, ← diskCrossMatrix_def,
    ← diskStiffnessMatrix_def, (isHermitian_diskCrossMatrix hh p).eq, sub_self, smul_zero,
    add_zero]

/-- Every entry of `diskSystemMatrix κ h p` has zero imaginary part when `h > 0`. -/
theorem diskSystemMatrix_im_eq_zero {κ h : ℝ} (hh : 0 < h) {p : ℕ} (m ℓ : Fin p) :
    (diskSystemMatrix κ h p m ℓ).im = 0 := by
  rw [diskSystemMatrix_eq_add hh p, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    diskMassMatrix_apply hh m ℓ, diskStiffnessMatrix_apply hh m ℓ,
    show ((κ : ℂ) ^ 2) = ((κ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact Complex.ofReal_im _

/-- `diskSystemMatrix κ h p` is circulant when `h > 0`. -/
theorem isCirculantMatrix_diskSystemMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    IsCirculantMatrix (diskSystemMatrix κ h p) := by
  rw [diskSystemMatrix_eq_add hh p, diskMassMatrix_eq_rowCirculant hh p,
    diskStiffnessMatrix_eq_rowCirculant hh p, ← Matrix.rowCirculant_smul,
    ← Matrix.rowCirculant_add]
  exact (isCirculantMatrix_iff _).mpr ⟨_, rfl⟩

/-- `diskSystemMatrix κ h p` is symmetric when `h > 0`. -/
theorem isSymm_diskSystemMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    (diskSystemMatrix κ h p).IsSymm := by
  rw [diskSystemMatrix_eq_add hh p]
  exact ((isSymm_diskMassMatrix hh p).smul _).add (isSymm_diskStiffnessMatrix hh p)

/-! ### 4. Positive Definiteness of the Disk Mass and System Matrices -/

private lemma continuous_and_integral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons i s hi ih =>
    obtain ⟨hs_c, hs_i⟩ := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    have hi_c := hf i (Finset.mem_cons_self i s)
    simp_rw [Finset.sum_cons]
    exact ⟨hi_c.add hs_c, by
      rw [intervalIntegral.integral_add (hi_c.intervalIntegrable (μ := volume) a b)
        (hs_c.intervalIntegrable (μ := volume) a b), hs_i]⟩

private lemma factorial_mul_pow_le {N : ℕ} :
    ∀ m : ℕ, (N.factorial : ℝ) * ((N : ℝ) + 1) ^ m ≤ ((m + N).factorial : ℝ)
  | 0 => by simp
  | m + 1 => by
    have ih := factorial_mul_pow_le (N := N) m
    have hstep : (N : ℝ) + 1 ≤ ((m + N : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : N + 1 ≤ (m + N) + 1)
    rw [pow_succ, show m + 1 + N = (m + N) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    calc (N.factorial : ℝ) * (((N : ℝ) + 1) ^ m * ((N : ℝ) + 1))
        = ((N : ℝ) + 1) * ((N.factorial : ℝ) * ((N : ℝ) + 1) ^ m) := by ring
      _ ≤ (((m + N : ℕ) : ℝ) + 1) * ((m + N).factorial : ℝ) :=
          mul_le_mul hstep ih (by positivity) (by positivity)

private lemma besselJ_nat_ne_zero_of_large {x : ℝ} (hx : x ≠ 0) {N : ℕ}
    (hN : 3 * (x / 2) ^ 2 ≤ (N : ℝ) + 1) : Real.besselJ (N : ℤ) x ≠ 0 := by
  intro hzero
  have hC : Complex.besselJ (N : ℂ) (x : ℂ) = 0 := by
    have hcast := Real.ofReal_besselJ_intCast (N : ℤ) x
    simp only [Int.cast_natCast] at hcast hzero; rw [← hcast, hzero, Complex.ofReal_zero]
  let a : ℕ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j + N) / ((j.factorial : ℂ) * ((j + N).factorial : ℂ))
  have ha : HasSum a 0 := by simpa [a, hC] using Complex.hasSum_besselJ_natCast N (x : ℂ)
  let c : ℝ := (|x| / 2) ^ N / (N.factorial : ℝ)
  have hc_pos : 0 < c := div_pos (pow_pos (div_pos (abs_pos.mpr hx) zero_lt_two) N)
    (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have ha0_norm : ‖a 0‖ = c := by
    simp only [a, pow_zero, one_mul, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, c]
    rw [norm_div, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      Complex.norm_natCast]
  let b : ℕ → ℂ := fun j ↦ a j - if j = 0 then a 0 else 0
  have hb : HasSum b (-a 0) := by simpa [b, zero_sub] using ha.sub (hasSum_ite_eq 0 (a 0))
  let g : ℕ → ℝ := fun j ↦ c * (1 / 3 : ℝ) ^ j - if j = 0 then c else 0
  have hg : HasSum g (c * (1 - 1 / 3)⁻¹ - c) :=
    ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c).sub (hasSum_ite_eq 0 c)
  have hratio : (|x| / 2) ^ 2 / ((N : ℝ) + 1) ≤ 1 / 3 := by
    rw [div_pow, sq_abs, ← div_pow, div_le_iff₀ (by positivity)]; linarith
  have hbound : ∀ j : ℕ, ‖b j‖ ≤ g j := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [b, g]
    · simp only [b, g, hj, ↓reduceIte, sub_zero]
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul]
      have hden : (N.factorial : ℝ) * ((N : ℝ) + 1) ^ j ≤
          (j.factorial : ℝ) * ((j + N).factorial : ℝ) := by
        simpa using mul_le_mul (Nat.one_le_cast.mpr (Nat.factorial_pos j))
          (factorial_mul_pow_le (N := N) j) (by positivity) (by positivity)
      calc ((|x| / 2) ^ 2) ^ j * (|x| / 2) ^ N / ((j.factorial : ℝ) * ((j + N).factorial : ℝ))
          ≤ ((|x| / 2) ^ 2) ^ j * (|x| / 2) ^ N / ((N.factorial : ℝ) * ((N : ℝ) + 1) ^ j) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = c * ((|x| / 2) ^ 2 / ((N : ℝ) + 1)) ^ j := by simp only [c, div_pow]; ring
        _ ≤ c * (1 / 3 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio j) hc_pos.le
  have hb_sum : Summable (fun j ↦ ‖b j‖) :=
    hg.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have hineq : c ≤ c * (1 - 1 / 3 : ℝ)⁻¹ - c := by
    calc c = ‖-a 0‖ := by rw [norm_neg, ha0_norm]
      _ = ‖∑' j, b j‖ := by rw [hb.tsum_eq]
      _ ≤ ∑' j, ‖b j‖ := norm_tsum_le_tsum_norm hb_sum
      _ ≤ ∑' j, g j := Summable.tsum_le_tsum hbound hb_sum hg.summable
      _ = c * (1 - 1 / 3 : ℝ)⁻¹ - c := hg.tsum_eq
  linarith

private lemma injective_exp_neg_dirAngle (p : ℕ) :
    Function.Injective (fun m : Fin p ↦ Complex.exp (-Complex.I * (dirAngle p m.1 : ℂ))) := by
  intro m₁ m₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hkI : ((-dirAngle p m₁.1 : ℝ) : ℂ) * Complex.I =
      ((-dirAngle p m₂.1 + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination hk
  have hreal0 := Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hkI)
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.pos.ne'
  have hpiR : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [dirAngle_def, Int.cast_natCast] at hreal0
  have hreal : (m₂.1 : ℝ) - (m₁.1 : ℝ) = (k : ℝ) * (p : ℝ) := by
    have hmul := congrArg (fun x : ℝ ↦ x * (p : ℝ) / (2 * Real.pi)) hreal0
    field_simp [hpR, hpiR] at hmul; linarith
  have hint : (m₂.1 : ℤ) - (m₁.1 : ℤ) = k * (p : ℤ) := by exact_mod_cast hreal
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hkneg | hkpos
    · have : k * (p : ℤ) ≤ -(p : ℤ) := by nlinarith
      omega
    · have : (p : ℤ) ≤ k * (p : ℤ) := by nlinarith
      omega
  subst hk0; exact Fin.ext (by omega)

private lemma planeWave_polar_eq_exp_cos (κ h : ℝ) (p : ℕ) (m : ℤ) (t : ℝ) :
    planeWave κ 0 (evenDir p m) (polarVec h t) =
      Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - dirAngle p m) : ℂ)) := by
  rw [planeWave_def, sub_zero, evenDir_def, polarVec_inner, ← Real.cos_neg (dirAngle p m - t),
    neg_sub]
  congr 1; push_cast; ring

private lemma integral_planeWave_polar_mul_fourier (κ h : ℝ) (p : ℕ) (m : ℤ) (n : ℕ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      planeWave κ 0 (evenDir p m) (polarVec h t) * Complex.exp (-Complex.I * (n : ℂ) * t)) =
      (Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) *
        (2 * (Real.pi : ℂ) * (Real.besselJ (n : ℤ) (κ * h) : ℂ))) *
        Complex.exp (-Complex.I * (n : ℂ) * (dirAngle p m : ℂ)) := by
  let β : ℝ := dirAngle p m - Real.pi / 2
  have hcongr : ∀ t : ℝ,
      planeWave κ 0 (evenDir p m) (polarVec h t) * Complex.exp (-Complex.I * (n : ℂ) * t) =
        (Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) *
          Complex.exp (-Complex.I * (n : ℂ) * (dirAngle p m : ℂ))) *
          Complex.exp (Complex.I *
            (((κ * h : ℝ) : ℂ) * Real.sin (t - β) - ((n : ℤ) : ℂ) * (t - β))) := fun t ↦ by
    rw [planeWave_polar_eq_exp_cos, show Real.cos (t - dirAngle p m) = Real.sin (t - β) by
      rw [show t - β = (t - dirAngle p m) + Real.pi / 2 by simp only [β]; ring,
        Real.sin_add_pi_div_two],
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [β, Int.cast_natCast]; push_cast; ring
  simp_rw [hcongr]
  rw [intervalIntegral.integral_const_mul, integral_exp_sin_sub_phase (n : ℤ) (κ * h) β]; ring

private lemma disk_quadraticForm_of_kernel {h : ℝ} {p : ℕ} {M : Matrix (Fin p) (Fin p) ℂ}
    {Φ : Fin p → ℝ → ℂ} (hΦ : ∀ m, Continuous (Φ m))
    (hM : ∀ m ℓ, M m ℓ = ∫ t in (0 : ℝ)..(2 * Real.pi), Φ m t * star (Φ ℓ t) * (h : ℂ))
    (α : Fin p → ℂ) :
    star α ⬝ᵥ (M *ᵥ α) =
      ((h * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖∑ m : Fin p, star (α m) * Φ m t‖ ^ 2 : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun t ↦ ∑ m : Fin p, star (α m) * Φ m t
  have hF_cont : Continuous F :=
    (continuous_and_integral_sum Finset.univ (fun j _ ↦ continuous_const.mul (hΦ j)) 0 0).1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hM]
  have hrow : ∀ m : Fin p,
      star (α m) * (∑ ℓ : Fin p,
        (∫ t in (0 : ℝ)..(2 * Real.pi), Φ m t * star (Φ ℓ t) * (h : ℂ)) * α ℓ) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), star (α m) * Φ m t * star (F t) * (h : ℂ) := fun m ↦ by
    rw [Finset.mul_sum]
    have hinner : ∀ ℓ : Fin p,
        star (α m) * ((∫ t in (0 : ℝ)..(2 * Real.pi), Φ m t * star (Φ ℓ t) * (h : ℂ)) * α ℓ) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          star (α m) * Φ m t * (α ℓ * star (Φ ℓ t)) * (h : ℂ) := fun ℓ ↦ by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    simp_rw [hinner]
    have hc_in : ∀ ℓ ∈ (Finset.univ : Finset (Fin p)),
        Continuous (fun t ↦ star (α m) * Φ m t * (α ℓ * star (Φ ℓ t)) * (h : ℂ)) :=
      fun ℓ _ ↦ ((continuous_const.mul (hΦ m)).mul
        (continuous_const.mul (continuous_star.comp (hΦ ℓ)))).mul continuous_const
    rw [← (continuous_and_integral_sum Finset.univ hc_in 0 (2 * Real.pi)).2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [F, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hrow]
  have hc_out : ∀ m ∈ (Finset.univ : Finset (Fin p)),
      Continuous (fun t ↦ star (α m) * Φ m t * star (F t) * (h : ℂ)) :=
    fun m _ ↦ ((continuous_const.mul (hΦ m)).mul
      (continuous_star.comp hF_cont)).mul continuous_const
  rw [← (continuous_and_integral_sum Finset.univ hc_out 0 (2 * Real.pi)).2]
  have hcongr : (∫ t in (0 : ℝ)..(2 * Real.pi),
      ∑ m : Fin p, star (α m) * Φ m t * star (F t) * (h : ℂ)) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), ((‖F t‖ ^ 2 : ℝ) : ℂ)) * (h : ℂ) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    change F t * star (F t) * (h : ℂ) = ((‖F t‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hcongr, intervalIntegral.integral_ofReal]; push_cast; ring

private lemma eq_zero_of_periodic_continuous_nonneg_integral_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_nonneg : ∀ t, 0 ≤ g t) (hint : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = 0) :
    ∀ t : ℝ, g t = 0 := by
  intro t₀
  by_contra hne
  have hpos : 0 < g t₀ := lt_of_le_of_ne (hg_nonneg t₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := t₀)) (g t₀ / 2) (half_pos hpos)
  let d : ℝ := min (δ / 2) (2 * Real.pi)
  have hd_pos : 0 < d := lt_min (half_pos hδ_pos) Real.two_pi_pos
  have hd_le : d ≤ 2 * Real.pi := min_le_right _ _
  have hshift : (∫ t in t₀..(t₀ + 2 * Real.pi), g t) = 0 := by
    simpa [zero_add, hint] using hg_per.intervalIntegral_add_eq t₀ 0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) t₀ (t₀ + d))
    (hg_cont.intervalIntegrable (μ := volume) (t₀ + d) (t₀ + 2 * Real.pi))
  have hlow : d * (g t₀ / 2) ≤ ∫ t in t₀..(t₀ + d), g t := by
    have hconst : (∫ _ in t₀..(t₀ + d), g t₀ / 2) = d * (g t₀ / 2) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hg_cont.intervalIntegrable (μ := volume) _ _) fun t ht ↦ ?_
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2, min_le_left (δ / 2) (2 * Real.pi)]
    linarith [(abs_lt.mp (Real.dist_eq (g t) (g t₀) ▸ hδ hdist)).1]
  have hrest : 0 ≤ ∫ t in (t₀ + d)..(t₀ + 2 * Real.pi), g t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hg_nonneg t
  linarith [mul_pos hd_pos (half_pos hpos)]

/-- `diskStiffnessMatrix κ h p` is positive semidefinite for `h > 0`. -/
theorem posSemidef_diskStiffnessMatrix {κ h : ℝ} (hh : 0 < h) (p : ℕ) :
    (diskStiffnessMatrix κ h p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [diskStiffnessMatrix_def]; exact isHermitian_stiffnessMatrix _ _ _ _) fun α ↦ ?_
  let Φ : Fin p → ℝ → ℂ := fun m t ↦
    normalDeriv (planeWave κ 0 (evenDir p m.1)) (polarVec h t) (polarVec 1 t)
  have hΦ : ∀ m, Continuous (Φ m) := fun m ↦ by
    have hfun : Φ m = fun t ↦ Complex.I * (κ : ℂ) *
        Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - dirAngle p m.1) : ℂ)) *
        (Real.cos (dirAngle p m.1 - t) : ℂ) :=
      funext fun t ↦ by simp only [Φ, normalDeriv_planeWave_evenDir, planeWave_polar_eq_exp_cos]
    rw [hfun]; fun_prop
  have hM : ∀ m ℓ, diskStiffnessMatrix κ h p m ℓ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), Φ m t * star (Φ ℓ t) * (h : ℂ) := fun m ℓ ↦ by
    rw [diskStiffnessMatrix_def, stiffnessMatrix_apply, diskBoundary_def,
      boundaryLineIntegral_singleton]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp [Φ, evenDirFin_apply, curveOutwardNormal_polarVec hh t, curveSpeed_polarVec hh t]
  rw [disk_quadraticForm_of_kernel hΦ hM α, Complex.zero_le_real]
  exact mul_nonneg hh.le (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)

/-- For `κ ≠ 0` and `h > 0`, `diskMassMatrix κ h p` is strictly positive definite. -/
theorem posDef_diskMassMatrix {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) (p : ℕ) :
    (diskMassMatrix κ h p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [diskMassMatrix_def]; exact isHermitian_massMatrix _ _ _ _) fun α hα ↦ ?_
  let Φ : Fin p → ℝ → ℂ := fun m t ↦ planeWave κ 0 (evenDir p m.1) (polarVec h t)
  have hΦ : ∀ m, Continuous (Φ m) := fun m ↦ by
    simp_rw [Φ, planeWave_polar_eq_exp_cos]; fun_prop
  have hM : ∀ m ℓ, diskMassMatrix κ h p m ℓ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), Φ m t * star (Φ ℓ t) * (h : ℂ) := fun m ℓ ↦ by
    rw [diskMassMatrix_def, massMatrix_apply, diskBoundary_def, boundaryLineIntegral_singleton]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp [Φ, evenDirFin_apply, curveSpeed_polarVec hh t]
  rw [disk_quadraticForm_of_kernel hΦ hM α, Complex.zero_lt_real]
  let β : Fin p → ℂ := fun m ↦ star (α m)
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hα
  have hβ_ne : β ≠ 0 := Function.ne_iff.mpr ⟨m₀, star_ne_zero.mpr hm₀⟩
  let F : ℝ → ℂ := fun t ↦ ∑ m : Fin p, β m * Φ m t
  have hF_cont : Continuous F :=
    (continuous_and_integral_sum Finset.univ (fun m _ ↦ continuous_const.mul (hΦ m)) 0 0).1
  have hg_per : Function.Periodic (fun t ↦ ‖F t‖ ^ 2) (2 * Real.pi) := fun t ↦ by
    have hFt : F (t + 2 * Real.pi) = F t := Finset.sum_congr rfl fun m _ ↦ by
      simp only [Φ, planeWave_polar_eq_exp_cos,
        show t + 2 * Real.pi - dirAngle p m.1 = (t - dirAngle p m.1) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    simp [hFt]
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖F t‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  refine mul_pos hh (lt_of_le_of_ne hint_nonneg fun hint_zero ↦ ?_)
  have hnorm_zero := eq_zero_of_periodic_continuous_nonneg_integral_zero
    (by fun_prop) hg_per (fun _ ↦ sq_nonneg _) hint_zero.symm
  have hF_zero : ∀ t : ℝ, F t = 0 := fun t ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm_zero t))
  have hmode : ∀ n : ℕ, (Real.besselJ (n : ℤ) (κ * h) : ℂ) *
      (∑ m : Fin p, β m * Complex.exp (-Complex.I * (n : ℂ) * (dirAngle p m.1 : ℂ))) = 0 := by
    intro n
    have hintF : (∫ t in (0 : ℝ)..(2 * Real.pi), F t * Complex.exp (-Complex.I * (n : ℂ) * t)) =
        0 := by simp [hF_zero]
    have hsum_fn : (fun t ↦ F t * Complex.exp (-Complex.I * (n : ℂ) * t)) =
        fun t ↦ ∑ m : Fin p, β m * (Φ m t * Complex.exp (-Complex.I * (n : ℂ) * t)) :=
      funext fun t ↦ by simp only [F, Finset.sum_mul, mul_assoc]
    have hc_fn : ∀ m ∈ (Finset.univ : Finset (Fin p)),
        Continuous (fun t ↦ β m * (Φ m t * Complex.exp (-Complex.I * (n : ℂ) * t))) :=
      fun m _ ↦ continuous_const.mul ((hΦ m).mul (by fun_prop))
    rw [hsum_fn, (continuous_and_integral_sum Finset.univ hc_fn 0 (2 * Real.pi)).2] at hintF
    simp_rw [intervalIntegral.integral_const_mul, Φ,
      integral_planeWave_polar_mul_fourier] at hintF
    have hfac : (∑ m : Fin p, β m * ((Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) *
          (2 * (Real.pi : ℂ) * (Real.besselJ (n : ℤ) (κ * h) : ℂ))) *
          Complex.exp (-Complex.I * (n : ℂ) * (dirAngle p m.1 : ℂ)))) =
        (Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) * (2 * (Real.pi : ℂ))) *
          ((Real.besselJ (n : ℤ) (κ * h) : ℂ) *
            ∑ m : Fin p, β m * Complex.exp (-Complex.I * (n : ℂ) * (dirAngle p m.1 : ℂ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac] at hintF
    have hpref_ne : Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) * (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _)
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact (mul_eq_zero.mp hintF).resolve_left hpref_ne
  let ζ : Fin p → ℂ := fun m ↦ Complex.exp (-Complex.I * (dirAngle p m.1 : ℂ))
  have hdet_ne : ((Matrix.vandermonde ζ)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (injective_exp_neg_dirAngle p)
  have hv_ne : (Matrix.vandermonde ζ)ᵀ *ᵥ β ≠ 0 := fun hv0 ↦
    hβ_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hv0)
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv_ne
  have hdft_ne : ∑ m : Fin p, β m *
      Complex.exp (-Complex.I * (r₀.1 : ℂ) * (dirAngle p m.1 : ℂ)) ≠ 0 := fun hsum0 ↦ hr₀ (by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply, ζ]
    rw [← hsum0]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Complex.exp_nat_mul, mul_comm (β m)]; congr 2; ring)
  obtain ⟨k, hk⟩ := exists_nat_ge (3 * ((κ * h) / 2) ^ 2)
  let N : ℕ := r₀.1 + k * p
  have hp_pos : 0 < p := m₀.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hper_sum : (∑ m : Fin p, β m *
      Complex.exp (-Complex.I * (N : ℂ) * (dirAngle p m.1 : ℂ))) =
      ∑ m : Fin p, β m * Complex.exp (-Complex.I * (r₀.1 : ℂ) * (dirAngle p m.1 : ℂ)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      congr 1
      let q : ℤ := -(k * m.1 : ℤ)
      have hq : (q : ℂ) = -(k : ℂ) * (m.1 : ℂ) := by simp only [q]; push_cast; ring
      have hexp : -Complex.I * (N : ℂ) * (dirAngle p m.1 : ℂ) =
          -Complex.I * (r₀.1 : ℂ) * (dirAngle p m.1 : ℂ) +
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hq]; simp only [N, dirAngle_def, Int.cast_natCast]; push_cast; field_simp [hpC]; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I q, mul_one]
  have hJN_zero : Real.besselJ (N : ℤ) (κ * h) = 0 := by
    have hmN := hmode N; rw [hper_sum] at hmN
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmN).resolve_right hdft_ne)
  have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.le_trans (by simpa using Nat.mul_le_mul_left k hp_pos)
      (Nat.le_add_left (k * p) r₀.1))
  exact besselJ_nat_ne_zero_of_large (mul_ne_zero hκ hh.ne') (by linarith) hJN_zero

/-- For `κ ≠ 0` and `h > 0`, `diskSystemMatrix κ h p` is strictly positive definite. -/
theorem posDef_diskSystemMatrix {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) (p : ℕ) :
    (diskSystemMatrix κ h p).PosDef := by
  have hmass := posDef_diskMassMatrix hκ hh p
  have hstiff := posSemidef_diskStiffnessMatrix (κ := κ) hh p
  have hsmul : (((κ : ℂ) ^ 2) • diskMassMatrix κ h p).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hmass.isHermitian.eq]; simp)
      fun x hx ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show ((κ : ℂ) ^ 2) = ((κ ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    exact mul_pos (Complex.zero_lt_real.mpr (sq_pos_of_ne_zero hκ))
      (hmass.dotProduct_mulVec_pos hx)
  rw [diskSystemMatrix_eq_add hh p]
  exact hsmul.add_posSemidef hstiff

end Papers.arxiv_2509_14500
