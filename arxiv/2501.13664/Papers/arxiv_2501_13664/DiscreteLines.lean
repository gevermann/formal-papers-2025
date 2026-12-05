module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José G. Marichal-Hernández, Óscar Gómez-Cárdenes, Fernando Rosa, Do Hyung Kim, and José M.
   Rodríguez-Ramos, "Three-dimensional multiscale discrete Radon and John transforms",
   arXiv:2501.13664, https://arxiv.org/abs/2501.13664 (Optical Engineering 59(9), 093104, 2020;
   DOI: 10.1117/1.OE.59.9.093104). Original paper copyright (c) 2022 Society of Photo-Optical
   Instrumentation Engineers (SPIE) / the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuous Radon/John Transforms, Binary Decoding, and Loose Discrete Lines

This module establishes the foundational continuous and discrete building blocks for the multiscale
discrete Radon and John transforms:

1. **Continuous 2D/3D Radon and 3D John transforms**:
   - Planar Radon transform `Papers.arxiv_2501_13664.radon2D` in angle-displacement form and its
     slope-intercept parameterizations `Papers.arxiv_2501_13664.radon2DSlopeX` and
     `Papers.arxiv_2501_13664.radon2DSlopeY`, together with the exact arc-length Jacobian factor
     $\sqrt{1 + s^2}$ relating them.
   - Three-dimensional plane-integral Radon transforms `Papers.arxiv_2501_13664.radon3DZ`,
     `Papers.arxiv_2501_13664.radon3DY`, and `Papers.arxiv_2501_13664.radon3DX`, plus coordinate
     permutation identities.
   - Three-dimensional line-integral John (X-ray) transforms `Papers.arxiv_2501_13664.john3DX`,
     `Papers.arxiv_2501_13664.john3DY`, and `Papers.arxiv_2501_13664.john3DZ`.
2. **Binary decoding $\lambda$**: `Papers.arxiv_2501_13664.binDecode` mapping binary vectors
   `u : Fin n → Fin 2` to natural numbers `< 2 ^ n`, its equivalence
   `Papers.arxiv_2501_13664.binDecodeEquiv`,
   and the block concatenation identity $\lambda(\mathbf{u}, \mathbf{v}) = \lambda(\mathbf{u}) +
   2^m \lambda(\mathbf{v})$.
3. **Loose discrete lines $l^n_s(\mathbf{u})$**: `Papers.arxiv_2501_13664.discreteLine` defined
recursively,
   proved equal to the closed sum $\sum_{i=0}^{n-1} u_{n-1-i} \lfloor (s/2^i + 1)/2 \rfloor$
   over both `ℕ` and real `Int.floor`, together with stage-splitting formulas
   (`discreteLine_step_bit`, `discreteLine_two_mul`, `discreteLine_two_mul_add_one`), endpoints,
   bounds, complement symmetry $l^n_s(2^n - 1 - u) = s - l^n_s(u)$, unit-step increments
   $\{0, 1\}$, and monotonicity.

## Main declarations

* `Papers.arxiv_2501_13664.radon2D`, `Papers.arxiv_2501_13664.radon2DSlopeX`,
  `Papers.arxiv_2501_13664.radon2DSlopeY`,
  `Papers.arxiv_2501_13664.radon2D_eq_sqrt_mul_radon2DSlopeX`,
  `Papers.arxiv_2501_13664.radon2D_eq_sqrt_mul_radon2DSlopeY`
* `Papers.arxiv_2501_13664.radon3DZ`, `Papers.arxiv_2501_13664.radon3DY`,
  `Papers.arxiv_2501_13664.radon3DX`,
  `Papers.arxiv_2501_13664.john3DX`, `Papers.arxiv_2501_13664.john3DY`,
  `Papers.arxiv_2501_13664.john3DZ`
* `Papers.arxiv_2501_13664.binDecode`, `Papers.arxiv_2501_13664.binDecodeEquiv`,
  `Papers.arxiv_2501_13664.binDecode_append`
* `Papers.arxiv_2501_13664.discreteLine`, `Papers.arxiv_2501_13664.discreteLine_eq_sum`,
  `Papers.arxiv_2501_13664.discreteLine_eq_sum_floor`,
  `Papers.arxiv_2501_13664.discreteLine_step_bit`,
  `Papers.arxiv_2501_13664.discreteLine_two_mul`,
  `Papers.arxiv_2501_13664.discreteLine_two_mul_add_one`,
  `Papers.arxiv_2501_13664.discreteLine_complement`,
  `Papers.arxiv_2501_13664.discreteLine_unit_step`,
  `Papers.arxiv_2501_13664.discreteLine_monotoneOn`

## Source correspondence

* Section 2, continuous 2D Radon (`\label{eq:radon2D}`, `main.tex:153–162`):
  `radon2D`, `radon2DSlopeX`, `radon2DSlopeY`, `radon2D_eq_sqrt_mul_radon2DSlopeX`,
  `radon2D_eq_sqrt_mul_radon2DSlopeY`.
* Section 2.1, binary decoding $\lambda$ (`main.tex:179`):
  `binDecode`, `binDecodeEquiv`, `binDecode_append`.
* Section 2.1, loose discrete line (`\label{eq:digitalLine}`, `main.tex:182–186`):
  `discreteLine`, `discreteLine_eq_sum`, `discreteLine_eq_sum_floor`, `discreteLine_eq_bitVec`,
  `discreteLine_step_bit`, `discreteLine_complement`, `discreteLine_unit_step`.
* Section 3, continuous 3D Radon (`\label{eq:3DDRTsingle}`,
  `main.tex:257–271`): `radon3DZ`, `radon3DY`, `radon3DX`.
* Section 4, continuous 3D John (`\label{eq:3DDJTsingle}`, `main.tex:498–509`):
  `john3DX`, `john3DY`, `john3DZ` (correcting the printed intercept symbol `d_z` to `d_x` in
  `john3DZ`).

## Formalization Notes

None (minor typographical slip `d_z` for `d_x` in the unnumbered $\mathfrak{J}_z$ display at
`main.tex:508` is resolved in `Papers.arxiv_2501_13664.john3DZ`).
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2501_13664

/-! ### Continuous 2D Radon, 3D Radon, and 3D John Transforms -/

section ContinuousTransforms

/-- Angle-displacement continuous 2D Radon transform of `f : EuclideanSpace ℝ (Fin 2) → ℝ` along
the line $x \cos\theta + y \sin\theta = \rho$, parameterized by arc length `t`. -/
noncomputable def radon2D (f : EuclideanSpace ℝ (Fin 2) → ℝ) (θ ρ : ℝ) : ℝ :=
  ∫ t : ℝ, f (WithLp.toLp 2 ![ρ * Real.cos θ - t * Real.sin θ, ρ * Real.sin θ + t * Real.cos θ])

/-- Definitional formula for `Papers.arxiv_2501_13664.radon2D`. -/
theorem radon2D_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (θ ρ : ℝ) :
    radon2D f θ ρ = ∫ t : ℝ,
      f (WithLp.toLp 2 ![ρ * Real.cos θ - t * Real.sin θ, ρ * Real.sin θ + t * Real.cos θ]) :=
  rfl

@[simp, grind =]
theorem radon2D_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (θ ρ : ℝ) :
    radon2D f θ ρ = ∫ t : ℝ,
      f (WithLp.toLp 2 ![ρ * Real.cos θ - t * Real.sin θ, ρ * Real.sin θ + t * Real.cos θ]) :=
  rfl

/-- Every point on the Radon line parameterized in `Papers.arxiv_2501_13664.radon2D` satisfies
$x \cos\theta + y \sin\theta = \rho$. -/
theorem radon2D_line_eq (θ ρ t : ℝ) :
    (ρ * Real.cos θ - t * Real.sin θ) * Real.cos θ +
        (ρ * Real.sin θ + t * Real.cos θ) * Real.sin θ = ρ := by
  have h := Real.cos_sq_add_sin_sq θ
  linear_combination ρ * h

/-- Continuous 2D Radon transform in $x$-driven slope-displacement parameterization:
`∫ u, f (u, u * s + d)`. -/
noncomputable def radon2DSlopeX (f : EuclideanSpace ℝ (Fin 2) → ℝ) (s d : ℝ) : ℝ :=
  ∫ u : ℝ, f (WithLp.toLp 2 ![u, u * s + d])

/-- Definitional formula for `Papers.arxiv_2501_13664.radon2DSlopeX`. -/
theorem radon2DSlopeX_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (s d : ℝ) :
    radon2DSlopeX f s d = ∫ u : ℝ, f (WithLp.toLp 2 ![u, u * s + d]) :=
  rfl

@[simp, grind =]
theorem radon2DSlopeX_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (s d : ℝ) :
    radon2DSlopeX f s d = ∫ u : ℝ, f (WithLp.toLp 2 ![u, u * s + d]) :=
  rfl

/-- Continuous 2D Radon transform in $y$-driven slope-displacement parameterization:
`∫ u, f (u * s + d, u)`. -/
noncomputable def radon2DSlopeY (f : EuclideanSpace ℝ (Fin 2) → ℝ) (s d : ℝ) : ℝ :=
  ∫ u : ℝ, f (WithLp.toLp 2 ![u * s + d, u])

/-- Definitional formula for `Papers.arxiv_2501_13664.radon2DSlopeY`. -/
theorem radon2DSlopeY_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (s d : ℝ) :
    radon2DSlopeY f s d = ∫ u : ℝ, f (WithLp.toLp 2 ![u * s + d, u]) :=
  rfl

@[simp, grind =]
theorem radon2DSlopeY_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (s d : ℝ) :
    radon2DSlopeY f s d = ∫ u : ℝ, f (WithLp.toLp 2 ![u * s + d, u]) :=
  rfl

/-- Linearity of `radon2DSlopeX` under scalar multiplication. -/
theorem radon2DSlopeX_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (s d : ℝ) :
    radon2DSlopeX (fun p ↦ c * f p) s d = c * radon2DSlopeX f s d := by
  simp only [radon2DSlopeX_apply, integral_const_mul]

/-- Exact arc-length Jacobian relation between `radon2D` and `radon2DSlopeX`: when
`Real.sin θ ≠ 0`, `s = -Real.cos θ / Real.sin θ`, and `d = ρ / Real.sin θ`, we have
`radon2D f θ ρ = √(1 + s ^ 2) * radon2DSlopeX f s d`. -/
theorem radon2D_eq_sqrt_mul_radon2DSlopeX (f : EuclideanSpace ℝ (Fin 2) → ℝ) {θ ρ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    radon2D f θ ρ =
      Real.sqrt (1 + (-Real.cos θ / Real.sin θ) ^ 2) *
        radon2DSlopeX f (-Real.cos θ / Real.sin θ) (ρ / Real.sin θ) := by
  let g : ℝ → ℝ := fun u ↦ f (WithLp.toLp 2 ![u, u * (-Real.cos θ / Real.sin θ) + ρ / Real.sin θ])
  have hcoord : ∀ t : ℝ,
      WithLp.toLp 2 ![ρ * Real.cos θ - t * Real.sin θ, ρ * Real.sin θ + t * Real.cos θ] =
        WithLp.toLp 2 ![ρ * Real.cos θ - t * Real.sin θ,
          (ρ * Real.cos θ - t * Real.sin θ) * (-Real.cos θ / Real.sin θ) + ρ / Real.sin θ] := by
    intro t
    congr 1
    ext i
    fin_cases i
    · rfl
    · have hcs := Real.cos_sq_add_sin_sq θ
      change ρ * Real.sin θ + t * Real.cos θ =
        (ρ * Real.cos θ - t * Real.sin θ) * (-Real.cos θ / Real.sin θ) + ρ / Real.sin θ
      field_simp [hsin]
      linear_combination ρ * hcs
  have h1 : radon2D f θ ρ = ∫ t : ℝ, g (-Real.sin θ * t + ρ * Real.cos θ) := by
    rw [radon2D_apply]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [hcoord t]
    congr 2
    ext i
    fin_cases i
    · change ρ * Real.cos θ - t * Real.sin θ = -(Real.sin θ) * t + ρ * Real.cos θ
      ring
    · change (ρ * Real.cos θ - t * Real.sin θ) * (-Real.cos θ / Real.sin θ) + ρ / Real.sin θ =
        (-(Real.sin θ) * t + ρ * Real.cos θ) * (-Real.cos θ / Real.sin θ) + ρ / Real.sin θ
      ring
  have hshift : (∫ t : ℝ, g (-Real.sin θ * t + ρ * Real.cos θ)) =
      ∫ t : ℝ, g (-Real.sin θ * t) := by
    have ha : ∀ t : ℝ, -Real.sin θ * (t + ρ * Real.cos θ / Real.sin θ) + ρ * Real.cos θ =
        -Real.sin θ * t := by
      intro t
      field_simp [hsin]
      ring
    rw [← integral_add_right_eq_self
      (fun t : ℝ ↦ g (-Real.sin θ * t + ρ * Real.cos θ)) (ρ * Real.cos θ / Real.sin θ)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [ha t]
  have hscale : (∫ t : ℝ, g (-Real.sin θ * t)) = |(-Real.sin θ)⁻¹| * ∫ u : ℝ, g u := by
    simpa [smul_eq_mul] using Measure.integral_comp_mul_left g (-Real.sin θ)
  have hjac : |(-Real.sin θ)⁻¹| = Real.sqrt (1 + (-Real.cos θ / Real.sin θ) ^ 2) := by
    have htrig : 1 + (-Real.cos θ / Real.sin θ) ^ 2 = (Real.sin θ)⁻¹ ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      field_simp [hsin]
      linarith
    rw [htrig, Real.sqrt_sq_eq_abs, inv_neg, abs_neg]
  rw [h1, hshift, hscale, hjac, radon2DSlopeX_apply]

/-- Exact arc-length Jacobian relation between `radon2D` and `radon2DSlopeY`: when
`Real.cos θ ≠ 0`, `s = -Real.sin θ / Real.cos θ`, and `d = ρ / Real.cos θ`, we have
`radon2D f θ ρ = √(1 + s ^ 2) * radon2DSlopeY f s d`. -/
theorem radon2D_eq_sqrt_mul_radon2DSlopeY (f : EuclideanSpace ℝ (Fin 2) → ℝ) {θ ρ : ℝ}
    (hcos : Real.cos θ ≠ 0) :
    radon2D f θ ρ =
      Real.sqrt (1 + (-Real.sin θ / Real.cos θ) ^ 2) *
        radon2DSlopeY f (-Real.sin θ / Real.cos θ) (ρ / Real.cos θ) := by
  let g : ℝ → ℝ := fun u ↦ f (WithLp.toLp 2 ![u * (-Real.sin θ / Real.cos θ) + ρ / Real.cos θ, u])
  have hcoord : ∀ t : ℝ,
      WithLp.toLp 2 ![ρ * Real.cos θ - t * Real.sin θ, ρ * Real.sin θ + t * Real.cos θ] =
        WithLp.toLp 2 ![(ρ * Real.sin θ + t * Real.cos θ) * (-Real.sin θ / Real.cos θ) +
          ρ / Real.cos θ, ρ * Real.sin θ + t * Real.cos θ] := by
    intro t
    congr 1
    ext i
    fin_cases i
    · have hcs := Real.cos_sq_add_sin_sq θ
      change ρ * Real.cos θ - t * Real.sin θ =
        (ρ * Real.sin θ + t * Real.cos θ) * (-Real.sin θ / Real.cos θ) + ρ / Real.cos θ
      field_simp [hcos]
      linear_combination ρ * hcs
    · rfl
  have h1 : radon2D f θ ρ = ∫ t : ℝ, g (Real.cos θ * t + ρ * Real.sin θ) := by
    rw [radon2D_apply]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [hcoord t]
    congr 2
    ext i
    fin_cases i
    · change (ρ * Real.sin θ + t * Real.cos θ) * (-Real.sin θ / Real.cos θ) + ρ / Real.cos θ =
        (Real.cos θ * t + ρ * Real.sin θ) * (-Real.sin θ / Real.cos θ) + ρ / Real.cos θ
      ring
    · change ρ * Real.sin θ + t * Real.cos θ = Real.cos θ * t + ρ * Real.sin θ
      ring
  have hshift : (∫ t : ℝ, g (Real.cos θ * t + ρ * Real.sin θ)) =
      ∫ t : ℝ, g (Real.cos θ * t) := by
    have ha : ∀ t : ℝ, Real.cos θ * (t + -(ρ * Real.sin θ / Real.cos θ)) + ρ * Real.sin θ =
        Real.cos θ * t := by
      intro t
      field_simp [hcos]
      ring
    rw [← integral_add_right_eq_self
      (fun t : ℝ ↦ g (Real.cos θ * t + ρ * Real.sin θ)) (-(ρ * Real.sin θ / Real.cos θ))]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [ha t]
  have hscale : (∫ t : ℝ, g (Real.cos θ * t)) = |(Real.cos θ)⁻¹| * ∫ u : ℝ, g u := by
    simpa [smul_eq_mul] using Measure.integral_comp_mul_left g (Real.cos θ)
  have hjac : |(Real.cos θ)⁻¹| = Real.sqrt (1 + (-Real.sin θ / Real.cos θ) ^ 2) := by
    have htrig : 1 + (-Real.sin θ / Real.cos θ) ^ 2 = (Real.cos θ)⁻¹ ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      field_simp [hcos]
      linarith
    rw [htrig, Real.sqrt_sq_eq_abs]
  rw [h1, hshift, hscale, hjac, radon2DSlopeY_apply]

/-- Continuous 3D Radon transform of `f : EuclideanSpace ℝ (Fin 3) → ℝ` over $z$-normal planes
$z = u_x s_x + u_y s_y + d$. -/
noncomputable def radon3DZ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1, p.2, p.1 * s₁ + p.2 * s₂ + d])

/-- Definitional formula for `Papers.arxiv_2501_13664.radon3DZ`. -/
theorem radon3DZ_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) :
    radon3DZ f s₁ s₂ d = ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1, p.2, p.1 * s₁ + p.2 * s₂ + d]) :=
  rfl

@[simp, grind =]
theorem radon3DZ_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) :
    radon3DZ f s₁ s₂ d = ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1, p.2, p.1 * s₁ + p.2 * s₂ + d]) :=
  rfl

/-- Continuous 3D Radon transform over $y$-normal planes $y = u_x s_x + u_z s_z + d$. -/
noncomputable def radon3DY (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1, p.1 * s₁ + p.2 * s₂ + d, p.2])

/-- Definitional formula for `Papers.arxiv_2501_13664.radon3DY`. -/
theorem radon3DY_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) :
    radon3DY f s₁ s₂ d = ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1, p.1 * s₁ + p.2 * s₂ + d, p.2]) :=
  rfl

@[simp, grind =]
theorem radon3DY_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) :
    radon3DY f s₁ s₂ d = ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1, p.1 * s₁ + p.2 * s₂ + d, p.2]) :=
  rfl

/-- Continuous 3D Radon transform over $x$-normal planes $x = u_y s_y + u_z s_z + d$. -/
noncomputable def radon3DX (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1 * s₁ + p.2 * s₂ + d, p.1, p.2])

/-- Definitional formula for `Papers.arxiv_2501_13664.radon3DX`. -/
theorem radon3DX_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) :
    radon3DX f s₁ s₂ d = ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1 * s₁ + p.2 * s₂ + d, p.1, p.2]) :=
  rfl

@[simp, grind =]
theorem radon3DX_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) :
    radon3DX f s₁ s₂ d = ∫ p : ℝ × ℝ, f (WithLp.toLp 2 ![p.1 * s₁ + p.2 * s₂ + d, p.1, p.2]) :=
  rfl

/-- Permutation invariance relating `radon3DY` to `radon3DZ` under swapping the `y` and `z`
axes. -/
theorem radon3DY_eq_radon3DZ_swapYZ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) :
    radon3DY f s₁ s₂ d =
      radon3DZ (fun v ↦ f (WithLp.toLp 2 ![v 0, v 2, v 1])) s₁ s₂ d := by
  simp only [radon3DY_apply, radon3DZ_apply]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  rfl

/-- Permutation invariance relating `radon3DX` to `radon3DZ` under cyclic coordinate shift. -/
theorem radon3DX_eq_radon3DZ_cycle (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d : ℝ) :
    radon3DX f s₁ s₂ d =
      radon3DZ (fun v ↦ f (WithLp.toLp 2 ![v 2, v 0, v 1])) s₁ s₂ d := by
  simp only [radon3DX_apply, radon3DZ_apply]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  rfl

/-- Continuous 3D John (X-ray) transform along $x$-driven lines
$u \mapsto (u, s_1 u + d_1, s_2 u + d_2)$. -/
noncomputable def john3DX (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) : ℝ :=
  ∫ u : ℝ, f (WithLp.toLp 2 ![u, s₁ * u + d₁, s₂ * u + d₂])

/-- Definitional formula for `Papers.arxiv_2501_13664.john3DX`. -/
theorem john3DX_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) :
    john3DX f s₁ s₂ d₁ d₂ = ∫ u : ℝ, f (WithLp.toLp 2 ![u, s₁ * u + d₁, s₂ * u + d₂]) :=
  rfl

@[simp, grind =]
theorem john3DX_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) :
    john3DX f s₁ s₂ d₁ d₂ = ∫ u : ℝ, f (WithLp.toLp 2 ![u, s₁ * u + d₁, s₂ * u + d₂]) :=
  rfl

/-- Continuous 3D John (X-ray) transform along $y$-driven lines
$u \mapsto (s_1 u + d_1, u, s_2 u + d_2)$. -/
noncomputable def john3DY (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) : ℝ :=
  ∫ u : ℝ, f (WithLp.toLp 2 ![s₁ * u + d₁, u, s₂ * u + d₂])

/-- Definitional formula for `Papers.arxiv_2501_13664.john3DY`. -/
theorem john3DY_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) :
    john3DY f s₁ s₂ d₁ d₂ = ∫ u : ℝ, f (WithLp.toLp 2 ![s₁ * u + d₁, u, s₂ * u + d₂]) :=
  rfl

@[simp, grind =]
theorem john3DY_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) :
    john3DY f s₁ s₂ d₁ d₂ = ∫ u : ℝ, f (WithLp.toLp 2 ![s₁ * u + d₁, u, s₂ * u + d₂]) :=
  rfl

/-- Continuous 3D John (X-ray) transform along $z$-driven lines
$u \mapsto (s_1 u + d_1, s_2 u + d_2, u)$. -/
noncomputable def john3DZ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) : ℝ :=
  ∫ u : ℝ, f (WithLp.toLp 2 ![s₁ * u + d₁, s₂ * u + d₂, u])

/-- Definitional formula for `Papers.arxiv_2501_13664.john3DZ`. -/
theorem john3DZ_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) :
    john3DZ f s₁ s₂ d₁ d₂ = ∫ u : ℝ, f (WithLp.toLp 2 ![s₁ * u + d₁, s₂ * u + d₂, u]) :=
  rfl

@[simp, grind =]
theorem john3DZ_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) :
    john3DZ f s₁ s₂ d₁ d₂ = ∫ u : ℝ, f (WithLp.toLp 2 ![s₁ * u + d₁, s₂ * u + d₂, u]) :=
  rfl

/-- In dimension 2 (lifting `g : ℝ² → ℝ` independently of `z` to `ℝ³ → ℝ`), `john3DX` coincides
with `radon2DSlopeX`. -/
theorem john3DX_lift2D (g : EuclideanSpace ℝ (Fin 2) → ℝ) (s₁ s₂ d₁ d₂ : ℝ) :
    john3DX (fun v ↦ g (WithLp.toLp 2 ![v 0, v 1])) s₁ s₂ d₁ d₂ =
      radon2DSlopeX g s₁ d₁ := by
  simp only [john3DX_apply, radon2DSlopeX_apply]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp [mul_comm]

end ContinuousTransforms

/-! ### Binary Decoding $\lambda$ and Dyadic Splitting -/

section BinaryDecoding

private theorem sum_fin_bit_two_pow_lt {n : ℕ} (u : Fin n → Fin 2) :
    ∑ i : Fin n, (u i : ℕ) * 2 ^ (i : ℕ) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (u 0 : ℕ) ≤ 1 := Nat.le_of_lt_succ (u 0).isLt
    have h0val : (0 : Fin (n + 1)).val = 0 := rfl
    have hpow0 : (2 : ℕ) ^ (0 : Fin (n + 1)).val = 1 := by rw [h0val, pow_zero]
    have htail : ∑ i : Fin n, (u i.succ : ℕ) * 2 ^ (i.succ : ℕ) =
        2 * ∑ i : Fin n, (u i.succ : ℕ) * 2 ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ']
      ring
    have hrec := ih (fun i ↦ u i.succ)
    rw [hpow0, mul_one, htail, pow_succ']
    omega

/-- Binary-to-decimal decoding $\lambda(u_0, \dots, u_{n-1}) = \sum_{i=0}^{n-1} u_i \cdot 2^i$
with least significant bit `u 0`. -/
def binDecode (n : ℕ) (u : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (u i : ℕ) * 2 ^ (i : ℕ)

/-- Definitional formula for `Papers.arxiv_2501_13664.binDecode`. -/
theorem binDecode_def (n : ℕ) (u : Fin n → Fin 2) :
    binDecode n u = ∑ i : Fin n, (u i : ℕ) * 2 ^ (i : ℕ) :=
  rfl

@[grind =]
theorem binDecode_apply (n : ℕ) (u : Fin n → Fin 2) :
    binDecode n u = ∑ i : Fin n, (u i : ℕ) * 2 ^ (i : ℕ) :=
  rfl

/-- Strict upper bound `binDecode n u < 2 ^ n`. -/
theorem binDecode_lt (n : ℕ) (u : Fin n → Fin 2) : binDecode n u < 2 ^ n :=
  sum_fin_bit_two_pow_lt u

@[simp]
theorem binDecode_zero (u : Fin 0 → Fin 2) : binDecode 0 u = 0 := by
  simp [binDecode_apply]

/-- Splitting `binDecode (n + 1)` at the least significant bit `u 0`. -/
theorem binDecode_succ (n : ℕ) (u : Fin (n + 1) → Fin 2) :
    binDecode (n + 1) u = (u 0 : ℕ) + 2 * binDecode n (fun i ↦ u i.succ) := by
  rw [binDecode_apply, Fin.sum_univ_succ, binDecode_apply, Finset.mul_sum]
  have h0val : (0 : Fin (n + 1)).val = 0 := rfl
  rw [h0val, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.val_succ, pow_succ']
  ring

/-- Splitting `binDecode (m + k)` at the `m`-bit prefix and `k`-bit suffix:
$\lambda(\mathbf{u}, \mathbf{v}) = \lambda(\mathbf{u}) + 2^m \lambda(\mathbf{v})$. -/
theorem binDecode_append (m k : ℕ) (u : Fin (m + k) → Fin 2) :
    binDecode (m + k) u =
      binDecode m (fun i ↦ u (Fin.castAdd k i)) +
        2 ^ m * binDecode k (fun j ↦ u (Fin.natAdd m j)) := by
  rw [binDecode_apply, Fin.sum_univ_add, binDecode_apply, binDecode_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.val_natAdd, pow_add]
  ring

/-- Extracting the `i`-th bit of `binDecode n u`. -/
@[simp]
theorem testBit_binDecode {n : ℕ} (u : Fin n → Fin 2) (i : ℕ) :
    (binDecode n u).testBit i = if h : i < n then decide ((u ⟨i, h⟩ : ℕ) = 1) else false := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [binDecode_succ]
    cases i with
    | zero =>
      have h0 : (u 0 : ℕ) < 2 := (u 0).isLt
      have h01 : (u 0 : ℕ) = 0 ∨ (u 0 : ℕ) = 1 := by omega
      simp only [Nat.testBit_zero, Nat.add_mul_mod_self_left, Nat.zero_lt_succ, ↓reduceDIte,
        Fin.zero_eta]
      rcases h01 with h | h <;> simp [h]
    | succ i =>
      have h0 : (u 0 : ℕ) < 2 := (u 0).isLt
      have hdiv : ((u 0 : ℕ) + 2 * binDecode n (fun j ↦ u j.succ)) / 2 =
          binDecode n (fun j ↦ u j.succ) := by omega
      rw [Nat.testBit_succ, hdiv, ih]
      by_cases hi : i < n
      · have his : i + 1 < n + 1 := by omega
        simp [hi, his]
      · have his : ¬ (i + 1 < n + 1) := by omega
        simp [hi, his]

/-- Canonical bijection `(Fin n → Fin 2) ≃ Fin (2 ^ n)` via `binDecode n`. -/
def binDecodeEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Fin (2 ^ n) where
  toFun u := ⟨binDecode n u, binDecode_lt n u⟩
  invFun k i := ⟨if k.1.testBit i.1 then 1 else 0, by split_ifs <;> omega⟩
  left_inv u := by
    ext i
    simp only [testBit_binDecode, i.isLt, ↓reduceDIte]
    have hi : (u i : ℕ) < 2 := (u i).isLt
    have h01 : (u i : ℕ) = 0 ∨ (u i : ℕ) = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  right_inv k := by
    ext
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [testBit_binDecode]
    by_cases hi : i < n
    · simp only [hi, ↓reduceDIte]
      by_cases hb : k.1.testBit i = true
      · simp [hb]
      · have hbf : k.1.testBit i = false := Bool.eq_false_iff.mpr hb
        simp [hbf]
    · simp only [hi, ↓reduceDIte]
      symm
      exact Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))

@[simp]
theorem binDecodeEquiv_apply (n : ℕ) (u : Fin n → Fin 2) :
    (binDecodeEquiv n u : ℕ) = binDecode n u :=
  rfl

@[simp]
theorem binDecodeEquiv_symm_testBit (n : ℕ) (k : Fin (2 ^ n)) (i : Fin n) :
    ((binDecodeEquiv n).symm k i : ℕ) = if k.1.testBit i.1 then 1 else 0 :=
  rfl

/-- Dyadic splitting bijection `Fin (2 ^ (m + k)) ≃ Fin (2 ^ m) × Fin (2 ^ k)` sending `x`
to `(x % 2 ^ m, x / 2 ^ m)` and `(u, v)` to `u + 2 ^ m * v`. -/
def dyadicSplitEquiv (m k : ℕ) : Fin (2 ^ (m + k)) ≃ Fin (2 ^ m) × Fin (2 ^ k) where
  toFun x :=
    (⟨x.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
     ⟨x.1 / 2 ^ m, by
       have hx : x.1 < 2 ^ m * 2 ^ k := by simpa [pow_add] using x.isLt
       exact Nat.div_lt_of_lt_mul hx⟩)
  invFun uv := ⟨uv.1.1 + 2 ^ m * uv.2.1, by
    have h1 : uv.1.1 < 2 ^ m := uv.1.isLt
    have h2 : uv.2.1 + 1 ≤ 2 ^ k := uv.2.isLt
    have hmul : 2 ^ m * (uv.2.1 + 1) ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_left _ h2
    rw [pow_add]
    nlinarith⟩
  left_inv x := by
    ext
    simp only
    rw [add_comm, Nat.div_add_mod]
  right_inv uv := by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have h1 : uv.1.1 < 2 ^ m := uv.1.isLt
    ext <;> simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h1]

@[simp]
theorem dyadicSplitEquiv_symm_val (m k : ℕ) (u : Fin (2 ^ m)) (v : Fin (2 ^ k)) :
    ((dyadicSplitEquiv m k).symm (u, v) : ℕ) = u.1 + 2 ^ m * v.1 :=
  rfl

@[simp]
theorem dyadicSplitEquiv_fst_val (m k : ℕ) (x : Fin (2 ^ (m + k))) :
    ((dyadicSplitEquiv m k x).1 : ℕ) = x.1 % 2 ^ m :=
  rfl

@[simp]
theorem dyadicSplitEquiv_snd_val (m k : ℕ) (x : Fin (2 ^ (m + k))) :
    ((dyadicSplitEquiv m k x).2 : ℕ) = x.1 / 2 ^ m :=
  rfl

end BinaryDecoding

/-! ### Loose Discrete Lines $l^n_s(u)$ -/

section DiscreteLines

/-- Recursive definition of the $n$-scale loose discrete line $l^n_s(u)$ at integer slope
parameter `s` and horizontal coordinate `u`:
$l^0_s(u) = 0$ and $l^{n+1}_s(u) = l^n_{\lfloor s/2 \rfloor}(u) + u_n \lfloor (s+1)/2 \rfloor$. -/
def discreteLine : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, s, u => discreteLine n (s / 2) u + (if u.testBit n then (s + 1) / 2 else 0)

/-- Base case `discreteLine 0 s u = 0`. -/
@[simp, grind =]
theorem discreteLine_zero (s u : ℕ) : discreteLine 0 s u = 0 :=
  rfl

/-- Recursive step for `Papers.arxiv_2501_13664.discreteLine`. -/
@[simp, grind =]
theorem discreteLine_succ (n s u : ℕ) :
    discreteLine (n + 1) s u =
      discreteLine n (s / 2) u + (if u.testBit n then (s + 1) / 2 else 0) :=
  rfl

/-- Function-level unfolding of `Papers.arxiv_2501_13664.discreteLine`. -/
theorem discreteLine_def (n s : ℕ) :
    discreteLine n s = fun u ↦ match n with
      | 0 => 0
      | k + 1 => discreteLine k (s / 2) u + (if u.testBit k then (s + 1) / 2 else 0) := by
  funext u
  cases n <;> rfl

/-- Only the lower `n` bits of `u` affect `discreteLine n s u`. -/
theorem discreteLine_mod_two_pow (n s u : ℕ) :
    discreteLine n s (u % 2 ^ n) = discreteLine n s u := by
  induction n generalizing s u with
  | zero => simp
  | succ n ih =>
    have hbit : (u % 2 ^ (n + 1)).testBit n = u.testBit n := by
      simp [Nat.testBit_mod_two_pow]
    have hlow : (u % 2 ^ (n + 1)) % 2 ^ n = u % 2 ^ n := by
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ n))]
    rw [discreteLine_succ, discreteLine_succ, hbit, ← ih (s / 2) (u % 2 ^ (n + 1)), hlow, ih]

/-- Adding a multiple of `2 ^ n` to `u` does not change `discreteLine n s u`. -/
theorem discreteLine_add_two_pow_mul (n s u k : ℕ) :
    discreteLine n s (u + 2 ^ n * k) = discreteLine n s u := by
  rw [← discreteLine_mod_two_pow, Nat.add_mul_mod_self_left, discreteLine_mod_two_pow]

/-- Closed-form finite-sum expression for `discreteLine`:
$l^n_s(u) = \sum_{i=0}^{n-1} u_{n-1-i} \lfloor (s / 2^i + 1) / 2 \rfloor$. -/
theorem discreteLine_eq_sum (n s u : ℕ) :
    discreteLine n s u =
      ∑ i : Fin n, (if u.testBit (n - 1 - i.1) then (s / 2 ^ i.1 + 1) / 2 else 0) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [discreteLine_succ, Fin.sum_univ_succ, ih (s / 2)]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, pow_zero, Nat.div_one,
      Fin.val_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : n - 1 - i.1 = n - (i.1 + 1) := by omega
    rw [hsub, Nat.div_div_eq_div_mul, ← pow_succ']

/-- Exact equality between real-rational floor $\lfloor (s / 2^i + 1) / 2 \rfloor$ and
natural-number division `(s / 2 ^ i + 1) / 2`. -/
theorem floor_div_two_pow_add_one_div_two (s i : ℕ) :
    Int.floor (((s : ℝ) / (2 : ℝ) ^ i + 1) / 2) = (((s / 2 ^ i + 1) / 2 : ℕ) : ℤ) := by
  have h1 : (((s / 2 ^ i : ℕ) : ℤ) : ℝ) ≤ (s : ℝ) / (2 : ℝ) ^ i := by
    have hdiv : (s / 2 ^ i) * 2 ^ i ≤ s := Nat.div_mul_le_self s (2 ^ i)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    rw [le_div_iff₀ hpos]
    exact_mod_cast hdiv
  have h2 : (s : ℝ) / (2 : ℝ) ^ i < (((s / 2 ^ i : ℕ) : ℝ) + 1) := by
    have hdiv : s < (s / 2 ^ i + 1) * 2 ^ i := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ s (Nat.two_pow_pos i)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    rw [div_lt_iff₀ hpos]
    exact_mod_cast hdiv
  apply Int.floor_eq_iff.mpr
  constructor
  · have hq : 2 * ((s / 2 ^ i + 1) / 2) ≤ s / 2 ^ i + 1 := Nat.mul_div_le _ 2
    have hqR : (2 : ℝ) * (((s / 2 ^ i + 1) / 2 : ℕ) : ℝ) ≤ ((s / 2 ^ i : ℕ) : ℝ) + 1 := by
      exact_mod_cast hq
    simp only [Int.cast_natCast] at h1 ⊢
    linarith
  · have hr : s / 2 ^ i + 1 ≤ 2 * ((s / 2 ^ i + 1) / 2) + 1 := by omega
    have hrR : ((s / 2 ^ i : ℕ) : ℝ) + 1 ≤ 2 * (((s / 2 ^ i + 1) / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hr
    simp only [Int.cast_natCast]
    linarith

/-- Real-floor closed-form identity for `discreteLine n s u`:
$l^n_s(u) = \sum_{i=0}^{n-1} u_{n-1-i} \lfloor (\frac{s}{2^i} + 1) / 2 \rfloor$. -/
theorem discreteLine_eq_sum_floor (n s u : ℕ) :
    (discreteLine n s u : ℤ) =
      ∑ i : Fin n,
        (if u.testBit (n - 1 - i.1) then Int.floor (((s : ℝ) / (2 : ℝ) ^ i.1 + 1) / 2) else 0) := by
  rw [discreteLine_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact (floor_div_two_pow_add_one_div_two s i.1).symm
  · rfl

/-- Bit-vector formulation of `discreteLine` matching $l^n_s(u_0, \dots, u_{n-1})$. -/
theorem discreteLine_eq_bitVec (n s : ℕ) (u : Fin n → Fin 2) :
    discreteLine n s (binDecode n u) =
      ∑ i : Fin n, (u ⟨n - 1 - i.1, by omega⟩ : ℕ) * ((s / 2 ^ i.1 + 1) / 2) := by
  rw [discreteLine_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [testBit_binDecode]
  have hlt : n - 1 - i.1 < n := by omega
  simp only [hlt, ↓reduceDIte]
  have hb : (u ⟨n - 1 - i.1, hlt⟩ : ℕ) < 2 := (u ⟨n - 1 - i.1, hlt⟩).isLt
  have h01 : (u ⟨n - 1 - i.1, hlt⟩ : ℕ) = 0 ∨ (u ⟨n - 1 - i.1, hlt⟩ : ℕ) = 1 := by omega
  rcases h01 with h | h <;> simp [h]

/-- Fundamental stage-update identity for `discreteLine`: appending bit `v ∈ {0, 1}` as MSB of `u`
and prepending bit `b ∈ {0, 1}` as LSB of `s = b + 2 * σ` increments the line by `v * (b + σ)`. -/
theorem discreteLine_step_bit (m b σ u v : ℕ) (hb : b < 2) (hv : v < 2) (hu : u < 2 ^ m) :
    discreteLine (m + 1) (b + 2 * σ) (u + 2 ^ m * v) =
      discreteLine m σ u + v * (b + σ) := by
  rw [discreteLine_succ]
  have hdiv : (b + 2 * σ) / 2 = σ := by omega
  have hdiv1 : (b + 2 * σ + 1) / 2 = b + σ := by omega
  have hv01 : v = 0 ∨ v = 1 := by omega
  have hbit : (u + 2 ^ m * v).testBit m = decide (v = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt hu, zero_add]
    rcases hv01 with rfl | rfl <;> simp
  rw [hdiv, discreteLine_add_two_pow_mul, hbit, hdiv1]
  rcases hv01 with rfl | rfl <;> simp

/-- Even-slope reduction $l^n_{2k}(u) = l^{n-1}_k(u \bmod 2^{n-1}) + k \cdot u_{n-1}$. -/
theorem discreteLine_two_mul {n : ℕ} (hn : 0 < n) (k u : ℕ) :
    discreteLine n (2 * k) u =
      discreteLine (n - 1) k (u % 2 ^ (n - 1)) + (if u.testBit (n - 1) then k else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, discreteLine_succ, Nat.mul_div_right _ (by omega : 0 < 2),
    discreteLine_mod_two_pow]
  have hk : (2 * k + 1) / 2 = k := by omega
  rw [hk]

/-- Odd-slope reduction $l^n_{2k+1}(u) = l^{n-1}_k(u \bmod 2^{n-1}) + (k + 1) \cdot u_{n-1}$. -/
theorem discreteLine_two_mul_add_one {n : ℕ} (hn : 0 < n) (k u : ℕ) :
    discreteLine n (2 * k + 1) u =
      discreteLine (n - 1) k (u % 2 ^ (n - 1)) + (if u.testBit (n - 1) then k + 1 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, discreteLine_succ, discreteLine_mod_two_pow]
  have hk0 : (2 * k + 1) / 2 = k := by omega
  have hk1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hk0, hk1]

/-- Zero-slope line vanishes identically: `l^n_0(u) = 0`. -/
@[simp]
theorem discreteLine_zero_left (n u : ℕ) : discreteLine n 0 u = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Evaluation at the origin `u = 0`: `l^n_s(0) = 0`. -/
@[simp]
theorem discreteLine_zero_right (n s : ℕ) : discreteLine n s 0 = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Right endpoint value when `s < 2 ^ n`: `l^n_s(2^n - 1) = s`. -/
theorem discreteLine_all_ones {n s : ℕ} (hs : s < 2 ^ n) :
    discreteLine n s (2 ^ n - 1) = s := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hs
    simp [hs]
  | succ n ih =>
    rw [discreteLine_succ]
    have hbit : (2 ^ (n + 1) - 1).testBit n = true := by
      rw [Nat.testBit_two_pow_sub_one]
      simp
    have hmod : (2 ^ (n + 1) - 1) % 2 ^ n = 2 ^ n - 1 := by
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have heq : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + 2 ^ n * 1 := by rw [pow_succ']; omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.one_pos)]
    have hs2 : s / 2 < 2 ^ n := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hs)
    rw [hbit, ← discreteLine_mod_two_pow, hmod, ih hs2]
    simp only [↓reduceIte]
    omega

/-- Upper bound `discreteLine n s u ≤ s` whenever `s < 2 ^ n`. -/
theorem discreteLine_le {n s : ℕ} (hs : s < 2 ^ n) (u : ℕ) : discreteLine n s u ≤ s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [discreteLine_succ]
    have hs2 : s / 2 < 2 ^ n := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hs)
    have hih := ih hs2
    split_ifs <;> omega

/-- Strict bound `discreteLine n s u < 2 ^ n` whenever `s < 2 ^ n`. -/
theorem discreteLine_lt {n s : ℕ} (hs : s < 2 ^ n) (u : ℕ) : discreteLine n s u < 2 ^ n :=
  lt_of_le_of_lt (discreteLine_le hs u) hs

/-- Maximal-slope line `s = 2 ^ n - 1` matches the identity `l^n_{2^n - 1}(u) = u` on `u < 2 ^ n`.
-/
theorem discreteLine_two_pow_sub_one_left {n u : ℕ} (hu : u < 2 ^ n) :
    discreteLine n (2 ^ n - 1) u = u := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hu
    simp [hu]
  | succ n ih =>
    rw [discreteLine_succ]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by rw [pow_succ']; omega
    have hdiv1 : (2 ^ (n + 1) - 1 + 1) / 2 = 2 ^ n := by rw [pow_succ']; omega
    have hu' : u % 2 ^ n < 2 ^ n := Nat.mod_lt _ hpos
    rw [hdiv, hdiv1, ← discreteLine_mod_two_pow, ih hu']
    by_cases hbit : u.testBit n = true
    · have hge : 2 ^ n ≤ u := Nat.ge_two_pow_of_testBit hbit
      have hmod : u % 2 ^ n = u - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by rw [pow_succ'] at hu; omega)]
      simp [hbit, hmod, hge]
    · have hfl : u.testBit n = false := Bool.eq_false_iff.mpr hbit
      have hlt : u < 2 ^ n := by
        by_contra! hge
        have hu_eq : u = (u - 2 ^ n) + 2 ^ n * 1 := by omega
        have hd : u / 2 ^ n = 1 := by
          rw [hu_eq, Nat.add_mul_div_left _ _ hpos,
            Nat.div_eq_of_lt (by rw [pow_succ'] at hu; omega), zero_add]
        have hbt : u.testBit n = true := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]
          simp
        exact hbit hbt
      simp [hfl, Nat.mod_eq_of_lt hlt]

/-- Complement symmetry $l^n_s(2^n - 1 - u) = s - l^n_s(u)$ for `s < 2 ^ n` and `u < 2 ^ n`. -/
theorem discreteLine_complement {n s u : ℕ} (hs : s < 2 ^ n) (hu : u < 2 ^ n) :
    discreteLine n s (2 ^ n - 1 - u) = s - discreteLine n s u := by
  induction n generalizing s u with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hs hu
    simp [hs, hu]
  | succ n ih =>
    let u' := u % 2 ^ n
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hu' : u' < 2 ^ n := Nat.mod_lt _ hpos
    have hs2 : s / 2 < 2 ^ n := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hs)
    have hle : discreteLine n (s / 2) u' ≤ s / 2 := discreteLine_le hs2 u'
    rw [pow_succ'] at hu
    by_cases hlt : u < 2 ^ n
    · have hu'_eq : u' = u := Nat.mod_eq_of_lt hlt
      have hbit_u : u.testBit n = false := Nat.testBit_eq_false_of_lt hlt
      have hcomp_eq : 2 ^ (n + 1) - 1 - u = (2 ^ n - 1 - u) + 2 ^ n * 1 := by
        rw [pow_succ']; omega
      have hbit_c : (2 ^ (n + 1) - 1 - u).testBit n = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hcomp_eq, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt (by omega : 2 ^ n - 1 - u < 2 ^ n)]
        simp
      rw [discreteLine_succ, discreteLine_succ, hbit_u, hbit_c, hcomp_eq,
        discreteLine_add_two_pow_mul, ih hs2 hlt]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hle_u : discreteLine n (s / 2) u ≤ s / 2 := hu'_eq ▸ hle
      omega
    · have hge : 2 ^ n ≤ u := Nat.le_of_not_lt hlt
      have hu'_eq : u' = u - 2 ^ n := by
        rw [← Nat.mod_eq_of_lt (by omega : u - 2 ^ n < 2 ^ n)]
        exact Nat.mod_eq_sub_mod hge
      have hdiv_u : u / 2 ^ n = 1 := by
        have hueq : u = (u - 2 ^ n) + 2 ^ n * 1 := by omega
        rw [hueq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega : u - 2 ^ n < 2 ^ n),
          zero_add]
      have hbit_u : u.testBit n = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_u]
        simp
      have hcomp_lt : 2 ^ (n + 1) - 1 - u < 2 ^ n := by rw [pow_succ']; omega
      have hbit_c : (2 ^ (n + 1) - 1 - u).testBit n = false :=
        Nat.testBit_eq_false_of_lt hcomp_lt
      have hcomp_eq : 2 ^ (n + 1) - 1 - u = 2 ^ n - 1 - u' := by
        rw [hu'_eq, pow_succ']; omega
      rw [discreteLine_succ, discreteLine_succ, hbit_u, hbit_c, hcomp_eq,
        ← discreteLine_mod_two_pow n (s / 2) u]
      change discreteLine n (s / 2) (2 ^ n - 1 - u') + 0 =
        s - (discreteLine n (s / 2) u' + (s + 1) / 2)
      rw [ih hs2 hu']
      omega

/-- Unit-step increment property: consecutive points on $l^n_s$ differ by `0` or `1` when
`s < 2 ^ n` and `u + 1 < 2 ^ n`. -/
theorem discreteLine_unit_step {n s u : ℕ} (hs : s < 2 ^ n) (hu : u + 1 < 2 ^ n) :
    discreteLine n s (u + 1) = discreteLine n s u ∨
      discreteLine n s (u + 1) = discreteLine n s u + 1 := by
  induction n generalizing s u with
  | zero =>
    simp only [pow_zero] at hu
    omega
  | succ n ih =>
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hs2 : s / 2 < 2 ^ n := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hs)
    rw [pow_succ'] at hu
    rcases lt_trichotomy (u + 1) (2 ^ n) with h1 | h1 | h1
    · have hb1 : (u + 1).testBit n = false := Nat.testBit_eq_false_of_lt h1
      have hb0 : u.testBit n = false := Nat.testBit_eq_false_of_lt (by omega)
      simp only [discreteLine_succ, hb1, hb0, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih hs2 h1
    · have hu_eq : u = 2 ^ n - 1 := by omega
      have hb0 : u.testBit n = false := Nat.testBit_eq_false_of_lt (by omega)
      have hb1 : (u + 1).testBit n = true := by
        rw [h1, Nat.testBit_two_pow_self]
      rw [discreteLine_succ, discreteLine_succ, hb0, hb1]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hzero : discreteLine n (s / 2) (u + 1) = 0 := by
        rw [h1, ← discreteLine_mod_two_pow, Nat.mod_self, discreteLine_zero_right]
      rw [hzero, hu_eq, discreteLine_all_ones hs2, zero_add]
      omega
    · have hge : 2 ^ n ≤ u := by omega
      let u' := u - 2 ^ n
      have hu'_lt : u' + 1 < 2 ^ n := by omega
      have hu_eq : u = u' + 2 ^ n * 1 := by omega
      have hu1_eq : u + 1 = (u' + 1) + 2 ^ n * 1 := by omega
      have hb0 : u.testBit n = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hu_eq, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt (by omega : u' < 2 ^ n)]
        simp
      have hb1 : (u + 1).testBit n = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hu1_eq, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt hu'_lt]
        simp
      rw [discreteLine_succ, discreteLine_succ, hb0, hb1]
      simp only [↓reduceIte]
      rw [hu1_eq, hu_eq, discreteLine_add_two_pow_mul, discreteLine_add_two_pow_mul]
      rcases ih hs2 hu'_lt with h | h <;> [left; right] <;> omega

/-- Monotonicity of `discreteLine n s` on `{u | u < 2 ^ n}` when `s < 2 ^ n`. -/
theorem discreteLine_monotoneOn {n s : ℕ} (hs : s < 2 ^ n) :
    MonotoneOn (discreteLine n s) {u | u < 2 ^ n} := by
  intro a ha b hb hab
  have hstep : ∀ k : ℕ, a + k < 2 ^ n → discreteLine n s a ≤ discreteLine n s (a + k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ihk =>
      have hk1 : a + k < 2 ^ n := by omega
      have hunit := discreteLine_unit_step hs (by omega : a + k + 1 < 2 ^ n)
      have hle : discreteLine n s (a + k) ≤ discreteLine n s (a + k + 1) := by
        rcases hunit with h | h <;> omega
      exact (ihk hk1).trans hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact hstep k hb

end DiscreteLines

end Papers.arxiv_2501_13664
