module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_10199.Projectors

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Source Discrepancy Counterexamples and Repaired Results (`arXiv:2502.10199`)

Formalization of counterexamples and sharp repaired theorems for the two mathematical
discrepancies identified in the compiled LaTeX source of Andrieu and Sanz-Serna ("On the
unconventional Hug integrator", `arXiv:2502.10199`):

## Main declarations

- `ellipseMu`, `ellipsePointVec`, `ellipseTangentVec`, `printedEllipseUnitNormal`,
  `repairedEllipseUnitNormal`: angular parameterization of the bivariate Gaussian level ellipse
  `f(x) = -a x₁² - b x₂² = -1` (`§3.4`, `\eqref{eq:mu}`).
- `erratum_unit_normal_counterexample`: exhibits at `a = 1, b = 4, φ = π / 4` that the printed
  unit normal `n(φ) = μ⁻¹/² [a¹/² cos φ, -b¹/² sin φ]ᵀ` is neither orthogonal to `t(φ)` nor in
  the normal subspace `𝒩(x(φ))`.
- `repaired_unit_normal_orthonormal_and_mem_normalSubspace`: proves for all `a, b > 0` and
  `φ : ℝ` that `n(φ) = μ⁻¹/² [a¹/² cos φ, b¹/² sin φ]ᵀ` is unit-length, orthogonal to `t(φ)`, and
  lies in `𝒩(x(φ))`.
- `printedSphereTailProb`, `repairedSphereTailProb`: marginal tail probability formulas for
  `|uᵀ v| ≥ h` when `v` is uniform on the unit sphere in `ℝⁿ` (`§4`).
- `erratum_sphere_tail_prob_counterexample`: exhibits at `n = 3, h = 1 / 2` that the printed
  exponent `(n - 2) / 2` violates `|uᵀ v| ~ U(0, 1)` (`ℙ(|uᵀ v| ≥ 1/2) = 1/2`), whereas the
  repaired exponent `(n - 3) / 2` matches `1/2`.
- `repairedSphereTailProb_three`, `repairedSphereTailProb_bounds`: proves `ℙ(|uᵀ v| ≥ h) = 1 - h`
  at `n = 3` and `[0, 1]` probability bounds for all `n ≥ 2` and `h ∈ [0, 1]`.

## Source correspondence

- Section 3.4, equations around `\eqref{eq:mu}` (`x(φ)`, `t(φ)`, `n(φ)`): `ellipseUnitNormal`
  replaces the printed `-b¹/² sin φ` component with `+b¹/² sin φ` to restore orthogonality to
  `t(φ)` and membership in `𝒩(x(φ))`.
- Section 4 (`\label{sec:Numerical-experiments-and}`, marginal tail probability of `|uᵀ v|` on the
  unit sphere in `ℝⁿ` and `n = 3` uniform property): `repairedSphereTailProb` uses the
  `𝕊ⁿ⁻¹ ⊂ ℝⁿ` integrand exponent `(n - 3) / 2` in place of the `𝕊ⁿ ⊂ ℝⁿ⁺¹` exponent `(n - 2) / 2`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2502_10199

section EllipseUnitNormal

/-- Angular scale factor `μ(φ) = a cos² φ + b sin² φ` on the bivariate Gaussian level ellipse
(`§3.4`, `\eqref{eq:mu}`). -/
def ellipseMu (a b φ : ℝ) : ℝ :=
  a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2

theorem ellipseMu_def (a b φ : ℝ) :
    ellipseMu a b φ = a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2 := rfl

/-- Positivity of `ellipseMu a b φ` whenever `a > 0` and `b > 0`. -/
theorem ellipseMu_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    0 < ellipseMu a b φ := by
  rw [ellipseMu_def]
  have hcos : 0 ≤ Real.cos φ ^ 2 := sq_nonneg _
  have hsin : 0 ≤ Real.sin φ ^ 2 := sq_nonneg _
  have hmin : 0 < min a b := lt_min ha hb
  have hbound : min a b * (Real.cos φ ^ 2 + Real.sin φ ^ 2) ≤
      a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2 := by
    nlinarith [min_le_left a b, min_le_right a b]
  rw [Real.cos_sq_add_sin_sq, mul_one] at hbound
  exact lt_of_lt_of_le hmin hbound

/-- Angular parameterization `x(φ) = [a⁻¹/² cos φ, b⁻¹/² sin φ]ᵀ` of the bivariate Gaussian level
ellipse `f(x) = -a x₁² - b x₂² = -1` (`§3.4`). -/
def ellipsePointVec (a b φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(Real.sqrt a)⁻¹ * Real.cos φ, (Real.sqrt b)⁻¹ * Real.sin φ]

theorem ellipsePointVec_def (a b φ : ℝ) :
    ellipsePointVec a b φ =
      WithLp.toLp 2 ![(Real.sqrt a)⁻¹ * Real.cos φ, (Real.sqrt b)⁻¹ * Real.sin φ] := rfl

@[simp, grind =]
theorem ellipsePointVec_apply_zero (a b φ : ℝ) :
    ellipsePointVec a b φ 0 = (Real.sqrt a)⁻¹ * Real.cos φ := rfl

@[simp, grind =]
theorem ellipsePointVec_apply_one (a b φ : ℝ) :
    ellipsePointVec a b φ 1 = (Real.sqrt b)⁻¹ * Real.sin φ := rfl

/-- For `a > 0` and `b > 0`, `ellipsePointVec a b φ` lies on the level set `f(x) = -1`. -/
theorem gaussianLogDensity_ellipsePointVec {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    gaussianLogDensity a b (ellipsePointVec a b φ) 0 = -1 := by
  rw [gaussianLogDensity_apply, ellipsePointVec_apply_zero, ellipsePointVec_apply_one]
  have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hsqb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
  have ha' : a * ((Real.sqrt a)⁻¹ * Real.cos φ) ^ 2 = Real.cos φ ^ 2 := by
    calc a * ((Real.sqrt a)⁻¹ * Real.cos φ) ^ 2
        = ((Real.sqrt a) ^ 2 * ((Real.sqrt a)⁻¹) ^ 2) * Real.cos φ ^ 2 := by rw [hsqa]; ring
      _ = (Real.sqrt a * (Real.sqrt a)⁻¹) ^ 2 * Real.cos φ ^ 2 := by ring
      _ = Real.cos φ ^ 2 := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ha), one_pow, one_mul]
  have hb' : b * ((Real.sqrt b)⁻¹ * Real.sin φ) ^ 2 = Real.sin φ ^ 2 := by
    calc b * ((Real.sqrt b)⁻¹ * Real.sin φ) ^ 2
        = ((Real.sqrt b) ^ 2 * ((Real.sqrt b)⁻¹) ^ 2) * Real.sin φ ^ 2 := by rw [hsqb]; ring
      _ = (Real.sqrt b * (Real.sqrt b)⁻¹) ^ 2 * Real.sin φ ^ 2 := by ring
      _ = Real.sin φ ^ 2 := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hb), one_pow, one_mul]
  rw [ha', hb', Real.cos_sq_add_sin_sq]

/-- Unit tangent vector `t(φ) = μ⁻¹/² [-b¹/² sin φ, a¹/² cos φ]ᵀ` along the level ellipse (`§3.4`).
-/
def ellipseTangentVec (a b φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    (Real.sqrt (ellipseMu a b φ))⁻¹ * (-Real.sqrt b * Real.sin φ),
    (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)
  ]

theorem ellipseTangentVec_def (a b φ : ℝ) :
    ellipseTangentVec a b φ = WithLp.toLp 2 ![
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (-Real.sqrt b * Real.sin φ),
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)
    ] := rfl

@[simp, grind =]
theorem ellipseTangentVec_apply_zero (a b φ : ℝ) :
    ellipseTangentVec a b φ 0 =
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (-Real.sqrt b * Real.sin φ) := rfl

@[simp, grind =]
theorem ellipseTangentVec_apply_one (a b φ : ℝ) :
    ellipseTangentVec a b φ 1 =
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ) := rfl

/-- Printed unit normal expression `n(φ) = μ⁻¹/² [a¹/² cos φ, -b¹/² sin φ]ᵀ` from Section 3.4,
containing an erroneous minus sign in the second component. -/
def printedEllipseUnitNormal (a b φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ),
    (Real.sqrt (ellipseMu a b φ))⁻¹ * (-Real.sqrt b * Real.sin φ)
  ]

theorem printedEllipseUnitNormal_def (a b φ : ℝ) :
    printedEllipseUnitNormal a b φ = WithLp.toLp 2 ![
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ),
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (-Real.sqrt b * Real.sin φ)
    ] := rfl

@[simp, grind =]
theorem printedEllipseUnitNormal_apply_zero (a b φ : ℝ) :
    printedEllipseUnitNormal a b φ 0 =
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ) := rfl

@[simp, grind =]
theorem printedEllipseUnitNormal_apply_one (a b φ : ℝ) :
    printedEllipseUnitNormal a b φ 1 =
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (-Real.sqrt b * Real.sin φ) := rfl

/-- Repaired unit normal vector `n(φ) = μ⁻¹/² [a¹/² cos φ, b¹/² sin φ]ᵀ` on the level ellipse
`f(x) = -a x₁² - b x₂² = -1`. -/
def repairedEllipseUnitNormal (a b φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ),
    (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt b * Real.sin φ)
  ]

theorem repairedEllipseUnitNormal_def (a b φ : ℝ) :
    repairedEllipseUnitNormal a b φ = WithLp.toLp 2 ![
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ),
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt b * Real.sin φ)
    ] := rfl

@[simp, grind =]
theorem repairedEllipseUnitNormal_apply_zero (a b φ : ℝ) :
    repairedEllipseUnitNormal a b φ 0 =
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ) := rfl

@[simp, grind =]
theorem repairedEllipseUnitNormal_apply_one (a b φ : ℝ) :
    repairedEllipseUnitNormal a b φ 1 =
      (Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt b * Real.sin φ) := rfl

private theorem inner_finTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- For all `a > 0`, `b > 0`, and `φ : ℝ`, `ellipseTangentVec a b φ` lies in the tangent subspace
`𝒯(x(φ)) = ker Df(x(φ))`. -/
theorem ellipseTangentVec_mem_tangentSubspace {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    ellipseTangentVec a b φ ∈
      tangentSubspace (gaussianLogDensity a b) (ellipsePointVec a b φ) := by
  rw [mem_tangentSubspace_iff]
  ext i
  fin_cases i
  change (fderiv ℝ (gaussianLogDensity a b) (ellipsePointVec a b φ) (ellipseTangentVec a b φ)) 0 = 0
  rw [fderiv_gaussianLogDensity_apply, ellipsePointVec_apply_zero, ellipsePointVec_apply_one,
    ellipseTangentVec_apply_zero, ellipseTangentVec_apply_one]
  have ha_cancel : a * (Real.sqrt a)⁻¹ = Real.sqrt a := by
    calc a * (Real.sqrt a)⁻¹ = (Real.sqrt a ^ 2) * (Real.sqrt a)⁻¹ := by rw [Real.sq_sqrt ha.le]
      _ = Real.sqrt a * (Real.sqrt a * (Real.sqrt a)⁻¹) := by ring
      _ = Real.sqrt a := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ha), mul_one]
  have hb_cancel : b * (Real.sqrt b)⁻¹ = Real.sqrt b := by
    calc b * (Real.sqrt b)⁻¹ = (Real.sqrt b ^ 2) * (Real.sqrt b)⁻¹ := by rw [Real.sq_sqrt hb.le]
      _ = Real.sqrt b * (Real.sqrt b * (Real.sqrt b)⁻¹) := by ring
      _ = Real.sqrt b := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hb), mul_one]
  calc -2 * a * ((Real.sqrt a)⁻¹ * Real.cos φ) *
          ((Real.sqrt (ellipseMu a b φ))⁻¹ * (-Real.sqrt b * Real.sin φ)) -
        2 * b * ((Real.sqrt b)⁻¹ * Real.sin φ) *
          ((Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ))
      = -2 * (a * (Real.sqrt a)⁻¹) * Real.cos φ *
          ((Real.sqrt (ellipseMu a b φ))⁻¹ * (-Real.sqrt b * Real.sin φ)) -
        2 * (b * (Real.sqrt b)⁻¹) * Real.sin φ *
          ((Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)) := by ring
    _ = -2 * Real.sqrt a * Real.cos φ *
          ((Real.sqrt (ellipseMu a b φ))⁻¹ * (-Real.sqrt b * Real.sin φ)) -
        2 * Real.sqrt b * Real.sin φ *
          ((Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)) := by
        rw [ha_cancel, hb_cancel]
    _ = 0 := by ring

/-- Counterexample to the printed unit normal in Section 3.4: at `a = 1`, `b = 4`, `φ = π / 4`
(where `a > 0`, `b > 0`, and `f(x(φ)) = -1`), `printedEllipseUnitNormal 1 4 (π / 4)` fails to be
orthogonal to `ellipseTangentVec 1 4 (π / 4)` and does not belong to `𝒩(x(φ))`. -/
theorem erratum_unit_normal_counterexample :
    ⟪ellipseTangentVec 1 4 (Real.pi / 4), printedEllipseUnitNormal 1 4 (Real.pi / 4)⟫_ℝ ≠ 0 ∧
      printedEllipseUnitNormal 1 4 (Real.pi / 4) ∉
        normalSubspace (gaussianLogDensity 1 4) (ellipsePointVec 1 4 (Real.pi / 4)) := by
  have hinner :
      ⟪ellipseTangentVec 1 4 (Real.pi / 4), printedEllipseUnitNormal 1 4 (Real.pi / 4)⟫_ℝ ≠ 0 := by
    rw [inner_finTwo, ellipseTangentVec_apply_zero, ellipseTangentVec_apply_one,
      printedEllipseUnitNormal_apply_zero, printedEllipseUnitNormal_apply_one]
    have hmu : 0 < ellipseMu 1 4 (Real.pi / 4) := ellipseMu_pos zero_lt_one (by norm_num) _
    have hsqrt_mu : 0 < (Real.sqrt (ellipseMu 1 4 (Real.pi / 4)))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr hmu)
    have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    rw [hsin, hcos]
    have hsqrt1 : Real.sqrt 1 = 1 := Real.sqrt_one
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt1, hsqrt4]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcalc :
        ((Real.sqrt (ellipseMu 1 4 (Real.pi / 4)))⁻¹ * (-2 * (Real.sqrt 2 / 2))) *
            ((Real.sqrt (ellipseMu 1 4 (Real.pi / 4)))⁻¹ * (1 * (Real.sqrt 2 / 2))) +
          ((Real.sqrt (ellipseMu 1 4 (Real.pi / 4)))⁻¹ * (1 * (Real.sqrt 2 / 2))) *
            ((Real.sqrt (ellipseMu 1 4 (Real.pi / 4)))⁻¹ * (-2 * (Real.sqrt 2 / 2))) =
        -((Real.sqrt (ellipseMu 1 4 (Real.pi / 4)))⁻¹ ^ 2 * Real.sqrt 2 ^ 2) := by ring
    rw [hcalc, hsq2]
    have hpos : 0 < (Real.sqrt (ellipseMu 1 4 (Real.pi / 4)))⁻¹ ^ 2 * 2 := by positivity
    linarith
  refine ⟨hinner, ?_⟩
  rw [mem_normalSubspace_iff]
  intro hmem
  exact hinner (hmem _ (ellipseTangentVec_mem_tangentSubspace zero_lt_one (by norm_num) _))

/-- Repaired unit normal theorem for Section 3.4: for every `a > 0`, `b > 0`, and `φ : ℝ`,
`repairedEllipseUnitNormal a b φ` is orthogonal to `ellipseTangentVec a b φ`, has Euclidean norm
`1`, and belongs to `𝒩(x(φ))`. -/
theorem repaired_unit_normal_orthonormal_and_mem_normalSubspace {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (φ : ℝ) :
    ⟪ellipseTangentVec a b φ, repairedEllipseUnitNormal a b φ⟫_ℝ = 0 ∧
      ‖repairedEllipseUnitNormal a b φ‖ = 1 ∧
      repairedEllipseUnitNormal a b φ ∈
        normalSubspace (gaussianLogDensity a b) (ellipsePointVec a b φ) := by
  have horth : ⟪ellipseTangentVec a b φ, repairedEllipseUnitNormal a b φ⟫_ℝ = 0 := by
    rw [inner_finTwo, ellipseTangentVec_apply_zero, ellipseTangentVec_apply_one,
      repairedEllipseUnitNormal_apply_zero, repairedEllipseUnitNormal_apply_one]
    ring
  have hnorm : ‖repairedEllipseUnitNormal a b φ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      inner_finTwo, repairedEllipseUnitNormal_apply_zero, repairedEllipseUnitNormal_apply_one]
    have hmu : 0 < ellipseMu a b φ := ellipseMu_pos ha hb φ
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have hsqmu : Real.sqrt (ellipseMu a b φ) ^ 2 = ellipseMu a b φ := Real.sq_sqrt hmu.le
    have hexpand :
        ((Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)) *
            ((Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)) +
          ((Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt b * Real.sin φ)) *
            ((Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt b * Real.sin φ)) =
        ((Real.sqrt (ellipseMu a b φ))⁻¹) ^ 2 *
          (Real.sqrt a ^ 2 * Real.cos φ ^ 2 + Real.sqrt b ^ 2 * Real.sin φ ^ 2) := by ring
    rw [hexpand, hsqa, hsqb, ← ellipseMu_def]
    calc ((Real.sqrt (ellipseMu a b φ))⁻¹) ^ 2 * ellipseMu a b φ
        = ((Real.sqrt (ellipseMu a b φ))⁻¹) ^ 2 * Real.sqrt (ellipseMu a b φ) ^ 2 := by rw [hsqmu]
      _ = ((Real.sqrt (ellipseMu a b φ))⁻¹ * Real.sqrt (ellipseMu a b φ)) ^ 2 := by ring
      _ = 1 := by rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hmu), one_pow]
  have hmem : repairedEllipseUnitNormal a b φ ∈
      normalSubspace (gaussianLogDensity a b) (ellipsePointVec a b φ) := by
    rw [mem_normalSubspace_iff]
    intro v hv
    rw [mem_tangentSubspace_iff] at hv
    have hv0 : (fderiv ℝ (gaussianLogDensity a b) (ellipsePointVec a b φ) v) 0 = 0 := by
      rw [hv]
      rfl
    rw [fderiv_gaussianLogDensity_apply, ellipsePointVec_apply_zero,
      ellipsePointVec_apply_one] at hv0
    have ha_cancel : a * (Real.sqrt a)⁻¹ = Real.sqrt a := by
      calc a * (Real.sqrt a)⁻¹ = (Real.sqrt a ^ 2) * (Real.sqrt a)⁻¹ := by rw [Real.sq_sqrt ha.le]
        _ = Real.sqrt a * (Real.sqrt a * (Real.sqrt a)⁻¹) := by ring
        _ = Real.sqrt a := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ha), mul_one]
    have hb_cancel : b * (Real.sqrt b)⁻¹ = Real.sqrt b := by
      calc b * (Real.sqrt b)⁻¹ = (Real.sqrt b ^ 2) * (Real.sqrt b)⁻¹ := by rw [Real.sq_sqrt hb.le]
        _ = Real.sqrt b * (Real.sqrt b * (Real.sqrt b)⁻¹) := by ring
        _ = Real.sqrt b := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hb), mul_one]
    have hlin : Real.sqrt a * Real.cos φ * v 0 + Real.sqrt b * Real.sin φ * v 1 = 0 := by
      have hv0' : -2 * (a * (Real.sqrt a)⁻¹) * Real.cos φ * v 0 -
          2 * (b * (Real.sqrt b)⁻¹) * Real.sin φ * v 1 = 0 := by
        linarith
      rw [ha_cancel, hb_cancel] at hv0'
      linarith
    rw [inner_finTwo, repairedEllipseUnitNormal_apply_zero, repairedEllipseUnitNormal_apply_one]
    calc v 0 * ((Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt a * Real.cos φ)) +
          v 1 * ((Real.sqrt (ellipseMu a b φ))⁻¹ * (Real.sqrt b * Real.sin φ))
        = (Real.sqrt (ellipseMu a b φ))⁻¹ *
            (Real.sqrt a * Real.cos φ * v 0 + Real.sqrt b * Real.sin φ * v 1) := by ring
      _ = 0 := by rw [hlin, mul_zero]
  exact ⟨horth, hnorm, hmem⟩

end EllipseUnitNormal

section SphereMarginalTail

/-- Printed marginal tail probability formula from Section 4 using the `𝕊ⁿ ⊂ ℝⁿ⁺¹` integrand
exponent `(n - 2) / 2`. -/
def printedSphereTailProb (n : ℕ) (h : ℝ) : ℝ :=
  (∫ w in h..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) /
    (∫ w in (0 : ℝ)..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2))

theorem printedSphereTailProb_def (n : ℕ) (h : ℝ) :
    printedSphereTailProb n h =
      (∫ w in h..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) /
        (∫ w in (0 : ℝ)..1, (1 - w ^ 2) ^ (((n : ℝ) - 2) / 2)) := rfl

/-- Repaired marginal tail probability `ℙ(|uᵀ v| ≥ h)` for `v ~ U(𝕊ⁿ⁻¹) ⊂ ℝⁿ` (`n ≥ 2`) and a
unit vector `u ∈ ℝⁿ`, using the `𝕊ⁿ⁻¹ ⊂ ℝⁿ` integrand exponent `(n - 3) / 2`. -/
def repairedSphereTailProb (n : ℕ) (h : ℝ) : ℝ :=
  (∫ w in h..1, (1 - w ^ 2) ^ (((n : ℝ) - 3) / 2)) /
    (∫ w in (0 : ℝ)..1, (1 - w ^ 2) ^ (((n : ℝ) - 3) / 2))

theorem repairedSphereTailProb_def (n : ℕ) (h : ℝ) :
    repairedSphereTailProb n h =
      (∫ w in h..1, (1 - w ^ 2) ^ (((n : ℝ) - 3) / 2)) /
        (∫ w in (0 : ℝ)..1, (1 - w ^ 2) ^ (((n : ℝ) - 3) / 2)) := rfl

private theorem intervalIntegrable_one_sub_sq_rpow {p a b : ℝ} (hp : -1 < p)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun w : ℝ ↦ (1 - w ^ 2) ^ p) MeasureTheory.volume a b := by
  have h1 : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ p) MeasureTheory.volume a b := by
    simpa [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 1 - a) (b := 1 - b) hp).comp_sub_left 1
  have hcont : ContinuousOn (fun w : ℝ ↦ (1 + w) ^ p) (Set.Icc 0 1) :=
    (continuous_const.add continuous_id).continuousOn.rpow_const fun w hw ↦
      Or.inl (by dsimp; linarith [hw.1])
  have hprod : IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ p * (1 + w) ^ p)
      MeasureTheory.volume a b :=
    h1.mul_continuousOn (hcont.mono (Set.uIcc_subset_Icc ha hb))
  refine hprod.congr fun w hw ↦ ?_
  have hw_icc : w ∈ Set.Icc (0 : ℝ) 1 := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha hb) hw
  have hfac : 1 - w ^ 2 = (1 - w) * (1 + w) := by ring
  rw [hfac, Real.mul_rpow (sub_nonneg.mpr hw_icc.2) (by linarith [hw_icc.1])]

/-- Counterexample to the printed exponent `(n - 2) / 2` in Section 4: at `n = 3` and `h = 1 / 2`,
the uniform distribution `|uᵀ v| ~ U(0, 1)` on `𝕊² ⊂ ℝ³` gives `ℙ(|uᵀ v| ≥ 1 / 2) = 1 / 2`
(matched by `repairedSphereTailProb 3 (1 / 2)`), whereas `printedSphereTailProb 3 (1 / 2) ≠ 1 / 2`.
-/
theorem erratum_sphere_tail_prob_counterexample :
    repairedSphereTailProb 3 (1 / 2) = 1 / 2 ∧
      printedSphereTailProb 3 (1 / 2) ≠ 1 / 2 := by
  have hrep : repairedSphereTailProb 3 (1 / 2) = 1 / 2 := by
    rw [repairedSphereTailProb_def, show (((3 : ℕ) : ℝ) - 3) / 2 = 0 by norm_num]
    simp only [Real.rpow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      div_one]
    norm_num
  refine ⟨hrep, ?_⟩
  rw [printedSphereTailProb_def, show (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 by norm_num]
  let g : ℝ → ℝ := fun w ↦ (1 - w ^ 2) ^ (1 / 2 : ℝ)
  change (∫ w in (1 / 2 : ℝ)..1, g w) / (∫ w in (0 : ℝ)..1, g w) ≠ 1 / 2
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const fun _ _ ↦
      Or.inr (by norm_num)
  have hint0h : IntervalIntegrable g MeasureTheory.volume 0 (1 / 2) :=
    (hcont.mono (Set.Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hinth1 : IntervalIntegrable g MeasureTheory.volume (1 / 2) 1 :=
    (hcont.mono (Set.Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hsplit : (∫ w in (0 : ℝ)..1, g w) =
      (∫ w in (0 : ℝ)..(1 / 2), g w) + (∫ w in (1 / 2 : ℝ)..1, g w) :=
    (intervalIntegral.integral_add_adjacent_intervals hint0h hinth1).symm
  have hdec : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 → g v < g u := fun hu huv hv ↦
    Real.rpow_lt_rpow (sub_nonneg.mpr (by nlinarith)) (by nlinarith) (by norm_num)
  have hleft : (1 / 2 : ℝ) * g (1 / 2) ≤ ∫ w in (0 : ℝ)..(1 / 2), g w := by
    have hconst : (∫ _ in (0 : ℝ)..(1 / 2), g (1 / 2)) = (1 / 2 : ℝ) * g (1 / 2) := by
      simp [intervalIntegral.integral_const]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const hint0h fun w hw ↦ ?_
    rcases eq_or_lt_of_le hw.2 with rfl | hlt
    · exact le_rfl
    · exact (hdec hw.1 hlt (by norm_num)).le
  have hright : (∫ w in (1 / 2 : ℝ)..1, g w) < (1 / 2 : ℝ) * g (1 / 2) := by
    have hconst : (∫ _ in (1 / 2 : ℝ)..1, g (1 / 2)) = (1 / 2 : ℝ) * g (1 / 2) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num) (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
      continuousOn_const (fun w hw ↦ (hdec (by norm_num) hw.1 hw.2).le)
      ⟨1, ⟨by norm_num, le_rfl⟩, hdec (by norm_num) (by norm_num) le_rfl⟩
  have hpos_den : 0 < ∫ w in (0 : ℝ)..1, g w := by
    have hg_half : 0 < g (1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hnonneg_r : 0 ≤ ∫ w in (1 / 2 : ℝ)..1, g w :=
      intervalIntegral.integral_nonneg (by norm_num) fun w hw ↦
        Real.rpow_nonneg (by nlinarith [hw.1, hw.2]) _
    linarith
  intro heq
  rw [div_eq_iff hpos_den.ne'] at heq
  linarith

/-- At `n = 3` (`𝕊² ⊂ ℝ³`), the repaired formula gives `repairedSphereTailProb 3 h = 1 - h`,
matching `|uᵀ v| ~ U(0, 1)`. -/
theorem repairedSphereTailProb_three (h : ℝ) :
    repairedSphereTailProb 3 h = 1 - h := by
  rw [repairedSphereTailProb_def, show (((3 : ℕ) : ℝ) - 3) / 2 = 0 by norm_num]
  simp only [Real.rpow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
    div_one]

/-- For every ambient dimension `n ≥ 2` and threshold `h ∈ [0, 1]`, the repaired marginal tail
probability lies in `[0, 1]`. -/
theorem repairedSphereTailProb_bounds {n : ℕ} (hn : 2 ≤ n) {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ repairedSphereTailProb n h ∧ repairedSphereTailProb n h ≤ 1 := by
  rw [repairedSphereTailProb_def]
  have hp : -1 < ((n : ℝ) - 3) / 2 := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  let f : ℝ → ℝ := fun w ↦ (1 - w ^ 2) ^ (((n : ℝ) - 3) / 2)
  change 0 ≤ (∫ w in h..1, f w) / (∫ w in (0 : ℝ)..1, f w) ∧
    (∫ w in h..1, f w) / (∫ w in (0 : ℝ)..1, f w) ≤ 1
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hint0h : IntervalIntegrable f MeasureTheory.volume 0 h :=
    intervalIntegrable_one_sub_sq_rpow hp h0_icc hh
  have hinth1 : IntervalIntegrable f MeasureTheory.volume h 1 :=
    intervalIntegrable_one_sub_sq_rpow hp hh h1_icc
  have hnonneg0h : 0 ≤ ∫ w in (0 : ℝ)..h, f w :=
    intervalIntegral.integral_nonneg hh.1 fun w hw ↦
      Real.rpow_nonneg (by nlinarith [hw.1, hw.2, hh.2]) _
  have hnonnegh1 : 0 ≤ ∫ w in h..1, f w :=
    intervalIntegral.integral_nonneg hh.2 fun w hw ↦
      Real.rpow_nonneg (by nlinarith [hh.1, hw.1, hw.2]) _
  have hpos0half : 0 < ∫ w in (0 : ℝ)..(1 / 2 : ℝ), f w := by
    have hcont_half : ContinuousOn f (Set.Icc 0 (1 / 2)) :=
      (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const fun w hw ↦
        Or.inl (by dsimp; nlinarith [hw.1, hw.2])
    calc (0 : ℝ) = ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (0 : ℝ) := by simp
      _ < ∫ w in (0 : ℝ)..(1 / 2 : ℝ), f w :=
          intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
            (by norm_num) continuousOn_const hcont_half
            (fun w hw ↦ Real.rpow_nonneg (by nlinarith [hw.1, hw.2]) _)
            ⟨0, ⟨le_rfl, by norm_num⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
  have hnonneg_half1 : 0 ≤ ∫ w in (1 / 2 : ℝ)..1, f w :=
    intervalIntegral.integral_nonneg (by norm_num) fun w hw ↦
      Real.rpow_nonneg (by nlinarith [hw.1, hw.2]) _
  have hpos01 : 0 < ∫ w in (0 : ℝ)..1, f w := by
    have hsplit_half : (∫ w in (0 : ℝ)..1, f w) =
        (∫ w in (0 : ℝ)..(1 / 2 : ℝ), f w) + (∫ w in (1 / 2 : ℝ)..1, f w) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_one_sub_sq_rpow hp h0_icc ⟨by norm_num, by norm_num⟩)
        (intervalIntegrable_one_sub_sq_rpow hp ⟨by norm_num, by norm_num⟩ h1_icc)).symm
    linarith
  have hsplit : (∫ w in (0 : ℝ)..1, f w) =
      (∫ w in (0 : ℝ)..h, f w) + (∫ w in h..1, f w) :=
    (intervalIntegral.integral_add_adjacent_intervals hint0h hinth1).symm
  refine ⟨div_nonneg hnonnegh1 hpos01.le, ?_⟩
  rw [div_le_one hpos01]
  linarith

end SphereMarginalTail

end Papers.arxiv_2502_10199
