module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2ZDistSmooth

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Fourier Modes and $O_2$-Cyclicity in Smooth Principal Series $\mathcal{V}_\gamma^{(t)}$

This module proves that the right $\mathrm{GL}_2(\mathbb{R})$-translates of the spherical vector
`sphericalInduced γ₁ γ₂` span a dense subspace of `HeckeBaxter.IsSmoothPrincipalSeries γ₁ γ₂`
in the $C^\infty(O_2(\mathbb{R}))$ topology whenever `1 < (γ₁ - γ₂).im`: any finite-order
continuous linear functional `ν` annihilating every right translate
`g ↦ sphericalInduced γ₁ γ₂ (g * h)` vanishes identically on `IsSmoothPrincipalSeries γ₁ γ₂`.

## Main declarations

- `HeckeBaxter.psFourierMode`: smooth principal series vector matching `θ ↦ exp (2 * n * I * θ)`
  on `SO₂(ℝ)`.
- `HeckeBaxter.psFourierMode_rotO2_false`, `HeckeBaxter.isSmoothPrincipalSeries_psFourierMode`:
  evaluation on `rotO2 false θ` and membership in `IsSmoothPrincipalSeries γ₁ γ₂`.
- `HeckeBaxter.smoothPS_eq_zero_of_orthogonal_translates`: finite-order $C^k(O_2(\mathbb{R}))$
  cyclicity / density theorem via radial parameter differentiation, finite $(2m + 1)$-st roots of
  unity, and `TauCeti.UnitAddTorus.eventually_derivBound_sub_sum`.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 3 (`HBGL2Qv2.tex:1095-1107, 1119-1142`, `\label{SphVect2}`): density / cyclicity of
    the spherical orbit in $\mathcal{V}_\gamma^{(t)}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix Filter Real Complex
open scoped Topology

/-! ### 1. Principal series Fourier modes `psFourierMode` -/

/-- Principal series Fourier mode vector in `Ind_B^{GL₂(ℝ)} χ_γ^B` restricting on
`SO₂(ℝ)` (`rotO2 false θ`) to `θ ↦ exp (2 * n * I * θ)`. -/
def psFourierMode (γ₁ γ₂ : ℂ) (n : ℤ) (g : GL (Fin 2) ℝ) : ℂ :=
  sphericalInduced γ₁ γ₂ g *
    ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) -
      Complex.I * ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) ^ 2 /
      (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 : ℝ) : ℂ)) ^ n

/-- Value of `psFourierMode γ₁ γ₂ n` on `SO₂(ℝ)`: `psFourierMode γ₁ γ₂ n (rotO2 false θ) =
exp (2 * n * I * θ)`. -/
theorem psFourierMode_rotO2_false (γ₁ γ₂ : ℂ) (n : ℤ) (θ : ℝ) :
    psFourierMode γ₁ γ₂ n (rotO2 false θ) =
      Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ)) := by
  have hsph : sphericalInduced γ₁ γ₂ (rotO2 false θ) = 1 := by
    simpa only [one_mul, sphericalInduced_one] using
      sphericalInduced_mul_orthogonal γ₁ γ₂ 1 (rotO2 false θ) (rotO2_mem_orthogonalGroup false θ)
  have hnum : (((rotO2 false θ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) -
      Complex.I * (((rotO2 false θ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [rotO2_false_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Complex.ofReal_neg, mul_neg, sub_neg_eq_add, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  have hden : (((rotO2 false θ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      ((rotO2 false θ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 : ℝ) = 1 := by
    rw [rotO2_false_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, neg_sq]
    exact Real.cos_sq_add_sin_sq θ
  rw [psFourierMode, hsph, one_mul, hnum, hden, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

/-- Every `psFourierMode γ₁ γ₂ n` belongs to `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem isSmoothPrincipalSeries_psFourierMode (γ₁ γ₂ : ℂ) (n : ℤ) :
    IsSmoothPrincipalSeries γ₁ γ₂ (psFourierMode γ₁ γ₂ n) := by
  refine ⟨fun b hb g ↦ ?_, ?_⟩
  · have hb00 : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := borel_zero_zero_ne_zero hb
    have hb00_c : ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hb00)
    obtain ⟨h00, h01⟩ := borel_mul_row0 hb g
    have hnum : (((((b * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) -
        Complex.I * (((b * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) ^ 2) =
        ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 *
          ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) -
            Complex.I * ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) ^ 2) := by
      rw [h00, h01]; push_cast; ring
    have hden : ((((b * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        ((b * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 : ℝ) : ℂ) =
        ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 *
          (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
            (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 : ℝ) : ℂ) := by
      rw [h00, h01]; push_cast; ring
    simp only [psFourierMode]
    rw [isInPrincipalSeries_sphericalInduced γ₁ γ₂ b hb g, hnum, hden,
      mul_div_mul_left _ _ hb00_c, mul_assoc]
  · have heq : (fun θ : ℝ ↦ psFourierMode γ₁ γ₂ n (rotO2 false θ)) =
        fun θ : ℝ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ)) :=
      funext (psFourierMode_rotO2_false γ₁ γ₂ n)
    rw [heq]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-! ### 2. Radial stretching family and parameter differentiation -/

private def diagStretchGL (r : ℝ) (hr : |r| < 1) : GL (Fin 2) ℝ where
  val := Matrix.of ![![Real.sqrt (1 - r), 0], ![0, Real.sqrt (1 + r)]]
  inv := Matrix.of ![![(Real.sqrt (1 - r))⁻¹, 0], ![0, (Real.sqrt (1 + r))⁻¹]]
  val_inv := by
    have h1 : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
    have h2 : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, (Real.sqrt_pos.mpr h1).ne',
        (Real.sqrt_pos.mpr h2).ne']
  inv_val := by
    have h1 : 0 < 1 - r := by linarith [(abs_lt.mp hr).2]
    have h2 : 0 < 1 + r := by linarith [(abs_lt.mp hr).1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, (Real.sqrt_pos.mpr h1).ne',
        (Real.sqrt_pos.mpr h2).ne']

private lemma diagStretchGL_coe (r : ℝ) (hr : |r| < 1) :
    (diagStretchGL r hr : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.sqrt (1 - r), 0], ![0, Real.sqrt (1 + r)]] := rfl

private def cosTwoThetaRatio (g : GL (Fin 2) ℝ) : ℝ :=
  ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 - (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) /
    ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2)

private lemma cosTwoThetaRatio_abs_le_one (g : GL (Fin 2) ℝ) : |cosTwoThetaRatio g| ≤ 1 := by
  have hpos : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 := row_sq_sum_pos g
  rw [cosTwoThetaRatio, abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
  exact ⟨by linarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)],
    by linarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)]⟩

private lemma cosTwoThetaRatio_borel_mul {b : GL (Fin 2) ℝ}
    (hb : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0) (g : GL (Fin 2) ℝ) :
    cosTwoThetaRatio (b * g) = cosTwoThetaRatio g := by
  have hb00 : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 ≠ 0 :=
    pow_ne_zero 2 (borel_zero_zero_ne_zero hb)
  obtain ⟨h00, h01⟩ := borel_mul_row0 hb g
  rw [cosTwoThetaRatio, cosTwoThetaRatio, h00, h01]
  have hnum : ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 -
      ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 =
      (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 *
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 - (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) := by
    ring
  have hden : ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
      ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 =
      (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 *
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hb00]

private lemma cosTwoThetaRatio_rotO2_false (θ : ℝ) :
    cosTwoThetaRatio (rotO2 false θ) = Real.cos (2 * θ) := by
  rw [cosTwoThetaRatio, rotO2_false_coe]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, neg_sq]
  rw [Real.cos_sq_add_sin_sq θ, div_one, Real.cos_two_mul, Real.sin_sq]
  ring

private def radialFamily (γ₁ γ₂ : ℂ) (m : ℕ) (α r : ℝ) (g : GL (Fin 2) ℝ) : ℂ :=
  sphericalInduced γ₁ γ₂ g *
    ((cosTwoThetaRatio (g * rotO2 false α) : ℝ) : ℂ) ^ m *
    ((1 - r * cosTwoThetaRatio (g * rotO2 false α) : ℝ) : ℂ) ^
      (((Complex.I * (γ₁ - γ₂) - 1) / 2) - (m : ℂ))

private lemma radialFactor_pos {r : ℝ} (hr : r ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (g : GL (Fin 2) ℝ) :
    0 < 1 - r * cosTwoThetaRatio g := by
  have hr_abs : |r| < 1 / 2 := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmul : |r * cosTwoThetaRatio g| < 1 / 2 := by
    rw [abs_mul]
    calc |r| * |cosTwoThetaRatio g| ≤ |r| * 1 :=
          mul_le_mul_of_nonneg_left (cosTwoThetaRatio_abs_le_one g) (abs_nonneg r)
      _ = |r| := mul_one _
      _ < 1 / 2 := hr_abs
  linarith [(abs_lt.mp hmul).2]

private lemma radialFamily_zero_eq_sphericalInduced (γ₁ γ₂ : ℂ) (α : ℝ) {r : ℝ}
    (hr : r ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (g : GL (Fin 2) ℝ) :
    have hr1 : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    radialFamily γ₁ γ₂ 0 α r g =
      ((Real.sqrt (1 - r) * Real.sqrt (1 + r) : ℝ) : ℂ) ^ (-(Complex.I * γ₂ + 1 / 2)) *
        sphericalInduced γ₁ γ₂ (g * (rotO2 false α * diagStretchGL r hr1)) := by
  intro hr1
  set g' : GL (Fin 2) ℝ := g * rotO2 false α
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have h2r : 0 < 1 + r := by linarith [hr.1]
  have hsq1 : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt h1r.le
  have hsq2 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt h2r.le
  have hdet_d : (diagStretchGL r hr1 : Matrix (Fin 2) (Fin 2) ℝ).det =
      Real.sqrt (1 - r) * Real.sqrt (1 + r) := by
    rw [diagStretchGL_coe, Matrix.det_fin_two_of]; ring
  have hdet_rot : (rotO2 false α : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [rotO2_false_coe, Matrix.det_fin_two_of]
    linear_combination Real.cos_sq_add_sin_sq α
  have hdet_eq : |((g * (rotO2 false α * diagStretchGL r hr1) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det| =
      |(g : Matrix (Fin 2) (Fin 2) ℝ).det| * (Real.sqrt (1 - r) * Real.sqrt (1 + r)) := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul,
      Matrix.det_mul, hdet_rot, hdet_d, one_mul, abs_mul,
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr h1r) (Real.sqrt_pos.mpr h2r))]
  have hrow0_rot : (g' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      (g' : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 := by
    have h00 : (g' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * Real.cos α +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * Real.sin α := by
      simp [g', rotO2_false_coe, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : (g' : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        -(g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * Real.sin α +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * Real.cos α := by
      simp [g', rotO2_false_coe, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, h01]
    linear_combination
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) *
        Real.cos_sq_add_sin_sq α
  let gd : GL (Fin 2) ℝ := g' * diagStretchGL r hr1
  have hrow0_d : (gd : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      (gd : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) *
        (1 - r * cosTwoThetaRatio g') := by
    have h00 : (gd : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        (g' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * Real.sqrt (1 - r) := by
      simp [gd, diagStretchGL_coe, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : (gd : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        (g' : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * Real.sqrt (1 + r) := by
      simp [gd, diagStretchGL_coe, Matrix.mul_apply, Fin.sum_univ_two]
    have hsum_pos : 0 < (g' : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        (g' : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 := row_sq_sum_pos g'
    rw [h00, h01, mul_pow, mul_pow, hsq1, hsq2, ← hrow0_rot, cosTwoThetaRatio]
    field_simp [hsum_pos.ne']
    ring
  have hrr_pos : 0 < Real.sqrt (1 - r) * Real.sqrt (1 + r) :=
    mul_pos (Real.sqrt_pos.mpr h1r) (Real.sqrt_pos.mpr h2r)
  have hrr_ne : ((Real.sqrt (1 - r) * Real.sqrt (1 + r) : ℝ) : ℂ) ^
      (Complex.I * γ₂ + 1 / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hrr_pos.ne'))
  have hdet_gd : |(gd : Matrix (Fin 2) (Fin 2) ℝ).det| =
      |(g : Matrix (Fin 2) (Fin 2) ℝ).det| * (Real.sqrt (1 - r) * Real.sqrt (1 + r)) := by
    simpa only [gd, g', mul_assoc] using hdet_eq
  have hcpow_det : ((|(gd : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) =
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((Real.sqrt (1 - r) * Real.sqrt (1 + r) : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) := by
    rw [hdet_gd, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) hrr_pos.le]
  have hcpow_row : (((gd : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        (gd : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2) =
      (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2) *
        ((1 - r * cosTwoThetaRatio g' : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2) := by
    rw [hrow0_d, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (row_sq_sum_pos g).le (radialFactor_pos hr g').le]
  simp only [radialFamily, pow_zero, mul_one, Nat.cast_zero, sub_zero, ← mul_assoc g]
  change _ = _ * sphericalInduced γ₁ γ₂ gd
  rw [sphericalInduced_def γ₁ γ₂ g, sphericalInduced_def γ₁ γ₂ gd, hcpow_det, hcpow_row,
    Complex.cpow_neg]
  calc (((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
            (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 : ℝ) : ℂ) ^
            ((Complex.I * (γ₁ - γ₂) - 1) / 2)) *
          ((1 - r * cosTwoThetaRatio g' : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2)
      = (((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
            (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 : ℝ) : ℂ) ^
            ((Complex.I * (γ₁ - γ₂) - 1) / 2) *
          ((1 - r * cosTwoThetaRatio g' : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2)) *
          (((Real.sqrt (1 - r) * Real.sqrt (1 + r) : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2))⁻¹ *
            ((Real.sqrt (1 - r) * Real.sqrt (1 + r) : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) := by
        rw [mul_assoc _ _ (((Real.sqrt (1 - r) * Real.sqrt (1 + r) : ℝ) : ℂ) ^ _),
          inv_mul_cancel₀ hrr_ne, mul_one]
    _ = _ := by ring

private lemma radialFamily_smooth {γ₁ γ₂ : ℂ} (m : ℕ) (α : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ radialFamily γ₁ γ₂ m α p.1 (rotO2 false p.2))
      (Set.Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.univ) := by
  have heq : Set.EqOn (fun p : ℝ × ℝ ↦ radialFamily γ₁ γ₂ m α p.1 (rotO2 false p.2))
      (fun p : ℝ × ℝ ↦ ((Real.cos (2 * (p.2 + α)) : ℝ) : ℂ) ^ m *
        ((1 - p.1 * Real.cos (2 * (p.2 + α)) : ℝ) : ℂ) ^
          (((Complex.I * (γ₁ - γ₂) - 1) / 2) - (m : ℂ)))
      (Set.Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.univ) := by
    intro p _
    have hsph : sphericalInduced γ₁ γ₂ (rotO2 false p.2) = 1 := by
      simpa only [one_mul, sphericalInduced_one] using
        sphericalInduced_mul_orthogonal γ₁ γ₂ 1 (rotO2 false p.2)
          (rotO2_mem_orthogonalGroup false p.2)
    dsimp only [radialFamily]
    rw [hsph, one_mul, rotO2_false_add, cosTwoThetaRatio_rotO2_false]
  refine ContDiffOn.congr ?_ heq
  rw [(isOpen_Ioo.prod isOpen_univ).contDiffOn_iff]
  rintro ⟨r, θ⟩ ⟨hr, _⟩
  have hcos : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cos (2 * (p.2 + α))) (r, θ) :=
    Real.contDiff_cos.contDiffAt.comp (r, θ)
      ((contDiffAt_const.mul (contDiffAt_snd.add contDiffAt_const)))
  have h1 : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ ((Real.cos (2 * (p.2 + α)) : ℝ) : ℂ) ^ m) (r, θ) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (r, θ) hcos).pow m
  have hu : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ 1 - p.1 * Real.cos (2 * (p.2 + α))) (r, θ) :=
    contDiffAt_const.sub (contDiffAt_fst.mul hcos)
  have hu_pos : 0 < 1 - r * Real.cos (2 * (θ + α)) := by
    have h := radialFactor_pos hr (rotO2 false (θ + α))
    rwa [cosTwoThetaRatio_rotO2_false] at h
  exact h1.mul (contDiffAt_ofReal_cpow_const hu hu_pos _)

private lemma isSmoothPrincipalSeries_radialFamily (γ₁ γ₂ : ℂ) (m : ℕ) (α : ℝ)
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    IsSmoothPrincipalSeries γ₁ γ₂ (radialFamily γ₁ γ₂ m α r) := by
  refine ⟨fun b hb g ↦ ?_, ?_⟩
  · simp only [radialFamily, mul_assoc b, cosTwoThetaRatio_borel_mul hb,
      isInPrincipalSeries_sphericalInduced γ₁ γ₂ b hb g]
    ring
  · have heq : (fun θ : ℝ ↦ radialFamily γ₁ γ₂ m α r (rotO2 false θ)) =
        fun θ : ℝ ↦ ((Real.cos (2 * (θ + α)) : ℝ) : ℂ) ^ m *
          ((1 - r * Real.cos (2 * (θ + α)) : ℝ) : ℂ) ^
            (((Complex.I * (γ₁ - γ₂) - 1) / 2) - (m : ℂ)) := by
      ext θ
      have hsph : sphericalInduced γ₁ γ₂ (rotO2 false θ) = 1 := by
        simpa only [one_mul, sphericalInduced_one] using
          sphericalInduced_mul_orthogonal γ₁ γ₂ 1 (rotO2 false θ)
            (rotO2_mem_orthogonalGroup false θ)
      dsimp only [radialFamily]
      rw [hsph, one_mul, rotO2_false_add, cosTwoThetaRatio_rotO2_false]
    rw [heq]
    have hcos : ContDiff ℝ ⊤ (fun θ : ℝ ↦ Real.cos (2 * (θ + α))) :=
      Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
    have h1 : ContDiff ℝ ⊤ (fun θ : ℝ ↦ ((Real.cos (2 * (θ + α)) : ℝ) : ℂ) ^ m) :=
      (Complex.ofRealCLM.contDiff.comp hcos).pow m
    have hu : ContDiff ℝ ⊤ (fun θ : ℝ ↦ 1 - r * Real.cos (2 * (θ + α))) :=
      contDiff_const.sub (contDiff_const.mul hcos)
    have hpow : ContDiff ℝ ⊤ (fun θ : ℝ ↦ ((1 - r * Real.cos (2 * (θ + α)) : ℝ) : ℂ) ^
        (((Complex.I * (γ₁ - γ₂) - 1) / 2) - (m : ℂ))) := by
      rw [contDiff_iff_contDiffAt]
      intro θ
      have hu_pos : 0 < 1 - r * Real.cos (2 * (θ + α)) := by
        have h := radialFactor_pos hr (rotO2 false (θ + α))
        rwa [cosTwoThetaRatio_rotO2_false] at h
      exact contDiffAt_ofReal_cpow_const hu.contDiffAt hu_pos _
    exact h1.mul hpow

private lemma radialFamily_hasDerivAt (γ₁ γ₂ : ℂ) (m : ℕ) (α : ℝ)
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (g : GL (Fin 2) ℝ) :
    HasDerivAt (fun t ↦ radialFamily γ₁ γ₂ m α t g)
      ((-(((Complex.I * (γ₁ - γ₂) - 1) / 2) - (m : ℂ))) *
        radialFamily γ₁ γ₂ (m + 1) α r g) r := by
  set c : ℝ := cosTwoThetaRatio (g * rotO2 false α)
  set w : ℂ := ((Complex.I * (γ₁ - γ₂) - 1) / 2) - (m : ℂ)
  have hu_pos : 0 < 1 - r * c := radialFactor_pos hr (g * rotO2 false α)
  have hu : HasDerivAt (fun t : ℝ ↦ 1 - t * c) (-c) r := by
    simpa using ((hasDerivAt_id r).mul_const c).const_sub (1 : ℝ)
  have hcpow : HasDerivAt (fun t : ℝ ↦ ((1 - t * c : ℝ) : ℂ) ^ w)
      ((w * ((1 - r * c : ℝ) : ℂ) ^ (w - 1)) * ((-c : ℝ) : ℂ)) r := by
    by_cases hw : w = 0
    · simp only [hw, zero_mul]
      have hev : (fun t : ℝ ↦ ((1 - t * c : ℝ) : ℂ) ^ (0 : ℂ)) = fun _ ↦ 1 := by
        ext t; simp
      rw [hev]
      exact hasDerivAt_const r (1 : ℂ)
    · have hbase := hasDerivAt_ofReal_cpow_const hu_pos.ne' (r := w) hw
      have hcomp := hbase.hasFDerivAt.comp_hasDerivAt r hu
      refine hcomp.congr_deriv ?_
      simp only [ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul, Complex.ofReal_neg]
      ring
  have hfull := hcpow.const_mul (sphericalInduced γ₁ γ₂ g * (c : ℂ) ^ m)
  refine hfull.congr_deriv ?_
  have hm1 : (((m + 1 : ℕ) : ℂ)) = (m : ℂ) + 1 := by push_cast; rfl
  have hw1 : ((Complex.I * (γ₁ - γ₂) - 1) / 2) - ((m : ℂ) + 1) = w - 1 := by dsimp [w]; ring
  rw [show radialFamily γ₁ γ₂ (m + 1) α r g =
      sphericalInduced γ₁ γ₂ g * (c : ℂ) ^ (m + 1) *
        ((1 - r * c : ℝ) : ℂ) ^ (((Complex.I * (γ₁ - γ₂) - 1) / 2) - ((m + 1 : ℕ) : ℂ))
      from rfl,
    pow_succ, hm1, hw1, Complex.ofReal_neg]
  ring

private lemma nu_cosTwoTheta_pow_eq_zero {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    {k : ℕ} {C : ℝ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_sph : ∀ h : GL (Fin 2) ℝ, ν (fun g ↦ sphericalInduced γ₁ γ₂ (g * h)) = 0)
    (α : ℝ) (m : ℕ) :
    ν (fun g ↦ sphericalInduced γ₁ γ₂ g *
      ((cosTwoThetaRatio (g * rotO2 false α) : ℝ) : ℂ) ^ m) = 0 := by
  have hmain : ∀ j : ℕ, ∀ r ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      ν (radialFamily γ₁ γ₂ j α r) = 0 := by
    intro j
    induction j with
    | zero =>
      intro r hr
      have hr1 : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      let h₀ : GL (Fin 2) ℝ := rotO2 false α * diagStretchGL r hr1
      let a₀ : ℂ := ((Real.sqrt (1 - r) * Real.sqrt (1 + r) : ℝ) : ℂ) ^ (-(Complex.I * γ₂ + 1 / 2))
      have heq : radialFamily γ₁ γ₂ 0 α r = a₀ • fun g ↦ sphericalInduced γ₁ γ₂ (g * h₀) := by
        ext g; exact radialFamily_zero_eq_sphericalInduced γ₁ γ₂ α hr g
      have hps : IsSmoothPrincipalSeries γ₁ γ₂ (fun g ↦ sphericalInduced γ₁ γ₂ (g * h₀)) :=
        isSmoothPrincipalSeries_right_mul (isSmoothPrincipalSeries_sphericalInduced γ₁ γ₂) h₀
      rw [heq, hν_smul a₀ hps, hν_sph h₀, mul_zero]
    | succ j ih =>
      intro r₀ hr₀
      have hder := smoothPS_hasDerivAt_param hν_add hν_smul hν_bd isOpen_Ioo hr₀
        (fun t ht ↦ isSmoothPrincipalSeries_radialFamily γ₁ γ₂ j α ht)
        (radialFamily_smooth j α)
        (fun g ↦ radialFamily_hasDerivAt γ₁ γ₂ j α hr₀ g)
      have hconst : (fun t ↦ ν (radialFamily γ₁ γ₂ j α t)) =ᶠ[𝓝 r₀] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hr₀] with t ht
        exact ih t ht
      have hder0 : HasDerivAt (fun t ↦ ν (radialFamily γ₁ γ₂ j α t)) 0 r₀ :=
        (hasDerivAt_const r₀ (0 : ℂ)).congr_of_eventuallyEq hconst
      have heq0 : ν ((-(((Complex.I * (γ₁ - γ₂) - 1) / 2) - (j : ℂ))) •
          radialFamily γ₁ γ₂ (j + 1) α r₀) = 0 := hder.unique hder0
      rw [hν_smul _ (isSmoothPrincipalSeries_radialFamily γ₁ γ₂ (j + 1) α hr₀)] at heq0
      have hcoeff_ne : (-(((Complex.I * (γ₁ - γ₂) - 1) / 2) - (j : ℂ))) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.neg_re, Complex.sub_re, Complex.div_ofNat, Complex.mul_re, Complex.I_re,
          Complex.I_im, zero_mul, zero_sub, Complex.one_re, Complex.natCast_re,
          Complex.zero_re] at hre
        linarith
      exact (mul_eq_zero.mp heq0).resolve_left hcoeff_ne
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hspec := hmain m 0 h0_mem
  have heq : radialFamily γ₁ γ₂ m α 0 =
      fun g ↦ sphericalInduced γ₁ γ₂ g * ((cosTwoThetaRatio (g * rotO2 false α) : ℝ) : ℂ) ^ m := by
    ext g; simp [radialFamily]
  rwa [heq] at hspec

/-! ### 3. Finite roots-of-unity Fourier mode reconstruction and cyclicity -/

private lemma nu_psFourierMode_sign_nat {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    {k : ℕ} {C : ℝ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_sph : ∀ h : GL (Fin 2) ℝ, ν (fun g ↦ sphericalInduced γ₁ γ₂ (g * h)) = 0)
    (m : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ν (psFourierMode γ₁ γ₂ (s * m)) = 0 := by
  let M : ℕ := 2 * m + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_cne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hM_rne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  let α : Fin M → ℝ := fun j ↦ Real.pi * (j : ℝ) / (M : ℝ)
  let F : Fin M → GL (Fin 2) ℝ → ℂ := fun j g ↦
    sphericalInduced γ₁ γ₂ g *
      ((cosTwoThetaRatio (g * rotO2 false (α j)) : ℝ) : ℂ) ^ m
  let c : Fin M → ℂ := fun j ↦ (2 : ℂ) ^ m * ζ ^ (-(s * (m : ℤ) * (j : ℤ)))
  let A : GL (Fin 2) ℝ → ℂ := ∑ j : Fin M, c j • F j
  have hF_ps : ∀ j : Fin M, IsSmoothPrincipalSeries γ₁ γ₂ (F j) := fun j ↦ by
    refine ⟨fun b hb g ↦ ?_, ?_⟩
    · simp only [F, mul_assoc b, cosTwoThetaRatio_borel_mul hb,
        isInPrincipalSeries_sphericalInduced γ₁ γ₂ b hb g]
      ring
    · have heq : (fun θ : ℝ ↦ F j (rotO2 false θ)) =
          fun θ ↦ ((Real.cos (2 * (θ + α j)) : ℝ) : ℂ) ^ m := by
        ext θ
        have hsph : sphericalInduced γ₁ γ₂ (rotO2 false θ) = 1 := by
          simpa only [one_mul, sphericalInduced_one] using
            sphericalInduced_mul_orthogonal γ₁ γ₂ 1 (rotO2 false θ)
              (rotO2_mem_orthogonalGroup false θ)
        dsimp only [F]
        rw [hsph, one_mul, rotO2_false_add, cosTwoThetaRatio_rotO2_false]
      rw [heq]
      exact (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))).pow m
  have hA_ps : IsSmoothPrincipalSeries γ₁ γ₂ A :=
    isSmoothPrincipalSeries_sum γ₁ γ₂ Finset.univ (fun j ↦ c j • F j)
      fun j _ ↦ isSmoothPrincipalSeries_smul (c j) (hF_ps j)
  have hM_ps : IsSmoothPrincipalSeries γ₁ γ₂ ((M : ℂ) • psFourierMode γ₁ γ₂ (s * m)) :=
    isSmoothPrincipalSeries_smul (M : ℂ) (isSmoothPrincipalSeries_psFourierMode γ₁ γ₂ (s * m))
  have hζM : ζ ^ M = 1 := by
    rw [show ζ ^ M = Complex.exp ((M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ))) from
      (Complex.exp_nat_mul _ M).symm, mul_div_cancel₀ _ hM_cne,
      show (2 * (Real.pi : ℂ) * Complex.I) = ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hgeom : ∀ d : ℤ, d.natAbs < M →
      (∑ j : Fin M, (ζ ^ d) ^ (j : ℕ)) = if d = 0 then (M : ℂ) else 0 := fun d hd_lt ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (ζ ^ d) ^ j)]
    by_cases hd : d = 0
    · simp [hd, M]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
      have hzd_ne : ζ ^ d ≠ 1 := by
        intro h1
        rw [← Complex.exp_int_mul _ d] at h1
        obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiv : ((d : ℂ) / (M : ℂ)) = (q : ℂ) := by
          apply mul_left_cancel₀ h2piI
          linear_combination hq
        have hre_div : (d : ℝ) / (M : ℝ) = (q : ℝ) := by
          have := congrArg Complex.re hdiv
          simpa using this
        have hdz : d = q * (M : ℤ) := by
          have h1' : (d : ℝ) = (q : ℝ) * (M : ℝ) := (div_eq_iff hM_rne).mp hre_div
          exact_mod_cast h1'
        have hq0 : q ≠ 0 := by rintro rfl; simp only [zero_mul] at hdz; exact hd hdz
        have hna : M ≤ d.natAbs := by
          rw [hdz, Int.natAbs_mul]
          exact Nat.le_mul_of_pos_left M (Int.natAbs_pos.mpr hq0)
        omega
      rw [geom_sum_eq hzd_ne]
      have hpow1 : (ζ ^ d) ^ M = 1 := by
        rw [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
          _root_.zpow_natCast, hζM, _root_.one_zpow]
      rw [hpow1, sub_self, zero_div]
  have hA_rot : ∀ θ : ℝ,
      A (rotO2 false θ) = ((M : ℂ) • psFourierMode γ₁ γ₂ (s * m)) (rotO2 false θ) := fun θ ↦ by
    have hsph : sphericalInduced γ₁ γ₂ (rotO2 false θ) = 1 := by
      simpa only [one_mul, sphericalInduced_one] using
        sphericalInduced_mul_orthogonal γ₁ γ₂ 1 (rotO2 false θ) (rotO2_mem_orthogonalGroup false θ)
    have hcos_exp : ∀ j : Fin M,
        2 * ((cosTwoThetaRatio (rotO2 false θ * rotO2 false (α j)) : ℝ) : ℂ) =
          Complex.exp (2 * Complex.I * (θ : ℂ)) * ζ ^ (j : ℤ) +
            Complex.exp (-2 * Complex.I * (θ : ℂ)) * ζ ^ (-(j : ℤ)) := fun j ↦ by
      rw [rotO2_false_add, cosTwoThetaRatio_rotO2_false, Complex.ofReal_cos]
      have h2cos : 2 * Complex.cos ((2 * (θ + α j) : ℝ) : ℂ) =
          Complex.exp ((2 * (θ + α j) : ℝ) * Complex.I) +
            Complex.exp (-((2 * (θ + α j) : ℝ) * Complex.I)) := by
        simp only [Complex.cos]; ring
      rw [h2cos]
      have hp : ((2 * (θ + α j) : ℝ) : ℂ) * Complex.I =
          2 * Complex.I * (θ : ℂ) + (j : ℤ) * (2 * Real.pi * Complex.I / (M : ℂ)) := by
        dsimp [α]; push_cast; field_simp [hM_cne]
      have hn : -(((2 * (θ + α j) : ℝ) : ℂ) * Complex.I) =
          -2 * Complex.I * (θ : ℂ) +
            (((-(j : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I / (M : ℂ)) := by
        rw [hp]; push_cast; ring
      rw [hn, hp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul]
    have hterm_exp : ∀ j : Fin M,
        (c j • F j) (rotO2 false θ) =
          ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℂ) * Complex.exp (2 * ((2 * (r : ℤ) - m : ℤ) : ℂ) * Complex.I * θ)) *
              (ζ ^ (2 * (r : ℤ) - m - s * m)) ^ (j : ℕ) := fun j ↦ by
      rw [Pi.smul_apply, smul_eq_mul]
      have hFj : (2 : ℂ) ^ m * F j (rotO2 false θ) =
          (2 * ((cosTwoThetaRatio (rotO2 false θ * rotO2 false (α j)) : ℝ) : ℂ)) ^ m := by
        dsimp [F]; rw [hsph, one_mul, mul_pow]
      calc c j * F j (rotO2 false θ)
          = ζ ^ (-(s * (m : ℤ) * (j : ℤ))) * ((2 : ℂ) ^ m * F j (rotO2 false θ)) := by
              dsimp [c]; ring
        _ = ζ ^ (-(s * (m : ℤ) * (j : ℤ))) *
              (Complex.exp (2 * Complex.I * (θ : ℂ)) * ζ ^ (j : ℤ) +
                Complex.exp (-2 * Complex.I * (θ : ℂ)) * ζ ^ (-(j : ℤ))) ^ m := by
              rw [hFj, hcos_exp j]
        _ = ζ ^ (-(s * (m : ℤ) * (j : ℤ))) * ∑ r ∈ Finset.range (m + 1),
              (Complex.exp (2 * Complex.I * (θ : ℂ)) * ζ ^ (j : ℤ)) ^ r *
                (Complex.exp (-2 * Complex.I * (θ : ℂ)) * ζ ^ (-(j : ℤ))) ^ (m - r) *
                (m.choose r : ℂ) := by rw [add_pow]
        _ = ∑ r ∈ Finset.range (m + 1),
              ((m.choose r : ℂ) * Complex.exp (2 * ((2 * (r : ℤ) - m : ℤ) : ℂ) * Complex.I * θ)) *
                (ζ ^ (2 * (r : ℤ) - m - s * m)) ^ (j : ℕ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              have hexp_eq : Complex.exp (2 * Complex.I * (θ : ℂ)) ^ r *
                  Complex.exp (-2 * Complex.I * (θ : ℂ)) ^ (m - r) =
                  Complex.exp (2 * ((2 * (r : ℤ) - m : ℤ) : ℂ) * Complex.I * θ) := by
                rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
                congr 1; rw [Nat.cast_sub hrm]; push_cast; ring
              have hzeta_eq : ζ ^ (-(s * (m : ℤ) * (j : ℤ))) *
                  ((ζ ^ (j : ℤ)) ^ r * (ζ ^ (-(j : ℤ))) ^ (m - r)) =
                  (ζ ^ (2 * (r : ℤ) - m - s * m)) ^ (j : ℕ) := by
                rw [← _root_.zpow_natCast (ζ ^ (j : ℤ)) r,
                  ← _root_.zpow_natCast (ζ ^ (-(j : ℤ))) (m - r),
                  ← _root_.zpow_mul, ← _root_.zpow_mul,
                  ← _root_.zpow_add₀ hζ_ne, ← _root_.zpow_add₀ hζ_ne,
                  ← _root_.zpow_natCast (ζ ^ _), ← _root_.zpow_mul]
                congr 1; rw [Nat.cast_sub hrm]; ring
              calc ζ ^ (-(s * (m : ℤ) * (j : ℤ))) *
                    ((Complex.exp (2 * Complex.I * (θ : ℂ)) * ζ ^ (j : ℤ)) ^ r *
                      (Complex.exp (-2 * Complex.I * (θ : ℂ)) * ζ ^ (-(j : ℤ))) ^ (m - r) *
                      (m.choose r : ℂ))
                  = (m.choose r : ℂ) *
                      (Complex.exp (2 * Complex.I * (θ : ℂ)) ^ r *
                        Complex.exp (-2 * Complex.I * (θ : ℂ)) ^ (m - r)) *
                      (ζ ^ (-(s * (m : ℤ) * (j : ℤ))) *
                        ((ζ ^ (j : ℤ)) ^ r * (ζ ^ (-(j : ℤ))) ^ (m - r))) := by
                      rw [mul_pow, mul_pow]; ring
                _ = _ := by rw [hexp_eq, hzeta_eq]
    calc A (rotO2 false θ)
        = ∑ j : Fin M, (c j • F j) (rotO2 false θ) := by simp [A]
      _ = ∑ j : Fin M, ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℂ) * Complex.exp (2 * ((2 * (r : ℤ) - m : ℤ) : ℂ) * Complex.I * θ)) *
              (ζ ^ (2 * (r : ℤ) - m - s * m)) ^ (j : ℕ) :=
          Finset.sum_congr rfl fun j _ ↦ hterm_exp j
      _ = ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℂ) * Complex.exp (2 * ((2 * (r : ℤ) - m : ℤ) : ℂ) * Complex.I * θ)) *
              ∑ j : Fin M, (ζ ^ (2 * (r : ℤ) - m - s * m)) ^ (j : ℕ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ r ∈ Finset.range (m + 1),
            ((m.choose r : ℂ) * Complex.exp (2 * ((2 * (r : ℤ) - m : ℤ) : ℂ) * Complex.I * θ)) *
              (if 2 * (r : ℤ) - m - s * m = 0 then (M : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hbd : (2 * (r : ℤ) - m - s * m).natAbs < M := by
            rcases hs with rfl | rfl <;> omega
          rw [hgeom _ hbd]
      _ = ((M : ℂ) • psFourierMode γ₁ γ₂ (s * m)) (rotO2 false θ) := by
          rw [Pi.smul_apply, smul_eq_mul, psFourierMode_rotO2_false]
          rcases hs with rfl | rfl
          · have hsum_m : ∀ r ∈ Finset.range (m + 1),
                (if 2 * (r : ℤ) - m - 1 * m = 0 then (M : ℂ) else 0) =
                  if r = m then (M : ℂ) else 0 := fun r _ ↦ by
              split_ifs with h1 h2 h2
              · rfl
              · exfalso; apply h2; omega
              · exfalso; apply h1; omega
              · rfl
            rw [Finset.sum_congr rfl fun r hr ↦ by rw [hsum_m r hr]]
            simp [Finset.mem_range.mpr (Nat.lt_succ_self m)]; ring
          · have hsum_0 : ∀ r ∈ Finset.range (m + 1),
                (if 2 * (r : ℤ) - m - (-1) * m = 0 then (M : ℂ) else 0) =
                  if r = 0 then (M : ℂ) else 0 := fun r _ ↦ by
              split_ifs with h1 h2 h2
              · rfl
              · exfalso; apply h2; omega
              · exfalso; apply h1; omega
              · rfl
            rw [Finset.sum_congr rfl fun r hr ↦ by rw [hsum_0 r hr]]
            simp [Finset.mem_range.mpr (Nat.zero_lt_succ m)]; ring
  have hA_eq : A = (M : ℂ) • psFourierMode γ₁ γ₂ (s * m) :=
    funext (eq_of_isInPrincipalSeries_rotO2_eq hA_ps.1 hM_ps.1 hA_rot)
  have hν_sum : ν A = ∑ j : Fin M, ν (c j • F j) := by
    dsimp [A]
    clear hA_eq hA_ps hA_rot
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := hν_smul 0 (isSmoothPrincipalSeries_zero γ₁ γ₂)
      simpa using h0
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        hν_add (isSmoothPrincipalSeries_smul _ (hF_ps a))
          (isSmoothPrincipalSeries_sum γ₁ γ₂ t (fun j ↦ c j • F j)
            fun j _ ↦ isSmoothPrincipalSeries_smul _ (hF_ps j)),
        ih]
  have hν_zero : ν A = 0 := by
    rw [hν_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hν_smul (c j) (hF_ps j), nu_cosTwoTheta_pow_eq_zero hγ hν_add hν_smul hν_bd hν_sph (α j) m,
      mul_zero]
  rw [hA_eq, hν_smul (M : ℂ) (isSmoothPrincipalSeries_psFourierMode γ₁ γ₂ (s * m))] at hν_zero
  exact (mul_eq_zero.mp hν_zero).resolve_left hM_cne

/-- **Cyclicity of the spherical orbit in $\mathcal{V}_\gamma^{(t)}$**: for `1 < (γ₁ - γ₂).im`,
any finite-order continuous linear functional `ν` on `IsSmoothPrincipalSeries γ₁ γ₂` vanishing on
all right translates `g ↦ sphericalInduced γ₁ γ₂ (g * h)` vanishes identically on
`IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem smoothPS_eq_zero_of_orthogonal_translates {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    {k : ℕ} {C : ℝ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_sph : ∀ h : GL (Fin 2) ℝ, ν (fun g ↦ sphericalInduced γ₁ γ₂ (g * h)) = 0)
    {F : GL (Fin 2) ℝ → ℂ} (hF : IsSmoothPrincipalSeries γ₁ γ₂ F) :
    ν F = 0 := by
  have hν_mode : ∀ n : ℤ, ν (psFourierMode γ₁ γ₂ n) = 0 := fun n ↦ by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · simpa using nu_psFourierMode_sign_nat hγ hν_add hν_smul hν_bd hν_sph m 1 (Or.inl rfl)
    · simpa using nu_psFourierMode_sign_nat hγ hν_add hν_smul hν_bd hν_sph m (-1) (Or.inr rfl)
  have hν_sub : ∀ {F₁ F₂}, IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ - F₂) = ν F₁ - ν F₂ := fun h1 h2 ↦ by
    have h := hν_add h1 (isSmoothPrincipalSeries_smul (-1) h2)
    rw [hν_smul (-1) h2] at h
    simpa only [sub_eq_add_neg, neg_smul, one_smul, neg_one_mul] using h
  have hC_nn : 0 ≤ C := by
    have h0 : ‖ν (0 : GL (Fin 2) ℝ → ℂ)‖ ≤ C * 1 :=
      hν_bd (isSmoothPrincipalSeries_zero γ₁ γ₂) 1 fun _ _ _ ↦ by simp
    have hν0 : ν (0 : GL (Fin 2) ℝ → ℂ) = 0 := by
      simpa using hν_smul 0 (isSmoothPrincipalSeries_zero γ₁ γ₂)
    rw [hν0, norm_zero, mul_one] at h0
    exact h0
  let G : (Fin 1 → ℝ) → ℂ := fun x ↦ F (rotO2 false (Real.pi * x 0))
  have hG_cd : ContDiff ℝ ⊤ G :=
    hF.2.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0))
  have hG_per : ∀ m : Fin 1 → ℤ, Function.Periodic G fun i ↦ (m i : ℝ) := fun m x ↦ by
    dsimp only [G]
    have hx : Real.pi * (x 0 + (m 0 : ℝ)) = Real.pi * x 0 + (m 0) • Real.pi := by
      simp [zsmul_eq_mul]; ring
    rw [Pi.add_apply, hx]
    exact (isInPrincipalSeries_rotO2_periodic hF.1).zsmul (m 0) (Real.pi * x 0)
  obtain ⟨f, _, hf_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG_cd.continuous hG_per
  have hf_smooth : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 1) :=
    TauCeti.UnitAddTorus.mem_smoothFunctions.mpr
      (by simpa [funext hf_eq] using hG_cd.of_le le_top)
  suffices hnorm : ∀ ε > 0, ‖ν F‖ ≤ C * ε by
    by_contra hne
    have hpos : 0 < ‖ν F‖ := norm_pos_iff.mpr hne
    have hε : 0 < ‖ν F‖ / (2 * (C + 1)) := by positivity
    have hle := hnorm _ hε
    have hlt : C * (‖ν F‖ / (2 * (C + 1))) < ‖ν F‖ := by
      calc C * (‖ν F‖ / (2 * (C + 1))) = (C / (2 * (C + 1))) * ‖ν F‖ := by ring
        _ < 1 * ‖ν F‖ := mul_lt_mul_of_pos_right (by rw [div_lt_one (by positivity)]; linarith) hpos
        _ = ‖ν F‖ := one_mul _
    linarith
  intro ε hε
  obtain ⟨s, hs_bd⟩ :=
    (TauCeti.UnitAddTorus.eventually_derivBound_sub_sum hf_smooth k hε).exists
  let approx : GL (Fin 2) ℝ → ℂ :=
    ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • psFourierMode γ₁ γ₂ (n 0)
  have happrox_ps : IsSmoothPrincipalSeries γ₁ γ₂ approx :=
    isSmoothPrincipalSeries_sum γ₁ γ₂ s _
      fun n _ ↦ isSmoothPrincipalSeries_smul _ (isSmoothPrincipalSeries_psFourierMode γ₁ γ₂ (n 0))
  have hν_approx : ν approx = 0 := by
    dsimp [approx]
    clear hs_bd happrox_ps
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa using hν_smul 0 (isSmoothPrincipalSeries_zero γ₁ γ₂)
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, hν_add (isSmoothPrincipalSeries_smul _
        (isSmoothPrincipalSeries_psFourierMode γ₁ γ₂ (a 0))) (isSmoothPrincipalSeries_sum γ₁ γ₂ t
        _ fun n _ ↦ isSmoothPrincipalSeries_smul _ (isSmoothPrincipalSeries_psFourierMode γ₁ γ₂
          (n 0))),
        hν_smul _ (isSmoothPrincipalSeries_psFourierMode γ₁ γ₂ (a 0)), hν_mode (a 0), mul_zero,
        zero_add, ih]
  let R : GL (Fin 2) ℝ → ℂ := F - approx
  have hR_ps : IsSmoothPrincipalSeries γ₁ γ₂ R := isSmoothPrincipalSeries_sub hF happrox_ps
  have hν_R : ν R = ν F := by rw [hν_sub hF happrox_ps, hν_approx, sub_zero]
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ Real.pi⁻¹)
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x ↦ ?_
    have hpi_le : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have hconst_norm : ‖(fun _ : Fin 1 ↦ Real.pi⁻¹)‖ = Real.pi⁻¹ := by
      rw [pi_norm_const, Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    calc ‖L x‖ = ‖x‖ * ‖(fun _ : Fin 1 ↦ Real.pi⁻¹)‖ := by
          simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
            norm_smul]
      _ = ‖x‖ * Real.pi⁻¹ := by rw [hconst_norm]
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hpi_le (norm_nonneg x)
      _ = 1 * ‖x‖ := by ring
  let diffT : UnitAddTorus (Fin 1) → ℂ :=
    f - ∑ n ∈ s, UnitAddTorus.mFourierCoeff f n • ⇑(UnitAddTorus.mFourier n)
  let diff_coe : (Fin 1 → ℝ) → ℂ := fun x ↦ diffT (fun i ↦ (x i : UnitAddCircle))
  have hdiff_cd : ContDiff ℝ ⊤ diff_coe := by
    have heq_sub : diff_coe = fun x : Fin 1 → ℝ ↦ G x - ∑ n ∈ s,
        UnitAddTorus.mFourierCoeff f n *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 1, (n i : ℂ) * (x i : ℂ)) := by
      ext x
      simp [diff_coe, diffT, hf_eq x, TauCeti.UnitAddTorus.mFourier_coe_apply]
    rw [heq_sub]
    refine hG_cd.sub (ContDiff.sum fun n _ ↦ contDiff_const.mul ?_)
    exact Complex.contDiff_exp.comp
      (contDiff_const.mul (ContDiff.sum fun i _ ↦
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) i))))
  have hR_eq : (fun θ : ℝ ↦ R (rotO2 false θ)) = diff_coe ∘ L := by
    ext θ
    have hLx : ∀ n : Fin 1 → ℤ,
        UnitAddTorus.mFourier n (fun i ↦ ((L θ i : ℝ) : UnitAddCircle)) =
          psFourierMode γ₁ γ₂ (n 0) (rotO2 false θ) := fun n ↦ by
      rw [TauCeti.UnitAddTorus.mFourier_coe_apply, psFourierMode_rotO2_false]
      congr 1
      simp only [Fin.sum_univ_one, L, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_inv]
      calc 2 * Real.pi * Complex.I * ((n 0 : ℂ) * ((θ : ℂ) * (Real.pi : ℂ)⁻¹))
          = 2 * (n 0 : ℂ) * Complex.I * (θ : ℂ) * ((Real.pi : ℂ) * (Real.pi : ℂ)⁻¹) := by ring
        _ = 2 * (n 0 : ℂ) * Complex.I * (θ : ℂ) := by
            rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), mul_one]
    have hFθ : F (rotO2 false θ) = f (fun i ↦ ((L θ i : ℝ) : UnitAddCircle)) := by
      rw [hf_eq (L θ)]
      dsimp only [G, L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm θ Real.pi⁻¹, mul_inv_cancel_left₀ Real.pi_ne_zero]
    simp only [Function.comp_def, diff_coe, diffT, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hLx]
    simp [R, approx, hFθ]
  have hderiv_le : ∀ j ≤ k, ∀ θ : ℝ,
      ‖iteratedDeriv j (fun θ ↦ R (rotO2 false θ)) θ‖ ≤ ε := fun j hj θ ↦ by
    rw [hR_eq, iteratedDeriv_eq_iteratedFDeriv]
    have hop := (iteratedFDeriv ℝ j (diff_coe ∘ L) θ).le_opNorm (fun _ : Fin j ↦ (1 : ℝ))
    have hprod1 : (∏ _ : Fin j, ‖(1 : ℝ)‖) = 1 := by simp
    rw [hprod1, mul_one] at hop
    have hcomp := ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le L hdiff_cd θ (i := j) le_top
    have hf_le := hs_bd.norm_iteratedFDeriv_le hj (L θ)
    have hpow_le : ‖L‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg L) hL_norm
    calc ‖(iteratedFDeriv ℝ j (diff_coe ∘ L) θ) fun _ ↦ 1‖
        ≤ ‖iteratedFDeriv ℝ j (diff_coe ∘ L) θ‖ := hop
      _ ≤ ‖iteratedFDeriv ℝ j diff_coe (L θ)‖ * ‖L‖ ^ j := hcomp
      _ ≤ ε * 1 := mul_le_mul hf_le hpow_le (pow_nonneg (norm_nonneg L) j) hε.le
      _ = ε := mul_one ε
  rw [← hν_R]
  exact hν_bd hR_ps ε hderiv_le

end HeckeBaxter
end Papers.arxiv_2507_09979
