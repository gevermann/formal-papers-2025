module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Rinaldi, Alvise Sommariva, Marco
   Vianello, "Effective numerical integration on complex shaped elements by discrete signed
   measures", arXiv:2510.23069v1, https://arxiv.org/abs/2510.23069. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2510_23069.ChebyshevProduct
public import TauCeti.Analysis.Green.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Planar Green Antiderivatives and Box Chebyshev Lebesgue Density

This module complements `Papers.arxiv_2510_23069.ChebyshevProduct` with the planar Green
antiderivative infrastructure and Lebesgue-density bridge used by the spline-curvilinear
formalization in Rinaldi, Sommariva, and Vianello (arXiv:2510.23069):

1. **Explicit `x`-antiderivatives for planar Green integration**: univariate polynomial
   antiderivatives `chebAntiderivPoly` of `T_k`, globally `C^∞` bivariate `x`-antiderivatives
   `chebBoxAntideriv` satisfying `TauCeti.Green.curl 0 P = p`, and degree bounds for composition
   along polynomial arcs.
2. **Planar `ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2)` bridge**: volume-preserving measurable equivalence
   `complexToEuclidean2` identifying `ℂ` and `EuclideanSpace ℝ (Fin 2)` for Green–Chebyshev
   integration.
3. **Weighted Lebesgue density representation of `boxChebyshevMeasure`**: the exact density
   identity `boxChebyshevMeasure a b = (volume.restrict (boxSet a b)).withDensity ...`,
   almost-everywhere positivity on `boxSet a b`, the reciprocal bound
   `1 / σ_B(x) ≤ ∏ k, (b k - a k) / 2`, and absolute continuity / domination of restricted
   Lebesgue measure on any measurable `Ω ⊆ boxSet a b`.

## Main declarations

* `Papers.arxiv_2510_23069.chebAntiderivPoly`, `Papers.arxiv_2510_23069.chebBoxAntideriv`,
  `Papers.arxiv_2510_23069.curl_zero_chebBoxAntideriv`,
  `Papers.arxiv_2510_23069.exists_poly_chebBoxAntideriv_comp`.
* `Papers.arxiv_2510_23069.complexToEuclidean2`,
  `Papers.arxiv_2510_23069.volume_preserving_complexToEuclidean2`.
* `Papers.arxiv_2510_23069.boxChebyshevDensity`,
  `Papers.arxiv_2510_23069.boxChebyshevWeightRecip`,
  `Papers.arxiv_2510_23069.boxChebyshevMeasure_eq_withDensity`,
  `Papers.arxiv_2510_23069.volume_restrict_le_smul_boxChebyshevMeasure`.

## Source correspondence

* `main_arxiv.tex` (arXiv:2510.23069v1):
  - Section 3.1 (L292–335): `chebBoxAntideriv`, `curl_zero_chebBoxAntideriv`,
    `exists_poly_chebBoxAntideriv_comp`, `complexToEuclidean2`,
    `boxChebyshevMeasure_eq_withDensity`, `volume_restrict_le_smul_boxChebyshevMeasure`.
-/

public section

namespace Papers.arxiv_2510_23069

open MeasureTheory Polynomial
open scoped BigOperators ENNReal Polynomial

noncomputable section

/-! ### Section 1: Explicit `x`-Antiderivatives for Planar Green Integration -/

section PlanarGreenAntiderivative

/-- Explicit univariate polynomial antiderivative of `Polynomial.Chebyshev.T ℝ k`. -/
@[expose] def chebAntiderivPoly : ℕ → ℝ[X]
  | 0 => Polynomial.X
  | 1 => Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2
  | k + 2 =>
    Polynomial.C (2 * ((k + 2 : ℝ) + 1))⁻¹ * Chebyshev.T ℝ ((k : ℤ) + 3) -
      Polynomial.C (2 * ((k + 2 : ℝ) - 1))⁻¹ * Chebyshev.T ℝ ((k : ℤ) + 1)

theorem chebAntiderivPoly_zero : chebAntiderivPoly 0 = Polynomial.X := rfl

theorem chebAntiderivPoly_one :
    chebAntiderivPoly 1 = Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 := rfl

theorem chebAntiderivPoly_add_two (k : ℕ) :
    chebAntiderivPoly (k + 2) =
      Polynomial.C (2 * ((k + 2 : ℝ) + 1))⁻¹ * Chebyshev.T ℝ ((k : ℤ) + 3) -
        Polynomial.C (2 * ((k + 2 : ℝ) - 1))⁻¹ * Chebyshev.T ℝ ((k : ℤ) + 1) := rfl

/-- Exact derivative property: `(chebAntiderivPoly k).derivative = Chebyshev.T ℝ k`. -/
@[simp]
theorem derivative_chebAntiderivPoly (k : ℕ) :
    (chebAntiderivPoly k).derivative = Chebyshev.T ℝ k := by
  rcases k with _ | _ | k
  · simp [chebAntiderivPoly_zero]
  · rw [chebAntiderivPoly_one, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      ← mul_assoc, ← map_mul]; simp
  · rw [chebAntiderivPoly_add_two, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_C_mul, Chebyshev.T_derivative_eq_U, Chebyshev.T_derivative_eq_U,
      show (k : ℤ) + 3 - 1 = (k : ℤ) + 2 by omega, show (k : ℤ) + 1 - 1 = (k : ℤ) by omega]
    have h1 : (2 * ((k + 2 : ℝ) + 1))⁻¹ * (((k : ℤ) + 3 : ℤ) : ℝ) = 1 / 2 := by
      push_cast; have hk : (k : ℝ) + 2 + 1 ≠ 0 := by positivity
      field_simp [hk]; ring
    have h2 : (2 * ((k + 2 : ℝ) - 1))⁻¹ * (((k : ℤ) + 1 : ℤ) : ℝ) = 1 / 2 := by
      push_cast; have hk : (1 : ℝ) + k ≠ 0 := by positivity
      rw [show (k : ℝ) + 2 - 1 = 1 + k by ring]; field_simp [hk]; ring
    rw [← Polynomial.C_eq_intCast, ← Polynomial.C_eq_intCast, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, h1, h2, ← mul_sub, ← Chebyshev.two_mul_T_eq_U_sub_U ℝ (k : ℤ),
      ← mul_assoc, ← Polynomial.C_ofNat, ← map_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one, one_mul]
    congr 2

/-- Degree bound: `(chebAntiderivPoly k).natDegree ≤ k + 1`. -/
theorem natDegree_chebAntiderivPoly_le (k : ℕ) : (chebAntiderivPoly k).natDegree ≤ k + 1 := by
  rcases k with _ | _ | k
  · simp [chebAntiderivPoly_zero]
  · rw [chebAntiderivPoly_one]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
  · rw [chebAntiderivPoly_add_two]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [show (k : ℤ) + 3 = ((k + 3 : ℕ) : ℤ) by push_cast; ring]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_le_of_degree_le (Chebyshev.degree_T_le (k + 3))).trans (by omega))
    · rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_le_of_degree_le (Chebyshev.degree_T_le (k + 1))).trans (by omega))

/-- Explicit bivariate `x`-antiderivative `P_{i₁, i₂}(x, y)` on `ℂ` (identifying `x = z.re`,
`y = z.im`) of `chebMode1D a₀ b₀ i₁ x * chebMode1D a₁ b₁ i₂ y`. -/
@[expose] def chebBoxAntideriv (a₀ b₀ a₁ b₁ : ℝ) (i₁ i₂ : ℕ) (z : ℂ) : ℝ :=
  ((b₀ - a₀) / 2 / Real.sqrt (TauCeti.chebyshevTNormSq i₁)) *
    (chebAntiderivPoly i₁).eval (boxCoordAffineInv a₀ b₀ z.re) * chebMode1D a₁ b₁ i₂ z.im

theorem chebBoxAntideriv_def (a₀ b₀ a₁ b₁ : ℝ) (i₁ i₂ : ℕ) (z : ℂ) :
    chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂ z =
      ((b₀ - a₀) / 2 / Real.sqrt (TauCeti.chebyshevTNormSq i₁)) *
        (chebAntiderivPoly i₁).eval ((2 * z.re - (a₀ + b₀)) / (b₀ - a₀)) *
        chebMode1D a₁ b₁ i₂ z.im := rfl

private def chebAntideriv1D (a₀ b₀ : ℝ) (i₁ : ℕ) (x : ℝ) : ℝ :=
  ((b₀ - a₀) / 2 / Real.sqrt (TauCeti.chebyshevTNormSq i₁)) *
    (chebAntiderivPoly i₁).eval (boxCoordAffineInv a₀ b₀ x)

private lemma chebBoxAntideriv_eq_mul (a₀ b₀ a₁ b₁ : ℝ) (i₁ i₂ : ℕ) :
    chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂ =
      fun z : ℂ ↦ chebAntideriv1D a₀ b₀ i₁ (Complex.reCLM z) *
        chebMode1D a₁ b₁ i₂ (Complex.imCLM z) := by
  ext z; simp [chebBoxAntideriv, chebAntideriv1D]

private lemma contDiff_boxCoordAffineInv (a b : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (boxCoordAffineInv a b) := by
  change ContDiff ℝ m fun x ↦ (2 * x - (a + b)) / (b - a)
  exact ((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _

private lemma contDiff_chebAntideriv1D (a₀ b₀ : ℝ) (i₁ : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (chebAntideriv1D a₀ b₀ i₁) := by
  change ContDiff ℝ m fun x ↦ ((b₀ - a₀) / 2 / Real.sqrt (TauCeti.chebyshevTNormSq i₁)) *
    (chebAntiderivPoly i₁).aeval (boxCoordAffineInv a₀ b₀ x)
  exact contDiff_const.mul
    (((chebAntiderivPoly i₁).contDiff_aeval m).comp (contDiff_boxCoordAffineInv a₀ b₀ m))

private lemma contDiff_chebMode1D (a₁ b₁ : ℝ) (i₂ : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (chebMode1D a₁ b₁ i₂) := by
  have heq : chebMode1D a₁ b₁ i₂ = fun y ↦ (Real.sqrt (TauCeti.chebyshevTNormSq i₂))⁻¹ *
      (Chebyshev.T ℝ i₂).aeval (boxCoordAffineInv a₁ b₁ y) := by
    ext y
    simp [chebMode1D_def, boxCoordAffineInv_def, TauCeti.normalizedChebyshevT_def, div_eq_inv_mul,
      Polynomial.aeval_def]
  rw [heq]
  exact contDiff_const.mul
    (((Chebyshev.T ℝ i₂).contDiff_aeval m).comp (contDiff_boxCoordAffineInv a₁ b₁ m))

/-- Every `chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂` is globally `C^m` on `ℂ` for every smoothness
order `m : WithTop ℕ∞` (in particular `ContDiff ℝ 1` and `ContDiff ℝ ⊤`). -/
@[fun_prop]
theorem contDiff_chebBoxAntideriv (a₀ b₀ a₁ b₁ : ℝ) (i₁ i₂ : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂) := by
  rw [chebBoxAntideriv_eq_mul]
  exact ((contDiff_chebAntideriv1D a₀ b₀ i₁ m).comp Complex.reCLM.contDiff).mul
    ((contDiff_chebMode1D a₁ b₁ i₂ m).comp Complex.imCLM.contDiff)

private lemma hasDerivAt_chebAntideriv1D {a₀ b₀ : ℝ} (ha : a₀ < b₀) (i₁ : ℕ) (x : ℝ) :
    HasDerivAt (chebAntideriv1D a₀ b₀ i₁) (chebMode1D a₀ b₀ i₁ x) x := by
  have hba : b₀ - a₀ ≠ 0 := (sub_pos.mpr ha).ne'
  have hlin : HasDerivAt (boxCoordAffineInv a₀ b₀) (2 / (b₀ - a₀)) x := by
    have hr : boxCoordAffineInv a₀ b₀ = fun u ↦ (2 / (b₀ - a₀)) * u - (a₀ + b₀) / (b₀ - a₀) := by
      ext u; rw [boxCoordAffineInv_def]; ring
    rw [hr]
    simpa using (((hasDerivAt_id x).const_mul (2 / (b₀ - a₀))).sub_const ((a₀ + b₀) / (b₀ - a₀)))
  have hpoly : HasDerivAt (fun u ↦ (chebAntiderivPoly i₁).eval (boxCoordAffineInv a₀ b₀ u))
      ((Chebyshev.T ℝ i₁).eval (boxCoordAffineInv a₀ b₀ x) * (2 / (b₀ - a₀))) x := by
    have hcomp := ((chebAntiderivPoly i₁).hasDerivAt (boxCoordAffineInv a₀ b₀ x)).comp x hlin
    rwa [derivative_chebAntiderivPoly] at hcomp
  have hmul := hpoly.const_mul ((b₀ - a₀) / 2 / Real.sqrt (TauCeti.chebyshevTNormSq i₁))
  have hval : ((b₀ - a₀) / 2 / Real.sqrt (TauCeti.chebyshevTNormSq i₁)) *
      ((Chebyshev.T ℝ i₁).eval (boxCoordAffineInv a₀ b₀ x) * (2 / (b₀ - a₀))) =
      chebMode1D a₀ b₀ i₁ x := by
    rw [chebMode1D_def, boxCoordAffineInv_def, TauCeti.normalizedChebyshevT_def]; field_simp [hba]
  rwa [hval] at hmul

/-- Exact Fréchet derivative of `chebBoxAntideriv` along `1 : ℂ` (representing `∂P/∂x`):
`(fderiv ℝ (chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂) z) 1` equals
`chebMode1D a₀ b₀ i₁ z.re * chebMode1D a₁ b₁ i₂ z.im`. -/
theorem fderiv_chebBoxAntideriv_one {a₀ b₀ : ℝ} (ha : a₀ < b₀) (a₁ b₁ : ℝ) (i₁ i₂ : ℕ) (z : ℂ) :
    fderiv ℝ (chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂) z (1 : ℂ) =
      chebMode1D a₀ b₀ i₁ z.re * chebMode1D a₁ b₁ i₂ z.im := by
  have hx : HasFDerivAt (fun w : ℂ ↦ chebAntideriv1D a₀ b₀ i₁ (Complex.reCLM w))
      ((chebMode1D a₀ b₀ i₁ z.re) • Complex.reCLM) z := by
    simpa [Function.comp_def] using
      (hasDerivAt_chebAntideriv1D ha i₁ z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  have hy_deriv : DifferentiableAt ℝ (chebMode1D a₁ b₁ i₂) z.im :=
    ((contDiff_chebMode1D a₁ b₁ i₂ 1).differentiable (by simp)).differentiableAt
  have hy : HasFDerivAt (fun w : ℂ ↦ chebMode1D a₁ b₁ i₂ (Complex.imCLM w))
      ((deriv (chebMode1D a₁ b₁ i₂) z.im) • Complex.imCLM) z := by
    simpa [Function.comp_def] using
      hy_deriv.hasDerivAt.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hprod : HasFDerivAt (chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂)
      ((chebAntideriv1D a₀ b₀ i₁ z.re) • ((deriv (chebMode1D a₁ b₁ i₂) z.im) • Complex.imCLM) +
        (chebMode1D a₁ b₁ i₂ z.im) • ((chebMode1D a₀ b₀ i₁ z.re) • Complex.reCLM)) z := by
    rw [chebBoxAntideriv_eq_mul]; exact hx.mul hy
  rw [hprod.fderiv]; simp [mul_comm]

/-- Planar Green curl identity for `(0, chebBoxAntideriv)`:
`TauCeti.Green.curl (fun _ ↦ 0) (chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂) z` equals
`chebMode1D a₀ b₀ i₁ z.re * chebMode1D a₁ b₁ i₂ z.im`. -/
theorem curl_zero_chebBoxAntideriv {a₀ b₀ : ℝ} (ha : a₀ < b₀) (a₁ b₁ : ℝ) (i₁ i₂ : ℕ) (z : ℂ) :
    TauCeti.Green.curl (fun _ ↦ (0 : ℝ)) (chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂) z =
      chebMode1D a₀ b₀ i₁ z.re * chebMode1D a₁ b₁ i₂ z.im := by
  rw [TauCeti.Green.curl_eq_deriv_slices (differentiableAt_const (0 : ℝ))
    ((contDiff_chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂ 1).differentiable one_ne_zero _)]
  have h1 : HasDerivAt (fun x : ℝ ↦ chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂ ⟨x, z.im⟩)
      (chebMode1D a₀ b₀ i₁ z.re * chebMode1D a₁ b₁ i₂ z.im) z.re := by
    simpa [chebBoxAntideriv, chebAntideriv1D] using
      (hasDerivAt_chebAntideriv1D ha i₁ z.re).mul_const (chebMode1D a₁ b₁ i₂ z.im)
  rw [h1.deriv, deriv_const, sub_zero]

/-- Bridge between bivariate product modes on `ℂ` and `boxChebBasisPoly` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem chebMode1D_mul_eq_boxChebBasisPoly (a b : Fin 2 → ℝ) (α : Fin 2 → ℕ) (z : ℂ) :
    chebMode1D (a 0) (b 0) (α 0) z.re * chebMode1D (a 1) (b 1) (α 1) z.im =
      boxChebBasisPoly a b α (WithLp.toLp 2 ![z.re, z.im]) := by
  rw [boxChebBasisPoly_def, Fin.prod_univ_two]; simp

theorem mem_boxSet_fin_two_iff (a b : Fin 2 → ℝ) (z : ℂ) :
    WithLp.toLp 2 ![z.re, z.im] ∈ boxSet a b ↔
      z.re ∈ Set.Icc (a 0) (b 0) ∧ z.im ∈ Set.Icc (a 1) (b 1) := by
  rw [mem_boxSet_iff, Fin.forall_fin_two]; simp

/-- Along any polynomial parametric arc `t ↦ ⟨p₁.eval t, p₂.eval t⟩`, the pullback of
`chebBoxAntideriv` is given by an explicit univariate polynomial of degree at most
`(i₁ + 1) * p₁.natDegree + i₂ * p₂.natDegree`. -/
theorem exists_poly_chebBoxAntideriv_comp (a₀ b₀ a₁ b₁ : ℝ) (i₁ i₂ : ℕ) (p₁ p₂ : ℝ[X]) :
    ∃ P : ℝ[X], P.natDegree ≤ (i₁ + 1) * p₁.natDegree + i₂ * p₂.natDegree ∧
      ∀ t : ℝ, chebBoxAntideriv a₀ b₀ a₁ b₁ i₁ i₂ ⟨p₁.eval t, p₂.eval t⟩ = P.eval t := by
  let L₁ : ℝ[X] := Polynomial.C (2 / (b₀ - a₀)) * p₁ - Polynomial.C ((a₀ + b₀) / (b₀ - a₀))
  let L₂ : ℝ[X] := Polynomial.C (2 / (b₁ - a₁)) * p₂ - Polynomial.C ((a₁ + b₁) / (b₁ - a₁))
  let c : ℝ := ((b₀ - a₀) / 2 / Real.sqrt (TauCeti.chebyshevTNormSq i₁)) *
    (Real.sqrt (TauCeti.chebyshevTNormSq i₂))⁻¹
  let P : ℝ[X] := Polynomial.C c * ((chebAntiderivPoly i₁).comp L₁ * (Chebyshev.T ℝ i₂).comp L₂)
  have hL₁ : L₁.natDegree ≤ p₁.natDegree :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_C_mul_le _ _) (by simp))
  have hL₂ : L₂.natDegree ≤ p₂.natDegree :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_C_mul_le _ _) (by simp))
  have hdeg₁ : ((chebAntiderivPoly i₁).comp L₁).natDegree ≤ (i₁ + 1) * p₁.natDegree :=
    Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul (natDegree_chebAntiderivPoly_le i₁) hL₁)
  have hdeg₂ : ((Chebyshev.T ℝ i₂).comp L₂).natDegree ≤ i₂ * p₂.natDegree :=
    Polynomial.natDegree_comp_le.trans
      (Nat.mul_le_mul (Polynomial.natDegree_le_of_degree_le (Chebyshev.degree_T_le i₂)) hL₂)
  refine ⟨P, (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg₁ hdeg₂)), fun t ↦ ?_⟩
  simp only [chebBoxAntideriv_def, chebMode1D_def, TauCeti.normalizedChebyshevT_def,
    P, c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, div_eq_mul_inv]
  have h1 : L₁.eval t = (2 * p₁.eval t - (a₀ + b₀)) * (b₀ - a₀)⁻¹ := by
    simp only [L₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring
  have h2 : L₂.eval t = (2 * p₂.eval t - (a₁ + b₁)) * (b₁ - a₁)⁻¹ := by
    simp only [L₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring
  rw [h1, h2]; ring

end PlanarGreenAntiderivative

/-! ### Section 2: `ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2)` Bridge -/

section ComplexBridge

/-- Measurable equivalence `ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2)` mapping `z` to
`WithLp.toLp 2 ![z.re, z.im]`. -/
@[expose] def complexToEuclidean2 : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  Complex.measurableEquivPi.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

@[simp, grind =]
theorem complexToEuclidean2_apply (z : ℂ) :
    complexToEuclidean2 z = WithLp.toLp 2 ![z.re, z.im] := rfl

@[simp, grind =]
theorem complexToEuclidean2_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexToEuclidean2.symm x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;> simp [complexToEuclidean2, Complex.measurableEquivPi_symm_apply]

@[fun_prop]
theorem continuous_complexToEuclidean2 : Continuous complexToEuclidean2 := by
  have heq : (complexToEuclidean2 : ℂ → EuclideanSpace ℝ (Fin 2)) =
      fun z ↦ WithLp.toLp 2 ![z.re, z.im] := funext complexToEuclidean2_apply
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

@[fun_prop]
theorem continuous_complexToEuclidean2_symm : Continuous complexToEuclidean2.symm := by
  have heq : (complexToEuclidean2.symm : EuclideanSpace ℝ (Fin 2) → ℂ) =
      fun x ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
    funext fun x ↦ Complex.ext (by simp) (by simp)
  rw [heq]
  exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).mul
      continuous_const)

/-- `complexToEuclidean2` preserves Lebesgue measure between `ℂ` and `EuclideanSpace ℝ (Fin 2)`.
-/
theorem volume_preserving_complexToEuclidean2 :
    MeasurePreserving complexToEuclidean2 volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp Complex.volume_preserving_equiv_pi

theorem volume_preserving_complexToEuclidean2_symm :
    MeasurePreserving complexToEuclidean2.symm volume volume :=
  volume_preserving_complexToEuclidean2.symm

theorem mem_boxSet_complexToEuclidean2_iff (a b : Fin 2 → ℝ) (z : ℂ) :
    complexToEuclidean2 z ∈ boxSet a b ↔
      z.re ∈ Set.Icc (a 0) (b 0) ∧ z.im ∈ Set.Icc (a 1) (b 1) :=
  mem_boxSet_fin_two_iff a b z

theorem chebMode1D_mul_eq_boxChebBasisPoly_complexToEuclidean2 (a b : Fin 2 → ℝ)
    (α : Fin 2 → ℕ) (z : ℂ) :
    chebMode1D (a 0) (b 0) (α 0) z.re * chebMode1D (a 1) (b 1) (α 1) z.im =
      boxChebBasisPoly a b α (complexToEuclidean2 z) :=
  chebMode1D_mul_eq_boxChebBasisPoly a b α z

end ComplexBridge

/-! ### Section 3: Box Chebyshev Lebesgue Density and Reciprocal Bound -/

section BoxDensity

/-- Product Chebyshev Lebesgue density `σ_B(x) = ∏ k, ((x k - a k) * (b k - x k))^(-1/2)`
on `boxSet a b`. -/
@[expose] def boxChebyshevDensity {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, (Real.sqrt ((x k - a k) * (b k - x k)))⁻¹

theorem boxChebyshevDensity_def {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    boxChebyshevDensity a b x =
      ∏ k : Fin d, (Real.sqrt ((x k - a k) * (b k - x k)))⁻¹ := rfl

theorem boxChebyshevDensity_nonneg {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ boxChebyshevDensity a b x :=
  Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)

@[fun_prop]
theorem measurable_boxChebyshevDensity {d : ℕ} (a b : Fin d → ℝ) :
    Measurable (boxChebyshevDensity a b) := by
  change Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
    ∏ k : Fin d, (Real.sqrt ((x k - a k) * (b k - x k)))⁻¹
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  have hk : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x k :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable
  fun_prop

/-- Reciprocal weight `1 / σ_B(x) = ∏ k, √((x k - a k) * (b k - x k))` on `boxSet a b`. -/
@[expose]
def boxChebyshevWeightRecip {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, Real.sqrt ((x k - a k) * (b k - x k))

theorem boxChebyshevWeightRecip_def {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    boxChebyshevWeightRecip a b x =
      ∏ k : Fin d, Real.sqrt ((x k - a k) * (b k - x k)) := rfl

theorem boxChebyshevWeightRecip_nonneg {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ boxChebyshevWeightRecip a b x :=
  Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _

@[fun_prop]
theorem continuous_boxChebyshevWeightRecip {d : ℕ} (a b : Fin d → ℝ) :
    Continuous (boxChebyshevWeightRecip a b) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
    ∏ k : Fin d, Real.sqrt ((x k - a k) * (b k - x k))
  refine continuous_finsetProd Finset.univ fun k _ ↦ ?_
  have hk : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x k :=
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k
  fun_prop

@[fun_prop]
theorem measurable_boxChebyshevWeightRecip {d : ℕ} (a b : Fin d → ℝ) :
    Measurable (boxChebyshevWeightRecip a b) :=
  (continuous_boxChebyshevWeightRecip a b).measurable

private lemma chebyshevWeight_affine_eq {a b : ℝ} (hab : a < b) (x : ℝ) :
    ENNReal.ofReal ((b - a) / 2)⁻¹ *
        ((Set.Ioc (-1 : ℝ) 1).indicator
          (fun t ↦ ENNReal.ofReal (Real.sqrt (1 - t ^ 2)⁻¹))
          (boxCoordAffineInv a b x)) =
      (Set.Icc a b).indicator
        (fun y ↦ ENNReal.ofReal (Real.sqrt ((y - a) * (b - y)))⁻¹) x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hr : 0 < (b - a) / 2 := half_pos hba
  by_cases hx : x ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hx]
    rcases eq_or_lt_of_le hx.1 with hxa | hax
    · have hnot : boxCoordAffineInv a b x ∉ Set.Ioc (-1 : ℝ) 1 := by
        rw [← hxa, boxCoordAffineInv_def, Set.mem_Ioc, not_and_or]
        left; rw [not_lt]; apply le_of_eq
        field_simp [hba.ne']; ring
      rw [Set.indicator_of_notMem hnot, mul_zero, ← hxa, sub_self, zero_mul, Real.sqrt_zero,
        inv_zero, ENNReal.ofReal_zero]
    · have ht_mem : boxCoordAffineInv a b x ∈ Set.Ioc (-1 : ℝ) 1 := by
        have ht_icc := (boxCoordAffineInv_mem_Icc_iff hab).mpr hx
        refine ⟨?_, ht_icc.2⟩
        rw [boxCoordAffineInv_def, lt_div_iff₀ hba]
        linarith
      rw [Set.indicator_of_mem ht_mem]
      rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · have harg : boxCoordAffineInv a b x = 1 := by
          rw [hxb_eq, boxCoordAffineInv_def]; field_simp [hba.ne']; ring
        rw [harg, one_pow, sub_self, inv_zero, Real.sqrt_zero, ENNReal.ofReal_zero, mul_zero,
          hxb_eq, sub_self, mul_zero, Real.sqrt_zero, inv_zero, ENNReal.ofReal_zero]
      · have hprod_pos : 0 < (x - a) * (b - x) := mul_pos (sub_pos.mpr hax) (sub_pos.mpr hxb)
        have hsq : 1 - (boxCoordAffineInv a b x) ^ 2 =
            (x - a) * (b - x) / ((b - a) / 2) ^ 2 := by
          rw [boxCoordAffineInv_def]; field_simp [hba.ne']; ring
        have hreal : ((b - a) / 2)⁻¹ * Real.sqrt (1 - (boxCoordAffineInv a b x) ^ 2)⁻¹ =
            (Real.sqrt ((x - a) * (b - x)))⁻¹ := by
          rw [hsq, Real.sqrt_inv, inv_div, Real.sqrt_div (mul_nonneg (sub_pos.mpr hax).le
            (sub_pos.mpr hxb).le), Real.sqrt_sq hr.le]
          field_simp [hr.ne', (Real.sqrt_pos.mpr hprod_pos).ne']
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), hreal]
  · have hnot : boxCoordAffineInv a b x ∉ Set.Ioc (-1 : ℝ) 1 := fun hmem ↦
      hx ((boxCoordAffineInv_mem_Icc_iff hab).mp (Set.Ioc_subset_Icc_self hmem))
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx, mul_zero]

private lemma map_boxCoordAffine_measureT {a b : ℝ} (hab : a < b) :
    Polynomial.Chebyshev.measureT.map (boxCoordAffine a b) =
      (volume : Measure ℝ).withDensity
        ((Set.Icc a b).indicator fun x ↦ ENNReal.ofReal (Real.sqrt ((x - a) * (b - x)))⁻¹) := by
  let r : ℝ := (b - a) / 2
  have hrpos : 0 < r := half_pos (sub_pos.mpr hab)
  have hr : r ≠ 0 := hrpos.ne'
  let c : ℝ := (a + b) / 2
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ r hr).toMeasurableEquiv.trans (MeasurableEquiv.addLeft c)
  have he : (e : ℝ → ℝ) = boxCoordAffine a b := by
    ext t; simp only [e, MeasurableEquiv.coe_trans, Function.comp_apply,
      Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft₀, MeasurableEquiv.coe_addLeft,
      boxCoordAffine_def, r, c]; ring
  have he_symm : ∀ x, e.symm x = boxCoordAffineInv a b x := fun x ↦
    e.symm_apply_eq.mpr (by rw [he]; exact (boxCoordAffine_boxCoordAffineInv hab.ne x).symm)
  have hvol_e : (volume : Measure ℝ).map e = ENNReal.ofReal r⁻¹ • volume := by
    have hcomp : (e : ℝ → ℝ) = (fun y : ℝ ↦ c + y) ∘ (fun t : ℝ ↦ r * t) := by
      ext t; simp [e]
    rw [hcomp, ← Measure.map_map (measurable_const_add c) (measurable_const_mul r),
      Real.map_volume_mul_left hr, abs_of_pos (inv_pos.mpr hrpos),
      Measure.map_smul _ (measurable_const_add c).aemeasurable, map_add_left_eq_self]
  let w₀ : ℝ → ℝ≥0∞ := (Set.Ioc (-1 : ℝ) 1).indicator
    fun t ↦ ENNReal.ofReal (Real.sqrt (1 - t ^ 2)⁻¹)
  have hmT : Polynomial.Chebyshev.measureT = (volume : Measure ℝ).withDensity w₀ := by
    rw [TauCeti.chebyshevMeasureT_eq_withDensity, withDensity_indicator measurableSet_Ioc]
  rw [← he, hmT, MeasurableEquiv.map_withDensity, hvol_e, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg (volume.withDensity) (funext fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, he_symm]
  exact chebyshevWeight_affine_eq hab x

/-- Exact weighted Lebesgue measure representation of `boxChebyshevMeasure a b`:
`boxChebyshevMeasure a b = (volume.restrict (boxSet a b)).withDensity ...`. -/
theorem boxChebyshevMeasure_eq_withDensity {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    boxChebyshevMeasure a b =
      (volume.restrict (boxSet a b)).withDensity fun x ↦
        ENNReal.ofReal (boxChebyshevDensity a b x) := by
  let f : Fin d → ℝ → ℝ≥0∞ := fun k x ↦
    (Set.Icc (a k) (b k)).indicator
      (fun y ↦ ENNReal.ofReal (Real.sqrt ((y - a k) * (b k - y)))⁻¹) x
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦
    (((measurable_id.sub_const (a k)).mul
      (measurable_const.sub measurable_id)).sqrt.inv.ennreal_ofReal).indicator measurableSet_Icc
  have hpi_eq : ∀ k, Polynomial.Chebyshev.measureT.map (boxCoordAffine (a k) (b k)) =
      (volume : Measure ℝ).withDensity (f k) := fun k ↦ map_boxCoordAffine_measureT (hab k)
  have : ∀ k, SigmaFinite ((volume : Measure ℝ).withDensity (f k)) := fun k ↦ by
    rw [← hpi_eq k]
    infer_instance
  have hpi : Measure.pi (fun k : Fin d ↦
      Polynomial.Chebyshev.measureT.map (boxCoordAffine (a k) (b k))) =
      ((volume : Measure (Fin d → ℝ)).restrict
        (Set.univ.pi fun k ↦ Set.Icc (a k) (b k))).withDensity fun y ↦
          ENNReal.ofReal (∏ k : Fin d, (Real.sqrt ((y k - a k) * (b k - y k)))⁻¹) := by
    simp_rw [hpi_eq]
    rw [TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ)) hf_meas,
      ← MeasureTheory.volume_pi,
      ← withDensity_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    refine congrArg (volume.withDensity) (funext fun y ↦ ?_)
    by_cases hy : y ∈ Set.univ.pi fun k ↦ Set.Icc (a k) (b k)
    · rw [Set.indicator_of_mem hy,
        ENNReal.ofReal_prod_of_nonneg fun k _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)]
      exact Finset.prod_congr rfl fun k _ ↦ by
        simp [f, Set.indicator_of_mem (Set.mem_univ_pi.mp hy k)]
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨k, hk⟩ := not_forall.mp fun h ↦ hy (Set.mem_univ_pi.mpr h)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [f, Set.indicator_of_notMem hk])
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he_coe : (e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 := rfl
  have hpre : e ⁻¹' boxSet a b = Set.univ.pi fun k ↦ Set.Icc (a k) (b k) := by
    ext y; simp only [Set.mem_preimage, he_coe, mem_boxSet_iff, Set.mem_univ_pi]
  have hmap_e : (volume : Measure (Fin d → ℝ)).map e = volume := by
    rw [he_coe]; exact (PiLp.volume_preserving_toLp (Fin d)).map_eq
  have hmap_res : ((volume : Measure (Fin d → ℝ)).restrict
      (Set.univ.pi fun k ↦ Set.Icc (a k) (b k))).map e =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (boxSet a b) := by
    rw [← hpre, ← Measure.restrict_map e.measurable (measurableSet_boxSet a b), hmap_e]
  rw [boxChebyshevMeasure_eq_map_pi, hpi, ← he_coe, MeasurableEquiv.map_withDensity, hmap_res]
  rfl

/-- Almost every point of `boxSet a b` (with respect to Lebesgue measure) lies in the open box
`∏ k, (a k, b k)`. -/
theorem ae_mem_pi_Ioo_boxSet {d : ℕ} (a b : Fin d → ℝ) :
    ∀ᵐ x ∂(volume.restrict (boxSet a b)), ∀ k, x k ∈ Set.Ioo (a k) (b k) := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he_coe : (e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 := rfl
  have hpre : e ⁻¹' boxSet a b = Set.univ.pi fun k ↦ Set.Icc (a k) (b k) := by
    ext y; simp only [Set.mem_preimage, he_coe, mem_boxSet_iff, Set.mem_univ_pi]
  have hmap_e : (volume : Measure (Fin d → ℝ)).map e = volume := by
    rw [he_coe]; exact (PiLp.volume_preserving_toLp (Fin d)).map_eq
  have hmap : ((volume : Measure (Fin d → ℝ)).restrict
      (Set.univ.pi fun k ↦ Set.Icc (a k) (b k))).map e =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (boxSet a b) := by
    rw [← hpre, ← Measure.restrict_map e.measurable (measurableSet_boxSet a b), hmap_e]
  have hmeas_open : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Set.Ioo (a k) (b k)} := by
    rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ k, x k ∈ Set.Ioo (a k) (b k)} =
        ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹' Set.Ioo (a k) (b k) by
      ext x; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable
  rw [← hmap, ae_map_iff (p := fun x : EuclideanSpace ℝ (Fin d) ↦ ∀ k, x k ∈ Set.Ioo (a k) (b k))
    e.measurable.aemeasurable hmeas_open]
  have hpi : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)).restrict
      (Set.univ.pi fun k ↦ Set.Icc (a k) (b k)),
      y ∈ Set.univ.pi fun k ↦ Set.Ioo (a k) (b k) := by
    have hae : (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) =ᵐ[volume]
        (Set.univ.pi fun k ↦ Set.Icc (a k) (b k)) := by
      rw [MeasureTheory.volume_pi]
      exact Measure.ae_eq_set_pi fun k _ ↦ Ioo_ae_eq_Icc
    rw [← Measure.restrict_congr_set hae]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  exact hpi.mono fun y hy k ↦ Set.mem_univ_pi.mp hy k

/-- `boxChebyshevDensity a b` is almost everywhere strictly positive on `boxSet a b`. -/
theorem ae_pos_boxChebyshevDensity {d : ℕ} (a b : Fin d → ℝ) :
    ∀ᵐ x ∂(volume.restrict (boxSet a b)), 0 < boxChebyshevDensity a b x := by
  filter_upwards [ae_mem_pi_Ioo_boxSet a b] with x hx
  exact Finset.prod_pos fun k _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr
    (mul_pos (sub_pos.mpr (hx k).1) (sub_pos.mpr (hx k).2)))

theorem ae_boxChebyshevDensity_mul_recip {d : ℕ} (a b : Fin d → ℝ) :
    ∀ᵐ x ∂(volume.restrict (boxSet a b)),
      boxChebyshevDensity a b x * boxChebyshevWeightRecip a b x = 1 := by
  filter_upwards [ae_mem_pi_Ioo_boxSet a b] with x hx
  rw [boxChebyshevDensity_def, boxChebyshevWeightRecip_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hpos : 0 < Real.sqrt ((x k - a k) * (b k - x k)) :=
    Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (hx k).1) (sub_pos.mpr (hx k).2))
  exact inv_mul_cancel₀ hpos.ne'

theorem boxChebyshevWeightRecip_pos_of_mem_Ioo {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ k, x k ∈ Set.Ioo (a k) (b k)) :
    0 < boxChebyshevWeightRecip a b x :=
  Finset.prod_pos fun k _ ↦
    Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr (hx k).1) (sub_pos.mpr (hx k).2))

/-- Uniform upper bound for the reciprocal Chebyshev density on `boxSet a b`:
`1 / σ_B(x) ≤ ∏ k, (b k - a k) / 2` for every `x ∈ boxSet a b`. -/
theorem boxChebyshevWeightRecip_le {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ boxSet a b) :
    boxChebyshevWeightRecip a b x ≤ ∏ k : Fin d, (b k - a k) / 2 := by
  refine Finset.prod_le_prod₀ (fun k _ ↦ Real.sqrt_nonneg _) fun k _ ↦ ?_
  have hk := hx k
  have hba : 0 ≤ (b k - a k) / 2 := by linarith [hk.1, hk.2]
  have hsq : (x k - a k) * (b k - x k) ≤ ((b k - a k) / 2) ^ 2 := by
    nlinarith [sq_nonneg (2 * x k - (a k + b k))]
  calc Real.sqrt ((x k - a k) * (b k - x k))
      ≤ Real.sqrt (((b k - a k) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (b k - a k) / 2 := Real.sqrt_sq hba

/-- Lebesgue measure restricted to `boxSet a b` is absolutely continuous with respect to
`boxChebyshevMeasure a b` whenever `∀ k, a k < b k`. -/
theorem volume_restrict_boxSet_absolutelyContinuous_boxChebyshevMeasure {d : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    volume.restrict (boxSet a b) ≪ boxChebyshevMeasure a b := by
  rw [boxChebyshevMeasure_eq_withDensity hab]
  exact absolutelyContinuous_withDensity_ofReal (measurable_boxChebyshevDensity a b).aemeasurable
    (ae_pos_boxChebyshevDensity a b)

/-- Exact inverse density identity: `volume.restrict (boxSet a b)` equals
`boxChebyshevMeasure a b` weighted by `boxChebyshevWeightRecip a b`. -/
theorem volume_restrict_boxSet_eq_withDensity_boxChebyshevMeasure {d : ℕ}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    volume.restrict (boxSet a b) =
      (boxChebyshevMeasure a b).withDensity fun x ↦
        ENNReal.ofReal (boxChebyshevWeightRecip a b x) := by
  rw [boxChebyshevMeasure_eq_withDensity hab,
    ← withDensity_mul _ (measurable_boxChebyshevDensity a b).ennreal_ofReal
      (measurable_boxChebyshevWeightRecip a b).ennreal_ofReal]
  have hae : (fun x ↦ ENNReal.ofReal (boxChebyshevDensity a b x)) *
      (fun x ↦ ENNReal.ofReal (boxChebyshevWeightRecip a b x)) =ᵐ[volume.restrict (boxSet a b)]
      1 := by
    filter_upwards [ae_boxChebyshevDensity_mul_recip a b] with x hx
    simp only [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_mul (boxChebyshevDensity_nonneg a b x),
      hx, ENNReal.ofReal_one]
  rw [withDensity_congr_ae hae, withDensity_one]

/-- Domination of restricted Lebesgue measure on `boxSet a b` by a constant multiple of
`boxChebyshevMeasure a b`: `volume.restrict (boxSet a b) ≤ (∏ k, (b k - a k) / 2) • μ_B`. -/
theorem volume_restrict_boxSet_le_smul_boxChebyshevMeasure {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ k, a k < b k) :
    volume.restrict (boxSet a b) ≤
      ENNReal.ofReal (∏ k : Fin d, (b k - a k) / 2) • boxChebyshevMeasure a b := by
  rw [volume_restrict_boxSet_eq_withDensity_boxChebyshevMeasure hab]
  calc (boxChebyshevMeasure a b).withDensity
        (fun x ↦ ENNReal.ofReal (boxChebyshevWeightRecip a b x))
      ≤ (boxChebyshevMeasure a b).withDensity
          (fun _ ↦ ENNReal.ofReal (∏ k : Fin d, (b k - a k) / 2)) := by
        refine withDensity_mono ?_
        filter_upwards [ae_mem_boxSet_boxChebyshevMeasure fun k ↦ (hab k).le] with x hx
        exact ENNReal.ofReal_le_ofReal (boxChebyshevWeightRecip_le hx)
    _ = (boxChebyshevMeasure a b).withDensity
          (ENNReal.ofReal (∏ k : Fin d, (b k - a k) / 2) •
            (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) := by
        congr 1; ext x; simp
    _ = ENNReal.ofReal (∏ k : Fin d, (b k - a k) / 2) • boxChebyshevMeasure a b := by
        rw [withDensity_smul' _ _ ENNReal.ofReal_ne_top, withDensity_one]

/-- On any subset `Ω ⊆ boxSet a b`, restricted Lebesgue measure is dominated by
`ENNReal.ofReal (∏ k, (b k - a k) / 2) • boxChebyshevMeasure a b`. -/
theorem volume_restrict_le_smul_boxChebyshevMeasure {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ k, a k < b k) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω ⊆ boxSet a b) :
    volume.restrict Ω ≤
      ENNReal.ofReal (∏ k : Fin d, (b k - a k) / 2) • boxChebyshevMeasure a b :=
  (Measure.restrict_mono hΩ le_rfl).trans
    (volume_restrict_boxSet_le_smul_boxChebyshevMeasure hab)

/-- The reciprocal Chebyshev weight `boxChebyshevWeightRecip a b` is Lebesgue integrable on any
subset `Ω ⊆ boxSet a b`. -/
theorem integrableOn_boxChebyshevWeightRecip {d : ℕ} (a b : Fin d → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω ⊆ boxSet a b) :
    IntegrableOn (boxChebyshevWeightRecip a b) Ω volume :=
  ((continuous_boxChebyshevWeightRecip a b).continuousOn.integrableOn_compact
    (isCompact_boxSet a b)).mono_set hΩ

/-- The reciprocal Chebyshev weight `boxChebyshevWeightRecip a b` is integrable against
`boxChebyshevMeasure a b` whenever `∀ k, a k ≤ b k`. -/
theorem integrable_boxChebyshevWeightRecip_boxChebyshevMeasure {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ k, a k ≤ b k) :
    Integrable (boxChebyshevWeightRecip a b) (boxChebyshevMeasure a b) := by
  refine Integrable.of_mem_Icc 0 (∏ k : Fin d, (b k - a k) / 2)
    (measurable_boxChebyshevWeightRecip a b).aemeasurable ?_
  filter_upwards [ae_mem_boxSet_boxChebyshevMeasure hab] with x hx
  exact ⟨boxChebyshevWeightRecip_nonneg a b x, boxChebyshevWeightRecip_le hx⟩

end BoxDensity

end

end Papers.arxiv_2510_23069

end
