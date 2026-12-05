/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Liu, Juan J. Manfredi, Xiaodan Zhou,
   "Superposition Property in Disjoint Variables for the Infinity Laplace Equation",
   arXiv:2508.17106, https://arxiv.org/abs/2508.17106. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17106.Defs
public import Papers.arxiv_2508_17106.DisjointSuperposition
public import Papers.arxiv_2508_17106.IntroExamples
public import Papers.arxiv_2508_17106.InverseCurvature

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Formalization Notes for `arXiv:2508.17106v2`

Formal counterexamples and verification for the two genuine mathematical discrepancies remaining in
Qing Liu, Juan J. Manfredi, and Xiaodan Zhou, *Superposition Property in Disjoint Variables for
the Infinity Laplace Equation* (`arXiv:2508.17106v2`, `2509010Revision.tex`). See
`Papers/arxiv_2508_17106/README.md` (`## Formalization Notes`) for summary notes on these
discrepancies:

1. **Erratum 1 (Example (c) Hessian display diagonal swap, `2509010Revision.tex:628-631`)**:
   For `invCurvatureOp ξ X = (1 + ξ²)² / X` (`X > 0`), lines 628--631 print
   `[[2(1 + ξ²)² X⁻³, -4ξ(1 + ξ²) X⁻²], [-4ξ(1 + ξ²) X⁻², (4 + 12ξ²) X⁻¹]]`, swapping the `(0, 0)`
   entry `∂²L/∂ξ² = (4 + 12ξ²) X⁻¹` and the `(1, 1)` entry `∂²L/∂X² = 2(1 + ξ²)² X⁻³`. We prove
   `exampleC_hessian_display_counterexample` (and component lemmas at `(ξ, X) = (0, 2)`) against
   both `iteratedDeriv 2` and `invCurvatureHessian`, while preserving `det = 8(1 + ξ²)³ X⁻⁴`, and
   characterize the exact locus of equality on `ℝ × (0, ∞)` in
   `paperExampleCHessianDisplay_eq_invCurvatureHessian_iff`.
   *Repaired version*: `invCurvatureHessian` and `fderiv_fderiv_invCurvatureOp_eq` in
   `InverseCurvature.lean`.
2. **Erratum 2 (Introduction Lindgren perturbation `+ b` sign discrepancy,
   `2509010Revision.tex:133-142`)**:
   For `a, b > 0` and `w(x, y₁, y₂) = u(x) + a y₁ + b y₂^{4/3}` (with `+ b`), the paper claims
   `-\Delta_\infty w = g` in `Ω' := Ω × ℝ²` with `inf_{Ω'} g > 0`. Under
   `-\Delta_\infty u = -\langle \nabla^2 u \nabla u, \nabla u\rangle`, the `+ b` sign yields
   `-\Delta_\infty w = f(x) - (64/81) b³` (`isViscositySolutionOn_lindgrenPerturbation_plus`),
   which is strictly negative everywhere when `f ≡ 0` (`lindgren_plus_sign_counterexample`).
   *Repaired version* (with `- b |y₂|^{4/3}`): `isViscositySolutionOn_lindgrenPerturbation` and
   `exists_lindgrenPerturbation_pos_rhs` in `IntroExamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Erratum 1: Diagonal Swap in Example (c) Hessian Display (`lines 628--631`) -/

section Erratum1

/-- The printed `2 × 2` Hessian display for Example (c) at lines 628--631 of `2509010Revision.tex`,
which swaps the diagonal entries `(4 + 12ξ²) X⁻¹` and `2(1 + ξ²)² X⁻³` relative to the true
Hessian `invCurvatureHessian ξ X`. -/
def paperExampleCHessianDisplay (ξ X : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * (1 + ξ ^ 2) ^ 2 / X ^ 3, -4 * ξ * (1 + ξ ^ 2) / X ^ 2;
     -4 * ξ * (1 + ξ ^ 2) / X ^ 2, (4 + 12 * ξ ^ 2) / X]

/-- Definitional unfolding of `paperExampleCHessianDisplay`. -/
theorem paperExampleCHessianDisplay_def (ξ X : ℝ) :
    paperExampleCHessianDisplay ξ X =
      !![2 * (1 + ξ ^ 2) ^ 2 / X ^ 3, -4 * ξ * (1 + ξ ^ 2) / X ^ 2;
         -4 * ξ * (1 + ξ ^ 2) / X ^ 2, (4 + 12 * ξ ^ 2) / X] := by
  rw [paperExampleCHessianDisplay]

@[simp, grind =]
theorem paperExampleCHessianDisplay_apply (ξ X : ℝ) (i j : Fin 2) :
    paperExampleCHessianDisplay ξ X i j =
      !![2 * (1 + ξ ^ 2) ^ 2 / X ^ 3, -4 * ξ * (1 + ξ ^ 2) / X ^ 2;
         -4 * ξ * (1 + ξ ^ 2) / X ^ 2, (4 + 12 * ξ ^ 2) / X] i j := by
  rw [paperExampleCHessianDisplay_def]

/-- `paperExampleCHessianDisplay ξ X` is symmetric. -/
theorem paperExampleCHessianDisplay_isSymm (ξ X : ℝ) :
    (paperExampleCHessianDisplay ξ X).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [paperExampleCHessianDisplay_apply]

/-- Notice that the determinant of the swapped matrix happens to equal
`det (invCurvatureHessian ξ X) = 8(1 + ξ²)³ / X⁴`, masking the diagonal transposition. -/
theorem det_paperExampleCHessianDisplay (ξ X : ℝ) :
    (paperExampleCHessianDisplay ξ X).det = 8 * (1 + ξ ^ 2) ^ 3 / X ^ 4 := by
  rw [paperExampleCHessianDisplay_def, Matrix.det_fin_two_of]
  by_cases hX : X = 0
  · subst hX; simp
  · field_simp [hX]; ring

/-- At `(ξ, X) = (0, 2)`, the `(0, 0)` entry of `paperExampleCHessianDisplay 0 2` evaluates to
`1 / 4`, whereas the true second partial derivative `∂²L/∂ξ²(0, 2)` is `2`. -/
theorem paperExampleCHessianDisplay_00_ne_iteratedDeriv_at_0_2 :
    paperExampleCHessianDisplay 0 2 0 0 = 1 / 4 ∧
      iteratedDeriv 2 (fun t ↦ invCurvatureOp t 2) 0 = 2 ∧
      paperExampleCHessianDisplay 0 2 0 0 ≠ iteratedDeriv 2 (fun t ↦ invCurvatureOp t 2) 0 := by
  have hdisp : paperExampleCHessianDisplay 0 2 0 0 = 1 / 4 := by
    simp [paperExampleCHessianDisplay_apply]; norm_num
  have htrue : iteratedDeriv 2 (fun t ↦ invCurvatureOp t 2) 0 = 2 := by
    rw [iteratedDeriv_two_invCurvatureOp_fst]; norm_num
  refine ⟨hdisp, htrue, ?_⟩
  rw [hdisp, htrue]; norm_num

/-- At `(ξ, X) = (0, 2)`, the `(1, 1)` entry of `paperExampleCHessianDisplay 0 2` evaluates to
`2`, whereas the true second partial derivative `∂²L/∂X²(0, 2)` is `1 / 4`. -/
theorem paperExampleCHessianDisplay_11_ne_iteratedDeriv_at_0_2 :
    paperExampleCHessianDisplay 0 2 1 1 = 2 ∧
      iteratedDeriv 2 (fun s ↦ invCurvatureOp 0 s) 2 = 1 / 4 ∧
      paperExampleCHessianDisplay 0 2 1 1 ≠ iteratedDeriv 2 (fun s ↦ invCurvatureOp 0 s) 2 := by
  have hdisp : paperExampleCHessianDisplay 0 2 1 1 = 2 := by
    simp [paperExampleCHessianDisplay_apply]; norm_num
  have htrue : iteratedDeriv 2 (fun s ↦ invCurvatureOp 0 s) 2 = 1 / 4 := by
    rw [iteratedDeriv_two_invCurvatureOp_snd 0 (by norm_num)]; norm_num
  refine ⟨hdisp, htrue, ?_⟩
  rw [hdisp, htrue]; norm_num

/-- At `(ξ, X) = (0, 2)`, `paperExampleCHessianDisplay 0 2` differs from `invCurvatureHessian 0 2`
in both diagonal entries (`(0, 0)` and `(1, 1)`), and its `(1, 0)` quadratic form disagrees with the
exact second Fréchet derivative of `(ξ, X) ↦ invCurvatureOp ξ X`. -/
theorem paperExampleCHessianDisplay_ne_invCurvatureHessian_at_0_2 :
    paperExampleCHessianDisplay 0 2 ≠ invCurvatureHessian 0 2 ∧
      paperExampleCHessianDisplay 0 2 0 0 ≠ invCurvatureHessian 0 2 0 0 ∧
      paperExampleCHessianDisplay 0 2 1 1 ≠ invCurvatureHessian 0 2 1 1 ∧
      ![(1 : ℝ), 0] ⬝ᵥ (paperExampleCHessianDisplay 0 2 *ᵥ ![1, 0]) ≠
        fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ invCurvatureOp p.1 p.2)) (0, 2) (1, 0) (1, 0) := by
  have h00 : paperExampleCHessianDisplay 0 2 0 0 ≠ invCurvatureHessian 0 2 0 0 := by
    simp [paperExampleCHessianDisplay_apply, invCurvatureHessian_apply]; norm_num
  have h11 : paperExampleCHessianDisplay 0 2 1 1 ≠ invCurvatureHessian 0 2 1 1 := by
    simp [paperExampleCHessianDisplay_apply, invCurvatureHessian_apply]; norm_num
  have hne : paperExampleCHessianDisplay 0 2 ≠ invCurvatureHessian 0 2 := fun h ↦
    h00 (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h)
  have hquad : ![(1 : ℝ), 0] ⬝ᵥ (paperExampleCHessianDisplay 0 2 *ᵥ ![1, 0]) ≠
      fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ invCurvatureOp p.1 p.2)) (0, 2) (1, 0) (1, 0) := by
    rw [fderiv_fderiv_invCurvatureOp_eq 0 (by norm_num) (1, 0) (1, 0)]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, paperExampleCHessianDisplay_apply,
      invCurvatureHessian_apply]
    norm_num
  exact ⟨hne, h00, h11, hquad⟩

/-- Exact characterization of when the printed diagonal-swapped display agrees with the true
Hessian on `ℝ × (0, ∞)`: equality holds precisely on the curve
`2 * (1 + 3 * ξ ^ 2) * X ^ 2 = (1 + ξ ^ 2) ^ 2` (equivalently
`2 * (1 + ξ ^ 2) ^ 2 / X ^ 3 = (4 + 12 * ξ ^ 2) / X`), and the two matrices disagree everywhere
else on `ℝ × (0, ∞)`. -/
theorem paperExampleCHessianDisplay_eq_invCurvatureHessian_iff (ξ : ℝ) {X : ℝ} (hX : 0 < X) :
    paperExampleCHessianDisplay ξ X = invCurvatureHessian ξ X ↔
      2 * (1 + 3 * ξ ^ 2) * X ^ 2 = (1 + ξ ^ 2) ^ 2 := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp only [paperExampleCHessianDisplay_apply, invCurvatureHessian_apply, Matrix.of_apply,
      Matrix.cons_val_zero] at h00
    field_simp [hX.ne'] at h00
    nlinarith
  · intro heq
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [paperExampleCHessianDisplay_apply, invCurvatureHessian_apply] <;>
      field_simp [hX.ne'] <;> linarith [heq]

/-- **Refutation of the Example (c) Hessian display (`2509010Revision.tex:628-631`)**:
there exists `(ξ, X) ∈ ℝ × (0, ∞)` (witnessed by `(0, 2)`) where the printed matrix
`paperExampleCHessianDisplay ξ X` preserves the determinant of `invCurvatureHessian ξ X` yet
disagrees with `invCurvatureHessian ξ X`, both true second partial derivatives `∂²L/∂ξ²` and
`∂²L/∂X²`, and the `(1, 0)` second Fréchet derivative quadratic form. -/
theorem exampleC_hessian_display_counterexample :
    ∃ (ξ X : ℝ), 0 < X ∧
      (paperExampleCHessianDisplay ξ X).det = (invCurvatureHessian ξ X).det ∧
      paperExampleCHessianDisplay ξ X ≠ invCurvatureHessian ξ X ∧
      paperExampleCHessianDisplay ξ X 0 0 ≠
        iteratedDeriv 2 (fun t ↦ invCurvatureOp t X) ξ ∧
      paperExampleCHessianDisplay ξ X 1 1 ≠
        iteratedDeriv 2 (fun s ↦ invCurvatureOp ξ s) X ∧
      ![(1 : ℝ), 0] ⬝ᵥ (paperExampleCHessianDisplay ξ X *ᵥ ![1, 0]) ≠
        fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ invCurvatureOp p.1 p.2))
          (ξ, X) (1, 0) (1, 0) :=
  ⟨0, 2, by norm_num,
    by rw [det_paperExampleCHessianDisplay, det_invCurvatureHessian],
    paperExampleCHessianDisplay_ne_invCurvatureHessian_at_0_2.1,
    paperExampleCHessianDisplay_00_ne_iteratedDeriv_at_0_2.2.2,
    paperExampleCHessianDisplay_11_ne_iteratedDeriv_at_0_2.2.2,
    paperExampleCHessianDisplay_ne_invCurvatureHessian_at_0_2.2.2.2⟩

end Erratum1

/-! ### Erratum 2: Literal `+ b` Sign in Lindgren Perturbation (`lines 133--142`) -/

section Erratum2

private abbrev Prod12 := WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))

private def lindgrenTestV₀ : Prod12 :=
  WithLp.toLp 2 (0, EuclideanSpace.single 0 1)

private def lindgrenTestV₁ : Prod12 :=
  WithLp.toLp 2 (0, EuclideanSpace.single 1 1)

private lemma inner_lindgrenTestV₀ (z : Prod12) :
    ⟪lindgrenTestV₀, z⟫_ℝ = (WithLp.ofLp z).2 0 := by
  rw [WithLp.prod_inner_apply]
  simp [lindgrenTestV₀, EuclideanSpace.inner_single_left]

private lemma inner_lindgrenTestV₁ (z : Prod12) :
    ⟪lindgrenTestV₁, z⟫_ℝ = (WithLp.ofLp z).2 1 := by
  rw [WithLp.prod_inner_apply]
  simp [lindgrenTestV₁, EuclideanSpace.inner_single_left]

private def lindgrenPlusTest (a b c : ℝ) (z : Prod12) : ℝ :=
  a * ⟪lindgrenTestV₀, z⟫_ℝ +
    b * (1 + (4 / 3 : ℝ) * (⟪lindgrenTestV₁, z⟫_ℝ - 1) +
      c * (⟪lindgrenTestV₁, z⟫_ℝ - 1) ^ 2)

private lemma contDiff_lindgrenPlusTest (a b c : ℝ) :
    ContDiff ℝ 2 (lindgrenPlusTest a b c) := by
  let l₀ : Prod12 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Prod12 lindgrenTestV₀
  let l₁ : Prod12 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Prod12 lindgrenTestV₁
  have hfun : lindgrenPlusTest a b c = fun z ↦
      a * l₀ z + b * (1 + (4 / 3 : ℝ) * (l₁ z - 1) + c * (l₁ z - 1) ^ 2) := by
    ext z; simp [lindgrenPlusTest, l₀, l₁, InnerProductSpace.toDual_apply_apply]
  rw [hfun]
  have h1 : ContDiff ℝ 2 (fun z : Prod12 ↦ l₁ z - 1) :=
    (l₁.contDiff (n := 2)).sub contDiff_const
  exact (contDiff_const.mul (l₀.contDiff (n := 2))).add
    (contDiff_const.mul ((contDiff_const.add (contDiff_const.mul h1)).add
      (contDiff_const.mul (h1.pow 2))))

private lemma gradient_lindgrenPlusTest (a b c : ℝ) (z : Prod12) :
    ∇ (lindgrenPlusTest a b c) z =
      a • lindgrenTestV₀ +
        (b * ((4 / 3 : ℝ) + 2 * c * (⟪lindgrenTestV₁, z⟫_ℝ - 1))) • lindgrenTestV₁ := by
  let l₀ : Prod12 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Prod12 lindgrenTestV₀
  let l₁ : Prod12 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Prod12 lindgrenTestV₁
  have hl₀ : HasFDerivAt (fun w : Prod12 ↦ a * ⟪lindgrenTestV₀, w⟫_ℝ) (a • l₀) z := by
    simpa only [l₀, InnerProductSpace.toDual_apply_apply] using l₀.hasFDerivAt.const_mul a
  have hlin : HasFDerivAt (fun w : Prod12 ↦ ⟪lindgrenTestV₁, w⟫_ℝ - 1) l₁ z := by
    simpa only [l₁, InnerProductSpace.toDual_apply_apply] using l₁.hasFDerivAt.sub_const (1 : ℝ)
  have hsq : HasFDerivAt (fun w : Prod12 ↦ (⟪lindgrenTestV₁, w⟫_ℝ - 1) ^ 2)
      ((2 * (⟪lindgrenTestV₁, z⟫_ℝ - 1)) • l₁) z := by
    simpa [pow_one, mul_smul] using hlin.pow 2
  have hcomb : HasFDerivAt (lindgrenPlusTest a b c)
      (a • l₀ + b • (0 + (4 / 3 : ℝ) • l₁ + c • (2 * (⟪lindgrenTestV₁, z⟫_ℝ - 1)) • l₁)) z :=
    hl₀.add (((hasFDerivAt_const (1 : ℝ) z).add (hlin.const_mul (4 / 3 : ℝ)) |>.add
      (hsq.const_mul c)).const_mul b)
  have hfd : HasFDerivAt (lindgrenPlusTest a b c)
      (a • l₀ + (b * ((4 / 3 : ℝ) + 2 * c * (⟪lindgrenTestV₁, z⟫_ℝ - 1))) • l₁) z := by
    refine hcomb.congr_fderiv ?_
    ext w
    simp [mul_add, mul_assoc]
    ring
  rw [gradient, hfd.fderiv]
  simp only [l₀, l₁, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]

private lemma infinityLaplacian_lindgrenPlusTest (a b c : ℝ) :
    TauCeti.PDE.infinityLaplacian (lindgrenPlusTest a b c) lindgrenTestV₁ =
      (32 / 9 : ℝ) * c * b ^ 3 := by
  let l₁ : Prod12 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Prod12 lindgrenTestV₁
  have hgrad_eq : ∇ (lindgrenPlusTest a b c) = fun z ↦
      (a • lindgrenTestV₀ + (b * ((4 / 3 : ℝ) - 2 * c)) • lindgrenTestV₁) +
        (2 * b * c * l₁ z) • lindgrenTestV₁ := by
    ext z
    simp only [gradient_lindgrenPlusTest, l₁, InnerProductSpace.toDual_apply_apply]
    module
  have hfd_grad : HasFDerivAt (∇ (lindgrenPlusTest a b c))
      (((2 * b * c) • l₁).smulRight lindgrenTestV₁) lindgrenTestV₁ := by
    rw [hgrad_eq]
    exact ((l₁.hasFDerivAt.const_mul (2 * b * c)).smul_const lindgrenTestV₁).const_add _
  have hv₁₁ : ⟪lindgrenTestV₁, lindgrenTestV₁⟫_ℝ = 1 := by
    rw [inner_lindgrenTestV₁]
    simp [lindgrenTestV₁]
  have hv₁₀ : ⟪lindgrenTestV₁, lindgrenTestV₀⟫_ℝ = 0 := by
    rw [inner_lindgrenTestV₁]
    simp [lindgrenTestV₀]
  have hgrad_at : ∇ (lindgrenPlusTest a b c) lindgrenTestV₁ =
      a • lindgrenTestV₀ + ((4 / 3 : ℝ) * b) • lindgrenTestV₁ := by
    rw [gradient_lindgrenPlusTest, hv₁₁, sub_self, mul_zero, add_zero, mul_comm b (4 / 3 : ℝ)]
  have hinner_grad : l₁ (∇ (lindgrenPlusTest a b c) lindgrenTestV₁) = (4 / 3 : ℝ) * b := by
    simp only [l₁, InnerProductSpace.toDual_apply_apply, hgrad_at, inner_add_right,
      real_inner_smul_right, hv₁₀, hv₁₁]
    ring
  rw [TauCeti.PDE.infinityLaplacian_def, ← TauCeti.fderiv_gradient, hfd_grad.fderiv,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hinner_grad,
    real_inner_smul_left, hgrad_at]
  simp only [inner_add_right, real_inner_smul_right, hv₁₀, hv₁₁]
  ring

private lemma lindgrenPlus_gap_deriv (c : ℝ) :
    let h : ℝ → ℝ := fun t ↦ t ^ (4 / 3 : ℝ) - (1 + (4 / 3 : ℝ) * (t - 1) + c * (t - 1) ^ 2)
    ContinuousAt h 1 ∧ deriv h 1 = 0 ∧ deriv (deriv h) 1 = 4 / 9 - 2 * c := by
  intro h
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt h
      ((4 / 3 : ℝ) * t ^ (1 / 3 : ℝ) - ((4 / 3 : ℝ) + 2 * c * (t - 1))) t := fun t ht ↦ by
    have h1 := Real.hasDerivAt_rpow_const (p := (4 / 3 : ℝ)) (Or.inl ht.ne')
    rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] at h1
    have hlin : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t := hlin.pow 2
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + (4 / 3 : ℝ) * (s - 1) + c * (s - 1) ^ 2)
        (0 + (4 / 3 : ℝ) * 1 + c * (2 * (t - 1) ^ 1 * 1)) t :=
      ((hasDerivAt_const t 1).add (hlin.const_mul (4 / 3 : ℝ))).add (hsq.const_mul c)
    exact (h1.sub hpoly).congr_deriv (by ring)
  have hc : ContinuousAt h 1 := (hderiv 1 zero_lt_one).continuousAt
  have hd1 : deriv h 1 = 0 := by
    rw [(hderiv 1 zero_lt_one).deriv]
    norm_num
  have hev : deriv h =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ (4 / 3 : ℝ) * t ^ (1 / 3 : ℝ) - ((4 / 3 : ℝ) + 2 * c * (t - 1)) :=
    (eventually_gt_nhds zero_lt_one).mono fun t ht ↦ (hderiv t ht).deriv
  have hd2_at : HasDerivAt
      (fun t : ℝ ↦ (4 / 3 : ℝ) * t ^ (1 / 3 : ℝ) - ((4 / 3 : ℝ) + 2 * c * (t - 1)))
      (4 / 9 - 2 * c) 1 := by
    have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl one_ne_zero)).const_mul
      (4 / 3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (4 / 3 : ℝ) + 2 * c * (t - 1)) (2 * c) 1 :=
      ((hasDerivAt_const (1 : ℝ) (4 / 3 : ℝ)).add
        (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (2 * c))).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by norm_num)
  exact ⟨hc, hd1, hev.deriv_eq.trans hd2_at.deriv⟩

private lemma lindgrenPlus_local_max {U : Set (EuclideanSpace ℝ (Fin 1))}
    {a b c : ℝ} (hb : 0 < b) (hc : 2 / 9 < c) :
    IsLocalMaxOn (fun z : Prod12 ↦ disjointSum 0 (lindgrenAux a (-b)) z -
      lindgrenPlusTest a b c z) (prodDomain U Set.univ) lindgrenTestV₁ := by
  let h : ℝ → ℝ := fun t ↦ t ^ (4 / 3 : ℝ) - (1 + (4 / 3 : ℝ) * (t - 1) + c * (t - 1) ^ 2)
  obtain ⟨hcont, hd1, hd2⟩ := lindgrenPlus_gap_deriv c
  have hneg : ∀ᶠ t in 𝓝[≠] (1 : ℝ), h t < h 1 :=
    TauCeti.eventually_gt_of_deriv_deriv_neg (by linarith) hd1 hcont
  rw [eventually_nhdsWithin_iff] at hneg
  have ht_ev : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t ∧ h t ≤ 0 := by
    filter_upwards [eventually_gt_nhds zero_lt_one, hneg] with t ht_pos ht_lt
    refine ⟨ht_pos, ?_⟩
    rcases eq_or_ne t 1 with rfl | hne
    · simp [h]
    · have hh1 : h 1 = 0 := by simp [h]
      linarith [ht_lt hne]
  have hcont_v1 : Continuous (fun z : Prod12 ↦ ⟪lindgrenTestV₁, z⟫_ℝ) :=
    (InnerProductSpace.toDual ℝ Prod12 lindgrenTestV₁).continuous
  have hv1_at : ⟪lindgrenTestV₁, lindgrenTestV₁⟫_ℝ = 1 := by
    rw [inner_lindgrenTestV₁]; simp [lindgrenTestV₁]
  have hz_ev : ∀ᶠ z in 𝓝 lindgrenTestV₁,
      disjointSum (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (lindgrenAux a (-b)) z -
        lindgrenPlusTest a b c z ≤
      disjointSum (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (lindgrenAux a (-b)) lindgrenTestV₁ -
        lindgrenPlusTest a b c lindgrenTestV₁ := by
    have htend : Tendsto (fun z : Prod12 ↦ ⟪lindgrenTestV₁, z⟫_ℝ)
        (𝓝 lindgrenTestV₁) (𝓝 1) := by
      simpa only [hv1_at] using (hcont_v1.continuousAt (x := lindgrenTestV₁)).tendsto
    have hpull := htend.eventually ht_ev
    filter_upwards [hpull] with z ⟨hz_pos, hz_le⟩
    have hdiff_z : disjointSum (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (lindgrenAux a (-b)) z -
        lindgrenPlusTest a b c z = b * h ⟪lindgrenTestV₁, z⟫_ℝ := by
      simp only [disjointSum_apply, Pi.zero_apply, zero_add, lindgrenAux_apply,
        lindgrenPlusTest, inner_lindgrenTestV₀, inner_lindgrenTestV₁, neg_mul, sub_neg_eq_add]
      rw [abs_of_pos (by simpa only [inner_lindgrenTestV₁] using hz_pos)]
      simp only [h]; ring
    have hdiff_0 : disjointSum (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (lindgrenAux a (-b))
        lindgrenTestV₁ - lindgrenPlusTest a b c lindgrenTestV₁ = 0 := by
      have hv0 : (WithLp.ofLp lindgrenTestV₁).2 0 = 0 := by simp [lindgrenTestV₁]
      have hv1 : (WithLp.ofLp lindgrenTestV₁).2 1 = 1 := by simp [lindgrenTestV₁]
      simp only [disjointSum_apply, Pi.zero_apply, zero_add, lindgrenAux_apply,
        lindgrenPlusTest, inner_lindgrenTestV₀, inner_lindgrenTestV₁, hv0, hv1]
      norm_num
    rw [hdiff_z, hdiff_0]
    exact mul_nonpos_of_nonneg_of_nonpos hb.le hz_le
  exact hz_ev.filter_mono nhdsWithin_le_nhds

private lemma lindgrenPlus_local_min {U : Set (EuclideanSpace ℝ (Fin 1))}
    {a b c : ℝ} (hb : 0 < b) (hc : c < 2 / 9) :
    IsLocalMinOn (fun z : Prod12 ↦ disjointSum 0 (lindgrenAux a (-b)) z -
      lindgrenPlusTest a b c z) (prodDomain U Set.univ) lindgrenTestV₁ := by
  let h : ℝ → ℝ := fun t ↦ t ^ (4 / 3 : ℝ) - (1 + (4 / 3 : ℝ) * (t - 1) + c * (t - 1) ^ 2)
  obtain ⟨hcont, hd1, hd2⟩ := lindgrenPlus_gap_deriv c
  have hpos : ∀ᶠ t in 𝓝[≠] (1 : ℝ), h 1 < h t :=
    TauCeti.eventually_lt_of_deriv_deriv_pos (by linarith) hd1 hcont
  rw [eventually_nhdsWithin_iff] at hpos
  have ht_ev : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t ∧ 0 ≤ h t := by
    filter_upwards [eventually_gt_nhds zero_lt_one, hpos] with t ht_pos ht_gt
    refine ⟨ht_pos, ?_⟩
    rcases eq_or_ne t 1 with rfl | hne
    · simp [h]
    · have hh1 : h 1 = 0 := by simp [h]
      linarith [ht_gt hne]
  have hcont_v1 : Continuous (fun z : Prod12 ↦ ⟪lindgrenTestV₁, z⟫_ℝ) :=
    (InnerProductSpace.toDual ℝ Prod12 lindgrenTestV₁).continuous
  have hv1_at : ⟪lindgrenTestV₁, lindgrenTestV₁⟫_ℝ = 1 := by
    rw [inner_lindgrenTestV₁]; simp [lindgrenTestV₁]
  have hz_ev : ∀ᶠ z in 𝓝 lindgrenTestV₁,
      disjointSum (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (lindgrenAux a (-b)) lindgrenTestV₁ -
        lindgrenPlusTest a b c lindgrenTestV₁ ≤
      disjointSum (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (lindgrenAux a (-b)) z -
        lindgrenPlusTest a b c z := by
    have htend : Tendsto (fun z : Prod12 ↦ ⟪lindgrenTestV₁, z⟫_ℝ)
        (𝓝 lindgrenTestV₁) (𝓝 1) := by
      simpa only [hv1_at] using (hcont_v1.continuousAt (x := lindgrenTestV₁)).tendsto
    have hpull := htend.eventually ht_ev
    filter_upwards [hpull] with z ⟨hz_pos, hz_ge⟩
    have hdiff_z : disjointSum (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (lindgrenAux a (-b)) z -
        lindgrenPlusTest a b c z = b * h ⟪lindgrenTestV₁, z⟫_ℝ := by
      simp only [disjointSum_apply, Pi.zero_apply, zero_add, lindgrenAux_apply,
        lindgrenPlusTest, inner_lindgrenTestV₀, inner_lindgrenTestV₁, neg_mul, sub_neg_eq_add]
      rw [abs_of_pos (by simpa only [inner_lindgrenTestV₁] using hz_pos)]
      simp only [h]; ring
    have hdiff_0 : disjointSum (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (lindgrenAux a (-b))
        lindgrenTestV₁ - lindgrenPlusTest a b c lindgrenTestV₁ = 0 := by
      have hv0 : (WithLp.ofLp lindgrenTestV₁).2 0 = 0 := by simp [lindgrenTestV₁]
      have hv1 : (WithLp.ofLp lindgrenTestV₁).2 1 = 1 := by simp [lindgrenTestV₁]
      simp only [disjointSum_apply, Pi.zero_apply, zero_add, lindgrenAux_apply,
        lindgrenPlusTest, inner_lindgrenTestV₀, inner_lindgrenTestV₁, hv0, hv1]
      norm_num
    rw [hdiff_z, hdiff_0]
    exact mul_nonneg hb.le hz_ge
  exact hz_ev.filter_mono nhdsWithin_le_nhds

/-- With the `+ b` sign (`b ↦ -b` in `lindgrenAux`), Lindgren's perturbation solves
`-\Delta_\infty w = f(x) - (64/81) b³` on `prodDomain U Set.univ`. -/
theorem isViscositySolutionOn_lindgrenPerturbation_plus
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f U)
    (hu : IsViscositySolutionOn U (inftyLaplaceOp f) u) (a b : ℝ) :
    IsViscositySolutionOn (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
      (inftyLaplaceOp (fun z ↦ f (WithLp.ofLp z).1 - (64 / 81 : ℝ) * b ^ 3))
      (disjointSum u (lindgrenAux a (-b))) := by
  have h := isViscositySolutionOn_lindgrenPerturbation hU hf hu a (-b)
  have hfn : (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) ↦
      f (WithLp.ofLp z).1 + (64 / 81 : ℝ) * (-b) ^ 3) =
      fun z ↦ f (WithLp.ofLp z).1 - (64 / 81 : ℝ) * b ^ 3 := by
    ext z; ring
  rwa [hfn] at h

/-- **Refutation of the literal `+ b` Lindgren perturbation claim (`2509010Revision.tex:133-142`)**:
on the bounded connected open domain `U = Metric.ball 0 1 ⊆ ℝ¹` with `u ≡ 0`, `f ≡ 0` solving
`-\Delta_\infty u = f`, for every `a : ℝ` and `b > 0`, the function
`w(x, y₁, y₂) = u(x) + a y₁ + b |y₂|^{4/3}` (agreeing literally with `u(x) + a y₁ + b y₂^{4/3}`
for `0 ≤ y₂`) is a viscosity solution on `U × ℝ²` of `-\Delta_\infty w = -(64/81) b³ < 0`, and
any `g` satisfying `IsViscositySolutionOn (prodDomain U univ) (inftyLaplaceOp g) w` must attain
the strictly negative value `-(64/81) b³` at `(0, (0, 1)) ∈ U × ℝ²`, refuting `inf_{U × ℝ²} g > 0`.
-/
theorem lindgren_plus_sign_counterexample :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 1))) (u f : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsOpen U ∧ U.Nonempty ∧ Bornology.IsBounded U ∧ IsPreconnected U ∧
      ContinuousOn f U ∧ Bornology.IsBounded (f '' U) ∧
      IsViscositySolutionOn U (inftyLaplaceOp f) u ∧
      ∀ a b : ℝ, 0 < b →
        let w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) → ℝ :=
          disjointSum u (lindgrenAux a (-b))
        (∀ (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)),
          0 ≤ y 1 → w (WithLp.toLp 2 (x, y)) = u x + a * y 0 + b * (y 1) ^ (4 / 3 : ℝ)) ∧
        IsViscositySolutionOn (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
          (inftyLaplaceOp (fun _ ↦ -(64 / 81 : ℝ) * b ^ 3)) w ∧
        (∀ g : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) → ℝ,
          IsViscositySolutionOn (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
            (inftyLaplaceOp g) w →
          (∃ z₀ ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
            g z₀ = -(64 / 81 : ℝ) * b ^ 3 ∧ g z₀ < 0) ∧
          ¬ ∃ δ > 0, ∀ z ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
            δ ≤ g z) := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  have hu : IsViscositySolutionOn U (inftyLaplaceOp f) u := by
    rw [isViscositySolutionOn_iff]
    refine ⟨isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball
        (isEllipticOp_inftyLaplaceOp f) contDiffOn_const fun x _ ↦ ?_,
      isViscositySupersolutionOn_of_contDiffOn Metric.isOpen_ball
        (isEllipticOp_inftyLaplaceOp f) contDiffOn_const fun x _ ↦ ?_⟩ <;>
      · simp [inftyLaplaceOp_apply, u, f, gradient]
  refine ⟨U, u, f, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    Metric.isBounded_ball, (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected,
    continuousOn_const, (Bornology.isBounded_singleton (x := (0 : ℝ))).subset fun y ⟨_, _, hy⟩ ↦ by
      simpa [f] using hy.symm, hu, fun a b hb ↦ ?_⟩
  dsimp only
  have hsol := isViscositySolutionOn_lindgrenPerturbation_plus Metric.isOpen_ball
    continuousOn_const hu a b
  have hsol' : IsViscositySolutionOn (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
      (inftyLaplaceOp (fun _ ↦ -(64 / 81 : ℝ) * b ^ 3))
      (disjointSum u (lindgrenAux a (-b))) := by
    have hfun : (fun z : Prod12 ↦ f (WithLp.ofLp z).1 - (64 / 81 : ℝ) * b ^ 3) =
        fun _ ↦ -(64 / 81 : ℝ) * b ^ 3 := by
      ext z; simp [f]
    rwa [hfun] at hsol
  refine ⟨fun x y hy ↦ ?_, hsol', fun g hg ↦ ?_⟩
  · simp [u, disjointSum_apply, lindgrenAux_apply, abs_of_nonneg hy]
  · have hz₀ : lindgrenTestV₁ ∈ prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
      simp [mem_prodDomain_iff, lindgrenTestV₁, U, Metric.mem_ball_self zero_lt_one]
    have hg0 : IsViscositySolutionOn (prodDomain U (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
        (inftyLaplaceOp g) (disjointSum 0 (lindgrenAux a (-b))) := by
      simpa only [show (0 : EuclideanSpace ℝ (Fin 1) → ℝ) = u from rfl] using hg
    have hlow : ∀ ε > 0, -(64 / 81 : ℝ) * b ^ 3 - (32 / 9 : ℝ) * ε * b ^ 3 ≤ g lindgrenTestV₁ :=
      fun ε hε ↦ by
        have hle := (isViscositySubsolutionOn_iff.mp (isViscositySolutionOn_iff.mp hg0).1).2
          lindgrenTestV₁ hz₀ (lindgrenPlusTest a b (2 / 9 + ε))
          (contDiff_lindgrenPlusTest a b (2 / 9 + ε)).contDiffOn
          (lindgrenPlus_local_max hb (by linarith))
        rw [inftyLaplaceOp_hessianOperator, infinityLaplacian_lindgrenPlusTest] at hle
        linarith
    have hupp : ∀ ε > 0, g lindgrenTestV₁ ≤ -(64 / 81 : ℝ) * b ^ 3 + (32 / 9 : ℝ) * ε * b ^ 3 :=
      fun ε hε ↦ by
        have hge := (isViscositySupersolutionOn_iff.mp (isViscositySolutionOn_iff.mp hg0).2).2
          lindgrenTestV₁ hz₀ (lindgrenPlusTest a b (2 / 9 - ε))
          (contDiff_lindgrenPlusTest a b (2 / 9 - ε)).contDiffOn
          (lindgrenPlus_local_min hb (by linarith))
        rw [inftyLaplaceOp_hessianOperator, infinityLaplacian_lindgrenPlusTest] at hge
        linarith
    have hg_le : g lindgrenTestV₁ ≤ -(64 / 81 : ℝ) * b ^ 3 := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have hε : 0 < η / ((32 / 9 : ℝ) * b ^ 3) := div_pos hη (by positivity)
      have h1 := hupp (η / ((32 / 9 : ℝ) * b ^ 3)) hε
      have hmul : (32 / 9 : ℝ) * (η / ((32 / 9 : ℝ) * b ^ 3)) * b ^ 3 = η := by
        field_simp
      linarith
    have hg_ge : -(64 / 81 : ℝ) * b ^ 3 ≤ g lindgrenTestV₁ := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have hε : 0 < η / ((32 / 9 : ℝ) * b ^ 3) := div_pos hη (by positivity)
      have h1 := hlow (η / ((32 / 9 : ℝ) * b ^ 3)) hε
      have hmul : (32 / 9 : ℝ) * (η / ((32 / 9 : ℝ) * b ^ 3)) * b ^ 3 = η := by
        field_simp
      linarith
    have hg_eq : g lindgrenTestV₁ = -(64 / 81 : ℝ) * b ^ 3 := le_antisymm hg_le hg_ge
    have hg_pos : 0 < (64 / 81 : ℝ) * b ^ 3 := by positivity
    have hg_neg : g lindgrenTestV₁ < 0 := by linarith
    refine ⟨⟨lindgrenTestV₁, hz₀, hg_eq, hg_neg⟩, fun ⟨δ, hδ, hge⟩ ↦ ?_⟩
    linarith [hge lindgrenTestV₁ hz₀]

end Erratum2

end Papers.arxiv_2508_17106

end
