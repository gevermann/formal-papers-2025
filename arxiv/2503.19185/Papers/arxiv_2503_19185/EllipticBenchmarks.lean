module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Elia De Falco, Enrico Schiassi,
   Francesco Calabrò, "Least Squares with Equality constraints Extreme Learning Machines for
   the resolution of PDEs", arXiv:2503.19185, https://arxiv.org/abs/2503.19185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2503_19185.BoundaryMethods
public import Papers.arxiv_2503_19185.Collocation
public import Papers.arxiv_2503_19185.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Analytical Verification of 2D Elliptic PDE Benchmarks (Sections 3 and 4.1–4.4)

This module defines and rigorously verifies the exact analytical solutions, forcing terms, operator
linearity, and `C^∞` regularity for the 2D elliptic PDE problems in Sections 3 and 4.1–4.4:

1. **Directional partial derivative and Laplacian calculus helpers**: reduces
   `Curvilinear.partialDeriv` and `Δ` on `EuclideanSpace ℝ (Fin 2)` to 1D directional
   `HasDerivAt` calculations (`partialDeriv_eq_of_hasDerivAt`,
   `secondPartialDeriv_eq_of_hasDerivAt`, `laplacian_fin2_eq`).
2. **Section 3 Comparison 2D Poisson problem (`confronti.tex`, Eqs. (17)–(19))**:
   `comparisonExactSol (x, y) = exp(-10 ((x - 2/5)² + (y - 2/5)²)) + x/10 + y/5` on `(0, 1)²`,
   proving `C^∞` smoothness (`contDiff_comparisonExactSol`) and exact Poisson satisfaction
   `comparisonExactSol_isSolution`.
3. **Section 4.1 L-shape and star-shape Poisson problems (`test_numerici_LSE.tex`, line 19)**:
   defines `lShapeDomain` (proving `isOpen_lShapeDomain`) and `starShapeDomain`, and verifies
   `lShapeExactSol₁ (x, y) = exp(-x) (x + y³)` (`lShapeExactSol₁_isSolution_on`) and
   `lShapeExactSol₂ (x, y) = y² sin(π x)` (`lShapeExactSol₂_isSolution_on`) on arbitrary domains
   (including L-shaped, star-shaped, and interior extrapolation curves).
4. **Section 4.2 Peak Poisson problem (`collection_2D_problems.tex`, lines 3–7)**:
   verifies `peakExactSol α (x, y) = exp(-α ((x - 2/5)² + (y - 2/5)²))` for general `α : ℝ`
   (including `α = 50, 100`) via `peakExactSol_isSolution`.
5. **Section 4.3 Boundary-layer diffusion-transport problem (`collection_2D_problems.tex`,
   lines 125–129)**: defines `boundaryLayerDiffOp δ`, proves `IsLinearDiffOpOn` linearity
   (`isLinearDiffOpOn_boundaryLayerDiffOp`), and verifies `boundaryLayerExactSol δ` for any `δ ≠ 0`
   (including `δ = 0.1, 0.01`) via `boundaryLayerExactSol_isSolution`.
6. **Section 4.4 Anisotropic diffusion problem (`collection_2D_problems_2.tex`, lines 29–35)**:
   defines `anisotropicDiffOp r`, proves `IsLinearDiffOpOn` linearity
   (`isLinearDiffOpOn_anisotropicDiffOp`), and verifies `anisotropicExactSol τ r` for any `τ : ℝ`
   and `r ≠ 0` (including `τ = 10⁻³`, `r = 10⁴, 10⁵`) via `anisotropicExactSol_isSolution`.

## Main declarations

- `Papers.arxiv_2503_19185.partialDeriv_eq_of_hasDerivAt`,
  `Papers.arxiv_2503_19185.secondPartialDeriv_eq_of_hasDerivAt`,
  `Papers.arxiv_2503_19185.laplacian_fin2_eq`.
- `Papers.arxiv_2503_19185.comparisonExactSol`,
  `Papers.arxiv_2503_19185.comparisonPoissonRhs`,
  `Papers.arxiv_2503_19185.comparisonPoissonBvp`,
  `Papers.arxiv_2503_19185.comparisonExactSol_isSolution`.
- `Papers.arxiv_2503_19185.lShapeDomain`,
  `Papers.arxiv_2503_19185.isOpen_lShapeDomain`,
  `Papers.arxiv_2503_19185.starShapeDomain`,
  `Papers.arxiv_2503_19185.lShapeExactSol₁`,
  `Papers.arxiv_2503_19185.lShapeExactSol₁_isSolution_on`,
  `Papers.arxiv_2503_19185.lShapeExactSol₂`,
  `Papers.arxiv_2503_19185.lShapeExactSol₂_isSolution_on`.
- `Papers.arxiv_2503_19185.peakExactSol`,
  `Papers.arxiv_2503_19185.peakPoissonRhs`,
  `Papers.arxiv_2503_19185.peakPoissonBvp`,
  `Papers.arxiv_2503_19185.peakExactSol_isSolution`.
- `Papers.arxiv_2503_19185.boundaryLayerDiffOp`,
  `Papers.arxiv_2503_19185.isLinearDiffOpOn_boundaryLayerDiffOp`,
  `Papers.arxiv_2503_19185.boundaryLayerExactSol`,
  `Papers.arxiv_2503_19185.boundaryLayerRhs`,
  `Papers.arxiv_2503_19185.boundaryLayerBvp`,
  `Papers.arxiv_2503_19185.boundaryLayerExactSol_isSolution`.
- `Papers.arxiv_2503_19185.anisotropicDiffOp`,
  `Papers.arxiv_2503_19185.isLinearDiffOpOn_anisotropicDiffOp`,
  `Papers.arxiv_2503_19185.anisotropicExactSol`,
  `Papers.arxiv_2503_19185.anisotropicRhs`,
  `Papers.arxiv_2503_19185.anisotropicBvp`,
  `Papers.arxiv_2503_19185.anisotropicExactSol_isSolution`.

## Source correspondence

- `confronti.tex` (`\eqref{eq:pb_sec4}`, exact solution): `comparisonExactSol`,
  `comparisonPoissonRhs`, `comparisonPoissonBvp`, `comparisonExactSol_isSolution`.
- `test_numerici_LSE.tex` (Section 4.1, L-shape & star-shape): `lShapeDomain`,
  `starShapeDomain`, `lShapeExactSol₁`, `lShapeExactSol₁_isSolution_on`, `lShapeExactSol₂`,
  `lShapeExactSol₂_isSolution_on`.
- `collection_2D_problems.tex`:
  `peakExactSol`, `peakExactSol_isSolution`, `boundaryLayerDiffOp`, `boundaryLayerExactSol`,
  `boundaryLayerExactSol_isSolution`.
- `collection_2D_problems_2.tex`:
  `anisotropicDiffOp`, `anisotropicExactSol`, `anisotropicExactSol_isSolution`.

## Formalization Notes

None.
-/

@[expose] public section

open Laplacian PaperLib
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2503_19185

/-! ### 1. Directional Calculus and 2D Laplacian Helpers -/

section CalculusHelpers

/-- Compute `Curvilinear.partialDeriv i f x` from a 1D directional `HasDerivAt` along the `i`-th
standard basis vector of `EuclideanSpace ℝ (Fin d)`. -/
theorem partialDeriv_eq_of_hasDerivAt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} {val : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) val 0) :
    Curvilinear.partialDeriv i f x = val := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hx0 : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    rw [hx0]
    exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) 0 :=
    hf0.comp_hasDerivAt 0 hline
  rw [Curvilinear.partialDeriv_eq_fderiv]
  exact hcomp.unique hd

/-- Compute the pure second partial derivative
`Curvilinear.partialDeriv i (Curvilinear.partialDeriv i f) x` given a global first-partial formula
`g₁` and a 1D directional `HasDerivAt` of `g₁`. -/
theorem secondPartialDeriv_eq_of_hasDerivAt {d : ℕ} {f g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} {val : ℝ}
    (hg1 : ∀ y, Curvilinear.partialDeriv i f y = g₁ y)
    (hg1_diff : DifferentiableAt ℝ g₁ x)
    (hd : HasDerivAt (fun t : ℝ ↦ g₁ (x + t • EuclideanSpace.single i 1)) val 0) :
    Curvilinear.partialDeriv i (Curvilinear.partialDeriv i f) x = val := by
  have hfun : Curvilinear.partialDeriv i f = g₁ := funext hg1
  rw [hfun]
  exact partialDeriv_eq_of_hasDerivAt hg1_diff hd

/-- Express the 2D Euclidean Laplacian `Δ f x` as the sum of pure second partial derivatives
`∂₀² f(x) + ∂₁² f(x)`. -/
theorem laplacian_fin2_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x =
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 f) x +
        Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 f) x := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) h2,
    Fin.sum_univ_two]
  have hcoord : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin 2) ℝ i)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      Curvilinear.partialDeriv i (Curvilinear.partialDeriv i f) x := fun i ↦ by
    have hfun : (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        Curvilinear.partialDeriv i f := by
      ext y
      rw [EuclideanSpace.basisFun_apply, Curvilinear.partialDeriv_eq_fderiv]
    rw [hfun, EuclideanSpace.basisFun_apply, Curvilinear.partialDeriv_eq_fderiv]
  rw [hcoord 0, hcoord 1]

private lemma diff_of_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ⊤ f) (x : E) : DifferentiableAt ℝ f x :=
  (hf.differentiable (by decide)) x

private lemma shift_fin2_0_0 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = x 0 + t := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin2_0_1 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x 1 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin2_1_0 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = x 0 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private lemma shift_fin2_1_1 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (x + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = x 1 + t := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  norm_num

private noncomputable def coord0Fin2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 0

private noncomputable def coord1Fin2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj 1

end CalculusHelpers

/-! ### 2. Section 3 Comparison 2D Poisson Problem (`confronti.tex`) -/

section ComparisonPoisson

/-- Exact solution for the Section 3 comparison 2D Poisson problem (`confronti.tex` Eq. (19)):
`u*(x, y) = exp(-10 ((x - 2/5)² + (y - 2/5)²)) + x / 10 + y / 5`. -/
noncomputable def comparisonExactSol (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-10 * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2)) + p 0 / 10 + p 1 / 5

/-- Exact Poisson forcing `f(x, y) = Δ u*(x, y)` for `comparisonExactSol`:
`f(x, y) = (400 ((x - 2/5)² + (y - 2/5)²) - 40) exp(-10 ((x - 2/5)² + (y - 2/5)²))`. -/
noncomputable def comparisonPoissonRhs (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (400 * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2) - 40) *
    Real.exp (-10 * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2))

/-- Section 3 comparison 2D Poisson BVP on `(0, 1)²` with Dirichlet boundary conditions on
`rectBoundary 0 1 0 1`. -/
noncomputable def comparisonPoissonBvp : PdeBvp 2 where
  domain := {p | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}
  boundary := rectBoundary 0 1 0 1
  diffOp := fun u x ↦ Δ u x
  rhs := comparisonPoissonRhs
  bcOp := fun u x ↦ u x
  bcData := comparisonExactSol

/-- `comparisonExactSol` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_comparisonExactSol : ContDiff ℝ ⊤ comparisonExactSol := by
  have hx : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := coord0Fin2.contDiff
  have hy : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := coord1Fin2.contDiff
  have hexp : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-10 * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2))) :=
    (contDiff_const.mul (((hx.sub contDiff_const).pow 2).add
      ((hy.sub contDiff_const).pow 2))).exp
  exact (hexp.add (hx.div_const 10)).add (hy.div_const 5)

/-- Pointwise Laplacian identity `Δ comparisonExactSol p = comparisonPoissonRhs p`. -/
theorem laplacian_comparisonExactSol (p : EuclideanSpace ℝ (Fin 2)) :
    Δ comparisonExactSol p = comparisonPoissonRhs p := by
  let gx : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    -20 * (q 0 - 2 / 5) * Real.exp (-10 * ((q 0 - 2 / 5) ^ 2 + (q 1 - 2 / 5) ^ 2)) + 1 / 10
  let gy : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    -20 * (q 1 - 2 / 5) * Real.exp (-10 * ((q 0 - 2 / 5) ^ 2 + (q 1 - 2 / 5) ^ 2)) + 1 / 5
  have hx : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := coord0Fin2.contDiff
  have hy : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := coord1Fin2.contDiff
  have hexp_cd : ContDiff ℝ ⊤
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-10 * ((q 0 - 2 / 5) ^ 2 + (q 1 - 2 / 5) ^ 2))) :=
    (contDiff_const.mul (((hx.sub contDiff_const).pow 2).add
      ((hy.sub contDiff_const).pow 2))).exp
  have hgx_cd : ContDiff ℝ ⊤ gx :=
    ((contDiff_const.mul (hx.sub contDiff_const)).mul hexp_cd).add contDiff_const
  have hgy_cd : ContDiff ℝ ⊤ gy :=
    ((contDiff_const.mul (hy.sub contDiff_const)).mul hexp_cd).add contDiff_const
  have hdx : ∀ q, Curvilinear.partialDeriv 0 comparisonExactSol q = gx q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top contDiff_comparisonExactSol q) ?_
    simp only [comparisonExactSol, shift_fin2_0_0, shift_fin2_0_1]
    have hq0 : HasDerivAt (fun t : ℝ ↦ q 0 + t - 2 / 5) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).sub_const (2 / 5)
    have hexp := ((hq0.fun_pow 2).add_const ((q 1 - 2 / 5) ^ 2)).const_mul (-10) |>.exp
    have hlin : HasDerivAt (fun t : ℝ ↦ (q 0 + t) / 10 + q 1 / 5) (1 / 10) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (q 0)).div_const 10).add_const (q 1 / 5)
    have hF : (fun t : ℝ ↦
          Real.exp (-10 * ((q 0 + t - 2 / 5) ^ 2 + (q 1 - 2 / 5) ^ 2)) +
            (q 0 + t) / 10 + q 1 / 5) =
        fun t : ℝ ↦
          Real.exp (-10 * ((q 0 + t - 2 / 5) ^ 2 + (q 1 - 2 / 5) ^ 2)) +
            ((q 0 + t) / 10 + q 1 / 5) := by
      ext t; ring
    rw [hF]
    refine (hexp.add hlin).congr_deriv ?_
    simp only [gx, add_zero]
    ring_nf
  have hdy : ∀ q, Curvilinear.partialDeriv 1 comparisonExactSol q = gy q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top contDiff_comparisonExactSol q) ?_
    simp only [comparisonExactSol, shift_fin2_1_0, shift_fin2_1_1]
    have hq1 : HasDerivAt (fun t : ℝ ↦ q 1 + t - 2 / 5) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).sub_const (2 / 5)
    have hexp := ((hq1.fun_pow 2).const_add ((q 0 - 2 / 5) ^ 2)).const_mul (-10) |>.exp
    have hlin : HasDerivAt (fun t : ℝ ↦ q 0 / 10 + (q 1 + t) / 5) (1 / 5) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (q 1)).div_const 5).const_add (q 0 / 10)
    have hF : (fun t : ℝ ↦
          Real.exp (-10 * ((q 0 - 2 / 5) ^ 2 + (q 1 + t - 2 / 5) ^ 2)) +
            q 0 / 10 + (q 1 + t) / 5) =
        fun t : ℝ ↦
          Real.exp (-10 * ((q 0 - 2 / 5) ^ 2 + (q 1 + t - 2 / 5) ^ 2)) +
            (q 0 / 10 + (q 1 + t) / 5) := by
      ext t; ring
    rw [hF]
    refine (hexp.add hlin).congr_deriv ?_
    simp only [gy, add_zero]
    ring_nf
  have hdxx : Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 comparisonExactSol) p =
      (400 * (p 0 - 2 / 5) ^ 2 - 20) *
        Real.exp (-10 * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2)) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdx (diff_of_top hgx_cd p) ?_
    simp only [gx, shift_fin2_0_0, shift_fin2_0_1]
    have hp0 : HasDerivAt (fun t : ℝ ↦ p 0 + t - 2 / 5) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).sub_const (2 / 5)
    have hexp := ((hp0.fun_pow 2).add_const ((p 1 - 2 / 5) ^ 2)).const_mul (-10) |>.exp
    refine (((hp0.const_mul (-20)).mul hexp).add_const (1 / 10)).congr_deriv ?_
    simp only [add_zero]
    ring_nf
  have hdyy : Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 comparisonExactSol) p =
      (400 * (p 1 - 2 / 5) ^ 2 - 20) *
        Real.exp (-10 * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2)) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdy (diff_of_top hgy_cd p) ?_
    simp only [gy, shift_fin2_1_0, shift_fin2_1_1]
    have hp1 : HasDerivAt (fun t : ℝ ↦ p 1 + t - 2 / 5) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).sub_const (2 / 5)
    have hexp := ((hp1.fun_pow 2).const_add ((p 0 - 2 / 5) ^ 2)).const_mul (-10) |>.exp
    refine (((hp1.const_mul (-20)).mul hexp).add_const (1 / 5)).congr_deriv ?_
    simp only [add_zero]
    ring_nf
  rw [laplacian_fin2_eq (contDiff_comparisonExactSol.contDiffAt.of_le le_top), hdxx, hdyy]
  simp only [comparisonPoissonRhs]
  ring

/-- `comparisonExactSol` is an exact solution to `comparisonPoissonBvp`. -/
theorem comparisonExactSol_isSolution :
    comparisonPoissonBvp.IsSolution comparisonExactSol :=
  ⟨fun p _ ↦ laplacian_comparisonExactSol p, fun _ _ ↦ rfl⟩

end ComparisonPoisson

/-! ### 3. Section 4.1 L-Shape and Star-Shape Poisson Problems (`test_numerici_LSE.tex`) -/

section LShapeAndStarShape

/-- Open L-shaped domain `(-1, 1)² \ ([0, 1) × (-1, 0]) ⊂ ℝ²` (`test_numerici_LSE.tex`,
Section 4.1). -/
def lShapeDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | -1 < p 0 ∧ p 0 < 1 ∧ -1 < p 1 ∧ p 1 < 1 ∧ (p 0 < 0 ∨ 0 < p 1)}

/-- Definitional unfolding of `lShapeDomain`. -/
theorem lShapeDomain_def :
    lShapeDomain =
      {p : EuclideanSpace ℝ (Fin 2) |
        -1 < p 0 ∧ p 0 < 1 ∧ -1 < p 1 ∧ p 1 < 1 ∧ (p 0 < 0 ∨ 0 < p 1)} :=
  rfl

/-- Membership characterization for `lShapeDomain`. -/
@[simp, grind =]
theorem mem_lShapeDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ lShapeDomain ↔ -1 < p 0 ∧ p 0 < 1 ∧ -1 < p 1 ∧ p 1 < 1 ∧ (p 0 < 0 ∨ 0 < p 1) :=
  Iff.rfl

/-- `lShapeDomain` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_lShapeDomain : IsOpen lShapeDomain := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := coord0Fin2.continuous
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := coord1Fin2.continuous
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | -1 < p 0} := isOpen_lt continuous_const hc0
  have h2 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 < 1} := isOpen_lt hc0 continuous_const
  have h3 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | -1 < p 1} := isOpen_lt continuous_const hc1
  have h4 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 1 < 1} := isOpen_lt hc1 continuous_const
  have h5 : IsOpen ({p : EuclideanSpace ℝ (Fin 2) | p 0 < 0} ∪
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1}) :=
    (isOpen_lt hc0 continuous_const).union (isOpen_lt continuous_const hc1)
  have heq : lShapeDomain =
      {p | -1 < p 0} ∩ ({p | p 0 < 1} ∩ ({p | -1 < p 1} ∩ ({p | p 1 < 1} ∩
        ({p | p 0 < 0} ∪ {p | 0 < p 1})))) := by
    ext p
    simp [mem_lShapeDomain_iff]
  rw [heq]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Star-shaped planar domain with angular radius profile `rad : ℝ → ℝ` (`test_numerici_LSE.tex`,
Section 4.1). -/
def starShapeDomain (rad : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p = 0 ∨ ‖p‖ < rad (Complex.arg ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I))}

/-- The origin belongs to `starShapeDomain rad`. -/
theorem zero_mem_starShapeDomain (rad : ℝ → ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ starShapeDomain rad :=
  Or.inl rfl

/-- Exact solution for Section 4.1 Problem 1 (`test_numerici_LSE.tex` line 19):
`u₁(x, y) = exp(-x) (x + y³)`. -/
noncomputable def lShapeExactSol₁ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-p 0) * (p 0 + p 1 ^ 3)

/-- Exact Poisson forcing `f₁(x, y) = Δ u₁(x, y)` for Section 4.1 Problem 1:
`f₁(x, y) = exp(-x) (x + y³ + 6 y - 2)`. -/
noncomputable def lShapePoissonRhs₁ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-p 0) * (p 0 + p 1 ^ 3 + 6 * p 1 - 2)

/-- `lShapeExactSol₁` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_lShapeExactSol₁ : ContDiff ℝ ⊤ lShapeExactSol₁ :=
  coord0Fin2.contDiff.neg.exp.mul (coord0Fin2.contDiff.add (coord1Fin2.contDiff.pow 3))

/-- Pointwise Laplacian identity `Δ lShapeExactSol₁ p = lShapePoissonRhs₁ p`. -/
theorem laplacian_lShapeExactSol₁ (p : EuclideanSpace ℝ (Fin 2)) :
    Δ lShapeExactSol₁ p = lShapePoissonRhs₁ p := by
  let gx : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.exp (-q 0) * (1 - q 0 - q 1 ^ 3)
  let gy : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.exp (-q 0) * (3 * q 1 ^ 2)
  have hgx_cd : ContDiff ℝ ⊤ gx :=
    coord0Fin2.contDiff.neg.exp.mul
      ((contDiff_const.sub coord0Fin2.contDiff).sub (coord1Fin2.contDiff.pow 3))
  have hgy_cd : ContDiff ℝ ⊤ gy :=
    coord0Fin2.contDiff.neg.exp.mul (contDiff_const.mul (coord1Fin2.contDiff.pow 2))
  have hdx : ∀ q, Curvilinear.partialDeriv 0 lShapeExactSol₁ q = gx q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top contDiff_lShapeExactSol₁ q) ?_
    simp only [lShapeExactSol₁, shift_fin2_0_0, shift_fin2_0_1]
    have hq0 : HasDerivAt (fun t : ℝ ↦ q 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    refine (hq0.neg.exp.mul (hq0.add_const (q 1 ^ 3))).congr_deriv ?_
    simp only [gx, Pi.neg_apply, add_zero]
    ring_nf
  have hdy : ∀ q, Curvilinear.partialDeriv 1 lShapeExactSol₁ q = gy q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top contDiff_lShapeExactSol₁ q) ?_
    simp only [lShapeExactSol₁, shift_fin2_1_0, shift_fin2_1_1]
    have hq1 : HasDerivAt (fun t : ℝ ↦ q 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (q 1)
    refine (((hq1.fun_pow 3).const_add (q 0)).const_mul (Real.exp (-q 0))).congr_deriv ?_
    simp only [gy, add_zero]
    ring_nf
  have hdxx : Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 lShapeExactSol₁) p =
      Real.exp (-p 0) * (p 0 + p 1 ^ 3 - 2) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdx (diff_of_top hgx_cd p) ?_
    simp only [gx, shift_fin2_0_0, shift_fin2_0_1]
    have hp0 : HasDerivAt (fun t : ℝ ↦ p 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    refine (hp0.neg.exp.mul ((hp0.const_sub 1).sub_const (p 1 ^ 3))).congr_deriv ?_
    simp only [Pi.neg_apply, add_zero]
    ring_nf
  have hdyy : Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 lShapeExactSol₁) p =
      Real.exp (-p 0) * (6 * p 1) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdy (diff_of_top hgy_cd p) ?_
    simp only [gy, shift_fin2_1_0, shift_fin2_1_1]
    have hp1 : HasDerivAt (fun t : ℝ ↦ p 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    refine (((hp1.fun_pow 2).const_mul 3).const_mul (Real.exp (-p 0))).congr_deriv ?_
    simp only [add_zero]
    ring_nf
  rw [laplacian_fin2_eq (contDiff_lShapeExactSol₁.contDiffAt.of_le le_top), hdxx, hdyy]
  simp only [lShapePoissonRhs₁]
  ring

/-- `lShapeExactSol₁` solves the Section 4.1 Problem 1 Poisson BVP on any interior domain `Ω` and
boundary/extrapolation curve `Γ` (including `lShapeDomain` and `starShapeDomain`). -/
theorem lShapeExactSol₁_isSolution_on (Ω Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    ({ domain := Ω
       boundary := Γ
       diffOp := fun u x ↦ Δ u x
       rhs := lShapePoissonRhs₁
       bcOp := fun u x ↦ u x
       bcData := lShapeExactSol₁ } : PdeBvp 2).IsSolution lShapeExactSol₁ :=
  ⟨fun p _ ↦ laplacian_lShapeExactSol₁ p, fun _ _ ↦ rfl⟩

/-- Exact solution for Section 4.1 Problem 2 (`test_numerici_LSE.tex` line 19):
`u₂(x, y) = y² sin(π x)`. -/
noncomputable def lShapeExactSol₂ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 1 ^ 2 * Real.sin (Real.pi * p 0)

/-- Exact Poisson forcing `f₂(x, y) = Δ u₂(x, y)` for Section 4.1 Problem 2:
`f₂(x, y) = (2 - π² y²) sin(π x)`. -/
noncomputable def lShapePoissonRhs₂ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 - Real.pi ^ 2 * p 1 ^ 2) * Real.sin (Real.pi * p 0)

/-- `lShapeExactSol₂` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_lShapeExactSol₂ : ContDiff ℝ ⊤ lShapeExactSol₂ :=
  (coord1Fin2.contDiff.pow 2).mul (contDiff_const.mul coord0Fin2.contDiff).sin

/-- Pointwise Laplacian identity `Δ lShapeExactSol₂ p = lShapePoissonRhs₂ p`. -/
theorem laplacian_lShapeExactSol₂ (p : EuclideanSpace ℝ (Fin 2)) :
    Δ lShapeExactSol₂ p = lShapePoissonRhs₂ p := by
  let gx : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.pi * q 1 ^ 2 * Real.cos (Real.pi * q 0)
  let gy : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ 2 * q 1 * Real.sin (Real.pi * q 0)
  have hgx_cd : ContDiff ℝ ⊤ gx :=
    (contDiff_const.mul (coord1Fin2.contDiff.pow 2)).mul
      (contDiff_const.mul coord0Fin2.contDiff).cos
  have hgy_cd : ContDiff ℝ ⊤ gy :=
    (contDiff_const.mul coord1Fin2.contDiff).mul
      (contDiff_const.mul coord0Fin2.contDiff).sin
  have hdx : ∀ q, Curvilinear.partialDeriv 0 lShapeExactSol₂ q = gx q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top contDiff_lShapeExactSol₂ q) ?_
    simp only [lShapeExactSol₂, shift_fin2_0_0, shift_fin2_0_1]
    have hq0 : HasDerivAt (fun t : ℝ ↦ Real.pi * (q 0 + t)) Real.pi 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul Real.pi
    refine (hq0.sin.const_mul (q 1 ^ 2)).congr_deriv ?_
    simp only [gx, add_zero]
    ring
  have hdy : ∀ q, Curvilinear.partialDeriv 1 lShapeExactSol₂ q = gy q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top contDiff_lShapeExactSol₂ q) ?_
    simp only [lShapeExactSol₂, shift_fin2_1_0, shift_fin2_1_1]
    have hq1 : HasDerivAt (fun t : ℝ ↦ q 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (q 1)
    refine ((hq1.fun_pow 2).mul_const (Real.sin (Real.pi * q 0))).congr_deriv ?_
    simp only [gy, add_zero]
    ring
  have hdxx : Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 lShapeExactSol₂) p =
      -(Real.pi ^ 2 * p 1 ^ 2 * Real.sin (Real.pi * p 0)) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdx (diff_of_top hgx_cd p) ?_
    simp only [gx, shift_fin2_0_0, shift_fin2_0_1]
    have hp0 : HasDerivAt (fun t : ℝ ↦ Real.pi * (p 0 + t)) Real.pi 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).const_mul Real.pi
    refine (hp0.cos.const_mul (Real.pi * p 1 ^ 2)).congr_deriv ?_
    simp only [add_zero]
    ring
  have hdyy : Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 lShapeExactSol₂) p =
      2 * Real.sin (Real.pi * p 0) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdy (diff_of_top hgy_cd p) ?_
    simp only [gy, shift_fin2_1_0, shift_fin2_1_1]
    have hp1 : HasDerivAt (fun t : ℝ ↦ p 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    refine ((hp1.const_mul 2).mul_const (Real.sin (Real.pi * p 0))).congr_deriv ?_
    ring
  rw [laplacian_fin2_eq (contDiff_lShapeExactSol₂.contDiffAt.of_le le_top), hdxx, hdyy]
  simp only [lShapePoissonRhs₂]
  ring

/-- `lShapeExactSol₂` solves the Section 4.1 Problem 2 Poisson BVP on any interior domain `Ω` and
boundary/extrapolation curve `Γ` (including `lShapeDomain` and `starShapeDomain`). -/
theorem lShapeExactSol₂_isSolution_on (Ω Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    ({ domain := Ω
       boundary := Γ
       diffOp := fun u x ↦ Δ u x
       rhs := lShapePoissonRhs₂
       bcOp := fun u x ↦ u x
       bcData := lShapeExactSol₂ } : PdeBvp 2).IsSolution lShapeExactSol₂ :=
  ⟨fun p _ ↦ laplacian_lShapeExactSol₂ p, fun _ _ ↦ rfl⟩

end LShapeAndStarShape

/-! ### 4. Section 4.2 Peak Poisson Problem (`collection_2D_problems.tex`) -/

section PeakPoisson

/-- Exact peaked Gaussian solution (`collection_2D_problems.tex`):
`u_α(x, y) = exp(-α ((x - 2/5)² + (y - 2/5)²))` (paper tests `α = 50, 100`). -/
noncomputable def peakExactSol (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-α * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2))

/-- Exact Poisson forcing `f_α(x, y) = Δ u_α(x, y)`:
`f_α(x, y) = (4 α² ((x - 2/5)² + (y - 2/5)²) - 4 α) exp(-α ((x - 2/5)² + (y - 2/5)²))`. -/
noncomputable def peakPoissonRhs (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * α ^ 2 * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2) - 4 * α) *
    Real.exp (-α * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2))

/-- Section 4.2 Peak Poisson BVP on `(0, 1)²` with Dirichlet boundary data on
`rectBoundary 0 1 0 1`. -/
noncomputable def peakPoissonBvp (α : ℝ) : PdeBvp 2 where
  domain := {p | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}
  boundary := rectBoundary 0 1 0 1
  diffOp := fun u x ↦ Δ u x
  rhs := peakPoissonRhs α
  bcOp := fun u x ↦ u x
  bcData := peakExactSol α

/-- `peakExactSol α` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_peakExactSol (α : ℝ) : ContDiff ℝ ⊤ (peakExactSol α) :=
  (contDiff_const.mul (((coord0Fin2.contDiff.sub contDiff_const).pow 2).add
    ((coord1Fin2.contDiff.sub contDiff_const).pow 2))).exp

/-- Pointwise Laplacian identity `Δ (peakExactSol α) p = peakPoissonRhs α p`. -/
theorem laplacian_peakExactSol (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (peakExactSol α) p = peakPoissonRhs α p := by
  let gx : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    -2 * α * (q 0 - 2 / 5) * Real.exp (-α * ((q 0 - 2 / 5) ^ 2 + (q 1 - 2 / 5) ^ 2))
  let gy : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    -2 * α * (q 1 - 2 / 5) * Real.exp (-α * ((q 0 - 2 / 5) ^ 2 + (q 1 - 2 / 5) ^ 2))
  have hgx_cd : ContDiff ℝ ⊤ gx :=
    (contDiff_const.mul (coord0Fin2.contDiff.sub contDiff_const)).mul (contDiff_peakExactSol α)
  have hgy_cd : ContDiff ℝ ⊤ gy :=
    (contDiff_const.mul (coord1Fin2.contDiff.sub contDiff_const)).mul (contDiff_peakExactSol α)
  have hdx : ∀ q, Curvilinear.partialDeriv 0 (peakExactSol α) q = gx q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top (contDiff_peakExactSol α) q) ?_
    simp only [peakExactSol, shift_fin2_0_0, shift_fin2_0_1]
    have hq0 : HasDerivAt (fun t : ℝ ↦ q 0 + t - 2 / 5) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).sub_const (2 / 5)
    convert (((hq0.fun_pow 2).add_const ((q 1 - 2 / 5) ^ 2)).const_mul (-α)).exp using 1
    simp only [gx, add_zero]
    ring
  have hdy : ∀ q, Curvilinear.partialDeriv 1 (peakExactSol α) q = gy q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top (contDiff_peakExactSol α) q) ?_
    simp only [peakExactSol, shift_fin2_1_0, shift_fin2_1_1]
    have hq1 : HasDerivAt (fun t : ℝ ↦ q 1 + t - 2 / 5) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).sub_const (2 / 5)
    convert (((hq1.fun_pow 2).const_add ((q 0 - 2 / 5) ^ 2)).const_mul (-α)).exp using 1
    simp only [gy, add_zero]
    ring
  have hdxx : Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 (peakExactSol α)) p =
      (4 * α ^ 2 * (p 0 - 2 / 5) ^ 2 - 2 * α) *
        Real.exp (-α * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2)) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdx (diff_of_top hgx_cd p) ?_
    simp only [gx, shift_fin2_0_0, shift_fin2_0_1]
    have hp0 : HasDerivAt (fun t : ℝ ↦ p 0 + t - 2 / 5) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).sub_const (2 / 5)
    have hexp := (((hp0.fun_pow 2).add_const ((p 1 - 2 / 5) ^ 2)).const_mul (-α)).exp
    convert (hp0.const_mul (-2 * α)).mul hexp using 1
    simp only [add_zero]
    ring
  have hdyy : Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 (peakExactSol α)) p =
      (4 * α ^ 2 * (p 1 - 2 / 5) ^ 2 - 2 * α) *
        Real.exp (-α * ((p 0 - 2 / 5) ^ 2 + (p 1 - 2 / 5) ^ 2)) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdy (diff_of_top hgy_cd p) ?_
    simp only [gy, shift_fin2_1_0, shift_fin2_1_1]
    have hp1 : HasDerivAt (fun t : ℝ ↦ p 1 + t - 2 / 5) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).sub_const (2 / 5)
    have hexp := (((hp1.fun_pow 2).const_add ((p 0 - 2 / 5) ^ 2)).const_mul (-α)).exp
    convert (hp1.const_mul (-2 * α)).mul hexp using 1
    simp only [add_zero]
    ring
  rw [laplacian_fin2_eq ((contDiff_peakExactSol α).contDiffAt.of_le le_top), hdxx, hdyy]
  simp only [peakPoissonRhs]
  ring

/-- `peakExactSol α` solves `peakPoissonBvp α` for every `α : ℝ` (including `α = 50` and
`α = 100`). -/
theorem peakExactSol_isSolution (α : ℝ) :
    (peakPoissonBvp α).IsSolution (peakExactSol α) :=
  ⟨fun p _ ↦ laplacian_peakExactSol α p, fun _ _ ↦ rfl⟩

end PeakPoisson

/-! ### 5. Section 4.3 Boundary-Layer Diffusion-Transport Problem (`collection_2D_problems.tex`) -/

section BoundaryLayer

/-- Diffusion-transport differential operator (`collection_2D_problems.tex`): `D_δ[u] = -δ Δ u +
2 ∂u/∂x + ∂u/∂y`. -/
noncomputable def boundaryLayerDiffOp (δ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -δ * Δ u p + 2 * Curvilinear.partialDeriv 0 u p + Curvilinear.partialDeriv 1 u p

/-- Definitional unfolding of `boundaryLayerDiffOp`. -/
theorem boundaryLayerDiffOp_def (δ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    boundaryLayerDiffOp δ u p =
      -δ * Δ u p + 2 * Curvilinear.partialDeriv 0 u p + Curvilinear.partialDeriv 1 u p :=
  rfl

/-- `boundaryLayerDiffOp δ` is `ℝ`-linear on `contDiffSubmodule 2 2`. -/
theorem isLinearDiffOpOn_boundaryLayerDiffOp (δ : ℝ) :
    IsLinearDiffOpOn (contDiffSubmodule 2 2) (boundaryLayerDiffOp δ) := by
  have h1 : IsLinearDiffOpOn (contDiffSubmodule 2 2) (fun u x ↦ -δ * Δ u x) :=
    (isLinearDiffOpOn_laplacian le_rfl).smul (-δ)
  have h2 : IsLinearDiffOpOn (contDiffSubmodule 2 2)
      (fun u x ↦ 2 * Curvilinear.partialDeriv 0 u x) :=
    (isLinearDiffOpOn_partialDeriv 0 (by norm_num)).smul 2
  have h3 : IsLinearDiffOpOn (contDiffSubmodule 2 2) (Curvilinear.partialDeriv 1) :=
    isLinearDiffOpOn_partialDeriv 1 (by norm_num)
  exact (h1.add h2).add h3

/-- Exact boundary-layer solution (`collection_2D_problems.tex`, line 128):
`u_δ(x, y) = (1 - exp(-(1 - x)/δ)) (1 - exp(-(1 - y)/δ)) cos(π (x + y))`. -/
noncomputable def boundaryLayerExactSol (δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - Real.exp (-(1 - p 0) / δ)) * (1 - Real.exp (-(1 - p 1) / δ)) *
    Real.cos (Real.pi * (p 0 + p 1))

/-- Exact forcing `f_δ(x, y) = D_δ[u_δ](x, y)` for the Section 4.3 boundary-layer problem. -/
noncomputable def boundaryLayerRhs (δ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let ex := Real.exp (-(1 - p 0) / δ)
  let ey := Real.exp (-(1 - p 1) / δ)
  let ax := 1 - ex
  let by_ := 1 - ey
  let c := Real.cos (Real.pi * (p 0 + p 1))
  let s := Real.sin (Real.pi * (p 0 + p 1))
  2 * δ * Real.pi ^ 2 * ax * by_ * c - 3 * Real.pi * ax * by_ * s -
    by_ * ex * (c / δ + 2 * Real.pi * s) - 2 * Real.pi * ax * ey * s

/-- Section 4.3 boundary-layer diffusion-transport BVP on `(-1, 1)²`
(`collection_2D_problems.tex`, testing `δ = 0.1, 0.01`). -/
noncomputable def boundaryLayerBvp (δ : ℝ) : PdeBvp 2 where
  domain := {p | -1 < p 0 ∧ p 0 < 1 ∧ -1 < p 1 ∧ p 1 < 1}
  boundary := rectBoundary (-1) 1 (-1) 1
  diffOp := boundaryLayerDiffOp δ
  rhs := boundaryLayerRhs δ
  bcOp := fun u x ↦ u x
  bcData := boundaryLayerExactSol δ

/-- `boundaryLayerExactSol δ` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_boundaryLayerExactSol (δ : ℝ) :
    ContDiff ℝ ⊤ (boundaryLayerExactSol δ) := by
  have hax : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.exp (-(1 - p 0) / δ)) :=
    contDiff_const.sub ((contDiff_const.sub coord0Fin2.contDiff).neg.div_const δ).exp
  have hby : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.exp (-(1 - p 1) / δ)) :=
    contDiff_const.sub ((contDiff_const.sub coord1Fin2.contDiff).neg.div_const δ).exp
  have hc : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (Real.pi * (p 0 + p 1))) :=
    (contDiff_const.mul (coord0Fin2.contDiff.add coord1Fin2.contDiff)).cos
  exact (hax.mul hby).mul hc

/-- Pointwise PDE identity
`boundaryLayerDiffOp δ (boundaryLayerExactSol δ) p = boundaryLayerRhs δ p` for every `δ ≠ 0`. -/
theorem boundaryLayerDiffOp_exactSol {δ : ℝ} (hδ : δ ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    boundaryLayerDiffOp δ (boundaryLayerExactSol δ) p = boundaryLayerRhs δ p := by
  let ex : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.exp (-(1 - q 0) / δ)
  let ey : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.exp (-(1 - q 1) / δ)
  let ax : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ 1 - ex q
  let by_ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ 1 - ey q
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.cos (Real.pi * (q 0 + q 1))
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ Real.sin (Real.pi * (q 0 + q 1))
  let gx : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    by_ q * (-(ex q / δ) * c q - Real.pi * ax q * s q)
  let gy : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    ax q * (-(ey q / δ) * c q - Real.pi * by_ q * s q)
  have hex_cd : ContDiff ℝ ⊤ ex :=
    ((contDiff_const.sub coord0Fin2.contDiff).neg.div_const δ).exp
  have hey_cd : ContDiff ℝ ⊤ ey :=
    ((contDiff_const.sub coord1Fin2.contDiff).neg.div_const δ).exp
  have hax_cd : ContDiff ℝ ⊤ ax := contDiff_const.sub hex_cd
  have hby_cd : ContDiff ℝ ⊤ by_ := contDiff_const.sub hey_cd
  have hc_cd : ContDiff ℝ ⊤ c :=
    (contDiff_const.mul (coord0Fin2.contDiff.add coord1Fin2.contDiff)).cos
  have hs_cd : ContDiff ℝ ⊤ s :=
    (contDiff_const.mul (coord0Fin2.contDiff.add coord1Fin2.contDiff)).sin
  have hgx_cd : ContDiff ℝ ⊤ gx :=
    hby_cd.mul (((hex_cd.div_const δ).neg.mul hc_cd).sub
      ((contDiff_const.mul hax_cd).mul hs_cd))
  have hgy_cd : ContDiff ℝ ⊤ gy :=
    hax_cd.mul (((hey_cd.div_const δ).neg.mul hc_cd).sub
      ((contDiff_const.mul hby_cd).mul hs_cd))
  have hdx : ∀ q, Curvilinear.partialDeriv 0 (boundaryLayerExactSol δ) q = gx q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top (contDiff_boundaryLayerExactSol δ) q) ?_
    simp only [boundaryLayerExactSol, shift_fin2_0_0, shift_fin2_0_1]
    have hq0 : HasDerivAt (fun t : ℝ ↦ -(1 - (q 0 + t)) / δ) (1 / δ) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_sub 1).neg.div_const δ).congr_deriv
        (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(1 - (q 0 + t)) / δ))
        (-(Real.exp (-(1 - q 0) / δ) / δ)) 0 :=
      (hq0.exp.const_sub 1).congr_deriv (by simp only [add_zero]; ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * (q 0 + t + q 1)))
        (-Real.sin (Real.pi * (q 0 + q 1)) * Real.pi) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ Real.pi * (q 0 + t + q 1)) Real.pi 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add (q 0)).add_const (q 1)).const_mul Real.pi).congr_deriv
          (by ring)
      exact ha.cos.congr_deriv (by simp only [add_zero])
    have hF : (fun t : ℝ ↦ (1 - Real.exp (-(1 - (q 0 + t)) / δ)) *
          (1 - Real.exp (-(1 - q 1) / δ)) * Real.cos (Real.pi * (q 0 + t + q 1))) =
        ((fun t : ℝ ↦ (1 - Real.exp (-(1 - (q 0 + t)) / δ)) * (1 - Real.exp (-(1 - q 1) / δ))) *
          fun t : ℝ ↦ Real.cos (Real.pi * (q 0 + t + q 1))) :=
      rfl
    rw [hF]
    exact ((h1.mul_const (1 - Real.exp (-(1 - q 1) / δ))).mul h2).congr_deriv
      (by simp only [gx, by_, ex, ax, c, s, add_zero]; ring)
  have hdy : ∀ q, Curvilinear.partialDeriv 1 (boundaryLayerExactSol δ) q = gy q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top (contDiff_boundaryLayerExactSol δ) q) ?_
    simp only [boundaryLayerExactSol, shift_fin2_1_0, shift_fin2_1_1]
    have hq1 : HasDerivAt (fun t : ℝ ↦ -(1 - (q 1 + t)) / δ) (1 / δ) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add (q 1)).const_sub 1).neg.div_const δ).congr_deriv
        (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(1 - (q 1 + t)) / δ))
        (-(Real.exp (-(1 - q 1) / δ) / δ)) 0 :=
      (hq1.exp.const_sub 1).congr_deriv (by simp only [add_zero]; ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * (q 0 + (q 1 + t))))
        (-Real.sin (Real.pi * (q 0 + q 1)) * Real.pi) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ Real.pi * (q 0 + (q 1 + t))) Real.pi 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add (q 1)).const_add (q 0)).const_mul Real.pi).congr_deriv
          (by ring)
      exact ha.cos.congr_deriv (by simp only [add_zero])
    have hF : (fun t : ℝ ↦ (1 - Real.exp (-(1 - q 0) / δ)) *
          (1 - Real.exp (-(1 - (q 1 + t)) / δ)) * Real.cos (Real.pi * (q 0 + (q 1 + t)))) =
        ((fun t : ℝ ↦ (1 - Real.exp (-(1 - q 0) / δ)) * (1 - Real.exp (-(1 - (q 1 + t)) / δ))) *
          fun t : ℝ ↦ Real.cos (Real.pi * (q 0 + (q 1 + t)))) :=
      rfl
    rw [hF]
    exact ((h1.const_mul (1 - Real.exp (-(1 - q 0) / δ))).mul h2).congr_deriv
      (by simp only [gy, ax, ey, by_, c, s, add_zero]; ring)
  have hdxx :
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 (boundaryLayerExactSol δ)) p =
        by_ p * (-(ex p / δ ^ 2) * c p + 2 * Real.pi * (ex p / δ) * s p -
          Real.pi ^ 2 * ax p * c p) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdx (diff_of_top hgx_cd p) ?_
    simp only [gx, by_, ex, ey, ax, c, s, shift_fin2_0_0, shift_fin2_0_1]
    have hp0 : HasDerivAt (fun t : ℝ ↦ -(1 - (p 0 + t)) / δ) (1 / δ) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add (p 0)).const_sub 1).neg.div_const δ).congr_deriv
        (by ring)
    have hex_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 - (p 0 + t)) / δ))
        (Real.exp (-(1 - p 0) / δ) / δ) 0 := by
      refine hp0.exp.congr_deriv ?_
      simp only [add_zero]
      ring
    have hax_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(1 - (p 0 + t)) / δ))
        (-(Real.exp (-(1 - p 0) / δ) / δ)) 0 :=
      hex_d.const_sub 1
    have ha : HasDerivAt (fun t : ℝ ↦ Real.pi * (p 0 + t + p 1)) Real.pi 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add (p 0)).add_const (p 1)).const_mul Real.pi).congr_deriv
        (by ring)
    have hc_d : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * (p 0 + t + p 1)))
        (-Real.sin (Real.pi * (p 0 + p 1)) * Real.pi) 0 :=
      ha.cos.congr_deriv (by simp only [add_zero])
    have hs_d : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * (p 0 + t + p 1)))
        (Real.cos (Real.pi * (p 0 + p 1)) * Real.pi) 0 :=
      ha.sin.congr_deriv (by simp only [add_zero])
    have hterm1 := (hex_d.div_const δ).neg.mul hc_d
    have hterm2 := (hax_d.const_mul Real.pi).mul hs_d
    have hF : (fun t : ℝ ↦ (1 - Real.exp (-(1 - p 1) / δ)) *
          (-(Real.exp (-(1 - (p 0 + t)) / δ) / δ) * Real.cos (Real.pi * (p 0 + t + p 1)) -
            Real.pi * (1 - Real.exp (-(1 - (p 0 + t)) / δ)) *
              Real.sin (Real.pi * (p 0 + t + p 1)))) =
        fun t : ℝ ↦ (1 - Real.exp (-(1 - p 1) / δ)) *
          (((-fun t ↦ Real.exp (-(1 - (p 0 + t)) / δ) / δ) *
              (fun t ↦ Real.cos (Real.pi * (p 0 + t + p 1))) -
            (fun t ↦ Real.pi * (1 - Real.exp (-(1 - (p 0 + t)) / δ))) *
              (fun t ↦ Real.sin (Real.pi * (p 0 + t + p 1)))) t) := by
      ext t
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
    rw [hF]
    exact ((hterm1.sub hterm2).const_mul (1 - Real.exp (-(1 - p 1) / δ))).congr_deriv
      (by simp only [Pi.neg_apply, add_zero]; field_simp [hδ]; ring)
  have hdyy :
      Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 (boundaryLayerExactSol δ)) p =
        ax p * (-(ey p / δ ^ 2) * c p + 2 * Real.pi * (ey p / δ) * s p -
          Real.pi ^ 2 * by_ p * c p) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdy (diff_of_top hgy_cd p) ?_
    simp only [gy, ax, ex, ey, by_, c, s, shift_fin2_1_0, shift_fin2_1_1]
    have hp1 : HasDerivAt (fun t : ℝ ↦ -(1 - (p 1 + t)) / δ) (1 / δ) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_sub 1).neg.div_const δ).congr_deriv
        (by ring)
    have hey_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 - (p 1 + t)) / δ))
        (Real.exp (-(1 - p 1) / δ) / δ) 0 := by
      refine hp1.exp.congr_deriv ?_
      simp only [add_zero]
      ring
    have hby_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(1 - (p 1 + t)) / δ))
        (-(Real.exp (-(1 - p 1) / δ) / δ)) 0 :=
      hey_d.const_sub 1
    have ha : HasDerivAt (fun t : ℝ ↦ Real.pi * (p 0 + (p 1 + t))) Real.pi 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_add (p 0)).const_mul Real.pi).congr_deriv
        (by ring)
    have hc_d : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * (p 0 + (p 1 + t))))
        (-Real.sin (Real.pi * (p 0 + p 1)) * Real.pi) 0 :=
      ha.cos.congr_deriv (by simp only [add_zero])
    have hs_d : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * (p 0 + (p 1 + t))))
        (Real.cos (Real.pi * (p 0 + p 1)) * Real.pi) 0 :=
      ha.sin.congr_deriv (by simp only [add_zero])
    have hterm1 := (hey_d.div_const δ).neg.mul hc_d
    have hterm2 := (hby_d.const_mul Real.pi).mul hs_d
    have hF : (fun t : ℝ ↦ (1 - Real.exp (-(1 - p 0) / δ)) *
          (-(Real.exp (-(1 - (p 1 + t)) / δ) / δ) * Real.cos (Real.pi * (p 0 + (p 1 + t))) -
            Real.pi * (1 - Real.exp (-(1 - (p 1 + t)) / δ)) *
              Real.sin (Real.pi * (p 0 + (p 1 + t))))) =
        fun t : ℝ ↦ (1 - Real.exp (-(1 - p 0) / δ)) *
          (((-fun t ↦ Real.exp (-(1 - (p 1 + t)) / δ) / δ) *
              (fun t ↦ Real.cos (Real.pi * (p 0 + (p 1 + t)))) -
            (fun t ↦ Real.pi * (1 - Real.exp (-(1 - (p 1 + t)) / δ))) *
              (fun t ↦ Real.sin (Real.pi * (p 0 + (p 1 + t))))) t) := by
      ext t
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
    rw [hF]
    exact ((hterm1.sub hterm2).const_mul (1 - Real.exp (-(1 - p 0) / δ))).congr_deriv
      (by simp only [Pi.neg_apply, add_zero]; field_simp [hδ]; ring)
  rw [boundaryLayerDiffOp_def,
    laplacian_fin2_eq ((contDiff_boundaryLayerExactSol δ).contDiffAt.of_le le_top),
    hdxx, hdyy, hdx p, hdy p]
  simp only [boundaryLayerRhs, ex, ey, ax, by_, c, s, gx, gy]
  field_simp [hδ]
  ring

/-- `boundaryLayerExactSol δ` solves `boundaryLayerBvp δ` for every `δ ≠ 0` (including
`δ = 0.1` and `δ = 0.01`). -/
theorem boundaryLayerExactSol_isSolution {δ : ℝ} (hδ : δ ≠ 0) :
    (boundaryLayerBvp δ).IsSolution (boundaryLayerExactSol δ) :=
  ⟨fun p _ ↦ boundaryLayerDiffOp_exactSol hδ p, fun _ _ ↦ rfl⟩

end BoundaryLayer

/-! ### 6. Section 4.4 Anisotropic Diffusion Problem (`collection_2D_problems_2.tex`) -/

section AnisotropicDiffusion

/-- Anisotropic diffusion differential operator (`collection_2D_problems_2.tex`): `D_r[u] =
∂²u/∂x² + (1 / r) ∂²u/∂y²`. -/
noncomputable def anisotropicDiffOp (r : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) p +
    (1 / r) * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 u) p

/-- Definitional unfolding of `anisotropicDiffOp`. -/
theorem anisotropicDiffOp_def (r : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDiffOp r u p =
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) p +
        (1 / r) * Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 u) p :=
  rfl

/-- `anisotropicDiffOp r` is `ℝ`-linear on `contDiffSubmodule 2 2`. -/
theorem isLinearDiffOpOn_anisotropicDiffOp (r : ℝ) :
    IsLinearDiffOpOn (contDiffSubmodule 2 2) (anisotropicDiffOp r) := by
  have h0 : IsLinearDiffOpOn (contDiffSubmodule 2 2)
      (fun u x ↦ Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 u) x) := by
    refine ⟨fun u hu v hv x ↦ ?_, fun c u hu x ↦ ?_⟩
    · have hu' : ContDiff ℝ 2 u := mem_contDiffSubmodule_iff.mp hu
      have hv' : ContDiff ℝ 2 v := mem_contDiffSubmodule_iff.mp hv
      have hu1 : ContDiff ℝ 1 (Curvilinear.partialDeriv 0 u) := by
        have hfun : Curvilinear.partialDeriv 0 u =
            fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1) :=
          funext (Curvilinear.partialDeriv_eq_fderiv 0 u)
        rw [hfun]
        exact (hu'.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have hv1 : ContDiff ℝ 1 (Curvilinear.partialDeriv 0 v) := by
        have hfun : Curvilinear.partialDeriv 0 v =
            fun y ↦ fderiv ℝ v y (EuclideanSpace.single 0 1) :=
          funext (Curvilinear.partialDeriv_eq_fderiv 0 v)
        rw [hfun]
        exact (hv'.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have hadd : Curvilinear.partialDeriv 0 (u + v) =
          Curvilinear.partialDeriv 0 u + Curvilinear.partialDeriv 0 v := by
        ext y
        exact (isLinearDiffOpOn_partialDeriv 0 (by norm_num)).map_add hu hv y
      dsimp only
      rw [hadd]
      exact (isLinearDiffOpOn_partialDeriv 0 (by norm_num)).map_add
        (mem_contDiffSubmodule_iff.mpr hu1) (mem_contDiffSubmodule_iff.mpr hv1) x
    · have hu' : ContDiff ℝ 2 u := mem_contDiffSubmodule_iff.mp hu
      have hu1 : ContDiff ℝ 1 (Curvilinear.partialDeriv 0 u) := by
        have hfun : Curvilinear.partialDeriv 0 u =
            fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1) :=
          funext (Curvilinear.partialDeriv_eq_fderiv 0 u)
        rw [hfun]
        exact (hu'.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have hsmul : Curvilinear.partialDeriv 0 (c • u) = c • Curvilinear.partialDeriv 0 u := by
        ext y
        exact (isLinearDiffOpOn_partialDeriv 0 (by norm_num)).map_smul c hu y
      dsimp only
      rw [hsmul]
      exact (isLinearDiffOpOn_partialDeriv 0 (by norm_num)).map_smul c
        (mem_contDiffSubmodule_iff.mpr hu1) x
  have h1 : IsLinearDiffOpOn (contDiffSubmodule 2 2)
      (fun u x ↦ Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 u) x) := by
    refine ⟨fun u hu v hv x ↦ ?_, fun c u hu x ↦ ?_⟩
    · have hu' : ContDiff ℝ 2 u := mem_contDiffSubmodule_iff.mp hu
      have hv' : ContDiff ℝ 2 v := mem_contDiffSubmodule_iff.mp hv
      have hu1 : ContDiff ℝ 1 (Curvilinear.partialDeriv 1 u) := by
        have hfun : Curvilinear.partialDeriv 1 u =
            fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1) :=
          funext (Curvilinear.partialDeriv_eq_fderiv 1 u)
        rw [hfun]
        exact (hu'.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have hv1 : ContDiff ℝ 1 (Curvilinear.partialDeriv 1 v) := by
        have hfun : Curvilinear.partialDeriv 1 v =
            fun y ↦ fderiv ℝ v y (EuclideanSpace.single 1 1) :=
          funext (Curvilinear.partialDeriv_eq_fderiv 1 v)
        rw [hfun]
        exact (hv'.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have hadd : Curvilinear.partialDeriv 1 (u + v) =
          Curvilinear.partialDeriv 1 u + Curvilinear.partialDeriv 1 v := by
        ext y
        exact (isLinearDiffOpOn_partialDeriv 1 (by norm_num)).map_add hu hv y
      dsimp only
      rw [hadd]
      exact (isLinearDiffOpOn_partialDeriv 1 (by norm_num)).map_add
        (mem_contDiffSubmodule_iff.mpr hu1) (mem_contDiffSubmodule_iff.mpr hv1) x
    · have hu' : ContDiff ℝ 2 u := mem_contDiffSubmodule_iff.mp hu
      have hu1 : ContDiff ℝ 1 (Curvilinear.partialDeriv 1 u) := by
        have hfun : Curvilinear.partialDeriv 1 u =
            fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1) :=
          funext (Curvilinear.partialDeriv_eq_fderiv 1 u)
        rw [hfun]
        exact (hu'.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have hsmul : Curvilinear.partialDeriv 1 (c • u) = c • Curvilinear.partialDeriv 1 u := by
        ext y
        exact (isLinearDiffOpOn_partialDeriv 1 (by norm_num)).map_smul c hu y
      dsimp only
      rw [hsmul]
      exact (isLinearDiffOpOn_partialDeriv 1 (by norm_num)).map_smul c
        (mem_contDiffSubmodule_iff.mpr hu1) x
  exact h0.add (h1.smul (1 / r))

/-- Exact anisotropic Gaussian solution (`collection_2D_problems_2.tex`, line 32):
`u_{τ, r}(x, y) = exp(-(x² + τ r y²)) / (4 π √τ)`. -/
noncomputable def anisotropicExactSol (τ r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(p 0 ^ 2 + τ * r * p 1 ^ 2)) / (4 * Real.pi * Real.sqrt τ)

/-- Exact forcing `f_{τ, r}(x, y) = D_r[u_{τ, r}](x, y)`:
`f_{τ, r}(x, y) = (4 x² + 4 τ² r y² - 2 - 2 τ) exp(-(x² + τ r y²)) / (4 π √τ)`. -/
noncomputable def anisotropicRhs (τ r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * p 0 ^ 2 + 4 * τ ^ 2 * r * p 1 ^ 2 - 2 - 2 * τ) *
    (Real.exp (-(p 0 ^ 2 + τ * r * p 1 ^ 2)) / (4 * Real.pi * Real.sqrt τ))

/-- Section 4.4 anisotropic diffusion BVP on `(-1, 1)²` (`collection_2D_problems_2.tex`, testing
`τ = 10⁻³` and `r = 10⁴, 10⁵`). -/
noncomputable def anisotropicBvp (τ r : ℝ) : PdeBvp 2 where
  domain := {p | -1 < p 0 ∧ p 0 < 1 ∧ -1 < p 1 ∧ p 1 < 1}
  boundary := rectBoundary (-1) 1 (-1) 1
  diffOp := anisotropicDiffOp r
  rhs := anisotropicRhs τ r
  bcOp := fun u x ↦ u x
  bcData := anisotropicExactSol τ r

/-- `anisotropicExactSol τ r` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_anisotropicExactSol (τ r : ℝ) :
    ContDiff ℝ ⊤ (anisotropicExactSol τ r) :=
  ((coord0Fin2.contDiff.pow 2).add
    (contDiff_const.mul (coord1Fin2.contDiff.pow 2))).neg.exp.div_const _

/-- Pointwise PDE identity `anisotropicDiffOp r (anisotropicExactSol τ r) p = anisotropicRhs τ r p`
for every `τ : ℝ` and `r ≠ 0`. -/
theorem anisotropicDiffOp_exactSol (τ : ℝ) {r : ℝ} (hr : r ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    anisotropicDiffOp r (anisotropicExactSol τ r) p = anisotropicRhs τ r p := by
  let cNorm : ℝ := 4 * Real.pi * Real.sqrt τ
  let gx : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    (-2 * q 0) * Real.exp (-(q 0 ^ 2 + τ * r * q 1 ^ 2)) / cNorm
  let gy : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
    (-2 * τ * r * q 1) * Real.exp (-(q 0 ^ 2 + τ * r * q 1 ^ 2)) / cNorm
  have hgx_cd : ContDiff ℝ ⊤ gx :=
    ((contDiff_const.mul coord0Fin2.contDiff).mul
      (((coord0Fin2.contDiff.pow 2).add
        (contDiff_const.mul (coord1Fin2.contDiff.pow 2))).neg.exp)).div_const cNorm
  have hgy_cd : ContDiff ℝ ⊤ gy :=
    ((contDiff_const.mul coord1Fin2.contDiff).mul
      (((coord0Fin2.contDiff.pow 2).add
        (contDiff_const.mul (coord1Fin2.contDiff.pow 2))).neg.exp)).div_const cNorm
  have hdx : ∀ q, Curvilinear.partialDeriv 0 (anisotropicExactSol τ r) q = gx q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top (contDiff_anisotropicExactSol τ r) q) ?_
    simp only [anisotropicExactSol, shift_fin2_0_0, shift_fin2_0_1]
    have hq0 : HasDerivAt (fun t : ℝ ↦ q 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    refine ((((hq0.fun_pow 2).add_const (τ * r * q 1 ^ 2)).neg.exp).div_const cNorm).congr_deriv
      ?_
    simp only [gx, cNorm, Pi.neg_apply, add_zero]
    ring_nf
  have hdy : ∀ q, Curvilinear.partialDeriv 1 (anisotropicExactSol τ r) q = gy q := fun q ↦ by
    refine partialDeriv_eq_of_hasDerivAt (diff_of_top (contDiff_anisotropicExactSol τ r) q) ?_
    simp only [anisotropicExactSol, shift_fin2_1_0, shift_fin2_1_1]
    have hq1 : HasDerivAt (fun t : ℝ ↦ q 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (q 1)
    refine ((((((hq1.fun_pow 2).const_mul (τ * r)).const_add
      (q 0 ^ 2)).neg).exp).div_const cNorm).congr_deriv ?_
    simp only [gy, cNorm, Pi.neg_apply, add_zero]
    ring_nf
  have hdxx :
      Curvilinear.partialDeriv 0 (Curvilinear.partialDeriv 0 (anisotropicExactSol τ r)) p =
        (4 * p 0 ^ 2 - 2) * (Real.exp (-(p 0 ^ 2 + τ * r * p 1 ^ 2)) / cNorm) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdx (diff_of_top hgx_cd p) ?_
    simp only [gx, shift_fin2_0_0, shift_fin2_0_1]
    have hp0 : HasDerivAt (fun t : ℝ ↦ p 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have hexp := ((hp0.fun_pow 2).add_const (τ * r * p 1 ^ 2)).neg.exp
    refine (((hp0.const_mul (-2)).mul hexp).div_const cNorm).congr_deriv ?_
    simp only [Pi.neg_apply, add_zero]
    ring_nf
  have hdyy :
      Curvilinear.partialDeriv 1 (Curvilinear.partialDeriv 1 (anisotropicExactSol τ r)) p =
        (4 * τ ^ 2 * r ^ 2 * p 1 ^ 2 - 2 * τ * r) *
          (Real.exp (-(p 0 ^ 2 + τ * r * p 1 ^ 2)) / cNorm) := by
    refine secondPartialDeriv_eq_of_hasDerivAt hdy (diff_of_top hgy_cd p) ?_
    simp only [gy, shift_fin2_1_0, shift_fin2_1_1]
    have hp1 : HasDerivAt (fun t : ℝ ↦ p 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have hexp := (((hp1.fun_pow 2).const_mul (τ * r)).const_add (p 0 ^ 2)).neg.exp
    refine (((hp1.const_mul (-2 * τ * r)).mul hexp).div_const cNorm).congr_deriv ?_
    simp only [Pi.neg_apply, add_zero]
    ring_nf
  rw [anisotropicDiffOp_def, hdxx, hdyy]
  simp only [anisotropicRhs, cNorm]
  field_simp [hr]
  ring

/-- `anisotropicExactSol τ r` solves `anisotropicBvp τ r` for every `τ : ℝ` and `r ≠ 0` (including
`τ = 10⁻³` and `r = 10⁴, 10⁵`). -/
theorem anisotropicExactSol_isSolution (τ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (anisotropicBvp τ r).IsSolution (anisotropicExactSol τ r) :=
  ⟨fun p _ ↦ anisotropicDiffOp_exactSol τ hr p, fun _ _ ↦ rfl⟩

end AnisotropicDiffusion

end Papers.arxiv_2503_19185
