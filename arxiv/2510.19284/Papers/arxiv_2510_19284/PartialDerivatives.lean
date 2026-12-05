module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Ring

/-!
# Coordinate Partial Derivatives and Chain Rules on ℝ²

Foundational coordinate partial-derivative calculus on `Plane2` (`EuclideanSpace ℝ (Fin 2)`)
shared across the formalization of Yoshiki Jikumaru, *On the governing equations of membrane O
surfaces* (`arXiv:2510.19284v1`):

1. **Ambient Euclidean spaces & coordinate partials**:
   `Plane2`, `Space3`, first-order partials `partialX`, `partialY`, second-order partials
   `partialXX`, `partialXY`, `partialYX`, `partialYY`, definitional lemmas, and Schwarz
   mixed-partial symmetry `partialXY_eq_partialYX` at `C²` points.
2. **Linearity, product rules, and line derivatives**:
   `partial{X,Y}_{add,const_smul,mul,smul}`, `hasDerivAt_line{X,Y}`,
   `partial{X,Y}_{neg,sub,const_mul,sq,div}`, and `differentiableAt_fun_div`.
3. **Transcendental chain rules**:
   `partial{X,Y}_{exp,sinh,cosh,sin,cos,log,arctan}`.

## Main declarations

- `Papers.arxiv_2510_19284.Plane2`, `Papers.arxiv_2510_19284.Space3`.
- `Papers.arxiv_2510_19284.partialX`, `Papers.arxiv_2510_19284.partialY`,
  `Papers.arxiv_2510_19284.partialXX`, `Papers.arxiv_2510_19284.partialXY`,
  `Papers.arxiv_2510_19284.partialYX`, `Papers.arxiv_2510_19284.partialYY`,
  `Papers.arxiv_2510_19284.partialXY_eq_partialYX`.
- `Papers.arxiv_2510_19284.hasDerivAt_lineX`, `Papers.arxiv_2510_19284.hasDerivAt_lineY`,
  `Papers.arxiv_2510_19284.differentiableAt_fun_div`.

## Source correspondence

- `main.tex` (`\label{sec:Preliminaries}`, `arXiv:2510.19284v1`):
  coordinate partial-derivative notation `f_x`, `f_y`, `f_{xx}`, `f_{xy}`, `f_{yy}` and
  standard multivariable chain rules used throughout Sections 2–6.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_19284

/-- Ambient Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-- Ambient Euclidean 3-space `ℝ³` (`EuclideanSpace ℝ (Fin 3)`). -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-! ### Coordinate partial derivatives and mixed-partial symmetry -/

section PartialDerivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First partial derivative `∂f/∂x(p)` along the first coordinate of `Plane2`. -/
def partialX (f : Plane2 → F) (p : Plane2) : F :=
  fderiv ℝ f p (EuclideanSpace.single 0 1)

/-- First partial derivative `∂f/∂y(p)` along the second coordinate of `Plane2`. -/
def partialY (f : Plane2 → F) (p : Plane2) : F :=
  fderiv ℝ f p (EuclideanSpace.single 1 1)

/-- Second pure partial derivative `∂²f/∂x²(p)`. -/
def partialXX (f : Plane2 → F) (p : Plane2) : F :=
  partialX (partialX f) p

/-- Mixed partial derivative `∂/∂y (∂f/∂x)(p)`. -/
def partialXY (f : Plane2 → F) (p : Plane2) : F :=
  partialY (partialX f) p

/-- Mixed partial derivative `∂/∂x (∂f/∂y)(p)`. -/
def partialYX (f : Plane2 → F) (p : Plane2) : F :=
  partialX (partialY f) p

/-- Second pure partial derivative `∂²f/∂y²(p)`. -/
def partialYY (f : Plane2 → F) (p : Plane2) : F :=
  partialY (partialY f) p

theorem partialX_def (f : Plane2 → F) (p : Plane2) :
    partialX f p = fderiv ℝ f p (EuclideanSpace.single 0 1) := by rfl

theorem partialY_def (f : Plane2 → F) (p : Plane2) :
    partialY f p = fderiv ℝ f p (EuclideanSpace.single 1 1) := by rfl

theorem partialXX_def (f : Plane2 → F) (p : Plane2) :
    partialXX f p = partialX (partialX f) p := by rfl

theorem partialXY_def (f : Plane2 → F) (p : Plane2) :
    partialXY f p = partialY (partialX f) p := by rfl

theorem partialYX_def (f : Plane2 → F) (p : Plane2) :
    partialYX f p = partialX (partialY f) p := by rfl

theorem partialYY_def (f : Plane2 → F) (p : Plane2) :
    partialYY f p = partialY (partialY f) p := by rfl

/-- Evaluation of `partialX` on a pointwise sum of differentiable functions. -/
theorem partialX_add {f g : Plane2 → F} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (fun q ↦ f q + g q) p = partialX f p + partialX g p := by
  change (fderiv ℝ (f + g) p) (EuclideanSpace.single 0 1) = partialX f p + partialX g p
  rw [fderiv_add hf hg]; rfl

/-- Evaluation of `partialY` on a pointwise sum of differentiable functions. -/
theorem partialY_add {f g : Plane2 → F} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (fun q ↦ f q + g q) p = partialY f p + partialY g p := by
  change (fderiv ℝ (f + g) p) (EuclideanSpace.single 1 1) = partialY f p + partialY g p
  rw [fderiv_add hf hg]; rfl

/-- Evaluation of `partialX` on a scalar-multiplied differentiable function. -/
theorem partialX_const_smul (c : ℝ) {f : Plane2 → F} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) :
    partialX (fun q ↦ c • f q) p = c • partialX f p := by
  change (fderiv ℝ (c • f) p) (EuclideanSpace.single 0 1) = c • partialX f p
  rw [fderiv_const_smul hf]; rfl

/-- Evaluation of `partialY` on a scalar-multiplied differentiable function. -/
theorem partialY_const_smul (c : ℝ) {f : Plane2 → F} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) :
    partialY (fun q ↦ c • f q) p = c • partialY f p := by
  change (fderiv ℝ (c • f) p) (EuclideanSpace.single 1 1) = c • partialY f p
  rw [fderiv_const_smul hf]; rfl

/-- Product rule for `partialX` on real-valued functions. -/
theorem partialX_mul {f g : Plane2 → ℝ} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (fun q ↦ f q * g q) p = partialX f p * g p + f p * partialX g p := by
  change (fderiv ℝ (f * g) p) (EuclideanSpace.single 0 1) =
    partialX f p * g p + f p * partialX g p
  rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, partialX_def]
  ring

/-- Product rule for `partialY` on real-valued functions. -/
theorem partialY_mul {f g : Plane2 → ℝ} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (fun q ↦ f q * g q) p = partialY f p * g p + f p * partialY g p := by
  change (fderiv ℝ (f * g) p) (EuclideanSpace.single 1 1) =
    partialY f p * g p + f p * partialY g p
  rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, partialY_def]
  ring

/-- Scalar-vector product rule for `partialX`. -/
theorem partialX_smul {φ : Plane2 → ℝ} {f : Plane2 → F} {p : Plane2}
    (hφ : DifferentiableAt ℝ φ p) (hf : DifferentiableAt ℝ f p) :
    partialX (fun q ↦ φ q • f q) p = partialX φ p • f p + φ p • partialX f p := by
  change (fderiv ℝ (φ • f) p) (EuclideanSpace.single 0 1) =
    partialX φ p • f p + φ p • partialX f p
  rw [fderiv_smul hφ hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, partialX_def]
  abel

/-- Scalar-vector product rule for `partialY`. -/
theorem partialY_smul {φ : Plane2 → ℝ} {f : Plane2 → F} {p : Plane2}
    (hφ : DifferentiableAt ℝ φ p) (hf : DifferentiableAt ℝ f p) :
    partialY (fun q ↦ φ q • f q) p = partialY φ p • f p + φ p • partialY f p := by
  change (fderiv ℝ (φ • f) p) (EuclideanSpace.single 1 1) =
    partialY φ p • f p + φ p • partialY f p
  rw [fderiv_smul hφ hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, partialY_def]
  abel

/-- Derivative of `t ↦ f (p + t • e_0)` at `0` equals `partialX f p`. -/
theorem hasDerivAt_lineX {f : Plane2 → F} {p : Plane2} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ ↦ f (p + t • EuclideanSpace.single 0 1)) (partialX f p) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single (0 : Fin 2) 1)
      (EuclideanSpace.single 0 1) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) 1)).const_add p
  have hc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  simpa only [Function.comp_def, partialX_def] using hc

/-- Derivative of `t ↦ f (p + t • e_1)` at `0` equals `partialY f p`. -/
theorem hasDerivAt_lineY {f : Plane2 → F} {p : Plane2} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ ↦ f (p + t • EuclideanSpace.single 1 1)) (partialY f p) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single (1 : Fin 2) 1)
      (EuclideanSpace.single 1 1) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) 1)).const_add p
  have hc := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  simpa only [Function.comp_def, partialY_def] using hc

/-- **Schwarz mixed-partial symmetry.** At a `C²` point `p`, `partialXY f p = partialYX f p`. -/
theorem partialXY_eq_partialYX {f : Plane2 → F} {p : Plane2} (hf : ContDiffAt ℝ 2 f p) :
    partialXY f p = partialYX f p := by
  have h1 : HasFDerivAt (partialX f)
      ((fderiv ℝ (fderiv ℝ f) p).flip (EuclideanSpace.single 0 1)) p :=
    hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 0 1)
  have h0 : HasFDerivAt (partialY f)
      ((fderiv ℝ (fderiv ℝ f) p).flip (EuclideanSpace.single 1 1)) p :=
    hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)
  rw [partialXY_def, partialY_def, h1.fderiv, partialYX_def, partialX_def, h0.fderiv]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

end PartialDerivatives

/-! ### Arithmetic rules for real-valued partial derivatives -/

section PartialHelpers

theorem partialX_neg {f : Plane2 → ℝ} {p : Plane2} :
    partialX (fun z ↦ -f z) p = -partialX f p := by
  change partialX (-f) p = -partialX f p
  rw [partialX_def, fderiv_neg]; rfl

theorem partialY_neg {f : Plane2 → ℝ} {p : Plane2} :
    partialY (fun z ↦ -f z) p = -partialY f p := by
  change partialY (-f) p = -partialY f p
  rw [partialY_def, fderiv_neg]; rfl

theorem partialX_sub {f g : Plane2 → ℝ} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (fun z ↦ f z - g z) p = partialX f p - partialX g p := by
  change (fderiv ℝ (f - g) p) (EuclideanSpace.single 0 1) = partialX f p - partialX g p
  rw [fderiv_sub hf hg]; rfl

theorem partialY_sub {f g : Plane2 → ℝ} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (fun z ↦ f z - g z) p = partialY f p - partialY g p := by
  change (fderiv ℝ (f - g) p) (EuclideanSpace.single 1 1) = partialY f p - partialY g p
  rw [fderiv_sub hf hg]; rfl

theorem partialX_const_mul (c : ℝ) {f : Plane2 → ℝ} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) :
    partialX (fun z ↦ c * f z) p = c * partialX f p := by
  simpa only [smul_eq_mul] using partialX_const_smul c hf

theorem partialY_const_mul (c : ℝ) {f : Plane2 → ℝ} {p : Plane2}
    (hf : DifferentiableAt ℝ f p) :
    partialY (fun z ↦ c * f z) p = c * partialY f p := by
  simpa only [smul_eq_mul] using partialY_const_smul c hf

theorem partialX_sq {f : Plane2 → ℝ} {p : Plane2} (hf : DifferentiableAt ℝ f p) :
    partialX (fun z ↦ f z ^ 2) p = 2 * f p * partialX f p := by
  have h : (fun z ↦ f z ^ 2) = fun z ↦ f z * f z := by funext z; ring
  rw [h, partialX_mul hf hf]; ring

theorem partialY_sq {f : Plane2 → ℝ} {p : Plane2} (hf : DifferentiableAt ℝ f p) :
    partialY (fun z ↦ f z ^ 2) p = 2 * f p * partialY f p := by
  have h : (fun z ↦ f z ^ 2) = fun z ↦ f z * f z := by funext z; ring
  rw [h, partialY_mul hf hf]; ring

theorem differentiableAt_fun_div {f g : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) (hg0 : g pt ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ f z / g z) pt := by
  have h : (fun z ↦ f z / g z) = fun z ↦ f z * (g z)⁻¹ := by funext z; exact div_eq_mul_inv _ _
  rw [h]; exact hf.mul (hg.inv hg0)

theorem partialX_div {f g : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) (hg0 : g pt ≠ 0) :
    partialX (fun z ↦ f z / g z) pt =
      (partialX f pt * g pt - f pt * partialX g pt) / g pt ^ 2 := by
  have hc := (hasDerivAt_lineX hf).div (hasDerivAt_lineX hg) (by simpa using hg0)
  have h1 := (hasDerivAt_lineX (differentiableAt_fun_div hf hg hg0)).unique hc
  simpa using h1

theorem partialY_div {f g : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hg : DifferentiableAt ℝ g pt) (hg0 : g pt ≠ 0) :
    partialY (fun z ↦ f z / g z) pt =
      (partialY f pt * g pt - f pt * partialY g pt) / g pt ^ 2 := by
  have hc := (hasDerivAt_lineY hf).div (hasDerivAt_lineY hg) (by simpa using hg0)
  have h1 := (hasDerivAt_lineY (differentiableAt_fun_div hf hg hg0)).unique hc
  simpa using h1

end PartialHelpers

/-! ### Transcendental chain rules (`exp`, `sinh`, `cosh`, `sin`, `cos`, `log`, `arctan`) -/

section TranscendentalChainRules

/-- Chain rule for `partialX` of `z ↦ Real.exp (f z)`. -/
theorem partialX_exp {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialX (fun z ↦ Real.exp (f z)) pt = Real.exp (f pt) * partialX f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_exp (f pt)) (hasDerivAt_lineX hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.exp (f z)) pt :=
    Real.differentiable_exp.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineX hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialY` of `z ↦ Real.exp (f z)`. -/
theorem partialY_exp {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialY (fun z ↦ Real.exp (f z)) pt = Real.exp (f pt) * partialY f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_exp (f pt)) (hasDerivAt_lineY hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.exp (f z)) pt :=
    Real.differentiable_exp.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineY hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialX` of `z ↦ Real.sinh (f z)`. -/
theorem partialX_sinh {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialX (fun z ↦ Real.sinh (f z)) pt = Real.cosh (f pt) * partialX f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_sinh (f pt)) (hasDerivAt_lineX hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.sinh (f z)) pt :=
    Real.differentiable_sinh.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineX hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialY` of `z ↦ Real.sinh (f z)`. -/
theorem partialY_sinh {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialY (fun z ↦ Real.sinh (f z)) pt = Real.cosh (f pt) * partialY f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_sinh (f pt)) (hasDerivAt_lineY hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.sinh (f z)) pt :=
    Real.differentiable_sinh.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineY hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialX` of `z ↦ Real.cosh (f z)`. -/
theorem partialX_cosh {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialX (fun z ↦ Real.cosh (f z)) pt = Real.sinh (f pt) * partialX f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_cosh (f pt)) (hasDerivAt_lineX hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.cosh (f z)) pt :=
    Real.differentiable_cosh.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineX hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialY` of `z ↦ Real.cosh (f z)`. -/
theorem partialY_cosh {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialY (fun z ↦ Real.cosh (f z)) pt = Real.sinh (f pt) * partialY f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_cosh (f pt)) (hasDerivAt_lineY hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.cosh (f z)) pt :=
    Real.differentiable_cosh.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineY hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialX` of `z ↦ Real.sin (f z)`. -/
theorem partialX_sin {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialX (fun z ↦ Real.sin (f z)) pt = Real.cos (f pt) * partialX f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_sin (f pt)) (hasDerivAt_lineX hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.sin (f z)) pt :=
    Real.differentiable_sin.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineX hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialY` of `z ↦ Real.sin (f z)`. -/
theorem partialY_sin {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialY (fun z ↦ Real.sin (f z)) pt = Real.cos (f pt) * partialY f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_sin (f pt)) (hasDerivAt_lineY hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.sin (f z)) pt :=
    Real.differentiable_sin.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineY hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialX` of `z ↦ Real.cos (f z)`. -/
theorem partialX_cos {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialX (fun z ↦ Real.cos (f z)) pt = -Real.sin (f pt) * partialX f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_cos (f pt)) (hasDerivAt_lineX hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.cos (f z)) pt :=
    Real.differentiable_cos.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineX hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialY` of `z ↦ Real.cos (f z)`. -/
theorem partialY_cos {f : Plane2 → ℝ} {pt : Plane2} (hf : DifferentiableAt ℝ f pt) :
    partialY (fun z ↦ Real.cos (f z)) pt = -Real.sin (f pt) * partialY f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_cos (f pt)) (hasDerivAt_lineY hf)
  have hd : DifferentiableAt ℝ (fun z ↦ Real.cos (f z)) pt :=
    Real.differentiable_cos.differentiableAt.comp pt hf
  have h1 := (hasDerivAt_lineY hd).unique hc
  simpa [Function.comp_def] using h1

/-- Chain rule for `partialX` of `z ↦ Real.log (f z)`. -/
theorem partialX_log {f : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hf0 : f pt ≠ 0) :
    partialX (fun z ↦ Real.log (f z)) pt = partialX f pt / f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_log hf0) (hasDerivAt_lineX hf)
  have h1 := (hasDerivAt_lineX ((Real.differentiableAt_log hf0).comp pt hf)).unique hc
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h1

/-- Chain rule for `partialY` of `z ↦ Real.log (f z)`. -/
theorem partialY_log {f : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (hf0 : f pt ≠ 0) :
    partialY (fun z ↦ Real.log (f z)) pt = partialY f pt / f pt := by
  have hc := HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_log hf0) (hasDerivAt_lineY hf)
  have h1 := (hasDerivAt_lineY ((Real.differentiableAt_log hf0).comp pt hf)).unique hc
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h1

/-- Chain rule for `partialX` of `z ↦ Real.arctan (f z)`. -/
theorem partialX_arctan {f : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) :
    partialX (fun z ↦ Real.arctan (f z)) pt = partialX f pt / (1 + f pt ^ 2) := by
  have hc :=
    HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_arctan (f pt)) (hasDerivAt_lineX hf)
  have h1 := (hasDerivAt_lineX (Real.differentiable_arctan.differentiableAt.comp pt hf)).unique hc
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h1

/-- Chain rule for `partialY` of `z ↦ Real.arctan (f z)`. -/
theorem partialY_arctan {f : Plane2 → ℝ} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) :
    partialY (fun z ↦ Real.arctan (f z)) pt = partialY f pt / (1 + f pt ^ 2) := by
  have hc :=
    HasDerivAt.comp 0 (by simpa using Real.hasDerivAt_arctan (f pt)) (hasDerivAt_lineY hf)
  have h1 := (hasDerivAt_lineY (Real.differentiable_arctan.differentiableAt.comp pt hf)).unique hc
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h1

end TranscendentalChainRules

end Papers.arxiv_2510_19284

end
