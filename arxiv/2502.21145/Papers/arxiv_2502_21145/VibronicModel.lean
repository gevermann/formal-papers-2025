module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Nieto, S. Zarrinkamar, "Hidden
   $sl(2)-$Symmetry of the Generalized Landau-Zener Vibronic Model", arXiv:2502.21145 (v1),
   https://arxiv.org/abs/2502.21145, DOI: https://doi.org/10.1016/j.aop.2025.170126. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.QuasiExactSolvability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Landau–Zener Vibronic Model and Fourth-Order Decoupling

Formalization of Section 2 of L. M. Nieto and S. Zarrinkamar, *"Hidden $sl(2)-$Symmetry of the
Generalized Landau-Zener Vibronic Model"* (`arXiv:2502.21145v1`, lines 161–246):

1. **Regularity & transforms**: `IsTwiceDiff`, `IsFourTimesDiff`, `iteratedDeriv_poly_eval`,
   `isFourTimesDiff_poly_eval`, `shiftTransform`, `scaleTransform`, `gaussianGauge`.
2. **Dimensionless shorthands**: `dimlessF` (`dimlessF_eq_mul_inv_sqrt`,
   `dimlessF_eq_mul_sqrt_div`), `dimlessE₁` (`dimlessE₁_def`, `dimlessE₁_add_half`), `dimlessE₂`
   (`dimlessE₂_def`, `dimlessE₂_add_half`), and `dimlessV`.
3. **Coupled systems**: `IsVibronicSol`, `IsShiftedVibronicSol`, `IsDimlessVibronicSol`, and
   `IsGaussianVibronicSol`.
4. **Decoupled quartic operator**: `isFourTimesDiff_of_isGaussianVibronicSol`,
   `isGaussianVibronicSol_iff_vibronicQuarticOp`, `isVibronicSol_iff_vibronicQuarticOp`,
   `vibronicQuarticPolyOp_eq_comp`, `eval_vibronicQuarticPolyOp`.

Results are proved under standard Lean axioms.

## Formalization Notes

* `main.tex` line 222 prints `(+F z + E₁) y₁` instead of `(-F z + E₁) y₁`
  (`IsPaperLine222VibronicSol`, `exists_isDimlessVibronicSol_not_isPaperLine222`).
* `main.tex` lines 229–231 (`\label{before trans}`, `paperBeforeTransOp`) propagate that sign
  error and omit `-F y₁'` and `+F z y₁` (`exists_isVibronicSol_paperBeforeTransOp_ne_zero`).
-/

public noncomputable section

namespace Papers.arxiv_2502_21145

open Polynomial

/-! ### 1. Regularity predicates and coordinate/gauge transformations -/

/-- `f : ℝ → ℝ` is twice differentiable if `f` and `deriv f` are differentiable. -/
def IsTwiceDiff (f : ℝ → ℝ) : Prop := Differentiable ℝ f ∧ Differentiable ℝ (deriv f)

/-- Definitional unfolding of `IsTwiceDiff`. -/
theorem isTwiceDiff_def (f : ℝ → ℝ) :
    IsTwiceDiff f = (Differentiable ℝ f ∧ Differentiable ℝ (deriv f)) := by rfl

/-- Characterization of `IsTwiceDiff`. -/
@[simp, grind =]
theorem isTwiceDiff_iff (f : ℝ → ℝ) :
    IsTwiceDiff f ↔ Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by rw [isTwiceDiff_def]

/-- Differentiability of `f` from `IsTwiceDiff f`. -/
theorem IsTwiceDiff.differentiable {f : ℝ → ℝ} (hf : IsTwiceDiff f) : Differentiable ℝ f :=
  (isTwiceDiff_iff f).mp hf |>.1

/-- Differentiability of `deriv f` from `IsTwiceDiff f`. -/
theorem IsTwiceDiff.differentiable_deriv {f : ℝ → ℝ} (hf : IsTwiceDiff f) :
    Differentiable ℝ (deriv f) := (isTwiceDiff_iff f).mp hf |>.2

/-- `f : ℝ → ℝ` is four times differentiable if `iteratedDeriv k f` is differentiable (`k<4`). -/
def IsFourTimesDiff (f : ℝ → ℝ) : Prop := ∀ k < 4, Differentiable ℝ (iteratedDeriv k f)

/-- Definitional unfolding of `IsFourTimesDiff`. -/
theorem isFourTimesDiff_def (f : ℝ → ℝ) :
    IsFourTimesDiff f = (∀ k < 4, Differentiable ℝ (iteratedDeriv k f)) := by rfl

/-- Characterization of `IsFourTimesDiff`. -/
@[simp, grind =]
theorem isFourTimesDiff_iff (f : ℝ → ℝ) : IsFourTimesDiff f ↔
    ∀ k < 4, Differentiable ℝ (iteratedDeriv k f) := by rw [isFourTimesDiff_def]

/-- Differentiability of `iteratedDeriv k f` for `k < 4`. -/
theorem IsFourTimesDiff.differentiable_iteratedDeriv {f : ℝ → ℝ} (hf : IsFourTimesDiff f)
    {k : ℕ} (hk : k < 4) : Differentiable ℝ (iteratedDeriv k f) :=
  (isFourTimesDiff_iff f).mp hf k hk

/-- Four-times differentiability implies twice differentiability. -/
theorem IsFourTimesDiff.isTwiceDiff {f : ℝ → ℝ} (hf : IsFourTimesDiff f) : IsTwiceDiff f :=
  (isTwiceDiff_iff f).mpr
    ⟨by simpa [iteratedDeriv_zero] using hf.differentiable_iteratedDeriv (by decide : 0 < 4),
     by simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv (by decide : 1 < 4)⟩

/-- Iterated analytic derivative of `t ↦ p.eval t` agrees with formal differentiation. -/
theorem iteratedDeriv_poly_eval (k : ℕ) (p : ℝ[X]) (z : ℝ) :
    iteratedDeriv k (fun t ↦ p.eval t) z = (Polynomial.derivative^[k] p).eval z := by
  induction k generalizing p with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
      rw [iteratedDeriv_succ', Function.iterate_succ_apply, show deriv (fun t ↦ p.eval t) =
        fun t ↦ p.derivative.eval t from funext fun t ↦ (p.hasDerivAt t).deriv]
      exact ih p.derivative

/-- Every real polynomial evaluation function is four times differentiable. -/
theorem isFourTimesDiff_poly_eval (p : ℝ[X]) : IsFourTimesDiff (fun z ↦ p.eval z) := by
  rw [isFourTimesDiff_iff]; intro k _
  rw [show iteratedDeriv k (fun t ↦ p.eval t) = fun z ↦ (Polynomial.derivative^[k] p).eval z
    from funext (iteratedDeriv_poly_eval k p)]
  exact Polynomial.differentiable _

/-- Every real polynomial evaluation function is twice differentiable. -/
theorem isTwiceDiff_poly_eval (p : ℝ[X]) : IsTwiceDiff (fun z ↦ p.eval z) :=
  (isFourTimesDiff_poly_eval p).isTwiceDiff

/-- Spatial translation `(shiftTransform c ψ) X = ψ (X + c)`. -/
def shiftTransform (c : ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ := fun X ↦ ψ (X + c)

/-- Definitional unfolding of `shiftTransform`. -/
theorem shiftTransform_def (c : ℝ) (ψ : ℝ → ℝ) :
    shiftTransform c ψ = fun X ↦ ψ (X + c) := by rfl

/-- Pointwise evaluation of `shiftTransform`. -/
@[simp, grind =]
theorem shiftTransform_apply (c : ℝ) (ψ : ℝ → ℝ) (X : ℝ) :
    shiftTransform c ψ X = ψ (X + c) := by rfl

/-- Inverting `shiftTransform c` via `shiftTransform (-c)`. -/
@[simp]
theorem shiftTransform_neg_shiftTransform (c : ℝ) (ψ : ℝ → ℝ) :
    shiftTransform (-c) (shiftTransform c ψ) = ψ := by ext X; simp [add_assoc]

/-- Inverting `shiftTransform (-c)` via `shiftTransform c`. -/
@[simp]
theorem shiftTransform_shiftTransform_neg (c : ℝ) (ψ : ℝ → ℝ) :
    shiftTransform c (shiftTransform (-c) ψ) = ψ := by ext X; simp [add_assoc]

/-- First derivative of `shiftTransform c ψ`. -/
theorem deriv_shiftTransform (c : ℝ) (ψ : ℝ → ℝ) (X : ℝ) :
    deriv (shiftTransform c ψ) X = deriv ψ (X + c) := by
  rw [shiftTransform_def]; exact deriv_comp_add_const ψ c X

/-- Iterated derivative of `shiftTransform c ψ`. -/
theorem iteratedDeriv_shiftTransform (k : ℕ) (c : ℝ) (ψ : ℝ → ℝ) (X : ℝ) :
    iteratedDeriv k (shiftTransform c ψ) X = iteratedDeriv k ψ (X + c) := by
  rw [shiftTransform_def]; exact congrFun (iteratedDeriv_comp_add_const k ψ c) X

/-- `shiftTransform c` preserves `IsTwiceDiff`. -/
theorem isTwiceDiff_shiftTransform (c : ℝ) {ψ : ℝ → ℝ} (hψ : IsTwiceDiff ψ) :
    IsTwiceDiff (shiftTransform c ψ) := by
  rw [isTwiceDiff_iff, show deriv (shiftTransform c ψ) = fun X ↦ deriv ψ (X + c) from
    funext (deriv_shiftTransform c ψ)]
  exact ⟨hψ.differentiable.comp (differentiable_id.add_const c),
    hψ.differentiable_deriv.comp (differentiable_id.add_const c)⟩

/-- `shiftTransform c` preserves and reflects `IsTwiceDiff`. -/
theorem isTwiceDiff_shiftTransform_iff (c : ℝ) (ψ : ℝ → ℝ) :
    IsTwiceDiff (shiftTransform c ψ) ↔ IsTwiceDiff ψ :=
  ⟨fun h ↦ by simpa using isTwiceDiff_shiftTransform (-c) h, isTwiceDiff_shiftTransform c⟩

/-- Coordinate rescaling `(scaleTransform ℓ φ) z = φ (ℓ * z)`. -/
def scaleTransform (ℓ : ℝ) (φ : ℝ → ℝ) : ℝ → ℝ := fun z ↦ φ (ℓ * z)

/-- Definitional unfolding of `scaleTransform`. -/
theorem scaleTransform_def (ℓ : ℝ) (φ : ℝ → ℝ) :
    scaleTransform ℓ φ = fun z ↦ φ (ℓ * z) := by rfl

/-- Pointwise evaluation of `scaleTransform`. -/
@[simp, grind =]
theorem scaleTransform_apply (ℓ : ℝ) (φ : ℝ → ℝ) (z : ℝ) :
    scaleTransform ℓ φ z = φ (ℓ * z) := by rfl

/-- Inverting `scaleTransform ℓ` via `scaleTransform ℓ⁻¹` when `ℓ ≠ 0`. -/
theorem scaleTransform_inv_scaleTransform {ℓ : ℝ} (hℓ : ℓ ≠ 0) (φ : ℝ → ℝ) :
    scaleTransform ℓ⁻¹ (scaleTransform ℓ φ) = φ := by ext x; simp [mul_inv_cancel_left₀ hℓ]

/-- Inverting `scaleTransform ℓ⁻¹` via `scaleTransform ℓ` when `ℓ ≠ 0`. -/
theorem scaleTransform_scaleTransform_inv {ℓ : ℝ} (hℓ : ℓ ≠ 0) (φ : ℝ → ℝ) :
    scaleTransform ℓ (scaleTransform ℓ⁻¹ φ) = φ := by ext z; simp [inv_mul_cancel_left₀ hℓ]

private theorem hasDerivAt_scaleTransform (ℓ : ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (z : ℝ) :
    HasDerivAt (scaleTransform ℓ φ) (ℓ * deriv φ (ℓ * z)) z := by
  have hc := (hφ (ℓ * z)).hasDerivAt.comp z
    (by simpa [mul_one] using (hasDerivAt_id z).const_mul ℓ : HasDerivAt (fun t : ℝ ↦ ℓ * t) ℓ z)
  change HasDerivAt (scaleTransform ℓ φ) (deriv φ (ℓ * z) * ℓ) z at hc
  exact hc.congr_deriv (mul_comm _ _)

/-- First derivative of `scaleTransform ℓ φ` when `φ` is differentiable. -/
theorem deriv_scaleTransform (ℓ : ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (z : ℝ) :
    deriv (scaleTransform ℓ φ) z = ℓ * deriv φ (ℓ * z) :=
  (hasDerivAt_scaleTransform ℓ hφ z).deriv

/-- Second derivative of `scaleTransform ℓ φ` when `φ` is twice differentiable. -/
theorem iteratedDeriv_two_scaleTransform (ℓ : ℝ) {φ : ℝ → ℝ} (hφ : IsTwiceDiff φ) (z : ℝ) :
    iteratedDeriv 2 (scaleTransform ℓ φ) z = ℓ ^ 2 * iteratedDeriv 2 φ (ℓ * z) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (scaleTransform ℓ φ) =
    fun t ↦ ℓ * deriv φ (ℓ * t) from funext (deriv_scaleTransform ℓ hφ.differentiable)]
  have hmul : HasDerivAt (fun t : ℝ ↦ ℓ * t) ℓ z := by
    simpa [mul_one] using (hasDerivAt_id z).const_mul ℓ
  have hc := ((hφ.differentiable_deriv (ℓ * z)).hasDerivAt.comp z hmul).const_mul ℓ
  change HasDerivAt (fun t ↦ ℓ * deriv φ (ℓ * t)) (ℓ * (deriv (deriv φ) (ℓ * z) * ℓ)) z at hc
  rw [hc.deriv, iteratedDeriv_succ, iteratedDeriv_one]; ring

/-- `scaleTransform ℓ` preserves `IsTwiceDiff`. -/
theorem isTwiceDiff_scaleTransform (ℓ : ℝ) {φ : ℝ → ℝ} (hφ : IsTwiceDiff φ) :
    IsTwiceDiff (scaleTransform ℓ φ) := by
  rw [isTwiceDiff_iff, show deriv (scaleTransform ℓ φ) = fun t ↦ ℓ * deriv φ (ℓ * t) from
    funext (deriv_scaleTransform ℓ hφ.differentiable)]
  exact ⟨fun z ↦ (hasDerivAt_scaleTransform ℓ hφ.differentiable z).differentiableAt,
    ((hφ.differentiable_deriv).comp (differentiable_id.const_mul ℓ)).const_mul ℓ⟩

/-- For `ℓ ≠ 0`, `scaleTransform ℓ` preserves and reflects `IsTwiceDiff`. -/
theorem isTwiceDiff_scaleTransform_iff {ℓ : ℝ} (hℓ : ℓ ≠ 0) (φ : ℝ → ℝ) :
    IsTwiceDiff (scaleTransform ℓ φ) ↔ IsTwiceDiff φ :=
  ⟨fun h ↦ by simpa [scaleTransform_inv_scaleTransform hℓ φ] using
    isTwiceDiff_scaleTransform ℓ⁻¹ h, isTwiceDiff_scaleTransform ℓ⟩

/-- Gaussian gauge factor `(gaussianGauge y) z = exp (-z^2 / 2) * y z`. -/
def gaussianGauge (y : ℝ → ℝ) : ℝ → ℝ := fun z ↦ Real.exp (-(z ^ 2 / 2)) * y z

/-- Definitional unfolding of `gaussianGauge`. -/
theorem gaussianGauge_def (y : ℝ → ℝ) :
    gaussianGauge y = fun z ↦ Real.exp (-(z ^ 2 / 2)) * y z := by rfl

/-- Pointwise evaluation of `gaussianGauge`. -/
@[simp, grind =]
theorem gaussianGauge_apply (y : ℝ → ℝ) (z : ℝ) :
    gaussianGauge y z = Real.exp (-(z ^ 2 / 2)) * y z := by rfl

/-- Left inverse of `gaussianGauge` given by multiplication by `exp (z^2 / 2)`. -/
theorem gaussianGauge_inv_cancel (y : ℝ → ℝ) :
    (fun z ↦ Real.exp (z ^ 2 / 2) * gaussianGauge y z) = y := by
  ext z; simp [gaussianGauge_apply, ← mul_assoc, ← Real.exp_add]

/-- Right inverse of `gaussianGauge` given by multiplication by `exp (z^2 / 2)`. -/
@[simp]
theorem gaussianGauge_cancel_inv (ψ : ℝ → ℝ) :
    gaussianGauge (fun z ↦ Real.exp (z ^ 2 / 2) * ψ z) = ψ := by
  ext z; simp [gaussianGauge_apply, ← mul_assoc, ← Real.exp_add]

private theorem hasDerivAt_exp_mul_half_sq (s z : ℝ) : HasDerivAt
    (fun t : ℝ ↦ Real.exp (s * (t ^ 2 / 2))) (Real.exp (s * (z ^ 2 / 2)) * (s * z)) z := by
  refine (((hasDerivAt_pow 2 z).div_const 2).const_mul s).exp.congr_deriv ?_; simp [pow_one]

/-- First derivative of `gaussianGauge y` when `y` is differentiable. -/
theorem deriv_gaussianGauge {y : ℝ → ℝ} (hy : Differentiable ℝ y) (z : ℝ) :
    deriv (gaussianGauge y) z = Real.exp (-(z ^ 2 / 2)) * (deriv y z - z * y z) := by
  have hprod := (by simpa [neg_one_mul] using hasDerivAt_exp_mul_half_sq (-1) z :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) _ z).mul (hy z).hasDerivAt
  change HasDerivAt (gaussianGauge y) _ z at hprod; rw [hprod.deriv]; ring

/-- Second derivative of `gaussianGauge y` when `y` is twice differentiable. -/
theorem iteratedDeriv_two_gaussianGauge {y : ℝ → ℝ} (hy : IsTwiceDiff y) (z : ℝ) :
    iteratedDeriv 2 (gaussianGauge y) z = Real.exp (-(z ^ 2 / 2)) *
      (iteratedDeriv 2 y z - 2 * z * deriv y z + (z ^ 2 - 1) * y z) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (gaussianGauge y) =
    fun t ↦ Real.exp (-(t ^ 2 / 2)) * (deriv y t - t * y t) from
      funext (deriv_gaussianGauge hy.differentiable)]
  have hprod := (by simpa [neg_one_mul] using hasDerivAt_exp_mul_half_sq (-1) z :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) _ z).mul
    ((hy.differentiable_deriv z).hasDerivAt.sub
      ((hasDerivAt_id z).mul (hy.differentiable z).hasDerivAt))
  change HasDerivAt (fun t ↦ Real.exp (-(t ^ 2 / 2)) * (deriv y t - t * y t)) _ z at hprod
  rw [hprod.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring

private theorem isTwiceDiff_exp_mul_half_sq (s : ℝ) {f : ℝ → ℝ} (hf : IsTwiceDiff f) :
    IsTwiceDiff (fun z ↦ Real.exp (s * (z ^ 2 / 2)) * f z) := by
  have hexp : Differentiable ℝ (fun t : ℝ ↦ Real.exp (s * (t ^ 2 / 2))) :=
    fun z ↦ (hasDerivAt_exp_mul_half_sq s z).differentiableAt
  have hd (z : ℝ) : HasDerivAt (fun t ↦ Real.exp (s * (t ^ 2 / 2)) * f t)
      (Real.exp (s * (z ^ 2 / 2)) * (deriv f z + s * z * f z)) z := by
    have hprod := (hasDerivAt_exp_mul_half_sq s z).mul (hf.differentiable z).hasDerivAt
    change HasDerivAt (fun t ↦ Real.exp (s * (t ^ 2 / 2)) * f t) _ z at hprod
    exact hprod.congr_deriv (by ring)
  rw [isTwiceDiff_iff, show deriv (fun t ↦ Real.exp (s * (t ^ 2 / 2)) * f t) =
    fun t ↦ Real.exp (s * (t ^ 2 / 2)) * (deriv f t + s * t * f t) from
      funext fun z ↦ (hd z).deriv]
  exact ⟨hexp.mul hf.differentiable, hexp.mul
    (hf.differentiable_deriv.add ((differentiable_id.const_mul s).mul hf.differentiable))⟩

/-- `gaussianGauge` preserves `IsTwiceDiff`. -/
theorem isTwiceDiff_gaussianGauge {y : ℝ → ℝ} (hy : IsTwiceDiff y) :
    IsTwiceDiff (gaussianGauge y) := by
  simpa [gaussianGauge_def, neg_one_mul] using isTwiceDiff_exp_mul_half_sq (-1) hy

/-- `gaussianGauge` preserves and reflects `IsTwiceDiff`. -/
theorem isTwiceDiff_gaussianGauge_iff (y : ℝ → ℝ) :
    IsTwiceDiff (gaussianGauge y) ↔ IsTwiceDiff y :=
  ⟨fun h ↦ by
    have h' : IsTwiceDiff (fun z ↦ Real.exp (z ^ 2 / 2) * gaussianGauge y z) := by
      simpa [one_mul] using isTwiceDiff_exp_mul_half_sq 1 h
    rwa [gaussianGauge_inv_cancel y] at h', isTwiceDiff_gaussianGauge⟩

/-! ### 2. Dimensionless parameter shorthands -/

/-- Dimensionless linear coupling `(F₂ - F₁) * (1 / (ħ m Ω^3))^(1/2)`. -/
def dimlessF (ħ m Ω F₁ F₂ : ℝ) : ℝ := (F₂ - F₁) * (1 / (ħ * m * Ω ^ 3)) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `dimlessF`. -/
theorem dimlessF_def (ħ m Ω F₁ F₂ : ℝ) :
    dimlessF ħ m Ω F₁ F₂ = (F₂ - F₁) * (1 / (ħ * m * Ω ^ 3)) ^ (1 / 2 : ℝ) := by rfl

/-- Dimensionless shifted energy `E₁`. -/
def dimlessE₁ (ħ m Ω F₁ F₂ E : ℝ) : ℝ :=
  (E - F₂ ^ 2 / (2 * m * Ω ^ 2) + F₁ * F₂ / (m * Ω ^ 2)) / (ħ * Ω) - 1 / 2

/-- Definitional unfolding of `dimlessE₁`. -/
theorem dimlessE₁_def (ħ m Ω F₁ F₂ E : ℝ) : dimlessE₁ ħ m Ω F₁ F₂ E =
    (E - F₂ ^ 2 / (2 * m * Ω ^ 2) + F₁ * F₂ / (m * Ω ^ 2)) / (ħ * Ω) - 1 / 2 := by rfl

/-- Dimensionless shifted energy `E₂`. -/
def dimlessE₂ (ħ m Ω F₂ E : ℝ) : ℝ := (E + F₂ ^ 2 / (2 * m * Ω ^ 2)) / (ħ * Ω) - 1 / 2

/-- Definitional unfolding of `dimlessE₂`. -/
theorem dimlessE₂_def (ħ m Ω F₂ E : ℝ) :
    dimlessE₂ ħ m Ω F₂ E = (E + F₂ ^ 2 / (2 * m * Ω ^ 2)) / (ħ * Ω) - 1 / 2 := by rfl

/-- Dimensionless off-diagonal coupling `v = V / (ħ Ω)`. -/
def dimlessV (ħ Ω V : ℝ) : ℝ := V / (ħ * Ω)

/-- Definitional unfolding of `dimlessV`. -/
theorem dimlessV_def (ħ Ω V : ℝ) : dimlessV ħ Ω V = V / (ħ * Ω) := by rfl

private theorem one_div_rpow_one_half_eq_inv_sqrt {ħ m Ω : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω) :
    (1 / (ħ * m * Ω ^ 3)) ^ (1 / 2 : ℝ) = (Real.sqrt (ħ * m * Ω ^ 3))⁻¹ := by
  rw [one_div, Real.inv_rpow (by positivity), Real.sqrt_eq_rpow]

private theorem one_div_rpow_one_half_eq_sqrt_div {ħ m Ω : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω) :
    (1 / (ħ * m * Ω ^ 3)) ^ (1 / 2 : ℝ) = Real.sqrt (ħ / (m * Ω)) / (ħ * Ω) := by
  rw [one_div_rpow_one_half_eq_inv_sqrt hħ hm hΩ, ← Real.sqrt_sq (by positivity : 0 ≤ ħ * Ω),
    ← Real.sqrt_div (by positivity), ← Real.sqrt_inv]; congr 1; field_simp

/-- Express `dimlessF` in terms of `Real.sqrt`. -/
theorem dimlessF_eq_mul_inv_sqrt {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω)
    (F₁ F₂ : ℝ) : dimlessF ħ m Ω F₁ F₂ = (F₂ - F₁) * (Real.sqrt (ħ * m * Ω ^ 3))⁻¹ := by
  rw [dimlessF_def, one_div_rpow_one_half_eq_inv_sqrt hħ hm hΩ]

/-- Express `dimlessF` via the rescaling length `√(ħ / (m Ω))`. -/
theorem dimlessF_eq_mul_sqrt_div {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω)
    (F₁ F₂ : ℝ) : dimlessF ħ m Ω F₁ F₂ = (F₂ - F₁) * Real.sqrt (ħ / (m * Ω)) / (ħ * Ω) := by
  rw [dimlessF_def, one_div_rpow_one_half_eq_sqrt_div hħ hm hΩ]; ring

/-- `dimlessE₁ + 1 / 2` cancels the `- 1 / 2` shift in `\label{shorthand}`. -/
theorem dimlessE₁_add_half (ħ m Ω F₁ F₂ E : ℝ) : dimlessE₁ ħ m Ω F₁ F₂ E + 1 / 2 =
    (E - F₂ ^ 2 / (2 * m * Ω ^ 2) + F₁ * F₂ / (m * Ω ^ 2)) / (ħ * Ω) := by
  rw [dimlessE₁_def]; ring

/-- `dimlessE₂ + 1 / 2` cancels the `- 1 / 2` shift in `\label{shorthand}`. -/
theorem dimlessE₂_add_half (ħ m Ω F₂ E : ℝ) :
    dimlessE₂ ħ m Ω F₂ E + 1 / 2 = (E + F₂ ^ 2 / (2 * m * Ω ^ 2)) / (ħ * Ω) := by
  rw [dimlessE₂_def]; ring

/-- Nonvanishing of `dimlessV` when `ħ ≠ 0`, `Ω ≠ 0`, and `V ≠ 0`. -/
theorem dimlessV_ne_zero {ħ Ω V : ℝ} (hħ : ħ ≠ 0) (hΩ : Ω ≠ 0) (hV : V ≠ 0) :
    dimlessV ħ Ω V ≠ 0 := by rw [dimlessV_def]; exact div_ne_zero hV (mul_ne_zero hħ hΩ)

/-! ### 3. Coupled vibronic systems and equivalence chain -/

/-- Coupled two-state vibronic Schrödinger system (`\label{Virbronic 1st}`, lines 180–185). -/
def IsVibronicSol (ħ m Ω F₁ F₂ V E : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  IsTwiceDiff ψ₁ ∧ IsTwiceDiff ψ₂ ∧ ∀ x : ℝ,
    -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 ψ₁ x +
      (m * Ω ^ 2 * x ^ 2 / 2 - F₁ * x) * ψ₁ x + V * ψ₂ x = E * ψ₁ x ∧
    -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 ψ₂ x +
      (m * Ω ^ 2 * x ^ 2 / 2 - F₂ * x) * ψ₂ x + V * ψ₁ x = E * ψ₂ x

/-- Definitional unfolding of `IsVibronicSol`. -/
theorem isVibronicSol_def (ħ m Ω F₁ F₂ V E : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsVibronicSol ħ m Ω F₁ F₂ V E ψ₁ ψ₂ = (IsTwiceDiff ψ₁ ∧ IsTwiceDiff ψ₂ ∧ ∀ x : ℝ,
      -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 ψ₁ x + (m * Ω ^ 2 * x ^ 2 / 2 - F₁ * x) * ψ₁ x +
        V * ψ₂ x = E * ψ₁ x ∧
      -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 ψ₂ x + (m * Ω ^ 2 * x ^ 2 / 2 - F₂ * x) * ψ₂ x +
        V * ψ₁ x = E * ψ₂ x) := by rfl

/-- Characterization of `IsVibronicSol`. -/
@[simp, grind =]
theorem isVibronicSol_iff (ħ m Ω F₁ F₂ V E : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsVibronicSol ħ m Ω F₁ F₂ V E ψ₁ ψ₂ ↔ IsTwiceDiff ψ₁ ∧ IsTwiceDiff ψ₂ ∧ ∀ x : ℝ,
      -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 ψ₁ x + (m * Ω ^ 2 * x ^ 2 / 2 - F₁ * x) * ψ₁ x +
        V * ψ₂ x = E * ψ₁ x ∧
      -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 ψ₂ x + (m * Ω ^ 2 * x ^ 2 / 2 - F₂ * x) * ψ₂ x +
        V * ψ₁ x = E * ψ₂ x := by rw [isVibronicSol_def]

/-- Swapping `(ψ₁, F₁) ↔ (ψ₂, F₂)` preserves `IsVibronicSol` (`main.tex` line 336). -/
theorem isVibronicSol_swap (ħ m Ω F₁ F₂ V E : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsVibronicSol ħ m Ω F₁ F₂ V E ψ₁ ψ₂ ↔ IsVibronicSol ħ m Ω F₂ F₁ V E ψ₂ ψ₁ := by
  simp only [isVibronicSol_iff]
  exact ⟨fun ⟨h1, h2, hall⟩ ↦ ⟨h2, h1, fun x ↦ ⟨(hall x).2, (hall x).1⟩⟩,
    fun ⟨h2, h1, hall⟩ ↦ ⟨h1, h2, fun x ↦ ⟨(hall x).2, (hall x).1⟩⟩⟩

/-- Shifted vibronic system under `x = X + F₂ / (m Ω^2)`. -/
def IsShiftedVibronicSol (ħ m Ω F₁ F₂ V E : ℝ) (φ₁ φ₂ : ℝ → ℝ) : Prop :=
  IsTwiceDiff φ₁ ∧ IsTwiceDiff φ₂ ∧ ∀ X : ℝ,
    -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 φ₁ X +
      (m * Ω ^ 2 / 2 * X ^ 2 + (F₂ - F₁) * X) * φ₁ X + V * φ₂ X =
      (E - F₂ ^ 2 / (2 * m * Ω ^ 2) + F₁ * F₂ / (m * Ω ^ 2)) * φ₁ X ∧
    -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 φ₂ X +
      (m * Ω ^ 2 / 2 * X ^ 2) * φ₂ X + V * φ₁ X = (E + F₂ ^ 2 / (2 * m * Ω ^ 2)) * φ₂ X

/-- Definitional unfolding of `IsShiftedVibronicSol`. -/
theorem isShiftedVibronicSol_def (ħ m Ω F₁ F₂ V E : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsShiftedVibronicSol ħ m Ω F₁ F₂ V E φ₁ φ₂ = (IsTwiceDiff φ₁ ∧ IsTwiceDiff φ₂ ∧ ∀ X : ℝ,
      -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 φ₁ X + (m * Ω ^ 2 / 2 * X ^ 2 + (F₂ - F₁) * X) *
        φ₁ X + V * φ₂ X = (E - F₂ ^ 2 / (2 * m * Ω ^ 2) + F₁ * F₂ / (m * Ω ^ 2)) * φ₁ X ∧
      -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 φ₂ X + (m * Ω ^ 2 / 2 * X ^ 2) * φ₂ X +
        V * φ₁ X = (E + F₂ ^ 2 / (2 * m * Ω ^ 2)) * φ₂ X) := by rfl

/-- Characterization of `IsShiftedVibronicSol`. -/
@[simp, grind =]
theorem isShiftedVibronicSol_iff (ħ m Ω F₁ F₂ V E : ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    IsShiftedVibronicSol ħ m Ω F₁ F₂ V E φ₁ φ₂ ↔ IsTwiceDiff φ₁ ∧ IsTwiceDiff φ₂ ∧ ∀ X : ℝ,
      -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 φ₁ X + (m * Ω ^ 2 / 2 * X ^ 2 + (F₂ - F₁) * X) *
        φ₁ X + V * φ₂ X = (E - F₂ ^ 2 / (2 * m * Ω ^ 2) + F₁ * F₂ / (m * Ω ^ 2)) * φ₁ X ∧
      -(ħ ^ 2 / (2 * m)) * iteratedDeriv 2 φ₂ X + (m * Ω ^ 2 / 2 * X ^ 2) * φ₂ X +
        V * φ₁ X = (E + F₂ ^ 2 / (2 * m * Ω ^ 2)) * φ₂ X := by rw [isShiftedVibronicSol_def]

/-- Equivalence between `IsVibronicSol` and `IsShiftedVibronicSol` (`m ≠ 0`, `Ω ≠ 0`). -/
theorem isVibronicSol_iff_isShiftedVibronicSol {ħ m Ω F₁ F₂ V E : ℝ}
    (hm : m ≠ 0) (hΩ : Ω ≠ 0) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsVibronicSol ħ m Ω F₁ F₂ V E ψ₁ ψ₂ ↔ IsShiftedVibronicSol ħ m Ω F₁ F₂ V E
      (shiftTransform (F₂ / (m * Ω ^ 2)) ψ₁) (shiftTransform (F₂ / (m * Ω ^ 2)) ψ₂) := by
  set c := F₂ / (m * Ω ^ 2)
  have eq1 (X d2₁ y₁ y₂ : ℝ) : -(ħ ^ 2 / (2 * m)) * d2₁ +
      (m * Ω ^ 2 * (X + c) ^ 2 / 2 - F₁ * (X + c)) * y₁ + V * y₂ - E * y₁ =
      -(ħ ^ 2 / (2 * m)) * d2₁ + (m * Ω ^ 2 / 2 * X ^ 2 + (F₂ - F₁) * X) * y₁ + V * y₂ -
      (E - F₂ ^ 2 / (2 * m * Ω ^ 2) + F₁ * F₂ / (m * Ω ^ 2)) * y₁ := by
    dsimp only [c]; field_simp; ring
  have eq2 (X d2₂ y₁ y₂ : ℝ) : -(ħ ^ 2 / (2 * m)) * d2₂ +
      (m * Ω ^ 2 * (X + c) ^ 2 / 2 - F₂ * (X + c)) * y₂ + V * y₁ - E * y₂ =
      -(ħ ^ 2 / (2 * m)) * d2₂ + (m * Ω ^ 2 / 2 * X ^ 2) * y₂ + V * y₁ -
      (E + F₂ ^ 2 / (2 * m * Ω ^ 2)) * y₂ := by dsimp only [c]; field_simp; ring
  simp only [isVibronicSol_iff, isShiftedVibronicSol_iff, isTwiceDiff_shiftTransform_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hall X ↦ ?_, fun hall x ↦ ?_⟩
  · obtain ⟨he1, he2⟩ := hall (X + c)
    simp only [shiftTransform_apply, iteratedDeriv_shiftTransform]
    exact ⟨sub_eq_zero.mp ((eq1 X _ _ _).symm.trans (sub_eq_zero.mpr he1)),
      sub_eq_zero.mp ((eq2 X _ _ _).symm.trans (sub_eq_zero.mpr he2))⟩
  · obtain ⟨he1, he2⟩ := hall (x - c)
    simp only [shiftTransform_apply, iteratedDeriv_shiftTransform, sub_add_cancel] at he1 he2
    have h1 := eq1 (x - c) (iteratedDeriv 2 ψ₁ x) (ψ₁ x) (ψ₂ x)
    have h2 := eq2 (x - c) (iteratedDeriv 2 ψ₂ x) (ψ₁ x) (ψ₂ x); rw [sub_add_cancel] at h1 h2
    exact ⟨sub_eq_zero.mp (h1.trans (sub_eq_zero.mpr he1)),
      sub_eq_zero.mp (h2.trans (sub_eq_zero.mpr he2))⟩

/-- Dimensionless vibronic system (`\label{gathered2}`, lines 204–210). -/
def IsDimlessVibronicSol (F E₁ E₂ v : ℝ) (χ₁ χ₂ : ℝ → ℝ) : Prop :=
  IsTwiceDiff χ₁ ∧ IsTwiceDiff χ₂ ∧ ∀ z : ℝ,
    -(1 / 2 : ℝ) * iteratedDeriv 2 χ₁ z + ((1 / 2 : ℝ) * z ^ 2 + F * z) * χ₁ z +
      v * χ₂ z = (E₁ + 1 / 2) * χ₁ z ∧
    -(1 / 2 : ℝ) * iteratedDeriv 2 χ₂ z + ((1 / 2 : ℝ) * z ^ 2) * χ₂ z +
      v * χ₁ z = (E₂ + 1 / 2) * χ₂ z

/-- Definitional unfolding of `IsDimlessVibronicSol`. -/
theorem isDimlessVibronicSol_def (F E₁ E₂ v : ℝ) (χ₁ χ₂ : ℝ → ℝ) :
    IsDimlessVibronicSol F E₁ E₂ v χ₁ χ₂ = (IsTwiceDiff χ₁ ∧ IsTwiceDiff χ₂ ∧ ∀ z : ℝ,
      -(1 / 2 : ℝ) * iteratedDeriv 2 χ₁ z + ((1 / 2 : ℝ) * z ^ 2 + F * z) * χ₁ z +
        v * χ₂ z = (E₁ + 1 / 2) * χ₁ z ∧
      -(1 / 2 : ℝ) * iteratedDeriv 2 χ₂ z + ((1 / 2 : ℝ) * z ^ 2) * χ₂ z +
        v * χ₁ z = (E₂ + 1 / 2) * χ₂ z) := by rfl

/-- Characterization of `IsDimlessVibronicSol`. -/
@[simp, grind =]
theorem isDimlessVibronicSol_iff (F E₁ E₂ v : ℝ) (χ₁ χ₂ : ℝ → ℝ) :
    IsDimlessVibronicSol F E₁ E₂ v χ₁ χ₂ ↔ IsTwiceDiff χ₁ ∧ IsTwiceDiff χ₂ ∧ ∀ z : ℝ,
      -(1 / 2 : ℝ) * iteratedDeriv 2 χ₁ z + ((1 / 2 : ℝ) * z ^ 2 + F * z) * χ₁ z +
        v * χ₂ z = (E₁ + 1 / 2) * χ₁ z ∧
      -(1 / 2 : ℝ) * iteratedDeriv 2 χ₂ z + ((1 / 2 : ℝ) * z ^ 2) * χ₂ z +
        v * χ₁ z = (E₂ + 1 / 2) * χ₂ z := by rw [isDimlessVibronicSol_def]

/-- Equivalence between `IsShiftedVibronicSol` and `IsDimlessVibronicSol` (`0 < ħ, m, Ω`). -/
theorem isShiftedVibronicSol_iff_isDimlessVibronicSol {ħ m Ω F₁ F₂ V E : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω) (φ₁ φ₂ : ℝ → ℝ) :
    IsShiftedVibronicSol ħ m Ω F₁ F₂ V E φ₁ φ₂ ↔ IsDimlessVibronicSol (dimlessF ħ m Ω F₁ F₂)
      (dimlessE₁ ħ m Ω F₁ F₂ E) (dimlessE₂ ħ m Ω F₂ E) (dimlessV ħ Ω V)
      (scaleTransform (Real.sqrt (ħ / (m * Ω))) φ₁)
      (scaleTransform (Real.sqrt (ħ / (m * Ω))) φ₂) := by
  set ℓ := Real.sqrt (ħ / (m * Ω))
  have hℓ_ne : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hℓ_sq : ℓ ^ 2 = ħ / (m * Ω) := Real.sq_sqrt (by positivity)
  have hF : dimlessF ħ m Ω F₁ F₂ = (F₂ - F₁) * ℓ / (ħ * Ω) :=
    dimlessF_eq_mul_sqrt_div hħ hm hΩ F₁ F₂
  have hE₁ := dimlessE₁_add_half ħ m Ω F₁ F₂ E; have hE₂ := dimlessE₂_add_half ħ m Ω F₂ E
  have hv : dimlessV ħ Ω V = V / (ħ * Ω) := dimlessV_def ħ Ω V
  have hħΩ : ħ * Ω ≠ 0 := by positivity
  have hmne := hm.ne'; have hΩne := hΩ.ne'; have hħne := hħ.ne'
  have eq1 (z d2₁ y₁ y₂ : ℝ) : (-(1 / 2 : ℝ) * (ℓ ^ 2 * d2₁) +
      ((1 / 2 : ℝ) * z ^ 2 + dimlessF ħ m Ω F₁ F₂ * z) * y₁ + dimlessV ħ Ω V * y₂ -
      (dimlessE₁ ħ m Ω F₁ F₂ E + 1 / 2) * y₁) * (ħ * Ω) = -(ħ ^ 2 / (2 * m)) * d2₁ +
      (m * Ω ^ 2 / 2 * (ℓ * z) ^ 2 + (F₂ - F₁) * (ℓ * z)) * y₁ + V * y₂ -
      (E - F₂ ^ 2 / (2 * m * Ω ^ 2) + F₁ * F₂ / (m * Ω ^ 2)) * y₁ := by
    rw [hF, hE₁, hv, mul_pow, hℓ_sq]; field_simp
  have eq2 (z d2₂ y₁ y₂ : ℝ) : (-(1 / 2 : ℝ) * (ℓ ^ 2 * d2₂) + ((1 / 2 : ℝ) * z ^ 2) * y₂ +
      dimlessV ħ Ω V * y₁ - (dimlessE₂ ħ m Ω F₂ E + 1 / 2) * y₂) * (ħ * Ω) =
      -(ħ ^ 2 / (2 * m)) * d2₂ + (m * Ω ^ 2 / 2 * (ℓ * z) ^ 2) * y₂ + V * y₁ -
      (E + F₂ ^ 2 / (2 * m * Ω ^ 2)) * y₂ := by rw [hE₂, hv, mul_pow, hℓ_sq]; field_simp
  simp only [isShiftedVibronicSol_iff, isDimlessVibronicSol_iff,
    isTwiceDiff_scaleTransform_iff hℓ_ne]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ⟨fun hall z ↦ ?_, fun hall X ↦ ?_⟩
  · obtain ⟨he1, he2⟩ := hall (ℓ * z)
    simp only [scaleTransform_apply, iteratedDeriv_two_scaleTransform ℓ h1,
      iteratedDeriv_two_scaleTransform ℓ h2]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp
        ((eq1 z _ _ _).trans (sub_eq_zero.mpr he1))).resolve_right hħΩ),
      sub_eq_zero.mp ((mul_eq_zero.mp
        ((eq2 z _ _ _).trans (sub_eq_zero.mpr he2))).resolve_right hħΩ)⟩
  · obtain ⟨he1, he2⟩ := hall (ℓ⁻¹ * X)
    simp only [scaleTransform_apply, iteratedDeriv_two_scaleTransform ℓ h1,
      iteratedDeriv_two_scaleTransform ℓ h2, mul_inv_cancel_left₀ hℓ_ne] at he1 he2
    have h1' := eq1 (ℓ⁻¹ * X) (iteratedDeriv 2 φ₁ X) (φ₁ X) (φ₂ X)
    have h2' := eq2 (ℓ⁻¹ * X) (iteratedDeriv 2 φ₂ X) (φ₁ X) (φ₂ X)
    rw [mul_inv_cancel_left₀ hℓ_ne] at h1' h2'
    exact ⟨sub_eq_zero.mp (h1'.symm.trans (by rw [sub_eq_zero.mpr he1, zero_mul])),
      sub_eq_zero.mp (h2'.symm.trans (by rw [sub_eq_zero.mpr he2, zero_mul]))⟩

/-- Gaussian-gauged coupled system (`\label{change of Variable}`, correcting line 222). -/
def IsGaussianVibronicSol (F E₁ E₂ v : ℝ) (y₁ y₂ : ℝ → ℝ) : Prop :=
  IsTwiceDiff y₁ ∧ IsTwiceDiff y₂ ∧ ∀ z : ℝ,
    (1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z - v * y₂ z + (-F * z + E₁) * y₁ z = 0 ∧
    (1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z - v * y₁ z + E₂ * y₂ z = 0

/-- Definitional unfolding of `IsGaussianVibronicSol`. -/
theorem isGaussianVibronicSol_def (F E₁ E₂ v : ℝ) (y₁ y₂ : ℝ → ℝ) :
    IsGaussianVibronicSol F E₁ E₂ v y₁ y₂ = (IsTwiceDiff y₁ ∧ IsTwiceDiff y₂ ∧ ∀ z : ℝ,
      (1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z - v * y₂ z +
        (-F * z + E₁) * y₁ z = 0 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z - v * y₁ z + E₂ * y₂ z = 0) := by rfl

/-- Characterization of `IsGaussianVibronicSol`. -/
@[simp, grind =]
theorem isGaussianVibronicSol_iff (F E₁ E₂ v : ℝ) (y₁ y₂ : ℝ → ℝ) :
    IsGaussianVibronicSol F E₁ E₂ v y₁ y₂ ↔ IsTwiceDiff y₁ ∧ IsTwiceDiff y₂ ∧ ∀ z : ℝ,
      (1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z - v * y₂ z +
        (-F * z + E₁) * y₁ z = 0 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z - v * y₁ z + E₂ * y₂ z = 0 := by
  rw [isGaussianVibronicSol_def]

/-- Equivalence between `IsDimlessVibronicSol` and `IsGaussianVibronicSol` via
`gaussianGauge`. -/
theorem isDimlessVibronicSol_iff_isGaussianVibronicSol (F E₁ E₂ v : ℝ) (y₁ y₂ : ℝ → ℝ) :
    IsDimlessVibronicSol F E₁ E₂ v (gaussianGauge y₁) (gaussianGauge y₂) ↔
      IsGaussianVibronicSol F E₁ E₂ v y₁ y₂ := by
  simp only [isDimlessVibronicSol_iff, isGaussianVibronicSol_iff, isTwiceDiff_gaussianGauge_iff]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ forall_congr' fun z ↦ ?_
  have hexp : Real.exp (-(z ^ 2 / 2)) ≠ 0 := Real.exp_ne_zero _
  rw [iteratedDeriv_two_gaussianGauge h1, iteratedDeriv_two_gaussianGauge h2,
    gaussianGauge_apply, gaussianGauge_apply]
  have e1 : -(1 / 2 : ℝ) * (Real.exp (-(z ^ 2 / 2)) * (iteratedDeriv 2 y₁ z - 2 * z * deriv y₁ z +
      (z ^ 2 - 1) * y₁ z)) + ((1 / 2 : ℝ) * z ^ 2 + F * z) * (Real.exp (-(z ^ 2 / 2)) * y₁ z) +
      v * (Real.exp (-(z ^ 2 / 2)) * y₂ z) - (E₁ + 1 / 2) * (Real.exp (-(z ^ 2 / 2)) * y₁ z) =
    -(Real.exp (-(z ^ 2 / 2)) * ((1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z -
      v * y₂ z + (-F * z + E₁) * y₁ z)) := by ring
  have e2 : -(1 / 2 : ℝ) * (Real.exp (-(z ^ 2 / 2)) * (iteratedDeriv 2 y₂ z - 2 * z * deriv y₂ z +
      (z ^ 2 - 1) * y₂ z)) + ((1 / 2 : ℝ) * z ^ 2) * (Real.exp (-(z ^ 2 / 2)) * y₂ z) +
      v * (Real.exp (-(z ^ 2 / 2)) * y₁ z) - (E₂ + 1 / 2) * (Real.exp (-(z ^ 2 / 2)) * y₂ z) =
    -(Real.exp (-(z ^ 2 / 2)) * ((1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z -
      v * y₁ z + E₂ * y₂ z)) := by ring
  rw [← sub_eq_zero, ← sub_eq_zero (b := (E₂ + 1 / 2) * _), e1, e2]; simp [hexp]

/-- Printed system in `main.tex` line 222 (`+F * z` in place of `-F * z`). -/
def IsPaperLine222VibronicSol (F E₁ E₂ v : ℝ) (y₁ y₂ : ℝ → ℝ) : Prop :=
  IsTwiceDiff y₁ ∧ IsTwiceDiff y₂ ∧ ∀ z : ℝ,
    (1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z - v * y₂ z + (F * z + E₁) * y₁ z = 0 ∧
    (1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z - v * y₁ z + E₂ * y₂ z = 0

/-- Definitional unfolding of `IsPaperLine222VibronicSol`. -/
theorem isPaperLine222VibronicSol_def (F E₁ E₂ v : ℝ) (y₁ y₂ : ℝ → ℝ) :
    IsPaperLine222VibronicSol F E₁ E₂ v y₁ y₂ = (IsTwiceDiff y₁ ∧ IsTwiceDiff y₂ ∧ ∀ z : ℝ,
      (1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z - v * y₂ z +
        (F * z + E₁) * y₁ z = 0 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z - v * y₁ z + E₂ * y₂ z = 0) := by rfl

/-- Characterization of `IsPaperLine222VibronicSol`. -/
@[simp, grind =]
theorem isPaperLine222VibronicSol_iff (F E₁ E₂ v : ℝ) (y₁ y₂ : ℝ → ℝ) :
    IsPaperLine222VibronicSol F E₁ E₂ v y₁ y₂ ↔ IsTwiceDiff y₁ ∧ IsTwiceDiff y₂ ∧ ∀ z : ℝ,
      (1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z - v * y₂ z +
        (F * z + E₁) * y₁ z = 0 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z - v * y₁ z + E₂ * y₂ z = 0 := by
  rw [isPaperLine222VibronicSol_def]

private theorem gaussian_witness_sol :
    IsGaussianVibronicSol 1 1 1 1 (fun _ ↦ 1) (fun z ↦ -z + 1) := by
  rw [isGaussianVibronicSol_iff]
  refine ⟨(show (fun _ : ℝ ↦ (1 : ℝ)) = fun z ↦ (Polynomial.C (1 : ℝ)).eval z by ext; simp) ▸
      isTwiceDiff_poly_eval _,
    (show (fun z : ℝ ↦ -z + 1) = fun z ↦ (-Polynomial.X + Polynomial.C (1 : ℝ)).eval z by
      ext; simp) ▸ isTwiceDiff_poly_eval _, fun z ↦ ?_⟩
  have hd2 : deriv (fun t : ℝ ↦ -t + 1) = fun _ ↦ -1 := funext fun t ↦
    (by simpa using ((hasDerivAt_id t).neg).add_const 1 :
      HasDerivAt (fun s : ℝ ↦ -s + 1) (-1) t).deriv
  have hdd2 : iteratedDeriv 2 (fun t : ℝ ↦ -t + 1) z = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp
  rw [show deriv (fun _ : ℝ ↦ (1 : ℝ)) z = 0 by simp,
    show iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) z = 0 by simp [iteratedDeriv_const],
    congrFun hd2 z, hdd2]
  constructor <;> ring

/-- Counterexample refuting `main.tex` line 222 (`+F z` sign error). -/
theorem exists_isDimlessVibronicSol_not_isPaperLine222 :
    ∃ (F E₁ E₂ v : ℝ) (y₁ y₂ : ℝ → ℝ),
      IsDimlessVibronicSol F E₁ E₂ v (gaussianGauge y₁) (gaussianGauge y₂) ∧
        ¬ IsPaperLine222VibronicSol F E₁ E₂ v y₁ y₂ := by
  refine ⟨1, 1, 1, 1, (fun _ ↦ 1), (fun z ↦ -z + 1),
    (isDimlessVibronicSol_iff_isGaussianVibronicSol 1 1 1 1 _ _).mpr gaussian_witness_sol, ?_⟩
  intro h; have hz1 := ((isPaperLine222VibronicSol_iff 1 1 1 1 _ _).mp h |>.2.2 1).1
  simp [iteratedDeriv_const] at hz1

/-! ### 4. Decoupled fourth-order differential operator -/

/-- Analytic first component operator `L₁ y₁ = (1/2) y₁'' - z y₁' + (-F z + E₁) y₁`. -/
def vibronicFirstOpAnalytic (F E₁ : ℝ) (y₁ : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z + (-F * z + E₁) * y₁ z

/-- Definitional unfolding of `vibronicFirstOpAnalytic`. -/
theorem vibronicFirstOpAnalytic_def (F E₁ : ℝ) (y₁ : ℝ → ℝ) (z : ℝ) :
    vibronicFirstOpAnalytic F E₁ y₁ z =
      (1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z + (-F * z + E₁) * y₁ z := by rfl

/-- Evaluation of `vibronicFirstOpAnalytic`. -/
@[simp, grind =]
theorem vibronicFirstOpAnalytic_apply (F E₁ : ℝ) (y₁ : ℝ → ℝ) (z : ℝ) :
    vibronicFirstOpAnalytic F E₁ y₁ z = (1 / 2 : ℝ) * iteratedDeriv 2 y₁ z - z * deriv y₁ z +
      (-F * z + E₁) * y₁ z := by rw [vibronicFirstOpAnalytic_def]

/-- Analytic second component operator `L₂ y₂ = (1/2) y₂'' - z y₂' + E₂ y₂`. -/
def vibronicSecondOpAnalytic (E₂ : ℝ) (y₂ : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z + E₂ * y₂ z

/-- Definitional unfolding of `vibronicSecondOpAnalytic`. -/
theorem vibronicSecondOpAnalytic_def (E₂ : ℝ) (y₂ : ℝ → ℝ) (z : ℝ) :
    vibronicSecondOpAnalytic E₂ y₂ z =
      (1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z + E₂ * y₂ z := by rfl

/-- Evaluation of `vibronicSecondOpAnalytic`. -/
@[simp, grind =]
theorem vibronicSecondOpAnalytic_apply (E₂ : ℝ) (y₂ : ℝ → ℝ) (z : ℝ) :
    vibronicSecondOpAnalytic E₂ y₂ z = (1 / 2 : ℝ) * iteratedDeriv 2 y₂ z - z * deriv y₂ z +
      E₂ * y₂ z := by rw [vibronicSecondOpAnalytic_def]

private theorem vibronicSecondOpAnalytic_const_mul (E₂ c : ℝ) (y₂ : ℝ → ℝ) (z : ℝ) :
    vibronicSecondOpAnalytic E₂ (fun t ↦ c * y₂ t) z = c * vibronicSecondOpAnalytic E₂ y₂ z := by
  simp only [vibronicSecondOpAnalytic_apply, deriv_const_mul_field c,
    iteratedDeriv_const_mul_field (n := 2) c y₂]; ring

/-- True fourth-order operator `(L₂ ∘ L₁ - v^2) y₁` correcting `\label{before trans}`. -/
def vibronicQuarticOp (F E₁ E₂ v : ℝ) (y₁ : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 4 : ℝ) * iteratedDeriv 4 y₁ z - z * iteratedDeriv 3 y₁ z +
    (z ^ 2 - F / 2 * z + (E₁ / 2 + E₂ / 2 - 1)) * iteratedDeriv 2 y₁ z +
    (F * z ^ 2 + z * (1 - E₂ - E₁) - F) * deriv y₁ z +
    (-F * (E₂ - 1) * z + (E₁ * E₂ - v ^ 2)) * y₁ z

/-- Definitional unfolding of `vibronicQuarticOp`. -/
theorem vibronicQuarticOp_def (F E₁ E₂ v : ℝ) (y₁ : ℝ → ℝ) (z : ℝ) :
    vibronicQuarticOp F E₁ E₂ v y₁ z = (1 / 4 : ℝ) * iteratedDeriv 4 y₁ z -
      z * iteratedDeriv 3 y₁ z + (z ^ 2 - F / 2 * z + (E₁ / 2 + E₂ / 2 - 1)) *
        iteratedDeriv 2 y₁ z + (F * z ^ 2 + z * (1 - E₂ - E₁) - F) * deriv y₁ z +
      (-F * (E₂ - 1) * z + (E₁ * E₂ - v ^ 2)) * y₁ z := by rfl

/-- Evaluation of `vibronicQuarticOp`. -/
@[simp, grind =]
theorem vibronicQuarticOp_apply (F E₁ E₂ v : ℝ) (y₁ : ℝ → ℝ) (z : ℝ) :
    vibronicQuarticOp F E₁ E₂ v y₁ z = (1 / 4 : ℝ) * iteratedDeriv 4 y₁ z -
      z * iteratedDeriv 3 y₁ z + (z ^ 2 - F / 2 * z + (E₁ / 2 + E₂ / 2 - 1)) *
        iteratedDeriv 2 y₁ z + (F * z ^ 2 + z * (1 - E₂ - E₁) - F) * deriv y₁ z +
      (-F * (E₂ - 1) * z + (E₁ * E₂ - v ^ 2)) * y₁ z := by rw [vibronicQuarticOp_def]

private theorem hasDerivAt_it {f : ℝ → ℝ} (hf : IsFourTimesDiff f) {k : ℕ} (hk : k < 4) (z : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f z) z := by
  rw [iteratedDeriv_succ]; exact (hf.differentiable_iteratedDeriv hk z).hasDerivAt

private theorem hasDerivAt_vibronicFirstOpAnalytic (F E₁ : ℝ) {y₁ : ℝ → ℝ}
    (hy₁ : IsFourTimesDiff y₁) (z : ℝ) :
    HasDerivAt (vibronicFirstOpAnalytic F E₁ y₁) ((1 / 2 : ℝ) * iteratedDeriv 3 y₁ z -
      z * iteratedDeriv 2 y₁ z + (-F * z + E₁ - 1) * deriv y₁ z - F * y₁ z) z := by
  have h0 : HasDerivAt y₁ (deriv y₁ z) z := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using hasDerivAt_it hy₁ (by decide : 0 < 4) z
  have h1 : HasDerivAt (deriv y₁) (iteratedDeriv 2 y₁ z) z := by
    simpa [iteratedDeriv_one] using hasDerivAt_it hy₁ (by decide : 1 < 4) z
  have hsum := (((hasDerivAt_it hy₁ (by decide : 2 < 4) z).const_mul (1 / 2 : ℝ)).sub
    ((hasDerivAt_id z).mul h1)).add ((((hasDerivAt_id z).const_mul (-F)).add_const E₁).mul h0)
  change HasDerivAt (vibronicFirstOpAnalytic F E₁ y₁) _ z at hsum
  refine hsum.congr_deriv ?_; dsimp only [id_eq]; ring

private theorem deriv_vibronicFirstOpAnalytic (F E₁ : ℝ) {y₁ : ℝ → ℝ} (hy₁ : IsFourTimesDiff y₁) :
    deriv (vibronicFirstOpAnalytic F E₁ y₁) = fun t ↦ (1 / 2 : ℝ) * iteratedDeriv 3 y₁ t -
      t * iteratedDeriv 2 y₁ t + (-F * t + E₁ - 1) * deriv y₁ t - F * y₁ t :=
  funext fun t ↦ (hasDerivAt_vibronicFirstOpAnalytic F E₁ hy₁ t).deriv

/-- `vibronicFirstOpAnalytic F E₁ y₁` is twice differentiable when `y₁` is four times
differentiable. -/
theorem isTwiceDiff_vibronicFirstOpAnalytic (F E₁ : ℝ) {y₁ : ℝ → ℝ} (hy₁ : IsFourTimesDiff y₁) :
    IsTwiceDiff (vibronicFirstOpAnalytic F E₁ y₁) := by
  rw [isTwiceDiff_iff, deriv_vibronicFirstOpAnalytic F E₁ hy₁]
  exact ⟨fun z ↦ (hasDerivAt_vibronicFirstOpAnalytic F E₁ hy₁ z).differentiableAt,
    (((hy₁.differentiable_iteratedDeriv (by decide : 3 < 4) |>.const_mul (1 / 2 : ℝ)).sub
      (differentiable_id.mul (hy₁.differentiable_iteratedDeriv (by decide : 2 < 4)))).add
      ((((differentiable_id.const_mul (-F)).add_const E₁).sub_const 1).mul
        hy₁.isTwiceDiff.differentiable_deriv)).sub (hy₁.isTwiceDiff.differentiable.const_mul F)⟩

private theorem iteratedDeriv_two_vibronicFirstOpAnalytic (F E₁ : ℝ) {y₁ : ℝ → ℝ}
    (hy₁ : IsFourTimesDiff y₁) (z : ℝ) :
    iteratedDeriv 2 (vibronicFirstOpAnalytic F E₁ y₁) z =
      (1 / 2 : ℝ) * iteratedDeriv 4 y₁ z - z * iteratedDeriv 3 y₁ z +
        (-F * z + E₁ - 2) * iteratedDeriv 2 y₁ z - 2 * F * deriv y₁ z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_vibronicFirstOpAnalytic F E₁ hy₁]
  have h0 : HasDerivAt y₁ (deriv y₁ z) z := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using hasDerivAt_it hy₁ (by decide : 0 < 4) z
  have h1 : HasDerivAt (deriv y₁) (iteratedDeriv 2 y₁ z) z := by
    simpa [iteratedDeriv_one] using hasDerivAt_it hy₁ (by decide : 1 < 4) z
  have htot := (((hasDerivAt_it hy₁ (by decide : 3 < 4) z).const_mul (1 / 2 : ℝ)).sub
    ((hasDerivAt_id z).mul (hasDerivAt_it hy₁ (by decide : 2 < 4) z))).add
    ((((((hasDerivAt_id z).const_mul (-F)).add_const E₁).sub_const 1)).mul h1) |>.sub
    (h0.const_mul F)
  change HasDerivAt (fun t ↦ (1 / 2 : ℝ) * iteratedDeriv 3 y₁ t - t * iteratedDeriv 2 y₁ t +
    (-F * t + E₁ - 1) * deriv y₁ t - F * y₁ t) _ z at htot
  rw [htot.deriv]; dsimp only [id_eq]; ring

/-- Factorization `L₂(L₁ y₁) - v^2 y₁ = vibronicQuarticOp F E₁ E₂ v y₁`. -/
theorem vibronicSecondOpAnalytic_vibronicFirstOpAnalytic (F E₁ E₂ v : ℝ) {y₁ : ℝ → ℝ}
    (hy₁ : IsFourTimesDiff y₁) (z : ℝ) :
    vibronicSecondOpAnalytic E₂ (vibronicFirstOpAnalytic F E₁ y₁) z - v ^ 2 * y₁ z =
      vibronicQuarticOp F E₁ E₂ v y₁ z := by
  rw [vibronicSecondOpAnalytic_apply, vibronicFirstOpAnalytic_apply,
    (hasDerivAt_vibronicFirstOpAnalytic F E₁ hy₁ z).deriv,
    iteratedDeriv_two_vibronicFirstOpAnalytic F E₁ hy₁ z, vibronicQuarticOp_apply]; ring

private theorem isFourTimesDiff_of_coupled_eq {a b v : ℝ} {f g : ℝ → ℝ}
    (hf : IsTwiceDiff f) (hg : IsTwiceDiff g) (heq : ∀ z : ℝ,
      (1 / 2 : ℝ) * iteratedDeriv 2 f z - z * deriv f z - v * g z + (a * z + b) * f z = 0) :
    IsFourTimesDiff f := by
  have hdd_eq : iteratedDeriv 2 f = fun z ↦ 2 * (z * deriv f z + v * g z - (a * z + b) * f z) :=
    funext fun z ↦ by linarith [heq z]
  have hd2 : Differentiable ℝ (iteratedDeriv 2 f) := by
    rw [hdd_eq]
    exact (((differentiable_id.mul hf.differentiable_deriv).add
      (hg.differentiable.const_mul v)).sub
      (((differentiable_id.const_mul a).add_const b).mul hf.differentiable)).const_mul 2
  have hd3_eq : iteratedDeriv 3 f = fun z ↦ 2 * (deriv f z + z * iteratedDeriv 2 f z +
      v * deriv g z - (a * f z + (a * z + b) * deriv f z)) := by
    ext z
    have htot := ((((hasDerivAt_id z).mul (hf.differentiable_deriv z).hasDerivAt).add
      ((hg.differentiable z).hasDerivAt.const_mul v)).sub
      ((((hasDerivAt_id z).const_mul a).add_const b).mul
        (hf.differentiable z).hasDerivAt)).const_mul 2
    change HasDerivAt (fun t ↦ 2 * (t * deriv f t + v * g t - (a * t + b) * f t)) _ z at htot
    conv_lhs => rw [iteratedDeriv_succ (n := 2), hdd_eq, htot.deriv]
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    dsimp only [id_eq]; ring
  have hd3 : Differentiable ℝ (iteratedDeriv 3 f) := by
    rw [hd3_eq]
    exact ((((hf.differentiable_deriv.add (differentiable_id.mul hd2)).add
      (hg.differentiable_deriv.const_mul v)).sub ((hf.differentiable.const_mul a).add
      (((differentiable_id.const_mul a).add_const b).mul hf.differentiable_deriv)))).const_mul 2
  rw [isFourTimesDiff_iff]; intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · simpa [iteratedDeriv_zero] using hf.differentiable
  · simpa [iteratedDeriv_one] using hf.differentiable_deriv
  · exact hd2
  · exact hd3

/-- Smoothness bootstrap: any `IsGaussianVibronicSol` solution satisfies `IsFourTimesDiff`. -/
theorem isFourTimesDiff_of_isGaussianVibronicSol {F E₁ E₂ v : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h : IsGaussianVibronicSol F E₁ E₂ v y₁ y₂) : IsFourTimesDiff y₁ ∧ IsFourTimesDiff y₂ := by
  obtain ⟨h1, h2, hall⟩ := (isGaussianVibronicSol_iff F E₁ E₂ v y₁ y₂).mp h
  refine ⟨isFourTimesDiff_of_coupled_eq h1 h2 fun z ↦ (hall z).1,
    isFourTimesDiff_of_coupled_eq (a := 0) (b := E₂) h2 h1 fun z ↦ by simpa using (hall z).2⟩

/-- Decoupling equivalence for `v ≠ 0`: `(y₁, y₂)` solves `IsGaussianVibronicSol` iff `y₁` is
`IsFourTimesDiff`, solves `vibronicQuarticOp = 0`, and `y₂ = v⁻¹ * vibronicFirstOpAnalytic`. -/
theorem isGaussianVibronicSol_iff_vibronicQuarticOp {F E₁ E₂ v : ℝ} (hv : v ≠ 0) (y₁ y₂ : ℝ → ℝ) :
    IsGaussianVibronicSol F E₁ E₂ v y₁ y₂ ↔ IsFourTimesDiff y₁ ∧
      (∀ z : ℝ, vibronicQuarticOp F E₁ E₂ v y₁ z = 0) ∧
      (∀ z : ℝ, y₂ z = v⁻¹ * vibronicFirstOpAnalytic F E₁ y₁ z) := by
  constructor
  · intro h
    have hy4 : IsFourTimesDiff y₁ := (isFourTimesDiff_of_isGaussianVibronicSol h).1
    obtain ⟨_, _, hall⟩ := (isGaussianVibronicSol_iff F E₁ E₂ v y₁ y₂).mp h
    have hL1 : ∀ z, vibronicFirstOpAnalytic F E₁ y₁ z = v * y₂ z := fun z ↦ by
      rw [vibronicFirstOpAnalytic_apply]; linarith [(hall z).1]
    have hL2 : ∀ z, vibronicSecondOpAnalytic E₂ y₂ z = v * y₁ z := fun z ↦ by
      rw [vibronicSecondOpAnalytic_apply]; linarith [(hall z).2]
    refine ⟨hy4, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [← vibronicSecondOpAnalytic_vibronicFirstOpAnalytic F E₁ E₂ v hy4 z,
        show vibronicFirstOpAnalytic F E₁ y₁ = fun t ↦ v * y₂ t from funext hL1,
        vibronicSecondOpAnalytic_const_mul, hL2 z]; ring
    · rw [hL1 z]; field_simp
  · rintro ⟨hy4, hq, hy2⟩
    have hy2_fn : y₂ = fun z ↦ v⁻¹ * vibronicFirstOpAnalytic F E₁ y₁ z := funext hy2
    have hL1 := isTwiceDiff_vibronicFirstOpAnalytic F E₁ hy4
    have h2 : IsTwiceDiff y₂ := by
      rw [hy2_fn, isTwiceDiff_iff, show deriv (fun z ↦ v⁻¹ * vibronicFirstOpAnalytic F E₁ y₁ z) =
        fun z ↦ v⁻¹ * deriv (vibronicFirstOpAnalytic F E₁ y₁) z from
          funext fun z ↦ deriv_const_mul_field v⁻¹]
      exact ⟨hL1.differentiable.const_mul v⁻¹, hL1.differentiable_deriv.const_mul v⁻¹⟩
    rw [isGaussianVibronicSol_iff]; refine ⟨hy4.isTwiceDiff, h2, fun z ↦ ⟨?_, ?_⟩⟩
    · rw [hy2 z, vibronicFirstOpAnalytic_apply]; field_simp; ring
    · have hL21 : vibronicSecondOpAnalytic E₂ (vibronicFirstOpAnalytic F E₁ y₁) z =
          v ^ 2 * y₁ z := by
        linarith [vibronicSecondOpAnalytic_vibronicFirstOpAnalytic F E₁ E₂ v hy4 z, hq z]
      have hL2y2 : vibronicSecondOpAnalytic E₂ y₂ z = v * y₁ z := by
        rw [hy2_fn, vibronicSecondOpAnalytic_const_mul, hL21]; field_simp
      rw [vibronicSecondOpAnalytic_apply] at hL2y2; linarith

/-- End-to-end decoupling equivalence chaining `IsVibronicSol` to
`vibronicQuarticOp = 0` when `0 < ħ`, `0 < m`, `0 < Ω`, `V ≠ 0`. -/
theorem isVibronicSol_iff_vibronicQuarticOp {ħ m Ω F₁ F₂ V E : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω) (hV : V ≠ 0) (ψ₁ ψ₂ : ℝ → ℝ) :
    IsVibronicSol ħ m Ω F₁ F₂ V E ψ₁ ψ₂ ↔
      IsFourTimesDiff (fun z ↦ Real.exp (z ^ 2 / 2) *
          scaleTransform (Real.sqrt (ħ / (m * Ω))) (shiftTransform (F₂ / (m * Ω ^ 2)) ψ₁) z) ∧
        (∀ z : ℝ, vibronicQuarticOp (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E)
            (dimlessE₂ ħ m Ω F₂ E) (dimlessV ħ Ω V)
            (fun z ↦ Real.exp (z ^ 2 / 2) * scaleTransform (Real.sqrt (ħ / (m * Ω)))
              (shiftTransform (F₂ / (m * Ω ^ 2)) ψ₁) z) z = 0) ∧
        (∀ z : ℝ, Real.exp (z ^ 2 / 2) * scaleTransform (Real.sqrt (ħ / (m * Ω)))
              (shiftTransform (F₂ / (m * Ω ^ 2)) ψ₂) z =
            (dimlessV ħ Ω V)⁻¹ *
              vibronicFirstOpAnalytic (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E)
                (fun z ↦ Real.exp (z ^ 2 / 2) * scaleTransform (Real.sqrt (ħ / (m * Ω)))
                  (shiftTransform (F₂ / (m * Ω ^ 2)) ψ₁) z) z) := by
  have hun (F E₁ E₂ v : ℝ) (χ₁ χ₂ : ℝ → ℝ) : IsDimlessVibronicSol F E₁ E₂ v χ₁ χ₂ ↔
      IsGaussianVibronicSol F E₁ E₂ v
        (fun z ↦ Real.exp (z ^ 2 / 2) * χ₁ z) (fun z ↦ Real.exp (z ^ 2 / 2) * χ₂ z) := by
    have h := isDimlessVibronicSol_iff_isGaussianVibronicSol F E₁ E₂ v
      (fun z ↦ Real.exp (z ^ 2 / 2) * χ₁ z) (fun z ↦ Real.exp (z ^ 2 / 2) * χ₂ z)
    rwa [gaussianGauge_cancel_inv, gaussianGauge_cancel_inv] at h
  rw [isVibronicSol_iff_isShiftedVibronicSol hm.ne' hΩ.ne',
    isShiftedVibronicSol_iff_isDimlessVibronicSol hħ hm hΩ, hun,
    isGaussianVibronicSol_iff_vibronicQuarticOp (dimlessV_ne_zero hħ.ne' hΩ.ne' hV)]

/-- Reverse-direction decoupling equivalence expressing `IsVibronicSol` on the pullback of
`(y₁, y₂)` directly in terms of `vibronicQuarticOp`. -/
theorem isVibronicSol_pullback_iff_vibronicQuarticOp {ħ m Ω F₁ F₂ V E : ℝ}
    (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω) (hV : V ≠ 0) (y₁ y₂ : ℝ → ℝ) :
    IsVibronicSol ħ m Ω F₁ F₂ V E
        (shiftTransform (-(F₂ / (m * Ω ^ 2)))
          (scaleTransform (Real.sqrt (ħ / (m * Ω)))⁻¹ (gaussianGauge y₁)))
        (shiftTransform (-(F₂ / (m * Ω ^ 2)))
          (scaleTransform (Real.sqrt (ħ / (m * Ω)))⁻¹ (gaussianGauge y₂))) ↔
      IsFourTimesDiff y₁ ∧
        (∀ z : ℝ, vibronicQuarticOp (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E)
          (dimlessE₂ ħ m Ω F₂ E) (dimlessV ħ Ω V) y₁ z = 0) ∧
        (∀ z : ℝ, y₂ z = (dimlessV ħ Ω V)⁻¹ *
          vibronicFirstOpAnalytic (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E) y₁ z) := by
  have hℓ : Real.sqrt (ħ / (m * Ω)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [isVibronicSol_iff_isShiftedVibronicSol hm.ne' hΩ.ne', shiftTransform_shiftTransform_neg,
    shiftTransform_shiftTransform_neg, isShiftedVibronicSol_iff_isDimlessVibronicSol hħ hm hΩ,
    scaleTransform_scaleTransform_inv hℓ, scaleTransform_scaleTransform_inv hℓ,
    isDimlessVibronicSol_iff_isGaussianVibronicSol,
    isGaussianVibronicSol_iff_vibronicQuarticOp (dimlessV_ne_zero hħ.ne' hΩ.ne' hV)]

section PolynomialOperators

variable {𝕜 : Type*} [Field 𝕜]

/-- Polynomial-ring first-component operator `(1/2) ∂² - X ∂ + (-F X + E₁)` on `𝕜[X]`. -/
def vibronicFirstPolyOp (F E₁ : 𝕜) : Module.End 𝕜 𝕜[X] :=
  LieAlgebra.QES.secondOrderDiffOp (Polynomial.C (1 / 2 : 𝕜)) (-Polynomial.X)
    (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁)

/-- Definitional unfolding of `vibronicFirstPolyOp`. -/
theorem vibronicFirstPolyOp_def (F E₁ : 𝕜) :
    vibronicFirstPolyOp F E₁ = LieAlgebra.QES.secondOrderDiffOp (Polynomial.C (1 / 2 : 𝕜))
      (-Polynomial.X) (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁) := by rfl

/-- Evaluation of `vibronicFirstPolyOp` on `p`. -/
@[simp, grind =]
theorem vibronicFirstPolyOp_apply (F E₁ : 𝕜) (p : 𝕜[X]) :
    vibronicFirstPolyOp F E₁ p = Polynomial.C (1 / 2 : 𝕜) * Polynomial.derivative^[2] p -
      Polynomial.X * Polynomial.derivative p +
      (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁) * p := by
  rw [vibronicFirstPolyOp_def, LieAlgebra.QES.secondOrderDiffOp_apply]; ring

/-- Polynomial-ring second-component operator `(1/2) ∂² - X ∂ + E₂` on `𝕜[X]`. -/
def vibronicSecondPolyOp (E₂ : 𝕜) : Module.End 𝕜 𝕜[X] :=
  LieAlgebra.QES.secondOrderDiffOp (Polynomial.C (1 / 2 : 𝕜)) (-Polynomial.X) (Polynomial.C E₂)

/-- Definitional unfolding of `vibronicSecondPolyOp`. -/
theorem vibronicSecondPolyOp_def (E₂ : 𝕜) :
    vibronicSecondPolyOp E₂ = LieAlgebra.QES.secondOrderDiffOp (Polynomial.C (1 / 2 : 𝕜))
      (-Polynomial.X) (Polynomial.C E₂) := by rfl

/-- Evaluation of `vibronicSecondPolyOp` on `p`. -/
@[simp, grind =]
theorem vibronicSecondPolyOp_apply (E₂ : 𝕜) (p : 𝕜[X]) :
    vibronicSecondPolyOp E₂ p = Polynomial.C (1 / 2 : 𝕜) * Polynomial.derivative^[2] p -
      Polynomial.X * Polynomial.derivative p + Polynomial.C E₂ * p := by
  rw [vibronicSecondPolyOp_def, LieAlgebra.QES.secondOrderDiffOp_apply]; ring

/-- Polynomial-ring decoupled fourth-order operator `(L₂ ∘ L₁ - v^2)` on `𝕜[X]`. -/
def vibronicQuarticPolyOp (F E₁ E₂ v : 𝕜) : Module.End 𝕜 𝕜[X] :=
  (1 / 4 : 𝕜) • LieAlgebra.QES.derivOp 𝕜 ^ 4 -
    LieAlgebra.QES.mulXOp 𝕜 * LieAlgebra.QES.derivOp 𝕜 ^ 3 +
    LieAlgebra.QES.secondOrderDiffOp (Polynomial.X ^ 2 - Polynomial.C (F / 2) * Polynomial.X +
      Polynomial.C (E₁ / 2 + E₂ / 2 - 1)) (Polynomial.C F * Polynomial.X ^ 2 +
      Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F)
      (Polynomial.C (-F * (E₂ - 1)) * Polynomial.X + Polynomial.C (E₁ * E₂ - v ^ 2))

/-- Definitional unfolding of `vibronicQuarticPolyOp`. -/
theorem vibronicQuarticPolyOp_def (F E₁ E₂ v : 𝕜) :
    vibronicQuarticPolyOp F E₁ E₂ v = (1 / 4 : 𝕜) • LieAlgebra.QES.derivOp 𝕜 ^ 4 -
      LieAlgebra.QES.mulXOp 𝕜 * LieAlgebra.QES.derivOp 𝕜 ^ 3 +
      LieAlgebra.QES.secondOrderDiffOp (Polynomial.X ^ 2 - Polynomial.C (F / 2) * Polynomial.X +
        Polynomial.C (E₁ / 2 + E₂ / 2 - 1)) (Polynomial.C F * Polynomial.X ^ 2 +
        Polynomial.C (1 - E₂ - E₁) * Polynomial.X - Polynomial.C F)
        (Polynomial.C (-F * (E₂ - 1)) * Polynomial.X + Polynomial.C (E₁ * E₂ - v ^ 2)) := by rfl

/-- Evaluation of `vibronicQuarticPolyOp` on `p`. -/
@[simp, grind =]
theorem vibronicQuarticPolyOp_apply (F E₁ E₂ v : 𝕜) (p : 𝕜[X]) :
    vibronicQuarticPolyOp F E₁ E₂ v p =
      (1 / 4 : 𝕜) • Polynomial.derivative^[4] p - Polynomial.X * Polynomial.derivative^[3] p +
        (Polynomial.X ^ 2 - Polynomial.C (F / 2) * Polynomial.X +
          Polynomial.C (E₁ / 2 + E₂ / 2 - 1)) * Polynomial.derivative^[2] p +
        (Polynomial.C F * Polynomial.X ^ 2 + Polynomial.C (1 - E₂ - E₁) * Polynomial.X -
          Polynomial.C F) * Polynomial.derivative p +
        (Polynomial.C (-F * (E₂ - 1)) * Polynomial.X + Polynomial.C (E₁ * E₂ - v ^ 2)) * p := by
  rw [vibronicQuarticPolyOp_def]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    LieAlgebra.QES.derivOp_pow_apply, LieAlgebra.QES.mulXOp_apply,
    LieAlgebra.QES.secondOrderDiffOp_apply]; ring

/-- Factorization `vibronicQuarticPolyOp = L₂ * L₁ - v^2 • 1` for `[NeZero (2 : 𝕜)]`. -/
theorem vibronicQuarticPolyOp_eq_comp [NeZero (2 : 𝕜)] (F E₁ E₂ v : 𝕜) :
    vibronicQuarticPolyOp F E₁ E₂ v =
      vibronicSecondPolyOp E₂ * vibronicFirstPolyOp F E₁ - (v ^ 2) • 1 := by
  refine LinearMap.ext fun p ↦ ?_
  rw [vibronicQuarticPolyOp_apply, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, vibronicSecondPolyOp_apply, vibronicFirstPolyOp_apply]
  have hit1 : Polynomial.derivative p = Polynomial.derivative^[1] p := rfl
  have h1 : Polynomial.derivative (Polynomial.C (1 / 2 : 𝕜) * Polynomial.derivative^[2] p -
      Polynomial.X * Polynomial.derivative p +
      (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁) * p) =
    Polynomial.C (1 / 2 : 𝕜) * Polynomial.derivative^[3] p -
      Polynomial.X * Polynomial.derivative^[2] p +
      (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁ - 1) * Polynomial.derivative p -
      Polynomial.C F * p := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, one_mul, map_neg]
    rw [hit1, ← Function.iterate_succ_apply' Polynomial.derivative 1 p,
      ← Function.iterate_succ_apply' Polynomial.derivative 2 p]; ring
  have h2 : Polynomial.derivative^[2] (Polynomial.C (1 / 2 : 𝕜) * Polynomial.derivative^[2] p -
      Polynomial.X * Polynomial.derivative p +
      (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁) * p) =
    Polynomial.C (1 / 2 : 𝕜) * Polynomial.derivative^[4] p -
      Polynomial.X * Polynomial.derivative^[3] p +
      (Polynomial.C (-F) * Polynomial.X + Polynomial.C E₁ - 2) * Polynomial.derivative^[2] p -
      2 * Polynomial.C F * Polynomial.derivative p := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_one, sub_zero, map_neg]
    rw [hit1, ← Function.iterate_succ_apply' Polynomial.derivative 1 p,
      ← Function.iterate_succ_apply' Polynomial.derivative 2 p,
      ← Function.iterate_succ_apply' Polynomial.derivative 3 p]; ring
  rw [h1, h2]
  have h4 : (4 : 𝕜) = 2 * 2 := by rw [two_mul, two_add_two_eq_four]
  have hCq : Polynomial.C (1 / 4 : 𝕜) = Polynomial.C (1 / 2 : 𝕜) * Polynomial.C (1 / 2 : 𝕜) := by
    rw [show (1 / 4 : 𝕜) = (1 / 2 : 𝕜) * (1 / 2 : 𝕜) by rw [h4]; field_simp, map_mul]
  have hCh (a : 𝕜) : Polynomial.C (a / 2) = Polynomial.C a * Polynomial.C (1 / 2 : 𝕜) := by
    rw [← map_mul]; congr 1; ring
  simp only [Polynomial.smul_eq_C_mul, map_sub, map_add, map_mul, map_neg, map_pow, map_one] at *
  rw [hCq, hCh F, hCh E₁, hCh E₂]
  have h2inv : Polynomial.C (2⁻¹ : 𝕜) * 2 = 1 := by
    rw [← map_ofNat Polynomial.C 2, ← map_mul, inv_mul_cancel₀ (NeZero.ne 2), map_one]
  apply sub_eq_zero.mp
  trans (Polynomial.C (2⁻¹ : 𝕜) * 2 - 1) * (Polynomial.X * Polynomial.derivative^[3] p +
    Polynomial.C F * Polynomial.derivative p + Polynomial.derivative^[2] p)
  · ring
  · rw [h2inv, sub_self, zero_mul]

/-- Evaluation bridge for `vibronicFirstPolyOp` and `vibronicFirstOpAnalytic`. -/
theorem eval_vibronicFirstPolyOp (F E₁ : ℝ) (p : ℝ[X]) (z : ℝ) :
    (vibronicFirstPolyOp F E₁ p).eval z = vibronicFirstOpAnalytic F E₁ (fun t ↦ p.eval t) z := by
  simp only [vibronicFirstPolyOp_apply, vibronicFirstOpAnalytic_apply, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    ← iteratedDeriv_poly_eval]
  rw [(p.hasDerivAt z).deriv]

/-- Evaluation bridge for `vibronicSecondPolyOp` and `vibronicSecondOpAnalytic`. -/
theorem eval_vibronicSecondPolyOp (E₂ : ℝ) (p : ℝ[X]) (z : ℝ) :
    (vibronicSecondPolyOp E₂ p).eval z = vibronicSecondOpAnalytic E₂ (fun t ↦ p.eval t) z := by
  simp only [vibronicSecondPolyOp_apply, vibronicSecondOpAnalytic_apply, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    ← iteratedDeriv_poly_eval]
  rw [(p.hasDerivAt z).deriv]

/-- Evaluation bridge for `vibronicQuarticPolyOp` and `vibronicQuarticOp`. -/
theorem eval_vibronicQuarticPolyOp (F E₁ E₂ v : ℝ) (p : ℝ[X]) (z : ℝ) :
    (vibronicQuarticPolyOp F E₁ E₂ v p).eval z =
      vibronicQuarticOp F E₁ E₂ v (fun t ↦ p.eval t) z := by
  simp only [vibronicQuarticPolyOp_apply, vibronicQuarticOp_apply, Polynomial.smul_eq_C_mul,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, ← iteratedDeriv_poly_eval]
  rw [(p.hasDerivAt z).deriv]; ring

end PolynomialOperators

/-! ### 5. Discrepancy witness for `main.tex` lines 229–231 -/

/-- Printed fourth-order operator from `main.tex` lines 229–231. -/
def paperBeforeTransOp (F E₁ E₂ v : ℝ) (y₁ : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / 4 : ℝ) * iteratedDeriv 4 y₁ z - z * iteratedDeriv 3 y₁ z +
    (z ^ 2 + F / 2 * z + (E₁ / 2 + E₂ / 2 - 1)) * iteratedDeriv 2 y₁ z +
    (-F * z ^ 2 + z * (1 - E₂ - E₁)) * deriv y₁ z + (F * E₂ * z + (E₁ * E₂ - v ^ 2)) * y₁ z

/-- Definitional unfolding of `paperBeforeTransOp`. -/
theorem paperBeforeTransOp_def (F E₁ E₂ v : ℝ) (y₁ : ℝ → ℝ) (z : ℝ) :
    paperBeforeTransOp F E₁ E₂ v y₁ z = (1 / 4 : ℝ) * iteratedDeriv 4 y₁ z -
      z * iteratedDeriv 3 y₁ z + (z ^ 2 + F / 2 * z + (E₁ / 2 + E₂ / 2 - 1)) *
        iteratedDeriv 2 y₁ z + (-F * z ^ 2 + z * (1 - E₂ - E₁)) * deriv y₁ z +
      (F * E₂ * z + (E₁ * E₂ - v ^ 2)) * y₁ z := by rfl

/-- Evaluation of `paperBeforeTransOp`. -/
@[simp, grind =]
theorem paperBeforeTransOp_apply (F E₁ E₂ v : ℝ) (y₁ : ℝ → ℝ) (z : ℝ) :
    paperBeforeTransOp F E₁ E₂ v y₁ z = (1 / 4 : ℝ) * iteratedDeriv 4 y₁ z -
      z * iteratedDeriv 3 y₁ z + (z ^ 2 + F / 2 * z + (E₁ / 2 + E₂ / 2 - 1)) *
        iteratedDeriv 2 y₁ z + (-F * z ^ 2 + z * (1 - E₂ - E₁)) * deriv y₁ z +
      (F * E₂ * z + (E₁ * E₂ - v ^ 2)) * y₁ z := by rw [paperBeforeTransOp_def]

/-- Counterexample refuting `\label{before trans}` (`main.tex` lines 229–231) at physical
parameters `ħ = m = Ω = 1, F₁ = -1, F₂ = 0, V = 1, E = 3 / 2`. -/
theorem exists_isVibronicSol_paperBeforeTransOp_ne_zero :
    ∃ (ħ m Ω F₁ F₂ V E : ℝ) (ψ₁ ψ₂ y₁ : ℝ → ℝ) (z : ℝ),
      0 < ħ ∧ 0 < m ∧ 0 < Ω ∧ V ≠ 0 ∧ IsVibronicSol ħ m Ω F₁ F₂ V E ψ₁ ψ₂ ∧
        y₁ = (fun t ↦ Real.exp (t ^ 2 / 2) *
          scaleTransform (Real.sqrt (ħ / (m * Ω))) (shiftTransform (F₂ / (m * Ω ^ 2)) ψ₁) t) ∧
        (∀ t : ℝ, vibronicQuarticOp (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E)
          (dimlessE₂ ħ m Ω F₂ E) (dimlessV ħ Ω V) y₁ t = 0) ∧
        paperBeforeTransOp (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E)
          (dimlessE₂ ħ m Ω F₂ E) (dimlessV ħ Ω V) y₁ z ≠ 0 ∧
        paperBeforeTransOp (-dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E)
          (dimlessE₂ ħ m Ω F₂ E) (dimlessV ħ Ω V) y₁ z ≠ 0 := by
  have hF : dimlessF 1 1 1 (-1) 0 = 1 := by simp [dimlessF_def]
  have hE₁ : dimlessE₁ 1 1 1 (-1) 0 (3 / 2) = 1 := by simp [dimlessE₁_def]; norm_num
  have hE₂ : dimlessE₂ 1 1 1 0 (3 / 2) = 1 := by simp [dimlessE₂_def]; norm_num
  have hv : dimlessV 1 1 1 = 1 := by simp [dimlessV_def]
  have hsc (f : ℝ → ℝ) : scaleTransform (Real.sqrt (1 / (1 * 1))) f = f := by
    ext t; simp [scaleTransform_apply]
  have hsh0 (f : ℝ → ℝ) : shiftTransform (0 / (1 * 1 ^ 2)) f = f := by
    ext t; simp [shiftTransform_apply]
  refine ⟨1, 1, 1, -1, 0, 1, 3 / 2, gaussianGauge (fun _ ↦ 1),
    gaussianGauge (fun t ↦ -t + 1), (fun _ ↦ 1), 1,
    one_pos, one_pos, one_pos, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · have hdim : IsDimlessVibronicSol (dimlessF 1 1 1 (-1) 0) (dimlessE₁ 1 1 1 (-1) 0 (3 / 2))
        (dimlessE₂ 1 1 1 0 (3 / 2)) (dimlessV 1 1 1)
        (gaussianGauge (fun _ ↦ 1)) (gaussianGauge (fun t ↦ -t + 1)) := by
      rw [hF, hE₁, hE₂, hv]
      exact (isDimlessVibronicSol_iff_isGaussianVibronicSol 1 1 1 1 _ _).mpr gaussian_witness_sol
    rw [isVibronicSol_iff_isShiftedVibronicSol one_ne_zero one_ne_zero, hsh0, hsh0,
      isShiftedVibronicSol_iff_isDimlessVibronicSol one_pos one_pos one_pos, hsc, hsc]
    exact hdim
  · ext t; simp [scaleTransform_apply, shiftTransform_apply, gaussianGauge_apply, ← Real.exp_add]
  · intro t; rw [hF, hE₁, hE₂, hv, vibronicQuarticOp_apply]; simp [iteratedDeriv_const]
  · rw [hF, hE₁, hE₂, hv, paperBeforeTransOp_apply]; simp [iteratedDeriv_const]
  · rw [hF, hE₁, hE₂, hv, paperBeforeTransOp_apply]; simp [iteratedDeriv_const]

end Papers.arxiv_2502_21145
