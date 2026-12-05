module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "Trigonometric Interpolation
   Based Approach for Second Order Fredholm Integro-Differential Equations",
   arXiv:2508.09413 (v1), https://arxiv.org/abs/2508.09413v1. Original paper copyright (c) 2025
   Xiaorong Zou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PeriodicExtension.Gluing
public import PaperLib.NumericalAnalysis.Collocation.SineCollocation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Second-Order Fredholm Integro-Differential Equations and Spectral Collocation Backbone

This module formalizes under standard Lean axioms the boundary value problem formulation, cut-off
extension, doubly integrated trigonometric ansatz, mode-grid bijection, spectral integration matrix
`Θ`, and discrete collocation equivalence for linear second-order Fredholm integro-differential
equations (FIDEs).

## Main declarations

* **Classical FIDE BVP and cut-off extension**: `odeComponent`, `fredholmIntegralComponent`,
  `boundaryJet`, `IsFIDESolution`, `IsExtendedFIDESolution`,
  `isFIDESolution_of_isExtendedFIDESolution`,
  `iteratedDerivWithin_two_endpoints_of_isExtendedFIDESolution`,
  `iteratedDerivWithin_endpoints_of_isExtendedFIDESolution`, `oddPeriodicExtension`,
  `exists_contDiff_odd_periodic_extension_of_vanishing_jet`,
  `exists_contDiff_odd_periodic_extension_of_isExtendedFIDESolution`,
  `isFIDESolution_manufactured`, `isFIDESolution_comp_add_right`.
* **Integrated trigonometric ansatz and mode-grid bijection**: `collocNode`, `ansatzZ`, `ansatzU`,
  `ansatzV`, `contDiff_ansatzZ`, `contDiff_ansatzU`, `contDiff_ansatzV`, `hasDerivAt_ansatzV`,
  `deriv_ansatzV`, `hasDerivAt_ansatzU`, `deriv_ansatzU`, `iteratedDeriv_two_ansatzV`,
  `recoverA0`, `recoverA0_eq_recoverSlope`, `sineMatrix`, `recoverModeB`,
  `recoverModeB_eq_recoverSineCoeff`, `recoverModeB_ansatzV`, `ansatzExtVec_recoverModeB`.
* **Spectral integration matrix `Θ` and discrete ODE equivalence**: `orthoSineMatrix`,
  `thetaMatrix`, `isSymm_thetaMatrix`, `thetaMatrix_mul_inv`, `collocDynamic_iff_discreteODE`,
  `thetaMatrixLiteral`, `counterexample_thetaMatrixLiteral`.

## Source correspondence

* `IDE_Fredholm.tex` (`arXiv:2508.09413v1`):
  * Section 1, Equations (1)–(3) (lines 51–58): `odeComponent`, `fredholmIntegralComponent`,
    `boundaryJet`, `IsFIDESolution`.
  * Section 3, Equations (7)–(9) (lines 236–257): `isFIDESolution_comp_add_right`,
    `IsExtendedFIDESolution`, `isFIDESolution_of_isExtendedFIDESolution`,
    `iteratedDerivWithin_two_endpoints_of_isExtendedFIDESolution`,
    `iteratedDerivWithin_endpoints_of_isExtendedFIDESolution`, `oddPeriodicExtension`,
    `exists_contDiff_odd_periodic_extension_of_vanishing_jet`,
    `exists_contDiff_odd_periodic_extension_of_isExtendedFIDESolution`.
  * Section 3, Equations (10)–(18) (lines 260–313): `collocNode`, `ansatzZ`, `ansatzU`, `ansatzV`,
    `recoverA0`, `sineMatrix`, `recoverModeB`, `recoverModeB_ansatzV`, `ansatzExtVec_recoverModeB`.
  * Section 3, line 308 and Equations (13), (20) (lines 288, 308, 339): `orthoSineMatrix`,
    `thetaMatrix`, `collocDynamic_iff_discreteODE`.

## Source notes

* Line 308 of `arXiv:2508.09413v1` writes `O = √(M / 2) S` and `Θ = O · diag(1 / K²)`, inverting
  the factor `√(2 / M)` of `O` and omitting the right factor `O` in `Θ = O · diag(1 / K²) · O`;
  see `thetaMatrixLiteral` and `counterexample_thetaMatrixLiteral`.
-/

public section

namespace Papers.arxiv_2508_09413

open PaperLib

/-! ### 1. Classical Second-Order FIDE Boundary Value Problem and Cut-Off Extension -/

/-- Linear second-order ODE operator component `f(x, v, u) = p(x) u + q(x) v + r(x)`. -/
def odeComponent (p q r : ℝ → ℝ) (x v u : ℝ) : ℝ := p x * u + q x * v + r x

/-- Definitional unfolding of `odeComponent`. -/
theorem odeComponent_def (p q r : ℝ → ℝ) :
    odeComponent p q r = fun x v u ↦ p x * u + q x * v + r x := by rfl

/-- Evaluation formula for `odeComponent`. -/
@[simp, grind =]
theorem odeComponent_apply (p q r : ℝ → ℝ) (x v u : ℝ) :
    odeComponent p q r x v u = p x * u + q x * v + r x := by rfl

/-- Fredholm integral operator component `g(x, v) = μ(x) ∫_{s}^{e} k(x, t) v(t) dt`. -/
noncomputable def fredholmIntegralComponent (s e : ℝ) (μ : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (v : ℝ → ℝ) (x : ℝ) : ℝ := μ x * ∫ t in s..e, k x t * v t

/-- Definitional unfolding of `fredholmIntegralComponent`. -/
theorem fredholmIntegralComponent_def (s e : ℝ) (μ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    fredholmIntegralComponent s e μ k v = fun x ↦ μ x * ∫ t in s..e, k x t * v t := by rfl

/-- Evaluation formula for `fredholmIntegralComponent`. -/
@[simp, grind =]
theorem fredholmIntegralComponent_apply (s e : ℝ) (μ : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (v : ℝ → ℝ) (x : ℝ) :
    fredholmIntegralComponent s e μ k v x = μ x * ∫ t in s..e, k x t * v t := by rfl

/-- Four-component boundary jet `(y(s), y'(s), y(e), y'(e))ᵀ` on `[s, e]`. -/
noncomputable def boundaryJet (s e : ℝ) (y : ℝ → ℝ) : Fin 4 → ℝ :=
  ![y s, derivWithin y (Set.Icc s e) s, y e, derivWithin y (Set.Icc s e) e]

/-- Definitional unfolding of `boundaryJet`. -/
theorem boundaryJet_def (s e : ℝ) (y : ℝ → ℝ) : boundaryJet s e y =
    ![y s, derivWithin y (Set.Icc s e) s, y e, derivWithin y (Set.Icc s e) e] := by rfl

/-- Component formula for `boundaryJet`. -/
@[simp, grind =]
theorem boundaryJet_apply (s e : ℝ) (y : ℝ → ℝ) (i : Fin 4) : boundaryJet s e y i =
    (![y s, derivWithin y (Set.Icc s e) s, y e, derivWithin y (Set.Icc s e) e] : Fin 4 → ℝ) i := by
  rfl

/-- Classical `C²` solution predicate on `[s, e]` for a linear second-order Fredholm
integro-differential equation with boundary matrix `D` and target vector `(α, β)ᵀ`. -/
def IsFIDESolution (s e : ℝ) (p q r μ : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 y (Set.Icc s e) ∧
    (∀ x ∈ Set.Icc s e, IntervalIntegrable (fun t ↦ k x t * y t) MeasureTheory.volume s e) ∧
    (∀ x ∈ Set.Icc s e, iteratedDerivWithin 2 y (Set.Icc s e) x =
      odeComponent p q r x (y x) (derivWithin y (Set.Icc s e) x) +
        fredholmIntegralComponent s e μ k y x) ∧
    D.mulVec (boundaryJet s e y) = ![α, β]

/-- Definitional unfolding of `IsFIDESolution`. -/
theorem isFIDESolution_def (s e : ℝ) (p q r μ : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (y : ℝ → ℝ) :
    IsFIDESolution s e p q r μ k D α β y = (ContDiffOn ℝ 2 y (Set.Icc s e) ∧
      (∀ x ∈ Set.Icc s e, IntervalIntegrable (fun t ↦ k x t * y t) MeasureTheory.volume s e) ∧
      (∀ x ∈ Set.Icc s e, iteratedDerivWithin 2 y (Set.Icc s e) x = odeComponent p q r x (y x)
        (derivWithin y (Set.Icc s e) x) + fredholmIntegralComponent s e μ k y x) ∧
      D.mulVec (boundaryJet s e y) = ![α, β]) := by rfl

/-- Equivalence characterization of `IsFIDESolution`. -/
@[simp, grind =]
theorem isFIDESolution_iff (s e : ℝ) (p q r μ : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (y : ℝ → ℝ) :
    IsFIDESolution s e p q r μ k D α β y ↔ ContDiffOn ℝ 2 y (Set.Icc s e) ∧
      (∀ x ∈ Set.Icc s e, IntervalIntegrable (fun t ↦ k x t * y t) MeasureTheory.volume s e) ∧
      (∀ x ∈ Set.Icc s e, iteratedDerivWithin 2 y (Set.Icc s e) x = odeComponent p q r x (y x)
        (derivWithin y (Set.Icc s e) x) + fredholmIntegralComponent s e μ k y x) ∧
      D.mulVec (boundaryJet s e y) = ![α, β] := Iff.rfl

/-- Classical `C²` solution predicate on `[0, b]` for the cut-off extended second-order Fredholm
integro-differential equation with cut-off function `h` and interior boundary conditions. -/
def IsExtendedFIDESolution (s e b : ℝ) (p q r μ h : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v (Set.Icc 0 b) ∧
    (∀ x ∈ Set.Icc 0 b, IntervalIntegrable (fun t ↦ k x t * v t) MeasureTheory.volume s e) ∧
    (∀ x ∈ Set.Icc 0 b, iteratedDerivWithin 2 v (Set.Icc 0 b) x =
      h x * odeComponent p q r x (v x) (derivWithin v (Set.Icc 0 b) x) +
        h x * fredholmIntegralComponent s e μ k v x) ∧
    D.mulVec ![v s, derivWithin v (Set.Icc 0 b) s, v e, derivWithin v (Set.Icc 0 b) e] = ![α, β]

/-- Definitional unfolding of `IsExtendedFIDESolution`. -/
theorem isExtendedFIDESolution_def (s e b : ℝ) (p q r μ h : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (v : ℝ → ℝ) :
    IsExtendedFIDESolution s e b p q r μ h k D α β v = (ContDiffOn ℝ 2 v (Set.Icc 0 b) ∧
      (∀ x ∈ Set.Icc 0 b, IntervalIntegrable (fun t ↦ k x t * v t) MeasureTheory.volume s e) ∧
      (∀ x ∈ Set.Icc 0 b, iteratedDerivWithin 2 v (Set.Icc 0 b) x = h x * odeComponent p q r x
        (v x) (derivWithin v (Set.Icc 0 b) x) + h x * fredholmIntegralComponent s e μ k v x) ∧
      D.mulVec ![v s, derivWithin v (Set.Icc 0 b) s, v e, derivWithin v (Set.Icc 0 b) e] =
        ![α, β]) := by rfl

/-- Equivalence characterization of `IsExtendedFIDESolution`. -/
@[simp, grind =]
theorem isExtendedFIDESolution_iff (s e b : ℝ) (p q r μ h : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (v : ℝ → ℝ) :
    IsExtendedFIDESolution s e b p q r μ h k D α β v ↔ ContDiffOn ℝ 2 v (Set.Icc 0 b) ∧
      (∀ x ∈ Set.Icc 0 b, IntervalIntegrable (fun t ↦ k x t * v t) MeasureTheory.volume s e) ∧
      (∀ x ∈ Set.Icc 0 b, iteratedDerivWithin 2 v (Set.Icc 0 b) x = h x * odeComponent p q r x
        (v x) (derivWithin v (Set.Icc 0 b) x) + h x * fredholmIntegralComponent s e μ k v x) ∧
      D.mulVec ![v s, derivWithin v (Set.Icc 0 b) s, v e, derivWithin v (Set.Icc 0 b) e] =
        ![α, β] := Iff.rfl

/-- Restriction theorem: when `0 ≤ s < e ≤ b` and `h` equals `1` on `[s, e]`, any solution of
`IsExtendedFIDESolution` on `[0, b]` restricts to a solution of `IsFIDESolution` on `[s, e]`. -/
theorem isFIDESolution_of_isExtendedFIDESolution {s e b : ℝ} {p q r μ h : ℝ → ℝ}
    {k : ℝ → ℝ → ℝ} {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {v : ℝ → ℝ}
    (hs : 0 ≤ s) (hse : s < e) (heb : e ≤ b) (hh : ∀ x ∈ Set.Icc s e, h x = 1)
    (hv : IsExtendedFIDESolution s e b p q r μ h k D α β v) :
    IsFIDESolution s e p q r μ k D α β v := by
  rw [isExtendedFIDESolution_iff] at hv; rcases hv with ⟨hcd, hint, heq, hbd⟩
  have hsub : Set.Icc s e ⊆ Set.Icc 0 b := Set.Icc_subset_Icc hs heb
  have hd1 : ∀ x ∈ Set.Icc s e, derivWithin v (Set.Icc s e) x = derivWithin v (Set.Icc 0 b) x :=
    fun x hx ↦ by simpa only [iteratedDerivWithin_one] using
      PeriodicExtension.iteratedDerivWithin_Icc_of_subset hse hsub hcd (by omega : 1 ≤ 2) hx
  rw [isFIDESolution_iff]; refine ⟨hcd.mono hsub, fun x hx ↦ hint x (hsub hx), fun x hx ↦ ?_, ?_⟩
  · rw [PeriodicExtension.iteratedDerivWithin_Icc_of_subset hse hsub hcd le_rfl hx, heq x (hsub hx),
      hh x hx, hd1 x hx, one_mul, one_mul]
  · rw [boundaryJet_def, hd1 s (Set.left_mem_Icc.mpr hse.le),
      hd1 e (Set.right_mem_Icc.mpr hse.le)]; exact hbd

/-- Boundary vanishing lemma: if `0 < b` and `h 0 = 0`, `h b = 0`, then the second derivative of
any extended FIDE solution vanishes at `0` and `b`. -/
theorem iteratedDerivWithin_two_endpoints_of_isExtendedFIDESolution {s e b : ℝ}
    {p q r μ h : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {v : ℝ → ℝ}
    (hb : 0 < b) (hv : IsExtendedFIDESolution s e b p q r μ h k D α β v)
    (hh0 : h 0 = 0) (hhb : h b = 0) :
    iteratedDerivWithin 2 v (Set.Icc 0 b) 0 = 0 ∧
      iteratedDerivWithin 2 v (Set.Icc 0 b) b = 0 := by
  rw [isExtendedFIDESolution_iff] at hv; rcases hv with ⟨_, _, heq, _⟩
  exact ⟨by rw [heq 0 (Set.left_mem_Icc.mpr hb.le), hh0, zero_mul, zero_mul, add_zero],
    by rw [heq b (Set.right_mem_Icc.mpr hb.le), hhb, zero_mul, zero_mul, add_zero]⟩

/-- Manufactured-solution consistency: every `f ∈ C²([s, e])` with integrable kernel slices solves
the FIDE problem with forcing `r(x) = f''(x) - p(x) f'(x) - q(x) f(x) - g(x, f)`. -/
theorem isFIDESolution_manufactured {s e : ℝ} (p q μ : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc s e))
    (hint : ∀ x ∈ Set.Icc s e, IntervalIntegrable (fun t ↦ k x t * f t) MeasureTheory.volume s e) :
    IsFIDESolution s e p q
      (fun x ↦ iteratedDerivWithin 2 f (Set.Icc s e) x - p x * derivWithin f (Set.Icc s e) x -
        q x * f x - fredholmIntegralComponent s e μ k f x)
      μ k D (D.mulVec (boundaryJet s e f) 0) (D.mulVec (boundaryJet s e f) 1) f := by
  rw [isFIDESolution_iff]
  refine ⟨hf, hint, fun x _ ↦ by simp only [odeComponent_apply]; ring, ?_⟩
  ext i; fin_cases i <;> rfl

/-- Higher-order boundary vanishing lemma: if `0 < b`, `v` solves `IsExtendedFIDESolution`, and
both the cut-off function `h` and the FIDE right-hand side `F` are `C^K` on `[0, b]` with all
within-interval derivatives of `h` up to order `K` vanishing at `0` and `b`, then all
within-interval derivatives of `v''` up to order `K` vanish at `0` and `b`. -/
theorem iteratedDerivWithin_endpoints_of_isExtendedFIDESolution {s e b : ℝ}
    {p q r μ h : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ}
    {v : ℝ → ℝ} {K : ℕ} (hb : 0 < b)
    (hv : IsExtendedFIDESolution s e b p q r μ h k D α β v)
    (hh_cd : ContDiffOn ℝ K h (Set.Icc 0 b))
    (hF_cd : ContDiffOn ℝ K
      (fun x ↦ odeComponent p q r x (v x) (derivWithin v (Set.Icc 0 b) x) +
        fredholmIntegralComponent s e μ k v x)
      (Set.Icc 0 b))
    (hh_zero : ∀ j ≤ K,
      iteratedDerivWithin j h (Set.Icc 0 b) 0 = 0 ∧
        iteratedDerivWithin j h (Set.Icc 0 b) b = 0) :
    ∀ j ≤ K,
      iteratedDerivWithin j (iteratedDerivWithin 2 v (Set.Icc 0 b)) (Set.Icc 0 b) 0 = 0 ∧
        iteratedDerivWithin j (iteratedDerivWithin 2 v (Set.Icc 0 b)) (Set.Icc 0 b) b = 0 := by
  rw [isExtendedFIDESolution_iff] at hv
  rcases hv with ⟨_, _, heq, _⟩
  let F : ℝ → ℝ := fun x ↦ odeComponent p q r x (v x) (derivWithin v (Set.Icc 0 b) x) +
    fredholmIntegralComponent s e μ k v x
  have hEqOn : Set.EqOn (iteratedDerivWithin 2 v (Set.Icc 0 b)) (h * F) (Set.Icc 0 b) :=
    fun x hx ↦ by rw [heq x hx]; simp only [Pi.mul_apply, F]; ring
  have h_at : ∀ x₀ ∈ Set.Icc 0 b, (∀ j ≤ K, iteratedDerivWithin j h (Set.Icc 0 b) x₀ = 0) →
      ∀ j ≤ K, iteratedDerivWithin j (iteratedDerivWithin 2 v (Set.Icc 0 b)) (Set.Icc 0 b) x₀ =
        0 := by
    intro x₀ hx₀ hx₀_zero j hj
    rw [iteratedDerivWithin_congr hEqOn hx₀,
      iteratedDerivWithin_mul hx₀ (uniqueDiffOn_Icc hb)
        ((hh_cd x₀ hx₀).of_le (mod_cast hj))
        ((hF_cd x₀ hx₀).of_le (mod_cast hj))]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hij : i ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
      rw [hx₀_zero i hij, mul_zero, zero_mul]
  exact fun j hj ↦
    ⟨h_at 0 (Set.left_mem_Icc.mpr hb.le) (fun i hi ↦ (hh_zero i hi).1) j hj,
      h_at b (Set.right_mem_Icc.mpr hb.le) (fun i hi ↦ (hh_zero i hi).2) j hj⟩

/-- Odd `2b`-periodic extension of `z : ℝ → ℝ` from `[0, b]` to `ℝ`. -/
noncomputable def oddPeriodicExtension (b : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  PeriodicExtension.periodicExtend (-b) (2 * b)
    (PeriodicExtension.glueTwo 0 (fun t ↦ -z (-t)) z) x

/-- Definitional unfolding of `oddPeriodicExtension`. -/
theorem oddPeriodicExtension_def (b : ℝ) (z : ℝ → ℝ) :
    oddPeriodicExtension b z =
      PeriodicExtension.periodicExtend (-b) (2 * b)
        (PeriodicExtension.glueTwo 0 (fun t ↦ -z (-t)) z) := by rfl

/-- Evaluation formula for `oddPeriodicExtension`. -/
@[simp, grind =]
theorem oddPeriodicExtension_apply (b : ℝ) (z : ℝ → ℝ) (x : ℝ) :
    oddPeriodicExtension b z x =
      if x < (⌊(x + b) / (2 * b)⌋ : ℝ) * (2 * b) then
        -z ((⌊(x + b) / (2 * b)⌋ : ℝ) * (2 * b) - x)
      else z (x - (⌊(x + b) / (2 * b)⌋ : ℝ) * (2 * b)) := by
  simp [oddPeriodicExtension, PeriodicExtension.periodicExtend_apply,
    PeriodicExtension.glueTwo_apply, PeriodicExtension.periodicWrap_apply]

/-- Pointwise unfolding of `oddPeriodicExtension` via `PeriodicExtension.periodicExtend` and
`PeriodicExtension.glueTwo`. -/
theorem oddPeriodicExtension_eq_periodicExtend (b : ℝ) (z : ℝ → ℝ) (x : ℝ) :
    oddPeriodicExtension b z x =
      PeriodicExtension.periodicExtend (-b) (2 * b)
        (PeriodicExtension.glueTwo 0 (fun t ↦ -z (-t)) z) x := by rfl

/-- Smooth odd `2b`-periodic extension: if `0 < b` and `z` is `C^K` on `[0, b]` with all
within-interval derivatives up to order `K` vanishing at `0` and `b`, then
`Z := oddPeriodicExtension b z` is globally `C^K` on `ℝ`, `2b`-periodic, odd, and agrees with `z`
on `[0, b]`. -/
theorem exists_contDiff_odd_periodic_extension_of_vanishing_jet {b : ℝ} (hb : 0 < b) {K : ℕ}
    {z : ℝ → ℝ} (hz_cd : ContDiffOn ℝ K z (Set.Icc 0 b))
    (hz_zero : ∀ j ≤ K,
      iteratedDerivWithin j z (Set.Icc 0 b) 0 = 0 ∧
        iteratedDerivWithin j z (Set.Icc 0 b) b = 0) :
    let Z := oddPeriodicExtension b z
    ContDiff ℝ K Z ∧ Function.Periodic Z (2 * b) ∧ (∀ x, Z (-x) = -Z x) ∧
      Set.EqOn Z z (Set.Icc 0 b) := by
  intro Z
  let zNeg : ℝ → ℝ := fun t ↦ -z (-t)
  let g : ℝ → ℝ := PeriodicExtension.glueTwo 0 zNeg z
  have hZ_eq : Z = PeriodicExtension.periodicExtend (-b) (2 * b) g :=
    oddPeriodicExtension_def b z
  have hz0 : z 0 = 0 := by
    simpa only [iteratedDerivWithin_zero] using (hz_zero 0 (Nat.zero_le K)).1
  have hzb : z b = 0 := by
    simpa only [iteratedDerivWithin_zero] using (hz_zero 0 (Nat.zero_le K)).2
  have hzNeg_cd : ContDiffOn ℝ K zNeg (Set.Icc (-b) 0) :=
    (contDiff_neg.contDiffOn (s := Set.univ)).comp
      (hz_cd.comp contDiff_neg.contDiffOn (s := Set.Icc (-b) 0) fun t ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (Set.mapsTo_univ _ _)
  have hzNeg_deriv : ∀ j x,
      iteratedDerivWithin j zNeg (Set.Icc (-b) 0) x =
        -((-1 : ℝ) ^ j * iteratedDerivWithin j z (Set.Icc 0 b) (-x)) := by
    intro j x
    change iteratedDerivWithin j (-(fun t ↦ z (-t))) (Set.Icc (-b) 0) x = _
    rw [iteratedDerivWithin_neg, iteratedDerivWithin_comp_neg, Set.neg_Icc, neg_zero, neg_neg,
      smul_eq_mul]
  have hmatch0 : ∀ j ≤ K,
      iteratedDerivWithin j zNeg (Set.Icc (-b) 0) 0 =
        iteratedDerivWithin j z (Set.Icc 0 b) 0 := by
    intro j hj
    rw [hzNeg_deriv, neg_zero, (hz_zero j hj).1, mul_zero, neg_zero]
  have hg_cd : ContDiffOn ℝ K g (Set.Icc (-b) b) :=
    PeriodicExtension.contDiffOn_glueTwo (neg_lt_zero.mpr hb) hb hzNeg_cd hz_cd hmatch0
  have hb2 : -b + 2 * b = b := by ring
  have hg_cd' : ContDiffOn ℝ K g (Set.Icc (-b) (-b + 2 * b)) := by rwa [hb2]
  have hend_deriv : ∀ j ≤ K,
      iteratedDerivWithin j g (Set.Icc (-b) (-b + 2 * b)) (-b) =
        iteratedDerivWithin j g (Set.Icc (-b) (-b + 2 * b)) (-b + 2 * b) := by
    intro j hj
    rw [hb2]
    have hL := PeriodicExtension.iteratedDerivWithin_glueTwo_eqOn_left
      (neg_lt_zero.mpr hb) hb hzNeg_cd hz_cd hmatch0 hj
      (Set.left_mem_Icc.mpr (neg_lt_zero.mpr hb).le)
    have hR := PeriodicExtension.iteratedDerivWithin_glueTwo_eqOn_right
      (neg_lt_zero.mpr hb) hb hzNeg_cd hz_cd hmatch0 hj
      (Set.right_mem_Icc.mpr hb.le)
    have hNegb : iteratedDerivWithin j zNeg (Set.Icc (-b) 0) (-b) = 0 := by
      rw [hzNeg_deriv, neg_neg, (hz_zero j hj).2, mul_zero, neg_zero]
    exact hL.trans (hNegb.trans ((hz_zero j hj).2.symm.trans hR.symm))
  have hP : 0 < 2 * b := by positivity
  have hZ_cd : ContDiff ℝ K Z := by
    rw [hZ_eq]
    exact PeriodicExtension.contDiff_periodicExtend_of_contDiffOn_Icc hP hg_cd' hend_deriv
  have hZ_per : Function.Periodic Z (2 * b) := by
    rw [hZ_eq]
    exact PeriodicExtension.periodic_periodicExtend hP.ne' g
  have hend0 : g (-b) = g (-b + 2 * b) := by
    dsimp only [g]
    rw [hb2, PeriodicExtension.glueTwo_of_lt zNeg z (neg_lt_zero.mpr hb),
      PeriodicExtension.glueTwo_of_le zNeg z hb.le]
    simp [zNeg, hzb]
  have hZ_eqOn_Icc : Set.EqOn Z g (Set.Icc (-b) b) := by
    rw [hZ_eq]
    have h := PeriodicExtension.eqOn_periodicExtend_Icc hP hend0
    rwa [hb2] at h
  have hZ_eqOn : Set.EqOn Z z (Set.Icc 0 b) := by
    intro x hx
    have hx' : x ∈ Set.Icc (-b) b := ⟨by linarith [hx.1], hx.2⟩
    exact (hZ_eqOn_Icc hx').trans (PeriodicExtension.glueTwo_of_le zNeg z hx.1)
  have hg_odd : ∀ y, g (-y) = -g y := by
    intro y
    dsimp only [g]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hny : 0 ≤ -y := by linarith
      rw [PeriodicExtension.glueTwo_of_lt zNeg z hy,
        PeriodicExtension.glueTwo_of_le zNeg z hny]
      simp [zNeg]
    · rw [neg_zero, PeriodicExtension.glueTwo_of_le zNeg z le_rfl, hz0, neg_zero]
    · have hny : -y < 0 := by linarith
      rw [PeriodicExtension.glueTwo_of_le zNeg z hy.le,
        PeriodicExtension.glueTwo_of_lt zNeg z hny]
      simp [zNeg]
  have hZ_odd : ∀ x, Z (-x) = -Z x := by
    intro x
    let y : ℝ := PeriodicExtension.periodicWrap (-b) (2 * b) x
    have hy_mem : y ∈ Set.Ico (-b) (-b + 2 * b) :=
      PeriodicExtension.periodicWrap_mem_Ico (-b) hP x
    have hy_Icc : y ∈ Set.Icc (-b) b := ⟨hy_mem.1, by linarith [hy_mem.2]⟩
    have hny_Icc : -y ∈ Set.Icc (-b) b := ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
    have hZx : Z x = g y := by
      rw [hZ_eq, PeriodicExtension.periodicExtend_apply]
    have hZnx : Z (-x) = Z (-y) := by
      let k : ℤ := -⌊(x - -b) / (2 * b)⌋
      have hnx_eq : -x = -y + (k : ℝ) * (2 * b) := by
        simp only [y, k, PeriodicExtension.periodicWrap_apply]
        push_cast
        ring
      rw [hnx_eq]
      exact hZ_per.int_mul k (-y)
    rw [hZnx, hZ_eqOn_Icc hny_Icc, hg_odd y, hZx]
  exact ⟨hZ_cd, hZ_per, hZ_odd, hZ_eqOn⟩

/-- Smooth odd `2b`-periodic extension of the second derivative `z(x) = v''(x)` of an extended
FIDE solution on `[0, b]` whose cut-off function `h` vanishes to order `K` at `{0, b}`. -/
theorem exists_contDiff_odd_periodic_extension_of_isExtendedFIDESolution {s e b : ℝ}
    {p q r μ h : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ}
    {v : ℝ → ℝ} {K : ℕ} (hb : 0 < b)
    (hv : IsExtendedFIDESolution s e b p q r μ h k D α β v)
    (hh_cd : ContDiffOn ℝ K h (Set.Icc 0 b))
    (hF_cd : ContDiffOn ℝ K
      (fun x ↦ odeComponent p q r x (v x) (derivWithin v (Set.Icc 0 b) x) +
        fredholmIntegralComponent s e μ k v x)
      (Set.Icc 0 b))
    (hh_zero : ∀ j ≤ K,
      iteratedDerivWithin j h (Set.Icc 0 b) 0 = 0 ∧
        iteratedDerivWithin j h (Set.Icc 0 b) b = 0) :
    let z := iteratedDerivWithin 2 v (Set.Icc 0 b)
    let Z := oddPeriodicExtension b z
    ContDiff ℝ K Z ∧ Function.Periodic Z (2 * b) ∧ (∀ x, Z (-x) = -Z x) ∧
      Set.EqOn Z z (Set.Icc 0 b) := by
  intro z Z
  have heq := (isExtendedFIDESolution_iff s e b p q r μ h k D α β v).mp hv |>.2.2.1
  have hz_cd : ContDiffOn ℝ K z (Set.Icc 0 b) :=
    (hh_cd.mul hF_cd).congr fun x hx ↦ by
      dsimp [z]
      rw [heq x hx]
      ring
  have hz_zero : ∀ j ≤ K,
      iteratedDerivWithin j z (Set.Icc 0 b) 0 = 0 ∧
        iteratedDerivWithin j z (Set.Icc 0 b) b = 0 :=
    iteratedDerivWithin_endpoints_of_isExtendedFIDESolution hb hv hh_cd hF_cd hh_zero
  exact exists_contDiff_odd_periodic_extension_of_vanishing_jet hb hz_cd hz_zero

open Pointwise in
/-- Translation invariance of classical FIDE solutions: shifting all functions by `c` translates a
solution on `[s, e]` to a solution on `[s - c, e - c]`. Taking `c = s - δ` shifts `[s, e]` to
`[δ, e - s + δ]`, justifying `s = δ` without loss of generality. -/
theorem isFIDESolution_comp_add_right {s e : ℝ} (c : ℝ) {p q r μ : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {v : ℝ → ℝ}
    (hv : IsFIDESolution s e p q r μ k D α β v) :
    IsFIDESolution (s - c) (e - c) (fun x ↦ p (x + c)) (fun x ↦ q (x + c))
      (fun x ↦ r (x + c)) (fun x ↦ μ (x + c)) (fun x t ↦ k (x + c) (t + c)) D α β
      (fun x ↦ v (x + c)) := by
  rw [isFIDESolution_iff] at hv ⊢
  rcases hv with ⟨hcd, hint, heq, hbd⟩
  have hvadd : c +ᵥ Set.Icc (s - c) (e - c) = Set.Icc s e := by
    ext y
    simp only [Set.mem_vadd_set, Set.mem_Icc, vadd_eq_add]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · intro ⟨hy1, hy2⟩
      exact ⟨y - c, ⟨by linarith, by linarith⟩, by ring⟩
  have hd1 : ∀ x : ℝ,
      derivWithin (fun t ↦ v (t + c)) (Set.Icc (s - c) (e - c)) x =
        derivWithin v (Set.Icc s e) (x + c) := fun x ↦ by
    rw [derivWithin_comp_add_const, hvadd]
  have hd2 : ∀ x : ℝ,
      iteratedDerivWithin 2 (fun t ↦ v (t + c)) (Set.Icc (s - c) (e - c)) x =
        iteratedDerivWithin 2 v (Set.Icc s e) (x + c) := fun x ↦ by
    rw [PaperLib.PeriodicExtension.iteratedDerivWithin_Icc_comp_add_const,
      sub_add_cancel, sub_add_cancel]
  refine ⟨hcd.comp (contDiff_id.add contDiff_const).contDiffOn
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact (hint (x + c) ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp_add_right c
  · intro x hx
    rw [hd2 x, hd1 x, heq (x + c) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    simp only [odeComponent_apply, fredholmIntegralComponent_apply]
    rw [intervalIntegral.integral_comp_add_right (fun t ↦ k (x + c) t * v t) c,
      sub_add_cancel, sub_add_cancel]
  · have hjet : boundaryJet (s - c) (e - c) (fun x ↦ v (x + c)) = boundaryJet s e v := by
      ext i
      fin_cases i <;> simp [boundaryJet_apply, hd1]
    rw [hjet]
    exact hbd

/-! ### 2. Integrated Trigonometric Ansatz, Smoothness, Derivatives, and Mode-Grid Bijection -/

/-- Uniform collocation grid node `x_k = k (b / M)` on `[0, b]`. -/
public noncomputable abbrev collocNode := SineCollocation.halfGridNode

/-- Definitional unfolding of `collocNode`. -/
theorem collocNode_def (b : ℝ) (M : ℕ) : collocNode b M = fun k : ℕ ↦ (k : ℝ) * (b / (M : ℝ)) := by
  rfl

/-- Evaluation formula for `collocNode`. -/
theorem collocNode_apply (b : ℝ) (M k : ℕ) :
    collocNode b M k = (k : ℝ) * (b / (M : ℝ)) := by rfl

/-- Left endpoint grid node `x_0 = 0`. -/
theorem collocNode_zero (b : ℝ) (M : ℕ) : collocNode b M 0 = 0 :=
  SineCollocation.halfGridNode_zero b M

/-- Right endpoint grid node `x_M = b` for `1 ≤ M`. -/
theorem collocNode_self (b : ℝ) {M : ℕ} (hM : 1 ≤ M) : collocNode b M M = b :=
  SineCollocation.halfGridNode_self (by omega) b

/-- Sine-series trigonometric ansatz `z̃_M(x) = ∑_{j=1}^{M-1} B_j sin(j π x / b)`. -/
public noncomputable abbrev ansatzZ := SineCollocation.trigAntiderivDeriv2

/-- Definitional unfolding of `ansatzZ`. -/
theorem ansatzZ_def (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) : ansatzZ b M B = fun x ↦
    ∑ j : Fin (M - 1), B j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) := by rfl

/-- Pointwise evaluation of `ansatzZ`. -/
theorem ansatzZ_apply (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) (x : ℝ) : ansatzZ b M B x =
    ∑ j : Fin (M - 1), B j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) := by rfl

/-- Equivalence of `ansatzZ` with a `0 ≤ j < M` sine sum, since the `j = 0` term vanishes. -/
theorem ansatzZ_eq_sum_range (b : ℝ) (M : ℕ) (bFull : ℕ → ℝ) (x : ℝ) :
    (∑ j ∈ Finset.range M, bFull j * Real.sin ((j : ℝ) * Real.pi * x / b)) =
      ansatzZ b M (fun j ↦ bFull (j.1 + 1)) x := by
  cases M with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', ansatzZ_apply]
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, mul_zero, add_zero]
    exact (Fin.sum_univ_eq_sum_range _ m).symm

/-- Integrated cosine-series ansatz `ũ_M(x) = a₀ - (b / π) ∑_{j=1}^{M-1} (B_j / j) cos(j π x / b)`.
-/
public noncomputable abbrev ansatzU := SineCollocation.trigAntiderivDeriv

/-- Definitional unfolding of `ansatzU`. -/
theorem ansatzU_def (b : ℝ) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) : ansatzU b M a₀ B = fun x ↦
    a₀ - (b / Real.pi) * ∑ j : Fin (M - 1),
      (B j / ((j.1 + 1 : ℕ) : ℝ)) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) := by rfl

/-- Pointwise evaluation of `ansatzU`. -/
theorem ansatzU_apply (b : ℝ) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) (x : ℝ) : ansatzU b M a₀ B x =
    a₀ - (b / Real.pi) * ∑ j : Fin (M - 1),
      (B j / ((j.1 + 1 : ℕ) : ℝ)) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) := by rfl

/-- Doubly integrated trigonometric ansatz
`ṽ_M(x) = a_{-1} + a₀ x - (b / π)² ∑_{j=1}^{M-1} (B_j / j²) sin(j π x / b)`. -/
public noncomputable abbrev ansatzV (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    ℝ → ℝ := SineCollocation.trigAntiderivVal b M a₀ aNeg1 B

/-- Definitional unfolding of `ansatzV`. -/
theorem ansatzV_def (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    ansatzV b M aNeg1 a₀ B = fun x ↦ aNeg1 + a₀ * x - (b / Real.pi) ^ 2 * ∑ j : Fin (M - 1),
      (B j / (((j.1 + 1 : ℕ) : ℝ) ^ 2)) *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) := by rfl

/-- Pointwise evaluation of `ansatzV`. -/
theorem ansatzV_apply (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) (x : ℝ) :
    ansatzV b M aNeg1 a₀ B x = aNeg1 + a₀ * x - (b / Real.pi) ^ 2 * ∑ j : Fin (M - 1),
      (B j / (((j.1 + 1 : ℕ) : ℝ) ^ 2)) *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) := by rfl

/-- `ansatzZ` is `C^∞` on `ℝ`. -/
theorem contDiff_ansatzZ (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) : ContDiff ℝ ⊤ (ansatzZ b M B) :=
  SineCollocation.contDiff_trigAntiderivDeriv2 b M B

/-- `ansatzU` is `C^∞` on `ℝ`. -/
theorem contDiff_ansatzU (b : ℝ) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    ContDiff ℝ ⊤ (ansatzU b M a₀ B) :=
  SineCollocation.contDiff_trigAntiderivDeriv b M a₀ B

/-- `ansatzV` is `C^∞` on `ℝ`. -/
theorem contDiff_ansatzV (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    ContDiff ℝ ⊤ (ansatzV b M aNeg1 a₀ B) :=
  SineCollocation.contDiff_trigAntiderivVal b M a₀ aNeg1 B

/-- Pointwise derivative of `ansatzV` equals `ansatzU` whenever `b ≠ 0`. -/
theorem hasDerivAt_ansatzV {b : ℝ} (hb : b ≠ 0) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ)
    (x : ℝ) : HasDerivAt (ansatzV b M aNeg1 a₀ B) (ansatzU b M a₀ B x) x :=
  SineCollocation.hasDerivAt_trigAntiderivVal hb M a₀ aNeg1 B x

/-- Global derivative of `ansatzV` is `ansatzU` whenever `b ≠ 0`. -/
@[simp]
theorem deriv_ansatzV {b : ℝ} (hb : b ≠ 0) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    deriv (ansatzV b M aNeg1 a₀ B) = ansatzU b M a₀ B :=
  funext fun x ↦ (hasDerivAt_ansatzV hb M aNeg1 a₀ B x).deriv

/-- Pointwise derivative of `ansatzU` equals `ansatzZ` whenever `b ≠ 0`. -/
theorem hasDerivAt_ansatzU {b : ℝ} (hb : b ≠ 0) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) (x : ℝ) :
    HasDerivAt (ansatzU b M a₀ B) (ansatzZ b M B x) x :=
  SineCollocation.hasDerivAt_trigAntiderivDeriv hb M a₀ B x

/-- Global derivative of `ansatzU` is `ansatzZ` whenever `b ≠ 0`. -/
@[simp]
theorem deriv_ansatzU {b : ℝ} (hb : b ≠ 0) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    deriv (ansatzU b M a₀ B) = ansatzZ b M B :=
  funext fun x ↦ (hasDerivAt_ansatzU hb M a₀ B x).deriv

/-- Second iterated derivative of `ansatzV` is `ansatzZ` whenever `b ≠ 0`. -/
theorem iteratedDeriv_two_ansatzV {b : ℝ} (hb : b ≠ 0) (M : ℕ) (aNeg1 a₀ : ℝ)
    (B : Fin (M - 1) → ℝ) : iteratedDeriv 2 (ansatzV b M aNeg1 a₀ B) = ansatzZ b M B := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_ansatzV hb, deriv_ansatzU hb]

private lemma mul_pi_collocNode_div {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) (a : ℝ) (k : ℕ) :
    a * Real.pi * collocNode b M k / b = 2 * Real.pi * a * (k : ℝ) / (2 * (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [collocNode_apply]; field_simp

/-- Grid evaluation of `ansatzZ` at `collocNode b M k`. -/
theorem ansatzZ_collocNode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) (B : Fin (M - 1) → ℝ)
    (k : ℕ) : ansatzZ b M B (collocNode b M k) = ∑ j : Fin (M - 1),
      B j * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ))) := by
  rw [ansatzZ_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pi_collocNode_div hb hM]

/-- Grid evaluation of `ansatzU` at `collocNode b M k`. -/
theorem ansatzU_collocNode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) (a₀ : ℝ)
    (B : Fin (M - 1) → ℝ) (k : ℕ) : ansatzU b M a₀ B (collocNode b M k) =
      a₀ - (b / Real.pi) * ∑ j : Fin (M - 1), (B j / ((j.1 + 1 : ℕ) : ℝ)) *
        Real.cos (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ))) := by
  rw [ansatzU_apply]; congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pi_collocNode_div hb hM]

/-- Grid evaluation of `ansatzV` at `collocNode b M k`. -/
theorem ansatzV_collocNode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) (aNeg1 a₀ : ℝ)
    (B : Fin (M - 1) → ℝ) (k : ℕ) : ansatzV b M aNeg1 a₀ B (collocNode b M k) =
      aNeg1 + a₀ * collocNode b M k - (b / Real.pi) ^ 2 * ∑ j : Fin (M - 1),
        (B j / (((j.1 + 1 : ℕ) : ℝ) ^ 2)) *
          Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ))) := by
  rw [ansatzV_apply]; congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pi_collocNode_div hb hM]

/-- Left endpoint value `ṽ_M(x_0) = a_{-1}`. -/
theorem ansatzV_collocNode_zero (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    ansatzV b M aNeg1 a₀ B (collocNode b M 0) = aNeg1 := by
  rw [collocNode_zero]
  exact SineCollocation.trigAntiderivVal_zero b M a₀ aNeg1 B

/-- Right endpoint value `ṽ_M(x_M) = a_{-1} + a₀ b` for `b ≠ 0` and `1 ≤ M`. -/
theorem ansatzV_collocNode_M {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) (aNeg1 a₀ : ℝ)
    (B : Fin (M - 1) → ℝ) : ansatzV b M aNeg1 a₀ B (collocNode b M M) = aNeg1 + a₀ * b := by
  rw [collocNode_self b hM]
  exact SineCollocation.trigAntiderivVal_end hb M a₀ aNeg1 B

/-- Recovery map `(v_M - v_0) / b` for the linear slope parameter `a₀` from endpoint values. -/
noncomputable def recoverA0 (b v₀ vM : ℝ) : ℝ := (vM - v₀) / b

/-- Definitional unfolding of `recoverA0`. -/
theorem recoverA0_def (b v₀ vM : ℝ) : recoverA0 b v₀ vM = (vM - v₀) / b := by rfl

/-- Evaluation formula for `recoverA0`. -/
@[simp, grind =]
theorem recoverA0_apply (b v₀ vM : ℝ) : recoverA0 b v₀ vM = (vM - v₀) / b := by rfl

/-- Bridge lemma identifying `recoverA0` at grid endpoints with `SineCollocation.recoverSlope`. -/
theorem recoverA0_eq_recoverSlope (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) :
    recoverA0 b (V 0) (V (Fin.last M)) = SineCollocation.recoverSlope b M V := by
  rw [recoverA0_apply, SineCollocation.recoverSlope_apply]

/-- Exact recovery of `a₀` from `ansatzV` at endpoints `x_0` and `x_M`. -/
theorem recoverA0_ansatzV {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) (aNeg1 a₀ : ℝ)
    (B : Fin (M - 1) → ℝ) : recoverA0 b (ansatzV b M aNeg1 a₀ B (collocNode b M 0))
      (ansatzV b M aNeg1 a₀ B (collocNode b M M)) = a₀ := by
  rw [recoverA0_apply, ansatzV_collocNode_zero, ansatzV_collocNode_M hb hM]; field_simp; ring

/-- All-ones vector `I = (1, 1, …, 1)ᵀ` of length `M - 1`. -/
def onesVec (M : ℕ) : Fin (M - 1) → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (M : ℕ) : onesVec M = fun _ ↦ 1 := by rfl

/-- Component formula for `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply (M : ℕ) (k : Fin (M - 1)) : onesVec M k = 1 := by rfl

/-- Alternating sign vector `I_a = (-1, 1, -1, …)ᵀ` of length `M - 1`. -/
def altSignVec (M : ℕ) : Fin (M - 1) → ℝ := fun k ↦ (-1 : ℝ) ^ (k.1 + 1)

/-- Definitional unfolding of `altSignVec`. -/
theorem altSignVec_def (M : ℕ) : altSignVec M = fun k ↦ (-1 : ℝ) ^ (k.1 + 1) := by rfl

/-- Component formula for `altSignVec`. -/
@[simp, grind =]
theorem altSignVec_apply (M : ℕ) (k : Fin (M - 1)) : altSignVec M k = (-1 : ℝ) ^ (k.1 + 1) := by
  rfl

/-- Mode index vector `K = (1, 2, …, M - 1)ᵀ` of length `M - 1`. -/
def modeIdxVec (M : ℕ) : Fin (M - 1) → ℝ := fun k ↦ ((k.1 + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `modeIdxVec`. -/
theorem modeIdxVec_def (M : ℕ) : modeIdxVec M = fun k ↦ ((k.1 + 1 : ℕ) : ℝ) := by rfl

/-- Component formula for `modeIdxVec`. -/
@[simp, grind =]
theorem modeIdxVec_apply (M : ℕ) (k : Fin (M - 1)) :
    modeIdxVec M k = ((k.1 + 1 : ℕ) : ℝ) := by rfl

/-- Squared mode index vector `K² = (1², 2², …, (M - 1)²)ᵀ` of length `M - 1`. -/
def modeSqVec (M : ℕ) : Fin (M - 1) → ℝ := fun k ↦ (((k.1 + 1 : ℕ) : ℝ) ^ 2)

/-- Definitional unfolding of `modeSqVec`. -/
theorem modeSqVec_def (M : ℕ) : modeSqVec M = fun k ↦ (((k.1 + 1 : ℕ) : ℝ) ^ 2) := by rfl

/-- Component formula for `modeSqVec`. -/
@[simp, grind =]
theorem modeSqVec_apply (M : ℕ) (k : Fin (M - 1)) : modeSqVec M k = (((k.1 + 1 : ℕ) : ℝ) ^ 2) := by
  rfl

/-- Reciprocal squared mode index vector `1 / K² = (1 / 1², 1 / 2², …, 1 / (M - 1)²)ᵀ`. -/
noncomputable def invModeSqVec (M : ℕ) : Fin (M - 1) → ℝ := fun k ↦ 1 / (((k.1 + 1 : ℕ) : ℝ) ^ 2)

/-- Definitional unfolding of `invModeSqVec`. -/
theorem invModeSqVec_def (M : ℕ) :
    invModeSqVec M = fun k ↦ 1 / (((k.1 + 1 : ℕ) : ℝ) ^ 2) := by rfl

/-- Component formula for `invModeSqVec`. -/
@[simp, grind =]
theorem invModeSqVec_apply (M : ℕ) (k : Fin (M - 1)) :
    invModeSqVec M k = 1 / (((k.1 + 1 : ℕ) : ℝ) ^ 2) := by rfl

/-- Elementwise (Hadamard) product `u ∘ w` of two real vectors. -/
def hadamardVec {ι : Type*} (u w : ι → ℝ) : ι → ℝ := fun i ↦ u i * w i

/-- Definitional unfolding of `hadamardVec`. -/
theorem hadamardVec_def {ι : Type*} (u w : ι → ℝ) :
    hadamardVec u w = fun i ↦ u i * w i := by rfl

/-- Component formula for `hadamardVec`. -/
@[simp, grind =]
theorem hadamardVec_apply {ι : Type*} (u w : ι → ℝ) (i : ι) :
    hadamardVec u w i = u i * w i := by rfl

/-- Interior slice `(Ve_1, …, Ve_{M-1})ᵀ` extracted from `Ve : Fin (M + 1) → ℝ`. -/
def interiorVec {M : ℕ} (Ve : Fin (M + 1) → ℝ) : Fin (M - 1) → ℝ := fun k ↦ Ve ⟨k.1 + 1, by omega⟩

/-- Definitional unfolding of `interiorVec`. -/
theorem interiorVec_def {M : ℕ} (Ve : Fin (M + 1) → ℝ) :
    interiorVec Ve = fun k ↦ Ve ⟨k.1 + 1, by omega⟩ := by rfl

/-- Component formula for `interiorVec`. -/
@[simp, grind =]
theorem interiorVec_apply {M : ℕ} (Ve : Fin (M + 1) → ℝ) (k : Fin (M - 1)) :
    interiorVec Ve k = Ve ⟨k.1 + 1, by omega⟩ := by rfl

/-- Extended grid evaluation vector `V_e = (ṽ_M(x_0), …, ṽ_M(x_M))ᵀ` of length `M + 1`. -/
noncomputable def ansatzExtVec (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    Fin (M + 1) → ℝ := fun k ↦ ansatzV b M aNeg1 a₀ B (collocNode b M k.1)

/-- Definitional unfolding of `ansatzExtVec`. -/
theorem ansatzExtVec_def (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    ansatzExtVec b M aNeg1 a₀ B = fun k ↦ ansatzV b M aNeg1 a₀ B (collocNode b M k.1) := by rfl

/-- Component formula for `ansatzExtVec`. -/
@[simp, grind =]
theorem ansatzExtVec_apply (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) (k : Fin (M + 1)) :
    ansatzExtVec b M aNeg1 a₀ B k = ansatzV b M aNeg1 a₀ B (collocNode b M k.1) := by rfl

/-- Extended first-derivative grid vector `U_e = (ũ_M(x_0), …, ũ_M(x_M))ᵀ` of length `M + 1`. -/
noncomputable def ansatzDerivExtVec (b : ℝ) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    Fin (M + 1) → ℝ := fun k ↦ ansatzU b M a₀ B (collocNode b M k.1)

/-- Definitional unfolding of `ansatzDerivExtVec`. -/
theorem ansatzDerivExtVec_def (b : ℝ) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    ansatzDerivExtVec b M a₀ B = fun k ↦ ansatzU b M a₀ B (collocNode b M k.1) := by rfl

/-- Component formula for `ansatzDerivExtVec`. -/
@[simp, grind =]
theorem ansatzDerivExtVec_apply (b : ℝ) (M : ℕ) (a₀ : ℝ) (B : Fin (M - 1) → ℝ) (k : Fin (M + 1)) :
    ansatzDerivExtVec b M a₀ B k = ansatzU b M a₀ B (collocNode b M k.1) := by rfl

/-- Interior second-derivative grid vector `Z = (z̃_M(x_1), …, z̃_M(x_{M-1}))ᵀ`. -/
noncomputable def ansatzSecondDerivVec (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) :
    Fin (M - 1) → ℝ := fun k ↦ ansatzZ b M B (collocNode b M (k.1 + 1))

/-- Definitional unfolding of `ansatzSecondDerivVec`. -/
theorem ansatzSecondDerivVec_def (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) :
    ansatzSecondDerivVec b M B = fun k ↦ ansatzZ b M B (collocNode b M (k.1 + 1)) := by rfl

/-- Component formula for `ansatzSecondDerivVec`. -/
@[simp, grind =]
theorem ansatzSecondDerivVec_apply (b : ℝ) (M : ℕ) (B : Fin (M - 1) → ℝ) (k : Fin (M - 1)) :
    ansatzSecondDerivVec b M B k = ansatzZ b M B (collocNode b M (k.1 + 1)) := by rfl

/-- Unnormalized `(M - 1) × (M - 1)` discrete sine matrix `S` with `(j, k)`-entry
`sin(2 π (j + 1)(k + 1) / (2 M))`. -/
public noncomputable abbrev sineMatrix (M : ℕ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  SineCollocation.rawSineMatrix (M - 1)

/-- Entry formula for `sineMatrix`. -/
theorem sineMatrix_apply (M : ℕ) (j k : Fin (M - 1)) : sineMatrix M j k =
    Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) := by
  by_cases hM : M = 0
  · subst hM; exact j.elim0
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    have hm : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM1
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    simp only [SineCollocation.rawSineMatrix_apply, Matrix.discreteSineMode_apply, hm]
    congr 1; push_cast; field_simp

/-- Definitional unfolding of `sineMatrix`. -/
theorem sineMatrix_def (M : ℕ) : sineMatrix M = Matrix.of fun j k ↦
    Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) := by
  ext j k; exact sineMatrix_apply M j k

/-- `sineMatrix M` is symmetric. -/
theorem isSymm_sineMatrix (M : ℕ) : (sineMatrix M).IsSymm :=
  SineCollocation.isSymm_rawSineMatrix (M - 1)

/-- Identification of `Matrix.dstOneMatrix (M - 1)` with `√(2 / M) • sineMatrix M` for `1 ≤ M`. -/
theorem dstOneMatrix_eq_smul_sineMatrix {M : ℕ} (hM : 1 ≤ M) :
    Matrix.dstOneMatrix (M - 1) = Real.sqrt (2 / (M : ℝ)) • sineMatrix M := by
  have hm : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  simpa only [hm] using SineCollocation.dstOneMatrix_eq_sqrt_smul_rawSineMatrix (M - 1)

/-- Expressing `sineMatrix M` in terms of `Matrix.dstOneMatrix (M - 1)` for `1 ≤ M`. -/
theorem sineMatrix_eq_smul_dstOneMatrix {M : ℕ} (hM : 1 ≤ M) :
    sineMatrix M = Real.sqrt ((M : ℝ) / 2) • Matrix.dstOneMatrix (M - 1) := by
  rw [dstOneMatrix_eq_smul_sineMatrix hM, smul_smul, ← Real.sqrt_mul (by positivity)]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [show (M : ℝ) / 2 * (2 / (M : ℝ)) = 1 by field_simp, Real.sqrt_one, one_smul]

/-- Scaled involution law `S² = (M / 2) I` for `sineMatrix M` when `1 ≤ M`. -/
theorem sineMatrix_mul_self {M : ℕ} (hM : 1 ≤ M) :
    sineMatrix M * sineMatrix M = ((M : ℝ) / 2) • (1 : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) := by
  have hm : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  simpa only [hm] using SineCollocation.rawSineMatrix_mul_self (M - 1)

/-- Matrix-vector evaluation `Z = S B` of `ansatzSecondDerivVec`. -/
theorem ansatzSecondDerivVec_eq_sineMatrix_mulVec {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (B : Fin (M - 1) → ℝ) : ansatzSecondDerivVec b M B = (sineMatrix M).mulVec B := by
  ext k; rw [ansatzSecondDerivVec_apply, ansatzZ_collocNode hb hM, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [sineMatrix_apply, mul_comm]; congr 2; ring

/-- Spectral mode recovery operator mapping `(aNeg1, a₀, V)` to `B`. -/
noncomputable def recoverModeB (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (V : Fin (M - 1) → ℝ) :
    Fin (M - 1) → ℝ := (Matrix.diagonal (modeSqVec M) * sineMatrix M).mulVec
  (((2 * aNeg1 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • onesVec M +
    ((2 * a₀ * Real.pi ^ 2) / (b * (M : ℝ) ^ 2)) • modeIdxVec M -
    ((2 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • V)

/-- Definitional unfolding of `recoverModeB`. -/
theorem recoverModeB_def (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (V : Fin (M - 1) → ℝ) :
    recoverModeB b M aNeg1 a₀ V = (Matrix.diagonal (modeSqVec M) * sineMatrix M).mulVec
      (((2 * aNeg1 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • onesVec M +
        ((2 * a₀ * Real.pi ^ 2) / (b * (M : ℝ) ^ 2)) • modeIdxVec M -
        ((2 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • V) := by rfl

/-- Component formula for `recoverModeB`. -/
@[simp, grind =]
theorem recoverModeB_apply (b : ℝ) (M : ℕ) (aNeg1 a₀ : ℝ) (V : Fin (M - 1) → ℝ) (j : Fin (M - 1)) :
    recoverModeB b M aNeg1 a₀ V j = (Matrix.diagonal (modeSqVec M) * sineMatrix M).mulVec
      (((2 * aNeg1 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • onesVec M +
        ((2 * a₀ * Real.pi ^ 2) / (b * (M : ℝ) ^ 2)) • modeIdxVec M -
        ((2 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • V) j := by rfl

/-- Bridge lemma identifying `recoverModeB` on `Ve` with `SineCollocation.recoverSineCoeff`
for `1 ≤ M`. -/
theorem recoverModeB_eq_recoverSineCoeff (b : ℝ) {M : ℕ} (hM : 1 ≤ M) (Ve : Fin (M + 1) → ℝ) :
    recoverModeB b M (Ve 0) (recoverA0 b (Ve 0) (Ve (Fin.last M))) (interiorVec Ve) =
      SineCollocation.recoverSineCoeff b M Ve := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  ext j
  rw [recoverModeB_apply, SineCollocation.recoverSineCoeff_def, Matrix.mulVec, dotProduct]
  have hrow : ∀ r : Fin (M - 1),
      (Matrix.diagonal (modeSqVec M) * sineMatrix M) j r =
        (((j.1 + 1 : ℕ) : ℝ) ^ 2) * SineCollocation.rawSineMatrix (M - 1) j r := fun r ↦ by
    rw [Matrix.diagonal_mul, modeSqVec_apply]
  simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply,
    modeIdxVec_apply, interiorVec_apply, recoverA0_apply]
  by_cases hb : b = 0
  · subst hb; simp
  · field_simp [hb, hM0]; ring

/-- Left-inverse property of mode recovery: `recoverModeB` recovers `B` from the interior values
of `ansatzExtVec b M aNeg1 a₀ B`. -/
theorem recoverModeB_ansatzV {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) (aNeg1 a₀ : ℝ)
    (B : Fin (M - 1) → ℝ) :
    recoverModeB b M aNeg1 a₀ (interiorVec (ansatzExtVec b M aNeg1 a₀ B)) = B := by
  let Ve := ansatzExtVec b M aNeg1 a₀ B
  have hv0 : Ve 0 = aNeg1 := ansatzV_collocNode_zero b M aNeg1 a₀ B
  have ha0 : recoverA0 b (Ve 0) (Ve (Fin.last M)) = a₀ :=
    recoverA0_ansatzV hb hM aNeg1 a₀ B
  have hrec : recoverModeB b M aNeg1 a₀ (interiorVec Ve) =
      SineCollocation.recoverSineCoeff b M Ve := by
    calc recoverModeB b M aNeg1 a₀ (interiorVec Ve)
        = recoverModeB b M (Ve 0) (recoverA0 b (Ve 0) (Ve (Fin.last M))) (interiorVec Ve) := by
          rw [ha0, hv0]
      _ = SineCollocation.recoverSineCoeff b M Ve :=
          recoverModeB_eq_recoverSineCoeff b hM Ve
  have huniq := (SineCollocation.existsUnique_trigAntiderivVal_halfGridNode hb hM Ve).unique
    (y₁ := (SineCollocation.recoverSlope b M Ve, Ve 0, SineCollocation.recoverSineCoeff b M Ve))
    (y₂ := (a₀, aNeg1, B))
    (SineCollocation.trigAntiderivVal_recover_eq hb hM Ve)
    (fun k ↦ (ansatzExtVec_apply b M aNeg1 a₀ B k).symm)
  exact hrec.trans (congrArg (fun p : ℝ × ℝ × (Fin (M - 1) → ℝ) ↦ p.2.2) huniq)

/-- Right-inverse property (mode-grid bijection): any extended grid vector `Ve : Fin (M + 1) → ℝ`
is exactly realized by `ansatzExtVec` using recovered `(Ve 0, recoverA0 b (Ve 0) (Ve M), B)`. -/
theorem ansatzExtVec_recoverModeB {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (Ve : Fin (M + 1) → ℝ) :
    let aNeg1 := Ve 0; let a₀ := recoverA0 b (Ve 0) (Ve (Fin.last M))
    let B := recoverModeB b M aNeg1 a₀ (interiorVec Ve)
    ansatzExtVec b M aNeg1 a₀ B = Ve := by
  intro aNeg1 a₀ B
  have hB : B = SineCollocation.recoverSineCoeff b M Ve :=
    recoverModeB_eq_recoverSineCoeff b hM Ve
  have ha₀ : a₀ = SineCollocation.recoverSlope b M Ve := recoverA0_eq_recoverSlope b M Ve
  ext idx
  rw [ansatzExtVec_apply, hB, ha₀]
  exact SineCollocation.trigAntiderivVal_recover_eq hb hM Ve idx

/-! ### 3. Spectral Integration Matrix `Θ`, Discrete ODE Equivalence, and Literal Formula Note -/

/-- Orthonormal discrete sine matrix `O = √(2 / M) S` of order `M - 1`. -/
public noncomputable abbrev orthoSineMatrix (M : ℕ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.dstOneMatrix (M - 1)

/-- Definitional unfolding of `orthoSineMatrix`. -/
theorem orthoSineMatrix_def (M : ℕ) :
    orthoSineMatrix M = Matrix.dstOneMatrix (M - 1) := by rfl

/-- Entry formula for `orthoSineMatrix`. -/
theorem orthoSineMatrix_apply (M : ℕ) (j k : Fin (M - 1)) :
    orthoSineMatrix M j k = Matrix.dstOneMatrix (M - 1) j k := by rfl

/-- `orthoSineMatrix M = √(2 / M) • sineMatrix M` for `1 ≤ M`. -/
theorem orthoSineMatrix_eq_smul_sineMatrix {M : ℕ} (hM : 1 ≤ M) :
    orthoSineMatrix M = Real.sqrt (2 / (M : ℝ)) • sineMatrix M :=
  dstOneMatrix_eq_smul_sineMatrix hM

/-- Spectral integration matrix `Θ = O · diag(1 / K²) · O` of order `M - 1`. -/
public noncomputable abbrev thetaMatrix (M : ℕ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  SineCollocation.sineInvLaplacianMatrix (M - 1)

/-- Definitional unfolding of `thetaMatrix`. -/
theorem thetaMatrix_def (M : ℕ) : thetaMatrix M =
    orthoSineMatrix M * Matrix.diagonal (invModeSqVec M) * orthoSineMatrix M := by rfl

/-- Entry formula for `thetaMatrix`. -/
theorem thetaMatrix_apply (M : ℕ) (i j : Fin (M - 1)) : thetaMatrix M i j =
    (orthoSineMatrix M * Matrix.diagonal (invModeSqVec M) * orthoSineMatrix M) i j := by rfl

/-- Representation `Θ = (2 / M) • (S · diag(1 / K²) · S)` for `1 ≤ M`. -/
theorem thetaMatrix_eq_smul_sineMatrix {M : ℕ} (hM : 1 ≤ M) :
    thetaMatrix M =
      (2 / (M : ℝ)) • (sineMatrix M * Matrix.diagonal (invModeSqVec M) * sineMatrix M) := by
  rw [thetaMatrix_def, orthoSineMatrix_eq_smul_sineMatrix hM]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ))]

/-- `thetaMatrix M` is symmetric. -/
theorem isSymm_thetaMatrix (M : ℕ) : (thetaMatrix M).IsSymm :=
  SineCollocation.isSymm_sineInvLaplacianMatrix (M - 1)

/-- Exact spectral inverse identity `Θ · (O · diag(K²) · O) = I`. -/
theorem thetaMatrix_mul_inv (M : ℕ) :
    thetaMatrix M * (orthoSineMatrix M * Matrix.diagonal (modeSqVec M) * orthoSineMatrix M) = 1 :=
  SineCollocation.sineInvLaplacianMatrix_mul_sineLaplacianMatrix (M - 1)

/-- Left-inverse companion `(O · diag(K²) · O) · Θ = I`. -/
theorem inv_mul_thetaMatrix (M : ℕ) :
    (orthoSineMatrix M * Matrix.diagonal (modeSqVec M) * orthoSineMatrix M) * thetaMatrix M = 1 :=
  SineCollocation.sineLaplacianMatrix_mul_sineInvLaplacianMatrix (M - 1)

/-- `(thetaMatrix M).mulVec` is injective. -/
theorem thetaMatrix_mulVec_injective (M : ℕ) : Function.Injective (thetaMatrix M).mulVec := by
  intro x y hxy
  simpa only [Matrix.mulVec_mulVec, inv_mul_thetaMatrix, Matrix.one_mulVec] using
    congr_arg (orthoSineMatrix M * Matrix.diagonal (modeSqVec M) * orthoSineMatrix M).mulVec hxy

/-- Action of `thetaMatrix M` on `ansatzSecondDerivVec b M B` in terms of `ansatzExtVec`. -/
theorem thetaMatrix_mulVec_ansatzSecondDerivVec {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    let Ve := ansatzExtVec b M aNeg1 a₀ B; let v₀ := Ve 0
    let vM := Ve (Fin.last M); let V := interiorVec Ve
    (thetaMatrix M).mulVec (ansatzSecondDerivVec b M B) =
      ((v₀ * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • ((M : ℝ) • onesVec M - modeIdxVec M) +
        ((vM * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • modeIdxVec M -
        (Real.pi ^ 2 / b ^ 2) • V := by
  intro Ve v₀ vM V
  ext i
  dsimp only [Ve, v₀, vM, V]
  rw [ansatzSecondDerivVec_def]
  simpa [onesVec_apply, modeIdxVec_apply, interiorVec_apply, ansatzExtVec_apply, Fin.val_last]
    using SineCollocation.sineInvLaplacianMatrix_mulVec_trigAntiderivDeriv2 hb hM a₀ aNeg1 B i

/-- Discrete collocation equivalence: the interior collocation balance
`Z = (R + Q ∘ V + P ∘ U) + G` is equivalent to the spectral-integration discrete ODE equation. -/
theorem collocDynamic_iff_discreteODE {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) (R Q P G : Fin (M - 1) → ℝ) :
    let Ve := ansatzExtVec b M aNeg1 a₀ B; let v₀ := Ve 0
    let vM := Ve (Fin.last M); let V := interiorVec Ve
    let U := fun k : Fin (M - 1) ↦ ansatzDerivExtVec b M a₀ B ⟨k.1 + 1, by omega⟩
    let Z := ansatzSecondDerivVec b M B
    Z = (R + hadamardVec Q V + hadamardVec P U) + G ↔
      ((v₀ * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • ((M : ℝ) • onesVec M - modeIdxVec M) +
        ((vM * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • modeIdxVec M -
        (Real.pi ^ 2 / b ^ 2) • V =
      (thetaMatrix M).mulVec (R + hadamardVec Q V + hadamardVec P U + G) := by
  intro Ve v₀ vM V U Z
  rw [← (thetaMatrix_mulVec_injective M).eq_iff, thetaMatrix_mulVec_ansatzSecondDerivVec hb hM]

/-- Unrepaired spectral matrix `(√(M / 2) • S) · diag(1 / K²)` with inverted orthogonal scaling
and omitted right orthogonal factor. -/
noncomputable def thetaMatrixLiteral (M : ℕ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  (Real.sqrt ((M : ℝ) / 2) • sineMatrix M) * Matrix.diagonal (invModeSqVec M)

/-- Definitional unfolding of `thetaMatrixLiteral`. -/
theorem thetaMatrixLiteral_def (M : ℕ) : thetaMatrixLiteral M =
    (Real.sqrt ((M : ℝ) / 2) • sineMatrix M) * Matrix.diagonal (invModeSqVec M) := by rfl

/-- Entry formula for `thetaMatrixLiteral`. -/
@[simp, grind =]
theorem thetaMatrixLiteral_apply (M : ℕ) (i j : Fin (M - 1)) : thetaMatrixLiteral M i j =
    ((Real.sqrt ((M : ℝ) / 2) • sineMatrix M) * Matrix.diagonal (invModeSqVec M)) i j := by rfl

private lemma sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]

private lemma ansatzV_four_mode0 (k : ℕ) :
    ansatzV 4 4 0 0 ![1, 0, 0] (collocNode 4 4 k) =
      -(16 / Real.pi ^ 2) * Real.sin ((k : ℝ) * Real.pi / 4) := by
  rw [ansatzV_apply, collocNode_apply, Fin.sum_univ_three]; simp; ring_nf

private lemma ansatzU_four_mode0 (k : ℕ) :
    ansatzU 4 4 0 ![1, 0, 0] (collocNode 4 4 k) =
      -(4 / Real.pi) * Real.cos ((k : ℝ) * Real.pi / 4) := by
  rw [ansatzU_apply, collocNode_apply, Fin.sum_univ_three]; simp; ring_nf

private lemma ansatzZ_four_mode0 (k : ℕ) :
    ansatzZ 4 4 ![1, 0, 0] (collocNode 4 4 k) = Real.sin ((k : ℝ) * Real.pi / 4) := by
  rw [ansatzZ_apply, collocNode_apply, Fin.sum_univ_three]; simp; ring_nf

/-- Counterexample on the non-degenerate grid `M = 2² = 4, b = 4, s = 1, e = 3` (`q = 2, N = 8`,
mode `B = (1, 0, 0)ᵀ`, `P = Q = G = 0`, `r(x) = sin(π x / 4)`): `Z = (R + Q ∘ V + P ∘ U) + G`
holds, whereas the discrete ODE equation with `thetaMatrixLiteral` fails (`√2 / 2 ≠ 29 √2 / 36`). -/
theorem counterexample_thetaMatrixLiteral :
    let B : Fin 3 → ℝ := ![1, 0, 0]; let Ve := ansatzExtVec 4 4 0 0 B
    let v₀ := Ve 0; let vM := Ve (Fin.last 4); let V := interiorVec Ve
    let U := fun k : Fin 3 ↦ ansatzDerivExtVec 4 4 0 B ⟨k.1 + 1, by omega⟩
    let Z := ansatzSecondDerivVec 4 4 B; let R := Z
    let Q : Fin 3 → ℝ := 0; let P : Fin 3 → ℝ := 0; let G : Fin 3 → ℝ := 0
    Z = (R + hadamardVec Q V + hadamardVec P U) + G ∧
      (((v₀ * Real.pi ^ 2) / ((4 : ℝ) * (4 : ℝ) ^ 2)) • ((4 : ℝ) • onesVec 4 - modeIdxVec 4) +
          ((vM * Real.pi ^ 2) / ((4 : ℝ) * (4 : ℝ) ^ 2)) • modeIdxVec 4 -
          (Real.pi ^ 2 / (4 : ℝ) ^ 2) • V) 0 ≠
        (thetaMatrixLiteral 4).mulVec (R + hadamardVec Q V + hadamardVec P U + G) 0 := by
  intro B Ve v₀ vM V U Z R Q P G
  have hcomb : R + hadamardVec Q V + hadamardVec P U + G = Z := by
    ext k; simp [R, Q, P, G, hadamardVec_apply]
  refine ⟨hcomb.symm, ?_⟩; rw [hcomb]
  have hv0 : v₀ = 0 := ansatzV_collocNode_zero 4 4 0 0 B
  have hvM : vM = 0 := by
    change ansatzV 4 4 0 0 B (collocNode 4 4 4) = 0
    rw [ansatzV_collocNode_M (by norm_num) (by omega)]; ring
  have hV0 : V 0 = -(16 / Real.pi ^ 2) * (Real.sqrt 2 / 2) := by
    change ansatzV 4 4 0 0 ![1, 0, 0] (collocNode 4 4 1) = _
    rw [ansatzV_four_mode0]; simp [Real.sin_pi_div_four]
  have hlhs : (((v₀ * Real.pi ^ 2) / ((4 : ℝ) * (4 : ℝ) ^ 2)) • ((4 : ℝ) • onesVec 4 -
        modeIdxVec 4) + ((vM * Real.pi ^ 2) / ((4 : ℝ) * (4 : ℝ) ^ 2)) • modeIdxVec 4 -
      (Real.pi ^ 2 / (4 : ℝ) ^ 2) • V) 0 = Real.sqrt 2 / 2 := by
    simp only [hv0, hvM, hV0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      onesVec_apply, modeIdxVec_apply, zero_mul, zero_div, zero_add]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  have hZ0 : Z 0 = Real.sqrt 2 / 2 := by
    change ansatzZ 4 4 ![1, 0, 0] (collocNode 4 4 1) = _; rw [ansatzZ_four_mode0]
    simp [Real.sin_pi_div_four]
  have hZ1 : Z 1 = 1 := by
    change ansatzZ 4 4 ![1, 0, 0] (collocNode 4 4 2) = _; rw [ansatzZ_four_mode0]
    simp [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring]
  have hZ2 : Z 2 = Real.sqrt 2 / 2 := by
    change ansatzZ 4 4 ![1, 0, 0] (collocNode 4 4 3) = _; rw [ansatzZ_four_mode0]
    simp [sin_three_pi_div_four]
  have hrhs : (thetaMatrixLiteral 4).mulVec Z 0 = 29 * Real.sqrt 2 / 36 := by
    rw [thetaMatrixLiteral_def, Matrix.mulVec, dotProduct]
    change ∑ j : Fin 3, ((Real.sqrt (((4 : ℕ) : ℝ) / 2) • sineMatrix 4) *
      Matrix.diagonal (invModeSqVec 4)) 0 j * Z j = _
    rw [Fin.sum_univ_three]
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, sineMatrix_apply,
      invModeSqVec_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hZ0, hZ1, hZ2,
      show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num, show 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) *
        ((0 + 1 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)) = Real.pi / 4 by ring, show 2 * Real.pi *
        ((0 + 1 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)) = Real.pi / 2 by ring,
      show 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * ((2 + 1 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)) =
        3 * Real.pi / 4 by ring, Real.sin_pi_div_four, Real.sin_pi_div_two, sin_three_pi_div_four]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast; linear_combination (5 / 18) * Real.sqrt 2 * hsq2
  rw [hlhs, hrhs]; linarith [Real.sqrt_pos.mpr two_pos]

end Papers.arxiv_2508_09413
