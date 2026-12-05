module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Potential Assumptions, Quadrature Nodes, and Secant Operators

This module formalizes the two-point Gauss–Legendre quadrature nodes `lambdaPlus` and
`lambdaMinus`, the standing potential assumptions `(A.1)–(A.4)` (`HasPotentialA1` ..
`HasPotentialA4`) on `EuclideanSpace ℝ (Fin d)`, the rank-1 symmetric Baillon–Haddad secant
operator `secantHessian` (valid purely under `(A.1)` and `(A.2)`), and the isotropic
`quadraticPotential` witness verifying joint satisfiability of `(A.1)–(A.4)`, all under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».lambdaPlus`, `Papers.«arxiv-2508.16485».lambdaMinus`: two-point
  Gauss–Legendre quadrature nodes `(3 ± √3) / 6` on `[0, 1]`.
* `Papers.«arxiv-2508.16485».hessian`, `Papers.«arxiv-2508.16485».thirdDeriv`: second and third
  derivatives of a scalar potential via `gradient`.
* `Papers.«arxiv-2508.16485».HasPotentialA1` .. `Papers.«arxiv-2508.16485».HasPotentialA4`:
  strong convexity `(A.1)` and Lipschitz continuity of gradient `(A.2)`, Hessian `(A.3)`, and
  third derivative `(A.4)`.
* `Papers.«arxiv-2508.16485».secantHessian`: rank-1 symmetric secant operator satisfying
  `m I ≤ H ≤ M₁ I` and `H (y - x) = ∇ f y - ∇ f x` purely under `(A.1)` and `(A.2)`.
* `Papers.«arxiv-2508.16485».quadraticPotential`: concrete quadratic potential witness verifying
  joint satisfiability of `(A.1)–(A.4)`.

## Source correspondence

* `def:QUICSORT` (quadrature nodes `λ_±`) and `eq:assumption_a1`–`eq:assumption_a4` in
  `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_16485

open Real
open scoped RealInnerProductSpace

/-! ### Two-point Gauss–Legendre quadrature nodes -/

/-- Upper two-point Gauss–Legendre quadrature node `(3 + √3) / 6` on `[0, 1]`. -/
noncomputable def lambdaPlus : ℝ := (3 + √3) / 6

/-- Lower two-point Gauss–Legendre quadrature node `(3 - √3) / 6` on `[0, 1]`. -/
noncomputable def lambdaMinus : ℝ := (3 - √3) / 6

theorem lambdaPlus_def : lambdaPlus = (3 + √3) / 6 := by rw [lambdaPlus]

theorem lambdaMinus_def : lambdaMinus = (3 - √3) / 6 := by rw [lambdaMinus]

/-- The quadrature nodes satisfy `λ₊ + λ₋ = 1`. -/
theorem lambdaPlus_add_lambdaMinus : lambdaPlus + lambdaMinus = 1 := by
  rw [lambdaPlus_def, lambdaMinus_def]
  ring

/-- The quadrature nodes satisfy `λ₊ * λ₋ = 1 / 6`. -/
theorem lambdaPlus_mul_lambdaMinus : lambdaPlus * lambdaMinus = 1 / 6 := by
  rw [lambdaPlus_def, lambdaMinus_def]
  have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  linear_combination -hsq / 36

/-- Second moment exactness of two-point Gauss–Legendre quadrature: `λ₊² + λ₋² = 2 / 3`. -/
theorem lambdaPlus_sq_add_lambdaMinus_sq : lambdaPlus ^ 2 + lambdaMinus ^ 2 = 2 / 3 := by
  rw [lambdaPlus_def, lambdaMinus_def]
  have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  linear_combination hsq / 18

/-- Third moment exactness of two-point Gauss–Legendre quadrature: `λ₊³ + λ₋³ = 1 / 2`. -/
theorem lambdaPlus_cube_add_lambdaMinus_cube : lambdaPlus ^ 3 + lambdaMinus ^ 3 = 1 / 2 := by
  rw [lambdaPlus_def, lambdaMinus_def]
  have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  linear_combination hsq / 12

/-- Positivity of `lambdaPlus`. -/
theorem lambdaPlus_pos : 0 < lambdaPlus := by
  rw [lambdaPlus_def]
  have h0 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Positivity of `lambdaMinus`. -/
theorem lambdaMinus_pos : 0 < lambdaMinus := by
  rw [lambdaMinus_def]
  have hlt : √3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Upper bound `lambdaPlus < 1`. -/
theorem lambdaPlus_lt_one : lambdaPlus < 1 := by
  have h1 := lambdaPlus_add_lambdaMinus
  have h2 := lambdaMinus_pos
  linarith

/-- Upper bound `lambdaMinus < 1`. -/
theorem lambdaMinus_lt_one : lambdaMinus < 1 := by
  have h1 := lambdaPlus_add_lambdaMinus
  have h2 := lambdaPlus_pos
  linarith

/-- Strict ordering `lambdaMinus < lambdaPlus`. -/
theorem lambdaMinus_lt_lambdaPlus : lambdaMinus < lambdaPlus := by
  rw [lambdaMinus_def, lambdaPlus_def]
  have h0 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-! ### Higher derivatives and standing potential assumptions `(A.1)–(A.4)` -/

section PotentialAssumptions

open PaperLib.Optimization.FirstOrder

variable {d : ℕ}

/-- Hessian continuous linear map `∇² f(x) = fderiv ℝ (gradient f) x` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hessian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (gradient f) x

theorem hessian_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessian f x = fderiv ℝ (gradient f) x := by rw [hessian]

@[simp]
theorem hessian_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    hessian f x v = fderiv ℝ (gradient f) x v := by rw [hessian]

/-- Third-derivative bilinear continuous linear map `∇³ f(x) = fderiv ℝ (hessian f) x` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def thirdDeriv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (hessian f) x

theorem thirdDeriv_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    thirdDeriv f x = fderiv ℝ (hessian f) x := by rw [thirdDeriv]

@[simp]
theorem thirdDeriv_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v u : EuclideanSpace ℝ (Fin d)) :
    thirdDeriv f x v u = fderiv ℝ (hessian f) x v u := by rw [thirdDeriv]

/-- Assumption `(A.1)`: `f` is everywhere differentiable and `m`-strongly convex (`0 < m`). -/
def HasPotentialA1 (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < m ∧ Differentiable ℝ f ∧ StrongConvexOn Set.univ m f

theorem hasPotentialA1_def (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPotentialA1 m f ↔ 0 < m ∧ Differentiable ℝ f ∧ StrongConvexOn Set.univ m f := by
  rw [HasPotentialA1]

/-- Characterization of `(A.1)` via the tangent lower bound
`f x + ⟪∇ f x, y - x⟫ + (m / 2) * ‖x - y‖ ^ 2 ≤ f y`. -/
theorem hasPotentialA1_iff_tangent {m : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasPotentialA1 m f ↔
      0 < m ∧ Differentiable ℝ f ∧
        ∀ x y, f x + ⟪gradient f x, y - x⟫ + (m / 2) * ‖x - y‖ ^ 2 ≤ f y := by
  rw [hasPotentialA1_def]
  constructor
  · rintro ⟨hm, hdiff, hsc⟩
    refine ⟨hm, hdiff, fun x y ↦ ?_⟩
    have hg : ∀ z ∈ Set.univ, HasGradientAt f (gradient f z) z :=
      fun z _ ↦ (hdiff z).hasGradientAt
    have hle :=
      (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ hg).1 hsc
        x (Set.mem_univ _) y (Set.mem_univ _)
    rwa [norm_sub_rev] at hle
  · rintro ⟨hm, hdiff, hle⟩
    refine ⟨hm, hdiff, ?_⟩
    have hg : ∀ z ∈ Set.univ, HasGradientAt f (gradient f z) z :=
      fun z _ ↦ (hdiff z).hasGradientAt
    refine (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ hg).2 ?_
    intro x _ y _
    simpa only [norm_sub_rev] using hle x y

/-- Positivity of `m` from `(A.1)`. -/
theorem HasPotentialA1.pos {m : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (h : HasPotentialA1 m f) :
    0 < m :=
  (hasPotentialA1_def m f).1 h |>.1

/-- Global differentiability of `f` from `(A.1)`. -/
theorem HasPotentialA1.differentiable {m : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA1 m f) : Differentiable ℝ f :=
  ((hasPotentialA1_def m f).1 h).2.1

/-- Strong convexity on `Set.univ` from `(A.1)`. -/
theorem HasPotentialA1.strongConvexOn {m : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA1 m f) : StrongConvexOn Set.univ m f :=
  ((hasPotentialA1_def m f).1 h).2.2

/-- Monotonicity of `gradient f` under `(A.1)`: `m * ‖y - x‖ ^ 2 ≤ ⟪∇ f y - ∇ f x, y - x⟫`. -/
theorem HasPotentialA1.mul_norm_sq_le_inner_grad_sub {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (h : HasPotentialA1 m f) (x y : EuclideanSpace ℝ (Fin d)) :
    m * ‖y - x‖ ^ 2 ≤ ⟪gradient f y - gradient f x, y - x⟫ := by
  have hg : ∀ z ∈ Set.univ, HasGradientAt f (gradient f z) z :=
    fun z _ ↦ (h.differentiable z).hasGradientAt
  exact (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ hg).1
    h.strongConvexOn x (Set.mem_univ _) y (Set.mem_univ _)

/-- Assumption `(A.2)`: `f` is differentiable and `gradient f` is `M₁`-Lipschitz continuous. -/
def HasPotentialA2 (M₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧ 0 ≤ M₁ ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ M₁ * ‖x - y‖

theorem hasPotentialA2_def (M₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPotentialA2 M₁ f ↔
      Differentiable ℝ f ∧ 0 ≤ M₁ ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤ M₁ * ‖x - y‖ := by
  rw [HasPotentialA2]

/-- Global differentiability of `f` from `(A.2)`. -/
theorem HasPotentialA2.differentiable {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA2 M₁ f) : Differentiable ℝ f :=
  ((hasPotentialA2_def M₁ f).1 h).1

/-- Nonnegativity of `M₁` from `(A.2)`. -/
theorem HasPotentialA2.nonneg {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA2 M₁ f) : 0 ≤ M₁ :=
  ((hasPotentialA2_def M₁ f).1 h).2.1

/-- Gradient Lipschitz bound from `(A.2)`. -/
theorem HasPotentialA2.lipschitz {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA2 M₁ f) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x - gradient f y‖ ≤ M₁ * ‖x - y‖ :=
  ((hasPotentialA2_def M₁ f).1 h).2.2 x y

/-- Equivalence between `HasPotentialA2 M₁ f` and `TauCeti.HasLipschitzGrad M₁ f (gradient f)`. -/
theorem hasPotentialA2_iff_hasLipschitzGrad {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasPotentialA2 M₁ f ↔ TauCeti.HasLipschitzGrad M₁ f (gradient f) := by
  rw [hasPotentialA2_def, TauCeti.hasLipschitzGrad_iff]
  constructor
  · rintro ⟨hdiff, hM, hlip⟩
    exact ⟨hM, fun x ↦ (hasGradientAt_iff_hasFDerivAt_innerSL).1 (hdiff x).hasGradientAt, hlip⟩
  · rintro ⟨hM, hfd, hlip⟩
    exact ⟨fun x ↦ (hfd x).differentiableAt, hM, hlip⟩

/-- If `0 < d`, then `(A.1)` and `(A.2)` imply `m ≤ M₁` and hence `0 < M₁`. -/
theorem HasPotentialA1.le_of_a2 {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : 0 < d) (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) : m ≤ M₁ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    let e0 : EuclideanSpace ℝ (Fin d) := 0
    let e1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hne : e0 ≠ e1 := by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
      simp [e0, e1] at this
    exact ⟨⟨e0, e1, hne⟩⟩
  exact ha1.strongConvexOn.le_of_hasLipschitzGrad (hasPotentialA2_iff_hasLipschitzGrad.1 ha2)

/-- Assumption `(A.3)`: `f` is twice differentiable and `hessian f` is `M₂`-Lipschitz. -/
def HasPotentialA3 (M₂ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧ 0 ≤ M₂ ∧
    ∀ x y v, ‖hessian f x v - hessian f y v‖ ≤ M₂ * ‖x - y‖ * ‖v‖

theorem hasPotentialA3_def (M₂ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPotentialA3 M₂ f ↔
      Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧ 0 ≤ M₂ ∧
        ∀ x y v, ‖hessian f x v - hessian f y v‖ ≤ M₂ * ‖x - y‖ * ‖v‖ := by
  rw [HasPotentialA3]

/-- Differentiability of `f` from `(A.3)`. -/
theorem HasPotentialA3.differentiable {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA3 M₂ f) : Differentiable ℝ f :=
  ((hasPotentialA3_def M₂ f).1 h).1

/-- Differentiability of `gradient f` from `(A.3)`. -/
theorem HasPotentialA3.differentiable_gradient {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA3 M₂ f) : Differentiable ℝ (gradient f) :=
  ((hasPotentialA3_def M₂ f).1 h).2.1

/-- Nonnegativity of `M₂` from `(A.3)`. -/
theorem HasPotentialA3.nonneg {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA3 M₂ f) : 0 ≤ M₂ :=
  ((hasPotentialA3_def M₂ f).1 h).2.2.1

/-- Pointwise Hessian Lipschitz bound from `(A.3)`. -/
theorem HasPotentialA3.lipschitz {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA3 M₂ f) (x y v : EuclideanSpace ℝ (Fin d)) :
    ‖hessian f x v - hessian f y v‖ ≤ M₂ * ‖x - y‖ * ‖v‖ :=
  ((hasPotentialA3_def M₂ f).1 h).2.2.2 x y v

/-- Operator-norm Lipschitz bound on `hessian f` under `(A.3)`. -/
theorem HasPotentialA3.lipschitzWith_hessian {M₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f) :
    LipschitzWith M₂.toNNReal (hessian f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp_rw [dist_eq_norm]
  rw [Real.coe_toNNReal M₂ ha3.nonneg]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ha3.nonneg (norm_nonneg (x - y)))
    fun v ↦ ?_
  simpa only [sub_apply] using ha3.lipschitz x y v

/-- Under `(A.3)`, `f` is `C²` (`ContDiff ℝ 2 f`). -/
theorem HasPotentialA3.contDiff_two {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) : ContDiff ℝ 2 f := by
  have hcont_hess : Continuous (hessian f) := ha3.lipschitzWith_hessian.continuous
  have hfd_eq : fderiv ℝ (gradient f) = hessian f := by
    ext x v i
    rw [hessian_apply]
  have hc1_grad : ContDiff ℝ 1 (gradient f) :=
    contDiff_one_iff_fderiv.mpr ⟨ha3.differentiable_gradient, by simpa only [hfd_eq]⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨ha3.differentiable, by simp, ?_⟩
  have hfd : fderiv ℝ f = fun x ↦ innerSL ℝ (gradient f x) := by
    funext x
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.1 (ha3.differentiable x).hasGradientAt).fderiv
  rw [hfd]
  exact (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hc1_grad

/-- Symmetry of the Hessian `hessian f x` under `(A.3)`. -/
theorem HasPotentialA3.hessian_isSymmetric {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (x : EuclideanSpace ℝ (Fin d)) :
    (hessian f x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := by
  rw [hessian_def]
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient (.of_forall ha3.differentiable)
    (ha3.differentiable_gradient x).hasFDerivAt

/-- Identity `⟪hessian f x v, w⟫ = fderiv ℝ (fderiv ℝ f) x v w` when `f` and `gradient f` are
differentiable. -/
theorem inner_hessian_eq_fderiv_two {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : Differentiable ℝ f) (hdiff2 : Differentiable ℝ (gradient f))
    (x v w : EuclideanSpace ℝ (Fin d)) :
    ⟪hessian f x v, w⟫ = fderiv ℝ (fderiv ℝ f) x v w := by
  have hfd : fderiv ℝ f = fun y ↦ innerSL ℝ (gradient f y) := by
    funext y
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.1 (hdiff y).hasGradientAt).fderiv
  have hlin : HasFDerivAt (fun y ↦ innerSL ℝ (gradient f y))
      ((innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp (fderiv ℝ (gradient f) x)) x :=
    (innerSL ℝ).hasFDerivAt.comp x (hdiff2 x).hasFDerivAt
  rw [hfd, hlin.fderiv]
  simp [hessian_apply, real_inner_comm]

/-- Under `(A.2)`, `‖hessian f x‖ ≤ M₁` for all `x`. -/
theorem HasPotentialA2.norm_hessian_le {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessian f x‖ ≤ M₁ := by
  have hlip : LipschitzWith M₁.toNNReal (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simp_rw [dist_eq_norm]
    rw [Real.coe_toNNReal M₁ ha2.nonneg]
    exact ha2.lipschitz a b
  have hle := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  simpa only [hessian_def, Real.coe_toNNReal M₁ ha2.nonneg] using hle

/-- Under `(A.1)` and `Differentiable ℝ (gradient f)`, `m * ‖v‖ ^ 2 ≤ ⟪hessian f x v, v⟫` for all
`x, v`. -/
theorem HasPotentialA1.mul_norm_sq_le_inner_hessian {m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    (hdiff2 : Differentiable ℝ (gradient f)) (x v : EuclideanSpace ℝ (Fin d)) :
    m * ‖v‖ ^ 2 ≤ ⟪hessian f x v, v⟫ := by
  have hd : HasDerivAt (fun t : ℝ ↦ ⟪gradient f (x + t • v), v⟫)
      ⟪hessian f x v, v⟫ 0 := by
    have h1 : HasFDerivAt (gradient f) (hessian f x) x := by
      rw [hessian_def]
      exact (hdiff2 x).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hg : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • v)) (hessian f x v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 h2 (by simp)
    have hlin : HasDerivAt (fun t : ℝ ↦ (innerSL ℝ v) (gradient f (x + t • v)))
        (innerSL ℝ v (hessian f x v)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (innerSL ℝ v).hasFDerivAt hg
    simpa [real_inner_comm] using hlin
  have hdiff_quot : ∀ t : ℝ, 0 < t →
      m * ‖v‖ ^ 2 ≤ (⟪gradient f (x + t • v), v⟫ - ⟪gradient f x, v⟫) / t := by
    intro t ht
    have hmon := ha1.mul_norm_sq_le_inner_grad_sub x (x + t • v)
    have hsub : x + t • v - x = t • v := by simp
    rw [hsub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
      inner_sub_left] at hmon
    have hmul : m * (t * ‖v‖ ^ 2) ≤ ⟪gradient f (x + t • v), v⟫ - ⟪gradient f x, v⟫ := by
      nlinarith
    rw [le_div_iff₀ ht]
    linarith
  have htend := hd.tendsto_slope_zero_right
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at htend
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simpa only [div_eq_inv_mul] using hdiff_quot t ht

/-- Pointwise Hessian norm bounds `m * ‖v‖ ≤ ‖hessian f x v‖ ≤ M₁ * ‖v‖` under
`(A.1)`, `(A.2)`, and `Differentiable ℝ (gradient f)`. -/
theorem norm_hessian_apply_bounds {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (hdiff2 : Differentiable ℝ (gradient f)) (x v : EuclideanSpace ℝ (Fin d)) :
    m * ‖v‖ ≤ ‖hessian f x v‖ ∧ ‖hessian f x v‖ ≤ M₁ * ‖v‖ := by
  refine ⟨?_, ?_⟩
  · by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 := ha1.mul_norm_sq_le_inner_hessian hdiff2 x v
      have h2 := real_inner_le_norm (hessian f x v) v
      nlinarith
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ha2.norm_hessian_le x) (norm_nonneg _))

/-- Assumption `(A.4)`: `f` is thrice differentiable and `thirdDeriv f` is `M₃`-Lipschitz. -/
def HasPotentialA4 (M₃ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧ Differentiable ℝ (hessian f) ∧ 0 ≤ M₃ ∧
    ∀ x y v u, ‖thirdDeriv f x v u - thirdDeriv f y v u‖ ≤ M₃ * ‖x - y‖ * ‖v‖ * ‖u‖

theorem hasPotentialA4_def (M₃ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPotentialA4 M₃ f ↔
      Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧ Differentiable ℝ (hessian f) ∧
        0 ≤ M₃ ∧
        ∀ x y v u, ‖thirdDeriv f x v u - thirdDeriv f y v u‖ ≤ M₃ * ‖x - y‖ * ‖v‖ * ‖u‖ := by
  rw [HasPotentialA4]

/-- Differentiability of `f` from `(A.4)`. -/
theorem HasPotentialA4.differentiable {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA4 M₃ f) : Differentiable ℝ f :=
  ((hasPotentialA4_def M₃ f).1 h).1

/-- Differentiability of `gradient f` from `(A.4)`. -/
theorem HasPotentialA4.differentiable_gradient {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA4 M₃ f) : Differentiable ℝ (gradient f) :=
  ((hasPotentialA4_def M₃ f).1 h).2.1

/-- Differentiability of `hessian f` from `(A.4)`. -/
theorem HasPotentialA4.differentiable_hessian {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA4 M₃ f) : Differentiable ℝ (hessian f) :=
  ((hasPotentialA4_def M₃ f).1 h).2.2.1

/-- Nonnegativity of `M₃` from `(A.4)`. -/
theorem HasPotentialA4.nonneg {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA4 M₃ f) : 0 ≤ M₃ :=
  ((hasPotentialA4_def M₃ f).1 h).2.2.2.1

/-- Pointwise third-derivative Lipschitz bound from `(A.4)`. -/
theorem HasPotentialA4.lipschitz {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HasPotentialA4 M₃ f) (x y v u : EuclideanSpace ℝ (Fin d)) :
    ‖thirdDeriv f x v u - thirdDeriv f y v u‖ ≤ M₃ * ‖x - y‖ * ‖v‖ * ‖u‖ :=
  ((hasPotentialA4_def M₃ f).1 h).2.2.2.2 x y v u

/-- Operator-norm Lipschitz bound on `thirdDeriv f` under `(A.4)`. -/
theorem HasPotentialA4.lipschitzWith_thirdDeriv {M₃ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha4 : HasPotentialA4 M₃ f) :
    LipschitzWith M₃.toNNReal (thirdDeriv f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp_rw [dist_eq_norm]
  rw [Real.coe_toNNReal M₃ ha4.nonneg]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ha4.nonneg (norm_nonneg (x - y)))
    fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg ha4.nonneg (norm_nonneg (x - y))) (norm_nonneg v)) fun u ↦ ?_
  simpa only [sub_apply] using ha4.lipschitz x y v u

/-- Under `(A.4)`, `f` is `C³` (`ContDiff ℝ 3 f`). -/
theorem HasPotentialA4.contDiff_three {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) : ContDiff ℝ 3 f := by
  have hcont_t : Continuous (thirdDeriv f) := ha4.lipschitzWith_thirdDeriv.continuous
  have hfd_t : fderiv ℝ (hessian f) = thirdDeriv f := by
    ext x v u i
    rw [thirdDeriv_apply]
  have hc1_hess : ContDiff ℝ 1 (hessian f) :=
    contDiff_one_iff_fderiv.mpr ⟨ha4.differentiable_hessian, by simpa only [hfd_t]⟩
  have hfd_g : fderiv ℝ (gradient f) = hessian f := by
    ext x v i
    rw [hessian_apply]
  have hc2_grad : ContDiff ℝ 2 (gradient f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    exact ⟨ha4.differentiable_gradient, by simp, by simpa only [hfd_g]⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨ha4.differentiable, by simp, ?_⟩
  have hfd : fderiv ℝ f = fun x ↦ innerSL ℝ (gradient f x) := by
    funext x
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.1 (ha4.differentiable x).hasGradientAt).fderiv
  rw [hfd]
  exact (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hc2_grad

/-- Under `(A.3)`, `‖thirdDeriv f x‖ ≤ M₂`. -/
theorem HasPotentialA3.norm_thirdDeriv_le {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖thirdDeriv f x‖ ≤ M₂ := by
  have hle := norm_fderiv_le_of_lipschitz ℝ ha3.lipschitzWith_hessian (x₀ := x)
  simpa only [thirdDeriv_def, Real.coe_toNNReal M₂ ha3.nonneg] using hle

/-- Pointwise bound `‖thirdDeriv f x v u‖ ≤ M₂ * ‖v‖ * ‖u‖` under `(A.3)`. -/
theorem HasPotentialA3.norm_thirdDeriv_apply_le {M₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha3 : HasPotentialA3 M₂ f)
    (x v u : EuclideanSpace ℝ (Fin d)) :
    ‖thirdDeriv f x v u‖ ≤ M₂ * ‖v‖ * ‖u‖ := by
  refine (ContinuousLinearMap.le_opNorm₂ (thirdDeriv f x) v u).trans ?_
  gcongr
  exact ha3.norm_thirdDeriv_le x

end PotentialAssumptions

/-! ### Rank-1 symmetric Baillon–Haddad secant operator -/

section SecantOperator

variable {d : ℕ}

/-- Rank-1 symmetric secant operator `H(x, y)` satisfying `H(x, y)(y - x) = ∇ f y - ∇ f x` and
`m I ≤ H(x, y) ≤ M₁ I` purely under `(A.1)` and `(A.2)`, without requiring `C²` regularity. -/
noncomputable def secantHessian (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let u := gradient f y - gradient f x - m • (y - x)
  let s := ⟪u, y - x⟫
  m • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
    if s = 0 then 0 else s⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ u) u

theorem secantHessian_def (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    secantHessian m f x y =
      m • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        if ⟪gradient f y - gradient f x - m • (y - x), y - x⟫ = 0 then 0
        else (⟪gradient f y - gradient f x - m • (y - x), y - x⟫)⁻¹ •
          ContinuousLinearMap.smulRight
            (innerSL ℝ (gradient f y - gradient f x - m • (y - x)))
            (gradient f y - gradient f x - m • (y - x)) := by
  rw [secantHessian]

@[simp]
theorem secantHessian_apply (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y v : EuclideanSpace ℝ (Fin d)) :
    secantHessian m f x y v =
      m • v +
        if ⟪gradient f y - gradient f x - m • (y - x), y - x⟫ = 0 then 0
        else (⟪gradient f y - gradient f x - m • (y - x), v⟫ /
          ⟪gradient f y - gradient f x - m • (y - x), y - x⟫) •
          (gradient f y - gradient f x - m • (y - x)) := by
  rw [secantHessian_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
  split_ifs with hs
  · simp
  · simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul,
      div_eq_inv_mul]

private theorem baillon_haddad_residual_le {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (x y : EuclideanSpace ℝ (Fin d)) :
    let u := gradient f y - gradient f x - m • (y - x)
    ‖u‖ ^ 2 ≤ (M₁ - m) * ⟪u, y - x⟫ := by
  intro u
  by_cases hM : M₁ = 0
  · have hnt : ¬ Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      intro _
      have hmM := ha1.strongConvexOn.le_of_hasLipschitzGrad
        (hasPotentialA2_iff_hasLipschitzGrad.1 ha2)
      linarith [ha1.pos]
    rw [not_nontrivial_iff_subsingleton] at hnt
    dsimp only [u]
    rw [Subsingleton.elim x y]
    simp
  · have hMpos : 0 < M₁ := lt_of_le_of_ne ha2.nonneg (Ne.symm hM)
    have hnes := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad ha1.pos hMpos
      ha1.strongConvexOn (hasPotentialA2_iff_hasLipschitzGrad.1 ha2) y x
    have hsum : 0 < m + M₁ := add_pos ha1.pos hMpos
    have hmul : m * M₁ * ‖y - x‖ ^ 2 + ‖gradient f y - gradient f x‖ ^ 2 ≤
        (m + M₁) * ⟪gradient f y - gradient f x, y - x⟫ := by
      have h1 := mul_le_mul_of_nonneg_left hnes hsum.le
      have hne : m + M₁ ≠ 0 := hsum.ne'
      have heq : (m + M₁) * (m * M₁ / (m + M₁) * ‖y - x‖ ^ 2 +
          1 / (m + M₁) * ‖gradient f y - gradient f x‖ ^ 2) =
          m * M₁ * ‖y - x‖ ^ 2 + ‖gradient f y - gradient f x‖ ^ 2 := by
        field_simp
      linarith
    have hunorm : ‖u‖ ^ 2 =
        ‖gradient f y - gradient f x‖ ^ 2 - 2 * m * ⟪gradient f y - gradient f x, y - x⟫ +
          m ^ 2 * ‖y - x‖ ^ 2 := by
      dsimp only [u]
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ha1.pos.le, real_inner_smul_right]
      ring
    have huin : ⟪u, y - x⟫ = ⟪gradient f y - gradient f x, y - x⟫ - m * ‖y - x‖ ^ 2 := by
      dsimp only [u]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith

/-- Fundamental secant identity `(secantHessian m f x y) (y - x) = ∇ f y - ∇ f x`. -/
theorem secantHessian_sub {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (x y : EuclideanSpace ℝ (Fin d)) :
    secantHessian m f x y (y - x) = gradient f y - gradient f x := by
  rw [secantHessian_apply]
  set u := gradient f y - gradient f x - m • (y - x)
  set s := ⟪u, y - x⟫
  split_ifs with hs
  · have hres := baillon_haddad_residual_le ha1 ha2 x y
    change ‖u‖ ^ 2 ≤ (M₁ - m) * s at hres
    rw [hs, mul_zero] at hres
    have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hres (sq_nonneg _)))
    dsimp only [u] at hu0
    rw [sub_eq_zero] at hu0
    simp [hu0]
  · rw [div_self hs, one_smul]
    dsimp only [u]
    abel

/-- Symmetry `⟪secantHessian m f x y v, w⟫ = ⟪v, secantHessian m f x y w⟫`. -/
theorem secantHessian_isSymmetric (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y v w : EuclideanSpace ℝ (Fin d)) :
    ⟪secantHessian m f x y v, w⟫ = ⟪v, secantHessian m f x y w⟫ := by
  rw [secantHessian_apply, secantHessian_apply]
  split_ifs with hs
  · simp [real_inner_smul_right, real_inner_comm]
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (gradient f y - gradient f x - m • (y - x)) v]
    ring

/-- Lower Loewner bound `m * ‖v‖ ^ 2 ≤ ⟪secantHessian m f x y v, v⟫` under `(A.1)` and `(A.2)`. -/
theorem mul_norm_sq_le_inner_secantHessian {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (x y v : EuclideanSpace ℝ (Fin d)) :
    m * ‖v‖ ^ 2 ≤ ⟪secantHessian m f x y v, v⟫ := by
  rw [secantHessian_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  set u := gradient f y - gradient f x - m • (y - x)
  set s := ⟪u, y - x⟫
  split_ifs with hs
  · simp
  · have hres := baillon_haddad_residual_le ha1 ha2 x y
    change ‖u‖ ^ 2 ≤ (M₁ - m) * s at hres
    have hs_nonneg : 0 ≤ s := by
      have hs0 := ha1.mul_norm_sq_le_inner_grad_sub x y
      dsimp only [s, u]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs)
    rw [real_inner_smul_left]
    have hsq : 0 ≤ ⟪u, v⟫ * ⟪u, v⟫ / s := div_nonneg (mul_self_nonneg _) hs_pos.le
    linarith [show ⟪u, v⟫ / s * ⟪u, v⟫ = ⟪u, v⟫ * ⟪u, v⟫ / s by ring]

/-- Upper Loewner bound `⟪secantHessian m f x y v, v⟫ ≤ M₁ * ‖v‖ ^ 2` under `(A.1)` and `(A.2)`. -/
theorem inner_secantHessian_le_mul_norm_sq {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (x y v : EuclideanSpace ℝ (Fin d)) :
    ⟪secantHessian m f x y v, v⟫ ≤ M₁ * ‖v‖ ^ 2 := by
  rw [secantHessian_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  set u := gradient f y - gradient f x - m • (y - x)
  set s := ⟪u, y - x⟫
  by_cases hd : d = 0
  · subst hd
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  · have hmM : m ≤ M₁ := ha1.le_of_a2 (Nat.pos_of_ne_zero hd) ha2
    split_ifs with hs
    · simp only [inner_zero_left, add_zero]
      exact mul_le_mul_of_nonneg_right hmM (sq_nonneg _)
    · have hs_nonneg : 0 ≤ s := by
        have hs0 := ha1.mul_norm_sq_le_inner_grad_sub x y
        dsimp only [s, u]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        linarith
      have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs)
      have hres := baillon_haddad_residual_le ha1 ha2 x y
      change ‖u‖ ^ 2 ≤ (M₁ - m) * s at hres
      have hcs : ⟪u, v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        have h := abs_real_inner_le_norm u v
        have hsq := sq_le_sq' (by nlinarith [abs_nonneg ⟪u, v⟫]) h
        simpa [mul_pow, sq_abs] using hsq
      have hdiv : ⟪u, v⟫ ^ 2 / s ≤ (M₁ - m) * ‖v‖ ^ 2 := by
        rw [div_le_iff₀ hs_pos]
        nlinarith [sq_nonneg ‖v‖]
      rw [real_inner_smul_left]
      nlinarith [show ⟪u, v⟫ / s * ⟪u, v⟫ = ⟪u, v⟫ ^ 2 / s by ring]

/-- Operator-norm bound `‖secantHessian m f x y v‖ ≤ M₁ * ‖v‖` under `(A.1)` and `(A.2)`. -/
theorem norm_secantHessian_apply_le {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (x y v : EuclideanSpace ℝ (Fin d)) :
    ‖secantHessian m f x y v‖ ≤ M₁ * ‖v‖ := by
  by_cases hd : d = 0
  · subst hd
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  · have hmM : m ≤ M₁ := ha1.le_of_a2 (Nat.pos_of_ne_zero hd) ha2
    have hMpos : 0 < M₁ := lt_of_lt_of_le ha1.pos hmM
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMpos.le (norm_nonneg _)), mul_pow,
      ← real_inner_self_eq_norm_sq, secantHessian_apply]
    set u := gradient f y - gradient f x - m • (y - x)
    set s := ⟪u, y - x⟫
    split_ifs with hs
    · rw [add_zero, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ha1.pos.le,
        mul_pow]
      gcongr
      exact ha1.pos.le
    · have hs_nonneg : 0 ≤ s := by
        have hs0 := ha1.mul_norm_sq_le_inner_grad_sub x y
        dsimp only [s, u]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        linarith
      have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs)
      have hres := baillon_haddad_residual_le ha1 ha2 x y
      change ‖u‖ ^ 2 ≤ (M₁ - m) * s at hres
      have hcs : ⟪u, v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        have h := abs_real_inner_le_norm u v
        have hsq := sq_le_sq' (by nlinarith [abs_nonneg ⟪u, v⟫]) h
        simpa [mul_pow, sq_abs] using hsq
      have hq : ⟪u, v⟫ ^ 2 / s ≤ (M₁ - m) * ‖v‖ ^ 2 := by
        rw [div_le_iff₀ hs_pos]
        nlinarith [sq_nonneg ‖v‖]
      have hur : ‖u‖ ^ 2 / s ≤ M₁ - m := (div_le_iff₀ hs_pos).mpr (by linarith)
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]
      have hid :
          m * (m * ‖v‖ ^ 2) + m * (⟪u, v⟫ / s * ⟪u, v⟫) +
            (⟪u, v⟫ / s * (m * ⟪u, v⟫) + ⟪u, v⟫ / s * (⟪u, v⟫ / s * ‖u‖ ^ 2)) =
            m ^ 2 * ‖v‖ ^ 2 + (2 * m + ‖u‖ ^ 2 / s) * (⟪u, v⟫ ^ 2 / s) := by
        ring
      rw [hid]
      have h0q : 0 ≤ ⟪u, v⟫ ^ 2 / s := div_nonneg (sq_nonneg _) hs_pos.le
      have hmul : (2 * m + ‖u‖ ^ 2 / s) * (⟪u, v⟫ ^ 2 / s) ≤
          (m + M₁) * ((M₁ - m) * ‖v‖ ^ 2) :=
        mul_le_mul (by linarith) hq h0q (by linarith [ha1.pos])
      linarith [show m ^ 2 * ‖v‖ ^ 2 + (m + M₁) * ((M₁ - m) * ‖v‖ ^ 2) = M₁ ^ 2 * ‖v‖ ^ 2 by ring]

end SecantOperator

/-! ### Quadratic potential witness verifying joint non-vacuity of `(A.1)–(A.4)` -/

section QuadraticWitness

/-- Isotropic quadratic potential `f(x) = (c / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def quadraticPotential {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (c / 2) * ‖x‖ ^ 2

theorem quadraticPotential_def {d : ℕ} (c : ℝ) :
    quadraticPotential (d := d) c = fun x ↦ (c / 2) * ‖x‖ ^ 2 := by
  ext x; rw [quadraticPotential]

@[simp]
theorem quadraticPotential_apply {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadraticPotential c x = (c / 2) * ‖x‖ ^ 2 := by
  rw [quadraticPotential]

/-- Gradient of `quadraticPotential c` is `x ↦ c • x`. -/
theorem gradient_quadraticPotential {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (quadraticPotential c) x = c • x := by
  have heq : quadraticPotential (d := d) c = fun y ↦ c / 2 * ‖y‖ ^ 2 + 0 := by
    ext y; simp
  rw [heq]
  exact TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin d)) c 0 x

private theorem differentiable_quadraticPotential {d : ℕ} (c : ℝ) :
    Differentiable ℝ (quadraticPotential (d := d) c) := by
  have heq : quadraticPotential (d := d) c = fun y ↦ c / 2 * ‖y‖ ^ 2 + 0 := by
    ext y; simp
  rw [heq]
  intro x
  exact (TauCeti.hasGradientAt_mul_norm_sq_add c 0 x).differentiableAt

/-- `quadraticPotential c` satisfies `(A.1)` with constant `c` whenever `0 < c`. -/
theorem hasPotentialA1_quadraticPotential {d : ℕ} {c : ℝ} (hc : 0 < c) :
    HasPotentialA1 c (quadraticPotential (d := d) c) := by
  refine ⟨hc, differentiable_quadraticPotential c, ?_⟩
  rw [quadraticPotential_def]
  exact TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin d)) c

/-- `quadraticPotential c` satisfies `(A.2)` with Lipschitz constant `c` whenever `0 ≤ c`. -/
theorem hasPotentialA2_quadraticPotential {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    HasPotentialA2 c (quadraticPotential (d := d) c) := by
  refine ⟨differentiable_quadraticPotential c, hc, fun x y ↦ ?_⟩
  rw [gradient_quadraticPotential, gradient_quadraticPotential, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hc]

/-- `quadraticPotential c` satisfies `(A.3)` with `M₂ = 0`. -/
theorem hasPotentialA3_quadraticPotential {d : ℕ} (c : ℝ) :
    HasPotentialA3 0 (quadraticPotential (d := d) c) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hgrad : gradient (quadraticPotential (d := d) c) = L := by
    ext x i
    rw [gradient_quadraticPotential]
    simp [L]
  have hhess : ∀ x : EuclideanSpace ℝ (Fin d), hessian (quadraticPotential c) x = L := by
    intro x
    rw [hessian_def, hgrad]
    exact L.hasFDerivAt.fderiv
  refine ⟨differentiable_quadraticPotential c, ?_, le_rfl, ?_⟩
  · rw [hgrad]
    exact L.differentiable
  · intro x y v
    rw [hhess, hhess, sub_self, norm_zero]
    simp

/-- `quadraticPotential c` satisfies `(A.4)` with `M₃ = 0`. -/
theorem hasPotentialA4_quadraticPotential {d : ℕ} (c : ℝ) :
    HasPotentialA4 0 (quadraticPotential (d := d) c) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hgrad : gradient (quadraticPotential (d := d) c) = L := by
    ext x i
    rw [gradient_quadraticPotential]
    simp [L]
  have hhess_eq : hessian (quadraticPotential (d := d) c) = fun _ ↦ L := by
    ext x v i
    rw [hessian_def, hgrad, L.hasFDerivAt.fderiv]
  have hthird : ∀ x : EuclideanSpace ℝ (Fin d),
      thirdDeriv (quadraticPotential c) x = 0 := by
    intro x
    rw [thirdDeriv_def, hhess_eq, fderiv_const_apply]
  refine ⟨differentiable_quadraticPotential c, ?_, ?_, le_rfl, ?_⟩
  · rw [hgrad]
    exact L.differentiable
  · rw [hhess_eq]
    exact differentiable_const _
  · intro x y v u
    rw [hthird, hthird]
    simp

end QuadraticWitness

end Papers.arxiv_2508_16485

end
