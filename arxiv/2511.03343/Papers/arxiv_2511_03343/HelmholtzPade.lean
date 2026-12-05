module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Walsken, Matthias Ehrhardt, Pavel
   Petrov, "A Spectral Split-Step Padé Method for Guided Wave Propagation", arXiv:2511.03343
   (v1), https://arxiv.org/abs/2511.03343. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Dimensional Helmholtz Factorization and Split-Step Padé Approximation

Formalization of the split-step Padé framework for the two-dimensional Helmholtz equation in a
guided-wave medium (`paper.tex`, Section `\label{S2}`):
the planar Helmholtz operator, one-way parabolic factorization and exact operator-exponential
propagator on a complex Banach space, smooth modal sine-wave solutions, and the partial-fraction
representation of the split-step Padé propagation step.

## Main declarations

* **2D Helmholtz equation & abstract one-way factorization**:
  - `Papers.«arxiv-2511.03343».isHelmholtz2DSol`, `Papers.«arxiv-2511.03343».IsHelmholtz2DOn`:
    pointwise and set-wise two-dimensional Helmholtz equation using second iterated derivatives.
  - `Papers.«arxiv-2511.03343».exactPropagator`: abstract one-way exponential propagator
    $\exp(i h S)$ on a complex Banach space, with `Papers.«arxiv-2511.03343».exactPropagator_zero`,
    `Papers.«arxiv-2511.03343».exactPropagator_add`,
    `Papers.«arxiv-2511.03343».hasDerivAt_exactPropagator`,
    `Papers.«arxiv-2511.03343».second_deriv_add_sq_exactPropagator`,
    `Papers.«arxiv-2511.03343».hasDerivAt_deriv_of_hasDerivAt_oneWay`, and Cauchy uniqueness
    `Papers.«arxiv-2511.03343».eq_exactPropagator_of_hasDerivAt`.
  - `Papers.«arxiv-2511.03343».helmholtzSineWave`: concrete modal sine-wave witness satisfying the
    constant-wavenumber Helmholtz equation, homogeneous Dirichlet boundary conditions at $z = 0$
    and $z = H$, smoothness `Papers.«arxiv-2511.03343».contDiff_helmholtzSineWave`, non-vacuity
    `Papers.«arxiv-2511.03343».helmholtzSineWave_nonzero`, and the one-way propagation law.
* **Split-Step Padé partial-fraction representation**:
  - `Papers.«arxiv-2511.03343».padePartialFracRational`,
    `Papers.«arxiv-2511.03343».padeSumFormRational`, and
    `Papers.«arxiv-2511.03343».padeSumFormRational_eq_padePartialFracRational`: equivalence of
    the rational sum form and partial-fraction expansion.
  - `Papers.«arxiv-2511.03343».padeOperatorStep`,
    `Papers.«arxiv-2511.03343».padeOperatorStep_eq_inverse_sum`,
    `Papers.«arxiv-2511.03343».existsUnique_one_add_smul_apply_eq`, and
    `Papers.«arxiv-2511.03343».padeOperatorStep_eigenmode`: operator-level split-step Padé update
    and unique solvability of the constituent linear systems.

## Source correspondence (`paper.tex`, `arXiv:2511.03343v1`)

* Section `\label{S2}` ("The Split-Step Padé Method"):
  - Two-dimensional Helmholtz equation (`\label{HE}`):
    `Papers.«arxiv-2511.03343».isHelmholtz2DSol`, `Papers.«arxiv-2511.03343».IsHelmholtz2DOn`,
    `Papers.«arxiv-2511.03343».helmholtzSineWave`,
    `Papers.«arxiv-2511.03343».isHelmholtz2DSol_helmholtzSineWave`,
    `Papers.«arxiv-2511.03343».contDiff_helmholtzSineWave`,
    `Papers.«arxiv-2511.03343».helmholtzSineWave_nonzero`.
  - One-way parabolic factorization and equation (`\label{PDPE}`):
    `Papers.«arxiv-2511.03343».hasDerivAt_deriv_of_hasDerivAt_oneWay`,
    `Papers.«arxiv-2511.03343».iteratedDeriv_two_add_sq_eq_zero_of_hasDerivAt`,
    `Papers.«arxiv-2511.03343».exactPropagator`,
    `Papers.«arxiv-2511.03343».second_deriv_add_sq_exactPropagator`,
    `Papers.«arxiv-2511.03343».eq_exactPropagator_of_hasDerivAt`.
  - Split-step Padé partial-fraction expansion and Helmholtz-type linear systems
    (`\label{eq:1dhelmholtz}`):
    `Papers.«arxiv-2511.03343».padePartialFracRational`,
    `Papers.«arxiv-2511.03343».padeSumFormRational`,
    `Papers.«arxiv-2511.03343».padeSumFormRational_eq_padePartialFracRational`,
    `Papers.«arxiv-2511.03343».padeOperatorStep`,
    `Papers.«arxiv-2511.03343».padeOperatorStep_eq_inverse_sum`,
    `Papers.«arxiv-2511.03343».existsUnique_one_add_smul_apply_eq`.
-/

public section

namespace Papers.arxiv_2511_03343

open scoped Topology

/-! ### 1. Two-Dimensional Helmholtz Equation and One-Way Parabolic Factorization -/

/-- Pointwise two-dimensional Helmholtz equation
$\partial_r^2 u(r, z) + \partial_z^2 u(r, z) + k(r, z)^2 u(r, z) = 0$. -/
def isHelmholtz2DSol (k u : ℝ × ℝ → ℂ) (r z : ℝ) : Prop :=
  iteratedDeriv 2 (fun t ↦ u (t, z)) r +
    iteratedDeriv 2 (fun ζ ↦ u (r, ζ)) z + k (r, z) ^ 2 * u (r, z) = 0

/-- Definitional equation for `isHelmholtz2DSol`. -/
theorem isHelmholtz2DSol_def (k u : ℝ × ℝ → ℂ) (r z : ℝ) :
    isHelmholtz2DSol k u r z =
      (iteratedDeriv 2 (fun t ↦ u (t, z)) r +
        iteratedDeriv 2 (fun ζ ↦ u (r, ζ)) z + k (r, z) ^ 2 * u (r, z) = 0) := by
  rfl

/-- Characterization of `isHelmholtz2DSol` in terms of second iterated derivatives. -/
@[simp, grind =]
theorem isHelmholtz2DSol_iff (k u : ℝ × ℝ → ℂ) (r z : ℝ) :
    isHelmholtz2DSol k u r z ↔
      iteratedDeriv 2 (fun t ↦ u (t, z)) r +
        iteratedDeriv 2 (fun ζ ↦ u (r, ζ)) z + k (r, z) ^ 2 * u (r, z) = 0 :=
  Iff.rfl

/-- Domain-wide two-dimensional Helmholtz solution predicate on a subset
$U \subseteq \mathbb{R}^2$. -/
def IsHelmholtz2DOn (k u : ℝ × ℝ → ℂ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, isHelmholtz2DSol k u p.1 p.2

/-- Definitional equation for `IsHelmholtz2DOn`. -/
theorem isHelmholtz2DOn_def (k u : ℝ × ℝ → ℂ) (U : Set (ℝ × ℝ)) :
    IsHelmholtz2DOn k u U = ∀ p ∈ U, isHelmholtz2DSol k u p.1 p.2 := by
  rfl

/-- Characterization of `IsHelmholtz2DOn`. -/
@[simp, grind =]
theorem isHelmholtz2DOn_iff (k u : ℝ × ℝ → ℂ) (U : Set (ℝ × ℝ)) :
    IsHelmholtz2DOn k u U ↔ ∀ p ∈ U, isHelmholtz2DSol k u p.1 p.2 :=
  Iff.rfl

section BanachOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Abstract one-way exponential propagator $\exp(\mathrm{i} h S)$ generated by a bounded complex
linear operator $S$ over step size $h \in \mathbb{R}$. -/
noncomputable def exactPropagator (S : E →L[ℂ] E) (h : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp (((h : ℂ) * Complex.I) • S)

/-- Definitional equation for `exactPropagator`. -/
theorem exactPropagator_def (S : E →L[ℂ] E) (h : ℝ) :
    exactPropagator S h = NormedSpace.exp (((h : ℂ) * Complex.I) • S) := by
  rfl

/-- At zero step size, `exactPropagator` reduces to the identity operator. -/
@[simp]
theorem exactPropagator_zero (S : E →L[ℂ] E) : exactPropagator S 0 = 1 := by
  simp [exactPropagator_def]

/-- Operator-factorization identity: every curve satisfying the one-way evolution equation
$\partial_r u = \mathrm{i} S u$ also satisfies $\partial_r (\partial_r u) = -S^2 u$. -/
theorem hasDerivAt_deriv_of_hasDerivAt_oneWay {S : E →L[ℂ] E} {u : ℝ → E}
    (hu : ∀ r, HasDerivAt u (Complex.I • S (u r)) r) (r : ℝ) :
    HasDerivAt (deriv u) (-(S ^ 2) (u r)) r := by
  have hderiv_eq : deriv u = fun t ↦ Complex.I • S (u t) := by
    funext t
    exact (hu t).deriv
  rw [hderiv_eq]
  have hSu : HasDerivAt (fun t ↦ S (u t)) (S (Complex.I • S (u r))) r :=
    ((S.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt r (hu r)
  have hISu : HasDerivAt (fun t ↦ Complex.I • S (u t)) (Complex.I • S (Complex.I • S (u r))) r :=
    hSu.const_smul Complex.I
  refine hISu.congr_deriv ?_
  rw [map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, sq,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Second-order abstract Helmholtz identity $(\partial_r^2 + S^2) u = 0$ for any solution of the
one-way equation $\partial_r u = \mathrm{i} S u$. -/
theorem iteratedDeriv_two_add_sq_eq_zero_of_hasDerivAt {S : E →L[ℂ] E} {u : ℝ → E}
    (hu : ∀ r, HasDerivAt u (Complex.I • S (u r)) r) (r : ℝ) :
    iteratedDeriv 2 u r + (S ^ 2) (u r) = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_of_hasDerivAt_oneWay hu r).deriv]
  exact neg_add_cancel _

section Complete

variable [CompleteSpace E]

/-- Semigroup composition law for `exactPropagator`. -/
theorem exactPropagator_add (S : E →L[ℂ] E) (h₁ h₂ : ℝ) :
    exactPropagator S (h₁ + h₂) = (exactPropagator S h₁).comp (exactPropagator S h₂) := by
  let hNA : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hcomm : Commute (((h₁ : ℂ) * Complex.I) • S) (((h₂ : ℂ) * Complex.I) • S) :=
    ((Commute.refl S).smul_left _).smul_right _
  simp only [exactPropagator_def, Complex.ofReal_add, add_mul, add_smul]
  rw [NormedSpace.exp_add_of_commute hcomm, ContinuousLinearMap.mul_def]

/-- Pointwise evaluation of the semigroup composition law for `exactPropagator`. -/
theorem exactPropagator_add_apply (S : E →L[ℂ] E) (h₁ h₂ : ℝ) (u₀ : E) :
    exactPropagator S (h₁ + h₂) u₀ = exactPropagator S h₁ (exactPropagator S h₂ u₀) := by
  rw [exactPropagator_add, ContinuousLinearMap.comp_apply]

/-- Derivative of the operator-valued propagator `r ↦ exactPropagator S r`. -/
theorem hasDerivAt_exactPropagator (S : E →L[ℂ] E) (r : ℝ) :
    HasDerivAt (exactPropagator S) (Complex.I • (S.comp (exactPropagator S r))) r := by
  let hNA : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ _
  have hfun : exactPropagator S = fun t : ℝ ↦ NormedSpace.exp (t • (Complex.I • S)) := by
    funext t
    rw [exactPropagator_def, ← Complex.coe_smul, smul_smul, mul_comm (t : ℂ) Complex.I]
  rw [hfun]
  refine (_root_.hasDerivAt_exp_smul_const' (Complex.I • S) r).congr_deriv ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp]

/-- Derivative of an orbit `r ↦ exactPropagator S r u₀` under the one-way propagator. -/
theorem hasDerivAt_exactPropagator_apply (S : E →L[ℂ] E) (u₀ : E) (r : ℝ) :
    HasDerivAt (fun t ↦ exactPropagator S t u₀) (Complex.I • S (exactPropagator S r u₀)) r := by
  let eval : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E u₀).restrictScalars ℝ
  exact (eval.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_exactPropagator S r)).congr_deriv rfl

/-- An orbit `t ↦ exactPropagator S t u₀` satisfies the abstract second-order equation
$(\partial_r^2 + S^2) u = 0$. -/
theorem second_deriv_add_sq_exactPropagator (S : E →L[ℂ] E) (u₀ : E) (r : ℝ) :
    iteratedDeriv 2 (fun t ↦ exactPropagator S t u₀) r + (S ^ 2) (exactPropagator S r u₀) = 0 :=
  iteratedDeriv_two_add_sq_eq_zero_of_hasDerivAt (hasDerivAt_exactPropagator_apply S u₀) r

/-- Operator-level second-order equation $(\partial_r^2 + S^2)\exp(\mathrm{i} r S) = 0$. -/
theorem second_deriv_add_sq_exactPropagator_op (S : E →L[ℂ] E) (r : ℝ) :
    iteratedDeriv 2 (exactPropagator S) r + (S ^ 2).comp (exactPropagator S r) = 0 := by
  have hderiv_eq : deriv (exactPropagator S) =
      fun t ↦ Complex.I • (S.comp (exactPropagator S t)) := by
    funext t
    exact (hasDerivAt_exactPropagator S t).deriv
  have hcomp : HasDerivAt (fun t ↦ S.comp (exactPropagator S t))
      (S.comp (Complex.I • (S.comp (exactPropagator S r)))) r := by
    have hmul : HasDerivAt (fun t ↦ S * exactPropagator S t)
        (S * (Complex.I • (S.comp (exactPropagator S r)))) r :=
      (hasDerivAt_const r S).mul (hasDerivAt_exactPropagator S r) |>.congr_deriv (by simp)
    simpa only [ContinuousLinearMap.mul_def] using hmul
  have hd2 : HasDerivAt (deriv (exactPropagator S))
      (-((S ^ 2).comp (exactPropagator S r))) r := by
    rw [hderiv_eq]
    refine (hcomp.const_smul Complex.I).congr_deriv ?_
    ext x
    simp [sq, smul_smul]
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
  exact neg_add_cancel _

/-- Uniqueness for the abstract one-way Cauchy problem: any solution to
$\partial_r u = \mathrm{i} S u$ on $\mathbb{R}$ equals `exactPropagator S (r - r₀) (u r₀)`. -/
theorem eq_exactPropagator_of_hasDerivAt {S : E →L[ℂ] E} {u : ℝ → E}
    (hu : ∀ r, HasDerivAt u (Complex.I • S (u r)) r) (r₀ r : ℝ) :
    u r = exactPropagator S (r - r₀) (u r₀) := by
  let hNA : NormedAlgebra ℝ (E →L[ℂ] E) := .restrictScalars ℝ ℂ _
  let R : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  let A : E →L[ℂ] E := Complex.I • S
  let ψ : ℝ → E := fun t ↦ exactPropagator S (-t) (u t)
  have hψ_deriv : ∀ t, HasDerivAt ψ 0 t := by
    intro t
    have hfun : (fun s : ℝ ↦ exactPropagator S (-s)) =
        fun s : ℝ ↦ NormedSpace.exp ((-s) • A) := by
      funext s
      rw [exactPropagator_def]
      simp [A, ← Complex.coe_smul, smul_smul, mul_comm]
    have hexp_neg : HasDerivAt (fun s ↦ exactPropagator S (-s))
        (-((exactPropagator S (-t)) * A)) t := by
      rw [hfun]
      have h1 := (_root_.hasDerivAt_exp_smul_const A (-t)).scomp t (hasDerivAt_neg t)
      refine h1.congr_deriv ?_
      have hval : NormedSpace.exp ((-t) • A) = exactPropagator S (-t) := (congrFun hfun t).symm
      rw [hval, neg_one_smul]
    have hexp_real : HasDerivAt (fun s ↦ (exactPropagator S (-s)).restrictScalars ℝ)
        ((-((exactPropagator S (-t)) * A)).restrictScalars ℝ) t :=
      R.hasFDerivAt.comp_hasDerivAt t hexp_neg
    have hcomb := hexp_real.clm_apply (hu t)
    refine hcomb.congr_deriv ?_
    change (-((exactPropagator S (-t)) * A)) (u t) + (exactPropagator S (-t)) (A (u t)) = 0
    rw [neg_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, neg_add_cancel]
  have hdiff : Differentiable ℝ ψ := fun t ↦ (hψ_deriv t).differentiableAt
  have hderiv_zero : ∀ t, deriv ψ t = 0 := fun t ↦ (hψ_deriv t).deriv
  have hconst : ψ r = ψ r₀ := is_const_of_deriv_eq_zero hdiff hderiv_zero r r₀
  have happly := congrArg (exactPropagator S r) hconst
  dsimp only [ψ] at happly
  rw [← exactPropagator_add_apply, ← exactPropagator_add_apply, add_neg_cancel,
    exactPropagator_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    ← sub_eq_add_neg] at happly
  exact happly

end Complete

end BanachOperator

/-! ### 2. Concrete Modal Sine-Wave Witness -/

/-- Modal sine-wave function
$(r, z) \mapsto \exp(\mathrm{i} \kappa r) \sin\bigl((m + 1) \pi z / H\bigr)$ on $\mathbb{R}^2$. -/
noncomputable def helmholtzSineWave (H : ℝ) (κ : ℂ) (m : ℕ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * κ * p.1) *
    Complex.ofReal (Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * p.2 / H))

/-- Definitional equation for `helmholtzSineWave`. -/
theorem helmholtzSineWave_def (H : ℝ) (κ : ℂ) (m : ℕ) (p : ℝ × ℝ) :
    helmholtzSineWave H κ m p =
      Complex.exp (Complex.I * κ * p.1) *
        Complex.ofReal (Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * p.2 / H)) := by
  rfl

/-- Coordinate evaluation of `helmholtzSineWave`. -/
@[simp, grind =]
theorem helmholtzSineWave_apply (H : ℝ) (κ : ℂ) (m : ℕ) (r z : ℝ) :
    helmholtzSineWave H κ m (r, z) =
      Complex.exp (Complex.I * κ * r) *
        Complex.ofReal (Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z / H)) := by
  rfl

/-- Homogeneous Dirichlet boundary condition at $z = 0$ for `helmholtzSineWave`. -/
theorem helmholtzSineWave_zero_right (H : ℝ) (κ : ℂ) (m : ℕ) (r : ℝ) :
    helmholtzSineWave H κ m (r, 0) = 0 := by
  simp

/-- Homogeneous Dirichlet boundary condition at $z = H$ for `helmholtzSineWave` when $H \ne 0$. -/
theorem helmholtzSineWave_height_right {H : ℝ} (hH : H ≠ 0) (κ : ℂ) (m : ℕ) (r : ℝ) :
    helmholtzSineWave H κ m (r, H) = 0 := by
  rw [helmholtzSineWave_apply, mul_div_cancel_right₀ _ hH, Real.sin_nat_mul_pi,
    Complex.ofReal_zero, mul_zero]

/-- Range derivative of `helmholtzSineWave`: $\partial_r u = \mathrm{i}\kappa u$. -/
theorem hasDerivAt_helmholtzSineWave_fst (H : ℝ) (κ : ℂ) (m : ℕ) (r z : ℝ) :
    HasDerivAt (fun t ↦ helmholtzSineWave H κ m (t, z))
      (Complex.I * κ * helmholtzSineWave H κ m (r, z)) r := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * κ * t))
      (Complex.exp (Complex.I * κ * r) * (Complex.I * κ)) r := by
    have hinner : HasDerivAt (fun w : ℂ ↦ Complex.I * κ * w) (Complex.I * κ) (r : ℂ) := by
      simpa using (hasDerivAt_id (r : ℂ)).const_mul (Complex.I * κ)
    exact ((Complex.hasDerivAt_exp (Complex.I * κ * r)).comp (r : ℂ) hinner).comp_ofReal
  simp only [helmholtzSineWave_apply]
  refine (hexp.mul_const _).congr_deriv ?_
  ring

/-- Propagator shift law in range for `helmholtzSineWave`:
$u(r + h, z) = \exp(\mathrm{i}\kappa h)\, u(r, z)$. -/
theorem helmholtzSineWave_add_fst (H : ℝ) (κ : ℂ) (m : ℕ) (r h z : ℝ) :
    helmholtzSineWave H κ m (r + h, z) =
      Complex.exp (Complex.I * κ * h) * helmholtzSineWave H κ m (r, z) := by
  simp only [helmholtzSineWave_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private lemma iteratedDeriv_two_helmholtzSineWave_fst (H : ℝ) (κ : ℂ) (m : ℕ) (r z : ℝ) :
    iteratedDeriv 2 (fun t ↦ helmholtzSineWave H κ m (t, z)) r =
      -(κ ^ 2) * helmholtzSineWave H κ m (r, z) := by
  have hderiv1 : deriv (fun t ↦ helmholtzSineWave H κ m (t, z)) =
      fun t ↦ Complex.I * κ * helmholtzSineWave H κ m (t, z) := by
    funext t
    exact (hasDerivAt_helmholtzSineWave_fst H κ m t z).deriv
  have hderiv2 : HasDerivAt (deriv (fun t ↦ helmholtzSineWave H κ m (t, z)))
      (-(κ ^ 2) * helmholtzSineWave H κ m (r, z)) r := by
    rw [hderiv1]
    refine ((hasDerivAt_helmholtzSineWave_fst H κ m r z).const_mul (Complex.I * κ)).congr_deriv ?_
    calc
      Complex.I * κ * (Complex.I * κ * helmholtzSineWave H κ m (r, z))
          = (Complex.I * Complex.I) * (κ ^ 2) * helmholtzSineWave H κ m (r, z) := by ring
      _ = -(κ ^ 2) * helmholtzSineWave H κ m (r, z) := by rw [Complex.I_mul_I]; ring
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv2.deriv]

private lemma iteratedDeriv_two_helmholtzSineWave_snd (H : ℝ) (κ : ℂ) (m : ℕ) (r z : ℝ) :
    iteratedDeriv 2 (fun ζ ↦ helmholtzSineWave H κ m (r, ζ)) z =
      -((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2 * helmholtzSineWave H κ m (r, z) := by
  let ω : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / H
  let a : ℂ := Complex.exp (Complex.I * κ * r)
  have harg : ∀ ζ : ℝ, ((m + 1 : ℕ) : ℝ) * Real.pi * ζ / H = ω * ζ := fun ζ ↦ by
    dsimp [ω]; ring
  have hfun : (fun ζ ↦ helmholtzSineWave H κ m (r, ζ)) =
      fun ζ ↦ a * Complex.ofReal (Real.sin (ω * ζ)) := by
    funext ζ
    rw [helmholtzSineWave_apply, harg]
  have hd1 : ∀ ζ : ℝ, HasDerivAt (fun t ↦ a * Complex.ofReal (Real.sin (ω * t)))
      (a * (ω : ℂ) * Complex.ofReal (Real.cos (ω * ζ))) ζ := by
    intro ζ
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (Real.cos (ω * ζ) * (ω * 1)) ζ :=
      (((hasDerivAt_id ζ).const_mul ω).sin)
    refine (hsin.ofReal_comp.const_mul a).congr_deriv ?_
    push_cast
    ring
  have hderiv1 : deriv (fun ζ ↦ helmholtzSineWave H κ m (r, ζ)) =
      fun ζ ↦ a * (ω : ℂ) * Complex.ofReal (Real.cos (ω * ζ)) := by
    funext ζ
    rw [hfun]
    exact (hd1 ζ).deriv
  have hd2 : HasDerivAt (deriv (fun ζ ↦ helmholtzSineWave H κ m (r, ζ)))
      (-((ω : ℂ) ^ 2) * helmholtzSineWave H κ m (r, z)) z := by
    rw [hderiv1]
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * z) * (ω * 1)) z :=
      (((hasDerivAt_id z).const_mul ω).cos)
    refine (hcos.ofReal_comp.const_mul (a * (ω : ℂ))).congr_deriv ?_
    rw [helmholtzSineWave_apply, harg]
    push_cast
    ring
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]

/-- Under the dispersion relation $\kappa^2 + ((m + 1)\pi / H)^2 = k_0^2$, the modal sine wave
`helmholtzSineWave H κ m` solves the constant-wavenumber 2D Helmholtz equation everywhere. -/
theorem isHelmholtz2DSol_helmholtzSineWave {H : ℝ} {k₀ κ : ℂ} {m : ℕ}
    (hdisp : κ ^ 2 + ((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2 = k₀ ^ 2)
    (r z : ℝ) :
    isHelmholtz2DSol (fun _ ↦ k₀) (helmholtzSineWave H κ m) r z := by
  rw [isHelmholtz2DSol_iff, iteratedDeriv_two_helmholtzSineWave_fst,
    iteratedDeriv_two_helmholtzSineWave_snd]
  calc
    -(κ ^ 2) * helmholtzSineWave H κ m (r, z) +
        -((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2 * helmholtzSineWave H κ m (r, z) +
        k₀ ^ 2 * helmholtzSineWave H κ m (r, z)
        = (k₀ ^ 2 - (κ ^ 2 + ((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2)) *
            helmholtzSineWave H κ m (r, z) := by ring
    _ = 0 := by rw [hdisp, sub_self, zero_mul]

/-- Under the dispersion relation $\kappa^2 + ((m + 1)\pi / H)^2 = k_0^2$, `helmholtzSineWave H κ m`
solves the constant-wavenumber 2D Helmholtz equation on any domain $U \subseteq \mathbb{R}^2$. -/
theorem isHelmholtz2DOn_helmholtzSineWave {H : ℝ} {k₀ κ : ℂ} {m : ℕ}
    (hdisp : κ ^ 2 + ((((m + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2 = k₀ ^ 2)
    (U : Set (ℝ × ℝ)) :
    IsHelmholtz2DOn (fun _ ↦ k₀) (helmholtzSineWave H κ m) U :=
  fun p _ ↦ isHelmholtz2DSol_helmholtzSineWave hdisp p.1 p.2

/-- Smoothness of the modal sine wave `helmholtzSineWave H κ m` on $\mathbb{R}^2$. -/
theorem contDiff_helmholtzSineWave (H : ℝ) (κ : ℂ) (m : ℕ) :
    ContDiff ℝ ⊤ (helmholtzSineWave H κ m) := by
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * κ * (p.1 : ℂ))) := by
    have hlin : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Complex.I * κ * Complex.ofRealCLM p.1) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
    exact Complex.contDiff_exp.comp hlin
  have h2 : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦
        Complex.ofReal (Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * p.2 / H))) := by
    have hlin : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ((m + 1 : ℕ) : ℝ) * Real.pi * p.2 / H) :=
      (contDiff_const.mul contDiff_snd).div_const H
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hlin)
  exact h1.mul h2

/-- Non-vacuity witness for `helmholtzSineWave`: for $H > 0$, the modal sine wave is nonzero at
$(0, H / (2 (m + 1)))$. -/
theorem helmholtzSineWave_nonzero {H : ℝ} (hH : 0 < H) (κ : ℂ) (m : ℕ) :
    helmholtzSineWave H κ m (0, H / (2 * (m + 1))) ≠ 0 := by
  rw [helmholtzSineWave_apply]
  have harg : ((m + 1 : ℕ) : ℝ) * Real.pi * (H / (2 * (m + 1))) / H = Real.pi / 2 := by
    have hHne : H ≠ 0 := hH.ne'
    have hmne : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hHne, hmne]
  rw [harg, Real.sin_pi_div_two]
  simp

/-! ### 3. Split-Step Padé Partial-Fraction Representation and Operator Step -/

/-- Partial-fraction Padé rational function
$d_0 + \sum_{j=0}^{p-1} \frac{d_j}{1 + b_j x}$. -/
noncomputable def padePartialFracRational {p : ℕ} (d₀ : ℂ) (b d : Fin p → ℂ) (x : ℂ) : ℂ :=
  d₀ + ∑ j : Fin p, d j / (1 + b j * x)

/-- Definitional equation for `padePartialFracRational`. -/
theorem padePartialFracRational_def {p : ℕ} (d₀ : ℂ) (b d : Fin p → ℂ) (x : ℂ) :
    padePartialFracRational d₀ b d x = d₀ + ∑ j : Fin p, d j / (1 + b j * x) := by
  rfl

/-- Evaluation of `padePartialFracRational` at $x = 0$. -/
@[simp, grind =]
theorem padePartialFracRational_zero {p : ℕ} (d₀ : ℂ) (b d : Fin p → ℂ) :
    padePartialFracRational d₀ b d 0 = d₀ + ∑ j : Fin p, d j := by
  simp [padePartialFracRational_def]

/-- Rational sum form $1 + \sum_{j=0}^{p-1} \frac{c_j x}{1 + b_j x}$ of a Padé approximant. -/
noncomputable def padeSumFormRational {p : ℕ} (c b : Fin p → ℂ) (x : ℂ) : ℂ :=
  1 + ∑ j : Fin p, c j * x / (1 + b j * x)

/-- Definitional equation for `padeSumFormRational`. -/
theorem padeSumFormRational_def {p : ℕ} (c b : Fin p → ℂ) (x : ℂ) :
    padeSumFormRational c b x = 1 + ∑ j : Fin p, c j * x / (1 + b j * x) := by
  rfl

/-- Evaluation of `padeSumFormRational` at $x = 0$. -/
@[simp, grind =]
theorem padeSumFormRational_zero {p : ℕ} (c b : Fin p → ℂ) :
    padeSumFormRational c b 0 = 1 := by
  simp [padeSumFormRational_def]

/-- Partial-fraction decomposition converting the rational sum form into `padePartialFracRational`
whenever every $b_j \ne 0$ and $1 + b_j x \ne 0$. -/
theorem padeSumFormRational_eq_padePartialFracRational {p : ℕ} (c b : Fin p → ℂ) (x : ℂ)
    (hb : ∀ j, b j ≠ 0) (hx : ∀ j, 1 + b j * x ≠ 0) :
    padeSumFormRational c b x =
      padePartialFracRational (1 + ∑ j : Fin p, c j / b j) b (fun j ↦ -(c j / b j)) x := by
  rw [padeSumFormRational_def, padePartialFracRational_def, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : b j ≠ 0 := hb j
  have hxj : 1 + b j * x ≠ 0 := hx j
  symm
  calc
    c j / b j + -(c j / b j) / (1 + b j * x)
        = (c j / b j * (1 + b j * x)) / (1 + b j * x) - (c j / b j) / (1 + b j * x) := by
          rw [mul_div_cancel_right₀ _ hxj, neg_div, sub_eq_add_neg]
    _ = (c j / b j * (1 + b j * x) - c j / b j) / (1 + b j * x) := (sub_div _ _ _).symm
    _ = c j * x / (1 + b j * x) := by
          rw [mul_add, mul_one, add_sub_cancel_left, ← mul_assoc, div_mul_cancel₀ _ hbj]

section OperatorStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Operator-level split-step Padé propagation update
$\exp(\mathrm{i} k_0 h) (d_0 u + \sum_j d_j w_j)$. -/
noncomputable def padeOperatorStep {p : ℕ} (k₀ h : ℝ) (d₀ : ℂ) (d : Fin p → ℂ)
    (w : Fin p → E) (u : E) : E :=
  Complex.exp (Complex.I * k₀ * h) • (d₀ • u + ∑ j : Fin p, d j • w j)

/-- Definitional equation for `padeOperatorStep`. -/
theorem padeOperatorStep_def {p : ℕ} (k₀ h : ℝ) (d₀ : ℂ) (d : Fin p → ℂ)
    (w : Fin p → E) (u : E) :
    padeOperatorStep k₀ h d₀ d w u =
      Complex.exp (Complex.I * k₀ * h) • (d₀ • u + ∑ j : Fin p, d j • w j) := by
  rfl

/-- Uniqueness of solutions to $(1 + b X) w = u$ when $1 + b X$ is invertible. -/
theorem eq_ringInverse_of_one_add_smul_apply_eq {b : ℂ} {X : E →L[ℂ] E} {w u : E}
    (hunit : IsUnit (1 + b • X)) (hw : (1 + b • X) w = u) :
    w = (Ring.inverse (1 + b • X)) u := by
  have hinv : Ring.inverse (1 + b • X) * (1 + b • X) = 1 :=
    Ring.inverse_mul_cancel (1 + b • X) hunit
  calc
    w = (1 : E →L[ℂ] E) w := rfl
    _ = (Ring.inverse (1 + b • X) * (1 + b • X)) w := by rw [hinv]
    _ = (Ring.inverse (1 + b • X)) ((1 + b • X) w) := by
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    _ = (Ring.inverse (1 + b • X)) u := by rw [hw]

/-- Existence and uniqueness of the intermediate solutions $w_j$ solving $(1 + b_j X) w_j = u$
when every $1 + b_j X$ is a unit in the operator algebra. -/
theorem existsUnique_one_add_smul_apply_eq {p : ℕ} (b : Fin p → ℂ) (X : E →L[ℂ] E) (u : E)
    (hunit : ∀ j, IsUnit (1 + b j • X)) :
    ∃! w : Fin p → E, ∀ j, (1 + b j • X) (w j) = u := by
  refine ⟨fun j ↦ (Ring.inverse (1 + b j • X)) u, fun j ↦ ?_, fun w hw ↦ ?_⟩
  · have hmul : (1 + b j • X) * Ring.inverse (1 + b j • X) = 1 :=
      Ring.mul_inverse_cancel (1 + b j • X) (hunit j)
    calc
      (1 + b j • X) ((Ring.inverse (1 + b j • X)) u)
          = ((1 + b j • X) * Ring.inverse (1 + b j • X)) u := by
            rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      _ = (1 : E →L[ℂ] E) u := by rw [hmul]
      _ = u := rfl
  · funext j
    exact eq_ringInverse_of_one_add_smul_apply_eq (hunit j) (hw j)

/-- Operator-level split-step Padé update in terms of the resolvent-type inverses
`(Ring.inverse (1 + b j • X)) u`. -/
theorem padeOperatorStep_eq_inverse_sum {p : ℕ} (k₀ h : ℝ) (d₀ : ℂ) (b d : Fin p → ℂ)
    (X : E →L[ℂ] E) (w : Fin p → E) (u : E)
    (hunit : ∀ j, IsUnit (1 + b j • X)) (hw : ∀ j, (1 + b j • X) (w j) = u) :
    padeOperatorStep k₀ h d₀ d w u =
      Complex.exp (Complex.I * k₀ * h) •
        (d₀ • u + ∑ j : Fin p, d j • (Ring.inverse (1 + b j • X)) u) := by
  rw [padeOperatorStep_def]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eq_ringInverse_of_one_add_smul_apply_eq (hunit j) (hw j)]

/-- Spectral evaluation of `padeOperatorStep` on an eigenmode $X u = x u$: the step acts as scalar
multiplication by $\exp(\mathrm{i} k_0 h)$ times `padePartialFracRational d₀ b d x`. -/
theorem padeOperatorStep_eigenmode {p : ℕ} (k₀ h : ℝ) (d₀ : ℂ) (b d : Fin p → ℂ)
    (X : E →L[ℂ] E) (w : Fin p → E) (u : E) (x : ℂ)
    (hu : u ≠ 0) (hX : X u = x • u) (hunit : ∀ j, IsUnit (1 + b j • X))
    (hw : ∀ j, (1 + b j • X) (w j) = u) :
    padeOperatorStep k₀ h d₀ d w u =
      (Complex.exp (Complex.I * k₀ * h) * padePartialFracRational d₀ b d x) • u := by
  have heig : ∀ j, ((1 : E →L[ℂ] E) + b j • X) u = (1 + b j * x) • u := fun j ↦ by
    rw [add_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, smul_apply, hX, smul_smul, add_smul, one_smul]
  have hne : ∀ j, 1 + b j * x ≠ 0 := by
    intro j hj
    have hzero : ((1 : E →L[ℂ] E) + b j • X) u = 0 := by
      rw [heig j, hj, zero_smul]
    have hinv := eq_ringInverse_of_one_add_smul_apply_eq (hunit j) hzero
    rw [map_zero] at hinv
    exact hu hinv
  have hw_eq : ∀ j, w j = (1 + b j * x)⁻¹ • u := by
    intro j
    have heq : (1 + b j • X) ((1 + b j * x)⁻¹ • u) = u := by
      rw [map_smul, heig j, smul_smul, inv_mul_cancel₀ (hne j), one_smul]
    have h1 := eq_ringInverse_of_one_add_smul_apply_eq (hunit j) (hw j)
    have h2 := eq_ringInverse_of_one_add_smul_apply_eq (hunit j) heq
    exact h1.trans h2.symm
  rw [padeOperatorStep_def, padePartialFracRational_def, mul_smul]
  congr 1
  simp_rw [hw_eq, smul_smul, div_eq_mul_inv, ← Finset.sum_smul, ← add_smul]

end OperatorStep

end Papers.arxiv_2511_03343
