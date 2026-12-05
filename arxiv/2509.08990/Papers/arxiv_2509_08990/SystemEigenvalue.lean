module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Thomas Lewis, Dustin Nichols, "Numerical Approximation and Bifurcation
Results for an Elliptic Problem with Superlinear Subcritical Nonlinearity on the Boundary",
arXiv:2509.08990, https://arxiv.org/abs/2509.08990v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Principal Eigenvalue for the Linearized 1D Coupled System

This module formalizes the principal eigenvalue analysis for the linearized one-dimensional
coupled elliptic system with Steklov-type boundary coupling on `[0, 1]`,
$$
\begin{cases}
  -\phi'' + \phi = 0, \quad -\psi'' + \psi = 0 & \text{on } (0, 1), \\
  -\phi'(0) - \lambda f'(0) \psi(0) = 0, & \phi'(1) - \lambda f'(0) \psi(1) = 0, \\
  -\psi'(0) - \lambda g'(0) \phi(0) = 0, & \psi'(1) - \lambda g'(0) \phi(1) = 0,
\end{cases}
$$
for `f'(0) > 0` and `g'(0) > 0`.

## Main declarations

- `Papers.arxiv_2509_08990.IsSystemEigenpair`,
  `Papers.arxiv_2509_08990.IsNontrivialSystemEigenpair`:
  the linearized 1D coupled boundary value problem and nontrivial eigenpairs.
- `Papers.arxiv_2509_08990.IsSystemEigenpair.phi_eq`,
  `Papers.arxiv_2509_08990.IsSystemEigenpair.psi_eq`,
  `Papers.arxiv_2509_08990.IsSystemEigenpair.boundary_one_eq`,
  `Papers.arxiv_2509_08990.IsSystemEigenpair.psi_zero_eq_systemCoeffC`,
  `Papers.arxiv_2509_08990.IsSystemEigenpair.eq_systemPhi`,
  `Papers.arxiv_2509_08990.IsSystemEigenpair.eq_systemPsi`,
  `Papers.arxiv_2509_08990.systemCharPoly`,
  `Papers.arxiv_2509_08990.exists_isNontrivialSystemEigenpair_iff_charPoly`,
  `Papers.arxiv_2509_08990.systemCharPoly_eq_zero_iff_of_pos`:
  reduction to the boundary values `(φ 0, ψ 0)`, the quartic characteristic polynomial, and
  characterization of all positive eigenvalues.
- `Papers.arxiv_2509_08990.systemPrincipalEig`,
  `Papers.arxiv_2509_08990.systemCharPoly_systemPrincipalEig`,
  `Papers.arxiv_2509_08990.systemCritPoint`,
  `Papers.arxiv_2509_08990.hasDerivAt_systemCharPoly`,
  `Papers.arxiv_2509_08990.deriv_systemCharPoly_eq_zero_iff_of_pos`,
  `Papers.arxiv_2509_08990.strictAntiOn_systemCharPoly_Icc`,
  `Papers.arxiv_2509_08990.systemCharPoly_at_testPoint_eq`,
  `Papers.arxiv_2509_08990.systemCharPoly_at_testPoint_neg`,
  `Papers.arxiv_2509_08990.one_div_sqrt_lt_systemCritPoint`,
  `Papers.arxiv_2509_08990.exists_pos_root_systemCharPoly_lt_critPoint`,
  `Papers.arxiv_2509_08990.systemPrincipalEig_lt_critPoint`,
  `Papers.arxiv_2509_08990.isLeast_systemPrincipalEig`:
  calculus analysis of the quartic polynomial, IVT existence of a positive root below the unique
  positive critical point, and identification of the least positive eigenvalue `λ₁`.
- `Papers.arxiv_2509_08990.systemCoeffC`,
  `Papers.arxiv_2509_08990.systemPhi`,
  `Papers.arxiv_2509_08990.systemPsi`,
  `Papers.arxiv_2509_08990.systemCoeffC_at_principalEig`,
  `Papers.arxiv_2509_08990.isNontrivialSystemEigenpair_systemPhi_systemPsi`,
  `Papers.arxiv_2509_08990.systemPhi_pos_on_Icc`,
  `Papers.arxiv_2509_08990.systemPhi_pos_on_Ioo`,
  `Papers.arxiv_2509_08990.systemPosAuxK`,
  `Papers.arxiv_2509_08990.systemAuxRoot`,
  `Papers.arxiv_2509_08990.systemPosAuxK_eq_zero_iff_of_pos`,
  `Papers.arxiv_2509_08990.systemAuxRoot_lt_critPoint`,
  `Papers.arxiv_2509_08990.systemCharPoly_at_auxRoot_neg`,
  `Papers.arxiv_2509_08990.systemPrincipalEig_lt_auxRoot`,
  `Papers.arxiv_2509_08990.systemPosAuxK_pos_of_lt_auxRoot`,
  `Papers.arxiv_2509_08990.systemPsi_pos_on_Icc`,
  `Papers.arxiv_2509_08990.systemPsi_pos_on_Ioo`:
  explicit principal eigenfunctions `(φ, ψ)` and strict positivity of both components on `[0, 1]`
  and `(0, 1)`.

## Source correspondence

Formalizes Section 4.1 (`Principal Eigenvalue for the 1D System Case`, equations
`system_lambda1`, `sys_eigenfunctionsAC`, `system_ACsolving1`, `system_eigenfunction_AC`,
`system_phi`, `system_psi`, `system_ACsolving2`, and `system_mu1`) of `arXiv:2509.08990`.

## Formalization Notes

All stated results in Section 4.1 hold as stated. Two minor intermediate-step slips in the source
derivations—an extraneous leading factor of `2` in the intermediate substitution for `h(λ_*)`
(whose subsequent simplified line `4 - 4 / tanh(1)^2` is accurate) and stating the upper bound for
`(tanh(1) / (2 - tanh(1)))^2 + 1` as `1` rather than `2` (where the strict chain `LHS < 2 < RHS`
still holds)—are resolved directly in the proofs of `systemCharPoly_at_testPoint_eq` and
`systemCharPoly_at_auxRoot_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2509_08990

/-! ### Private analytic and algebraic helpers -/

private lemma sinh_one_pos : 0 < Real.sinh 1 :=
  Real.sinh_pos_iff.mpr one_pos

private lemma tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos sinh_one_pos (Real.cosh_pos 1)

private lemma tanh_one_lt_one : Real.tanh 1 < 1 :=
  Real.tanh_lt_one 1

private lemma tanh_one_sq_pos : 0 < Real.tanh 1 ^ 2 :=
  pow_pos tanh_one_pos 2

private lemma tanh_one_sq_lt_one : Real.tanh 1 ^ 2 < 1 :=
  Real.tanh_sq_lt_one 1

private lemma one_lt_cosh_one : 1 < Real.cosh 1 := by
  have hsq : Real.cosh 1 ^ 2 = Real.sinh 1 ^ 2 + 1 := Real.cosh_sq 1
  have hs : 0 < Real.sinh 1 ^ 2 := pow_pos sinh_one_pos 2
  nlinarith [Real.cosh_pos 1]

private lemma cosh_one_sub_one_pos : 0 < Real.cosh 1 - 1 :=
  sub_pos.mpr one_lt_cosh_one

private lemma cosh_one_sub_one_div_sinh_one_lt_one :
    (Real.cosh 1 - 1) / Real.sinh 1 < 1 := by
  rw [div_lt_one sinh_one_pos]
  have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdiff : Real.cosh 1 - Real.sinh 1 = Real.exp (-1) := Real.cosh_sub_sinh 1
  linarith

private lemma eq_at_zero_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f 0 y) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    f x = f 0 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rfl
  · have hcont : ContinuousOn f (Set.Icc 0 x) := fun y hy ↦
      (hf y ⟨hy.1, hy.2.trans hx.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ y ∈ Set.Ioo 0 x, HasDerivAt f 0 y := fun y hy ↦
      hf y ⟨hy.1.le, hy.2.le.trans hx.2⟩
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hx_pos hcont hderiv
    have hne : x - 0 ≠ 0 := by linarith
    have hsub : f x - f 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith

private lemma ode_cosh_sinh_eq {u : ℝ → ℝ}
    (hu : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (deriv u y) y ∧ HasDerivAt (deriv u) (u y) y)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    u x = u 0 * Real.cosh x + deriv u 0 * Real.sinh x ∧
    deriv u x = u 0 * Real.sinh x + deriv u 0 * Real.cosh x := by
  have hf1 : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.exp (-t) * (u t + deriv u t)) 0 y := fun y hy ↦ by
    rcases hu y hy with ⟨hu1, hu2⟩
    have hexp : HasDerivAt (fun t ↦ Real.exp (-t)) (Real.exp (-y) * (-1)) y :=
      (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
    have hmul := hexp.mul (hu1.add hu2)
    convert hmul using 1
    simp only [Pi.add_apply]
    ring
  have hf2 : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.exp t * (u t - deriv u t)) 0 y := fun y hy ↦ by
    rcases hu y hy with ⟨hu1, hu2⟩
    have hmul := (Real.hasDerivAt_exp y).mul (hu1.sub hu2)
    convert hmul using 1
    simp only [Pi.sub_apply]
    ring
  have heq1 : Real.exp (-x) * (u x + deriv u x) = u 0 + deriv u 0 := by
    simpa [Real.exp_zero] using eq_at_zero_of_hasDerivAt_zero hf1 hx
  have heq2 : Real.exp x * (u x - deriv u x) = u 0 - deriv u 0 := by
    simpa [Real.exp_zero] using eq_at_zero_of_hasDerivAt_zero hf2 hx
  have hsum : u x + deriv u x = Real.exp x * (u 0 + deriv u 0) := by
    have hmul := congrArg (Real.exp x * ·) heq1
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hdiff : u x - deriv u x = Real.exp (-x) * (u 0 - deriv u 0) := by
    have hmul := congrArg (Real.exp (-x) * ·) heq2
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> linarith

private lemma hasDerivAt_linear_cosh_sinh (a b x : ℝ) :
    HasDerivAt (fun t ↦ a * Real.cosh t + b * Real.sinh t)
      (a * Real.sinh x + b * Real.cosh x) x :=
  ((Real.hasDerivAt_cosh x).const_mul a).add ((Real.hasDerivAt_sinh x).const_mul b)

private lemma hasDerivAt_linear_sinh_cosh (a b x : ℝ) :
    HasDerivAt (fun t ↦ a * Real.sinh t + b * Real.cosh t)
      (a * Real.cosh x + b * Real.sinh x) x :=
  ((Real.hasDerivAt_sinh x).const_mul a).add ((Real.hasDerivAt_cosh x).const_mul b)

private lemma ode_satisfied_of_linear_cosh_sinh (a b : ℝ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ a * Real.cosh t + b * Real.sinh t)
        (deriv (fun t ↦ a * Real.cosh t + b * Real.sinh t) x) x ∧
      HasDerivAt (deriv (fun t ↦ a * Real.cosh t + b * Real.sinh t))
        (a * Real.cosh x + b * Real.sinh x) x := by
  intro x _
  have hderiv_eq :
      deriv (fun t ↦ a * Real.cosh t + b * Real.sinh t) =
        fun t ↦ a * Real.sinh t + b * Real.cosh t := by
    funext t
    exact (hasDerivAt_linear_cosh_sinh a b t).deriv
  rw [hderiv_eq]
  exact ⟨hasDerivAt_linear_cosh_sinh a b x, hasDerivAt_linear_sinh_cosh a b x⟩

/-! ### 1. Linearized 1D coupled system boundary value problem -/

/-- The linearized one-dimensional coupled elliptic boundary value problem on `[0, 1]` with
boundary coupling parameters `fp0`, `gp0`, and eigenvalue parameter `lam`. -/
def IsSystemEigenpair (fp0 gp0 lam : ℝ) (φ ψ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (φ x) x) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (deriv ψ x) x ∧ HasDerivAt (deriv ψ) (ψ x) x) ∧
  -deriv φ 0 - lam * fp0 * ψ 0 = 0 ∧
  deriv φ 1 - lam * fp0 * ψ 1 = 0 ∧
  -deriv ψ 0 - lam * gp0 * φ 0 = 0 ∧
  deriv ψ 1 - lam * gp0 * φ 1 = 0

/-- Unfolding lemma for `IsSystemEigenpair`. -/
theorem isSystemEigenpair_def (fp0 gp0 lam : ℝ) (φ ψ : ℝ → ℝ) :
    IsSystemEigenpair fp0 gp0 lam φ ψ =
      ((∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (φ x) x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (deriv ψ x) x ∧ HasDerivAt (deriv ψ) (ψ x) x) ∧
      -deriv φ 0 - lam * fp0 * ψ 0 = 0 ∧
      deriv φ 1 - lam * fp0 * ψ 1 = 0 ∧
      -deriv ψ 0 - lam * gp0 * φ 0 = 0 ∧
      deriv ψ 1 - lam * gp0 * φ 1 = 0) :=
  rfl

@[simp, grind =]
theorem isSystemEigenpair_iff (fp0 gp0 lam : ℝ) (φ ψ : ℝ → ℝ) :
    IsSystemEigenpair fp0 gp0 lam φ ψ ↔
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (φ x) x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (deriv ψ x) x ∧ HasDerivAt (deriv ψ) (ψ x) x) ∧
      -deriv φ 0 - lam * fp0 * ψ 0 = 0 ∧
      deriv φ 1 - lam * fp0 * ψ 1 = 0 ∧
      -deriv ψ 0 - lam * gp0 * φ 0 = 0 ∧
      deriv ψ 1 - lam * gp0 * φ 1 = 0 :=
  Iff.rfl

/-- A nontrivial eigenpair `(φ, ψ)` of the linearized one-dimensional coupled system on `[0, 1]`,
meaning at least one component does not vanish identically on `[0, 1]`. -/
def IsNontrivialSystemEigenpair (fp0 gp0 lam : ℝ) (φ ψ : ℝ → ℝ) : Prop :=
  IsSystemEigenpair fp0 gp0 lam φ ψ ∧
    ((∃ x ∈ Set.Icc (0 : ℝ) 1, φ x ≠ 0) ∨ (∃ x ∈ Set.Icc (0 : ℝ) 1, ψ x ≠ 0))

/-- Unfolding lemma for `IsNontrivialSystemEigenpair`. -/
theorem isNontrivialSystemEigenpair_def (fp0 gp0 lam : ℝ) (φ ψ : ℝ → ℝ) :
    IsNontrivialSystemEigenpair fp0 gp0 lam φ ψ =
      (IsSystemEigenpair fp0 gp0 lam φ ψ ∧
        ((∃ x ∈ Set.Icc (0 : ℝ) 1, φ x ≠ 0) ∨ (∃ x ∈ Set.Icc (0 : ℝ) 1, ψ x ≠ 0))) :=
  rfl

@[simp, grind =]
theorem isNontrivialSystemEigenpair_iff (fp0 gp0 lam : ℝ) (φ ψ : ℝ → ℝ) :
    IsNontrivialSystemEigenpair fp0 gp0 lam φ ψ ↔
      IsSystemEigenpair fp0 gp0 lam φ ψ ∧
        ((∃ x ∈ Set.Icc (0 : ℝ) 1, φ x ≠ 0) ∨ (∃ x ∈ Set.Icc (0 : ℝ) 1, ψ x ≠ 0)) :=
  Iff.rfl

/-! ### 2. Reduction to `(φ 0, ψ 0)` and quartic characteristic polynomial -/

/-- Any eigenpair of the linearized 1D coupled system has first component expressed on `[0, 1]`
purely in terms of `φ 0` and `ψ 0`. -/
theorem IsSystemEigenpair.phi_eq {fp0 gp0 lam : ℝ} {φ ψ : ℝ → ℝ}
    (h : IsSystemEigenpair fp0 gp0 lam φ ψ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    φ x = φ 0 * Real.cosh x - ψ 0 * lam * fp0 * Real.sinh x := by
  rcases h with ⟨hφ, _, hbcφ0, _, _, _⟩
  have hsol := (ode_cosh_sinh_eq hφ hx).1
  have hB : deriv φ 0 = -(lam * fp0 * ψ 0) := by linarith
  rw [hB] at hsol
  linarith

/-- Any eigenpair of the linearized 1D coupled system has second component expressed on `[0, 1]`
purely in terms of `φ 0` and `ψ 0`. -/
theorem IsSystemEigenpair.psi_eq {fp0 gp0 lam : ℝ} {φ ψ : ℝ → ℝ}
    (h : IsSystemEigenpair fp0 gp0 lam φ ψ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ψ x = ψ 0 * Real.cosh x - φ 0 * lam * gp0 * Real.sinh x := by
  rcases h with ⟨_, hψ, _, _, hbcψ0, _⟩
  have hsol := (ode_cosh_sinh_eq hψ hx).1
  have hD : deriv ψ 0 = -(lam * gp0 * φ 0) := by linarith
  rw [hD] at hsol
  linarith

/-- Applying the boundary conditions at `x = 1` reduces any system eigenpair to two homogeneous
linear equations relating `φ 0` and `ψ 0`. -/
theorem IsSystemEigenpair.boundary_one_eq {fp0 gp0 lam : ℝ} {φ ψ : ℝ → ℝ}
    (h : IsSystemEigenpair fp0 gp0 lam φ ψ) :
    φ 0 * Real.sinh 1 * (1 + lam ^ 2 * fp0 * gp0) -
      2 * lam * fp0 * Real.cosh 1 * ψ 0 = 0 ∧
    ψ 0 * Real.sinh 1 * (1 + lam ^ 2 * fp0 * gp0) -
      2 * lam * gp0 * Real.cosh 1 * φ 0 = 0 := by
  rcases h with ⟨hφ, hψ, hbcφ0, hbcφ1, hbcψ0, hbcψ1⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφ1 := ode_cosh_sinh_eq hφ h1
  have hψ1 := ode_cosh_sinh_eq hψ h1
  have hB : deriv φ 0 = -(lam * fp0 * ψ 0) := by linarith
  have hD : deriv ψ 0 = -(lam * gp0 * φ 0) := by linarith
  constructor
  · rw [hφ1.2, hψ1.1, hB, hD] at hbcφ1
    linarith
  · rw [hψ1.2, hφ1.1, hB, hD] at hbcψ1
    linarith

/-- The quartic characteristic polynomial whose positive roots are the positive eigenvalues of the
linearized 1D coupled system. -/
noncomputable def systemCharPoly (fp0 gp0 lam : ℝ) : ℝ :=
  (fp0 * gp0) ^ 2 * lam ^ 4 + (2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0) * lam ^ 2 + 1

/-- Unfolding lemma for `systemCharPoly`. -/
theorem systemCharPoly_def (fp0 gp0 lam : ℝ) :
    systemCharPoly fp0 gp0 lam =
      (fp0 * gp0) ^ 2 * lam ^ 4 + (2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0) * lam ^ 2 + 1 :=
  rfl

@[simp, grind =]
theorem systemCharPoly_zero (fp0 gp0 : ℝ) : systemCharPoly fp0 gp0 0 = 1 := by
  simp [systemCharPoly]

private lemma sinh_one_sq_mul_systemCharPoly (fp0 gp0 lam : ℝ) :
    Real.sinh 1 ^ 2 * systemCharPoly fp0 gp0 lam =
      Real.sinh 1 ^ 2 * (1 + lam ^ 2 * fp0 * gp0) ^ 2 -
        4 * lam ^ 2 * fp0 * gp0 * Real.cosh 1 ^ 2 := by
  rw [systemCharPoly_def, Real.tanh_eq_sinh_div_cosh]
  have hs : Real.sinh 1 ≠ 0 := sinh_one_pos.ne'
  have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  field_simp [hs, hc]
  ring

/-- The coefficient `C` in terms of `A = φ 0` determined by the first boundary condition at
`x = 1`. -/
noncomputable def systemCoeffC (fp0 gp0 lam A : ℝ) : ℝ :=
  ((1 + lam ^ 2 * fp0 * gp0) * Real.tanh 1 / (2 * lam * fp0)) * A

/-- Unfolding lemma for `systemCoeffC`. -/
theorem systemCoeffC_def (fp0 gp0 lam A : ℝ) :
    systemCoeffC fp0 gp0 lam A =
      ((1 + lam ^ 2 * fp0 * gp0) * Real.tanh 1 / (2 * lam * fp0)) * A :=
  rfl

/-- First eigenfunction component `φ` parameterized by `A = φ 0`. -/
noncomputable def systemPhi (fp0 gp0 lam A x : ℝ) : ℝ :=
  A * (Real.cosh x - (1 / 2) * (1 + lam ^ 2 * fp0 * gp0) * Real.tanh 1 * Real.sinh x)

/-- Unfolding lemma for `systemPhi`. -/
theorem systemPhi_def (fp0 gp0 lam A x : ℝ) :
    systemPhi fp0 gp0 lam A x =
      A * (Real.cosh x - (1 / 2) * (1 + lam ^ 2 * fp0 * gp0) * Real.tanh 1 * Real.sinh x) :=
  rfl

@[simp, grind =]
theorem systemPhi_zero (fp0 gp0 lam A : ℝ) : systemPhi fp0 gp0 lam A 0 = A := by
  simp [systemPhi]

/-- Second eigenfunction component `ψ` parameterized by `A = φ 0`. -/
noncomputable def systemPsi (fp0 gp0 lam A x : ℝ) : ℝ :=
  A * (((1 + lam ^ 2 * fp0 * gp0) / (2 * lam * fp0)) * Real.tanh 1 * Real.cosh x -
    lam * gp0 * Real.sinh x)

/-- Unfolding lemma for `systemPsi`. -/
theorem systemPsi_def (fp0 gp0 lam A x : ℝ) :
    systemPsi fp0 gp0 lam A x =
      A * (((1 + lam ^ 2 * fp0 * gp0) / (2 * lam * fp0)) * Real.tanh 1 * Real.cosh x -
        lam * gp0 * Real.sinh x) :=
  rfl

@[simp, grind =]
theorem systemPsi_zero (fp0 gp0 lam A : ℝ) :
    systemPsi fp0 gp0 lam A 0 = systemCoeffC fp0 gp0 lam A := by
  simp only [systemPsi_def, systemCoeffC_def, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero,
    sub_zero]
  ring

/-- For nonzero `lam` and positive `fp0`, the second boundary value `ψ 0` of any system eigenpair
is given by `systemCoeffC fp0 gp0 lam (φ 0)`. -/
theorem IsSystemEigenpair.psi_zero_eq_systemCoeffC {fp0 gp0 lam : ℝ} {φ ψ : ℝ → ℝ}
    (h : IsSystemEigenpair fp0 gp0 lam φ ψ) (hfp : 0 < fp0) (hlam : lam ≠ 0) :
    ψ 0 = systemCoeffC fp0 gp0 lam (φ 0) := by
  have hb1 := h.boundary_one_eq.1
  rw [systemCoeffC_def, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have hden : 2 * lam * fp0 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hlam) hfp.ne'
  field_simp [hc, hden]
  linarith

/-- For nonzero `lam` and positive `fp0`, the first component of any system eigenpair agrees on
`[0, 1]` with `systemPhi fp0 gp0 lam (φ 0)`. -/
theorem IsSystemEigenpair.eq_systemPhi {fp0 gp0 lam : ℝ} {φ ψ : ℝ → ℝ}
    (h : IsSystemEigenpair fp0 gp0 lam φ ψ) (hfp : 0 < fp0) (hlam : lam ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    φ x = systemPhi fp0 gp0 lam (φ 0) x := by
  rw [h.phi_eq hx, h.psi_zero_eq_systemCoeffC hfp hlam, systemCoeffC_def, systemPhi_def]
  have hfp' : fp0 ≠ 0 := hfp.ne'
  field_simp [hlam, hfp']

/-- For nonzero `lam` and positive `fp0`, the second component of any system eigenpair agrees on
`[0, 1]` with `systemPsi fp0 gp0 lam (φ 0)`. -/
theorem IsSystemEigenpair.eq_systemPsi {fp0 gp0 lam : ℝ} {φ ψ : ℝ → ℝ}
    (h : IsSystemEigenpair fp0 gp0 lam φ ψ) (hfp : 0 < fp0) (hlam : lam ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ψ x = systemPsi fp0 gp0 lam (φ 0) x := by
  rw [h.psi_eq hx, h.psi_zero_eq_systemCoeffC hfp hlam, systemCoeffC_def, systemPsi_def]
  ring

private lemma isNontrivialSystemEigenpair_systemPhi_systemPsi_of_charPoly
    {fp0 gp0 lam A : ℝ} (hfp : 0 < fp0) (hlam : lam ≠ 0) (hA : A ≠ 0)
    (hroot : systemCharPoly fp0 gp0 lam = 0) :
    IsNontrivialSystemEigenpair fp0 gp0 lam
      (systemPhi fp0 gp0 lam A) (systemPsi fp0 gp0 lam A) := by
  set bφ : ℝ := -(A * ((1 / 2) * (1 + lam ^ 2 * fp0 * gp0) * Real.tanh 1))
  set aψ : ℝ := A * (((1 + lam ^ 2 * fp0 * gp0) / (2 * lam * fp0)) * Real.tanh 1)
  set bψ : ℝ := -(A * (lam * gp0))
  have hφ_eq : systemPhi fp0 gp0 lam A = fun t ↦ A * Real.cosh t + bφ * Real.sinh t := by
    funext t
    simp only [systemPhi_def, bφ]
    ring
  have hψ_eq : systemPsi fp0 gp0 lam A = fun t ↦ aψ * Real.cosh t + bψ * Real.sinh t := by
    funext t
    simp only [systemPsi_def, aψ, bψ]
    ring
  have hdφ : ∀ t, deriv (systemPhi fp0 gp0 lam A) t = A * Real.sinh t + bφ * Real.cosh t :=
    fun t ↦ by
      rw [hφ_eq]
      exact (hasDerivAt_linear_cosh_sinh A bφ t).deriv
  have hdψ : ∀ t, deriv (systemPsi fp0 gp0 lam A) t = aψ * Real.sinh t + bψ * Real.cosh t :=
    fun t ↦ by
      rw [hψ_eq]
      exact (hasDerivAt_linear_cosh_sinh aψ bψ t).deriv
  have hfp' : fp0 ≠ 0 := hfp.ne'
  have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have hdet :
      Real.sinh 1 ^ 2 * (1 + lam ^ 2 * fp0 * gp0) ^ 2 -
        4 * lam ^ 2 * fp0 * gp0 * Real.cosh 1 ^ 2 = 0 := by
    rw [← sinh_one_sq_mul_systemCharPoly, hroot, mul_zero]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa⟩⟩
  · rw [hφ_eq]
    exact ode_satisfied_of_linear_cosh_sinh A bφ
  · rw [hψ_eq]
    exact ode_satisfied_of_linear_cosh_sinh aψ bψ
  · rw [hdφ 0, systemPsi_zero, systemCoeffC_def]
    simp only [Real.sinh_zero, Real.cosh_zero, bφ]
    field_simp [hlam, hfp']
    ring
  · rw [hdφ 1, hψ_eq]
    simp only [bφ, aψ, bψ, Real.tanh_eq_sinh_div_cosh]
    field_simp [hlam, hfp', hc]
    ring
  · rw [hdψ 0, systemPhi_zero]
    simp only [Real.sinh_zero, Real.cosh_zero, bψ]
    ring
  · rw [hdψ 1, hφ_eq]
    simp only [bφ, aψ, bψ, Real.tanh_eq_sinh_div_cosh]
    field_simp [hlam, hfp', hc]
    have hmul :
        A * (Real.sinh 1 ^ 2 * (1 + lam ^ 2 * fp0 * gp0) ^ 2 -
          4 * lam ^ 2 * fp0 * gp0 * Real.cosh 1 ^ 2) = 0 := by
      rw [hdet, mul_zero]
    linarith

/-- For `fp0 > 0`, `gp0 > 0`, and `lam ≠ 0`, a nontrivial system eigenpair exists if and only if
`lam` is a root of the quartic characteristic polynomial `systemCharPoly fp0 gp0`. -/
theorem exists_isNontrivialSystemEigenpair_iff_charPoly {fp0 gp0 lam : ℝ}
    (hfp : 0 < fp0) (hgp : 0 < gp0) (hlam : lam ≠ 0) :
    (∃ φ ψ, IsNontrivialSystemEigenpair fp0 gp0 lam φ ψ) ↔
      systemCharPoly fp0 gp0 lam = 0 := by
  constructor
  · rintro ⟨φ, ψ, heig, hnt⟩
    rcases heig.boundary_one_eq with ⟨hb1, hb2⟩
    have hA_ne : φ 0 ≠ 0 := by
      intro hA0
      have hC0 : ψ 0 = 0 := by
        rw [hA0, zero_mul, zero_mul, zero_sub, neg_eq_zero] at hb1
        have hcoeff : 2 * lam * fp0 * Real.cosh 1 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hlam) hfp.ne') (Real.cosh_pos 1).ne'
        exact (mul_eq_zero.mp hb1).resolve_left hcoeff
      rcases hnt with ⟨x, hx, hφx⟩ | ⟨x, hx, hψx⟩
      · exact hφx (by rw [heig.phi_eq hx, hA0, hC0]; ring)
      · exact hψx (by rw [heig.psi_eq hx, hA0, hC0]; ring)
    have hC_eq : ψ 0 = systemCoeffC fp0 gp0 lam (φ 0) :=
      heig.psi_zero_eq_systemCoeffC hfp hlam
    have hA_eq : φ 0 = ((1 + lam ^ 2 * fp0 * gp0) * Real.tanh 1 / (2 * lam * gp0)) * ψ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
      have hden : 2 * lam * gp0 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hlam) hgp.ne'
      field_simp [hc, hden]
      linarith
    have hA_self :
        φ 0 * (1 - ((1 + lam ^ 2 * fp0 * gp0) ^ 2 * Real.tanh 1 ^ 2) /
          (4 * lam ^ 2 * fp0 * gp0)) = 0 := by
      have hsub :
          φ 0 = (((1 + lam ^ 2 * fp0 * gp0) ^ 2 * Real.tanh 1 ^ 2) /
            (4 * lam ^ 2 * fp0 * gp0)) * φ 0 := by
        nth_rw 1 [hA_eq]
        rw [hC_eq, systemCoeffC_def]
        have hfp' : fp0 ≠ 0 := hfp.ne'
        have hgp' : gp0 ≠ 0 := hgp.ne'
        field_simp [hlam, hfp', hgp']
        ring
      linarith
    have hbrack :
        1 - ((1 + lam ^ 2 * fp0 * gp0) ^ 2 * Real.tanh 1 ^ 2) /
          (4 * lam ^ 2 * fp0 * gp0) = 0 :=
      (mul_eq_zero.mp hA_self).resolve_left hA_ne
    have hpoly_rel :
        systemCharPoly fp0 gp0 lam =
          -(4 * lam ^ 2 * fp0 * gp0 / Real.tanh 1 ^ 2) *
            (1 - ((1 + lam ^ 2 * fp0 * gp0) ^ 2 * Real.tanh 1 ^ 2) /
              (4 * lam ^ 2 * fp0 * gp0)) := by
      rw [systemCharPoly_def]
      have hfp' : fp0 ≠ 0 := hfp.ne'
      have hgp' : gp0 ≠ 0 := hgp.ne'
      have ht : Real.tanh 1 ≠ 0 := tanh_one_pos.ne'
      field_simp [hlam, hfp', hgp', ht]
      ring
    rw [hpoly_rel, hbrack, mul_zero]
  · intro hroot
    exact ⟨systemPhi fp0 gp0 lam 1, systemPsi fp0 gp0 lam 1,
      isNontrivialSystemEigenpair_systemPhi_systemPsi_of_charPoly hfp hlam one_ne_zero hroot⟩

/-- Exact characterization of the positive roots of `systemCharPoly fp0 gp0` when `fp0 > 0` and
`gp0 > 0`. -/
theorem systemCharPoly_eq_zero_iff_of_pos {fp0 gp0 lam : ℝ}
    (hfp : 0 < fp0) (hgp : 0 < gp0) (hlam : 0 < lam) :
    systemCharPoly fp0 gp0 lam = 0 ↔
      lam = ((Real.cosh 1 - 1) / Real.sinh 1) / Real.sqrt (fp0 * gp0) ∨
      lam = ((Real.cosh 1 + 1) / Real.sinh 1) / Real.sqrt (fp0 * gp0) := by
  set p : ℝ := Real.sqrt (fp0 * gp0)
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (mul_pos hfp hgp)
  have hp_sq : p ^ 2 = fp0 * gp0 := Real.sq_sqrt (mul_pos hfp hgp).le
  set t : ℝ := p * lam
  have ht_pos : 0 < t := mul_pos hp_pos hlam
  have ht_sq : t ^ 2 = lam ^ 2 * fp0 * gp0 := by
    calc
      t ^ 2 = p ^ 2 * lam ^ 2 := by ring
      _ = fp0 * gp0 * lam ^ 2 := by rw [hp_sq]
      _ = lam ^ 2 * fp0 * gp0 := by ring
  have hs_pos : 0 < Real.sinh 1 := sinh_one_pos
  have hs_ne : Real.sinh 1 ≠ 0 := hs_pos.ne'
  have hc_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hcs : Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 1
  have hfac :
      Real.sinh 1 ^ 2 * systemCharPoly fp0 gp0 lam =
        (Real.sinh 1 * (1 + t ^ 2) + 2 * Real.cosh 1 * t) *
          (Real.sinh 1 * (t - (Real.cosh 1 - 1) / Real.sinh 1) *
            (t - (Real.cosh 1 + 1) / Real.sinh 1)) := by
    rw [sinh_one_sq_mul_systemCharPoly]
    have hrew :
        Real.sinh 1 ^ 2 * (1 + lam ^ 2 * fp0 * gp0) ^ 2 -
            4 * lam ^ 2 * fp0 * gp0 * Real.cosh 1 ^ 2 =
          Real.sinh 1 ^ 2 * (1 + t ^ 2) ^ 2 - 4 * t ^ 2 * Real.cosh 1 ^ 2 := by
      rw [ht_sq]
      ring
    have hq :
        Real.sinh 1 * (t - (Real.cosh 1 - 1) / Real.sinh 1) *
            (t - (Real.cosh 1 + 1) / Real.sinh 1) =
          Real.sinh 1 * (1 + t ^ 2) - 2 * Real.cosh 1 * t := by
      field_simp [hs_ne]
      nlinarith [hcs]
    rw [hrew, hq]
    ring
  have hpos_fac : 0 < Real.sinh 1 * (1 + t ^ 2) + 2 * Real.cosh 1 * t := by positivity
  have hlam_iff (r : ℝ) : t - r = 0 ↔ lam = r / p := by
    constructor
    · intro h
      have ht_eq : p * lam = r := by linarith
      exact eq_div_of_mul_eq hp_pos.ne' (by linarith)
    · intro h
      dsimp only [t]
      rw [h, mul_div_cancel₀ r hp_pos.ne', sub_self]
  calc
    systemCharPoly fp0 gp0 lam = 0
        ↔ Real.sinh 1 ^ 2 * systemCharPoly fp0 gp0 lam = 0 := by
          constructor
          · intro h; rw [h, mul_zero]
          · intro h; exact (mul_eq_zero.mp h).resolve_left (pow_pos hs_pos 2).ne'
    _ ↔ (Real.sinh 1 * (1 + t ^ 2) + 2 * Real.cosh 1 * t) *
          (Real.sinh 1 * (t - (Real.cosh 1 - 1) / Real.sinh 1) *
            (t - (Real.cosh 1 + 1) / Real.sinh 1)) = 0 := by rw [hfac]
    _ ↔ Real.sinh 1 * (t - (Real.cosh 1 - 1) / Real.sinh 1) *
          (t - (Real.cosh 1 + 1) / Real.sinh 1) = 0 := by
          constructor
          · intro h; exact (mul_eq_zero.mp h).resolve_left hpos_fac.ne'
          · intro h; rw [h, mul_zero]
    _ ↔ t - (Real.cosh 1 - 1) / Real.sinh 1 = 0 ∨
          t - (Real.cosh 1 + 1) / Real.sinh 1 = 0 := by
          simp [mul_eq_zero, hs_ne]
    _ ↔ lam = ((Real.cosh 1 - 1) / Real.sinh 1) / p ∨
          lam = ((Real.cosh 1 + 1) / Real.sinh 1) / p := by
          rw [hlam_iff, hlam_iff]

/-! ### 3. Critical point, IVT existence, and principal eigenvalue -/

/-- The principal eigenvalue `λ₁ = μ₁ / √(f'(0) g'(0))` of the linearized 1D coupled system,
where `μ₁ = (cosh 1 - 1) / sinh 1` is the first Steklov eigenvalue on `(0, 1)`. -/
noncomputable def systemPrincipalEig (fp0 gp0 : ℝ) : ℝ :=
  ((Real.cosh 1 - 1) / Real.sinh 1) / Real.sqrt (fp0 * gp0)

/-- Unfolding lemma for `systemPrincipalEig`. -/
theorem systemPrincipalEig_def (fp0 gp0 : ℝ) :
    systemPrincipalEig fp0 gp0 =
      ((Real.cosh 1 - 1) / Real.sinh 1) / Real.sqrt (fp0 * gp0) :=
  rfl

/-- The principal eigenvalue `systemPrincipalEig fp0 gp0` is strictly positive whenever `fp0 > 0`
and `gp0 > 0`. -/
theorem systemPrincipalEig_pos {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    0 < systemPrincipalEig fp0 gp0 := by
  rw [systemPrincipalEig_def]
  exact div_pos (div_pos cosh_one_sub_one_pos sinh_one_pos) (Real.sqrt_pos.mpr (mul_pos hfp hgp))

/-- The principal eigenvalue `systemPrincipalEig fp0 gp0` is a root of `systemCharPoly fp0 gp0`. -/
theorem systemCharPoly_systemPrincipalEig {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    systemCharPoly fp0 gp0 (systemPrincipalEig fp0 gp0) = 0 :=
  (systemCharPoly_eq_zero_iff_of_pos hfp hgp (systemPrincipalEig_pos hfp hgp)).mpr (Or.inl rfl)

/-- The unique positive critical point of `systemCharPoly fp0 gp0`. -/
noncomputable def systemCritPoint (fp0 gp0 : ℝ) : ℝ :=
  Real.sqrt ((2 / Real.tanh 1 ^ 2 - 1) / (fp0 * gp0))

/-- Unfolding lemma for `systemCritPoint`. -/
theorem systemCritPoint_def (fp0 gp0 : ℝ) :
    systemCritPoint fp0 gp0 = Real.sqrt ((2 / Real.tanh 1 ^ 2 - 1) / (fp0 * gp0)) :=
  rfl

private lemma one_lt_two_div_tanh_one_sq_sub_one : 1 < 2 / Real.tanh 1 ^ 2 - 1 := by
  have ht2_pos : 0 < Real.tanh 1 ^ 2 := tanh_one_sq_pos
  have ht2_lt : Real.tanh 1 ^ 2 < 1 := tanh_one_sq_lt_one
  have hdiv : 2 < 2 / Real.tanh 1 ^ 2 := by
    rw [lt_div_iff₀ ht2_pos]
    linarith
  linarith

/-- The critical point `systemCritPoint fp0 gp0` is strictly positive whenever `fp0 > 0` and
`gp0 > 0`. -/
theorem systemCritPoint_pos {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    0 < systemCritPoint fp0 gp0 := by
  rw [systemCritPoint_def]
  apply Real.sqrt_pos.mpr
  exact div_pos (by linarith [one_lt_two_div_tanh_one_sq_sub_one]) (mul_pos hfp hgp)

/-- Exact derivative of the quartic characteristic polynomial `systemCharPoly fp0 gp0`. -/
theorem hasDerivAt_systemCharPoly (fp0 gp0 lam : ℝ) :
    HasDerivAt (systemCharPoly fp0 gp0)
      (2 * lam * (2 * (fp0 * gp0) ^ 2 * lam ^ 2 +
        (2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0))) lam := by
  have hfun : systemCharPoly fp0 gp0 = fun x : ℝ ↦
      (fp0 * gp0) ^ 2 * x ^ 4 + (2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0) * x ^ 2 + 1 :=
    funext (systemCharPoly_def fp0 gp0)
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ (fp0 * gp0) ^ 2 * x ^ 4)
      ((fp0 * gp0) ^ 2 * (4 * lam ^ 3)) lam := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 4 lam).const_mul ((fp0 * gp0) ^ 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ (2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0) * x ^ 2)
      ((2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0) * (2 * lam ^ 1)) lam := by
    simpa [Nat.cast_ofNat] using
      (hasDerivAt_pow 2 lam).const_mul ((2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0))
  have h3 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 lam := hasDerivAt_const lam 1
  convert (h1.add h2).add h3 using 1
  ring

/-- For `fp0 > 0` and `gp0 > 0`, `systemCritPoint fp0 gp0` is the unique positive critical point
of `systemCharPoly fp0 gp0`. -/
theorem deriv_systemCharPoly_eq_zero_iff_of_pos {fp0 gp0 lam : ℝ}
    (hfp : 0 < fp0) (hgp : 0 < gp0) (hlam : 0 < lam) :
    deriv (systemCharPoly fp0 gp0) lam = 0 ↔ lam = systemCritPoint fp0 gp0 := by
  rw [(hasDerivAt_systemCharPoly fp0 gp0 lam).deriv, systemCritPoint_def]
  have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
  have hnum_pos : 0 < 2 / Real.tanh 1 ^ 2 - 1 := by
    linarith [one_lt_two_div_tanh_one_sq_sub_one]
  have hrad_nonneg : 0 ≤ (2 / Real.tanh 1 ^ 2 - 1) / (fp0 * gp0) :=
    div_nonneg hnum_pos.le hfg.le
  constructor
  · intro h
    have hfac : 2 * (fp0 * gp0) ^ 2 * lam ^ 2 + (2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0) = 0 :=
      (mul_eq_zero.mp h).resolve_left (by positivity)
    have hsq : lam ^ 2 = (2 / Real.tanh 1 ^ 2 - 1) / (fp0 * gp0) := by
      have hprod :
          (2 * (fp0 * gp0)) * (lam ^ 2 * (fp0 * gp0) - (2 / Real.tanh 1 ^ 2 - 1)) = 0 := by
        calc
          (2 * (fp0 * gp0)) * (lam ^ 2 * (fp0 * gp0) - (2 / Real.tanh 1 ^ 2 - 1)) =
              2 * (fp0 * gp0) ^ 2 * lam ^ 2 + (2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0) := by ring
          _ = 0 := hfac
      have hmul : lam ^ 2 * (fp0 * gp0) = 2 / Real.tanh 1 ^ 2 - 1 := by
        have hzero := (mul_eq_zero.mp hprod).resolve_left (by positivity)
        linarith
      exact eq_div_of_mul_eq hfg.ne' hmul
    rw [← hsq, Real.sqrt_sq hlam.le]
  · intro h
    rw [h, Real.sq_sqrt hrad_nonneg]
    have hfg_ne : fp0 * gp0 ≠ 0 := hfg.ne'
    field_simp [hfg_ne]
    ring

/-- The characteristic polynomial `systemCharPoly fp0 gp0` is strictly decreasing on the closed
interval `[0, systemCritPoint fp0 gp0]`. -/
theorem strictAntiOn_systemCharPoly_Icc {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    StrictAntiOn (systemCharPoly fp0 gp0) (Set.Icc 0 (systemCritPoint fp0 gp0)) := by
  have hcont : ContinuousOn (systemCharPoly fp0 gp0) (Set.Icc 0 (systemCritPoint fp0 gp0)) :=
    fun x _ ↦ (hasDerivAt_systemCharPoly fp0 gp0 x).continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (systemCritPoint fp0 gp0)) hcont
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_systemCharPoly fp0 gp0 x).deriv]
  have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
  have hnum_pos : 0 < 2 / Real.tanh 1 ^ 2 - 1 := by
    linarith [one_lt_two_div_tanh_one_sq_sub_one]
  have hrad_nonneg : 0 ≤ (2 / Real.tanh 1 ^ 2 - 1) / (fp0 * gp0) :=
    div_nonneg hnum_pos.le hfg.le
  have hsq_lt : x ^ 2 < (2 / Real.tanh 1 ^ 2 - 1) / (fp0 * gp0) := by
    have h1 : x ^ 2 < (systemCritPoint fp0 gp0) ^ 2 := by
      nlinarith [hx.1, hx.2]
    rwa [systemCritPoint_def, Real.sq_sqrt hrad_nonneg] at h1
  have hmul_lt : x ^ 2 * (fp0 * gp0) < 2 / Real.tanh 1 ^ 2 - 1 :=
    (lt_div_iff₀ hfg).mp hsq_lt
  have hinner_neg :
      2 * (fp0 * gp0) ^ 2 * x ^ 2 + (2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0) < 0 := by
    have hdiff :
        2 * (fp0 * gp0) ^ 2 * x ^ 2 + (2 - 4 / Real.tanh 1 ^ 2) * (fp0 * gp0) =
          2 * (fp0 * gp0) * (x ^ 2 * (fp0 * gp0) - (2 / Real.tanh 1 ^ 2 - 1)) := by ring
    rw [hdiff]
    nlinarith [hfg, hmul_lt]
  exact mul_neg_of_pos_of_neg (by linarith [hx.1]) hinner_neg

/-- Evaluation of `systemCharPoly fp0 gp0` at the test point `λ_* = 1 / √(fp0 * gp0)`. -/
theorem systemCharPoly_at_testPoint_eq {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    systemCharPoly fp0 gp0 (1 / Real.sqrt (fp0 * gp0)) = 4 * (1 - 1 / Real.tanh 1 ^ 2) := by
  have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
  have hsq : (1 / Real.sqrt (fp0 * gp0)) ^ 2 = 1 / (fp0 * gp0) := by
    rw [div_pow, one_pow, Real.sq_sqrt hfg.le]
  have hpow4 : (1 / Real.sqrt (fp0 * gp0)) ^ 4 = (1 / (fp0 * gp0)) ^ 2 := by
    calc
      (1 / Real.sqrt (fp0 * gp0)) ^ 4 = ((1 / Real.sqrt (fp0 * gp0)) ^ 2) ^ 2 := by ring
      _ = (1 / (fp0 * gp0)) ^ 2 := by rw [hsq]
  rw [systemCharPoly_def, hpow4, hsq]
  have hfg_ne : fp0 * gp0 ≠ 0 := hfg.ne'
  field_simp [hfg_ne]
  ring

/-- The characteristic polynomial is strictly negative at the test point
`λ_* = 1 / √(fp0 * gp0)`. -/
theorem systemCharPoly_at_testPoint_neg {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    systemCharPoly fp0 gp0 (1 / Real.sqrt (fp0 * gp0)) < 0 := by
  rw [systemCharPoly_at_testPoint_eq hfp hgp]
  have h1 : 1 < 1 / Real.tanh 1 ^ 2 := by
    rw [one_lt_div tanh_one_sq_pos]
    exact tanh_one_sq_lt_one
  linarith

/-- The test point `λ_* = 1 / √(fp0 * gp0)` lies strictly below `systemCritPoint fp0 gp0`. -/
theorem one_div_sqrt_lt_systemCritPoint {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    1 / Real.sqrt (fp0 * gp0) < systemCritPoint fp0 gp0 := by
  have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
  have h1 : 1 / Real.sqrt (fp0 * gp0) = Real.sqrt (1 / (fp0 * gp0)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [h1, systemCritPoint_def]
  apply Real.sqrt_lt_sqrt (div_nonneg zero_le_one hfg.le)
  exact div_lt_div_of_pos_right one_lt_two_div_tanh_one_sq_sub_one hfg

/-- Intermediate Value Theorem existence of a positive root of `systemCharPoly fp0 gp0` inside
`(0, 1 / √(fp0 * gp0))`, strictly below `systemCritPoint fp0 gp0`. -/
theorem exists_pos_root_systemCharPoly_lt_critPoint {fp0 gp0 : ℝ}
    (hfp : 0 < fp0) (hgp : 0 < gp0) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) (1 / Real.sqrt (fp0 * gp0)),
      systemCharPoly fp0 gp0 lam = 0 ∧ lam < systemCritPoint fp0 gp0 := by
  set lamStar : ℝ := 1 / Real.sqrt (fp0 * gp0)
  have hstar_pos : 0 < lamStar := div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hfp hgp))
  have hcont : ContinuousOn (systemCharPoly fp0 gp0) (Set.Icc 0 lamStar) :=
    fun x _ ↦ (hasDerivAt_systemCharPoly fp0 gp0 x).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (systemCharPoly fp0 gp0 lamStar) (systemCharPoly fp0 gp0 0) :=
    ⟨systemCharPoly_at_testPoint_neg hfp hgp, by simp⟩
  obtain ⟨lam, hlam_mem, hlam_root⟩ := intermediate_value_Ioo' hstar_pos.le hcont h0_mem
  exact ⟨lam, hlam_mem, hlam_root, hlam_mem.2.trans (one_div_sqrt_lt_systemCritPoint hfp hgp)⟩

/-- The principal eigenvalue `systemPrincipalEig fp0 gp0` lies strictly below the critical point
`systemCritPoint fp0 gp0`. -/
theorem systemPrincipalEig_lt_critPoint {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    systemPrincipalEig fp0 gp0 < systemCritPoint fp0 gp0 := by
  have hlt_star : systemPrincipalEig fp0 gp0 < 1 / Real.sqrt (fp0 * gp0) := by
    rw [systemPrincipalEig_def]
    exact div_lt_div_of_pos_right cosh_one_sub_one_div_sinh_one_lt_one
      (Real.sqrt_pos.mpr (mul_pos hfp hgp))
  exact hlt_star.trans (one_div_sqrt_lt_systemCritPoint hfp hgp)

/-- `systemPrincipalEig fp0 gp0` is the least positive eigenvalue of the linearized 1D coupled
system for `fp0 > 0` and `gp0 > 0`. -/
theorem isLeast_systemPrincipalEig {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ φ ψ, IsNontrivialSystemEigenpair fp0 gp0 lam φ ψ}
      (systemPrincipalEig fp0 gp0) := by
  have hpos : 0 < systemPrincipalEig fp0 gp0 := systemPrincipalEig_pos hfp hgp
  constructor
  · refine ⟨hpos, ?_⟩
    rw [exists_isNontrivialSystemEigenpair_iff_charPoly hfp hgp hpos.ne']
    exact systemCharPoly_systemPrincipalEig hfp hgp
  · rintro lam ⟨hlam_pos, hex⟩
    have hroot : systemCharPoly fp0 gp0 lam = 0 :=
      (exists_isNontrivialSystemEigenpair_iff_charPoly hfp hgp hlam_pos.ne').mp hex
    rcases (systemCharPoly_eq_zero_iff_of_pos hfp hgp hlam_pos).mp hroot with rfl | rfl
    · exact le_rfl
    · rw [systemPrincipalEig_def]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg (fp0 * gp0))
      apply div_le_div_of_nonneg_right _ sinh_one_pos.le
      linarith

/-! ### 4. Principal eigenfunctions and positivity on `[0, 1]` -/

private lemma one_add_principalEig_sq_mul_tanh {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    (1 + systemPrincipalEig fp0 gp0 ^ 2 * fp0 * gp0) * Real.tanh 1 =
      2 * ((Real.cosh 1 - 1) / Real.sinh 1) := by
  rw [systemPrincipalEig_def, Real.tanh_eq_sinh_div_cosh]
  have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
  have hs : Real.sinh 1 ≠ 0 := sinh_one_pos.ne'
  have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have hsq : Real.sqrt (fp0 * gp0) ^ 2 = fp0 * gp0 := Real.sq_sqrt hfg.le
  have hcs : Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 1
  rw [div_pow, hsq]
  have hfg_ne : fp0 * gp0 ≠ 0 := hfg.ne'
  field_simp [hs, hc, hfg_ne]
  nlinarith [hcs]

/-- At the principal eigenvalue `λ₁ = systemPrincipalEig fp0 gp0`, the coefficient `C` simplifies
to `√(gp0 / fp0) * A`. -/
theorem systemCoeffC_at_principalEig {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) (A : ℝ) :
    systemCoeffC fp0 gp0 (systemPrincipalEig fp0 gp0) A = Real.sqrt (gp0 / fp0) * A := by
  rw [systemCoeffC_def, one_add_principalEig_sq_mul_tanh hfp hgp, systemPrincipalEig_def]
  have hfp_ne : fp0 ≠ 0 := hfp.ne'
  have hsqrt_ne : Real.sqrt (fp0 * gp0) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hfp hgp)).ne'
  have hratio : Real.sqrt (fp0 * gp0) / fp0 = Real.sqrt (gp0 / fp0) := by
    rw [Real.sqrt_mul hfp.le, Real.sqrt_div hgp.le]
    have hsfp : Real.sqrt fp0 ≠ 0 := (Real.sqrt_pos.mpr hfp).ne'
    have hsq : Real.sqrt fp0 * Real.sqrt fp0 = fp0 := Real.mul_self_sqrt hfp.le
    field_simp [hfp_ne, hsfp]
    linarith
  have hsimp :
      2 * ((Real.cosh 1 - 1) / Real.sinh 1) /
          (2 * (((Real.cosh 1 - 1) / Real.sinh 1) / Real.sqrt (fp0 * gp0)) * fp0) =
        Real.sqrt (fp0 * gp0) / fp0 := by
    have hc1_ne : Real.cosh 1 - 1 ≠ 0 := cosh_one_sub_one_pos.ne'
    have hs_ne : Real.sinh 1 ≠ 0 := sinh_one_pos.ne'
    field_simp [hc1_ne, hs_ne, hfp_ne, hsqrt_ne]
  rw [hsimp, hratio]

/-- For `fp0 > 0`, `gp0 > 0`, and `A ≠ 0`, `(systemPhi, systemPsi)` at `systemPrincipalEig fp0 gp0`
is a nontrivial eigenpair of the linearized 1D coupled system. -/
theorem isNontrivialSystemEigenpair_systemPhi_systemPsi {fp0 gp0 A : ℝ}
    (hfp : 0 < fp0) (hgp : 0 < gp0) (hA : A ≠ 0) :
    IsNontrivialSystemEigenpair fp0 gp0 (systemPrincipalEig fp0 gp0)
      (systemPhi fp0 gp0 (systemPrincipalEig fp0 gp0) A)
      (systemPsi fp0 gp0 (systemPrincipalEig fp0 gp0) A) :=
  isNontrivialSystemEigenpair_systemPhi_systemPsi_of_charPoly hfp
    (systemPrincipalEig_pos hfp hgp).ne' hA (systemCharPoly_systemPrincipalEig hfp hgp)

/-- Positivity of the principal first eigenfunction component `φ` on `[0, 1]` when `A > 0`. -/
theorem systemPhi_pos_on_Icc {fp0 gp0 A : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) (hA : 0 < A)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < systemPhi fp0 gp0 (systemPrincipalEig fp0 gp0) A x := by
  rw [systemPhi_def]
  apply mul_pos hA
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
    have hlam_pos : 0 < systemPrincipalEig fp0 gp0 := systemPrincipalEig_pos hfp hgp
    have hlam_lt : systemPrincipalEig fp0 gp0 < systemCritPoint fp0 gp0 :=
      systemPrincipalEig_lt_critPoint hfp hgp
    have hnum_pos : 0 < 2 / Real.tanh 1 ^ 2 - 1 := by
      linarith [one_lt_two_div_tanh_one_sq_sub_one]
    have hsq_lt : systemPrincipalEig fp0 gp0 ^ 2 < (2 / Real.tanh 1 ^ 2 - 1) / (fp0 * gp0) := by
      have h1 : systemPrincipalEig fp0 gp0 ^ 2 < systemCritPoint fp0 gp0 ^ 2 := by
        nlinarith [hlam_pos, hlam_lt]
      rwa [systemCritPoint_def, Real.sq_sqrt (div_nonneg hnum_pos.le hfg.le)] at h1
    have hbound : 1 + systemPrincipalEig fp0 gp0 ^ 2 * fp0 * gp0 < 2 / Real.tanh 1 ^ 2 := by
      have hmul : systemPrincipalEig fp0 gp0 ^ 2 * (fp0 * gp0) < 2 / Real.tanh 1 ^ 2 - 1 :=
        (lt_div_iff₀ hfg).mp hsq_lt
      linarith
    have hcoeff_lt :
        (1 / 2) * (1 + systemPrincipalEig fp0 gp0 ^ 2 * fp0 * gp0) * Real.tanh 1 <
          Real.cosh 1 / Real.sinh 1 := by
      have h1 :
          (1 / 2) * (1 + systemPrincipalEig fp0 gp0 ^ 2 * fp0 * gp0) * Real.tanh 1 <
            (1 / 2) * (2 / Real.tanh 1 ^ 2) * Real.tanh 1 := by
        have ht : 0 < Real.tanh 1 := tanh_one_pos
        nlinarith [hbound]
      have h2 : (1 / 2) * (2 / Real.tanh 1 ^ 2) * Real.tanh 1 = Real.cosh 1 / Real.sinh 1 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        have hs : Real.sinh 1 ≠ 0 := sinh_one_pos.ne'
        have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
        field_simp [hs, hc]
      linarith
    have hsx_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
    have hstep1 :
        Real.cosh x - (Real.cosh 1 / Real.sinh 1) * Real.sinh x <
          Real.cosh x -
            (1 / 2) * (1 + systemPrincipalEig fp0 gp0 ^ 2 * fp0 * gp0) *
              Real.tanh 1 * Real.sinh x := by
      nlinarith [hcoeff_lt, hsx_pos]
    have hstep2 : 0 ≤ Real.cosh x - (Real.cosh 1 / Real.sinh 1) * Real.sinh x := by
      have hident :
          Real.cosh x - (Real.cosh 1 / Real.sinh 1) * Real.sinh x =
            Real.sinh (1 - x) / Real.sinh 1 := by
        rw [Real.sinh_sub]
        have hs : Real.sinh 1 ≠ 0 := sinh_one_pos.ne'
        field_simp [hs]
      rw [hident]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hx.2)) sinh_one_pos.le
    linarith

/-- Positivity of the principal first eigenfunction component `φ` on `(0, 1)` when `A > 0`. -/
theorem systemPhi_pos_on_Ioo {fp0 gp0 A : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) (hA : 0 < A)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < systemPhi fp0 gp0 (systemPrincipalEig fp0 gp0) A x :=
  systemPhi_pos_on_Icc hfp hgp hA (Set.Ioo_subset_Icc_self hx)

/-- Auxiliary function `k(λ)` comparing the `cosh` and `sinh` coefficients in `systemPsi`. -/
noncomputable def systemPosAuxK (fp0 gp0 lam : ℝ) : ℝ :=
  ((1 + lam ^ 2 * fp0 * gp0) / (2 * lam * fp0)) * Real.tanh 1 - lam * gp0

/-- Unfolding lemma for `systemPosAuxK`. -/
theorem systemPosAuxK_def (fp0 gp0 lam : ℝ) :
    systemPosAuxK fp0 gp0 lam =
      ((1 + lam ^ 2 * fp0 * gp0) / (2 * lam * fp0)) * Real.tanh 1 - lam * gp0 :=
  rfl

/-- Unique positive root of `systemPosAuxK fp0 gp0`. -/
noncomputable def systemAuxRoot (fp0 gp0 : ℝ) : ℝ :=
  Real.sqrt (Real.tanh 1 / (fp0 * gp0 * (2 - Real.tanh 1)))

/-- Unfolding lemma for `systemAuxRoot`. -/
theorem systemAuxRoot_def (fp0 gp0 : ℝ) :
    systemAuxRoot fp0 gp0 = Real.sqrt (Real.tanh 1 / (fp0 * gp0 * (2 - Real.tanh 1))) :=
  rfl

/-- The auxiliary root `systemAuxRoot fp0 gp0` is strictly positive whenever `fp0 > 0` and
`gp0 > 0`. -/
theorem systemAuxRoot_pos {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    0 < systemAuxRoot fp0 gp0 := by
  rw [systemAuxRoot_def]
  apply Real.sqrt_pos.mpr
  have h2t : 0 < 2 - Real.tanh 1 := by linarith [tanh_one_lt_one]
  exact div_pos tanh_one_pos (mul_pos (mul_pos hfp hgp) h2t)

/-- `systemAuxRoot fp0 gp0` is the unique positive root of `systemPosAuxK fp0 gp0`. -/
theorem systemPosAuxK_eq_zero_iff_of_pos {fp0 gp0 lam : ℝ}
    (hfp : 0 < fp0) (hgp : 0 < gp0) (hlam : 0 < lam) :
    systemPosAuxK fp0 gp0 lam = 0 ↔ lam = systemAuxRoot fp0 gp0 := by
  rw [systemPosAuxK_def, systemAuxRoot_def]
  have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
  have h2t : 0 < 2 - Real.tanh 1 := by linarith [tanh_one_lt_one]
  have hden : 0 < fp0 * gp0 * (2 - Real.tanh 1) := mul_pos hfg h2t
  have hrad_nonneg : 0 ≤ Real.tanh 1 / (fp0 * gp0 * (2 - Real.tanh 1)) :=
    div_nonneg tanh_one_pos.le hden.le
  have hrew :
      ((1 + lam ^ 2 * fp0 * gp0) / (2 * lam * fp0)) * Real.tanh 1 - lam * gp0 =
        (Real.tanh 1 - lam ^ 2 * (fp0 * gp0 * (2 - Real.tanh 1))) / (2 * lam * fp0) := by
    have hlf : 2 * lam * fp0 ≠ 0 := by positivity
    field_simp [hlf]
    ring
  rw [hrew, div_eq_zero_iff]
  have hlf_ne : 2 * lam * fp0 ≠ 0 := by positivity
  simp only [hlf_ne, or_false, sub_eq_zero]
  constructor
  · intro h
    have hsq : lam ^ 2 = Real.tanh 1 / (fp0 * gp0 * (2 - Real.tanh 1)) :=
      eq_div_of_mul_eq hden.ne' h.symm
    rw [← hsq, Real.sqrt_sq hlam.le]
  · intro h
    rw [h, Real.sq_sqrt hrad_nonneg, div_mul_cancel₀ _ hden.ne']

/-- The auxiliary root `systemAuxRoot fp0 gp0` lies strictly below `systemCritPoint fp0 gp0`. -/
theorem systemAuxRoot_lt_critPoint {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    systemAuxRoot fp0 gp0 < systemCritPoint fp0 gp0 := by
  rw [systemAuxRoot_def, systemCritPoint_def]
  have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
  have h2t : 1 < 2 - Real.tanh 1 := by linarith [tanh_one_lt_one]
  have hden : 0 < fp0 * gp0 * (2 - Real.tanh 1) := mul_pos hfg (by linarith)
  apply Real.sqrt_lt_sqrt (div_nonneg tanh_one_pos.le hden.le)
  have hrew :
      Real.tanh 1 / (fp0 * gp0 * (2 - Real.tanh 1)) =
        (Real.tanh 1 / (2 - Real.tanh 1)) / (fp0 * gp0) := by
    field_simp [hfg.ne', (show 2 - Real.tanh 1 ≠ 0 by linarith)]
  rw [hrew]
  apply div_lt_div_of_pos_right _ hfg
  have hlhs : Real.tanh 1 / (2 - Real.tanh 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith [tanh_one_lt_one]
  exact hlhs.trans one_lt_two_div_tanh_one_sq_sub_one

/-- Evaluation of `systemCharPoly fp0 gp0` at `systemAuxRoot fp0 gp0` is strictly negative
(establishing the strict chain `LHS < 2 < RHS`). -/
theorem systemCharPoly_at_auxRoot_neg {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    systemCharPoly fp0 gp0 (systemAuxRoot fp0 gp0) < 0 := by
  set T : ℝ := Real.tanh 1
  have hT_pos : 0 < T := tanh_one_pos
  have hT_lt : T < 1 := tanh_one_lt_one
  have h2T : 1 < 2 - T := by linarith
  have h2T_pos : 0 < 2 - T := by linarith
  have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
  have hrad_nonneg : 0 ≤ T / (fp0 * gp0 * (2 - T)) :=
    div_nonneg hT_pos.le (mul_pos hfg h2T_pos).le
  have hsq : systemAuxRoot fp0 gp0 ^ 2 = T / (fp0 * gp0 * (2 - T)) := by
    rw [systemAuxRoot_def, Real.sq_sqrt hrad_nonneg]
  have hmul_sq : fp0 * gp0 * systemAuxRoot fp0 gp0 ^ 2 = T / (2 - T) := by
    rw [hsq]
    have hfg_ne : fp0 * gp0 ≠ 0 := hfg.ne'
    have h2T_ne : 2 - T ≠ 0 := h2T_pos.ne'
    field_simp [hfg_ne, h2T_ne]
  have hval :
      systemCharPoly fp0 gp0 (systemAuxRoot fp0 gp0) =
        ((T / (2 - T)) ^ 2 + 1) - 2 * ((2 - T ^ 2) / (T * (2 - T))) := by
    rw [systemCharPoly_def]
    have h4 : (fp0 * gp0) ^ 2 * systemAuxRoot fp0 gp0 ^ 4 =
        (fp0 * gp0 * systemAuxRoot fp0 gp0 ^ 2) ^ 2 := by ring
    rw [h4, mul_assoc (2 - 4 / T ^ 2), hmul_sq]
    have hT_ne : T ≠ 0 := hT_pos.ne'
    have h2T_ne : 2 - T ≠ 0 := h2T_pos.ne'
    field_simp [hT_ne, h2T_ne]
    ring
  rw [hval, sub_lt_zero]
  have hq_pos : 0 < T / (2 - T) := div_pos hT_pos h2T_pos
  have hq_lt : T / (2 - T) < 1 := by
    rw [div_lt_one h2T_pos]
    linarith
  have hlhs_lt_two : (T / (2 - T)) ^ 2 + 1 < 2 := by
    nlinarith [hq_pos, hq_lt]
  have hrhs_gt_two : 2 < 2 * ((2 - T ^ 2) / (T * (2 - T))) := by
    have hfrac_gt : 1 < (2 - T ^ 2) / (T * (2 - T)) := by
      rw [one_lt_div (mul_pos hT_pos h2T_pos)]
      nlinarith [hT_lt]
    linarith
  exact hlhs_lt_two.trans hrhs_gt_two

/-- The principal eigenvalue `systemPrincipalEig fp0 gp0` lies strictly below the auxiliary root
`systemAuxRoot fp0 gp0`. -/
theorem systemPrincipalEig_lt_auxRoot {fp0 gp0 : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) :
    systemPrincipalEig fp0 gp0 < systemAuxRoot fp0 gp0 := by
  by_contra hnot
  push Not at hnot
  have hanti := strictAntiOn_systemCharPoly_Icc hfp hgp
  have hmem_aux : systemAuxRoot fp0 gp0 ∈ Set.Icc 0 (systemCritPoint fp0 gp0) :=
    ⟨(systemAuxRoot_pos hfp hgp).le, (systemAuxRoot_lt_critPoint hfp hgp).le⟩
  have hmem_eig : systemPrincipalEig fp0 gp0 ∈ Set.Icc 0 (systemCritPoint fp0 gp0) :=
    ⟨(systemPrincipalEig_pos hfp hgp).le, (systemPrincipalEig_lt_critPoint hfp hgp).le⟩
  have hle :
      systemCharPoly fp0 gp0 (systemPrincipalEig fp0 gp0) ≤
        systemCharPoly fp0 gp0 (systemAuxRoot fp0 gp0) :=
    hanti.antitoneOn hmem_aux hmem_eig hnot
  rw [systemCharPoly_systemPrincipalEig hfp hgp] at hle
  linarith [systemCharPoly_at_auxRoot_neg hfp hgp]

/-- For `0 < lam < systemAuxRoot fp0 gp0`, the auxiliary quantity `systemPosAuxK fp0 gp0 lam` is
strictly positive. -/
theorem systemPosAuxK_pos_of_lt_auxRoot {fp0 gp0 lam : ℝ}
    (hfp : 0 < fp0) (hgp : 0 < gp0) (hlam : 0 < lam) (hlt : lam < systemAuxRoot fp0 gp0) :
    0 < systemPosAuxK fp0 gp0 lam := by
  rw [systemPosAuxK_def]
  have hfg : 0 < fp0 * gp0 := mul_pos hfp hgp
  have h2t : 0 < 2 - Real.tanh 1 := by linarith [tanh_one_lt_one]
  have hden : 0 < fp0 * gp0 * (2 - Real.tanh 1) := mul_pos hfg h2t
  have hsq_lt : lam ^ 2 < Real.tanh 1 / (fp0 * gp0 * (2 - Real.tanh 1)) := by
    have h1 : lam ^ 2 < systemAuxRoot fp0 gp0 ^ 2 := by nlinarith [hlam, hlt]
    rwa [systemAuxRoot_def, Real.sq_sqrt (div_nonneg tanh_one_pos.le hden.le)] at h1
  have hmul_lt : lam ^ 2 * (fp0 * gp0 * (2 - Real.tanh 1)) < Real.tanh 1 :=
    (lt_div_iff₀ hden).mp hsq_lt
  have hrew :
      ((1 + lam ^ 2 * fp0 * gp0) / (2 * lam * fp0)) * Real.tanh 1 - lam * gp0 =
        (Real.tanh 1 - lam ^ 2 * (fp0 * gp0 * (2 - Real.tanh 1))) / (2 * lam * fp0) := by
    have hlf : 2 * lam * fp0 ≠ 0 := by positivity
    field_simp [hlf]
    ring
  rw [hrew]
  exact div_pos (by linarith) (by positivity)

/-- Positivity of the principal second eigenfunction component `ψ` on `[0, 1]` when `A > 0`. -/
theorem systemPsi_pos_on_Icc {fp0 gp0 A : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) (hA : 0 < A)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < systemPsi fp0 gp0 (systemPrincipalEig fp0 gp0) A x := by
  rw [systemPsi_def]
  apply mul_pos hA
  set lam1 : ℝ := systemPrincipalEig fp0 gp0
  have hlam_pos : 0 < lam1 := systemPrincipalEig_pos hfp hgp
  have hk_pos : 0 < systemPosAuxK fp0 gp0 lam1 :=
    systemPosAuxK_pos_of_lt_auxRoot hfp hgp hlam_pos (systemPrincipalEig_lt_auxRoot hfp hgp)
  rw [systemPosAuxK_def, sub_pos] at hk_pos
  have hAtilde_pos : 0 < ((1 + lam1 ^ 2 * fp0 * gp0) / (2 * lam1 * fp0)) * Real.tanh 1 := by
    have hB_pos : 0 < lam1 * gp0 := mul_pos hlam_pos hgp
    linarith
  have hsinh_nonneg : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx.1
  have h1 : lam1 * gp0 * Real.sinh x ≤
      (((1 + lam1 ^ 2 * fp0 * gp0) / (2 * lam1 * fp0)) * Real.tanh 1) * Real.sinh x :=
    mul_le_mul_of_nonneg_right hk_pos.le hsinh_nonneg
  have h2 :
      (((1 + lam1 ^ 2 * fp0 * gp0) / (2 * lam1 * fp0)) * Real.tanh 1) * Real.sinh x <
        (((1 + lam1 ^ 2 * fp0 * gp0) / (2 * lam1 * fp0)) * Real.tanh 1) * Real.cosh x :=
    mul_lt_mul_of_pos_left (Real.sinh_lt_cosh x) hAtilde_pos
  linarith

/-- Positivity of the principal second eigenfunction component `ψ` on `(0, 1)` when `A > 0`. -/
theorem systemPsi_pos_on_Ioo {fp0 gp0 A : ℝ} (hfp : 0 < fp0) (hgp : 0 < gp0) (hA : 0 < A)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < systemPsi fp0 gp0 (systemPrincipalEig fp0 gp0) A x :=
  systemPsi_pos_on_Icc hfp hgp hA (Set.Ioo_subset_Icc_self hx)

end Papers.arxiv_2509_08990
