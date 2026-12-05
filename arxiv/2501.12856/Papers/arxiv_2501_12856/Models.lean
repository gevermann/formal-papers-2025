module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Syafiie, Aries Subiantoro, Vivi
   Andasari, Fernando Tadeo, "Systems of ODEs Parameters Estimation by Using Stochastic
   Newton-Raphson and Gradient Descent Methods", arXiv:2501.12856,
   https://arxiv.org/abs/2501.12856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12856.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Benchmark ODE Models and Parameter Jacobian Verification

Formalization of the three benchmark systems of ordinary differential equations analyzed in
Section 3 of `arXiv:2501.12856` (*Systems of ODEs Parameters Estimation by Using Stochastic
Newton-Raphson and Gradient Descent Methods* by S. Syafiie, A. Subiantoro, V. Andasari, and
F. Tadeo), verified under standard Lean axioms:

1. **Population Dynamics System** (`populationField`, `populationJacobianMatrix`): two-species
   Lotka–Volterra / logistic system with five unknown parameters, exact Fréchet parameter
   Jacobian identity (`paramJacobian_populationField_eq`), affine-in-parameter residual
   decomposition (`populationField_linear_in_param`), and one-step exact Gauss-Newton convergence
   independent of the initial parameter guess (`gaussNewtonStep_population_one_step`).
2. **Chaotic Lorenz System** (`lorenzField`, `lorenzJacobianMatrix`): three-state Lorenz
   system with three unknown parameters, exact Fréchet parameter Jacobian identity
   (`paramJacobian_lorenzField_eq`), affine-in-parameter residual decomposition
   (`lorenzField_linear_in_param`), and one-step exact Gauss-Newton convergence independent of
   the initial parameter guess (`gaussNewtonStep_lorenz_one_step`).
3. **Activator-Inhibitor System** (`activatorInhibitorField`,
   `activatorInhibitorJacobianMatrix`): two-state nonlinear biochemical system with four basal
   parameters and parameter-dependent Fréchet Jacobian (`paramJacobian_activatorInhibitorField_eq`).
4. **Intended-Domain Non-Vacuity Witnesses**: concrete non-degenerate sample grids (`N ≥ 2`)
   for all three systems establishing nonsingularity (`IsUnit (Jᵀ * J)`) of the normal equations
   matrix and exact parameter recovery on noise-free trajectory derivatives.

## Main declarations

* `Papers.arxiv_2501_12856.populationField`, `Papers.arxiv_2501_12856.populationJacobianMatrix`,
  `Papers.arxiv_2501_12856.paramJacobian_populationField_eq`,
  `Papers.arxiv_2501_12856.populationField_linear_in_param`,
  `Papers.arxiv_2501_12856.gaussNewtonStep_population_one_step`.
* `Papers.arxiv_2501_12856.lorenzField`, `Papers.arxiv_2501_12856.lorenzJacobianMatrix`,
  `Papers.arxiv_2501_12856.paramJacobian_lorenzField_eq`,
  `Papers.arxiv_2501_12856.lorenzField_linear_in_param`,
  `Papers.arxiv_2501_12856.gaussNewtonStep_lorenz_one_step`.
* `Papers.arxiv_2501_12856.activatorInhibitorField`,
  `Papers.arxiv_2501_12856.activatorInhibitorJacobianMatrix`,
  `Papers.arxiv_2501_12856.paramJacobian_activatorInhibitorField_eq`.
* `Papers.arxiv_2501_12856.exists_population_nondegenerate_recovery`,
  `Papers.arxiv_2501_12856.exists_lorenz_nondegenerate_recovery`,
  `Papers.arxiv_2501_12856.exists_activatorInhibitor_nondegenerate_recovery`.

## Source correspondence

`MyArXivFirstArticle.tex` (`arXiv:2501.12856v1`):
* Section 3.1 (Eqs. (45)–(47), label `fe01`, Table `\label{TableIni01}`): `populationField`,
  `populationJacobianMatrix`, `paramJacobian_populationField_eq`,
  `populationField_linear_in_param`, `gaussNewtonStep_population_one_step`.
* Section 3.2 (Eqs. (54)–(56), label `fe02`, Table `\label{TableIni02}`): `lorenzField`,
  `lorenzJacobianMatrix`, `paramJacobian_lorenzField_eq`, `lorenzField_linear_in_param`,
  `gaussNewtonStep_lorenz_one_step`.
* Section 3.3 (Eqs. (59)–(61), label `fe03`, Table `\label{TableIni03}`): `activatorInhibitorField`,
  `activatorInhibitorJacobianMatrix`, `paramJacobian_activatorInhibitorField_eq`.
-/

public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2501_12856

/-! ### Helper Lemmas for Fréchet Derivatives and Affine Gauss-Newton Steps -/

section Helpers

private lemma fderiv_euclideanSpace_apply_single_eq {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {L : Fin n → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {a : EuclideanSpace ℝ (Fin m)}
    (hDiff : ∀ j, HasFDerivAt (fun a' ↦ g a' j) (L j) a)
    (j : Fin n) (l : Fin m) :
    fderiv ℝ g a (EuclideanSpace.single l 1) j = L j (EuclideanSpace.single l 1) := by
  have hg : HasFDerivAt (WithLp.toLp 2 ∘ fun x i ↦ (g x).ofLp i)
      ((PiLp.continuousLinearEquiv (2 : ℝ≥0∞) ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi L) a :=
    (PiLp.hasFDerivAt_toLp (2 : ℝ≥0∞) (fun j ↦ (g a).ofLp j)).comp a (hasFDerivAt_pi.mpr hDiff)
  change fderiv ℝ (WithLp.toLp 2 ∘ fun x i ↦ (g x).ofLp i) a (EuclideanSpace.single l 1) j = _
  rw [hg.fderiv]
  rfl

private lemma gaussNewtonStep_affine_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ)
    (E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι)
    (hLin : ∀ a, E a = E 0 + J.toEuclideanLin a)
    (hJ : IsUnit (Jᵀ * J)) (a₀ : EuclideanSpace ℝ (Fin m)) :
    gaussNewtonStep J (E a₀) a₀ =
      -((Jᵀ * J)⁻¹ * Jᵀ).toEuclideanLin (E 0) := by
  rw [gaussNewtonStep_apply, hLin a₀, map_add]
  have hdet : IsUnit (Jᵀ * J).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hid : ((Jᵀ * J)⁻¹ * Jᵀ).toEuclideanLin (J.toEuclideanLin a₀) = a₀ := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hid]
  abel

end Helpers

/-! ### 1. Model 1: Population Dynamics System -/

section PopulationModel

/-- Vector field of the two-species population dynamics system with five parameters:
`f_0(t, x, a) = a_0 x_0 - a_1 x_0 x_1` and `f_1(t, x, a) = a_2 x_1 + a_3 x_0 x_1 - a_4 x_1 ^ 2`. -/
@[expose] noncomputable def populationField (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a 0 * x 0 - a 1 * x 0 * x 1,
    a 2 * x 1 + a 3 * x 0 * x 1 - a 4 * x 1 ^ 2]

lemma populationField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 5)) :
    populationField t x a =
      WithLp.toLp 2 ![a 0 * x 0 - a 1 * x 0 * x 1,
        a 2 * x 1 + a 3 * x 0 * x 1 - a 4 * x 1 ^ 2] :=
  rfl

@[simp, grind =]
lemma populationField_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 5)) :
    populationField t x a 0 = a 0 * x 0 - a 1 * x 0 * x 1 :=
  rfl

@[simp, grind =]
lemma populationField_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 5)) :
    populationField t x a 1 = a 2 * x 1 + a 3 * x 0 * x 1 - a 4 * x 1 ^ 2 :=
  rfl

/-- Explicit stacked parameter Jacobian matrix `∇_a F(t, x, a)` of the population dynamics
system along a sample grid `(t_d, x_d)`. -/
@[expose] noncomputable def populationJacobianMatrix {N : ℕ} (_t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin (N - 1) × Fin 2) (Fin 5) ℝ :=
  Matrix.of fun (idx : Fin (N - 1) × Fin 2) (l : Fin 5) ↦
    let xd := x ⟨idx.1.1, by omega⟩
    match idx.2.1, l.1 with
    | 0, 0 => xd 0
    | 0, 1 => -(xd 0 * xd 1)
    | 0, _ => 0
    | 1, 2 => xd 1
    | 1, 3 => xd 0 * xd 1
    | 1, 4 => -(xd 1 ^ 2)
    | _, _ => 0

lemma populationJacobianMatrix_def {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    populationJacobianMatrix t x =
      Matrix.of fun (idx : Fin (N - 1) × Fin 2) (l : Fin 5) ↦
        let xd := x ⟨idx.1.1, by omega⟩
        match idx.2.1, l.1 with
        | 0, 0 => xd 0
        | 0, 1 => -(xd 0 * xd 1)
        | 0, _ => 0
        | 1, 2 => xd 1
        | 1, 3 => xd 0 * xd 1
        | 1, 4 => -(xd 1 ^ 2)
        | _, _ => 0 :=
  rfl

@[simp, grind =]
lemma populationJacobianMatrix_apply {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (idx : Fin (N - 1) × Fin 2) (l : Fin 5) :
    populationJacobianMatrix t x idx l =
      let xd := x ⟨idx.1.1, by omega⟩
      match idx.2.1, l.1 with
      | 0, 0 => xd 0
      | 0, 1 => -(xd 0 * xd 1)
      | 0, _ => 0
      | 1, 2 => xd 1
      | 1, 3 => xd 0 * xd 1
      | 1, 4 => -(xd 1 ^ 2)
      | _, _ => 0 :=
  rfl

private noncomputable def populationCoordDeriv (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  match j.1 with
  | 0 =>
      (x 0) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 5 ↦ ℝ) 0 -
        (x 0 * x 1) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 5 ↦ ℝ) 1
  | _ =>
      (x 1) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 5 ↦ ℝ) 2 +
        (x 0 * x 1) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 5 ↦ ℝ) 3 -
        (x 1 ^ 2) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 5 ↦ ℝ) 4

private lemma hasFDerivAt_populationField_coord (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 5)) (j : Fin 2) :
    HasFDerivAt (fun a' ↦ populationField t x a' j) (populationCoordDeriv x j) a := by
  have hp : ∀ k : Fin 5,
      HasFDerivAt (fun a' : EuclideanSpace ℝ (Fin 5) ↦ a' k)
        (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 5 ↦ ℝ) k) a :=
    fun k ↦ PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := (2 : ℝ≥0∞)) (E := fun _ : Fin 5 ↦ ℝ) a k
  fin_cases j
  · refine (((hp 0).const_mul (x 0)).sub ((hp 1).const_mul (x 0 * x 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a' ↦ ?_)
    simp only [Fin.zero_eta, populationField_apply_zero, Pi.sub_apply]
    ring
  · refine ((((hp 2).const_mul (x 1)).add ((hp 3).const_mul (x 0 * x 1))).sub
      ((hp 4).const_mul (x 1 ^ 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a' ↦ ?_)
    simp only [Fin.mk_one, populationField_apply_one, Pi.sub_apply, Pi.add_apply]
    ring

/-- The Fréchet parameter Jacobian `paramJacobian populationField t x a` coincides identically
with the explicit matrix `populationJacobianMatrix t x` for every parameter vector `a`. -/
theorem paramJacobian_populationField_eq {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 5)) :
    paramJacobian populationField t x a = populationJacobianMatrix t x := by
  ext idx l
  rw [paramJacobian_apply,
    fderiv_euclideanSpace_apply_single_eq (hasFDerivAt_populationField_coord _ _ a)]
  rcases idx with ⟨d, j⟩
  fin_cases j <;> fin_cases l <;>
    simp [populationCoordDeriv, PiLp.proj_apply]

/-- Linearity of the population dynamics residual in the parameter vector `a`. -/
theorem populationField_linear_in_param {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (dx : Fin (N - 1) → EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 5)) :
    stackedResidual populationField t x dx a =
      stackedResidual populationField t x dx 0 +
        (populationJacobianMatrix t x).toEuclideanLin a := by
  apply (WithLp.ofLp_injective 2)
  ext ⟨d, j⟩
  simp only [WithLp.ofLp_add, Pi.add_apply, stackedResidual_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  fin_cases j <;> simp <;> ring

/-- One-step exact Gauss-Newton convergence for the population dynamics system: whenever
`Jᵀ * J` is invertible, a single Gauss-Newton step from any initial guess `a₀` produces the exact
least-squares parameter estimate `((Jᵀ * J)⁻¹ * Jᵀ) dx`. -/
theorem gaussNewtonStep_population_one_step {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (dx : Fin (N - 1) → EuclideanSpace ℝ (Fin 2))
    (hJ : IsUnit ((populationJacobianMatrix t x)ᵀ * populationJacobianMatrix t x))
    (a₀ : EuclideanSpace ℝ (Fin 5)) :
    let J := populationJacobianMatrix t x
    gaussNewtonStep J (stackedResidual populationField t x dx a₀) a₀ =
      ((Jᵀ * J)⁻¹ * Jᵀ).toEuclideanLin (WithLp.toLp 2 fun idx ↦ dx idx.1 idx.2) := by
  intro J
  rw [gaussNewtonStep_affine_eq J _ (populationField_linear_in_param t x dx) hJ a₀, ← map_neg]
  congr 1
  apply (WithLp.ofLp_injective 2)
  ext ⟨d, j⟩
  fin_cases j <;> simp

end PopulationModel

/-! ### 2. Model 2: Chaotic Lorenz System -/

section LorenzModel

/-- Vector field of the chaotic Lorenz system with three parameters:
`f_0(t, x, a) = a_0 (x_1 - x_0)`, `f_1(t, x, a) = x_0 (a_1 - x_2) - x_1`, and
`f_2(t, x, a) = x_0 x_1 - a_2 x_2`. -/
@[expose] noncomputable def lorenzField (_t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a 0 * (x 1 - x 0),
    x 0 * (a 1 - x 2) - x 1,
    x 0 * x 1 - a 2 * x 2]

lemma lorenzField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) :
    lorenzField t x a =
      WithLp.toLp 2 ![a 0 * (x 1 - x 0),
        x 0 * (a 1 - x 2) - x 1,
        x 0 * x 1 - a 2 * x 2] :=
  rfl

@[simp, grind =]
lemma lorenzField_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) :
    lorenzField t x a 0 = a 0 * (x 1 - x 0) :=
  rfl

@[simp, grind =]
lemma lorenzField_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) :
    lorenzField t x a 1 = x 0 * (a 1 - x 2) - x 1 :=
  rfl

@[simp, grind =]
lemma lorenzField_apply_two (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) :
    lorenzField t x a 2 = x 0 * x 1 - a 2 * x 2 :=
  rfl

/-- Explicit stacked parameter Jacobian matrix `∇_a F(t, x, a)` of the Lorenz system along a
sample grid `(t_d, x_d)`. -/
@[expose] noncomputable def lorenzJacobianMatrix {N : ℕ} (_t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin (N - 1) × Fin 3) (Fin 3) ℝ :=
  Matrix.of fun (idx : Fin (N - 1) × Fin 3) (l : Fin 3) ↦
    let xd := x ⟨idx.1.1, by omega⟩
    match idx.2.1, l.1 with
    | 0, 0 => xd 1 - xd 0
    | 1, 1 => xd 0
    | 2, 2 => -(xd 2)
    | _, _ => 0

lemma lorenzJacobianMatrix_def {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    lorenzJacobianMatrix t x =
      Matrix.of fun (idx : Fin (N - 1) × Fin 3) (l : Fin 3) ↦
        let xd := x ⟨idx.1.1, by omega⟩
        match idx.2.1, l.1 with
        | 0, 0 => xd 1 - xd 0
        | 1, 1 => xd 0
        | 2, 2 => -(xd 2)
        | _, _ => 0 :=
  rfl

@[simp, grind =]
lemma lorenzJacobianMatrix_apply {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (idx : Fin (N - 1) × Fin 3) (l : Fin 3) :
    lorenzJacobianMatrix t x idx l =
      let xd := x ⟨idx.1.1, by omega⟩
      match idx.2.1, l.1 with
      | 0, 0 => xd 1 - xd 0
      | 1, 1 => xd 0
      | 2, 2 => -(xd 2)
      | _, _ => 0 :=
  rfl

private noncomputable def lorenzCoordDeriv (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  match j.1 with
  | 0 => (x 1 - x 0) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 3 ↦ ℝ) 0
  | 1 => (x 0) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 3 ↦ ℝ) 1
  | _ => (-(x 2)) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 3 ↦ ℝ) 2

private lemma hasFDerivAt_lorenzField_coord (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasFDerivAt (fun a' ↦ lorenzField t x a' j) (lorenzCoordDeriv x j) a := by
  have hp : ∀ k : Fin 3,
      HasFDerivAt (fun a' : EuclideanSpace ℝ (Fin 3) ↦ a' k)
        (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 3 ↦ ℝ) k) a :=
    fun k ↦ PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := (2 : ℝ≥0∞)) (E := fun _ : Fin 3 ↦ ℝ) a k
  fin_cases j
  · refine ((hp 0).const_mul (x 1 - x 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a' ↦ ?_)
    simp only [Fin.zero_eta, lorenzField_apply_zero]
    ring
  · refine (((hp 1).const_mul (x 0)).sub_const (x 0 * x 2 + x 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a' ↦ ?_)
    simp only [Fin.mk_one, lorenzField_apply_one]
    ring
  · refine (((hp 2).const_mul (-x 2)).const_add (x 0 * x 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a' ↦ ?_)
    simp only [Fin.reduceFinMk, lorenzField_apply_two]
    ring

/-- The Fréchet parameter Jacobian `paramJacobian lorenzField t x a` coincides identically with
the explicit matrix `lorenzJacobianMatrix t x` for every parameter vector `a`. -/
theorem paramJacobian_lorenzField_eq {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 3)) :
    paramJacobian lorenzField t x a = lorenzJacobianMatrix t x := by
  ext idx l
  rw [paramJacobian_apply,
    fderiv_euclideanSpace_apply_single_eq (hasFDerivAt_lorenzField_coord _ _ a)]
  rcases idx with ⟨d, j⟩
  fin_cases j <;> fin_cases l <;>
    simp [lorenzCoordDeriv, PiLp.proj_apply]

/-- Affine-in-parameter decomposition of the stacked Lorenz residual vector. -/
theorem lorenzField_linear_in_param {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (dx : Fin (N - 1) → EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) :
    stackedResidual lorenzField t x dx a =
      stackedResidual lorenzField t x dx 0 +
        (lorenzJacobianMatrix t x).toEuclideanLin a := by
  apply (WithLp.ofLp_injective 2)
  ext ⟨d, j⟩
  simp only [WithLp.ofLp_add, Pi.add_apply, stackedResidual_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

/-- One-step exact Gauss-Newton convergence for the Lorenz system: whenever `Jᵀ * J` is
invertible, a single Gauss-Newton step from any initial guess `a₀` produces the exact
least-squares parameter estimate `-((Jᵀ * J)⁻¹ * Jᵀ) E(t, x, 0)`. -/
theorem gaussNewtonStep_lorenz_one_step {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (dx : Fin (N - 1) → EuclideanSpace ℝ (Fin 3))
    (hJ : IsUnit ((lorenzJacobianMatrix t x)ᵀ * lorenzJacobianMatrix t x))
    (a₀ : EuclideanSpace ℝ (Fin 3)) :
    let J := lorenzJacobianMatrix t x
    gaussNewtonStep J (stackedResidual lorenzField t x dx a₀) a₀ =
      -((Jᵀ * J)⁻¹ * Jᵀ).toEuclideanLin (stackedResidual lorenzField t x dx 0) :=
  gaussNewtonStep_affine_eq (lorenzJacobianMatrix t x) _
    (lorenzField_linear_in_param t x dx) hJ a₀

end LorenzModel

/-! ### 3. Model 3: Activator-Inhibitor System -/

section ActivatorInhibitorModel

/-- Vector field of the two-state activator-inhibitor system with four basal parameters:
`f_0(t, x, a) = (1 + a_0 x_0 ^ 2) / (1 + x_0 ^ 2 + a_1 x_1) - x_0` and
`f_1(t, x, a) = a_2 (a_3 x_0 - x_1)`. -/
@[expose] noncomputable def activatorInhibitorField (_t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 + a 0 * x 0 ^ 2) / (1 + x 0 ^ 2 + a 1 * x 1) - x 0,
    a 2 * (a 3 * x 0 - x 1)]

lemma activatorInhibitorField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 4)) :
    activatorInhibitorField t x a =
      WithLp.toLp 2 ![(1 + a 0 * x 0 ^ 2) / (1 + x 0 ^ 2 + a 1 * x 1) - x 0,
        a 2 * (a 3 * x 0 - x 1)] :=
  rfl

@[simp, grind =]
lemma activatorInhibitorField_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 4)) :
    activatorInhibitorField t x a 0 = (1 + a 0 * x 0 ^ 2) / (1 + x 0 ^ 2 + a 1 * x 1) - x 0 :=
  rfl

@[simp, grind =]
lemma activatorInhibitorField_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 4)) :
    activatorInhibitorField t x a 1 = a 2 * (a 3 * x 0 - x 1) :=
  rfl

/-- Explicit parameter-dependent stacked Jacobian matrix `∇_a F(t, x, a)` of the
activator-inhibitor system along a sample grid `(t_d, x_d)`. -/
@[expose] noncomputable def activatorInhibitorJacobianMatrix {N : ℕ} (_t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin (N - 1) × Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (idx : Fin (N - 1) × Fin 2) (l : Fin 4) ↦
    let xd := x ⟨idx.1.1, by omega⟩
    let denom := 1 + xd 0 ^ 2 + a 1 * xd 1
    match idx.2.1, l.1 with
    | 0, 0 => xd 0 ^ 2 / denom
    | 0, 1 => -(xd 1 * (1 + a 0 * xd 0 ^ 2) / denom ^ 2)
    | 1, 2 => a 3 * xd 0 - xd 1
    | 1, 3 => a 2 * xd 0
    | _, _ => 0

lemma activatorInhibitorJacobianMatrix_def {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 4)) :
    activatorInhibitorJacobianMatrix t x a =
      Matrix.of fun (idx : Fin (N - 1) × Fin 2) (l : Fin 4) ↦
        let xd := x ⟨idx.1.1, by omega⟩
        let denom := 1 + xd 0 ^ 2 + a 1 * xd 1
        match idx.2.1, l.1 with
        | 0, 0 => xd 0 ^ 2 / denom
        | 0, 1 => -(xd 1 * (1 + a 0 * xd 0 ^ 2) / denom ^ 2)
        | 1, 2 => a 3 * xd 0 - xd 1
        | 1, 3 => a 2 * xd 0
        | _, _ => 0 :=
  rfl

@[simp, grind =]
lemma activatorInhibitorJacobianMatrix_apply {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 4))
    (idx : Fin (N - 1) × Fin 2) (l : Fin 4) :
    activatorInhibitorJacobianMatrix t x a idx l =
      let xd := x ⟨idx.1.1, by omega⟩
      let denom := 1 + xd 0 ^ 2 + a 1 * xd 1
      match idx.2.1, l.1 with
      | 0, 0 => xd 0 ^ 2 / denom
      | 0, 1 => -(xd 1 * (1 + a 0 * xd 0 ^ 2) / denom ^ 2)
      | 1, 2 => a 3 * xd 0 - xd 1
      | 1, 3 => a 2 * xd 0
      | _, _ => 0 :=
  rfl

private noncomputable def activatorInhibitorCoordDeriv (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 4)) (j : Fin 2) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  let denom := 1 + x 0 ^ 2 + a 1 * x 1
  match j.1 with
  | 0 =>
      (denom ^ 2)⁻¹ •
        (denom • ((x 0 ^ 2) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 4 ↦ ℝ) 0) -
          (1 + a 0 * x 0 ^ 2) • ((x 1) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 4 ↦ ℝ) 1))
  | _ =>
      (a 2) • ((x 0) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 4 ↦ ℝ) 3) +
        (a 3 * x 0 - x 1) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 4 ↦ ℝ) 2

private lemma hasFDerivAt_activatorInhibitorField_coord (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 4))
    (hdenom : 1 + x 0 ^ 2 + a 1 * x 1 ≠ 0) (j : Fin 2) :
    HasFDerivAt (fun a' ↦ activatorInhibitorField t x a' j)
      (activatorInhibitorCoordDeriv x a j) a := by
  have hp : ∀ k : Fin 4,
      HasFDerivAt (fun a' : EuclideanSpace ℝ (Fin 4) ↦ a' k)
        (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 4 ↦ ℝ) k) a :=
    fun k ↦ PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := (2 : ℝ≥0∞)) (E := fun _ : Fin 4 ↦ ℝ) a k
  fin_cases j
  · let du : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      (x 0 ^ 2) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 4 ↦ ℝ) (0 : Fin 4)
    let dv : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      (x 1) • PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)
    have hu : HasFDerivAt (fun a' : EuclideanSpace ℝ (Fin 4) ↦ 1 + a' 0 * x 0 ^ 2) du a := by
      refine (((hp 0).const_mul (x 0 ^ 2)).const_add (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun a' ↦ ?_)
      ring
    have hv : HasFDerivAt (fun a' : EuclideanSpace ℝ (Fin 4) ↦ 1 + x 0 ^ 2 + a' 1 * x 1) dv a := by
      refine (((hp 1).const_mul (x 1)).const_add (1 + x 0 ^ 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun a' ↦ ?_)
      ring
    have hinv : HasFDerivAt
        (fun a' : EuclideanSpace ℝ (Fin 4) ↦ (1 + x 0 ^ 2 + a' 1 * x 1)⁻¹)
        ((-((1 + x 0 ^ 2 + a 1 * x 1) ^ 2)⁻¹) • dv) a :=
      (hasDerivAt_inv hdenom).comp_hasFDerivAt a hv
    have hq := (hu.mul hinv).sub_const (x 0)
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a' ↦ ?_)).congr_fderiv ?_
    · simp only [Fin.zero_eta, activatorInhibitorField_apply_zero, div_eq_mul_inv, Pi.mul_apply]
    · ext w
      simp only [activatorInhibitorCoordDeriv, add_apply, sub_apply, smul_apply, smul_eq_mul,
        du, dv]
      field_simp [hdenom]
      ring
  · let dlin : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      (x 0) • PiLp.proj (𝕜 := ℝ) (2 : ℝ≥0∞) (fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)
    have hlin : HasFDerivAt (fun a' : EuclideanSpace ℝ (Fin 4) ↦ a' 3 * x 0 - x 1) dlin a := by
      refine (((hp 3).const_mul (x 0)).sub_const (x 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun a' ↦ ?_)
      ring
    refine ((hp 2).mul hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun a' ↦ ?_)
    simp only [Fin.mk_one, activatorInhibitorField_apply_one, Pi.mul_apply]

/-- Whenever the denominator `1 + x_0 ^ 2 + a_1 x_1` is nonzero at every grid node `d`, the
Fréchet parameter Jacobian `paramJacobian activatorInhibitorField t x a` equals
`activatorInhibitorJacobianMatrix t x a`. -/
theorem paramJacobian_activatorInhibitorField_eq {N : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 4))
    (hdenom : ∀ d : Fin (N - 1),
      1 + (x ⟨d.1, by omega⟩ 0) ^ 2 + a 1 * (x ⟨d.1, by omega⟩ 1) ≠ 0) :
    paramJacobian activatorInhibitorField t x a = activatorInhibitorJacobianMatrix t x a := by
  ext idx l
  rcases idx with ⟨d, j⟩
  have hd := hdenom d
  rw [paramJacobian_apply,
    fderiv_euclideanSpace_apply_single_eq (hasFDerivAt_activatorInhibitorField_coord _ _ a hd)]
  fin_cases j <;> fin_cases l
  · simp [activatorInhibitorCoordDeriv, PiLp.proj_apply]
    field_simp [hd]
  · simp [activatorInhibitorCoordDeriv, PiLp.proj_apply]
    ring
  · simp [activatorInhibitorCoordDeriv, PiLp.proj_apply]
  · simp [activatorInhibitorCoordDeriv, PiLp.proj_apply]
  · simp [activatorInhibitorCoordDeriv, PiLp.proj_apply]
  · simp [activatorInhibitorCoordDeriv, PiLp.proj_apply]
  · simp [activatorInhibitorCoordDeriv, PiLp.proj_apply]
  · simp [activatorInhibitorCoordDeriv, PiLp.proj_apply]

end ActivatorInhibitorModel

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate sample grid (`N = 5 ≥ 2`) for the population dynamics model on which
`Jᵀ * J` is nonsingular and a single Gauss-Newton step from any initial parameter vector `a₀`
recovers the true parameter vector `aStar = (10, 5, 3, 1, 3)` exactly. -/
theorem exists_population_nondegenerate_recovery :
    ∃ (N : ℕ) (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
      (aStar : EuclideanSpace ℝ (Fin 5)),
      2 ≤ N ∧
      IsUnit ((populationJacobianMatrix t x)ᵀ * populationJacobianMatrix t x) ∧
      let dx : Fin (N - 1) → EuclideanSpace ℝ (Fin 2) := fun d ↦
        populationField (t ⟨d.1, by omega⟩) (x ⟨d.1, by omega⟩) aStar
      ∀ a₀ : EuclideanSpace ℝ (Fin 5),
        gaussNewtonStep (populationJacobianMatrix t x)
          (stackedResidual populationField t x dx a₀) a₀ = aStar := by
  let t : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
  let x : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1],
      WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![1, 2]]
  let aStar : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![10, 5, 3, 1, 3]
  let mInv : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![1, 1, 0, 0, 0],
      ![1, 2, 0, 0, 0],
      ![0, 0, 17 / 4, -2, 9 / 4],
      ![0, 0, -2, 2, -1],
      ![0, 0, 9 / 4, -1, 5 / 4]]
  have hJ : IsUnit ((populationJacobianMatrix t x)ᵀ * populationJacobianMatrix t x) := by
    refine IsUnit.of_mul_eq_one mInv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [t, x, mInv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_five,
        Fin.sum_univ_four, Fin.sum_univ_two] <;>
      norm_num
  refine ⟨5, t, x, aStar, by omega, hJ, ?_⟩
  intro dx a₀
  rw [gaussNewtonStep_population_one_step t x dx hJ a₀]
  have hdx : (WithLp.toLp 2 fun idx : Fin (5 - 1) × Fin 2 ↦ dx idx.1 idx.2) =
      (populationJacobianMatrix t x).toEuclideanLin aStar := by
    apply (WithLp.ofLp_injective 2)
    ext ⟨d, j⟩
    simp only [dx, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]
    fin_cases j <;> simp <;> ring
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  simp only [hdx, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Concrete non-degenerate sample grid (`N = 2`) for the chaotic Lorenz model on which `Jᵀ * J`
is nonsingular and a single Gauss-Newton step from any initial parameter vector `a₀` recovers
the true parameter vector `aStar = (10, 28, 8 / 3)` exactly. -/
theorem exists_lorenz_nondegenerate_recovery :
    ∃ (N : ℕ) (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 3))
      (aStar : EuclideanSpace ℝ (Fin 3)),
      2 ≤ N ∧
      IsUnit ((lorenzJacobianMatrix t x)ᵀ * lorenzJacobianMatrix t x) ∧
      let dx : Fin (N - 1) → EuclideanSpace ℝ (Fin 3) := fun d ↦
        lorenzField (t ⟨d.1, by omega⟩) (x ⟨d.1, by omega⟩) aStar
      ∀ a₀ : EuclideanSpace ℝ (Fin 3),
        gaussNewtonStep (lorenzJacobianMatrix t x)
          (stackedResidual lorenzField t x dx a₀) a₀ = aStar := by
  let t : Fin 2 → ℝ := ![0, 1]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 2, 3], WithLp.toLp 2 ![2, 3, 4]]
  let aStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 28, 8 / 3]
  have hJ : IsUnit ((lorenzJacobianMatrix t x)ᵀ * lorenzJacobianMatrix t x) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : ((lorenzJacobianMatrix t x)ᵀ * lorenzJacobianMatrix t x).det = 9 := by
      rw [Matrix.det_fin_three]
      simp [t, x, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
      norm_num
    rw [hdet]
    norm_num
  refine ⟨2, t, x, aStar, le_rfl, hJ, ?_⟩
  intro dx a₀
  rw [gaussNewtonStep_lorenz_one_step t x dx hJ a₀, ← map_neg]
  have hres : -stackedResidual lorenzField t x dx 0 =
      (lorenzJacobianMatrix t x).toEuclideanLin aStar := by
    apply (WithLp.ofLp_injective 2)
    ext ⟨d, j⟩
    simp only [dx, WithLp.ofLp_neg, Pi.neg_apply, stackedResidual_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases j <;> simp <;> ring
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  simp only [hres, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Concrete non-degenerate sample grid (`N = 3 ≥ 2`) for the activator-inhibitor model on which
the denominator condition holds, `Jᵀ * J` is nonsingular at `aStar = (2, 3, 1 / 10, 2 / 5)`, and
`aStar` is an exact stationary point of the Gauss-Newton update. -/
theorem exists_activatorInhibitor_nondegenerate_recovery :
    ∃ (N : ℕ) (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
      (aStar : EuclideanSpace ℝ (Fin 4)),
      2 ≤ N ∧
      (∀ d : Fin (N - 1),
        1 + (x ⟨d.1, by omega⟩ 0) ^ 2 + aStar 1 * (x ⟨d.1, by omega⟩ 1) ≠ 0) ∧
      IsUnit ((activatorInhibitorJacobianMatrix t x aStar)ᵀ *
        activatorInhibitorJacobianMatrix t x aStar) ∧
      let dx : Fin (N - 1) → EuclideanSpace ℝ (Fin 2) := fun d ↦
        activatorInhibitorField (t ⟨d.1, by omega⟩) (x ⟨d.1, by omega⟩) aStar
      gaussNewtonStep (activatorInhibitorJacobianMatrix t x aStar)
        (stackedResidual activatorInhibitorField t x dx aStar) aStar = aStar := by
  let t : Fin 3 → ℝ := ![0, 1, 2]
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 2]]
  let aStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 3, 1 / 10, 2 / 5]
  let mInv : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![4, 20 / 3, 0, 0],
      ![20 / 3, 725 / 9, 0, 0],
      ![0, 0, 2, 2],
      ![0, 0, 2, 52]]
  have hJ : IsUnit ((activatorInhibitorJacobianMatrix t x aStar)ᵀ *
      activatorInhibitorJacobianMatrix t x aStar) := by
    refine IsUnit.of_mul_eq_one mInv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [t, x, aStar, mInv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_two] <;>
      norm_num
  refine ⟨3, t, x, aStar, by omega, ?_, hJ, ?_⟩
  · intro d
    fin_cases d <;> simp [x, aStar]; norm_num
  · intro dx
    have hzero : stackedResidual activatorInhibitorField t x dx aStar = 0 := by
      apply (WithLp.ofLp_injective 2)
      ext ⟨d, j⟩
      simp [dx, stackedResidual_apply]
    rw [gaussNewtonStep_apply, hzero, map_zero, sub_zero]

end NonVacuityWitnesses

end Papers.arxiv_2501_12856
