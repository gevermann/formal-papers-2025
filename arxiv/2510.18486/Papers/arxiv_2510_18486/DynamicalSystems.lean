module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Eslahchi, E. Kokabifar, "Prescribed
   Eigenvalues via Optimal Perturbation of main-diagonal submatrix", arXiv:2510.18486,
   https://arxiv.org/abs/2510.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2510_18486.SoutheastPerturbation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Conceivable Applications: Dynamical Systems

This module formalizes the dynamical systems application in Section 5 (`arXiv:2510.18486v1`,
lines 895–904):

- Equilibria `IsOdeEquilibrium G x₀ α` (`G x₀ α = 0`), Fréchet-derivative Jacobian
  `odeJacobian G x₀ α` (and complexification `odeJacobianComplex G x₀ α`) with
  `odeJacobian_mulVec` and `odeJacobian_eq_of_hasFDerivAt`.
- Hyperbolicity / structural stability (`IsStructurallyStableJacobian J`,
  `IsStructurallyStableEquilibrium G x₀ α`) and order-`k` Bogdanov–Takens points
  (`IsBogdanovTakensJacobian J k`, `IsBogdanovTakensEquilibrium G x₀ α k`).
- Failure of structural stability at any BT point
  (`IsBogdanovTakensJacobian.not_isStructurallyStable`,
  `IsBogdanovTakensEquilibrium.not_isStructurallyStable`), realization by the `k × k` nilpotent
  Jordan block (`isBogdanovTakensJacobian_jordanBlock_zero`), and a nonlinear normal-form ODE
  witness (`exists_bogdanovTakensEquilibrium_order_two`).
- Optimal southeast perturbation of an arbitrary (e.g. non-hyperbolic or non-BT) Jacobian
  `odeJacobianComplex G x₀ α` toward prescribed eigenvalues (`.tex:903`:
  `singularValues_reducedPencil_le_l2_opNorm_sub_odeJacobian`,
  `optimalSoutheastPerturb_odeJacobian_of_isLocalExtr_simple`,
  `optimalSoutheastPerturb_odeJacobian_two_of_isLocalExtr_simple`,
  `optimalSoutheastPerturb_odeJacobian_bt_target`), plus concrete nonlinear ODE witnesses
  with strictly positive minimum perturbation distance to structural stability and to a BT point
  (`exists_odeEquilibrium_unstable_optimal_stable_pos`,
  `exists_odeEquilibrium_nonBT_optimal_bt_pos`).

## Main declarations

- `Papers.arxiv_2510_18486.IsOdeEquilibrium`,
  `Papers.arxiv_2510_18486.odeJacobian`, `Papers.arxiv_2510_18486.odeJacobianComplex`,
  `Papers.arxiv_2510_18486.IsStructurallyStableJacobian`,
  `Papers.arxiv_2510_18486.IsStructurallyStableEquilibrium`,
  `Papers.arxiv_2510_18486.IsBogdanovTakensJacobian`,
  `Papers.arxiv_2510_18486.IsBogdanovTakensEquilibrium`
- `Papers.arxiv_2510_18486.isStructurallyStableJacobian_iff_aeval_charpoly`,
  `Papers.arxiv_2510_18486.IsBogdanovTakensEquilibrium.not_isStructurallyStable`,
  `Papers.arxiv_2510_18486.exists_bogdanovTakensEquilibrium_order_two`,
  `Papers.arxiv_2510_18486.singularValues_reducedPencil_le_l2_opNorm_sub_odeJacobian`,
  `Papers.arxiv_2510_18486.optimalSoutheastPerturb_odeJacobian_of_isLocalExtr_simple`,
  `Papers.arxiv_2510_18486.optimalSoutheastPerturb_odeJacobian_two_of_isLocalExtr_simple`,
  `Papers.arxiv_2510_18486.optimalSoutheastPerturb_odeJacobian_bt_target`,
  `Papers.arxiv_2510_18486.exists_odeEquilibrium_unstable_optimal_stable_pos`,
  `Papers.arxiv_2510_18486.exists_odeEquilibrium_nonBT_optimal_bt_pos`

## Source correspondence

- `K_eigenvalue_SBMD.tex`, Section 5 (`\label{ode}`, lines 895–904).

## Formalization Notes

None.
-/

public section

open Matrix Polynomial Module WithLp
open scoped InnerProductSpace Kronecker

namespace Papers.arxiv_2510_18486

section DynamicalSystems

/-- An equilibrium point `x₀ ∈ ℝⁿ` at parameter `α ∈ ℝᵐ` for an autonomous ODE system
`dx/dt = G(x, α)`. -/
def IsOdeEquilibrium {n m : ℕ} (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) : Prop :=
  G x₀ α = 0

/-- Definitional formula for `IsOdeEquilibrium`. -/
theorem isOdeEquilibrium_def {n m : ℕ} (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) :
    IsOdeEquilibrium G x₀ α ↔ G x₀ α = 0 := Iff.rfl

/-- Simplification of `IsOdeEquilibrium`. -/
@[simp]
theorem isOdeEquilibrium_iff {n m : ℕ} (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) :
    IsOdeEquilibrium G x₀ α ↔ G x₀ α = 0 := Iff.rfl

/-- State-space Jacobian matrix `G_x(x₀, α)` of `dx/dt = G(x, α)` at `(x₀, α)`, represented in
the standard coordinate basis via `fderiv ℝ (fun x ↦ G x α) x₀`. -/
@[expose] noncomputable def odeJacobian {n m : ℕ}
    (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun x ↦ G x α) x₀).toLinearMap

/-- Definitional formula for `odeJacobian`. -/
theorem odeJacobian_def {n m : ℕ} (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) :
    odeJacobian G x₀ α = LinearMap.toMatrix' (fderiv ℝ (fun x ↦ G x α) x₀).toLinearMap := rfl

/-- Complexified Jacobian matrix `G_x(x₀, α)` over `ℂ`. -/
@[expose] noncomputable def odeJacobianComplex {n m : ℕ}
    (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (odeJacobian G x₀ α).map Complex.ofReal

/-- Definitional formula for `odeJacobianComplex`. -/
theorem odeJacobianComplex_def {n m : ℕ}
    (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) :
    odeJacobianComplex G x₀ α = (odeJacobian G x₀ α).map Complex.ofReal := rfl

/-- Action of `odeJacobian G x₀ α` agrees with the Fréchet derivative `fderiv ℝ`. -/
theorem odeJacobian_mulVec {n m : ℕ} (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) (v : Fin n → ℝ) :
    odeJacobian G x₀ α *ᵥ v = fderiv ℝ (fun x ↦ G x α) x₀ v :=
  LinearMap.toMatrix'_mulVec _ v

/-- When `HasFDerivAt (fun x ↦ G x α) f' x₀`, `odeJacobian G x₀ α` equals
`LinearMap.toMatrix' f'.toLinearMap`. -/
theorem odeJacobian_eq_of_hasFDerivAt {n m : ℕ}
    (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) {f' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf' : HasFDerivAt (fun x ↦ G x α) f' x₀) :
    odeJacobian G x₀ α = LinearMap.toMatrix' f'.toLinearMap := by
  rw [odeJacobian_def, hf'.fderiv]

/-- Hyperbolicity / structural stability condition for an equilibrium Jacobian `J`: no eigenvalue
of `J` lies on the imaginary axis (`μ.re ≠ 0` for every `μ ∈ spectrum ℂ J`). -/
def IsStructurallyStableJacobian {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ μ ∈ spectrum ℂ J, μ.re ≠ 0

/-- Definitional formula for `IsStructurallyStableJacobian`. -/
theorem isStructurallyStableJacobian_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) :
    IsStructurallyStableJacobian J ↔ ∀ μ ∈ spectrum ℂ J, μ.re ≠ 0 := Iff.rfl

/-- Simplification of `IsStructurallyStableJacobian`. -/
theorem isStructurallyStableJacobian_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) :
    IsStructurallyStableJacobian J ↔ ∀ μ ∈ spectrum ℂ J, μ.re ≠ 0 := Iff.rfl

private lemma mem_spectrum_complex_iff_aeval_charpoly_eq_zero {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ J ↔ Polynomial.aeval μ J.charpoly = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  change ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) μ - J).det = 0 ↔ J.charpoly.eval μ = 0
  rw [Matrix.eval_charpoly]
  have hmap : Matrix.scalar (Fin n) μ - J = algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - J := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hmap]

private lemma mem_spectrum_of_prod_X_sub_C_dvd_charpoly_ode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (M : Matrix ι ι ℂ) (lam : Fin k → ℂ)
    (hdvd : (∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j))) ∣ M.charpoly) (i : Fin k) :
    lam i ∈ spectrum ℂ M := by
  have hroot : M.charpoly.IsRoot (lam i) :=
    Polynomial.dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd)
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  change ¬ IsUnit (algebraMap ℂ (Matrix ι ι ℂ) (lam i) - M)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hmap : algebraMap ℂ (Matrix ι ι ℂ) (lam i) - M = Matrix.scalar ι (lam i) - M := by
    ext a b; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hmap]; exact hroot

/-- Structural stability of `J` holds if and only if no root of `J.charpoly` has zero real part. -/
theorem isStructurallyStableJacobian_iff_aeval_charpoly {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℂ) :
    IsStructurallyStableJacobian J ↔
      ∀ μ : ℂ, Polynomial.aeval μ J.charpoly = 0 → μ.re ≠ 0 := by
  simp only [isStructurallyStableJacobian_iff, mem_spectrum_complex_iff_aeval_charpoly_eq_zero]

/-- Structural stability of an equilibrium `(x₀, α)` of `dx/dt = G(x, α)`: `G x₀ α = 0`, `G(·, α)`
is differentiable at `x₀`, and `odeJacobianComplex G x₀ α` has no eigenvalues on the imaginary
axis. -/
def IsStructurallyStableEquilibrium {n m : ℕ}
    (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) : Prop :=
  IsOdeEquilibrium G x₀ α ∧ DifferentiableAt ℝ (fun x ↦ G x α) x₀ ∧
    IsStructurallyStableJacobian (odeJacobianComplex G x₀ α)

/-- Definitional formula for `IsStructurallyStableEquilibrium`. -/
theorem isStructurallyStableEquilibrium_def {n m : ℕ}
    (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) :
    IsStructurallyStableEquilibrium G x₀ α ↔
      IsOdeEquilibrium G x₀ α ∧ DifferentiableAt ℝ (fun x ↦ G x α) x₀ ∧
        IsStructurallyStableJacobian (odeJacobianComplex G x₀ α) := Iff.rfl

/-- A Jacobian matrix `J` is a Bogdanov–Takens (BT) point of order `k` (`k ≥ 1`) when `0` is an
eigenvalue of algebraic multiplicity `k` (`X ^ k ∣ J.charpoly` and `¬ X ^ (k + 1) ∣ J.charpoly`)
and geometric multiplicity `1` (`finrank ℂ (ker J.mulVecLin) = 1`). -/
def IsBogdanovTakensJacobian {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : Prop :=
  1 ≤ k ∧ (Polynomial.X ^ k ∣ J.charpoly) ∧ ¬ (Polynomial.X ^ (k + 1) ∣ J.charpoly) ∧
    Module.finrank ℂ (LinearMap.ker J.mulVecLin) = 1

/-- Definitional formula for `IsBogdanovTakensJacobian`. -/
theorem isBogdanovTakensJacobian_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    IsBogdanovTakensJacobian J k ↔
      1 ≤ k ∧ (Polynomial.X ^ k ∣ J.charpoly) ∧ ¬ (Polynomial.X ^ (k + 1) ∣ J.charpoly) ∧
        Module.finrank ℂ (LinearMap.ker J.mulVecLin) = 1 := Iff.rfl

/-- A Bogdanov–Takens (BT) equilibrium point of order `k` (`k ≥ 1`) for `dx/dt = G(x, α)`:
`G x₀ α = 0`, `G(·, α)` is differentiable at `x₀`, and `odeJacobianComplex G x₀ α` satisfies
`IsBogdanovTakensJacobian`. -/
def IsBogdanovTakensEquilibrium {n m : ℕ}
    (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) (k : ℕ) : Prop :=
  IsOdeEquilibrium G x₀ α ∧ DifferentiableAt ℝ (fun x ↦ G x α) x₀ ∧
    IsBogdanovTakensJacobian (odeJacobianComplex G x₀ α) k

/-- Definitional formula for `IsBogdanovTakensEquilibrium`. -/
theorem isBogdanovTakensEquilibrium_def {n m : ℕ}
    (G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (α : Fin m → ℝ) (k : ℕ) :
    IsBogdanovTakensEquilibrium G x₀ α k ↔
      IsOdeEquilibrium G x₀ α ∧ DifferentiableAt ℝ (fun x ↦ G x α) x₀ ∧
        IsBogdanovTakensJacobian (odeJacobianComplex G x₀ α) k := Iff.rfl

/-- Any Bogdanov–Takens point Jacobian (`k ≥ 1`) fails structural stability because `0` lies in its
spectrum and has zero real part. -/
theorem IsBogdanovTakensJacobian.not_isStructurallyStable {n k : ℕ}
    {J : Matrix (Fin n) (Fin n) ℂ} (h : IsBogdanovTakensJacobian J k) :
    ¬ IsStructurallyStableJacobian J := by
  rw [isStructurallyStableJacobian_iff_aeval_charpoly]
  intro hstab
  have hX_dvd : (Polynomial.X : ℂ[X]) ∣ J.charpoly := by
    rw [← pow_one Polynomial.X]
    exact (pow_dvd_pow Polynomial.X h.1).trans h.2.1
  have haeval0 : Polynomial.aeval (0 : ℂ) J.charpoly = 0 := by
    have hroot : J.charpoly.IsRoot 0 := by
      rw [← Polynomial.dvd_iff_isRoot]
      simpa using hX_dvd
    simpa [Polynomial.IsRoot.def] using hroot
  exact hstab 0 haeval0 Complex.zero_re

/-- Any Bogdanov–Takens equilibrium fails structural stability. -/
theorem IsBogdanovTakensEquilibrium.not_isStructurallyStable {n m k : ℕ}
    {G : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {α : Fin m → ℝ}
    (h : IsBogdanovTakensEquilibrium G x₀ α k) :
    ¬ IsStructurallyStableEquilibrium G x₀ α :=
  fun hs ↦ h.2.2.not_isStructurallyStable hs.2.2

/-- The `k × k` nilpotent Jordan block (`k ≥ 1`) is a canonical Bogdanov–Takens Jacobian of order
`k`. -/
theorem isBogdanovTakensJacobian_jordanBlock_zero {k : ℕ} (hk : 1 ≤ k) :
    IsBogdanovTakensJacobian
      (Matrix.of fun i j : Fin k ↦ if i.1 + 1 = j.1 then (1 : ℂ) else 0) k := by
  let J : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun i j : Fin k ↦ if i.1 + 1 = j.1 then (1 : ℂ) else 0
  have htri : J.IsUpperTriangular := by
    intro i j hij
    have hne : i.1 + 1 ≠ j.1 := by
      have hlt : j.1 < i.1 := hij
      omega
    simp [J, hne]
  have hchar : J.charpoly = Polynomial.X ^ k := by
    rw [Matrix.charpoly_of_isUpperTriangular J htri]
    have hdiag : ∀ i : Fin k, Polynomial.X - Polynomial.C (J i i) = Polynomial.X := by
      intro i
      simp [J]
    simp [hdiag]
  have hnot_dvd : ¬ (Polynomial.X ^ (k + 1) ∣ J.charpoly) := by
    rw [hchar]
    intro hdvd
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero k Polynomial.X_ne_zero)
    simp at hdeg
  let e₀ : Fin k → ℂ := Pi.single ⟨0, hk⟩ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congr_fun h ⟨0, hk⟩
    simp [e₀] at h0
  have hker_eq : LinearMap.ker J.mulVecLin = Submodule.span ℂ {e₀} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x ⟨0, hk⟩, ?_⟩
      ext ⟨m, hm⟩
      induction m with
      | zero => simp [e₀]
      | succ m' _ =>
          have hi : m' < k := by omega
          have hrow : (J *ᵥ x) ⟨m', hi⟩ = 0 := congr_fun hx ⟨m', hi⟩
          have hsum : (J *ᵥ x) ⟨m', hi⟩ = x ⟨m' + 1, hm⟩ := by
            simp only [mulVec, dotProduct, J, Matrix.of_apply]
            rw [Finset.sum_eq_single ⟨m' + 1, hm⟩]
            · simp
            · intro j _ hj
              have hne : m' + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
              simp [hne]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          have hzero : x ⟨m' + 1, hm⟩ = 0 := hsum.symm.trans hrow
          simp [e₀, hzero]
    · rintro ⟨c, rfl⟩
      rw [map_smul]
      suffices J *ᵥ e₀ = 0 by
        change c • (J *ᵥ e₀) = 0
        rw [this, smul_zero]
      ext ⟨i, hi⟩
      simp only [mulVec, dotProduct, J, e₀, Matrix.of_apply, Pi.single_apply]
      rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  refine ⟨hk, ?_, hnot_dvd, ?_⟩
  · rw [hchar]
  · rw [hker_eq, finrank_span_singleton he₀_ne]

/-- **Genuine nonlinear ODE witness for order-`2` Bogdanov–Takens bifurcation:**
the normal-form ODE `dx₀/dt = x₁`, `dx₁/dt = α₀ + α₁ x₁ + x₀² + x₀ x₁` has an equilibrium at
`(x₀, α) = (0, 0)` whose Fréchet-derivative Jacobian `odeJacobianComplex G 0 0` is a Bogdanov–Takens
point of order `2` and fails structural stability. -/
theorem exists_bogdanovTakensEquilibrium_order_two :
    ∃ (G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (x₀ : Fin 2 → ℝ) (α : Fin 2 → ℝ),
      IsBogdanovTakensEquilibrium G x₀ α 2 ∧
        ¬ IsStructurallyStableEquilibrium G x₀ α := by
  let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x α ↦ ![x 1, α 0 + α 1 * x 1 + x 0 ^ 2 + x 0 * x 1]
  let f' : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1, 0]
  have h0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hf' : HasFDerivAt (fun x ↦ G x 0) f' 0 := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i <;> dsimp
    · simpa [G, f'] using h1
    · have hsq : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
        rw [show (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) = (fun x ↦ x 0) * (fun x ↦ x 0) from
            funext fun x ↦ sq _,
          show (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) =
            (fun x : Fin 2 → ℝ ↦ x 0) 0 •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            (fun x : Fin 2 → ℝ ↦ x 0) 0 •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 by ext v; simp]
        exact h0.mul h0
      have hmul : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 * x 1) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
        rw [show (fun x : Fin 2 → ℝ ↦ x 0 * x 1) = (fun x ↦ x 0) * (fun x ↦ x 1) from rfl,
          show (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) =
            (fun x : Fin 2 → ℝ ↦ x 0) 0 •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
            (fun x : Fin 2 → ℝ ↦ x 1) 0 •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 by ext v; simp]
        exact h0.mul h1
      have hsum := hsq.add hmul
      have hfun :
          (fun x : Fin 2 → ℝ ↦ (0 : ℝ) + 0 * x 1 + x 0 ^ 2 + x 0 * x 1) =
            (fun x ↦ x 0 ^ 2) + (fun x ↦ x 0 * x 1) := by
        ext x; simp
      rw [hfun, show (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) = 0 + 0 from (add_zero 0).symm]
      exact hsum
  have hjac : odeJacobianComplex G 0 0 =
      Matrix.of fun i j : Fin 2 ↦ if i.1 + 1 = j.1 then (1 : ℂ) else 0 := by
    rw [odeJacobianComplex_def, odeJacobian_eq_of_hasFDerivAt G 0 0 hf']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, f']
  have hBT : IsBogdanovTakensEquilibrium G 0 0 2 := by
    refine ⟨?_, hf'.differentiableAt, ?_⟩
    · ext i; fin_cases i <;> simp [G]
    · rw [hjac]
      exact isBogdanovTakensJacobian_jordanBlock_zero (by decide : 1 ≤ 2)
  exact ⟨G, 0, 0, hBT, hBT.not_isStructurallyStable⟩

/-- Any Bogdanov–Takens Jacobian `J` on `Fin n` has rank `n - 1`, placing BT points directly on
the rank-constrained submatrix perturbation manifold `rank(K_X) ≤ n - 1`. -/
theorem rank_le_of_isBogdanovTakensJacobian {n k : ℕ}
    {J : Matrix (Fin n) (Fin n) ℂ} (h : IsBogdanovTakensJacobian J k) :
    J.rank = n - 1 := by
  have hrn := J.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, h.2.2.2] at hrn
  omega

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_reindex_self_ode {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (M : Matrix ι₁ ι₁ ℂ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  let U : EuclideanSpace ℂ ι₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₂ :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
      invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext j; simp
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp e.symm fun i ↦ ‖x.ofLp i‖ ^ 2 }
  have hconj : toEuclideanLin (Matrix.reindex e e M) =
      (U : EuclideanSpace ℂ ι₁ →ₗ[ℂ] EuclideanSpace ℂ ι₂) ∘ₗ toEuclideanLin M ∘ₗ
        (U.symm : EuclideanSpace ℂ ι₂ →ₗ[ℂ] EuclideanSpace ℂ ι₁) := by
    refine LinearMap.ext fun y ↦ ?_; ext j
    simp only [LinearMap.coe_comp, Function.comp_apply, toEuclideanLin, toLpLin_apply,
      Matrix.reindex_apply]
    change (∑ x : ι₂, M (e.symm j) (e.symm x) * y.ofLp x) =
      (M *ᵥ (fun i ↦ y.ofLp (e i))) (e.symm j)
    simp only [mulVec, dotProduct]
    simpa [Equiv.apply_symm_apply] using
      (Equiv.sum_comp e.symm fun i ↦ M (e.symm j) i * y.ofLp (e i))
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    change ‖(toEuclideanLin (Matrix.reindex e e M)) y‖ ≤ _
    rw [LinearMap.congr_fun hconj y]
    change ‖U (toEuclideanLin M (U.symm y))‖ ≤ _
    rw [U.norm_map]
    have h1 := ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm (U.symm y)
    rwa [U.symm.norm_map] at h1
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hx := ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (Matrix.reindex e e M)).le_opNorm (U x)
    change ‖toEuclideanLin (Matrix.reindex e e M) (U x)‖ ≤ _ at hx
    rw [LinearMap.congr_fun hconj (U x)] at hx
    change ‖U (toEuclideanLin M (U.symm (U x)))‖ ≤ _ at hx
    simpa [U.norm_map, U.symm_apply_apply] using hx

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_reindex_seBlockPerturb_sub {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₁) (Fin n₂) ℂ)
    (C : Matrix (Fin n₂) (Fin n₁) ℂ) (D X : Matrix (Fin n₂) (Fin n₂) ℂ) :
    ‖Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X) -
        Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D)‖ =
      ‖X - D‖ := by
  let Z : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ :=
    Matrix.fromBlocks (0 : Matrix (Fin n₁) (Fin n₁) ℂ) 0 0 (X - D)
  have hsub_raw : seBlockPerturb A B C X - seBlockPerturb A B C D = Z := by
    ext (i | i) (j | j) <;> simp [seBlockPerturb_def, Z]
  have hsub : Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X) -
      Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv Z := by
    rw [← hsub_raw]
    ext r c
    simp [Matrix.reindex_apply]
  rw [hsub, l2_opNorm_reindex_self_ode, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  have hZ_inl (z : EuclideanSpace ℂ (Fin n₁ ⊕ Fin n₂)) (i : Fin n₁) :
      (Z *ᵥ z.ofLp) (Sum.inl i) = 0 := by
    simp [Z, mulVec, dotProduct, Fintype.sum_sum_type]
  have hZ_inr (z : EuclideanSpace ℂ (Fin n₁ ⊕ Fin n₂)) (j : Fin n₂) :
      (Z *ᵥ z.ofLp) (Sum.inr j) = ((X - D) *ᵥ fun r ↦ z.ofLp (Sum.inr r)) j := by
    simp [Z, mulVec, dotProduct, Fintype.sum_sum_type]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    let y : EuclideanSpace ℂ (Fin n₂) := WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j))
    have hnorm_Zy : ‖toEuclideanLin Z z‖ = ‖toEuclideanLin (X - D) y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hl : ∑ i : Fin n₁, ‖(toEuclideanLin Z z).ofLp (Sum.inl i)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          change ‖(Z *ᵥ z.ofLp) (Sum.inl i)‖ ^ 2 = 0
          rw [hZ_inl, norm_zero, sq, mul_zero]
      have hr : ∑ j : Fin n₂, ‖(toEuclideanLin Z z).ofLp (Sum.inr j)‖ ^ 2 =
          ∑ j : Fin n₂, ‖(toEuclideanLin (X - D) y).ofLp j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          change ‖(Z *ᵥ z.ofLp) (Sum.inr j)‖ ^ 2 = ‖((X - D) *ᵥ y.ofLp) j‖ ^ 2
          exact congrArg (fun t ↦ ‖t‖ ^ 2) (hZ_inr z j)
      rw [hl, zero_add, hr]
    have hy_le : ‖y‖ ≤ ‖z‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, y]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change ‖toEuclideanLin Z z‖ ≤ _
    rw [hnorm_Zy]
    have hstep := ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (X - D)).le_opNorm y
    change ‖toEuclideanLin (X - D) y‖ ≤ _ at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left hy_le (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    let z : EuclideanSpace ℂ (Fin n₁ ⊕ Fin n₂) :=
      WithLp.toLp 2 (Sum.elim (0 : Fin n₁ → ℂ) y.ofLp)
    have hz_norm : ‖z‖ = ‖y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, z]
    have hnorm_Zy : ‖toEuclideanLin Z z‖ = ‖toEuclideanLin (X - D) y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hl : ∑ i : Fin n₁, ‖(toEuclideanLin Z z).ofLp (Sum.inl i)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          change ‖(Z *ᵥ z.ofLp) (Sum.inl i)‖ ^ 2 = 0
          rw [hZ_inl, norm_zero, sq, mul_zero]
      have hr : ∑ j : Fin n₂, ‖(toEuclideanLin Z z).ofLp (Sum.inr j)‖ ^ 2 =
          ∑ j : Fin n₂, ‖(toEuclideanLin (X - D) y).ofLp j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          change ‖(Z *ᵥ z.ofLp) (Sum.inr j)‖ ^ 2 = ‖((X - D) *ᵥ y.ofLp) j‖ ^ 2
          exact congrArg (fun t ↦ ‖t‖ ^ 2) (by simpa [z] using hZ_inr z j)
      rw [hl, zero_add, hr]
    have hstep := ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Z).le_opNorm z
    change ‖toEuclideanLin Z z‖ ≤ _ at hstep
    rw [hnorm_Zy, hz_norm] at hstep
    exact hstep

open scoped Matrix.Norms.L2Operator in
/-- **ODE Jacobian perturbation lower bound (`\label{ode}`, line 903):**
for an arbitrary (possibly non-hyperbolic or non-BT) ODE Jacobian `odeJacobianComplex G x₀ α`
partitioned as `seBlockPerturb A B C D`, any southeast perturbation `X` placing
`(∏ i, (X - C (lam i)))` into the perturbed Jacobian's characteristic polynomial satisfies
`(toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (n₂ - 1)) ≤ ‖K_X - J‖`. -/
theorem singularValues_reducedPencil_le_l2_opNorm_sub_odeJacobian {n₁ n₂ m k : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ n₂)
    {G : (Fin (n₁ + n₂) → ℝ) → (Fin m → ℝ) → (Fin (n₁ + n₂) → ℝ)}
    {x₀ : Fin (n₁ + n₂) → ℝ} {α : Fin m → ℝ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₁) (Fin n₂) ℂ)
    (C : Matrix (Fin n₂) (Fin n₁) ℂ) (D X : Matrix (Fin n₂) (Fin n₂) ℂ)
    (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ)
    (hblk : Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
      (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C D) =
      odeJacobianComplex G x₀ α)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix (Fin n₁) (Fin n₁) ℂ)))
    (hdvd : (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
      (Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
        (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C X)).charpoly) :
    (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (n₂ - 1)) ≤
      ‖Matrix.reindex (finSumFinEquiv (m := n₁) (n := n₂))
        (finSumFinEquiv (m := n₁) (n := n₂)) (seBlockPerturb A B C X) -
        odeJacobianComplex G x₀ α‖ := by
  rw [← hblk, l2_opNorm_reindex_seBlockPerturb_sub]
  rw [Matrix.charpoly_reindex] at hdvd
  simpa [Fintype.card_fin] using singularValues_reducedPencil_le_l2_opNorm_sub hk
    (by simpa [Fintype.card_fin] using hm) A B C D X lam γ hA hdvd

open scoped Matrix.Norms.L2Operator in
/-- **Optimal southeast perturbation of an ODE Jacobian (`\label{ode}`, line 903):**
starting from an arbitrary (e.g. non-structurally-stable or non-BT) Jacobian
`odeJacobianComplex G x₀ α` partitioned as `seBlockPerturb A B C D`, if `γ_*` is a simple local
extremum of `s_{k(n₂ - 1)}(S_k(D, ·))` with full-rank singular pair `(u, v)`, then
`X_* = D + optimalBlockDelta α_* (blockCols u) (blockCols v)` attains the minimum spectral-norm
distance `‖K_* - odeJacobianComplex G x₀ α‖ = α_*` among all southeast perturbations placing
`∏ i, (X - C (lam i))` into the perturbed Jacobian's characteristic polynomial. -/
theorem optimalSoutheastPerturb_odeJacobian_of_isLocalExtr_simple {n₁ n₂ m k : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ n₂)
    {G : (Fin (n₁ + n₂) → ℝ) → (Fin m → ℝ) → (Fin (n₁ + n₂) → ℝ)}
    {x₀ : Fin (n₁ + n₂) → ℝ} {α : Fin m → ℝ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₁) (Fin n₂) ℂ)
    (C : Matrix (Fin n₂) (Fin n₁) ℂ) (D : Matrix (Fin n₂) (Fin n₂) ℂ)
    (lam : Fin k → ℂ) (γ_star : Fin k → Fin k → ℂ)
    (hblk : Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) =
      odeJacobianComplex G x₀ α)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix (Fin n₁) (Fin n₁) ℂ)))
    (hextr : IsLocalExtr
      (fun γ : Fin k → Fin k → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (n₂ - 1))) γ_star)
    (hsimple : IsSimpleSingularValue (reducedPencil A B C D lam γ_star) (k * (n₂ - 1)))
    {u v : Fin k × Fin n₂ → ℂ}
    (huv : IsUnitSingularPair (reducedPencil A B C D lam γ_star)
      ((toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues (k * (n₂ - 1))) u v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let α_star := (toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues (k * (n₂ - 1))
    let X_star := D + optimalBlockDelta α_star (blockCols u) (blockCols v)
    let K_star := Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star)
    IsLeast { t : ℝ | ∃ X : Matrix (Fin n₂) (Fin n₂) ℂ,
        (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X)).charpoly ∧
        ‖Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X) -
          odeJacobianComplex G x₀ α‖ = t } α_star ∧
      ‖K_star - odeJacobianComplex G x₀ α‖ = α_star ∧
      (∀ i : Fin k, lam i ∈ spectrum ℂ K_star) ∧
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣ K_star.charpoly := by
  intro α_star X_star K_star
  obtain ⟨_, hnorm, _, hdvd⟩ := optimalSoutheastPerturb_of_isLocalExtr_simple hk
    (by simpa [Fintype.card_fin] using hm) A B C D lam γ_star hA
    (by simpa [Fintype.card_fin] using hextr) (by simpa [Fintype.card_fin] using hsimple)
    (by simpa [Fintype.card_fin] using huv) hV
  have hdvd_full :
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣ K_star.charpoly := by
    change _ ∣ (Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star)).charpoly
    rw [Matrix.charpoly_reindex]
    simpa [X_star, α_star, Fintype.card_fin] using hdvd
  have hnorm_full : ‖K_star - odeJacobianComplex G x₀ α‖ = α_star := by
    change ‖Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star) -
      odeJacobianComplex G x₀ α‖ = α_star
    rw [← hblk, l2_opNorm_reindex_seBlockPerturb_sub]
    simpa [X_star, α_star, Fintype.card_fin] using hnorm
  refine ⟨⟨⟨X_star, hdvd_full, hnorm_full⟩, ?_⟩, hnorm_full,
    fun i ↦ mem_spectrum_of_prod_X_sub_C_dvd_charpoly_ode K_star lam hdvd_full i, hdvd_full⟩
  rintro t ⟨X, hXdvd, rfl⟩
  exact singularValues_reducedPencil_le_l2_opNorm_sub_odeJacobian hk hm A B C D X lam γ_star
    hblk hA hXdvd

open scoped Matrix.Norms.L2Operator in
/-- **Unconditional `k = 2` ODE Jacobian perturbation theorem (`\label{ode}`, line 903):**
for `k = 2` prescribed eigenvalues (e.g. placing two eigenvalues off the imaginary axis or
realizing order-`2` zero multiplicity) without requiring an explicit `hV` assumption. -/
theorem optimalSoutheastPerturb_odeJacobian_two_of_isLocalExtr_simple {n₁ n₂ m : ℕ}
    (hm : 1 ≤ n₂)
    {G : (Fin (n₁ + n₂) → ℝ) → (Fin m → ℝ) → (Fin (n₁ + n₂) → ℝ)}
    {x₀ : Fin (n₁ + n₂) → ℝ} {α : Fin m → ℝ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₁) (Fin n₂) ℂ)
    (C : Matrix (Fin n₂) (Fin n₁) ℂ) (D : Matrix (Fin n₂) (Fin n₂) ℂ)
    (lam : Fin 2 → ℂ) (γ_star : Fin 2 → Fin 2 → ℂ)
    (hblk : Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) =
      odeJacobianComplex G x₀ α)
    (hA : ∀ i : Fin 2, IsUnit (A - lam i • (1 : Matrix (Fin n₁) (Fin n₁) ℂ)))
    (hN : IsUnit (schurBlockCoupling A B C lam 0 1))
    (hγ : γ_star 0 1 ≠ 0)
    (hextr : IsLocalExtr
      (fun γ : Fin 2 → Fin 2 → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (2 * (n₂ - 1))) γ_star)
    (hsimple : IsSimpleSingularValue (reducedPencil A B C D lam γ_star) (2 * (n₂ - 1)))
    {u v : Fin 2 × Fin n₂ → ℂ}
    (huv : IsUnitSingularPair (reducedPencil A B C D lam γ_star)
      ((toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues (2 * (n₂ - 1))) u v) :
    let α_star := (toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues (2 * (n₂ - 1))
    let X_star := D + optimalBlockDelta α_star (blockCols u) (blockCols v)
    let K_star := Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star)
    IsLeast { t : ℝ | ∃ X : Matrix (Fin n₂) (Fin n₂) ℂ,
        (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X)).charpoly ∧
        ‖Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X) -
          odeJacobianComplex G x₀ α‖ = t } α_star ∧
      ‖K_star - odeJacobianComplex G x₀ α‖ = α_star ∧
      (∀ i : Fin 2, lam i ∈ spectrum ℂ K_star) ∧
      (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣ K_star.charpoly := by
  have hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v :=
    conjTranspose_mul_self_eq_of_isLocalExtr_reducedPencil A B C D lam γ_star
      (2 * (n₂ - 1)) hA (by simpa [Fintype.card_fin] using hextr)
      (by simpa [Fintype.card_fin] using hsimple) (by simpa [Fintype.card_fin] using huv)
  have hV : Function.Injective (blockCols v).mulVec :=
    (injective_mulVec_blockCols_two A B C D lam γ_star hsimple.pos hA hN hγ
      (by simpa [Fintype.card_fin] using huv) hUV).1
  exact optimalSoutheastPerturb_odeJacobian_of_isLocalExtr_simple (by decide : 1 ≤ 2) hm
    A B C D lam γ_star hblk hA hextr hsimple huv hV

open scoped Matrix.Norms.L2Operator in
/-- **Zero-eigenvalue multiplicity (`lam = 0`) ODE Jacobian perturbation (`\label{ode}`,
line 903):**
minimizes `‖K_X - odeJacobianComplex G x₀ α‖` over southeast perturbations yielding algebraic
zero-eigenvalue multiplicity at least `k` (`Polynomial.X ^ k ∣ K_X.charpoly`). -/
theorem optimalSoutheastPerturb_odeJacobian_bt_target {n₁ n₂ m k : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ n₂)
    {G : (Fin (n₁ + n₂) → ℝ) → (Fin m → ℝ) → (Fin (n₁ + n₂) → ℝ)}
    {x₀ : Fin (n₁ + n₂) → ℝ} {α : Fin m → ℝ}
    (A : Matrix (Fin n₁) (Fin n₁) ℂ) (B : Matrix (Fin n₁) (Fin n₂) ℂ)
    (C : Matrix (Fin n₂) (Fin n₁) ℂ) (D : Matrix (Fin n₂) (Fin n₂) ℂ)
    (γ_star : Fin k → Fin k → ℂ)
    (hblk : Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) =
      odeJacobianComplex G x₀ α)
    (hA_unit : IsUnit A)
    (hextr : IsLocalExtr
      (fun γ : Fin k → Fin k → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D 0 γ)).singularValues (k * (n₂ - 1))) γ_star)
    (hsimple : IsSimpleSingularValue (reducedPencil A B C D 0 γ_star) (k * (n₂ - 1)))
    {u v : Fin k × Fin n₂ → ℂ}
    (huv : IsUnitSingularPair (reducedPencil A B C D 0 γ_star)
      ((toEuclideanLin (reducedPencil A B C D 0 γ_star)).singularValues (k * (n₂ - 1))) u v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let α_star := (toEuclideanLin (reducedPencil A B C D 0 γ_star)).singularValues (k * (n₂ - 1))
    let X_star := D + optimalBlockDelta α_star (blockCols u) (blockCols v)
    let K_star := Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star)
    IsLeast { t : ℝ | ∃ X : Matrix (Fin n₂) (Fin n₂) ℂ,
        Polynomial.X ^ k ∣
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X)).charpoly ∧
        ‖Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X) -
          odeJacobianComplex G x₀ α‖ = t } α_star ∧
      ‖K_star - odeJacobianComplex G x₀ α‖ = α_star ∧
      Polynomial.X ^ k ∣ K_star.charpoly := by
  have hA : ∀ i : Fin k, IsUnit (A - (0 : Fin k → ℂ) i • (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) :=
    fun _ ↦ by simpa using hA_unit
  have hres := optimalSoutheastPerturb_odeJacobian_of_isLocalExtr_simple hk hm A B C D 0 γ_star
    hblk hA hextr hsimple huv hV
  have hprod :
      (∏ i : Fin k, (Polynomial.X - Polynomial.C ((0 : Fin k → ℂ) i))) = Polynomial.X ^ k := by
    simp
  simp only [hprod] at hres
  exact ⟨hres.1, hres.2.1, hres.2.2.2⟩

private lemma ode_two_quad_jac (a b c d : ℝ) :
    let G : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun x α ↦ ![a * x 0 + b * x 1 + α 0 + x 0 ^ 2, c * x 0 + d * x 1 + x 1 ^ 2]
    IsOdeEquilibrium G 0 0 ∧
      DifferentiableAt ℝ (fun x ↦ G x 0) 0 ∧
      odeJacobianComplex G 0 0 = !![(a : ℂ), (b : ℂ); (c : ℂ), (d : ℂ)] := by
  intro G
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let f' : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![a • p0 + b • p1, c • p0 + d • p1]
  have h0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) p0 0 := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) p1 0 := p1.hasFDerivAt
  have hf' : HasFDerivAt (fun x ↦ G x 0) f' 0 := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> dsimp
    · have hlin := (h0.const_smul a).add (h1.const_smul b)
      have hsq : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
        rw [show (fun x : Fin 2 → ℝ ↦ x 0 ^ 2) = (fun x ↦ x 0) * (fun x ↦ x 0) from
            funext fun x ↦ sq _,
          show (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) = (fun x : Fin 2 → ℝ ↦ x 0) 0 • p0 +
            (fun x : Fin 2 → ℝ ↦ x 0) 0 • p0 by ext v; simp]
        exact h0.mul h0
      convert (hlin.add (hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ))).add hsq using 1
      ext x; simp
    · have hlin := (h0.const_smul c).add (h1.const_smul d)
      have hsq : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1 ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
        rw [show (fun x : Fin 2 → ℝ ↦ x 1 ^ 2) = (fun x ↦ x 1) * (fun x ↦ x 1) from
            funext fun x ↦ sq _,
          show (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) = (fun x : Fin 2 → ℝ ↦ x 1) 0 • p1 +
            (fun x : Fin 2 → ℝ ↦ x 1) 0 • p1 by ext v; simp]
        exact h1.mul h1
      convert hlin.add hsq using 1
      ext x; simp
  have hjac : odeJacobianComplex G 0 0 = !![(a : ℂ), (b : ℂ); (c : ℂ), (d : ℂ)] := by
    rw [odeJacobianComplex_def, odeJacobian_eq_of_hasFDerivAt G 0 0 hf']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, f', p0, p1]
  refine ⟨?_, hf'.differentiableAt, hjac⟩
  ext i; fin_cases i <;> simp [G]

open scoped Matrix.Norms.L2Operator ComplexOrder in
private lemma seBlockPerturb_finOne_optimal {a b c d l : ℝ} (hal : a ≠ l)
    (m₀ : ℝ) (hm₀ : (d - l : ℂ) - c * b / (a - l) = (m₀ : ℂ)) (hm₀_pos : 0 < m₀) :
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![(a : ℂ)]
    let B : Matrix (Fin 1) (Fin 1) ℂ := !![(b : ℂ)]
    let C : Matrix (Fin 1) (Fin 1) ℂ := !![(c : ℂ)]
    let D : Matrix (Fin 1) (Fin 1) ℂ := !![(d : ℂ)]
    let lam : Fin 1 → ℂ := ![(l : ℂ)]
    let u : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1
    let v : Fin 1 × Fin 1 → ℂ := fun _ ↦ 1
    let X_star := D + optimalBlockDelta m₀ (blockCols u) (blockCols v)
    (∀ i : Fin 1, IsUnit (A - lam i • 1)) ∧
      IsLeast { t : ℝ | ∃ X : Matrix (Fin 1) (Fin 1) ℂ,
          (Polynomial.X - Polynomial.C (l : ℂ)) ∣ (seBlockPerturb A B C X).charpoly ∧
          ‖X - D‖ = t } m₀ ∧
      ‖X_star - D‖ = m₀ ∧
      X_star = !![((d - m₀ : ℝ) : ℂ)] := by
  intro A B C D lam u v X_star
  have hal_ne : (a - l : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hal
  have hA : ∀ i : Fin 1, IsUnit (A - lam i • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := fun i ↦ by
    fin_cases i
    refine ⟨⟨!![(a - l : ℂ)], !![((a - l : ℂ)⁻¹)], ?_, ?_⟩, ?_⟩ <;>
      ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [A, lam, Matrix.mul_apply, hal_ne]
  have hS_eq : reducedPencil A B C D lam 0 = Matrix.of fun _ _ ↦ (m₀ : ℂ) := by
    ext ⟨i, r⟩ ⟨j, s⟩; obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _; obtain rfl : r = 0 := Subsingleton.elim _ _
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [reducedPencil_block_self A B C D lam 0 hA 0 0 0, schurBlockDiag_def]
    have hinv : (A - lam 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = !![((a - l : ℂ)⁻¹)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext r s; fin_cases r; fin_cases s
      simp [A, lam, Matrix.mul_apply, mul_inv_cancel₀ hal_ne]
    rw [hinv]
    simp only [lam, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.of_apply, B, C, D, Matrix.cons_val_fin_one]
    rw [← hm₀]; ring
  have hsv0 : (toEuclideanLin (reducedPencil A B C D lam 0)).singularValues 0 = m₀ := by
    let b1 := EuclideanSpace.basisFun (Fin 1 × Fin 1) ℂ
    have hadj : LinearMap.adjoint (toEuclideanLin (reducedPencil A B C D lam 0)) ∘ₗ
        toEuclideanLin (reducedPencil A B C D lam 0) =
        ((reducedPencil A B C D lam 0)ᴴ * reducedPencil A B C D lam 0).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change toLpLin 2 2 (reducedPencil A B C D lam 0)ᴴ ∘ₗ
        toLpLin 2 2 (reducedPencil A B C D lam 0) = _
      exact (Matrix.toLpLin_mul_same 2 _ _).symm
    have he : ∀ r : Fin 1, (LinearMap.adjoint (toEuclideanLin (reducedPencil A B C D lam 0)) ∘ₗ
        toEuclideanLin (reducedPencil A B C D lam 0))
        ((b1.reindex finProdFinEquiv) r) =
        ((m₀ ^ 2 : ℝ) : ℂ) • (b1.reindex finProdFinEquiv) r := fun r ↦ by
      fin_cases r; rw [hadj, hS_eq]; apply WithLp.ofLp_injective 2; ext ⟨i, j⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [b1, finProdFinEquiv, toLpLin_apply, mulVec, dotProduct, Complex.conj_ofReal,
        Subsingleton.elim (Fin.divNat 0) 0, Subsingleton.elim (Fin.modNat 0) 0,
        Fintype.sum_prod_type]
      ring
    have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (toEuclideanLin (reducedPencil A B C D lam 0))
      (b1.reindex finProdFinEquiv) antitone_const he ⟨0, by decide⟩
    change _ ^ 2 = m₀ ^ 2 at hsq
    nlinarith [(toEuclideanLin (reducedPencil A B C D lam 0)).singularValues_nonneg 0]
  have huv : IsUnitSingularPair (reducedPencil A B C D lam 0) m₀ u v := by
    rw [isUnitSingularPair_def]
    have hn : ‖WithLp.toLp 2 u‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq]; simp [u]
    refine ⟨hn, hn, ?_, ?_⟩ <;> ext ⟨i, r⟩ <;> rw [hS_eq] <;>
      simp [mulVec, dotProduct, u, v, Complex.conj_ofReal]
  have hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v := rfl
  have hV : Function.Injective (blockCols v).mulVec := fun x y hxy ↦ by
    ext i; fin_cases i; simpa [mulVec, dotProduct, blockCols_apply, v] using congrFun hxy 0
  obtain ⟨hnorm, _, hdvd⟩ := optimalSoutheastPerturb (by decide : 1 ≤ 1) A B C D lam 0 hm₀_pos.le
    hA huv hUV hV
  have hdvd' : (Polynomial.X - Polynomial.C (l : ℂ)) ∣ (seBlockPerturb A B C X_star).charpoly := by
    simpa [lam] using hdvd
  have hleast : IsLeast { t : ℝ | ∃ X : Matrix (Fin 1) (Fin 1) ℂ,
      (Polynomial.X - Polynomial.C (l : ℂ)) ∣ (seBlockPerturb A B C X).charpoly ∧
      ‖X - D‖ = t } m₀ := by
    refine ⟨⟨X_star, hdvd', hnorm⟩, ?_⟩
    rintro t ⟨X, hXdvd, rfl⟩
    have hlow := singularValues_reducedPencil_le_l2_opNorm_sub (by decide : 1 ≤ 1) (by decide)
      A B C D X lam 0 hA (by simpa [lam] using hXdvd)
    simpa [hsv0] using hlow
  have hX_eq : X_star = !![((d - m₀ : ℝ) : ℂ)] := by
    have hVpinv : (blockCols v).pinv = 1 := by
      rw [Matrix.pinv_eq_of_mulVec_injective hV]
      ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, blockCols_apply, v]
    rw [show X_star = D + optimalBlockDelta m₀ (blockCols u) (blockCols v) from rfl,
      optimalBlockDelta_def, hVpinv]
    ext r s; fin_cases r; fin_cases s; simp [D, blockCols_apply, u]; ring
  exact ⟨hA, hleast, hnorm, hX_eq⟩

open scoped Matrix.Norms.L2Operator in
/-- **Concrete strictly positive-distance structural stabilization witness (`\label{ode}`,
line 903):**
the nonlinear ODE `dx₀/dt = -x₀ - 2 x₁ + α₀ + x₀²`, `dx₁/dt = x₀ + x₁ + x₁²` has an equilibrium
at `(x₀, α) = (0, 0)` whose Jacobian `!![-1, -2; 1, 1]` has eigenvalues `± i` (failing structural
stability). Perturbing only the southeast entry `D = !![1]` to place `λ = -2` has **strictly
positive** minimum spectral-norm distance `α_* = 5 > 0`, attained by `X_* = !![-4]`, producing
the structurally stable Jacobian `!![-1, -2; 1, -4]` (eigenvalues `-2, -3`). -/
theorem exists_odeEquilibrium_unstable_optimal_stable_pos :
    ∃ (G : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (x₀ : Fin 2 → ℝ) (α : Fin 1 → ℝ)
      (A B C D X_star : Matrix (Fin 1) (Fin 1) ℂ),
      IsOdeEquilibrium G x₀ α ∧
      DifferentiableAt ℝ (fun x ↦ G x α) x₀ ∧
      ¬ IsStructurallyStableEquilibrium G x₀ α ∧
      Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) =
        odeJacobianComplex G x₀ α ∧
      0 < ‖X_star - D‖ ∧
      IsLeast { t : ℝ | ∃ X : Matrix (Fin 1) (Fin 1) ℂ,
          (-2 : ℂ) ∈ spectrum ℂ (seBlockPerturb A B C X) ∧ ‖X - D‖ = t } ‖X_star - D‖ ∧
      IsStructurallyStableJacobian
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star)) := by
  obtain ⟨heq, hdiff, hjac⟩ := ode_two_quad_jac (-1) (-2) 1 1
  let G : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun x α ↦ ![(-1) * x 0 + (-2) * x 1 + α 0 + x 0 ^ 2, 1 * x 0 + 1 * x 1 + x 1 ^ 2]
  have hblk : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (seBlockPerturb !![(-1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] !![(1 : ℂ)]) =
      odeJacobianComplex G 0 0 := by
    rw [hjac]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, finSumFinEquiv, Fin.addCases]
  have hnot_stab : ¬ IsStructurallyStableEquilibrium G 0 0 := by
    intro hs
    have hI : Polynomial.aeval Complex.I (odeJacobianComplex G 0 0).charpoly = 0 := by
      rw [hjac, Matrix.charpoly_fin_two]
      simp [Polynomial.aeval_def, Matrix.trace, Matrix.det_fin_two]; ring
    exact ((isStructurallyStableJacobian_iff_aeval_charpoly _).mp hs.2.2) Complex.I hI (by simp)
  have hm₀ : ((1 : ℝ) - (-2 : ℝ) : ℂ) - (1 : ℝ) * (-2 : ℝ) / ((-1 : ℝ) - (-2 : ℝ)) =
      ((5 : ℝ) : ℂ) := by norm_num
  obtain ⟨_, hleast, hnorm, hX_eq⟩ := seBlockPerturb_finOne_optimal (by norm_num : (-1 : ℝ) ≠ -2)
    5 hm₀ (by norm_num)
  let X_star := !![(1 : ℂ)] +
    optimalBlockDelta 5 (blockCols (fun _ : Fin 1 × Fin 1 ↦ 1))
      (blockCols (fun _ : Fin 1 × Fin 1 ↦ 1))
  have hX_norm : ‖X_star - !![(1 : ℂ)]‖ = 5 := hnorm
  have hX_star_eq : X_star = !![(-4 : ℂ)] := by
    have h1 : (!![(1 : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) = !![((1 : ℝ) : ℂ)] := by simp
    dsimp only [X_star]; rw [h1, hX_eq]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hK_re : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (seBlockPerturb !![(-1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] X_star) =
      !![(-1 : ℂ), -2; 1, -4] := by
    rw [hX_star_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, finSumFinEquiv, Fin.addCases]
  have hstab : IsStructurallyStableJacobian (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (seBlockPerturb !![(-1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] X_star)) := by
    rw [isStructurallyStableJacobian_iff_aeval_charpoly, hK_re]
    intro μ hμ
    have hpoly : (!![(-1 : ℂ), -2; 1, -4]).charpoly =
        (Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 3) := by
      rw [Matrix.charpoly_fin_two]
      simp [Matrix.trace, Matrix.det_fin_two, map_ofNat]; ring
    rw [hpoly, map_mul, mul_eq_zero] at hμ
    rcases hμ with h2 | h3
    · have : μ = -2 := eq_neg_of_add_eq_zero_left (by simpa using h2)
      rw [this]; norm_num
    · have : μ = -3 := eq_neg_of_add_eq_zero_left (by simpa using h3)
      rw [this]; norm_num
  have hleast_spec : IsLeast { t : ℝ | ∃ X : Matrix (Fin 1) (Fin 1) ℂ,
      (-2 : ℂ) ∈ spectrum ℂ (seBlockPerturb !![(-1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] X) ∧
      ‖X - !![(1 : ℂ)]‖ = t } 5 := by
    have hiff (X : Matrix (Fin 1) (Fin 1) ℂ) :
        (-2 : ℂ) ∈ spectrum ℂ (seBlockPerturb !![(-1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] X) ↔
          (Polynomial.X - Polynomial.C ((-2 : ℝ) : ℂ)) ∣
            (seBlockPerturb !![(-1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] X).charpoly := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Matrix.eval_charpoly,
        spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
      have hmap : algebraMap ℂ (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) (-2 : ℂ) -
          seBlockPerturb !![(-1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] X =
          Matrix.scalar (Fin 1 ⊕ Fin 1) ((-2 : ℝ) : ℂ) -
          seBlockPerturb !![(-1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] X := by
        ext a b
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.diagonal_apply]
        split_ifs <;> ring
      rw [hmap]
    simpa [hiff] using hleast
  refine ⟨G, 0, 0, !![(-1 : ℂ)], !![(-2 : ℂ)], !![(1 : ℂ)], !![(1 : ℂ)], X_star,
    heq, hdiff, hnot_stab, hblk, by rw [hX_norm]; norm_num, ?_, hstab⟩
  rw [hX_norm]; exact hleast_spec

open scoped Matrix.Norms.L2Operator in
/-- **Concrete strictly positive-distance Bogdanov–Takens realization witness (`\label{ode}`,
line 903):**
the nonlinear ODE `dx₀/dt = x₀ - 2 x₁ + α₀ + x₀²`, `dx₁/dt = x₀ - x₁ + x₁²` has a
non-BT, non-structurally-stable equilibrium at `(x₀, α) = (0, 0)` (Jacobian `!![1, -2; 1, -1]`
has eigenvalues `± i` and `det = 1 ≠ 0`). Perturbing only `D = !![-1]` to place `0` into the
spectrum has **strictly positive** minimum distance `α_* = 1 > 0`, attained by `X_* = !![-2]`,
producing the order-`1` Bogdanov–Takens Jacobian `!![1, -2; 1, -2]`. -/
theorem exists_odeEquilibrium_nonBT_optimal_bt_pos :
    ∃ (G : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (x₀ : Fin 2 → ℝ) (α : Fin 1 → ℝ)
      (A B C D X_star : Matrix (Fin 1) (Fin 1) ℂ),
      IsOdeEquilibrium G x₀ α ∧
      DifferentiableAt ℝ (fun x ↦ G x α) x₀ ∧
      ¬ IsStructurallyStableEquilibrium G x₀ α ∧
      (∀ k : ℕ, ¬ IsBogdanovTakensEquilibrium G x₀ α k) ∧
      Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C D) =
        odeJacobianComplex G x₀ α ∧
      0 < ‖X_star - D‖ ∧
      IsLeast { t : ℝ | ∃ X : Matrix (Fin 1) (Fin 1) ℂ,
          Polynomial.X ∣ (seBlockPerturb A B C X).charpoly ∧ ‖X - D‖ = t } ‖X_star - D‖ ∧
      IsBogdanovTakensJacobian
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (seBlockPerturb A B C X_star)) 1 := by
  obtain ⟨heq, hdiff, hjac⟩ := ode_two_quad_jac 1 (-2) 1 (-1)
  let G : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun x α ↦ ![1 * x 0 + (-2) * x 1 + α 0 + x 0 ^ 2, 1 * x 0 + (-1) * x 1 + x 1 ^ 2]
  have hblk : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (seBlockPerturb !![(1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] !![(-1 : ℂ)]) =
      odeJacobianComplex G 0 0 := by
    rw [hjac]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, finSumFinEquiv, Fin.addCases]
  have hnot_stab : ¬ IsStructurallyStableEquilibrium G 0 0 := by
    intro hs
    have hI : Polynomial.aeval Complex.I (odeJacobianComplex G 0 0).charpoly = 0 := by
      rw [hjac, Matrix.charpoly_fin_two]
      simp [Polynomial.aeval_def, Matrix.trace, Matrix.det_fin_two]; ring
    exact ((isStructurallyStableJacobian_iff_aeval_charpoly _).mp hs.2.2) Complex.I hI (by simp)
  have hnot_bt : ∀ k : ℕ, ¬ IsBogdanovTakensEquilibrium G 0 0 k := by
    intro k hbt
    have hX : Polynomial.X ∣ (odeJacobianComplex G 0 0).charpoly := by
      simpa using (pow_dvd_pow Polynomial.X hbt.2.2.1).trans hbt.2.2.2.1
    have h0 : Polynomial.aeval (0 : ℂ) (odeJacobianComplex G 0 0).charpoly = 0 := by
      simpa using Polynomial.dvd_iff_isRoot.mp (by simpa using hX)
    rw [hjac, Matrix.charpoly_fin_two] at h0
    simp [Polynomial.aeval_def, Matrix.trace, Matrix.det_fin_two] at h0
    norm_num at h0
  have hm₀ : ((-1 : ℝ) - (0 : ℝ) : ℂ) - (1 : ℝ) * (-2 : ℝ) / ((1 : ℝ) - (0 : ℝ)) =
      ((1 : ℝ) : ℂ) := by norm_num
  obtain ⟨_, hleast, hnorm, hX_eq⟩ := seBlockPerturb_finOne_optimal (by norm_num : (1 : ℝ) ≠ 0)
    1 hm₀ (by norm_num)
  let X_star := !![(-1 : ℂ)] +
    optimalBlockDelta 1 (blockCols (fun _ : Fin 1 × Fin 1 ↦ 1))
      (blockCols (fun _ : Fin 1 × Fin 1 ↦ 1))
  have hX_norm : ‖X_star - !![(-1 : ℂ)]‖ = 1 := by simpa [X_star] using hnorm
  have hX_star_eq : X_star = !![(-2 : ℂ)] := by
    have h1 : (!![(-1 : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) = !![((-1 : ℝ) : ℂ)] := by simp
    dsimp only [X_star]; rw [h1, hX_eq]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hK_re : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (seBlockPerturb !![(1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] X_star) =
      !![(1 : ℂ), -2; 1, -2] := by
    rw [hX_star_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, finSumFinEquiv, Fin.addCases]
  have hbt : IsBogdanovTakensJacobian (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (seBlockPerturb !![(1 : ℂ)] !![(-2 : ℂ)] !![(1 : ℂ)] X_star)) 1 := by
    rw [hK_re]
    have hchar : (!![(1 : ℂ), -2; 1, -2]).charpoly = Polynomial.X * (Polynomial.X + 1) := by
      rw [Matrix.charpoly_fin_two]; simp [Matrix.trace, Matrix.det_fin_two, map_ofNat]; ring
    have hdvd1 : Polynomial.X ^ 1 ∣ (!![(1 : ℂ), -2; 1, -2]).charpoly := by
      rw [pow_one, hchar]; exact dvd_mul_right _ _
    have hnot2 : ¬ Polynomial.X ^ 2 ∣ (!![(1 : ℂ), -2; 1, -2]).charpoly := by
      rw [hchar]; intro hdvd
      have h0 : (Polynomial.X + (1 : ℂ[X])).eval 0 = 0 := by
        have hX1 : Polynomial.X ∣ (Polynomial.X + (1 : ℂ[X])) := by
          have : (Polynomial.X : ℂ[X]) * Polynomial.X ∣ Polynomial.X * (Polynomial.X + 1) := by
            simpa [sq] using hdvd
          exact (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp this
        exact Polynomial.dvd_iff_isRoot.mp (by simpa using hX1)
      simp at h0
    let kvec : Fin 2 → ℂ := ![2, 1]
    have hkvec_ne : kvec ≠ 0 := by intro h; have := congrFun h 1; simp [kvec] at this
    have hker_eq : LinearMap.ker (!![(1 : ℂ), -2; 1, -2]).mulVecLin = Submodule.span ℂ {kvec} := by
      ext z; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hz; refine ⟨z 1, ?_⟩
        have h0' : z 0 = 2 * z 1 := by
          have hrow : (1 : ℂ) * z 0 + (-2 : ℂ) * z 1 = 0 := by
            simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hz 0
          linear_combination hrow
        ext i; fin_cases i
        · change z 1 * 2 = z 0
          exact (mul_comm (z 1) 2).trans h0'.symm
        · change z 1 * 1 = z 1
          exact mul_one (z 1)
      · rintro ⟨c, rfl⟩; ext i; fin_cases i <;>
          simp [mulVec, dotProduct, Fin.sum_univ_two, kvec] <;> ring
    refine ⟨le_rfl, hdvd1, hnot2, ?_⟩
    rw [hker_eq, finrank_span_singleton hkvec_ne]
  refine ⟨G, 0, 0, !![(1 : ℂ)], !![(-2 : ℂ)], !![(1 : ℂ)], !![(-1 : ℂ)], X_star,
    heq, hdiff, hnot_stab, hnot_bt, hblk, by rw [hX_norm]; norm_num, ?_, hbt⟩
  rw [hX_norm]; simpa using hleast

end DynamicalSystems

end Papers.arxiv_2510_18486
