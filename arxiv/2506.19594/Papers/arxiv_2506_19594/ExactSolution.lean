module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Azimi-Mousolou, Davoud Mirzaei,
   "Numerical solution of quantum Landau-Lifshitz-Gilbert equation", arXiv:2506.19594 (v1),
   https://arxiv.org/abs/2506.19594v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2506_19594.QLLGEquation
public import Papers.arxiv_2506_19594.SpinModel
public import Papers.arxiv_2506_19594.StandardForm

import PaperLib.Analysis.Matrix.SpectralConcentration
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Exact Rank-1 Solution of the Quantum Landau–Lifshitz–Gilbert Equation

This module formalizes Section 6, Equation `\label{rho_exact}` of Vahid Azimi-Mousolou and
Davoud Mirzaei, *"Numerical solution of quantum Landau-Lifshitz-Gilbert equation"*
(`arXiv:2506.19594v1`).

We define the non-Hermitian damped effective Hamiltonian
$\tilde{H} = \frac{1 - \mathrm{i}\kappa}{1 + \kappa^2} H$ and non-unitary propagator
$U(t) = \exp(-\frac{\mathrm{i}}{\hbar}\tilde{H}t)$. We formalize both the literal printed
formula in Equation `\label{rho_exact}` (which places $\exp(\frac{\mathrm{i}}{\hbar}\tilde{H}t) =
U(-t) = U(t)^{-1}$ on the right of $\rho_0$) and the repaired formula using the Hermitian adjoint
$U(t)^* = \exp(\frac{\mathrm{i}}{\hbar}\tilde{H}^* t)$:
$$\rho(t) = \frac{U(t)\,\rho_0\,U(t)^*}{\mathrm{Tr}\!\left(U(t)\,\rho_0\,U(t)^*\right)}.$$

We prove a three-way equivalence for rank-$1$ pure density matrices `IsRankOneDensityMatrix`:
being a pure projector `QuantumInformation.ketbraMatrix ψ` with unit norm, and satisfying
`Matrix.IsDensityMatrix ρ₀ ∧ ρ₀.rank = 1`. We then prove that the repaired formula preserves the
rank-$1$ pure density-matrix structure for all $t \in \mathbb{R}$, has strictly positive trace,
and solves the continuous-time q-LLG equation with derivative equal to `qllgVectorField`.
Conversely, the literal printed formula reduces to $U(t)\rho_0 U(t)^{-1}$ when
$\mathrm{Tr}(\rho_0) = 1$, has non-Hermitian initial derivative whenever $\kappa, \hbar \neq 0$
and $[\rho_0, H] \neq 0$, and fails on the Section 6 two-spin benchmark system, which also gives
a joint non-vacuity witness for all standing hypotheses.

## Main declarations

* `Papers.arxiv_2506_19594.dampedHamiltonian`, `conjTranspose_dampedHamiltonian`,
  `not_isHermitian_dampedHamiltonian`; `qllgPropagator`, `qllgPropagator_add`,
  `conjTranspose_qllgPropagator`.
* `Papers.arxiv_2506_19594.printedExactNumerator`, `printedExactSolution`,
  `not_isHermitian_printedExactSolution_deriv_zero`,
  `not_isQLLGRate_printedExactSolution_deriv_zero`,
  `not_isQLLGTrajectory_printedExactSolution`,
  `not_isQLLGTrajectory_twoSpinBenchmark_printedExactSolution`.
* `Papers.arxiv_2506_19594.IsRankOneDensityMatrix`,
  `isRankOneDensityMatrix_iff_exists_ketbraMatrix`,
  `isRankOneDensityMatrix_iff_isDensityMatrix_and_rank_eq_one`.
* `Papers.arxiv_2506_19594.rankOneExactNumerator`, `rankOneExactTrace`, `rankOneExactSolution`,
  `rankOneExactDeriv`, `isRankOneDensityMatrix_rankOneExactSolution`,
  `isDensityMatrix_rankOneExactSolution`, `hasDerivAt_rankOneExactSolution`,
  `isQLLGRate_rankOneExactSolution`, `isQLLGTrajectory_rankOneExactSolution`,
  `rankOneExactDeriv_eq_qllgVectorField`, `exists_nonvacuous_rankOne_qllg_setting`.

## Source correspondence

* Section 6, Eq. `\label{rho_exact}` (`main_doc.tex:392-396`): `dampedHamiltonian`,
  `qllgPropagator`, `printedExactNumerator`, `printedExactSolution`, `rankOneExactNumerator`,
  `rankOneExactTrace`, `rankOneExactSolution`, `rankOneExactDeriv`,
  `isQLLGTrajectory_rankOneExactSolution`.
* Section 6, two-spin benchmark IVP (`main_doc.tex:399-401`):
  `commutator_afDensityMatrix_twoSpinBenchmarkHamiltonian_apply`,
  `commutator_afDensityMatrix_twoSpinBenchmarkHamiltonian_ne_zero`,
  `not_isQLLGTrajectory_twoSpinBenchmark_printedExactSolution`,
  `isQLLGTrajectory_rankOneExactSolution_afDensityMatrix`,
  `isQLLGTrajectory_rankOneExactSolution_twoSpinBenchmark`,
  `exists_nonvacuous_rankOne_qllg_setting`.

## Formalization Notes

In Section 6, Eq. (6.3) (`\label{rho_exact}`, `main_doc.tex:394`), the exact rank-1 solution is
printed as
$$\rho(t) = \frac{\exp\!\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)\rho_0
  \exp\!\left(\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)}{\mathrm{Tr}\!\left(
  \exp\!\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)\rho_0
  \exp\!\left(\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)\right)}$$
with $\tilde{H} = \frac{1 - \mathrm{i}\kappa}{1 + \kappa^2}H$. Because $\tilde{H}$ is
non-Hermitian whenever $\kappa \neq 0$ and $H \neq 0$ (`not_isHermitian_dampedHamiltonian`), the
right exponential $\exp(\frac{\mathrm{i}}{\hbar}\tilde{H}t)$ in the printed display is
$U(t)^{-1}$ rather than the Hermitian adjoint
$U(t)^* = \exp(\frac{\mathrm{i}}{\hbar}\tilde{H}^* t)$.
Replacing the right factor by $U(t)^*$ yields the exact rank-1 q-LLG trajectory
(`isQLLGTrajectory_rankOneExactSolution`).
-/

public section

namespace Papers.arxiv_2506_19594

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Section 6: Damped effective Hamiltonian $\tilde{H}$ -/

section DampedHamiltonian

variable {N : Type*}

/-- The damped effective Hamiltonian
$$\tilde{H} = \left(\frac{1 - \mathrm{i}\kappa}{1 + \kappa^2}\right) H$$
from Section 6, Equation `\label{rho_exact}`. -/
noncomputable def dampedHamiltonian (H : Matrix N N ℂ) (κ : ℝ) : Matrix N N ℂ :=
  ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) • H

/-- Definitional expansion of `dampedHamiltonian`. -/
theorem dampedHamiltonian_def (H : Matrix N N ℂ) (κ : ℝ) :
    dampedHamiltonian H κ = ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) • H := by
  rfl

/-- Entrywise evaluation of `dampedHamiltonian`. -/
@[simp, grind =]
theorem dampedHamiltonian_apply (H : Matrix N N ℂ) (κ : ℝ) (i j : N) :
    dampedHamiltonian H κ i j = ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) * H i j := by
  rfl

/-- For any real damping parameter $\kappa \in \mathbb{R}$, the complex denominator
$1 + \kappa^2$ has positive real part $1 + \kappa^2 > 0$. -/
theorem re_one_add_sq_pos (κ : ℝ) :
    0 < ((1 : ℂ) + (κ : ℂ) ^ 2).re := by
  have h : ((1 : ℂ) + (κ : ℂ) ^ 2).re = 1 + κ ^ 2 := by simp [sq]
  rw [h]; positivity

/-- For any real damping parameter $\kappa \in \mathbb{R}$, the complex denominator
$1 + \kappa^2$ is non-zero. -/
theorem one_add_sq_ne_zero (κ : ℝ) :
    (1 : ℂ) + (κ : ℂ) ^ 2 ≠ 0 := by
  intro h
  have hre := re_one_add_sq_pos κ
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Complex conjugate of the damping scalar $\frac{1 - \mathrm{i}\kappa}{1 + \kappa^2}$. -/
theorem star_dampedScalar (κ : ℝ) :
    star ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) =
      (1 + Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2) := by
  rw [star_div₀]
  congr 1 <;> simp [sub_eq_add_neg, sq]

/-- At zero damping $\kappa = 0$, the damped effective Hamiltonian $\tilde{H}$ reduces to $H$. -/
theorem dampedHamiltonian_zero (H : Matrix N N ℂ) :
    dampedHamiltonian H 0 = H := by
  simp [dampedHamiltonian_def]

/-- If $H$ is Hermitian, the conjugate transpose of the damped effective Hamiltonian is
$$\tilde{H}^* = \left(\frac{1 + \mathrm{i}\kappa}{1 + \kappa^2}\right) H.$$ -/
theorem conjTranspose_dampedHamiltonian {H : Matrix N N ℂ} (hH : H.IsHermitian) (κ : ℝ) :
    (dampedHamiltonian H κ)ᴴ = ((1 + Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) • H := by
  rw [dampedHamiltonian_def, Matrix.conjTranspose_smul, star_dampedScalar, hH.eq]

/-- If $H$ is Hermitian, the difference $\tilde{H}^* - \tilde{H}$ equals
$\frac{2\mathrm{i}\kappa}{1 + \kappa^2} H$. -/
theorem conjTranspose_dampedHamiltonian_sub_self {H : Matrix N N ℂ}
    (hH : H.IsHermitian) (κ : ℝ) :
    (dampedHamiltonian H κ)ᴴ - dampedHamiltonian H κ =
      ((2 * Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) • H := by
  rw [conjTranspose_dampedHamiltonian hH, dampedHamiltonian_def, ← sub_smul]
  congr 1
  ring

/-- Whenever $H$ is Hermitian and non-zero and $\kappa \neq 0$, the damped effective Hamiltonian
$\tilde{H}$ is not equal to its conjugate transpose $\tilde{H}^*$. -/
theorem conjTranspose_dampedHamiltonian_ne_self {H : Matrix N N ℂ}
    (hH : H.IsHermitian) (hH_ne : H ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    (dampedHamiltonian H κ)ᴴ ≠ dampedHamiltonian H κ := by
  intro h_eq
  have h_sub : (dampedHamiltonian H κ)ᴴ - dampedHamiltonian H κ = 0 := sub_eq_zero.mpr h_eq
  rw [conjTranspose_dampedHamiltonian_sub_self hH κ, smul_eq_zero] at h_sub
  rcases h_sub with h_scalar | h_mat
  · have h_num : 2 * Complex.I * (κ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hκ)
    exact h_num ((div_eq_zero_iff.mp h_scalar).resolve_right (one_add_sq_ne_zero κ))
  · exact hH_ne h_mat

/-- Whenever $H$ is Hermitian and non-zero and $\kappa \neq 0$, the damped effective Hamiltonian
$\tilde{H}$ is non-Hermitian. -/
theorem not_isHermitian_dampedHamiltonian {H : Matrix N N ℂ}
    (hH : H.IsHermitian) (hH_ne : H ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    ¬(dampedHamiltonian H κ).IsHermitian :=
  conjTranspose_dampedHamiltonian_ne_self hH hH_ne hκ

end DampedHamiltonian

/-! ### Section 6: Non-unitary q-LLG propagator -/

section Propagator

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The q-LLG matrix exponential propagator
$$U(t) = \exp\!\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)$$
generated by the damped effective Hamiltonian $\tilde{H}$. -/
noncomputable def qllgPropagator (H : Matrix N N ℂ) (hbar κ t : ℝ) : Matrix N N ℂ :=
  NormedSpace.exp (((-Complex.I / (hbar : ℂ)) * (t : ℂ)) • dampedHamiltonian H κ)

/-- Definitional expansion of `qllgPropagator`. -/
theorem qllgPropagator_def (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    qllgPropagator H hbar κ t =
      NormedSpace.exp (((-Complex.I / (hbar : ℂ)) * (t : ℂ)) • dampedHamiltonian H κ) := by
  rfl

/-- Rewriting `qllgPropagator` as a real scalar multiple inside the matrix exponential:
$U(t) = \exp\!\left(t \cdot \left(-\frac{\mathrm{i}}{\hbar}\tilde{H}\right)\right)$. -/
theorem qllgPropagator_eq_exp_real_smul (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    qllgPropagator H hbar κ t =
      NormedSpace.exp (t • ((-Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ)) := by
  rw [qllgPropagator_def, ← Complex.coe_smul, smul_smul, mul_comm]

/-- Rewriting `qllgPropagator H hbar κ (-t)` as a real scalar multiple inside the matrix
exponential: $U(-t) = \exp\!\left(t \cdot \left(\frac{\mathrm{i}}{\hbar}\tilde{H}\right)\right)$. -/
theorem qllgPropagator_neg_eq_exp_real_smul (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    qllgPropagator H hbar κ (-t) =
      NormedSpace.exp (t • ((Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ)) := by
  rw [qllgPropagator_def, ← Complex.coe_smul, smul_smul]
  congr 2; push_cast; ring

/-- At time $t = 0$, the q-LLG propagator is the identity matrix: $U(0) = I$. -/
@[simp]
theorem qllgPropagator_zero (H : Matrix N N ℂ) (hbar κ : ℝ) :
    qllgPropagator H hbar κ 0 = 1 := by
  simp [qllgPropagator_def]

/-- One-parameter group law for the q-LLG propagator: $U(s + t) = U(s) U(t)$. -/
theorem qllgPropagator_add (H : Matrix N N ℂ) (hbar κ s t : ℝ) :
    qllgPropagator H hbar κ (s + t) =
      qllgPropagator H hbar κ s * qllgPropagator H hbar κ t := by
  let A : Matrix N N ℂ := (-Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ
  have hcomm : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  rw [qllgPropagator_eq_exp_real_smul, qllgPropagator_eq_exp_real_smul,
    qllgPropagator_eq_exp_real_smul, add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) hcomm

/-- The propagator $U(-t) = \exp(\frac{\mathrm{i}}{\hbar}\tilde{H}t)$ is the right inverse of
$U(t) = \exp(-\frac{\mathrm{i}}{\hbar}\tilde{H}t)$. -/
@[simp]
theorem qllgPropagator_mul_neg_self (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    qllgPropagator H hbar κ t * qllgPropagator H hbar κ (-t) = 1 := by
  rw [← qllgPropagator_add, add_neg_cancel, qllgPropagator_zero]

/-- The propagator $U(-t) = \exp(\frac{\mathrm{i}}{\hbar}\tilde{H}t)$ is the left inverse of
$U(t) = \exp(-\frac{\mathrm{i}}{\hbar}\tilde{H}t)$. -/
@[simp]
theorem qllgPropagator_neg_mul_self (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    qllgPropagator H hbar κ (-t) * qllgPropagator H hbar κ t = 1 := by
  rw [← qllgPropagator_add, neg_add_cancel, qllgPropagator_zero]

/-- The conjugate transpose of the propagator $U(t)$ is
$$U(t)^* = \exp\!\left(\frac{\mathrm{i}}{\hbar}\tilde{H}^* t\right).$$ -/
theorem conjTranspose_qllgPropagator (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    (qllgPropagator H hbar κ t)ᴴ =
      NormedSpace.exp (((Complex.I / (hbar : ℂ)) * (t : ℂ)) • (dampedHamiltonian H κ)ᴴ) := by
  rw [qllgPropagator_def, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul]
  congr 2; simp [div_eq_mul_inv]

/-- Rewriting `(qllgPropagator H hbar κ t)ᴴ` as a real scalar multiple inside the matrix
exponential:
$U(t)^* = \exp\!\left(t \cdot \left(\frac{\mathrm{i}}{\hbar}\tilde{H}^*\right)\right)$. -/
theorem conjTranspose_qllgPropagator_eq_exp_real_smul (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    (qllgPropagator H hbar κ t)ᴴ =
      NormedSpace.exp (t • ((Complex.I / (hbar : ℂ)) • (dampedHamiltonian H κ)ᴴ)) := by
  rw [conjTranspose_qllgPropagator, ← Complex.coe_smul, smul_smul, mul_comm]

/-- Time derivative of $U(t)$ with the generator placed on the right:
$\frac{\mathrm{d}}{\mathrm{d}t}U(t) = U(t)\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}\right)$. -/
theorem hasDerivAt_qllgPropagator (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    HasDerivAt (qllgPropagator H hbar κ)
      (qllgPropagator H hbar κ t * ((-Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ)) t := by
  have h_eq : qllgPropagator H hbar κ = fun s : ℝ ↦
      NormedSpace.exp (s • ((-Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ)) :=
    funext fun s ↦ qllgPropagator_eq_exp_real_smul H hbar κ s
  rw [qllgPropagator_eq_exp_real_smul H hbar κ t, h_eq]
  exact hasDerivAt_exp_smul_const ((-Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ) t

/-- Time derivative of $U(t)$ with the generator placed on the left:
$\frac{\mathrm{d}}{\mathrm{d}t}U(t) = \left(-\frac{\mathrm{i}}{\hbar}\tilde{H}\right)U(t)$. -/
theorem hasDerivAt_qllgPropagator' (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    HasDerivAt (qllgPropagator H hbar κ)
      (((-Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ) * qllgPropagator H hbar κ t) t := by
  have h_eq : qllgPropagator H hbar κ = fun s : ℝ ↦
      NormedSpace.exp (s • ((-Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ)) :=
    funext fun s ↦ qllgPropagator_eq_exp_real_smul H hbar κ s
  rw [qllgPropagator_eq_exp_real_smul H hbar κ t, h_eq]
  exact hasDerivAt_exp_smul_const' ((-Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ) t

/-- Time derivative of $U(-t) = \exp(\frac{\mathrm{i}}{\hbar}\tilde{H}t)$ with the generator placed
on the right:
$\frac{\mathrm{d}}{\mathrm{d}t}U(-t) = U(-t)\left(\frac{\mathrm{i}}{\hbar}\tilde{H}\right)$. -/
theorem hasDerivAt_qllgPropagator_neg (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ qllgPropagator H hbar κ (-s))
      (qllgPropagator H hbar κ (-t) * ((Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ)) t := by
  have h_eq : (fun s : ℝ ↦ qllgPropagator H hbar κ (-s)) = fun s : ℝ ↦
      NormedSpace.exp (s • ((Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ)) :=
    funext fun s ↦ qllgPropagator_neg_eq_exp_real_smul H hbar κ s
  rw [qllgPropagator_neg_eq_exp_real_smul H hbar κ t, h_eq]
  exact hasDerivAt_exp_smul_const ((Complex.I / (hbar : ℂ)) • dampedHamiltonian H κ) t

/-- Time derivative of $U(t)^* = \exp(\frac{\mathrm{i}}{\hbar}\tilde{H}^* t)$ with the generator
placed on the right:
$\frac{\mathrm{d}}{\mathrm{d}t}U(t)^* = U(t)^*\left(\frac{\mathrm{i}}{\hbar}\tilde{H}^*\right)$. -/
theorem hasDerivAt_conjTranspose_qllgPropagator (H : Matrix N N ℂ) (hbar κ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (qllgPropagator H hbar κ s)ᴴ)
      ((qllgPropagator H hbar κ t)ᴴ *
        ((Complex.I / (hbar : ℂ)) • (dampedHamiltonian H κ)ᴴ)) t := by
  have h_eq : (fun s : ℝ ↦ (qllgPropagator H hbar κ s)ᴴ) = fun s : ℝ ↦
      NormedSpace.exp (s • ((Complex.I / (hbar : ℂ)) • (dampedHamiltonian H κ)ᴴ)) :=
    funext fun s ↦ conjTranspose_qllgPropagator_eq_exp_real_smul H hbar κ s
  rw [conjTranspose_qllgPropagator_eq_exp_real_smul H hbar κ t, h_eq]
  exact hasDerivAt_exp_smul_const ((Complex.I / (hbar : ℂ)) • (dampedHamiltonian H κ)ᴴ) t

end Propagator

/-! ### Section 6: Analysis and disproof of the literal printed formula -/

section PrintedFormulaDisproof

variable {N : Type*} [Fintype N]

private theorem lie_eq_mul_sub_mul (A B : Matrix N N ℂ) :
    ⁅A, B⁆ = A * B - B * A :=
  Ring.lie_def A B

private theorem lie_sub_right (A B C : Matrix N N ℂ) :
    ⁅A, B - C⁆ = ⁅A, B⁆ - ⁅A, C⁆ := by
  simp only [lie_eq_mul_sub_mul, mul_sub, sub_mul]
  abel

private theorem lie_smul_right {R : Type*} [Semiring R] [Module R ℂ]
    [SMulCommClass R ℂ ℂ] [IsScalarTower R ℂ ℂ] (c : R) (A B : Matrix N N ℂ) :
    ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [lie_eq_mul_sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private theorem trace_lie (A B : Matrix N N ℂ) :
    ⁅A, B⁆.trace = 0 := by
  rw [lie_eq_mul_sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Whenever $H$ and $\rho_0$ are Hermitian, $\hbar \neq 0$, $\kappa \neq 0$, and
$[\rho_0, H] \neq 0$, the initial time derivative
$\frac{\mathrm{i}(1 - \mathrm{i}\kappa)}{\hbar(1 + \kappa^2)}[\rho_0, H]$ of the literal printed
formula is not Hermitian. -/
theorem not_isHermitian_printedExactSolution_deriv_zero
    {H ρ₀ : Matrix N N ℂ} {hbar κ : ℝ}
    (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (hhbar : hbar ≠ 0) (hκ : κ ≠ 0) (hcomm : ⁅ρ₀, H⁆ ≠ 0) :
    ¬((((Complex.I / (hbar : ℂ)) * ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2))) •
      ⁅ρ₀, H⁆).IsHermitian) := by
  intro h_herm
  let c : ℂ := (Complex.I / (hbar : ℂ)) * ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2))
  have h_sub : c • ⁅ρ₀, H⁆ - (c • ⁅ρ₀, H⁆)ᴴ = 0 := by rw [h_herm.eq, sub_self]
  have h_conj : (c • ⁅ρ₀, H⁆)ᴴ =
      ((Complex.I / (hbar : ℂ)) * ((1 + Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2))) •
        ⁅ρ₀, H⁆ := by
    dsimp only [c]
    rw [Matrix.conjTranspose_smul, star_mul', star_dampedScalar,
      conjTranspose_lie_of_isHermitian hρ₀ hH, smul_neg, ← neg_smul]
    congr 1; simp [div_eq_mul_inv]
  rw [h_conj, ← sub_smul] at h_sub
  have h_scalar_eq :
      c - (Complex.I / (hbar : ℂ)) * ((1 + Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) =
      (2 * (κ : ℂ)) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    dsimp only [c]; rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]
    calc (Complex.I * (1 - Complex.I * (κ : ℂ)) - Complex.I * (1 + Complex.I * (κ : ℂ))) /
          ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))
      _ = (-2 * (Complex.I * Complex.I) * (κ : ℂ)) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) := by ring
      _ = (2 * (κ : ℂ)) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) := by rw [hI2]; ring
  rw [h_scalar_eq, smul_eq_zero] at h_sub
  rcases h_sub with h_scalar | h_mat
  · have h_num : 2 * (κ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hκ)
    have h_den : (hbar : ℂ) * (1 + (κ : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hhbar) (one_add_sq_ne_zero κ)
    exact h_num ((div_eq_zero_iff.mp h_scalar).resolve_right h_den)
  · exact hcomm h_mat

/-- Whenever $H$ and $\rho_0$ are Hermitian, $\hbar \neq 0$, $\kappa \neq 0$, and
$[\rho_0, H] \neq 0$, the initial time derivative of the literal printed formula does not satisfy
the q-LLG rate equation `IsQLLGRate` at $t = 0$. -/
theorem not_isQLLGRate_printedExactSolution_deriv_zero
    {H ρ₀ : Matrix N N ℂ} {hbar κ : ℝ}
    (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (hhbar : hbar ≠ 0) (hκ : κ ≠ 0) (hcomm : ⁅ρ₀, H⁆ ≠ 0) :
    ¬IsQLLGRate H hbar κ ρ₀
      (((Complex.I / (hbar : ℂ)) * ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2))) •
        ⁅ρ₀, H⁆) := by
  classical
  intro h_rate
  rw [isQLLGRate_iff_eq_qllgVectorField hρ₀] at h_rate
  exact not_isHermitian_printedExactSolution_deriv_zero hH hρ₀ hhbar hκ hcomm
    (h_rate ▸ isHermitian_qllgVectorField hH hbar κ ρ₀)

variable [DecidableEq N]

/-- The numerator
$$\exp\!\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)\rho_0
  \exp\!\left(\frac{\mathrm{i}}{\hbar}\tilde{H}t\right) = U(t)\,\rho_0\,U(-t)$$
of the literal printed formula in Section 6, Equation `\label{rho_exact}`. -/
noncomputable def printedExactNumerator (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) : Matrix N N ℂ :=
  qllgPropagator H hbar κ t * ρ₀ * qllgPropagator H hbar κ (-t)

/-- Definitional expansion of `printedExactNumerator`. -/
theorem printedExactNumerator_def (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    printedExactNumerator H hbar κ ρ₀ t =
      qllgPropagator H hbar κ t * ρ₀ * qllgPropagator H hbar κ (-t) := by
  rfl

/-- The literal printed formula in Section 6, Equation `\label{rho_exact}`, dividing
`printedExactNumerator` by its trace. -/
noncomputable def printedExactSolution (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) : Matrix N N ℂ :=
  ((printedExactNumerator H hbar κ ρ₀ t).trace)⁻¹ • printedExactNumerator H hbar κ ρ₀ t

/-- Definitional expansion of `printedExactSolution`. -/
theorem printedExactSolution_def (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    printedExactSolution H hbar κ ρ₀ t =
      ((printedExactNumerator H hbar κ ρ₀ t).trace)⁻¹ •
        printedExactNumerator H hbar κ ρ₀ t := by
  rfl

/-- At $t = 0$, the literal printed numerator equals $\rho_0$. -/
@[simp]
theorem printedExactNumerator_zero (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ₀ : Matrix N N ℂ) :
    printedExactNumerator H hbar κ ρ₀ 0 = ρ₀ := by
  simp [printedExactNumerator_def]

/-- Because $U(-t) = U(t)^{-1}$, the trace of the literal printed numerator
$U(t)\rho_0 U(-t)$ is identically equal to $\mathrm{Tr}(\rho_0)$ for all $t \in \mathbb{R}$. -/
@[simp]
theorem trace_printedExactNumerator (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    (printedExactNumerator H hbar κ ρ₀ t).trace = ρ₀.trace := by
  rw [printedExactNumerator_def, Matrix.trace_mul_comm, ← mul_assoc,
    qllgPropagator_neg_mul_self, one_mul]

/-- Whenever $\mathrm{Tr}(\rho_0) = 1$, the trace denominator in the literal printed formula is
identically $1$, so `printedExactSolution` reduces to `printedExactNumerator`. -/
theorem printedExactSolution_eq_printedExactNumerator (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀_tr : ρ₀.trace = 1) (t : ℝ) :
    printedExactSolution H hbar κ ρ₀ t = printedExactNumerator H hbar κ ρ₀ t := by
  rw [printedExactSolution_def, trace_printedExactNumerator, hρ₀_tr, inv_one, one_smul]

/-- At $t = 0$, the literal printed formula equals $\rho_0$ whenever $\mathrm{Tr}(\rho_0) = 1$. -/
theorem printedExactSolution_zero (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀_tr : ρ₀.trace = 1) :
    printedExactSolution H hbar κ ρ₀ 0 = ρ₀ := by
  rw [printedExactSolution_eq_printedExactNumerator H hbar κ hρ₀_tr 0, printedExactNumerator_zero]

/-- Time derivative of the literal printed numerator $U(t)\rho_0 U(-t)$ at any time
$t \in \mathbb{R}$:
$$\frac{\mathrm{d}}{\mathrm{d}t}\bigl(U(t)\rho_0 U(-t)\bigr) =
  \left(\frac{\mathrm{i}}{\hbar}\cdot\frac{1 - \mathrm{i}\kappa}{1 + \kappa^2}\right)
  \bigl[U(t)\rho_0 U(-t), H\bigr].$$ -/
theorem hasDerivAt_printedExactNumerator (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    HasDerivAt (printedExactNumerator H hbar κ ρ₀)
      (((Complex.I / (hbar : ℂ)) * ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2))) •
        ⁅printedExactNumerator H hbar κ ρ₀ t, H⁆) t := by
  have hU_left := (hasDerivAt_qllgPropagator' H hbar κ t).mul (hasDerivAt_const t ρ₀)
  have h_prod := hU_left.mul (hasDerivAt_qllgPropagator_neg H hbar κ t)
  have h_neg :
      (-Complex.I / (hbar : ℂ)) * ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) =
        -((Complex.I / (hbar : ℂ)) * ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2))) := by
    ring
  refine h_prod.congr_deriv ?_
  simp only [printedExactNumerator_def, dampedHamiltonian_def, Pi.mul_apply,
    lie_eq_mul_sub_mul, mul_zero, add_zero, smul_smul, smul_mul_assoc, mul_smul_comm,
    smul_sub, mul_assoc]
  rw [h_neg, neg_smul]; abel

/-- Time derivative of the literal printed solution at $t = 0$ for any initial matrix $\rho_0$
with unit trace $\mathrm{Tr}(\rho_0) = 1$:
$$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}\rho_{\mathrm{printed}}(t) =
  \left(\frac{\mathrm{i}}{\hbar}\cdot\frac{1 - \mathrm{i}\kappa}{1 + \kappa^2}\right)
  [\rho_0, H].$$ -/
theorem hasDerivAt_printedExactSolution_zero (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀_tr : ρ₀.trace = 1) :
    HasDerivAt (printedExactSolution H hbar κ ρ₀)
      (((Complex.I / (hbar : ℂ)) * ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2))) •
        ⁅ρ₀, H⁆) 0 := by
  have h_eq : printedExactSolution H hbar κ ρ₀ = printedExactNumerator H hbar κ ρ₀ :=
    funext fun s ↦ printedExactSolution_eq_printedExactNumerator H hbar κ hρ₀_tr s
  rw [h_eq]
  simpa only [printedExactNumerator_zero] using hasDerivAt_printedExactNumerator H hbar κ ρ₀ 0

/-- Whenever $H$ and $\rho_0$ are Hermitian with $\mathrm{Tr}(\rho_0) = 1$, $\hbar \neq 0$,
$\kappa \neq 0$, and $[\rho_0, H] \neq 0$, the literal printed formula `printedExactSolution`
is not a q-LLG trajectory for any derivative function $\dot{\rho}$. -/
theorem not_isQLLGTrajectory_printedExactSolution
    {H ρ₀ : Matrix N N ℂ} {hbar κ : ℝ}
    (hH : H.IsHermitian) (hρ₀ : ρ₀.IsHermitian) (hρ₀_tr : ρ₀.trace = 1)
    (hhbar : hbar ≠ 0) (hκ : κ ≠ 0) (hcomm : ⁅ρ₀, H⁆ ≠ 0)
    (ρ_dot : ℝ → Matrix N N ℂ) :
    ¬IsQLLGTrajectory H hbar κ (printedExactSolution H hbar κ ρ₀) ρ_dot := by
  intro h_traj
  have h_rate0 := h_traj.isQLLGRate 0
  have h_eq_deriv :=
    (h_traj.hasDerivAt 0).unique (hasDerivAt_printedExactSolution_zero H hbar κ hρ₀_tr)
  rw [printedExactSolution_zero H hbar κ hρ₀_tr, h_eq_deriv] at h_rate0
  exact not_isQLLGRate_printedExactSolution_deriv_zero hH hρ₀ hhbar hκ hcomm h_rate0

end PrintedFormulaDisproof

/-! ### Section 6: Concrete counterexample on the two-spin benchmark system -/

section TwoSpinBenchmarkCounterexample

private theorem sitePauliMatrix_zero_mul_one_apply (u v : Fin 3) (x y : SpinConfig 2) :
    (sitePauliMatrix (n := 2) 0 u * sitePauliMatrix (n := 2) 1 v) x y =
      pauliMatrix u (x 0) (y 0) * pauliMatrix v (x 1) (y 1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i : Fin 2 ↦ if i = 0 then y 0 else x 1)]
  · simp [genSitePauliMatrix_apply, Fin.prod_univ_two, Matrix.one_apply]
  · intro z _ hz
    simp only [genSitePauliMatrix_apply, Fin.prod_univ_two, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff]
    by_cases h0 : z 0 = y 0
    · have h1 : x 1 ≠ z 1 := fun h1 ↦ hz (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      simp [h1]
    · simp [h0]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Evaluation of the off-diagonal $(00, 01)$ entry of the commutator
$[\ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1}, H]$ for the two-spin benchmark Hamiltonian $H$:
$$[\ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1}, H]_{00, 01} = \frac{\hbar\,\mu\,|B|}{2}.$$ -/
theorem commutator_afDensityMatrix_twoSpinBenchmarkHamiltonian_apply
    (hbar J dMag mu bMag : ℝ) :
    ⁅afDensityMatrix 2 1, twoSpinBenchmarkHamiltonian hbar J dMag mu bMag⁆
      (allZeroConfig 2) (afConfig 2 1) =
    ((hbar * mu * bMag / 2 : ℝ) : ℂ) := by
  have h_neq : allZeroConfig 2 ≠ afConfig 2 1 := by
    intro h
    have h1 := congrArg Fin.val (congrFun h 1)
    simp [allZeroConfig_apply, afConfig_apply] at h1
  have h_cfg0 : afConfig 2 1 0 = 0 := Fin.ext (by simp [afConfig_apply])
  have h_cfg1 : afConfig 2 1 1 = 1 := Fin.ext (by simp [afConfig_apply])
  have h_af_left : ∀ z : SpinConfig 2, afDensityMatrix 2 1 (allZeroConfig 2) z = 0 := fun z ↦ by
    simp [afDensityMatrix_apply, afState_apply, h_neq]
  have h_af_right : ∀ z : SpinConfig 2,
      afDensityMatrix 2 1 z (afConfig 2 1) = if z = afConfig 2 1 then 1 else 0 := fun z ↦ by
    simp [afDensityMatrix_apply, afState_apply]
  have h_comm_entry :
      ⁅afDensityMatrix 2 1, twoSpinBenchmarkHamiltonian hbar J dMag mu bMag⁆
        (allZeroConfig 2) (afConfig 2 1) =
      -twoSpinBenchmarkHamiltonian hbar J dMag mu bMag (allZeroConfig 2) (afConfig 2 1) := by
    simp [lie_eq_mul_sub_mul, Matrix.mul_apply, h_af_left, h_af_right]
  have h_same : ∀ (i : Fin 2) (v : Fin 3),
      (spinOp (n := 2) hbar i v * spinOp (n := 2) hbar i v)
        (allZeroConfig 2) (afConfig 2 1) = 0 := by
    intro i v
    simp only [genSpinOp_def, Matrix.smul_mul, Matrix.mul_smul, genSitePauliMatrix_mul_self]
    simp [h_neq]
  have h_diff01 : ∀ (u v : Fin 3),
      (spinOp (n := 2) hbar 0 u * spinOp (n := 2) hbar 1 v)
        (allZeroConfig 2) (afConfig 2 1) =
      ((hbar / 2 : ℝ) : ℂ) * (((hbar / 2 : ℝ) : ℂ) *
        (pauliMatrix u 0 0 * pauliMatrix v 0 1)) := by
    intro u v
    simp only [genSpinOp_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      sitePauliMatrix_zero_mul_one_apply, allZeroConfig_apply, h_cfg0, h_cfg1]
  have h_diff10 : ∀ (u v : Fin 3),
      (spinOp (n := 2) hbar 1 u * spinOp (n := 2) hbar 0 v)
        (allZeroConfig 2) (afConfig 2 1) =
      ((hbar / 2 : ℝ) : ℂ) * (((hbar / 2 : ℝ) : ℂ) *
        (pauliMatrix v 0 0 * pauliMatrix u 0 1)) := by
    intro u v
    have h_comm : spinOp (n := 2) hbar 1 u * spinOp (n := 2) hbar 0 v =
        spinOp (n := 2) hbar 0 v * spinOp (n := 2) hbar 1 u :=
      genSpinOp_comm_of_ne hbar (by decide) u v
    rw [h_comm, h_diff01 v u]
  rw [h_comm_entry]
  simp only [twoSpinBenchmarkHamiltonian_def, spinHamiltonian_def, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, spinDot_def, spinCross_def,
    twoSpinBenchmarkDMI_apply, twoSpinBenchmarkField_apply,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
  simp only [h_same, h_diff01, h_diff10, genSpinOp_apply, genSitePauliMatrix_apply,
    Fin.prod_univ_two, allZeroConfig_apply, h_cfg0, h_cfg1, Fin.isValue]
  simp; ring

/-- For the two-spin benchmark Hamiltonian with $\hbar \neq 0$, $\mu \neq 0$, and $|B| \neq 0$,
the initial antiferromagnetic state $\rho_0 = \ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1} =
\ket{01}\bra{01}$ does not commute with $H$. -/
theorem commutator_afDensityMatrix_twoSpinBenchmarkHamiltonian_ne_zero
    {hbar : ℝ} (hhbar : hbar ≠ 0) (J dMag : ℝ) {mu bMag : ℝ} (hmu : mu ≠ 0) (hb : bMag ≠ 0) :
    ⁅afDensityMatrix 2 1, twoSpinBenchmarkHamiltonian hbar J dMag mu bMag⁆ ≠ 0 := by
  intro h_zero
  have h_entry := congrFun (congrFun h_zero (allZeroConfig 2)) (afConfig 2 1)
  rw [commutator_afDensityMatrix_twoSpinBenchmarkHamiltonian_apply, Matrix.zero_apply,
    Complex.ofReal_eq_zero] at h_entry
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hhbar hmu) hb) two_ne_zero h_entry

/-- On the concrete Section 6 two-spin benchmark system ($n = 2$, $\hbar = 0.658$, $\kappa = 0.5$,
$J = 1$, $|D| = 0.4$, $|B| = 1$, $\mu_B = 5.8 \times 10^{-2}$, $g = 2$, and
$\rho_0 = \ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1} = \ket{01}\bra{01}$), the literal printed formula
in Equation `\label{rho_exact}` fails to satisfy the q-LLG trajectory equation. -/
theorem not_isQLLGTrajectory_twoSpinBenchmark_printedExactSolution
    (ρ_dot : ℝ → Matrix (SpinConfig 2) (SpinConfig 2) ℂ) :
    let hbar : ℝ := 658 / 1000
    let κ : ℝ := 1 / 2
    let mu : ℝ := gyromagneticConst (58 / 1000) 2 hbar
    let H := twoSpinBenchmarkHamiltonian hbar 1 (4 / 10) mu 1
    let ρ₀ := afDensityMatrix 2 1
    ¬IsQLLGTrajectory H hbar κ (printedExactSolution H hbar κ ρ₀) ρ_dot := by
  dsimp only
  exact not_isQLLGTrajectory_printedExactSolution
    (isHermitian_twoSpinBenchmarkHamiltonian _ _ _ _ _)
    (isHermitian_afDensityMatrix 2 1) (trace_afDensityMatrix 2 1) (by norm_num) (by norm_num)
    (commutator_afDensityMatrix_twoSpinBenchmarkHamiltonian_ne_zero
      (by norm_num) 1 (4 / 10) (by simp) (by norm_num))
    ρ_dot

end TwoSpinBenchmarkCounterexample

/-! ### Section 6: Rank-1 pure density matrices and triple-commutator projection identity -/

section RankOneDensityMatrix

variable {N : Type*} [Fintype N]

/-- A matrix $\rho_0 \in M_N(\mathbb{C})$ is a rank-$1$ pure density matrix if it is Hermitian, has
unit trace $\mathrm{Tr}(\rho_0) = 1$, and satisfies the rank-$1$ sandwich identity
$\rho_0 A \rho_0 = \mathrm{Tr}(A\rho_0)\rho_0$ for every matrix $A \in M_N(\mathbb{C})$. -/
def IsRankOneDensityMatrix (ρ₀ : Matrix N N ℂ) : Prop :=
  ρ₀.IsHermitian ∧ ρ₀.trace = 1 ∧ ∀ A : Matrix N N ℂ, ρ₀ * A * ρ₀ = (A * ρ₀).trace • ρ₀

/-- Definitional expansion of `IsRankOneDensityMatrix`. -/
theorem isRankOneDensityMatrix_def (ρ₀ : Matrix N N ℂ) :
    IsRankOneDensityMatrix ρ₀ =
      (ρ₀.IsHermitian ∧ ρ₀.trace = 1 ∧
        ∀ A : Matrix N N ℂ, ρ₀ * A * ρ₀ = (A * ρ₀).trace • ρ₀) := by
  rfl

/-- Characterization of `IsRankOneDensityMatrix`. -/
@[simp, grind =]
theorem isRankOneDensityMatrix_iff {ρ₀ : Matrix N N ℂ} :
    IsRankOneDensityMatrix ρ₀ ↔
      ρ₀.IsHermitian ∧ ρ₀.trace = 1 ∧
        ∀ A : Matrix N N ℂ, ρ₀ * A * ρ₀ = (A * ρ₀).trace • ρ₀ := by
  rfl

/-- A rank-$1$ density matrix is Hermitian. -/
theorem IsRankOneDensityMatrix.isHermitian {ρ₀ : Matrix N N ℂ}
    (hρ₀ : IsRankOneDensityMatrix ρ₀) : ρ₀.IsHermitian :=
  hρ₀.1

/-- A rank-$1$ density matrix has unit trace $\mathrm{Tr}(\rho_0) = 1$. -/
theorem IsRankOneDensityMatrix.trace_eq_one {ρ₀ : Matrix N N ℂ}
    (hρ₀ : IsRankOneDensityMatrix ρ₀) : ρ₀.trace = 1 :=
  hρ₀.2.1

/-- The rank-$1$ sandwich identity $\rho_0 A \rho_0 = \mathrm{Tr}(A\rho_0)\rho_0$. -/
theorem IsRankOneDensityMatrix.mul_right_mul_self {ρ₀ : Matrix N N ℂ}
    (hρ₀ : IsRankOneDensityMatrix ρ₀) (A : Matrix N N ℂ) :
    ρ₀ * A * ρ₀ = (A * ρ₀).trace • ρ₀ :=
  hρ₀.2.2 A

/-- The rank-$1$ sandwich identity written with $\mathrm{Tr}(\rho_0 A)$:
$\rho_0 A \rho_0 = \mathrm{Tr}(\rho_0 A)\rho_0$. -/
theorem IsRankOneDensityMatrix.mul_left_mul_self {ρ₀ : Matrix N N ℂ}
    (hρ₀ : IsRankOneDensityMatrix ρ₀) (A : Matrix N N ℂ) :
    ρ₀ * A * ρ₀ = (ρ₀ * A).trace • ρ₀ := by
  rw [Matrix.trace_mul_comm, hρ₀.mul_right_mul_self A]

/-- A rank-$1$ density matrix is non-zero. -/
theorem IsRankOneDensityMatrix.ne_zero {ρ₀ : Matrix N N ℂ}
    (hρ₀ : IsRankOneDensityMatrix ρ₀) : ρ₀ ≠ 0 := by
  intro h; have htr := hρ₀.trace_eq_one; simp [h] at htr

/-- Every normalized pure-state outer product `QuantumInformation.ketbraMatrix ψ` with
$\sum_x |\psi(x)|^2 = 1$ is a rank-$1$ density matrix. -/
theorem isRankOneDensityMatrix_ketbraMatrix {ψ : N → ℂ}
    (hψ : ∑ x : N, Complex.normSq (ψ x) = 1) :
    IsRankOneDensityMatrix (QuantumInformation.ketbraMatrix ψ) :=
  ⟨QuantumInformation.isHermitian_ketbraMatrix ψ,
    trace_ketbraMatrix_of_sum_normSq_eq_one hψ,
    ketbraMatrix_mul_right_mul_self ψ⟩

/-- Every rank-$1$ density matrix is idempotent: $\rho_0^2 = \rho_0$. -/
theorem IsRankOneDensityMatrix.mul_self {ρ₀ : Matrix N N ℂ}
    (hρ₀ : IsRankOneDensityMatrix ρ₀) : ρ₀ * ρ₀ = ρ₀ := by
  classical
  simpa only [mul_one, one_mul, hρ₀.trace_eq_one, one_smul] using
    hρ₀.mul_right_mul_self (1 : Matrix N N ℂ)

/-- Every rank-$1$ density matrix is positive semidefinite. -/
theorem IsRankOneDensityMatrix.posSemidef {ρ₀ : Matrix N N ℂ}
    (hρ₀ : IsRankOneDensityMatrix ρ₀) : ρ₀.PosSemidef := by
  have h_eq : ρ₀ᴴ * ρ₀ = ρ₀ := by rw [hρ₀.isHermitian.eq, hρ₀.mul_self]
  rw [← h_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self ρ₀

/-- Every rank-$1$ density matrix satisfies `Matrix.IsDensityMatrix`. -/
theorem IsRankOneDensityMatrix.isDensityMatrix {ρ₀ : Matrix N N ℂ}
    (hρ₀ : IsRankOneDensityMatrix ρ₀) : ρ₀.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨hρ₀.posSemidef, hρ₀.trace_eq_one⟩

/-- Equivalence between `IsRankOneDensityMatrix ρ₀` and existence of a unit vector
$\psi : N \to \mathbb{C}$ with $\rho_0 = \ket{\psi}\bra{\psi}$. -/
theorem isRankOneDensityMatrix_iff_exists_ketbraMatrix {ρ₀ : Matrix N N ℂ} :
    IsRankOneDensityMatrix ρ₀ ↔
      ∃ ψ : N → ℂ, ∑ x : N, Complex.normSq (ψ x) = 1 ∧
        ρ₀ = QuantumInformation.ketbraMatrix ψ := by
  classical
  constructor
  · intro hρ₀
    have hdiag_ex : ∃ i₀ : N, ρ₀ i₀ i₀ ≠ 0 := by
      by_contra h_all; push Not at h_all
      have htr := hρ₀.trace_eq_one
      simp [Matrix.trace, Matrix.diag_apply, h_all] at htr
    obtain ⟨i₀, hi₀_ne⟩ := hdiag_ex
    have h_sand := hρ₀.mul_right_mul_self (Matrix.single i₀ i₀ (1 : ℂ))
    have h_entry : ∀ x y : N, ρ₀ x i₀ * ρ₀ i₀ y = ρ₀ i₀ i₀ * ρ₀ x y := by
      intro x y
      have hxy := congrFun (congrFun h_sand x) y
      have hlhs : (ρ₀ * Matrix.single i₀ i₀ (1 : ℂ) * ρ₀) x y = ρ₀ x i₀ * ρ₀ i₀ y := by
        simp only [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hrhs : ((Matrix.single i₀ i₀ (1 : ℂ) * ρ₀).trace • ρ₀) x y = ρ₀ i₀ i₀ * ρ₀ x y := by
        simp [Matrix.trace_single_mul]
      rw [hlhs, hrhs] at hxy; exact hxy
    have h_diag_nonneg : (0 : ℂ) ≤ ρ₀ i₀ i₀ := hρ₀.posSemidef.diag_nonneg
    have him : (ρ₀ i₀ i₀).im = 0 := (Complex.nonneg_iff.mp h_diag_nonneg).2.symm
    have hre_nonneg : 0 ≤ (ρ₀ i₀ i₀).re := (Complex.nonneg_iff.mp h_diag_nonneg).1
    have hre_pos : 0 < (ρ₀ i₀ i₀).re :=
      lt_of_le_of_ne hre_nonneg fun h ↦ hi₀_ne (Complex.ext h.symm him)
    let c : ℝ := Real.sqrt (ρ₀ i₀ i₀).re
    let ψ : N → ℂ := fun x ↦ (c⁻¹ : ℂ) * ρ₀ x i₀
    have h_inv_sq : ((c⁻¹ : ℂ) * (c⁻¹ : ℂ)) * ρ₀ i₀ i₀ = 1 := by
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hre_pos)
      have h_diag_eq : ((c : ℂ) * (c : ℂ)) = ρ₀ i₀ i₀ := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre_nonneg]
        exact Complex.ext rfl him.symm
      rw [← h_diag_eq]
      calc ((c⁻¹ : ℂ) * (c⁻¹ : ℂ)) * ((c : ℂ) * (c : ℂ))
        _ = ((c⁻¹ : ℂ) * (c : ℂ)) * ((c⁻¹ : ℂ) * (c : ℂ)) := by ring
        _ = 1 := by simp [inv_mul_cancel₀ hc_ne]
    have h_ketbra : ρ₀ = QuantumInformation.ketbraMatrix ψ := by
      ext x y
      have h_herm : star (ρ₀ y i₀) = ρ₀ i₀ y := by
        rw [← Matrix.conjTranspose_apply, hρ₀.isHermitian.eq]
      rw [QuantumInformation.ketbraMatrix_apply]
      dsimp only [ψ]
      rw [star_mul, star_inv₀, h_herm, Complex.star_def, Complex.conj_ofReal]
      calc ρ₀ x y = (((c⁻¹ : ℂ) * (c⁻¹ : ℂ)) * ρ₀ i₀ i₀) * ρ₀ x y := by rw [h_inv_sq, one_mul]
        _ = ((c⁻¹ : ℂ) * (c⁻¹ : ℂ)) * (ρ₀ i₀ i₀ * ρ₀ x y) := by ring
        _ = ((c⁻¹ : ℂ) * (c⁻¹ : ℂ)) * (ρ₀ x i₀ * ρ₀ i₀ y) := by rw [← h_entry x y]
        _ = (c⁻¹ : ℂ) * ρ₀ x i₀ * (ρ₀ i₀ y * (c⁻¹ : ℂ)) := by ring
    refine ⟨ψ, ?_, h_ketbra⟩
    have htr : ((∑ x : N, ‖ψ x‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [← QuantumInformation.trace_ketbraMatrix ψ, ← h_ketbra, hρ₀.trace_eq_one,
        Complex.ofReal_one]
    simpa [Complex.normSq_eq_norm_sq] using Complex.ofReal_injective htr
  · rintro ⟨ψ, hψ, rfl⟩
    exact isRankOneDensityMatrix_ketbraMatrix hψ

/-- Equivalence between `IsRankOneDensityMatrix ρ₀` and the canonical rank-1 density-matrix
condition `ρ₀.IsDensityMatrix ∧ ρ₀.rank = 1`. -/
theorem isRankOneDensityMatrix_iff_isDensityMatrix_and_rank_eq_one {ρ₀ : Matrix N N ℂ} :
    IsRankOneDensityMatrix ρ₀ ↔ ρ₀.IsDensityMatrix ∧ ρ₀.rank = 1 := by
  classical
  constructor
  · intro hρ₀
    obtain ⟨ψ, hψ, h_eq⟩ := isRankOneDensityMatrix_iff_exists_ketbraMatrix.mp hρ₀
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ by simp [h0] at hψ
    have hstar_ne : star ψ ≠ 0 := fun h0 ↦
      hψ_ne (funext fun x ↦ by simpa using congrFun h0 x)
    refine ⟨hρ₀.isDensityMatrix, ?_⟩
    rw [h_eq, QuantumInformation.ketbraMatrix_def]
    exact Matrix.rank_vecMulVec_eq_one hψ_ne hstar_ne
  · rintro ⟨hρ₀, hrank⟩
    have _ : Nonempty N := hρ₀.nonempty
    have hcard_pos : 0 < Fintype.card N := Fintype.card_pos
    have hH : ρ₀.IsHermitian := hρ₀.isHermitian
    have h_tail : ∀ i : Fin (Fintype.card N), 1 ≤ (i : ℕ) → hH.eigenvalues₀ i = 0 :=
      (hρ₀.posSemidef.rank_le_iff_eigenvalues₀_eq_zero 1).mp hrank.le
    let i₀ : Fin (Fintype.card N) := ⟨0, hcard_pos⟩
    let e : Fin (Fintype.card N) ≃ N := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card N))
    let k₀ : N := e i₀
    have htr_sum : ∑ i : Fin (Fintype.card N), (hH.eigenvalues₀ i : ℂ) = 1 := by
      calc ∑ i : Fin (Fintype.card N), (hH.eigenvalues₀ i : ℂ)
        _ = ∑ i : Fin (Fintype.card N), (hH.eigenvalues (e i) : ℂ) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hH.eigenvalues_apply_equivOfCardEq i]
        _ = ∑ j : N, (hH.eigenvalues j : ℂ) := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        _ = ρ₀.trace := hH.trace_eq_sum_eigenvalues.symm
        _ = 1 := hρ₀.trace
    have heig0 : hH.eigenvalues₀ i₀ = 1 := by
      have hsum_single : ∑ i : Fin (Fintype.card N), (hH.eigenvalues₀ i : ℂ) =
          (hH.eigenvalues₀ i₀ : ℂ) := by
        refine Finset.sum_eq_single i₀ ?_ (fun h ↦ False.elim (h (Finset.mem_univ _)))
        intro i _ hi
        have hi1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hi (Fin.ext h0)
        rw [h_tail i hi1, Complex.ofReal_zero]
      exact Complex.ofReal_injective (by simpa using hsum_single.symm.trans htr_sum)
    have heig_val : ∀ j : N, hH.eigenvalues j = if j = k₀ then 1 else 0 := by
      intro j
      by_cases hj : j = k₀
      · subst hj; simp only [↓reduceIte, k₀]; rw [hH.eigenvalues_apply_equivOfCardEq i₀, heig0]
      · simp only [hj, ↓reduceIte]
        have h_ne_i₀ : e.symm j ≠ i₀ := fun h ↦ hj (by
          dsimp only [k₀]; rw [← h, Equiv.apply_symm_apply])
        have hi1 : 1 ≤ (e.symm j : ℕ) :=
          Nat.one_le_iff_ne_zero.mpr fun h0 ↦ h_ne_i₀ (Fin.ext h0)
        have h_eq : hH.eigenvalues j = hH.eigenvalues (e (e.symm j)) :=
          congrArg _ (Equiv.apply_symm_apply e j).symm
        rw [h_eq, hH.eigenvalues_apply_equivOfCardEq (e.symm j), h_tail (e.symm j) hi1]
    let U : Matrix N N ℂ := (hH.eigenvectorUnitary : Matrix N N ℂ)
    let ψ : N → ℂ := fun x ↦ U x k₀
    have h_spec : ρ₀ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    have h_ketbra : ρ₀ = QuantumInformation.ketbraMatrix ψ := by
      ext x y
      rw [h_spec, QuantumInformation.ketbraMatrix_apply]
      dsimp only [ψ]
      rw [Matrix.mul_apply, Finset.sum_eq_single k₀]
      · simp [Matrix.mul_diagonal, heig_val k₀, Matrix.conjTranspose_apply]
      · intro a _ ha; simp [Matrix.mul_diagonal, heig_val a, ha]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    refine isRankOneDensityMatrix_iff_exists_ketbraMatrix.mpr ⟨ψ, ?_, h_ketbra⟩
    have htr : ((∑ x : N, ‖ψ x‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [← QuantumInformation.trace_ketbraMatrix ψ, ← h_ketbra, hρ₀.trace, Complex.ofReal_one]
    simpa [Complex.normSq_eq_norm_sq] using Complex.ofReal_injective htr

/-- The antiferromagnetic pure state $\ket{\mathrm{AF}_i}\bra{\mathrm{AF}_i}$ is a rank-$1$
density matrix for every $n$ and $i$. -/
theorem isRankOneDensityMatrix_afDensityMatrix (n idx : ℕ) :
    IsRankOneDensityMatrix (afDensityMatrix n idx) := by
  rw [afDensityMatrix_def]
  exact isRankOneDensityMatrix_ketbraMatrix (sum_normSq_afState n idx)

/-- For $n > 0$, the generalized GHZ state $\ket{\mathrm{GHZ}}\bra{\mathrm{GHZ}}$ is a rank-$1$
density matrix. -/
theorem isRankOneDensityMatrix_ghzDensityMatrix {n : ℕ} (hn : 0 < n) :
    IsRankOneDensityMatrix (ghzDensityMatrix n) := by
  rw [ghzDensityMatrix_def]
  exact isRankOneDensityMatrix_ketbraMatrix (sum_normSq_ghzState hn)

/-- For $n > 0$ and $\hbar \neq 0$, the generalized $W$ state $\ket{W}\bra{W}$ is a rank-$1$
density matrix. -/
theorem isRankOneDensityMatrix_wDensityMatrix {n : ℕ} (hn : 0 < n) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    IsRankOneDensityMatrix (wDensityMatrix n hbar) := by
  rw [wDensityMatrix_def]
  exact isRankOneDensityMatrix_ketbraMatrix (sum_normSq_wState hn hhbar)

/-- For any rank-$1$ density matrix $\rho$ and any matrix $H$, the double commutator
$[\rho, [\rho, H]]$ expands as $\rho H + H \rho - 2\,\mathrm{Tr}(H\rho)\rho$. -/
theorem IsRankOneDensityMatrix.lie_lie_eq {ρ : Matrix N N ℂ}
    (hρ : IsRankOneDensityMatrix ρ) (H : Matrix N N ℂ) :
    ⁅ρ, ⁅ρ, H⁆⁆ = ρ * H + H * ρ - ((2 : ℂ) * (H * ρ).trace) • ρ := by
  have h_idem : ρ * ρ = ρ := hρ.mul_self
  have h_sand : ρ * H * ρ = (H * ρ).trace • ρ := hρ.mul_right_mul_self H
  calc ⁅ρ, ⁅ρ, H⁆⁆
    _ = (ρ * ρ) * H - (ρ * H * ρ) - (ρ * H * ρ) + H * (ρ * ρ) := by
      simp only [lie_eq_mul_sub_mul, mul_sub, sub_mul, mul_assoc]; abel
    _ = ρ * H + H * ρ - ((2 : ℂ) * (H * ρ).trace) • ρ := by
      rw [h_idem, h_sand, two_mul, add_smul]; abel

/-- For any idempotent matrix $\rho$ ($\rho^2 = \rho$) and any matrix $H$, the triple commutator
satisfies $[\rho, [\rho, [\rho, H]]] = [\rho, H]$. -/
theorem lie_lie_lie_of_mul_self {ρ : Matrix N N ℂ}
    (hρ : ρ * ρ = ρ) (H : Matrix N N ℂ) :
    ⁅ρ, ⁅ρ, ⁅ρ, H⁆⁆⁆ = ⁅ρ, H⁆ := by
  have h1 : ρ * ρ * (ρ * H) = ρ * H := by rw [hρ, ← mul_assoc, hρ]
  have h2 : ρ * ρ * H * ρ = ρ * H * ρ := by rw [hρ]
  have h3 : ρ * H * (ρ * ρ) = ρ * H * ρ := by rw [hρ]
  have h4 : H * (ρ * ρ) * ρ = H * ρ := by rw [hρ, mul_assoc, hρ]
  calc ⁅ρ, ⁅ρ, ⁅ρ, H⁆⁆⁆
    _ = (ρ * ρ * (ρ * H)) - (ρ * ρ * H * ρ) - (ρ * ρ * H * ρ) + (ρ * H * (ρ * ρ)) -
        (ρ * ρ * H * ρ) + (ρ * H * (ρ * ρ)) + (ρ * H * (ρ * ρ)) - (H * (ρ * ρ) * ρ) := by
      simp only [lie_eq_mul_sub_mul, mul_sub, sub_mul, mul_assoc]; abel
    _ = ⁅ρ, H⁆ := by rw [h1, h2, h3, h4, lie_eq_mul_sub_mul]; abel

/-- For any idempotent matrix $\rho$ ($\rho^2 = \rho$), Hamiltonian $H$, non-zero Planck constant
$\hbar \neq 0$, and damping parameter $\kappa \in \mathbb{R}$, the explicit double-commutator rate
$$\dot{\rho} = \frac{\mathrm{i}}{\hbar(1 + \kappa^2)}[\rho, H] -
  \frac{\kappa}{\hbar(1 + \kappa^2)}\bigl[\rho, [\rho, H]\bigr]$$
satisfies the implicit q-LLG rate equation `IsQLLGRate H hbar κ ρ ρ_dot`. -/
theorem isQLLGRate_of_mul_self (H : Matrix N N ℂ) {hbar : ℝ} (hhbar : hbar ≠ 0) (κ : ℝ)
    {ρ : Matrix N N ℂ} (hρ : ρ * ρ = ρ) :
    IsQLLGRate H hbar κ ρ
      (((Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) • ⁅ρ, H⁆) -
        (((κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) • ⁅ρ, ⁅ρ, H⁆⁆)) := by
  rw [isQLLGRate_iff, lie_sub_right, lie_smul_right, lie_smul_right,
    lie_lie_lie_of_mul_self hρ H, smul_sub, smul_smul, smul_smul]
  have h_den : (hbar : ℂ) * (1 + (κ : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hhbar) (one_add_sq_ne_zero κ)
  have h_hbar : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have h_coeff1 :
      Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) =
        Complex.I / (hbar : ℂ) -
          (Complex.I * (κ : ℂ)) * ((κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) := by
    field_simp [h_den, h_hbar, one_add_sq_ne_zero κ]; ring
  have h_coeff2 :
      (κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) =
        -((Complex.I * (κ : ℂ)) * (Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)))) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))
      _ = -(((Complex.I * Complex.I) * (κ : ℂ)) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) := by
        rw [hI2]; ring
      _ = -((Complex.I * (κ : ℂ)) * (Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)))) := by ring
  have h1 :
      (Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) • ⁅ρ, H⁆ =
        (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ -
          ((Complex.I * (κ : ℂ)) * ((κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)))) •
            ⁅ρ, H⁆ := by
    rw [h_coeff1, sub_smul]
  have h2 :
      ((κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) • ⁅ρ, ⁅ρ, H⁆⁆ =
        -(((Complex.I * (κ : ℂ)) * (Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)))) •
          ⁅ρ, ⁅ρ, H⁆⁆) := by
    rw [h_coeff2, neg_smul]
  rw [h1, h2]; abel

end RankOneDensityMatrix

/-! ### Section 6: Repaired exact rank-1 solution of the q-LLG equation -/

section RepairedExactSolution

variable {N : Type*} [Fintype N]

/-- For any matrix $M \in M_N(\mathbb{C})$, the trace of $M M^*$ equals the sum of squared moduli
of the entries of $M$: $\mathrm{Tr}(M M^*) = \sum_{i, j} |M_{ij}|^2$. -/
theorem trace_mul_conjTranspose_eq_sum_normSq (M : Matrix N N ℂ) :
    (M * Mᴴ).trace = ((∑ i : N, ∑ j : N, Complex.normSq (M i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.mul_conj, Complex.ofReal_sum]

/-- If $M \neq 0$, then $\mathrm{Re}\,\mathrm{Tr}(M M^*) > 0$. -/
theorem re_trace_mul_conjTranspose_pos_of_ne_zero {M : Matrix N N ℂ} (hM : M ≠ 0) :
    0 < (M * Mᴴ).trace.re := by
  rw [trace_mul_conjTranspose_eq_sum_normSq, Complex.ofReal_re]
  obtain ⟨i₀, j₀, hj₀⟩ : ∃ i j : N, M i j ≠ 0 := by
    by_contra h_all; push Not at h_all; exact hM (Matrix.ext h_all)
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩

private noncomputable def traceCLM : Matrix N N ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous (Matrix.traceLinearMap N ℝ ℂ) (Fintype.card N) fun A ↦ by
    simp only [Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag_apply]
    calc ‖∑ i : N, A i i‖
      _ ≤ ∑ i : N, ‖A i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : N, ‖A‖ :=
        Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_frobenius_norm A i i
      _ = (Fintype.card N : ℝ) * ‖A‖ := by simp

private theorem hasDerivAt_trace {f : ℝ → Matrix N N ℂ} {f' : Matrix N N ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).trace) f'.trace t :=
  HasFDerivAt.comp_hasDerivAt t (traceCLM (N := N)).hasFDerivAt hf

variable [DecidableEq N]

/-- The unnormalized rank-$1$ evolved state matrix
$$W(t) = U(t)\,\rho_0\,U(t)^* =
  \exp\!\left(-\frac{\mathrm{i}}{\hbar}\tilde{H}t\right)\rho_0
  \exp\!\left(\frac{\mathrm{i}}{\hbar}\tilde{H}^* t\right).$$ -/
noncomputable def rankOneExactNumerator (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) : Matrix N N ℂ :=
  qllgPropagator H hbar κ t * ρ₀ * (qllgPropagator H hbar κ t)ᴴ

/-- Definitional expansion of `rankOneExactNumerator`. -/
theorem rankOneExactNumerator_def (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    rankOneExactNumerator H hbar κ ρ₀ t =
      qllgPropagator H hbar κ t * ρ₀ * (qllgPropagator H hbar κ t)ᴴ := by
  rfl

/-- The trace normalization factor
$$z(t) = \mathrm{Tr}\!\left(U(t)\,\rho_0\,U(t)^*\right)$$
in the denominator of the repaired rank-$1$ exact solution. -/
noncomputable def rankOneExactTrace (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) : ℂ :=
  (rankOneExactNumerator H hbar κ ρ₀ t).trace

/-- Definitional expansion of `rankOneExactTrace`. -/
theorem rankOneExactTrace_def (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    rankOneExactTrace H hbar κ ρ₀ t = (rankOneExactNumerator H hbar κ ρ₀ t).trace := by
  rfl

/-- The repaired exact rank-$1$ solution of the quantum Landau–Lifshitz–Gilbert equation
(Section 6, Equation `\label{rho_exact}` with the Hermitian adjoint $U(t)^*$ on the right):
$$\rho(t) = \frac{U(t)\,\rho_0\,U(t)^*}{\mathrm{Tr}\!\left(U(t)\,\rho_0\,U(t)^*\right)}.$$ -/
noncomputable def rankOneExactSolution (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) : Matrix N N ℂ :=
  (rankOneExactTrace H hbar κ ρ₀ t)⁻¹ • rankOneExactNumerator H hbar κ ρ₀ t

/-- Definitional expansion of `rankOneExactSolution`. -/
theorem rankOneExactSolution_def (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    rankOneExactSolution H hbar κ ρ₀ t =
      (rankOneExactTrace H hbar κ ρ₀ t)⁻¹ • rankOneExactNumerator H hbar κ ρ₀ t := by
  rfl

/-- The explicit closed-form time derivative of the repaired exact rank-$1$ solution:
$$\dot{\rho}(t) = \frac{\mathrm{i}}{\hbar(1 + \kappa^2)}[\rho(t), H] -
  \frac{\kappa}{\hbar(1 + \kappa^2)}\bigl[\rho(t), [\rho(t), H]\bigr].$$ -/
noncomputable def rankOneExactDeriv (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) : Matrix N N ℂ :=
  ((Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) •
    ⁅rankOneExactSolution H hbar κ ρ₀ t, H⁆) -
  (((κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) •
    ⁅rankOneExactSolution H hbar κ ρ₀ t,
      ⁅rankOneExactSolution H hbar κ ρ₀ t, H⁆⁆)

/-- Definitional expansion of `rankOneExactDeriv`. -/
theorem rankOneExactDeriv_def (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    rankOneExactDeriv H hbar κ ρ₀ t =
      ((Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) •
        ⁅rankOneExactSolution H hbar κ ρ₀ t, H⁆) -
      (((κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) •
        ⁅rankOneExactSolution H hbar κ ρ₀ t,
          ⁅rankOneExactSolution H hbar κ ρ₀ t, H⁆⁆) := by
  rfl

/-- At $t = 0$, the unnormalized rank-$1$ numerator equals $\rho_0$. -/
@[simp]
theorem rankOneExactNumerator_zero (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ₀ : Matrix N N ℂ) :
    rankOneExactNumerator H hbar κ ρ₀ 0 = ρ₀ := by
  simp [rankOneExactNumerator_def]

/-- At $t = 0$, the trace normalization factor equals $\mathrm{Tr}(\rho_0)$. -/
@[simp]
theorem rankOneExactTrace_zero (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ₀ : Matrix N N ℂ) :
    rankOneExactTrace H hbar κ ρ₀ 0 = ρ₀.trace := by
  simp [rankOneExactTrace_def]

/-- Whenever $\mathrm{Tr}(\rho_0) = 1$, the repaired exact solution satisfies the initial condition
$\rho(0) = \rho_0$. -/
theorem rankOneExactSolution_zero (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀_tr : ρ₀.trace = 1) :
    rankOneExactSolution H hbar κ ρ₀ 0 = ρ₀ := by
  simp [rankOneExactSolution_def, hρ₀_tr]

/-- If $\rho_0$ is Hermitian, then `rankOneExactNumerator H hbar κ ρ₀ t` is Hermitian for all
$t \in \mathbb{R}$. -/
theorem isHermitian_rankOneExactNumerator (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀.IsHermitian) (t : ℝ) :
    (rankOneExactNumerator H hbar κ ρ₀ t).IsHermitian := by
  rw [rankOneExactNumerator_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ₀.eq, mul_assoc]

/-- For a rank-$1$ density matrix $\rho_0$, the unnormalized numerator factors as a Gram product
$W(t) = (U(t)\rho_0)(U(t)\rho_0)^*$. -/
theorem rankOneExactNumerator_eq_mul_conjTranspose (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    rankOneExactNumerator H hbar κ ρ₀ t =
      (qllgPropagator H hbar κ t * ρ₀) * (qllgPropagator H hbar κ t * ρ₀)ᴴ := by
  calc rankOneExactNumerator H hbar κ ρ₀ t
    _ = qllgPropagator H hbar κ t * (ρ₀ * ρ₀ᴴ) * (qllgPropagator H hbar κ t)ᴴ := by
      rw [rankOneExactNumerator_def, hρ₀.isHermitian.eq, hρ₀.mul_self]
    _ = (qllgPropagator H hbar κ t * ρ₀) * (qllgPropagator H hbar κ t * ρ₀)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]

/-- The product $U(t)\rho_0$ is never zero when $\rho_0 \neq 0$, because $U(t)$ is invertible
with inverse $U(-t)$. -/
theorem qllgPropagator_mul_ne_zero (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : ρ₀ ≠ 0) (t : ℝ) :
    qllgPropagator H hbar κ t * ρ₀ ≠ 0 := by
  intro h_zero
  have h_inv : qllgPropagator H hbar κ (-t) * (qllgPropagator H hbar κ t * ρ₀) = ρ₀ := by
    rw [← mul_assoc, qllgPropagator_neg_mul_self, one_mul]
  rw [h_zero, mul_zero] at h_inv; exact hρ₀ h_inv.symm

/-- For any rank-$1$ initial density matrix $\rho_0$, the trace denominator
$z(t) = \mathrm{Tr}(U(t)\rho_0 U(t)^*)$ has zero imaginary part for all $t \in \mathbb{R}$. -/
theorem im_rankOneExactTrace_eq_zero (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    (rankOneExactTrace H hbar κ ρ₀ t).im = 0 := by
  rw [rankOneExactTrace_def, rankOneExactNumerator_eq_mul_conjTranspose H hbar κ hρ₀ t,
    trace_mul_conjTranspose_eq_sum_normSq, Complex.ofReal_im]

/-- For any rank-$1$ initial density matrix $\rho_0$, the trace denominator
$z(t) = \mathrm{Tr}(U(t)\rho_0 U(t)^*)$ is fixed by complex conjugation. -/
theorem star_rankOneExactTrace (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    star (rankOneExactTrace H hbar κ ρ₀ t) = rankOneExactTrace H hbar κ ρ₀ t :=
  Complex.conj_eq_iff_im.mpr (im_rankOneExactTrace_eq_zero H hbar κ hρ₀ t)

/-- For any rank-$1$ initial density matrix $\rho_0$, the trace denominator
$z(t) = \mathrm{Tr}(U(t)\rho_0 U(t)^*)$ has strictly positive real part at every time
$t \in \mathbb{R}$. -/
theorem re_rankOneExactTrace_pos (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    0 < (rankOneExactTrace H hbar κ ρ₀ t).re := by
  rw [rankOneExactTrace_def, rankOneExactNumerator_eq_mul_conjTranspose H hbar κ hρ₀ t]
  exact re_trace_mul_conjTranspose_pos_of_ne_zero
    (qllgPropagator_mul_ne_zero H hbar κ hρ₀.ne_zero t)

/-- For any rank-$1$ initial density matrix $\rho_0$, the trace denominator
$z(t) = \mathrm{Tr}(U(t)\rho_0 U(t)^*)$ is non-zero at every time $t \in \mathbb{R}$. -/
theorem rankOneExactTrace_ne_zero (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    rankOneExactTrace H hbar κ ρ₀ t ≠ 0 := by
  intro h_zero
  have h_pos := re_rankOneExactTrace_pos H hbar κ hρ₀ t
  rw [h_zero, Complex.zero_re] at h_pos; exact lt_irrefl 0 h_pos

/-- Rank-$1$ sandwich identity for the unnormalized numerator $W(t) = U(t)\rho_0 U(t)^*$:
for every matrix $A \in M_N(\mathbb{C})$, $W(t) A W(t) = \mathrm{Tr}(A W(t)) W(t)$. -/
theorem rankOneExactNumerator_mul_right_mul_self (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) (A : Matrix N N ℂ) :
    rankOneExactNumerator H hbar κ ρ₀ t * A * rankOneExactNumerator H hbar κ ρ₀ t =
      (A * rankOneExactNumerator H hbar κ ρ₀ t).trace •
        rankOneExactNumerator H hbar κ ρ₀ t := by
  let U := qllgPropagator H hbar κ t
  have h_assoc :
      (U * ρ₀ * Uᴴ) * A * (U * ρ₀ * Uᴴ) = U * (ρ₀ * (Uᴴ * A * U) * ρ₀) * Uᴴ := by
    simp only [mul_assoc]
  have h_tr : ((Uᴴ * A * U) * ρ₀).trace = (A * (U * ρ₀ * Uᴴ)).trace := by
    calc ((Uᴴ * A * U) * ρ₀).trace
      _ = (Uᴴ * (A * U * ρ₀)).trace := by simp only [mul_assoc]
      _ = ((A * U * ρ₀) * Uᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (A * (U * ρ₀ * Uᴴ)).trace := by simp only [mul_assoc]
  rw [rankOneExactNumerator_def, h_assoc, hρ₀.mul_right_mul_self (Uᴴ * A * U), h_tr,
    mul_smul_comm, smul_mul_assoc]

/-- Quasi-idempotency of the unnormalized numerator $W(t) = U(t)\rho_0 U(t)^*$:
$W(t)^2 = \mathrm{Tr}(W(t)) W(t)$. -/
theorem rankOneExactNumerator_mul_self (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    rankOneExactNumerator H hbar κ ρ₀ t * rankOneExactNumerator H hbar κ ρ₀ t =
      rankOneExactTrace H hbar κ ρ₀ t • rankOneExactNumerator H hbar κ ρ₀ t := by
  simpa only [mul_one, one_mul, rankOneExactTrace_def] using
    rankOneExactNumerator_mul_right_mul_self H hbar κ hρ₀ t 1

/-- At every time $t \in \mathbb{R}$, the repaired exact solution
$\rho(t) = \mathrm{Tr}(U(t)\rho_0 U(t)^*)^{-1} U(t)\rho_0 U(t)^*$ is a rank-$1$ pure density
matrix (`IsRankOneDensityMatrix`). -/
theorem isRankOneDensityMatrix_rankOneExactSolution (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    IsRankOneDensityMatrix (rankOneExactSolution H hbar κ ρ₀ t) := by
  let z := rankOneExactTrace H hbar κ ρ₀ t
  let W := rankOneExactNumerator H hbar κ ρ₀ t
  have hz_ne : z ≠ 0 := rankOneExactTrace_ne_zero H hbar κ hρ₀ t
  have hz_star : star z = z := star_rankOneExactTrace H hbar κ hρ₀ t
  have hW_herm : W.IsHermitian := isHermitian_rankOneExactNumerator H hbar κ hρ₀.isHermitian t
  refine ⟨?_, ?_, ?_⟩
  · rw [rankOneExactSolution_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      star_inv₀, hz_star, hW_herm.eq]
  · rw [rankOneExactSolution_def, Matrix.trace_smul, ← rankOneExactTrace_def,
      smul_eq_mul, inv_mul_cancel₀ hz_ne]
  · intro A
    calc (z⁻¹ • W) * A * (z⁻¹ • W)
      _ = (z⁻¹ * z⁻¹) • (W * A * W) := by simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (z⁻¹ * (A * W).trace) • (z⁻¹ • W) := by
        rw [rankOneExactNumerator_mul_right_mul_self H hbar κ hρ₀ t A, smul_smul, smul_smul]
        congr 1; ring
      _ = (A * (z⁻¹ • W)).trace • (z⁻¹ • W) := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- At every time $t \in \mathbb{R}$, the repaired exact solution $\rho(t)$ is idempotent:
$\rho(t)^2 = \rho(t)$. -/
theorem rankOneExactSolution_mul_self (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    rankOneExactSolution H hbar κ ρ₀ t * rankOneExactSolution H hbar κ ρ₀ t =
      rankOneExactSolution H hbar κ ρ₀ t :=
  (isRankOneDensityMatrix_rankOneExactSolution H hbar κ hρ₀ t).mul_self

/-- At every time $t \in \mathbb{R}$, the repaired exact solution $\rho(t)$ is Hermitian. -/
theorem isHermitian_rankOneExactSolution (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    (rankOneExactSolution H hbar κ ρ₀ t).IsHermitian :=
  (isRankOneDensityMatrix_rankOneExactSolution H hbar κ hρ₀ t).isHermitian

/-- At every time $t \in \mathbb{R}$, the repaired exact solution $\rho(t)$ is positive
semidefinite. -/
theorem posSemidef_rankOneExactSolution (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    (rankOneExactSolution H hbar κ ρ₀ t).PosSemidef :=
  (isRankOneDensityMatrix_rankOneExactSolution H hbar κ hρ₀ t).posSemidef

/-- At every time $t \in \mathbb{R}$, the repaired exact solution $\rho(t)$ has unit trace
$\mathrm{Tr}(\rho(t)) = 1$. -/
theorem trace_rankOneExactSolution (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    (rankOneExactSolution H hbar κ ρ₀ t).trace = 1 :=
  (isRankOneDensityMatrix_rankOneExactSolution H hbar κ hρ₀ t).trace_eq_one

/-- At every time $t \in \mathbb{R}$, the repaired exact solution $\rho(t)$ is a canonical
`Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_rankOneExactSolution (H : Matrix N N ℂ) (hbar κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    (rankOneExactSolution H hbar κ ρ₀ t).IsDensityMatrix :=
  (isRankOneDensityMatrix_rankOneExactSolution H hbar κ hρ₀ t).isDensityMatrix

/-! ### Section 6: Time derivative of the repaired exact rank-1 solution -/

/-- Time derivative of the unnormalized numerator $W(t) = U(t)\rho_0 U(t)^*$:
when $H$ is Hermitian,
$$\dot{W}(t) = \frac{\mathrm{i}}{\hbar(1 + \kappa^2)}[W(t), H] -
  \frac{\kappa}{\hbar(1 + \kappa^2)}\bigl(W(t) H + H W(t)\bigr).$$ -/
theorem hasDerivAt_rankOneExactNumerator {H : Matrix N N ℂ} (hH : H.IsHermitian)
    (hbar κ : ℝ) (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    HasDerivAt (rankOneExactNumerator H hbar κ ρ₀)
      (((Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) •
        ⁅rankOneExactNumerator H hbar κ ρ₀ t, H⁆) -
      (((κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) •
        (rankOneExactNumerator H hbar κ ρ₀ t * H +
          H * rankOneExactNumerator H hbar κ ρ₀ t))) t := by
  have hU_left := (hasDerivAt_qllgPropagator' H hbar κ t).mul (hasDerivAt_const t ρ₀)
  have h_prod := hU_left.mul (hasDerivAt_conjTranspose_qllgPropagator H hbar κ t)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h_c1 :
      (Complex.I / (hbar : ℂ)) * ((1 + Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) =
        Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) -
          (κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) := by
    rw [div_mul_div_comm]
    calc (Complex.I * (1 + Complex.I * (κ : ℂ))) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))
      _ = (Complex.I + (Complex.I * Complex.I) * (κ : ℂ)) /
            ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) := by ring
      _ = Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) -
            (κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) := by rw [hI2]; ring
  have h_c2 :
      (-Complex.I / (hbar : ℂ)) * ((1 - Complex.I * (κ : ℂ)) / (1 + (κ : ℂ) ^ 2)) =
        -(Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) -
          (κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) := by
    rw [div_mul_div_comm]
    calc (-Complex.I * (1 - Complex.I * (κ : ℂ))) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))
      _ = (-Complex.I + (Complex.I * Complex.I) * (κ : ℂ)) /
            ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) := by ring
      _ = -(Complex.I / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) -
            (κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2)) := by rw [hI2]; ring
  refine h_prod.congr_deriv ?_
  rw [conjTranspose_dampedHamiltonian hH, dampedHamiltonian_def]
  simp only [rankOneExactNumerator_def, Pi.mul_apply, mul_zero, add_zero, smul_smul,
    smul_mul_assoc, mul_smul_comm, mul_assoc, lie_eq_mul_sub_mul]
  rw [h_c1, h_c2, smul_sub, smul_add, sub_smul, sub_smul, neg_smul]; abel

/-- Time derivative of the trace normalization factor $z(t) = \mathrm{Tr}(W(t))$:
when $H$ is Hermitian,
$$\dot{z}(t) = -\frac{2\kappa}{\hbar(1 + \kappa^2)}\mathrm{Tr}(H W(t)).$$ -/
theorem hasDerivAt_rankOneExactTrace {H : Matrix N N ℂ} (hH : H.IsHermitian)
    (hbar κ : ℝ) (ρ₀ : Matrix N N ℂ) (t : ℝ) :
    HasDerivAt (rankOneExactTrace H hbar κ ρ₀)
      (-(((2 : ℂ) * (κ : ℂ)) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) *
        (H * rankOneExactNumerator H hbar κ ρ₀ t).trace) t := by
  refine (hasDerivAt_trace (hasDerivAt_rankOneExactNumerator hH hbar κ ρ₀ t)).congr_deriv ?_
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_lie,
    Matrix.trace_add, Matrix.trace_mul_comm (rankOneExactNumerator H hbar κ ρ₀ t) H,
    smul_zero, zero_sub, smul_eq_mul]
  ring

/-- **Time derivative of the repaired exact rank-1 solution**: for any Hermitian Hamiltonian $H$
and rank-$1$ initial density matrix $\rho_0$, the repaired exact solution
`rankOneExactSolution H hbar κ ρ₀` is differentiable at every time $t \in \mathbb{R}$ with
derivative `rankOneExactDeriv H hbar κ ρ₀ t`:
$$\frac{\mathrm{d}}{\mathrm{d}t}\rho(t) =
  \frac{\mathrm{i}}{\hbar(1 + \kappa^2)}[\rho(t), H] -
  \frac{\kappa}{\hbar(1 + \kappa^2)}\bigl[\rho(t), [\rho(t), H]\bigr].$$ -/
theorem hasDerivAt_rankOneExactSolution {H : Matrix N N ℂ} (hH : H.IsHermitian)
    (hbar κ : ℝ) {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    HasDerivAt (rankOneExactSolution H hbar κ ρ₀)
      (rankOneExactDeriv H hbar κ ρ₀ t) t := by
  let z := rankOneExactTrace H hbar κ ρ₀ t
  let W := rankOneExactNumerator H hbar κ ρ₀ t
  let ρ := rankOneExactSolution H hbar κ ρ₀ t
  have hz_ne : z ≠ 0 := rankOneExactTrace_ne_zero H hbar κ hρ₀ t
  have h_inv_z := (hasDerivAt_rankOneExactTrace hH hbar κ ρ₀ t).inv hz_ne
  have h_smul := h_inv_z.smul (hasDerivAt_rankOneExactNumerator hH hbar κ ρ₀ t)
  have hρ_rank1 : IsRankOneDensityMatrix ρ :=
    isRankOneDensityMatrix_rankOneExactSolution H hbar κ hρ₀ t
  have hρ_def : ρ = z⁻¹ • W := rfl
  have h_comm1 : z⁻¹ • ⁅W, H⁆ = ⁅ρ, H⁆ := by
    simp only [hρ_def, lie_eq_mul_sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm]
  have h_tr_W : (H * W).trace = z * (H * ρ).trace := by
    have h_mul : H * ρ = z⁻¹ • (H * W) := by simp [hρ_def]
    rw [h_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
  have h_z2_coeff :
      -(-(((2 : ℂ) * (κ : ℂ)) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) * (H * W).trace) / z ^ 2 =
        (((κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) * ((2 : ℂ) * (H * ρ).trace)) * z⁻¹ := by
    rw [h_tr_W]; field_simp [hz_ne]
  have h_W_add : z⁻¹ • (W * H + H * W) = ρ * H + H * ρ := by
    simp only [hρ_def, smul_add, smul_mul_assoc, mul_smul_comm]
  have h_z2_smul :
      (-(-(((2 : ℂ) * (κ : ℂ)) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) * (H * W).trace) / z ^ 2) • W =
      ((κ : ℂ) / ((hbar : ℂ) * (1 + (κ : ℂ) ^ 2))) • (((2 : ℂ) * (H * ρ).trace) • ρ) := by
    rw [h_z2_coeff, hρ_def, smul_smul, smul_smul, mul_assoc]
  have hz_fold : rankOneExactTrace H hbar κ ρ₀ t = z := rfl
  have hW_fold : rankOneExactNumerator H hbar κ ρ₀ t = W := rfl
  have hρ_fold : rankOneExactSolution H hbar κ ρ₀ t = ρ := rfl
  refine h_smul.congr_deriv ?_
  simp only [Pi.inv_apply, hz_fold, hW_fold]
  rw [rankOneExactDeriv_def, hρ_fold, hρ_rank1.lie_lie_eq H, smul_sub, smul_comm z⁻¹, h_comm1,
    smul_comm z⁻¹, h_W_add, h_z2_smul, smul_sub]; abel

/-- **Instantaneous q-LLG rate satisfaction**: for any Hermitian Hamiltonian $H$, non-zero Planck
constant $\hbar \neq 0$, damping parameter $\kappa \in \mathbb{R}$, rank-$1$ initial density matrix
$\rho_0$, and time $t \in \mathbb{R}$, the repaired exact solution $\rho(t)$ and its derivative
$\dot{\rho}(t)$ satisfy the implicit q-LLG rate equation `IsQLLGRate`. -/
theorem isQLLGRate_rankOneExactSolution {H : Matrix N N ℂ}
    {hbar : ℝ} (hhbar : hbar ≠ 0) (κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    IsQLLGRate H hbar κ (rankOneExactSolution H hbar κ ρ₀ t) (rankOneExactDeriv H hbar κ ρ₀ t) :=
  isQLLGRate_of_mul_self H hhbar κ (rankOneExactSolution_mul_self H hbar κ hρ₀ t)

/-- **Main Exact Rank-1 Solution Theorem** (Section 6, Equation `\label{rho_exact}` with repaired
Hermitian adjoint right factor): for any Hermitian Hamiltonian $H$, non-zero Planck constant
$\hbar \neq 0$, damping parameter $\kappa \in \mathbb{R}$, and rank-$1$ pure initial density matrix
$\rho_0$, the curve `rankOneExactSolution H hbar κ ρ₀` with time derivative
`rankOneExactDeriv H hbar κ ρ₀` is a continuous-time q-LLG trajectory on $\mathbb{R}$. -/
theorem isQLLGTrajectory_rankOneExactSolution {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar : ℝ} (hhbar : hbar ≠ 0) (κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) :
    IsQLLGTrajectory H hbar κ (rankOneExactSolution H hbar κ ρ₀) (rankOneExactDeriv H hbar κ ρ₀) :=
  isQLLGTrajectory_iff.mpr fun t ↦
    ⟨hasDerivAt_rankOneExactSolution hH hbar κ hρ₀ t,
      isQLLGRate_rankOneExactSolution hhbar κ hρ₀ t⟩

/-- For any non-zero Planck constant $\hbar \neq 0$, damping parameter $\kappa \in \mathbb{R}$,
and rank-$1$ initial density matrix $\rho_0$, the explicit double-commutator derivative
`rankOneExactDeriv H hbar κ ρ₀ t` coincides with the canonical spectral standard-form q-LLG vector
field `qllgVectorField H hbar κ (rankOneExactSolution H hbar κ ρ₀ t)`. -/
theorem rankOneExactDeriv_eq_qllgVectorField (H : Matrix N N ℂ)
    {hbar : ℝ} (hhbar : hbar ≠ 0) (κ : ℝ)
    {ρ₀ : Matrix N N ℂ} (hρ₀ : IsRankOneDensityMatrix ρ₀) (t : ℝ) :
    rankOneExactDeriv H hbar κ ρ₀ t =
      qllgVectorField H hbar κ (rankOneExactSolution H hbar κ ρ₀ t) :=
  (isQLLGRate_iff_eq_qllgVectorField (isHermitian_rankOneExactSolution H hbar κ hρ₀ t)).mp
    (isQLLGRate_rankOneExactSolution hhbar κ hρ₀ t)

/-! ### Section 6: Specializations to spin benchmark states and Hamiltonians -/

/-- For any Hermitian $n$-spin Hamiltonian $H$, $\hbar \neq 0$, $\kappa \in \mathbb{R}$, and
antiferromagnetic initial state $\rho_0 = \ket{\mathrm{AF}_i}\bra{\mathrm{AF}_i}$,
`rankOneExactSolution` is an exact q-LLG trajectory. -/
theorem isQLLGTrajectory_rankOneExactSolution_afDensityMatrix {n : ℕ} (idx : ℕ)
    {H : Matrix (SpinConfig n) (SpinConfig n) ℂ} (hH : H.IsHermitian)
    {hbar : ℝ} (hhbar : hbar ≠ 0) (κ : ℝ) :
    IsQLLGTrajectory H hbar κ
      (rankOneExactSolution H hbar κ (afDensityMatrix n idx))
      (rankOneExactDeriv H hbar κ (afDensityMatrix n idx)) :=
  isQLLGTrajectory_rankOneExactSolution hH hhbar κ (isRankOneDensityMatrix_afDensityMatrix n idx)

/-- For $n > 0$, any Hermitian $n$-spin Hamiltonian $H$, $\hbar \neq 0$, $\kappa \in \mathbb{R}$,
and generalized GHZ initial state $\rho_0 = \ket{\mathrm{GHZ}}\bra{\mathrm{GHZ}}$,
`rankOneExactSolution` is an exact q-LLG trajectory. -/
theorem isQLLGTrajectory_rankOneExactSolution_ghzDensityMatrix {n : ℕ} (hn : 0 < n)
    {H : Matrix (SpinConfig n) (SpinConfig n) ℂ} (hH : H.IsHermitian)
    {hbar : ℝ} (hhbar : hbar ≠ 0) (κ : ℝ) :
    IsQLLGTrajectory H hbar κ
      (rankOneExactSolution H hbar κ (ghzDensityMatrix n))
      (rankOneExactDeriv H hbar κ (ghzDensityMatrix n)) :=
  isQLLGTrajectory_rankOneExactSolution hH hhbar κ (isRankOneDensityMatrix_ghzDensityMatrix hn)

/-- For $n > 0$, any Hermitian $n$-spin Hamiltonian $H$, $\hbar \neq 0$, $\kappa \in \mathbb{R}$,
and generalized $W$ initial state $\rho_0 = \ket{W}\bra{W}$, `rankOneExactSolution` is an exact
q-LLG trajectory. -/
theorem isQLLGTrajectory_rankOneExactSolution_wDensityMatrix {n : ℕ} (hn : 0 < n)
    {H : Matrix (SpinConfig n) (SpinConfig n) ℂ} (hH : H.IsHermitian)
    {hbar : ℝ} (hhbar : hbar ≠ 0) (κ : ℝ) :
    IsQLLGTrajectory H hbar κ
      (rankOneExactSolution H hbar κ (wDensityMatrix n hbar))
      (rankOneExactDeriv H hbar κ (wDensityMatrix n hbar)) :=
  isQLLGTrajectory_rankOneExactSolution hH hhbar κ (isRankOneDensityMatrix_wDensityMatrix hn hhbar)

/-- On the Section 6 two-spin benchmark system with Hamiltonian
`twoSpinBenchmarkHamiltonian hbar J dMag mu bMag` and initial state
$\rho_0 = \ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1} = \ket{01}\bra{01}$, the repaired formula
`rankOneExactSolution` is an exact continuous-time q-LLG trajectory for all real parameters with
$\hbar \neq 0$. -/
theorem isQLLGTrajectory_rankOneExactSolution_twoSpinBenchmark
    {hbar : ℝ} (hhbar : hbar ≠ 0) (κ J dMag mu bMag : ℝ) :
    let H := twoSpinBenchmarkHamiltonian hbar J dMag mu bMag
    let ρ₀ := afDensityMatrix 2 1
    IsQLLGTrajectory H hbar κ (rankOneExactSolution H hbar κ ρ₀) (rankOneExactDeriv H hbar κ ρ₀) :=
  isQLLGTrajectory_rankOneExactSolution_afDensityMatrix 1
    (isHermitian_twoSpinBenchmarkHamiltonian hbar J dMag mu bMag) hhbar κ

/-- Joint non-vacuity witness on the Section 6 two-spin benchmark system ($n = 2$,
$\hbar = 0.658$, $\kappa = 0.5$, $J = 1$, $|D| = 0.4$, $|B| = 1$, $\mu_B = 5.8 \times 10^{-2}$,
$g = 2$, $\rho_0 = \ket{\mathrm{AF}_1}\bra{\mathrm{AF}_1}$): all standing hypotheses of both
`not_isQLLGTrajectory_printedExactSolution` and `isQLLGTrajectory_rankOneExactSolution` are
jointly inhabited, `rankOneExactSolution` solves `IsQLLGTrajectory`, and
`printedExactSolution` fails to be a q-LLG trajectory for every derivative curve. -/
theorem exists_nonvacuous_rankOne_qllg_setting :
    ∃ (H ρ₀ : Matrix (SpinConfig 2) (SpinConfig 2) ℂ) (hbar κ : ℝ),
      H.IsHermitian ∧ IsRankOneDensityMatrix ρ₀ ∧
      hbar ≠ 0 ∧ κ ≠ 0 ∧ ⁅ρ₀, H⁆ ≠ 0 ∧
      IsQLLGTrajectory H hbar κ
        (rankOneExactSolution H hbar κ ρ₀) (rankOneExactDeriv H hbar κ ρ₀) ∧
      ∀ ρ_dot : ℝ → Matrix (SpinConfig 2) (SpinConfig 2) ℂ,
        ¬IsQLLGTrajectory H hbar κ (printedExactSolution H hbar κ ρ₀) ρ_dot := by
  let hbar : ℝ := 658 / 1000
  let κ : ℝ := 1 / 2
  let mu : ℝ := gyromagneticConst (58 / 1000) 2 hbar
  let H := twoSpinBenchmarkHamiltonian hbar 1 (4 / 10) mu 1
  let ρ₀ := afDensityMatrix 2 1
  refine ⟨H, ρ₀, hbar, κ,
    isHermitian_twoSpinBenchmarkHamiltonian _ _ _ _ _,
    isRankOneDensityMatrix_afDensityMatrix 2 1,
    by norm_num, by norm_num,
    commutator_afDensityMatrix_twoSpinBenchmarkHamiltonian_ne_zero (by norm_num) 1 (4 / 10)
      (by dsimp [mu, hbar]; norm_num [gyromagneticConst_apply]) (by norm_num),
    isQLLGTrajectory_rankOneExactSolution_twoSpinBenchmark (by norm_num) κ 1 (4 / 10) mu 1,
    fun ρ_dot ↦ not_isQLLGTrajectory_twoSpinBenchmark_printedExactSolution ρ_dot⟩

end RepairedExactSolution

end Papers.arxiv_2506_19594

