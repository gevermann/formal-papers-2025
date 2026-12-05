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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Quantum Landau–Lifshitz–Gilbert Equation and Conservation Laws

This module formalizes Section 2 of Vahid Azimi-Mousolou and Davoud Mirzaei,
*"Numerical solution of quantum Landau-Lifshitz-Gilbert equation"* (`arXiv:2506.19594v1`).

Using the canonical `Matrix.IsDensityMatrix` predicate from
`PaperLib.InformationTheory.QuantumEntropy.Gibbs` and Mathlib's ring Lie bracket
`⁅A, B⁆ = A * B - B * A`, we define the implicit quantum Landau–Lifshitz–Gilbert (q-LLG) rate
equation
$$\dot{\rho} = \frac{\mathrm{i}}{\hbar}[\rho, H] + \mathrm{i}\kappa[\rho, \dot{\rho}],$$
and trajectories $\rho : \mathbb{R} \to M_N(\mathbb{C})$. We prove that along every smooth
trajectory under a Hermitian Hamiltonian $H$:
1. Hermiticity $\rho(t)^* = \rho(t)$ is preserved for all $t \in \mathbb{R}$ from an initial
   Hermitian state $\rho(0)$ via a continuous Gronwall and clopenness argument;
2. The traces of all matrix powers $\mathrm{Tr}(\rho(t)^m)$ are constant in time;
3. The characteristic polynomial and sorted real eigenvalues $\lambda_k(\rho(t))$ are constant
   in time (`Eq. (2.2)`);
4. Positive semidefiniteness and the full density-matrix property `Matrix.IsDensityMatrix` are
   preserved for all $t \in \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2506_19594.IsQLLGRate`: the instantaneous implicit q-LLG rate equation.
* `Papers.arxiv_2506_19594.IsQLLGTrajectory`: differentiable curve satisfying `IsQLLGRate`.
* `Papers.arxiv_2506_19594.isHermitian_of_isQLLGTrajectory`: preservation of Hermiticity.
* `Papers.arxiv_2506_19594.IsQLLGTrajectory.hasDerivAt_trace_pow` and
  `Papers.arxiv_2506_19594.IsQLLGTrajectory.trace_pow_eq`: trace-power conservation.
* `Papers.arxiv_2506_19594.charpoly_eq_of_isQLLGTrajectory`,
  `Papers.arxiv_2506_19594.eigenvalues₀_eq_of_isQLLGTrajectory`, and
  `Papers.arxiv_2506_19594.hasDerivAt_eigenvalues₀_of_isQLLGTrajectory`: spectrum conservation.
* `Papers.arxiv_2506_19594.posSemidef_of_isQLLGTrajectory` and
  `Papers.arxiv_2506_19594.isDensityMatrix_of_isQLLGTrajectory`: positivity and state invariance.

## Source correspondence

* Section 2, Eq. `\label{eq:q-LLG}` (`main_doc.tex:135-137`): `IsQLLGRate`, `IsQLLGTrajectory`.
* Section 2, Eq. `\label{eq:spectrum_conservation}` (`main_doc.tex:152-155`):
  `eigenvalues₀_eq_of_isQLLGTrajectory`, `hasDerivAt_eigenvalues₀_of_isQLLGTrajectory`,
  `trace_pow_of_isospectral`, `trace_pow_eq_of_isospectral`,
  `hasDerivAt_trace_pow_of_isospectral`.
* Section 2, Eq. `\label{eq:trace_conservation}` (`main_doc.tex:157-159`):
  `IsQLLGRate.trace_pow_mul_eq_zero`, `IsQLLGTrajectory.hasDerivAt_trace_pow`,
  `IsQLLGTrajectory.trace_pow_eq`.
-/

public section

namespace Papers.arxiv_2506_19594

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Density-Matrix Witnesses and Commutator Identities -/

section DensityAndCommutator

/-- The zero matrix is never a density matrix. -/
theorem not_isDensityMatrix_zero_matrix {N : Type*} [Fintype N] :
    ¬ (0 : Matrix N N ℂ).IsDensityMatrix := by
  intro h
  have htr := h.trace
  simp at htr

/-- Concrete $2 \times 2$ pure state witness showing `Matrix.IsDensityMatrix` is non-vacuous
on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isDensityMatrix_single_zero_fin_two :
    (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)).IsDensityMatrix := by
  let d : Fin 2 → ℂ := fun i ↦ if i = 0 then (1 : ℂ) else 0
  have h_diag : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) = Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d, Matrix.single]
  rw [Matrix.isDensityMatrix_iff, h_diag]
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [d]
  · simp [d]

variable {N : Type*} [Fintype N]

private theorem lie_eq_mul_sub_mul (A B : Matrix N N ℂ) :
    ⁅A, B⁆ = A * B - B * A :=
  rfl

private theorem lie_add_right (A B C : Matrix N N ℂ) :
    ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by
  simp only [lie_eq_mul_sub_mul, mul_add, add_mul]
  abel

private theorem lie_sub_right (A B C : Matrix N N ℂ) :
    ⁅A, B - C⁆ = ⁅A, B⁆ - ⁅A, C⁆ := by
  simp only [lie_eq_mul_sub_mul, mul_sub, sub_mul]
  abel

private theorem add_lie_left (A B C : Matrix N N ℂ) :
    ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by
  simp only [lie_eq_mul_sub_mul, add_mul, mul_add]
  abel

private theorem sub_lie_left (A B C : Matrix N N ℂ) :
    ⁅A - B, C⁆ = ⁅A, C⁆ - ⁅B, C⁆ := by
  simp only [lie_eq_mul_sub_mul, sub_mul, mul_sub]
  abel

private theorem lie_smul_right {R : Type*} [Semiring R] [Module R ℂ]
    [SMulCommClass R ℂ ℂ] [IsScalarTower R ℂ ℂ] (c : R) (A B : Matrix N N ℂ) :
    ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [lie_eq_mul_sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private theorem smul_lie_left {R : Type*} [Semiring R] [Module R ℂ]
    [SMulCommClass R ℂ ℂ] [IsScalarTower R ℂ ℂ] (c : R) (A B : Matrix N N ℂ) :
    ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp only [lie_eq_mul_sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private theorem neg_lie_mat (A B : Matrix N N ℂ) :
    -⁅A, B⁆ = ⁅B, A⁆ := by
  simp only [lie_eq_mul_sub_mul, neg_sub]

private theorem conjTranspose_lie (A B : Matrix N N ℂ) :
    ⁅A, B⁆ᴴ = ⁅Bᴴ, Aᴴ⁆ := by
  simp [lie_eq_mul_sub_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]

/-- If $A$ and $B$ are Hermitian, then $[A, B]^* = -[A, B]$. -/
theorem conjTranspose_lie_of_isHermitian {A B : Matrix N N ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ⁅A, B⁆ᴴ = -⁅A, B⁆ := by
  rw [conjTranspose_lie, hA.eq, hB.eq, lie_eq_mul_sub_mul, lie_eq_mul_sub_mul, neg_sub]

/-- If $A$ and $B$ are Hermitian, then $\mathrm{i}[A, B]$ is Hermitian. -/
theorem isHermitian_I_smul_lie {A B : Matrix N N ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I • ⁅A, B⁆).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    conjTranspose_lie_of_isHermitian hA hB, smul_neg, neg_smul, neg_neg]

/-- If $A$ and $B$ are Hermitian and $\hbar \in \mathbb{R}$, then
$\frac{\mathrm{i}}{\hbar}[A, B]$ is Hermitian. -/
theorem isHermitian_I_div_ofReal_smul_lie {A B : Matrix N N ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hbar : ℝ) :
    ((Complex.I / (hbar : ℂ)) • ⁅A, B⁆).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_div₀, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, conjTranspose_lie_of_isHermitian hA hB,
    neg_div, smul_neg, neg_smul, neg_neg]

private theorem trace_lie (A B : Matrix N N ℂ) :
    ⁅A, B⁆.trace = 0 := by
  rw [lie_eq_mul_sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- For all $A, B \in M_N(\mathbb{C})$ and $k \in \mathbb{N}$, $\mathrm{Tr}(A^k [A, B]) = 0$. -/
theorem trace_pow_mul_lie_eq_zero [DecidableEq N] (A B : Matrix N N ℂ) (k : ℕ) :
    (A ^ k * ⁅A, B⁆).trace = 0 := by
  have h_expand : A ^ k * ⁅A, B⁆ = (A ^ k * A) * B - (A ^ k * B) * A := by
    simp only [lie_eq_mul_sub_mul, mul_sub, mul_assoc]
  rw [h_expand, Matrix.trace_sub, Matrix.trace_mul_comm (A ^ k * B) A, ← mul_assoc,
    ← pow_succ', ← pow_succ, sub_self]

end DensityAndCommutator

/-! ### Instantaneous q-LLG Rate Equation and Trajectories -/

section QLLGRateAndTrajectory

variable {N : Type*} [Fintype N]

/-- The instantaneous quantum Landau–Lifshitz–Gilbert (q-LLG) rate equation
$$\dot{\rho} = \frac{\mathrm{i}}{\hbar}[\rho, H] + \mathrm{i}\kappa[\rho, \dot{\rho}]$$
relating a state matrix $\rho$ and its rate of change $\dot{\rho}$ under Hamiltonian $H$,
reduced Planck constant $\hbar$, and dimensionless damping rate $\kappa$. -/
def IsQLLGRate (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ ρ_dot : Matrix N N ℂ) : Prop :=
  ρ_dot = (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ + (Complex.I * (κ : ℂ)) • ⁅ρ, ρ_dot⁆

/-- Definitional expansion of `IsQLLGRate`. -/
theorem isQLLGRate_def (H : Matrix N N ℂ) (hbar κ : ℝ) (ρ ρ_dot : Matrix N N ℂ) :
    IsQLLGRate H hbar κ ρ ρ_dot =
      (ρ_dot = (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ +
        (Complex.I * (κ : ℂ)) • ⁅ρ, ρ_dot⁆) := by
  rfl

/-- Characterization of `IsQLLGRate`. -/
@[simp, grind =]
theorem isQLLGRate_iff {H : Matrix N N ℂ} {hbar κ : ℝ} {ρ ρ_dot : Matrix N N ℂ} :
    IsQLLGRate H hbar κ ρ ρ_dot ↔
      ρ_dot = (Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ +
        (Complex.I * (κ : ℂ)) • ⁅ρ, ρ_dot⁆ := by
  rfl

/-- Any rate $\dot{\rho}$ satisfying the q-LLG rate equation equals a single commutator
$\dot{\rho} = [\rho, \frac{\mathrm{i}}{\hbar} H + \mathrm{i}\kappa \dot{\rho}]$. -/
theorem IsQLLGRate.eq_lie {H : Matrix N N ℂ} {hbar κ : ℝ} {ρ ρ_dot : Matrix N N ℂ}
    (h : IsQLLGRate H hbar κ ρ ρ_dot) :
    ρ_dot = ⁅ρ, (Complex.I / (hbar : ℂ)) • H + (Complex.I * (κ : ℂ)) • ρ_dot⁆ := by
  rw [lie_add_right, lie_smul_right, lie_smul_right]
  exact h

/-- Any rate $\dot{\rho}$ satisfying the q-LLG rate equation has trace zero. -/
theorem IsQLLGRate.trace_eq_zero {H : Matrix N N ℂ} {hbar κ : ℝ} {ρ ρ_dot : Matrix N N ℂ}
    (h : IsQLLGRate H hbar κ ρ ρ_dot) :
    ρ_dot.trace = 0 := by
  rw [h.eq_lie, trace_lie]

/-- Any rate $\dot{\rho}$ satisfying the q-LLG rate equation obeys
$\mathrm{Tr}(\rho \dot{\rho}) = 0$. -/
theorem IsQLLGRate.trace_mul_eq_zero {H : Matrix N N ℂ} {hbar κ : ℝ} {ρ ρ_dot : Matrix N N ℂ}
    (h : IsQLLGRate H hbar κ ρ ρ_dot) :
    (ρ * ρ_dot).trace = 0 := by
  let B := (Complex.I / (hbar : ℂ)) • H + (Complex.I * (κ : ℂ)) • ρ_dot
  have h_comm : ρ * ⁅ρ, B⁆ = (ρ * ρ) * B - (ρ * B) * ρ := by
    simp only [lie_eq_mul_sub_mul, mul_sub, mul_assoc]
  rw [h.eq_lie, h_comm, Matrix.trace_sub, Matrix.trace_mul_comm (ρ * B) ρ, ← mul_assoc, sub_self]

/-- Any rate $\dot{\rho}$ satisfying the q-LLG rate equation obeys
$\mathrm{Tr}(\rho^k \dot{\rho}) = 0$ for every $k \in \mathbb{N}$. -/
theorem IsQLLGRate.trace_pow_mul_eq_zero [DecidableEq N] {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : Matrix N N ℂ} (h : IsQLLGRate H hbar κ ρ ρ_dot) (k : ℕ) :
    (ρ ^ k * ρ_dot).trace = 0 := by
  rw [h.eq_lie, trace_pow_mul_lie_eq_zero]

/-- If $\dot{\rho}$ satisfies `IsQLLGRate`, then the trace of the power-rule sum
$\sum_{j=0}^{m-1} \rho^j \dot{\rho} \rho^{m-1-j}$ vanishes for all $m \in \mathbb{N}$. -/
theorem IsQLLGRate.trace_sum_pow_mul_eq_zero [DecidableEq N] {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : Matrix N N ℂ} (h : IsQLLGRate H hbar κ ρ ρ_dot) (m : ℕ) :
    (∑ j ∈ Finset.range m, ρ ^ j * ρ_dot * ρ ^ (m - 1 - j)).trace = 0 := by
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← pow_add, h.trace_pow_mul_eq_zero]

/-- A curve $\rho : \mathbb{R} \to M_N(\mathbb{C})$ with derivative $\dot{\rho}$ is a q-LLG
trajectory if $\rho$ has derivative $\dot{\rho}(t)$ and satisfies `IsQLLGRate` at every
$t \in \mathbb{R}$. -/
def IsQLLGTrajectory (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ ρ_dot : ℝ → Matrix N N ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt ρ (ρ_dot t) t ∧ IsQLLGRate H hbar κ (ρ t) (ρ_dot t)

/-- Definitional expansion of `IsQLLGTrajectory`. -/
theorem isQLLGTrajectory_def (H : Matrix N N ℂ) (hbar κ : ℝ)
    (ρ ρ_dot : ℝ → Matrix N N ℂ) :
    IsQLLGTrajectory H hbar κ ρ ρ_dot =
      (∀ t : ℝ, HasDerivAt ρ (ρ_dot t) t ∧ IsQLLGRate H hbar κ (ρ t) (ρ_dot t)) := by
  rfl

/-- Characterization of `IsQLLGTrajectory`. -/
@[simp, grind =]
theorem isQLLGTrajectory_iff {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : ℝ → Matrix N N ℂ} :
    IsQLLGTrajectory H hbar κ ρ ρ_dot ↔
      ∀ t : ℝ, HasDerivAt ρ (ρ_dot t) t ∧ IsQLLGRate H hbar κ (ρ t) (ρ_dot t) := by
  rfl

/-- At each time $t$, a q-LLG trajectory $\rho$ has derivative $\dot{\rho}(t)$. -/
theorem IsQLLGTrajectory.hasDerivAt {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot) (t : ℝ) :
    HasDerivAt ρ (ρ_dot t) t :=
  (h t).1

/-- At each time $t$, a q-LLG trajectory satisfies `IsQLLGRate`. -/
theorem IsQLLGTrajectory.isQLLGRate {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot) (t : ℝ) :
    IsQLLGRate H hbar κ (ρ t) (ρ_dot t) :=
  (h t).2

end QLLGRateAndTrajectory

/-! ### Continuous-Time Hermiticity, Trace-Power, and Spectral Conservation -/

section HermiticityPreservation

private theorem isHermitian_half_add_conjTranspose {N : Type*} (M : Matrix N N ℂ) :
    ((2⁻¹ : ℝ) • (M + Mᴴ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

private theorem half_smul_add_self {N : Type*} (M : Matrix N N ℂ) :
    (2⁻¹ : ℝ) • M + (2⁻¹ : ℝ) • M = M := by
  rw [← add_smul]
  norm_num

variable {N : Type*} [Fintype N]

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

private noncomputable def conjTransposeCLM : Matrix N N ℂ →L[ℝ] Matrix N N ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ Aᴴ
      map_add' := fun A B ↦ Matrix.conjTranspose_add A B
      map_smul' := fun r A ↦ by
        rw [RingHom.id_apply, Matrix.conjTranspose_smul, star_trivial] }
    1
    fun A ↦ by
      rw [one_mul]
      exact (Matrix.frobenius_norm_conjTranspose A).le

private theorem isQLLGRate_conjTranspose {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : Matrix N N ℂ} (h : IsQLLGRate H hbar κ ρ ρ_dot) :
    IsQLLGRate H hbar κ ρᴴ ρ_dotᴴ := by
  rw [isQLLGRate_iff] at h ⊢
  have h_step := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    conjTranspose_lie, conjTranspose_lie, hH.eq] at h_step
  have hs1 : star (Complex.I / (hbar : ℂ)) = -(Complex.I / (hbar : ℂ)) := by
    rw [star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_div]
  have hs2 : star (Complex.I * (κ : ℂ)) = -(Complex.I * (κ : ℂ)) := by
    rw [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hs1, hs2, neg_smul, neg_smul, ← smul_neg, ← smul_neg, neg_lie_mat, neg_lie_mat] at h_step
  exact h_step

private theorem re_inner_I_mul_ofReal_smul_lie_eq_zero {B : Matrix N N ℂ}
    (hB : B.IsHermitian) (κ : ℝ) (X : Matrix N N ℂ) :
    (⟪X, (Complex.I * (κ : ℂ)) • ⁅B, X⁆⟫_ℂ).re = 0 := by
  have h1 : (Xᴴ * (B * X))ᴴ = Xᴴ * (B * X) := by
    calc (Xᴴ * (B * X))ᴴ = (B * X)ᴴ * (Xᴴ)ᴴ := Matrix.conjTranspose_mul Xᴴ (B * X)
      _ = (Xᴴ * Bᴴ) * X := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Xᴴ * (B * X) := by rw [hB.eq, Matrix.mul_assoc]
  have h2 : ((Xᴴ * (X * B))ᴴ).trace = (Xᴴ * (X * B)).trace := by
    calc ((Xᴴ * (X * B))ᴴ).trace = ((X * B)ᴴ * (Xᴴ)ᴴ).trace := by
          rw [Matrix.conjTranspose_mul]
      _ = ((Bᴴ * Xᴴ) * X).trace := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = (B * (Xᴴ * X)).trace := by rw [hB.eq, Matrix.mul_assoc]
      _ = ((Xᴴ * X) * B).trace := Matrix.trace_mul_comm B (Xᴴ * X)
      _ = (Xᴴ * (X * B)).trace := by rw [Matrix.mul_assoc]
  have htr_real : star (Xᴴ * ⁅B, X⁆).trace = (Xᴴ * ⁅B, X⁆).trace := by
    rw [← Matrix.trace_conjTranspose, lie_eq_mul_sub_mul, Matrix.mul_sub,
      Matrix.conjTranspose_sub, Matrix.trace_sub, Matrix.trace_sub, h1, h2]
  have him : (Xᴴ * ⁅B, X⁆).trace.im = 0 := Complex.conj_eq_iff_im.mp htr_real
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  simp [him]

private theorem norm_le_of_re_inner_decomp {X P Q : Matrix N N ℂ}
    (hX : X = P + Q) (hP : (⟪X, P⟫_ℂ).re = 0) :
    ‖X‖ ≤ ‖Q‖ := by
  have hsq : ‖X‖ ^ 2 = (⟪X, Q⟫_ℂ).re := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    nth_rw 2 [hX]
    simp only [RCLike.re_to_complex, inner_add_right, Complex.add_re, hP, zero_add]
  have hle : ‖X‖ ^ 2 ≤ ‖X‖ * ‖Q‖ := by
    calc ‖X‖ ^ 2 = (⟪X, Q⟫_ℂ).re := hsq
      _ ≤ |(⟪X, Q⟫_ℂ).re| := le_abs_self _
      _ ≤ ‖⟪X, Q⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖X‖ * ‖Q‖ := norm_inner_le_norm X Q
  rcases eq_or_lt_of_le (norm_nonneg X) with h0 | hpos
  · rw [← h0]; exact norm_nonneg Q
  · nlinarith

private theorem frobenius_norm_lie_le (A B : Matrix N N ℂ) :
    ‖⁅A, B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [lie_eq_mul_sub_mul]
  calc ‖A * B - B * A‖
    _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
      add_le_add (Matrix.frobenius_norm_mul A B) (Matrix.frobenius_norm_mul B A)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

private theorem qllg_skew_hermitian_bounds {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : Matrix N N ℂ} (h : IsQLLGRate H hbar κ ρ ρ_dot)
    (hk : |κ| * ‖ρ - ρᴴ‖ ≤ 1 / 2) :
    ‖ρ_dot - ρ_dotᴴ‖ ≤
      (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
        8 * |κ| * (‖Complex.I / (hbar : ℂ)‖ * ‖H‖) * ‖ρ‖) * ‖ρ - ρᴴ‖ := by
  let Δ := ρ - ρᴴ
  let Δ_dot := ρ_dot - ρ_dotᴴ
  let A := (2⁻¹ : ℝ) • (ρ + ρᴴ)
  let A_dot := (2⁻¹ : ℝ) • (ρ_dot + ρ_dotᴴ)
  have hA_herm : A.IsHermitian := isHermitian_half_add_conjTranspose ρ
  have hρ_split : ρ = A + (2⁻¹ : ℝ) • Δ := by
    simp only [A, Δ, smul_add, smul_sub]
    rw [add_add_sub_cancel, half_smul_add_self]
  have hρ_conj_split : ρᴴ = A - (2⁻¹ : ℝ) • Δ := by
    simp only [A, Δ, smul_add, smul_sub]
    rw [add_sub_sub_cancel, half_smul_add_self]
  have hρ_dot_split : ρ_dot = A_dot + (2⁻¹ : ℝ) • Δ_dot := by
    simp only [A_dot, Δ_dot, smul_add, smul_sub]
    rw [add_add_sub_cancel, half_smul_add_self]
  have hρ_dot_conj_split : ρ_dotᴴ = A_dot - (2⁻¹ : ℝ) • Δ_dot := by
    simp only [A_dot, Δ_dot, smul_add, smul_sub]
    rw [add_sub_sub_cancel, half_smul_add_self]
  have h_rate_conj := isQLLGRate_conjTranspose hH h
  rw [isQLLGRate_iff] at h h_rate_conj
  have h_rho_dot_decomp :
      ρ_dot = (Complex.I * (κ : ℂ)) • ⁅A, ρ_dot⁆ +
        ((Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ +
          (2⁻¹ : ℝ) • ((Complex.I * (κ : ℂ)) • ⁅Δ, ρ_dot⁆)) := by
    have h1 : ⁅ρ, ρ_dot⁆ = ⁅A, ρ_dot⁆ + (2⁻¹ : ℝ) • ⁅Δ, ρ_dot⁆ := by
      rw [hρ_split, add_lie_left, smul_lie_left (2⁻¹ : ℝ) Δ ρ_dot]
    nth_rw 1 [h]
    rw [h1, smul_add, smul_comm (Complex.I * (κ : ℂ)) (2⁻¹ : ℝ) ⁅Δ, ρ_dot⁆]
    abel
  have hnorm_dot :
      ‖ρ_dot‖ ≤ 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ * ‖ρ‖ +
        |κ| * ‖Δ‖ * ‖ρ_dot‖ := by
    refine (norm_le_of_re_inner_decomp h_rho_dot_decomp
      (re_inner_I_mul_ofReal_smul_lie_eq_zero hA_herm κ ρ_dot)).trans ?_
    calc ‖(Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ +
          (2⁻¹ : ℝ) • ((Complex.I * (κ : ℂ)) • ⁅Δ, ρ_dot⁆)‖
      _ ≤ ‖(Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆‖ +
          ‖(2⁻¹ : ℝ) • ((Complex.I * (κ : ℂ)) • ⁅Δ, ρ_dot⁆)‖ := norm_add_le _ _
      _ ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖ρ‖ * ‖H‖) +
          (2⁻¹ : ℝ) * (|κ| * (2 * ‖Δ‖ * ‖ρ_dot‖)) := by
        refine add_le_add ?_ ?_
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (frobenius_norm_lie_le ρ H) (norm_nonneg _)
        · rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul]
          have hκ_norm : ‖Complex.I * (κ : ℂ)‖ = |κ| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [hκ_norm]
          gcongr
          exact frobenius_norm_lie_le Δ ρ_dot
      _ = 2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ * ‖ρ‖ + |κ| * ‖Δ‖ * ‖ρ_dot‖ := by ring
  have hnorm_dot_le : ‖ρ_dot‖ ≤ 4 * (‖Complex.I / (hbar : ℂ)‖ * ‖H‖) * ‖ρ‖ := by
    have h_half : |κ| * ‖Δ‖ * ‖ρ_dot‖ ≤ (1 / 2 : ℝ) * ‖ρ_dot‖ :=
      mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    linarith
  have hnorm_Adot : ‖A_dot‖ ≤ ‖ρ_dot‖ := by
    calc ‖A_dot‖ = (2⁻¹ : ℝ) * ‖ρ_dot + ρ_dotᴴ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (2⁻¹ : ℝ) * (‖ρ_dot‖ + ‖ρ_dotᴴ‖) := by gcongr; exact norm_add_le _ _
      _ = ‖ρ_dot‖ := by rw [Matrix.frobenius_norm_conjTranspose]; ring
  have h_bracket_diff :
      ⁅ρ, ρ_dot⁆ - ⁅ρᴴ, ρ_dotᴴ⁆ = ⁅A, Δ_dot⁆ + ⁅Δ, A_dot⁆ := by
    calc ⁅ρ, ρ_dot⁆ - ⁅ρᴴ, ρ_dotᴴ⁆
      _ = ⁅A + (2⁻¹ : ℝ) • Δ, A_dot + (2⁻¹ : ℝ) • Δ_dot⁆ -
            ⁅A - (2⁻¹ : ℝ) • Δ, A_dot - (2⁻¹ : ℝ) • Δ_dot⁆ := by
          rw [← hρ_split, ← hρ_dot_split, ← hρ_conj_split, ← hρ_dot_conj_split]
      _ = (⁅A, A_dot⁆ + (2⁻¹ : ℝ) • ⁅Δ, A_dot⁆ +
            (2⁻¹ : ℝ) • (⁅A, Δ_dot⁆ + (2⁻¹ : ℝ) • ⁅Δ, Δ_dot⁆)) -
          (⁅A, A_dot⁆ - (2⁻¹ : ℝ) • ⁅Δ, A_dot⁆ -
            (2⁻¹ : ℝ) • (⁅A, Δ_dot⁆ - (2⁻¹ : ℝ) • ⁅Δ, Δ_dot⁆)) := by
          simp only [add_lie_left, lie_add_right, sub_lie_left, lie_sub_right,
            smul_lie_left, lie_smul_right]
      _ = ((2⁻¹ : ℝ) • ⁅A, Δ_dot⁆ + (2⁻¹ : ℝ) • ⁅A, Δ_dot⁆) +
            ((2⁻¹ : ℝ) • ⁅Δ, A_dot⁆ + (2⁻¹ : ℝ) • ⁅Δ, A_dot⁆) := by
          simp only [smul_add, smul_sub]
          abel
      _ = ⁅A, Δ_dot⁆ + ⁅Δ, A_dot⁆ := by rw [half_smul_add_self, half_smul_add_self]
  have h_delta_decomp :
      Δ_dot = (Complex.I * (κ : ℂ)) • ⁅A, Δ_dot⁆ +
        ((Complex.I / (hbar : ℂ)) • ⁅Δ, H⁆ +
          (Complex.I * (κ : ℂ)) • ⁅Δ, A_dot⁆) := by
    calc Δ_dot = ρ_dot - ρ_dotᴴ := rfl
      _ = ((Complex.I / (hbar : ℂ)) • ⁅ρ, H⁆ + (Complex.I * (κ : ℂ)) • ⁅ρ, ρ_dot⁆) -
            ((Complex.I / (hbar : ℂ)) • ⁅ρᴴ, H⁆ +
              (Complex.I * (κ : ℂ)) • ⁅ρᴴ, ρ_dotᴴ⁆) := by
          rw [← h, ← h_rate_conj]
      _ = (Complex.I / (hbar : ℂ)) • (⁅ρ, H⁆ - ⁅ρᴴ, H⁆) +
            (Complex.I * (κ : ℂ)) • (⁅ρ, ρ_dot⁆ - ⁅ρᴴ, ρ_dotᴴ⁆) := by
          rw [add_sub_add_comm, smul_sub, smul_sub]
      _ = (Complex.I / (hbar : ℂ)) • ⁅Δ, H⁆ +
            (Complex.I * (κ : ℂ)) • (⁅A, Δ_dot⁆ + ⁅Δ, A_dot⁆) := by
          rw [← sub_lie_left, h_bracket_diff]
      _ = (Complex.I * (κ : ℂ)) • ⁅A, Δ_dot⁆ +
            ((Complex.I / (hbar : ℂ)) • ⁅Δ, H⁆ +
              (Complex.I * (κ : ℂ)) • ⁅Δ, A_dot⁆) := by
          rw [smul_add]; abel
  refine (norm_le_of_re_inner_decomp h_delta_decomp
    (re_inner_I_mul_ofReal_smul_lie_eq_zero hA_herm κ Δ_dot)).trans ?_
  calc ‖(Complex.I / (hbar : ℂ)) • ⁅Δ, H⁆ + (Complex.I * (κ : ℂ)) • ⁅Δ, A_dot⁆‖
    _ ≤ ‖(Complex.I / (hbar : ℂ)) • ⁅Δ, H⁆‖ + ‖(Complex.I * (κ : ℂ)) • ⁅Δ, A_dot⁆‖ :=
      norm_add_le _ _
    _ ≤ ‖Complex.I / (hbar : ℂ)‖ * (2 * ‖Δ‖ * ‖H‖) + |κ| * (2 * ‖Δ‖ * ‖A_dot‖) := by
      refine add_le_add ?_ ?_
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (frobenius_norm_lie_le Δ H) (norm_nonneg _)
      · rw [norm_smul]
        have hκ_norm : ‖Complex.I * (κ : ℂ)‖ = |κ| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [hκ_norm]
        exact mul_le_mul_of_nonneg_left (frobenius_norm_lie_le Δ A_dot) (abs_nonneg _)
    _ ≤ (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ + 2 * |κ| * ‖ρ_dot‖) * ‖Δ‖ := by
      have h_adot : 2 * |κ| * ‖A_dot‖ * ‖Δ‖ ≤ 2 * |κ| * ‖ρ_dot‖ * ‖Δ‖ := by gcongr
      nlinarith
    _ ≤ (2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
          8 * |κ| * (‖Complex.I / (hbar : ℂ)‖ * ‖H‖) * ‖ρ‖) * ‖Δ‖ := by
      have h_mul : 2 * |κ| * ‖ρ_dot‖ * ‖Δ‖ ≤
          2 * |κ| * (4 * (‖Complex.I / (hbar : ℂ)‖ * ‖H‖) * ‖ρ‖) * ‖Δ‖ := by gcongr
      nlinarith

/-- Continuous-time Hermiticity preservation: along any q-LLG trajectory $\rho(t)$ under a
Hermitian Hamiltonian $H$, if $\rho(0)$ is Hermitian then $\rho(t)$ is Hermitian for every
$t \in \mathbb{R}$. -/
theorem isHermitian_of_isQLLGTrajectory {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot)
    (hρ₀ : (ρ 0).IsHermitian) (t : ℝ) :
    (ρ t).IsHermitian := by
  let Δ : ℝ → Matrix N N ℂ := fun s ↦ ρ s - (ρ s)ᴴ
  let Δ_dot : ℝ → Matrix N N ℂ := fun s ↦ ρ_dot s - (ρ_dot s)ᴴ
  have hΔ_deriv : ∀ s : ℝ, HasDerivAt Δ (Δ_dot s) s := fun s ↦
    (h.hasDerivAt s).sub
      (HasFDerivAt.comp_hasDerivAt s (conjTransposeCLM (N := N)).hasFDerivAt (h.hasDerivAt s))
  have hρ_cont : Continuous ρ := continuous_iff_continuousAt.mpr fun s ↦
    (h.hasDerivAt s).continuousAt
  have hΔ_cont : Continuous Δ := continuous_iff_continuousAt.mpr fun s ↦
    (hΔ_deriv s).continuousAt
  let S : Set ℝ := {s : ℝ | Δ s = 0}
  have hS_closed : IsClosed S := isClosed_singleton.preimage hΔ_cont
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    have ht₀_zero : Δ t₀ = 0 := ht₀
    have h_κ_cont : Continuous (fun s ↦ |κ| * ‖Δ s‖) :=
      continuous_const.mul hΔ_cont.norm
    have h_κ_at : ContinuousAt (fun s ↦ |κ| * ‖Δ s‖) t₀ := h_κ_cont.continuousAt
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ :=
      Metric.continuousAt_iff.mp h_κ_at (1 / 2) (by norm_num)
    have h_norm_at : ContinuousAt (fun s ↦ ‖ρ s‖) t₀ := hρ_cont.norm.continuousAt
    obtain ⟨δ₂, hδ₂, hδ₂_bound⟩ :=
      Metric.continuousAt_iff.mp h_norm_at 1 zero_lt_one
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    have h_ball_prop : ∀ u : ℝ, dist u t₀ < δ →
        |κ| * ‖Δ u‖ ≤ 1 / 2 ∧ ‖ρ u‖ ≤ ‖ρ t₀‖ + 1 := by
      intro u hu
      have hu1 : dist (|κ| * ‖Δ u‖) (|κ| * ‖Δ t₀‖) < 1 / 2 :=
        hδ₁_bound (hu.trans_le (min_le_left _ _))
      have hu2 : dist ‖ρ u‖ ‖ρ t₀‖ < 1 :=
        hδ₂_bound (hu.trans_le (min_le_right _ _))
      rw [ht₀_zero, norm_zero, mul_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (abs_nonneg κ) (norm_nonneg _))] at hu1
      rw [Real.dist_eq] at hu2
      exact ⟨hu1.le, (sub_le_iff_le_add'.mp (le_of_abs_le hu2.le))⟩
    let cH : ℝ := ‖Complex.I / (hbar : ℂ)‖ * ‖H‖
    let K : ℝ := 2 * cH + 8 * |κ| * cH * (‖ρ t₀‖ + 1)
    have h_deriv_bound : ∀ u : ℝ, dist u t₀ < δ → ‖Δ_dot u‖ ≤ K * ‖Δ u‖ := by
      intro u hu
      obtain ⟨hk_u, hρ_u⟩ := h_ball_prop u hu
      have h_raw := qllg_skew_hermitian_bounds hH (h.isQLLGRate u) hk_u
      have h_coef :
          2 * ‖Complex.I / (hbar : ℂ)‖ * ‖H‖ +
            8 * |κ| * (‖Complex.I / (hbar : ℂ)‖ * ‖H‖) * ‖ρ u‖ ≤ K := by
        dsimp [K, cH]
        rw [mul_assoc (2 : ℝ)]
        gcongr
      exact h_raw.trans (mul_le_mul_of_nonneg_right h_coef (norm_nonneg _))
    rcases le_or_gt t₀ s with hts | hst
    · have hIcc : ∀ u ∈ Set.Icc t₀ s, dist u t₀ < δ := by
        intro u hu
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have hst_dist : s - t₀ < δ := by
          simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] using hs
        linarith [hu.2]
      exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (f := Δ) (f' := Δ_dot) (K := K) (a := t₀) (b := s)
        (hΔ_cont.continuousOn)
        (fun u hu ↦ (hΔ_deriv u).hasDerivWithinAt)
        ht₀_zero
        (fun u hu ↦ h_deriv_bound u (hIcc u (Set.Ico_subset_Icc_self hu)))
        s ⟨hts, le_rfl⟩
    · let g : ℝ → ℝ := fun x ↦ t₀ - x
      let f : ℝ → Matrix N N ℂ := Δ ∘ g
      let f' : ℝ → Matrix N N ℂ := fun u ↦ (-1 : ℝ) • Δ_dot (g u)
      have hf_cont : Continuous f := hΔ_cont.comp (continuous_const.sub continuous_id)
      have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := by
        intro u
        have h_sub : HasDerivAt g (-1) u := by
          refine ((hasDerivAt_const u t₀).sub (hasDerivAt_id u)).congr_deriv ?_
          norm_num
        exact (hΔ_deriv (g u)).scomp u h_sub
      have hIcc : ∀ u ∈ Set.Icc 0 (t₀ - s), dist (g u) t₀ < δ := by
        intro u hu
        dsimp [g]
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hu.1]
        have hst_dist : t₀ - s < δ := by
          simpa [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hst)] using hs
        linarith [hu.2]
      have hf_eq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (f := f) (f' := f') (K := K) (a := 0) (b := t₀ - s)
        hf_cont.continuousOn
        (fun u _ ↦ (hf_deriv u).hasDerivWithinAt)
        (by simp [f, g, ht₀_zero])
        (fun u hu ↦ by
          dsimp [f, f']
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
          exact h_deriv_bound (g u) (hIcc u (Set.Ico_subset_Icc_self hu)))
        (t₀ - s) ⟨(sub_pos.mpr hst).le, le_rfl⟩
      change Δ s = 0
      simpa [f, g] using hf_eq
  have hS_nonempty : S.Nonempty := ⟨0, by
    change ρ 0 - (ρ 0)ᴴ = 0
    rw [hρ₀.eq, sub_self]⟩
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_nonempty
  have ht_mem : t ∈ S := hS_univ.symm ▸ Set.mem_univ t
  exact (sub_eq_zero.mp ht_mem).symm

private theorem hasDerivAt_matrix_pow [DecidableEq N]
    {ρ : ℝ → Matrix N N ℂ} {ρ_dot : Matrix N N ℂ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ_dot t) (m : ℕ) :
    HasDerivAt (fun s ↦ (ρ s) ^ m)
      (∑ j ∈ Finset.range m, ρ t ^ j * ρ_dot * ρ t ^ (m - 1 - j)) t := by
  induction m with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const t (1 : Matrix N N ℂ)
  | succ m ih =>
    have h_mul : HasDerivAt (fun s ↦ (ρ s) ^ m * ρ s)
        ((∑ j ∈ Finset.range m, ρ t ^ j * ρ_dot * ρ t ^ (m - 1 - j)) * ρ t +
          ρ t ^ m * ρ_dot) t :=
      ih.mul hρ
    have h_sum_eq :
        (∑ j ∈ Finset.range m, ρ t ^ j * ρ_dot * ρ t ^ (m - 1 - j)) * ρ t +
          ρ t ^ m * ρ_dot =
        ∑ j ∈ Finset.range (m + 1), ρ t ^ j * ρ_dot * ρ t ^ (m - j) := by
      rw [Finset.sum_range_succ, Finset.sum_mul, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h_sub : m - j = m - 1 - j + 1 := by omega
      rw [h_sub, pow_succ, ← mul_assoc]
    simp only [pow_succ, Nat.add_sub_cancel, ← h_sum_eq]
    exact h_mul

/-- Preservation of positive semidefiniteness: along any q-LLG trajectory under a Hermitian
Hamiltonian $H$ starting from a positive semidefinite state $\rho(0)$, $\rho(t)$ is positive
semidefinite for all $t \in \mathbb{R}$. -/
theorem posSemidef_of_isQLLGTrajectory {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot)
    (hρ₀ : (ρ 0).PosSemidef) (t : ℝ) :
    (ρ t).PosSemidef := by
  classical
  have hρt := isHermitian_of_isQLLGTrajectory hH h hρ₀.isHermitian t
  have hcp : (ρ t).charpoly = (ρ 0).charpoly := by
    refine (Matrix.charpoly_eq_iff_trace_pow_eq (rfl : Fintype.card N = Fintype.card N)).mpr
      fun j _ ↦ ?_
    let f : ℝ → ℂ := fun s ↦ ((ρ s) ^ j).trace
    have hf_deriv : ∀ s, HasDerivAt f 0 s := fun s ↦ by
      have h_tr := hasDerivAt_trace (hasDerivAt_matrix_pow (h.hasDerivAt s) j)
      rwa [(h.isQLLGRate s).trace_sum_pow_mul_eq_zero j] at h_tr
    exact is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0
  have heig : hρt.eigenvalues = hρ₀.isHermitian.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hρt hρ₀.isHermitian).mpr hcp
  rw [hρt.posSemidef_iff_eigenvalues_nonneg, heig]
  exact hρ₀.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hρ₀

/-- Preservation of the density-matrix property: along any q-LLG trajectory under a Hermitian
Hamiltonian $H$ starting from a density matrix $\rho(0)$, $\rho(t)$ is a density matrix for all
$t \in \mathbb{R}$. -/
theorem isDensityMatrix_of_isQLLGTrajectory {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot)
    (hρ₀ : (ρ 0).IsDensityMatrix) (t : ℝ) :
    (ρ t).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_of_isQLLGTrajectory hH h hρ₀.posSemidef t, ?_⟩
  let f : ℝ → ℂ := fun s ↦ (ρ s).trace
  have hf_deriv : ∀ s, HasDerivAt f 0 s := fun s ↦ by
    have h_tr := hasDerivAt_trace (h.hasDerivAt s)
    rwa [(h.isQLLGRate s).trace_eq_zero] at h_tr
  have htr : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0
  simpa [f, hρ₀.trace] using htr

end HermiticityPreservation

section SpectrumAndTracePower

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Continuous-time trace-power conservation for the q-LLG equation: along any q-LLG
trajectory $\rho(t)$, the time derivative of $\mathrm{Tr}(\rho(t)^m)$ vanishes for every
$m \in \mathbb{N}$ and every $t \in \mathbb{R}$,
$$\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Tr}(\rho(t)^m) = 0.$$
Special cases include $m = 1$ (trace conservation) and $m = 2$ (purity conservation). -/
theorem IsQLLGTrajectory.hasDerivAt_trace_pow {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ ((ρ s) ^ m).trace) 0 t := by
  have h_deriv := hasDerivAt_trace (hasDerivAt_matrix_pow (h.hasDerivAt t) m)
  rwa [(h.isQLLGRate t).trace_sum_pow_mul_eq_zero m] at h_deriv

/-- Along any q-LLG trajectory $\rho(t)$, $\mathrm{Tr}(\rho(t)^m) = \mathrm{Tr}(\rho(0)^m)$
for all $m \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem IsQLLGTrajectory.trace_pow_eq {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot) (m : ℕ) (t : ℝ) :
    ((ρ t) ^ m).trace = ((ρ 0) ^ m).trace := by
  let f : ℝ → ℂ := fun s ↦ ((ρ s) ^ m).trace
  have hf_diff : Differentiable ℝ f := fun s ↦ (h.hasDerivAt_trace_pow m s).differentiableAt
  have hf_deriv : ∀ s, deriv f s = 0 := fun s ↦ (h.hasDerivAt_trace_pow m s).deriv
  exact is_const_of_deriv_eq_zero hf_diff hf_deriv t 0

/-- Continuous-time characteristic-polynomial conservation: along any q-LLG trajectory under a
Hermitian Hamiltonian $H$, $(\rho(t)).\mathrm{charpoly} = (\rho(0)).\mathrm{charpoly}$ for all
$t \in \mathbb{R}$. -/
theorem charpoly_eq_of_isQLLGTrajectory {H : Matrix N N ℂ} {hbar κ : ℝ}
    {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot) (t : ℝ) :
    (ρ t).charpoly = (ρ 0).charpoly :=
  (Matrix.charpoly_eq_iff_trace_pow_eq (rfl : Fintype.card N = Fintype.card N)).mpr
    fun j _ ↦ h.trace_pow_eq j t

/-- Conservation of matrix-indexed eigenvalues along any q-LLG trajectory under a Hermitian
Hamiltonian $H$ starting from a Hermitian matrix $\rho(0)$. -/
theorem eigenvalues_eq_of_isQLLGTrajectory {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot)
    (hρ₀ : (ρ 0).IsHermitian) (t : ℝ) :
    (isHermitian_of_isQLLGTrajectory hH h hρ₀ t).eigenvalues = hρ₀.eigenvalues :=
  (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
    (isHermitian_of_isQLLGTrajectory hH h hρ₀ t) hρ₀).mpr
    (charpoly_eq_of_isQLLGTrajectory h t)

/-- Conservation of sorted eigenvalues $\lambda_k(\rho(t)) = \lambda_k(\rho(0))$ along any
q-LLG trajectory under a Hermitian Hamiltonian $H$ starting from a Hermitian matrix $\rho(0)$. -/
theorem eigenvalues₀_eq_of_isQLLGTrajectory {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot)
    (hρ₀ : (ρ 0).IsHermitian) (t : ℝ) :
    (isHermitian_of_isQLLGTrajectory hH h hρ₀ t).eigenvalues₀ = hρ₀.eigenvalues₀ := by
  have hρt := isHermitian_of_isQLLGTrajectory hH h hρ₀ t
  rw [← List.ofFn_inj, ← hρt.sort_roots_charpoly_eq_eigenvalues₀,
    ← hρ₀.sort_roots_charpoly_eq_eigenvalues₀, charpoly_eq_of_isQLLGTrajectory h t]

/-- Equation (2.2): along any q-LLG trajectory under a Hermitian Hamiltonian $H$ starting from
a Hermitian matrix $\rho(0)$, $\frac{\mathrm{d}}{\mathrm{d}t}\lambda_k(\rho(t)) = 0$ for every
eigenvalue index $k$. -/
theorem hasDerivAt_eigenvalues₀_of_isQLLGTrajectory {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot)
    (hρ₀ : (ρ 0).IsHermitian) (k : Fin (Fintype.card N)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (isHermitian_of_isQLLGTrajectory hH h hρ₀ s).eigenvalues₀ k) 0 t := by
  have h_const :
      (fun s ↦ (isHermitian_of_isQLLGTrajectory hH h hρ₀ s).eigenvalues₀ k) =
        fun _ ↦ hρ₀.eigenvalues₀ k := by
    ext s
    exact congrFun (eigenvalues₀_eq_of_isQLLGTrajectory hH h hρ₀ s) k
  rw [h_const]
  exact hasDerivAt_const t _

/-- Existence of a unitary isospectral factorization $\rho(t) = U \rho(0) U^*$ along any
q-LLG trajectory under a Hermitian Hamiltonian $H$ starting from a Hermitian matrix $\rho(0)$. -/
theorem exists_unitary_conj_of_isQLLGTrajectory {H : Matrix N N ℂ} (hH : H.IsHermitian)
    {hbar κ : ℝ} {ρ ρ_dot : ℝ → Matrix N N ℂ} (h : IsQLLGTrajectory H hbar κ ρ ρ_dot)
    (hρ₀ : (ρ 0).IsHermitian) (t : ℝ) :
    ∃ U : Matrix N N ℂ, U ∈ Matrix.unitaryGroup N ℂ ∧ ρ t = U * ρ 0 * Uᴴ := by
  have hρt := isHermitian_of_isQLLGTrajectory hH h hρ₀ t
  let Vt : Matrix N N ℂ := (hρt.eigenvectorUnitary : Matrix N N ℂ)
  let V₀ : Matrix N N ℂ := (hρ₀.eigenvectorUnitary : Matrix N N ℂ)
  have hVt : Vt ∈ Matrix.unitaryGroup N ℂ := hρt.eigenvectorUnitary.prop
  have hV₀ : V₀ ∈ Matrix.unitaryGroup N ℂ := hρ₀.eigenvectorUnitary.prop
  have h_spec_t : ρ t = Vt * Matrix.diagonal (Complex.ofReal ∘ hρt.eigenvalues) * Vtᴴ := by
    simpa [Vt, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρt.spectral_theorem
  have h_spec_0 : ρ 0 = V₀ * Matrix.diagonal (Complex.ofReal ∘ hρ₀.eigenvalues) * V₀ᴴ := by
    simpa [V₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ₀.spectral_theorem
  have heig : hρt.eigenvalues = hρ₀.eigenvalues :=
    eigenvalues_eq_of_isQLLGTrajectory hH h hρ₀ t
  have hVt_mul_star : Vt * Vtᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVt
  have hV₀_star_mul : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hV₀
  have hU_mem : Vt * V₀ᴴ ∈ Matrix.unitaryGroup N ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc (Vt * V₀ᴴ) * (V₀ * Vtᴴ) = Vt * (V₀ᴴ * V₀) * Vtᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV₀_star_mul, mul_one, hVt_mul_star]
  refine ⟨Vt * V₀ᴴ, hU_mem, ?_⟩
  trans (Vt * V₀ᴴ) * (V₀ * Matrix.diagonal (Complex.ofReal ∘ hρ₀.eigenvalues) * V₀ᴴ) *
      (Vt * V₀ᴴ)ᴴ
  · rw [h_spec_t, heig, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vt * Matrix.diagonal (Complex.ofReal ∘ hρ₀.eigenvalues) * Vtᴴ
      _ = Vt * (V₀ᴴ * V₀) * Matrix.diagonal (Complex.ofReal ∘ hρ₀.eigenvalues) *
            (V₀ᴴ * V₀) * Vtᴴ := by simp only [hV₀_star_mul, mul_one]
      _ = (Vt * V₀ᴴ) * (V₀ * Matrix.diagonal (Complex.ofReal ∘ hρ₀.eigenvalues) * V₀ᴴ) *
            (V₀ * Vtᴴ) := by simp only [Matrix.mul_assoc]
  · congr 2
    exact h_spec_0.symm

/-- For any unitary matrix $U \in U(N)$ and diagonal matrix $\Lambda = \mathrm{diag}(\lambda_0)$,
the $m$-th power of $\rho = U \Lambda U^*$ satisfies
$\rho^m = U \mathrm{diag}(\lambda_0^m) U^*$. -/
theorem pow_unitary_conj_diagonal {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ)
    (lam₀ : N → ℝ) (m : ℕ) :
    (U * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * Uᴴ) ^ m =
      U * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ) ^ m) * Uᴴ := by
  have hU_star_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_mul_star : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  induction m with
  | zero =>
    simp [pow_zero, Matrix.diagonal_one, hU_mul_star]
  | succ m ih =>
    rw [pow_succ, ih]
    calc (U * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ) ^ m) * Uᴴ) *
          (U * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * Uᴴ)
      _ = U * (Matrix.diagonal (fun i ↦ (lam₀ i : ℂ) ^ m) * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ (lam₀ i : ℂ))) * Uᴴ := by
        simp only [mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ) ^ (m + 1)) * Uᴴ := by
        rw [hU_star_mul, mul_one, Matrix.diagonal_mul_diagonal]
        simp only [pow_succ]

/-- If $\rho = U \mathrm{diag}(\lambda_0) U^*$ with $U \in U(N)$, then
$\mathrm{Tr}(\rho^m) = \sum_i \lambda_{0,i}^m$. -/
theorem trace_pow_of_unitary_conj_diagonal {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ)
    (lam₀ : N → ℝ) (m : ℕ) :
    ((U * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * Uᴴ) ^ m).trace =
      ∑ i : N, (lam₀ i : ℂ) ^ m := by
  have hU_star_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [pow_unitary_conj_diagonal hU lam₀ m, Matrix.trace_mul_comm, ← mul_assoc,
    hU_star_mul, one_mul, Matrix.trace_diagonal]

/-- Along an isospectral trajectory $\rho(t) = U(t) \mathrm{diag}(\lambda_0) U(t)^*$ with
$U(t) \in U(N)$, $\mathrm{Tr}(\rho(t)^m) = \sum_i \lambda_{0,i}^m$ at every time $t$. -/
theorem trace_pow_of_isospectral {ρ U : ℝ → Matrix N N ℂ} {lam₀ : N → ℝ}
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup N ℂ)
    (hρ : ∀ t, ρ t = U t * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * (U t)ᴴ)
    (m : ℕ) (t : ℝ) :
    ((ρ t) ^ m).trace = ∑ i : N, (lam₀ i : ℂ) ^ m := by
  rw [hρ t, trace_pow_of_unitary_conj_diagonal (hU t) lam₀ m]

/-- Along an isospectral trajectory $\rho(t) = U(t) \mathrm{diag}(\lambda_0) U(t)^*$ with
$U(t) \in U(N)$, $\mathrm{Tr}(\rho(t)^m) = \mathrm{Tr}(\rho(0)^m)$ for all $m, t$. -/
theorem trace_pow_eq_of_isospectral {ρ U : ℝ → Matrix N N ℂ} {lam₀ : N → ℝ}
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup N ℂ)
    (hρ : ∀ t, ρ t = U t * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * (U t)ᴴ)
    (m : ℕ) (t : ℝ) :
    ((ρ t) ^ m).trace = ((ρ 0) ^ m).trace := by
  rw [trace_pow_of_isospectral hU hρ m t, trace_pow_of_isospectral hU hρ m 0]

/-- Along an isospectral trajectory $\rho(t) = U(t) \mathrm{diag}(\lambda_0) U(t)^*$ with
$U(t) \in U(N)$, $\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Tr}(\rho(t)^m) = 0$. -/
theorem hasDerivAt_trace_pow_of_isospectral {ρ U : ℝ → Matrix N N ℂ} {lam₀ : N → ℝ}
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup N ℂ)
    (hρ : ∀ t, ρ t = U t * Matrix.diagonal (fun i ↦ (lam₀ i : ℂ)) * (U t)ᴴ)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ ((ρ s) ^ m).trace) 0 t := by
  have h_const : (fun s ↦ ((ρ s) ^ m).trace) = fun _ ↦ ∑ i : N, (lam₀ i : ℂ) ^ m := by
    ext s
    exact trace_pow_of_isospectral hU hρ m s
  rw [h_const]
  exact hasDerivAt_const t _

end SpectrumAndTracePower

end Papers.arxiv_2506_19594
