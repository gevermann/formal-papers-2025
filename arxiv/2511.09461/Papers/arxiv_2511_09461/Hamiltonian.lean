module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Wynne Sze, David Zsolt Manrique,
   David Muñoz Ramo, Nathan Fitzpatrick, "Shorter width truncated Taylor series for Hamiltonian
   dynamics simulations", arXiv:2511.09461, https://arxiv.org/abs/2511.09461. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.NNReal.Defs

import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Strings, LCU Hamiltonians, and Truncated Taylor Series

This module formalizes the Hamiltonian representation, rescaled operator $\widetilde{H}$, and
order-$K$ truncated Taylor series $U_{\tau, K}$ from Sze et al., *Shorter width truncated Taylor
series for Hamiltonian dynamics simulations* (`arXiv:2511.09461`, Eqs. (1)–(3) and Fig. 5 caption).

## Main definitions

* `PauliOp` and `pauliStringMatrix`: single-qubit Pauli operators $\{I, X, Y, Z\}$ (reusing
  `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`) and $n$-qubit
  phased Pauli strings $H_\ell = e^{i\theta_\ell} \bigotimes_{j=0}^{n-1} P_{\ell,j}$ (Eq. (1)).
* `LCUHamiltonian`: a finite linear combination of unitary operators $H = \sum_\ell \alpha_\ell
  H_\ell$ with nonnegative weights $\alpha_\ell \ge 0$, $\ell_1$-norm $\|\alpha\|_1$, rescaled
  operator $\widetilde{H} = (-i / \|\alpha\|_1) H$, Taylor weights $\widetilde{\beta}_k$, and
  truncated Taylor operator $U_{\tau, K} = \sum_{k=0}^K \widetilde{\beta}_k \widetilde{H}^k$.

## Main results

* `phasedPauliString_mem_unitaryGroup`: every phased $n$-qubit Pauli string is unitary.
* `LCUHamiltonian.rescaledHamiltonian_pow`: exact power formula
  $\widetilde{H}^k = ((-i)^k / \|\alpha\|_1^k) H^k$, paired with
  `fig5_caption_formula_counterexample` documenting the exponent/phase typo in the caption of
  Fig. 5 (`main.tex:459`).
* `LCUHamiltonian.truncatedTaylor_eq_exp_partialSum`: $U_{\tau, K}$ equals the order-$K$
  partial Taylor sum $\sum_{k=0}^K \frac{1}{k!} (-i \tau H)^k$.
* `LCUHamiltonian.norm_rescaledHamiltonian_mulVec_le`: contraction bound
  $\|\widetilde{H} \psi\| \le \|\psi\|$.
* `LCUHamiltonian.norm_exp_sub_truncatedTaylor_mulVec_le`: Taylor remainder bound
  $\|(\exp(-i\tau H) - U_{\tau, K}) \psi\| \le
  \frac{(\tau \|\alpha\|_1)^{K+1}}{(K+1)!} e^{\tau \|\alpha\|_1} \|\psi\|$.
-/

public section

open scoped NNReal Matrix

namespace Papers.arxiv_2511_09461

/-- Single-qubit Pauli operators $\{I, X, Y, Z\}$. -/
inductive PauliOp : Type
  | /-- Identity operator $I$. -/ I
  | /-- Pauli-$X$ operator. -/ X
  | /-- Pauli-$Y$ operator. -/ Y
  | /-- Pauli-$Z$ operator. -/ Z
  deriving DecidableEq, Repr

namespace PauliOp

/-- Matrix representation of a single-qubit Pauli operator on `Bool`, reusing
`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`. -/
noncomputable def matrix : PauliOp → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => Cslib.Quantum.pauliY
  | .Z => Cslib.Quantum.pauliZ

@[simp]
lemma matrix_I : PauliOp.I.matrix = 1 := by rfl

@[simp]
lemma matrix_X : PauliOp.X.matrix = Cslib.Quantum.pauliX := by rfl

@[simp]
lemma matrix_Y : PauliOp.Y.matrix = Cslib.Quantum.pauliY := by rfl

@[simp]
lemma matrix_Z : PauliOp.Z.matrix = Cslib.Quantum.pauliZ := by rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem matrix_isHermitian (P : PauliOp) : P.matrix.IsHermitian := by
  cases P with
  | I => exact Matrix.isHermitian_one
  | X => exact Cslib.Quantum.pauliX_isHermitian
  | Y => exact Cslib.Quantum.pauliY_isHermitian
  | Z => exact Cslib.Quantum.pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
@[simp]
theorem matrix_mul_self (P : PauliOp) : P.matrix * P.matrix = 1 := by
  cases P with
  | I => simp
  | X => exact Cslib.Quantum.pauliX_mul_self
  | Y => exact Cslib.Quantum.pauliY_mul_self
  | Z => exact Cslib.Quantum.pauliZ_mul_self

/-- Every single-qubit Pauli matrix belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem matrix_mem_unitaryGroup (P : PauliOp) : P.matrix ∈ Matrix.unitaryGroup Bool ℂ := by
  cases P with
  | I => exact Submonoid.one_mem _
  | X => exact Cslib.Quantum.pauliX_mem_unitaryGroup
  | Y => exact Cslib.Quantum.pauliY_mem_unitaryGroup
  | Z => exact Cslib.Quantum.pauliZ_mem_unitaryGroup

end PauliOp

/-- $n$-qubit Pauli string operator $\bigotimes_{j=0}^{n-1} P_j$ acting on `Fin n → Bool`. -/
noncomputable def pauliStringMatrix {n : ℕ} (P : Fin n → PauliOp) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ ∏ j : Fin n, (P j).matrix (y j) (x j)

/-- Entry formula for an $n$-qubit Pauli string matrix. -/
@[simp]
theorem pauliStringMatrix_apply {n : ℕ} (P : Fin n → PauliOp) (y x : Fin n → Bool) :
    pauliStringMatrix P y x = ∏ j : Fin n, (P j).matrix (y j) (x j) := by rfl

/-- Every $n$-qubit Pauli string matrix is Hermitian. -/
theorem pauliStringMatrix_isHermitian {n : ℕ} (P : Fin n → PauliOp) :
    (pauliStringMatrix P).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliStringMatrix_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact congr_fun (congr_fun (P j).matrix_isHermitian (y j)) (x j)

private lemma mul_pauliStringMatrix {n : ℕ} (P Q : Fin n → PauliOp) :
    pauliStringMatrix P * pauliStringMatrix Q =
      Matrix.of fun y x ↦ ∏ j : Fin n, ((P j).matrix * (Q j).matrix) (y j) (x j) := by
  ext y x
  simp only [Matrix.mul_apply, pauliStringMatrix_apply, Matrix.of_apply]
  have h1 :
      ∑ z : Fin n → Bool,
          (∏ j : Fin n, (P j).matrix (y j) (z j)) * (∏ j : Fin n, (Q j).matrix (z j) (x j)) =
        ∑ z : Fin n → Bool,
          ∏ j : Fin n, ((P j).matrix (y j) (z j) * (Q j).matrix (z j) (x j)) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  rw [h1]
  exact (Fintype.prod_sum (fun j b ↦ (P j).matrix (y j) b * (Q j).matrix b (x j))).symm

/-- Every $n$-qubit Pauli string matrix squares to the identity. -/
@[simp]
theorem pauliStringMatrix_mul_self {n : ℕ} (P : Fin n → PauliOp) :
    pauliStringMatrix P * pauliStringMatrix P = 1 := by
  rw [mul_pauliStringMatrix]
  ext y x
  simp only [Matrix.of_apply, PauliOp.matrix_mul_self, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ x j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Every $n$-qubit Pauli string matrix is unitary. -/
theorem pauliStringMatrix_mem_unitaryGroup {n : ℕ} (P : Fin n → PauliOp) :
    pauliStringMatrix P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Matrix.IsHermitian.mem_unitaryGroup_of_mul_self
    (pauliStringMatrix_isHermitian P) (pauliStringMatrix_mul_self P)

/-- Phased $n$-qubit Pauli string $e^{i\theta} \bigotimes_{j=0}^{n-1} P_j$ (Eq. (1)). -/
noncomputable def phasedPauliString {n : ℕ} (θ : ℝ) (P : Fin n → PauliOp) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Complex.exp (Complex.I * (θ : ℂ)) • pauliStringMatrix P

/-- Formula for a phased $n$-qubit Pauli string. -/
theorem phasedPauliString_eq {n : ℕ} (θ : ℝ) (P : Fin n → PauliOp) :
    phasedPauliString θ P = Complex.exp (Complex.I * (θ : ℂ)) • pauliStringMatrix P := by rfl

/-- Every phased $n$-qubit Pauli string $e^{i\theta} \bigotimes_{j=0}^{n-1} P_j$ is unitary. -/
theorem phasedPauliString_mem_unitaryGroup {n : ℕ} (θ : ℝ) (P : Fin n → PauliOp) :
    phasedPauliString θ P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  have hphase :
      star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add]
    simp
  rw [Matrix.mem_unitaryGroup_iff]
  unfold phasedPauliString
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hphase]
  rw [one_smul, (pauliStringMatrix_isHermitian P).eq, pauliStringMatrix_mul_self]

/-- Bundled unitary phased Pauli string for use in `LCUHamiltonian`. -/
noncomputable def phasedPauliUnitary {n : ℕ} (θ : ℝ) (P : Fin n → PauliOp) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨phasedPauliString θ P, phasedPauliString_mem_unitaryGroup θ P⟩

/-- Linear combination of $L$ unitary operators $H = \sum_{\ell=1}^L \alpha_\ell H_\ell$
with nonnegative real weights $\alpha_\ell \in \mathbb{R}_{\ge 0}$ and unitaries
$H_\ell \in U(\iota)$ (`arXiv:2511.09461`, Eq. (1)). -/
@[ext]
structure LCUHamiltonian (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) where
  /-- Nonnegative weights $\alpha_\ell \ge 0$ in the LCU decomposition. -/
  coeff : Fin L → ℝ≥0
  /-- Unitary terms $H_\ell \in U(\iota)$ in the LCU decomposition. -/
  term : Fin L → Matrix.unitaryGroup ι ℂ

/-- Pauli-string LCU Hamiltonian $H = \sum_{\ell=1}^L \alpha_\ell e^{i\theta_\ell}
\bigotimes_{j=0}^{n-1} P_{\ell,j}$ (`main.tex:100-102`, Eq. (1)). -/
noncomputable def pauliLCU (n L : ℕ) (α : Fin L → ℝ≥0) (θ : Fin L → ℝ)
    (P : Fin L → Fin n → PauliOp) : LCUHamiltonian (Fin n → Bool) L where
  coeff := α
  term := fun ℓ ↦ phasedPauliUnitary (θ ℓ) (P ℓ)

@[simp]
theorem pauliLCU_coeff (n L : ℕ) (α : Fin L → ℝ≥0) (θ : Fin L → ℝ)
    (P : Fin L → Fin n → PauliOp) :
    (pauliLCU n L α θ P).coeff = α := by rfl

@[simp]
theorem pauliLCU_term (n L : ℕ) (α : Fin L → ℝ≥0) (θ : Fin L → ℝ)
    (P : Fin L → Fin n → PauliOp) (ℓ : Fin L) :
    (pauliLCU n L α θ P).term ℓ = phasedPauliUnitary (θ ℓ) (P ℓ) := by rfl

@[simp]
theorem phasedPauliUnitary_coe {n : ℕ} (θ : ℝ) (P : Fin n → PauliOp) :
    (phasedPauliUnitary θ P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Complex.exp (Complex.I * (θ : ℂ)) • pauliStringMatrix P := by rfl

namespace LCUHamiltonian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- The $\ell_1$-norm $\|\alpha\|_1 = \sum_\ell \alpha_\ell$ of the LCU coefficients. -/
def l1Norm (H : LCUHamiltonian ι L) : ℝ :=
  ∑ ℓ : Fin L, (H.coeff ℓ : ℝ)

/-- Expansion of `H.l1Norm` as the finite sum of coefficients. -/
theorem l1Norm_eq_sum (H : LCUHamiltonian ι L) :
    H.l1Norm = ∑ ℓ : Fin L, (H.coeff ℓ : ℝ) := by rfl

/-- Since $\alpha_\ell \ge 0$, `H.l1Norm` equals $\sum_\ell |\alpha_\ell|$. -/
theorem l1Norm_eq_sum_abs (H : LCUHamiltonian ι L) :
    H.l1Norm = ∑ ℓ : Fin L, |(H.coeff ℓ : ℝ)| := by
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact (abs_of_nonneg (H.coeff ℓ).coe_nonneg).symm

/-- The $\ell_1$-norm $\|\alpha\|_1$ is nonnegative. -/
theorem l1Norm_nonneg (H : LCUHamiltonian ι L) : 0 ≤ H.l1Norm :=
  Finset.sum_nonneg fun ℓ _ ↦ (H.coeff ℓ).coe_nonneg

/-- The Hamiltonian matrix $H = \sum_\ell \alpha_\ell H_\ell$ (Eq. (1)). -/
def hamiltonian (H : LCUHamiltonian ι L) : Matrix ι ι ℂ :=
  ∑ ℓ : Fin L, ((H.coeff ℓ : ℝ) : ℂ) • (H.term ℓ : Matrix ι ι ℂ)

/-- Expansion of `H.hamiltonian` as the LCU sum. -/
theorem hamiltonian_eq_sum (H : LCUHamiltonian ι L) :
    H.hamiltonian = ∑ ℓ : Fin L, ((H.coeff ℓ : ℝ) : ℂ) • (H.term ℓ : Matrix ι ι ℂ) := by rfl

/-- The rescaled operator $\widetilde{H} = \frac{-i}{\|\alpha\|_1} \sum_\ell \alpha_\ell H_\ell$
(`main.tex:129`, Eq. (3)). -/
noncomputable def rescaledHamiltonian (H : LCUHamiltonian ι L) : Matrix ι ι ℂ :=
  ((-Complex.I) / (H.l1Norm : ℂ)) • H.hamiltonian

/-- Scalar-multiple characterization of `H.rescaledHamiltonian`. -/
theorem rescaledHamiltonian_eq_smul (H : LCUHamiltonian ι L) :
    H.rescaledHamiltonian = ((-Complex.I) / (H.l1Norm : ℂ)) • H.hamiltonian := by rfl

/-- Rescaled Taylor coefficient $\widetilde{\beta}_k = \frac{(\tau \|\alpha\|_1)^k}{k!}$
(`main.tex:129`, Eq. (3)). -/
noncomputable def taylorCoeff (H : LCUHamiltonian ι L) (τ : ℝ≥0) (k : ℕ) : ℝ :=
  ((τ : ℝ) * H.l1Norm) ^ k / (k.factorial : ℝ)

/-- Formula for `H.taylorCoeff τ k`. -/
theorem taylorCoeff_eq (H : LCUHamiltonian ι L) (τ : ℝ≥0) (k : ℕ) :
    H.taylorCoeff τ k = ((τ : ℝ) * H.l1Norm) ^ k / (k.factorial : ℝ) := by rfl

/-- Every Taylor weight $\widetilde{\beta}_k$ is nonnegative. -/
theorem taylorCoeff_nonneg (H : LCUHamiltonian ι L) (τ : ℝ≥0) (k : ℕ) :
    0 ≤ H.taylorCoeff τ k := by
  unfold taylorCoeff
  have h1 : 0 ≤ (τ : ℝ) * H.l1Norm := mul_nonneg τ.coe_nonneg H.l1Norm_nonneg
  positivity

/-- The zeroth Taylor weight is $\widetilde{\beta}_0 = 1$. -/
@[simp]
theorem taylorCoeff_zero (H : LCUHamiltonian ι L) (τ : ℝ≥0) :
    H.taylorCoeff τ 0 = 1 := by
  simp [taylorCoeff]

/-- The first Taylor weight is $\widetilde{\beta}_1 = \tau \|\alpha\|_1$. -/
@[simp]
theorem taylorCoeff_one (H : LCUHamiltonian ι L) (τ : ℝ≥0) :
    H.taylorCoeff τ 1 = (τ : ℝ) * H.l1Norm := by
  simp [taylorCoeff]

/-- The $\ell_1$-norm of the truncated Taylor weights $\|\widetilde{\beta}\|_1 =
\sum_{k=0}^K \widetilde{\beta}_k$. -/
noncomputable def taylorL1Norm (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), H.taylorCoeff τ k

/-- Expansion of `H.taylorL1Norm τ K` as the sum of Taylor coefficients. -/
theorem taylorL1Norm_eq_sum (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    H.taylorL1Norm τ K = ∑ k ∈ Finset.range (K + 1), H.taylorCoeff τ k := by rfl

/-- Since $\widetilde{\beta}_k \ge 0$, `taylorL1Norm` equals
$\sum_{k=0}^K |\widetilde{\beta}_k|$. -/
theorem taylorL1Norm_eq_sum_abs (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    H.taylorL1Norm τ K = ∑ k ∈ Finset.range (K + 1), |H.taylorCoeff τ k| := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (abs_of_nonneg (H.taylorCoeff_nonneg τ k)).symm

/-- $\|\widetilde{\beta}\|_1 \ge 1$ because $\widetilde{\beta}_0 = 1$ and all terms are
nonnegative. -/
theorem one_le_taylorL1Norm (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    1 ≤ H.taylorL1Norm τ K := by
  unfold taylorL1Norm
  have h0 : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos K)
  calc
    (1 : ℝ) = H.taylorCoeff τ 0 := (H.taylorCoeff_zero τ).symm
    _ ≤ ∑ k ∈ Finset.range (K + 1), H.taylorCoeff τ k :=
      Finset.single_le_sum (fun k _ ↦ H.taylorCoeff_nonneg τ k) h0

/-- $\|\widetilde{\beta}\|_1 > 0$ for all $K, \tau$. -/
theorem taylorL1Norm_pos (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    0 < H.taylorL1Norm τ K :=
  lt_of_lt_of_le zero_lt_one (H.one_le_taylorL1Norm τ K)

/-- The order-$K$ truncated Taylor series $U_{\tau, K} = \sum_{k=0}^K \widetilde{\beta}_k
\widetilde{H}^k$ (`main.tex:128`, Eq. (2)). -/
noncomputable def truncatedTaylor (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range (K + 1), (H.taylorCoeff τ k : ℂ) • H.rescaledHamiltonian ^ k

/-- Expansion of `H.truncatedTaylor τ K` as the truncated power sum. -/
theorem truncatedTaylor_eq_sum (H : LCUHamiltonian ι L) (τ : ℝ≥0) (K : ℕ) :
    H.truncatedTaylor τ K =
      ∑ k ∈ Finset.range (K + 1), (H.taylorCoeff τ k : ℂ) • H.rescaledHamiltonian ^ k := by rfl

/-- Exact power formula $\widetilde{H}^k = \frac{(-i)^k}{\|\alpha\|_1^k} H^k$
(sharp repair of the caption of Fig. 5, `main.tex:459`). -/
theorem rescaledHamiltonian_pow (H : LCUHamiltonian ι L) (k : ℕ) :
    H.rescaledHamiltonian ^ k =
      (((-Complex.I) ^ k) / (H.l1Norm : ℂ) ^ k) • H.hamiltonian ^ k := by
  unfold rescaledHamiltonian
  rw [smul_pow, div_pow]

/-- Action of $\widetilde{H}^k$ in terms of $H^k$ and $\|\alpha\|_1^k$. -/
theorem rescaledHamiltonian_pow_mulVec (H : LCUHamiltonian ι L) (k : ℕ) (ψ : ι → ℂ) :
    H.rescaledHamiltonian ^ k *ᵥ ψ =
      (((-Complex.I) ^ k) / (H.l1Norm : ℂ) ^ k) • (H.hamiltonian ^ k *ᵥ ψ) := by
  rw [rescaledHamiltonian_pow, Matrix.smul_mulVec]

/-- For $\|\alpha\|_1 > 0$, the truncated Taylor operator equals the order-$K$ partial sum of
$\exp(-i \tau H)$: $U_{\tau, K} = \sum_{k=0}^K \frac{1}{k!} (-i \tau H)^k$. -/
theorem truncatedTaylor_eq_exp_partialSum (H : LCUHamiltonian ι L) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K : ℕ) :
    H.truncatedTaylor τ K =
      ∑ k ∈ Finset.range (K + 1),
        ((k.factorial : ℂ)⁻¹) • (((-Complex.I) * (τ : ℂ)) • H.hamiltonian) ^ k := by
  unfold truncatedTaylor
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [H.rescaledHamiltonian_pow k, smul_smul, smul_pow, smul_smul]
  congr 1
  unfold taylorCoeff
  have hαC : (H.l1Norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα)
  have hαk : (H.l1Norm : ℂ) ^ k ≠ 0 := pow_ne_zero k hαC
  push_cast
  rw [mul_pow, mul_pow]
  field_simp [hαk]

/-- Operator-norm bound $\|H \psi\| \le \|\alpha\|_1 \|\psi\|$ for any LCU Hamiltonian. -/
theorem norm_hamiltonian_mulVec_le (H : LCUHamiltonian ι L) (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.hamiltonian ψ‖ ≤ H.l1Norm * ‖ψ‖ := by
  unfold hamiltonian
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  calc
    ‖∑ ℓ : Fin L,
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (((H.coeff ℓ : ℝ) : ℂ) • (H.term ℓ : Matrix ι ι ℂ)) ψ‖
      ≤ ∑ ℓ : Fin L,
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (((H.coeff ℓ : ℝ) : ℂ) • (H.term ℓ : Matrix ι ι ℂ)) ψ‖ :=
      norm_sum_le _ _
    _ = ∑ ℓ : Fin L, (H.coeff ℓ : ℝ) * ‖ψ‖ := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (H.coeff ℓ).coe_nonneg]
      rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp (H.term ℓ).2 ψ]
    _ = H.l1Norm * ‖ψ‖ := by
      rw [← Finset.sum_mul]; rfl

/-- Operator-norm contraction bound $\|\widetilde{H} \psi\| \le \|\psi\|$ on
`EuclideanSpace ℂ ι`. -/
theorem norm_rescaledHamiltonian_mulVec_le (H : LCUHamiltonian ι L)
    (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ≤ ‖ψ‖ := by
  by_cases hα : H.l1Norm = 0
  · have hzero : H.rescaledHamiltonian = 0 := by
      simp [rescaledHamiltonian, hα]
    simp [hzero]
  · have hα_pos : 0 < H.l1Norm := lt_of_le_of_ne H.l1Norm_nonneg (Ne.symm hα)
    have hH_le := H.norm_hamiltonian_mulVec_le ψ
    unfold rescaledHamiltonian
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, norm_smul]
    have hcoeff : ‖(-Complex.I) / (H.l1Norm : ℂ)‖ = H.l1Norm⁻¹ := by
      rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg H.l1Norm_nonneg, one_div]
    rw [hcoeff]
    calc
      H.l1Norm⁻¹ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.hamiltonian ψ‖
        ≤ H.l1Norm⁻¹ * (H.l1Norm * ‖ψ‖) := by gcongr
      _ = ‖ψ‖ := by rw [inv_mul_cancel_left₀ (ne_of_gt hα_pos)]

/-- Iterated contraction bound $\|\widetilde{H}^k \psi\| \le \|\psi\|$. -/
theorem norm_rescaledHamiltonian_pow_mulVec_le (H : LCUHamiltonian ι L) (k : ℕ)
    (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ‖ ≤ ‖ψ‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact le_trans (H.norm_rescaledHamiltonian_mulVec_le _) ih

/-- Spectral eigenvalue bound: every eigenvalue $\lambda$ of a Hermitian LCU Hamiltonian $H$
satisfies $|\lambda| \le \|\alpha\|_1$. -/
theorem abs_eigenvalue_le_l1Norm (H : LCUHamiltonian ι L)
    (hH : H.hamiltonian.IsHermitian) (r : ι) :
    |hH.eigenvalues r| ≤ H.l1Norm := by
  let v : EuclideanSpace ℂ ι := hH.eigenvectorBasis r
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 r
  have hv_eig :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.hamiltonian v =
        (hH.eigenvalues r : ℂ) • v := by
    ext i
    have hmul := congr_fun (hH.mulVec_eigenvectorBasis r) i
    simpa [v, Matrix.toEuclideanCLM_toLp] using hmul
  have hH_le := H.norm_hamiltonian_mulVec_le v
  rw [hv_eig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one] at hH_le
  simpa using hH_le

/-- Normed-algebra Taylor remainder bound for `NormedSpace.exp`:
$\left\|\exp(A) - \sum_{k=0}^K \frac{A^k}{k!}\right\| \le \frac{\|A\|^{K+1}}{(K+1)!} e^{\|A\|}$. -/
private lemma norm_exp_sub_partialSum_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) (K : ℕ) :
    ‖NormedSpace.exp A -
      ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • A ^ k‖ ≤
      ‖A‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * Real.exp ‖A‖ := by
  let f : ℕ → 𝔸 := fun n ↦ ((n.factorial : ℂ)⁻¹) • A ^ n
  have hsum : HasSum f (NormedSpace.exp A) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) A
    simp_rw [NormedSpace.expSeries_apply_eq] at h
    exact h
  have hshift :
      HasSum (fun j : ℕ ↦ f (j + (K + 1)))
        (NormedSpace.exp A - ∑ k ∈ Finset.range (K + 1), f k) := by
    exact (hasSum_nat_add_iff' (K + 1)).mpr hsum
  have hreal :
      HasSum (fun j : ℕ ↦ ‖A‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * (‖A‖ ^ j / (j.factorial : ℝ)))
        (‖A‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * Real.exp ‖A‖) := by
    have hre : HasSum (fun j : ℕ ↦ ‖A‖ ^ j / (j.factorial : ℝ)) (Real.exp ‖A‖) := by
      rw [Real.exp_eq_exp_ℝ]
      have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ‖A‖
      simp_rw [NormedSpace.expSeries_apply_eq_div] at h
      exact h
    exact hre.mul_left _
  refine HasSum.norm_le_of_bounded hshift hreal fun j ↦ ?_
  dsimp only [f]
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hpow : ‖A ^ (j + (K + 1))‖ ≤ ‖A‖ ^ (j + (K + 1)) := norm_pow_le' A (by omega)
  have hfac_nat : (K + 1).factorial * j.factorial ≤ (j + (K + 1)).factorial := by
    rw [Nat.add_comm j (K + 1)]
    exact Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add (K + 1) j)
  have hfac : ((K + 1).factorial : ℝ) * (j.factorial : ℝ) ≤ ((j + (K + 1)).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hfac_pos : (0 : ℝ) < ((K + 1).factorial : ℝ) * (j.factorial : ℝ) := by positivity
  calc
    (((j + (K + 1)).factorial : ℝ))⁻¹ * ‖A ^ (j + (K + 1))‖
      ≤ (((j + (K + 1)).factorial : ℝ))⁻¹ * ‖A‖ ^ (j + (K + 1)) := by gcongr
    _ ≤ (((K + 1).factorial : ℝ) * (j.factorial : ℝ))⁻¹ * ‖A‖ ^ (j + (K + 1)) := by
      gcongr
    _ = ‖A‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * (‖A‖ ^ j / (j.factorial : ℝ)) := by
      rw [pow_add, mul_inv]
      ring

/-- Truncated Taylor approximation bound for Hamiltonian time evolution: for $\|\alpha\|_1 > 0$,
$\|(\exp(-i\tau H) - U_{\tau, K})\psi\| \le
\frac{(\tau \|\alpha\|_1)^{K+1}}{(K+1)!} e^{\tau \|\alpha\|_1} \|\psi\|$. -/
theorem norm_exp_sub_truncatedTaylor_mulVec_le (H : LCUHamiltonian ι L) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (K : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (NormedSpace.exp (((-Complex.I) * (τ : ℂ)) • H.hamiltonian) - H.truncatedTaylor τ K) ψ‖ ≤
      ((τ : ℝ) * H.l1Norm) ^ (K + 1) / ((K + 1).factorial : ℝ) *
        Real.exp ((τ : ℝ) * H.l1Norm) * ‖ψ‖ := by
  let A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (((-Complex.I) * (τ : ℂ)) • H.hamiltonian)
  have hA_norm : ‖A‖ ≤ (τ : ℝ) * H.l1Norm := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg τ.coe_nonneg H.l1Norm_nonneg) fun v ↦ ?_
    have hH_le := H.norm_hamiltonian_mulVec_le v
    change ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (((-Complex.I) * (τ : ℂ)) • H.hamiltonian) v‖ ≤ _
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, norm_smul, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg τ.coe_nonneg]
    calc
      (τ : ℝ) * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.hamiltonian v‖
        ≤ (τ : ℝ) * (H.l1Norm * ‖v‖) := by gcongr
      _ = (τ : ℝ) * H.l1Norm * ‖v‖ := by ring
  have hclm_eq :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
          (NormedSpace.exp (((-Complex.I) * (τ : ℂ)) • H.hamiltonian) - H.truncatedTaylor τ K) =
        NormedSpace.exp A -
          ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • A ^ k := by
    rw [map_sub, Matrix.toEuclideanCLM_exp, H.truncatedTaylor_eq_exp_partialSum hα τ K, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_pow]
  rw [hclm_eq]
  have hrem := norm_exp_sub_partialSum_le A K
  have hmono :
      ‖A‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * Real.exp ‖A‖ ≤
        ((τ : ℝ) * H.l1Norm) ^ (K + 1) / ((K + 1).factorial : ℝ) *
          Real.exp ((τ : ℝ) * H.l1Norm) := by
    gcongr
  calc
    ‖(NormedSpace.exp A -
        ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • A ^ k) ψ‖
      ≤ ‖NormedSpace.exp A -
          ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • A ^ k‖ * ‖ψ‖ :=
      ContinuousLinearMap.le_opNorm _ ψ
    _ ≤ ((τ : ℝ) * H.l1Norm) ^ (K + 1) / ((K + 1).factorial : ℝ) *
          Real.exp ((τ : ℝ) * H.l1Norm) * ‖ψ‖ := by
      gcongr
      exact le_trans hrem hmono

end LCUHamiltonian

/-- Counterexample to the caption formula $\widetilde{H}^K |\psi\rangle =
\frac{H^K}{\|\alpha\|_1^{2K}} |\psi\rangle$ in Fig. 5 (`main.tex:459`): for the 1-qubit Pauli
Hamiltonian $H = 2 I$ ($L = 1, \alpha_0 = 2, \theta_0 = 0, P_0 = I$), $K = 1$, and
$|\psi\rangle = |0\rangle$, we have
$\widetilde{H}^1 |0\rangle = -i |0\rangle \ne \frac{1}{2} |0\rangle$. -/
theorem fig5_caption_formula_counterexample :
    ∃ (H : LCUHamiltonian (Fin 1 → Bool) 1) (ψ : EuclideanSpace ℂ (Fin 1 → Bool)),
      0 < H.l1Norm ∧ ‖ψ‖ = 1 ∧
      H.rescaledHamiltonian ^ 1 *ᵥ ψ.ofLp ≠
        ((1 / (H.l1Norm : ℂ) ^ (2 * 1)) • (H.hamiltonian ^ 1)) *ᵥ ψ.ofLp := by
  refine ⟨pauliLCU 1 1 (fun _ ↦ (2 : ℝ≥0)) (fun _ ↦ 0) (fun _ _ ↦ PauliOp.I),
    Cslib.Quantum.ket (fun _ ↦ false), ?_, Cslib.Quantum.norm_ket _, ?_⟩
  · simp [pauliLCU, LCUHamiltonian.l1Norm]
  · intro heq
    have h0 := congr_fun heq (fun _ ↦ false)
    simp only [pow_one, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, pauliLCU,
      LCUHamiltonian.rescaledHamiltonian, LCUHamiltonian.hamiltonian, LCUHamiltonian.l1Norm,
      phasedPauliUnitary, phasedPauliString, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, NNReal.coe_ofNat, Complex.ofReal_ofNat, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul] at h0
    have hmul :
        (pauliStringMatrix (n := 1) (fun _ ↦ PauliOp.I) *ᵥ
            (Cslib.Quantum.ket (fun _ : Fin 1 ↦ false)).ofLp) (fun _ ↦ false) = 1 := by
      simp only [Matrix.mulVec, dotProduct, pauliStringMatrix_apply, PauliOp.matrix_I,
        Matrix.one_apply, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.prod_const_one]
    rw [hmul, mul_one, mul_one] at h0
    have hre := congr_arg Complex.re h0
    norm_num at hre

end Papers.arxiv_2511_09461
