module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro R. Urzúa, "Construction of the
   Jaynes-Cummings interaction over the finite two-dimensional oscillator", arXiv:2509.07215
   (v1), https://arxiv.org/abs/2509.07215. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2509_07215.FiniteOscillator

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Tactic.FinCases

/-!
# Finite Two-Dimensional Jaynes–Cummings Model, Excitation Sectors, and Spectral Refutation

Formalization of Section 3 (`\label{int_jcm}`, `main.tex:165-198`) and Section 4
(`main.tex:215-218`) of `arXiv:2509.07215v1` under standard Lean axioms: atomic operators
(`sigmaZ`, `sigmaPlus`, `sigmaMinus`), `coupledKet`, Kronecker lifts (`liftXOp`, `liftYOp`,
`liftAtomOp`), Hamiltonians (`free2JCHam`, `int2JCHam`, `finite2JCHam`),
`totalExcitationOp`, sector invariance, `oneExcitationSpan_invariant`, Case 2 refutation
`threeStateSpan_not_invariant`, `threeState_ansatz_basis_overlap`, and
`exists_standing_hypotheses_finite2JCM`.
-/

public section

namespace Papers.arxiv_2509_07215

open Complex Matrix
open scoped BigOperators InnerProductSpace Kronecker

/-! ### 1. Atomic Two-Level Operators on `Fin 2` -/

section AtomicOperators

/-- Excited atomic index $\ket{e}$ in `Fin 2`, matching eigenvalue $+1$ of `pauliZMat`. -/
abbrev atomExcited : Fin 2 := 0
/-- Ground atomic index $\ket{g}$ in `Fin 2`, matching eigenvalue $-1$ of `pauliZMat`. -/
abbrev atomGround : Fin 2 := 1
/-- The excited and ground atomic indices are distinct. -/
lemma atomExcited_ne_atomGround : atomExcited ≠ atomGround := by decide
/-- The ground and excited atomic indices are distinct. -/
lemma atomGround_ne_atomExcited : atomGround ≠ atomExcited := by decide
/-- Complex Pauli-$Z$ matrix $\hat{\sigma}_z = \mathrm{diag}(1, -1)$ from `pauliZMat`. -/
noncomputable def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliZMat.map Complex.ofReal
/-- Definitional expansion of `sigmaZ`. -/
lemma sigmaZ_def : sigmaZ = QuantumInformation.pauliZMat.map Complex.ofReal := by rfl
/-- Entrywise evaluation of `sigmaZ`. -/
@[simp, grind =] lemma sigmaZ_apply (i k : Fin 2) :
    sigmaZ i k = (QuantumInformation.pauliZMat i k : ℂ) := by rfl
/-- `sigmaZ` is Hermitian. -/
theorem isHermitian_sigmaZ : sigmaZ.IsHermitian := by
  ext i k; fin_cases i <;> fin_cases k <;> simp
/-- Atomic raising operator $\hat{\sigma}_+ = \ket{e}\bra{g}$ on `Fin 2`. -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun | 0, 1 => 1 | _, _ => 0
/-- Definitional expansion of `sigmaPlus`. -/
lemma sigmaPlus_def : sigmaPlus = Matrix.of fun | 0, 1 => (1 : ℂ) | _, _ => 0 := by rfl
/-- Entrywise evaluation of `sigmaPlus`. -/
@[simp, grind =] lemma sigmaPlus_apply (i k : Fin 2) :
    sigmaPlus i k = if i = 0 ∧ k = 1 then 1 else 0 := by fin_cases i <;> fin_cases k <;> rfl
/-- Atomic lowering operator $\hat{\sigma}_- = \hat{\sigma}_+^\dagger$ on `Fin 2`. -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := sigmaPlusᴴ
/-- Definitional expansion of `sigmaMinus`. -/
lemma sigmaMinus_def : sigmaMinus = sigmaPlusᴴ := by rfl
/-- Entrywise evaluation of `sigmaMinus`. -/
@[simp, grind =] lemma sigmaMinus_apply (i k : Fin 2) :
    sigmaMinus i k = if i = 1 ∧ k = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [sigmaMinus_def, Matrix.conjTranspose_apply]
/-- Conjugate transpose of `sigmaPlus` is `sigmaMinus`. -/
@[simp] lemma conjTranspose_sigmaPlus : sigmaPlusᴴ = sigmaMinus := by rfl
/-- Conjugate transpose of `sigmaMinus` is `sigmaPlus`. -/
@[simp] lemma conjTranspose_sigmaMinus : sigmaMinusᴴ = sigmaPlus := by
  rw [sigmaMinus_def, Matrix.conjTranspose_conjTranspose]
/-- Atomic $\mathfrak{su}(2)$ commutator $[\hat{\sigma}_+, \hat{\sigma}_-] = \hat{\sigma}_z$. -/
theorem sigmaPlus_comm_sigmaMinus :
    sigmaPlus * sigmaMinus - sigmaMinus * sigmaPlus = sigmaZ := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply]
/-- Atomic commutator $[\hat{\sigma}_z, \hat{\sigma}_+] = 2\hat{\sigma}_+$. -/
theorem sigmaZ_comm_sigmaPlus :
    sigmaZ * sigmaPlus - sigmaPlus * sigmaZ = (2 : ℂ) • sigmaPlus := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply]; norm_num
/-- Atomic commutator $[\hat{\sigma}_z, \hat{\sigma}_-] = -2\hat{\sigma}_-$. -/
theorem sigmaZ_comm_sigmaMinus :
    sigmaZ * sigmaMinus - sigmaMinus * sigmaZ = (-2 : ℂ) • sigmaMinus := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply]; norm_num

end AtomicOperators

/-! ### 2. 2D Finite JCM Space and Tensor-Product Lifts -/

section TensorLifts

/-- Coupled Hilbert space $\mathcal{H}_d^{(x)} \otimes \mathcal{H}_d^{(y)} \otimes \mathbb{C}^2$
of the finite two-dimensional Jaynes–Cummings model. -/
abbrev FiniteTwoDimJCMSpace (d : ℕ) : Type :=
  EuclideanSpace ℂ ((Fin (d + 1) × Fin (d + 1)) × Fin 2)
/-- Matrix operator space on `FiniteTwoDimJCMSpace d`. -/
abbrev FiniteTwoDimJCMOp (d : ℕ) : Type :=
  Matrix ((Fin (d + 1) × Fin (d + 1)) × Fin 2) ((Fin (d + 1) × Fin (d + 1)) × Fin 2) ℂ
/-- Coupled orthonormal basis ket $\ket{j, n_x, n_y, s}$ in `FiniteTwoDimJCMSpace d`. -/
noncomputable def coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    FiniteTwoDimJCMSpace d := EuclideanSpace.single ((nx, ny), s) (1 : ℂ)
/-- Definitional expansion of `coupledKet`. -/
lemma coupledKet_def (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    coupledKet d nx ny s = EuclideanSpace.single ((nx, ny), s) (1 : ℂ) := by rfl
/-- Coordinate evaluation of `coupledKet`. -/
@[simp, grind =] lemma coupledKet_apply (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2)
    (k : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (coupledKet d nx ny s).ofLp k = if k = ((nx, ny), s) then 1 else 0 := by
  simp [coupledKet_def]
/-- Every `coupledKet d nx ny s` is a normalized quantum state. -/
theorem isNormalizedState_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    QuantumInformation.IsNormalizedState (coupledKet d nx ny s) := by
  simp [QuantumInformation.isNormalizedState_iff, coupledKet_def]
/-- Inner product between coupled basis kets. -/
@[simp, grind =] lemma inner_coupledKet (d : ℕ) (nx₁ ny₁ : Fin (d + 1)) (s₁ : Fin 2)
    (nx₂ ny₂ : Fin (d + 1)) (s₂ : Fin 2) :
    ⟪coupledKet d nx₁ ny₁ s₁, coupledKet d nx₂ ny₂ s₂⟫_ℂ =
      if nx₁ = nx₂ ∧ ny₁ = ny₂ ∧ s₁ = s₂ then 1 else 0 := by
  rw [coupledKet_def, coupledKet_def, EuclideanSpace.inner_single_left]
  simp [Prod.ext_iff, and_assoc]
/-- Orthonormality of the coupled basis kets `coupledKet d`. -/
theorem orthonormal_coupledKet (d : ℕ) :
    Orthonormal ℂ (fun p : (Fin (d + 1) × Fin (d + 1)) × Fin 2 ↦
      coupledKet d p.1.1 p.1.2 p.2) := by
  rw [orthonormal_iff_ite]; intro ⟨⟨nx₁, ny₁⟩, s₁⟩ ⟨⟨nx₂, ny₂⟩, s₂⟩
  simp [Prod.ext_iff, and_assoc]
/-- Tensor-product lift $A \otimes I_{d+1} \otimes I_2$ of an $x$-mode matrix $A$. -/
noncomputable def liftXOp (d : ℕ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    FiniteTwoDimJCMOp d :=
  (A ⊗ₖ (1 : Matrix _ _ ℂ)) ⊗ₖ (1 : Matrix _ _ ℂ)
/-- Definitional expansion of `liftXOp`. -/
lemma liftXOp_def (d : ℕ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    liftXOp d A = (A ⊗ₖ (1 : Matrix _ _ ℂ)) ⊗ₖ (1 : Matrix _ _ ℂ) := by rfl
/-- Entrywise evaluation of `liftXOp`. -/
@[simp, grind =] lemma liftXOp_apply (d : ℕ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    liftXOp d A i j = if i.1.2 = j.1.2 ∧ i.2 = j.2 then A i.1.1 j.1.1 else 0 := by
  by_cases h1 : i.1.2 = j.1.2 <;> by_cases h2 : i.2 = j.2 <;>
    simp [liftXOp_def, Matrix.one_apply, h1, h2]
/-- Tensor-product lift $I_{d+1} \otimes B \otimes I_2$ of a $y$-mode matrix $B$. -/
noncomputable def liftYOp (d : ℕ) (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    FiniteTwoDimJCMOp d :=
  ((1 : Matrix _ _ ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix _ _ ℂ)
/-- Definitional expansion of `liftYOp`. -/
lemma liftYOp_def (d : ℕ) (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    liftYOp d B = ((1 : Matrix _ _ ℂ) ⊗ₖ B) ⊗ₖ (1 : Matrix _ _ ℂ) := by rfl
/-- Entrywise evaluation of `liftYOp`. -/
@[simp, grind =] lemma liftYOp_apply (d : ℕ) (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    liftYOp d B i j = if i.1.1 = j.1.1 ∧ i.2 = j.2 then B i.1.2 j.1.2 else 0 := by
  by_cases h1 : i.1.1 = j.1.1 <;> by_cases h2 : i.2 = j.2 <;>
    simp [liftYOp_def, Matrix.one_apply, h1, h2]
/-- Tensor-product lift $I_{(d+1)^2} \otimes S$ of an atomic $2 \times 2$ matrix $S$. -/
noncomputable def liftAtomOp (d : ℕ) (S : Matrix (Fin 2) (Fin 2) ℂ) : FiniteTwoDimJCMOp d :=
  (1 : Matrix _ _ ℂ) ⊗ₖ S
/-- Definitional expansion of `liftAtomOp`. -/
lemma liftAtomOp_def (d : ℕ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    liftAtomOp d S = (1 : Matrix _ _ ℂ) ⊗ₖ S := by rfl
/-- Entrywise evaluation of `liftAtomOp`. -/
@[simp, grind =] lemma liftAtomOp_apply (d : ℕ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    liftAtomOp d S i j = if i.1 = j.1 then S i.2 j.2 else 0 := by
  by_cases h1 : i.1 = j.1 <;> simp [liftAtomOp_def, Matrix.one_apply, h1]
/-- `liftXOp d` preserves multiplication. -/
lemma liftXOp_mul (d : ℕ) (A₁ A₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    liftXOp d (A₁ * A₂) = liftXOp d A₁ * liftXOp d A₂ := by
  simp only [liftXOp_def, ← mul_kronecker_mul, Matrix.mul_one]
/-- `liftXOp d` commutes with conjugate transpose. -/
lemma conjTranspose_liftXOp (d : ℕ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    (liftXOp d A)ᴴ = liftXOp d Aᴴ := by simp [liftXOp_def, conjTranspose_kronecker]
/-- `liftXOp d` preserves Hermiticity. -/
theorem isHermitian_liftXOp {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hA : A.IsHermitian) : (liftXOp d A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_liftXOp, hA.eq]
/-- `liftYOp d` preserves multiplication. -/
lemma liftYOp_mul (d : ℕ) (B₁ B₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    liftYOp d (B₁ * B₂) = liftYOp d B₁ * liftYOp d B₂ := by
  simp only [liftYOp_def, ← mul_kronecker_mul, Matrix.mul_one]
/-- `liftYOp d` commutes with conjugate transpose. -/
lemma conjTranspose_liftYOp (d : ℕ) (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    (liftYOp d B)ᴴ = liftYOp d Bᴴ := by simp [liftYOp_def, conjTranspose_kronecker]
/-- `liftYOp d` preserves Hermiticity. -/
theorem isHermitian_liftYOp {d : ℕ} {B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hB : B.IsHermitian) : (liftYOp d B).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_liftYOp, hB.eq]
/-- `liftAtomOp d` commutes with conjugate transpose. -/
lemma conjTranspose_liftAtomOp (d : ℕ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (liftAtomOp d S)ᴴ = liftAtomOp d Sᴴ := by simp [liftAtomOp_def, conjTranspose_kronecker]
/-- `liftAtomOp d` preserves Hermiticity. -/
theorem isHermitian_liftAtomOp {d : ℕ} {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.IsHermitian) : (liftAtomOp d S).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_liftAtomOp, hS.eq]
/-- Lifted $x$-mode operators commute with lifted $y$-mode operators. -/
theorem liftXOp_comm_liftYOp (d : ℕ) (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :
    liftXOp d A * liftYOp d B = liftYOp d B * liftXOp d A := by
  simp only [liftXOp_def, liftYOp_def, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
/-- Lifted $x$-mode operators commute with lifted atomic operators. -/
theorem liftXOp_comm_liftAtomOp (d : ℕ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    liftXOp d A * liftAtomOp d S = liftAtomOp d S * liftXOp d A := by
  simp only [liftXOp_def, liftAtomOp_def, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
/-- Lifted $y$-mode operators commute with lifted atomic operators. -/
theorem liftYOp_comm_liftAtomOp (d : ℕ) (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    liftYOp d B * liftAtomOp d S = liftAtomOp d S * liftYOp d B := by
  simp only [liftYOp_def, liftAtomOp_def, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private lemma toEuclideanLin_coupledKet_ofLp (d : ℕ) (M : FiniteTwoDimJCMOp d)
    (nx ny : Fin (d + 1)) (s : Fin 2) (k : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (M.toEuclideanLin (coupledKet d nx ny s)).ofLp k = M k ((nx, ny), s) := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]; simp [coupledKet_apply]

private lemma diagonal_toEuclideanLin_coupledKet (d : ℕ)
    (f : (Fin (d + 1) × Fin (d + 1)) × Fin 2 → ℂ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    (Matrix.diagonal f).toEuclideanLin (coupledKet d nx ny s) =
      f ((nx, ny), s) • coupledKet d nx ny s := by
  ext ⟨⟨kx, ky⟩, ks⟩; rw [toEuclideanLin_coupledKet_ofLp, Matrix.diagonal_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, coupledKet_apply]; split_ifs with h <;> simp [h]

/-- Action of a lifted $x$-mode operator on a coupled basis ket. -/
theorem liftXOp_toEuclideanLin_coupledKet (d : ℕ)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    (liftXOp d A).toEuclideanLin (coupledKet d nx ny s) =
      ∑ ix : Fin (d + 1), A ix nx • coupledKet d ix ny s := by
  ext ⟨⟨kx, ky⟩, ks⟩; rw [toEuclideanLin_coupledKet_ofLp, liftXOp_apply, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    coupledKet_apply, Prod.ext_iff, and_assoc, mul_ite, mul_one, mul_zero]
  by_cases h1 : ky = ny <;> by_cases h2 : ks = s <;> simp [h1, h2]
/-- Action of a lifted $y$-mode operator on a coupled basis ket. -/
theorem liftYOp_toEuclideanLin_coupledKet (d : ℕ)
    (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    (liftYOp d B).toEuclideanLin (coupledKet d nx ny s) =
      ∑ iy : Fin (d + 1), B iy ny • coupledKet d nx iy s := by
  ext ⟨⟨kx, ky⟩, ks⟩; rw [toEuclideanLin_coupledKet_ofLp, liftYOp_apply, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    coupledKet_apply, Prod.ext_iff, and_assoc, mul_ite, mul_one, mul_zero]
  by_cases h1 : kx = nx <;> by_cases h2 : ks = s <;> simp [h1, h2]
/-- Action of a lifted atomic operator on a coupled basis ket. -/
theorem liftAtomOp_toEuclideanLin_coupledKet (d : ℕ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (nx ny : Fin (d + 1)) (s : Fin 2) :
    (liftAtomOp d S).toEuclideanLin (coupledKet d nx ny s) =
      ∑ ks : Fin 2, S ks s • coupledKet d nx ny ks := by
  ext ⟨⟨kx, ky⟩, ks⟩; rw [toEuclideanLin_coupledKet_ofLp, liftAtomOp_apply, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    coupledKet_apply, Prod.ext_iff, and_assoc, mul_ite, mul_one, mul_zero]
  by_cases h1 : kx = nx <;> by_cases h2 : ky = ny <;> simp [h1, h2]

/-- Diagonal normal form of $\hat{J}_+\hat{J}_-$. -/
theorem spinPlus_mul_spinMinus_eq_diagonal (d : ℕ) :
    spinPlus d * spinMinus d =
      Matrix.diagonal fun n : Fin (d + 1) ↦ (n : ℂ) * ((d : ℂ) - (n : ℂ) + 1) := by
  ext i k; rw [Matrix.mul_apply, Matrix.diagonal_apply]; by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]; cases hi : (i : ℕ) with
    | zero => simp [spinPlus_apply, hi]
    | succ m =>
      have hmd : m ≤ d := by have := i.isLt; omega
      rw [Fintype.sum_eq_single ⟨m, by omega⟩]
      · simp only [spinPlus_apply, spinMinus_apply, hi, ↓reduceIte]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Nat.cast_sub hmd]
        push_cast; ring
      · intro x hx; simp [spinPlus_apply, show (i : ℕ) ≠ (x : ℕ) + 1 from
          fun _ ↦ hx (Fin.ext (by simp; omega))]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik]; exact Finset.sum_eq_zero fun x _ ↦ by
      simp only [spinPlus_apply, spinMinus_apply]
      split_ifs <;> first | exact absurd (Fin.ext (by omega)) hik | simp

private lemma sum_spinPlus_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : ℕ) (n : Fin (d + 1)) (f : Fin (d + 1) → V) :
    ∑ i : Fin (d + 1), spinPlus d i n • f i = if h : (n : ℕ) < d then
      (Real.sqrt (((n : ℝ) + 1) * ((d - (n : ℕ) : ℕ) : ℝ)) : ℂ) •
        f ⟨(n : ℕ) + 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨(n : ℕ) + 1, by omega⟩]; · simp [spinPlus_apply]
    · intro i hi; simp [spinPlus_apply, show (i : ℕ) ≠ (n : ℕ) + 1 from
        fun h' ↦ hi (Fin.ext (by simp [h']))]
  · exact Finset.sum_eq_zero fun i _ ↦ by
      simp [spinPlus_apply, show (i : ℕ) ≠ (n : ℕ) + 1 by have := i.isLt; omega]

private lemma sum_spinMinus_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : ℕ) (n : Fin (d + 1)) (f : Fin (d + 1) → V) :
    ∑ i : Fin (d + 1), spinMinus d i n • f i = if h : 0 < (n : ℕ) then
      (Real.sqrt ((n : ℝ) * ((d - (n : ℕ) + 1 : ℕ) : ℝ)) : ℂ) •
        f ⟨(n : ℕ) - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨(n : ℕ) - 1, by omega⟩]
    · simp [spinMinus_apply, show ((n : ℕ) - 1) + 1 = n by omega,
        show d - ((n : ℕ) - 1) = d - n + 1 by have := n.isLt; omega,
        show (((n : ℕ) - 1 : ℕ) : ℝ) + 1 = n by rw [Nat.cast_sub h]; simp]
    · intro i hi; simp [spinMinus_apply, show (i : ℕ) + 1 ≠ (n : ℕ) from
        fun _ ↦ hi (Fin.ext (by simp; omega))]
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [spinMinus_apply, show (i : ℕ) + 1 ≠ n by omega]

/-- Action of lifted $\hat{J}_+$ in the $x$-mode on a coupled basis ket. -/
theorem liftXOp_spinPlus_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    (liftXOp d (spinPlus d)).toEuclideanLin (coupledKet d nx ny s) = if h : (nx : ℕ) < d then
      (Real.sqrt (((nx : ℝ) + 1) * ((d - (nx : ℕ) : ℕ) : ℝ)) : ℂ) •
        coupledKet d ⟨(nx : ℕ) + 1, by omega⟩ ny s else 0 := by
  rw [liftXOp_toEuclideanLin_coupledKet, sum_spinPlus_smul]
/-- Action of lifted $\hat{J}_+$ in the $y$-mode on a coupled basis ket. -/
theorem liftYOp_spinPlus_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    (liftYOp d (spinPlus d)).toEuclideanLin (coupledKet d nx ny s) = if h : (ny : ℕ) < d then
      (Real.sqrt (((ny : ℝ) + 1) * ((d - (ny : ℕ) : ℕ) : ℝ)) : ℂ) •
        coupledKet d nx ⟨(ny : ℕ) + 1, by omega⟩ s else 0 := by
  rw [liftYOp_toEuclideanLin_coupledKet, sum_spinPlus_smul]
/-- Action of lifted $\hat{J}_-$ in the $x$-mode on a coupled basis ket. -/
theorem liftXOp_spinMinus_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    (liftXOp d (spinMinus d)).toEuclideanLin (coupledKet d nx ny s) = if h : 0 < (nx : ℕ) then
      (Real.sqrt ((nx : ℝ) * ((d - (nx : ℕ) + 1 : ℕ) : ℝ)) : ℂ) •
        coupledKet d ⟨(nx : ℕ) - 1, by omega⟩ ny s else 0 := by
  rw [liftXOp_toEuclideanLin_coupledKet, sum_spinMinus_smul]
/-- Action of lifted $\hat{J}_-$ in the $y$-mode on a coupled basis ket. -/
theorem liftYOp_spinMinus_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) (s : Fin 2) :
    (liftYOp d (spinMinus d)).toEuclideanLin (coupledKet d nx ny s) = if h : 0 < (ny : ℕ) then
      (Real.sqrt ((ny : ℝ) * ((d - (ny : ℕ) + 1 : ℕ) : ℝ)) : ℂ) •
        coupledKet d nx ⟨(ny : ℕ) - 1, by omega⟩ s else 0 := by
  rw [liftYOp_toEuclideanLin_coupledKet, sum_spinMinus_smul]

end TensorLifts

/-! ### 3. Finite 2D Jaynes–Cummings Hamiltonian -/

section FiniteHamiltonian

/-- Free part $\frac{\omega_x}{d}\hat{J}_{x+}\hat{J}_{x-} +
\frac{\omega_y}{d}\hat{J}_{y+}\hat{J}_{y-} + \frac{\Omega_a}{2}\hat{\sigma}_z$. -/
noncomputable def free2JCHam (d : ℕ) (ωx ωy Ωa : ℝ) : FiniteTwoDimJCMOp d :=
  ((ωx / d : ℝ) : ℂ) • liftXOp d (spinPlus d * spinMinus d) +
    ((ωy / d : ℝ) : ℂ) • liftYOp d (spinPlus d * spinMinus d) +
    ((Ωa / 2 : ℝ) : ℂ) • liftAtomOp d sigmaZ
/-- Definitional expansion of `free2JCHam`. -/
lemma free2JCHam_def (d : ℕ) (ωx ωy Ωa : ℝ) : free2JCHam d ωx ωy Ωa =
    ((ωx / d : ℝ) : ℂ) • liftXOp d (spinPlus d * spinMinus d) +
      ((ωy / d : ℝ) : ℂ) • liftYOp d (spinPlus d * spinMinus d) +
      ((Ωa / 2 : ℝ) : ℂ) • liftAtomOp d sigmaZ := by rfl
/-- Interaction part $\frac{g_x}{\sqrt{d}}(\hat{J}_{x+}\hat{\sigma}_- +
\hat{J}_{x-}\hat{\sigma}_+) + \frac{g_y}{\sqrt{d}}(\hat{J}_{y+}\hat{\sigma}_- +
\hat{J}_{y-}\hat{\sigma}_+)$. -/
noncomputable def int2JCHam (d : ℕ) (gx gy : ℝ) : FiniteTwoDimJCMOp d :=
  ((gx / Real.sqrt d : ℝ) : ℂ) • (liftXOp d (spinPlus d) * liftAtomOp d sigmaMinus +
      liftXOp d (spinMinus d) * liftAtomOp d sigmaPlus) +
    ((gy / Real.sqrt d : ℝ) : ℂ) • (liftYOp d (spinPlus d) * liftAtomOp d sigmaMinus +
      liftYOp d (spinMinus d) * liftAtomOp d sigmaPlus)
/-- Definitional expansion of `int2JCHam`. -/
lemma int2JCHam_def (d : ℕ) (gx gy : ℝ) : int2JCHam d gx gy =
    ((gx / Real.sqrt d : ℝ) : ℂ) • (liftXOp d (spinPlus d) * liftAtomOp d sigmaMinus +
        liftXOp d (spinMinus d) * liftAtomOp d sigmaPlus) +
      ((gy / Real.sqrt d : ℝ) : ℂ) • (liftYOp d (spinPlus d) * liftAtomOp d sigmaMinus +
        liftYOp d (spinMinus d) * liftAtomOp d sigmaPlus) := by rfl
/-- Full finite two-dimensional Jaynes–Cummings Hamiltonian. -/
noncomputable def finite2JCHam (d : ℕ) (ωx ωy Ωa gx gy : ℝ) : FiniteTwoDimJCMOp d :=
  free2JCHam d ωx ωy Ωa + int2JCHam d gx gy
/-- Definitional expansion of `finite2JCHam`. -/
lemma finite2JCHam_def (d : ℕ) (ωx ωy Ωa gx gy : ℝ) :
    finite2JCHam d ωx ωy Ωa gx gy = free2JCHam d ωx ωy Ωa + int2JCHam d gx gy := by rfl

private lemma free2JCHam_eq_diagonal (d : ℕ) (ωx ωy Ωa : ℝ) :
    free2JCHam d ωx ωy Ωa = Matrix.diagonal fun p : (Fin (d + 1) × Fin (d + 1)) × Fin 2 ↦
      ((ωx / d : ℝ) : ℂ) * ((p.1.1 : ℂ) * ((d : ℂ) - (p.1.1 : ℂ) + 1)) +
        ((ωy / d : ℝ) : ℂ) * ((p.1.2 : ℂ) * ((d : ℂ) - (p.1.2 : ℂ) + 1)) +
        ((Ωa / 2 : ℝ) : ℂ) * (if p.2 = 0 then 1 else -1) := by
  ext ⟨⟨ix, iy⟩, is⟩ ⟨⟨jx, jy⟩, js⟩; rw [free2JCHam_def, spinPlus_mul_spinMinus_eq_diagonal]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, liftXOp_apply,
    liftYOp_apply, liftAtomOp_apply, sigmaZ_apply, smul_eq_mul, Prod.ext_iff]
  fin_cases is <;> fin_cases js <;>
    by_cases hx : ix = jx <;> by_cases hy : iy = jy <;> simp [hx, hy]

/-- `free2JCHam` is Hermitian for all real parameters. -/
theorem isHermitian_free2JCHam (d : ℕ) (ωx ωy Ωa : ℝ) :
    (free2JCHam d ωx ωy Ωa).IsHermitian := by
  rw [Matrix.IsHermitian, free2JCHam_eq_diagonal, Matrix.diagonal_conjTranspose]
  congr 1; ext ⟨⟨nx, ny⟩, s⟩; fin_cases s <;> simp [Complex.conj_ofReal]
/-- `int2JCHam` is Hermitian for all real couplings. -/
theorem isHermitian_int2JCHam (d : ℕ) (gx gy : ℝ) : (int2JCHam d gx gy).IsHermitian := by
  have hpair (M : FiniteTwoDimJCMOp d) (r : ℝ)
      (hc : M * liftAtomOp d sigmaMinus = liftAtomOp d sigmaMinus * M) :
      ((r : ℂ) • (M * liftAtomOp d sigmaMinus + Mᴴ * liftAtomOp d sigmaPlus)).IsHermitian := by
    have h1 : liftAtomOp d sigmaPlus * Mᴴ = Mᴴ * liftAtomOp d sigmaPlus := by
      simpa [conjTranspose_liftAtomOp] using congrArg Matrix.conjTranspose hc
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      conjTranspose_liftAtomOp, conjTranspose_sigmaMinus, conjTranspose_sigmaPlus,
      Matrix.conjTranspose_conjTranspose, h1, ← hc, add_comm]
  rw [int2JCHam_def]; refine Matrix.IsHermitian.add ?_ ?_
  · rw [← conjTranspose_spinPlus, ← conjTranspose_liftXOp]
    exact hpair (liftXOp d (spinPlus d)) _ (liftXOp_comm_liftAtomOp d _ _)
  · rw [← conjTranspose_spinPlus, ← conjTranspose_liftYOp]
    exact hpair (liftYOp d (spinPlus d)) _ (liftYOp_comm_liftAtomOp d _ _)
/-- `finite2JCHam` is Hermitian for all real parameters. -/
theorem isHermitian_finite2JCHam (d : ℕ) (ωx ωy Ωa gx gy : ℝ) :
    (finite2JCHam d ωx ωy Ωa gx gy).IsHermitian :=
  (isHermitian_free2JCHam d ωx ωy Ωa).add (isHermitian_int2JCHam d gx gy)

private lemma toEuclideanLin_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M N : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  change (M * N).toLpLin 2 2 v = M.toLpLin 2 2 (N.toLpLin 2 2 v)
  rw [Matrix.toLpLin_mul (q := 2), LinearMap.comp_apply]

private lemma liftAtomOp_sigma_coupledKet (d : ℕ) (nx ny : Fin (d + 1)) :
    (liftAtomOp d sigmaPlus).toEuclideanLin (coupledKet d nx ny atomExcited) = 0 ∧
    (liftAtomOp d sigmaMinus).toEuclideanLin (coupledKet d nx ny atomExcited) =
      coupledKet d nx ny atomGround ∧
    (liftAtomOp d sigmaPlus).toEuclideanLin (coupledKet d nx ny atomGround) =
      coupledKet d nx ny atomExcited ∧
    (liftAtomOp d sigmaMinus).toEuclideanLin (coupledKet d nx ny atomGround) = 0 := by
  simp [liftAtomOp_toEuclideanLin_coupledKet]

/-- Action of `finite2JCHam` on an excited coupled basis ket. -/
theorem finite2JCHam_toEuclideanLin_coupledKet_atomExcited (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (nx ny : Fin (d + 1)) :
    (finite2JCHam d ωx ωy Ωa gx gy).toEuclideanLin (coupledKet d nx ny atomExcited) =
      (((ωx / d : ℝ) : ℂ) * ((nx : ℂ) * ((d : ℂ) - (nx : ℂ) + 1)) +
        ((ωy / d : ℝ) : ℂ) * ((ny : ℂ) * ((d : ℂ) - (ny : ℂ) + 1)) +
        ((Ωa / 2 : ℝ) : ℂ)) • coupledKet d nx ny atomExcited +
      ((if hnx : (nx : ℕ) < d then (((gx / Real.sqrt d : ℝ) : ℂ) *
        (Real.sqrt (((nx : ℝ) + 1) * ((d - (nx : ℕ) : ℕ) : ℝ)) : ℂ)) •
        coupledKet d ⟨(nx : ℕ) + 1, by omega⟩ ny atomGround else 0) +
      (if hny : (ny : ℕ) < d then (((gy / Real.sqrt d : ℝ) : ℂ) *
        (Real.sqrt (((ny : ℝ) + 1) * ((d - (ny : ℕ) : ℕ) : ℝ)) : ℂ)) •
        coupledKet d nx ⟨(ny : ℕ) + 1, by omega⟩ atomGround else 0)) := by
  obtain ⟨hp, hm, _, _⟩ := liftAtomOp_sigma_coupledKet d nx ny
  rw [finite2JCHam_def, map_add, LinearMap.add_apply, free2JCHam_eq_diagonal,
    diagonal_toEuclideanLin_coupledKet, int2JCHam_def]
  simp only [↓reduceIte, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    toEuclideanLin_mul_apply, hp, hm, map_zero, add_zero, liftXOp_spinPlus_coupledKet,
    liftYOp_spinPlus_coupledKet]
  congr 1 <;> [simp; congr 1 <;> split_ifs <;> simp [smul_smul]]
/-- Action of `finite2JCHam` on a ground coupled basis ket. -/
theorem finite2JCHam_toEuclideanLin_coupledKet_atomGround (d : ℕ) (ωx ωy Ωa gx gy : ℝ)
    (nx ny : Fin (d + 1)) :
    (finite2JCHam d ωx ωy Ωa gx gy).toEuclideanLin (coupledKet d nx ny atomGround) =
      (((ωx / d : ℝ) : ℂ) * ((nx : ℂ) * ((d : ℂ) - (nx : ℂ) + 1)) +
        ((ωy / d : ℝ) : ℂ) * ((ny : ℂ) * ((d : ℂ) - (ny : ℂ) + 1)) -
        ((Ωa / 2 : ℝ) : ℂ)) • coupledKet d nx ny atomGround +
      ((if hnx : 0 < (nx : ℕ) then (((gx / Real.sqrt d : ℝ) : ℂ) *
        (Real.sqrt ((nx : ℝ) * ((d - (nx : ℕ) + 1 : ℕ) : ℝ)) : ℂ)) •
        coupledKet d ⟨(nx : ℕ) - 1, by omega⟩ ny atomExcited else 0) +
      (if hny : 0 < (ny : ℕ) then (((gy / Real.sqrt d : ℝ) : ℂ) *
        (Real.sqrt ((ny : ℝ) * ((d - (ny : ℕ) + 1 : ℕ) : ℝ)) : ℂ)) •
        coupledKet d nx ⟨(ny : ℕ) - 1, by omega⟩ atomExcited else 0)) := by
  obtain ⟨_, _, hp, hm⟩ := liftAtomOp_sigma_coupledKet d nx ny
  rw [finite2JCHam_def, map_add, LinearMap.add_apply, free2JCHam_eq_diagonal,
    diagonal_toEuclideanLin_coupledKet, int2JCHam_def]
  simp only [atomGround_ne_atomExcited, ↓reduceIte, mul_neg, mul_one, sub_eq_add_neg,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_mul_apply,
    hp, hm, map_zero, zero_add, liftXOp_spinMinus_coupledKet, liftYOp_spinMinus_coupledKet]
  congr 1; congr 1 <;> split_ifs <;> simp [smul_smul]

end FiniteHamiltonian

/-! ### 4. Conserved Total Excitation Operator and Sector Invariance -/

section ExcitationConservation

/-- Conserved total excitation number operator
$\hat{\mathcal{N}} = \hat{n}_x + \hat{n}_y + \frac{1}{2}(1 + \hat{\sigma}_z)$. -/
noncomputable def totalExcitationOp (d : ℕ) : FiniteTwoDimJCMOp d :=
  liftXOp d (modeNumberOp d) + liftYOp d (modeNumberOp d) +
    (1 / 2 : ℂ) • (1 + liftAtomOp d sigmaZ)
/-- Definitional expansion of `totalExcitationOp`. -/
lemma totalExcitationOp_def (d : ℕ) :
    totalExcitationOp d = liftXOp d (modeNumberOp d) + liftYOp d (modeNumberOp d) +
      (1 / 2 : ℂ) • (1 + liftAtomOp d sigmaZ) := by rfl

private lemma totalExcitationOp_eq_diagonal (d : ℕ) :
    totalExcitationOp d = Matrix.diagonal fun p : (Fin (d + 1) × Fin (d + 1)) × Fin 2 ↦
      (p.1.1 : ℂ) + (p.1.2 : ℂ) + if p.2 = 0 then 1 else 0 := by
  ext ⟨⟨ix, iy⟩, is⟩ ⟨⟨jx, jy⟩, js⟩; rw [totalExcitationOp_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    liftXOp_apply, liftYOp_apply, liftAtomOp_apply, modeNumberOp_eq_diagonal, sigmaZ_apply,
    smul_eq_mul, Prod.ext_iff]
  fin_cases is <;> fin_cases js <;>
    by_cases hx : ix = jx <;> by_cases hy : iy = jy <;> simp [hx, hy]; ring

/-- `totalExcitationOp` is Hermitian. -/
theorem isHermitian_totalExcitationOp (d : ℕ) : (totalExcitationOp d).IsHermitian := by
  rw [Matrix.IsHermitian, totalExcitationOp_eq_diagonal, Matrix.diagonal_conjTranspose]
  congr 1; ext ⟨⟨nx, ny⟩, s⟩; fin_cases s <;> simp
/-- Eigenvalue equation $\hat{\mathcal{N}}\ket{j, n_x, n_y, e} =
(n_x + n_y + 1)\ket{j, n_x, n_y, e}$. -/
theorem totalExcitationOp_toEuclideanLin_coupledKet_atomExcited (d : ℕ) (nx ny : Fin (d + 1)) :
    (totalExcitationOp d).toEuclideanLin (coupledKet d nx ny atomExcited) =
      (((nx : ℕ) + (ny : ℕ) + 1 : ℕ) : ℂ) • coupledKet d nx ny atomExcited := by
  rw [totalExcitationOp_eq_diagonal, diagonal_toEuclideanLin_coupledKet]; simp [add_assoc]
/-- Eigenvalue equation $\hat{\mathcal{N}}\ket{j, n_x, n_y, g} =
(n_x + n_y)\ket{j, n_x, n_y, g}$. -/
theorem totalExcitationOp_toEuclideanLin_coupledKet_atomGround (d : ℕ) (nx ny : Fin (d + 1)) :
    (totalExcitationOp d).toEuclideanLin (coupledKet d nx ny atomGround) =
      (((nx : ℕ) + (ny : ℕ) : ℕ) : ℂ) • coupledKet d nx ny atomGround := by
  rw [totalExcitationOp_eq_diagonal, diagonal_toEuclideanLin_coupledKet]; simp
/-- The free Hamiltonian commutes with the total excitation operator. -/
theorem free2JCHam_comm_totalExcitationOp (d : ℕ) (ωx ωy Ωa : ℝ) :
    free2JCHam d ωx ωy Ωa * totalExcitationOp d -
      totalExcitationOp d * free2JCHam d ωx ωy Ωa = 0 := by
  rw [free2JCHam_eq_diagonal, totalExcitationOp_eq_diagonal]; ext i j; simp [mul_comm]

private lemma mul_liftAtomOp_apply (d : ℕ) (M : FiniteTwoDimJCMOp d)
    (hM : ∀ a b, a.2 ≠ b.2 → M a b = 0) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : (Fin (d + 1) × Fin (d + 1)) × Fin 2) :
    (M * liftAtomOp d S) i j = M i (j.1, i.2) * S i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (j.1, i.2) fun k hk ↦ by
    by_cases h1 : k.1 = j.1
    · simp [hM i k fun h2 ↦ hk (Prod.ext h1 h2.symm)]
    · simp [h1]]
  simp

private lemma diag_comm_of {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ν : ι → ℂ) (h : ∀ i j, M i j ≠ 0 → ν i = ν j) :
    M * Matrix.diagonal ν = Matrix.diagonal ν * M := by
  ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hm : M i j = 0 <;> [simp [hm]; rw [h i j hm, mul_comm]]

/-- The interaction Hamiltonian commutes with the total excitation operator. -/
theorem int2JCHam_comm_totalExcitationOp (d : ℕ) (gx gy : ℝ) :
    int2JCHam d gx gy * totalExcitationOp d -
      totalExcitationOp d * int2JCHam d gx gy = 0 := by
  have hX (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) a b :
      (liftXOp d A * liftAtomOp d S) a b =
        if a.1.2 = b.1.2 then A a.1.1 b.1.1 * S a.2 b.2 else 0 := by
    rw [mul_liftAtomOp_apply _ _ (fun _ _ h ↦ by simp [h])]; simp
  have hY (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (S : Matrix (Fin 2) (Fin 2) ℂ) a b :
      (liftYOp d B * liftAtomOp d S) a b =
        if a.1.1 = b.1.1 then B a.1.2 b.1.2 * S a.2 b.2 else 0 := by
    rw [mul_liftAtomOp_apply _ _ (fun _ _ h ↦ by simp [h])]; simp
  rw [totalExcitationOp_eq_diagonal, sub_eq_zero]
  refine diag_comm_of (int2JCHam d gx gy) _ fun i j hne ↦ ?_
  rcases i with ⟨⟨ix, iy⟩, is⟩; rcases j with ⟨⟨jx, jy⟩, js⟩; rw [int2JCHam_def] at hne
  simp only [Matrix.add_apply, Matrix.smul_apply, hX, hY, spinPlus_apply, spinMinus_apply,
    smul_eq_mul] at hne
  fin_cases is <;> fin_cases js <;>
    first | (simp [sigmaPlus_apply, sigmaMinus_apply] at hne; done) |
      (simp only [Fin.isValue, sigmaPlus_apply, sigmaMinus_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, and_self, ↓reduceIte, mul_one, mul_zero, add_zero] at hne ⊢
       simp only [Fin.ext_iff] at hne
       split_ifs at hne <;> first | (simp at hne; done) | (norm_cast; first | done | omega))

/-- Conservation law $[\hat{\mathcal{H}}_{\mathrm{2JC}}, \hat{\mathcal{N}}] = 0$. -/
theorem finite2JCHam_comm_totalExcitationOp (d : ℕ) (ωx ωy Ωa gx gy : ℝ) :
    finite2JCHam d ωx ωy Ωa gx gy * totalExcitationOp d -
      totalExcitationOp d * finite2JCHam d ωx ωy Ωa gx gy = 0 := by
  rw [finite2JCHam_def, Matrix.add_mul, Matrix.mul_add,
    sub_eq_zero.mp (free2JCHam_comm_totalExcitationOp d ωx ωy Ωa),
    sub_eq_zero.mp (int2JCHam_comm_totalExcitationOp d gx gy), sub_self]

/-- The $N$-excitation eigenspace of `totalExcitationOp d` in `FiniteTwoDimJCMSpace d`. -/
noncomputable def excitationSector (d N : ℕ) : Submodule ℂ (FiniteTwoDimJCMSpace d) :=
  LinearMap.ker ((totalExcitationOp d).toEuclideanLin - (N : ℂ) • LinearMap.id)
/-- Definitional expansion of `excitationSector`. -/
lemma excitationSector_def (d N : ℕ) : excitationSector d N =
    LinearMap.ker ((totalExcitationOp d).toEuclideanLin - (N : ℂ) • LinearMap.id) := by rfl
/-- Membership characterization for `excitationSector d N`. -/
@[simp, grind =] lemma mem_excitationSector_iff (d N : ℕ) (v : FiniteTwoDimJCMSpace d) :
    v ∈ excitationSector d N ↔ (totalExcitationOp d).toEuclideanLin v = (N : ℂ) • v := by
  simp [excitationSector_def, LinearMap.mem_ker, sub_eq_zero]
/-- An excited coupled ket $\ket{j, n_x, n_y, e}$ lies in the $(n_x + n_y + 1)$-sector. -/
lemma coupledKet_atomExcited_mem_excitationSector (d : ℕ) (nx ny : Fin (d + 1)) :
    coupledKet d nx ny atomExcited ∈ excitationSector d ((nx : ℕ) + (ny : ℕ) + 1) := by
  rw [mem_excitationSector_iff, totalExcitationOp_toEuclideanLin_coupledKet_atomExcited]
/-- A ground coupled ket $\ket{j, n_x, n_y, g}$ lies in the $(n_x + n_y)$-sector. -/
lemma coupledKet_atomGround_mem_excitationSector (d : ℕ) (nx ny : Fin (d + 1)) :
    coupledKet d nx ny atomGround ∈ excitationSector d ((nx : ℕ) + (ny : ℕ)) := by
  rw [mem_excitationSector_iff, totalExcitationOp_toEuclideanLin_coupledKet_atomGround]

private lemma mem_excitationSector_of_commute {d N : ℕ} (M : FiniteTwoDimJCMOp d)
    (hcomm : M * totalExcitationOp d - totalExcitationOp d * M = 0)
    {v : FiniteTwoDimJCMSpace d} (hv : v ∈ excitationSector d N) :
    M.toEuclideanLin v ∈ excitationSector d N := by
  rw [mem_excitationSector_iff] at hv ⊢
  simpa [toEuclideanLin_mul_apply, hv] using congrArg
    (fun A : FiniteTwoDimJCMOp d ↦ A.toEuclideanLin v) (sub_eq_zero.mp hcomm).symm

/-- Every excitation sector is invariant under `free2JCHam`. -/
theorem free2JCHam_maps_excitationSector (d N : ℕ) (ωx ωy Ωa : ℝ)
    {v : FiniteTwoDimJCMSpace d} (hv : v ∈ excitationSector d N) :
    (free2JCHam d ωx ωy Ωa).toEuclideanLin v ∈ excitationSector d N :=
  mem_excitationSector_of_commute _ (free2JCHam_comm_totalExcitationOp d ωx ωy Ωa) hv
/-- Every excitation sector is invariant under `int2JCHam`. -/
theorem int2JCHam_maps_excitationSector (d N : ℕ) (gx gy : ℝ)
    {v : FiniteTwoDimJCMSpace d} (hv : v ∈ excitationSector d N) :
    (int2JCHam d gx gy).toEuclideanLin v ∈ excitationSector d N :=
  mem_excitationSector_of_commute _ (int2JCHam_comm_totalExcitationOp d gx gy) hv
/-- Every excitation sector is invariant under `finite2JCHam`. -/
theorem finite2JCHam_maps_excitationSector (d N : ℕ) (ωx ωy Ωa gx gy : ℝ)
    {v : FiniteTwoDimJCMSpace d} (hv : v ∈ excitationSector d N) :
    (finite2JCHam d ωx ωy Ωa gx gy).toEuclideanLin v ∈ excitationSector d N :=
  mem_excitationSector_of_commute _ (finite2JCHam_comm_totalExcitationOp d ωx ωy Ωa gx gy) hv

end ExcitationConservation

/-! ### 5. Three-State Subspace, $N = 1$ Invariance, Case 2 Refutation, Overlap, Non-Vacuity -/

section ThreeStateSpanRefutation

/-- Three-state subspace $\mathrm{span}\{\ket{j,n_x,n_y,e}, \ket{j,n_x+1,n_y,g},
\ket{j,n_x,n_y+1,g}\}$ when $n_x + 1 \le d$ and $n_y + 1 \le d$ (and $\bot$ otherwise). -/
noncomputable def threeStateSpan (d nx ny : ℕ) : Submodule ℂ (FiniteTwoDimJCMSpace d) :=
  if h : nx + 1 ≤ d ∧ ny + 1 ≤ d then Submodule.span ℂ
    { coupledKet d ⟨nx, by omega⟩ ⟨ny, by omega⟩ atomExcited,
      coupledKet d ⟨nx + 1, by omega⟩ ⟨ny, by omega⟩ atomGround,
      coupledKet d ⟨nx, by omega⟩ ⟨ny + 1, by omega⟩ atomGround } else ⊥
/-- Definitional expansion of `threeStateSpan`. -/
lemma threeStateSpan_def (d nx ny : ℕ) : threeStateSpan d nx ny =
    if h : nx + 1 ≤ d ∧ ny + 1 ≤ d then Submodule.span ℂ
      { coupledKet d ⟨nx, by omega⟩ ⟨ny, by omega⟩ atomExcited,
        coupledKet d ⟨nx + 1, by omega⟩ ⟨ny, by omega⟩ atomGround,
        coupledKet d ⟨nx, by omega⟩ ⟨ny + 1, by omega⟩ atomGround } else ⊥ := by rfl
/-- Explicit spanning-set form of `threeStateSpan d nx ny` under valid bounds. -/
lemma threeStateSpan_eq_span {d nx ny : ℕ} (hnx : nx + 1 ≤ d) (hny : ny + 1 ≤ d) :
    threeStateSpan d nx ny = Submodule.span ℂ
      { coupledKet d ⟨nx, by omega⟩ ⟨ny, by omega⟩ atomExcited,
        coupledKet d ⟨nx + 1, by omega⟩ ⟨ny, by omega⟩ atomGround,
        coupledKet d ⟨nx, by omega⟩ ⟨ny + 1, by omega⟩ atomGround } := by
  rw [threeStateSpan_def]; split_ifs with h <;> [rfl; exact absurd ⟨hnx, hny⟩ h]
/-- Linear-combination membership characterization for `threeStateSpan d nx ny`. -/
lemma mem_threeStateSpan_iff {d nx ny : ℕ} (hnx : nx + 1 ≤ d) (hny : ny + 1 ≤ d)
    (v : FiniteTwoDimJCMSpace d) : v ∈ threeStateSpan d nx ny ↔ ∃ a b c : ℂ,
      v = a • coupledKet d ⟨nx, by omega⟩ ⟨ny, by omega⟩ atomExcited +
        b • coupledKet d ⟨nx + 1, by omega⟩ ⟨ny, by omega⟩ atomGround +
        c • coupledKet d ⟨nx, by omega⟩ ⟨ny + 1, by omega⟩ atomGround := by
  rw [threeStateSpan_eq_span hnx hny]; simp only [Submodule.mem_span_insert,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, _, ⟨b, _, ⟨c, rfl⟩, rfl⟩, rfl⟩; exact ⟨a, b, c, by abel⟩
  · rintro ⟨a, b, c, rfl⟩; exact ⟨a, _, ⟨b, _, ⟨c, rfl⟩, rfl⟩, by abel⟩
/-- Every valid three-state span lies inside the $(n_x + n_y + 1)$-excitation sector. -/
theorem threeStateSpan_le_excitationSector (d nx ny : ℕ) :
    threeStateSpan d nx ny ≤ excitationSector d (nx + ny + 1) := by
  rw [threeStateSpan_def]; split_ifs with h
  · rw [Submodule.span_le]; rintro v (rfl | rfl | rfl)
    · exact coupledKet_atomExcited_mem_excitationSector d ⟨nx, by omega⟩ ⟨ny, by omega⟩
    · simpa [show nx + 1 + ny = nx + ny + 1 by omega] using
        coupledKet_atomGround_mem_excitationSector d ⟨nx + 1, by omega⟩ ⟨ny, by omega⟩
    · simpa [show nx + (ny + 1) = nx + ny + 1 by omega] using
        coupledKet_atomGround_mem_excitationSector d ⟨nx, by omega⟩ ⟨ny + 1, by omega⟩
  · exact bot_le

/-- Positive $N = 1$ ($n = 0$) result: for every $d \ge 1$, the single-excitation three-state
subspace `threeStateSpan d 0 0` is invariant under `finite2JCHam`. -/
theorem oneExcitationSpan_invariant {d : ℕ} (hd : 1 ≤ d) (ωx ωy Ωa gx gy : ℝ) :
    ∀ v ∈ threeStateSpan d 0 0,
      (finite2JCHam d ωx ωy Ωa gx gy).toEuclideanLin v ∈ threeStateSpan d 0 0 := by
  change threeStateSpan d 0 0 ≤
    (threeStateSpan d 0 0).comap (finite2JCHam d ωx ωy Ωa gx gy).toEuclideanLin
  conv_lhs => rw [threeStateSpan_eq_span hd hd]
  rw [Submodule.span_le]; rintro v (rfl | rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_comap, mem_threeStateSpan_iff hd hd]
  · have hlt : ((⟨0, by omega⟩ : Fin (d + 1)) : ℕ) < d := by simp; omega
    rw [finite2JCHam_toEuclideanLin_coupledKet_atomExcited]; simp only [hlt, ↓reduceDIte]
    exact ⟨_, _, _, (add_assoc _ _ _).symm⟩
  · rw [finite2JCHam_toEuclideanLin_coupledKet_atomGround]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false, add_zero, Nat.add_sub_cancel]
    exact ⟨_, _, 0, by simp only [zero_smul, add_zero]; rw [add_comm]⟩
  · rw [finite2JCHam_toEuclideanLin_coupledKet_atomGround]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, lt_self_iff_false, zero_add]
    exact ⟨_, 0, _, by simp only [zero_smul, add_zero]; rw [add_comm]⟩

private lemma not_mem_threeStateSpan_of_excited {d nx ny : ℕ} (wx wy : ℕ)
    (hnx : nx + 1 ≤ d) (hny : ny + 1 ≤ d) (hwx : wx < d + 1) (hwy : wy < d + 1)
    (hneq : wx ≠ nx ∨ wy ≠ ny) {u : FiniteTwoDimJCMSpace d}
    (hne : ⟪coupledKet d ⟨wx, hwx⟩ ⟨wy, hwy⟩ atomExcited, u⟫_ℂ ≠ 0) :
    u ∉ threeStateSpan d nx ny := fun hu ↦ hne <| by
  rcases (mem_threeStateSpan_iff hnx hny u).mp hu with ⟨a, b, c, rfl⟩
  have h0 : ¬(wx = nx ∧ wy = ny) := fun ⟨hx, hy⟩ ↦ by omega
  simp [inner_add_right, inner_smul_right, h0]

private lemma coeff_sqrt_ne_zero {d m : ℕ} {g : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hg : g ≠ 0) :
    (((g / Real.sqrt d : ℝ) : ℂ) * (Real.sqrt ((m : ℝ) * ((d - m + 1 : ℕ) : ℝ)) : ℂ)) ≠ 0 := by
  rw [← Complex.ofReal_mul, Complex.ofReal_ne_zero]
  exact mul_ne_zero (div_ne_zero hg (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne')
    (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr (by omega)))).ne'

/-- Case 2 refutation of `\label{eig_span}` (`main.tex:194-196`): for every $d \ge 1$, all
frequencies $\omega_x, \omega_y, \Omega_a \in \mathbb{R}$, all nonzero couplings $g_x, g_y \ne 0$,
and all valid indices ($n_x + 1 \le d$, $n_y + 1 \le d$) with $1 \le n_x + n_y$, the three-state
subspace `threeStateSpan d nx ny` is not invariant under `finite2JCHam`. -/
theorem threeStateSpan_not_invariant {d nx ny : ℕ} (hd : 1 ≤ d)
    {ωx ωy Ωa gx gy : ℝ} (hgx : gx ≠ 0) (hgy : gy ≠ 0)
    (hnx : nx + 1 ≤ d) (hny : ny + 1 ≤ d) (hn : 1 ≤ nx + ny) :
    ∃ v ∈ threeStateSpan d nx ny,
      (finite2JCHam d ωx ωy Ωa gx gy).toEuclideanLin v ∉ threeStateSpan d nx ny := by
  by_cases hnx_pos : 1 ≤ nx
  · refine ⟨coupledKet d ⟨nx, by omega⟩ ⟨ny + 1, by omega⟩ atomGround,
      (mem_threeStateSpan_iff hnx hny _).mpr ⟨0, 0, 1, by simp⟩,
      not_mem_threeStateSpan_of_excited (nx - 1) (ny + 1) hnx hny (by omega) (by omega)
        (Or.inl (by omega)) ?_⟩
    have hnx' : 0 < ((⟨nx, by omega⟩ : Fin (d + 1)) : ℕ) := by simp; omega
    have hny' : 0 < ((⟨ny + 1, by omega⟩ : Fin (d + 1)) : ℕ) := by simp
    have hne1 : (⟨nx - 1, by omega⟩ : Fin (d + 1)) ≠ ⟨nx, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [finite2JCHam_toEuclideanLin_coupledKet_atomGround]
    simp only [hnx', hny', ↓reduceDIte, inner_add_right, inner_smul_right, inner_coupledKet,
      atomExcited_ne_atomGround, and_false, ↓reduceIte, mul_zero, zero_add, hne1, false_and,
      add_zero, mul_one, Nat.add_sub_cancel, and_self]
    exact coeff_sqrt_ne_zero hd hnx_pos hgx
  · have hny_pos : 1 ≤ ny := by omega
    refine ⟨coupledKet d ⟨nx + 1, by omega⟩ ⟨ny, by omega⟩ atomGround,
      (mem_threeStateSpan_iff hnx hny _).mpr ⟨0, 1, 0, by simp⟩,
      not_mem_threeStateSpan_of_excited (nx + 1) (ny - 1) hnx hny (by omega) (by omega)
        (Or.inr (by omega)) ?_⟩
    have hnx' : 0 < ((⟨nx + 1, by omega⟩ : Fin (d + 1)) : ℕ) := by simp
    have hny' : 0 < ((⟨ny, by omega⟩ : Fin (d + 1)) : ℕ) := by simp; omega
    have hne2 : (⟨nx + 1, by omega⟩ : Fin (d + 1)) ≠ ⟨nx, by omega⟩ := by simp [Fin.ext_iff]
    rw [finite2JCHam_toEuclideanLin_coupledKet_atomGround]
    simp only [hnx', hny', ↓reduceDIte, inner_add_right, inner_smul_right, inner_coupledKet,
      atomExcited_ne_atomGround, and_false, ↓reduceIte, mul_zero, zero_add, hne2, false_and,
      mul_one, Nat.add_sub_cancel, and_self]
    exact coeff_sqrt_ne_zero hd hny_pos hgy

/-- Indexed three-state ansatz family over pairs $(n_x, n_y)$ with $n_x + n_y = n$ and
$n_x + 1 \le d$, $n_y + 1 \le d$ (`main.tex:216-218`). -/
noncomputable def threeStateAnsatzFamily (d n : ℕ)
    (q : { p : ℕ × ℕ // p.1 + p.2 = n ∧ p.1 + 1 ≤ d ∧ p.2 + 1 ≤ d } × Fin 3) :
    FiniteTwoDimJCMSpace d :=
  if q.2 = 0 then coupledKet d ⟨q.1.1.1, by have := q.1.2; omega⟩
    ⟨q.1.1.2, by have := q.1.2; omega⟩ atomExcited
  else if q.2 = 1 then coupledKet d ⟨q.1.1.1 + 1, by have := q.1.2; omega⟩
    ⟨q.1.1.2, by have := q.1.2; omega⟩ atomGround
  else coupledKet d ⟨q.1.1.1, by have := q.1.2; omega⟩
    ⟨q.1.1.2 + 1, by have := q.1.2; omega⟩ atomGround
/-- Definitional expansion of `threeStateAnsatzFamily`. -/
lemma threeStateAnsatzFamily_def (d n : ℕ) : threeStateAnsatzFamily d n = fun q ↦
    if q.2 = 0 then coupledKet d ⟨q.1.1.1, by have := q.1.2; omega⟩
      ⟨q.1.1.2, by have := q.1.2; omega⟩ atomExcited
    else if q.2 = 1 then coupledKet d ⟨q.1.1.1 + 1, by have := q.1.2; omega⟩
      ⟨q.1.1.2, by have := q.1.2; omega⟩ atomGround
    else coupledKet d ⟨q.1.1.1, by have := q.1.2; omega⟩
      ⟨q.1.1.2 + 1, by have := q.1.2; omega⟩ atomGround := by rfl
/-- Evaluation of `threeStateAnsatzFamily` on `(p, k)`. -/
@[simp, grind =] lemma threeStateAnsatzFamily_apply (d n : ℕ)
    (p : { p : ℕ × ℕ // p.1 + p.2 = n ∧ p.1 + 1 ≤ d ∧ p.2 + 1 ≤ d }) (k : Fin 3) :
    threeStateAnsatzFamily d n (p, k) =
      if k = 0 then coupledKet d ⟨p.1.1, by have := p.2; omega⟩
        ⟨p.1.2, by have := p.2; omega⟩ atomExcited
      else if k = 1 then coupledKet d ⟨p.1.1 + 1, by have := p.2; omega⟩
        ⟨p.1.2, by have := p.2; omega⟩ atomGround
      else coupledKet d ⟨p.1.1, by have := p.2; omega⟩
        ⟨p.1.2 + 1, by have := p.2; omega⟩ atomGround := by rfl

/-- For $d \ge 2$ and $n = 1$, the indexed three-state ansatz family overlaps at
$\ket{j, 1, 1, g}$ (the $n_y + 1$ state of $(1, 0)$ equals the $n_x + 1$ state of $(0, 1)$),
hence is not linearly independent. -/
theorem threeState_ansatz_basis_overlap {d : ℕ} (hd : 2 ≤ d) :
    threeStateAnsatzFamily d 1 (⟨(1, 0), by omega⟩, 2) =
        coupledKet d ⟨1, by omega⟩ ⟨1, by omega⟩ atomGround ∧
      threeStateAnsatzFamily d 1 (⟨(0, 1), by omega⟩, 1) =
        coupledKet d ⟨1, by omega⟩ ⟨1, by omega⟩ atomGround ∧
      coupledKet d ⟨1, by omega⟩ ⟨1, by omega⟩ atomGround ∈
        threeStateSpan d 1 0 ⊓ threeStateSpan d 0 1 ∧
      ¬ LinearIndependent ℂ (threeStateAnsatzFamily d 1) := by
  refine ⟨by simp, by simp, ⟨(mem_threeStateSpan_iff (by omega) (by omega) _).mpr
    ⟨0, 0, 1, by simp⟩, (mem_threeStateSpan_iff (by omega) (by omega) _).mpr ⟨0, 1, 0, by simp⟩⟩,
    fun hli ↦ ?_⟩
  have heq : threeStateAnsatzFamily d 1 (⟨(1, 0), by omega⟩, 2) =
      threeStateAnsatzFamily d 1 (⟨(0, 1), by omega⟩, 1) := by simp
  exact (by decide : (2 : Fin 3) ≠ 1) (Prod.mk.inj (hli.injective heq)).2

/-- Joint non-vacuity witness for all standing hypotheses on `d = 2, (1, 0)` and
`d = 4, (1, 1)` with `ωx = ωy = Ωa = gx = gy = 1`. -/
theorem exists_standing_hypotheses_finite2JCM :
    (∃ d nx ny : ℕ, ∃ ωx ωy Ωa gx gy : ℝ,
      d = 2 ∧ nx = 1 ∧ ny = 0 ∧
        1 ≤ d ∧ 2 ≤ d ∧ 0 < ωx ∧ 0 < ωy ∧ 0 < Ωa ∧ gx ≠ 0 ∧ gy ≠ 0 ∧
        nx + 1 ≤ d ∧ ny + 1 ≤ d ∧ 1 ≤ nx + ny ∧
        (∃ v ∈ threeStateSpan d nx ny,
          (finite2JCHam d ωx ωy Ωa gx gy).toEuclideanLin v ∉ threeStateSpan d nx ny)) ∧
    (∃ d nx ny : ℕ, ∃ ωx ωy Ωa gx gy : ℝ,
      d = 4 ∧ nx = 1 ∧ ny = 1 ∧
        1 ≤ d ∧ 2 ≤ d ∧ 0 < ωx ∧ 0 < ωy ∧ 0 < Ωa ∧ gx ≠ 0 ∧ gy ≠ 0 ∧
        nx + 1 ≤ d ∧ ny + 1 ≤ d ∧ 1 ≤ nx + ny ∧
        (∃ v ∈ threeStateSpan d nx ny,
          (finite2JCHam d ωx ωy Ωa gx gy).toEuclideanLin v ∉ threeStateSpan d nx ny)) :=
  ⟨⟨2, 1, 0, 1, 1, 1, 1, 1, rfl, rfl, rfl, by omega, le_rfl, one_pos, one_pos, one_pos,
      one_ne_zero, one_ne_zero, by omega, by omega, by omega,
      threeStateSpan_not_invariant (by omega) one_ne_zero one_ne_zero
        (by omega) (by omega) (by omega)⟩,
    ⟨4, 1, 1, 1, 1, 1, 1, 1, rfl, rfl, rfl, by omega, by omega, one_pos, one_pos, one_pos,
      one_ne_zero, one_ne_zero, by omega, by omega, by omega,
      threeStateSpan_not_invariant (by omega) one_ne_zero one_ne_zero
        (by omega) (by omega) (by omega)⟩⟩

end ThreeStateSpanRefutation

end Papers.arxiv_2509_07215
