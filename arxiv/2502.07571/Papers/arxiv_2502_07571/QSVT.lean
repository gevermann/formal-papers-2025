module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07571.BlockEncoding
public import Papers.arxiv_2502_07571.QSP

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Hermitian Quantum Singular Value Transformation (QSVT)

This module lifts 2×2 Quantum Signal Processing (`QSP.lean`) to Hermitian matrices via
block-encoding symmetrization and eigenbasis decomposition, yielding unconditional QSVT
block-encoding theorems (`hermitian_qsvt` and `hermitian_qsvt_approx`).

## Main definitions

- `Papers.«arxiv-2502.07571».symmetrizeBlockEncoding`: Hermitian involution dilation `Ũ`.
- `Papers.«arxiv-2502.07571».qsvtSignalUnitary`: QSVT signal step unitary.
- `Papers.«arxiv-2502.07571».qsvtUnitary`: lifted QSVT unitary for phase vector `φ`.
- `Papers.«arxiv-2502.07571».qsvtRealUnitary`: real-part LCU of `qsvtUnitary` and its adjoint.

## Main results

- `Papers.«arxiv-2502.07571».symmetrizeBlockEncoding_isHermitian_and_sq`
- `Papers.«arxiv-2502.07571».blockExtract_symmetrizeBlockEncoding`
- `Papers.«arxiv-2502.07571».hermitian_qsvt`
- `Papers.«arxiv-2502.07571».hermitian_qsvt_approx`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Polynomial Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Part 3: Hermitian Symmetrization and QSVT Lifting -/

/-- The single-qubit Hadamard matrix `(1/√2) [[1, 1], [1, -1]]` on `Bool`. -/
def hadamard2 : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦
    ((Real.sqrt 2)⁻¹ : ℂ) * (if b₁ && b₂ then (-1 : ℂ) else 1)

private theorem hadamard2_mem_unitaryGroup : hadamard2 ∈ Matrix.unitaryGroup Bool ℂ := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  cases i <;> cases j <;>
    simp only [hadamard2, star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_bool,
      conjTranspose_apply, of_apply, Matrix.one_apply, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_neg,
      Complex.star_def, map_neg, map_inv₀, Complex.conj_ofReal]
  · rw [h2]; norm_num
  · ring
  · ring
  · rw [neg_mul, neg_neg, h2]; norm_num

private theorem hadamard2_herm : hadamard2ᴴ = hadamard2 := by
  ext i j
  cases i <;> cases j <;> simp [hadamard2, conjTranspose_apply]

/-- Symmetrized Hermitian involution dilation `Ũ = (H ⊗ I) [[0, Uᴴ], [U, 0]] (H ⊗ I)` on
`(Bool × a) × n`, satisfying `Ũᴴ = Ũ`, `Ũ² = 1`, and top-left block `(A + Aᴴ) / 2`. -/
def symmetrizeBlockEncoding {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (U : Matrix (a × n) (a × n) ℂ) : Matrix ((Bool × a) × n) ((Bool × a) × n) ℂ :=
  let e := (Equiv.prodAssoc Bool a n).symm
  let H := Matrix.reindex e e (hadamard2 ⊗ₖ (1 : Matrix (a × n) (a × n) ℂ))
  let S : Matrix ((Bool × a) × n) ((Bool × a) × n) ℂ := Matrix.of fun p q ↦
    match p.1.1, q.1.1 with
    | false, true => Uᴴ (p.1.2, p.2) (q.1.2, q.2)
    | true, false => U (p.1.2, p.2) (q.1.2, q.2)
    | _, _ => 0
  H * S * H

/-- `symmetrizeBlockEncoding U` is Hermitian and involutive (`Ũ² = 1`, hence unitary) whenever `U`
is unitary. -/
theorem symmetrizeBlockEncoding_isHermitian_and_sq {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] {U : Matrix (a × n) (a × n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (a × n) ℂ) :
    (symmetrizeBlockEncoding U)ᴴ = symmetrizeBlockEncoding U ∧
      symmetrizeBlockEncoding U * symmetrizeBlockEncoding U = 1 ∧
      symmetrizeBlockEncoding U ∈ Matrix.unitaryGroup ((Bool × a) × n) ℂ := by
  let e := (Equiv.prodAssoc Bool a n).symm
  let H := Matrix.reindex e e (hadamard2 ⊗ₖ (1 : Matrix (a × n) (a × n) ℂ))
  let S : Matrix ((Bool × a) × n) ((Bool × a) × n) ℂ := Matrix.of fun p q ↦
    match p.1.1, q.1.1 with
    | false, true => Uᴴ (p.1.2, p.2) (q.1.2, q.2)
    | true, false => U (p.1.2, p.2) (q.1.2, q.2)
    | _, _ => 0
  have hH_unit : H ∈ Matrix.unitaryGroup ((Bool × a) × n) ℂ :=
    reindex_mem_unitaryGroup e (kronecker_mem_unitaryGroup hadamard2_mem_unitaryGroup
      (OneMemClass.one_mem _))
  have hH_herm : Hᴴ = H := by
    ext p q
    dsimp only [H]
    rw [conjTranspose_apply, reindex_apply, submatrix_apply, kroneckerMap_apply, star_mul']
    have h1 : star (hadamard2 (e.symm q).1 (e.symm p).1) =
        hadamard2 (e.symm p).1 (e.symm q).1 := by
      rw [← conjTranspose_apply, hadamard2_herm]
    have h2 : star ((1 : Matrix (a × n) (a × n) ℂ) (e.symm q).2 (e.symm p).2) =
        (1 : Matrix (a × n) (a × n) ℂ) (e.symm p).2 (e.symm q).2 := by
      rw [← conjTranspose_apply, conjTranspose_one]
    rw [h1, h2, submatrix_apply, kroneckerMap_apply]
  have hH_sq : H * H = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hH_unit
    simpa only [star_eq_conjTranspose, hH_herm] using this
  have hS_herm : Sᴴ = S := by
    ext ⟨⟨b₁, a₁⟩, i₁⟩ ⟨⟨b₂, a₂⟩, i₂⟩
    cases b₁ <;> cases b₂ <;> simp [S, conjTranspose_apply]
  have hS_sq : S * S = 1 := by
    have hU1 : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hU2 : U * Uᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    ext ⟨⟨b₁, a₁⟩, i₁⟩ ⟨⟨b₂, a₂⟩, i₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b₁ <;> cases b₂
    · have h := congrFun (congrFun hU1 (a₁, i₁)) (a₂, i₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      simpa [S, Matrix.one_apply] using h
    · simp [S]
    · simp [S]
    · have h := congrFun (congrFun hU2 (a₁, i₁)) (a₂, i₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      simpa [S, Matrix.one_apply] using h
  have hherm : (H * S * H)ᴴ = H * S * H := by
    simp only [conjTranspose_mul, hH_herm, hS_herm, Matrix.mul_assoc]
  have hsq : (H * S * H) * (H * S * H) = 1 := by
    calc
      (H * S * H) * (H * S * H) = H * S * (H * H) * S * H := by simp only [Matrix.mul_assoc]
      _ = H * (S * S) * H := by rw [hH_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_sq, Matrix.mul_one, hH_sq]
  refine ⟨hherm, hsq, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  change (H * S * H)ᴴ * (H * S * H) = 1
  rw [hherm, hsq]

/-- The top-left `(false, a₀)` block of `symmetrizeBlockEncoding U` equals
`(1/2) • (blockExtract a₀ U + (blockExtract a₀ U)ᴴ)`. -/
theorem blockExtract_symmetrizeBlockEncoding {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) :
    blockExtract (false, a₀) (symmetrizeBlockEncoding U) =
      ((2 : ℂ)⁻¹) • (blockExtract a₀ U + (blockExtract a₀ U)ᴴ) := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  ext i j
  simp only [blockExtract_apply, symmetrizeBlockEncoding, Matrix.smul_apply, Matrix.add_apply,
    conjTranspose_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  have hright : ∀ (b : Bool) (x : a) (y : n),
      (Matrix.reindex (Equiv.prodAssoc Bool a n).symm (Equiv.prodAssoc Bool a n).symm
        (hadamard2 ⊗ₖ (1 : Matrix (a × n) (a × n) ℂ))) ((b, x), y) ((false, a₀), j) =
      if x = a₀ ∧ y = j then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
    intro b x y
    cases b <;> simp [reindex_apply, submatrix_apply, hadamard2, Matrix.one_apply]
  have hleft : ∀ (b : Bool) (x : a) (y : n),
      (Matrix.reindex (Equiv.prodAssoc Bool a n).symm (Equiv.prodAssoc Bool a n).symm
        (hadamard2 ⊗ₖ (1 : Matrix (a × n) (a × n) ℂ))) ((false, a₀), i) ((b, x), y) =
      if a₀ = x ∧ i = y then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
    intro b x y
    cases b <;> simp [reindex_apply, submatrix_apply, hadamard2, Matrix.one_apply]
  simp_rw [hright, hleft]
  have collapse : ∀ (c : Bool),
      ∑ x : a, ∑ y : n,
        (∑ p : a, ∑ q : n, (if a₀ = p ∧ i = q then ((Real.sqrt 2 : ℂ)⁻¹) else 0) *
            (match true, c with
             | false, true => Uᴴ (p, q) (x, y)
             | true, false => U (p, q) (x, y)
             | _, _ => 0) +
          ∑ p : a, ∑ q : n, (if a₀ = p ∧ i = q then ((Real.sqrt 2 : ℂ)⁻¹) else 0) *
            (match false, c with
             | false, true => Uᴴ (p, q) (x, y)
             | true, false => U (p, q) (x, y)
             | _, _ => 0)) *
          (if x = a₀ ∧ y = j then ((Real.sqrt 2 : ℂ)⁻¹) else 0) =
      if c then ((2 : ℂ)⁻¹) * Uᴴ (a₀, i) (a₀, j) else ((2 : ℂ)⁻¹) * U (a₀, i) (a₀, j) := by
    intro c
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single j]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single a₀, Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
          · cases c <;>
              simp only [and_self, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero]
            · rw [mul_assoc, mul_comm (U (a₀, i) (a₀, j)), ← mul_assoc, h2]
            · rw [mul_assoc, mul_comm (Uᴴ (a₀, i) (a₀, j)), ← mul_assoc, h2]
          · intro q _ hq; simp [Ne.symm hq]
          · simp
          · intro q _ hq; simp [Ne.symm hq]
          · simp
        · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [Ne.symm hp]
        · simp
        · intro p _ hp; refine Finset.sum_eq_zero fun q _ ↦ ?_; simp [Ne.symm hp]
        · simp
      · intro y _ hy; simp [hy]
      · simp
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx]
    · simp
  have hf := collapse false
  have ht := collapse true
  simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
  have hlhs :
      (∑ x : a, ∑ y : n,
        (∑ p : a, ∑ q : n, (if a₀ = p ∧ i = q then ((Real.sqrt 2 : ℂ)⁻¹) else 0) * 0 +
          ∑ p : a, ∑ q : n, (if a₀ = p ∧ i = q then ((Real.sqrt 2 : ℂ)⁻¹) else 0) *
            Uᴴ (p, q) (x, y)) * (if x = a₀ ∧ y = j then ((Real.sqrt 2 : ℂ)⁻¹) else 0)) +
      (∑ x : a, ∑ y : n,
        (∑ p : a, ∑ q : n, (if a₀ = p ∧ i = q then ((Real.sqrt 2 : ℂ)⁻¹) else 0) *
            U (p, q) (x, y) +
          ∑ p : a, ∑ q : n, (if a₀ = p ∧ i = q then ((Real.sqrt 2 : ℂ)⁻¹) else 0) * 0) *
          (if x = a₀ ∧ y = j then ((Real.sqrt 2 : ℂ)⁻¹) else 0)) =
      (2 : ℂ)⁻¹ * (U (a₀, i) (a₀, j) + star (U (a₀, j) (a₀, i))) := by
    rw [ht, hf, conjTranspose_apply]
    ring
  simpa only [of_apply, conjTranspose_apply] using hlhs

/-- Ancilla phase reflection `exp(i φ (2 Π - I))` on `a × n`, acting as `e^{iφ}` on `a₀` and
`e^{-iφ}` on all `b ≠ a₀`. -/
def ancillaPhaseUnitary {a n : Type*} [DecidableEq a] [DecidableEq n]
    (a₀ : a) (φ : ℝ) : Matrix (a × n) (a × n) ℂ :=
  Matrix.diagonal fun p ↦
    if p.1 = a₀ then Complex.exp (Complex.I * φ) else Complex.exp (-(Complex.I * φ))

/-- `ancillaPhaseUnitary a₀ φ` is unitary. -/
theorem ancillaPhaseUnitary_mem_unitaryGroup {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] (a₀ : a) (φ : ℝ) :
    ancillaPhaseUnitary (n := n) a₀ φ ∈ Matrix.unitaryGroup (a × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext p q
  simp only [ancillaPhaseUnitary, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, Pi.star_apply]
    by_cases hp : p.1 = a₀
    · simp only [hp, ↓reduceIte, Complex.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add]; simp
    · simp only [hp, ↓reduceIte, Complex.star_def, ← Complex.exp_conj]
      rw [← Complex.exp_add]; simp
  · simp [hpq]

/-- The lifted signal unitary `S(Ũ) = i · e^{-i(π/4) R} Ũ e^{-i(π/4) R}` corresponding to the 2×2
QSP signal matrix `W(x) = i Z(-π/4) R(x) Z(-π/4)`. -/
def qsvtSignalUnitary {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (a₀ : a) (Ũ : Matrix (a × n) (a × n) ℂ) : Matrix (a × n) (a × n) ℂ :=
  Complex.I • (ancillaPhaseUnitary a₀ (-Real.pi / 4) * Ũ * ancillaPhaseUnitary a₀ (-Real.pi / 4))

/-- Explicit expansion of `qsvtSignalUnitary`. -/
theorem qsvtSignalUnitary_eq {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (a₀ : a) (Ũ : Matrix (a × n) (a × n) ℂ) :
    qsvtSignalUnitary a₀ Ũ =
      Complex.I • (ancillaPhaseUnitary a₀ (-Real.pi / 4) * Ũ *
        ancillaPhaseUnitary a₀ (-Real.pi / 4)) := by
  rw [qsvtSignalUnitary]

/-- `qsvtSignalUnitary a₀ Ũ` is unitary whenever `Ũ` is unitary. -/
theorem qsvtSignalUnitary_mem_unitaryGroup {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] (a₀ : a) {Ũ : Matrix (a × n) (a × n) ℂ}
    (hŨ : Ũ ∈ Matrix.unitaryGroup (a × n) ℂ) :
    qsvtSignalUnitary a₀ Ũ ∈ Matrix.unitaryGroup (a × n) ℂ := by
  have hcore : ancillaPhaseUnitary a₀ (-Real.pi / 4) * Ũ *
      ancillaPhaseUnitary a₀ (-Real.pi / 4) ∈ Matrix.unitaryGroup (a × n) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (ancillaPhaseUnitary_mem_unitaryGroup a₀ _) hŨ)
      (ancillaPhaseUnitary_mem_unitaryGroup a₀ _)
  have hcore' : (ancillaPhaseUnitary a₀ (-Real.pi / 4) * Ũ *
      ancillaPhaseUnitary a₀ (-Real.pi / 4))ᴴ *
      (ancillaPhaseUnitary a₀ (-Real.pi / 4) * Ũ *
      ancillaPhaseUnitary a₀ (-Real.pi / 4)) = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hcore
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, qsvtSignalUnitary,
    conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hcore']
  simp

/-- The lifted `d`-step QSVT unitary product on `a × n` built from `d` calls to
`qsvtSignalUnitary a₀ Ũ` and `d + 1` ancilla phase reflections. -/
def qsvtUnitary {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (a₀ : a) (Ũ : Matrix (a × n) (a × n) ℂ) :
    ∀ {d : ℕ}, (Fin (d + 1) → ℝ) → Matrix (a × n) (a × n) ℂ
  | 0, φ => ancillaPhaseUnitary a₀ (φ 0)
  | _ + 1, φ => ancillaPhaseUnitary a₀ (φ 0) * qsvtSignalUnitary a₀ Ũ *
      qsvtUnitary a₀ Ũ (fun i ↦ φ i.succ)

/-- Base-case expansion of `qsvtUnitary`. -/
theorem qsvtUnitary_zero {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (a₀ : a) (Ũ : Matrix (a × n) (a × n) ℂ) (φ : Fin 1 → ℝ) :
    qsvtUnitary a₀ Ũ φ = ancillaPhaseUnitary a₀ (φ 0) := by
  rw [qsvtUnitary]

/-- Step expansion of `qsvtUnitary`. -/
theorem qsvtUnitary_succ {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (a₀ : a) (Ũ : Matrix (a × n) (a × n) ℂ) {d : ℕ} (φ : Fin (d + 2) → ℝ) :
    qsvtUnitary a₀ Ũ φ =
      ancillaPhaseUnitary a₀ (φ 0) * qsvtSignalUnitary a₀ Ũ *
        qsvtUnitary a₀ Ũ (fun i ↦ φ i.succ) := by
  rw [qsvtUnitary]

/-- `qsvtUnitary a₀ Ũ φ` is unitary whenever `Ũ` is unitary. -/
theorem qsvtUnitary_mem_unitaryGroup {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) {Ũ : Matrix (a × n) (a × n) ℂ}
    (hŨ : Ũ ∈ Matrix.unitaryGroup (a × n) ℂ) :
    ∀ {d : ℕ} (φ : Fin (d + 1) → ℝ), qsvtUnitary a₀ Ũ φ ∈ Matrix.unitaryGroup (a × n) ℂ := by
  intro d
  induction d with
  | zero => intro φ; exact ancillaPhaseUnitary_mem_unitaryGroup a₀ (φ 0)
  | succ d ih =>
    intro φ
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (ancillaPhaseUnitary_mem_unitaryGroup a₀ (φ 0))
        (qsvtSignalUnitary_mem_unitaryGroup a₀ hŨ))
      (ih (fun i ↦ φ i.succ))

/-- Lifting 2×2 QSP to any Hermitian involution block encoding `Ũ` (`Ũᴴ = Ũ`, `Ũ² = 1`) of a
Hermitian matrix `H`: the top-left block of `qsvtUnitary a₀ Ũ φ` acts on every eigenvector `v_j`
of `H` by the scalar `(qspMatrix φ (λ_j)) false false`. -/
theorem blockExtract_qsvtUnitary_mulVec_eigenvector {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] (a₀ : a) {Ũ : Matrix (a × n) (a × n) ℂ}
    (hŨ_herm : Ũᴴ = Ũ) (hŨ_sq : Ũ * Ũ = 1) {H : Matrix n n ℂ}
    (hH_blk : blockExtract a₀ Ũ = H) (hH : H.IsHermitian)
    {d : ℕ} (φ : Fin (d + 1) → ℝ) (j : n) :
    (blockExtract a₀ (qsvtUnitary a₀ Ũ φ)) *ᵥ (hH.eigenvectorBasis j).ofLp =
      (qspMatrix φ (hH.eigenvalues j) false false) • (hH.eigenvectorBasis j).ofLp := by
  have hŨ_unit : Ũ ∈ Matrix.unitaryGroup (a × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, hŨ_herm, hŨ_sq]
  let ev : ℝ := hH.eigenvalues j
  let v : EuclideanSpace ℂ n := hH.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have hv_eig : H *ᵥ v.ofLp = (ev : ℂ) • v.ofLp := by
    simpa [v, ev, Complex.real_smul] using hH.mulVec_eigenvectorBasis j
  let u₀ : EuclideanSpace ℂ (a × n) :=
    (EuclideanSpace.equiv (a × n) ℂ).symm fun p ↦ if p.1 = a₀ then v.ofLp p.2 else 0
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single a₀]
      · have : ∑ i : n, ‖u₀.ofLp (a₀, i)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [u₀]
        rw [this, hv_norm, one_pow]
      · intro b _ hb
        refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [u₀, hb]
      · simp
    nlinarith [norm_nonneg u₀]
  have hev_le : |ev| ≤ 1 := by
    have hHnorm : ‖H‖ ≤ 1 := by
      rw [← hH_blk]; exact norm_blockExtract_le_one a₀ hŨ_unit
    rw [hH.l2_opNorm_eq_norm_eigenvalues] at hHnorm
    have hle := (pi_norm_le_iff_of_nonneg zero_le_one).mp hHnorm j
    simpa [ev] using hle
  have hrad : 0 ≤ 1 - ev ^ 2 := by nlinarith [(abs_le.mp hev_le).1, (abs_le.mp hev_le).2]
  -- Decompose `Ũ u₀ = λ u₀ + w` with `w` supported off `a₀`
  let w : EuclideanSpace ℂ (a × n) := Ũ.toEuclideanLin u₀ - (ev : ℂ) • u₀
  have hw_top : ∀ i : n, w.ofLp (a₀, i) = 0 := by
    intro i
    change (Ũ *ᵥ u₀.ofLp) (a₀, i) - (ev : ℂ) * u₀.ofLp (a₀, i) = 0
    have hact : (Ũ *ᵥ u₀.ofLp) (a₀, i) = (H *ᵥ v.ofLp) i := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₀]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hblk : Ũ (a₀, i) (a₀, k) = H i k := by rw [← hH_blk, blockExtract_apply]
        simp [u₀, hblk]
      · intro b _ hb; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [u₀, hb]
      · simp
    rw [hact, hv_eig]
    simp [u₀]
  have hŨu₀_norm : ‖Ũ.toEuclideanLin u₀‖ = 1 := by
    have hsq : ‖Ũ.toEuclideanLin u₀‖ ^ 2 = ‖u₀‖ ^ 2 := by
      have hinner : ⟪Ũ.toEuclideanLin u₀, Ũ.toEuclideanLin u₀⟫_ℂ = ⟪u₀, u₀⟫_ℂ := by
        have hlin : (Ũ.toEuclideanLin u₀).ofLp = Ũ *ᵥ u₀.ofLp := rfl
        rw [PiLp.inner_apply, PiLp.inner_apply]
        have hdot : ∀ x y : EuclideanSpace ℂ (a × n),
            ∑ p, inner ℂ (x.ofLp p) (y.ofLp p) = star x.ofLp ⬝ᵥ y.ofLp := by
          intro x y; simp [dotProduct, mul_comm]
        rw [hdot, hdot, hlin, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          hŨ_herm, hŨ_sq, Matrix.vecMul_one]
      have hre := congrArg Complex.re hinner
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
    rw [hu₀_norm] at hsq
    nlinarith [norm_nonneg (Ũ.toEuclideanLin u₀)]
  have hw_ortho : ⟪u₀, w⟫_ℂ = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hb : b = a₀
    · subst hb; simp [hw_top i]
    · simp [u₀, hb]
  have hw_norm_sq : ‖w‖ ^ 2 = 1 - ev ^ 2 := by
    have hpyth : ‖(ev : ℂ) • u₀ + w‖ ^ 2 = ‖(ev : ℂ) • u₀‖ ^ 2 + ‖w‖ ^ 2 := by
      have h0 : ⟪(ev : ℂ) • u₀, w⟫_ℂ = 0 := by rw [inner_smul_left, hw_ortho, mul_zero]
      rw [norm_add_sq (𝕜 := ℂ), h0]
      simp
    have hsum : (ev : ℂ) • u₀ + w = Ũ.toEuclideanLin u₀ := by simp [w]
    rw [hsum, hŨu₀_norm, norm_smul, Complex.norm_real, hu₀_norm, mul_one, Real.norm_eq_abs,
      sq_abs] at hpyth
    linarith
  have hŨw : Ũ.toEuclideanLin w = (1 - (ev : ℂ) ^ 2) • u₀ - (ev : ℂ) • w := by
    have hŨsq_apply : ∀ x : EuclideanSpace ℂ (a × n),
        Ũ.toEuclideanLin (Ũ.toEuclideanLin x) = x := by
      intro x
      ext p
      change (Ũ *ᵥ (Ũ *ᵥ x.ofLp)) p = x.ofLp p
      rw [Matrix.mulVec_mulVec, hŨ_sq, Matrix.one_mulVec]
    have hw_def : Ũ.toEuclideanLin u₀ = (ev : ℂ) • u₀ + w := by simp [w]
    have h1 := congrArg Ũ.toEuclideanLin hw_def
    rw [hŨsq_apply u₀, map_add, map_smul, hw_def] at h1
    have h2 : Ũ.toEuclideanLin w = u₀ - (ev : ℂ) • ((ev : ℂ) • u₀ + w) :=
      eq_sub_of_add_eq' h1.symm
    rw [h2, smul_add, smul_smul, ← sq]
    ext p; simp; ring
  -- Define unit vector `u₁` (or `0` when `1 - λ² = 0`) so `Ũ u₀ = λ u₀ + √(1-λ²) u₁`
  let s : ℝ := Real.sqrt (1 - ev ^ 2)
  let u₁ : EuclideanSpace ℂ (a × n) := if hs : s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) • w
  have hu₁_top : ∀ i : n, u₁.ofLp (a₀, i) = 0 := by
    intro i
    by_cases hs : s = 0
    · simp [u₁, hs]
    · simp [u₁, hs, hw_top i]
  have hw_eq_su₁ : w = (s : ℂ) • u₁ := by
    by_cases hs : s = 0
    · have hw0 : w = 0 := by
        have : ‖w‖ ^ 2 = 0 := by rw [hw_norm_sq]; nlinarith [Real.sq_sqrt hrad]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      simp [u₁, hs, hw0]
    · simp only [u₁, hs, ↓reduceDIte, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs,
        Complex.ofReal_one, one_smul]
  have hŨ_u₀ : Ũ.toEuclideanLin u₀ = (ev : ℂ) • u₀ + (s : ℂ) • u₁ := by
    rw [← hw_eq_su₁]; simp [w]
  have hŨ_u₁ : Ũ.toEuclideanLin u₁ = (s : ℂ) • u₀ - (ev : ℂ) • u₁ := by
    by_cases hs : s = 0
    · simp [u₁, hs]
    · conv_lhs =>
        simp only [u₁, hs, ↓reduceDIte, map_smul, hŨw, smul_sub, smul_smul]
      rw [hw_eq_su₁, smul_smul]
      congr 1
      · congr 1
        have hs2 : (s : ℂ) ^ 2 = 1 - (ev : ℂ) ^ 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hrad]; push_cast; ring
        rw [← hs2, sq, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs]
        simp
      · congr 1
        rw [mul_right_comm, ← Complex.ofReal_mul, inv_mul_cancel₀ hs,
          Complex.ofReal_one, one_mul]
  -- Action of `ancillaPhaseUnitary` on `u₀` and `u₁`
  have hZ_u₀ : ∀ θ : ℝ,
      (ancillaPhaseUnitary (n := n) a₀ θ).toEuclideanLin u₀ =
        Complex.exp (Complex.I * θ) • u₀ := by
    intro θ
    ext ⟨b, i⟩
    change ((ancillaPhaseUnitary a₀ θ) *ᵥ u₀.ofLp) (b, i) = _
    simp only [ancillaPhaseUnitary, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    by_cases hb : b = a₀
    · subst hb; simp [u₀]
    · simp [u₀, hb]
  have hZ_u₁ : ∀ θ : ℝ,
      (ancillaPhaseUnitary (n := n) a₀ θ).toEuclideanLin u₁ =
        Complex.exp (-(Complex.I * θ)) • u₁ := by
    intro θ
    ext ⟨b, i⟩
    change ((ancillaPhaseUnitary a₀ θ) *ᵥ u₁.ofLp) (b, i) = _
    simp only [ancillaPhaseUnitary, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    by_cases hb : b = a₀
    · subst hb; simp [hu₁_top i]
    · simp [hb]
  -- Action of `qsvtSignalUnitary a₀ Ũ` on `u₀` and `u₁` matches `qspSignal λ`!
  have hpi4 : Complex.I * (Complex.exp (Complex.I * (-Real.pi / 4 : ℝ)) *
      Complex.exp (Complex.I * (-Real.pi / 4 : ℝ))) = 1 := by
    rw [← Complex.exp_add]
    have heq : Complex.I * (-Real.pi / 4 : ℝ) + Complex.I * (-Real.pi / 4 : ℝ) =
        -(Real.pi / 2 * Complex.I) := by push_cast; ring
    rw [heq, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp [← sq]
  have hpi4_neg : Complex.I * (Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ))) *
      Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ)))) = -1 := by
    rw [← Complex.exp_add]
    have heq : -(Complex.I * (-Real.pi / 4 : ℝ)) + -(Complex.I * (-Real.pi / 4 : ℝ)) =
        Real.pi / 2 * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_pi_div_two_mul_I, ← sq, Complex.I_sq]
  have hpi4_mix : Complex.I * (Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ))) *
      Complex.exp (Complex.I * (-Real.pi / 4 : ℝ))) = Complex.I := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hpi4_mix' : Complex.I * (Complex.exp (Complex.I * (-Real.pi / 4 : ℝ)) *
      Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ)))) = Complex.I := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hS_u₀ : (qsvtSignalUnitary a₀ Ũ).toEuclideanLin u₀ =
      (qspSignal ev false false) • u₀ + (qspSignal ev true false) • u₁ := by
    have hlin : (qsvtSignalUnitary a₀ Ũ).toEuclideanLin u₀ =
        Complex.I • ((ancillaPhaseUnitary a₀ (-Real.pi / 4)).toEuclideanLin
          (Ũ.toEuclideanLin ((ancillaPhaseUnitary a₀ (-Real.pi / 4)).toEuclideanLin u₀))) := by
      ext p
      change ((qsvtSignalUnitary a₀ Ũ) *ᵥ u₀.ofLp) p =
        Complex.I * ((ancillaPhaseUnitary a₀ (-Real.pi / 4)) *ᵥ
          (Ũ *ᵥ ((ancillaPhaseUnitary a₀ (-Real.pi / 4)) *ᵥ u₀.ofLp))) p
      simp only [qsvtSignalUnitary, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Pi.smul_apply, smul_eq_mul]
    rw [hlin, hZ_u₀, map_smul, hŨ_u₀, map_smul, map_add, map_smul, map_smul, hZ_u₀, hZ_u₁]
    simp only [smul_add, smul_smul, qspSignal_apply, Bool.true_eq_false, ↓reduceIte]
    congr 1
    · congr 1
      calc
        Complex.I * (Complex.exp (Complex.I * (-Real.pi / 4 : ℝ)) *
            ((ev : ℂ) * Complex.exp (Complex.I * (-Real.pi / 4 : ℝ))))
            = (ev : ℂ) * (Complex.I * (Complex.exp (Complex.I * (-Real.pi / 4 : ℝ)) *
                Complex.exp (Complex.I * (-Real.pi / 4 : ℝ)))) := by ring
        _ = (ev : ℂ) := by rw [hpi4, mul_one]
    · congr 1
      calc
        Complex.I * (Complex.exp (Complex.I * (-Real.pi / 4 : ℝ)) *
            ((s : ℂ) * Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ)))))
            = (s : ℂ) * (Complex.I * (Complex.exp (Complex.I * (-Real.pi / 4 : ℝ)) *
                Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ))))) := by ring
        _ = Complex.I * (s : ℂ) := by rw [hpi4_mix']; ring
  have hS_u₁ : (qsvtSignalUnitary a₀ Ũ).toEuclideanLin u₁ =
      (qspSignal ev false true) • u₀ + (qspSignal ev true true) • u₁ := by
    have hlin : (qsvtSignalUnitary a₀ Ũ).toEuclideanLin u₁ =
        Complex.I • ((ancillaPhaseUnitary a₀ (-Real.pi / 4)).toEuclideanLin
          (Ũ.toEuclideanLin ((ancillaPhaseUnitary a₀ (-Real.pi / 4)).toEuclideanLin u₁))) := by
      ext p
      change ((qsvtSignalUnitary a₀ Ũ) *ᵥ u₁.ofLp) p =
        Complex.I * ((ancillaPhaseUnitary a₀ (-Real.pi / 4)) *ᵥ
          (Ũ *ᵥ ((ancillaPhaseUnitary a₀ (-Real.pi / 4)) *ᵥ u₁.ofLp))) p
      simp only [qsvtSignalUnitary, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Pi.smul_apply, smul_eq_mul]
    rw [hlin, hZ_u₁, map_smul, hŨ_u₁, map_smul, map_sub, map_smul, map_smul, hZ_u₀, hZ_u₁]
    simp only [sub_eq_add_neg, smul_add, smul_neg, smul_smul, qspSignal_apply, Bool.false_eq_true,
      ↓reduceIte]
    congr 1
    · congr 1
      calc
        Complex.I * (Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ))) *
            ((s : ℂ) * Complex.exp (Complex.I * (-Real.pi / 4 : ℝ))))
            = (s : ℂ) * (Complex.I * (Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ))) *
                Complex.exp (Complex.I * (-Real.pi / 4 : ℝ)))) := by ring
        _ = Complex.I * (s : ℂ) := by rw [hpi4_mix]; ring
    · rw [← neg_smul]
      congr 1
      calc
        -(Complex.I * (Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ))) *
            ((ev : ℂ) * Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ))))))
            = -((ev : ℂ) * (Complex.I * (Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ))) *
                Complex.exp (-(Complex.I * (-Real.pi / 4 : ℝ)))))) := by ring
        _ = (ev : ℂ) := by rw [hpi4_neg]; ring
  -- Induction on `d`: `qsvtUnitary a₀ Ũ φ` acts on `u₀` as `(qspMatrix φ λ) * (1, 0)ᵀ`
  have hind : ∀ (m : ℕ) (ψ : Fin (m + 1) → ℝ),
      (qsvtUnitary a₀ Ũ ψ).toEuclideanLin u₀ =
        (qspMatrix ψ ev false false) • u₀ + (qspMatrix ψ ev true false) • u₁ := by
    intro m
    induction m with
    | zero =>
      intro ψ
      simp only [qsvtUnitary, qspMatrix_zero, qspPhase_apply, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, zero_smul, add_zero]
      exact hZ_u₀ (ψ 0)
    | succ m ihm =>
      intro ψ
      have hlin : (qsvtUnitary a₀ Ũ ψ).toEuclideanLin u₀ =
          (ancillaPhaseUnitary a₀ (ψ 0)).toEuclideanLin
            ((qsvtSignalUnitary a₀ Ũ).toEuclideanLin
              ((qsvtUnitary a₀ Ũ (fun i ↦ ψ i.succ)).toEuclideanLin u₀)) := by
        ext p
        change ((qsvtUnitary a₀ Ũ ψ) *ᵥ u₀.ofLp) p =
          ((ancillaPhaseUnitary a₀ (ψ 0)) *ᵥ ((qsvtSignalUnitary a₀ Ũ) *ᵥ
            ((qsvtUnitary a₀ Ũ (fun i ↦ ψ i.succ)) *ᵥ u₀.ofLp))) p
        simp only [qsvtUnitary, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hlin, ihm (fun i ↦ ψ i.succ)]
      simp only [map_add, map_smul, hS_u₀, hS_u₁, hZ_u₀, hZ_u₁, qspMatrix_succ, Matrix.mul_apply,
        Fintype.sum_bool, qspPhase_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        smul_add, smul_smul, zero_mul, add_zero, zero_add]
      ext p
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have hact := hind d φ
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℂ (a × n) ↦ x.ofLp (a₀, i)) hact
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu₁_top i, mul_zero, add_zero] at hi
  have hlhs : ((blockExtract a₀ (qsvtUnitary a₀ Ũ φ)) *ᵥ v.ofLp) i =
      ((qsvtUnitary a₀ Ũ φ).toEuclideanLin u₀).ofLp (a₀, i) := by
    change ((blockExtract a₀ (qsvtUnitary a₀ Ũ φ)) *ᵥ v.ofLp) i =
      ((qsvtUnitary a₀ Ũ φ) *ᵥ u₀.ofLp) (a₀, i)
    simp only [Matrix.mulVec, dotProduct, blockExtract_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₀]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [u₀]
    · intro b _ hb; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [u₀, hb]
    · simp
  rw [hlhs, hi]
  have hu₀_eq : u₀.ofLp (a₀, i) = (hH.eigenvectorBasis j).ofLp i := by simp [u₀, v]
  rw [hu₀_eq]
  rfl

/-- Real-part QSVT unitary combining `qsvtUnitary` and its conjugate transpose via a 2-term
Hadamard LCU (adding 1 extra ancilla qubit) so its top-left block is `(V + Vᴴ)/2`. -/
def qsvtRealUnitary {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) {d : ℕ} (φ : Fin (d + 1) → ℝ) :
    Matrix ((Bool × (Bool × a)) × n) ((Bool × (Bool × a)) × n) ℂ :=
  let Ũ := symmetrizeBlockEncoding U
  let V := qsvtUnitary (false, a₀) Ũ φ
  lcuUnitary hadamard2 (fun b : Bool ↦ if b then Vᴴ else V)

/-- **Hermitian Quantum Singular Value Transformation (QSVT)**: given any exact unitary block
encoding `U` of a Hermitian matrix `H` and any real polynomial `P ∈ ℝ[X]` of degree `≤ d`, parity
`d mod 2`, and `|P(x)| ≤ 1` on `[-1, 1]`, there exists a `d`-step phase vector `φ : Fin (d + 1) → ℝ`
such that `qsvtRealUnitary a₀ U φ` is an exact unitary block encoding of `cfc (fun x ↦ P.eval x) H`
(using `d` QSVT signal steps per branch and 2 extra ancilla qubits). -/
theorem hermitian_qsvt {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {a₀ : a} {U : Matrix (a × n) (a × n) ℂ} {H : Matrix n n ℂ}
    (hU : IsExactBlockEncoding a₀ U H) (hH : H.IsHermitian)
    {d : ℕ} (P : ℝ[X]) (hdeg : P.natDegree ≤ d)
    (hpar : P.comp (-X) = (-1 : ℝ[X]) ^ d * P)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    ∃ φ : Fin (d + 1) → ℝ,
      IsExactBlockEncoding (false, (false, a₀)) (qsvtRealUnitary a₀ U φ)
        (cfc (fun x : ℝ ↦ P.eval x) H) := by
  obtain ⟨φ, hφ⟩ := qsp_real_part_exists P hdeg hpar hbdd
  obtain ⟨hŨ_herm, hŨ_sq, hŨ_unit⟩ := symmetrizeBlockEncoding_isHermitian_and_sq hU.mem_unitaryGroup
  let Ũ := symmetrizeBlockEncoding U
  let V := qsvtUnitary (false, a₀) Ũ φ
  have hV_unit : V ∈ Matrix.unitaryGroup ((Bool × a) × n) ℂ :=
    qsvtUnitary_mem_unitaryGroup (false, a₀) hŨ_unit φ
  have hŨ_blk : blockExtract (false, a₀) Ũ = H := by
    rw [blockExtract_symmetrizeBlockEncoding, hU.blockExtract_eq, hH.eq, ← two_smul ℂ H,
      smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  refine ⟨φ, lcuUnitary_mem_unitaryGroup hadamard2_mem_unitaryGroup
    (fun b ↦ by cases b <;> [exact hV_unit; exact conjTranspose_mem_unitaryGroup hV_unit]), ?_⟩
  have hblk_lcu : blockExtract (false, (false, a₀)) (qsvtRealUnitary a₀ U φ) =
      ((2 : ℂ)⁻¹) • (blockExtract (false, a₀) V + (blockExtract (false, a₀) V)ᴴ) := by
    rw [qsvtRealUnitary, blockExtract_lcuUnitary, Fintype.sum_bool]
    have h2 : star (hadamard2 false false) * hadamard2 false false = (2 : ℂ)⁻¹ := by
      simp only [hadamard2, of_apply, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one,
        Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    have h2' : star (hadamard2 true false) * hadamard2 true false = (2 : ℂ)⁻¹ := by
      simp only [hadamard2, of_apply, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one,
        Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    simp only [h2, h2', Bool.false_eq_true, ↓reduceIte, blockExtract_conjTranspose, smul_add]
    rw [add_comm]
  rw [hblk_lcu]
  -- Two matrices with the same action on the orthonormal eigenbasis of `H` are equal!
  have heig_eq : ∀ j : n,
      (((2 : ℂ)⁻¹) • (blockExtract (false, a₀) V + (blockExtract (false, a₀) V)ᴴ)) *ᵥ
        (hH.eigenvectorBasis j).ofLp =
      (cfc (fun x : ℝ ↦ P.eval x) H) *ᵥ (hH.eigenvectorBasis j).ofLp := by
    intro j
    have hv1 := blockExtract_qsvtUnitary_mulVec_eigenvector (false, a₀) hŨ_herm hŨ_sq hŨ_blk hH φ j
    -- Also show `(blockExtract (false, a₀) V)ᴴ *ᵥ v_j = star(qspMatrix φ λ_j false false) • v_j`
    have hv2 : (blockExtract (false, a₀) V)ᴴ *ᵥ (hH.eigenvectorBasis j).ofLp =
        star (qspMatrix φ (hH.eigenvalues j) false false) • (hH.eigenvectorBasis j).ofLp := by
      -- Check inner product against every eigenvector `v_k`!
      let M := blockExtract (false, a₀) V
      have hinner_eq : ∀ k : n,
          ⟪hH.eigenvectorBasis k, Mᴴ.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ =
          ⟪hH.eigenvectorBasis k,
            star (qspMatrix φ (hH.eigenvalues j) false false) • hH.eigenvectorBasis j⟫_ℂ := by
        intro k
        have hadj : ⟪hH.eigenvectorBasis k, Mᴴ.toEuclideanLin (hH.eigenvectorBasis j)⟫_ℂ =
            ⟪M.toEuclideanLin (hH.eigenvectorBasis k), hH.eigenvectorBasis j⟫_ℂ := by
          rw [PiLp.inner_apply, PiLp.inner_apply]
          have h1 : ∀ u w : EuclideanSpace ℂ n,
              ∑ r : n, inner ℂ (u.ofLp r) (w.ofLp r) = star u.ofLp ⬝ᵥ w.ofLp := by
            intro u w; simp [dotProduct, mul_comm]
          rw [h1, h1]
          change star (hH.eigenvectorBasis k).ofLp ⬝ᵥ (Mᴴ *ᵥ (hH.eigenvectorBasis j).ofLp) =
            star (M *ᵥ (hH.eigenvectorBasis k).ofLp) ⬝ᵥ (hH.eigenvectorBasis j).ofLp
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
        rw [hadj]
        have hMk : M.toEuclideanLin (hH.eigenvectorBasis k) =
            qspMatrix φ (hH.eigenvalues k) false false • hH.eigenvectorBasis k := by
          ext i
          exact congrFun (blockExtract_qsvtUnitary_mulVec_eigenvector (false, a₀) hŨ_herm hŨ_sq
            hŨ_blk hH φ k) i
        rw [hMk, inner_smul_left, inner_smul_right]
        rw [orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k j]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]
      have hvec : Mᴴ.toEuclideanLin (hH.eigenvectorBasis j) =
          star (qspMatrix φ (hH.eigenvalues j) false false) • hH.eigenvectorBasis j := by
        apply hH.eigenvectorBasis.repr.injective
        ext k
        simp only [OrthonormalBasis.repr_apply_apply]
        exact hinner_eq k
      exact congrArg WithLp.ofLp hvec
    have hev_mem : hH.eigenvalues j ∈ Set.Icc (-1 : ℝ) 1 := by
      have hHnorm : ‖H‖ ≤ 1 := hU.norm_le_one
      rw [hH.l2_opNorm_eq_norm_eigenvalues] at hHnorm
      have hle := (pi_norm_le_iff_of_nonneg zero_le_one).mp hHnorm j
      exact abs_le.mp (by simpa using hle)
    have hcfc : (cfc (fun x : ℝ ↦ P.eval x) H) *ᵥ (hH.eigenvectorBasis j).ofLp =
        ((P.eval (hH.eigenvalues j) : ℝ) : ℂ) • (hH.eigenvectorBasis j).ofLp := by
      have h1 := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ P.eval x)
        (μ := hH.eigenvalues j) (x := hH.eigenvectorBasis j) (by
          ext i
          simpa [Complex.real_smul] using congrFun (hH.mulVec_eigenvectorBasis j) i)
      exact congrArg WithLp.ofLp h1
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, hv1, hv2, hcfc, ← add_smul, smul_smul]
    congr 1
    have hre := hφ (hH.eigenvalues j) hev_mem
    rw [div_eq_inv_mul] at hre
    exact hre
  -- Deduce matrix equality from equality on the orthonormal basis `hH.eigenvectorBasis`
  have hlin_eq : (((2 : ℂ)⁻¹) • (blockExtract (false, a₀) V +
    (blockExtract (false, a₀) V)ᴴ)).toEuclideanLin =
      (cfc (fun x : ℝ ↦ P.eval x) H).toEuclideanLin := by
    apply hH.eigenvectorBasis.toBasis.ext
    intro j
    ext i
    exact congrFun (heig_eq j) i
  exact Matrix.toEuclideanLin.injective hlin_eq

/-- **Approximate Hermitian QSVT**: if `U` is a `Δ`-approximated unitary block encoding of a
Hermitian matrix `H`, then `qsvtRealUnitary a₀ U φ` is an exact unitary block encoding of
`cfc (fun x ↦ P.eval x) Ĥ`, where `Ĥ = (1/2)(blockExtract a₀ U + (blockExtract a₀ U)ᴴ)` is
Hermitian with `‖Ĥ‖ ≤ 1` and `‖Ĥ - H‖ ≤ Δ`. -/
theorem hermitian_qsvt_approx {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {a₀ : a} {Δ : ℝ} {U : Matrix (a × n) (a × n) ℂ} {H : Matrix n n ℂ}
    (hU : IsApproxBlockEncoding a₀ Δ U H) (hH : H.IsHermitian)
    {d : ℕ} (P : ℝ[X]) (hdeg : P.natDegree ≤ d)
    (hpar : P.comp (-X) = (-1 : ℝ[X]) ^ d * P)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    let Ĥ : Matrix n n ℂ := ((2 : ℂ)⁻¹) • (blockExtract a₀ U + (blockExtract a₀ U)ᴴ)
    ∃ φ : Fin (d + 1) → ℝ,
      Ĥ.IsHermitian ∧ ‖Ĥ‖ ≤ 1 ∧ ‖Ĥ - H‖ ≤ Δ ∧
      IsExactBlockEncoding (false, (false, a₀)) (qsvtRealUnitary a₀ U φ)
        (cfc (fun x : ℝ ↦ P.eval x) Ĥ) := by
  intro Ĥ
  have hĤ_herm : Ĥ.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Ĥ, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      Complex.star_def, map_inv₀, map_ofNat, add_comm]
  have hĤ_norm : ‖Ĥ‖ ≤ 1 := by
    have hB : ‖blockExtract a₀ U‖ ≤ 1 := norm_blockExtract_le_one a₀ hU.mem_unitaryGroup
    calc
      ‖Ĥ‖ = (2 : ℝ)⁻¹ * ‖blockExtract a₀ U + (blockExtract a₀ U)ᴴ‖ := by
        rw [norm_smul, norm_inv]; norm_num
      _ ≤ (2 : ℝ)⁻¹ * (‖blockExtract a₀ U‖ + ‖(blockExtract a₀ U)ᴴ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = (2 : ℝ)⁻¹ * (‖blockExtract a₀ U‖ + ‖blockExtract a₀ U‖) := by
        simp only [← star_eq_conjTranspose, norm_star]
      _ ≤ 1 := by linarith
  have hĤ_dist : ‖Ĥ - H‖ ≤ Δ := by
    have hsplit : Ĥ - H = ((2 : ℂ)⁻¹) • ((blockExtract a₀ U - H) + (blockExtract a₀ U - H)ᴴ) := by
      simp only [Ĥ, Matrix.conjTranspose_sub, hH.eq, smul_add, smul_sub]
      have h2 : H = ((2 : ℂ)⁻¹) • H + ((2 : ℂ)⁻¹) • H := by
        rw [← add_smul]; norm_num
      conv_lhs => rw [h2]
      abel
    rw [hsplit, norm_smul, norm_inv]
    have h2norm : ‖(2 : ℂ)‖⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2norm]
    calc
      (2 : ℝ)⁻¹ * ‖(blockExtract a₀ U - H) + (blockExtract a₀ U - H)ᴴ‖
          ≤ (2 : ℝ)⁻¹ * (‖blockExtract a₀ U - H‖ + ‖(blockExtract a₀ U - H)ᴴ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = (2 : ℝ)⁻¹ * (‖blockExtract a₀ U - H‖ + ‖blockExtract a₀ U - H‖) := by
        simp only [← star_eq_conjTranspose, norm_star]
      _ ≤ Δ := by linarith [hU.norm_sub_le]
  -- Apply `hermitian_qsvt` directly to `Ũ = symmetrizeBlockEncoding U` which exact-encodes `Ĥ`!
  obtain ⟨φ, hφ⟩ := qsp_real_part_exists P hdeg hpar hbdd
  obtain ⟨hŨ_herm, hŨ_sq, hŨ_unit⟩ := symmetrizeBlockEncoding_isHermitian_and_sq hU.mem_unitaryGroup
  let Ũ := symmetrizeBlockEncoding U
  let V := qsvtUnitary (false, a₀) Ũ φ
  have hV_unit : V ∈ Matrix.unitaryGroup ((Bool × a) × n) ℂ :=
    qsvtUnitary_mem_unitaryGroup (false, a₀) hŨ_unit φ
  have hŨ_blk : blockExtract (false, a₀) Ũ = Ĥ := blockExtract_symmetrizeBlockEncoding a₀ U
  refine ⟨φ, hĤ_herm, hĤ_norm, hĤ_dist,
    lcuUnitary_mem_unitaryGroup hadamard2_mem_unitaryGroup
      (fun b ↦ by cases b <;> [exact hV_unit; exact conjTranspose_mem_unitaryGroup hV_unit]), ?_⟩
  have hblk_lcu : blockExtract (false, (false, a₀)) (qsvtRealUnitary a₀ U φ) =
      ((2 : ℂ)⁻¹) • (blockExtract (false, a₀) V + (blockExtract (false, a₀) V)ᴴ) := by
    rw [qsvtRealUnitary, blockExtract_lcuUnitary, Fintype.sum_bool]
    have h2 : star (hadamard2 false false) * hadamard2 false false = (2 : ℂ)⁻¹ := by
      simp only [hadamard2, of_apply, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one,
        Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    have h2' : star (hadamard2 true false) * hadamard2 true false = (2 : ℂ)⁻¹ := by
      simp only [hadamard2, of_apply, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one,
        Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    simp only [h2, h2', Bool.false_eq_true, ↓reduceIte, blockExtract_conjTranspose, smul_add]
    rw [add_comm]
  rw [hblk_lcu]
  have heig_eq : ∀ j : n,
      (((2 : ℂ)⁻¹) • (blockExtract (false, a₀) V + (blockExtract (false, a₀) V)ᴴ)) *ᵥ
        (hĤ_herm.eigenvectorBasis j).ofLp =
      (cfc (fun x : ℝ ↦ P.eval x) Ĥ) *ᵥ (hĤ_herm.eigenvectorBasis j).ofLp := by
    intro j
    have hv1 := blockExtract_qsvtUnitary_mulVec_eigenvector (false, a₀) hŨ_herm hŨ_sq hŨ_blk
      hĤ_herm φ j
    have hv2 : (blockExtract (false, a₀) V)ᴴ *ᵥ (hĤ_herm.eigenvectorBasis j).ofLp =
        star (qspMatrix φ (hĤ_herm.eigenvalues j) false false) •
          (hĤ_herm.eigenvectorBasis j).ofLp := by
      let M := blockExtract (false, a₀) V
      have hinner_eq : ∀ k : n,
          ⟪hĤ_herm.eigenvectorBasis k, Mᴴ.toEuclideanLin (hĤ_herm.eigenvectorBasis j)⟫_ℂ =
          ⟪hĤ_herm.eigenvectorBasis k,
            star (qspMatrix φ (hĤ_herm.eigenvalues j) false false) •
              hĤ_herm.eigenvectorBasis j⟫_ℂ := by
        intro k
        have hadj : ⟪hĤ_herm.eigenvectorBasis k,
              Mᴴ.toEuclideanLin (hĤ_herm.eigenvectorBasis j)⟫_ℂ =
            ⟪M.toEuclideanLin (hĤ_herm.eigenvectorBasis k), hĤ_herm.eigenvectorBasis j⟫_ℂ := by
          rw [PiLp.inner_apply, PiLp.inner_apply]
          have h1 : ∀ u w : EuclideanSpace ℂ n,
              ∑ r : n, inner ℂ (u.ofLp r) (w.ofLp r) = star u.ofLp ⬝ᵥ w.ofLp := by
            intro u w; simp [dotProduct, mul_comm]
          rw [h1, h1]
          change star (hĤ_herm.eigenvectorBasis k).ofLp ⬝ᵥ
              (Mᴴ *ᵥ (hĤ_herm.eigenvectorBasis j).ofLp) =
            star (M *ᵥ (hĤ_herm.eigenvectorBasis k).ofLp) ⬝ᵥ (hĤ_herm.eigenvectorBasis j).ofLp
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
        rw [hadj]
        have hMk : M.toEuclideanLin (hĤ_herm.eigenvectorBasis k) =
            qspMatrix φ (hĤ_herm.eigenvalues k) false false • hĤ_herm.eigenvectorBasis k := by
          ext i
          exact congrFun (blockExtract_qsvtUnitary_mulVec_eigenvector (false, a₀) hŨ_herm hŨ_sq
            hŨ_blk hĤ_herm φ k) i
        rw [hMk, inner_smul_left, inner_smul_right]
        rw [orthonormal_iff_ite.mp hĤ_herm.eigenvectorBasis.orthonormal k j]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]
      have hvec : Mᴴ.toEuclideanLin (hĤ_herm.eigenvectorBasis j) =
          star (qspMatrix φ (hĤ_herm.eigenvalues j) false false) • hĤ_herm.eigenvectorBasis j := by
        apply hĤ_herm.eigenvectorBasis.repr.injective
        ext k
        simp only [OrthonormalBasis.repr_apply_apply]
        exact hinner_eq k
      exact congrArg WithLp.ofLp hvec
    have hev_mem : hĤ_herm.eigenvalues j ∈ Set.Icc (-1 : ℝ) 1 := by
      have hN := hĤ_norm
      rw [hĤ_herm.l2_opNorm_eq_norm_eigenvalues] at hN
      have hle := (pi_norm_le_iff_of_nonneg zero_le_one).mp hN j
      exact abs_le.mp (by simpa using hle)
    have hcfc : (cfc (fun x : ℝ ↦ P.eval x) Ĥ) *ᵥ (hĤ_herm.eigenvectorBasis j).ofLp =
        ((P.eval (hĤ_herm.eigenvalues j) : ℝ) : ℂ) • (hĤ_herm.eigenvectorBasis j).ofLp := by
      have h1 := hĤ_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ P.eval x)
        (μ := hĤ_herm.eigenvalues j) (x := hĤ_herm.eigenvectorBasis j) (by
          ext i
          simpa [Complex.real_smul] using congrFun (hĤ_herm.mulVec_eigenvectorBasis j) i)
      exact congrArg WithLp.ofLp h1
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, hv1, hv2, hcfc, ← add_smul, smul_smul]
    congr 1
    have hre := hφ (hĤ_herm.eigenvalues j) hev_mem
    rw [div_eq_inv_mul] at hre
    exact hre
  have hlin_eq :
      (((2 : ℂ)⁻¹) • (blockExtract (false, a₀) V + (blockExtract (false, a₀) V)ᴴ)).toEuclideanLin =
      (cfc (fun x : ℝ ↦ P.eval x) Ĥ).toEuclideanLin := by
    apply hĤ_herm.eigenvectorBasis.toBasis.ext
    intro j
    ext i
    exact congrFun (heig_eq j) i
  exact Matrix.toEuclideanLin.injective hlin_eq

end Papers.arxiv_2502_07571
