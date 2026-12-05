module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core quantum matrix norms, partial traces, entropy, and tensor powers

This module provides finite-dimensional quantum linear algebra primitives used throughout the
formalization of `arXiv:2507.18796`:

- Basic qubit states `bitZero`, `ketZero`, maximally mixed states `maxMixed`, rank-one outer
  products `ketBra`, and trace norm `traceNorm_ketBra`.
- Frobenius norm `frobNormSq`, `frobNorm` with submultiplicativity, Kronecker multiplicativity,
  Cauchy–Schwarz `traceNorm_le_sqrt_card_mul_frobNorm`, reindexing invariance `traceNorm_reindex`,
  and Kronecker trace-norm multiplicativity `traceNorm_kronecker`.
- Base-2 von Neumann entropy `vonNeumannEntropy` and its spectral expression.
- Arbitrary-subset partial trace `reducedState` and the deterministic Frobenius norm bound
  `frobNorm_reducedState_ketBra_le_one` (`eq:tr_frob`).
- `t`-fold tensor powers `tensorPowMatrix`, `tensorPowState`, `tensorPowUnitary`, and `tensorTwo`.

## Main definitions

* `Papers.arxiv_2507_18796.frobNormSq`, `Papers.arxiv_2507_18796.frobNorm`: squared and
  unsquared Frobenius norm of complex matrices.
* `Papers.arxiv_2507_18796.vonNeumannEntropy`: base-2 von Neumann entropy of a matrix.
* `Papers.arxiv_2507_18796.reducedState`: reduced matrix on an arbitrary qubit subset `S`.
* `Papers.arxiv_2507_18796.tensorPowMatrix`, `Papers.arxiv_2507_18796.tensorPowState`,
  `Papers.arxiv_2507_18796.tensorPowUnitary`: `t`-fold tensor powers.

## Main results

* `Papers.arxiv_2507_18796.traceNorm_eq_one_of_isDensityMatrix`: every density matrix has trace
  norm `1`.
* `Papers.arxiv_2507_18796.traceNorm_le_sqrt_card_mul_frobNorm`: `‖A‖₁ ≤ √|ι| ‖A‖₂`.
* `Papers.arxiv_2507_18796.traceNorm_kronecker`: `‖A ⊗ₖ B‖₁ = ‖A‖₁ ‖B‖₁`.
* `Papers.arxiv_2507_18796.frobNorm_reducedState_ketBra_le_one`: `‖Tr_B(|v⟩⟨w|)‖₂ ≤ 1` for unit
  vectors `v, w`.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Basic qubit states, outer products, and Frobenius norm -/

/-- The all-zero `n`-bit string `0^n`. -/
def bitZero (n : ℕ) : Fin n → Bool := Function.const (Fin n) false

/-- The computational basis state `|0^n⟩` on `n` qubits. -/
noncomputable def ketZero (n : ℕ) : Cslib.Quantum.Qubits n :=
  Cslib.Quantum.ket (bitZero n)

/-- Entrywise evaluation of `ketZero`. -/
@[simp] theorem ketZero_apply (n : ℕ) (x : Fin n → Bool) :
    (ketZero n).ofLp x = if x = bitZero n then 1 else 0 := by
  simp [ketZero, Cslib.Quantum.ket_apply]

/-- `|0^n⟩` has unit norm. -/
@[simp] theorem norm_ketZero (n : ℕ) : ‖ketZero n‖ = 1 :=
  Cslib.Quantum.norm_ket (bitZero n)

/-- The maximally mixed state `|ι|⁻¹ • I` on index type `ι`. -/
noncomputable def maxMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)

/-- Entrywise formula for `maxMixed`. -/
@[simp] theorem maxMixed_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    maxMixed ι i j = if i = j then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  simp [maxMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

/-- The maximally mixed state `2⁻ᵏ • I` on `k` qubits. -/
noncomputable abbrev maxMixedQubits (k : ℕ) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  maxMixed (Fin k → Bool)

/-- On any nonempty finite index type, `maxMixed ι` is a density matrix. -/
theorem isDensityMatrix_maxMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Cslib.Quantum.IsDensityMatrix (maxMixed ι) := by
  refine ⟨?_, ?_⟩
  · have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hsmul : maxMixed ι = ((Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ) := by
      ext i j
      simp [maxMixed, Complex.real_smul]
    rw [hsmul]
    exact PosSemidef.one.smul hcard
  · have hne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [maxMixed, Matrix.trace_smul, hne]

/-- The maximally mixed state is Hermitian. -/
theorem isHermitian_maxMixed (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (maxMixed ι).IsHermitian := by
  ext i j
  simp only [maxMixed, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, eq_comm (a := j)]
  by_cases h : i = j <;> simp [h]

/-- The outer product `|v⟩⟨w|` of two vectors in `EuclideanSpace ℂ ι`. -/
noncomputable def ketBra {ι : Type*} (v w : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v.ofLp (star w.ofLp)

@[simp] theorem ketBra_apply {ι : Type*} (v w : EuclideanSpace ℂ ι) (i j : ι) :
    ketBra v w i j = v.ofLp i * star (w.ofLp j) := by
  rfl

/-- `|v⟩⟨v|` coincides with `Cslib.Quantum.pureState v`. -/
@[simp] theorem ketBra_self {ι : Type*} (v : EuclideanSpace ℂ ι) :
    ketBra v v = Cslib.Quantum.pureState v := by
  ext i j
  rw [ketBra_apply, Cslib.Quantum.pureState_apply]

/-- The adjoint of `|v⟩⟨w|` is `|w⟩⟨v|`. -/
@[simp] theorem ketBra_conjTranspose {ι : Type*} (v w : EuclideanSpace ℂ ι) :
    (ketBra v w)ᴴ = ketBra w v := by
  ext i j
  simp only [conjTranspose_apply, ketBra_apply, star_mul', star_star]
  exact mul_comm _ _

/-- Multiplying two outer products yields an inner-product scaled outer product. -/
theorem ketBra_mul_ketBra {ι : Type*} [Fintype ι] (u v w z : EuclideanSpace ℂ ι) :
    ketBra u v * ketBra w z = (inner ℂ v w) • ketBra u z := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Conjugating `|v⟩⟨w|` by a matrix `A` gives `|Av⟩⟨Aw|`. -/
theorem mul_ketBra_mul_conjTranspose {ι κ : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℂ)
    (v w : EuclideanSpace ℂ ι) :
    A * ketBra v w * Aᴴ = ketBra (A.toEuclideanLin v) (A.toEuclideanLin w) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, conjTranspose_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]

/-- The trace norm of a rank-one outer product `|v⟩⟨w|` is `‖v‖ * ‖w‖`. -/
theorem traceNorm_ketBra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : EuclideanSpace ℂ ι) :
    (ketBra v w).traceNorm = ‖v‖ * ‖w‖ := by
  have hgram : (ketBra v w)ᴴ * ketBra v w = ((‖v‖ ^ 2 : ℝ) : ℂ) • Cslib.Quantum.pureState w := by
    rw [ketBra_conjTranspose, ketBra_mul_ketBra, inner_self_eq_norm_sq_to_K, ketBra_self]
    simp [Complex.ofReal_pow]
  by_cases hw : ‖w‖ = 0
  · have hw0 : w = 0 := norm_eq_zero.mp hw
    subst hw0
    have hkb : ketBra v (0 : EuclideanSpace ℂ ι) = 0 := by
      ext i j; simp [ketBra]
    rw [hkb, Matrix.traceNorm_zero, norm_zero, mul_zero]
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    let c : ℝ := ‖v‖ / ‖w‖
    have hc : 0 ≤ c := div_nonneg (norm_nonneg v) hwpos.le
    let H : Matrix ι ι ℂ := c • Cslib.Quantum.pureState w
    have hH_psd : H.PosSemidef := (Cslib.Quantum.posSemidef_pureState w).smul hc
    have hH2 : H * H = (ketBra v w)ᴴ * ketBra v w := by
      rw [hgram]
      dsimp only [H]
      rw [Matrix.smul_mul, Matrix.mul_smul, ← ketBra_self, ketBra_mul_ketBra,
        inner_self_eq_norm_sq_to_K, ketBra_self]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_pow]
      have hreal : (c : ℂ) * ((c : ℂ) * ((‖w‖ : ℂ) ^ 2)) = (‖v‖ : ℂ) ^ 2 := by
        norm_cast
        dsimp only [c]
        field_simp [hw]
      linear_combination hreal * Cslib.Quantum.pureState w i j
    have hsqrt : CFC.sqrt ((ketBra v w)ᴴ * ketBra v w) = H :=
      CFC.sqrt_unique hH2 hH_psd.nonneg
    unfold Matrix.traceNorm
    rw [hsqrt]
    dsimp only [H]
    rw [Matrix.trace_smul, Cslib.Quantum.trace_pureState, Complex.smul_re, Complex.ofReal_re,
      smul_eq_mul]
    dsimp only [c]
    field_simp [hw]

/-- The trace norm of a positive semidefinite matrix equals the real part of its trace. -/
theorem traceNorm_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : A.traceNorm = A.trace.re := by
  have hsq : A * A = Aᴴ * A := by rw [hA.isHermitian.eq]
  have hsqrt : CFC.sqrt (Aᴴ * A) = A := CFC.sqrt_unique hsq hA.nonneg
  unfold Matrix.traceNorm
  rw [hsqrt]

/-- Every density matrix has trace norm `1`. -/
theorem traceNorm_eq_one_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) : ρ.traceNorm = 1 := by
  rw [traceNorm_of_posSemidef hρ.posSemidef, hρ.trace_eq_one, Complex.one_re]

/-- Finite-sum triangle inequality for matrix trace norm. -/
theorem traceNorm_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    Cslib.Quantum.IsDensityMatrix (ρ ⊗ₖ σ) := by
  classical
  let RA := CFC.sqrt ρ
  let RB := CFC.sqrt σ
  have hRA : RAᴴ = RA := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hRB : RBᴴ = RB := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  refine ⟨?_, ?_⟩
  · have hfac : (RA ⊗ₖ RB)ᴴ * (RA ⊗ₖ RB) = ρ ⊗ₖ σ := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hRA, hRB,
        CFC.sqrt_mul_sqrt_self _ hρ.posSemidef.nonneg,
        CFC.sqrt_mul_sqrt_self _ hσ.posSemidef.nonneg]
    rw [← hfac]
    exact posSemidef_conjTranspose_mul_self (RA ⊗ₖ RB)
  · rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]

/-- The squared Frobenius (Hilbert–Schmidt) norm `Re(Tr(Aᴴ A))` of a complex matrix. -/
noncomputable def frobNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  (Aᴴ * A).trace.re

/-- Formula for `frobNormSq A` as `Re(Tr(Aᴴ A))`. -/
theorem frobNormSq_eq_re_trace_conjTranspose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : frobNormSq A = (Aᴴ * A).trace.re := by
  rfl

/-- The Frobenius (Hilbert–Schmidt) norm `√(Re(Tr(Aᴴ A)))` of a complex matrix. -/
noncomputable def frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- The squared Frobenius norm is the sum of squared moduli of all matrix entries. -/
theorem frobNormSq_eq_sum_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    frobNormSq A = ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2 := by
  unfold frobNormSq
  rw [Matrix.trace, Complex.re_sum]
  have hterm : ∀ j : κ, ((Aᴴ * A) j j).re = ∑ i : ι, ‖A i j‖ ^ 2 := fun j => by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simp_rw [diag_apply, hterm]
  exact Finset.sum_comm

/-- The squared Frobenius norm is nonnegative. -/
theorem frobNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The Frobenius norm is nonnegative. -/
theorem frobNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- Squaring `frobNorm` recovers `frobNormSq`. -/
@[simp] theorem frobNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

/-- The squared Frobenius norm of the zero matrix is zero. -/
@[simp] theorem frobNormSq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    frobNormSq (0 : Matrix ι κ ℂ) = 0 := by
  simp [frobNormSq]

/-- The Frobenius norm of the zero matrix is zero. -/
@[simp] theorem frobNorm_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    frobNorm (0 : Matrix ι κ ℂ) = 0 := by
  simp [frobNorm]

/-- Taking conjugate transpose preserves `frobNormSq`. -/
@[simp] theorem frobNormSq_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : frobNormSq Aᴴ = frobNormSq A := by
  rw [frobNormSq_eq_sum_norm_sq, frobNormSq_eq_sum_norm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [conjTranspose_apply]

/-- Taking conjugate transpose preserves `frobNorm`. -/
@[simp] theorem frobNorm_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : frobNorm Aᴴ = frobNorm A := by
  simp [frobNorm]

/-- Scaling by a complex scalar multiplies `frobNormSq` by `‖c‖ ^ 2`. -/
theorem frobNormSq_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    frobNormSq (c • A) = ‖c‖ ^ 2 * frobNormSq A := by
  rw [frobNormSq_eq_sum_norm_sq, frobNormSq_eq_sum_norm_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_pow]

/-- Scaling by a complex scalar multiplies `frobNorm` by `‖c‖`. -/
theorem frobNorm_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  unfold frobNorm
  rw [frobNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  let emb : Matrix ι κ ℂ → EuclideanSpace ℂ (ι × κ) := fun M => WithLp.toLp 2 fun p => M p.1 p.2
  have hnorm : ∀ M : Matrix ι κ ℂ, ‖emb M‖ = frobNorm M := fun M => by
    have hsq : ‖emb M‖ ^ 2 = frobNormSq M := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, frobNormSq_eq_sum_norm_sq]
    rw [frobNorm, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hadd : emb (A + B) = emb A + emb B := rfl
  rw [← hnorm (A + B), ← hnorm A, ← hnorm B, hadd]
  exact norm_add_le (emb A) (emb B)

/-- Submultiplicativity of `frobNormSq`. -/
theorem frobNormSq_mul_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ ℂ) (B : Matrix κ ν ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  rw [frobNormSq_eq_sum_norm_sq, frobNormSq_eq_sum_norm_sq, frobNormSq_eq_sum_norm_sq]
  have hstep : ∀ i : ι, ∀ k : ν,
      ‖(A * B) i k‖ ^ 2 ≤ (∑ j : κ, ‖A i j‖ ^ 2) * (∑ j : κ, ‖B j k‖ ^ 2) := fun i k => by
    have h1 : ‖(A * B) i k‖ ≤ ∑ j : κ, ‖A i j‖ * ‖B j k‖ := by
      rw [Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
    have h2 : ‖(A * B) i k‖ ^ 2 ≤ (∑ j : κ, ‖A i j‖ * ‖B j k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖)
      (fun j => ‖B j k‖))
  calc
    ∑ i : ι, ∑ k : ν, ‖(A * B) i k‖ ^ 2
        ≤ ∑ i : ι, ∑ k : ν, (∑ j : κ, ‖A i j‖ ^ 2) * (∑ j : κ, ‖B j k‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hstep i k
    _ = (∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2) * (∑ k : ν, ∑ j : κ, ‖B j k‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    _ = (∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2) * (∑ j : κ, ∑ k : ν, ‖B j k‖ ^ 2) := by
      rw [Finset.sum_comm (f := fun k j => ‖B j k‖ ^ 2)]

/-- Submultiplicativity of `frobNorm`. -/
theorem frobNorm_mul_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ ℂ) (B : Matrix κ ν ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  unfold frobNorm
  rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
  exact Real.sqrt_le_sqrt (frobNormSq_mul_le A B)

/-- Multiplicativity of `frobNormSq` under Kronecker products. -/
theorem frobNormSq_kronecker {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    (A : Matrix ι₁ κ₁ ℂ) (B : Matrix ι₂ κ₂ ℂ) :
    frobNormSq (A ⊗ₖ B) = frobNormSq A * frobNormSq B := by
  rw [frobNormSq_eq_sum_norm_sq, frobNormSq_eq_sum_norm_sq, frobNormSq_eq_sum_norm_sq]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, norm_mul, mul_pow]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i₂ j₁ => ∑ j₂ : κ₂, ‖A i₁ j₁‖ ^ 2 * ‖B i₂ j₂‖ ^ 2)]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Finset.mul_sum]

/-- Multiplicativity of `frobNorm` under Kronecker products. -/
theorem frobNorm_kronecker {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    (A : Matrix ι₁ κ₁ ℂ) (B : Matrix ι₂ κ₂ ℂ) :
    frobNorm (A ⊗ₖ B) = frobNorm A * frobNorm B := by
  unfold frobNorm
  rw [frobNormSq_kronecker, Real.sqrt_mul (frobNormSq_nonneg A)]

/-- Reindexing both sides by equivalences preserves `frobNormSq`. -/
theorem frobNormSq_reindex {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (A : Matrix ι₁ κ₁ ℂ) :
    frobNormSq (Matrix.reindex e₁ e₂ A) = frobNormSq A := by
  rw [frobNormSq_eq_sum_norm_sq, frobNormSq_eq_sum_norm_sq]
  rw [← e₁.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e₂.sum_comp]
  simp [Matrix.reindex_apply]

/-- Reindexing both sides by equivalences preserves `frobNorm`. -/
theorem frobNorm_reindex {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (A : Matrix ι₁ κ₁ ℂ) :
    frobNorm (Matrix.reindex e₁ e₂ A) = frobNorm A := by
  unfold frobNorm
  rw [frobNormSq_reindex]

/-- Reindexing a square matrix by an equivalence preserves trace. -/
theorem trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  simpa only [Matrix.trace, diag_apply, Matrix.reindex_apply, submatrix_apply] using
    e.symm.sum_comp fun i : ι => A i i

/-- Squared Frobenius distance from the maximally mixed state equals purity minus `|ι|⁻¹`. -/
theorem frobNormSq_sub_maxMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    frobNormSq (ρ - maxMixed ι) = (ρ * ρ).trace.re - (Fintype.card ι : ℝ)⁻¹ := by
  let c : ℝ := (Fintype.card ι : ℝ)⁻¹
  have hc : maxMixed ι = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j; simp [maxMixed, c]
  have hconj : (ρ - maxMixed ι)ᴴ = ρ - maxMixed ι := by
    rw [conjTranspose_sub, hH.eq, (isHermitian_maxMixed ι).eq]
  unfold frobNormSq
  rw [hconj, hc, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul,
    trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, htr, trace_one]
  simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, mul_one]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  dsimp only [c]
  field_simp [hcard]
  ring

/-- **Cauchy–Schwarz inequality between trace norm and Frobenius norm**:
`‖A‖₁ ≤ √|ι| ‖A‖₂` for any square complex matrix `A : Matrix ι ι ℂ`. -/
theorem traceNorm_le_sqrt_card_mul_frobNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    A.traceNorm ≤ Real.sqrt (Fintype.card ι) * frobNorm A := by
  let H := CFC.sqrt (Aᴴ * A)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  have hH2 : H * H = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have htr : A.traceNorm = ∑ i : ι, hH_herm.eigenvalues i := by
    unfold Matrix.traceNorm
    have ht := hH_herm.trace_eq_sum_eigenvalues
    change (H.trace).re = _
    rw [ht, Complex.re_sum]
    simp
  have htr2 : frobNormSq A = ∑ i : ι, hH_herm.eigenvalues i ^ 2 := by
    unfold frobNormSq
    rw [← hH2]
    let U := hH_herm.eigenvectorUnitary
    let D : Matrix ι ι ℂ := diagonal fun i => (hH_herm.eigenvalues i : ℂ)
    have hUD : Unitary.conjStarAlgAut ℂ _ (star U) H = D :=
      hH_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [← Matrix.trace_conjStarAlgAut (star U) (H * H), map_mul, hUD]
    change (D * D).trace.re = _
    rw [diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hcs : (∑ i : ι, hH_herm.eigenvalues i) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i : ι, hH_herm.eigenvalues i ^ 2 := by
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := hH_herm.eigenvalues)
  rw [← htr, ← htr2] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Matrix.traceNorm_nonneg A), Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt
  exact hsqrt

/-- Reindexing a square matrix by an equivalence preserves trace norm. -/
theorem traceNorm_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (Matrix.reindex e e A).traceNorm = A.traceNorm := by
  let V : Matrix κ ι ℂ := Matrix.of fun k i => if e i = k then 1 else 0
  have hV_apply : ∀ k i, V k i = if e i = k then 1 else 0 := fun _ _ => rfl
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · rw [conjTranspose_apply, hV_apply, hV_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : e j ≠ e i := fun h => hij (e.injective h).symm
        simp [hij, hne]
    · intro k _ hk
      rw [conjTranspose_apply, hV_apply]
      simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconj : V * A * Vᴴ = Matrix.reindex e e A := by
    ext k₁ k₂
    rw [Matrix.mul_apply, Matrix.reindex_apply, submatrix_apply]
    rw [Finset.sum_eq_single (e.symm k₂)]
    · rw [Matrix.mul_apply, conjTranspose_apply, hV_apply]
      simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (e.symm k₁)]
      · rw [hV_apply]; simp
      · intro i _ hi
        have hne : e i ≠ k₁ := fun h => hi (e.symm_apply_eq.mpr h.symm).symm
        rw [hV_apply]; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have hne : e j ≠ k₂ := fun h => hj (e.symm_apply_eq.mpr h.symm).symm
      rw [conjTranspose_apply, hV_apply]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hconj]
  exact Matrix.traceNorm_isometry_conj hV A

/-- **Multiplicativity of trace norm under Kronecker products**:
`‖A ⊗ₖ B‖₁ = ‖A‖₁ ‖B‖₁`. -/
theorem traceNorm_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  let HA := CFC.sqrt (Aᴴ * A)
  let HB := CFC.sqrt (Bᴴ * B)
  have hHA_psd : HA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hHB_psd : HB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let RA := CFC.sqrt HA
  let RB := CFC.sqrt HB
  have hRA_herm : RAᴴ = RA := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hRB_herm : RBᴴ = RB := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hprod_psd : (HA ⊗ₖ HB).PosSemidef := by
    have hfac : (RA ⊗ₖ RB)ᴴ * (RA ⊗ₖ RB) = HA ⊗ₖ HB := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hRA_herm, hRB_herm,
        CFC.sqrt_mul_sqrt_self _ hHA_psd.nonneg, CFC.sqrt_mul_sqrt_self _ hHB_psd.nonneg]
    rw [← hfac]
    exact posSemidef_conjTranspose_mul_self (RA ⊗ₖ RB)
  have hsq : (HA ⊗ₖ HB) * (HA ⊗ₖ HB) = (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg]
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = HA ⊗ₖ HB :=
    CFC.sqrt_unique hsq hprod_psd.nonneg
  unfold Matrix.traceNorm
  rw [hsqrt, Matrix.trace_kronecker]
  have himA : HA.trace.im = 0 := (Complex.nonneg_iff.mp hHA_psd.trace_nonneg).2.symm
  have himB : HB.trace.im = 0 := (Complex.nonneg_iff.mp hHB_psd.trace_nonneg).2.symm
  simp only [Complex.mul_re, himA, himB, mul_zero, sub_zero]
  rfl

/-! ### Von Neumann entropy -/

/-- The **von Neumann entropy** (in bits, base 2) of a Hermitian operator `ρ`:
`S(ρ) = -Tr(ρ log₂ ρ) = -Re(Tr(ρ cfc log ρ)) / log 2`. -/
noncomputable def vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : ℝ :=
  -(ρ * cfc Real.log ρ).trace.re / Real.log 2

/-- For a Hermitian matrix `ρ`, its von Neumann entropy equals `-∑ᵢ λᵢ log₂ λᵢ`. -/
theorem vonNeumannEntropy_eq_neg_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropy ρ = -∑ i : ι, hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i) := by
  let U := hρ.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal fun i => (hρ.eigenvalues i : ℂ)
  let L : Matrix ι ι ℂ := diagonal fun i => (Real.log (hρ.eigenvalues i) : ℂ)
  have hUρ : Unitary.conjStarAlgAut ℂ _ (star U) ρ = D :=
    hρ.conjStarAlgAut_star_eigenvectorUnitary
  have hcfc : cfc Real.log ρ = Unitary.conjStarAlgAut ℂ _ U L := hρ.cfc_eq Real.log
  have hUL : Unitary.conjStarAlgAut ℂ _ (star U) (cfc Real.log ρ) = L := by
    rw [hcfc, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      star_star]
    change star (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ) * L * star (U : Matrix ι ι ℂ)) *
      (U : Matrix ι ι ℂ) = L
    simp only [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
  have htr : (ρ * cfc Real.log ρ).trace.re =
      ∑ i : ι, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) := by
    rw [← Matrix.trace_conjStarAlgAut (star U) (ρ * cfc Real.log ρ), map_mul, hUρ, hUL]
    change (D * L).trace.re = _
    rw [diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re]
  unfold vonNeumannEntropy
  rw [htr, neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.logb, mul_div_assoc]

/-! ### Arbitrary-subset partial trace and deterministic Frobenius bound -/

/-- Canonical splitting of `n`-bit strings into a subset `S` and its complement `Sᶜ`. -/
def qubitSplitEquiv {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Bool) ≃ ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Bool)

@[simp] theorem qubitSplitEquiv_apply_fst {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool)
    (i : {i : Fin n // i ∈ S}) : (qubitSplitEquiv S x).1 i = x i.1 := by
  rfl

@[simp] theorem qubitSplitEquiv_apply_snd {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool)
    (i : {i : Fin n // i ∉ S}) : (qubitSplitEquiv S x).2 i = x i.1 := by
  rfl

@[simp] theorem qubitSplitEquiv_symm_apply_of_mem {n : ℕ} (S : Finset (Fin n))
    (a : {i : Fin n // i ∈ S} → Bool) (b : {i : Fin n // i ∉ S} → Bool)
    {i : Fin n} (hi : i ∈ S) : (qubitSplitEquiv S).symm (a, b) i = a ⟨i, hi⟩ := by
  simpa [qubitSplitEquiv] using dite_eq_left hi

@[simp] theorem qubitSplitEquiv_symm_apply_of_notMem {n : ℕ} (S : Finset (Fin n))
    (a : {i : Fin n // i ∈ S} → Bool) (b : {i : Fin n // i ∉ S} → Bool)
    {i : Fin n} (hi : i ∉ S) : (qubitSplitEquiv S).symm (a, b) i = b ⟨i, hi⟩ := by
  simpa [qubitSplitEquiv] using dite_eq_right hi

/-- The **reduced matrix** `Tr_{Sᶜ}(ρ)` obtained by tracing out all qubits outside `S`. -/
def reducedState {n : ℕ} (S : Finset (Fin n))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∈ S} → Bool) ℂ :=
  Cslib.Quantum.partialTraceRight
    (Matrix.reindex (qubitSplitEquiv S) (qubitSplitEquiv S) ρ)

/-- Entrywise formula for `reducedState`. -/
theorem reducedState_apply {n : ℕ} (S : Finset (Fin n))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a₁ a₂ : {i : Fin n // i ∈ S} → Bool) :
    reducedState S ρ a₁ a₂ =
      ∑ b : {i : Fin n // i ∉ S} → Bool,
        ρ ((qubitSplitEquiv S).symm (a₁, b)) ((qubitSplitEquiv S).symm (a₂, b)) := by
  simp only [reducedState, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
    submatrix_apply]

/-- `reducedState S` is additive. -/
theorem reducedState_add {n : ℕ} (S : Finset (Fin n))
    (ρ σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    reducedState S (ρ + σ) = reducedState S ρ + reducedState S σ := by
  ext a₁ a₂; simp [reducedState_apply, Finset.sum_add_distrib]

/-- `reducedState S` is linear under scalar multiplication. -/
theorem reducedState_smul {n : ℕ} (S : Finset (Fin n)) (c : ℂ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    reducedState S (c • ρ) = c • reducedState S ρ := by
  ext a₁ a₂; simp [reducedState_apply, Finset.mul_sum]

/-- `reducedState S` preserves finite sums. -/
theorem reducedState_sum {n : ℕ} {α : Type*} (S : Finset (Fin n)) (s : Finset α)
    (f : α → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    reducedState S (∑ a ∈ s, f a) = ∑ a ∈ s, reducedState S (f a) := by
  ext a₁ a₂
  simp only [reducedState_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- `reducedState S` commutes with conjugate transpose. -/
theorem reducedState_conjTranspose {n : ℕ} (S : Finset (Fin n))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    reducedState S ρᴴ = (reducedState S ρ)ᴴ := by
  ext a₁ a₂
  simp [reducedState_apply, conjTranspose_apply, star_sum]

/-- `reducedState S` preserves density matrices. -/
theorem isDensityMatrix_reducedState {n : ℕ} (S : Finset (Fin n))
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (reducedState S ρ) := by
  unfold reducedState
  refine Cslib.Quantum.IsDensityMatrix.partialTraceRight ⟨?_, ?_⟩
  · exact hρ.posSemidef.submatrix _
  · rw [trace_reindex, hρ.trace_eq_one]

/-- `reducedState S` preserves trace. -/
theorem trace_reducedState {n : ℕ} (S : Finset (Fin n))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (reducedState S ρ).trace = ρ.trace := by
  unfold reducedState
  rw [Cslib.Quantum.trace_partialTraceRight, trace_reindex]

/-- `reducedState S` contracts trace norm. -/
theorem traceNorm_reducedState_le {n : ℕ} (S : Finset (Fin n))
    (Δ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (reducedState S Δ).traceNorm ≤ Δ.traceNorm := by
  unfold reducedState
  exact (Cslib.Quantum.traceNorm_partialTraceRight_le _).trans_eq
    (traceNorm_reindex (qubitSplitEquiv S) Δ)

/-- `reducedState S` maps the maximally mixed state on `n` qubits to the maximally mixed state on
`S`. -/
theorem reducedState_maxMixed {n : ℕ} (S : Finset (Fin n)) :
    reducedState S (maxMixed (Fin n → Bool)) = maxMixed ({i : Fin n // i ∈ S} → Bool) := by
  ext a₁ a₂
  simp only [reducedState_apply, maxMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  have hcard : Fintype.card (Fin n → Bool) =
      Fintype.card ({i : Fin n // i ∈ S} → Bool) *
        Fintype.card ({i : Fin n // i ∉ S} → Bool) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (qubitSplitEquiv S)
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard, Nat.cast_mul, mul_inv]
    have hne : (Fintype.card ({i : Fin n // i ∉ S} → Bool) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hne]
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : (qubitSplitEquiv S).symm (a₁, b) ≠ (qubitSplitEquiv S).symm (a₂, b) := by
      intro h
      exact ha (congrArg Prod.fst ((qubitSplitEquiv S).symm.injective h))
    simp [hne]

/-- **Deterministic Frobenius bound (`eq:tr_frob`)**: for any two `n`-qubit vectors `v, w` and any
subsystem `S`, `‖Tr_{Sᶜ}(|v⟩⟨w|)‖₂² ≤ ‖v‖² ‖w‖²`. -/
theorem frobNormSq_reducedState_ketBra_le {n : ℕ} (S : Finset (Fin n))
    (v w : Cslib.Quantum.Qubits n) :
    frobNormSq (reducedState S (ketBra v w)) ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  let V : Matrix ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∉ S} → Bool) ℂ :=
    Matrix.of fun a b => v.ofLp ((qubitSplitEquiv S).symm (a, b))
  let W : Matrix ({i : Fin n // i ∈ S} → Bool) ({i : Fin n // i ∉ S} → Bool) ℂ :=
    Matrix.of fun a b => w.ofLp ((qubitSplitEquiv S).symm (a, b))
  have hred : reducedState S (ketBra v w) = V * Wᴴ := by
    ext a₁ a₂
    rw [reducedState_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rfl
  have hV : frobNormSq V = ‖v‖ ^ 2 := by
    rw [frobNormSq_eq_sum_norm_sq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ a : {i : Fin n // i ∈ S} → Bool, ∑ b : {i : Fin n // i ∉ S} → Bool,
        ‖v.ofLp ((qubitSplitEquiv S).symm (a, b))‖ ^ 2) =
        ∑ p : ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool),
          ‖v.ofLp ((qubitSplitEquiv S).symm p)‖ ^ 2 :=
      (Fintype.sum_prod_type fun p => ‖v.ofLp ((qubitSplitEquiv S).symm p)‖ ^ 2).symm
    exact h1.trans ((qubitSplitEquiv S).symm.sum_comp (fun x => ‖v.ofLp x‖ ^ 2))
  have hW : frobNormSq W = ‖w‖ ^ 2 := by
    rw [frobNormSq_eq_sum_norm_sq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ a : {i : Fin n // i ∈ S} → Bool, ∑ b : {i : Fin n // i ∉ S} → Bool,
        ‖w.ofLp ((qubitSplitEquiv S).symm (a, b))‖ ^ 2) =
        ∑ p : ({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool),
          ‖w.ofLp ((qubitSplitEquiv S).symm p)‖ ^ 2 :=
      (Fintype.sum_prod_type fun p => ‖w.ofLp ((qubitSplitEquiv S).symm p)‖ ^ 2).symm
    exact h1.trans ((qubitSplitEquiv S).symm.sum_comp (fun x => ‖w.ofLp x‖ ^ 2))
  rw [hred]
  calc
    frobNormSq (V * Wᴴ) ≤ frobNormSq V * frobNormSq Wᴴ := frobNormSq_mul_le V Wᴴ
    _ = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by rw [frobNormSq_conjTranspose, hV, hW]

/-- For unit vectors `v, w`, `‖Tr_{Sᶜ}(|v⟩⟨w|)‖₂ ≤ 1` (`eq:tr_frob`). -/
theorem frobNorm_reducedState_ketBra_le_one {n : ℕ} (S : Finset (Fin n))
    {v w : Cslib.Quantum.Qubits n} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    frobNorm (reducedState S (ketBra v w)) ≤ 1 := by
  unfold frobNorm
  have h := frobNormSq_reducedState_ketBra_le S v w
  rw [hv, hw, one_pow, mul_one] at h
  exact Real.sqrt_le_one.mpr h

/-! ### `t`-fold tensor powers -/

/-- The `t`-fold tensor power `M^{\otimes t}` acting on `Fin t → ι`. -/
def tensorPowMatrix {ι : Type*} (t : ℕ) (M : Matrix ι ι ℂ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  fun x y => ∏ i : Fin t, M (x i) (y i)

@[simp] theorem tensorPowMatrix_apply {ι : Type*} (t : ℕ) (M : Matrix ι ι ℂ)
    (x y : Fin t → ι) : tensorPowMatrix t M x y = ∏ i : Fin t, M (x i) (y i) := by
  rfl

/-- The `t`-fold tensor power `ψ^{\otimes t}` in `EuclideanSpace ℂ (Fin t → ι)`. -/
noncomputable def tensorPowState {ι : Type*} (t : ℕ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin t → ι) :=
  WithLp.toLp 2 fun x => ∏ i : Fin t, ψ.ofLp (x i)

@[simp] theorem tensorPowState_apply {ι : Type*} (t : ℕ) (ψ : EuclideanSpace ℂ ι)
    (x : Fin t → ι) : (tensorPowState t ψ).ofLp x = ∏ i : Fin t, ψ.ofLp (x i) := by
  rfl

/-- Norm of a `t`-fold tensor power state is `‖ψ‖ ^ t`. -/
theorem norm_tensorPowState {ι : Type*} [Fintype ι] (t : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖tensorPowState t ψ‖ = ‖ψ‖ ^ t := by
  have hsq : ‖tensorPowState t ψ‖ ^ 2 = (‖ψ‖ ^ t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [tensorPowState_apply, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum fun (_ : Fin t) (y : ι) => ‖ψ.ofLp y‖ ^ 2]
    simp_rw [← EuclideanSpace.norm_sq_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  nlinarith [norm_nonneg (tensorPowState t ψ), pow_nonneg (norm_nonneg ψ) t]

/-- The tensor product `A ⊗ B` indexed on `Fin 2 → ι`. -/
def tensorTwo {ι : Type*} (A B : Matrix ι ι ℂ) :
    Matrix (Fin 2 → ι) (Fin 2 → ι) ℂ :=
  fun x y => A (x 0) (y 0) * B (x 1) (y 1)

@[simp] theorem tensorTwo_apply {ι : Type*} (A B : Matrix ι ι ℂ)
    (x y : Fin 2 → ι) : tensorTwo A B x y = A (x 0) (y 0) * B (x 1) (y 1) := by
  rfl

/-- `tensorPowMatrix 2 A` equals `tensorTwo A A`. -/
theorem tensorPowMatrix_two {ι : Type*} (A : Matrix ι ι ℂ) :
    tensorPowMatrix 2 A = tensorTwo A A := by
  ext x y
  simp [tensorPowMatrix, tensorTwo, Fin.prod_univ_two]

/-- `tensorTwo` is `reindex` of the Kronecker product along `finTwoArrowEquiv`. -/
theorem tensorTwo_eq_reindex_kronecker {ι : Type*} (A B : Matrix ι ι ℂ) :
    tensorTwo A B =
      Matrix.reindex (finTwoArrowEquiv ι).symm (finTwoArrowEquiv ι).symm (A ⊗ₖ B) := by
  ext x y
  simp [tensorTwo, Matrix.reindex_apply, finTwoArrowEquiv]

/-- The trace norm of `tensorTwo A B` equals `‖A‖₁ ‖B‖₁`. -/
theorem traceNorm_tensorTwo {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    (tensorTwo A B).traceNorm = A.traceNorm * B.traceNorm := by
  rw [tensorTwo_eq_reindex_kronecker, traceNorm_reindex, traceNorm_kronecker]

/-- `tensorPowMatrix` preserves matrix multiplication. -/
theorem tensorPowMatrix_mul {ι : Type*} [Fintype ι] (t : ℕ) (A B : Matrix ι ι ℂ) :
    tensorPowMatrix t (A * B) = tensorPowMatrix t A * tensorPowMatrix t B := by
  ext x y
  simp only [tensorPowMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- `tensorPowMatrix` preserves the identity matrix. -/
theorem tensorPowMatrix_one {ι : Type*} [DecidableEq ι] (t : ℕ) :
    tensorPowMatrix t (1 : Matrix ι ι ℂ) = 1 := by
  ext x y
  simp only [tensorPowMatrix, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    have ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- `tensorPowMatrix` commutes with conjugate transpose. -/
theorem tensorPowMatrix_conjTranspose {ι : Type*} (t : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPowMatrix t A)ᴴ = tensorPowMatrix t Aᴴ := by
  ext x y
  simp [tensorPowMatrix, conjTranspose_apply, star_prod]

/-- Pure state of a `t`-fold tensor power state equals the `t`-fold tensor power of the pure
state. -/
theorem pureState_tensorPowState {ι : Type*} (t : ℕ) (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.pureState (tensorPowState t ψ) =
      tensorPowMatrix t (Cslib.Quantum.pureState ψ) := by
  ext x y
  simp only [Cslib.Quantum.pureState_apply, tensorPowState, tensorPowMatrix, star_prod,
    Finset.prod_mul_distrib]

/-- The `t`-fold tensor power of a unitary matrix is unitary. -/
def tensorPowUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (U : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup (Fin t → ι) ℂ :=
  ⟨tensorPowMatrix t (U : Matrix ι ι ℂ), by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, tensorPowMatrix_conjTranspose,
      ← tensorPowMatrix_mul, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2,
      tensorPowMatrix_one]⟩

/-- Conjugating `tensorTwo A B` by `U^{\otimes 2}` conjugates each factor by `U`. -/
theorem tensorPowMatrix_two_mul_tensorTwo_mul_conj {ι : Type*} [Fintype ι]
    (U A B : Matrix ι ι ℂ) :
    tensorPowMatrix 2 U * tensorTwo A B * (tensorPowMatrix 2 U)ᴴ =
      tensorTwo (U * A * Uᴴ) (U * B * Uᴴ) := by
  rw [tensorPowMatrix_conjTranspose, tensorPowMatrix_two, tensorPowMatrix_two]
  have hmul : ∀ X₁ X₂ Y₁ Y₂ : Matrix ι ι ℂ,
      tensorTwo X₁ X₂ * tensorTwo Y₁ Y₂ = tensorTwo (X₁ * Y₁) (X₂ * Y₂) := fun X₁ X₂ Y₁ Y₂ => by
    rw [tensorTwo_eq_reindex_kronecker, tensorTwo_eq_reindex_kronecker,
      tensorTwo_eq_reindex_kronecker]
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  rw [hmul, hmul]

/-- Equivalence between `t` copies of `n` wire indices and `t * n` wire indices. -/
def copyWireEquiv (t n : ℕ) : Fin t × Fin n ≃ Fin (t * n) :=
  finProdFinEquiv

@[simp] theorem copyWireEquiv_apply (t n : ℕ) (p : Fin t × Fin n) :
    copyWireEquiv t n p = finProdFinEquiv p := by
  rfl

/-- Equivalence between `t` copies of `n`-bit strings and `(t * n)`-bit strings. -/
def copyQubitsEquiv (t n : ℕ) : (Fin t → Fin n → Bool) ≃ (Fin (t * n) → Bool) :=
  (Equiv.curry (Fin t) (Fin n) Bool).symm.trans
    (Equiv.arrowCongr (copyWireEquiv t n) (Equiv.refl Bool))

/-- `t`-copy pure state reindexed as a `(t * n)`-qubit state. -/
noncomputable def copyPureState (t n : ℕ) (ψ : Cslib.Quantum.Qubits n) :
    Matrix (Fin (t * n) → Bool) (Fin (t * n) → Bool) ℂ :=
  Matrix.reindex (copyQubitsEquiv t n) (copyQubitsEquiv t n)
    (tensorPowMatrix t (Cslib.Quantum.pureState ψ))

/-- Evaluation of `(copyQubitsEquiv t n).symm`. -/
@[simp] theorem copyQubitsEquiv_symm_apply (t n : ℕ) (x : Fin (t * n) → Bool)
    (c : Fin t) (j : Fin n) :
    (copyQubitsEquiv t n).symm x c j = x (copyWireEquiv t n (c, j)) := by
  rfl

/-- Entrywise formula for `copyPureState`. -/
theorem copyPureState_apply (t n : ℕ) (ψ : Cslib.Quantum.Qubits n)
    (x y : Fin (t * n) → Bool) :
    copyPureState t n ψ x y =
      ∏ c : Fin t, Cslib.Quantum.pureState ψ
        (fun j => x (copyWireEquiv t n (c, j)))
        (fun j => y (copyWireEquiv t n (c, j))) := by
  rfl

end Papers.arxiv_2507_18796
