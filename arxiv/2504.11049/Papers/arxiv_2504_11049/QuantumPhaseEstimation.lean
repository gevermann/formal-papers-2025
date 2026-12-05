module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Giovannetti, Seth Lloyd, Lorenzo
   Maccone, "A quantum algorithm for estimating the determinant", arXiv:2504.11049,
   https://arxiv.org/abs/2504.11049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2504_11049.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantum Phase Estimation and Uniform Quantum Spectral Sampling

This module formalizes the quantum phase estimation (QPE) circuit, the maximally mixed input state
sampling mechanism, the exact QPE outcome distribution and concentration bounds, and the continuous
von Neumann pointer variable shift model from the main text (`main.tex:58-62, 120-160`) and
Appendix B (`\labell{s:app}`, `main.tex:395-430`) of Vittorio Giovannetti, Seth Lloyd, and
Lorenzo Maccone, *"A quantum algorithm for estimating the determinant"* (`arXiv:2504.11049`).

## Main definitions

- `hamiltonianEvolution`: unitary time evolution operator `U(t) = exp(i * t * A)` (`main.tex:399`).
- `controlledEvolution`: controlled-`U(t)^x` operator coupling register `M₀` and the `m`-qubit
  pointer register `M₁` indexed by `ZMod (2 ^ m)` (`main.tex:398, 406`).
- `qpeUnitary`: full QPE unitary `(1 ⊗ QFT†) * controlledEvolution * (1 ⊗ QFT)` built on
  `Cslib.Quantum.qft` (`main.tex:402-409`).
- `qpeAmplitude`, `qpeProb`, `qpeCondPMF`: exact QPE amplitude, conditional probability `P(k | j)`,
  and conditional `PMF (ZMod (2 ^ m))` (`main.tex:410-412, 560-563`).
- `maximallyMixedState`, `qpeInitialDensityMatrix`, `qpeOutputDensityMatrix`: maximally mixed
  input state `(1 / n) ⊗ |0⟩⟨0|` and its evolved density matrix (`main.tex:121-122, 424-425`).
- `vonNeumannPointerShift`: continuous von Neumann pointer translation `|j⟩|x=0⟩ ↦ |j⟩|x=λ_j t⟩`
  (`main.tex:129-136`).

## Main results

- `hamiltonianEvolution_mem_unitaryGroup`, `hamiltonianEvolution_mulVec_eigenvector`: unitarity
  and exact eigenphase `exp(i * t * λ_j)` of `exp(i * t * A)`.
- `controlledEvolution_mem_unitaryGroup`, `qpeUnitary_mem_unitaryGroup`: unitarity of the QPE
  circuit.
- `qpeUnitary_eigenstate_apply`: exact action of `qpeUnitary A (2 * π) m` on `|j⟩ ⊗ |0⟩`.
- `isDensityMatrix_qpeInitialDensityMatrix`, `isDensityMatrix_qpeOutputDensityMatrix`: density
  matrix validity via `Cslib.Quantum.IsDensityMatrix`.
- `qpe_partialTraceLeft_diag_eq_spectral_mixture`: measuring register `M₁` after running QPE on
  `(1 / n) ⊗ |0⟩⟨0|` produces exact uniform spectral mixture probabilities
  `∑_j (1 / n) * P(k | j)` (`main.tex:422-429, 577`).
- `qpeProb_dyadic`, `qpeProb_ge_four_div_pi_sq`, `qpeProb_le_inv_four_sq`: exact recovery for
  `m`-bit dyadic phases, `4 / π^2` nearest-bin lower bound, and `1 / (4 * (2^m * δ)^2)` tail
  bound.
-/

public section

namespace Papers.arxiv_2504_11049

open scoped BigOperators Matrix Kronecker ComplexOrder
open Cslib.Quantum

section HamiltonianEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary Hamiltonian time evolution `U(t) = exp (i * t * A)` (`main.tex:399`). -/
noncomputable def hamiltonianEvolution (A : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • A)

/-- Spectral decomposition of `hamiltonianEvolution A t`:
`exp(i * t * A) = U * diag(exp(i * t * λ_j)) * Uᴴ` for Hermitian `A`. -/
theorem hamiltonianEvolution_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    hamiltonianEvolution A t =
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun j : ι ↦ Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ))) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hUU, hU'U⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := by
    have h1 : U⁻¹ * (U * Uᴴ) = U⁻¹ * 1 := congrArg (U⁻¹ * ·) hUU
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul U (Matrix.isUnit_iff_isUnit_det U |>.mp hU_unit),
      Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  have hst : A = U * Matrix.diagonal (fun j : ι ↦ (hA.eigenvalues j : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hsmul :
      (Complex.I * (t : ℂ)) • A =
        U * Matrix.diagonal (fun j : ι ↦ Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ)) * U⁻¹ := by
    conv_lhs => rw [hst]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij]
  unfold hamiltonianEvolution
  rw [hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv, Pi.exp_def]
  congr 3
  ext j
  exact (congrFun Complex.exp_eq_exp_ℂ _).symm

/-- For a Hermitian matrix `A` and real time `t`, `hamiltonianEvolution A t` is unitary. -/
theorem hamiltonianEvolution_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    hamiltonianEvolution A t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hamiltonianEvolution_spectral hA t]
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → ℂ := fun j ↦ Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ))
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hd_unit : Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, d]
      rw [mul_comm, Complex.star_def, Complex.conj_mul',
        show Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ) =
          ((t * hA.eigenvalues i : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  calc U * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal d * Uᴴ)ᴴ
      = U * Matrix.diagonal d * Uᴴ * (U * (Matrix.diagonal d)ᴴ * Uᴴ) := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = U * Matrix.diagonal d * (Uᴴ * U) * (Matrix.diagonal d)ᴴ * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * (Matrix.diagonal d)ᴴ) * Uᴴ := by
        rw [hU'U, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hd_unit, Matrix.mul_one, hUU]

/-- `hamiltonianEvolution A t` acts on each eigenvector `|j⟩` of `A` by multiplying by
`exp (i * t * λ_j)` (`main.tex:399-409`). -/
theorem hamiltonianEvolution_mulVec_eigenvector {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (t : ℝ) (j : ι) :
    hamiltonianEvolution A t *ᵥ ⇑(hA.eigenvectorBasis j) =
      Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ)) • ⇑(hA.eigenvectorBasis j) := by
  rw [hamiltonianEvolution_spectral hA t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, hA.star_eigenvectorUnitary_mulVec j]
  have hdiag :
      Matrix.diagonal (fun i : ι ↦ Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ))) *ᵥ
          Pi.single j (1 : ℂ) =
        Complex.exp (Complex.I * (t : ℂ) * (hA.eigenvalues j : ℂ)) • Pi.single j (1 : ℂ) := by
    ext i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  rw [hdiag, Matrix.mulVec_smul, hA.eigenvectorUnitary_mulVec j]

/-- Power law `U(t) ^ k = U(k * t)` for Hamiltonian evolution. -/
theorem hamiltonianEvolution_pow (A : Matrix ι ι ℂ) (t : ℝ) (k : ℕ) :
    hamiltonianEvolution A t ^ k = hamiltonianEvolution A ((k : ℝ) * t) := by
  unfold hamiltonianEvolution
  have h1 : ((k : ℤ) • ((Complex.I * (t : ℂ)) • A)) =
      (Complex.I * (((k : ℝ) * t : ℝ) : ℂ)) • A := by
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
    congr 1
    push_cast
    ring
  have h2 := Matrix.exp_zsmul (k : ℤ) ((Complex.I * (t : ℂ)) • A)
  rw [h1, zpow_natCast] at h2
  exact h2.symm

end HamiltonianEvolution

section QPECircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private instance instNeZeroTwoPow (m : ℕ) : NeZero (2 ^ m) :=
  ⟨by positivity⟩

/-- Controlled Hamiltonian evolution `c-U(t)` on `M₀ ⊗ M₁` (`ι × ZMod (2 ^ m)`), applying
`U(t)^x` to `M₀` controlled on the `m`-qubit register value `x ∈ ZMod (2 ^ m)`
(`main.tex:398, 406`). -/
noncomputable def controlledEvolution (A : Matrix ι ι ℂ) (t : ℝ) (m : ℕ) :
    Matrix (ι × ZMod (2 ^ m)) (ι × ZMod (2 ^ m)) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then (hamiltonianEvolution A t ^ p.2.val) p.1 q.1 else 0

/-- Matrix entry evaluation of `controlledEvolution`. -/
theorem controlledEvolution_apply (A : Matrix ι ι ℂ) (t : ℝ) (m : ℕ)
    (p q : ι × ZMod (2 ^ m)) :
    controlledEvolution A t m p q =
      if p.2 = q.2 then (hamiltonianEvolution A t ^ p.2.val) p.1 q.1 else 0 := by
  rfl

/-- `controlledEvolution A t m` is unitary whenever `A` is Hermitian. -/
theorem controlledEvolution_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (t : ℝ) (m : ℕ) :
    controlledEvolution A t m ∈ Matrix.unitaryGroup (ι × ZMod (2 ^ m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  rw [Matrix.mul_apply]
  have hpow_unit (k : ℕ) :
      hamiltonianEvolution A t ^ k * (hamiltonianEvolution A t ^ k)ᴴ = 1 := by
    rw [hamiltonianEvolution_pow]
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (hamiltonianEvolution_mem_unitaryGroup hA ((k : ℝ) * t))
  rw [Fintype.sum_prod_type]
  have hsum :
      ∑ i : ι, ∑ x : ZMod (2 ^ m),
        controlledEvolution A t m p (i, x) * (controlledEvolution A t m)ᴴ (i, x) q =
      if p.2 = q.2 then
        ∑ i : ι, (hamiltonianEvolution A t ^ p.2.val) p.1 i *
          (hamiltonianEvolution A t ^ p.2.val)ᴴ i q.1
      else 0 := by
    split_ifs with hpq
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single p.2]
      · simp [controlledEvolution_apply, Matrix.conjTranspose_apply, hpq]
      · intro x _ hx
        simp [controlledEvolution_apply, Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hpx : p.2 = x
      · subst hpx
        simp [controlledEvolution_apply, Matrix.conjTranspose_apply, Ne.symm hpq]
      · simp [controlledEvolution_apply, hpx]
  rw [hsum]
  split_ifs with hpq
  · have hmul :
        ∑ i : ι, (hamiltonianEvolution A t ^ p.2.val) p.1 i *
          (hamiltonianEvolution A t ^ p.2.val)ᴴ i q.1 =
        (hamiltonianEvolution A t ^ p.2.val * (hamiltonianEvolution A t ^ p.2.val)ᴴ) p.1 q.1 := by
      rfl
    rw [hmul, hpow_unit p.2.val]
    by_cases hp1 : p.1 = q.1
    · have hpq_eq : p = q := Prod.ext hp1 hpq
      rw [hp1, Matrix.one_apply_eq, hpq_eq, Matrix.one_apply_eq]
    · have hpq_ne : p ≠ q := fun h ↦ hp1 (congrArg Prod.fst h)
      rw [Matrix.one_apply_ne hp1, Matrix.one_apply_ne hpq_ne]
  · have hpq_ne : p ≠ q := fun h ↦ hpq (congrArg Prod.snd h)
    rw [Matrix.one_apply_ne hpq_ne]

/-- Full Quantum Phase Estimation unitary on `M₀ ⊗ M₁` (`ι × ZMod (2 ^ m)`), built directly from
`Cslib.Quantum.qft (2 ^ m)` and `controlledEvolution A t m` (`main.tex:402-409`).
Note that `QFT |0⟩ = (2^m)^{-1/2} ∑_x |x⟩ = H^{⊗ m} |0⟩`. -/
noncomputable def qpeUnitary (A : Matrix ι ι ℂ) (t : ℝ) (m : ℕ) :
    Matrix (ι × ZMod (2 ^ m)) (ι × ZMod (2 ^ m)) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ (qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ)ᴴ) *
    controlledEvolution A t m *
    ((1 : Matrix ι ι ℂ) ⊗ₖ (qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ))

private lemma one_kronecker_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Matrix κ κ ℂ} (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ V) ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hV ⊢
  have hstar : star ((1 : Matrix ι ι ℂ) ⊗ₖ V) = (1 : Matrix ι ι ℂ) ⊗ₖ star V := by
    ext p q
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    by_cases h : q.1 = p.1
    · rw [h, Matrix.one_apply_eq, one_mul, one_mul]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), zero_mul, star_zero, zero_mul]
  rw [hstar, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV, Matrix.one_kronecker_one]

/-- `qpeUnitary A t m` is unitary whenever `A` is Hermitian. -/
theorem qpeUnitary_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) (m : ℕ) :
    qpeUnitary A t m ∈ Matrix.unitaryGroup (ι × ZMod (2 ^ m)) ℂ := by
  unfold qpeUnitary
  have hqft : (qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ) ∈
      Matrix.unitaryGroup (ZMod (2 ^ m)) ℂ := (qft (2 ^ m)).property
  have hqftH : (qft (2 ^ m) : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ)ᴴ ∈
      Matrix.unitaryGroup (ZMod (2 ^ m)) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hqft
  have h1 := one_kronecker_mem_unitaryGroup (ι := ι) hqftH
  have h2 := controlledEvolution_mem_unitaryGroup hA t m
  have h3 := one_kronecker_mem_unitaryGroup (ι := ι) hqft
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 h2) h3

/-- Exact QPE transition amplitude for phase `φ ∈ ℝ` and outcome `k ∈ ZMod (2 ^ m)`:
`ψ(m, φ, k) = (1 / 2^m) ∑_{x : ZMod (2^m)} exp(2π i (φ - k / 2^m) x)` (`main.tex:402-412`). -/
noncomputable def qpeAmplitude (m : ℕ) (φ : ℝ) (k : ZMod (2 ^ m)) : ℂ :=
  ((2 ^ m : ℂ)⁻¹) *
    ∑ x : ZMod (2 ^ m),
      Complex.exp (2 * Real.pi * Complex.I * (φ - (k.val : ℝ) / (2 ^ m : ℝ)) * (x.val : ℝ))

/-- Exact QPE conditional outcome probability `P(k | φ) = ‖qpeAmplitude m φ k‖^2`
(`main.tex:410-412, 560-563`). -/
noncomputable def qpeProb (m : ℕ) (φ : ℝ) (k : ZMod (2 ^ m)) : ℝ :=
  ‖qpeAmplitude m φ k‖ ^ 2

/-- Nonnegativity of `qpeProb`. -/
theorem qpeProb_nonneg (m : ℕ) (φ : ℝ) (k : ZMod (2 ^ m)) :
    0 ≤ qpeProb m φ k :=
  sq_nonneg _

/-- Exact action of `qpeUnitary A (2 * π) m` on the product eigenstate `|j⟩ ⊗ |0⟩`:
each component `(i, k)` equals `(hA.eigenvectorBasis j).ofLp i * qpeAmplitude m (λ_j) k`
(`main.tex:402-412`). -/
theorem qpeUnitary_eigenstate_apply {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (m : ℕ) (j : ι)
    (i : ι) (k : ZMod (2 ^ m)) :
    (qpeUnitary A (2 * Real.pi) m *ᵥ
        fun p : ι × ZMod (2 ^ m) ↦
          (hA.eigenvectorBasis j).ofLp p.1 * (ket (0 : ZMod (2 ^ m))).ofLp p.2) (i, k) =
      (hA.eigenvectorBasis j).ofLp i * qpeAmplitude m (hA.eigenvalues j) k := by
  let Q : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ := (qft (2 ^ m) : Matrix _ _ ℂ)
  let v : ι → ℂ := ⇑(hA.eigenvectorBasis j)
  have hstep1 :
      (((1 : Matrix ι ι ℂ) ⊗ₖ Q) *ᵥ
          fun p : ι × ZMod (2 ^ m) ↦ v p.1 * (ket (0 : ZMod (2 ^ m))).ofLp p.2) =
        fun p : ι × ZMod (2 ^ m) ↦ v p.1 * (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹) := by
    rw [Matrix.kronecker_mulVec_mul, Matrix.one_mulVec]
    ext p
    congr 1
    simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hq := qft_apply_eq_exp (N := 2 ^ m) p.2 0
    dsimp only [Q]
    rw [hq]
    simp [div_eq_mul_inv]
  have hstep2 :
      controlledEvolution A (2 * Real.pi) m *ᵥ
          (fun p : ι × ZMod (2 ^ m) ↦ v p.1 * (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹)) =
        fun p : ι × ZMod (2 ^ m) ↦
          v p.1 *
            (Complex.exp (Complex.I * ((p.2.val : ℝ) * (2 * Real.pi) : ℝ) *
                (hA.eigenvalues j : ℂ)) *
              (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹)) := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, controlledEvolution_apply]
    have hsum_x (r : ι) :
        ∑ x : ZMod (2 ^ m),
          (if p.2 = x then (hamiltonianEvolution A (2 * Real.pi) ^ p.2.val) p.1 r else 0) *
            (v r * (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹)) =
          (hamiltonianEvolution A (2 * Real.pi) ^ p.2.val) p.1 r *
            (v r * (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹)) := by
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hsum_x]
    have hfactor :
        ∑ r : ι, (hamiltonianEvolution A (2 * Real.pi) ^ p.2.val) p.1 r *
            (v r * (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹)) =
          ((hamiltonianEvolution A (2 * Real.pi) ^ p.2.val) *ᵥ v) p.1 *
            (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hfactor, hamiltonianEvolution_pow, hamiltonianEvolution_mulVec_eigenvector hA,
      Pi.smul_apply, smul_eq_mul]
    ring
  unfold qpeUnitary
  change ((((1 : Matrix ι ι ℂ) ⊗ₖ Qᴴ) * controlledEvolution A (2 * Real.pi) m *
    ((1 : Matrix ι ι ℂ) ⊗ₖ Q)) *ᵥ _) (i, k) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep1, hstep2,
    Matrix.one_kronecker_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  have hfactor2 :
      ∑ x : ZMod (2 ^ m),
        star (Q x k) *
          (v i * (Complex.exp (Complex.I * ((x.val : ℝ) * (2 * Real.pi) : ℝ) *
              (hA.eigenvalues j : ℂ)) *
            (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹))) =
        v i * (((2 ^ m : ℂ)⁻¹) *
          ∑ x : ZMod (2 ^ m),
            Complex.exp
              (2 * Real.pi * Complex.I * (hA.eigenvalues j - (k.val : ℝ) / (2 ^ m : ℝ)) *
                (x.val : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hq : Q x k =
        Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (2 ^ m : ℕ)) /
          (Real.sqrt (2 ^ m : ℕ) : ℂ) := qft_apply_eq_exp x k
    rw [hq, star_div₀, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
    have hconj :
        (starRingEnd ℂ) (2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (2 ^ m : ℕ)) =
          -(2 * Real.pi * Complex.I * (k.val : ℂ) / (2 ^ m : ℂ) * (x.val : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      push_cast
      ring
    rw [hconj]
    have hsqrt :
        (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹) =
          ((2 ^ m : ℂ)⁻¹) := by
      simpa using sqrt_inv_mul_sqrt_inv (2 ^ m)
    have hexp_mul :
        Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (2 ^ m : ℂ) * (x.val : ℂ))) *
          Complex.exp (Complex.I * ((x.val : ℝ) * (2 * Real.pi) : ℝ) * (hA.eigenvalues j : ℂ)) =
          Complex.exp
            (2 * Real.pi * Complex.I * (hA.eigenvalues j - (k.val : ℝ) / (2 ^ m : ℝ)) *
              (x.val : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (2 ^ m : ℂ) * (x.val : ℂ))) /
            (Real.sqrt (2 ^ m : ℕ) : ℂ) *
            (v i * (Complex.exp (Complex.I * ((x.val : ℝ) * (2 * Real.pi) : ℝ) *
                (hA.eigenvalues j : ℂ)) *
              (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹)))
        = v i * ((((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹ *
              (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹)) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (2 ^ m : ℂ) * (x.val : ℂ))) *
              Complex.exp (Complex.I * ((x.val : ℝ) * (2 * Real.pi) : ℝ) *
                (hA.eigenvalues j : ℂ)))) := by
            rw [div_eq_mul_inv]
            ring
      _ = v i * ((2 ^ m : ℂ)⁻¹ *
            Complex.exp
              (2 * Real.pi * Complex.I * (hA.eigenvalues j - (k.val : ℝ) / (2 ^ m : ℝ)) *
                (x.val : ℝ))) := by
            rw [hsqrt, hexp_mul]
  rw [hfactor2]
  rfl

/-- Exact normalization `∑_k qpeProb m φ k = 1` for every phase `φ ∈ ℝ` and precision `m : ℕ`. -/
theorem sum_qpeProb_eq_one (m : ℕ) (φ : ℝ) :
    ∑ k : ZMod (2 ^ m), qpeProb m φ k = 1 := by
  let Q : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℂ := (qft (2 ^ m) : Matrix _ _ ℂ)
  let u : ZMod (2 ^ m) → ℂ := fun x ↦
    Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (x.val : ℂ)) /
      (Real.sqrt (2 ^ m : ℕ) : ℂ)
  have hu_norm : ∑ x : ZMod (2 ^ m), ‖u x‖ ^ 2 = 1 := by
    have hterm (x : ZMod (2 ^ m)) : ‖u x‖ ^ 2 = (2 ^ m : ℝ)⁻¹ := by
      dsimp only [u]
      rw [norm_div, show (2 * Real.pi * Complex.I * (φ : ℂ) * (x.val : ℂ)) =
          ((2 * Real.pi * φ * (x.val : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div]
      norm_cast
    simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hpos : (2 ^ m : ℝ) ≠ 0 := by positivity
    simp [hpos]
  have hQHu : ∀ k : ZMod (2 ^ m), (Qᴴ *ᵥ u) k = qpeAmplitude m φ k := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, qpeAmplitude, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hq : Q x k =
        Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (2 ^ m : ℕ)) /
          (Real.sqrt (2 ^ m : ℕ) : ℂ) := qft_apply_eq_exp x k
    rw [hq, star_div₀, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
    have hconj :
        (starRingEnd ℂ) (2 * Real.pi * Complex.I * (x.val : ℂ) * (k.val : ℂ) / (2 ^ m : ℕ)) =
          -(2 * Real.pi * Complex.I * (k.val : ℂ) / (2 ^ m : ℂ) * (x.val : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      push_cast
      ring
    rw [hconj]
    have hsqrt :
        (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 ^ m : ℕ) : ℝ) : ℂ)⁻¹) =
          ((2 ^ m : ℂ)⁻¹) := by
      simpa using sqrt_inv_mul_sqrt_inv (2 ^ m)
    dsimp only [u]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (2 ^ m : ℂ) * (x.val : ℂ))) *
            (Real.sqrt (2 ^ m : ℕ) : ℂ)⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (x.val : ℂ)) *
              (Real.sqrt (2 ^ m : ℕ) : ℂ)⁻¹)
        = ((Real.sqrt (2 ^ m : ℕ) : ℂ)⁻¹ * (Real.sqrt (2 ^ m : ℕ) : ℂ)⁻¹) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (2 ^ m : ℂ) * (x.val : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (x.val : ℂ))) := by ring
      _ = (2 ^ m : ℂ)⁻¹ *
            Complex.exp
              (2 * Real.pi * Complex.I * (φ - (k.val : ℝ) / (2 ^ m : ℝ)) * (x.val : ℝ)) := by
            rw [hsqrt, ← Complex.exp_add]
            congr 2
            push_cast
            ring
  have hQunit : Q * Qᴴ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (qft (2 ^ m)).property
  have hdot : star (Qᴴ *ᵥ u) ⬝ᵥ (Qᴴ *ᵥ u) = star u ⬝ᵥ u := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hQunit, Matrix.vecMul_one]
  have hre := congrArg Complex.re hdot
  have hsum_sq (w : ZMod (2 ^ m) → ℂ) : Complex.re (star w ⬝ᵥ w) = ∑ k, ‖w k‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [hsum_sq, hsum_sq, hu_norm] at hre
  simpa [qpeProb, hQHu] using hre

/-- Conditional QPE measurement distribution `P(k | φ)` as a `PMF (ZMod (2 ^ m))`. -/
noncomputable def qpeCondPMF (m : ℕ) (φ : ℝ) : PMF (ZMod (2 ^ m)) :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (qpeProb m φ k)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ qpeProb_nonneg m φ k), sum_qpeProb_eq_one,
      ENNReal.ofReal_one]

/-- Real probability mass of `qpeCondPMF m φ` at outcome `k`. -/
theorem toReal_qpeCondPMF_apply (m : ℕ) (φ : ℝ) (k : ZMod (2 ^ m)) :
    (qpeCondPMF m φ k).toReal = qpeProb m φ k := by
  unfold qpeCondPMF
  simp only [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (qpeProb_nonneg m φ k)

end QPECircuit

section MaximallyMixedSampling

/-- Maximally mixed density matrix `I / n` on an `n`-dimensional register (`main.tex:121-122`). -/
noncomputable def maximallyMixedState (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

/-- Initial bipartite density matrix `(I / n) ⊗ |0⟩⟨0|` for uniform quantum spectral sampling
(`main.tex:424-425`). -/
noncomputable def qpeInitialDensityMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    Matrix (ι × ZMod (2 ^ m)) (ι × ZMod (2 ^ m)) ℂ :=
  maximallyMixedState ι ⊗ₖ pureState (ket (0 : ZMod (2 ^ m)))

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Output bipartite density matrix after running `qpeUnitary A t m` on `(I / n) ⊗ |0⟩⟨0|`. -/
noncomputable def qpeOutputDensityMatrix (A : Matrix ι ι ℂ) (t : ℝ) (m : ℕ) :
    Matrix (ι × ZMod (2 ^ m)) (ι × ZMod (2 ^ m)) ℂ :=
  qpeUnitary A t m * qpeInitialDensityMatrix ι m * (qpeUnitary A t m)ᴴ

/-- `maximallyMixedState ι` is a valid quantum density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_maximallyMixedState :
    IsDensityMatrix (maximallyMixedState ι) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · unfold maximallyMixedState
    have hsmul : ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) =
        (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      push_cast
      rfl
    rw [hsmul]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one
      (Complex.zero_le_real.mpr (inv_nonneg.mpr hcard_pos.le))
  · unfold maximallyMixedState
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hcard_ne]

/-- `qpeInitialDensityMatrix ι m` is a valid density matrix. -/
theorem isDensityMatrix_qpeInitialDensityMatrix (m : ℕ) :
    IsDensityMatrix (qpeInitialDensityMatrix ι m) := by
  have h0 : IsDensityMatrix (pureState (ket (0 : ZMod (2 ^ m)))) :=
    isDensityMatrix_pureState (norm_ket (0 : ZMod (2 ^ m)))
  have hm := isDensityMatrix_maximallyMixedState (ι := ι)
  refine ⟨hm.posSemidef.kronecker h0.posSemidef, ?_⟩
  unfold qpeInitialDensityMatrix
  rw [Matrix.trace_kronecker, hm.trace_eq_one, h0.trace_eq_one, mul_one]

/-- `qpeOutputDensityMatrix A t m` is a valid density matrix for any Hermitian `A`. -/
theorem isDensityMatrix_qpeOutputDensityMatrix {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (t : ℝ) (m : ℕ) :
    IsDensityMatrix (qpeOutputDensityMatrix A t m) :=
  (isDensityMatrix_qpeInitialDensityMatrix (ι := ι) m).conj_unitary
    (qpeUnitary_mem_unitaryGroup hA t m)

omit [Nonempty ι] in
/-- **Uniform Quantum Spectral Sampling Theorem** (`main.tex:58-62, 155-158, 422-429, 577`):
applying `qpeUnitary A (2 * π) m` to the maximally mixed system state `(I / n) ⊗ |0⟩⟨0|` and
tracing out the system register `M₀` (`Cslib.Quantum.partialTraceLeft`) produces pointer-register
measurement probabilities equal to the exact uniform mixture
`P(k) = ∑_j (1 / n) * P_QPE(k | λ_j)`. -/
theorem qpe_partialTraceLeft_diag_eq_spectral_mixture {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (m : ℕ) (k : ZMod (2 ^ m)) :
    partialTraceLeft (qpeOutputDensityMatrix A (2 * Real.pi) m) k k =
      ((∑ j : ι, (Fintype.card ι : ℝ)⁻¹ * qpeProb m (hA.eigenvalues j) k : ℝ) : ℂ) := by
  let V : Matrix (ι × ZMod (2 ^ m)) (ι × ZMod (2 ^ m)) ℂ := qpeUnitary A (2 * Real.pi) m
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hU_sum (i₁ i₂ : ι) :
      ∑ j : ι, (hA.eigenvectorBasis j).ofLp i₁ * star ((hA.eigenvectorBasis j).ofLp i₂) =
        (1 : Matrix ι ι ℂ) i₁ i₂ := by
    have h := congrFun (congrFun hUU i₁) i₂
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hA.eigenvectorUnitary_apply] using h
  -- Express `qpeInitialDensityMatrix` as `(1 / n) ∑_j |ψ_j⟩⟨ψ_j|` with `|ψ_j⟩ = |j⟩ ⊗ |0⟩`.
  let ψ : ι → ι × ZMod (2 ^ m) → ℂ := fun j p ↦
    (hA.eigenvectorBasis j).ofLp p.1 * (ket (0 : ZMod (2 ^ m))).ofLp p.2
  have hinit_entry (p q : ι × ZMod (2 ^ m)) :
      qpeInitialDensityMatrix ι m p q =
        ((Fintype.card ι : ℂ)⁻¹) * ∑ j : ι, ψ j p * star (ψ j q) := by
    unfold qpeInitialDensityMatrix maximallyMixedState
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply]
    have hmul :
        ∑ j : ι, ψ j p * star (ψ j q) =
          (∑ j : ι, (hA.eigenvectorBasis j).ofLp p.1 * star ((hA.eigenvectorBasis j).ofLp q.1)) *
            ((ket (0 : ZMod (2 ^ m))).ofLp p.2 * star ((ket (0 : ZMod (2 ^ m))).ofLp q.2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ψ, star_mul']
      ring
    rw [hmul, hU_sum p.1 q.1]
    ring
  have hout_entry (i : ι) :
      qpeOutputDensityMatrix A (2 * Real.pi) m (i, k) (i, k) =
        ((Fintype.card ι : ℂ)⁻¹) *
          ∑ j : ι, ((V *ᵥ ψ j) (i, k)) * star ((V *ᵥ ψ j) (i, k)) := by
    unfold qpeOutputDensityMatrix
    change (V * qpeInitialDensityMatrix ι m * Vᴴ) (i, k) (i, k) = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    trans ∑ q : ι × ZMod (2 ^ m), ∑ p : ι × ZMod (2 ^ m),
        V (i, k) p * (((Fintype.card ι : ℂ)⁻¹) * ∑ j : ι, ψ j p * star (ψ j q)) *
          star (V (i, k) q)
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hinit_entry p q]
    · trans ((Fintype.card ι : ℂ)⁻¹) *
          ∑ j : ι, (∑ p : ι × ZMod (2 ^ m), V (i, k) p * ψ j p) *
            star (∑ q : ι × ZMod (2 ^ m), V (i, k) q * ψ j q)
      · rw [Finset.mul_sum]
        have hswap1 :
            ∑ q : ι × ZMod (2 ^ m), ∑ p : ι × ZMod (2 ^ m),
              V (i, k) p * (((Fintype.card ι : ℂ)⁻¹) * ∑ j : ι, ψ j p * star (ψ j q)) *
                star (V (i, k) q) =
            ∑ q : ι × ZMod (2 ^ m), ∑ p : ι × ZMod (2 ^ m), ∑ j : ι,
              ((Fintype.card ι : ℂ)⁻¹) *
                ((V (i, k) p * ψ j p) * star (V (i, k) q * ψ j q)) := by
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_mul (V (i, k) q) (ψ j q)]
          ring
        rw [hswap1]
        conv_lhs =>
          arg 2; ext q
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [← Finset.mul_sum]
        congr 1
        rw [star_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
      · rfl
  rw [partialTraceLeft_apply]
  simp only [hout_entry]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner (j : ι) :
      ∑ i : ι, (V *ᵥ ψ j) (i, k) * star ((V *ᵥ ψ j) (i, k)) =
        (qpeProb m (hA.eigenvalues j) k : ℂ) := by
    have hact (i : ι) :
        (V *ᵥ ψ j) (i, k) =
          (hA.eigenvectorBasis j).ofLp i * qpeAmplitude m (hA.eigenvalues j) k :=
      qpeUnitary_eigenstate_apply hA m j i k
    simp only [hact, star_mul]
    have hfac :
        ∑ i : ι,
          (hA.eigenvectorBasis j).ofLp i * qpeAmplitude m (hA.eigenvalues j) k *
            (star (qpeAmplitude m (hA.eigenvalues j) k) * star ((hA.eigenvectorBasis j).ofLp i)) =
          (∑ i : ι, (hA.eigenvectorBasis j).ofLp i * star ((hA.eigenvectorBasis j).ofLp i)) *
            (qpeAmplitude m (hA.eigenvalues j) k * star (qpeAmplitude m (hA.eigenvalues j) k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac]
    have hv_one :
        ∑ i : ι, (hA.eigenvectorBasis j).ofLp i * star ((hA.eigenvectorBasis j).ofLp i) = 1 := by
      have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
      have hdiag := congrFun (congrFun hU'U j) j
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        hA.eigenvectorUnitary_apply] at hdiag
      rw [← hdiag]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hprob :
        qpeAmplitude m (hA.eigenvalues j) k * star (qpeAmplitude m (hA.eigenvalues j) k) =
          (qpeProb m (hA.eigenvalues j) k : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', qpeProb]
      norm_cast
    rw [hv_one, one_mul, hprob]
  simp only [hinner]
  push_cast
  rw [Finset.mul_sum]

end MaximallyMixedSampling

section QPEConcentration

private lemma norm_exp_I_sub_one (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := by
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
    have hcs : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    have hsc2 := Real.sin_sq_add_cos_sq x
    rw [mul_pow, sq_abs]
    nlinarith
  have hnn1 : 0 ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.sin (x / 2)| := mul_nonneg (by norm_num) (abs_nonneg _)
  nlinarith [sq_nonneg (‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ - 2 * |Real.sin (x / 2)|)]

private lemma abs_sin_eq_sin_abs {x : ℝ} (hx : |x| ≤ Real.pi) :
    |Real.sin x| = Real.sin |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi h (by rwa [abs_of_nonneg h] at hx))]
  · rw [abs_of_neg h] at hx ⊢
    have hnn : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hx
    rw [Real.sin_neg] at hnn
    rw [abs_of_nonpos (by linarith), Real.sin_neg]

private lemma qpeAmplitude_eq_geom_sum (m : ℕ) (φ : ℝ) (k : ZMod (2 ^ m)) :
    qpeAmplitude m φ k =
      ((2 ^ m : ℂ)⁻¹) *
        ∑ x ∈ Finset.range (2 ^ m),
          (Complex.exp ((2 * Real.pi * (φ - (k.val : ℝ) / (2 ^ m : ℝ)) : ℝ) * Complex.I)) ^ x := by
  unfold qpeAmplitude
  congr 1
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
    (fun x _ y _ h ↦ ZMod.val_injective (2 ^ m) h)
    (fun b hb ↦ ⟨(b : ZMod (2 ^ m)), Finset.mem_univ _, by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]⟩)
    fun x _ ↦ ?_
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Exact dyadic phase recovery**: when `φ = k₀ / 2^m` for `k₀ ∈ ZMod (2 ^ m)`, QPE returns
`k₀` with probability `1` and every other outcome with probability `0` (`main.tex:410-412`). -/
theorem qpeProb_dyadic (m : ℕ) (k₀ k : ZMod (2 ^ m)) :
    qpeProb m ((k₀.val : ℝ) / (2 ^ m : ℝ)) k = if k = k₀ then 1 else 0 := by
  unfold qpeProb
  rw [qpeAmplitude_eq_geom_sum]
  set δ : ℝ := (k₀.val : ℝ) / (2 ^ m : ℝ) - (k.val : ℝ) / (2 ^ m : ℝ)
  set z : ℂ := Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I)
  split_ifs with hk
  · subst hk
    have hδ : δ = 0 := sub_self _
    have hz : z = 1 := by simp [z, hδ]
    rw [hz]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hne : (2 ^ m : ℂ) ≠ 0 := by positivity
    push_cast
    rw [inv_mul_cancel₀ hne, norm_one, one_pow]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      have hnorm := norm_exp_I_sub_one (2 * Real.pi * δ)
      change ‖z - 1‖ = _ at hnorm
      rw [hz1, sub_self, norm_zero] at hnorm
      have hsin : Real.sin (Real.pi * δ) = 0 := by
        have h1 : |Real.sin (2 * Real.pi * δ / 2)| = 0 := by linarith
        simpa [show 2 * Real.pi * δ / 2 = Real.pi * δ by ring] using abs_eq_zero.mp h1
      have hlt1 : (k₀.val : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast k₀.val_lt
      have hlt2 : (k.val : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast k.val_lt
      have hpos : (0 : ℝ) < 2 ^ m := by positivity
      have hδ_abs : |δ| < 1 := by
        rw [abs_lt]
        have h01 : 0 ≤ (k₀.val : ℝ) / (2 ^ m : ℝ) := by positivity
        have h02 : 0 ≤ (k.val : ℝ) / (2 ^ m : ℝ) := by positivity
        have h11 : (k₀.val : ℝ) / (2 ^ m : ℝ) < 1 := (div_lt_one hpos).mpr hlt1
        have h12 : (k.val : ℝ) / (2 ^ m : ℝ) < 1 := (div_lt_one hpos).mpr hlt2
        constructor <;> linarith
      have hδ_ne : δ ≠ 0 := by
        intro h0
        have heq_val : (k₀.val : ℝ) = (k.val : ℝ) := by
          have : (k₀.val : ℝ) / (2 ^ m : ℝ) = (k.val : ℝ) / (2 ^ m : ℝ) := sub_eq_zero.mp h0
          exact (div_left_inj₀ hpos.ne').mp this
        have hnat : k₀.val = k.val := by exact_mod_cast heq_val
        exact hk (ZMod.val_injective (2 ^ m) hnat.symm)
      rcases lt_or_gt_of_ne hδ_ne with hneg | hposδ
      · have hpi_neg : -Real.pi < Real.pi * δ := by
          have : -1 < δ := (abs_lt.mp hδ_abs).1
          nlinarith [Real.pi_pos]
        have hpi_lt0 : Real.pi * δ < 0 := mul_neg_of_pos_of_neg Real.pi_pos hneg
        have hneg_sin : Real.sin (Real.pi * δ) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(Real.pi * δ) by linarith)
            (show -(Real.pi * δ) < Real.pi by linarith)
          rw [Real.sin_neg] at this
          linarith
        linarith
      · have hpi_pos : 0 < Real.pi * δ := mul_pos Real.pi_pos hposδ
        have hpi_lt : Real.pi * δ < Real.pi := by
          have : δ < 1 := (abs_lt.mp hδ_abs).2
          nlinarith [Real.pi_pos]
        have hpos_sin : 0 < Real.sin (Real.pi * δ) := Real.sin_pos_of_pos_of_lt_pi hpi_pos hpi_lt
        linarith
    rw [geom_sum_eq hz_ne]
    have hz_pow : z ^ (2 ^ m) = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (2 ^ m : ℕ) * (((2 * Real.pi * δ : ℝ) : ℂ) * Complex.I) =
          (((k₀.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hpos : (2 ^ m : ℂ) ≠ 0 := by positivity
        dsimp only [δ]
        push_cast
        field_simp [hpos]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((k₀.val : ℤ) - (k.val : ℤ))
    rw [hz_pow, sub_self, zero_div, mul_zero, norm_zero, zero_pow two_ne_zero]

/-- Exact trigonometric formula for `‖qpeAmplitude m φ k‖` whenever `e^{2π i δ} ≠ 1`,
where `δ = φ - k / 2^m`. -/
theorem norm_qpeAmplitude_eq_sin_div (m : ℕ) (φ : ℝ) (k : ZMod (2 ^ m))
    (hsin : Real.sin (Real.pi * (φ - (k.val : ℝ) / (2 ^ m : ℝ))) ≠ 0) :
    ‖qpeAmplitude m φ k‖ =
      |Real.sin (Real.pi * (2 ^ m : ℝ) * (φ - (k.val : ℝ) / (2 ^ m : ℝ)))| /
        ((2 ^ m : ℝ) * |Real.sin (Real.pi * (φ - (k.val : ℝ) / (2 ^ m : ℝ)))|) := by
  set δ : ℝ := φ - (k.val : ℝ) / (2 ^ m : ℝ)
  set z : ℂ := Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I)
  have hz_ne : z ≠ 1 := by
    intro hz1
    have h := norm_exp_I_sub_one (2 * Real.pi * δ)
    change ‖z - 1‖ = _ at h
    rw [hz1, sub_self, norm_zero] at h
    have h0 : |Real.sin (Real.pi * δ)| = 0 := by
      have : 2 * Real.pi * δ / 2 = Real.pi * δ := by ring
      rw [this] at h
      linarith
    exact hsin (abs_eq_zero.mp h0)
  rw [qpeAmplitude_eq_geom_sum, geom_sum_eq hz_ne, norm_mul, norm_inv, norm_div]
  have hM : ‖(2 ^ m : ℂ)‖ = (2 ^ m : ℝ) := by
    rw [norm_pow, Complex.norm_ofNat]
  have hpow : z ^ (2 ^ m) = Complex.exp ((2 * Real.pi * (2 ^ m : ℝ) * δ : ℝ) * Complex.I) := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hM, hpow, norm_exp_I_sub_one, norm_exp_I_sub_one]
  rw [show 2 * Real.pi * (2 ^ m : ℝ) * δ / 2 = Real.pi * (2 ^ m : ℝ) * δ by ring,
    show 2 * Real.pi * δ / 2 = Real.pi * δ by ring]
  have hsin_abs : |Real.sin (Real.pi * δ)| ≠ 0 := abs_ne_zero.mpr hsin
  have hM_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
  field_simp [hsin_abs, hM_ne]

/-- **QPE nearest-bin lower bound**: if `|φ - k / 2^m| ≤ 1 / (2 * 2^m)`, then
`qpeProb m φ k ≥ 4 / π^2` (`main.tex:151-155, 410-412`). -/
theorem qpeProb_ge_four_div_pi_sq (m : ℕ) (φ : ℝ) (k : ZMod (2 ^ m))
    (hclose : |φ - (k.val : ℝ) / (2 ^ m : ℝ)| ≤ 1 / (2 * (2 ^ m : ℝ))) :
    4 / Real.pi ^ 2 ≤ qpeProb m φ k := by
  set δ : ℝ := φ - (k.val : ℝ) / (2 ^ m : ℝ)
  have hM_pos : (0 : ℝ) < 2 ^ m := by positivity
  by_cases hδ0 : δ = 0
  · unfold qpeProb
    rw [qpeAmplitude_eq_geom_sum]
    have h1 : Complex.exp ((2 * Real.pi * δ : ℝ) * Complex.I) = 1 := by simp [hδ0]
    rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity : (2 ^ m : ℂ) ≠ 0), norm_one, one_pow]
    have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_one (pow_pos Real.pi_pos 2)]
    nlinarith
  · have hδ_pos : 0 < |δ| := abs_pos.mpr hδ0
    have hM_ge : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hMδ_le : Real.pi * (2 ^ m : ℝ) * |δ| ≤ Real.pi / 2 := by
      have h1 : (2 ^ m : ℝ) * |δ| ≤ 1 / 2 := by
        calc (2 ^ m : ℝ) * |δ| ≤ (2 ^ m : ℝ) * (1 / (2 * (2 ^ m : ℝ))) :=
              mul_le_mul_of_nonneg_left hclose hM_pos.le
          _ = 1 / 2 := by field_simp
      nlinarith [Real.pi_pos]
    have hδ_le : Real.pi * |δ| ≤ Real.pi / 2 := by
      have : |δ| ≤ (2 ^ m : ℝ) * |δ| := le_mul_of_one_le_left hδ_pos.le hM_ge
      nlinarith [Real.pi_pos]
    have habs_piδ : |Real.pi * δ| = Real.pi * |δ| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
    have habs_piMδ : |Real.pi * (2 ^ m : ℝ) * δ| = Real.pi * (2 ^ m : ℝ) * |δ| := by
      rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hM_pos)]
    have hsin_eq_den : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
      rw [abs_sin_eq_sin_abs (by rw [habs_piδ]; linarith [Real.pi_pos]), habs_piδ]
    have hsin_eq_num :
        |Real.sin (Real.pi * (2 ^ m : ℝ) * δ)| = Real.sin (Real.pi * (2 ^ m : ℝ) * |δ|) := by
      rw [abs_sin_eq_sin_abs (by rw [habs_piMδ]; linarith [Real.pi_pos]), habs_piMδ]
    have hsin_pos : 0 < Real.sin (Real.pi * |δ|) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hδ_pos) (by linarith [Real.pi_pos])
    have hsin_ne : Real.sin (Real.pi * δ) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hsin_eq_den
      linarith
    have hnorm := norm_qpeAmplitude_eq_sin_div m φ k hsin_ne
    have hnum_ge : 2 * (2 ^ m : ℝ) * |δ| ≤ |Real.sin (Real.pi * (2 ^ m : ℝ) * δ)| := by
      have hjordan := Real.mul_le_sin
        (mul_nonneg (mul_nonneg Real.pi_pos.le hM_pos.le) hδ_pos.le) hMδ_le
      rw [hsin_eq_num]
      have hsimpl : 2 / Real.pi * (Real.pi * (2 ^ m : ℝ) * |δ|) = 2 * (2 ^ m : ℝ) * |δ| := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hden_le : |Real.sin (Real.pi * δ)| ≤ Real.pi * |δ| := by
      rw [hsin_eq_den]
      exact Real.sin_le (mul_nonneg Real.pi_pos.le hδ_pos.le)
    have hratio : 2 / Real.pi ≤ ‖qpeAmplitude m φ k‖ := by
      rw [hnorm]
      have hden_pos : 0 < (2 ^ m : ℝ) * |Real.sin (Real.pi * δ)| :=
        mul_pos hM_pos (abs_pos.mpr hsin_ne)
      rw [div_le_div_iff₀ Real.pi_pos hden_pos]
      calc 2 * ((2 ^ m : ℝ) * |Real.sin (Real.pi * δ)|)
          ≤ 2 * ((2 ^ m : ℝ) * (Real.pi * |δ|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_le hM_pos.le) (by norm_num)
        _ = (2 * (2 ^ m : ℝ) * |δ|) * Real.pi := by ring
        _ ≤ |Real.sin (Real.pi * (2 ^ m : ℝ) * δ)| * Real.pi :=
            mul_le_mul_of_nonneg_right hnum_ge Real.pi_pos.le
    unfold qpeProb
    have hsq : (2 / Real.pi) ^ 2 ≤ ‖qpeAmplitude m φ k‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio 2
    linarith [show (2 / Real.pi) ^ 2 = 4 / Real.pi ^ 2 by ring]

/-- **QPE inverse-square tail bound**: whenever `0 < |φ - k / 2^m| ≤ 1 / 2`, the outcome
probability decays as `qpeProb m φ k ≤ 1 / (4 * (2^m * (φ - k / 2^m))^2)`
(`main.tex:151-155, 410-412`). -/
theorem qpeProb_le_inv_four_sq (m : ℕ) (φ : ℝ) (k : ZMod (2 ^ m))
    (hpos : 0 < |φ - (k.val : ℝ) / (2 ^ m : ℝ)|)
    (hle : |φ - (k.val : ℝ) / (2 ^ m : ℝ)| ≤ 1 / 2) :
    qpeProb m φ k ≤ 1 / (4 * ((2 ^ m : ℝ) * (φ - (k.val : ℝ) / (2 ^ m : ℝ))) ^ 2) := by
  set δ : ℝ := φ - (k.val : ℝ) / (2 ^ m : ℝ)
  have hM_pos : (0 : ℝ) < 2 ^ m := by positivity
  have hpiδ_le : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have habs_piδ : |Real.pi * δ| = Real.pi * |δ| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hsin_ge : 2 * |δ| ≤ |Real.sin (Real.pi * δ)| := by
    have hjordan := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hpos.le) hpiδ_le
    rw [abs_sin_eq_sin_abs (by rw [habs_piδ]; linarith [Real.pi_pos]), habs_piδ]
    have hsimpl : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by field_simp [Real.pi_ne_zero]
    linarith
  have hsin_ne : Real.sin (Real.pi * δ) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hsin_ge
    linarith
  have hnorm := norm_qpeAmplitude_eq_sin_div m φ k hsin_ne
  have hratio : ‖qpeAmplitude m φ k‖ ≤ 1 / (2 * (2 ^ m : ℝ) * |δ|) := by
    rw [hnorm]
    have hden_pos : 0 < (2 ^ m : ℝ) * |Real.sin (Real.pi * δ)| :=
      mul_pos hM_pos (abs_pos.mpr hsin_ne)
    have hden2_pos : 0 < 2 * (2 ^ m : ℝ) * |δ| := by positivity
    rw [div_le_div_iff₀ hden_pos hden2_pos]
    calc |Real.sin (Real.pi * (2 ^ m : ℝ) * δ)| * (2 * (2 ^ m : ℝ) * |δ|)
        ≤ 1 * (2 * (2 ^ m : ℝ) * |δ|) :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) hden2_pos.le
      _ = (2 ^ m : ℝ) * (2 * |δ|) := by ring
      _ ≤ (2 ^ m : ℝ) * |Real.sin (Real.pi * δ)| := mul_le_mul_of_nonneg_left hsin_ge hM_pos.le
      _ = 1 * ((2 ^ m : ℝ) * |Real.sin (Real.pi * δ)|) := (one_mul _).symm
  unfold qpeProb
  have hsq : ‖qpeAmplitude m φ k‖ ^ 2 ≤ (1 / (2 * (2 ^ m : ℝ) * |δ|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hratio 2
  have heq : (1 / (2 * (2 ^ m : ℝ) * |δ|)) ^ 2 = 1 / (4 * ((2 ^ m : ℝ) * δ) ^ 2) := by
    rw [div_pow, one_pow, mul_pow, mul_pow, sq_abs]
    ring
  linarith

end QPEConcentration

section VonNeumannPointer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuous von Neumann pointer variable evolution (`main.tex:129-136`): applying
`exp(-i t A ⊗ P)` to `∑_j ψ_j |j⟩ ⊗ |φ⟩` shifts the pointer wavepacket of eigenstate `|j⟩` by
`λ_j * t`. -/
noncomputable def vonNeumannPointerShift {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (t : ℝ) (ψ : ι → ℂ) (φ : ℝ → ℂ) (j : ι) (x : ℝ) : ℂ :=
  ψ j * φ (x - hA.eigenvalues j * t)

/-- At `t = 0`, `vonNeumannPointerShift` is the unshifted initial product state `ψ_j * φ(x)`. -/
theorem vonNeumannPointerShift_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (ψ : ι → ℂ) (φ : ℝ → ℂ) (j : ι) (x : ℝ) :
    vonNeumannPointerShift hA 0 ψ φ j x = ψ j * φ x := by
  unfold vonNeumannPointerShift
  simp

/-- One-parameter group composition law for `vonNeumannPointerShift`. -/
theorem vonNeumannPointerShift_add {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (t₁ t₂ : ℝ) (ψ : ι → ℂ) (φ : ℝ → ℂ) (j : ι) (x : ℝ) :
    vonNeumannPointerShift hA (t₁ + t₂) ψ φ j x =
      vonNeumannPointerShift hA t₂ ψ (fun y ↦ φ (y - hA.eigenvalues j * t₁)) j x := by
  unfold vonNeumannPointerShift
  congr 2
  ring

end VonNeumannPointer

end Papers.arxiv_2504_11049

end
