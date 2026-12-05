module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Definitions for Catalytic Tomography of Ground States (`arXiv:2512.10247`)

This module establishes the foundational mathematical definitions and operator identities for
Chi-Fang Chen and Robbie King, *"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`,
Sections 2 and 4):

## Main definitions

* `expectation`, `expectationRe`: expectation value `⟨ψ|A|ψ⟩` of an operator `A` on a state `ψ`.
* `IsGappedGroundState`: a Hermitian Hamiltonian `H` with normalized ground state `ψ₀` and
  spectral gap at least `Δ ≥ 0` (Section 2).
* `eigenProj`: rank-1 eigenprojector `|ψ_j⟩⟨ψ_j|` associated to `hH.eigenvectorBasis j`.
* `timeEvolution`: unitary time evolution `e^{i H t}`.
* `heisenbergEvol`: Heisenberg time evolution `A(t) = e^{i H t} A e^{-i H t}` (Section 4).
* `bohrFreqs`, `bohrComponent`: Bohr frequency spectrum `B(H)` and energy-change decomposition
  `A = ∑_{ν ∈ B(H)} A_ν` (Section 4).
* `fourierTransform`, `filteredOp`, `truncatedFilteredOp`: unitary-convention Fourier transform
  `f̂(ν) = (2π)^{-1/2} ∫ e^{-i ν t} f(t) dt`, filtered operator `Â_f`, and truncated filtered
  operator `Â_{f,T}` (Section 4 & Appendix B).
* `topLeftBlock`, `IsBlockEncoding`: unitary `ε`-approximate block-encoding of a matrix `A`
  (Section 2 & Appendix A).

## Main results

* `sum_bohrComponent_eq`, `bohrComponent_conjTranspose`: Bohr decomposition and adjoint symmetry.
* `heisenbergEvol_eq_sum_bohr`, `filteredOp_eq_sum_bohr`, `isHermitian_filteredOp`: spectral
  formulas and Hermiticity of filtered operators.
* `l2_opNorm_timeEvolution_sub_le`: Duhamel sensitivity bound
  `‖e^{i H₁ t} - e^{i H₂ t}‖ ≤ |t| ‖H₁ - H₂‖`.
* `traceDistance_pureState_le_norm_sub`: pure-state trace distance bounded by Hilbert-space norm
  difference.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory

section BasicOperators

variable {ι : Type*}

/-- A pure state matrix is Hermitian. -/
theorem isHermitian_pureState (ψ : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState ψ).IsHermitian :=
  (Cslib.Quantum.posSemidef_pureState ψ).isHermitian

variable [Fintype ι] [DecidableEq ι]

/-- Complex expectation value `⟨ψ | A | ψ⟩` of an operator `A` in state `ψ`. -/
noncomputable def expectation (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℂ :=
  inner ℂ ψ (A.toEuclideanLin ψ)

/-- Real part of the expectation value `⟨ψ | A | ψ⟩`. -/
noncomputable def expectationRe (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  (expectation A ψ).re

/-- Evaluation of `Matrix.toEuclideanCLM` equals `Matrix.toEuclideanLin`. -/
theorem toEuclideanCLM_apply_eq (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ = A.toEuclideanLin ψ := by
  have h := Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (n := ι) (𝕜 := ℂ) A
  exact DFunLike.congr_fun h ψ

/-- The identity matrix acts as the identity via `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply (ψ : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin ψ = ψ := by
  ext i
  simp

/-- Matrix multiplication corresponds to composition under `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin ψ = A.toEuclideanLin (B.toEuclideanLin ψ) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Expectation value in terms of matrix-vector dot product. -/
theorem expectation_eq_dotProduct (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    expectation A ψ = star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp) := by
  simp only [expectation, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  rw [dotProduct_comm]

/-- Expectation value expressed as a trace against the rank-1 pure state density matrix. -/
theorem expectation_eq_trace_mul_pureState (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    expectation A ψ = (A * Cslib.Quantum.pureState ψ).trace := by
  rw [expectation_eq_dotProduct]
  calc
    star ψ.ofLp ⬝ᵥ A *ᵥ ψ.ofLp
      = ∑ i, star (ψ.ofLp i) * ∑ j, A i j * ψ.ofLp j := rfl
    _ = ∑ i, ∑ j, star (ψ.ofLp i) * (A i j * ψ.ofLp j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i, ∑ j, A i j * (ψ.ofLp j * star (ψ.ofLp i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (A * Cslib.Quantum.pureState ψ).trace := by
        change ∑ i, ∑ j, A i j * (ψ.ofLp j * star (ψ.ofLp i)) =
          ∑ i, (A * Cslib.Quantum.pureState ψ) i i
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply]

/-- For a Hermitian operator, the expectation value is real. -/
theorem expectation_im_eq_zero_of_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) : (expectation A ψ).im = 0 := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hconj : star (expectation A ψ) = expectation A ψ := by
    simp only [expectation, Complex.star_def]
    rw [inner_conj_symm]
    exact hsym ψ ψ
  have hre := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at hre
  linarith

/-- For a Hermitian operator, `expectation A ψ` equals the coercion of `expectationRe A ψ`. -/
theorem ofReal_expectationRe {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) : (expectationRe A ψ : ℂ) = expectation A ψ := by
  apply Complex.ext
  · simp [expectationRe]
  · simp [expectation_im_eq_zero_of_isHermitian hA ψ]

/-- If `expectation A ψ = (r : ℂ)`, then `expectationRe A ψ = r`. -/
theorem expectationRe_eq_of_expectation_eq {A : Matrix ι ι ℂ} {ψ : EuclideanSpace ℂ ι} {r : ℝ}
    (h : expectation A ψ = (r : ℂ)) : expectationRe A ψ = r := by
  simp [expectationRe, h]

/-- Operator norm bound on the expectation value `|⟨ψ|A|ψ⟩| ≤ ‖A‖ ‖ψ‖²`. -/
theorem norm_expectation_le (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖expectation A ψ‖ ≤ ‖A‖ * ‖ψ‖ ^ 2 := by
  calc
    ‖expectation A ψ‖ = ‖inner ℂ ψ (A.toEuclideanLin ψ)‖ := rfl
    _ ≤ ‖ψ‖ * ‖A.toEuclideanLin ψ‖ := norm_inner_le_norm ψ _
    _ = ‖ψ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ‖ := by
      rw [toEuclideanCLM_apply_eq]
    _ ≤ ‖ψ‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖ψ‖) := by
      gcongr
      exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm ψ
    _ = ‖A‖ * ‖ψ‖ ^ 2 := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      ring

/-- For a unit state and operator of norm at most `1`, the expectation lies in `[-1, 1]`. -/
theorem abs_expectationRe_le_one {A : Matrix ι ι ℂ} {ψ : EuclideanSpace ℂ ι}
    (hA : ‖A‖ ≤ 1) (hψ : ‖ψ‖ = 1) : |expectationRe A ψ| ≤ 1 := by
  calc
    |expectationRe A ψ| ≤ ‖expectation A ψ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖A‖ * ‖ψ‖ ^ 2 := norm_expectation_le A ψ
    _ ≤ 1 * 1 ^ 2 := by rw [hψ]; gcongr
    _ = 1 := by ring

/-- Action of the rank-1 pure state projector `|ψ⟩⟨ψ|` on a vector `v`. -/
theorem pureState_toEuclideanLin (ψ v : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState ψ).toEuclideanLin v = inner ℂ ψ v • ψ := by
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Cslib.Quantum.pureState_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Sandwiching an operator `A` by `|ψ⟩⟨ψ|` produces `⟨ψ|A|ψ⟩ |ψ⟩⟨ψ|`. -/
theorem pureState_mul_mul_pureState (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.pureState ψ * A * Cslib.Quantum.pureState ψ =
      expectation A ψ • Cslib.Quantum.pureState ψ := by
  ext i j
  simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul,
    expectation_eq_dotProduct, dotProduct, Matrix.mulVec, Pi.star_apply]
  have h1 :
      ∑ x, (∑ y, ψ.ofLp i * star (ψ.ofLp y) * A y x) * (ψ.ofLp x * star (ψ.ofLp j)) =
      (ψ.ofLp i * star (ψ.ofLp j)) *
        ∑ y, star (ψ.ofLp y) * ∑ x, A y x * ψ.ofLp x := by
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [h1]
  ring

/-- Operator norm of a rank-1 pure state projector `|ψ⟩⟨ψ|` equals `‖ψ‖²`. -/
theorem l2_opNorm_pureState (ψ : EuclideanSpace ℂ ι) :
    ‖Cslib.Quantum.pureState ψ‖ = ‖ψ‖ ^ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
    rw [toEuclideanCLM_apply_eq, pureState_toEuclideanLin, norm_smul]
    calc
      ‖inner ℂ ψ v‖ * ‖ψ‖ ≤ (‖ψ‖ * ‖v‖) * ‖ψ‖ := by
        gcongr
        exact norm_inner_le_norm ψ v
      _ = ‖ψ‖ ^ 2 * ‖v‖ := by ring
  · by_cases hψ : ψ = 0
    · simp [hψ]
    · have hnorm : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
      have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState ψ)).le_opNorm ψ
      have happ : Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState ψ) ψ =
          ((‖ψ‖ ^ 2 : ℝ) : ℂ) • ψ := by
        rw [toEuclideanCLM_apply_eq, pureState_toEuclideanLin, inner_self_eq_norm_sq_to_K]
        simp
      rw [happ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
      exact le_of_mul_le_mul_right h hnorm

/-- Unitary multiplication on the left preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_unitary_mul {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖U * A‖ = ‖A‖ := by
  have h1 : ‖U * A‖ ^ 2 = ‖(U * A)ᴴ * (U * A)‖ := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]
  rw [h2, Matrix.l2_opNorm_conjTranspose_mul_self, ← sq] at h1
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

/-- Unitary multiplication on the right preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖A * U‖ = ‖A‖ := by
  have h1 : ‖A * U‖ = ‖(A * U)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose _).symm
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU
  rw [h1, Matrix.conjTranspose_mul, l2_opNorm_unitary_mul hUstar Aᴴ,
    Matrix.l2_opNorm_conjTranspose]

/-- Any unitary matrix has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_unitary_le_one {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖U‖ ≤ 1 := by
  have h := l2_opNorm_unitary_mul hU (1 : Matrix ι ι ℂ)
  rw [Matrix.mul_one] at h
  rw [h]
  exact Matrix.l2_opNorm_one_le

/-- Pure-state trace distance is bounded above by the Hilbert-space norm difference
`D_tr(|ψ⟩⟨ψ|, |φ⟩⟨φ|) ≤ ‖ψ - φ‖`. -/
theorem traceDistance_pureState_le_norm_sub {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) ≤
      ‖ψ - φ‖ := by
  have htd := Cslib.Quantum.traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (Cslib.Quantum.isDensityMatrix_pureState hψ) (Cslib.Quantum.isDensityMatrix_pureState hφ)
  have hsqrt_pure : ∀ (v : EuclideanSpace ℂ ι), ‖v‖ = 1 →
      CFC.sqrt (Cslib.Quantum.pureState v) = Cslib.Quantum.pureState v := by
    intro v hv
    have hidem := Cslib.Quantum.pureState_mul_self_of_norm_eq_one v hv
    have hnn : (0 : Matrix ι ι ℂ) ≤ Cslib.Quantum.pureState v :=
      (Cslib.Quantum.posSemidef_pureState v).nonneg
    exact (CFC.sqrt_eq_iff (Cslib.Quantum.pureState v) (Cslib.Quantum.pureState v) hnn hnn).mpr
      hidem
  have hfid : Cslib.Quantum.rootFidelity (Cslib.Quantum.pureState ψ)
      (Cslib.Quantum.pureState φ) = ‖inner ℂ ψ φ‖ := by
    rw [Cslib.Quantum.rootFidelity, hsqrt_pure ψ hψ, hsqrt_pure φ hφ]
    have hmul : Cslib.Quantum.pureState ψ * Cslib.Quantum.pureState φ =
        inner ℂ ψ φ • (Matrix.of fun i j ↦ ψ.ofLp i * star (φ.ofLp j)) := by
      ext i j
      simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Pi.star_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hmul, Matrix.traceNorm_smul]
    set M : Matrix ι ι ℂ := Matrix.of fun i j ↦ ψ.ofLp i * star (φ.ofLp j)
    have hMM : Mᴴ * M = Cslib.Quantum.pureState φ := by
      ext i j
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Cslib.Quantum.pureState_apply, star_mul', star_star]
      have hsum :
          ∑ k, star (ψ.ofLp k) * φ.ofLp i * (ψ.ofLp k * star (φ.ofLp j)) =
          (∑ k, star (ψ.ofLp k) * ψ.ofLp k) * (φ.ofLp i * star (φ.ofLp j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum]
      have hnorm_sum : ∑ k, star (ψ.ofLp k) * ψ.ofLp k = (1 : ℂ) := by
        have h1 : inner ℂ ψ ψ = (1 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, hψ]; simp
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
        change ∑ k, ψ.ofLp k * star (ψ.ofLp k) = 1 at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hnorm_sum, one_mul]
    have hMnorm : M.traceNorm = 1 := by
      rw [Matrix.traceNorm, hMM, hsqrt_pure φ hφ, Cslib.Quantum.trace_pureState, hφ]
      simp
    rw [hMnorm, mul_one]
  rw [hfid] at htd
  refine htd.trans ?_
  have hsq : 1 - ‖inner ℂ ψ φ‖ ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
    have hexp : ‖ψ - φ‖ ^ 2 = 2 - 2 * (inner ℂ ψ φ).re := by
      rw [norm_sub_sq (𝕜 := ℂ), hψ, hφ]
      simp only [RCLike.re_to_complex]
      ring
    have hre : (inner ℂ ψ φ).re ≤ ‖inner ℂ ψ φ‖ := Complex.re_le_norm _
    have hle1 : ‖inner ℂ ψ φ‖ ≤ 1 := by
      calc
        ‖inner ℂ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
        _ = 1 := by rw [hψ, hφ, mul_one]
    nlinarith [sq_nonneg (1 - ‖inner ℂ ψ φ‖)]
  calc
    Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) ≤ Real.sqrt (‖ψ - φ‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖ψ - φ‖ := Real.sqrt_sq (norm_nonneg _)

end BasicOperators

section SpectralAndGapped

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rank-1 eigenprojector `|ψ_j⟩⟨ψ_j|` of a Hermitian matrix `H`. -/
noncomputable def eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j : ι) : Matrix ι ι ℂ :=
  Cslib.Quantum.pureState (hH.eigenvectorBasis j)

/-- Every eigenprojector is Hermitian. -/
theorem isHermitian_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j : ι) :
    (eigenProj hH j).IsHermitian :=
  isHermitian_pureState _

/-- Eigenprojectors are mutually orthogonal idempotents: `P_i P_j = δ_{ij} P_i`. -/
theorem eigenProj_mul_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i j : ι) :
    eigenProj hH i * eigenProj hH j = if i = j then eigenProj hH i else 0 := by
  ext a b
  simp only [eigenProj, Matrix.mul_apply, Cslib.Quantum.pureState_apply]
  have hsum :
      ∑ k, (hH.eigenvectorBasis i).ofLp a * star ((hH.eigenvectorBasis i).ofLp k) *
        ((hH.eigenvectorBasis j).ofLp k * star ((hH.eigenvectorBasis j).ofLp b)) =
      (hH.eigenvectorBasis i).ofLp a * star ((hH.eigenvectorBasis j).ofLp b) *
        inner ℂ (hH.eigenvectorBasis i) (hH.eigenvectorBasis j) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) i j]
  split_ifs with hij
  · subst hij; simp
  · simp

/-- Eigenprojectors form a resolution of the identity: `∑_j P_j = I`. -/
theorem sum_eigenProj_eq_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∑ j, eigenProj hH j = 1 := by
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hlin : (∑ j, eigenProj hH j).toEuclideanLin v =
      ∑ j, inner ℂ (hH.eigenvectorBasis j) v • hH.eigenvectorBasis j := by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact pureState_toEuclideanLin (hH.eigenvectorBasis j) v
  rw [hlin, hH.eigenvectorBasis.sum_repr' v]
  simp

/-- Spectral decomposition of a Hermitian matrix as a sum over its eigenprojectors. -/
theorem eq_sum_eigenvalues_smul_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H = ∑ j, (hH.eigenvalues j : ℂ) • eigenProj hH j := by
  ext a b
  rw [hH.apply_eq_sum_eigenvalues a b]
  simp only [Matrix.sum_apply, Matrix.smul_apply, eigenProj, Cslib.Quantum.pureState_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : ∀ x, (hH.eigenvectorBasis k).ofLp x =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) x k := fun x ↦
    (hH.eigenvectorUnitary_apply x k).symm
  rw [hcol a, hcol b, mul_assoc]
  rfl

/-- `H` acts on `eigenProj hH j` as scalar multiplication by `hH.eigenvalues j`. -/
theorem mul_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j : ι) :
    H * eigenProj hH j = (hH.eigenvalues j : ℂ) • eigenProj hH j := by
  calc
    H * eigenProj hH j
      = (∑ k, (hH.eigenvalues k : ℂ) • eigenProj hH k) * eigenProj hH j := by
        exact congrArg (· * eigenProj hH j) (eq_sum_eigenvalues_smul_eigenProj hH)
    _ = ∑ k, (hH.eigenvalues k : ℂ) • (eigenProj hH k * eigenProj hH j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ Matrix.smul_mul _ _ _
    _ = (hH.eigenvalues j : ℂ) • eigenProj hH j := by
        simp_rw [eigenProj_mul_eigenProj]
        simp

/-- `eigenProj hH j * H = E_j • eigenProj hH j`. -/
theorem eigenProj_mul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j : ι) :
    eigenProj hH j * H = (hH.eigenvalues j : ℂ) • eigenProj hH j := by
  have h := congrArg Matrix.conjTranspose (mul_eigenProj hH j)
  rw [Matrix.conjTranspose_mul, hH.eq, (isHermitian_eigenProj hH j).eq,
    Matrix.conjTranspose_smul, (isHermitian_eigenProj hH j).eq, Complex.star_def,
    Complex.conj_ofReal] at h
  exact h

/-- Operator norm of a linear combination of eigenprojectors is bounded by the max coefficient. -/
theorem l2_opNorm_sum_smul_eigenProj_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (c : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ j, ‖c j‖ ≤ M) :
    ‖∑ j, c j • eigenProj hH j‖ ≤ M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  have happ : Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j, c j • eigenProj hH j) v =
      ∑ j, (c j * inner ℂ (hH.eigenvectorBasis j) v) • hH.eigenvectorBasis j := by
    rw [toEuclideanCLM_apply_eq]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      eigenProj, pureState_toEuclideanLin, smul_smul]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j, c j • eigenProj hH j) v‖ ^ 2 ≤
      (M * ‖v‖) ^ 2 := by
    rw [happ, ← hH.eigenvectorBasis.sum_sq_norm_inner_right]
    have hparseval : ∑ j, ‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 = ‖v‖ ^ 2 :=
      hH.eigenvectorBasis.sum_sq_norm_inner_right v
    calc
      ∑ j, ‖inner ℂ (hH.eigenvectorBasis j)
          (∑ k, (c k * inner ℂ (hH.eigenvectorBasis k) v) • hH.eigenvectorBasis k)‖ ^ 2
        = ∑ j, ‖c j * inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_sum]
          simp_rw [inner_smul_right, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal]
          simp
      _ = ∑ j, ‖c j‖ ^ 2 * ‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, mul_pow]
      _ ≤ ∑ j, M ^ 2 * ‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          gcongr
          exact hc j
      _ = M ^ 2 * ∑ j, ‖inner ℂ (hH.eigenvectorBasis j) v‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (M * ‖v‖) ^ 2 := by rw [hparseval]; ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ j, c j • eigenProj hH j) v),
    mul_nonneg hM (norm_nonneg v)]

/-- Definition of a `Δ`-gapped Hamiltonian `H` with ground state `ψ₀` (Section 2 of
`arXiv:2512.10247`): `H` is Hermitian, `ψ₀` is a unit eigenstate of `H` with ground energy `E₀`,
`Δ ≥ 0`, and every state orthogonal to `ψ₀` has energy at least `E₀ + Δ`. -/
structure IsGappedGroundState (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (Δ : ℝ) : Prop where
  /-- The Hamiltonian `H` is Hermitian. -/
  isHermitian : H.IsHermitian
  /-- The ground state `ψ₀` is normalized (`‖ψ₀‖ = 1`). -/
  norm_ground : ‖ψ₀‖ = 1
  /-- The spectral gap lower bound `Δ` is nonnegative. -/
  gap_nonneg : 0 ≤ Δ
  /-- Existence of the ground-state energy `E₀` with gap `Δ` to the orthogonal complement. -/
  exists_groundEnergy :
    ∃ E₀ : ℝ, H.toEuclideanLin ψ₀ = (E₀ : ℂ) • ψ₀ ∧
      ∀ v : EuclideanSpace ℂ ι, inner ℂ ψ₀ v = 0 →
        (E₀ + Δ) * ‖v‖ ^ 2 ≤ (inner ℂ v (H.toEuclideanLin v)).re

/-- The ground-state energy `E₀ = ⟨ψ₀ | H | ψ₀⟩` of a gapped Hamiltonian. -/
noncomputable def groundEnergy {H : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ}
    (_ : IsGappedGroundState H ψ₀ Δ) : ℝ :=
  expectationRe H ψ₀

/-- The ground state is an eigenstate of `H` with eigenvalue `groundEnergy h`. -/
theorem IsGappedGroundState.toEuclideanLin_ground {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) :
    H.toEuclideanLin ψ₀ = (groundEnergy h : ℂ) • ψ₀ := by
  obtain ⟨E₀, hE₀, _⟩ := h.exists_groundEnergy
  have heq : groundEnergy h = E₀ := by
    simp only [groundEnergy, expectationRe, expectation, hE₀, inner_smul_right,
      inner_self_eq_norm_sq_to_K, h.norm_ground]
    simp
  rw [heq]
  exact hE₀

/-- Matrix-vector eigenvalue equation `H *ᵥ ψ₀ = E₀ • ψ₀`. -/
theorem IsGappedGroundState.mulVec_ground {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) :
    H *ᵥ ψ₀.ofLp = (groundEnergy h : ℂ) • ψ₀.ofLp := by
  have := congrArg WithLp.ofLp h.toEuclideanLin_ground
  simpa [Matrix.toLpLin_apply] using this

/-- Every vector orthogonal to `ψ₀` has Rayleigh quotient at least `E₀ + Δ`. -/
theorem IsGappedGroundState.gap_bound {H : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ}
    (h : IsGappedGroundState H ψ₀ Δ) {v : EuclideanSpace ℂ ι} (hv : inner ℂ ψ₀ v = 0) :
    (groundEnergy h + Δ) * ‖v‖ ^ 2 ≤ (inner ℂ v (H.toEuclideanLin v)).re := by
  obtain ⟨E₀, hE₀, hgap⟩ := h.exists_groundEnergy
  have heq : groundEnergy h = E₀ := by
    simp only [groundEnergy, expectationRe, expectation, hE₀, inner_smul_right,
      inner_self_eq_norm_sq_to_K, h.norm_ground]
    simp
  rw [heq]
  exact hgap v hv

/-- If an eigenbasis vector has nonzero overlap with `ψ₀`, its eigenvalue equals `E₀`. -/
theorem IsGappedGroundState.eigenvalue_of_inner_ne_zero {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (j : ι)
    (hne : inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j) ≠ 0) :
    h.isHermitian.eigenvalues j = groundEnergy h := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr h.isHermitian
  have h1 : inner ℂ (H.toEuclideanLin ψ₀) (h.isHermitian.eigenvectorBasis j) =
      inner ℂ ψ₀ (H.toEuclideanLin (h.isHermitian.eigenvectorBasis j)) := hsym _ _
  rw [h.toEuclideanLin_ground, h.isHermitian.toEuclideanLin_eigenvectorBasis,
    inner_smul_left, inner_smul_right] at h1
  simp only [Complex.conj_ofReal] at h1
  have h2 : ((groundEnergy h : ℂ) - (h.isHermitian.eigenvalues j : ℂ)) *
      inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with hdiff | hzero
  · exact_mod_cast (sub_eq_zero.mp hdiff).symm
  · exact absurd hzero hne

/-- If an eigenbasis vector is orthogonal to `ψ₀`, its eigenvalue is at least `E₀ + Δ`. -/
theorem IsGappedGroundState.eigenvalue_ge_of_inner_eq_zero {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (j : ι)
    (hzero : inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j) = 0) :
    groundEnergy h + Δ ≤ h.isHermitian.eigenvalues j := by
  have hgap := h.gap_bound hzero
  have hnorm : ‖h.isHermitian.eigenvectorBasis j‖ = 1 :=
    h.isHermitian.eigenvectorBasis.orthonormal.1 j
  rw [h.isHermitian.toEuclideanLin_eigenvectorBasis, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hnorm] at hgap
  simpa using hgap

/-- Every eigenvalue of a `Δ`-gapped Hamiltonian is either `E₀` or at least `E₀ + Δ`. -/
theorem IsGappedGroundState.eigenvalue_eq_or_ge {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (j : ι) :
    h.isHermitian.eigenvalues j = groundEnergy h ∨
      groundEnergy h + Δ ≤ h.isHermitian.eigenvalues j := by
  by_cases hne : inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j) = 0
  · exact Or.inr (h.eigenvalue_ge_of_inner_eq_zero j hne)
  · exact Or.inl (h.eigenvalue_of_inner_ne_zero j hne)

/-- Every eigenvalue of a `Δ`-gapped Hamiltonian is at least the ground energy `E₀`. -/
theorem IsGappedGroundState.groundEnergy_le_eigenvalue {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (j : ι) :
    groundEnergy h ≤ h.isHermitian.eigenvalues j := by
  rcases h.eigenvalue_eq_or_ge j with heq | hge
  · exact le_of_eq heq.symm
  · linarith [h.gap_nonneg]

/-- When `Δ > 0`, the ground eigenspace is 1-dimensional: any vector with `H v = E₀ v` is a
scalar multiple of `ψ₀`. -/
theorem IsGappedGroundState.ground_eigenvector_unique {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (hΔ : 0 < Δ)
    {v : EuclideanSpace ℂ ι} (hv : H.toEuclideanLin v = (groundEnergy h : ℂ) • v) :
    v = inner ℂ ψ₀ v • ψ₀ := by
  set w : EuclideanSpace ℂ ι := v - inner ℂ ψ₀ v • ψ₀
  have horth : inner ℂ ψ₀ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm_ground]
    simp
  have hw_eig : H.toEuclideanLin w = (groundEnergy h : ℂ) • w := by
    simp only [w, map_sub, map_smul, hv, h.toEuclideanLin_ground, smul_sub]
    rw [smul_comm]
  have hgap := h.gap_bound horth
  have hinner : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hw_eig, inner_smul_right, hinner, ← Complex.ofReal_mul, Complex.ofReal_re] at hgap
  have hw0 : ‖w‖ = 0 := by
    have : Δ * ‖w‖ ^ 2 ≤ 0 := by linarith
    have hsq : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right this hΔ
    have : ‖w‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sq_eq_zero_iff.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp hw0)

/-- When `Δ > 0`, the sum of eigenprojectors with eigenvalue `E₀` equals `|ψ₀⟩⟨ψ₀|`. -/
theorem IsGappedGroundState.sum_eigenProj_ground_eq_pureState {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (hΔ : 0 < Δ) :
    ∑ j with h.isHermitian.eigenvalues j = groundEnergy h, eigenProj h.isHermitian j =
      Cslib.Quantum.pureState ψ₀ := by
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hlhs : (∑ j with h.isHermitian.eigenvalues j = groundEnergy h,
      eigenProj h.isHermitian j).toEuclideanLin v =
      ∑ j with h.isHermitian.eigenvalues j = groundEnergy h,
        inner ℂ (h.isHermitian.eigenvectorBasis j) v • h.isHermitian.eigenvectorBasis j := by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ pureState_toEuclideanLin _ _
  have hrhs : (Cslib.Quantum.pureState ψ₀).toEuclideanLin v = inner ℂ ψ₀ v • ψ₀ :=
    pureState_toEuclideanLin ψ₀ v
  rw [hlhs, hrhs]
  have hground : ∀ j, h.isHermitian.eigenvalues j = groundEnergy h →
      h.isHermitian.eigenvectorBasis j =
        inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j) • ψ₀ := by
    intro j hj
    apply h.ground_eigenvector_unique hΔ
    rw [h.isHermitian.toEuclideanLin_eigenvectorBasis]
    simp [hj]
  have hsum_eq :
      ∑ j with h.isHermitian.eigenvalues j = groundEnergy h,
        inner ℂ (h.isHermitian.eigenvectorBasis j) v • h.isHermitian.eigenvectorBasis j =
      (∑ j with h.isHermitian.eigenvalues j = groundEnergy h,
        (star (inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j)) *
          inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j))) • (inner ℂ ψ₀ v • ψ₀) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : h.isHermitian.eigenvalues j = groundEnergy h := (Finset.mem_filter.mp hj).2
    conv_lhs => rw [hground j hj']
    rw [inner_smul_left, smul_smul, smul_smul]
    congr 1
    simp only [starRingEnd_apply]
    ring
  have hnorm_sum :
      ∑ j with h.isHermitian.eigenvalues j = groundEnergy h,
        star (inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j)) *
          inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j) = 1 := by
    have hparseval := h.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right ψ₀
    have hsplit : ∑ j, ‖inner ℂ (h.isHermitian.eigenvectorBasis j) ψ₀‖ ^ 2 =
        ∑ j with h.isHermitian.eigenvalues j = groundEnergy h,
          ‖inner ℂ (h.isHermitian.eigenvectorBasis j) ψ₀‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
      have hjne : h.isHermitian.eigenvalues j ≠ groundEnergy h := by
        simpa using hnot
      have hzero : inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j) = 0 := by
        by_contra hne
        exact hjne (h.eigenvalue_of_inner_ne_zero j hne)
      rw [← inner_conj_symm, hzero]
      simp
    rw [hsplit, h.norm_ground, one_pow] at hparseval
    have hcast :
        (∑ j with h.isHermitian.eigenvalues j = groundEnergy h,
          ((‖inner ℂ (h.isHermitian.eigenvectorBasis j) ψ₀‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      exact_mod_cast hparseval
    rw [← hcast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inner_conj_symm (h.isHermitian.eigenvectorBasis j) ψ₀]
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_conj]
  rw [hsum_eq, hnorm_sum, one_smul]

/-- For an excited eigenprojector (`E_j ≠ E₀`), its product with `|ψ₀⟩⟨ψ₀|` vanishes. -/
theorem IsGappedGroundState.eigenProj_mul_pureState_eq_zero {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) {j : ι}
    (hj : h.isHermitian.eigenvalues j ≠ groundEnergy h) :
    eigenProj h.isHermitian j * Cslib.Quantum.pureState ψ₀ = 0 := by
  have horth : inner ℂ ψ₀ (h.isHermitian.eigenvectorBasis j) = 0 := by
    by_contra hne
    exact hj (h.eigenvalue_of_inner_ne_zero j hne)
  ext a b
  simp only [eigenProj, Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.zero_apply]
  have hsum :
      ∑ k, (h.isHermitian.eigenvectorBasis j).ofLp a *
          star ((h.isHermitian.eigenvectorBasis j).ofLp k) *
          (ψ₀.ofLp k * star (ψ₀.ofLp b)) =
      (h.isHermitian.eigenvectorBasis j).ofLp a * star (ψ₀.ofLp b) *
        inner ℂ (h.isHermitian.eigenvectorBasis j) ψ₀ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, ← inner_conj_symm, horth]
  simp

/-- Right-multiplication of `|ψ₀⟩⟨ψ₀|` by an excited eigenprojector vanishes. -/
theorem IsGappedGroundState.pureState_mul_eigenProj_eq_zero {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) {j : ι}
    (hj : h.isHermitian.eigenvalues j ≠ groundEnergy h) :
    Cslib.Quantum.pureState ψ₀ * eigenProj h.isHermitian j = 0 := by
  have h1 := congrArg Matrix.conjTranspose (h.eigenProj_mul_pureState_eq_zero hj)
  rw [Matrix.conjTranspose_mul, (isHermitian_pureState ψ₀).eq,
    (isHermitian_eigenProj h.isHermitian j).eq, Matrix.conjTranspose_zero] at h1
  exact h1

/-- When `Δ > 0`, the sum of excited eigenprojectors equals `I - |ψ₀⟩⟨ψ₀|`. -/
theorem IsGappedGroundState.sum_eigenProj_excited_eq_one_sub_pureState {H : Matrix ι ι ℂ}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (hΔ : 0 < Δ) :
    ∑ j with h.isHermitian.eigenvalues j ≠ groundEnergy h, eigenProj h.isHermitian j =
      1 - Cslib.Quantum.pureState ψ₀ := by
  have htot := sum_eigenProj_eq_one h.isHermitian
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : ι ↦ h.isHermitian.eigenvalues j = groundEnergy h)
    (f := fun j ↦ eigenProj h.isHermitian j)
  rw [htot, h.sum_eigenProj_ground_eq_pureState hΔ] at hsplit
  exact eq_sub_of_add_eq' hsplit

end SpectralAndGapped

section TimeAndHeisenbergEvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary time-evolution operator `e^{i H t}`. -/
noncomputable def timeEvolution (H : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

/-- At `t = 0`, time evolution is the identity matrix. -/
@[simp]
theorem timeEvolution_zero (H : Matrix ι ι ℂ) : timeEvolution H 0 = 1 := by
  simp [timeEvolution]

/-- Group law `e^{i H (s + t)} = e^{i H s} e^{i H t}`. -/
theorem timeEvolution_add (H : Matrix ι ι ℂ) (s t : ℝ) :
    timeEvolution H (s + t) = timeEvolution H s * timeEvolution H t := by
  simp only [timeEvolution]
  have hcomm : Commute ((Complex.I * (s : ℂ)) • H) ((Complex.I * (t : ℂ)) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 1
  congr 1
  push_cast
  ring

/-- `e^{i H t} e^{-i H t} = I`. -/
@[simp]
theorem timeEvolution_mul_neg (H : Matrix ι ι ℂ) (t : ℝ) :
    timeEvolution H t * timeEvolution H (-t) = 1 := by
  rw [← timeEvolution_add, add_neg_cancel, timeEvolution_zero]

/-- `e^{-i H t} e^{i H t} = I`. -/
@[simp]
theorem timeEvolution_neg_mul (H : Matrix ι ι ℂ) (t : ℝ) :
    timeEvolution H (-t) * timeEvolution H t = 1 := by
  rw [← timeEvolution_add, neg_add_cancel, timeEvolution_zero]

/-- Adjoint of `e^{i H t}` for a Hermitian Hamiltonian is `e^{-i H t}`. -/
theorem timeEvolution_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (timeEvolution H t)ᴴ = timeEvolution H (-t) := by
  rw [timeEvolution, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, timeEvolution]
  congr 1
  simp

/-- For a Hermitian Hamiltonian, `e^{i H t}` is unitary. -/
theorem timeEvolution_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeEvolution H t ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    timeEvolution_conjTranspose hH t, timeEvolution_mul_neg]

/-- Spectral expansion `e^{i H t} = ∑_j e^{i E_j t} |ψ_j⟩⟨ψ_j|`. -/
theorem timeEvolution_eq_sum_eigenProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeEvolution H t =
      ∑ j, Complex.exp (Complex.I * (hH.eigenvalues j : ℂ) * (t : ℂ)) • eigenProj hH j := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Uᴴ.det, hdet⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUU
  have hspec : H = U * Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hsmul : (Complex.I * (t : ℂ)) • H =
      U * Matrix.diagonal (fun j ↦ Complex.I * (hH.eigenvalues j : ℂ) * (t : ℂ)) * U⁻¹ := by
    calc
      (Complex.I * (t : ℂ)) • H
        = (Complex.I * (t : ℂ)) •
            (U * Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) * U⁻¹) :=
          congrArg ((Complex.I * (t : ℂ)) • ·) hspec
      _ = U * ((Complex.I * (t : ℂ)) • Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ))) * U⁻¹ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = U * Matrix.diagonal (fun j ↦ Complex.I * (hH.eigenvalues j : ℂ) * (t : ℂ)) * U⁻¹ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.diagonal]; ring
          · simp [Matrix.diagonal, hij]
  rw [timeEvolution, hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, eigenProj, Cslib.Quantum.pureState_apply, smul_eq_mul,
    Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  have hcol : ∀ k x, (hH.eigenvectorBasis k).ofLp x = U x k := fun k x ↦
    (hH.eigenvectorUnitary_apply x k).symm
  calc
    ∑ x, (∑ y, U a y * if y = x then Complex.exp (Complex.I * (hH.eigenvalues y : ℂ) * t) else 0) *
        star (U b x)
      = ∑ x, U a x * Complex.exp (Complex.I * (hH.eigenvalues x : ℂ) * t) * star (U b x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp
    _ = ∑ k, Complex.exp (Complex.I * (hH.eigenvalues k : ℂ) * t) *
          ((hH.eigenvectorBasis k).ofLp a * star ((hH.eigenvectorBasis k).ofLp b)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hcol k a, hcol k b]
        ring

/-- Time derivative of `t ↦ e^{i H t}` is `i H e^{i H t}`. -/
theorem hasDerivAt_timeEvolution (H : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (timeEvolution H) ((Complex.I • H) * timeEvolution H t) t := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (Complex.I • H)))
      (NormedSpace.exp (t • (Complex.I • H)) * (Complex.I • H)) t := by
    simpa [one_smul] using (hasDerivAt_exp_smul_const (Complex.I • H) t)
  have hsmul_eq : ∀ s : ℝ, s • (Complex.I • H) = (Complex.I * (s : ℂ)) • H := fun s ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]
    rfl
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (Complex.I • H))) = timeEvolution H := by
    funext s
    simp only [timeEvolution, hsmul_eq s]
  have hcomm : Commute (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) (Complex.I • H) :=
    ((Commute.refl H).smul_left _ |>.smul_right _).exp_left
  rw [hfun, hsmul_eq t] at hexp
  change HasDerivAt (timeEvolution H) (timeEvolution H t * (Complex.I • H)) t at hexp
  have hcomm' : timeEvolution H t * (Complex.I • H) = (Complex.I • H) * timeEvolution H t :=
    hcomm.eq
  rw [hcomm'] at hexp
  exact hexp

/-- Continuity of `t ↦ e^{i H t}`. -/
@[fun_prop]
theorem continuous_timeEvolution (H : Matrix ι ι ℂ) : Continuous (timeEvolution H) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_timeEvolution H t).continuousAt

/-- Commutation of `e^{i H t}` with any matrix commuting with `H`. -/
theorem commute_timeEvolution_of_commute {H A : Matrix ι ι ℂ} (h : H * A = A * H) (t : ℝ) :
    timeEvolution H t * A = A * timeEvolution H t := by
  have hc : Commute ((Complex.I * (t : ℂ)) • H) A := by
    change ((Complex.I * (t : ℂ)) • H) * A = A * ((Complex.I * (t : ℂ)) • H)
    rw [Matrix.smul_mul, Matrix.mul_smul, h]
  exact hc.exp_left.eq

/-- Duhamel unitary sensitivity bound: for Hermitian Hamiltonians `H₁, H₂`,
`‖e^{i H₁ t} - e^{i H₂ t}‖ ≤ |t| * ‖H₁ - H₂‖`. -/
theorem l2_opNorm_timeEvolution_sub_le {H₁ H₂ : Matrix ι ι ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (t : ℝ) :
    ‖timeEvolution H₁ t - timeEvolution H₂ t‖ ≤ |t| * ‖H₁ - H₂‖ := by
  set g : ℝ → Matrix ι ι ℂ := fun s ↦ timeEvolution H₁ (t - s) * timeEvolution H₂ s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (timeEvolution H₁ (t - s) * (Complex.I • (H₂ - H₁)) * timeEvolution H₂ s) s := by
    intro s
    have h1 := (hasDerivAt_timeEvolution H₁ (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    have h2 := hasDerivAt_timeEvolution H₂ s
    have hprod := h1.mul h2
    have hcomm1 : (Complex.I • H₁) * timeEvolution H₁ (t - s) =
        timeEvolution H₁ (t - s) * (Complex.I • H₁) := by
      have hc : Commute (Complex.I • H₁) (timeEvolution H₁ (t - s)) :=
        ((Commute.refl H₁).smul_left _ |>.smul_right _).exp_right
      exact hc.eq
    refine hprod.congr_deriv ?_
    change (-1 : ℝ) • ((Complex.I • H₁) * timeEvolution H₁ (t - s)) * timeEvolution H₂ s +
        timeEvolution H₁ (t - s) * ((Complex.I • H₂) * timeEvolution H₂ s) = _
    rw [hcomm1, smul_sub, Matrix.mul_sub, Matrix.sub_mul, neg_smul, one_smul, Matrix.neg_mul,
      Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  have hg_norm : ∀ s : ℝ,
      ‖timeEvolution H₁ (t - s) * (Complex.I • (H₂ - H₁)) * timeEvolution H₂ s‖ ≤ ‖H₁ - H₂‖ := by
    intro s
    rw [l2_opNorm_mul_unitary (timeEvolution_mem_unitaryGroup hH₂ s),
      l2_opNorm_unitary_mul (timeEvolution_mem_unitaryGroup hH₁ (t - s)),
      norm_smul, Complex.norm_I, one_mul, norm_sub_rev]
  have hftc : ∫ s in (0 : ℝ)..t,
      timeEvolution H₁ (t - s) * (Complex.I • (H₂ - H₁)) * timeEvolution H₂ s =
      g t - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) ?_
    refine Continuous.intervalIntegrable ?_ 0 t
    have hcont1 : Continuous (fun s : ℝ ↦ timeEvolution H₁ (t - s)) :=
      (continuous_timeEvolution H₁).comp (continuous_const.sub continuous_id)
    exact (hcont1.mul continuous_const).mul (continuous_timeEvolution H₂)
  have hdiff : timeEvolution H₁ t - timeEvolution H₂ t = -(g t - g 0) := by
    simp [g]
  rw [hdiff, norm_neg, ← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := ‖H₁ - H₂‖) (fun s _ ↦ hg_norm s)
  simpa [sub_zero, mul_comm] using hbd

/-- Heisenberg time evolution `A(t) = e^{i H t} A e^{-i H t}` (Section 4 of `arXiv:2512.10247`). -/
noncomputable def heisenbergEvol (H A : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  timeEvolution H t * A * timeEvolution H (-t)

/-- Defining matrix product formula for `heisenbergEvol`. -/
theorem heisenbergEvol_eq_mul (H A : Matrix ι ι ℂ) (t : ℝ) :
    heisenbergEvol H A t = timeEvolution H t * A * timeEvolution H (-t) := by
  rfl

/-- At `t = 0`, Heisenberg evolution is the original observable `A`. -/
@[simp]
theorem heisenbergEvol_zero (H A : Matrix ι ι ℂ) : heisenbergEvol H A 0 = A := by
  simp [heisenbergEvol]

/-- Adjoint of Heisenberg evolution: `A(t)† = (A†)(t)`. -/
theorem heisenbergEvol_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (A : Matrix ι ι ℂ) (t : ℝ) :
    (heisenbergEvol H A t)ᴴ = heisenbergEvol H Aᴴ t := by
  simp only [heisenbergEvol, Matrix.conjTranspose_mul, timeEvolution_conjTranspose hH,
    neg_neg, Matrix.mul_assoc]

/-- Heisenberg evolution preserves Hermiticity. -/
theorem isHermitian_heisenbergEvol {H A : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hA : A.IsHermitian) (t : ℝ) : (heisenbergEvol H A t).IsHermitian := by
  rw [Matrix.IsHermitian, heisenbergEvol_conjTranspose hH, hA.eq]

/-- Heisenberg evolution preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_heisenbergEvol {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (A : Matrix ι ι ℂ) (t : ℝ) : ‖heisenbergEvol H A t‖ = ‖A‖ := by
  rw [heisenbergEvol, l2_opNorm_mul_unitary (timeEvolution_mem_unitaryGroup hH (-t)),
    l2_opNorm_unitary_mul (timeEvolution_mem_unitaryGroup hH t)]

/-- Time derivative of Heisenberg evolution: `d/dt A(t) = i (H A - A H)(t)`. -/
theorem hasDerivAt_heisenbergEvol (H A : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (heisenbergEvol H A) (Complex.I • heisenbergEvol H (H * A - A * H) t) t := by
  have h1 := (hasDerivAt_timeEvolution H t).mul_const A
  have h2 := (hasDerivAt_timeEvolution H (-t)).scomp t (hasDerivAt_neg t)
  have hprod := h1.mul h2
  have hcomm : (Complex.I • H) * timeEvolution H t = timeEvolution H t * (Complex.I • H) :=
    ((Commute.refl H).smul_left _ |>.smul_right _).exp_right.eq
  refine hprod.congr_deriv ?_
  change ((Complex.I • H) * timeEvolution H t * A) * timeEvolution H (-t) +
      (timeEvolution H t * A) * ((-1 : ℝ) • ((Complex.I • H) * timeEvolution H (-t))) = _
  rw [hcomm]
  simp only [heisenbergEvol, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, Matrix.mul_neg, smul_sub, neg_smul, one_smul]
  abel

/-- Continuity of Heisenberg evolution `t ↦ A(t)`. -/
@[fun_prop]
theorem continuous_heisenbergEvol (H A : Matrix ι ι ℂ) : Continuous (heisenbergEvol H A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_heisenbergEvol H A t).continuousAt

/-- If `A` commutes with `H`, then `A(t) = A` for all `t`. -/
theorem heisenbergEvol_eq_of_commute {H A : Matrix ι ι ℂ} (h : H * A = A * H) (t : ℝ) :
    heisenbergEvol H A t = A := by
  rw [heisenbergEvol, commute_timeEvolution_of_commute h t, Matrix.mul_assoc,
    timeEvolution_mul_neg, Matrix.mul_one]

/-- Heisenberg evolution is an algebra homomorphism: `(A * B)(t) = A(t) * B(t)`. -/
theorem heisenbergEvol_mul (H A B : Matrix ι ι ℂ) (t : ℝ) :
    heisenbergEvol H (A * B) t = heisenbergEvol H A t * heisenbergEvol H B t := by
  simp only [heisenbergEvol, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (timeEvolution H (-t)) (timeEvolution H t),
    timeEvolution_neg_mul, Matrix.one_mul]

end TimeAndHeisenbergEvolution

section BohrAndFiltered

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Set of Bohr frequencies `B(H) = { E_i - E_j }` of a Hermitian Hamiltonian `H` (Section 4). -/
noncomputable def bohrFreqs {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image fun p : ι × ι ↦ hH.eigenvalues p.1 - hH.eigenvalues p.2

/-- Membership characterization for `bohrFreqs hH`: `ν ∈ B(H)` iff `ν = E_i - E_j` for some
eigenvalue indices `i, j`. -/
theorem mem_bohrFreqs_iff {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ν : ℝ} :
    ν ∈ bohrFreqs hH ↔ ∃ i j : ι, hH.eigenvalues i - hH.eigenvalues j = ν := by
  simp [bohrFreqs]

/-- Energy-change (Bohr frequency) component `A_ν = ∑_{E_i - E_j = ν} P_i A P_j` (Section 4). -/
noncomputable def bohrComponent {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ)
    (ν : ℝ) : Matrix ι ι ℂ :=
  ∑ p : ι × ι with hH.eigenvalues p.1 - hH.eigenvalues p.2 = ν,
    eigenProj hH p.1 * A * eigenProj hH p.2

/-- Bohr decomposition `∑_{ν ∈ B(H)} A_ν = A` (Section 4). -/
theorem sum_bohrComponent_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ) :
    ∑ ν ∈ bohrFreqs hH, bohrComponent hH A ν = A := by
  have hfib : ∑ ν ∈ bohrFreqs hH, bohrComponent hH A ν =
      ∑ p : ι × ι, eigenProj hH p.1 * A * eigenProj hH p.2 :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := bohrFreqs hH)
      (g := fun p : ι × ι ↦ hH.eigenvalues p.1 - hH.eigenvalues p.2)
      (fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p))
      (fun p ↦ eigenProj hH p.1 * A * eigenProj hH p.2)
  rw [hfib, Fintype.sum_prod_type]
  calc
    ∑ i, ∑ j, eigenProj hH i * A * eigenProj hH j
      = (∑ i, eigenProj hH i) * A * (∑ j, eigenProj hH j) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_sum]
    _ = 1 * A * 1 := by rw [sum_eigenProj_eq_one hH]
    _ = A := by simp

/-- Symmetry property `(A_ν)† = (A†)_{-ν}` (Section 4). -/
theorem bohrComponent_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ)
    (ν : ℝ) : (bohrComponent hH A ν)ᴴ = bohrComponent hH Aᴴ (-ν) := by
  unfold bohrComponent
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.fst_swap, Prod.snd_swap] at hp ⊢
    linarith
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro p hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.fst_swap, Prod.snd_swap] at hp ⊢
    linarith
  · intro p _
    simp only [Matrix.conjTranspose_mul, (isHermitian_eigenProj hH _).eq,
      Matrix.mul_assoc, Prod.fst_swap, Prod.snd_swap]

/-- Heisenberg dynamics in the Bohr frequency basis: `A(t) = ∑_{ν ∈ B(H)} e^{i ν t} A_ν`
(Section 4). -/
theorem heisenbergEvol_eq_sum_bohr {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (A : Matrix ι ι ℂ) (t : ℝ) :
    heisenbergEvol H A t =
      ∑ ν ∈ bohrFreqs hH, Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) • bohrComponent hH A ν := by
  rw [heisenbergEvol, timeEvolution_eq_sum_eigenProj hH t,
    timeEvolution_eq_sum_eigenProj hH (-t)]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Matrix.mul_sum]
  rw [← Fintype.sum_prod_type']
  have hfib : ∑ ν ∈ bohrFreqs hH,
      ∑ p : ι × ι with hH.eigenvalues p.1 - hH.eigenvalues p.2 = ν,
        (Complex.exp (Complex.I * (hH.eigenvalues p.1 : ℂ) * (t : ℂ)) • eigenProj hH p.1) *
          A *
          (Complex.exp (Complex.I * (hH.eigenvalues p.2 : ℂ) * ((-t : ℝ) : ℂ)) •
            eigenProj hH p.2) =
      ∑ p : ι × ι,
        (Complex.exp (Complex.I * (hH.eigenvalues p.1 : ℂ) * (t : ℂ)) • eigenProj hH p.1) *
          A *
          (Complex.exp (Complex.I * (hH.eigenvalues p.2 : ℂ) * ((-t : ℝ) : ℂ)) •
            eigenProj hH p.2) :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := bohrFreqs hH)
      (g := fun p : ι × ι ↦ hH.eigenvalues p.1 - hH.eigenvalues p.2)
      (fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p)) _
  rw [← hfib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [bohrComponent, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hν : hH.eigenvalues p.1 - hH.eigenvalues p.2 = ν := (Finset.mem_filter.mp hp).2
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  have hνc : (hH.eigenvalues p.1 : ℂ) - (hH.eigenvalues p.2 : ℂ) = (ν : ℂ) := by
    exact_mod_cast hν
  rw [← hνc]
  push_cast
  ring

/-- Unitary-convention Fourier transform `f̂(ν) = (2π)^{-1/2} ∫ e^{-i ν t} f(t) dt`
(Section 4 of `arXiv:2512.10247`). -/
noncomputable def fourierTransform (f : ℝ → ℂ) (ν : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ t : ℝ, Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) * f t

/-- Filtered operator `Â_f = (2π)^{-1/2} ∫ A(t) f(t) dt` (Section 4 of `arXiv:2512.10247`). -/
noncomputable def filteredOp (H A : Matrix ι ι ℂ) (f : ℝ → ℂ) : Matrix ι ι ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • ∫ t : ℝ, f t • heisenbergEvol H A t

/-- Time-truncated filtered operator `Â_{f,T} = (2π)^{-1/2} ∫_{-T}^{T} A(t) f(t) dt`
(Appendix B of `arXiv:2512.10247`). -/
noncomputable def truncatedFilteredOp (H A : Matrix ι ι ℂ) (f : ℝ → ℂ) (T : ℝ) : Matrix ι ι ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • ∫ t in -T..T, f t • heisenbergEvol H A t

/-- Integrability of `t ↦ f(t) • A(t)` whenever `f` is integrable and `H` is Hermitian. -/
theorem integrable_smul_heisenbergEvol {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (A : Matrix ι ι ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun t : ℝ ↦ f t • heisenbergEvol H A t) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f t • heisenbergEvol H A t) volume :=
    hf.aestronglyMeasurable.smul (continuous_heisenbergEvol H A).aestronglyMeasurable
  refine Integrable.mono' (hf.norm.mul_const ‖A‖) hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, l2_opNorm_heisenbergEvol hH]

/-- Spectral formula `Â_f = ∑_{ν ∈ B(H)} f̂(-ν) A_ν` (Section 4 of `arXiv:2512.10247`). -/
theorem filteredOp_eq_sum_bohr {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (A : Matrix ι ι ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    filteredOp H A f =
      ∑ ν ∈ bohrFreqs hH, fourierTransform f (-ν) • bohrComponent hH A ν := by
  unfold filteredOp
  have hint : ∀ ν ∈ bohrFreqs hH,
      Integrable (fun t : ℝ ↦
        (f t * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))) • bohrComponent hH A ν) := by
    intro ν _
    refine Integrable.smul_const ?_ _
    refine Integrable.mono' hf.norm ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact hf.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [norm_mul]
      have hexp : ‖Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))‖ = 1 := by
        have : Complex.I * (ν : ℂ) * (t : ℂ) = ((ν * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
  have hfun : (fun t : ℝ ↦ f t • heisenbergEvol H A t) =
      fun t : ℝ ↦ ∑ ν ∈ bohrFreqs hH,
        (f t * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))) • bohrComponent hH A ν := by
    funext t
    rw [heisenbergEvol_eq_sum_bohr hH A t, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [smul_smul]
  rw [hfun, MeasureTheory.integral_finsetSum (bohrFreqs hH) hint, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [integral_smul_const, smul_smul]
  congr 1
  simp only [fourierTransform]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  push_cast
  ring_nf

/-- If `f` is real-valued (and integrable) and `A` is Hermitian, then `Â_f` is Hermitian
(Section 4 of `arXiv:2512.10247`). -/
theorem isHermitian_filteredOp {H A : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian)
    {f : ℝ → ℂ} (hf : Integrable f) (hreal : ∀ t : ℝ, (f t).im = 0) :
    (filteredOp H A f).IsHermitian := by
  rw [Matrix.IsHermitian, filteredOp_eq_sum_bohr hH A hf, Matrix.conjTranspose_sum]
  refine Finset.sum_nbij (fun ν ↦ -ν) ?_ ?_ ?_ ?_
  · intro ν hν
    rw [bohrFreqs, Finset.mem_image] at hν ⊢
    obtain ⟨p, _, hp⟩ := hν
    exact ⟨p.swap, Finset.mem_univ _, by simp only [Prod.fst_swap, Prod.snd_swap]; linarith⟩
  · intro ν₁ _ ν₂ _ h; linarith
  · intro ν hν
    refine ⟨-ν, ?_, neg_neg ν⟩
    rw [Finset.mem_coe, bohrFreqs, Finset.mem_image] at hν ⊢
    obtain ⟨p, _, hp⟩ := hν
    exact ⟨p.swap, Finset.mem_univ _, by simp only [Prod.fst_swap, Prod.snd_swap]; linarith⟩
  · intro ν _
    rw [Matrix.conjTranspose_smul, bohrComponent_conjTranspose hH A ν, hA.eq]
    congr 1
    simp only [fourierTransform, Complex.star_def, map_mul, neg_neg]
    congr 1
    · rw [map_inv₀, Complex.conj_ofReal]
    · rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      have hft : starRingEnd ℂ (f t) = f t := Complex.conj_eq_iff_im.mpr (hreal t)
      rw [map_mul, hft, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring

/-- Operator norm bound on the filtered operator: `‖Â_f‖ ≤ (2π)^{-1/2} (∫ ‖f‖) ‖A‖`. -/
theorem l2_opNorm_filteredOp_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ)
    (f : ℝ → ℂ) :
    ‖filteredOp H A f‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (∫ t : ℝ, ‖f t‖) * ‖A‖ := by
  rw [filteredOp, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  gcongr
  calc
    ‖∫ t : ℝ, f t • heisenbergEvol H A t‖
      ≤ ∫ t : ℝ, ‖f t • heisenbergEvol H A t‖ := norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖f t‖ * ‖A‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [norm_smul, l2_opNorm_heisenbergEvol hH]
    _ = (∫ t : ℝ, ‖f t‖) * ‖A‖ := integral_mul_const _ _

/-- Tail truncation bound `‖Â_f - Â_{f,T}‖ ≤ (2π)^{-1/2} (∫_{|t| > T} ‖f(t)‖ dt) ‖A‖`. -/
theorem l2_opNorm_filteredOp_sub_truncated_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (A : Matrix ι ι ℂ) {f : ℝ → ℂ} (hf : Integrable f) {T : ℝ} (hT : 0 ≤ T) :
    ‖filteredOp H A f - truncatedFilteredOp H A f T‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (∫ t in {t : ℝ | T < |t|}, ‖f t‖) * ‖A‖ := by
  have hint := integrable_smul_heisenbergEvol hH A hf
  have hle : -T ≤ T := by linarith
  have hsub : filteredOp H A f - truncatedFilteredOp H A f T =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
        ∫ t in (Set.Ioc (-T) T)ᶜ, f t • heisenbergEvol H A t := by
    rw [filteredOp, truncatedFilteredOp, ← smul_sub,
      intervalIntegral.integral_of_le hle]
    congr 1
    have hadd := integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hint
    exact (eq_sub_of_add_eq' hadd).symm
  rw [hsub, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  gcongr
  have hae : {t : ℝ | T < |t|} =ᵐ[volume] (Set.Ioc (-T) T)ᶜ := by
    have hdiff : ({t : ℝ | T < |t|} : Set ℝ) ⊆ (Set.Ioc (-T) T)ᶜ := by
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le]
      rcases lt_or_ge t 0 with hneg | hpos
      · left; rw [abs_of_neg hneg] at ht; linarith
      · right; rw [abs_of_nonneg hpos] at ht; linarith
    have hcompl_sub : (Set.Ioc (-T) T)ᶜ \ {t : ℝ | T < |t|} ⊆ {-T} := by
      intro t ht
      simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le,
        Set.mem_ofPred_eq, not_lt] at ht
      have habs : -T ≤ t ∧ t ≤ T := abs_le.mp ht.2
      rcases ht.1 with h1 | h2
      · exact Set.mem_singleton_iff.mpr (le_antisymm h1 habs.1)
      · linarith
    refine (MeasureTheory.ae_eq_set).mpr ⟨?_, ?_⟩
    · simp [Set.sdiff_eq_empty.mpr hdiff]
    · exact measure_mono_null hcompl_sub (measure_singleton _)
  calc
    ‖∫ t in (Set.Ioc (-T) T)ᶜ, f t • heisenbergEvol H A t‖
      ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, ‖f t • heisenbergEvol H A t‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t in (Set.Ioc (-T) T)ᶜ, ‖f t‖ * ‖A‖ := by
        refine setIntegral_congr_ae measurableSet_Ioc.compl
          (Filter.Eventually.of_forall fun t _ ↦ ?_)
        rw [norm_smul, l2_opNorm_heisenbergEvol hH]
    _ = ∫ t in {t : ℝ | T < |t|}, ‖f t‖ * ‖A‖ :=
        MeasureTheory.setIntegral_congr_set hae.symm
    _ = (∫ t in {t : ℝ | T < |t|}, ‖f t‖) * ‖A‖ := integral_mul_const _ _

/-- Integral formula for `fourierTransform`. -/
theorem fourierTransform_eq_integral (f : ℝ → ℂ) (ν : ℝ) :
    fourierTransform f ν =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ t : ℝ, Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) * f t := by
  rfl

/-- Zero-frequency evaluation `fourierTransform f 0 = (2π)^{-1/2} ∫ f(t) dt`. -/
theorem fourierTransform_zero (f : ℝ → ℂ) :
    fourierTransform f 0 = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ t : ℝ, f t := by
  simp [fourierTransform]

/-- Integral formula for `truncatedFilteredOp`. -/
theorem truncatedFilteredOp_eq_integral (H A : Matrix ι ι ℂ) (f : ℝ → ℂ) (T : ℝ) :
    truncatedFilteredOp H A f T =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • ∫ t in -T..T, f t • heisenbergEvol H A t := by
  rfl

/-- Every eigenvalue difference `E_i - E_j` belongs to `bohrFreqs hH`. -/
theorem sub_eigenvalues_mem_bohrFreqs {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i j : ι) :
    hH.eigenvalues i - hH.eigenvalues j ∈ bohrFreqs hH :=
  Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-- For any integrable filter `f` with `f̂(0) = 1`, the ground-state diagonal block of `Â_f`
equals `|ψ₀⟩⟨ψ₀| A |ψ₀⟩⟨ψ₀|`. -/
theorem pureState_mul_filteredOp_mul_pureState {H : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ ι}
    {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (A : Matrix ι ι ℂ)
    {f : ℝ → ℂ} (hf : Integrable f) (hf0 : fourierTransform f 0 = 1) :
    Cslib.Quantum.pureState ψ₀ * filteredOp H A f * Cslib.Quantum.pureState ψ₀ =
      Cslib.Quantum.pureState ψ₀ * A * Cslib.Quantum.pureState ψ₀ := by
  set P₀ : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ₀
  rw [filteredOp_eq_sum_bohr h.isHermitian A hf, Matrix.mul_sum, Finset.sum_mul]
  have hterm : ∀ ν ∈ bohrFreqs h.isHermitian,
      P₀ * (fourierTransform f (-ν) • bohrComponent h.isHermitian A ν) * P₀ =
        P₀ * bohrComponent h.isHermitian A ν * P₀ := by
    intro ν _
    rw [Matrix.mul_smul, Matrix.smul_mul, bohrComponent, Matrix.mul_sum, Finset.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpν : h.isHermitian.eigenvalues p.1 - h.isHermitian.eigenvalues p.2 = ν :=
      (Finset.mem_filter.mp hp).2
    by_cases hp1 : h.isHermitian.eigenvalues p.1 = groundEnergy h
    · by_cases hp2 : h.isHermitian.eigenvalues p.2 = groundEnergy h
      · have hν0 : ν = 0 := by linarith
        rw [hν0, neg_zero, hf0, one_smul]
      · have h0 : eigenProj h.isHermitian p.2 * P₀ = 0 := h.eigenProj_mul_pureState_eq_zero hp2
        simp [Matrix.mul_assoc, h0]
    · have h0 : P₀ * eigenProj h.isHermitian p.1 = 0 := h.pureState_mul_eigenProj_eq_zero hp1
      simp [← Matrix.mul_assoc, h0]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Matrix.mul_sum,
    sum_bohrComponent_eq h.isHermitian A]

/-- Excited-to-ground off-diagonal block identity for a filtered operator `Â_f` when `Δ > 0`:
`(1 - |ψ₀⟩⟨ψ₀|) Â_f |ψ₀⟩⟨ψ₀| = D_f A |ψ₀⟩⟨ψ₀|` where
`D_f = ∑_{E_j ≠ E₀} f̂(-(E_j - E₀)) |ψ_j⟩⟨ψ_j|`. -/
theorem excited_mul_filteredOp_mul_pureState {H : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ ι}
    {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (hΔ : 0 < Δ) (A : Matrix ι ι ℂ)
    {f : ℝ → ℂ} (hf : Integrable f) :
    (1 - Cslib.Quantum.pureState ψ₀) * filteredOp H A f * Cslib.Quantum.pureState ψ₀ =
      (∑ j : ι,
        (if h.isHermitian.eigenvalues j = groundEnergy h then (0 : ℂ)
         else fourierTransform f (-(h.isHermitian.eigenvalues j - groundEnergy h))) •
          eigenProj h.isHermitian j) * A * Cslib.Quantum.pureState ψ₀ := by
  set P₀ : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ₀
  set Q : Matrix ι ι ℂ := 1 - P₀
  have hQ_eq : Q =
      ∑ j with h.isHermitian.eigenvalues j ≠ groundEnergy h, eigenProj h.isHermitian j :=
    (h.sum_eigenProj_excited_eq_one_sub_pureState hΔ).symm
  rw [filteredOp_eq_sum_bohr h.isHermitian A hf, Matrix.mul_sum, Finset.sum_mul]
  have hQ_bohr : ∀ ν ∈ bohrFreqs h.isHermitian,
      Q * (fourierTransform f (-ν) • bohrComponent h.isHermitian A ν) * P₀ =
        ∑ p : ι × ι with h.isHermitian.eigenvalues p.1 - h.isHermitian.eigenvalues p.2 = ν,
          (if h.isHermitian.eigenvalues p.1 = groundEnergy h then (0 : ℂ)
           else fourierTransform f (-(h.isHermitian.eigenvalues p.1 - groundEnergy h))) •
            (eigenProj h.isHermitian p.1 * A * (eigenProj h.isHermitian p.2 * P₀)) := by
    intro ν _
    rw [Matrix.mul_smul, Matrix.smul_mul, bohrComponent, Matrix.mul_sum, Finset.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpν : h.isHermitian.eigenvalues p.1 - h.isHermitian.eigenvalues p.2 = ν :=
      (Finset.mem_filter.mp hp).2
    by_cases hp2 : h.isHermitian.eigenvalues p.2 = groundEnergy h
    · by_cases hp1 : h.isHermitian.eigenvalues p.1 = groundEnergy h
      · have hQp1 : Q * eigenProj h.isHermitian p.1 = 0 := by
          rw [hQ_eq, Finset.sum_mul]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjne : h.isHermitian.eigenvalues j ≠ groundEnergy h := (Finset.mem_filter.mp hj).2
          have hne : j ≠ p.1 := fun hjeq ↦ hjne (hjeq ▸ hp1)
          simp [eigenProj_mul_eigenProj, hne]
        simp only [hp1, ↓reduceIte, zero_smul]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQp1, Matrix.zero_mul, Matrix.zero_mul,
          Matrix.zero_mul, smul_zero]
      · have hQp1 : Q * eigenProj h.isHermitian p.1 = eigenProj h.isHermitian p.1 := by
          rw [hQ_eq, Finset.sum_mul]
          simp_rw [eigenProj_mul_eigenProj]
          have hmem : p.1 ∈ Finset.univ.filter
              (fun j ↦ h.isHermitian.eigenvalues j ≠ groundEnergy h) := by
            simp [hp1]
          rw [Finset.sum_ite_eq' _ p.1]
          simp [hmem]
        simp only [hp1, ↓reduceIte]
        rw [← hpν, hp2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQp1, Matrix.mul_assoc,
          Matrix.mul_assoc]
    · have hp2P0 : eigenProj h.isHermitian p.2 * P₀ = 0 :=
        h.eigenProj_mul_pureState_eq_zero hp2
      simp only [Matrix.mul_assoc, hp2P0, Matrix.mul_zero, smul_zero]
  rw [Finset.sum_congr rfl hQ_bohr]
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := bohrFreqs h.isHermitian)
    (g := fun p : ι × ι ↦ h.isHermitian.eigenvalues p.1 - h.isHermitian.eigenvalues p.2)
    (fun p _ ↦ sub_eigenvalues_mem_bohrFreqs h.isHermitian p.1 p.2)
    (fun p ↦ (if h.isHermitian.eigenvalues p.1 = groundEnergy h then (0 : ℂ)
       else fourierTransform f (-(h.isHermitian.eigenvalues p.1 - groundEnergy h))) •
        (eigenProj h.isHermitian p.1 * A * (eigenProj h.isHermitian p.2 * P₀)))]
  rw [Fintype.sum_prod_type]
  calc
    ∑ i, ∑ j,
        (if h.isHermitian.eigenvalues i = groundEnergy h then (0 : ℂ)
         else fourierTransform f (-(h.isHermitian.eigenvalues i - groundEnergy h))) •
          (eigenProj h.isHermitian i * A * (eigenProj h.isHermitian j * P₀))
      = ∑ i,
          ((if h.isHermitian.eigenvalues i = groundEnergy h then (0 : ℂ)
            else fourierTransform f (-(h.isHermitian.eigenvalues i - groundEnergy h))) •
              eigenProj h.isHermitian i) *
            A * ((∑ j, eigenProj h.isHermitian j) * P₀) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.smul_sum, ← Matrix.mul_sum, ← Finset.sum_mul, Matrix.smul_mul,
          Matrix.smul_mul]
    _ = _ := by
        rw [sum_eigenProj_eq_one h.isHermitian, Matrix.one_mul, ← Finset.sum_mul, ← Finset.sum_mul]

/-- If `f̂(-ν) = 0` for all Bohr frequencies `ν ≥ Δ` and `f̂(0) = 1`, then
`Â_f |ψ₀⟩⟨ψ₀| = ⟨ψ₀|A|ψ₀⟩ |ψ₀⟩⟨ψ₀|`. -/
theorem filteredOp_mul_pureState_of_fourier {H : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ ι}
    {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (hΔ : 0 < Δ) (A : Matrix ι ι ℂ)
    {f : ℝ → ℂ} (hf : Integrable f)
    (hpos : ∀ ν ∈ bohrFreqs h.isHermitian, Δ ≤ ν → fourierTransform f (-ν) = 0)
    (hf0 : fourierTransform f 0 = 1) :
    filteredOp H A f * Cslib.Quantum.pureState ψ₀ =
      expectation A ψ₀ • Cslib.Quantum.pureState ψ₀ := by
  set P₀ : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ₀
  have hQ : (1 - P₀) * filteredOp H A f * P₀ = 0 := by
    rw [excited_mul_filteredOp_mul_pureState h hΔ A hf]
    have hD : ∑ j : ι,
        (if h.isHermitian.eigenvalues j = groundEnergy h then (0 : ℂ)
         else fourierTransform f (-(h.isHermitian.eigenvalues j - groundEnergy h))) •
          eigenProj h.isHermitian j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hj
      · simp
      · have hge : groundEnergy h + Δ ≤ h.isHermitian.eigenvalues j := by
          rcases h.eigenvalue_eq_or_ge j with heq | hge
          · exact absurd heq hj
          · exact hge
        have hmem : h.isHermitian.eigenvalues j - groundEnergy h ∈ bohrFreqs h.isHermitian := by
          have hex : ∃ k : ι, h.isHermitian.eigenvalues k = groundEnergy h := by
            by_contra hall
            push Not at hall
            have h0 : P₀ = 0 := by
              rw [show P₀ = Cslib.Quantum.pureState ψ₀ from rfl,
                ← h.sum_eigenProj_ground_eq_pureState hΔ]
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              exact absurd (Finset.mem_filter.mp hk).2 (hall k)
            have h1 : ‖P₀‖ = 1 := by rw [l2_opNorm_pureState, h.norm_ground, one_pow]
            rw [h0, norm_zero] at h1
            norm_num at h1
          obtain ⟨k, hk⟩ := hex
          rw [← hk]
          exact sub_eigenvalues_mem_bohrFreqs h.isHermitian j k
        rw [hpos _ hmem (by linarith), zero_smul]
    rw [hD, Matrix.zero_mul, Matrix.zero_mul]
  have hP := pureState_mul_filteredOp_mul_pureState h A hf hf0
  have hsplit : filteredOp H A f * P₀ =
      P₀ * filteredOp H A f * P₀ + (1 - P₀) * filteredOp H A f * P₀ := by
    simp only [Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [hsplit, hQ, add_zero, hP, pureState_mul_mul_pureState]

/-- If `f̂(-ν) = 1` for all Bohr frequencies `ν ≤ 0`, then `|ψ₀⟩⟨ψ₀| Â_f = |ψ₀⟩⟨ψ₀| A`. -/
theorem pureState_mul_filteredOp_of_fourier {H : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ ι}
    {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (A : Matrix ι ι ℂ)
    {f : ℝ → ℂ} (hf : Integrable f)
    (hneg : ∀ ν ∈ bohrFreqs h.isHermitian, ν ≤ 0 → fourierTransform f (-ν) = 1) :
    Cslib.Quantum.pureState ψ₀ * filteredOp H A f = Cslib.Quantum.pureState ψ₀ * A := by
  set P₀ : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ₀
  rw [filteredOp_eq_sum_bohr h.isHermitian A hf, Matrix.mul_sum]
  have hterm : ∀ ν ∈ bohrFreqs h.isHermitian,
      P₀ * (fourierTransform f (-ν) • bohrComponent h.isHermitian A ν) =
        P₀ * bohrComponent h.isHermitian A ν := by
    intro ν hν
    rw [Matrix.mul_smul, bohrComponent, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpν : h.isHermitian.eigenvalues p.1 - h.isHermitian.eigenvalues p.2 = ν :=
      (Finset.mem_filter.mp hp).2
    by_cases hp1 : h.isHermitian.eigenvalues p.1 = groundEnergy h
    · have hν_le : ν ≤ 0 := by
        have hge := h.groundEnergy_le_eigenvalue p.2
        linarith
      rw [hneg ν hν hν_le, one_smul]
    · have hP0p1 : P₀ * eigenProj h.isHermitian p.1 = 0 :=
        h.pureState_mul_eigenProj_eq_zero hp1
      simp [← Matrix.mul_assoc, hP0p1]
  rw [Finset.sum_congr rfl hterm, ← Matrix.mul_sum, sum_bohrComponent_eq h.isHermitian A]

end BohrAndFiltered

section BlockEncodingBasic

variable {α ι : Type*}

/-- The `(a₀, a₀)` system block `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` of a bipartite operator `U`. -/
@[expose] def topLeftBlock (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ U (a₀, i) (a₀, j)

/-- Entrywise evaluation of `topLeftBlock`. -/
@[simp]
theorem topLeftBlock_apply (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) (i j : ι) :
    topLeftBlock U a₀ i j = U (a₀, i) (a₀, j) := rfl

/-- Adjoint of `topLeftBlock U a₀` equals `topLeftBlock Uᴴ a₀`. -/
theorem topLeftBlock_conjTranspose (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) :
    (topLeftBlock U a₀)ᴴ = topLeftBlock Uᴴ a₀ := by
  ext i j
  simp [topLeftBlock]

end BlockEncodingBasic

section BlockEncoding

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Action of `topLeftBlock U a₀` matches conditioning `U(|a₀⟩ ⊗ |ψ⟩)` onto `⟨a₀|`. -/
theorem topLeftBlock_mulVec (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α)
    (ψ : EuclideanSpace ℂ ι) :
    (topLeftBlock U a₀).toEuclideanLin ψ =
      Cslib.Quantum.condState a₀
        (U.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ)) := by
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, topLeftBlock_apply,
    Cslib.Quantum.condState_apply, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  rw [Fintype.sum_prod_type]
  simp

/-- The operator norm of `topLeftBlock U a₀` is at most the operator norm of `U`. -/
theorem l2_opNorm_topLeftBlock_le (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) :
    ‖topLeftBlock U a₀‖ ≤ ‖U‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock U a₀) ψ =
      Cslib.Quantum.condState a₀
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ)) := by
    rw [toEuclideanCLM_apply_eq, toEuclideanCLM_apply_eq]
    exact topLeftBlock_mulVec U a₀ ψ
  rw [h1]
  have hcond : ∀ Ψ : EuclideanSpace ℂ (α × ι), ‖Cslib.Quantum.condState a₀ Ψ‖ ≤ ‖Ψ‖ := by
    intro Ψ
    have hsq : ‖Cslib.Quantum.condState a₀ Ψ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
      rw [Cslib.Quantum.norm_condState_sq, ← Cslib.Quantum.measureProb_univ]
      exact Cslib.Quantum.measureProb_le_measureProb_univ Ψ _
    nlinarith [norm_nonneg (Cslib.Quantum.condState a₀ Ψ), norm_nonneg Ψ]
  calc
    ‖Cslib.Quantum.condState a₀
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ))‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ)‖ := hcond _
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ *
          ‖Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U).le_opNorm _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖ψ‖ := by
        rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]

/-- A unitary `U` on `α × ι` is an `ε`-approximate block-encoding of `A` with marked ancilla
state `|a₀⟩` if `‖(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I) - A‖ ≤ ε` (Section 2 & Appendix A). -/
structure IsBlockEncoding (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α)
    (A : Matrix ι ι ℂ) (ε : ℝ) : Prop where
  /-- The block-encoding operator `U` is unitary. -/
  unitary : U ∈ Matrix.unitaryGroup (α × ι) ℂ
  /-- The `(a₀, a₀)` block approximates `A` within `ε` in operator norm. -/
  approx : ‖topLeftBlock U a₀ - A‖ ≤ ε

/-- An exact (`0`-approximate) block-encoding satisfies `topLeftBlock U a₀ = A`. -/
theorem IsBlockEncoding.topLeftBlock_eq {U : Matrix (α × ι) (α × ι) ℂ} {a₀ : α}
    {A : Matrix ι ι ℂ} (h : IsBlockEncoding U a₀ A 0) : topLeftBlock U a₀ = A :=
  sub_eq_zero.mp (norm_le_zero_iff.mp h.approx)

end BlockEncoding

end Papers.arxiv_2512_10247
