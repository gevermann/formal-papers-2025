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

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for Entropy Estimation via Ancilla Measurement

This module defines the fundamental mathematical objects for arXiv:2502.07571 ("Estimation of
Nonlinear Physical Quantities By Measuring Ancillas" by Nhat A. Nghiem and Tzu-Chieh Wei):

- Quantum Rényi entropy `renyiEntropy` (`main.tex:94`, Eq. `eq:Renyi`) and von Neumann entropy
  `vonNeumannEntropy` (`main.tex:95`, Eq. `eq:vonNeumann`, directly recalling
  `Matrix.vonNeumannEntropy` from `TauCeti.Analysis.Matrix.Entropy`).
- Exact and `ε`-approximate unitary block encodings (`IsExactBlockEncoding`,
  `IsApproxBlockEncoding`; Appendix A, Definition 1 `def: blockencode`, `main.tex:606-623`).
- The ancilla computational-basis measurement `ancillaPOVM` and ancilla `|0⟩` success probability
  `ancillaZeroProb` (Section 2, Eq. `7`, `main.tex:153-166`).
- The maximally mixed state `maxMixedState` (Section 3.3, `main.tex:426`).

## Main definitions

- `Papers.«arxiv-2502.07571».vonNeumannEntropy`: von Neumann entropy `-Tr(ρ log ρ)`.
- `Papers.«arxiv-2502.07571».renyiEntropy`: α-order Rényi entropy `(1 - α)⁻¹ log Tr(ρ^α)`.
- `Papers.«arxiv-2502.07571».blockExtract`: top-left block `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)`.
- `Papers.«arxiv-2502.07571».IsExactBlockEncoding`: exact unitary block encoding.
- `Papers.«arxiv-2502.07571».IsApproxBlockEncoding`: `ε`-approximated unitary block encoding.
- `Papers.«arxiv-2502.07571».ancillaPOVM`: computational-basis POVM on the ancilla register.
- `Papers.«arxiv-2502.07571».ancillaZeroProb`: probability of measuring ancilla state `a₀`.
- `Papers.«arxiv-2502.07571».maxMixedState`: the maximally mixed state `I / d`.

## Main results

- Basic spectral bounds for density matrices (`eigenvalues_nonneg`, `eigenvalues_le_one`,
  `norm_le_one`, `re_trace_rpow_eq_sum_eigenvalues`, `re_trace_rpow_pos`).
- Operator-norm bounds for unitary matrices and block extractions (`norm_unitary_le_one`,
  `norm_blockExtract_le`, `IsExactBlockEncoding.norm_le_one`).
- Equivalence and monotonicity API for exact and approximate block encodings.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Quantum Entropies (Section 2, Eqs. `eq:Renyi` and `eq:vonNeumann`) -/

/-- The von Neumann entropy `S_v(ρ) = -Tr(ρ log ρ)` in natural logarithm, directly recalling
`Matrix.vonNeumannEntropy` (`main.tex:95`, Eq. `eq:vonNeumann`). -/
abbrev vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) : ℝ :=
  Matrix.vonNeumannEntropy ρ

/-- Spectral formula for `vonNeumannEntropy` of a Hermitian matrix as the sum of
`Real.negMulLog` over its eigenvalues. -/
theorem vonNeumannEntropy_eq_sum_negMulLog {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropy ρ = ∑ i : n, Real.negMulLog (hρ.eigenvalues i) :=
  hρ.vonNeumannEntropy_eq_sum_negMulLog

/-- The `α`-order quantum Rényi entropy `S_α(ρ) = (1 - α)⁻¹ log Tr(ρ^α)` in natural logarithm
(`main.tex:94`, Eq. `eq:Renyi`), defined via the continuous functional calculus matrix power
`ρ ^ α`. -/
def renyiEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℝ) (ρ : Matrix n n ℂ) : ℝ :=
  (1 - α)⁻¹ * Real.log (RCLike.re (ρ ^ α).trace)

/-- Semantic formula for `renyiEntropy` in terms of `Tr(ρ^α)`. -/
theorem renyiEntropy_eq_inv_mul_log_re_trace_rpow {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℝ) (ρ : Matrix n n ℂ) :
    renyiEntropy α ρ = (1 - α)⁻¹ * Real.log (RCLike.re (ρ ^ α).trace) := by
  rw [renyiEntropy]

/-- The maximally mixed state `I / dim(n)` on a finite-dimensional quantum system
(`main.tex:426`). -/
def maxMixedState (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℂ :=
  ((Fintype.card n : ℂ)⁻¹) • (1 : Matrix n n ℂ)

/-- Characterization of `maxMixedState n` as a scalar multiple of the identity matrix. -/
theorem maxMixedState_eq_smul_one (n : Type*) [Fintype n] [DecidableEq n] :
    maxMixedState n = ((Fintype.card n : ℂ)⁻¹) • (1 : Matrix n n ℂ) := by
  rw [maxMixedState]

/-! ### Block Encoding Unitary (Appendix A, Definition 1 `def: blockencode`) -/

/-- The top-left block `(⟨a₀| ⊗ I) U (|a₀⟩ ⊗ I)` extracted from a bipartite operator `U` on
`a × n` with distinguished ancilla basis state `a₀ : a` (`main.tex:619`). -/
def blockExtract {a n : Type*} (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ U (a₀, i) (a₀, j)

@[simp]
theorem blockExtract_apply {a n : Type*} (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) (i j : n) :
    blockExtract a₀ U i j = U (a₀, i) (a₀, j) := by
  rw [blockExtract, of_apply]

/-- Exact unitary block encoding of `A` with distinguished ancilla state `a₀`
(Appendix A, Definition 1 `def: blockencode`, `main.tex:606-619`). -/
structure IsExactBlockEncoding {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) (A : Matrix n n ℂ) : Prop where
  /-- The block-encoding operator `U` is unitary. -/
  mem_unitaryGroup : U ∈ Matrix.unitaryGroup (a × n) ℂ
  /-- The top-left `a₀`-block of `U` equals `A`. -/
  blockExtract_eq : blockExtract a₀ U = A

/-- `ε`-approximated unitary block encoding of `A` with respect to the `ℓ²` operator norm
(Appendix A, Definition 1 `def: blockencode`, `main.tex:620-622`). -/
structure IsApproxBlockEncoding {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) (ε : ℝ) (U : Matrix (a × n) (a × n) ℂ) (A : Matrix n n ℂ) :
    Prop where
  /-- The block-encoding operator `U` is unitary. -/
  mem_unitaryGroup : U ∈ Matrix.unitaryGroup (a × n) ℂ
  /-- The top-left `a₀`-block of `U` is within `ε` of `A` in `ℓ²` operator norm. -/
  norm_sub_le : ‖blockExtract a₀ U - A‖ ≤ ε

/-! ### Ancilla Computational-Basis Measurement (Section 2, Eq. `7`) -/

/-- The projective computational-basis POVM on the ancilla register `a` of a joint ancilla-system
space `a × n`, with effects `|b⟩⟨b| ⊗ I_n` (`main.tex:162-165`). -/
def ancillaPOVM (a n : Type*) [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n] :
    Cslib.Quantum.POVM a (a × n) where
  effect b := Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ)
  posSemidef b := by
    have h1 : (Matrix.single b b (1 : ℂ) : Matrix a a ℂ).PosSemidef := by
      have hket : Matrix.single b b (1 : ℂ) = Cslib.Quantum.pureState (Cslib.Quantum.ket b) := by
        ext i j
        simp only [Matrix.single, Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply,
          of_apply]
        by_cases hi : b = i <;> by_cases hj : b = j
        · subst hi; subst hj; simp
        · subst hi; simp [hj, Ne.symm hj]
        · subst hj; simp [hi, Ne.symm hi]
        · simp [hi, hj, Ne.symm hi, Ne.symm hj]
      rw [hket]
      exact Cslib.Quantum.posSemidef_pureState _
    exact h1.kronecker Matrix.PosSemidef.one
  sum_effect := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.single, Matrix.one_apply, of_apply,
      Prod.mk.injEq]
    by_cases h : i₁ = i₂
    · subst h
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro b _
        by_cases h1 : b = i₁
        · subst h1
          simp [h]
        · simp [h1]

@[simp]
theorem ancillaPOVM_effect {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (b : a) :
    (ancillaPOVM a n).effect b = Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ) := by
  rw [ancillaPOVM]

/-- Probability of measuring the ancilla register in state `a₀` after applying `U` to
`|a₀⟩⟨a₀| ⊗ σ` (Section 2, Eq. `7`, `main.tex:157-165`). -/
def ancillaZeroProb {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) (σ : Matrix n n ℂ) : ℝ :=
  (ancillaPOVM a n).densityProb
    (U * (Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) ⊗ₖ σ) * Uᴴ) a₀

/-- Expression of `ancillaZeroProb` via `POVM.densityProb`. -/
theorem ancillaZeroProb_eq_densityProb {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) (σ : Matrix n n ℂ) :
    ancillaZeroProb a₀ U σ =
      (ancillaPOVM a n).densityProb
        (U * (Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) ⊗ₖ σ) * Uᴴ) a₀ := by
  rw [ancillaZeroProb]

/-- Reindexing a unitary matrix along an equivalence preserves unitarity. -/
theorem reindex_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup κ ℂ := by
  have hU' : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [star_eq_conjTranspose, reindex_apply, conjTranspose_submatrix]
  have hmul : Uᴴ.submatrix e.symm e.symm * U.submatrix e.symm e.symm =
      (Uᴴ * U).submatrix e.symm e.symm :=
    Matrix.submatrix_mul_equiv Uᴴ U e.symm e.symm e.symm
  rw [hmul, hU', Matrix.submatrix_one_equiv]

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  have hU' : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hV' : Vᴴ * V = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, hU', hV',
    one_kronecker_one]

/-- The conjugate transpose of a unitary matrix is unitary. -/
theorem conjTranspose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  simpa only [star_eq_conjTranspose, conjTranspose_conjTranspose] using h1

/-! ### Semantic API for `blockExtract` and Unitary Operator Norms -/

theorem blockExtract_conjTranspose {a n : Type*} (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) :
    blockExtract a₀ Uᴴ = (blockExtract a₀ U)ᴴ := by
  ext i j
  simp [blockExtract_apply, conjTranspose_apply]

theorem blockExtract_add {a n : Type*} (a₀ : a) (U V : Matrix (a × n) (a × n) ℂ) :
    blockExtract a₀ (U + V) = blockExtract a₀ U + blockExtract a₀ V := by
  ext i j
  simp [blockExtract_apply]

theorem blockExtract_sub {a n : Type*} (a₀ : a) (U V : Matrix (a × n) (a × n) ℂ) :
    blockExtract a₀ (U - V) = blockExtract a₀ U - blockExtract a₀ V := by
  ext i j
  simp [blockExtract_apply]

theorem blockExtract_smul {a n : Type*} (a₀ : a) (c : ℂ) (U : Matrix (a × n) (a × n) ℂ) :
    blockExtract a₀ (c • U) = c • blockExtract a₀ U := by
  ext i j
  simp [blockExtract_apply]

theorem blockExtract_one {a n : Type*} [DecidableEq a] [DecidableEq n] (a₀ : a) :
    blockExtract a₀ (1 : Matrix (a × n) (a × n) ℂ) = (1 : Matrix n n ℂ) := by
  ext i j
  simp [blockExtract_apply, Matrix.one_apply]

theorem blockExtract_kronecker {a n : Type*} (a₀ : a) (B : Matrix a a ℂ) (A : Matrix n n ℂ) :
    blockExtract a₀ (B ⊗ₖ A) = B a₀ a₀ • A := by
  ext i j
  simp [blockExtract_apply, kroneckerMap_apply]

/-- A unitary matrix has `ℓ²` operator norm at most `1`. -/
theorem norm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hUstar : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
      have hlin : (U.toEuclideanLin x).ofLp = U *ᵥ x.ofLp := rfl
      rw [PiLp.inner_apply, PiLp.inner_apply]
      have hdot : ∀ u v : EuclideanSpace ℂ ι,
          ∑ i, inner ℂ (u.ofLp i) (v.ofLp i) = star u.ofLp ⬝ᵥ v.ofLp := by
        intro u v
        simp [dotProduct, mul_comm]
      rw [hdot, hdot, hlin, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, hUstar, Matrix.vecMul_one]
    have hre := congrArg Complex.re hinner
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
  change ‖U.toEuclideanLin x‖ ≤ ‖x‖
  nlinarith [norm_nonneg (U.toEuclideanLin x), norm_nonneg x]

/-- Extracting a top-left block does not increase the `ℓ²` operator norm. -/
theorem norm_blockExtract_le {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) : ‖blockExtract a₀ U‖ ≤ ‖U‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun x ↦ ?_
  change ‖(blockExtract a₀ U).toEuclideanLin x‖ ≤ ‖U‖ * ‖x‖
  set emb : EuclideanSpace ℂ (a × n) :=
    (EuclideanSpace.equiv (a × n) ℂ).symm fun p : a × n ↦ if p.1 = a₀ then x.ofLp p.2 else 0
  have hemb_apply : ∀ (b : a) (j : n), emb.ofLp (b, j) = if b = a₀ then x.ofLp j else 0 := by
    intro b j
    rfl
  have hemb_norm : ‖emb‖ = ‖x‖ := by
    have hsq : ‖emb‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₀]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [hemb_apply]
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hemb_apply, hb]
      · simp
    nlinarith [norm_nonneg emb, norm_nonneg x]
  set y : EuclideanSpace ℂ (a × n) := U.toEuclideanLin emb
  set z : EuclideanSpace ℂ n := (blockExtract a₀ U).toEuclideanLin x
  have hle_sq : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hterm : ∀ i : n, ‖z.ofLp i‖ ^ 2 = ‖y.ofLp (a₀, i)‖ ^ 2 := by
      intro i
      congr 2
      change ((blockExtract a₀ U) *ᵥ x.ofLp) i = (U *ᵥ emb.ofLp) (a₀, i)
      simp only [Matrix.mulVec, dotProduct, blockExtract_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₀]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [hemb_apply]
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hemb_apply, hb]
      · simp
    calc
      ∑ i : n, ‖z.ofLp i‖ ^ 2 = ∑ i : n, ‖y.ofLp (a₀, i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
      _ ≤ ∑ b : a, ∑ i : n, ‖y.ofLp (b, i)‖ ^ 2 :=
        Finset.single_le_sum (f := fun b ↦ ∑ i : n, ‖y.ofLp (b, i)‖ ^ 2)
          (fun b _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ a₀)
  have hle : ‖z‖ ≤ ‖y‖ := by
    nlinarith [norm_nonneg z, norm_nonneg y]
  have hU_mul : ‖y‖ ≤ ‖U‖ * ‖emb‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) U) emb
  calc
    ‖z‖ ≤ ‖y‖ := hle
    _ ≤ ‖U‖ * ‖emb‖ := hU_mul
    _ = ‖U‖ * ‖x‖ := by rw [hemb_norm]

/-- Every block extracted from a unitary has operator norm at most `1`. -/
theorem norm_blockExtract_le_one {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) {U : Matrix (a × n) (a × n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (a × n) ℂ) : ‖blockExtract a₀ U‖ ≤ 1 :=
  (norm_blockExtract_le a₀ U).trans (norm_unitary_le_one hU)

/-- Any operator admitting an exact unitary block encoding has `ℓ²` operator norm at most `1`. -/
theorem IsExactBlockEncoding.norm_le_one {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsExactBlockEncoding a₀ U A) : ‖A‖ ≤ 1 := by
  rw [← h.blockExtract_eq]
  exact norm_blockExtract_le_one a₀ h.mem_unitaryGroup

/-- An exact block encoding is a `0`-approximated block encoding (and hence `ε`-approximated for
any `0 ≤ ε`). -/
theorem IsExactBlockEncoding.isApprox {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsExactBlockEncoding a₀ U A) {ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxBlockEncoding a₀ ε U A :=
  ⟨h.mem_unitaryGroup, by simp [h.blockExtract_eq, hε]⟩

/-- An exact block encoding is equivalent to a `0`-approximated block encoding. -/
theorem isExactBlockEncoding_iff_approx_zero {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) (A : Matrix n n ℂ) :
    IsExactBlockEncoding a₀ U A ↔ IsApproxBlockEncoding a₀ 0 U A := by
  constructor
  · intro h
    exact h.isApprox le_rfl
  · rintro ⟨hU, hnorm⟩
    exact ⟨hU, sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)⟩

/-- Monotonicity of approximate block encoding in the error parameter `ε`. -/
theorem IsApproxBlockEncoding.mono {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] {a₀ : a} {ε₁ ε₂ : ℝ} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsApproxBlockEncoding a₀ ε₁ U A) (hle : ε₁ ≤ ε₂) :
    IsApproxBlockEncoding a₀ ε₂ U A :=
  ⟨h.mem_unitaryGroup, h.norm_sub_le.trans hle⟩

/-- The conjugate transpose of an exact block encoding of `A` encodes `Aᴴ`. -/
theorem IsExactBlockEncoding.conjTranspose {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsExactBlockEncoding a₀ U A) : IsExactBlockEncoding a₀ Uᴴ Aᴴ :=
  ⟨conjTranspose_mem_unitaryGroup h.mem_unitaryGroup,
    by rw [blockExtract_conjTranspose, h.blockExtract_eq]⟩

/-- The conjugate transpose of an `ε`-approximated block encoding of `A` is an `ε`-approximated
block encoding of `Aᴴ`. -/
theorem IsApproxBlockEncoding.conjTranspose {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] {a₀ : a} {ε : ℝ} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsApproxBlockEncoding a₀ ε U A) : IsApproxBlockEncoding a₀ ε Uᴴ Aᴴ := by
  refine ⟨conjTranspose_mem_unitaryGroup h.mem_unitaryGroup, ?_⟩
  rw [blockExtract_conjTranspose, ← Matrix.conjTranspose_sub]
  simpa only [← star_eq_conjTranspose, norm_star] using h.norm_sub_le

/-! ### Spectral and Trace API for Density Matrices -/

/-- The maximally mixed state `I / dim(n)` is a density matrix whenever `n` is nonempty. -/
theorem isDensityMatrix_maxMixedState (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    IsDensityMatrix (maxMixedState n) where
  posSemidef := by
    have hpos : (0 : ℝ) ≤ ((Fintype.card n : ℝ)⁻¹) :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hsmul : maxMixedState n = ((Fintype.card n : ℝ)⁻¹ : ℝ) • (1 : Matrix n n ℂ) := by
      ext i j
      simp [maxMixedState, Complex.real_smul]
    rw [hsmul]
    exact Matrix.PosSemidef.one.smul hpos
  trace_eq_one := by
    have hne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [maxMixedState, Matrix.trace_smul, Matrix.trace_one, hne]

/-- Every eigenvalue of a density matrix is nonnegative. -/
theorem isDensityMatrix_eigenvalues_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (i : n) :
    0 ≤ hρ.posSemidef.isHermitian.eigenvalues i :=
  hρ.posSemidef.eigenvalues_nonneg i

/-- The eigenvalues of a density matrix sum to `1`. -/
theorem isDensityMatrix_sum_eigenvalues_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ i : n, hρ.posSemidef.isHermitian.eigenvalues i = 1 := by
  have htr := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
  rw [hρ.trace_eq_one] at htr
  have hre := congrArg Complex.re htr
  simpa using hre.symm

/-- Every eigenvalue of a density matrix lies in `[0, 1]`. -/
theorem isDensityMatrix_eigenvalues_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (i : n) :
    hρ.posSemidef.isHermitian.eigenvalues i ≤ 1 := by
  calc
    hρ.posSemidef.isHermitian.eigenvalues i
        ≤ ∑ j : n, hρ.posSemidef.isHermitian.eigenvalues j :=
      Finset.single_le_sum (fun j _ ↦ isDensityMatrix_eigenvalues_nonneg hρ j) (Finset.mem_univ i)
    _ = 1 := isDensityMatrix_sum_eigenvalues_eq_one hρ

/-- Every density matrix has `ℓ²` operator norm at most `1`. -/
theorem isDensityMatrix_norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : ‖ρ‖ ≤ 1 := by
  rw [hρ.posSemidef.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  rw [Real.norm_of_nonneg (isDensityMatrix_eigenvalues_nonneg hρ i)]
  exact isDensityMatrix_eigenvalues_le_one hρ i

/-- Every density matrix satisfies `ρ ≤ 1` in the Loewner order (`1 - ρ` is positive
semidefinite). -/
theorem isDensityMatrix_one_sub_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : (1 - ρ).PosSemidef := by
  have hsa : IsSelfAdjoint ρ := hρ.posSemidef.isHermitian
  have h1 : (1 - ρ) = cfc (fun x : ℝ ↦ 1 - x) ρ := by
    have hsub := cfc_sub (R := ℝ) (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x) (a := ρ)
      (by fun_prop) (by fun_prop)
    rw [cfc_const_one ℝ ρ, cfc_id' ℝ ρ] at hsub
    exact hsub.symm
  rw [h1]
  refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦ ?_)
  rw [hρ.posSemidef.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact sub_nonneg.mpr (isDensityMatrix_eigenvalues_le_one hρ i)

/-- For a positive semidefinite matrix `ρ` and real exponent `α`, the real part of `Tr(ρ^α)` equals
the sum of `λ_i ^ α` over the eigenvalues `λ_i` of `ρ`. -/
theorem re_trace_rpow_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (α : ℝ) :
    RCLike.re (ρ ^ α).trace = ∑ i : n, (hρ.isHermitian.eigenvalues i) ^ α := by
  rw [CFC.rpow_eq_cfc_real hρ.nonneg, hρ.isHermitian.trace_cfc]
  simp

/-- For any density matrix `ρ` and real exponent `α`, `Tr(ρ^α)` is strictly positive. -/
theorem re_trace_rpow_pos {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (α : ℝ) :
    0 < RCLike.re (ρ ^ α).trace := by
  rw [re_trace_rpow_eq_sum_eigenvalues hρ.posSemidef α]
  have hex : ∃ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i := by
    by_contra hall
    push Not at hall
    have hsum : ∑ i : n, hρ.posSemidef.isHermitian.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hall i
    linarith [isDensityMatrix_sum_eigenvalues_eq_one hρ]
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (isDensityMatrix_eigenvalues_nonneg hρ i) α)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos hi₀ α⟩

/-- Spectral formula for the `α`-order Rényi entropy of a positive semidefinite matrix `ρ`. -/
theorem renyiEntropy_eq_div_log_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (α : ℝ) :
    renyiEntropy α ρ = (1 - α)⁻¹ * Real.log (∑ i : n, (hρ.isHermitian.eigenvalues i) ^ α) := by
  rw [renyiEntropy, re_trace_rpow_eq_sum_eigenvalues hρ α]

/-- Nonnegativity of the ancilla `|0⟩` measurement probability for any density matrix `σ` and
unitary `U`. -/
theorem ancillaZeroProb_nonneg {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) {U : Matrix (a × n) (a × n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (a × n) ℂ) {σ : Matrix n n ℂ} (hσ : IsDensityMatrix σ) :
    0 ≤ ancillaZeroProb a₀ U σ := by
  have hinit : IsDensityMatrix (Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) ⊗ₖ σ) := by
    refine ⟨(Cslib.Quantum.posSemidef_pureState _).kronecker hσ.posSemidef, ?_⟩
    rw [Matrix.trace_kronecker, Cslib.Quantum.trace_pureState, Cslib.Quantum.norm_ket,
      hσ.trace_eq_one]
    simp
  exact (ancillaPOVM a n).densityProb_nonneg (hinit.conj_unitary hU).posSemidef a₀

/-- The ancilla `|0⟩` measurement probability is at most `1` for any density matrix `σ` and
unitary `U`. -/
theorem ancillaZeroProb_le_one {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) {U : Matrix (a × n) (a × n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (a × n) ℂ) {σ : Matrix n n ℂ} (hσ : IsDensityMatrix σ) :
    ancillaZeroProb a₀ U σ ≤ 1 := by
  have hinit : IsDensityMatrix (Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) ⊗ₖ σ) := by
    refine ⟨(Cslib.Quantum.posSemidef_pureState _).kronecker hσ.posSemidef, ?_⟩
    rw [Matrix.trace_kronecker, Cslib.Quantum.trace_pureState, Cslib.Quantum.norm_ket,
      hσ.trace_eq_one]
    simp
  have hev := hinit.conj_unitary hU
  calc
    ancillaZeroProb a₀ U σ
        ≤ ∑ b : a, (ancillaPOVM a n).densityProb
            (U * (Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) ⊗ₖ σ) * Uᴴ) b :=
      Finset.single_le_sum (fun b _ ↦ (ancillaPOVM a n).densityProb_nonneg hev.posSemidef b)
        (Finset.mem_univ a₀)
    _ = (U * (Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) ⊗ₖ σ) * Uᴴ).trace.re :=
      (ancillaPOVM a n).sum_densityProb _
    _ = 1 := by rw [hev.trace_eq_one]; simp

end Papers.arxiv_2502_07571
