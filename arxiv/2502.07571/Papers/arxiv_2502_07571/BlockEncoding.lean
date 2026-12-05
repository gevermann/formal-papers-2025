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

public import CslibFrontier.Probability.Concentration
public import Papers.arxiv_2502_07571.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Block Encoding Primitives and Ancilla Measurement Protocol

This module formalizes the ancilla measurement protocol of Section 2 (`main.tex:153-166`,
Eq. `7`) and the block-encoding corollaries and algebraic lemmas of Appendix A (`main.tex:606-666`)
from arXiv:2502.07571 ("Estimation of Nonlinear Physical Quantities By Measuring Ancillas" by
Nhat A. Nghiem and Tzu-Chieh Wei):

- Corollaries of Definition 1 (`def: blockencode`, `main.tex:625-632`): self block encoding of
  unitaries, ancilla padding, Pauli-Z identity block encoding, and the orthogonal garbage
  decomposition `U |0⟩|φ⟩ = |0⟩ A|φ⟩ + |Garbage⟩` (`eqn: action`).
- Section 2 ancilla measurement identity `p(|0⟩) = Tr(A σ Aᴴ)` (and `Tr(A² σ)` for Hermitian `A`),
  sharp operator-norm perturbation bound `|p̃₀ - p₀| ≤ 2η`, and Hoeffding sample-complexity bound
  for `m` independent measurements.
- Appendix A algebraic lemmas proved unconditionally under standard Lean axioms:
  - `lemma_improveddme` (`lemma: improveddme`, `main.tex:634-637`): exact block encoding of a
    purified density matrix `ρ = Tr_A |Φ⟩⟨Φ|`.
  - `lemma_product` (`lemma: product`, `main.tex:641-644`): product of two block-encoded matrices
    (exact and approximate) and `k`-fold matrix power with `kΔ` error accumulation.
  - `lemma_tensorproduct` (`lemma: tensorproduct`, `main.tex:648-651`): binary and `m`-fold tensor
    products of block-encoded matrices.
  - `lemma_As` (`lemma: As`, `main.tex:653-656`): exact block encoding of `A / s` for an
    `s`-sparse matrix `A` with entrywise bound `‖A i j‖ ≤ 1`.
  - `lemma_sumencoding` (`lemma: sumencoding`, `main.tex:658-661`): linear combination of
    block-encoded operators (LCU) via PREPARE–SELECT–PREPAREᴴ.
  - `lemma_scale` (`lemma: scale`, `main.tex:663-666`): scaling a block encoding to `A / p` for
    `p ≥ 1` using one extra ancilla qubit.

## Main definitions

- `Papers.«arxiv-2502.07571».pauliZMatrix`: single-qubit Pauli-Z gate `diag(1, -1)`.
- `Papers.«arxiv-2502.07571».padAncillaUnitary`: ancilla-padded unitary `I_m ⊗ U`.
- `Papers.«arxiv-2502.07571».purificationBlockEncodingUnitary`: GSLW Lemma 45 block encoding of a
  purified density matrix.
- `Papers.«arxiv-2502.07571».productBlockEncodingUnitary`: GSLW Lemma 53 product block encoding.
- `Papers.«arxiv-2502.07571».powBlockEncodingUnitary`: iterated `k`-fold product block encoding.
- `Papers.«arxiv-2502.07571».tensorBlockEncodingUnitary`: binary tensor-product block encoding.
- `Papers.«arxiv-2502.07571».tensorPiBlockEncodingUnitary`: `m`-fold tensor-product block encoding.
- `Papers.«arxiv-2502.07571».lcuUnitary`: PREPARE–SELECT–PREPAREᴴ block encoding for LCU.
- `Papers.«arxiv-2502.07571».scaleUnitary`: 1-ancilla scaling unitary encoding `A / p`.

## Main results

- `Papers.«arxiv-2502.07571».ancillaZeroProb_eq_re_trace_mul_conjTranspose`
- `Papers.«arxiv-2502.07571».abs_ancillaZeroProb_sub_le`
- `Papers.«arxiv-2502.07571».hoeffding_ancillaZeroProb`
- `Papers.«arxiv-2502.07571».lemma_improveddme`
- `Papers.«arxiv-2502.07571».lemma_product`, `lemma_product_approx`, `lemma_pow_approx`
- `Papers.«arxiv-2502.07571».lemma_tensorproduct`, `lemma_tensorproduct_pi`
- `Papers.«arxiv-2502.07571».lemma_As`
- `Papers.«arxiv-2502.07571».lemma_sumencoding`, `lemma_sumencoding_approx`
- `Papers.«arxiv-2502.07571».lemma_scale`, `lemma_scale_approx`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Finset Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Unitary Extension of Isometries -/

/-- Any matrix `V : Matrix (a × n) n ℂ` with orthonormal columns (`Vᴴ * V = 1`) extends to a
unitary matrix `U ∈ unitaryGroup (a × n) ℂ` whose `(p, (a₀, j))` entries equal `V p j`. -/
theorem exists_unitary_extending_isometry {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) (V : Matrix (a × n) n ℂ) (hV : Vᴴ * V = 1) :
    ∃ U ∈ Matrix.unitaryGroup (a × n) ℂ, ∀ (p : a × n) (j : n), U p (a₀, j) = V p j := by
  let s : Set (a × n) := {q | q.1 = a₀}
  let v : a × n → EuclideanSpace ℂ (a × n) := fun q ↦
    (EuclideanSpace.equiv (a × n) ℂ).symm fun p ↦ V p q.2
  have hv_ortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨b₁, j₁⟩, hb₁⟩ ⟨⟨b₂, j₂⟩, hb₂⟩
    have hb₁' : b₁ = a₀ := hb₁
    have hb₂' : b₂ = a₀ := hb₂
    have hinner : ⟪v (b₁, j₁), v (b₂, j₂)⟫_ℂ = (Vᴴ * V) j₁ j₂ := by
      rw [PiLp.inner_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [v, conjTranspose_apply, mul_comm]
    change ⟪v (b₁, j₁), v (b₂, j₂)⟫_ℂ = if (⟨(b₁, j₁), hb₁⟩ : s) = ⟨(b₂, j₂), hb₂⟩ then 1 else 0
    rw [hinner, hV, Matrix.one_apply]
    by_cases hj : j₁ = j₂
    · subst hj; subst hb₁'; subst hb₂'; simp
    · have hne : (⟨(b₁, j₁), hb₁⟩ : s) ≠ ⟨(b₂, j₂), hb₂⟩ := by
        intro h
        exact hj (congrArg (fun x : s ↦ x.1.2) h)
      simp [hj, hne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (a × n)) = Fintype.card (a × n) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (a × n) (a × n) ℂ := Matrix.of fun p q ↦ (b q).ofLp p
  refine ⟨U, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext q₁ q₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ p : a × n, star U q₁ p * U p q₂ = ⟪b q₁, b q₂⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change star (b q₁).ofLp p * (b q₂).ofLp p = inner ℂ ((b q₁).ofLp p) ((b q₂).ofLp p)
      simp [mul_comm]
    rw [hsum, orthonormal_iff_ite.mp b.orthonormal q₁ q₂]
  · intro p j
    have hmem : (a₀, j) ∈ s := rfl
    change (b (a₀, j)).ofLp p = V p j
    rw [hb (a₀, j) hmem]
    rfl

/-- Any unit vector `v : EuclideanSpace ℂ ι` can be prepared from `|i₀⟩` by a unitary matrix
`P ∈ unitaryGroup ι ℂ`. -/
theorem exists_unitary_prepare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    ∃ P ∈ Matrix.unitaryGroup ι ℂ, ∀ i : ι, P i i₀ = v.ofLp i := by
  let V : Matrix (ι × Unit) Unit ℂ := Matrix.of fun p _ ↦ v.ofLp p.1
  have hV : Vᴴ * V = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    have hsum : ∑ p : ι × Unit, Vᴴ () p * V p () = ⟪v, v⟫_ℂ := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_unique]
      change star (v.ofLp i) * v.ofLp i = inner ℂ (v.ofLp i) (v.ofLp i)
      simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, inner_self_eq_norm_sq_to_K, hv]
    simp
  obtain ⟨U, hU, hUext⟩ := exists_unitary_extending_isometry i₀ V hV
  let e : ι ≃ ι × Unit := (Equiv.prodPUnit ι).symm
  let P : Matrix ι ι ℂ := Matrix.reindex e.symm e.symm U
  refine ⟨P, reindex_mem_unitaryGroup e.symm hU, ?_⟩
  intro i
  have h := hUext (i, ()) ()
  simpa [P, e, V, reindex_apply, submatrix_apply] using h

/-! ### Corollaries of Definition 1 (`def: blockencode`, `main.tex:625-632`) -/

/-- Any unitary matrix `U` is an exact block encoding of itself with trivial ancilla `Unit`
(`main.tex:625`). -/
theorem isExactBlockEncoding_self {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    IsExactBlockEncoding () ((1 : Matrix Unit Unit ℂ) ⊗ₖ U) U := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    have hU' : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, mul_one, hU', one_kronecker_one]
  · rw [blockExtract_kronecker, Matrix.one_apply_eq, one_smul]

/-- The single-qubit Pauli-Z gate `diag(1, -1)` indexed by `Bool` (`false ↦ 1`, `true ↦ -1`). -/
def pauliZMatrix : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then (-1 : ℂ) else 1

/-- `pauliZMatrix` is unitary. -/
theorem pauliZMatrix_mem_unitaryGroup : pauliZMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  cases i <;> cases j <;> simp [pauliZMatrix, star_eq_conjTranspose, Matrix.mul_apply]

/-- `σ_z ⊗ I_n` is an exact block encoding of the identity matrix `I_n` (`main.tex:625`). -/
theorem isExactBlockEncoding_one_pauliZ (n : Type*) [Fintype n] [DecidableEq n] :
    IsExactBlockEncoding false (pauliZMatrix ⊗ₖ (1 : Matrix n n ℂ)) (1 : Matrix n n ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    have hZ : pauliZMatrixᴴ * pauliZMatrix = 1 := by
      simpa only [star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp pauliZMatrix_mem_unitaryGroup
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hZ, mul_one, one_kronecker_one]
  · rw [blockExtract_kronecker]
    simp [pauliZMatrix]

/-- Padding a block encoding `U` on `a × n` with an extra ancilla register `m` via `I_m ⊗ U`,
reindexed to `(m × a) × n` (`main.tex:625`). -/
def padAncillaUnitary (m : Type*) [DecidableEq m] {a n : Type*}
    (U : Matrix (a × n) (a × n) ℂ) : Matrix ((m × a) × n) ((m × a) × n) ℂ :=
  Matrix.reindex (Equiv.prodAssoc m a n).symm (Equiv.prodAssoc m a n).symm
    ((1 : Matrix m m ℂ) ⊗ₖ U)

/-- Padding with extra ancillas preserves exact block encoding (`main.tex:625`). -/
theorem isExactBlockEncoding_padAncilla {m a n : Type*} [Fintype m] [DecidableEq m]
    [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (m₀ : m) {a₀ : a} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsExactBlockEncoding a₀ U A) :
    IsExactBlockEncoding (m₀, a₀) (padAncillaUnitary m U) A := by
  refine ⟨reindex_mem_unitaryGroup (Equiv.prodAssoc m a n).symm
    (kronecker_mem_unitaryGroup (OneMemClass.one_mem _) h.mem_unitaryGroup), ?_⟩
  ext i j
  simp [padAncillaUnitary, blockExtract_apply, reindex_apply, submatrix_apply, ← h.blockExtract_eq]

/-- Padding with extra ancillas preserves approximate block encoding (`main.tex:625`). -/
theorem isApproxBlockEncoding_padAncilla {m a n : Type*} [Fintype m] [DecidableEq m]
    [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (m₀ : m) {a₀ : a} {ε : ℝ} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsApproxBlockEncoding a₀ ε U A) :
    IsApproxBlockEncoding (m₀, a₀) ε (padAncillaUnitary m U) A := by
  refine ⟨reindex_mem_unitaryGroup (Equiv.prodAssoc m a n).symm
    (kronecker_mem_unitaryGroup (OneMemClass.one_mem _) h.mem_unitaryGroup), ?_⟩
  have hblk : blockExtract (m₀, a₀) (padAncillaUnitary m U) = blockExtract a₀ U := by
    ext i j
    simp [padAncillaUnitary, blockExtract_apply, reindex_apply, submatrix_apply]
  rw [hblk]
  exact h.norm_sub_le

/-- Action of a block encoding on `|a₀⟩ ⊗ |φ⟩`: `U(|a₀⟩|φ⟩) = |a₀⟩(A|φ⟩) + |Garbage⟩`, where
`|Garbage⟩` is supported off `a₀` and orthogonal to `|a₀⟩(A|φ⟩)` (Appendix A, Eq. `eqn: action`,
`main.tex:628-632`). -/
theorem blockEncoding_action_eq_add_garbage {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsExactBlockEncoding a₀ U A) (φ : EuclideanSpace ℂ n) :
    let init : EuclideanSpace ℂ (a × n) :=
      (EuclideanSpace.equiv (a × n) ℂ).symm fun p ↦ if p.1 = a₀ then φ.ofLp p.2 else 0
    let sig : EuclideanSpace ℂ (a × n) :=
      (EuclideanSpace.equiv (a × n) ℂ).symm fun p ↦ if p.1 = a₀ then (A *ᵥ φ.ofLp) p.2 else 0
    ∃ garbage : EuclideanSpace ℂ (a × n),
      U.toEuclideanLin init = sig + garbage ∧
      (∀ i : n, garbage.ofLp (a₀, i) = 0) ∧
      ⟪sig, garbage⟫_ℂ = 0 := by
  intro init sig
  let garbage : EuclideanSpace ℂ (a × n) := U.toEuclideanLin init - sig
  have hgarb_zero : ∀ i : n, garbage.ofLp (a₀, i) = 0 := by
    intro i
    change (U.toEuclideanLin init).ofLp (a₀, i) - sig.ofLp (a₀, i) = 0
    have hsig : sig.ofLp (a₀, i) = (A *ᵥ φ.ofLp) i := by simp [sig]
    rw [hsig]
    have heq : (U.toEuclideanLin init).ofLp (a₀, i) = (A *ᵥ φ.ofLp) i := by
      change (U *ᵥ init.ofLp) (a₀, i) = (A *ᵥ φ.ofLp) i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₀]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hblk : U (a₀, i) (a₀, j) = A i j := by
          rw [← h.blockExtract_eq, blockExtract_apply]
        simp [init, hblk]
      · intro b _ hb
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [init, hb]
      · simp
    rw [heq, sub_self]
  refine ⟨garbage, by simp [garbage], hgarb_zero, ?_⟩
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hb : b = a₀
  · subst hb
    simp [hgarb_zero i]
  · simp [sig, hb]

/-! ### Section 2 Ancilla Measurement Identity, Perturbation, and Hoeffding Bound -/

/-- Exact formula for the ancilla `|0⟩` probability in terms of `blockExtract a₀ U`:
`p(|a₀⟩) = Re(Tr(Ã σ Ãᴴ))` where `Ã = blockExtract a₀ U` (`main.tex:157-165`). -/
theorem ancillaZeroProb_eq_re_trace_blockExtract {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] (a₀ : a) (U : Matrix (a × n) (a × n) ℂ) (σ : Matrix n n ℂ) :
    ancillaZeroProb a₀ U σ = (blockExtract a₀ U * σ * (blockExtract a₀ U)ᴴ).trace.re := by
  rw [ancillaZeroProb_eq_densityProb, POVM.densityProb, ancillaPOVM_effect]
  congr 1
  set M := U * (pureState (ket a₀) ⊗ₖ σ) * Uᴴ
  have h1 : ∀ (b : a) (i : n),
      ∑ x : a, ∑ y : n,
        (Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ)) (b, i) (x, y) * M (x, y) (b, i) =
      if b = a₀ then M (a₀, i) (a₀, i) else 0 := by
    intro b i
    by_cases hb : b = a₀
    · subst b
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single i]
        · simp [kroneckerMap_apply, Matrix.single]
        · intro y _ hy
          simp [kroneckerMap_apply, Matrix.single, Ne.symm hy]
        · simp
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [kroneckerMap_apply, Matrix.single, Ne.symm hx]
      · simp
    · simp only [hb, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have hs : Matrix.single a₀ a₀ (1 : ℂ) b x = 0 := by
        simp [Matrix.single, Ne.symm hb]
      rw [kroneckerMap_apply, hs, zero_mul, zero_mul]
  have hlhs : ((Matrix.single a₀ a₀ (1 : ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * M).trace =
      ∑ i : n, M (a₀, i) (a₀, i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₀]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa only [↓reduceIte] using h1 a₀ i
    · intro b _ hb
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simpa only [hb, ↓reduceIte] using h1 b i
    · simp
  rw [hlhs, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [M, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  trans ∑ j : n, (∑ k : n, U (a₀, i) (a₀, k) * σ k j) * star (U (a₀, i) (a₀, j))
  · rw [Finset.sum_eq_single a₀]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmid :
          ∑ p : a, ∑ k : n,
            U (a₀, i) (p, k) * (pureState (ket a₀) ⊗ₖ σ) (p, k) (a₀, j) =
          ∑ k : n, U (a₀, i) (a₀, k) * σ k j := by
        rw [Finset.sum_eq_single a₀]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [pureState_apply, ket_apply]
        · intro p _ hp
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [pureState_apply, ket_apply, hp]
        · simp
      rw [hmid]
      simp [conjTranspose_apply]
    · intro x _ hx
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hzero :
          (∑ p : a, ∑ k : n, U (a₀, i) (p, k) * (pureState (ket a₀) ⊗ₖ σ) (p, k) (x, j)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        simp [pureState_apply, ket_apply, hx]
      rw [hzero, zero_mul]
    · simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [blockExtract_apply, conjTranspose_apply]

/-- For an exact block encoding `U` of `A`, measuring the ancilla register in state `a₀` yields
`p(|a₀⟩) = Re(Tr(A σ Aᴴ))` (Section 2, Eq. `7`, `main.tex:157-165`). -/
theorem ancillaZeroProb_eq_re_trace_mul_conjTranspose {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsExactBlockEncoding a₀ U A) (σ : Matrix n n ℂ) :
    ancillaZeroProb a₀ U σ = (A * σ * Aᴴ).trace.re := by
  rw [ancillaZeroProb_eq_re_trace_blockExtract, h.blockExtract_eq]

/-- If `A` is Hermitian and `U` is an exact block encoding of `A`, then
`p(|a₀⟩) = Re(Tr(A² σ))` (Section 2, `main.tex:166`). -/
theorem ancillaZeroProb_eq_re_trace_sq_mul {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsExactBlockEncoding a₀ U A) (hA : A.IsHermitian) (σ : Matrix n n ℂ) :
    ancillaZeroProb a₀ U σ = (A * A * σ).trace.re := by
  rw [ancillaZeroProb_eq_re_trace_mul_conjTranspose h σ, hA.eq, Matrix.trace_mul_cycle]

/-- Operator-norm trace bound for a density matrix: `‖Tr(X σ Y)‖ ≤ ‖X‖ * ‖Y‖`. -/
theorem norm_trace_mul_density_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : IsDensityMatrix σ) (X Y : Matrix n n ℂ) :
    ‖(X * σ * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  have hH : σ.IsHermitian := hσ.posSemidef.isHermitian
  let B := Y * X
  have htr : (X * σ * Y).trace = ∑ i : n, (hH.eigenvalues i : ℂ) *
      ⟪hH.eigenvectorBasis i, B.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ := by
    rw [Matrix.trace_mul_cycle]
    change (B * σ).trace = _
    have hdiag : σ = (hH.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
    conv_lhs => rw [hdiag]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    let C := (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * B * (hH.eigenvectorUnitary : Matrix n n ℂ)
    have hmul : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * B *
        ((hH.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) =
        C * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      simp [C, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    -- Show `C i i = ⟪v_i, B v_i⟫`
    rw [PiLp.inner_apply]
    have hv : ∀ k : n, (hH.eigenvectorBasis i).ofLp k =
        (hH.eigenvectorUnitary : Matrix n n ℂ) k i := fun k ↦
      (hH.eigenvectorUnitary_apply k i).symm
    simp only [C, Matrix.mul_apply, conjTranspose_apply]
    trans ∑ k : n, star ((hH.eigenvectorUnitary : Matrix n n ℂ) k i) *
        ∑ l : n, B k l * (hH.eigenvectorUnitary : Matrix n n ℂ) l i
    · simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hlin : (B.toEuclideanLin (hH.eigenvectorBasis i)).ofLp k =
          ∑ l : n, B k l * (hH.eigenvectorUnitary : Matrix n n ℂ) l i := by
        change (B *ᵥ (hH.eigenvectorBasis i).ofLp) k = _
        simp only [Matrix.mulVec, dotProduct, hv]
      rw [hlin, hv k]
      simp [mul_comm]
  rw [htr]
  calc
    ‖∑ i : n, (hH.eigenvalues i : ℂ) *
        ⟪hH.eigenvectorBasis i, B.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ‖
        ≤ ∑ i : n, ‖(hH.eigenvalues i : ℂ) *
            ⟪hH.eigenvectorBasis i, B.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : n, hH.eigenvalues i * ‖B‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (isDensityMatrix_eigenvalues_nonneg hσ i)]
      refine mul_le_mul_of_nonneg_left ?_ (isDensityMatrix_eigenvalues_nonneg hσ i)
      have hunit : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      calc
        ‖⟪hH.eigenvectorBasis i, B.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℂ‖
            ≤ ‖hH.eigenvectorBasis i‖ * ‖B.toEuclideanLin (hH.eigenvectorBasis i)‖ :=
          norm_inner_le_norm _ _
        _ = ‖B.toEuclideanLin (hH.eigenvectorBasis i)‖ := by rw [hunit, one_mul]
        _ ≤ ‖B‖ * ‖hH.eigenvectorBasis i‖ := by
          rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.le_opNorm
            ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B)
            (hH.eigenvectorBasis i)
        _ = ‖B‖ := by rw [hunit, mul_one]
    _ = (∑ i : n, hH.eigenvalues i) * ‖B‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖Y * X‖ := by rw [isDensityMatrix_sum_eigenvalues_eq_one hσ, one_mul]
    _ ≤ ‖Y‖ * ‖X‖ := norm_mul_le Y X
    _ = ‖X‖ * ‖Y‖ := mul_comm _ _

/-- Sharp operator-norm perturbation bound for ancilla measurement probabilities: if `U` is an
`η`-approximated block encoding of `A` with `‖A‖ ≤ 1`, then for any density matrix `σ`,
`|p_0(U, σ) - Re(Tr(A σ Aᴴ))| ≤ 2η`. -/
theorem abs_ancillaZeroProb_sub_le {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] {a₀ : a} {η : ℝ} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsApproxBlockEncoding a₀ η U A) (hA : ‖A‖ ≤ 1) {σ : Matrix n n ℂ}
    (hσ : IsDensityMatrix σ) :
    |ancillaZeroProb a₀ U σ - (A * σ * Aᴴ).trace.re| ≤ 2 * η := by
  rw [ancillaZeroProb_eq_re_trace_blockExtract]
  set Ã := blockExtract a₀ U
  have hÃ_norm : ‖Ã‖ ≤ 1 := norm_blockExtract_le_one a₀ h.mem_unitaryGroup
  have hdiff : Ã * σ * Ãᴴ - A * σ * Aᴴ = (Ã - A) * σ * Ãᴴ + A * σ * (Ã - A)ᴴ := by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]
  have hre : (Ã * σ * Ãᴴ).trace.re - (A * σ * Aᴴ).trace.re =
      ((Ã - A) * σ * Ãᴴ + A * σ * (Ã - A)ᴴ).trace.re := by
    rw [← hdiff, Matrix.trace_sub, Complex.sub_re]
  rw [hre]
  calc
    |((Ã - A) * σ * Ãᴴ + A * σ * (Ã - A)ᴴ).trace.re|
        ≤ ‖((Ã - A) * σ * Ãᴴ + A * σ * (Ã - A)ᴴ).trace‖ := Complex.abs_re_le_norm _
    _ = ‖((Ã - A) * σ * Ãᴴ).trace + (A * σ * (Ã - A)ᴴ).trace‖ := by rw [Matrix.trace_add]
    _ ≤ ‖((Ã - A) * σ * Ãᴴ).trace‖ + ‖(A * σ * (Ã - A)ᴴ).trace‖ := norm_add_le _ _
    _ ≤ ‖Ã - A‖ * ‖Ãᴴ‖ + ‖A‖ * ‖(Ã - A)ᴴ‖ :=
      add_le_add (norm_trace_mul_density_mul_le hσ _ _) (norm_trace_mul_density_mul_le hσ _ _)
    _ = ‖Ã - A‖ * ‖Ã‖ + ‖A‖ * ‖Ã - A‖ := by
      simp only [← star_eq_conjTranspose, norm_star]
    _ ≤ η * 1 + 1 * η := add_le_add
      (mul_le_mul h.norm_sub_le hÃ_norm (norm_nonneg _) (le_trans (norm_nonneg _) h.norm_sub_le))
      (mul_le_mul hA h.norm_sub_le (norm_nonneg _) zero_le_one)
    _ = 2 * η := by ring

/-- Hoeffding sample-complexity bound for estimating `ancillaZeroProb a₀ U σ` from `m` independent
measurements of `ancillaPOVM` (`main.tex:166, 323, 399, 433, 533`): the empirical frequency of
outcome `a₀` deviates from `ancillaZeroProb a₀ U σ` by at least `δ ≥ 0` with probability at most
`2 exp(-2 m δ²)`. -/
theorem hoeffding_ancillaZeroProb {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) {U : Matrix (a × n) (a × n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (a × n) ℂ) {σ : Matrix n n ℂ} (hσ : IsDensityMatrix σ)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 ≤ δ) :
    let hinit : IsDensityMatrix (pureState (ket a₀) ⊗ₖ σ) :=
      ⟨(posSemidef_pureState _).kronecker hσ.posSemidef, by
        rw [Matrix.trace_kronecker, trace_pureState, norm_ket, hσ.trace_eq_one]; simp⟩
    let p : PMF a := (ancillaPOVM a n).measureDensity
      (U * (pureState (ket a₀) ⊗ₖ σ) * Uᴴ) (hinit.conj_unitary hU)
    ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ p).toOuterMeasure
      {ω | δ ≤ |(∑ j : Fin m, if ω j = a₀ then (1 : ℝ) else 0) / (m : ℝ) -
        ancillaZeroProb a₀ U σ|}).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
  intro hinit p
  have hmean : ∑ b : a, (p b).toReal * (if b = a₀ then (1 : ℝ) else 0) =
      ancillaZeroProb a₀ U σ := by
    rw [Finset.sum_eq_single a₀]
    · simp only [↓reduceIte, mul_one, p, POVM.measureDensity_apply]
      rw [← ancillaZeroProb_eq_densityProb]
      exact ENNReal.toReal_ofReal (ancillaZeroProb_nonneg a₀ hU hσ)
    · intro b _ hb
      simp [hb]
    · simp
  have h := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (p := fun _ : Fin m ↦ p)
    (score := fun (_ : Fin m) (b : a) ↦ if b = a₀ then (1 : ℝ) else 0)
    (fun _ b _ ↦ by split_ifs <;> simp) hδ
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hevent :
      {ω : Fin m → a | δ ≤ |(∑ j : Fin m, if ω j = a₀ then (1 : ℝ) else 0) / (m : ℝ) -
        ancillaZeroProb a₀ U σ|} =
      {ω : Fin m → a | (m : ℝ) * δ ≤
        |(∑ j : Fin m, if ω j = a₀ then (1 : ℝ) else 0) -
          (m : ℝ) * ancillaZeroProb a₀ U σ|} := by
    ext ω
    have halg : (∑ j : Fin m, if ω j = a₀ then (1 : ℝ) else 0) -
        (m : ℝ) * ancillaZeroProb a₀ U σ =
        (m : ℝ) * ((∑ j : Fin m, if ω j = a₀ then (1 : ℝ) else 0) / (m : ℝ) -
          ancillaZeroProb a₀ U σ) := by
      field_simp
    simp only [Set.mem_ofPred_eq, halg, abs_mul, abs_of_pos hmR]
    exact (mul_le_mul_iff_right₀ hmR).symm
  rw [hevent]
  exact h

/-! ### Appendix A, Lemma `lemma: improveddme` (Purified Density Matrix Block Encoding) -/

/-- The GSLW Lemma 45 unitary `(Uᴴ ⊗ I_B)(I_A ⊗ SWAP_{B,B'})(U ⊗ I_B)` on `(A × B) × B`
(`main.tex:634-637`). -/
def purificationBlockEncodingUnitary {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (U : Matrix (A × B) (A × B) ℂ) :
    Matrix ((A × B) × B) ((A × B) × B) ℂ :=
  let swapB : Matrix ((A × B) × B) ((A × B) × B) ℂ :=
    Matrix.of fun p q ↦ if p.1.1 = q.1.1 ∧ p.1.2 = q.2 ∧ p.2 = q.1.2 then 1 else 0
  (Uᴴ ⊗ₖ (1 : Matrix B B ℂ)) * swapB * (U ⊗ₖ (1 : Matrix B B ℂ))

/-- Appendix A, Lemma `lemma: improveddme` (`main.tex:634-637`, GSLW19 Lemma 45): given a unitary
`U` on `A × B` preparing a purification `|Φ⟩ = U(|a₀⟩ ⊗ |b₀⟩)` of `ρ = Tr_A |Φ⟩⟨Φ|`,
`purificationBlockEncodingUnitary U` is an exact unitary block encoding of `ρ`. -/
theorem lemma_improveddme {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (a₀ : A) (b₀ : B) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    let Φ : EuclideanSpace ℂ (A × B) := U.toEuclideanLin (ket (a₀, b₀))
    IsExactBlockEncoding (a₀, b₀) (purificationBlockEncodingUnitary U)
      (Cslib.Quantum.partialTraceLeft (pureState Φ)) := by
  intro Φ
  let swapB : Matrix ((A × B) × B) ((A × B) × B) ℂ :=
    Matrix.of fun p q ↦ if p.1.1 = q.1.1 ∧ p.1.2 = q.2 ∧ p.2 = q.1.2 then 1 else 0
  have hswap_herm : swapBᴴ = swapB := by
    ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
    simp only [swapB, conjTranspose_apply, of_apply]
    by_cases h : a₂ = a₁ ∧ b₂ = c₁ ∧ c₂ = b₁
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    · have h' : ¬(a₁ = a₂ ∧ b₁ = c₂ ∧ c₁ = b₂) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h1.symm, h3.symm, h2.symm⟩
      simp [h, h']
  have hswap_sq : swapB * swapB = 1 := by
    ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single c₁]
      · rw [Finset.sum_eq_single b₁]
        · simp only [swapB, of_apply, Matrix.one_apply, Prod.mk.injEq]
          by_cases h : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂
          · obtain ⟨rfl, rfl, rfl⟩ := h; simp
          · have h1 : ¬(a₁ = a₂ ∧ c₁ = c₂ ∧ b₁ = b₂) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h1, h3, h2⟩
            have h2 : ¬((a₁ = a₂ ∧ b₁ = b₂) ∧ c₁ = c₂) := fun ⟨⟨h1, h2⟩, h3⟩ ↦ h ⟨h1, h2, h3⟩
            simp [h1, h2]
        · intro k _ hk; simp [swapB, Ne.symm hk]
        · simp
      · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [swapB, Ne.symm hj]
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      simp [swapB, Ne.symm hx]
    · simp
  have hswap_unit : swapB ∈ Matrix.unitaryGroup ((A × B) × B) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, hswap_herm, hswap_sq]
  have hU_kron : U ⊗ₖ (1 : Matrix B B ℂ) ∈ Matrix.unitaryGroup ((A × B) × B) ℂ :=
    kronecker_mem_unitaryGroup hU (OneMemClass.one_mem _)
  have hUstar_kron : Uᴴ ⊗ₖ (1 : Matrix B B ℂ) ∈ Matrix.unitaryGroup ((A × B) × B) ℂ :=
    kronecker_mem_unitaryGroup (conjTranspose_mem_unitaryGroup hU) (OneMemClass.one_mem _)
  refine ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ hUstar_kron hswap_unit) hU_kron, ?_⟩
  ext b₁ b₂
  rw [blockExtract_apply, Cslib.Quantum.partialTraceLeft_apply]
  have hΦ : ∀ (x : A) (y : B), Φ.ofLp (x, y) = U (x, y) (a₀, b₀) := by
    intro x y
    change (U *ᵥ (ket (a₀, b₀)).ofLp) (x, y) = U (x, y) (a₀, b₀)
    simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [pureState_apply, hΦ]
  change ((Uᴴ ⊗ₖ (1 : Matrix B B ℂ)) * swapB * (U ⊗ₖ (1 : Matrix B B ℂ)))
    ((a₀, b₀), b₁) ((a₀, b₀), b₂) = ∑ x : A, U (x, b₁) (a₀, b₀) * star (U (x, b₂) (a₀, b₀))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ (x : A) (y : B) (z : B),
      (∑ p : A, ∑ q : B, ∑ r : B,
        (Uᴴ ⊗ₖ (1 : Matrix B B ℂ)) ((a₀, b₀), b₁) ((p, q), r) * swapB ((p, q), r) ((x, y), z)) *
        (U ⊗ₖ (1 : Matrix B B ℂ)) ((x, y), z) ((a₀, b₀), b₂) =
      if y = b₁ ∧ z = b₂ then star (U (x, b₂) (a₀, b₀)) * U (x, b₁) (a₀, b₀) else 0 := by
    intro x y z
    by_cases hz : z = b₂
    · subst z
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single b₂]
        · rw [Finset.sum_eq_single y]
          · by_cases hy : y = b₁
            · subst y
              simp [swapB, conjTranspose_apply]
            · simp [swapB, Ne.symm hy, hy]
          · intro r _ hr; simp [swapB, hr]
          · simp
        · intro q _ hq
          refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [swapB, hq]
        · simp
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_; simp [swapB, hp]
      · simp
    · simp [Matrix.one_apply, hz]
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single b₁]
  · rw [Finset.sum_eq_single b₂]
    · simp [mul_comm]
    · intro z _ hz; simp [hz]
    · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun z _ ↦ ?_; simp [hy]
  · simp

/-! ### Appendix A, Lemma `lemma: product` (Product & Powers of Block Encodings) -/

/-- Lift a unitary `U₁` on `a × n` to act on `(a × b) × n` as the identity on register `b`. -/
def liftLeftAncilla {a b n : Type*} [DecidableEq b]
    (U₁ : Matrix (a × n) (a × n) ℂ) : Matrix ((a × b) × n) ((a × b) × n) ℂ :=
  Matrix.of fun p q ↦ if p.1.2 = q.1.2 then U₁ (p.1.1, p.2) (q.1.1, q.2) else 0

/-- Lift a unitary `U₂` on `b × n` to act on `(a × b) × n` as the identity on register `a`. -/
def liftRightAncilla {a b n : Type*} [DecidableEq a]
    (U₂ : Matrix (b × n) (b × n) ℂ) : Matrix ((a × b) × n) ((a × b) × n) ℂ :=
  Matrix.of fun p q ↦ if p.1.1 = q.1.1 then U₂ (p.1.2, p.2) (q.1.2, q.2) else 0

/-- Product block encoding unitary on `(a × b) × n` encoding `A₁ * A₂` using `a × b` ancillas
(Appendix A, Lemma `lemma: product`, `main.tex:641-644`). -/
def productBlockEncodingUnitary {a b n : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype n]
    (U₁ : Matrix (a × n) (a × n) ℂ) (U₂ : Matrix (b × n) (b × n) ℂ) :
    Matrix ((a × b) × n) ((a × b) × n) ℂ :=
  liftLeftAncilla U₁ * liftRightAncilla U₂

private theorem liftLeftAncilla_mem_unitaryGroup {a b n : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
    {U₁ : Matrix (a × n) (a × n) ℂ} (hU₁ : U₁ ∈ Matrix.unitaryGroup (a × n) ℂ) :
    liftLeftAncilla (b := b) U₁ ∈ Matrix.unitaryGroup ((a × b) × n) ℂ := by
  have hU₁' : U₁ᴴ * U₁ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₁
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨a₁, b₁⟩, i₁⟩ ⟨⟨a₂, b₂⟩, i₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases hb : b₁ = b₂
  · subst hb
    trans ∑ x : a, ∑ k : n, U₁ᴴ (a₁, i₁) (x, k) * U₁ (x, k) (a₂, i₂)
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single b₁]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        change star (liftLeftAncilla U₁ ((x, b₁), k) ((a₁, b₁), i₁)) *
            liftLeftAncilla U₁ ((x, b₁), k) ((a₂, b₁), i₂) =
          U₁ᴴ (a₁, i₁) (x, k) * U₁ (x, k) (a₂, i₂)
        simp [liftLeftAncilla, conjTranspose_apply]
      · intro y _ hy
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        change star (liftLeftAncilla U₁ ((x, y), k) ((a₁, b₁), i₁)) *
            liftLeftAncilla U₁ ((x, y), k) ((a₂, b₁), i₂) = 0
        simp [liftLeftAncilla, hy]
      · simp
    · have h := congrFun (congrFun hU₁' (a₁, i₁)) (a₂, i₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      rw [h]
      simp [Matrix.one_apply]
  · rw [Matrix.one_apply]
    have hne : ((a₁, b₁), i₁) ≠ ((a₂, b₂), i₂) := fun h ↦ hb (congrArg (fun p ↦ p.1.2) h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    change star (liftLeftAncilla U₁ ((x, y), k) ((a₁, b₁), i₁)) *
        liftLeftAncilla U₁ ((x, y), k) ((a₂, b₂), i₂) = 0
    by_cases hy : y = b₁
    · subst hy
      simp [liftLeftAncilla, hb]
    · simp [liftLeftAncilla, hy]

private theorem liftRightAncilla_mem_unitaryGroup {a b n : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
    {U₂ : Matrix (b × n) (b × n) ℂ} (hU₂ : U₂ ∈ Matrix.unitaryGroup (b × n) ℂ) :
    liftRightAncilla (a := a) U₂ ∈ Matrix.unitaryGroup ((a × b) × n) ℂ := by
  have hU₂' : U₂ᴴ * U₂ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₂
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨a₁, b₁⟩, i₁⟩ ⟨⟨a₂, b₂⟩, i₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁]
    · have h := congrFun (congrFun hU₂' (b₁, i₁)) (b₂, i₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
      trans ∑ y : b, ∑ k : n, U₂ᴴ (b₁, i₁) (y, k) * U₂ (y, k) (b₂, i₂)
      · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        change star (liftRightAncilla U₂ ((a₁, y), k) ((a₁, b₁), i₁)) *
            liftRightAncilla U₂ ((a₁, y), k) ((a₁, b₂), i₂) =
          U₂ᴴ (b₁, i₁) (y, k) * U₂ (y, k) (b₂, i₂)
        simp [liftRightAncilla, conjTranspose_apply]
      · rw [h]
        simp [Matrix.one_apply]
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      change star (liftRightAncilla U₂ ((x, y), k) ((a₁, b₁), i₁)) *
          liftRightAncilla U₂ ((x, y), k) ((a₁, b₂), i₂) = 0
      simp [liftRightAncilla, hx]
    · simp
  · rw [Matrix.one_apply]
    have hne : ((a₁, b₁), i₁) ≠ ((a₂, b₂), i₂) := fun h ↦ ha (congrArg (fun p ↦ p.1.1) h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    change star (liftRightAncilla U₂ ((x, y), k) ((a₁, b₁), i₁)) *
        liftRightAncilla U₂ ((x, y), k) ((a₂, b₂), i₂) = 0
    by_cases hx : x = a₁
    · subst hx
      simp [liftRightAncilla, ha]
    · simp [liftRightAncilla, hx]

/-- The extracted top-left block of `productBlockEncodingUnitary U₁ U₂` is the matrix product
of the extracted blocks of `U₁` and `U₂`. -/
theorem blockExtract_productBlockEncodingUnitary {a b n : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype n] (a₀ : a) (b₀ : b)
    (U₁ : Matrix (a × n) (a × n) ℂ) (U₂ : Matrix (b × n) (b × n) ℂ) :
    blockExtract (a₀, b₀) (productBlockEncodingUnitary U₁ U₂) =
      blockExtract a₀ U₁ * blockExtract b₀ U₂ := by
  ext i j
  rw [blockExtract_apply, productBlockEncodingUnitary, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Matrix.mul_apply]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single b₀]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [liftLeftAncilla, liftRightAncilla, blockExtract_apply]
    · intro y _ hy
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [liftLeftAncilla, Ne.symm hy]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [liftRightAncilla, hx]
  · simp

/-- Appendix A, Lemma `lemma: product` (`main.tex:641-644`, exact version): given exact unitary
block encodings `U₁` and `U₂` of `A₁` and `A₂` using ancillas `a` and `b`,
`productBlockEncodingUnitary U₁ U₂` is an exact block encoding of `A₁ * A₂` using ancillas
`a × b`. -/
theorem lemma_product {a b n : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype n] [DecidableEq n] {a₀ : a} {b₀ : b}
    {U₁ : Matrix (a × n) (a × n) ℂ} {U₂ : Matrix (b × n) (b × n) ℂ}
    {A₁ A₂ : Matrix n n ℂ}
    (h₁ : IsExactBlockEncoding a₀ U₁ A₁) (h₂ : IsExactBlockEncoding b₀ U₂ A₂) :
    IsExactBlockEncoding (a₀, b₀) (productBlockEncodingUnitary U₁ U₂) (A₁ * A₂) :=
  ⟨Submonoid.mul_mem _ (liftLeftAncilla_mem_unitaryGroup h₁.mem_unitaryGroup)
      (liftRightAncilla_mem_unitaryGroup h₂.mem_unitaryGroup),
    by rw [blockExtract_productBlockEncodingUnitary, h₁.blockExtract_eq, h₂.blockExtract_eq]⟩

/-- Appendix A, Lemma `lemma: product` (approximate version, used in Section 3.2 `main.tex:273,
307, 388`): if `U₁` is an `ε₁`-approx block encoding of `A₁` (`‖A₁‖ ≤ 1`) and `U₂` is an
`ε₂`-approx block encoding of `A₂`, then `productBlockEncodingUnitary U₁ U₂` is an
`(ε₁ + ε₂)`-approx block encoding of `A₁ * A₂`. -/
theorem lemma_product_approx {a b n : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype n] [DecidableEq n] {a₀ : a} {b₀ : b} {ε₁ ε₂ : ℝ}
    {U₁ : Matrix (a × n) (a × n) ℂ} {U₂ : Matrix (b × n) (b × n) ℂ}
    {A₁ A₂ : Matrix n n ℂ}
    (h₁ : IsApproxBlockEncoding a₀ ε₁ U₁ A₁) (h₂ : IsApproxBlockEncoding b₀ ε₂ U₂ A₂)
    (hA₁ : ‖A₁‖ ≤ 1) :
    IsApproxBlockEncoding (a₀, b₀) (ε₁ + ε₂) (productBlockEncodingUnitary U₁ U₂) (A₁ * A₂) := by
  refine ⟨Submonoid.mul_mem _ (liftLeftAncilla_mem_unitaryGroup h₁.mem_unitaryGroup)
    (liftRightAncilla_mem_unitaryGroup h₂.mem_unitaryGroup), ?_⟩
  rw [blockExtract_productBlockEncodingUnitary]
  set B₁ := blockExtract a₀ U₁
  set B₂ := blockExtract b₀ U₂
  have hB₂ : ‖B₂‖ ≤ 1 := norm_blockExtract_le_one b₀ h₂.mem_unitaryGroup
  have hsplit : B₁ * B₂ - A₁ * A₂ = (B₁ - A₁) * B₂ + A₁ * (B₂ - A₂) := by
    simp [Matrix.sub_mul, Matrix.mul_sub]
  rw [hsplit]
  calc
    ‖(B₁ - A₁) * B₂ + A₁ * (B₂ - A₂)‖
        ≤ ‖(B₁ - A₁) * B₂‖ + ‖A₁ * (B₂ - A₂)‖ := norm_add_le _ _
    _ ≤ ‖B₁ - A₁‖ * ‖B₂‖ + ‖A₁‖ * ‖B₂ - A₂‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ε₁ * 1 + 1 * ε₂ :=
      add_le_add
        (mul_le_mul h₁.norm_sub_le hB₂ (norm_nonneg _) (le_trans (norm_nonneg _) h₁.norm_sub_le))
        (mul_le_mul hA₁ h₂.norm_sub_le (norm_nonneg _) zero_le_one)
    _ = ε₁ + ε₂ := by ring

/-- Iterated `k`-fold product block encoding of `A ^ k` using `k` copies of `U` and ancilla type
`Fin k → a` (Section 2 `main.tex:124-133` & Section 3.2 `main.tex:273, 307`). -/
theorem lemma_pow_approx {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {a₀ : a} {Δ : ℝ} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsApproxBlockEncoding a₀ Δ U A) (hA : ‖A‖ ≤ 1) :
    ∀ k : ℕ, ∃ W : Matrix ((Fin k → a) × n) ((Fin k → a) × n) ℂ,
      IsApproxBlockEncoding (fun _ : Fin k ↦ a₀) ((k : ℝ) * Δ) W (A ^ k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Nat.cast_zero, zero_mul, pow_zero]
    exact ⟨OneMemClass.one_mem _, by rw [blockExtract_one, sub_self, norm_zero]⟩
  | succ k ih =>
    obtain ⟨W, hW⟩ := ih
    let e : (a × (Fin k → a)) ≃ (Fin (k + 1) → a) :=
      (Fin.consEquiv (fun _ : Fin (k + 1) ↦ a))
    let e' : ((a × (Fin k → a)) × n) ≃ ((Fin (k + 1) → a) × n) := Equiv.prodCongrLeft fun _ ↦ e
    let Wprod := productBlockEncodingUnitary U W
    let W' := Matrix.reindex e' e' Wprod
    have hprod := lemma_product_approx h hW hA
    have he_apply : e (a₀, fun _ : Fin k ↦ a₀) = fun _ : Fin (k + 1) ↦ a₀ := by
      ext i
      cases i using Fin.cases <;> simp [e]
    refine ⟨W', reindex_mem_unitaryGroup e' hprod.mem_unitaryGroup, ?_⟩
    have hblk : blockExtract (fun _ : Fin (k + 1) ↦ a₀) W' =
        blockExtract (a₀, fun _ : Fin k ↦ a₀) Wprod := by
      ext i j
      have he_symm : e.symm (fun _ : Fin (k + 1) ↦ a₀) = (a₀, fun _ : Fin k ↦ a₀) := by
        rw [Equiv.symm_apply_eq, he_apply]
      simp [W', e', blockExtract_apply, reindex_apply, submatrix_apply, he_symm]
    rw [hblk, pow_succ', Nat.cast_succ]
    have hbound : Δ + (k : ℝ) * Δ = ((k : ℝ) + 1) * Δ := by ring
    rw [← hbound]
    exact hprod.norm_sub_le

/-! ### Appendix A, Lemma `lemma: tensorproduct` (Tensor Product of Block Encodings) -/

/-- Binary tensor-product block encoding unitary on `(a₁ × a₂) × (n₁ × n₂)` obtained by
conjugating `U₁ ⊗ₖ U₂` with the register-swap equivalence
`(a₁ × n₁) × (a₂ × n₂) ≃ (a₁ × a₂) × (n₁ × n₂)` (`main.tex:648-651`). -/
def tensorBlockEncodingUnitary {a₁ a₂ n₁ n₂ : Type*}
    (U₁ : Matrix (a₁ × n₁) (a₁ × n₁) ℂ) (U₂ : Matrix (a₂ × n₂) (a₂ × n₂) ℂ) :
    Matrix ((a₁ × a₂) × (n₁ × n₂)) ((a₁ × a₂) × (n₁ × n₂)) ℂ :=
  Matrix.reindex (Equiv.prodProdProdComm a₁ n₁ a₂ n₂) (Equiv.prodProdProdComm a₁ n₁ a₂ n₂)
    (U₁ ⊗ₖ U₂)

/-- Appendix A, Lemma `lemma: tensorproduct` (binary version, `main.tex:648-651`): given exact
block encodings `U₁`, `U₂` of `M₁`, `M₂`, `tensorBlockEncodingUnitary U₁ U₂` is an exact block
encoding of `M₁ ⊗ₖ M₂`. -/
theorem lemma_tensorproduct {a₁ a₂ n₁ n₂ : Type*} [Fintype a₁] [DecidableEq a₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {a₁₀ : a₁} {a₂₀ : a₂} {U₁ : Matrix (a₁ × n₁) (a₁ × n₁) ℂ}
    {U₂ : Matrix (a₂ × n₂) (a₂ × n₂) ℂ} {M₁ : Matrix n₁ n₁ ℂ} {M₂ : Matrix n₂ n₂ ℂ}
    (h₁ : IsExactBlockEncoding a₁₀ U₁ M₁) (h₂ : IsExactBlockEncoding a₂₀ U₂ M₂) :
    IsExactBlockEncoding (a₁₀, a₂₀) (tensorBlockEncodingUnitary U₁ U₂) (M₁ ⊗ₖ M₂) := by
  refine ⟨reindex_mem_unitaryGroup (Equiv.prodProdProdComm a₁ n₁ a₂ n₂)
    (kronecker_mem_unitaryGroup h₁.mem_unitaryGroup h₂.mem_unitaryGroup), ?_⟩
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [tensorBlockEncodingUnitary, blockExtract_apply, reindex_apply, submatrix_apply,
    ← h₁.blockExtract_eq, ← h₂.blockExtract_eq]

/-- The `m`-fold tensor product of a family of square matrices `{M_i}_{i : Fin m}`. -/
def piTensorMatrix {m : ℕ} {n : Fin m → Type*} (M : ∀ i : Fin m, Matrix (n i) (n i) ℂ) :
    Matrix (∀ i : Fin m, n i) (∀ i : Fin m, n i) ℂ :=
  Matrix.of fun r s ↦ ∏ i : Fin m, M i (r i) (s i)

/-- The `m`-fold tensor product block encoding unitary on `(∀ i, a i) × (∀ i, n i)` using a single
use of each `U i` (`main.tex:648-651`). -/
def tensorPiBlockEncodingUnitary {m : ℕ} {a n : Fin m → Type*}
    (U : ∀ i : Fin m, Matrix (a i × n i) (a i × n i) ℂ) :
    Matrix ((∀ i : Fin m, a i) × (∀ i : Fin m, n i))
      ((∀ i : Fin m, a i) × (∀ i : Fin m, n i)) ℂ :=
  Matrix.of fun p q ↦ ∏ i : Fin m, U i (p.1 i, p.2 i) (q.1 i, q.2 i)

/-- Appendix A, Lemma `lemma: tensorproduct` (`m`-fold version, `main.tex:648-651`,
Camps–Van Beeumen 2020): given exact unitary block encodings `{U_i}_{i=1}^m` of `{M_i}_{i=1}^m`,
`tensorPiBlockEncodingUnitary U` is an exact block encoding of `⨂_{i=1}^m M_i`. -/
theorem lemma_tensorproduct_pi {m : ℕ} {a n : Fin m → Type*}
    [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (a₀ : ∀ i : Fin m, a i)
    (U : ∀ i : Fin m, Matrix (a i × n i) (a i × n i) ℂ)
    (M : ∀ i : Fin m, Matrix (n i) (n i) ℂ)
    (h : ∀ i : Fin m, IsExactBlockEncoding (a₀ i) (U i) (M i)) :
    IsExactBlockEncoding a₀ (tensorPiBlockEncodingUnitary U) (piTensorMatrix M) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e : ((∀ i : Fin m, a i) × (∀ i : Fin m, n i)) ≃ (∀ i : Fin m, a i × n i) :=
      { toFun := fun p i ↦ (p.1 i, p.2 i)
        invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsum :
        ∑ p : (∀ i, a i) × (∀ i, n i),
          star (tensorPiBlockEncodingUnitary U) (r₁, s₁) p *
            tensorPiBlockEncodingUnitary U p (r₂, s₂) =
        ∏ i : Fin m, ∑ x : a i × n i,
          (U i)ᴴ (r₁ i, s₁ i) x * U i x (r₂ i, s₂ i) := by
      rw [Fintype.prod_sum]
      refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      simp only [tensorPiBlockEncodingUnitary, star_eq_conjTranspose, conjTranspose_apply,
        of_apply, star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rfl
    rw [hsum]
    have hfactor : ∀ i : Fin m,
        ∑ x : a i × n i, (U i)ᴴ (r₁ i, s₁ i) x * U i x (r₂ i, s₂ i) =
          if r₁ i = r₂ i ∧ s₁ i = s₂ i then 1 else 0 := by
      intro i
      have hUi : (U i)ᴴ * U i = 1 := by
        simpa only [star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (h i).mem_unitaryGroup
      have hentry := congrFun (congrFun hUi (r₁ i, s₁ i)) (r₂ i, s₂ i)
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      simpa only [Prod.mk.injEq] using hentry
    simp_rw [hfactor]
    by_cases heq : (r₁, s₁) = (r₂, s₂)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · simp only [heq, ↓reduceIte]
      have hex : ∃ i : Fin m, ¬(r₁ i = r₂ i ∧ s₁ i = s₂ i) := by
        by_contra hall
        push Not at hall
        apply heq
        ext i
        · exact (hall i).1
        · exact (hall i).2
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  · ext r s
    simp only [blockExtract_apply, tensorPiBlockEncodingUnitary, piTensorMatrix, of_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← (h i).blockExtract_eq, blockExtract_apply]

/-! ### Appendix A, Lemma `lemma: As` (Block Encoding of an `s`-Sparse Matrix) -/

/-- Appendix A, Lemma `lemma: As` (`main.tex:653-656`, GSLW19 Lemma 48): any `s`-sparse matrix
`A : Matrix n n ℂ` (`s > 0`) with entrywise bound `‖A i j‖ ≤ 1` admits an exact unitary block
encoding of `A / s` using ancilla space `Fin 3 × n`. -/
theorem lemma_As {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {s : ℕ} (hs : 0 < s) (A : Matrix n n ℂ)
    (hA : ∀ i j : n, ‖A i j‖ ≤ 1)
    (hrow : ∀ i : n, (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card ≤ s)
    (hcol : ∀ j : n, (Finset.univ.filter fun i : n ↦ A i j ≠ 0).card ≤ s) :
    let a₀ : Fin 3 × n := (0, Classical.arbitrary n)
    ∃ U : Matrix ((Fin 3 × n) × n) ((Fin 3 × n) × n) ℂ,
      IsExactBlockEncoding a₀ U (((s : ℂ)⁻¹) • A) := by
  intro a₀
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let invSqrtS : ℝ := (Real.sqrt s)⁻¹
  let VL : Matrix ((Fin 3 × n) × n) n ℂ := Matrix.of fun ⟨⟨ch, r⟩, c⟩ i ↦
    if ch = 0 then
      if r = i ∧ A i c ≠ 0 then (invSqrtS : ℂ) else 0
    else if ch = 1 then
      if r = i ∧ c = i then
        (Real.sqrt (1 - ((Finset.univ.filter fun k : n ↦ A i k ≠ 0).card : ℝ) / s) : ℂ)
      else 0
    else 0
  let VR : Matrix ((Fin 3 × n) × n) n ℂ := Matrix.of fun ⟨⟨ch, r⟩, c⟩ j ↦
    if ch = 0 then
      if c = j ∧ A r j ≠ 0 then (invSqrtS : ℂ) * A r j else 0
    else if ch = 2 then
      if r = j ∧ c = j then
        (Real.sqrt (1 - (∑ r' : n, ‖A r' j‖ ^ 2) / s) : ℂ)
      else 0
    else 0
  have hinv_sq : invSqrtS * invSqrtS = (s : ℝ)⁻¹ := by
    simp [invSqrtS, ← mul_inv, Real.mul_self_sqrt hsR.le]
  have hVL : VLᴴ * VL = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte, Fin.sum_univ_three]
      have h0 : ∑ r : n, ∑ c : n, VLᴴ i₁ ((0, r), c) * VL ((0, r), c) i₁ =
          (((Finset.univ.filter fun k : n ↦ A i₁ k ≠ 0).card : ℝ) / s : ℂ) := by
        rw [Finset.sum_eq_single i₁]
        · have hterm : ∀ c : n,
              VLᴴ i₁ ((0, i₁), c) * VL ((0, i₁), c) i₁ =
                if A i₁ c ≠ 0 then ((s : ℝ)⁻¹ : ℂ) else 0 := by
            intro c
            by_cases hc : A i₁ c ≠ 0
            · have hVL_entry : VL ((0, i₁), c) i₁ = (invSqrtS : ℂ) := by
                simp only [VL, of_apply, ↓reduceIte, true_and]
                exact ite_eq_left_iff.mpr (fun h ↦ absurd hc h)
              rw [conjTranspose_apply, hVL_entry, Complex.star_def, Complex.conj_ofReal,
                ← Complex.ofReal_mul, hinv_sq]
              simp [hc]
            · simp [VL, conjTranspose_apply, hc]
          simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, div_eq_mul_inv]
          push_cast
          rfl
        · intro r _ hr
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          simp [VL, conjTranspose_apply, hr]
        · simp
      have h1 : ∑ r : n, ∑ c : n, VLᴴ i₁ ((1, r), c) * VL ((1, r), c) i₁ =
          ((1 - ((Finset.univ.filter fun k : n ↦ A i₁ k ≠ 0).card : ℝ) / s : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single i₁]
          · have hnonneg : 0 ≤ 1 - ((Finset.univ.filter fun k : n ↦ A i₁ k ≠ 0).card : ℝ) / s := by
              rw [sub_nonneg, div_le_one hsR]
              exact_mod_cast hrow i₁
            simp only [VL, conjTranspose_apply, of_apply, Fin.reduceEq, ↓reduceIte, and_self,
              Complex.star_def, Complex.conj_ofReal]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
          · intro c _ hc; simp [VL, conjTranspose_apply, hc]
          · simp
        · intro r _ hr
          refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [VL, conjTranspose_apply, hr]
        · simp
      have h2 : ∑ r : n, ∑ c : n, VLᴴ i₁ ((2, r), c) * VL ((2, r), c) i₁ = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        simp [VL, conjTranspose_apply]
      rw [h0, h1, h2, add_zero]
      push_cast
      ring
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun ch _ ↦ Finset.sum_eq_zero fun r _ ↦
        Finset.sum_eq_zero fun c _ ↦ ?_
      fin_cases ch
      · by_cases hr : r = i₁
        · subst hr; simp [VL, conjTranspose_apply, hi]
        · simp [VL, conjTranspose_apply, hr]
      · by_cases hr : r = i₁
        · subst hr; simp [VL, conjTranspose_apply, hi]
        · simp [VL, conjTranspose_apply, hr]
      · simp [VL, conjTranspose_apply]
  have hVR : VRᴴ * VR = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte, Fin.sum_univ_three]
      have h0 : ∑ r : n, ∑ c : n, VRᴴ j₁ ((0, r), c) * VR ((0, r), c) j₁ =
          (((∑ r' : n, ‖A r' j₁‖ ^ 2) / s : ℝ) : ℂ) := by
        have hcolsum : ∀ r : n,
            ∑ c : n, VRᴴ j₁ ((0, r), c) * VR ((0, r), c) j₁ =
              ((‖A r j₁‖ ^ 2 * (s : ℝ)⁻¹ : ℝ) : ℂ) := by
          intro r
          rw [Finset.sum_eq_single j₁]
          · by_cases hAr : A r j₁ ≠ 0
            · have hVR_entry : VR ((0, r), j₁) j₁ = (invSqrtS : ℂ) * A r j₁ := by
                simp only [VR, of_apply, ↓reduceIte, true_and]
                exact ite_eq_left_iff.mpr (fun h ↦ absurd hAr h)
              rw [conjTranspose_apply, hVR_entry, star_mul', Complex.star_def, Complex.conj_ofReal]
              have hmul : ((invSqrtS : ℂ) * starRingEnd ℂ (A r j₁)) * ((invSqrtS : ℂ) * A r j₁) =
                  ((invSqrtS * invSqrtS : ℝ) : ℂ) * (A r j₁ * starRingEnd ℂ (A r j₁)) := by
                push_cast; ring
              rw [hmul, hinv_sq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              push_cast; ring
            · push Not at hAr
              simp [VR, conjTranspose_apply, hAr]
          · intro c _ hc; simp [VR, conjTranspose_apply, hc]
          · simp
        simp_rw [hcolsum]
        rw [← Complex.ofReal_sum, ← Finset.sum_mul, div_eq_mul_inv]
      have h1 : ∑ r : n, ∑ c : n, VRᴴ j₁ ((1, r), c) * VR ((1, r), c) j₁ = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        simp [VR, conjTranspose_apply]
      have h2 : ∑ r : n, ∑ c : n, VRᴴ j₁ ((2, r), c) * VR ((2, r), c) j₁ =
          ((1 - (∑ r' : n, ‖A r' j₁‖ ^ 2) / s : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single j₁]
          · have hsum_le : ∑ r' : n, ‖A r' j₁‖ ^ 2 ≤ (s : ℝ) := by
              calc
                ∑ r' : n, ‖A r' j₁‖ ^ 2
                    = ∑ r' ∈ Finset.univ.filter (fun r' : n ↦ A r' j₁ ≠ 0), ‖A r' j₁‖ ^ 2 := by
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) fun r' _ hr' ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr'
                  simp [hr']
                _ ≤ ∑ _r' ∈ Finset.univ.filter (fun r' : n ↦ A r' j₁ ≠ 0), (1 : ℝ) := by
                  refine Finset.sum_le_sum fun r' _ ↦ ?_
                  have := hA r' j₁
                  nlinarith [norm_nonneg (A r' j₁)]
                _ = ((Finset.univ.filter fun r' : n ↦ A r' j₁ ≠ 0).card : ℝ) := by simp
                _ ≤ (s : ℝ) := by exact_mod_cast hcol j₁
            have hnonneg : 0 ≤ 1 - (∑ r' : n, ‖A r' j₁‖ ^ 2) / s := by
              rw [sub_nonneg, div_le_one hsR]
              exact hsum_le
            simp only [VR, conjTranspose_apply, of_apply, Fin.reduceEq, ↓reduceIte, and_self,
              Complex.star_def, Complex.conj_ofReal]
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnonneg]
          · intro c _ hc; simp [VR, conjTranspose_apply, hc]
          · simp
        · intro r _ hr
          refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [VR, conjTranspose_apply, hr]
        · simp
      rw [h0, h1, h2, add_zero]
      push_cast
      ring
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun ch _ ↦ Finset.sum_eq_zero fun r _ ↦
        Finset.sum_eq_zero fun c _ ↦ ?_
      fin_cases ch
      · by_cases hc : c = j₁
        · subst hc; simp [VR, conjTranspose_apply, hj]
        · simp [VR, conjTranspose_apply, hc]
      · simp [VR, conjTranspose_apply]
      · by_cases hc : c = j₁
        · subst hc; simp [VR, conjTranspose_apply, hj]
        · simp [VR, conjTranspose_apply, hc]
  obtain ⟨UL, hUL, hUL_ext⟩ := exists_unitary_extending_isometry a₀ VL hVL
  obtain ⟨UR, hUR, hUR_ext⟩ := exists_unitary_extending_isometry a₀ VR hVR
  have hUL_star : ULᴴ ∈ Matrix.unitaryGroup ((Fin 3 × n) × n) ℂ :=
    conjTranspose_mem_unitaryGroup hUL
  refine ⟨ULᴴ * UR, Submonoid.mul_mem _ hUL_star hUR, ?_⟩
  ext i j
  rw [blockExtract_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Matrix.smul_apply, smul_eq_mul]
  have hentry : ∀ (ch : Fin 3) (r c : n),
      ULᴴ (a₀, i) ((ch, r), c) * UR ((ch, r), c) (a₀, j) =
        star (VL ((ch, r), c) i) * VR ((ch, r), c) j := by
    intro ch r c
    rw [conjTranspose_apply, hUL_ext, hUR_ext]
  simp_rw [hentry, Fin.sum_univ_three]
  have h1 : ∑ r : n, ∑ c : n, star (VL ((1, r), c) i) * VR ((1, r), c) j = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    simp [VR]
  have h2 : ∑ r : n, ∑ c : n, star (VL ((2, r), c) i) * VR ((2, r), c) j = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    simp [VL]
  rw [h1, h2, add_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases hAij : A i j ≠ 0
      · have hVL_entry : VL ((0, i), j) i = (invSqrtS : ℂ) := by
          simp only [VL, of_apply, ↓reduceIte, true_and]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd hAij h)
        have hVR_entry : VR ((0, i), j) j = (invSqrtS : ℂ) * A i j := by
          simp only [VR, of_apply, ↓reduceIte, true_and]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd hAij h)
        rw [hVL_entry, hVR_entry, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, hinv_sq]
        simp
      · push Not at hAij
        simp [VL, VR, hAij]
    · intro c _ hc; simp [VR, hc]
    · simp
  · intro r _ hr
    refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [VL, hr]
  · simp

/-! ### Appendix A, Lemma `lemma: sumencoding` (Linear Combination of Block Encodings / LCU) -/

/-- The SELECT unitary `∑ i, |i⟩⟨i| ⊗ U_i` on `(ι × a) × n`, controlled by register `ι`. -/
def selectUnitary {ι a n : Type*} [DecidableEq ι]
    (U : ι → Matrix (a × n) (a × n) ℂ) : Matrix ((ι × a) × n) ((ι × a) × n) ℂ :=
  Matrix.of fun p q ↦ if p.1.1 = q.1.1 then U p.1.1 (p.1.2, p.2) (q.1.2, q.2) else 0

/-- The PREPARE–SELECT–PREPAREᴴ unitary on `(ι × a) × n` implementing a linear combination of
block encodings (Appendix A, Lemma `lemma: sumencoding`, `main.tex:658-661`). -/
def lcuUnitary {ι a n : Type*} [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] (P : Matrix ι ι ℂ) (U : ι → Matrix (a × n) (a × n) ℂ) :
    Matrix ((ι × a) × n) ((ι × a) × n) ℂ :=
  let liftP : Matrix ((ι × a) × n) ((ι × a) × n) ℂ :=
    Matrix.reindex (Equiv.prodAssoc ι a n).symm (Equiv.prodAssoc ι a n).symm
      (P ⊗ₖ (1 : Matrix (a × n) (a × n) ℂ))
  liftPᴴ * selectUnitary U * liftP

private theorem selectUnitary_mem_unitaryGroup {ι a n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {U : ι → Matrix (a × n) (a × n) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (a × n) ℂ) :
    selectUnitary U ∈ Matrix.unitaryGroup ((ι × a) × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨i₁, a₁⟩, r₁⟩ ⟨⟨i₂, a₂⟩, r₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [Finset.sum_eq_single i₁]
    · have hUi : (U i₁)ᴴ * U i₁ = 1 := by
        simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU i₁)
      have hentry := congrFun (congrFun hUi (a₁, r₁)) (a₂, r₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hentry
      trans ∑ x : a, ∑ k : n, (U i₁)ᴴ (a₁, r₁) (x, k) * U i₁ (x, k) (a₂, r₂)
      · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        change star (selectUnitary U ((i₁, x), k) ((i₁, a₁), r₁)) *
            selectUnitary U ((i₁, x), k) ((i₁, a₂), r₂) =
          (U i₁)ᴴ (a₁, r₁) (x, k) * U i₁ (x, k) (a₂, r₂)
        simp [selectUnitary, conjTranspose_apply]
      · rw [hentry]
        simp [Matrix.one_apply]
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      change star (selectUnitary U ((x, y), k) ((i₁, a₁), r₁)) *
          selectUnitary U ((x, y), k) ((i₁, a₂), r₂) = 0
      simp [selectUnitary, hx]
    · simp
  · have hne : ((i₁, a₁), r₁) ≠ ((i₂, a₂), r₂) := fun h ↦ hi (congrArg (fun p ↦ p.1.1) h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    change star (selectUnitary U ((x, y), k) ((i₁, a₁), r₁)) *
        selectUnitary U ((x, y), k) ((i₂, a₂), r₂) = 0
    by_cases hx : x = i₁
    · subst hx
      simp [selectUnitary, hi]
    · simp [selectUnitary, hx]

/-- The top-left block extracted from `lcuUnitary P U` at `(i₀, a₀)` equals
`∑ i, (star (P i i₀) * P i i₀) • blockExtract a₀ (U i)`. -/
theorem blockExtract_lcuUnitary {ι a n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (i₀ : ι) (a₀ : a) (P : Matrix ι ι ℂ) (U : ι → Matrix (a × n) (a × n) ℂ) :
    blockExtract (i₀, a₀) (lcuUnitary P U) =
      ∑ i : ι, (star (P i i₀) * P i i₀) • blockExtract a₀ (U i) := by
  ext r s
  rw [blockExtract_apply, lcuUnitary, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, blockExtract_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ (x : ι) (y : a) (k : n),
      (∑ i : ι, ∑ b : a, ∑ l : n,
        (Matrix.reindex (Equiv.prodAssoc ι a n).symm (Equiv.prodAssoc ι a n).symm
          (P ⊗ₖ (1 : Matrix (a × n) (a × n) ℂ)))ᴴ ((i₀, a₀), r) ((i, b), l) *
          selectUnitary U ((i, b), l) ((x, y), k)) *
        (Matrix.reindex (Equiv.prodAssoc ι a n).symm (Equiv.prodAssoc ι a n).symm
          (P ⊗ₖ (1 : Matrix (a × n) (a × n) ℂ))) ((x, y), k) ((i₀, a₀), s) =
      if y = a₀ ∧ k = s then star (P x i₀) * P x i₀ * U x (a₀, r) (a₀, s) else 0 := by
    intro x y k
    by_cases hyk : y = a₀ ∧ k = s
    · obtain ⟨hy, hk⟩ := hyk
      subst y
      subst k
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single r]
          · simp only [conjTranspose_apply, reindex_apply, submatrix_apply, Equiv.symm_symm,
              Equiv.prodAssoc_apply, kroneckerMap_apply, Matrix.one_apply, selectUnitary, of_apply,
              ↓reduceIte, mul_one]
            ring
          · intro l _ hl
            simp [conjTranspose_apply, reindex_apply, submatrix_apply, hl]
          · simp
        · intro b _ hb
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp [conjTranspose_apply, reindex_apply, submatrix_apply, hb]
        · simp
      · intro i _ hi
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        simp [selectUnitary, hi]
      · simp
    · simp only [hyk, ↓reduceIte]
      have hright : (Matrix.reindex (Equiv.prodAssoc ι a n).symm (Equiv.prodAssoc ι a n).symm
          (P ⊗ₖ (1 : Matrix (a × n) (a × n) ℂ))) ((x, y), k) ((i₀, a₀), s) = 0 := by
        simp [reindex_apply, submatrix_apply, hyk]
      rw [hright, mul_zero]
  simp_rw [hterm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · intro y _ hy
    refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [hy]
  · simp

/-- `lcuUnitary P U` is unitary whenever `P` and every `U i` are unitary. -/
theorem lcuUnitary_mem_unitaryGroup {ι a n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {P : Matrix ι ι ℂ} (hP : P ∈ Matrix.unitaryGroup ι ℂ)
    {U : ι → Matrix (a × n) (a × n) ℂ} (hU : ∀ i, U i ∈ Matrix.unitaryGroup (a × n) ℂ) :
    lcuUnitary P U ∈ Matrix.unitaryGroup ((ι × a) × n) ℂ := by
  have hliftP : Matrix.reindex (Equiv.prodAssoc ι a n).symm (Equiv.prodAssoc ι a n).symm
      (P ⊗ₖ (1 : Matrix (a × n) (a × n) ℂ)) ∈ Matrix.unitaryGroup ((ι × a) × n) ℂ :=
    reindex_mem_unitaryGroup (Equiv.prodAssoc ι a n).symm
      (kronecker_mem_unitaryGroup hP (OneMemClass.one_mem _))
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup hliftP)
      (selectUnitary_mem_unitaryGroup hU))
    hliftP

/-- Appendix A, Lemma `lemma: sumencoding` (exact LCU, `main.tex:658-661`): given exact unitary
block encodings `{U_i}` of `{M_i}` and nonnegative weights `γ_i` with `γ = ∑_i γ_i > 0`, there
exists a unitary block encoding of `∑_i (γ_i / γ) M_i` on `(ι × a) × n`. -/
theorem lemma_sumencoding {ι a n : Type*} [Fintype ι] [DecidableEq ι] [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] (i₀ : ι) (a₀ : a)
    (U : ι → Matrix (a × n) (a × n) ℂ) (M : ι → Matrix n n ℂ)
    (h : ∀ i, IsExactBlockEncoding a₀ (U i) (M i))
    (γ : ι → ℝ) (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_pos : 0 < ∑ i, γ i) :
    ∃ P ∈ Matrix.unitaryGroup ι ℂ,
      IsExactBlockEncoding (i₀, a₀) (lcuUnitary P U)
        (∑ i : ι, ((γ i / ∑ j, γ j : ℝ) : ℂ) • M i) := by
  let Γ := ∑ j : ι, γ j
  let v : EuclideanSpace ℂ ι :=
    (EuclideanSpace.equiv ι ℂ).symm fun i ↦ (Real.sqrt (γ i / Γ) : ℂ)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : ι, ‖v.ofLp i‖ ^ 2 = γ i / Γ := by
        intro i
        change ‖(Real.sqrt (γ i / Γ) : ℂ)‖ ^ 2 = γ i / Γ
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (hγ_nonneg i) hγ_pos.le)]
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self hγ_pos.ne'
    nlinarith [norm_nonneg v]
  obtain ⟨P, hP, hPcol⟩ := exists_unitary_prepare i₀ v hv_norm
  refine ⟨P, hP, lcuUnitary_mem_unitaryGroup hP (fun i ↦ (h i).mem_unitaryGroup), ?_⟩
  rw [blockExtract_lcuUnitary]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(h i).blockExtract_eq, hPcol i]
  congr 1
  change star (Real.sqrt (γ i / Γ) : ℂ) * (Real.sqrt (γ i / Γ) : ℂ) = ((γ i / Γ : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (hγ_nonneg i) hγ_pos.le)]

/-- Appendix A, Lemma `lemma: sumencoding` (approximate version): if each `U i` is an
`ε`-approximated block encoding of `M i`, then the LCU unitary is an `ε`-approximated block
encoding of `∑_i (γ_i / γ) M_i`. -/
theorem lemma_sumencoding_approx {ι a n : Type*} [Fintype ι] [DecidableEq ι] [Fintype a]
    [DecidableEq a] [Fintype n] [DecidableEq n] (i₀ : ι) (a₀ : a) {ε : ℝ}
    (U : ι → Matrix (a × n) (a × n) ℂ) (M : ι → Matrix n n ℂ)
    (h : ∀ i, IsApproxBlockEncoding a₀ ε (U i) (M i))
    (γ : ι → ℝ) (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_pos : 0 < ∑ i, γ i) :
    ∃ P ∈ Matrix.unitaryGroup ι ℂ,
      IsApproxBlockEncoding (i₀, a₀) ε (lcuUnitary P U)
        (∑ i : ι, ((γ i / ∑ j, γ j : ℝ) : ℂ) • M i) := by
  let Γ := ∑ j : ι, γ j
  let v : EuclideanSpace ℂ ι :=
    (EuclideanSpace.equiv ι ℂ).symm fun i ↦ (Real.sqrt (γ i / Γ) : ℂ)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : ι, ‖v.ofLp i‖ ^ 2 = γ i / Γ := by
        intro i
        change ‖(Real.sqrt (γ i / Γ) : ℂ)‖ ^ 2 = γ i / Γ
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (hγ_nonneg i) hγ_pos.le)]
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self hγ_pos.ne'
    nlinarith [norm_nonneg v]
  obtain ⟨P, hP, hPcol⟩ := exists_unitary_prepare i₀ v hv_norm
  refine ⟨P, hP, lcuUnitary_mem_unitaryGroup hP (fun i ↦ (h i).mem_unitaryGroup), ?_⟩
  rw [blockExtract_lcuUnitary]
  have hcoeff : ∀ i : ι, star (P i i₀) * P i i₀ = ((γ i / Γ : ℝ) : ℂ) := by
    intro i
    rw [hPcol i]
    change star (Real.sqrt (γ i / Γ) : ℂ) * (Real.sqrt (γ i / Γ) : ℂ) = ((γ i / Γ : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (hγ_nonneg i) hγ_pos.le)]
  simp_rw [hcoeff]
  rw [← Finset.sum_sub_distrib]
  have hsub : ∀ i : ι,
      ((γ i / Γ : ℝ) : ℂ) • blockExtract a₀ (U i) - ((γ i / Γ : ℝ) : ℂ) • M i =
        ((γ i / Γ : ℝ) : ℂ) • (blockExtract a₀ (U i) - M i) := fun i ↦ (smul_sub _ _ _).symm
  change ‖∑ i : ι, (((γ i / Γ : ℝ) : ℂ) • blockExtract a₀ (U i) -
      ((γ i / Γ : ℝ) : ℂ) • M i)‖ ≤ ε
  simp_rw [hsub]
  calc
    ‖∑ i : ι, ((γ i / Γ : ℝ) : ℂ) • (blockExtract a₀ (U i) - M i)‖
        ≤ ∑ i : ι, ‖((γ i / Γ : ℝ) : ℂ) • (blockExtract a₀ (U i) - M i)‖ := norm_sum_le _ _
    _ = ∑ i : ι, (γ i / Γ) * ‖blockExtract a₀ (U i) - M i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (hγ_nonneg i) hγ_pos.le)]
    _ ≤ ∑ i : ι, (γ i / Γ) * ε :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (h i).norm_sub_le (div_nonneg (hγ_nonneg i) hγ_pos.le)
    _ = (∑ i : ι, γ i / Γ) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [← Finset.sum_div, div_self hγ_pos.ne', one_mul]

/-! ### Appendix A, Lemma `lemma: scale` (Scaling a Block Encoding by `1 / p`) -/

/-- The single-qubit rotation `[[1/p, -√(1 - 1/p²)], [√(1 - 1/p²), 1/p]]` for `p ≥ 1`. -/
def scaleRotation (p : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b₁ b₂ ↦
    match b₁, b₂ with
    | false, false => ((p⁻¹ : ℝ) : ℂ)
    | false, true => ((-Real.sqrt (1 - p⁻¹ ^ 2) : ℝ) : ℂ)
    | true, false => ((Real.sqrt (1 - p⁻¹ ^ 2) : ℝ) : ℂ)
    | true, true => ((p⁻¹ : ℝ) : ℂ)

/-- `scaleRotation p` is unitary for `1 ≤ p`. -/
theorem scaleRotation_mem_unitaryGroup {p : ℝ} (hp : 1 ≤ p) :
    scaleRotation p ∈ Matrix.unitaryGroup Bool ℂ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinv_le : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hinv_nonneg : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_pos.le
  have hrad : 0 ≤ 1 - p⁻¹ ^ 2 := by nlinarith
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  cases i <;> cases j
  · simp only [scaleRotation, star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_bool,
      conjTranspose_apply, of_apply, Matrix.one_apply_eq, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Real.mul_self_sqrt hrad]
    norm_cast
    ring
  · simp only [scaleRotation, star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_bool,
      conjTranspose_apply, of_apply, Matrix.one_apply, Bool.false_eq_true, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [scaleRotation, star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_bool,
      conjTranspose_apply, of_apply, Matrix.one_apply, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  · simp only [scaleRotation, star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_bool,
      conjTranspose_apply, of_apply, Matrix.one_apply_eq, Complex.star_def, Complex.conj_ofReal]
    have hneg : (-Real.sqrt (1 - p⁻¹ ^ 2)) * (-Real.sqrt (1 - p⁻¹ ^ 2)) = 1 - p⁻¹ ^ 2 := by
      rw [neg_mul_neg, Real.mul_self_sqrt hrad]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hneg]
    norm_cast
    ring

/-- The 1-ancilla scaling unitary `scaleRotation p ⊗ U`, reindexed to `(Bool × a) × n`
(Appendix A, Lemma `lemma: scale`, `main.tex:663-666`). -/
def scaleUnitary {a n : Type*} (p : ℝ) (U : Matrix (a × n) (a × n) ℂ) :
    Matrix ((Bool × a) × n) ((Bool × a) × n) ℂ :=
  Matrix.reindex (Equiv.prodAssoc Bool a n).symm (Equiv.prodAssoc Bool a n).symm
    (scaleRotation p ⊗ₖ U)

/-- Appendix A, Lemma `lemma: scale` (exact version, `main.tex:663-666`): given an exact block
encoding `U` of `A` and `1 ≤ p`, `scaleUnitary p U` is an exact block encoding of `A / p` using
one extra ancilla qubit. -/
theorem lemma_scale {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {a₀ : a} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsExactBlockEncoding a₀ U A) {p : ℝ} (hp : 1 ≤ p) :
    IsExactBlockEncoding (false, a₀) (scaleUnitary p U) (((p : ℂ)⁻¹) • A) := by
  refine ⟨reindex_mem_unitaryGroup (Equiv.prodAssoc Bool a n).symm
    (kronecker_mem_unitaryGroup (scaleRotation_mem_unitaryGroup hp) h.mem_unitaryGroup), ?_⟩
  ext i j
  simp [scaleUnitary, scaleRotation, blockExtract_apply, reindex_apply, submatrix_apply,
    ← h.blockExtract_eq]

/-- Appendix A, Lemma `lemma: scale` (approximate version): given an `ε`-approximated block
encoding `U` of `A` and `1 ≤ p`, `scaleUnitary p U` is an `(ε / p)`-approximated block encoding
of `A / p` (and hence also `ε`-approximated). -/
theorem lemma_scale_approx {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    {a₀ : a} {ε : ℝ} {U : Matrix (a × n) (a × n) ℂ} {A : Matrix n n ℂ}
    (h : IsApproxBlockEncoding a₀ ε U A) {p : ℝ} (hp : 1 ≤ p) :
    IsApproxBlockEncoding (false, a₀) (ε / p) (scaleUnitary p U) (((p : ℂ)⁻¹) • A) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine ⟨reindex_mem_unitaryGroup (Equiv.prodAssoc Bool a n).symm
    (kronecker_mem_unitaryGroup (scaleRotation_mem_unitaryGroup hp) h.mem_unitaryGroup), ?_⟩
  have hblk : blockExtract (false, a₀) (scaleUnitary p U) =
      ((p : ℂ)⁻¹) • blockExtract a₀ U := by
    ext i j
    simp [scaleUnitary, scaleRotation, blockExtract_apply, reindex_apply, submatrix_apply]
  rw [hblk, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp_pos.le,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h.norm_sub_le hp_pos.le

end Papers.arxiv_2502_07571
