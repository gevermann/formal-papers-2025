module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristan Temme, Pawel Wocjan, "Quantized
   Markov Chain Couplings that Prepare Qsamples", arXiv:2504.02651 (v1),
   https://arxiv.org/abs/2504.02651, DOI: https://doi.org/10.22331/q-2025-12-18-1951. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import Papers.arxiv_2504_02651.MarkovCoupling

/-!
# Block-Encoding Simulation of Sparse TCP-Maps

This module formalizes Subsection 5.1 (Lemma 19 and Equations 54–67) of Kristan Temme and Pawel
Wocjan, *Quantized Markov Chain Couplings that Prepare Qsamples* (`arXiv:2504.02651v1`), in Lean
with standard Lean axioms:

1. **Kraus channels and unitary block-encodings**:
   Kraus channels `Matrix.krausChannel`
   ($\mathcal{N}(\bullet) = \sum_{k=1}^\kappa A_k \bullet A_k^\dagger$),
   completeness relation `IsKrausComplete` ($\sum_k A_k^\dagger A_k = I_d$), quantum-channel and
   trace-preservation theorems `IsKrausComplete.isQuantumChannel` and
   `IsKrausComplete.trace_krausChannel`, block-encoding matrices `blockEncodingMatrix`
   ($U_k = \begin{pmatrix} A_k & C_k \\ B_k & D_k \end{pmatrix}$), and unitary block-encodings
   `IsUnitaryBlockEncoding` (bridged to `QuantumInformation.IsUnitaryBlockEncoding` via
   `isUnitaryBlockEncoding_iff_quantumInformation`).
2. **Block-encoding completeness identities**:
   `IsUnitaryBlockEncoding.conjTranspose_mul_self_add` ($A_k^\dagger A_k + B_k^\dagger B_k = I_d$)
   and `sum_conjTranspose_mul_bottomLeft_of_isKrausComplete`
   ($\sum_{k=1}^\kappa B_k^\dagger B_k = (\kappa - 1) I_d$).
3. **Controlled unitary dilation and partial trace**:
   The controlled unitary dilation `controlledBlockUnitary`, states `uniformControlState`,
   `simInitialState`, `simPhi0`, and `simPhi1`, unit-norm identities
   `dotProduct_simPhi0_self` ($\langle\phi_0|\phi_0\rangle = 1$) and
   `dotProduct_simPhi1_self` ($\langle\phi_1|\phi_1\rangle = 1$), exact post-controlled-unitary
   state decomposition `controlledBlockUnitary_mulVec_simInitialState`, the oblivious amplitude
   amplification Grover iterate `groverIterate` ($G = -W R_\mu W^\dagger R_0$) with exact rotation
   formula `groverIterate_pow_mulVec_simInitialState` and $O(\sqrt{\kappa})$ amplification bound
   `exists_groverIterate_pow_successProb_ge`, and the partial-trace identity
   `partialTraceLeft_vecMulVec_simPhi0` via `Matrix.partialTraceLeft`.

## Main declarations

- `Papers.«arxiv-2504.02651».IsKrausComplete`,
  `Papers.«arxiv-2504.02651».IsKrausComplete.isQuantumChannel`,
  `Papers.«arxiv-2504.02651».IsKrausComplete.trace_krausChannel`,
  `Papers.«arxiv-2504.02651».blockEncodingMatrix`,
  `Papers.«arxiv-2504.02651».IsUnitaryBlockEncoding`,
  `Papers.«arxiv-2504.02651».isUnitaryBlockEncoding_iff_quantumInformation`,
  `Papers.«arxiv-2504.02651».IsUnitaryBlockEncoding.conjTranspose_mul_self_add`,
  `Papers.«arxiv-2504.02651».sum_conjTranspose_mul_bottomLeft_of_isKrausComplete`,
  `Papers.«arxiv-2504.02651».simPhi0`, `Papers.«arxiv-2504.02651».simPhi1`,
  `Papers.«arxiv-2504.02651».dotProduct_simPhi0_self`,
  `Papers.«arxiv-2504.02651».dotProduct_simPhi1_self`,
  `Papers.«arxiv-2504.02651».controlledBlockUnitary`,
  `Papers.«arxiv-2504.02651».controlledBlockUnitary_mulVec_simInitialState`,
  `Papers.«arxiv-2504.02651».groverIterate`,
  `Papers.«arxiv-2504.02651».groverIterate_pow_mulVec_simInitialState`,
  `Papers.«arxiv-2504.02651».exists_groverIterate_pow_successProb_ge`,
  `Papers.«arxiv-2504.02651».partialTraceLeft_vecMulVec_simPhi0`

## Source correspondence

- `quantum_journal_version.tex`:
  - Section 5.1 (Lemma 19, Equations 54–67, lines 1027–1135): block-encoding simulation of
    trace-preserving completely positive maps.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02651

open Matrix Finset ProbabilityTheory
open scoped BigOperators Matrix ComplexOrder

variable {d κ : Type*}

/-! ### 1. Subsection 5.1: Simulation of Sparse TCP-Maps via Block-Encodings -/

/-- A family of Kraus operators $A : \kappa \to \mathrm{Matrix}\,d\,d\,\mathbb{C}$ satisfies the
trace-preservation completeness relation if $\sum_{k \in \kappa} A_k^\dagger A_k = I_d$. -/
def IsKrausComplete [Fintype κ] [Fintype d] [DecidableEq d] (A : κ → Matrix d d ℂ) : Prop :=
  ∑ k : κ, (A k)ᴴ * A k = 1

/-- Definitional unfolding of `IsKrausComplete`. -/
lemma isKrausComplete_def [Fintype κ] [Fintype d] [DecidableEq d] (A : κ → Matrix d d ℂ) :
    IsKrausComplete A = (∑ k : κ, (A k)ᴴ * A k = 1) := rfl

/-- Characterization of `IsKrausComplete`. -/
@[simp, grind =]
lemma isKrausComplete_iff [Fintype κ] [Fintype d] [DecidableEq d] {A : κ → Matrix d d ℂ} :
    IsKrausComplete A ↔ ∑ k : κ, (A k)ᴴ * A k = 1 := Iff.rfl

/-- Every Kraus-complete family defines a quantum channel `Matrix.krausChannel A`
(completely positive and trace-preserving). -/
theorem IsKrausComplete.isQuantumChannel [Fintype κ] [Fintype d] [DecidableEq d]
    {A : κ → Matrix d d ℂ} (hA : IsKrausComplete A) :
    Matrix.IsQuantumChannel (Matrix.krausChannel A) :=
  Matrix.isQuantumChannel_krausChannel hA

/-- Every Kraus-complete channel preserves the matrix trace:
$\mathrm{tr}(\mathcal{N}(\rho)) = \mathrm{tr}(\rho)$. -/
theorem IsKrausComplete.trace_krausChannel [Fintype κ] [Fintype d] [DecidableEq d]
    {A : κ → Matrix d d ℂ} (hA : IsKrausComplete A) (ρ : Matrix d d ℂ) :
    (Matrix.krausChannel A ρ).trace = ρ.trace :=
  hA.isQuantumChannel.isTracePreservingMap ρ

/-- The $2 \times 2$ block matrix
$U = \begin{pmatrix} A & C \\ B & D \end{pmatrix}$ on $d \oplus d$
encoding $A$ in its top-left block. -/
def blockEncodingMatrix (A B C D : Matrix d d ℂ) : Matrix (d ⊕ d) (d ⊕ d) ℂ :=
  Matrix.fromBlocks A C B D

/-- Definitional unfolding of `blockEncodingMatrix`. -/
lemma blockEncodingMatrix_def (A B C D : Matrix d d ℂ) :
    blockEncodingMatrix A B C D = Matrix.fromBlocks A C B D := rfl

/-- Four matrices $A, B, C, D \in \mathrm{Matrix}\,d\,d\,\mathbb{C}$ form a unitary block-encoding
of $A$ if $\begin{pmatrix} A & C \\ B & D \end{pmatrix}$ is unitary on $d \oplus d$. -/
def IsUnitaryBlockEncoding [Fintype d] [DecidableEq d] (A B C D : Matrix d d ℂ) : Prop :=
  blockEncodingMatrix A B C D ∈ Matrix.unitaryGroup (d ⊕ d) ℂ

/-- Definitional unfolding of `IsUnitaryBlockEncoding`. -/
lemma isUnitaryBlockEncoding_def [Fintype d] [DecidableEq d] (A B C D : Matrix d d ℂ) :
    IsUnitaryBlockEncoding A B C D =
      (blockEncodingMatrix A B C D ∈ Matrix.unitaryGroup (d ⊕ d) ℂ) := rfl

/-- Characterization of `IsUnitaryBlockEncoding`. -/
@[simp, grind =]
lemma isUnitaryBlockEncoding_iff [Fintype d] [DecidableEq d] {A B C D : Matrix d d ℂ} :
    IsUnitaryBlockEncoding A B C D ↔
      blockEncodingMatrix A B C D ∈ Matrix.unitaryGroup (d ⊕ d) ℂ := Iff.rfl

/-- Equivalence between `IsUnitaryBlockEncoding A B C D` (on `d ⊕ d`) and the canonical
`QuantumInformation.IsUnitaryBlockEncoding` (on `Bool × d`) via `Equiv.sumArrowEquivProdArrow`
(`Equiv.boolProdEquivSum d`). -/
theorem isUnitaryBlockEncoding_iff_quantumInformation [Fintype d] [DecidableEq d]
    (A B C D : Matrix d d ℂ) :
    IsUnitaryBlockEncoding A B C D ↔
      QuantumInformation.IsUnitaryBlockEncoding
        ((blockEncodingMatrix A B C D).reindex (Equiv.boolProdEquivSum d).symm
          (Equiv.boolProdEquivSum d).symm) false A 1 := by
  rw [isUnitaryBlockEncoding_iff, QuantumInformation.isUnitaryBlockEncoding_iff]
  refine ⟨fun hU ↦ ⟨zero_lt_one, Matrix.submatrix_equiv_mem_unitary.mpr hU, ?_⟩, fun ⟨_, hU, _⟩ ↦
    Matrix.submatrix_equiv_mem_unitary.mp hU⟩
  ext i j
  simp [QuantumInformation.topLeftBlock_apply, blockEncodingMatrix_def]

/-- Top-left block of $U^\dagger U = I$: for any unitary block-encoding
$U = \begin{pmatrix} A & C \\ B & D \end{pmatrix}$, one has $A^\dagger A + B^\dagger B = I_d$. -/
theorem IsUnitaryBlockEncoding.conjTranspose_mul_self_add [Fintype d] [DecidableEq d]
    {A B C D : Matrix d d ℂ} (hU : IsUnitaryBlockEncoding A B C D) :
    Aᴴ * A + Bᴴ * B = 1 := by
  have h1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.star_eq_conjTranspose, blockEncodingMatrix, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h1
  exact h1.1

/-- Summing $A_k^\dagger A_k + B_k^\dagger B_k = I_d$ over $k \in \kappa$ under the Kraus
completeness condition $\sum_{k \in \kappa} A_k^\dagger A_k = I_d$ yields
$\sum_{k \in \kappa} B_k^\dagger B_k = (\kappa - 1) I_d$. -/
theorem sum_conjTranspose_mul_bottomLeft_of_isKrausComplete [Fintype κ] [Fintype d] [DecidableEq d]
    (A B C D : κ → Matrix d d ℂ)
    (hU : ∀ k, IsUnitaryBlockEncoding (A k) (B k) (C k) (D k))
    (hA : IsKrausComplete A) :
    ∑ k : κ, (B k)ᴴ * B k = ((Fintype.card κ : ℂ) - 1) • (1 : Matrix d d ℂ) := by
  have hsum : ∑ k : κ, ((A k)ᴴ * A k + (B k)ᴴ * B k) = ∑ _k : κ, (1 : Matrix d d ℂ) :=
    sum_congr rfl fun k _ ↦ (hU k).conjTranspose_mul_self_add
  rw [sum_add_distrib, hA, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hsum
  rw [sub_smul, one_smul, eq_sub_iff_add_eq']
  exact hsum

/-- The uniform control state $|\mu\rangle = \frac{1}{\sqrt{\kappa}} \sum_{k \in \kappa} |k\rangle$
on the control register $\kappa$. -/
noncomputable def uniformControlState (κ : Type*) [Fintype κ] : κ → ℂ :=
  fun _ ↦ (1 / √(Fintype.card κ : ℝ) : ℂ)

/-- Definitional unfolding of `uniformControlState`. -/
lemma uniformControlState_def (κ : Type*) [Fintype κ] :
    uniformControlState κ = fun _ ↦ (1 / √(Fintype.card κ : ℝ) : ℂ) := rfl

/-- Pointwise evaluation of `uniformControlState`. -/
@[simp, grind =]
lemma uniformControlState_apply [Fintype κ] (k : κ) :
    uniformControlState κ k = (1 / √(Fintype.card κ : ℝ) : ℂ) := rfl

/-- The uniform control state $|\mu\rangle$ has unit norm $\langle\mu|\mu\rangle = 1$ when
$\kappa$ is nonempty. -/
theorem dotProduct_uniformControlState_self [Fintype κ] [Nonempty κ] :
    star (uniformControlState κ) ⬝ᵥ uniformControlState κ = 1 := by
  have hpos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : (√(Fintype.card κ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Fintype.card κ : ℂ) =
      (√(Fintype.card κ : ℝ) : ℂ) * (√(Fintype.card κ : ℝ) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hpos.le).symm
  rw [dotProduct]
  simp only [Pi.star_apply, uniformControlState_apply, one_div, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, sum_const, card_univ, nsmul_eq_mul]
  rw [hsq]
  field_simp [hsqrt]

/-- The post-selected target state
$|\phi_0\rangle = \sum_{k \in \kappa} |k\rangle \otimes A_k |\xi\rangle$ on $\kappa \times d$. -/
def simPhi0 [Fintype d] (A : κ → Matrix d d ℂ) (ξ : d → ℂ) : κ × d → ℂ :=
  fun p ↦ (A p.1 *ᵥ ξ) p.2

/-- Definitional unfolding of `simPhi0`. -/
lemma simPhi0_def [Fintype d] (A : κ → Matrix d d ℂ) (ξ : d → ℂ) :
    simPhi0 A ξ = fun p ↦ (A p.1 *ᵥ ξ) p.2 := rfl

/-- Pointwise evaluation of `simPhi0`. -/
@[simp, grind =]
lemma simPhi0_apply [Fintype d] (A : κ → Matrix d d ℂ) (ξ : d → ℂ) (k : κ) (x : d) :
    simPhi0 A ξ (k, x) = (A k *ᵥ ξ) x := rfl

/-- The normalized junk state
$|\phi_1\rangle = \frac{1}{\sqrt{\kappa - 1}} \sum_{k \in \kappa} |k\rangle \otimes B_k |\xi\rangle$
on $\kappa \times d$. -/
noncomputable def simPhi1 [Fintype κ] [Fintype d] (B : κ → Matrix d d ℂ) (ξ : d → ℂ) :
    κ × d → ℂ :=
  fun p ↦ (1 / √((Fintype.card κ : ℝ) - 1) : ℂ) * (B p.1 *ᵥ ξ) p.2

/-- Definitional unfolding of `simPhi1`. -/
lemma simPhi1_def [Fintype κ] [Fintype d] (B : κ → Matrix d d ℂ) (ξ : d → ℂ) :
    simPhi1 B ξ = fun p ↦ (1 / √((Fintype.card κ : ℝ) - 1) : ℂ) * (B p.1 *ᵥ ξ) p.2 := rfl

/-- Pointwise evaluation of `simPhi1`. -/
@[simp, grind =]
lemma simPhi1_apply [Fintype κ] [Fintype d] (B : κ → Matrix d d ℂ) (ξ : d → ℂ) (k : κ) (x : d) :
    simPhi1 B ξ (k, x) = (1 / √((Fintype.card κ : ℝ) - 1) : ℂ) * (B k *ᵥ ξ) x := rfl

/-- Helper identity expressing $\sum_{(k, x)} \overline{(M_k \xi)_x} (M_k \xi)_x$ as
$\langle \xi | (\sum_k M_k^\dagger M_k) \xi \rangle$. -/
private lemma sum_prod_star_mulVec_mul_mulVec [Fintype κ] [Fintype d]
    (M : κ → Matrix d d ℂ) (ξ : d → ℂ) :
    (∑ p : κ × d, star ((M p.1 *ᵥ ξ) p.2) * (M p.1 *ᵥ ξ) p.2) =
      star ξ ⬝ᵥ ((∑ k : κ, (M k)ᴴ * M k) *ᵥ ξ) := by
  rw [Fintype.sum_prod_type]
  calc
    ∑ k : κ, ∑ x : d, star ((M k *ᵥ ξ) x) * (M k *ᵥ ξ) x
        = ∑ k : κ, star (M k *ᵥ ξ) ⬝ᵥ (M k *ᵥ ξ) := rfl
    _ = ∑ k : κ, star ξ ⬝ᵥ (((M k)ᴴ * M k) *ᵥ ξ) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec,
            Matrix.conjTranspose]
    _ = star ξ ⬝ᵥ ((∑ k : κ, (M k)ᴴ * M k) *ᵥ ξ) := by
          simp_rw [sum_mulVec, dotProduct_sum]

/-- For a Kraus-complete family $A$ and unit vector $|\xi\rangle$, the state $|\phi_0\rangle$
has unit norm $\langle\phi_0|\phi_0\rangle = 1$. -/
theorem dotProduct_simPhi0_self [Fintype κ] [Fintype d] [DecidableEq d]
    {A : κ → Matrix d d ℂ} (hA : IsKrausComplete A) {ξ : d → ℂ} (hξ : star ξ ⬝ᵥ ξ = 1) :
    star (simPhi0 A ξ) ⬝ᵥ simPhi0 A ξ = 1 := by
  change (∑ p : κ × d, star ((A p.1 *ᵥ ξ) p.2) * (A p.1 *ᵥ ξ) p.2) = 1
  rw [sum_prod_star_mulVec_mul_mulVec, hA, one_mulVec, hξ]

/-- For unitary block-encodings $U_k = \begin{pmatrix} A_k & C_k \\ B_k & D_k \end{pmatrix}$
of a Kraus-complete family $A$ with $\kappa > 1$ and unit vector $|\xi\rangle$, the state
$|\phi_1\rangle$ has unit norm $\langle\phi_1|\phi_1\rangle = 1$. -/
theorem dotProduct_simPhi1_self [Fintype κ] [Fintype d] [DecidableEq d]
    {A B C D : κ → Matrix d d ℂ}
    (hU : ∀ k, IsUnitaryBlockEncoding (A k) (B k) (C k) (D k))
    (hA : IsKrausComplete A) (hκ : 1 < Fintype.card κ) {ξ : d → ℂ} (hξ : star ξ ⬝ᵥ ξ = 1) :
    star (simPhi1 B ξ) ⬝ᵥ simPhi1 B ξ = 1 := by
  have hpos : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hκ
    linarith
  have hsqrt : (√((Fintype.card κ : ℝ) - 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  let c : ℂ := ((√((Fintype.card κ : ℝ) - 1) : ℂ))⁻¹
  have hc_eq : (1 / √((Fintype.card κ : ℝ) - 1) : ℂ) = c := one_div _
  have hc : star c * c * ((Fintype.card κ : ℂ) - 1) = 1 := by
    have hstar : star c = c := by
      change (starRingEnd ℂ) ((√((Fintype.card κ : ℝ) - 1) : ℂ)⁻¹) = _
      rw [map_inv₀, Complex.conj_ofReal]
    have hsq : ((Fintype.card κ : ℂ) - 1) =
        (√((Fintype.card κ : ℝ) - 1) : ℂ) * (√((Fintype.card κ : ℝ) - 1) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt hpos.le).symm
    rw [hstar, hsq]
    dsimp [c]
    field_simp [hsqrt]
  calc
    star (simPhi1 B ξ) ⬝ᵥ simPhi1 B ξ
        = ∑ p : κ × d, (star c * c) * (star ((B p.1 *ᵥ ξ) p.2) * (B p.1 *ᵥ ξ) p.2) := by
          rw [dotProduct]; refine sum_congr rfl fun p _ ↦ ?_
          simp only [Pi.star_apply, simPhi1, hc_eq, star_mul']; ring
    _ = (star c * c) * ∑ p : κ × d, star ((B p.1 *ᵥ ξ) p.2) * (B p.1 *ᵥ ξ) p.2 := by
          rw [← mul_sum]
    _ = (star c * c) * (star ξ ⬝ᵥ ((∑ k : κ, (B k)ᴴ * B k) *ᵥ ξ)) := by
          rw [sum_prod_star_mulVec_mul_mulVec]
    _ = (star c * c) * (((Fintype.card κ : ℂ) - 1) * (star ξ ⬝ᵥ ξ)) := by
          rw [sum_conjTranspose_mul_bottomLeft_of_isKrausComplete A B C D hU hA, smul_mulVec,
            one_mulVec, dotProduct_smul, smul_eq_mul]
    _ = 1 := by rw [hξ, mul_one, hc]

/-- Block-diagonal controlled operator $\sum_{k \in \kappa} |k\rangle\langle k| \otimes M_k$ on
$\kappa \times d$. -/
def controlledDiag [DecidableEq κ] (M : κ → Matrix d d ℂ) : Matrix (κ × d) (κ × d) ℂ :=
  Matrix.of fun p' p ↦ if p'.1 = p.1 then M p.1 p'.2 p.2 else 0

/-- Entrywise evaluation of `controlledDiag`. -/
@[simp, grind =]
lemma controlledDiag_apply [DecidableEq κ] (M : κ → Matrix d d ℂ) (k' k : κ) (x' x : d) :
    controlledDiag M (k', x') (k, x) = if k' = k then M k x' x else 0 := rfl

private lemma controlledDiag_conjTranspose [DecidableEq κ] (M : κ → Matrix d d ℂ) :
    (controlledDiag M)ᴴ = controlledDiag (fun k ↦ (M k)ᴴ) := by
  rw [← Matrix.ext_iff]; rintro ⟨k', x'⟩ ⟨k, x⟩
  rw [conjTranspose_apply, controlledDiag_apply, controlledDiag_apply]
  rcases eq_or_ne k' k with rfl | hne
  · simp
  · simp [hne, hne.symm]

private lemma controlledDiag_mul [Fintype κ] [DecidableEq κ] [Fintype d]
    (M N : κ → Matrix d d ℂ) :
    controlledDiag M * controlledDiag N = controlledDiag (fun k ↦ M k * N k) := by
  rw [← Matrix.ext_iff]; rintro ⟨k', x'⟩ ⟨k, x⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, controlledDiag_apply]
  simp only [controlledDiag_apply]
  rw [sum_eq_single k (fun j _ hjk ↦ sum_eq_zero fun y _ ↦ by simp [hjk])
    (fun hk ↦ absurd (mem_univ k) hk)]
  rcases eq_or_ne k' k with rfl | hne
  · simp [Matrix.mul_apply]
  · simp [hne]

private lemma controlledDiag_add [DecidableEq κ] (M N : κ → Matrix d d ℂ) :
    controlledDiag M + controlledDiag N = controlledDiag (fun k ↦ M k + N k) := by
  rw [← Matrix.ext_iff]; rintro ⟨k', x'⟩ ⟨k, x⟩
  rw [Matrix.add_apply, controlledDiag_apply, controlledDiag_apply, controlledDiag_apply]
  rcases eq_or_ne k' k with rfl | hne <;> simp [*]

private lemma controlledDiag_one [DecidableEq κ] [DecidableEq d] :
    controlledDiag (fun _ : κ ↦ (1 : Matrix d d ℂ)) = 1 := by
  rw [← Matrix.ext_iff]; rintro ⟨k', x'⟩ ⟨k, x⟩
  simp only [controlledDiag_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> tauto

/-- The controlled block-encoding unitary
$W = \sum_{k \in \kappa} |k\rangle\langle k| \otimes U_k$ rearranged on
$(\kappa \times d) \oplus (\kappa \times d)$. -/
def controlledBlockUnitary [DecidableEq κ] (A B C D : κ → Matrix d d ℂ) :
    Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ :=
  Matrix.fromBlocks (controlledDiag A) (controlledDiag C) (controlledDiag B) (controlledDiag D)

/-- Definitional unfolding of `controlledBlockUnitary`. -/
lemma controlledBlockUnitary_def [DecidableEq κ] (A B C D : κ → Matrix d d ℂ) :
    controlledBlockUnitary A B C D =
      Matrix.fromBlocks (controlledDiag A) (controlledDiag C)
        (controlledDiag B) (controlledDiag D) := rfl

/-- When each $U_k = \begin{pmatrix} A_k & C_k \\ B_k & D_k \end{pmatrix}$ is a unitary
block-encoding, `controlledBlockUnitary A B C D` is unitary on
$(\kappa \times d) \oplus (\kappa \times d)$. -/
theorem controlledBlockUnitary_mem_unitaryGroup [Fintype κ] [DecidableEq κ] [Fintype d]
    [DecidableEq d] {A B C D : κ → Matrix d d ℂ}
    (hU : ∀ k, IsUnitaryBlockEncoding (A k) (B k) (C k) (D k)) :
    controlledBlockUnitary A B C D ∈ Matrix.unitaryGroup ((κ × d) ⊕ (κ × d)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hL (k : κ) : (blockEncodingMatrix (A k) (B k) (C k) (D k))ᴴ *
      blockEncodingMatrix (A k) (B k) (C k) (D k) =
      Matrix.fromBlocks (1 : Matrix d d ℂ) 0 0 1 := by
    rw [Matrix.fromBlocks_one]
    exact Matrix.mem_unitaryGroup_iff'.mp (hU k)
  simp only [blockEncodingMatrix, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_inj] at hL
  rw [controlledBlockUnitary, fromBlocks_conjTranspose, fromBlocks_multiply,
    ← Matrix.fromBlocks_one, fromBlocks_inj]
  simp only [controlledDiag_conjTranspose, controlledDiag_mul, controlledDiag_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [fun k ↦ (hL k).1]; exact controlledDiag_one
  · simp_rw [fun k ↦ (hL k).2.1]; rw [← Matrix.ext_iff]; rintro ⟨k', x'⟩ ⟨k, x⟩; simp
  · simp_rw [fun k ↦ (hL k).2.2.1]; rw [← Matrix.ext_iff]; rintro ⟨k', x'⟩ ⟨k, x⟩; simp
  · simp_rw [fun k ↦ (hL k).2.2.2]; exact controlledDiag_one

/-- The initial state $|\Psi\rangle = |0\rangle \otimes |\mu\rangle \otimes |\xi\rangle$ on
$(\kappa \times d) \oplus (\kappa \times d)$. -/
noncomputable def simInitialState [Fintype κ] (ξ : d → ℂ) : (κ × d) ⊕ (κ × d) → ℂ :=
  Sum.elim (fun p ↦ uniformControlState κ p.1 * ξ p.2) 0

/-- Definitional unfolding of `simInitialState`. -/
lemma simInitialState_def [Fintype κ] (ξ : d → ℂ) :
    simInitialState ξ = Sum.elim (fun p ↦ uniformControlState κ p.1 * ξ p.2) 0 := rfl

private lemma bottomLeft_eq_zero_of_card_eq_one [Fintype κ] [Fintype d] [DecidableEq d]
    {A B C D : κ → Matrix d d ℂ}
    (hU : ∀ k, IsUnitaryBlockEncoding (A k) (B k) (C k) (D k))
    (hA : IsKrausComplete A) (hκ : Fintype.card κ = 1) (k : κ) : B k = 0 := by
  have hsub : ∀ j : κ, j = k := fun j ↦ Fintype.card_le_one_iff.mp hκ.le j k
  have hAk : (A k)ᴴ * A k = 1 := by
    have hsum : ∑ j : κ, (A j)ᴴ * A j = (A k)ᴴ * A k :=
      sum_eq_single k (fun j _ hj ↦ absurd (hsub j) hj) (fun hk ↦ absurd (mem_univ k) hk)
    simpa [IsKrausComplete, hsum] using hA
  have hBk : (B k)ᴴ * B k = 0 := by
    have hadd := (hU k).conjTranspose_mul_self_add
    rw [hAk] at hadd
    calc
      (B k)ᴴ * B k = (1 + (B k)ᴴ * B k) - 1 := (add_sub_cancel_left 1 _).symm
      _ = 1 - 1 := by rw [hadd]
      _ = 0 := sub_self 1
  ext x y
  have hdiag : ((B k)ᴴ * B k) y y = 0 := by rw [hBk]; rfl
  rw [Matrix.mul_apply] at hdiag
  have hre : ∑ z : d, ((B k z y).re * (B k z y).re + (B k z y).im * (B k z y).im) = 0 := by
    have h0 := congrArg Complex.re hdiag
    simpa [conjTranspose_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, sub_neg_eq_add] using h0
  have hsq := (sum_eq_zero_iff_of_nonneg fun z _ ↦ add_nonneg (mul_self_nonneg _)
    (mul_self_nonneg _)).mp hre x (mem_univ x)
  rw [Matrix.zero_apply]
  exact Complex.ext (by simp only [Complex.zero_re]; nlinarith)
    (by simp only [Complex.zero_im]; nlinarith)

/-- Exact decomposition of $|\Phi\rangle = W |\Psi\rangle$ into
$|0\rangle \otimes \frac{1}{\sqrt{\kappa}} |\phi_0\rangle +
|1\rangle \otimes \sqrt{1 - \frac{1}{\kappa}} |\phi_1\rangle$. -/
theorem controlledBlockUnitary_mulVec_simInitialState [Fintype κ] [DecidableEq κ] [Fintype d]
    [DecidableEq d] [Nonempty κ] (A B C D : κ → Matrix d d ℂ)
    (hU : ∀ k, IsUnitaryBlockEncoding (A k) (B k) (C k) (D k))
    (hA : IsKrausComplete A) (ξ : d → ℂ) :
    controlledBlockUnitary A B C D *ᵥ simInitialState ξ =
      Sum.elim (fun p ↦ (1 / √(Fintype.card κ : ℝ) : ℂ) * simPhi0 A ξ p)
        (fun p ↦ (√(1 - 1 / (Fintype.card κ : ℝ)) : ℂ) * simPhi1 B ξ p) := by
  have hdiag (M : κ → Matrix d d ℂ) (p : κ × d) :
      (controlledDiag M *ᵥ fun q : κ × d ↦ uniformControlState κ q.1 * ξ q.2) p =
        (1 / √(Fintype.card κ : ℝ) : ℂ) * (M p.1 *ᵥ ξ) p.2 := by
    rcases p with ⟨k, x⟩
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [controlledDiag_apply, uniformControlState_apply]
    rw [sum_eq_single k
      (fun j _ hjk ↦ sum_eq_zero fun y _ ↦ by simp [hjk.symm])
      (fun hk ↦ absurd (mem_univ k) hk)]
    simp only [↓reduceIte, mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun y _ ↦ by ring
  have hzero : (fun _ : κ × d ↦ (0 : ℂ)) = 0 := rfl
  rw [controlledBlockUnitary, simInitialState, fromBlocks_mulVec]
  ext (⟨k, x⟩ | ⟨k, x⟩)
  · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hzero,
      mulVec_zero, add_zero, hdiag A (k, x), simPhi0_apply]
  · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hzero,
      mulVec_zero, add_zero, hdiag B (k, x), simPhi1_apply, ← mul_assoc]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := κ))) with hκ | hκ
    · have hpos1 : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hpos2 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
        have : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hκ
        linarith
      have hrad : √(1 - 1 / (Fintype.card κ : ℝ)) * (1 / √((Fintype.card κ : ℝ) - 1)) =
          1 / √(Fintype.card κ : ℝ) := by
        have hsub : 1 - 1 / (Fintype.card κ : ℝ) =
            ((Fintype.card κ : ℝ) - 1) / (Fintype.card κ : ℝ) := by
          rw [sub_div, div_self hpos1.ne']
        rw [hsub, Real.sqrt_div hpos2.le]
        field_simp [(Real.sqrt_pos.mpr hpos2).ne']
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul] using
        congrArg (fun r : ℝ ↦ (r : ℂ) * (B k *ᵥ ξ) x) hrad.symm
    · have hB0 : B k = 0 := bottomLeft_eq_zero_of_card_eq_one hU hA hκ.symm k
      simp [hB0]

/-- Tracing out the control register $\kappa$ from $|\phi_0\rangle\langle\phi_0|$ via
`Matrix.partialTraceLeft` yields the Kraus channel output
$\mathcal{N}(|\xi\rangle\langle\xi|) =
\sum_{k \in \kappa} A_k |\xi\rangle\langle\xi| A_k^\dagger$. -/
theorem partialTraceLeft_vecMulVec_simPhi0 [Fintype κ] [Fintype d]
    (A : κ → Matrix d d ℂ) (ξ : d → ℂ) :
    Matrix.partialTraceLeft (Matrix.vecMulVec (simPhi0 A ξ) (star (simPhi0 A ξ))) =
      Matrix.krausChannel A (Matrix.vecMulVec ξ (star ξ)) := by
  rw [← Matrix.ext_iff]; intro x y
  rw [Matrix.partialTraceLeft_apply, Matrix.krausChannel_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [vecMulVec_apply, Pi.star_apply, simPhi0_apply, Matrix.mul_apply,
    conjTranspose_apply, mulVec, dotProduct, star_sum, star_mul']
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring

/-- The ancilla-zero projector $P_0 = |0\rangle\langle 0| \otimes I_\kappa \otimes I_d$ on
$(\kappa \times d) \oplus (\kappa \times d)$. -/
def ancillaZeroProj [DecidableEq κ] [DecidableEq d] :
    Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ :=
  Matrix.fromBlocks 1 0 0 0

/-- Definitional unfolding of `ancillaZeroProj`. -/
lemma ancillaZeroProj_def [DecidableEq κ] [DecidableEq d] :
    (ancillaZeroProj : Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ) =
      Matrix.fromBlocks 1 0 0 0 := rfl

/-- The initial-subspace projector
$P_\mu = |0\rangle\langle 0| \otimes |\mu\rangle\langle\mu| \otimes I_d$ on
$(\kappa \times d) \oplus (\kappa \times d)$. -/
noncomputable def uniformControlProj [Fintype κ] [DecidableEq d] :
    Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ :=
  Matrix.fromBlocks
    (Matrix.of fun (p' p : κ × d) ↦ if p'.2 = p.2 then ((Fintype.card κ : ℂ))⁻¹ else 0) 0 0 0

/-- Definitional unfolding of `uniformControlProj`. -/
lemma uniformControlProj_def [Fintype κ] [DecidableEq d] :
    (uniformControlProj : Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ) =
      Matrix.fromBlocks
        (Matrix.of fun (p' p : κ × d) ↦ if p'.2 = p.2 then ((Fintype.card κ : ℂ))⁻¹ else 0)
        0 0 0 := rfl

/-- The ancilla reflection $R_0 = 2 P_0 - I$ on $(\kappa \times d) \oplus (\kappa \times d)$. -/
def ancillaReflection [DecidableEq κ] [DecidableEq d] :
    Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ :=
  (2 : ℂ) • ancillaZeroProj - 1

/-- Definitional unfolding of `ancillaReflection`. -/
lemma ancillaReflection_def [DecidableEq κ] [DecidableEq d] :
    (ancillaReflection : Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ) =
      (2 : ℂ) • ancillaZeroProj - 1 := rfl

/-- The initial-state-subspace reflection $R_\mu = 2 P_\mu - I$ on
$(\kappa \times d) \oplus (\kappa \times d)$. -/
noncomputable def initialReflection [Fintype κ] [DecidableEq κ] [DecidableEq d] :
    Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ :=
  (2 : ℂ) • uniformControlProj - 1

/-- Definitional unfolding of `initialReflection`. -/
lemma initialReflection_def [Fintype κ] [DecidableEq κ] [DecidableEq d] :
    (initialReflection : Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ) =
      (2 : ℂ) • uniformControlProj - 1 := rfl

/-- The oblivious amplitude amplification Grover iterate $G = -W R_\mu W^\dagger R_0$ associated to
a controlled unitary $W$ on $(\kappa \times d) \oplus (\kappa \times d)$. -/
noncomputable def groverIterate [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
    (W : Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ) :
    Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ :=
  -(W * initialReflection * Wᴴ * ancillaReflection)

/-- Definitional unfolding of `groverIterate`. -/
lemma groverIterate_def [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
    (W : Matrix ((κ × d) ⊕ (κ × d)) ((κ × d) ⊕ (κ × d)) ℂ) :
    groverIterate W = -(W * initialReflection * Wᴴ * ancillaReflection) := rfl

private lemma ancillaZeroProj_mulVec_elim [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
    (u v : κ × d → ℂ) :
    ancillaZeroProj *ᵥ Sum.elim u v = Sum.elim u 0 := by
  rw [ancillaZeroProj, fromBlocks_mulVec]
  ext p
  rcases p with p | p <;> simp

private lemma ancillaReflection_mulVec_elim [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
    (u v : κ × d → ℂ) :
    ancillaReflection *ᵥ Sum.elim u v = Sum.elim u (-v) := by
  rw [ancillaReflection, sub_mulVec, smul_mulVec, one_mulVec, ancillaZeroProj_mulVec_elim]
  ext p
  rcases p with p | p
  · simp; ring
  · simp

private lemma uniformControlProj_mulVec_elim [Fintype κ] [Fintype d] [DecidableEq d]
    (u v : κ × d → ℂ) :
    uniformControlProj *ᵥ Sum.elim u v =
      Sum.elim (fun p' ↦ ((Fintype.card κ : ℂ))⁻¹ * ∑ k : κ, u (k, p'.2)) 0 := by
  rw [uniformControlProj, fromBlocks_mulVec]
  ext p
  rcases p with ⟨k', x'⟩ | ⟨k', x'⟩
  · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, mulVec,
      dotProduct, of_apply, Fintype.sum_prod_type]
    rw [sum_comm]
    have hinner : ∀ x : d,
        (∑ k : κ, (if x' = x then ((Fintype.card κ : ℂ))⁻¹ else 0) * u (k, x)) =
          if x' = x then ((Fintype.card κ : ℂ))⁻¹ * ∑ k : κ, u (k, x) else 0 := fun x ↦ by
      split_ifs <;> simp [mul_sum]
    simp_rw [hinner]
    rw [sum_ite_eq univ x' (fun x ↦ ((Fintype.card κ : ℂ))⁻¹ * ∑ k : κ, u (k, x))]
    simp
  · simp

private lemma uniformControlProj_mulVec_simInitialState [Fintype κ] [Fintype d] [DecidableEq d]
    [Nonempty κ] (ξ : d → ℂ) :
    (uniformControlProj (κ := κ) (d := d)) *ᵥ simInitialState ξ = simInitialState ξ := by
  rw [simInitialState_def, uniformControlProj_mulVec_elim]
  have hκ0 : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext p
  rcases p with ⟨k', x'⟩ | ⟨k', x'⟩
  · simp only [Sum.elim_inl, uniformControlState_apply, sum_const, card_univ, nsmul_eq_mul]
    field_simp [hκ0]
  · simp

private lemma uniformControlProj_mulVec_conjTranspose_simPhi0 [Fintype κ] [DecidableEq κ]
    [Fintype d] [DecidableEq d] [Nonempty κ] {A B C D : κ → Matrix d d ℂ}
    (hA : IsKrausComplete A) (ξ : d → ℂ) :
    uniformControlProj *ᵥ
        ((controlledBlockUnitary A B C D)ᴴ *ᵥ Sum.elim (simPhi0 A ξ) 0) =
      (1 / √(Fintype.card κ : ℝ) : ℂ) • simInitialState ξ := by
  let u : κ × d → ℂ := fun p ↦ (((A p.1)ᴴ * A p.1) *ᵥ ξ) p.2
  let v : κ × d → ℂ := fun p ↦ (((C p.1)ᴴ * A p.1) *ᵥ ξ) p.2
  have hW : (controlledBlockUnitary A B C D)ᴴ *ᵥ Sum.elim (simPhi0 A ξ) 0 = Sum.elim u v := by
    rw [controlledBlockUnitary_def, fromBlocks_conjTranspose, fromBlocks_mulVec]
    have hzero : (fun _ : κ × d ↦ (0 : ℂ)) = 0 := rfl
    ext p
    rcases p with ⟨k, x⟩ | ⟨k, x⟩
    · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hzero, mulVec_zero,
        add_zero, controlledDiag_conjTranspose]
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [controlledDiag_apply, simPhi0_apply]
      rw [sum_eq_single k (fun j _ hjk ↦ sum_eq_zero fun y _ ↦ by simp [hjk.symm])
        (fun hk ↦ absurd (mem_univ k) hk)]
      simp only [↓reduceIte, u, ← mulVec_mulVec]
      rfl
    · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hzero, mulVec_zero,
        add_zero, controlledDiag_conjTranspose]
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [controlledDiag_apply, simPhi0_apply]
      rw [sum_eq_single k (fun j _ hjk ↦ sum_eq_zero fun y _ ↦ by simp [hjk.symm])
        (fun hk ↦ absurd (mem_univ k) hk)]
      simp only [↓reduceIte, v, ← mulVec_mulVec]
      rfl
  rw [hW, uniformControlProj_mulVec_elim]
  have hκpos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : (√(Fintype.card κ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hκpos).ne'
  have hsq : (Fintype.card κ : ℂ) =
      (√(Fintype.card κ : ℝ) : ℂ) * (√(Fintype.card κ : ℝ) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hκpos.le).symm
  ext p
  rcases p with ⟨k', x'⟩ | ⟨k', x'⟩
  · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, simInitialState_def,
      uniformControlState_apply, u]
    have hsum : ∑ k : κ, (((A k)ᴴ * A k) *ᵥ ξ) x' = ξ x' := by
      simp only [mulVec, dotProduct]
      rw [sum_comm]
      have h1 : ∀ y : d, (∑ k : κ, ((A k)ᴴ * A k) x' y) = (1 : Matrix d d ℂ) x' y := fun y ↦ by
        rw [← Matrix.sum_apply, hA]
      simp_rw [← sum_mul, h1, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      simp
    rw [hsum, hsq]
    field_simp [hsqrt]
  · simp [simInitialState_def]

private lemma groverIterate_one_step [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
    [Nonempty κ] (A B C D : κ → Matrix d d ℂ)
    (hU : ∀ k, IsUnitaryBlockEncoding (A k) (B k) (C k) (D k))
    (hA : IsKrausComplete A) (ξ : d → ℂ) :
    let W := controlledBlockUnitary A B C D
    let s : ℂ := (1 / √(Fintype.card κ : ℝ) : ℂ)
    let c : ℂ := (√(1 - 1 / (Fintype.card κ : ℝ)) : ℂ)
    let v₀ := Sum.elim (simPhi0 A ξ) (0 : κ × d → ℂ)
    let v₁ := Sum.elim (0 : κ × d → ℂ) (simPhi1 B ξ)
    groverIterate W *ᵥ v₀ = (1 - 2 * s * s) • v₀ - (2 * s * c) • v₁ ∧
      groverIterate W *ᵥ (W *ᵥ simInitialState ξ) =
        (3 * s - 4 * s * s * s) • v₀ + (c * (1 - 4 * s * s)) • v₁ := by
  intro W s c v₀ v₁
  have hW_mem : W ∈ Matrix.unitaryGroup ((κ × d) ⊕ (κ × d)) ℂ :=
    controlledBlockUnitary_mem_unitaryGroup hU
  have hWW : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hW_mem)
  have hW'W : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hW_mem)
  have hWΨ : W *ᵥ simInitialState ξ = s • v₀ + c • v₁ := by
    rw [controlledBlockUnitary_mulVec_simInitialState A B C D hU hA ξ]
    ext p
    rcases p with p | p <;> simp [v₀, v₁, s, c]
  have hR0_v0 : ancillaReflection *ᵥ v₀ = v₀ := by
    have hv := ancillaReflection_mulVec_elim (simPhi0 A ξ) (0 : κ × d → ℂ)
    simpa [v₀] using hv
  have hRμ_WΨ : initialReflection *ᵥ (Wᴴ *ᵥ v₀) = (2 * s) • simInitialState ξ - Wᴴ *ᵥ v₀ := by
    rw [initialReflection, sub_mulVec, smul_mulVec, one_mulVec,
      uniformControlProj_mulVec_conjTranspose_simPhi0 (B := B) (C := C) (D := D) hA ξ, smul_smul]
  have hGv0 : groverIterate W *ᵥ v₀ = (1 - 2 * s * s) • v₀ - (2 * s * c) • v₁ := by
    rw [groverIterate, neg_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, hR0_v0, hRμ_WΨ, mulVec_sub, mulVec_smul,
      mulVec_mulVec, hWW, one_mulVec, hWΨ]
    ext p
    rcases p with p | p <;> simp [v₀, v₁] <;> ring
  have hR0_WΨ : ancillaReflection *ᵥ (W *ᵥ simInitialState ξ) =
      (2 * s) • v₀ - W *ᵥ simInitialState ξ := by
    have hsplit : W *ᵥ simInitialState ξ =
        Sum.elim (fun p ↦ s * simPhi0 A ξ p) (fun p ↦ c * simPhi1 B ξ p) := by
      simpa [s, c] using controlledBlockUnitary_mulVec_simInitialState A B C D hU hA ξ
    rw [hsplit, ancillaReflection_mulVec_elim]
    ext p
    rcases p with p | p
    · simp [v₀]; ring
    · simp [v₀]
  have hRμ_Ψ : (initialReflection (κ := κ) (d := d)) *ᵥ simInitialState ξ = simInitialState ξ := by
    rw [initialReflection, sub_mulVec, smul_mulVec, one_mulVec,
      uniformControlProj_mulVec_simInitialState (κ := κ) (d := d)]
    ext p; simp; ring
  have hGWΨ : groverIterate W *ᵥ (W *ᵥ simInitialState ξ) =
      (3 * s - 4 * s * s * s) • v₀ + (c * (1 - 4 * s * s)) • v₁ := by
    have hW'W_ψ : Wᴴ *ᵥ (W *ᵥ simInitialState ξ) = simInitialState ξ := by
      rw [mulVec_mulVec, hW'W, one_mulVec]
    have hWW_v0 : W *ᵥ (Wᴴ *ᵥ v₀) = v₀ := by
      rw [mulVec_mulVec, hWW, one_mulVec]
    rw [groverIterate, neg_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, hR0_WΨ, mulVec_sub, mulVec_smul, hW'W_ψ,
      mulVec_sub, mulVec_smul, hRμ_WΨ, hRμ_Ψ, mulVec_sub, mulVec_smul,
      mulVec_sub, mulVec_smul, hWW_v0, hWΨ]
    ext p
    rcases p with p | p <;> simp [v₀, v₁] <;> ring
  exact ⟨hGv0, hGWΨ⟩

/-- Exact $O(\sqrt{\kappa})$ Grover oblivious amplitude amplification rotation formula:
for $\theta = \arcsin(1 / \sqrt{\kappa})$ and $G = -W R_\mu W^\dagger R_0$,
$G^t (W |\Psi\rangle) = \sin((2t + 1)\theta)\, |0\rangle|\phi_0\rangle +
\cos((2t + 1)\theta)\, |1\rangle|\phi_1\rangle$ for all $t \in \mathbb{N}$. -/
theorem groverIterate_pow_mulVec_simInitialState [Fintype κ] [DecidableEq κ] [Fintype d]
    [DecidableEq d] [Nonempty κ] (A B C D : κ → Matrix d d ℂ)
    (hU : ∀ k, IsUnitaryBlockEncoding (A k) (B k) (C k) (D k))
    (hA : IsKrausComplete A) (ξ : d → ℂ) (t : ℕ) :
    let W := controlledBlockUnitary A B C D
    let θ := Real.arcsin (1 / √(Fintype.card κ : ℝ))
    (groverIterate W ^ t) *ᵥ (W *ᵥ simInitialState ξ) =
      (Real.sin ((2 * t + 1 : ℕ) * θ) : ℂ) • Sum.elim (simPhi0 A ξ) (0 : κ × d → ℂ) +
        (Real.cos ((2 * t + 1 : ℕ) * θ) : ℂ) • Sum.elim (0 : κ × d → ℂ) (simPhi1 B ξ) := by
  intro W θ
  let s : ℝ := 1 / √(Fintype.card κ : ℝ)
  let c : ℝ := √(1 - 1 / (Fintype.card κ : ℝ))
  let v₀ : (κ × d) ⊕ (κ × d) → ℂ := Sum.elim (simPhi0 A ξ) 0
  let v₁ : (κ × d) ⊕ (κ × d) → ℂ := Sum.elim 0 (simPhi1 B ξ)
  have hκpos : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := κ))
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    have hsqrt1 : (1 : ℝ) ≤ √(Fintype.card κ : ℝ) := by
      simpa using Real.sqrt_le_sqrt hκpos
    exact div_le_one_of_le₀ hsqrt1 (by positivity)
  have hsin : Real.sin θ = s := Real.sin_arcsin (by linarith) hs1
  have hcos : Real.cos θ = c := by
    have hsq : s ^ 2 = 1 / (Fintype.card κ : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ Fintype.card κ := by positivity
      simp [s, Real.sq_sqrt hnonneg]
    simpa [θ, s, c, hsq] using Real.cos_arcsin s
  obtain ⟨hGv0, hGWΨ⟩ := groverIterate_one_step A B C D hU hA ξ
  change (groverIterate W ^ t) *ᵥ (W *ᵥ simInitialState ξ) =
    (Real.sin ((2 * t + 1 : ℕ) * θ) : ℂ) • v₀ +
      (Real.cos ((2 * t + 1 : ℕ) * θ) : ℂ) • v₁
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := κ))) with hκ | hκ
  · have hκ1 : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hκ
    have hcpos : 0 < c := by
      have hlt : 1 / (Fintype.card κ : ℝ) < 1 := (div_lt_one (by positivity)).mpr hκ1
      exact Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
    have hWΨ : W *ᵥ simInitialState ξ = (s : ℂ) • v₀ + (c : ℂ) • v₁ := by
      rw [controlledBlockUnitary_mulVec_simInitialState A B C D hU hA ξ]
      ext p
      rcases p with p | p <;> simp [v₀, v₁, s, c]
    have hsq : c ^ 2 = 1 - s ^ 2 := by
      have hsc : s ^ 2 + c ^ 2 = 1 := by simpa [hsin, hcos] using Real.sin_sq_add_cos_sq θ
      linarith
    have hGv1 : groverIterate W *ᵥ v₁ =
        ((2 * s * c : ℝ) : ℂ) • v₀ + ((1 - 2 * s * s : ℝ) : ℂ) • v₁ := by
      have hdiff : (c : ℂ) • (groverIterate W *ᵥ v₁) =
          groverIterate W *ᵥ (W *ᵥ simInitialState ξ) - (s : ℂ) • (groverIterate W *ᵥ v₀) := by
        rw [← mulVec_smul, ← sub_eq_iff_eq_add'.mpr hWΨ, mulVec_sub, mulVec_smul]
      have hscaled : (c : ℂ) • (groverIterate W *ᵥ v₁) =
          (c : ℂ) • (((2 * s * c : ℝ) : ℂ) • v₀ + ((1 - 2 * s * s : ℝ) : ℂ) • v₁) := by
        rw [hdiff, hGWΨ, hGv0]
        have hrel : (3 * s - 4 * s * s * s) - s * (1 - 2 * s * s) = c * (2 * s * c) := by
          have hc2 : c * c = 1 - s * s := by nlinarith [hsq]
          nlinarith [hc2]
        have hrel2 : c * (1 - 4 * s * s) + s * (2 * s * c) = c * (1 - 2 * s * s) := by ring
        ext p
        rcases p with p | p
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₀, v₁, Sum.elim_inl]
          have hrelC : ((3 * s - 4 * s * s * s : ℝ) : ℂ) * simPhi0 A ξ p -
              (s : ℂ) * ((1 - 2 * s * s : ℝ) : ℂ) * simPhi0 A ξ p =
              (c : ℂ) * ((2 * s * c : ℝ) : ℂ) * simPhi0 A ξ p := by
            have := congrArg (fun r : ℝ ↦ (r : ℂ) * simPhi0 A ξ p) hrel
            push_cast at this ⊢
            linear_combination this
          simpa [s, c, mul_assoc] using hrelC
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₀, v₁, Sum.elim_inr]
          have hrel2C : ((c * (1 - 4 * s * s) : ℝ) : ℂ) * simPhi1 B ξ p -
              (s : ℂ) * (-(((2 * s * c : ℝ) : ℂ) * simPhi1 B ξ p)) =
              (c : ℂ) * ((1 - 2 * s * s : ℝ) : ℂ) * simPhi1 B ξ p := by
            have := congrArg (fun r : ℝ ↦ (r : ℂ) * simPhi1 B ξ p) hrel2
            push_cast at this ⊢
            linear_combination this
          simpa [s, c, mul_assoc] using hrel2C
      exact smul_right_injective _ hcC hscaled
    induction t with
    | zero =>
      simpa [Nat.cast_one, one_mul, hsin, hcos] using hWΨ
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, mulVec_smul, hGv0, hGv1]
      have harg : ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ = ((2 * k + 1 : ℕ) : ℝ) * θ + 2 * θ := by
        push_cast; ring
      have hcos2 : 2 * c ^ 2 - 1 = 1 - 2 * s * s := by linarith [hsq]
      have hsin_add : Real.sin (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) =
          Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) * (1 - 2 * s * s) +
            Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) * (2 * s * c) := by
        rw [harg, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul, hsin, hcos, hcos2]
      have hcos_add : Real.cos (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) =
          Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) * (1 - 2 * s * s) -
            Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) * (2 * s * c) := by
        rw [harg, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul, hsin, hcos, hcos2]
      ext p
      rcases p with p | p
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v₀, v₁, Sum.elim_inl]
        have hcof : ((Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) * (1 - 2 * s * s) +
            Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) * (2 * s * c) : ℝ) : ℂ) =
            (Real.sin (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) : ℂ) :=
          congrArg Complex.ofReal hsin_add.symm
        have hmul := congrArg (· * simPhi0 A ξ p) hcof
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_ofNat] at hmul
        simpa [s, c] using (by linear_combination hmul :
          (Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) : ℂ) *
              ((1 - 2 * (s : ℂ) * (s : ℂ)) * simPhi0 A ξ p -
                (2 * (s : ℂ) * (c : ℂ)) * 0) +
            (Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) : ℂ) *
              ((2 * (s : ℂ) * (c : ℂ)) * simPhi0 A ξ p +
                (1 - 2 * (s : ℂ) * (s : ℂ)) * 0) =
            (Real.sin (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) : ℂ) * simPhi0 A ξ p +
              (Real.cos (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) : ℂ) * 0)
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v₀, v₁, Sum.elim_inr]
        have hcof : ((Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) * (1 - 2 * s * s) -
            Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) * (2 * s * c) : ℝ) : ℂ) =
            (Real.cos (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) : ℂ) :=
          congrArg Complex.ofReal hcos_add.symm
        have hmul := congrArg (· * simPhi1 B ξ p) hcof
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
          Complex.ofReal_ofNat] at hmul
        simpa [s, c] using (by linear_combination hmul :
          (Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) : ℂ) *
              ((1 - 2 * (s : ℂ) * (s : ℂ)) * 0 -
                (2 * (s : ℂ) * (c : ℂ)) * simPhi1 B ξ p) +
            (Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) : ℂ) *
              ((2 * (s : ℂ) * (c : ℂ)) * 0 +
                (1 - 2 * (s : ℂ) * (s : ℂ)) * simPhi1 B ξ p) =
            (Real.sin (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) : ℂ) * 0 +
              (Real.cos (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) : ℂ) * simPhi1 B ξ p)
  · have hB0 : ∀ k, B k = 0 := bottomLeft_eq_zero_of_card_eq_one hU hA hκ.symm
    have hv1 : v₁ = 0 := by
      ext p; rcases p with ⟨k, x⟩ | ⟨k, x⟩ <;> simp [v₁, hB0 k]
    have hθ_eq : θ = Real.pi / 2 := by simp [θ, ← hκ]
    have hWΨ : W *ᵥ simInitialState ξ = v₀ := by
      rw [controlledBlockUnitary_mulVec_simInitialState A B C D hU hA ξ, ← hκ]
      ext p; rcases p with ⟨k, x⟩ | ⟨k, x⟩ <;> simp [v₀]
    have hGv0_neg : groverIterate W *ᵥ v₀ = -v₀ := by
      rw [hGv0]; ext p; simp [← hκ, v₀]; ring
    rw [hv1, smul_zero, add_zero, hθ_eq]
    induction t with
    | zero => simpa using hWΨ
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hGv0_neg]
      have hsin_succ : Real.sin (((2 * (k + 1) + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
          -Real.sin (((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2)) := by
        have : ((2 * (k + 1) + 1 : ℕ) : ℝ) * (Real.pi / 2) =
            ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi := by push_cast; ring
        rw [this, Real.sin_add_pi]
      rw [hsin_succ, Complex.ofReal_neg, neg_smul, smul_neg]

/-- Number of Grover iterations $t = O(\sqrt{\kappa})$ suffices for oblivious amplitude
amplification: for any Kraus-complete family of unitary block-encodings with $\kappa > 1$, there
exists $t \le (\pi / 4) \sqrt{\kappa}$ such that the target-ancilla success probability
$\sin^2((2t + 1)\theta)$ is at least $1 - 1 / \kappa$. -/
theorem exists_groverIterate_pow_successProb_ge [Fintype κ] [DecidableEq κ] [Fintype d]
    [DecidableEq d] (A B C D : κ → Matrix d d ℂ)
    (hU : ∀ k, IsUnitaryBlockEncoding (A k) (B k) (C k) (D k))
    (hA : IsKrausComplete A) (hκ : 1 < Fintype.card κ) :
    let W := controlledBlockUnitary A B C D
    let θ := Real.arcsin (1 / √(Fintype.card κ : ℝ))
    ∃ t : ℕ, (t : ℝ) ≤ (Real.pi / 4) * √(Fintype.card κ : ℝ) ∧
      1 - 1 / (Fintype.card κ : ℝ) ≤ (Real.sin ((2 * t + 1 : ℕ) * θ)) ^ 2 ∧
      ∀ ξ : d → ℂ,
        (groverIterate W ^ t) *ᵥ (W *ᵥ simInitialState ξ) =
          (Real.sin ((2 * t + 1 : ℕ) * θ) : ℂ) • Sum.elim (simPhi0 A ξ) (0 : κ × d → ℂ) +
            (Real.cos ((2 * t + 1 : ℕ) * θ) : ℂ) •
              Sum.elim (0 : κ × d → ℂ) (simPhi1 B ξ) := by
  intro W θ
  have : Nonempty κ := Fintype.card_pos_iff.mp (lt_trans Nat.zero_lt_one hκ)
  have hκ1 : (1 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hκ
  have hsqrt_pos : 0 < √(Fintype.card κ : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < 1 / √(Fintype.card κ : ℝ) := by positivity
  have hs_lt_one : 1 / √(Fintype.card κ : ℝ) < 1 := by
    rw [div_lt_one hsqrt_pos]
    exact (Real.lt_sqrt (by norm_num)).mpr (by simpa using hκ1)
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hs_pos
  have hθ_lt : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hs_lt_one
  have hs_le_θ : 1 / √(Fintype.card κ : ℝ) ≤ θ := by
    have hsin_θ : Real.sin θ = 1 / √(Fintype.card κ : ℝ) :=
      Real.sin_arcsin (by linarith) hs_lt_one.le
    linarith [Real.sin_le hθ_pos.le]
  let t : ℕ := Nat.floor (Real.pi / (4 * θ))
  refine ⟨t, ?_, ?_, fun ξ ↦ groverIterate_pow_mulVec_simInitialState A B C D hU hA ξ t⟩
  · have ht_le : (t : ℝ) ≤ Real.pi / (4 * θ) :=
      Nat.floor_le (div_nonneg Real.pi_pos.le (by positivity))
    calc
      (t : ℝ) ≤ Real.pi / (4 * θ) := ht_le
      _ ≤ Real.pi / (4 * (1 / √(Fintype.card κ : ℝ))) := by
        refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
        linarith
      _ = (Real.pi / 4) * √(Fintype.card κ : ℝ) := by field_simp
  · have hpi_nonneg : 0 ≤ Real.pi / (4 * θ) := div_nonneg Real.pi_pos.le (by positivity)
    have ht_lo : Real.pi / (4 * θ) - 1 < (t : ℝ) := by
      have := Nat.lt_floor_add_one (Real.pi / (4 * θ))
      linarith
    have ht_hi : (t : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le hpi_nonneg
    have hlo : Real.pi / 2 - θ ≤ ((2 * (t : ℝ) + 1) * θ) := by
      have : Real.pi / 2 - θ = (2 * (Real.pi / (4 * θ) - 1) + 1) * θ := by field_simp; ring
      rw [this]
      nlinarith
    have hhi : ((2 * (t : ℝ) + 1) * θ) ≤ Real.pi / 2 + θ := by
      have : Real.pi / 2 + θ = (2 * (Real.pi / (4 * θ)) + 1) * θ := by field_simp; ring
      rw [this]
      nlinarith
    have hcos_le : Real.cos θ ≤ Real.sin ((2 * (t : ℝ) + 1) * θ) := by
      have hdist : |(2 * (t : ℝ) + 1) * θ - Real.pi / 2| ≤ θ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hcos_eq : Real.sin ((2 * (t : ℝ) + 1) * θ) =
          Real.cos ((2 * (t : ℝ) + 1) * θ - Real.pi / 2) := by
        rw [← Real.sin_add_pi_div_two]
        congr 1; ring
      rw [hcos_eq]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hdist |>.trans_eq
        (Real.cos_abs _)
    have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_arcsin_nonneg _
    have hsq_le : Real.cos θ ^ 2 ≤ Real.sin ((2 * (t : ℝ) + 1) * θ) ^ 2 :=
      pow_le_pow_left₀ hcos_nonneg hcos_le 2
    have hcos_sq : Real.cos θ ^ 2 = 1 - 1 / (Fintype.card κ : ℝ) := by
      rw [Real.cos_arcsin, Real.sq_sqrt]
      · simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card κ)]
      · have hsq : (1 / √(Fintype.card κ : ℝ)) ^ 2 = 1 / (Fintype.card κ : ℝ) := by
          simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Fintype.card κ)]
        rw [hsq]
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hκ1.le)
    push_cast
    linarith

end Papers.arxiv_2504_02651
