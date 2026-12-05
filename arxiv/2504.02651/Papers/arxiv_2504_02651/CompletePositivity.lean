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

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
public import Papers.arxiv_2504_02651.QuantizedCoupling

/-!
# Complete Positivity of Quantized Couplings and the 3-Cycle Counterexample

This module formalizes Subsection 3.1 (Equations 38–49 and Lemmas 9–10) and the Appendix
(Equations 84–86) of Kristan Temme and Pawel Wocjan, *Quantized Markov Chain Couplings that Prepare
Qsamples* (`arXiv:2504.02651v1`), using the canonical `Matrix.IsCompletelyPositive`,
`Matrix.IsCPTP`, and `QuantumChannel.choiMatrix` definitions: complete positivity of quantized
independent couplings (`isCompletelyPositive_quantizedCoupling_independentCoupling`) via diagonal
dominance of `indColCorrection`, Kraus representation and complete positivity of quantized grand
couplings (`grandKraus`, `quantizedCoupling_grandCoupling_eq_sum_kraus`,
`isCompletelyPositive_quantizedCoupling_grandCoupling`), and the Appendix counterexample on the
3-cycle showing that a valid classical Markov chain coupling need not induce a completely positive
quantized coupling.

## Main declarations

- `Papers.«arxiv-2504.02651».choiMatrix`,
  `Papers.«arxiv-2504.02651».choiMatrix_eq_quantumChannel_choiMatrix`,
  `Papers.«arxiv-2504.02651».choiMatrix_rawCouplingDual_apply`,
  `Papers.«arxiv-2504.02651».isCompletelyPositive_rawCouplingMap_iff_rawCouplingDual`,
  `Papers.«arxiv-2504.02651».isCompletelyPositive_quantizedCoupling_of_rawCouplingDual`,
  `Papers.«arxiv-2504.02651».isCompletelyPositive_quantizedCouplingDual_of_rawCouplingDual`,
  `Papers.«arxiv-2504.02651».isCompletelyPositive_quantizedCoupling_iff_rawCouplingDual`
- `Papers.«arxiv-2504.02651».indColCorrection`,
  `Papers.«arxiv-2504.02651».choiMatrix_rawCouplingDual_independentCoupling`,
  `Papers.«arxiv-2504.02651».posSemidef_indColCorrection`,
  `Papers.«arxiv-2504.02651».isCompletelyPositive_rawCouplingDual_independentCoupling`,
  `Papers.«arxiv-2504.02651».isCompletelyPositive_quantizedCoupling_independentCoupling`,
  `Papers.«arxiv-2504.02651».isCPTP_quantizedCoupling_independentCoupling`
- `Papers.«arxiv-2504.02651».grandKraus`,
  `Papers.«arxiv-2504.02651».quantizedCoupling_grandCoupling_eq_sum_kraus`,
  `Papers.«arxiv-2504.02651».sum_conjTranspose_mul_grandKraus`,
  `Papers.«arxiv-2504.02651».isCompletelyPositive_quantizedCoupling_grandCoupling`,
  `Papers.«arxiv-2504.02651».isCPTP_quantizedCoupling_grandCoupling`,
  `Papers.«arxiv-2504.02651».sum_grandKraus_qsampleProj_conjTranspose`
- `Papers.«arxiv-2504.02651».cycleLazyWalk`, `Papers.«arxiv-2504.02651».cycleNonSimCoupling`,
  `Papers.«arxiv-2504.02651».isColStochastic_cycleLazyWalk_three`,
  `Papers.«arxiv-2504.02651».isMarkovCoupling_cycleNonSimCoupling_three`,
  `Papers.«arxiv-2504.02651».not_isCompletelyPositive_rawCouplingDual_cycleNonSimCoupling_three`,
  `Papers.«arxiv-2504.02651».not_isCompletelyPositive_quantizedCoupling_cycleNonSimCoupling_three`,
  `Papers.«arxiv-2504.02651».appendixPrintedChoiMatrix`,
  `Papers.«arxiv-2504.02651».not_posSemidef_appendixPrintedChoiMatrix`,
  `Papers.«arxiv-2504.02651».choiMatrix_rawCouplingDual_cycleNonSimCoupling_three_ne_printed`

## Source correspondence

- `quantum_journal_version.tex`:
  - Subsection 3.1 (Equations 38–49, Lemmas 9–10, lines 492–600):
    `choiMatrix_rawCouplingDual_apply`, `indColCorrection`,
    `choiMatrix_rawCouplingDual_independentCoupling`, `posSemidef_indColCorrection`,
    `isCompletelyPositive_quantizedCoupling_independentCoupling`,
    `isCPTP_quantizedCoupling_independentCoupling`, `grandKraus`,
    `quantizedCoupling_grandCoupling_eq_sum_kraus`,
    `isCompletelyPositive_quantizedCoupling_grandCoupling`,
    `isCPTP_quantizedCoupling_grandCoupling`, `sum_grandKraus_qsampleProj_conjTranspose`.
  - Appendix (Equations 84–86, lines 1312–1364): `cycleLazyWalk`, `cycleNonSimCoupling`,
    `isMarkovCoupling_cycleNonSimCoupling_three`,
    `not_isCompletelyPositive_rawCouplingDual_cycleNonSimCoupling_three`,
    `not_isCompletelyPositive_quantizedCoupling_cycleNonSimCoupling_three`,
    `appendixPrintedChoiMatrix`, `not_posSemidef_appendixPrintedChoiMatrix`,
    `choiMatrix_rawCouplingDual_cycleNonSimCoupling_three_ne_printed`.

## Formalization notes

- Appendix Equations (84)–(86) (`quantum_journal_version.tex`, lines 1325–1363) omit the factor
  $1/2$ in the off-diagonal entries of the printed $9 \times 9$ Choi matrix for $n = 3$ (displaying
  $0.5$ instead of $0.25$ and correspondingly altered eigenvalues), and have index typos in
  Eq. (84); the true Choi matrix of $\mathcal{C}^*_3$ still has a negative eigenvalue
  ($\approx -0.343$), confirming that it is not completely positive.
-/

@[expose] public section

namespace Papers.arxiv_2504_02651

open Matrix Finset ProbabilityTheory
open scoped BigOperators ComplexOrder Kronecker Matrix

variable {Ω : Type*}

/-! ### 1. Choi–Jamiołkowski matrix and complete-positivity equivalences -/

/-- The Choi–Jamiołkowski matrix $J(\Phi)_{(x, x'), (y, y')} = \Phi(|x\rangle\langle y|)_{x', y'}$
associated to a linear superoperator $\Phi : \mathbb{C}^{\Omega \times \Omega} \to
\mathbb{C}^{\Omega \times \Omega}$, definitionally equal to `QuantumChannel.choiMatrix Φ`. -/
abbrev choiMatrix [DecidableEq Ω] (Φ : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ) :
    Matrix (Ω × Ω) (Ω × Ω) ℂ :=
  QuantumInformation.choiMatrix Φ

/-- Equivalence `choiMatrix Φ = QuantumInformation.choiMatrix Φ`. -/
lemma choiMatrix_eq_quantumChannel_choiMatrix [DecidableEq Ω]
    (Φ : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ) :
    choiMatrix Φ = QuantumInformation.choiMatrix Φ := rfl

/-- Definitional unfolding of `choiMatrix`. -/
lemma choiMatrix_def [DecidableEq Ω] (Φ : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ) :
    choiMatrix Φ = Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2 :=
  QuantumInformation.choiMatrix_def Φ

/-- Entrywise evaluation of `choiMatrix`. -/
@[simp, grind =]
lemma choiMatrix_apply [DecidableEq Ω] (Φ : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ)
    (p q : Ω × Ω) :
    choiMatrix Φ p q = Φ (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2 :=
  QuantumInformation.choiMatrix_apply Φ p q

/-! ### 2. Complete positivity of quantized independent and grand couplings -/

/-- Entrywise formula for the Choi-Jamiołkowski matrix of `rawCouplingDual C`:
$J(\mathcal{C}^*)_{(x, x'), (y, y')} = c_{(x', y'), (x, y)}$. -/
@[grind =]
lemma choiMatrix_rawCouplingDual_apply [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (x x' y y' : Ω) :
    choiMatrix (rawCouplingDual C) (x, x') (y, y') =
      (C (x', y') (x, y) : ℂ) := by
  rw [choiMatrix_apply, rawCouplingDual_apply]
  rw [sum_eq_single x (fun a _ hax ↦ sum_eq_zero fun b _ ↦ by simp [Matrix.single, hax.symm])
    (fun hx ↦ absurd (mem_univ x) hx)]
  rw [sum_eq_single y (fun b _ hby ↦ by simp [Matrix.single, hby.symm])
    (fun hy ↦ absurd (mem_univ y) hy)]
  simp

/-- Under swap symmetry of $C$, `choiMatrix (rawCouplingMap C)` is obtained from
`choiMatrix (rawCouplingDual C)` by swapping both pairs of indices. -/
lemma choiMatrix_rawCouplingMap_of_symm [Fintype Ω] [DecidableEq Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) :
    choiMatrix (rawCouplingMap C) =
      (choiMatrix (rawCouplingDual C)).submatrix Prod.swap Prod.swap := by
  ext p q
  rcases p with ⟨x', x⟩; rcases q with ⟨y', y⟩
  rw [submatrix_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
  conv_lhs => rw [choiMatrix_apply, rawCouplingMap_apply_of_symm hC]
  conv_rhs => rw [choiMatrix_rawCouplingDual_apply]
  rw [sum_eq_single x' (fun a _ hax' ↦ sum_eq_zero fun b _ ↦ by simp [Matrix.single, hax'.symm])
    (fun hx' ↦ absurd (mem_univ x') hx')]
  rw [sum_eq_single y' (fun b _ hby' ↦ by simp [Matrix.single, hby'.symm])
    (fun hy' ↦ absurd (mem_univ y') hy')]
  simp

/-- Under swap symmetry of $C$, $\mathcal{C}$ is completely positive if and only if
$\mathcal{C}^*$ is completely positive. -/
theorem isCompletelyPositive_rawCouplingMap_iff_rawCouplingDual [Fintype Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) :
    Matrix.IsCompletelyPositive (rawCouplingMap C) ↔
      Matrix.IsCompletelyPositive (rawCouplingDual C) := by
  classical
  rw [Matrix.isCompletelyPositive_iff_posSemidef, Matrix.isCompletelyPositive_iff_posSemidef]
  rw [← choiMatrix_def, ← choiMatrix_def]
  rw [choiMatrix_rawCouplingMap_of_symm hC]
  exact posSemidef_submatrix_equiv (Equiv.prodComm Ω Ω)

/-- If $\mathcal{C}^*$ is completely positive and $C$ is swap-symmetric, then the quantized
coupling $\mathcal{T}$ is completely positive. -/
theorem isCompletelyPositive_quantizedCoupling_of_rawCouplingDual [Fintype Ω] [DecidableEq Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x))
    (h : Matrix.IsCompletelyPositive (rawCouplingDual C)) (π : Ω → ℝ) :
    Matrix.IsCompletelyPositive (quantizedCoupling C π) := by
  have hMap : Matrix.IsCompletelyPositive (rawCouplingMap C) :=
    (isCompletelyPositive_rawCouplingMap_iff_rawCouplingDual hC).mpr h
  obtain ⟨K, hK⟩ := (Matrix.isCompletelyPositive_iff_exists_kraus _).mp hMap
  refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose
    (fun k ↦ stationarySqrtDiag π * K k * stationaryInvSqrtDiag π) fun ρ ↦ ?_
  rw [quantizedCoupling_apply, hK, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [conjTranspose_mul, conjTranspose_stationarySqrtDiag,
    conjTranspose_stationaryInvSqrtDiag, Matrix.mul_assoc]

/-- If $\mathcal{C}^*$ is completely positive, then $\mathcal{T}^*$ is completely positive. -/
theorem isCompletelyPositive_quantizedCouplingDual_of_rawCouplingDual [Fintype Ω] [DecidableEq Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (h : Matrix.IsCompletelyPositive (rawCouplingDual C)) (π : Ω → ℝ) :
    Matrix.IsCompletelyPositive (quantizedCouplingDual C π) := by
  obtain ⟨K, hK⟩ := (Matrix.isCompletelyPositive_iff_exists_kraus _).mp h
  refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose
    (fun k ↦ stationaryInvSqrtDiag π * K k * stationarySqrtDiag π) fun A ↦ ?_
  rw [quantizedCouplingDual_apply, hK, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [conjTranspose_mul, conjTranspose_stationarySqrtDiag,
    conjTranspose_stationaryInvSqrtDiag, Matrix.mul_assoc]

/-- For a strictly positive probability distribution $\pi$ and swap-symmetric $C$, the quantized
coupling $\mathcal{T}$ is completely positive if and only if $\mathcal{C}^*$ is completely
positive. -/
theorem isCompletelyPositive_quantizedCoupling_iff_rawCouplingDual [Fintype Ω] [DecidableEq Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x))
    (hπ : IsPositiveProbDist π) :
    Matrix.IsCompletelyPositive (quantizedCoupling C π) ↔
      Matrix.IsCompletelyPositive (rawCouplingDual C) := by
  refine ⟨fun h ↦ ?_, fun h ↦ isCompletelyPositive_quantizedCoupling_of_rawCouplingDual hC h π⟩
  rw [← isCompletelyPositive_rawCouplingMap_iff_rawCouplingDual hC]
  obtain ⟨K, hK⟩ := (Matrix.isCompletelyPositive_iff_exists_kraus _).mp h
  refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose
    (fun k ↦ stationaryInvSqrtDiag π * K k * stationarySqrtDiag π) fun ρ ↦ ?_
  have hρ : rawCouplingMap C ρ =
      stationaryInvSqrtDiag π *
        quantizedCoupling C π (stationarySqrtDiag π * ρ * stationarySqrtDiag π) *
        stationaryInvSqrtDiag π := by
    rw [quantizedCoupling_apply]
    have h1 : stationaryInvSqrtDiag π * (stationarySqrtDiag π * ρ * stationarySqrtDiag π) *
        stationaryInvSqrtDiag π = ρ := by
      calc
        stationaryInvSqrtDiag π * (stationarySqrtDiag π * ρ * stationarySqrtDiag π) *
            stationaryInvSqrtDiag π
            = (stationaryInvSqrtDiag π * stationarySqrtDiag π) * ρ *
              (stationarySqrtDiag π * stationaryInvSqrtDiag π) := by
              simp only [Matrix.mul_assoc]
        _ = ρ := by
              rw [stationaryInvSqrtDiag_mul_sqrtDiag hπ, stationarySqrtDiag_mul_invSqrtDiag hπ,
                Matrix.one_mul, Matrix.mul_one]
    rw [h1]
    calc
      rawCouplingMap C ρ
          = (stationaryInvSqrtDiag π * stationarySqrtDiag π) * rawCouplingMap C ρ *
            (stationarySqrtDiag π * stationaryInvSqrtDiag π) := by
            rw [stationaryInvSqrtDiag_mul_sqrtDiag hπ, stationarySqrtDiag_mul_invSqrtDiag hπ,
              Matrix.one_mul, Matrix.mul_one]
      _ = stationaryInvSqrtDiag π *
            (stationarySqrtDiag π * rawCouplingMap C ρ * stationarySqrtDiag π) *
            stationaryInvSqrtDiag π := by simp only [Matrix.mul_assoc]
  rw [hρ, hK, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [conjTranspose_mul, conjTranspose_stationarySqrtDiag,
    conjTranspose_stationaryInvSqrtDiag, Matrix.mul_assoc]

/-- The diagonal-minus-outer-product matrix $\mathrm{diag}(|p_x\rangle) - |p_x\rangle\langle p_x|$
for column $x$ of a transition matrix $P$. -/
def indColCorrection [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (x : Ω) : Matrix Ω Ω ℂ :=
  Matrix.diagonal (fun x' ↦ (P x' x : ℂ)) -
    Matrix.vecMulVec (fun x' ↦ (P x' x : ℂ)) (star (fun x' ↦ (P x' x : ℂ)))

/-- Entrywise evaluation of `indColCorrection`. -/
@[simp, grind =]
lemma indColCorrection_apply [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (x x' y' : Ω) :
    indColCorrection P x x' y' =
      (if x' = y' then (P x' x : ℂ) else 0) - (P x' x : ℂ) * (P y' x : ℂ) := by
  simp [indColCorrection, diagonal, vecMulVec_apply]

/-- For every matrix $P$ and state $x$, `indColCorrection P x` is Hermitian. -/
lemma isHermitian_indColCorrection [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (x : Ω) :
    (indColCorrection P x).IsHermitian := by
  ext x' y'
  rw [conjTranspose_apply, indColCorrection_apply, indColCorrection_apply]
  simp only [map_sub, RCLike.star_def, Complex.conj_ofReal, map_mul]
  by_cases h : x' = y'
  · subst h; simp
  · simp [h, Ne.symm h, mul_comm]

/-- Decomposition of $J(\mathcal{C}^*)$ for the independent coupling:
$J(\mathcal{C}^*) = \sum_{x, y} |x\rangle\langle y| \otimes |p_x\rangle\langle p_y| +
\sum_x |x\rangle\langle x| \otimes
(\mathrm{diag}(|p_x\rangle) - |p_x\rangle\langle p_x|)$. -/
theorem choiMatrix_rawCouplingDual_independentCoupling [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) :
    choiMatrix (rawCouplingDual (independentCoupling P)) =
      Matrix.vecMulVec (fun p : Ω × Ω ↦ (P p.2 p.1 : ℂ))
        (star (fun p : Ω × Ω ↦ (P p.2 p.1 : ℂ))) +
      ∑ x : Ω, Matrix.single x x (1 : ℂ) ⊗ₖ indColCorrection P x := by
  rw [← Matrix.ext_iff]
  rintro ⟨x, x'⟩ ⟨y, y'⟩
  rw [choiMatrix_rawCouplingDual_apply, independentCoupling_apply, Matrix.add_apply,
    vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal, Matrix.sum_apply]
  simp_rw [kroneckerMap_apply, indColCorrection_apply, Matrix.single, of_apply, ite_mul,
    one_mul, zero_mul]
  rcases ne_or_eq x y with hxy | rfl
  · have hzero : ∀ a ∈ (univ : Finset Ω),
        (if a = x ∧ a = y then
          (if x' = y' then (P x' a : ℂ) else 0) - (P x' a : ℂ) * (P y' a : ℂ) else 0) = 0 :=
      fun a _ ↦ by
        by_cases h : a = x ∧ a = y
        · exact absurd (h.1.symm.trans h.2) hxy
        · simp [h]
    rw [sum_eq_zero hzero, add_zero]
    simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, Complex.ofReal_mul]
  · rw [sum_eq_single x (fun a _ hax ↦ by simp [hax]) (fun hx ↦ absurd (mem_univ x) hx)]
    simp only [↓reduceIte, and_self, ne_eq, not_true_eq_false]
    by_cases h : x' = y' <;> simp [h]

/-- For a column-stochastic matrix $P$ and state $x \in \Omega$, the matrix
$\mathrm{diag}(|p_x\rangle) - |p_x\rangle\langle p_x|$ is row diagonally dominant. -/
lemma isRowDiagDominant_indColCorrection [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsColStochastic P) (x : Ω) :
    (indColCorrection P x).IsRowDiagDominant := by
  intro x'
  have hp_nonneg : ∀ z, 0 ≤ P z x := fun z ↦ hP.nonneg z x
  have hp_le_one : P x' x ≤ 1 := (hP.isProbDist_col x).le_one x'
  have hdiag_nonneg : 0 ≤ P x' x - P x' x * P x' x := by
    have : P x' x - P x' x * P x' x = P x' x * (1 - P x' x) := by ring
    rw [this]; exact mul_nonneg (hp_nonneg x') (sub_nonneg.mpr hp_le_one)
  have hnorm_diag : ‖indColCorrection P x x' x'‖ = P x' x - P x' x * P x' x := by
    rw [indColCorrection_apply]
    simp only [↓reduceIte]
    exact_mod_cast Real.norm_of_nonneg hdiag_nonneg
  have hsum_erase : ∑ y' ∈ univ.erase x', P y' x = 1 - P x' x := by
    have hadd := add_sum_erase univ (fun y' ↦ P y' x) (mem_univ x')
    rw [hP.col_sum x] at hadd; linarith
  rw [offDiagRowSum_def, hnorm_diag]
  have hoff : ∑ y' ∈ univ.erase x', ‖indColCorrection P x x' y'‖ =
      ∑ y' ∈ univ.erase x', P x' x * P y' x := by
    refine sum_congr rfl fun y' hy' ↦ ?_
    have hne : x' ≠ y' := (ne_of_mem_erase hy').symm
    rw [indColCorrection_apply]
    simp only [hne, ↓reduceIte, zero_sub, norm_neg]
    exact_mod_cast Real.norm_of_nonneg (mul_nonneg (hp_nonneg x') (hp_nonneg y'))
  rw [hoff, ← mul_sum, hsum_erase]
  linarith

/-- For a column-stochastic matrix $P$ and state $x \in \Omega$,
$\mathrm{diag}(|p_x\rangle) - |p_x\rangle\langle p_x|$ is positive semidefinite. -/
theorem posSemidef_indColCorrection [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsColStochastic P) (x : Ω) :
    (indColCorrection P x).PosSemidef := by
  refine (isHermitian_indColCorrection P x).posSemidef_of_isRowDiagDominant (fun x' ↦ ?_)
    (isRowDiagDominant_indColCorrection hP x)
  rw [indColCorrection_apply]
  simp only [↓reduceIte]
  have hp_le_one : P x' x ≤ 1 := (hP.isProbDist_col x).le_one x'
  have : 0 ≤ P x' x * (1 - P x' x) :=
    mul_nonneg (hP.nonneg x' x) (sub_nonneg.mpr hp_le_one)
  simpa [sub_eq_add_neg] using (by linarith : 0 ≤ P x' x - P x' x * P x' x)

/-- Tensoring $|x\rangle\langle x|$ with a positive semidefinite matrix $M$ yields a positive
semidefinite matrix on $\Omega \times \Omega$. -/
private lemma posSemidef_single_diag_kronecker [Finite Ω] [DecidableEq Ω]
    {M : Matrix Ω Ω ℂ} (hM : M.PosSemidef) (x : Ω) :
    (Matrix.single x x (1 : ℂ) ⊗ₖ M).PosSemidef := by
  have hsingle : Matrix.single x x (1 : ℂ) =
      Matrix.vecMulVec (fun z : Ω ↦ if z = x then (1 : ℂ) else 0)
        (star (fun z : Ω ↦ if z = x then (1 : ℂ) else 0)) := by
    ext i j
    simp only [Matrix.single, of_apply, vecMulVec_apply, Pi.star_apply]
    split_ifs <;> simp_all
  rw [hsingle]
  exact (posSemidef_vecMulVec_self_star _).kronecker hM

/-- The dual raw coupling map $\mathcal{C}^*$ of the independent coupling of a column-stochastic
matrix $P$ is completely positive. -/
theorem isCompletelyPositive_rawCouplingDual_independentCoupling [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsColStochastic P) :
    Matrix.IsCompletelyPositive (rawCouplingDual (independentCoupling P)) := by
  rw [Matrix.isCompletelyPositive_iff_posSemidef]
  rw [← choiMatrix_def]
  rw [choiMatrix_rawCouplingDual_independentCoupling]
  refine (posSemidef_vecMulVec_self_star _).add
    (posSemidef_sum univ fun x _ ↦
      posSemidef_single_diag_kronecker (posSemidef_indColCorrection hP x) x)

/-- The quantized independent coupling $\mathcal{T}$ of a column-stochastic matrix $P$ is
completely positive. -/
theorem isCompletelyPositive_quantizedCoupling_independentCoupling [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsColStochastic P) (π : Ω → ℝ) :
    Matrix.IsCompletelyPositive (quantizedCoupling (independentCoupling P) π) :=
  isCompletelyPositive_quantizedCoupling_of_rawCouplingDual
    (isMarkovCoupling_independentCoupling hP).symm
    (isCompletelyPositive_rawCouplingDual_independentCoupling hP) π

/-- The quantized independent coupling $\mathcal{T}$ of a column-stochastic matrix $P$ with
strictly positive stationary distribution $\pi$ is a quantum channel (`Matrix.IsCPTP`). -/
theorem isCPTP_quantizedCoupling_independentCoupling [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} (hP : IsColStochastic P) (hπ : IsColStationary P π)
    (hπ_pos : IsPositiveProbDist π) :
    Matrix.IsCPTP (quantizedCoupling (independentCoupling P) π) :=
  (Matrix.isCPTP_def _).mpr ⟨isCompletelyPositive_quantizedCoupling_independentCoupling hP π,
    (Matrix.isTracePreserving_def _).mpr
      (trace_quantizedCoupling (isMarkovCoupling_independentCoupling hP) hπ hπ_pos)⟩

/-- The Kraus operator
$T_r = \sqrt{\Pr(r)} \sum_{x \in \Omega} D^{1/2} |x\rangle\langle f(x, r)| D^{-1/2}$
of the quantized grand coupling associated to $(f, \mathrm{prob})$ and $\pi$. -/
noncomputable def grandKraus {R : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : Ω → R → Ω) (prob : R → ℝ) (π : Ω → ℝ) (r : R) : Matrix Ω Ω ℂ :=
  (√(prob r) : ℂ) •
    ∑ x : Ω, stationarySqrtDiag π * Matrix.single x (f x r) (1 : ℂ) * stationaryInvSqrtDiag π

/-- Definitional unfolding of `grandKraus`. -/
lemma grandKraus_def {R : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : Ω → R → Ω) (prob : R → ℝ) (π : Ω → ℝ) (r : R) :
    grandKraus f prob π r =
      (√(prob r) : ℂ) •
        ∑ x : Ω,
          stationarySqrtDiag π * Matrix.single x (f x r) (1 : ℂ) * stationaryInvSqrtDiag π := rfl

/-- Entrywise evaluation of `grandKraus`:
$(T_r)_{x, y} = \sqrt{\Pr(r)}\sqrt{\pi_x}(\sqrt{\pi_y})^{-1}$ if $f(x, r) = y$, and $0$
otherwise. -/
@[simp, grind =]
lemma grandKraus_apply {R : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : Ω → R → Ω) (prob : R → ℝ) (π : Ω → ℝ) (r : R) (x y : Ω) :
    grandKraus f prob π r x y =
      if f x r = y then (√(prob r) : ℂ) * (√(π x) : ℂ) * ((√(π y))⁻¹ : ℂ) else 0 := by
  rw [grandKraus, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hterm : ∀ z : Ω,
      (stationarySqrtDiag π * Matrix.single z (f z r) (1 : ℂ) * stationaryInvSqrtDiag π) x y =
        if z = x ∧ f z r = y then (√(π x) : ℂ) * ((√(π y))⁻¹ : ℂ) else 0 := fun z ↦ by
    rw [stationarySqrtDiag_def, stationaryInvSqrtDiag_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    simp only [Matrix.single, of_apply]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (fun hx ↦ absurd (mem_univ x) hx)]
  simp only [true_and]
  split_ifs <;> ring

/-- Expansion of $\mathcal{C}^*(A)$ for the grand coupling:
$\mathcal{C}^*(A) = \sum_{r \in \mathcal{R}} \Pr(r) \sum_{x, y \in \Omega}
|f(x, r)\rangle\langle x| A |y\rangle\langle f(y, r)|$. -/
theorem rawCouplingDual_grandCoupling {R : Type*} [Fintype R] [Fintype Ω] [DecidableEq Ω]
    (f : Ω → R → Ω) (prob : R → ℝ) (A : Matrix Ω Ω ℂ) :
    rawCouplingDual (grandCoupling f prob) A =
      ∑ r : R, (prob r : ℂ) •
        ∑ x : Ω, ∑ y : Ω,
          Matrix.single (f x r) x (1 : ℂ) * A * Matrix.single y (f y r) (1 : ℂ) := by
  ext x' y'
  rw [rawCouplingDual_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, Matrix.sum_apply, single_mul_mul_single_apply, smul_eq_mul,
    grandCoupling_apply, sum_filter, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_zero, sum_mul, mul_sum]
  have hL : ∀ x : Ω,
      (∑ y : Ω, ∑ r : R,
        (if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) * A x y) =
      ∑ r : R, ∑ y : Ω,
        (if f x r = x' ∧ f y r = y' then (prob r : ℂ) * A x y else 0) := fun x ↦ by
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  simp_rw [hL]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x' = f x r <;> by_cases hy : y' = f y r <;> simp [hx, hy, eq_comm]

/-- Kraus representation of the quantized grand coupling:
$\mathcal{T}(\rho) = \sum_{r \in \mathcal{R}} T_r \rho T_r^\dagger$. -/
theorem quantizedCoupling_grandCoupling_eq_sum_kraus {R : Type*} [Fintype R]
    [Fintype Ω] [DecidableEq Ω] (f : Ω → R → Ω) {prob : R → ℝ}
    (hprob : ∀ r, 0 ≤ prob r) (π : Ω → ℝ) (ρ : Matrix Ω Ω ℂ) :
    quantizedCoupling (grandCoupling f prob) π ρ =
      ∑ r : R, grandKraus f prob π r * ρ * (grandKraus f prob π r)ᴴ := by
  ext x y
  rw [quantizedCoupling_apply, stationarySqrtDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    rawCouplingMap_apply_of_symm
      (by intro x' y' u v; simp [grandCoupling_apply, and_comm])]
  simp_rw [stationaryInvSqrtDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    grandCoupling_apply, sum_filter, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_zero]
  rw [Matrix.sum_apply]
  have hkraus : ∀ r : R,
      (grandKraus f prob π r * ρ * (grandKraus f prob π r)ᴴ) x y =
        ∑ x' : Ω, ∑ y' : Ω,
          (if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
            ((√(π x) : ℂ) * (((√(π x'))⁻¹ : ℂ) * ρ x' y' * ((√(π y'))⁻¹ : ℂ)) *
              (√(π y) : ℂ)) := fun r ↦ by
    simp only [Matrix.mul_apply, conjTranspose_apply, grandKraus_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x' _ ↦ sum_congr rfl fun y' _ ↦ ?_
    have hpr : (√(prob r) : ℂ) * (√(prob r) : ℂ) = (prob r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hprob r)
    by_cases hx : f x r = x' <;> by_cases hy : f y r = y'
    · simp only [hx, hy, and_self, ↓reduceIte, RCLike.star_def, map_mul, Complex.conj_ofReal,
        map_inv₀]
      calc
        (√(prob r) : ℂ) * (√(π x) : ℂ) * ((√(π x'))⁻¹ : ℂ) * ρ x' y' *
            ((√(prob r) : ℂ) * (√(π y) : ℂ) * ((√(π y'))⁻¹ : ℂ))
            = ((√(prob r) : ℂ) * (√(prob r) : ℂ)) *
              ((√(π x) : ℂ) * (((√(π x'))⁻¹ : ℂ) * ρ x' y' * ((√(π y'))⁻¹ : ℂ)) *
                (√(π y) : ℂ)) := by ring
        _ = (prob r : ℂ) *
              ((√(π x) : ℂ) * (((√(π x'))⁻¹ : ℂ) * ρ x' y' * ((√(π y'))⁻¹ : ℂ)) *
                (√(π y) : ℂ)) := by rw [hpr]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  simp_rw [hkraus]
  have hL :
      (√(π x) : ℂ) *
          (∑ x' : Ω, ∑ y' : Ω,
            (∑ r : R, if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
              (((√(π x'))⁻¹ : ℂ) * ρ x' y' * ((√(π y'))⁻¹ : ℂ))) *
          (√(π y) : ℂ) =
      ∑ x' : Ω, ∑ y' : Ω, ∑ r : R,
        (if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
          ((√(π x) : ℂ) * (((√(π x'))⁻¹ : ℂ) * ρ x' y' * ((√(π y'))⁻¹ : ℂ)) *
            (√(π y) : ℂ)) := by
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun x' _ ↦ ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun y' _ ↦ ?_
    rw [sum_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun r _ ↦ by ring
  rw [hL]
  have hswap : ∀ x' : Ω,
      (∑ y' : Ω, ∑ r : R,
        (if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
          ((√(π x) : ℂ) * (((√(π x'))⁻¹ : ℂ) * ρ x' y' * ((√(π y'))⁻¹ : ℂ)) *
            (√(π y) : ℂ))) =
      ∑ r : R, ∑ y' : Ω,
        (if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
          ((√(π x) : ℂ) * (((√(π x'))⁻¹ : ℂ) * ρ x' y' * ((√(π y'))⁻¹ : ℂ)) *
            (√(π y) : ℂ)) := fun _ ↦ sum_comm
  simp_rw [hswap]
  exact sum_comm

/-- Dual Kraus representation of the dual quantized grand coupling:
$\mathcal{T}^*(A) = \sum_{r \in \mathcal{R}} T_r^\dagger A T_r$. -/
theorem quantizedCouplingDual_grandCoupling_eq_sum_kraus {R : Type*} [Fintype R]
    [Fintype Ω] [DecidableEq Ω] (f : Ω → R → Ω) {prob : R → ℝ}
    (hprob : ∀ r, 0 ≤ prob r) (π : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    quantizedCouplingDual (grandCoupling f prob) π A =
      ∑ r : R, (grandKraus f prob π r)ᴴ * A * grandKraus f prob π r := by
  ext x' y'
  rw [quantizedCouplingDual_apply, stationaryInvSqrtDiag_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, rawCouplingDual_apply]
  simp_rw [stationarySqrtDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    grandCoupling_apply, sum_filter, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_zero]
  rw [Matrix.sum_apply]
  have hkraus : ∀ r : R,
      ((grandKraus f prob π r)ᴴ * A * grandKraus f prob π r) x' y' =
        ∑ x : Ω, ∑ y : Ω,
          (if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
            (((√(π x'))⁻¹ : ℂ) * ((√(π x) : ℂ) * A x y * (√(π y) : ℂ)) *
              ((√(π y'))⁻¹ : ℂ)) := fun r ↦ by
    simp only [Matrix.mul_apply, conjTranspose_apply, grandKraus_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    have hpr : (√(prob r) : ℂ) * (√(prob r) : ℂ) = (prob r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hprob r)
    by_cases hx : f x r = x' <;> by_cases hy : f y r = y'
    · simp only [hx, hy, and_self, ↓reduceIte, RCLike.star_def, map_mul, Complex.conj_ofReal,
        map_inv₀]
      calc
        (√(prob r) : ℂ) * (√(π x) : ℂ) * ((√(π x'))⁻¹ : ℂ) * A x y *
            ((√(prob r) : ℂ) * (√(π y) : ℂ) * ((√(π y'))⁻¹ : ℂ))
            = ((√(prob r) : ℂ) * (√(prob r) : ℂ)) *
              (((√(π x'))⁻¹ : ℂ) * ((√(π x) : ℂ) * A x y * (√(π y) : ℂ)) *
                ((√(π y'))⁻¹ : ℂ)) := by ring
        _ = (prob r : ℂ) *
              (((√(π x'))⁻¹ : ℂ) * ((√(π x) : ℂ) * A x y * (√(π y) : ℂ)) *
                ((√(π y'))⁻¹ : ℂ)) := by rw [hpr]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  simp_rw [hkraus]
  have hL :
      ((√(π x'))⁻¹ : ℂ) *
          (∑ x : Ω, ∑ y : Ω,
            (∑ r : R, if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
              ((√(π x) : ℂ) * A x y * (√(π y) : ℂ))) *
          ((√(π y'))⁻¹ : ℂ) =
      ∑ x : Ω, ∑ y : Ω, ∑ r : R,
        (if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
          (((√(π x'))⁻¹ : ℂ) * ((√(π x) : ℂ) * A x y * (√(π y) : ℂ)) *
            ((√(π y'))⁻¹ : ℂ)) := by
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun r _ ↦ by ring
  rw [hL]
  have hswap : ∀ x : Ω,
      (∑ y : Ω, ∑ r : R,
        (if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
          (((√(π x'))⁻¹ : ℂ) * ((√(π x) : ℂ) * A x y * (√(π y) : ℂ)) *
            ((√(π y'))⁻¹ : ℂ))) =
      ∑ r : R, ∑ y : Ω,
        (if f x r = x' ∧ f y r = y' then (prob r : ℂ) else 0) *
          (((√(π x'))⁻¹ : ℂ) * ((√(π x) : ℂ) * A x y * (√(π y) : ℂ)) *
            ((√(π y'))⁻¹ : ℂ)) := fun _ ↦ sum_comm
  simp_rw [hswap]
  exact sum_comm

/-- Kraus completeness $\sum_{r \in \mathcal{R}} T_r^\dagger T_r = I$ for the quantized grand
coupling of a random mapping representation with stationary strictly positive distribution $\pi$. -/
theorem sum_conjTranspose_mul_grandKraus {R : Type*} [Fintype R] [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω} {prob : R → ℝ} {π : Ω → ℝ}
    (hf : IsRandomMappingRep P f prob) (hπ : IsColStationary P π)
    (hπ_pos : IsPositiveProbDist π) :
    ∑ r : R, (grandKraus f prob π r)ᴴ * grandKraus f prob π r = 1 := by
  have h := quantizedCouplingDual_grandCoupling_eq_sum_kraus f hf.1.nonneg π 1
  simp only [Matrix.mul_one] at h
  rw [← h]
  exact quantizedCouplingDual_one (isMarkovCoupling_grandCoupling hf) hπ hπ_pos

/-- The quantized grand coupling $\mathcal{T}$ associated to a random mapping representation is
completely positive. -/
theorem isCompletelyPositive_quantizedCoupling_grandCoupling {R : Type*} [Fintype R]
    [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω} {prob : R → ℝ}
    (hf : IsRandomMappingRep P f prob) (π : Ω → ℝ) :
    Matrix.IsCompletelyPositive (quantizedCoupling (grandCoupling f prob) π) :=
  Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose (grandKraus f prob π)
    (quantizedCoupling_grandCoupling_eq_sum_kraus f hf.1.nonneg π)

/-- The quantized grand coupling $\mathcal{T}$ of a random mapping representation of $P$ with
strictly positive stationary distribution $\pi$ is a quantum channel (`Matrix.IsCPTP`). -/
theorem isCPTP_quantizedCoupling_grandCoupling {R : Type*} [Fintype R]
    [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω} {prob : R → ℝ} {π : Ω → ℝ}
    (hf : IsRandomMappingRep P f prob) (hπ : IsColStationary P π)
    (hπ_pos : IsPositiveProbDist π) :
    Matrix.IsCPTP (quantizedCoupling (grandCoupling f prob) π) :=
  (Matrix.isCPTP_def _).mpr ⟨isCompletelyPositive_quantizedCoupling_grandCoupling hf π,
    (Matrix.isTracePreserving_def _).mpr
      (trace_quantizedCoupling (isMarkovCoupling_grandCoupling hf) hπ hπ_pos)⟩

/-- Each grand coupling Kraus operator scales the qsample state vector by $\sqrt{\Pr(r)}$:
$T_r |\sqrt{\pi}\rangle = \sqrt{\Pr(r)} |\sqrt{\pi}\rangle$. -/
lemma grandKraus_mulVec_qsampleVec {R : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : Ω → R → Ω) (prob : R → ℝ) {π : Ω → ℝ} (hπ_pos : IsPositiveProbDist π) (r : R) :
    grandKraus f prob π r *ᵥ qsampleVec π = (√(prob r) : ℂ) • qsampleVec π := by
  ext x
  simp only [mulVec, dotProduct, grandKraus_apply, qsampleVec_apply, Pi.smul_apply, smul_eq_mul,
    ite_mul, zero_mul]
  rw [sum_eq_single (f x r) (fun y _ hy ↦ by simp [hy.symm])
    (fun hfx ↦ absurd (mem_univ (f x r)) hfx)]
  have hne : (√(π (f x r)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hπ_pos.pos (f x r)))
  simp [hne]

/-- Direct Kraus fixed-point verification
$\sum_{r \in \mathcal{R}} T_r |\sqrt{\pi}\rangle\langle\sqrt{\pi}| T_r^\dagger =
|\sqrt{\pi}\rangle\langle\sqrt{\pi}|$. -/
theorem sum_grandKraus_qsampleProj_conjTranspose {R : Type*} [Fintype R]
    [Fintype Ω] [DecidableEq Ω] (f : Ω → R → Ω) {prob : R → ℝ} {π : Ω → ℝ}
    (hprob : IsProbDist prob) (hπ_pos : IsPositiveProbDist π) :
    ∑ r : R,
      grandKraus f prob π r * qsampleProj π * (grandKraus f prob π r)ᴴ = qsampleProj π := by
  have hsingle : ∀ r : R,
      grandKraus f prob π r * qsampleProj π * (grandKraus f prob π r)ᴴ =
        (prob r : ℂ) • qsampleProj π := fun r ↦ by
    ext x y
    have hL := congrFun (grandKraus_mulVec_qsampleVec f prob hπ_pos r) x
    have hR := congrFun (grandKraus_mulVec_qsampleVec f prob hπ_pos r) y
    simp only [mulVec, dotProduct, qsampleVec_apply, Pi.smul_apply, smul_eq_mul] at hL hR
    have hpr : (√(prob r) : ℂ) * (√(prob r) : ℂ) = (prob r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hprob.nonneg r)
    simp only [Matrix.mul_apply, qsampleProj_apply, conjTranspose_apply]
    have hfac :
        (∑ b : Ω, (∑ a : Ω, grandKraus f prob π r x a * ((√(π a) : ℂ) * (√(π b) : ℂ))) *
          star (grandKraus f prob π r y b)) =
        (∑ a : Ω, grandKraus f prob π r x a * (√(π a) : ℂ)) *
          star (∑ b : Ω, grandKraus f prob π r y b * (√(π b) : ℂ)) := by
      rw [star_sum, sum_mul]
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
      have hsb : star (√(π b) : ℂ) = (√(π b) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_ofReal]
      rw [star_mul', hsb]
      ring
    rw [hfac, hL, hR]
    have hsy : star ((√(prob r) : ℂ) * (√(π y) : ℂ)) = (√(prob r) : ℂ) * (√(π y) : ℂ) := by
      rw [star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [hsy]
    calc
      (√(prob r) : ℂ) * (√(π x) : ℂ) * ((√(prob r) : ℂ) * (√(π y) : ℂ))
          = ((√(prob r) : ℂ) * (√(prob r) : ℂ)) * ((√(π x) : ℂ) * (√(π y) : ℂ)) := by ring
      _ = ((prob r : ℂ) • qsampleProj π) x y := by rw [hpr]; simp [qsampleProj_apply]
  simp_rw [hsingle, ← sum_smul, ← Complex.ofReal_sum, hprob.sum_eq_one, Complex.ofReal_one,
    one_smul]

/-! ### 3. Appendix: Non-completely-positive coupling counterexample on the 3-cycle -/

/-- The lazy unbiased random walk transition matrix on the $n$-cycle
$\mathbb{Z}_n = \mathrm{ZMod}\,n$:
from state $x$, the walk stays at $x$ with probability $1/2$, moves to $x + 1$ with probability
$1/4$, and moves to $x - 1$ with probability $1/4$. -/
noncomputable def cycleLazyWalk (n : ℕ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun x' x ↦
    (if x' = x then (1 / 2 : ℝ) else 0) +
    (if x' = x + 1 then (1 / 4 : ℝ) else 0) +
    (if x' = x - 1 then (1 / 4 : ℝ) else 0)

/-- Entrywise evaluation of `cycleLazyWalk`. -/
@[simp, grind =]
lemma cycleLazyWalk_apply (n : ℕ) (x' x : ZMod n) :
    cycleLazyWalk n x' x =
      (if x' = x then (1 / 2 : ℝ) else 0) +
      (if x' = x + 1 then (1 / 4 : ℝ) else 0) +
      (if x' = x - 1 then (1 / 4 : ℝ) else 0) := rfl

/-- The lazy unbiased random walk on $\mathrm{ZMod}\,n$ is column-stochastic for every $n \ge 1$. -/
theorem isColStochastic_cycleLazyWalk (n : ℕ) [NeZero n] :
    IsColStochastic (cycleLazyWalk n) := by
  refine ⟨fun x' x ↦ ?_, fun x ↦ ?_⟩
  · rw [cycleLazyWalk_apply]; split_ifs <;> norm_num
  · simp_rw [cycleLazyWalk_apply, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    norm_num

/-- The lazy unbiased random walk on the $3$-cycle $\mathrm{ZMod}\,3$ is column-stochastic. -/
theorem isColStochastic_cycleLazyWalk_three :
    IsColStochastic (cycleLazyWalk 3) :=
  isColStochastic_cycleLazyWalk 3

/-- The uniform distribution $\pi(x) = 1/3$ on $\mathrm{ZMod}\,3$ is a strictly positive
probability distribution. -/
lemma isPositiveProbDist_uniformZModThree :
    IsPositiveProbDist (fun _ : ZMod 3 ↦ (1 / 3 : ℝ)) :=
  ⟨⟨fun _ ↦ by norm_num, by simp⟩, fun _ ↦ by norm_num⟩

/-- The uniform distribution $\pi(x) = 1/3$ is stationary for `cycleLazyWalk 3`. -/
lemma isColStationary_cycleLazyWalk_three :
    IsColStationary (cycleLazyWalk 3) (fun _ : ZMod 3 ↦ (1 / 3 : ℝ)) := by
  ext x'
  simp only [mulVec, dotProduct, cycleLazyWalk_apply, add_mul, sum_add_distrib]
  have h1 : ∑ x : ZMod 3, (if x' = x then (1 / 2 : ℝ) else 0) * (1 / 3 : ℝ) = 1 / 6 := by
    simp [sum_ite_eq]; norm_num
  have h2 : ∑ x : ZMod 3, (if x' = x + 1 then (1 / 4 : ℝ) else 0) * (1 / 3 : ℝ) = 1 / 12 := by
    rw [sum_eq_single (x' - 1) (fun x _ hx ↦ by
      have : x' ≠ x + 1 := fun h ↦ hx (by linear_combination -h)
      simp [this]) (fun h ↦ absurd (mem_univ _) h)]
    simp; norm_num
  have h3 : ∑ x : ZMod 3, (if x' = x - 1 then (1 / 4 : ℝ) else 0) * (1 / 3 : ℝ) = 1 / 12 := by
    rw [sum_eq_single (x' + 1) (fun x _ hx ↦ by
      have : x' ≠ x - 1 := fun h ↦ hx (by linear_combination -h)
      simp [this]) (fun h ↦ absurd (mem_univ _) h)]
    simp; norm_num
  rw [h1, h2, h3]; norm_num

/-- The non-simultaneous two-particle coupling on the $n$-cycle $\mathrm{ZMod}\,n$:
when $x \ne y$, a fair coin selects one of the two particles to jump by $\pm 1$ with equal
probability $1/2$ while the other particle stays fixed; once $x = y$, the two particles move
identically according to `cycleLazyWalk n`. -/
noncomputable def cycleNonSimCoupling (n : ℕ) :
    Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ :=
  Matrix.of fun (x', y') (x, y) ↦
    if x = y then
      if x' = y' then cycleLazyWalk n x' x else 0
    else
      (if x' = x + 1 ∧ y' = y then (1 / 4 : ℝ) else 0) +
      (if x' = x - 1 ∧ y' = y then (1 / 4 : ℝ) else 0) +
      (if x' = x ∧ y' = y + 1 then (1 / 4 : ℝ) else 0) +
      (if x' = x ∧ y' = y - 1 then (1 / 4 : ℝ) else 0)

/-- Entrywise evaluation of `cycleNonSimCoupling`. -/
@[simp, grind =]
lemma cycleNonSimCoupling_apply (n : ℕ) (x' y' x y : ZMod n) :
    cycleNonSimCoupling n (x', y') (x, y) =
      if x = y then
        if x' = y' then cycleLazyWalk n x' x else 0
      else
        (if x' = x + 1 ∧ y' = y then (1 / 4 : ℝ) else 0) +
        (if x' = x - 1 ∧ y' = y then (1 / 4 : ℝ) else 0) +
        (if x' = x ∧ y' = y + 1 then (1 / 4 : ℝ) else 0) +
        (if x' = x ∧ y' = y - 1 then (1 / 4 : ℝ) else 0) := rfl

/-- The non-simultaneous two-particle coupling `cycleNonSimCoupling n` is a valid classical Markov
chain coupling of `cycleLazyWalk n` for every $n \ge 1$. -/
theorem isMarkovCoupling_cycleNonSimCoupling (n : ℕ) [NeZero n] :
    IsMarkovCoupling (cycleLazyWalk n) (cycleNonSimCoupling n) where
  nonneg := fun ⟨x', y'⟩ ⟨x, y⟩ ↦ by
    rw [cycleNonSimCoupling_apply]
    by_cases hxy : x = y
    · by_cases hxy' : x' = y'
      · subst hxy hxy'
        simp only [↓reduceIte]
        exact (isColStochastic_cycleLazyWalk n).nonneg x' x
      · simp [hxy, hxy']
    · simp only [hxy, ↓reduceIte]
      positivity
  marginal_fst x' x y := by
    simp only [cycleNonSimCoupling_apply]
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · simp only [hxy, ↓reduceIte, sum_add_distrib, ite_and]
      simp only [cycleLazyWalk_apply]
      split_ifs <;> norm_num
  marginal_snd y' x y := by
    simp only [cycleNonSimCoupling_apply]
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · simp only [hxy, ↓reduceIte, sum_add_distrib, ite_and]
      have hsum : ∀ (c : ZMod n) (v : ℝ),
          ∑ x' : ZMod n, (if x' = c then if y' = y then v else 0 else 0) =
            if y' = y then v else 0 := fun c v ↦ by
        rw [sum_ite_eq' univ c]; simp
      rw [hsum (x + 1), hsum (x - 1)]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte, cycleLazyWalk_apply]
      split_ifs <;> norm_num
  diag_eq x' x := by simp
  diag_offDiag_eq_zero x' y' x hne := by simp [hne]
  symm x' y' x y := by
    simp only [cycleNonSimCoupling_apply]
    rcases eq_or_ne x y with rfl | hxy
    · simp only [↓reduceIte]
      rcases eq_or_ne x' y' with rfl | hxy'
      · simp
      · simp [hxy', hxy'.symm]
    · have hyx : y ≠ x := hxy.symm
      simp only [hxy, hyx, ↓reduceIte]
      split_ifs <;> grind

/-- On the $3$-cycle $\mathrm{ZMod}\,3$, `cycleNonSimCoupling 3` is a valid classical Markov chain
coupling of `cycleLazyWalk 3`. -/
theorem isMarkovCoupling_cycleNonSimCoupling_three :
    IsMarkovCoupling (cycleLazyWalk 3) (cycleNonSimCoupling 3) :=
  isMarkovCoupling_cycleNonSimCoupling 3

/-- Test vector $v : \mathrm{ZMod}\,3 \times \mathrm{ZMod}\,3 \to \mathbb{C}$ witnessing a
negative Rayleigh quotient for $J(\mathcal{C}^*_3)$. -/
def cycleThreeNegVec (p : ZMod 3 × ZMod 3) : ℂ :=
  match p.1.val, p.2.val with
  | 0, 0 => -1
  | 1, 1 => -1
  | 2, 0 => 1
  | 2, 1 => 1
  | _, _ => 0

/-- The quadratic form $\langle v | J(\mathcal{C}^*_3) | v \rangle$ at `cycleThreeNegVec` equals
$-1/2 < 0$. -/
lemma dotProduct_choiMatrix_cycleNonSimCoupling_three_negVec :
    star cycleThreeNegVec ⬝ᵥ
      (choiMatrix (rawCouplingDual (cycleNonSimCoupling 3)) *ᵥ
        cycleThreeNegVec) = (-1 / 2 : ℂ) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply,
    choiMatrix_rawCouplingDual_apply]
  have hsum3 : ∀ f : ZMod 3 → ℂ, ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 :=
    fun f ↦ Fin.sum_univ_three f
  have hv00 : cycleThreeNegVec (0, 0) = -1 := rfl
  have hv11 : cycleThreeNegVec (1, 1) = -1 := rfl
  have hv20 : cycleThreeNegVec (2, 0) = 1 := rfl
  have hv21 : cycleThreeNegVec (2, 1) = 1 := rfl
  have hv01 : cycleThreeNegVec (0, 1) = 0 := rfl
  have hv02 : cycleThreeNegVec (0, 2) = 0 := rfl
  have hv10 : cycleThreeNegVec (1, 0) = 0 := rfl
  have hv12 : cycleThreeNegVec (1, 2) = 0 := rfl
  have hv22 : cycleThreeNegVec (2, 2) = 0 := rfl
  have harith : (0 : ZMod 3) + 1 = 1 ∧ (0 : ZMod 3) - 1 = 2 ∧
      (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 ∧
      (2 : ZMod 3) + 1 = 0 ∧ (2 : ZMod 3) - 1 = 1 := by decide
  have hne : (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 ∧
      (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide
  simp_rw [hsum3]
  simp only [hv00, hv11, hv20, hv21, hv01, hv02, hv10, hv12, hv22, RCLike.star_def, map_neg,
    map_one, star_zero, zero_mul, add_zero, zero_add, mul_zero,
    cycleNonSimCoupling_apply, cycleLazyWalk_apply, harith, hne, ↓reduceIte]
  norm_num

/-- The dual raw coupling map $\mathcal{C}^*_3$ of `cycleNonSimCoupling 3` on the $3$-cycle is
not completely positive. -/
theorem not_isCompletelyPositive_rawCouplingDual_cycleNonSimCoupling_three :
    ¬ Matrix.IsCompletelyPositive (rawCouplingDual (cycleNonSimCoupling 3)) := by
  intro hCP
  have hPSD : (choiMatrix (rawCouplingDual (cycleNonSimCoupling 3))).PosSemidef := by
    rw [choiMatrix_def]
    exact (Matrix.isCompletelyPositive_iff_posSemidef _).mp hCP
  have hnonneg := hPSD.dotProduct_mulVec_nonneg cycleThreeNegVec
  rw [dotProduct_choiMatrix_cycleNonSimCoupling_three_negVec] at hnonneg
  have hre : (0 : ℝ) ≤ RCLike.re (-1 / 2 : ℂ) := (Complex.nonneg_iff.mp hnonneg).1
  norm_num at hre

/-- The quantized coupling $\mathcal{T}$ of `cycleNonSimCoupling 3` on the $3$-cycle with the
uniform stationary distribution $\pi(x) = 1/3$ is not completely positive. -/
theorem not_isCompletelyPositive_quantizedCoupling_cycleNonSimCoupling_three :
    ¬ Matrix.IsCompletelyPositive
      (quantizedCoupling (cycleNonSimCoupling 3) (fun _ : ZMod 3 ↦ (1 / 3 : ℝ))) := by
  rw [isCompletelyPositive_quantizedCoupling_iff_rawCouplingDual
    isMarkovCoupling_cycleNonSimCoupling_three.symm isPositiveProbDist_uniformZModThree]
  exact not_isCompletelyPositive_rawCouplingDual_cycleNonSimCoupling_three

/-- The explicit $9 \times 9$ symmetric matrix displayed in the Appendix for $n = 3$. -/
noncomputable def appendixPrintedChoiMatrix : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i ↦ match i with
    | 0 => ![1 / 2, 0,     0,     1 / 2, 0,     1 / 2, 1 / 2, 1 / 2, 0]
    | 1 => ![0,     1 / 4, 0,     0,     1 / 2, 0,     0,     0,     1 / 2]
    | 2 => ![0,     0,     1 / 4, 0,     1 / 2, 0,     0,     0,     1 / 2]
    | 3 => ![1 / 2, 0,     0,     1 / 4, 0,     0,     0,     0,     1 / 2]
    | 4 => ![0,     1 / 2, 1 / 2, 0,     1 / 2, 0,     1 / 2, 1 / 2, 0]
    | 5 => ![1 / 2, 0,     0,     0,     0,     1 / 4, 0,     0,     1 / 2]
    | 6 => ![1 / 2, 0,     0,     0,     1 / 2, 0,     1 / 4, 0,     0]
    | 7 => ![1 / 2, 0,     0,     0,     1 / 2, 0,     0,     1 / 4, 0]
    | 8 => ![0,     1 / 2, 1 / 2, 1 / 2, 0,     1 / 2, 0,     0,     1 / 2]

/-- Test vector $w \in \mathbb{R}^9$ witnessing a negative quadratic form for
`appendixPrintedChoiMatrix`. -/
def appendixPrintedNegVec : Fin 9 → ℝ := ![-1, 0, 0, 0, -1, 0, 1, 1, 0]

/-- The quadratic form of `appendixPrintedChoiMatrix` at `appendixPrintedNegVec` is $-5/2 < 0$. -/
lemma dotProduct_appendixPrintedChoiMatrix_negVec :
    star appendixPrintedNegVec ⬝ᵥ (appendixPrintedChoiMatrix *ᵥ appendixPrintedNegVec) =
      (-5 / 2 : ℝ) := by
  simp [appendixPrintedChoiMatrix, appendixPrintedNegVec, dotProduct, mulVec, Fin.sum_univ_succ]
  norm_num

/-- The explicit $9 \times 9$ matrix `appendixPrintedChoiMatrix` is not positive semidefinite. -/
theorem not_posSemidef_appendixPrintedChoiMatrix :
    ¬ appendixPrintedChoiMatrix.PosSemidef := by
  intro hPSD
  have hnonneg := hPSD.dotProduct_mulVec_nonneg appendixPrintedNegVec
  rw [dotProduct_appendixPrintedChoiMatrix_negVec] at hnonneg
  linarith

/-- Entry $((0,0),(1,0))$ (row $0$, column $3$ in row-major $\mathbb{Z}_3 \times \mathbb{Z}_3$
ordering) of the true Choi matrix $J(\mathcal{C}^*_3)$ equals $1/4$, whereas the matrix displayed
in Eq. (85) prints $1/2$ at entry $(0, 3)$ (and at all off-diagonal $x \ne y$ neighbor pairs). -/
theorem choiMatrix_rawCouplingDual_cycleNonSimCoupling_three_ne_printed :
    choiMatrix (rawCouplingDual (cycleNonSimCoupling 3)) (0, 0) (1, 0) =
        (1 / 4 : ℂ) ∧
      appendixPrintedChoiMatrix 0 3 = (1 / 2 : ℝ) := by
  constructor
  · rw [choiMatrix_rawCouplingDual_apply, cycleNonSimCoupling_apply]
    have h01 : (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) + 1 = 1 ∧ (0 : ZMod 3) - 1 = 2 ∧
        (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 ∧
        (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 0 := by decide
    simp only [h01, ↓reduceIte, and_false, and_self, add_zero, zero_add]
    norm_num
  · norm_num [appendixPrintedChoiMatrix]

end Papers.arxiv_2504_02651
