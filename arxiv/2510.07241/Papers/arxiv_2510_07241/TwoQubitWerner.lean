module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayan S Iyer, Shraddha Sharma,
   "Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit bounds",
   arXiv:2510.07241 (v1), https://arxiv.org/abs/2510.07241v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07241.Defs
public import Papers.arxiv_2510_07241.HorodeckiFEF

/-!
# Section 3.1 & Appendices A.1, B.1–B.2: Two-Qubit Werner States

This module formalizes Section 3.1 (two-qubit Werner states eqs. 22–24, Theorem 1 eq. 25,
Corollary 1.1 eqs. 26–27, Exception Region 1 eq. 28, and Theorem 2 eq. 29) together with
Appendices A.1 and B.1–B.2 for Narayan S Iyer and Shraddha Sharma,
*Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit bounds*,
`arXiv:2510.07241v1` (`sn-article.tex`).

## Main definitions and results

1. **Section 3.1 & Appendix A.1 (`sn-article.tex:320-354`, `681-732`)**:
   - `twoQubitWerner`: the two-qubit Werner family
     $\rho_2^{\mathrm{wer}}(p) = \frac{1}{4}\bigl(I_4 - \sum_{i=1}^3 p\,\sigma_i \otimes
     \sigma_i\bigr)$, its Bloch–Fano representation (`twoQubitWerner_eq_blochFanoTwoQubit`),
     correlation tensor (`correlationTensor_twoQubitWerner`), and explicit $4 \times 4$ matrix
     representation (`twoQubitWerner_apply`, `twoQubitWerner_submatrix_finProdFinEquiv`).
   - `twoQubitWernerSingletEig`, `twoQubitWernerTripletEig`, `twoQubitWernerMinEig`,
     `twoQubitWernerDiag`, and `wernerBellUnitary`: explicit unitary diagonalization in the Bell
     basis, positivity and density-matrix characterization $p \in [-1/3, 1]$, reduced states,
     closed-form $\alpha$-QKE, $\alpha$-CQKE, Kaniadakis mutual information, and fully entangled
     fraction $FEF(\rho_2^{\mathrm{wer}}(p)) = \frac{1 + 3p}{4}$ on $p \in [0, 1]$.
2. **Theorem 1 (`sn-article.tex:355-372`, eq. 25)**:
   - `theorem1_twoQubitWerner_fef_bound` and the joint rational intended-domain witness
     `condKaniadakisEntropy_twoQubitWerner_2145_div_2401_neg` at $p = 2145 / 2401$ and
     $\alpha = 1 / 2$.
3. **Corollary 1.1 (`sn-article.tex:373-390`, eqs. 26–27)**:
   - `exists_twoQubitWerner_counterexample_corollary1_1_upper_to_le`: genuine Werner-state
     counterexample refuting the mismatched upper-bound hypothesis with upper-bound conclusion.
   - `corollary1_1_twoQubitWerner_of_ge` (`_le_iff`) and `corollary1_1_twoQubitWerner_of_le`
     (`_ge_iff`), together with the joint witness at $p = 2145 / 2401$, $\alpha = 1 / 2$,
     $\varepsilon = 1 / 10$.
4. **Exception Region 1, Appendices B.1–B.2, and Theorem 2 (`sn-article.tex:392-420`,
   `821-871`, eqs. 28–29)**:
   - `exists_kaniadakisCritPoint_gt_367_div_1000`: exact rational counterexample
     ($\alpha = 1/20$) refuting the Appendix B.1 claim $\hat{f}(\alpha) \le 0.367$.
   - `exceptionRegion1Literal` and `exceptionRegion1`, with emptiness proofs on
     $\alpha \in (0, 1)$ and the low-FEF kernel comparison
     `kaniadakisKernel_half_lt_of_notMem_exceptionRegion1`.
   - `counterexample_theorem2_twoQubitWerner`: genuine-carrier counterexample at
     $p = 2145 / 2401$, $\alpha = 1 / 2$ satisfying all hypotheses of Theorem 2 while being
     teleportation-useful.
   - `theorem2_repaired_twoQubitWerner_isTeleportationUseful`,
     `theorem2_repaired_twoQubitWerner_kernel_lt_half`,
     `condKaniadakisEntropy_twoQubitWerner_pos_of_not_isTeleportationUseful`, and
     `theorem2_proof_contrapositive_twoQubitWerner`: sharp repaired implications showing that
     negative $\alpha$-CQKE unconditionally certifies teleportation usefulness on $p \in [0, 1]$.

All results in this module depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07241

open scoped BigOperators ComplexOrder Kronecker Matrix

/-! ### 1. Two-Qubit Werner State, Bell-Basis Diagonalization, Entropies, and FEF -/

/-- Two-qubit Werner matrix $\rho_2^{\mathrm{wer}}(p) = \frac{1}{4}\bigl(I_4 -
\sum_{i=0}^2 p\,(\sigma_i \otimes \sigma_i)\bigr)$ parameterized by $p \in \mathbb{R}$. -/
def twoQubitWerner (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (4 : ℂ)⁻¹ •
    ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
      ∑ i : Fin 3, (p : ℂ) • (pauliBasis i ⊗ₖ pauliBasis i))

/-- Definitional expansion of `twoQubitWerner`. -/
theorem twoQubitWerner_def (p : ℝ) :
    twoQubitWerner p =
      (4 : ℂ)⁻¹ •
        ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          ∑ i : Fin 3, (p : ℂ) • (pauliBasis i ⊗ₖ pauliBasis i)) := by rfl

/-- Bloch–Fano representation of `twoQubitWerner p` with vanishing local Bloch vectors and scalar
correlation tensor $-p I_3$. -/
theorem twoQubitWerner_eq_blochFanoTwoQubit (p : ℝ) :
    twoQubitWerner p = blochFanoTwoQubit 0 0 (-(p • 1)) := by
  rw [twoQubitWerner_def, blochFanoTwoQubit_def]
  simp only [map_zero, Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero]
  congr 1; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij; simp [hij.symm]
  · simp

/-- Alice's reduced Bloch vector vanishes on `twoQubitWerner p`. -/
@[simp, grind =]
theorem blochVecA_twoQubitWerner (p : ℝ) : blochVecA (twoQubitWerner p) = 0 := by
  rw [twoQubitWerner_eq_blochFanoTwoQubit, blochVecA_blochFanoTwoQubit]

/-- Bob's reduced Bloch vector vanishes on `twoQubitWerner p`. -/
@[simp, grind =]
theorem blochVecB_twoQubitWerner (p : ℝ) : blochVecB (twoQubitWerner p) = 0 := by
  rw [twoQubitWerner_eq_blochFanoTwoQubit, blochVecB_blochFanoTwoQubit]

/-- The correlation tensor of `twoQubitWerner p` equals $-p I_3$. -/
@[simp, grind =]
theorem correlationTensor_twoQubitWerner (p : ℝ) :
    correlationTensor (twoQubitWerner p) = -(p • 1) := by
  rw [twoQubitWerner_eq_blochFanoTwoQubit, correlationTensor_blochFanoTwoQubit]

/-- Computational-basis matrix entries of `twoQubitWerner p`. -/
theorem twoQubitWerner_apply (p : ℝ) (r s : Fin 2 × Fin 2) :
    twoQubitWerner p r s =
      match r, s with
      | (0, 0), (0, 0) | (1, 1), (1, 1) => (1 - (p : ℂ)) / 4
      | (0, 1), (0, 1) | (1, 0), (1, 0) => (1 + (p : ℂ)) / 4
      | (0, 1), (1, 0) | (1, 0), (0, 1) => -(p : ℂ) / 2
      | _, _ => 0 := by
  rcases r with ⟨r₁, r₂⟩; rcases s with ⟨s₁, s₂⟩
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases s₁ <;> fin_cases s₂ <;>
    simp [twoQubitWerner_def, Fin.sum_univ_three, pauliBasis_zero, pauliBasis_one,
      pauliBasis_two] <;> ring

/-- Explicit $4 \times 4$ matrix form of `twoQubitWerner p` in lexicographic computational basis
order `(0, 0), (0, 1), (1, 0), (1, 1)`. -/
theorem twoQubitWerner_submatrix_finProdFinEquiv (p : ℝ) :
    (twoQubitWerner p).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      (4 : ℂ)⁻¹ •
        !![1 - (p : ℂ), 0, 0, 0;
           0, 1 + (p : ℂ), -2 * (p : ℂ), 0;
           0, -2 * (p : ℂ), 1 + (p : ℂ), 0;
           0, 0, 0, 1 - (p : ℂ)] := by
  have h0 : finProdFinEquiv.symm (0 : Fin 4) = ((0, 0) : Fin 2 × Fin 2) := by decide
  have h1 : finProdFinEquiv.symm (1 : Fin 4) = ((0, 1) : Fin 2 × Fin 2) := by decide
  have h2 : finProdFinEquiv.symm (2 : Fin 4) = ((1, 0) : Fin 2 × Fin 2) := by decide
  have h3 : finProdFinEquiv.symm (3 : Fin 4) = ((1, 1) : Fin 2 × Fin 2) := by decide
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, h3, twoQubitWerner_apply] <;> ring

/-- Singlet eigenvalue $\frac{1 + 3p}{4}$ of `twoQubitWerner p` (multiplicity $1$). -/
def twoQubitWernerSingletEig (p : ℝ) : ℝ := (1 + 3 * p) / 4

/-- Definitional expansion of `twoQubitWernerSingletEig`. -/
theorem twoQubitWernerSingletEig_def (p : ℝ) :
    twoQubitWernerSingletEig p = (1 + 3 * p) / 4 := by rfl

/-- Triplet eigenvalue $\frac{1 - p}{4}$ of `twoQubitWerner p` (multiplicity $3$). -/
def twoQubitWernerTripletEig (p : ℝ) : ℝ := (1 - p) / 4

/-- Definitional expansion of `twoQubitWernerTripletEig`. -/
theorem twoQubitWernerTripletEig_def (p : ℝ) :
    twoQubitWernerTripletEig p = (1 - p) / 4 := by rfl

/-- Minimum eigenvalue $\delta(p) = \min\bigl\{\frac{1 + 3p}{4}, \frac{1 - p}{4}\bigr\}$ of
`twoQubitWerner p`. -/
def twoQubitWernerMinEig (p : ℝ) : ℝ :=
  min (twoQubitWernerSingletEig p) (twoQubitWernerTripletEig p)

/-- Definitional expansion of `twoQubitWernerMinEig`. -/
theorem twoQubitWernerMinEig_def (p : ℝ) :
    twoQubitWernerMinEig p =
      min (twoQubitWernerSingletEig p) (twoQubitWernerTripletEig p) := by rfl

/-- For $p \ge 0$, the minimum eigenvalue of `twoQubitWerner p` equals $\frac{1 - p}{4}$. -/
@[simp, grind =]
theorem twoQubitWernerMinEig_of_nonneg {p : ℝ} (hp : 0 ≤ p) :
    twoQubitWernerMinEig p = (1 - p) / 4 := by
  rw [twoQubitWernerMinEig_def, twoQubitWernerSingletEig_def, twoQubitWernerTripletEig_def,
    min_eq_right]
  linarith

/-- Bell-basis eigenvalue assignment of `twoQubitWerner p`, sending `(0, 0)` to the singlet
eigenvalue $\frac{1 + 3p}{4}$ and the three remaining Bell indices to $\frac{1 - p}{4}$. -/
def twoQubitWernerDiag (p : ℝ) (ij : Fin 2 × Fin 2) : ℝ :=
  if ij = (0, 0) then twoQubitWernerSingletEig p else twoQubitWernerTripletEig p

/-- Definitional expansion of `twoQubitWernerDiag`. -/
theorem twoQubitWernerDiag_def (p : ℝ) :
    twoQubitWernerDiag p = fun ij ↦
      if ij = (0, 0) then twoQubitWernerSingletEig p else twoQubitWernerTripletEig p := by rfl

/-- Componentwise evaluation of `twoQubitWernerDiag`. -/
@[simp, grind =]
theorem twoQubitWernerDiag_apply (p : ℝ) (ij : Fin 2 × Fin 2) :
    twoQubitWernerDiag p ij =
      if ij = (0, 0) then twoQubitWernerSingletEig p else twoQubitWernerTripletEig p := by rfl

private def wernerBellSignMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun (r s : Fin 2 × Fin 2) ↦
    match r, s with
    | (0, 0), (0, 1) | (0, 1), (0, 1) | (0, 1), (1, 0)
    | (1, 0), (0, 0) | (1, 0), (1, 1) | (1, 1), (0, 0) => 1
    | (0, 0), (1, 0) | (1, 1), (1, 1) => -1
    | _, _ => 0

/-- Unitary change-of-basis matrix into the Bell basis $\{|\Psi^-\rangle, |\Psi^+\rangle,
|\Phi^+\rangle, |\Phi^-\rangle\}$ that simultaneously diagonalizes every `twoQubitWerner p`. -/
def wernerBellUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • wernerBellSignMatrix

/-- Definitional expansion of `wernerBellUnitary`. -/
theorem wernerBellUnitary_def :
    wernerBellUnitary =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        Matrix.of fun (r s : Fin 2 × Fin 2) ↦
          match r, s with
          | (0, 0), (0, 1) | (0, 1), (0, 1) | (0, 1), (1, 0)
          | (1, 0), (0, 0) | (1, 0), (1, 1) | (1, 1), (0, 0) => (1 : ℂ)
          | (0, 0), (1, 0) | (1, 1), (1, 1) => -1
          | _, _ => 0 := by rfl

private lemma inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have h : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  simpa using congrArg Complex.ofReal h

/-- `wernerBellUnitary` satisfies $W^* W = I_4$. -/
@[simp, grind =]
theorem wernerBellUnitary_conjTranspose_mul_self :
    wernerBellUnitaryᴴ * wernerBellUnitary = 1 := by
  have hB : wernerBellSignMatrixᴴ * wernerBellSignMatrix = (2 : ℂ) • 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [wernerBellSignMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  rw [wernerBellUnitary, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv,
    inv_sqrt_two_mul_self_complex, hB, smul_smul]
  norm_num

/-- `wernerBellUnitary` satisfies $W W^* = I_4$. -/
@[simp, grind =]
theorem wernerBellUnitary_mul_conjTranspose_self :
    wernerBellUnitary * wernerBellUnitaryᴴ = 1 := by
  have hB : wernerBellSignMatrix * wernerBellSignMatrixᴴ = (2 : ℂ) • 1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [wernerBellSignMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      norm_num
  rw [wernerBellUnitary, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv,
    inv_sqrt_two_mul_self_complex, hB, smul_smul]
  norm_num

/-- Bell-basis unitary diagonalization of `twoQubitWerner p` into
$\mathrm{diag}\bigl(\frac{1+3p}{4}, \frac{1-p}{4}, \frac{1-p}{4}, \frac{1-p}{4}\bigr)$. -/
theorem wernerBellUnitary_mul_twoQubitWerner_mul_conjTranspose (p : ℝ) :
    wernerBellUnitary * twoQubitWerner p * wernerBellUnitaryᴴ =
      Matrix.diagonal (fun ij ↦ (twoQubitWernerDiag p ij : ℂ)) := by
  have heig :
      wernerBellSignMatrix * twoQubitWerner p =
        Matrix.diagonal (fun ij ↦ (twoQubitWernerDiag p ij : ℂ)) * wernerBellSignMatrix := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [Matrix.mul_apply, Matrix.diagonal_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, wernerBellSignMatrix, twoQubitWerner_apply,
      twoQubitWernerDiag_apply, twoQubitWernerSingletEig_def, twoQubitWernerTripletEig_def,
      Matrix.of_apply]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp <;> ring
  have hU :
      wernerBellUnitary * twoQubitWerner p =
        Matrix.diagonal (fun ij ↦ (twoQubitWernerDiag p ij : ℂ)) * wernerBellUnitary := by
    rw [wernerBellUnitary, Matrix.smul_mul, heig, Matrix.mul_smul]
  rw [hU, Matrix.mul_assoc, wernerBellUnitary_mul_conjTranspose_self, Matrix.mul_one]

/-- Every `twoQubitWerner p` is Hermitian. -/
theorem isHermitian_twoQubitWerner (p : ℝ) : (twoQubitWerner p).IsHermitian := by
  rw [twoQubitWerner_eq_blochFanoTwoQubit]
  exact isHermitian_blochFanoTwoQubit 0 0 (-(p • 1))

/-- Every `twoQubitWerner p` has trace $1$. -/
@[simp, grind =]
theorem trace_twoQubitWerner (p : ℝ) : (twoQubitWerner p).trace = 1 := by
  rw [twoQubitWerner_eq_blochFanoTwoQubit, trace_blochFanoTwoQubit]

/-- `twoQubitWerner p` is positive semidefinite if and only if $p \in [-1/3, 1]$. -/
theorem posSemidef_twoQubitWerner_iff {p : ℝ} :
    (twoQubitWerner p).PosSemidef ↔ p ∈ Set.Icc (-(3 : ℝ)⁻¹) 1 := by
  rw [← Matrix.posSemidef_conj_iff_of_conjTranspose_mul_self
      wernerBellUnitary_conjTranspose_mul_self,
    wernerBellUnitary_mul_twoQubitWerner_mul_conjTranspose, Matrix.posSemidef_diagonal_iff]
  have hreal (ij : Fin 2 × Fin 2) :
      ((0 : ℂ) ≤ (twoQubitWernerDiag p ij : ℂ)) ↔ 0 ≤ twoQubitWernerDiag p ij := by
    simp [Complex.nonneg_iff]
  simp_rw [hreal]
  constructor
  · intro h
    have h00 : 0 ≤ (1 + 3 * p) / 4 := by
      simpa [twoQubitWernerDiag_apply, twoQubitWernerSingletEig_def] using h (0, 0)
    have h01 : 0 ≤ (1 - p) / 4 := by
      simpa [twoQubitWernerDiag_apply, twoQubitWernerTripletEig_def] using h (0, 1)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hp_low, hp_high⟩ ⟨i₁, i₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;>
      simp [twoQubitWernerDiag_apply, twoQubitWernerSingletEig_def,
        twoQubitWernerTripletEig_def] <;> linarith

/-- `twoQubitWerner p` is a density matrix if and only if $p \in [-1/3, 1]$. -/
theorem isDensityMatrix_twoQubitWerner_iff {p : ℝ} :
    (twoQubitWerner p).IsDensityMatrix ↔ p ∈ Set.Icc (-(3 : ℝ)⁻¹) 1 := by
  simp [Matrix.isDensityMatrix_iff, posSemidef_twoQubitWerner_iff]

/-- For $p \in [0, 1]$, `twoQubitWerner p` is a density matrix. -/
theorem isDensityMatrix_twoQubitWerner {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (twoQubitWerner p).IsDensityMatrix :=
  isDensityMatrix_twoQubitWerner_iff.mpr ⟨by linarith [hp.1], hp.2⟩

/-- Bob's reduced matrix $\mathrm{Tr}_A(\rho_2^{\mathrm{wer}}(p))$ equals $\frac{1}{2} I_2$. -/
@[simp, grind =]
theorem partialTraceLeft_twoQubitWerner (p : ℝ) :
    (twoQubitWerner p).partialTraceLeft = (2 : ℂ)⁻¹ • 1 := by
  rw [twoQubitWerner_eq_blochFanoTwoQubit, partialTraceLeft_blochFanoTwoQubit, map_zero, add_zero]

/-- Alice's reduced matrix $\mathrm{Tr}_B(\rho_2^{\mathrm{wer}}(p))$ equals $\frac{1}{2} I_2$. -/
@[simp, grind =]
theorem partialTraceRight_twoQubitWerner (p : ℝ) :
    (twoQubitWerner p).partialTraceRight = (2 : ℂ)⁻¹ • 1 := by
  rw [twoQubitWerner_eq_blochFanoTwoQubit, partialTraceRight_blochFanoTwoQubit, map_zero,
    add_zero]

/-- Kaniadakis $\alpha$-entropy of Bob's reduced state $\mathrm{Tr}_A(\rho_2^{\mathrm{wer}}(p))$
for $\alpha \neq 0$. -/
theorem kaniadakisEntropy_partialTraceLeft_twoQubitWerner {α : ℝ} (hα : α ≠ 0) (p : ℝ) :
    ((twoQubitWerner p).partialTraceLeft).kaniadakisEntropy α =
      α⁻¹ * InformationTheory.kaniadakisKernel α (2⁻¹) := by
  rw [partialTraceLeft_twoQubitWerner]
  have h := Matrix.kaniadakisEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2) hα
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  rw [h, mul_inv]; ring

/-- Kaniadakis $\alpha$-entropy of Alice's reduced state $\mathrm{Tr}_B(\rho_2^{\mathrm{wer}}(p))$
for $\alpha \neq 0$. -/
theorem kaniadakisEntropy_partialTraceRight_twoQubitWerner {α : ℝ} (hα : α ≠ 0) (p : ℝ) :
    ((twoQubitWerner p).partialTraceRight).kaniadakisEntropy α =
      α⁻¹ * InformationTheory.kaniadakisKernel α (2⁻¹) := by
  rw [partialTraceRight_twoQubitWerner]
  have h := Matrix.kaniadakisEntropy_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2) hα
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  rw [h, mul_inv]; ring

private lemma kaniadakisEntropy_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {α : ℝ} (hα : α ≠ 0) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).kaniadakisEntropy α =
      (2 * α)⁻¹ * ∑ i : ι, InformationTheory.kaniadakisKernel α (d i) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hD : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [D, hij]
  have hdiag (i : ι) :
      (cfc (InformationTheory.kaniadakisKernel α) D) i i =
        (InformationTheory.kaniadakisKernel α (d i) : ℂ) := by
    let ei : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single i 1)
    have hei : Matrix.toEuclideanLin D ei = (d i : ℂ) • ei := by
      ext j; simp [Matrix.toLpLin_apply, ei, D]
    have hi := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i)
      (hD.toEuclideanLin_cfc_apply_of_apply_eq_smul (InformationTheory.kaniadakisKernel α) hei)
    simpa [Matrix.toLpLin_apply, ei, Matrix.mulVec_single_one] using hi
  change D.kaniadakisEntropy α = _
  rw [Matrix.kaniadakisEntropy_of_ne_zero hα, Matrix.trace, map_sum]
  refine congrArg ((2 * α)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [Matrix.diag_apply, hdiag i]

/-- Closed-form Kaniadakis $\alpha$-entropy of `twoQubitWerner p` for $\alpha \neq 0$. -/
theorem kaniadakisEntropy_twoQubitWerner {α : ℝ} (hα : α ≠ 0) (p : ℝ) :
    (twoQubitWerner p).kaniadakisEntropy α =
      (2 * α)⁻¹ *
        (3 * InformationTheory.kaniadakisKernel α ((1 - p) / 4) +
          InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4)) := by
  rw [← Matrix.kaniadakisEntropy_conj_of_conjTranspose_mul_self
      wernerBellUnitary_conjTranspose_mul_self α (twoQubitWerner p),
    wernerBellUnitary_mul_twoQubitWerner_mul_conjTranspose,
    kaniadakisEntropy_diagonal_ofReal _ hα]
  congr 1
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, twoQubitWernerDiag_apply,
    twoQubitWernerSingletEig_def, twoQubitWernerTripletEig_def]
  ring

/-- Closed-form conditional Kaniadakis $\alpha$-entropy $S_\alpha^{\mathcal{K}}(A \mid B)$ of
`twoQubitWerner p` for $\alpha \neq 0$. -/
theorem condKaniadakisEntropy_twoQubitWerner {α : ℝ} (hα : α ≠ 0) (p : ℝ) :
    Matrix.condKaniadakisEntropy α (twoQubitWerner p) =
      (2 * α)⁻¹ *
        (3 * InformationTheory.kaniadakisKernel α ((1 - p) / 4) +
          InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4) -
          2 * InformationTheory.kaniadakisKernel α (2⁻¹)) := by
  rw [Matrix.condKaniadakisEntropy_def, kaniadakisEntropy_twoQubitWerner hα p,
    kaniadakisEntropy_partialTraceLeft_twoQubitWerner hα p, mul_inv]
  ring

/-- Explicit power-difference expansion of the conditional Kaniadakis $\alpha$-entropy of
`twoQubitWerner p` for $p \in [0, 1]$ and $\alpha \in (0, 1)$. -/
theorem condKaniadakisEntropy_twoQubitWerner_eq_rpow {p α : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Matrix.condKaniadakisEntropy α (twoQubitWerner p) =
      (2 * α)⁻¹ *
        (3 * (((1 - p) / 4) ^ (1 - α) - ((1 - p) / 4) ^ (1 + α)) +
          (((1 + 3 * p) / 4) ^ (1 - α) - ((1 + 3 * p) / 4) ^ (1 + α)) -
          2 * ((2⁻¹ : ℝ) ^ (1 - α) - (2⁻¹ : ℝ) ^ (1 + α))) := by
  rw [condKaniadakisEntropy_twoQubitWerner hα.1.ne' p,
    InformationTheory.kaniadakisKernel_of_pos α (by linarith [hp.1] : 0 < (1 + 3 * p) / 4),
    InformationTheory.kaniadakisKernel_of_pos α (by norm_num : (0 : ℝ) < 2⁻¹)]
  rcases hp.2.eq_or_lt with rfl | hp1
  · simp [Real.zero_rpow (by linarith [hα.2] : 1 - α ≠ 0),
      Real.zero_rpow (by linarith [hα.1] : 1 + α ≠ 0)]
  · rw [InformationTheory.kaniadakisKernel_of_pos α (by linarith : 0 < (1 - p) / 4)]

/-- Closed-form quantum Kaniadakis mutual information $\mathcal{I}_{\mathcal{K}}(A : B)$ of
`twoQubitWerner p` for $\alpha \neq 0$. -/
theorem kaniadakisMutualInfo_twoQubitWerner {α : ℝ} (hα : α ≠ 0) (p : ℝ) :
    Matrix.kaniadakisMutualInfo α (twoQubitWerner p) =
      (2 * α)⁻¹ *
        (4 * InformationTheory.kaniadakisKernel α (2⁻¹) -
          3 * InformationTheory.kaniadakisKernel α ((1 - p) / 4) -
          InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4)) := by
  rw [Matrix.kaniadakisMutualInfo_eq_sub_condKaniadakisEntropy,
    kaniadakisEntropy_partialTraceRight_twoQubitWerner hα p,
    condKaniadakisEntropy_twoQubitWerner hα p, mul_inv]
  ring

/-- Closed-form fully entangled fraction $FEF(\rho_2^{\mathrm{wer}}(p)) = \frac{1 + 3p}{4}$ for
$p \in [0, 1]$. -/
theorem fullyEntangledFraction_twoQubitWerner {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (twoQubitWerner p).fullyEntangledFraction = (1 + 3 * p) / 4 := by
  have hdet : (correlationTensor (twoQubitWerner p)).det ≤ 0 := by
    rw [correlationTensor_twoQubitWerner,
      show -(p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = (-p) • 1 by ext i j; simp,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    nlinarith [hp.1, sq_nonneg p]
  rw [fullyEntangledFraction_eq_correlationTensor_trace_sqrt_of_det_nonpos
      (isHermitian_twoQubitWerner p) (trace_twoQubitWerner p) hdet,
    correlationTensor_twoQubitWerner]
  have hTT :
      (-(p • (1 : Matrix (Fin 3) (Fin 3) ℝ)))ᵀ * (-(p • 1)) =
        algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) (p ^ 2) := by
    rw [Algebra.algebraMap_eq_smul_one]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hTT, cfc_algebraMap, Real.sqrt_sq hp.1, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  ring

/-! ### 2. Implicit FEF Bound from Negative Conditional Kaniadakis Entropy -/

private lemma kaniadakisKernel_two_mul_half (α : ℝ) :
    2 * InformationTheory.kaniadakisKernel α (2⁻¹) =
      InformationTheory.kaniadakisKernel (α + 1) (2⁻¹) +
        InformationTheory.kaniadakisKernel (α - 1) (2⁻¹) -
        InformationTheory.kaniadakisKernel (α / 2) ((2⁻¹ : ℝ) ^ 2) := by
  have hhalf : (0 : ℝ) < 2⁻¹ := by norm_num
  have hq : (0 : ℝ) < (2⁻¹ : ℝ) ^ 2 := by norm_num
  rw [InformationTheory.kaniadakisKernel_of_pos _ hhalf,
    InformationTheory.kaniadakisKernel_of_pos _ hhalf,
    InformationTheory.kaniadakisKernel_of_pos _ hhalf,
    InformationTheory.kaniadakisKernel_of_pos _ hq]
  have hsq1 : ((2⁻¹ : ℝ) ^ 2) ^ (1 - α / 2) = (2⁻¹ : ℝ) ^ (2 - α) := by
    rw [← Real.rpow_natCast (2⁻¹ : ℝ) 2, ← Real.rpow_mul hhalf.le]
    congr 1; push_cast; ring
  have hsq2 : ((2⁻¹ : ℝ) ^ 2) ^ (1 + α / 2) = (2⁻¹ : ℝ) ^ (2 + α) := by
    rw [← Real.rpow_natCast (2⁻¹ : ℝ) 2, ← Real.rpow_mul hhalf.le]
    congr 1; push_cast; ring
  have h2m : 2 * (2⁻¹ : ℝ) ^ (1 - α) = (2⁻¹ : ℝ) ^ (-α) := by
    calc
      2 * (2⁻¹ : ℝ) ^ (1 - α) = (2⁻¹ : ℝ) ^ (-1 : ℝ) * (2⁻¹ : ℝ) ^ (1 - α) := by norm_num
      _ = (2⁻¹ : ℝ) ^ (-1 + (1 - α)) := by rw [← Real.rpow_add hhalf]
      _ = (2⁻¹ : ℝ) ^ (-α) := by ring_nf
  have h2p : 2 * (2⁻¹ : ℝ) ^ (1 + α) = (2⁻¹ : ℝ) ^ α := by
    calc
      2 * (2⁻¹ : ℝ) ^ (1 + α) = (2⁻¹ : ℝ) ^ (-1 : ℝ) * (2⁻¹ : ℝ) ^ (1 + α) := by norm_num
      _ = (2⁻¹ : ℝ) ^ (-1 + (1 + α)) := by rw [← Real.rpow_add hhalf]
      _ = (2⁻¹ : ℝ) ^ α := by ring_nf
  rw [hsq1, hsq2, show (1 : ℝ) - (α + 1) = -α by ring,
    show (1 : ℝ) + (α + 1) = 2 + α by ring,
    show (1 : ℝ) - (α - 1) = 2 - α by ring,
    show (1 : ℝ) + (α - 1) = α by ring]
  linarith

/-- **Implicit FEF Upper Bound under Negative Conditional Kaniadakis Entropy**: for $p \in [0, 1]$
and $\alpha > 0$, if $S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_2^{\mathrm{wer}}(p)} < 0$, then
$\hat{K}_\alpha(FEF(\rho_2^{\mathrm{wer}}(p)))$ satisfies the strict upper bound in terms of
$\hat{K}_{\alpha \pm 1}(1/2)$, $\hat{K}_{\alpha/2}(1/4)$, and the minimum eigenvalue
$\delta(p) = \mathrm{twoQubitWernerMinEig}\ p$. -/
theorem theorem1_twoQubitWerner_fef_bound {p α : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hα : 0 < α)
    (hneg : Matrix.condKaniadakisEntropy α (twoQubitWerner p) < 0) :
    InformationTheory.kaniadakisKernel α (twoQubitWerner p).fullyEntangledFraction <
      InformationTheory.kaniadakisKernel (α + 1) (2⁻¹) +
        InformationTheory.kaniadakisKernel (α - 1) (2⁻¹) -
        InformationTheory.kaniadakisKernel (α / 2) ((2⁻¹ : ℝ) ^ 2) -
        3 * InformationTheory.kaniadakisKernel α (twoQubitWernerMinEig p) := by
  rw [condKaniadakisEntropy_twoQubitWerner hα.ne' p] at hneg
  have hinv_pos : 0 < (2 * α)⁻¹ := inv_pos.mpr (mul_pos two_pos hα)
  have hsum_neg :
      3 * InformationTheory.kaniadakisKernel α ((1 - p) / 4) +
        InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4) -
        2 * InformationTheory.kaniadakisKernel α (2⁻¹) < 0 := by
    by_contra! hge; exact not_le_of_gt hneg (mul_nonneg hinv_pos.le hge)
  rw [fullyEntangledFraction_twoQubitWerner hp, twoQubitWernerMinEig_of_nonneg hp.1,
    ← kaniadakisKernel_two_mul_half α]
  linarith

private lemma kaniadakisKernel_half_param_sq {u : ℝ} (hu : 0 < u) :
    InformationTheory.kaniadakisKernel (2⁻¹ : ℝ) (u ^ 2) = u - u ^ 3 := by
  rw [InformationTheory.kaniadakisKernel_of_pos (2⁻¹) (sq_pos_of_pos hu)]
  have h1 : (u ^ 2) ^ ((1 : ℝ) - 2⁻¹) = u := by
    rw [show (u ^ 2 : ℝ) = u ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hu.le]; norm_num
  have h3 : (u ^ 2) ^ ((1 : ℝ) + 2⁻¹) = u ^ 3 := by
    rw [show (u ^ 2 : ℝ) = u ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hu.le,
      show (2 : ℝ) * (1 + 2⁻¹) = (3 : ℝ) by norm_num]
    norm_cast
  rw [h1, h3]

private lemma kaniadakisKernel_half_at_half :
    InformationTheory.kaniadakisKernel (2⁻¹ : ℝ) (2⁻¹) = 2⁻¹ * (2⁻¹ : ℝ) ^ (2⁻¹ : ℝ) ∧
      ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ)) ^ 2 = 2⁻¹ := by
  have hpos : (0 : ℝ) < 2⁻¹ := by norm_num
  refine ⟨?_, by rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num⟩
  rw [InformationTheory.kaniadakisKernel_of_pos (2⁻¹) hpos,
    show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
    show (1 : ℝ) + 2⁻¹ = 1 + 2⁻¹ from rfl, Real.rpow_add hpos, Real.rpow_one]
  ring

private lemma werner_2145_div_2401_kernel_sum :
    3 * InformationTheory.kaniadakisKernel (2⁻¹ : ℝ) ((1 - 2145 / 2401) / 4) +
      InformationTheory.kaniadakisKernel (2⁻¹ : ℝ) ((1 + 3 * (2145 / 2401)) / 4) =
      65112 / 117649 := by
  rw [show ((1 : ℝ) - 2145 / 2401) / 4 = (8 / 49 : ℝ) ^ 2 by norm_num,
    show ((1 : ℝ) + 3 * (2145 / 2401)) / 4 = (47 / 49 : ℝ) ^ 2 by norm_num,
    kaniadakisKernel_half_param_sq (by norm_num), kaniadakisKernel_half_param_sq (by norm_num)]
  norm_num

/-- **Non-Vacuous Intended-Domain Witness**: at the interior visibility $p = 2145 / 2401 \in
(0, 1)$ (where all four eigenvalues are strictly positive squares) and $\alpha = 1 / 2$,
`twoQubitWerner (2145 / 2401)` has strictly negative conditional Kaniadakis entropy. -/
theorem condKaniadakisEntropy_twoQubitWerner_2145_div_2401_neg :
    Matrix.condKaniadakisEntropy (2⁻¹ : ℝ) (twoQubitWerner (2145 / 2401)) < 0 := by
  obtain ⟨hKhalf, hsq⟩ := kaniadakisKernel_half_at_half
  have hr_pos : 0 < (2⁻¹ : ℝ) ^ (2⁻¹ : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [condKaniadakisEntropy_twoQubitWerner (by norm_num : (2⁻¹ : ℝ) ≠ 0) (2145 / 2401),
    werner_2145_div_2401_kernel_sum, hKhalf]
  nlinarith [hsq, hr_pos]

/-! ### 3. Quantum Kaniadakis Mutual Information Bounds and Counterexample -/

/-- Exact equivalence between the upper bound on $\hat{K}_\alpha(FEF(\rho_2^{\mathrm{wer}}(p)))$
and the lower bound $\mathcal{I}_{\mathcal{K}}(A : B)_{\rho_2^{\mathrm{wer}}(p)} \ge \varepsilon$
for $p \in [0, 1]$ and $\alpha > 0$. -/
theorem corollary1_1_twoQubitWerner_le_iff {p α ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hα : 0 < α) :
    InformationTheory.kaniadakisKernel α (twoQubitWerner p).fullyEntangledFraction ≤
      4 * InformationTheory.kaniadakisKernel α (2⁻¹) -
        3 * InformationTheory.kaniadakisKernel α (twoQubitWernerMinEig p) - 2 * ε * α ↔
      ε ≤ Matrix.kaniadakisMutualInfo α (twoQubitWerner p) := by
  rw [fullyEntangledFraction_twoQubitWerner hp, twoQubitWernerMinEig_of_nonneg hp.1,
    kaniadakisMutualInfo_twoQubitWerner hα.ne' p]
  have h2α : (0 : ℝ) < 2 * α := mul_pos two_pos hα
  constructor <;> intro h
  · have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 * α * ε ≤
      4 * InformationTheory.kaniadakisKernel α (2⁻¹) -
        3 * InformationTheory.kaniadakisKernel α ((1 - p) / 4) -
        InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4)) (inv_nonneg.mpr h2α.le)
    rwa [inv_mul_cancel_left₀ h2α.ne'] at hmul
  · have hmul := mul_le_mul_of_nonneg_left h h2α.le
    rw [mul_inv_cancel_left₀ h2α.ne'] at hmul; linarith

/-- **Mutual-Information Lower-Bound Implication**: for $p \in [0, 1]$ and $\alpha > 0$, if
$\mathcal{I}_{\mathcal{K}}(A : B)_{\rho_2^{\mathrm{wer}}(p)} \ge \varepsilon$, then
$\hat{K}_\alpha(FEF(\rho_2^{\mathrm{wer}}(p))) \le 4\hat{K}_\alpha(1/2) -
3\hat{K}_\alpha(\delta) - 2\varepsilon\alpha$. -/
theorem corollary1_1_twoQubitWerner_of_ge {p α ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hα : 0 < α) (hI : ε ≤ Matrix.kaniadakisMutualInfo α (twoQubitWerner p)) :
    InformationTheory.kaniadakisKernel α (twoQubitWerner p).fullyEntangledFraction ≤
      4 * InformationTheory.kaniadakisKernel α (2⁻¹) -
        3 * InformationTheory.kaniadakisKernel α (twoQubitWernerMinEig p) - 2 * ε * α :=
  (corollary1_1_twoQubitWerner_le_iff hp hα).mpr hI

/-- Joint rational witness for `corollary1_1_twoQubitWerner_of_ge` at
$p = 2145 / 2401 \in [0, 1]$, $\alpha = 1 / 2 > 0$, and $\varepsilon = 1 / 10 > 0$. -/
theorem kaniadakisMutualInfo_twoQubitWerner_2145_div_2401_ge_tenth :
    (1 / 10 : ℝ) ≤ Matrix.kaniadakisMutualInfo (2⁻¹ : ℝ) (twoQubitWerner (2145 / 2401)) ∧
      InformationTheory.kaniadakisKernel (2⁻¹ : ℝ)
          (twoQubitWerner (2145 / 2401)).fullyEntangledFraction ≤
        4 * InformationTheory.kaniadakisKernel (2⁻¹ : ℝ) (2⁻¹) -
          3 * InformationTheory.kaniadakisKernel (2⁻¹ : ℝ) (twoQubitWernerMinEig (2145 / 2401)) -
          2 * (1 / 10 : ℝ) * (2⁻¹ : ℝ) := by
  have hI : (1 / 10 : ℝ) ≤
      Matrix.kaniadakisMutualInfo (2⁻¹ : ℝ) (twoQubitWerner (2145 / 2401)) := by
    obtain ⟨hKhalf, hsq⟩ := kaniadakisKernel_half_at_half
    have hr_pos : 0 < (2⁻¹ : ℝ) ^ (2⁻¹ : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [kaniadakisMutualInfo_twoQubitWerner (by norm_num : (2⁻¹ : ℝ) ≠ 0) (2145 / 2401), hKhalf]
    nlinarith [hsq, hr_pos, werner_2145_div_2401_kernel_sum]
  exact ⟨hI, corollary1_1_twoQubitWerner_of_ge (by norm_num) (by norm_num) hI⟩

/-- **Counterexample to Upper-Bound Hypothesis Paired with Upper-Bound Conclusion**: at $p = 0 \in
[0, 1]$, $\alpha = 1 / 2 > 0$, and $\varepsilon = 1 > 0$,
$\mathcal{I}_{\mathcal{K}}(A : B)_{\rho_2^{\mathrm{wer}}(0)} \le \varepsilon$ holds while the
upper bound $\hat{K}_\alpha(FEF) \le 4\hat{K}_\alpha(1/2) - 3\hat{K}_\alpha(\delta) -
2\varepsilon\alpha$ fails. -/
theorem exists_twoQubitWerner_counterexample_corollary1_1_upper_to_le :
    ∃ p α ε : ℝ,
      p ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < α ∧
      0 < ε ∧
      Matrix.kaniadakisMutualInfo α (twoQubitWerner p) ≤ ε ∧
      ¬ (InformationTheory.kaniadakisKernel α (twoQubitWerner p).fullyEntangledFraction ≤
          4 * InformationTheory.kaniadakisKernel α (2⁻¹) -
            3 * InformationTheory.kaniadakisKernel α (twoQubitWernerMinEig p) - 2 * ε * α) := by
  have hI0 : Matrix.kaniadakisMutualInfo (2⁻¹ : ℝ) (twoQubitWerner 0) < 0 := by
    obtain ⟨hKhalf, hsq⟩ := kaniadakisKernel_half_at_half
    have hKquarter : InformationTheory.kaniadakisKernel (2⁻¹ : ℝ) (4⁻¹) = 3 / 8 := by
      rw [show (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num,
        kaniadakisKernel_half_param_sq (by norm_num)]; norm_num
    rw [kaniadakisMutualInfo_twoQubitWerner (by norm_num : (2⁻¹ : ℝ) ≠ 0) 0]
    simp only [sub_zero, mul_zero, add_zero, one_div, hKhalf, hKquarter]
    nlinarith [hsq]
  refine ⟨0, 2⁻¹, 1, by norm_num, by norm_num, by norm_num, by linarith, ?_⟩
  rw [corollary1_1_twoQubitWerner_le_iff (by norm_num) (by norm_num), not_le]; linarith

/-- Exact equivalence between the lower bound on $\frac{1}{2}\hat{K}_\alpha(FEF)$ and the upper
bound $\mathcal{I}_{\mathcal{K}}(A : B)_{\rho_2^{\mathrm{wer}}(p)} \le \varepsilon$ for
$p \in [0, 1]$ and $\alpha > 0$. -/
theorem corollary1_1_twoQubitWerner_ge_iff {p α ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hα : 0 < α) :
    InformationTheory.kaniadakisKernel (α + 1) (2⁻¹) +
        InformationTheory.kaniadakisKernel (α - 1) (2⁻¹) -
        InformationTheory.kaniadakisKernel (α / 2) ((2⁻¹ : ℝ) ^ 2) -
        (3 / 2) * InformationTheory.kaniadakisKernel α (twoQubitWernerMinEig p) - ε * α ≤
      2⁻¹ * InformationTheory.kaniadakisKernel α (twoQubitWerner p).fullyEntangledFraction ↔
      Matrix.kaniadakisMutualInfo α (twoQubitWerner p) ≤ ε := by
  rw [fullyEntangledFraction_twoQubitWerner hp, twoQubitWernerMinEig_of_nonneg hp.1,
    ← kaniadakisKernel_two_mul_half α,
    kaniadakisMutualInfo_twoQubitWerner hα.ne' p]
  have h2α : (0 : ℝ) < 2 * α := mul_pos two_pos hα
  constructor <;> intro h
  · have hmul := mul_le_mul_of_nonneg_left (by linarith :
      4 * InformationTheory.kaniadakisKernel α (2⁻¹) -
        3 * InformationTheory.kaniadakisKernel α ((1 - p) / 4) -
        InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4) ≤ 2 * α * ε)
      (inv_nonneg.mpr h2α.le)
    rwa [inv_mul_cancel_left₀ h2α.ne'] at hmul
  · have hmul := mul_le_mul_of_nonneg_left h h2α.le
    rw [mul_inv_cancel_left₀ h2α.ne'] at hmul; linarith

/-- **Mutual-Information Upper-Bound Implication**: for $p \in [0, 1]$ and $\alpha > 0$, if
$\mathcal{I}_{\mathcal{K}}(A : B)_{\rho_2^{\mathrm{wer}}(p)} \le \varepsilon$, then
$\frac{1}{2}\hat{K}_\alpha(FEF(\rho_2^{\mathrm{wer}}(p)))$ satisfies the rearranged lower
bound. -/
theorem corollary1_1_twoQubitWerner_of_le {p α ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hα : 0 < α) (hI : Matrix.kaniadakisMutualInfo α (twoQubitWerner p) ≤ ε) :
    InformationTheory.kaniadakisKernel (α + 1) (2⁻¹) +
        InformationTheory.kaniadakisKernel (α - 1) (2⁻¹) -
        InformationTheory.kaniadakisKernel (α / 2) ((2⁻¹ : ℝ) ^ 2) -
        (3 / 2) * InformationTheory.kaniadakisKernel α (twoQubitWernerMinEig p) - ε * α ≤
      2⁻¹ * InformationTheory.kaniadakisKernel α (twoQubitWerner p).fullyEntangledFraction :=
  (corollary1_1_twoQubitWerner_ge_iff hp hα).mpr hI

/-! ### 4. Exception Region 1 and Teleportation Usefulness under Negative CQKE -/

/-- Literal intersection set $\tilde{I}(\alpha)$ requiring $\frac{1 + 3p}{4}$ to satisfy both
$\hat{K}_\alpha'\bigl(\frac{1 + 3p}{4}\bigr) > 0$ and
$\hat{K}_\alpha'\bigl(\frac{1 + 3p}{4}\bigr) = 0$. -/
def exceptionRegion1Literal (α : ℝ) : Set ℝ :=
  {p : ℝ |
    (0 ≤ (1 + 3 * p) / 4 ∧
      InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4) =
        InformationTheory.kaniadakisKernel α (2⁻¹) ∧
      0 < deriv (InformationTheory.kaniadakisKernel α) ((1 + 3 * p) / 4)) ∧
    (4⁻¹ ≤ (1 + 3 * p) / 4 ∧
      deriv (InformationTheory.kaniadakisKernel α) ((1 + 3 * p) / 4) = 0)}

/-- Definitional expansion of `exceptionRegion1Literal`. -/
theorem exceptionRegion1Literal_def (α : ℝ) :
    exceptionRegion1Literal α =
      {p : ℝ |
        (0 ≤ (1 + 3 * p) / 4 ∧
          InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4) =
            InformationTheory.kaniadakisKernel α (2⁻¹) ∧
          0 < deriv (InformationTheory.kaniadakisKernel α) ((1 + 3 * p) / 4)) ∧
        (4⁻¹ ≤ (1 + 3 * p) / 4 ∧
          deriv (InformationTheory.kaniadakisKernel α) ((1 + 3 * p) / 4) = 0)} := by rfl

/-- Because strict positivity and vanishing of the derivative at $\frac{1 + 3p}{4}$ are mutually
exclusive, `exceptionRegion1Literal α` is empty for every $\alpha \in \mathbb{R}$. -/
@[simp, grind =]
theorem exceptionRegion1Literal_eq_empty (α : ℝ) : exceptionRegion1Literal α = ∅ := by
  ext p
  simp only [exceptionRegion1Literal_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, _, hpos⟩, ⟨_, hzero⟩⟩; exact hpos.ne' hzero

/-- Geometric low-FEF exception region $\{p \in [0, 1] \mid \frac{1 + 3p}{4} < \frac{1}{2} \land
\hat{K}_\alpha(\frac{1 + 3p}{4}) \le \hat{K}_\alpha(\frac{1}{2})\}$ outside which low-FEF Werner
states satisfy $\hat{K}_\alpha(\frac{1 + 3p}{4}) > \hat{K}_\alpha(\frac{1}{2})$. -/
def exceptionRegion1 (α : ℝ) : Set ℝ :=
  {p : ℝ |
    p ∈ Set.Icc (0 : ℝ) 1 ∧
    (1 + 3 * p) / 4 < 2⁻¹ ∧
    InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4) ≤
      InformationTheory.kaniadakisKernel α (2⁻¹)}

/-- Definitional expansion of `exceptionRegion1`. -/
theorem exceptionRegion1_def (α : ℝ) :
    exceptionRegion1 α =
      {p : ℝ |
        p ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 + 3 * p) / 4 < 2⁻¹ ∧
        InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4) ≤
          InformationTheory.kaniadakisKernel α (2⁻¹)} := by rfl

/-- Outside `exceptionRegion1 α`, every $p \in [0, 1]$ with $\frac{1 + 3p}{4} < \frac{1}{2}$
satisfies $\hat{K}_\alpha(1/2) < \hat{K}_\alpha\bigl(\frac{1 + 3p}{4}\bigr)$. -/
theorem kaniadakisKernel_half_lt_of_notMem_exceptionRegion1 {p α : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hlt : (1 + 3 * p) / 4 < 2⁻¹)
    (hnotMem : p ∉ exceptionRegion1 α) :
    InformationTheory.kaniadakisKernel α (2⁻¹) <
      InformationTheory.kaniadakisKernel α ((1 + 3 * p) / 4) := by
  by_contra! hle; exact hnotMem ⟨hp, hlt, hle⟩

private lemma kaniadakisKernel_half_lt_quarter {α : ℝ} (hα : 0 < α) :
    InformationTheory.kaniadakisKernel α (2⁻¹) <
      InformationTheory.kaniadakisKernel α (4⁻¹) := by
  let t : ℝ := (2 : ℝ) ^ α
  have ht : 1 < t := Real.one_lt_rpow one_lt_two hα
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have ht_inv : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
  have h2m : (2⁻¹ : ℝ) ^ (1 - α) = 2⁻¹ * t := by
    rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-1 : ℝ) * (1 - α) = -1 + α by ring, Real.rpow_add zero_lt_two,
      show (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ by norm_num]
  have h2p : (2⁻¹ : ℝ) ^ (1 + α) = 2⁻¹ * t⁻¹ := by
    rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-1 : ℝ) * (1 + α) = -1 + -α by ring, Real.rpow_add zero_lt_two,
      show (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ by norm_num, Real.rpow_neg zero_le_two]
  have h4m : (4⁻¹ : ℝ) ^ (1 - α) = 4⁻¹ * t ^ 2 := by
    rw [show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-2 : ℝ) * (1 - α) = -2 + α * 2 by ring, Real.rpow_add zero_lt_two,
      show (2 : ℝ) ^ (-2 : ℝ) = 4⁻¹ by norm_num, Real.rpow_mul zero_le_two, Real.rpow_two]
  have h4p : (4⁻¹ : ℝ) ^ (1 + α) = 4⁻¹ * (t⁻¹) ^ 2 := by
    rw [show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-2 : ℝ) * (1 + α) = -2 + (-α) * 2 by ring, Real.rpow_add zero_lt_two,
      show (2 : ℝ) ^ (-2 : ℝ) = 4⁻¹ by norm_num, Real.rpow_mul zero_le_two,
      Real.rpow_neg zero_le_two, Real.rpow_two]
  have hdiff :
      InformationTheory.kaniadakisKernel α (4⁻¹) -
        InformationTheory.kaniadakisKernel α (2⁻¹) =
        4⁻¹ * (t - t⁻¹) * (t⁻¹ * (t - 1) ^ 2) := by
    rw [InformationTheory.kaniadakisKernel_of_pos α (by norm_num),
      InformationTheory.kaniadakisKernel_of_pos α (by norm_num), h4m, h4p, h2m, h2p]
    field_simp [ht_pos.ne']; ring
  have hpos : 0 < 4⁻¹ * (t - t⁻¹) * (t⁻¹ * (t - 1) ^ 2) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr (ht_inv.trans ht)))
      (mul_pos (inv_pos.mpr ht_pos) (sq_pos_of_pos (sub_pos.mpr ht)))
  linarith

/-- For every $\alpha \in (0, 1)$, $\hat{K}_\alpha(1/4) > \hat{K}_\alpha(1/2)$ and strict
concavity of $\hat{K}_\alpha$ on $[0, \infty)$ imply that `exceptionRegion1 α` is empty. -/
theorem exceptionRegion1_eq_empty {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    exceptionRegion1 α = ∅ := by
  ext p
  simp only [exceptionRegion1_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, hlt, hle⟩
  let x : ℝ := (1 + 3 * p) / 4
  have hx_ge : (4⁻¹ : ℝ) ≤ x := by simp only [x]; linarith [hp.1]
  have h42 := kaniadakisKernel_half_lt_quarter hα.1
  change InformationTheory.kaniadakisKernel α x ≤ _ at hle
  rcases hx_ge.eq_or_lt with heq | hx_gt
  · rw [← heq] at hle; exact not_lt_of_ge hle h42
  · have hx_lt : x < 2⁻¹ := hlt
    have hconc := ((InformationTheory.strictConcaveOn_kaniadakisKernel hα).concaveOn).2
      (show (4⁻¹ : ℝ) ∈ Set.Ici 0 by norm_num) (show (2⁻¹ : ℝ) ∈ Set.Ici 0 by norm_num)
      (by linarith : (0 : ℝ) ≤ 2 - 4 * x) (by linarith : (0 : ℝ) ≤ 4 * x - 1) (by ring)
    have hcomb : (2 - 4 * x) • (4⁻¹ : ℝ) + (4 * x - 1) • (2⁻¹ : ℝ) = x := by
      simp only [smul_eq_mul]; ring
    rw [hcomb] at hconc; simp only [smul_eq_mul] at hconc
    exact not_lt_of_ge hle ((by nlinarith [h42] : InformationTheory.kaniadakisKernel α (2⁻¹) <
      (2 - 4 * x) * InformationTheory.kaniadakisKernel α (4⁻¹) +
        (4 * x - 1) * InformationTheory.kaniadakisKernel α (2⁻¹)).trans_le hconc)

/-- **Genuine-Carrier Counterexample Refuting the Non-Teleportation Claim**: at
$p = 2145 / 2401 \in [0, 1]$ and $\alpha = 1 / 2 \in (0, 1)$, $p$ lies outside both
`exceptionRegion1Literal α` and `exceptionRegion1 α`, `twoQubitWerner p` has strictly negative
conditional Kaniadakis $\alpha$-entropy, and $\delta(p)$ satisfies the displayed lower bound, yet
`twoQubitWerner p` is useful for quantum teleportation ($FEF = 2209 / 2401 > 1 / 2$). -/
theorem counterexample_theorem2_twoQubitWerner :
    let p : ℝ := 2145 / 2401
    let α : ℝ := 2⁻¹
    p ∈ Set.Icc (0 : ℝ) 1 ∧
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
    (p ∉ exceptionRegion1Literal α ∧ p ∉ exceptionRegion1 α) ∧
    Matrix.condKaniadakisEntropy α (twoQubitWerner p) < 0 ∧
    3⁻¹ * (InformationTheory.kaniadakisKernel α (2⁻¹) -
      InformationTheory.kaniadakisKernel (α + 1) (2⁻¹) -
      InformationTheory.kaniadakisKernel (α - 1) (2⁻¹) +
      InformationTheory.kaniadakisKernel (α / 2) ((2⁻¹ : ℝ) ^ 2)) <
      InformationTheory.kaniadakisKernel α (twoQubitWernerMinEig p) ∧
    IsTeleportationUseful (twoQubitWerner p) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ⟨by simp, ?_⟩,
    condKaniadakisEntropy_twoQubitWerner_2145_div_2401_neg, ?_, ?_⟩
  · rw [exceptionRegion1_def]; simp only [Set.mem_ofPred_eq, not_and]
    intro _ hlt; norm_num at hlt
  · have h2 := kaniadakisKernel_two_mul_half (2⁻¹ : ℝ)
    have hKhalf_pos : 0 < InformationTheory.kaniadakisKernel (2⁻¹ : ℝ) (2⁻¹) :=
      InformationTheory.kaniadakisKernel_pos_of_Ioo (by norm_num) (by norm_num) (by norm_num)
    have hKmin_pos : 0 <
        InformationTheory.kaniadakisKernel (2⁻¹ : ℝ) (twoQubitWernerMinEig (2145 / 2401)) := by
      rw [twoQubitWernerMinEig_of_nonneg (by norm_num)]
      exact InformationTheory.kaniadakisKernel_pos_of_Ioo
        (by norm_num) (by norm_num) (by norm_num)
    linarith
  · rw [isTeleportationUseful_fin_two_iff, fullyEntangledFraction_twoQubitWerner (by norm_num)]
    norm_num

/-- **Unconditional Positivity of $\alpha$-CQKE Below the Teleportation Threshold**: for every
$p \in [0, 1]$ and $\alpha > 0$ such that `twoQubitWerner p` is not useful for teleportation
($FEF(\rho_2^{\mathrm{wer}}(p)) \le 1 / 2$, equivalently $p \le 1 / 3$), the conditional
Kaniadakis $\alpha$-entropy is strictly positive and $\hat{K}_\alpha(\delta(p))$ strictly exceeds
the sign-corrected threshold $\frac{1}{3}\hat{K}_\alpha(1/2)$. -/
theorem condKaniadakisEntropy_twoQubitWerner_pos_of_not_isTeleportationUseful {p α : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hα : 0 < α)
    (hnot : ¬ IsTeleportationUseful (twoQubitWerner p)) :
    0 < Matrix.condKaniadakisEntropy α (twoQubitWerner p) ∧
      3⁻¹ * (InformationTheory.kaniadakisKernel (α + 1) (2⁻¹) +
        InformationTheory.kaniadakisKernel (α - 1) (2⁻¹) -
        InformationTheory.kaniadakisKernel (α / 2) ((2⁻¹ : ℝ) ^ 2) -
        InformationTheory.kaniadakisKernel α (2⁻¹)) <
        InformationTheory.kaniadakisKernel α (twoQubitWernerMinEig p) := by
  rw [isTeleportationUseful_fin_two_iff, fullyEntangledFraction_twoQubitWerner hp, not_lt] at hnot
  have hp_le : p ≤ 3⁻¹ := by linarith
  have htrip_gt := InformationTheory.kaniadakisKernel_gt_mul_of_mem_Ioo hα
    (by norm_num : (0 : ℝ) < 2⁻¹) (x := (1 - p) / 4) ⟨by linarith, by linarith [hp.1]⟩
  have hsing_ge := InformationTheory.kaniadakisKernel_ge_mul_of_mem_Icc hα.le
    (by norm_num : (0 : ℝ) < 2⁻¹) (x := (1 + 3 * p) / 4) ⟨by linarith [hp.1], hnot⟩
  rw [div_inv_eq_mul] at htrip_gt hsing_ge
  have hKhalf_pos : 0 < InformationTheory.kaniadakisKernel α (2⁻¹) :=
    InformationTheory.kaniadakisKernel_pos_of_Ioo hα (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [condKaniadakisEntropy_twoQubitWerner hα.ne' p]
    exact mul_pos (inv_pos.mpr (mul_pos two_pos hα)) (by linarith)
  · rw [twoQubitWernerMinEig_of_nonneg hp.1, ← kaniadakisKernel_two_mul_half α]
    nlinarith [show (6⁻¹ : ℝ) ≤ (1 - p) / 4 by linarith]

/-- **Repaired Teleportation Implication from Negative $\alpha$-CQKE**: for any $p \in [0, 1]$ and
$\alpha > 0$, negative conditional Kaniadakis $\alpha$-entropy unconditionally implies that
`twoQubitWerner p` is useful for quantum teleportation ($FEF > 1 / 2$, i.e., $p > 1 / 3$), with no
exception region required. -/
theorem theorem2_repaired_twoQubitWerner_isTeleportationUseful {p α : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hα : 0 < α)
    (hneg : Matrix.condKaniadakisEntropy α (twoQubitWerner p) < 0) :
    IsTeleportationUseful (twoQubitWerner p) := by
  by_contra hnot
  exact not_lt_of_ge
    (condKaniadakisEntropy_twoQubitWerner_pos_of_not_isTeleportationUseful hp hα hnot).1.le hneg

/-- **Strict Kernel Upper Bound from Negative $\alpha$-CQKE**: for $p \in [0, 1]$ and
$\alpha \in (0, 1)$, negative conditional Kaniadakis $\alpha$-entropy implies
$\hat{K}_\alpha(FEF(\rho_2^{\mathrm{wer}}(p))) < \hat{K}_\alpha(1 / 2)$. -/
theorem theorem2_repaired_twoQubitWerner_kernel_lt_half {p α : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hneg : Matrix.condKaniadakisEntropy α (twoQubitWerner p) < 0) :
    InformationTheory.kaniadakisKernel α (twoQubitWerner p).fullyEntangledFraction <
      InformationTheory.kaniadakisKernel α (2⁻¹) := by
  have htel := isTeleportationUseful_fin_two_iff.mp
    (theorem2_repaired_twoQubitWerner_isTeleportationUseful hp hα.1 hneg)
  exact InformationTheory.strictAntiOn_kaniadakisKernel_Ici_half hα
    Set.self_mem_Ici (Set.mem_Ici.mpr htel.le) htel

/-- **Sign-Corrected Algebraic Contrapositive for Low-FEF Werner States**: if $p \in [0, 1]$,
$\alpha > 0$, $\frac{1 + 3p}{4} < \frac{1}{2}$, $p \notin \mathrm{exceptionRegion1}\ \alpha$, and
$\hat{K}_\alpha(\delta(p))$ satisfies the sign-corrected lower bound, then
$0 \le S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_2^{\mathrm{wer}}(p)}$ follows directly by combining
`theorem1_twoQubitWerner_fef_bound` with `kaniadakisKernel_half_lt_of_notMem_exceptionRegion1`
(while `condKaniadakisEntropy_twoQubitWerner_pos_of_not_isTeleportationUseful` establishes strict
positivity unconditionally on $\frac{1 + 3p}{4} \le \frac{1}{2}$). -/
theorem theorem2_proof_contrapositive_twoQubitWerner {p α : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hα : 0 < α) (hlt : (1 + 3 * p) / 4 < 2⁻¹)
    (hnotMem : p ∉ exceptionRegion1 α)
    (hbound :
      3⁻¹ * (InformationTheory.kaniadakisKernel (α + 1) (2⁻¹) +
        InformationTheory.kaniadakisKernel (α - 1) (2⁻¹) -
        InformationTheory.kaniadakisKernel (α / 2) ((2⁻¹ : ℝ) ^ 2) -
        InformationTheory.kaniadakisKernel α (2⁻¹)) ≤
        InformationTheory.kaniadakisKernel α (twoQubitWernerMinEig p)) :
    0 ≤ Matrix.condKaniadakisEntropy α (twoQubitWerner p) := by
  by_contra! hneg
  have h1 := theorem1_twoQubitWerner_fef_bound hp hα hneg
  rw [fullyEntangledFraction_twoQubitWerner hp] at h1
  have h2 := kaniadakisKernel_half_lt_of_notMem_exceptionRegion1 hp hlt hnotMem
  linarith

/-- **Counterexample to the Appendix B.1 Truncation Claim $\hat{f}(\alpha) \le 0.367$**:
at $\alpha = \frac{1}{20} \in (0, 1)$,
`InformationTheory.kaniadakisCritPoint (1/20) = (19/21)^10 > 367/1000`, and likewise
$367/1000 < e^{-1}$ (`sn-article.tex:831-840`). -/
theorem exists_kaniadakisCritPoint_gt_367_div_1000 :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      (367 / 1000 : ℝ) < InformationTheory.kaniadakisCritPoint α ∧
      InformationTheory.kaniadakisCritPoint α < Real.exp (-1) ∧
      (367 / 1000 : ℝ) < Real.exp (-1) := by
  have hα : (1 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcrit : InformationTheory.kaniadakisCritPoint (1 / 20) = (19 / 21 : ℝ) ^ (10 : ℕ) := by
    rw [InformationTheory.kaniadakisCritPoint_of_mem_Ioo hα,
      show (1 - (1 / 20 : ℝ)) / (1 + 1 / 20) = 19 / 21 by norm_num,
      show (2 * (1 / 20 : ℝ))⁻¹ = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hgt : (367 / 1000 : ℝ) < InformationTheory.kaniadakisCritPoint (1 / 20) := by
    rw [hcrit]; norm_num
  have hlt := InformationTheory.kaniadakisCritPoint_lt_exp_neg_one hα
  exact ⟨1 / 20, hα, hgt, hlt, hgt.trans hlt⟩

end Papers.arxiv_2510_07241

end

end
