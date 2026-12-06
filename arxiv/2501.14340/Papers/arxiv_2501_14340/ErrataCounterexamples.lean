module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Lanier, Julien Béguinot, Olivier
   Rioul, "From Classical to Quantum: Explicit Classical Distributions Achieving Maximal Quantum
   $f$-Divergence", arXiv:2501.14340 (v1), https://arxiv.org/abs/2501.14340. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2501_14340.DataProcessing
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Counterexamples for Source Discrepancies in arXiv:2501.14340v1

This module constructs compiling Lean 4 counterexamples on explicit complex matrices
(`Matrix (Fin 2) (Fin 2) ℂ` and `Matrix (Fin 1) (Fin 1) ℂ`) under standard Lean axioms for two
mathematical discrepancies in the compiled LaTeX source of Dimitri Lanier, Julien Béguinot, and
Olivier Rioul, *From Classical to Quantum: Explicit Classical Distributions Achieving Maximal
Quantum $f$-Divergence* (`arXiv:2501.14340v1`, `paper.tex`).

## Main declarations

- **Qubit counterexample pair & Hadamard equivalence (`errataRho`, `errataSigma`)**:
  `errataHadamard`, `errataRhoOrig`, `errataSigmaOrig`, `errataHadamard_conj_rhoOrig`,
  `errataHadamard_conj_sigmaOrig`, `errataRho_posDef`, `errataRho_isDensityMatrix`,
  `errataSigma_isDensityMatrix`, `errataSigma_posDef`, `errata_abs_sub`, `errata_abs_sub_le_add`,
  `errata_sym_prod_posSemidef`, `errata_traceNorm_sub`.
- **Relative operator spectrum & maximal $f$-divergence evaluation**:
  `errata_sqrt_sigma`, `errata_inv_sqrt_sigma`, `errataRelOp`, `errataRelOp_eq_of`,
  `errataRelOp_isHermitian`, `errataRelOp_posDef`, `errataRelOp_minEigenvalue`,
  `errataRelOp_maxEigenvalue`, `errata_re_trace_maxFDivergence`.
- **Disproofs of the reverse Pinsker bound & trace-norm equality claim**:
  `errata_maxFDivergence_abs_sub_one`, `errata_maxFDivergence_abs_sub_one_gt_traceNorm`,
  `errata_maxFDivergence_chi2`, `errata_maxFDivergence_x_sq_sub_one`, `errata_binette_rhs_chi2`,
  `errata_theorem4_counterexample`, `errata_theorem4_quantumChiSq_counterexample`.
- **Disproofs of the normal-product spectral & Lagrange-interpolation claims**:
  `errataNormalA`, `errataNormalB`, `errataNormalA_isHermitian`, `errataNormalA_isStarNormal`,
  `errataNormalB_isHermitian`, `errataNormalB_isStarNormal`, `errataNormalAB_sq_zero`,
  `errataNormalAB_ne_zero`, `errataNormalAB_not_isStarNormal`,
  `errataNormalAB_not_orthonormal_diagonalizable`, `errataNormalAB_spectrum`,
  `errataNormalAB_lagrange_zero_fails`, `errataNormalAB_negative_eigenvalue_fin_one`.

## Source correspondence

Corresponds to `paper.tex`:
- Section III.B, Theorem 4 (Eqs. (49)–(50), lines 628–643) and proof line 646 citing
  `[7, Eq. (64)]` (Matsumoto 2018): `errataRho` through
  `errata_theorem4_quantumChiSq_counterexample`.
- Appendix, Lemma 1 (Eqs. (57)–(59), lines 795–816), proof lines 802–804:
  `errataNormalA` through `errataNormalAB_negative_eigenvalue_fin_one`.

## Formalization Notes

1. **Section III.B, Theorem 4 (Eqs. (49)–(50), lines 628–643) and line 646**: Line 646 asserts
   that $|\rho - \sigma| \le \rho + \sigma$ (Eq. (49)) implies coincidence of the maximal
   $f$-divergence for $f(x) = |x - 1|$ with the trace distance $\|\rho - \sigma\|_1$, and
   Theorem 4 uses this to state Eq. (50),
   $D_f(\rho \| \sigma) \le \frac{\|\rho - \sigma\|_1}{2}
   (\frac{f(m)}{1 - m} + \frac{f(M)}{M - 1})$, whenever $|\rho - \sigma| \le \rho + \sigma$. For
   the strictly positive-definite qubit states
   $\rho = \frac{1}{4}\bigl(\begin{smallmatrix} 3 & -1 \\ -1 & 1 \end{smallmatrix}\bigr)$ and
   $\sigma = \mathrm{diag}(3/4, 1/4)$, $|\rho - \sigma| = \frac{1}{4} I \le \rho + \sigma$ holds
   strictly (in fact the auxiliary anticommutator positivity $\rho\sigma + \sigma\rho \ge 0$ also
   holds), yet $D_{|x - 1|}^{\max}(\rho \| \sigma) = 1/\sqrt{3} > 1/2 = \|\rho - \sigma\|_1$,
   and for $f(x) = (x - 1)^2$ the quantum $\chi^2$-divergence equals $1/3$ while the right-hand
   side of Eq. (50) equals $1/(2\sqrt{3}) < 1/3$.
2. **Appendix, Lemma 1 (Eqs. (57)–(59), lines 795–816)**: The proof assumes on lines 802–804
   that for normal operators $A, B$, the product $AB$ admits an orthonormal spectral decomposition
   $AB = \sum_i \lambda_i |u_i\rangle\langle u_i|$ with $\lambda_i \ge 0$ and satisfies
   $f(AB) = P(AB)$ for a Lagrange interpolant $P$ on the eigenvalues. For $A_1 = (1)$ and
   $B_1 = (-1)$ on $\mathbb{C}^1$, $A_1 B_1$ has eigenvalue $-1 < 0$; for
   $A = \mathrm{diag}(1, -1)$ and $B = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}
   \bigr)$ on $\mathbb{C}^2$, $AB \ne 0$ satisfies $(AB)^2 = 0$, is neither normal nor
   diagonalizable in an orthonormal basis, has spectrum $\{0\}$, and satisfies $P(AB) = 0 \ne AB$
   for the Lagrange interpolant $P$ of $f(z) = z$ on $\{0\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_14340

open scoped ComplexOrder Matrix MatrixOrder

/-! ### Private Functional-Calculus and Scalar Helpers -/

private lemma cfc_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (d i : ℂ)) = Matrix.diagonal fun i ↦ (f (d i) : ℂ) := by
  let D : Matrix n n ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian := by
    simp [D, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  ext a b
  let E : Matrix n n ℂ := Matrix.of fun r c ↦ if r = b ∧ c = b then (1 : ℂ) else 0
  let S : Matrix n n ℂ := algebraMap ℝ (Matrix n n ℂ) (d b)
  have hS : S.IsHermitian := by
    simp [S, Algebra.algebraMap_eq_smul_one, Matrix.IsHermitian]
  have hcomm : D * E = E * S := by
    ext r c
    have hL : (D * E) r c = if r = b ∧ c = b then (d b : ℂ) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · by_cases hrb : r = b <;> by_cases hcb : c = b <;>
          simp [D, E, hrb, hcb]
      · intro k _ hkb
        simp [E, hkb]
      · intro hb
        exact False.elim (hb (Finset.mem_univ b))
    have hR : (E * S) r c = if r = b ∧ c = b then (d b : ℂ) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · by_cases hrb : r = b <;> by_cases hcb : c = b
        · subst hrb; subst hcb; simp [E, S, Algebra.algebraMap_eq_smul_one]
        · subst hrb
          simp only [E, S, Algebra.algebraMap_eq_smul_one, Matrix.of_apply, true_and, hcb,
            ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, Ne.symm hcb, smul_zero, mul_zero]
        · simp [E, hrb]
        · simp [E, hrb]
      · intro k _ hkb
        simp [E, hkb]
      · intro hb
        exact False.elim (hb (Finset.mem_univ b))
    rw [hL, hR]
  have hcfc := congrFun (congrFun (hD.cfc_mul_eq_mul_cfc hS hcomm f) a) b
  rw [cfc_algebraMap] at hcfc
  have hLHS : (cfc f D * E) a b = cfc f D a b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp [E]
    · intro k _ hkb
      simp [E, hkb]
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  have hRHS : (E * algebraMap ℝ (Matrix n n ℂ) (f (d b))) a b =
      (Matrix.diagonal fun i ↦ (f (d i) : ℂ)) a b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · by_cases hab : a = b <;>
        simp [E, Algebra.algebraMap_eq_smul_one, hab]
    · intro k _ hkb
      simp [E, hkb]
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  rw [← hLHS, ← hRHS]
  exact hcfc

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  RCLike.ofReal_nonneg.mpr hr

private lemma sqrt_three_cast_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private lemma sqrt_three_cast_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma sqrt_two_cast_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private lemma sqrt_two_cast_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-! ### Counterexample 1: Reverse Pinsker Bound and Maximal Trace-Distance Condition -/

section CounterexampleOne

/-- Unnormalized Hadamard involution `U = (1 / √2) * [[1, 1], [1, -1]]` on `Fin 2`. -/
def errataHadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- Unrotated qubit density matrix `ρ₀ = (1 / 4) * [[1, 1], [1, 3]]`. -/
def errataRhoOrig : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 4
    else if i = 1 ∧ j = 1 then 3 / 4
    else 1 / 4

/-- Unrotated qubit density matrix `σ₀ = (1 / 4) * [[2, 1], [1, 2]]`. -/
def errataSigmaOrig : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4

/-- Hadamard-rotated qubit density matrix `ρ = (1 / 4) * [[3, -1], [-1, 1]]`. -/
def errataRho : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 3 / 4
    else if i = 1 ∧ j = 1 then 1 / 4
    else -1 / 4

/-- Hadamard-rotated diagonal qubit density matrix `σ = diag(3 / 4, 1 / 4)`. -/
def errataSigma : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 3 / 4
    else if i = 1 ∧ j = 1 then 1 / 4
    else 0

/-- `errataSigma` coincides with `Matrix.diagonal ![3 / 4, 1 / 4]`. -/
theorem errataSigma_eq_diagonal : errataSigma = Matrix.diagonal ![(3 / 4 : ℂ), 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errataSigma]

/-- `errataHadamard` is Hermitian. -/
theorem errataHadamard_isHermitian : errataHadamard.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errataHadamard, Complex.conj_ofReal]

/-- `errataHadamard` is involutive: `U * U = 1`. -/
theorem errataHadamard_mul_self : errataHadamard * errataHadamard = 1 := by
  have h2 := sqrt_two_cast_ne_zero
  have h2sq := sqrt_two_cast_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errataHadamard, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [h2]; rw [h2sq]
  · field_simp [h2]; rw [h2sq]; norm_num

/-- `errataHadamard` is unitary: `Uᴴ * U = 1`. -/
theorem errataHadamard_conjTranspose_mul_self : errataHadamardᴴ * errataHadamard = 1 := by
  rw [errataHadamard_isHermitian.eq, errataHadamard_mul_self]

/-- Conjugating `errataRhoOrig` by `errataHadamard` yields `errataRho`. -/
theorem errataHadamard_conj_rhoOrig :
    errataHadamard * errataRhoOrig * errataHadamard = errataRho := by
  have h2 := sqrt_two_cast_ne_zero
  have h2sq := sqrt_two_cast_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errataHadamard, errataRhoOrig, errataRho, Matrix.mul_apply, Fin.sum_univ_two] <;>
    · field_simp [h2]; rw [h2sq]; norm_num

/-- Conjugating `errataSigmaOrig` by `errataHadamard` yields `errataSigma`. -/
theorem errataHadamard_conj_sigmaOrig :
    errataHadamard * errataSigmaOrig * errataHadamard = errataSigma := by
  have h2 := sqrt_two_cast_ne_zero
  have h2sq := sqrt_two_cast_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errataHadamard, errataSigmaOrig, errataSigma, Matrix.mul_apply, Fin.sum_univ_two] <;>
    · field_simp [h2]; rw [h2sq]; norm_num

/-- `errataRho` is Hermitian. -/
theorem errataRho_isHermitian : errataRho.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errataRho]

/-- `errataRho` is positive semidefinite, via the sum-of-squares identity
`3 |v₀|² - 2 Re(v̄₀ v₁) + |v₁|² = 2 |v₀|² + |v₀ - v₁|² ≥ 0`. -/
theorem errataRho_posSemidef : errataRho.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg errataRho_isHermitian fun x ↦ ?_
  have hid : star x ⬝ᵥ errataRho *ᵥ x =
      (1 / 2 : ℂ) * (star (x 0) * x 0) + (1 / 4 : ℂ) * (star (x 0 - x 1) * (x 0 - x 1)) := by
    simp [errataRho, Fin.sum_univ_two, dotProduct, Matrix.mulVec]
    ring
  rw [hid]
  exact add_nonneg (mul_nonneg (by simp) (star_mul_self_nonneg _))
    (mul_nonneg (by simp) (star_mul_self_nonneg _))

/-- `errataRho` is strictly positive definite. -/
theorem errataRho_posDef : errataRho.PosDef := by
  rw [errataRho_isHermitian.posDef_fin_two_iff_trace_pos_and_det_pos]
  have htr : errataRho.trace = 1 := by
    simp [errataRho, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hdet : errataRho.det = 1 / 8 := by
    rw [Matrix.det_fin_two]
    simp [errataRho]
    norm_num
  rw [htr, hdet]
  exact ⟨by norm_num, by norm_num⟩

/-- `errataRho` is a quantum density matrix (`PosSemidef` and `trace = 1`). -/
theorem errataRho_isDensityMatrix : errataRho.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨errataRho_posSemidef, ?_⟩
  simp [errataRho, Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- `errataSigma` is Hermitian. -/
theorem errataSigma_isHermitian : errataSigma.IsHermitian := by
  rw [errataSigma_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `errataSigma` is strictly positive definite. -/
theorem errataSigma_posDef : errataSigma.PosDef := by
  rw [errataSigma_eq_diagonal]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- `errataSigma` is positive semidefinite. -/
theorem errataSigma_posSemidef : errataSigma.PosSemidef :=
  errataSigma_posDef.posSemidef

/-- `errataSigma` is a quantum density matrix (`PosSemidef` and `trace = 1`). -/
theorem errataSigma_isDensityMatrix : errataSigma.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨errataSigma_posSemidef, ?_⟩
  simp [errataSigma, Matrix.trace, Fin.sum_univ_two]
  norm_num

/-- `errataRhoOrig` is a quantum density matrix. -/
theorem errataRhoOrig_isDensityMatrix : errataRhoOrig.IsDensityMatrix := by
  have hconj : errataHadamard * errataRho * errataHadamardᴴ = errataRhoOrig := by
    rw [errataHadamard_isHermitian.eq, ← errataHadamard_conj_rhoOrig]
    calc errataHadamard * (errataHadamard * errataRhoOrig * errataHadamard) * errataHadamard
        = (errataHadamard * errataHadamard) * errataRhoOrig *
            (errataHadamard * errataHadamard) := by simp only [Matrix.mul_assoc]
      _ = errataRhoOrig := by rw [errataHadamard_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [← hconj]
  exact errataRho_isDensityMatrix.conj_of_conjTranspose_mul_self
    errataHadamard_conjTranspose_mul_self

/-- `errataSigmaOrig` is strictly positive definite. -/
theorem errataSigmaOrig_posDef : errataSigmaOrig.PosDef := by
  have hconj : errataHadamard * errataSigma * errataHadamardᴴ = errataSigmaOrig := by
    rw [errataHadamard_isHermitian.eq, ← errataHadamard_conj_sigmaOrig]
    calc errataHadamard * (errataHadamard * errataSigmaOrig * errataHadamard) * errataHadamard
        = (errataHadamard * errataHadamard) * errataSigmaOrig *
            (errataHadamard * errataHadamard) := by simp only [Matrix.mul_assoc]
      _ = errataSigmaOrig := by rw [errataHadamard_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [← hconj]
  have hunit : IsUnit errataHadamard := by
    refine ⟨⟨errataHadamard, errataHadamard, errataHadamard_mul_self, errataHadamard_mul_self⟩,
      rfl⟩
  exact errataSigma_posDef.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hunit)

/-- `errataSigmaOrig` is a quantum density matrix. -/
theorem errataSigmaOrig_isDensityMatrix : errataSigmaOrig.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨errataSigmaOrig_posDef.posSemidef, ?_⟩
  simp [errataSigmaOrig, Matrix.trace]

/-- `(errataRho - errataSigma) ^ 2 = ((1 / 4 : ℝ) • 1) ^ 2`. -/
theorem errataRho_sub_errataSigma_sq :
    (errataRho - errataSigma) ^ 2 = ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 := by
  rw [sq, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errataRho, errataSigma, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The operator modulus of `errataRho - errataSigma` is `(1 / 4 : ℝ) • 1`. -/
theorem errata_abs_sub :
    CFC.abs (errataRho - errataSigma) = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [CFC.abs]
  refine CFC.sqrt_unique ?_ ?_
  · have hHerm : (errataRho - errataSigma).IsHermitian :=
      errataRho_isHermitian.sub errataSigma_isHermitian
    rw [Matrix.star_eq_conjTranspose, hHerm.eq, ← pow_two, ← pow_two]
    exact errataRho_sub_errataSigma_sq.symm
  · exact Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosDef.one.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 4))

/-- `errataRho` and `errataSigma` satisfy the operator-modulus inequality
`CFC.abs (errataRho - errataSigma) ≤ errataRho + errataSigma`. -/
theorem errata_abs_sub_le_add : CFC.abs (errataRho - errataSigma) ≤ errataRho + errataSigma := by
  rw [errata_abs_sub, Matrix.le_iff]
  have hHerm :
      (errataRho + errataSigma - (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    refine (errataRho_isHermitian.add errataSigma_isHermitian).sub ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hid :
      star x ⬝ᵥ (errataRho + errataSigma - (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ x =
        star (x 0) * x 0 + (1 / 4 : ℂ) * (star (x 0 - x 1) * (x 0 - x 1)) := by
    simp [errataRho, errataSigma, Fin.sum_univ_two, dotProduct, Matrix.mulVec]
    ring
  rw [hid]
  exact add_nonneg (star_mul_self_nonneg _) (mul_nonneg (by simp) (star_mul_self_nonneg _))

/-- `errataRho` and `errataSigma` also satisfy the stronger anticommutator positivity condition
`(errataRho * errataSigma + errataSigma * errataRho).PosSemidef`. -/
theorem errata_sym_prod_posSemidef :
    (errataRho * errataSigma + errataSigma * errataRho).PosSemidef := by
  have hHerm : (errataRho * errataSigma + errataSigma * errataRho).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, errataRho_isHermitian.eq, errataSigma_isHermitian.eq, add_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hid :
      star x ⬝ᵥ (errataRho * errataSigma + errataSigma * errataRho) *ᵥ x =
        (5 / 8 : ℂ) * (star (x 0) * x 0) +
          (1 / 8 : ℂ) * (star (2 * x 0 - x 1) * (2 * x 0 - x 1)) := by
    simp [errataRho, errataSigma, Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.mul_apply]
    ring
  rw [hid]
  have h1 : (0 : ℂ) ≤ 5 / 8 := by simpa using ofReal_nonneg_complex (by norm_num : (0 : ℝ) ≤ 5 / 8)
  exact add_nonneg (mul_nonneg h1 (star_mul_self_nonneg _))
    (mul_nonneg (by simp) (star_mul_self_nonneg _))

/-- The trace distance between `errataRho` and `errataSigma` equals `1 / 2`. -/
theorem errata_traceNorm_sub : (errataRho - errataSigma).traceNorm = 1 / 2 := by
  set D := errataRho - errataSigma
  have hpos : (CFC.abs D).PosSemidef := Matrix.posSemidef_abs D
  have htr : D.traceNorm = RCLike.re (CFC.abs D).trace := by
    rw [Matrix.traceNorm_eq_sum_singularValues, ← hpos.traceNorm_eq_re_trace,
      hpos.isHermitian.traceNorm_eq_sum_abs_eigenvalues₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs,
      abs_of_nonneg (hpos.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hpos |>.trans
        (hpos.isHermitian.minEigenvalue_le_eigenvalues₀ i))]
  rw [htr, errata_abs_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- `CFC.sqrt errataSigma = Matrix.diagonal ![Real.sqrt 3 / 2, 1 / 2]`. -/
theorem errata_sqrt_sigma :
    CFC.sqrt errataSigma = Matrix.diagonal ![(Real.sqrt 3 / 2 : ℂ), 1 / 2] := by
  refine CFC.sqrt_unique ?_ ?_
  · have h3sq := sqrt_three_cast_sq
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [errataSigma, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 4 : ℂ) * h3sq
    · norm_num
  · refine Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal fun i ↦ ?_)
    fin_cases i
    · simpa using ofReal_nonneg_complex (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)
    · simp

/-- `(CFC.sqrt errataSigma)⁻¹ = Matrix.diagonal ![2 / Real.sqrt 3, 2]`. -/
theorem errata_inv_sqrt_sigma :
    (CFC.sqrt errataSigma)⁻¹ = Matrix.diagonal ![(2 / Real.sqrt 3 : ℂ), 2] := by
  rw [errata_sqrt_sigma]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The Hermitian relative operator `H = σ⁻¹/² ρ σ⁻¹/²` for `errataRho` and `errataSigma`. -/
def errataRelOp : Matrix (Fin 2) (Fin 2) ℂ :=
  (CFC.sqrt errataSigma)⁻¹ * errataRho * (CFC.sqrt errataSigma)⁻¹

/-- Explicit matrix entries of `errataRelOp`: `1` on the diagonal and `-(1 / √3)` off-diagonal. -/
theorem errataRelOp_eq_of :
    errataRelOp = Matrix.of fun i j ↦ if i = j then (1 : ℂ) else -(1 / Real.sqrt 3 : ℂ) := by
  rw [errataRelOp, errata_inv_sqrt_sigma]
  have h3 := sqrt_three_cast_ne_zero
  have h3sq := sqrt_three_cast_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errataRho, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [h3]; rw [h3sq]; norm_num
  · field_simp [h3]; norm_num
  · field_simp [h3]; norm_num
  · norm_num

/-- `errataRelOp` is Hermitian. -/
theorem errataRelOp_isHermitian : errataRelOp.IsHermitian := by
  rw [errataRelOp_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal]

/-- `errataRelOp` is strictly positive definite. -/
theorem errataRelOp_posDef : errataRelOp.PosDef := by
  rw [errataRelOp_isHermitian.posDef_fin_two_iff_trace_pos_and_det_pos]
  have htr : errataRelOp.trace = 2 := by
    rw [errataRelOp_eq_of]
    simp [Matrix.trace]
  have hdet : errataRelOp.det = 2 / 3 := by
    rw [errataRelOp_eq_of, Matrix.det_fin_two]
    simp only [Matrix.of_apply, zero_ne_one, ↓reduceIte, one_ne_zero, mul_one]
    have h3 := sqrt_three_cast_ne_zero
    have h3sq := sqrt_three_cast_sq
    field_simp [h3]
    rw [h3sq]
    norm_num
  rw [htr, hdet]
  exact ⟨by norm_num, by norm_num⟩

/-- Smallest eigenvalue of `errataRelOp`: `λ_min(H) = 1 - 1 / √3`. -/
theorem errataRelOp_minEigenvalue :
    errataRelOp_isHermitian.minEigenvalue = 1 - 1 / Real.sqrt 3 := by
  rw [errataRelOp_isHermitian.minEigenvalue_fin_two]
  have htr : RCLike.re errataRelOp.trace = 2 := by
    rw [errataRelOp_eq_of]
    simp [Matrix.trace]
  have hdet : RCLike.re errataRelOp.det = 2 / 3 := by
    rw [errataRelOp_eq_of, Matrix.det_fin_two]
    simp only [Matrix.of_apply, zero_ne_one, ↓reduceIte, one_ne_zero, mul_one, mul_neg, neg_mul,
      neg_neg, sub_eq_add_neg, map_add, map_neg, RCLike.one_re]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hre : RCLike.re ((1 / (Real.sqrt 3 : ℂ)) * (1 / (Real.sqrt 3 : ℂ))) = 1 / 3 := by
      have hcast : ((1 / (Real.sqrt 3 : ℂ)) * (1 / (Real.sqrt 3 : ℂ))) =
          RCLike.ofReal ((1 / Real.sqrt 3) * (1 / Real.sqrt 3)) := by
        simp [RCLike.ofReal_mul]
      rw [hcast, RCLike.ofReal_re]
      field_simp [h3]
      linarith
    rw [hre]
    norm_num
  have hdisc : (RCLike.re errataRelOp.trace) ^ 2 - 4 * RCLike.re errataRelOp.det =
      (2 / Real.sqrt 3) ^ 2 := by
    rw [htr, hdet]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [h3]
    linarith
  rw [hdisc, Real.sqrt_sq (by positivity), htr]
  ring

/-- Largest eigenvalue of `errataRelOp`: `λ_max(H) = 1 + 1 / √3`. -/
theorem errataRelOp_maxEigenvalue :
    errataRelOp_isHermitian.maxEigenvalue = 1 + 1 / Real.sqrt 3 := by
  have hsum := errataRelOp_isHermitian.add_eigenvalues_fin_two
  have htr : RCLike.re errataRelOp.trace = 2 := by
    rw [errataRelOp_eq_of]
    simp [Matrix.trace]
  linarith [errataRelOp_minEigenvalue]

private def errataRelUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 1

private lemma errataRelUnitary_conjTranspose_mul_self :
    errataRelUnitaryᴴ * errataRelUnitary = 1 := by
  have h2 := sqrt_two_cast_ne_zero
  have h2sq := sqrt_two_cast_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errataRelUnitary, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  · field_simp [h2]; rw [h2sq]; norm_num
  · field_simp [h2]; rw [h2sq]

private lemma errataRelUnitary_mul_conjTranspose_self :
    errataRelUnitary * errataRelUnitaryᴴ = 1 := by
  have h2 := sqrt_two_cast_ne_zero
  have h2sq := sqrt_two_cast_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errataRelUnitary, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  · field_simp [h2]; rw [h2sq]
  · field_simp [h2]; rw [h2sq]; norm_num

private lemma errataRelOp_mul_unitary :
    errataRelOp * errataRelUnitary =
      errataRelUnitary *
        Matrix.diagonal fun i : Fin 2 ↦
          ((![1 + 1 / Real.sqrt 3, 1 - 1 / Real.sqrt 3] i : ℝ) : ℂ) := by
  have h2 := sqrt_two_cast_ne_zero
  have h3 := sqrt_three_cast_ne_zero
  rw [errataRelOp_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errataRelUnitary, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [h2, h3]
  · field_simp [h2, h3]; ring
  · field_simp [h2, h3]; ring
  · field_simp [h2, h3]; ring

/-- Exact trace formula for `CFC.sqrt errataSigma * cfc f errataRelOp * CFC.sqrt errataSigma`
for any real function `f : ℝ → ℝ`. -/
theorem errata_re_trace_maxFDivergence (f : ℝ → ℝ) :
    RCLike.re (CFC.sqrt errataSigma * cfc f errataRelOp * CFC.sqrt errataSigma).trace =
      (1 / 2) * f (1 + 1 / Real.sqrt 3) + (1 / 2) * f (1 - 1 / Real.sqrt 3) := by
  let d : Fin 2 → ℝ := ![1 + 1 / Real.sqrt 3, 1 - 1 / Real.sqrt 3]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian := by
    simp [D, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  have hcfc : cfc f errataRelOp = errataRelUnitary * cfc f D * errataRelUnitaryᴴ := by
    have hinter := errataRelOp_isHermitian.cfc_mul_eq_mul_cfc hD errataRelOp_mul_unitary f
    calc cfc f errataRelOp
        = cfc f errataRelOp * (errataRelUnitary * errataRelUnitaryᴴ) := by
          rw [errataRelUnitary_mul_conjTranspose_self, Matrix.mul_one]
      _ = (cfc f errataRelOp * errataRelUnitary) * errataRelUnitaryᴴ := by
          rw [Matrix.mul_assoc]
      _ = errataRelUnitary * cfc f D * errataRelUnitaryᴴ := by
          rw [hinter]
  have hcfcD : cfc f D = Matrix.diagonal fun i ↦ (f (d i) : ℂ) := cfc_diagonal_ofReal d f
  have hmid : errataRelUnitaryᴴ * errataSigma * errataRelUnitary =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 / 2 else 1 / 4 := by
    have h2 := sqrt_two_cast_ne_zero
    have h2sq := sqrt_two_cast_sq
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [errataRelUnitary, errataSigma, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.conj_ofReal] <;>
      · field_simp [h2]; rw [h2sq]; norm_num
  have hassoc :
      (errataRelUnitary * cfc f D * errataRelUnitaryᴴ * errataSigma).trace =
        (cfc f D * (errataRelUnitaryᴴ * errataSigma * errataRelUnitary)).trace := by
    have h1 : errataRelUnitary * cfc f D * errataRelUnitaryᴴ * errataSigma =
        errataRelUnitary * (cfc f D * errataRelUnitaryᴴ * errataSigma) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have htr : (CFC.sqrt errataSigma * cfc f errataRelOp * CFC.sqrt errataSigma).trace =
      RCLike.ofReal ((1 / 2 : ℝ) * f (d 0) + (1 / 2 : ℝ) * f (d 1)) := by
    rw [errataSigma_posSemidef.trace_sqrt_mul_mul_sqrt, hcfc, hassoc, hcfcD, hmid]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, RCLike.ofReal_add, RCLike.ofReal_mul]
    ring
  rw [htr, RCLike.ofReal_re]
  simp [d]

/-- For `f(x) = |x - 1|`, the maximal $f$-divergence of `(errataRho, errataSigma)` is `1 / √3`. -/
theorem errata_maxFDivergence_abs_sub_one :
    RCLike.re (CFC.sqrt errataSigma * cfc (fun x : ℝ ↦ |x - 1|) errataRelOp *
      CFC.sqrt errataSigma).trace = 1 / Real.sqrt 3 := by
  rw [errata_re_trace_maxFDivergence]
  have hpos : 0 ≤ 1 / Real.sqrt 3 := by positivity
  simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_nonneg hpos]
  ring

/-- Counterexample to the claim that `|ρ - σ| ≤ ρ + σ` implies
`D_{|x - 1|}^{max}(ρ ‖ σ) = ‖ρ - σ‖₁`: here `1 / 2 < 1 / √3`. -/
theorem errata_maxFDivergence_abs_sub_one_gt_traceNorm :
    (errataRho - errataSigma).traceNorm <
      RCLike.re (CFC.sqrt errataSigma * cfc (fun x : ℝ ↦ |x - 1|) errataRelOp *
        CFC.sqrt errataSigma).trace := by
  rw [errata_traceNorm_sub, errata_maxFDivergence_abs_sub_one]
  have hsqrt3_lt_two : Real.sqrt 3 < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact one_div_lt_one_div_of_lt (by positivity) hsqrt3_lt_two

/-- For `f(x) = (x - 1) ^ 2`, the maximal $f$-divergence (quantum `χ²`-divergence) of
`(errataRho, errataSigma)` equals `1 / 3`. -/
theorem errata_maxFDivergence_chi2 :
    RCLike.re (CFC.sqrt errataSigma * cfc (fun x : ℝ ↦ (x - 1) ^ 2) errataRelOp *
      CFC.sqrt errataSigma).trace = 1 / 3 := by
  rw [errata_re_trace_maxFDivergence]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, neg_sq]
  field_simp [h3]
  linarith

/-- For `f(x) = x ^ 2 - 1`, the maximal $f$-divergence of `(errataRho, errataSigma)` also
equals `1 / 3`. -/
theorem errata_maxFDivergence_x_sq_sub_one :
    RCLike.re (CFC.sqrt errataSigma * cfc (fun x : ℝ ↦ x ^ 2 - 1) errataRelOp *
      CFC.sqrt errataSigma).trace = 1 / 3 := by
  rw [errata_re_trace_maxFDivergence]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [h3]
  linarith

/-- For `f(x) = (x - 1) ^ 2`, the reverse-Pinsker upper bound expression at
`(errataRho, errataSigma)` equals `1 / (2 * √3)`. -/
theorem errata_binette_rhs_chi2 :
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
    let m := errataRelOp_isHermitian.minEigenvalue
    let M := errataRelOp_isHermitian.maxEigenvalue
    (errataRho - errataSigma).traceNorm / 2 * (f m / (1 - m) + f M / (M - 1)) =
      1 / (2 * Real.sqrt 3) := by
  dsimp only
  rw [errata_traceNorm_sub, errataRelOp_minEigenvalue, errataRelOp_maxEigenvalue]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [sub_sub_cancel, add_sub_cancel_left, sub_sub_cancel_left, neg_sq]
  field_simp [h3]
  linarith

/-- Full counterexample to the quantum reverse Pinsker inequality for `f(x) = (x - 1) ^ 2`:
`f` is convex on `[0, ∞)` with `f(1) = 0`, `errataRho` and `errataSigma` are density matrices
satisfying `CFC.abs (errataRho - errataSigma) ≤ errataRho + errataSigma` (and even
`errataRho * errataSigma + errataSigma * errataRho ≥ 0`), yet the reverse-Pinsker upper bound
`1 / (2 * √3)` is strictly smaller than `D_f^{max}(errataRho ‖ errataSigma) = 1 / 3`. -/
theorem errata_theorem4_counterexample :
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
    let m := errataRelOp_isHermitian.minEigenvalue
    let M := errataRelOp_isHermitian.maxEigenvalue
    ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧
      (errataRho - errataSigma).traceNorm / 2 * (f m / (1 - m) + f M / (M - 1)) =
        1 / (2 * Real.sqrt 3) ∧
      (errataRho - errataSigma).traceNorm / 2 * (f m / (1 - m) + f M / (M - 1)) <
        RCLike.re (CFC.sqrt errataSigma * cfc f errataRelOp * CFC.sqrt errataSigma).trace := by
  dsimp only
  refine ⟨?_, by norm_num, errata_binette_rhs_chi2, ?_⟩
  · refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [smul_eq_mul]
    have hsq : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
        a * b * (x - y) ^ 2 := by
      calc a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2
          = a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - (a + b)) ^ 2 := by rw [hab]
        _ = (a + b) * (a * (x - 1) ^ 2 + b * (y - 1) ^ 2) -
              (a * x + b * y - (a + b)) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    linarith
  · rw [errata_binette_rhs_chi2, errata_maxFDivergence_chi2]
    have hgt : (3 : ℝ) / 2 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- Direct counterexample stated in terms of `IsQuantumFDivergence`, `maxFDivergence`, and
`quantumChiSq`: `errataRho` and `errataSigma` are strictly positive-definite density matrices
satisfying `CFC.abs (errataRho - errataSigma) ≤ errataRho + errataSigma`, `quantumChiSq` is a
quantum $f$-divergence for `f(x) = (x - 1) ^ 2`, yet
`D_{|x - 1|}^{max}(errataRho ‖ errataSigma) > ‖errataRho - errataSigma‖₁` and the trace-norm
reverse Pinsker upper bound strictly fails for `quantumChiSq`. -/
theorem errata_theorem4_quantumChiSq_counterexample :
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
    let hrel := (relOp_posSemidef errataRho_isDensityMatrix.posSemidef errataSigma).isHermitian
    let m := hrel.minEigenvalue
    let M := hrel.maxEigenvalue
    errataRho.IsDensityMatrix ∧
      errataSigma.IsDensityMatrix ∧
      errataSigma.PosDef ∧
      CFC.abs (errataRho - errataSigma) ≤ errataRho + errataSigma ∧
      IsQuantumFDivergence.{0} f quantumChiSq ∧
      (errataRho - errataSigma).traceNorm < maxFDivergence (fun x ↦ |x - 1|) errataRho errataSigma ∧
      ((errataRho - errataSigma).traceNorm / 2) * (f m / (1 - m) + f M / (M - 1)) <
        quantumChiSq errataRho errataSigma := by
  intro f hrel m M
  have hrel_eq : relOp errataRho errataSigma = errataRelOp := by rw [relOp_def]; rfl
  have hm_eq : m = errataRelOp_isHermitian.minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr hrel_eq hrel errataRelOp_isHermitian
  have hM_eq : M = errataRelOp_isHermitian.maxEigenvalue := by
    have hcongr : ∀ {A B : Matrix (Fin 2) (Fin 2) ℂ},
        A = B → ∀ (hA : A.IsHermitian) (hB : B.IsHermitian),
          hA.maxEigenvalue = hB.maxEigenvalue := by
      rintro A _ rfl _ _; rfl
    exact hcongr hrel_eq hrel errataRelOp_isHermitian
  have hmax_abs :
      maxFDivergence (fun x ↦ |x - 1|) errataRho errataSigma =
        RCLike.re (CFC.sqrt errataSigma * cfc (fun x : ℝ ↦ |x - 1|) errataRelOp *
          CFC.sqrt errataSigma).trace := by
    rw [maxFDivergence_def]; rfl
  have hchi_eq :
      quantumChiSq errataRho errataSigma =
        RCLike.re (CFC.sqrt errataSigma * cfc f errataRelOp * CFC.sqrt errataSigma).trace := by
    rw [← maxFDivergence_sub_one_sq errataRho_isHermitian errataSigma_posDef, maxFDivergence_def]
    rfl
  refine ⟨errataRho_isDensityMatrix, errataSigma_isDensityMatrix, errataSigma_posDef,
    errata_abs_sub_le_add, isQuantumFDivergence_quantumChiSq_sub_one_sq.{0}, ?_, ?_⟩
  · rw [hmax_abs]; exact errata_maxFDivergence_abs_sub_one_gt_traceNorm
  · rw [hm_eq, hM_eq, hchi_eq]; exact errata_theorem4_counterexample.2.2.2

end CounterexampleOne

/-!
### Counterexample 2: Spectral Decomposition and Lagrange Interpolation for Products of Normals
-/

section CounterexampleTwo

/-- First Hermitian (hence normal) `2 × 2` matrix `A = diag(1, -1)`. -/
def errataNormalA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- Second Hermitian (hence normal) `2 × 2` matrix `B = [[1, 1], [1, 1]]`. -/
def errataNormalB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1

/-- `errataNormalA` is Hermitian. -/
theorem errataNormalA_isHermitian : errataNormalA.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errataNormalA]

/-- `errataNormalA` is normal. -/
theorem errataNormalA_isStarNormal : IsStarNormal errataNormalA :=
  errataNormalA_isHermitian.isSelfAdjoint.isStarNormal

/-- `errataNormalB` is Hermitian. -/
theorem errataNormalB_isHermitian : errataNormalB.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errataNormalB]

/-- `errataNormalB` is normal. -/
theorem errataNormalB_isStarNormal : IsStarNormal errataNormalB :=
  errataNormalB_isHermitian.isSelfAdjoint.isStarNormal

/-- Explicit entries of `errataNormalA * errataNormalB = [[1, 1], [-1, -1]]`. -/
theorem errataNormalAB_eq_of :
    errataNormalA * errataNormalB = Matrix.of fun i _ ↦ if i = 0 then 1 else -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [errataNormalA, errataNormalB, Matrix.mul_apply, Fin.sum_univ_two]

/-- `(errataNormalA * errataNormalB) ^ 2 = 0`. -/
theorem errataNormalAB_sq_zero : (errataNormalA * errataNormalB) ^ 2 = 0 := by
  rw [sq, errataNormalAB_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `errataNormalA * errataNormalB ≠ 0`. -/
theorem errataNormalAB_ne_zero : errataNormalA * errataNormalB ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [errataNormalAB_eq_of] at h00
  simp at h00

/-- The product `errataNormalA * errataNormalB` of two normal matrices is not normal. -/
theorem errataNormalAB_not_isStarNormal : ¬ IsStarNormal (errataNormalA * errataNormalB) := by
  intro h
  have hcomm : star (errataNormalA * errataNormalB) * (errataNormalA * errataNormalB) =
      (errataNormalA * errataNormalB) * star (errataNormalA * errataNormalB) := h.1
  have h01 := congrFun (congrFun hcomm 0) 1
  rw [Matrix.star_eq_conjTranspose, errataNormalAB_eq_of] at h01
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- `errataNormalA * errataNormalB` admits no orthonormal eigenbasis decomposition. -/
theorem errataNormalAB_not_orthonormal_diagonalizable :
    ¬ ∃ (u : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) (lam : Fin 2 → ℂ),
      ∀ i, (errataNormalA * errataNormalB).toEuclideanLin (u i) = lam i • u i := by
  rintro ⟨u, lam, h⟩
  set AB := errataNormalA * errataNormalB
  have hlam : ∀ i : Fin 2, lam i = 0 := by
    intro i
    have hv : AB *ᵥ (u i).ofLp = lam i • (u i).ofLp := by
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp (h i)
    have hv2 : (AB * AB) *ᵥ (u i).ofLp = (lam i * lam i) • (u i).ofLp := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
    have hzero : AB * AB = 0 := by simpa [sq] using errataNormalAB_sq_zero
    rw [hzero, Matrix.zero_mulVec] at hv2
    have hu_ne : (u i).ofLp ≠ 0 := by
      intro hu0
      have hnorm := u.orthonormal.1 i
      rw [show u i = 0 from WithLp.ofLp_injective 2 hu0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    exact mul_self_eq_zero.mp ((smul_eq_zero.mp hv2.symm).resolve_right hu_ne)
  have hlin0 : AB.toEuclideanLin = 0 := by
    apply u.toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis, h i, hlam i, zero_smul, LinearMap.zero_apply]
  exact errataNormalAB_ne_zero (Matrix.toEuclideanLin.injective (hlin0.trans (map_zero _).symm))

/-- The complex spectrum of `errataNormalA * errataNormalB` is `{0}`. -/
theorem errataNormalAB_spectrum : spectrum ℂ (errataNormalA * errataNormalB) = {0} := by
  ext z
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not,
    Set.mem_singleton_iff, errataNormalAB_eq_of, Matrix.det_fin_two]
  simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, zero_sub, zero_ne_one,
    ↓reduceIte, one_ne_zero]
  have hdet : (z - 1) * (z - -1) - -1 * - -1 = z ^ 2 := by ring
  rw [hdet]
  exact sq_eq_zero_iff

/-- On the spectrum `{0}` of `errataNormalA * errataNormalB`, the Lagrange interpolation
polynomial of `f(z) = z` is `0`, so its matrix evaluation `0` fails to equal
`errataNormalA * errataNormalB`. -/
theorem errataNormalAB_lagrange_zero_fails :
    Lagrange.interpolate ({0} : Finset ℂ) id (fun z : ℂ ↦ z) = 0 ∧
      Polynomial.aeval (errataNormalA * errataNormalB)
        (Lagrange.interpolate ({0} : Finset ℂ) id (fun z : ℂ ↦ z)) ≠
        errataNormalA * errataNormalB := by
  have hinterp : Lagrange.interpolate ({0} : Finset ℂ) id (fun z : ℂ ↦ z) = 0 := by
    rw [Lagrange.interpolate_singleton]
    simp
  refine ⟨hinterp, ?_⟩
  rw [hinterp, map_zero]
  exact errataNormalAB_ne_zero.symm

/-- Even in dimension `1`, the product of two Hermitian (hence normal) matrices `A₁ = 1` and
`B₁ = -1` has sole eigenvalue `-1 < 0`. -/
theorem errataNormalAB_negative_eigenvalue_fin_one :
    let A₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B₁ : Matrix (Fin 1) (Fin 1) ℂ := -1
    A₁.IsHermitian ∧ B₁.IsHermitian ∧ IsStarNormal A₁ ∧ IsStarNormal B₁ ∧
      (A₁ * B₁) 0 0 = -1 ∧ RCLike.re ((A₁ * B₁) 0 0) < 0 := by
  dsimp only
  refine ⟨Matrix.isHermitian_one, Matrix.isHermitian_one.neg,
    Matrix.isHermitian_one.isSelfAdjoint.isStarNormal,
    Matrix.isHermitian_one.neg.isSelfAdjoint.isStarNormal, ?_, ?_⟩
  · simp
  · simp

end CounterexampleTwo

end Papers.arxiv_2501_14340
