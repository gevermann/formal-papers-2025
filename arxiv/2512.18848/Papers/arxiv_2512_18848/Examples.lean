module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurgül Gökgöz, "Generalized Chebyshev
   Acceleration on the unit disc", arXiv:2512.18848 (v1), https://arxiv.org/abs/2512.18848v1.
   Original paper copyright (c) 2025 Nurgül Gökgöz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18848.AsymptoticRate
public import Papers.arxiv_2512_18848.GeneralizedChebyshev

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Concrete Non-Normal and Large Sparse Normal Examples

Complete formalization of the two concrete benchmark examples of Nurgül Gökgöz, *Generalized
Chebyshev Acceleration on the unit disc* (`arXiv:2512.18848v1`,
`chebydisc.tex`), instantiating and connecting all upstream modules
(`SteinerDeltoid`, `StationaryIteration`, `GeneralizedChebyshev`, and `AsymptoticRate`):

1. **Example 1 (`4 × 4` non-normal matrix, Section 3.1, , lines 252–337)**:
   - Exact complex iteration matrix `Papers.arxiv_2512_18848.ex1Matrix`, eigenvector basis
     `Papers.arxiv_2512_18848.ex1BasisP`, explicit integer inverse
     `Papers.arxiv_2512_18848.ex1BasisPInv`, diagonal eigenvalue matrix
     `Papers.arxiv_2512_18848.ex1DiagD`, and conjugate-eigenvalue partner
     `Papers.arxiv_2512_18848.ex1ConjPartner`.
   - Non-normality (`¬ IsStarNormal ex1Matrix`), exact similarity diagonalization
     $P^{-1} M P = D$, conjugate-eigenvalue partner relation, full spectrum
     $\{9/10, 2/5 + 7/10\,i, 2/5 - 7/10\,i, -1/2\}$, strict modulus ordering
     $|\lambda_4| < |\lambda_3| = |\lambda_2| < |\lambda_1|$, unique dominant eigenvalue $9/10$,
     and spectral radius $\rho(M) = 9/10 < 1$.
   - Failure of direct deltoid inclusion at $k = 1$ ($\lambda_2/\lambda_1 \notin \Delta$ and
     $\lambda_4/\lambda_1 \notin \Delta$), success at $k = 2$ ($(\mu/\lambda_1)^2 \in \Delta$ for
     all $\mu \in \sigma(M)$), and sharp non-optimality of the inscribed-disc modulus bound
     ($3^{-1/9} < \|\lambda_2/\lambda_1\| < 3^{-1/10}$, so $k = 10$ is the smallest positive
     integer satisfying $\|\mu/\lambda_1\| \le 3^{-1/k}$ for all non-dominant $\mu \in \sigma(M)$).
   - End-to-end global convergence of both `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter` and
     `Papers.arxiv_2512_18848.a2ChebyshevExactIter` applied to $M^2$ toward
     `Papers.arxiv_2512_18848.stationarySol ex1Matrix g`, together with the asymptotic parameter
     enclosure $0.816 < \alpha(81/100) < 0.817$, exact companion spectral radius
     $g(81/100) \in (0.442, 0.443)$, and fair-comparison bound $g(81/100) < (81/100)^2$.
2. **Example 2 (`1000 × 1000` sparse normal matrix family, Section 4.2, lines 396–417)**:
   - Polar disc sampling check (`0.6 * a * exp(2πi b)` is nonzero with modulus at most $3/5$ for
     $(a, b) \in [0, 1] \times [0, 1]$ with $0 < a$).
   - Dimension $100 + 900 = 1000$, normality, invertibility when all diagonal entries are nonzero,
     support bound $\le 10900$ for both $M$ and $M^*$, unique dominant eigenvalue $9/10$, and
     spectral radius $9/10 < 1$ for `Papers.arxiv_2512_18848.sparseNormalMatrix d U₀ σ`.
   - Inscribed-disc modulus bound $\|\mu / (9/10)\| \le 3^{-1/3}$ for non-dominant eigenvalues,
     deltoid membership $(\mu / (9/10))^3 \in \Delta$ at $k = 3$, practicality verification
     $z_*^{1/3} < 9/10$, asymptotic rate enclosure $0.363 < g(729/1000) < 0.364 < ((9/10)^3)^2$,
     exact companion spectral radius on $M^3$, end-to-end convergence to the all-ones solution
     vector for every initial vector $x_0$, and an explicit non-vacuity witness.

## Main declarations

- `Papers.arxiv_2512_18848.ex1Matrix`, `Papers.arxiv_2512_18848.ex1BasisP`,
  `Papers.arxiv_2512_18848.ex1BasisPInv`, `Papers.arxiv_2512_18848.ex1DiagVec`,
  `Papers.arxiv_2512_18848.ex1DiagD`, `Papers.arxiv_2512_18848.ex1ConjPartner`.
- `Papers.arxiv_2512_18848.ex1BasisP_mul_ex1BasisPInv`,
  `Papers.arxiv_2512_18848.ex1BasisPInv_mul_ex1BasisP`,
  `Papers.arxiv_2512_18848.isUnit_ex1BasisP`, `Papers.arxiv_2512_18848.ex1BasisP_inv_eq`,
  `Papers.arxiv_2512_18848.ex1Matrix_mul_ex1BasisP`,
  `Papers.arxiv_2512_18848.ex1BasisP_inv_mul_ex1Matrix_mul_eq`,
  `Papers.arxiv_2512_18848.not_isStarNormal_ex1Matrix`,
  `Papers.arxiv_2512_18848.isConjugateEigenPartner_ex1Matrix`.
- `Papers.arxiv_2512_18848.spectrum_ex1Matrix`,
  `Papers.arxiv_2512_18848.ex1_eigenvalue_norm_strict_order`,
  `Papers.arxiv_2512_18848.dominantEigenvalues_ex1Matrix`,
  `Papers.arxiv_2512_18848.spectralRadius_ex1Matrix`,
  `Papers.arxiv_2512_18848.spectralRadius_ex1Matrix_lt_one`.
- `Papers.arxiv_2512_18848.ex1_quotient_two_notMem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.ex1_quotient_three_notMem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.ex1_quotient_four_notMem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.ex1_forall_mem_spectrum_sq_div_mem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.ex1_quotient_two_norm_bounds`,
  `Papers.arxiv_2512_18848.ex1_forall_norm_div_le_iff_ten_le`.
- `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_ex1Matrix_sq`,
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevExactIter_ex1Matrix_sq`,
  `Papers.arxiv_2512_18848.ex1_a2HyperbolicAlpha_bounds`,
  `Papers.arxiv_2512_18848.spectralRadius_a2AsymptoticCompanion_ex1Matrix_sq`,
  `Papers.arxiv_2512_18848.ex1_asymptoticRate_comparison`.
- `Papers.arxiv_2512_18848.ex2_discSample_ne_zero_and_norm_le`,
  `Papers.arxiv_2512_18848.ex2_card_index`,
  `Papers.arxiv_2512_18848.ex2_card_support_sparseNormalMatrix_le`,
  `Papers.arxiv_2512_18848.ex2_card_support_conjTranspose_sparseNormalMatrix_le`,
  `Papers.arxiv_2512_18848.ex2_zero_notMem_spectrum_and_isUnit`,
  `Papers.arxiv_2512_18848.ex2_dominantEigenvalues_sparseNormalMatrix`,
  `Papers.arxiv_2512_18848.ex2_spectralRadius_sparseNormalMatrix`,
  `Papers.arxiv_2512_18848.ex2_spectralRadius_sparseNormalMatrix_lt_one`.
- `Papers.arxiv_2512_18848.ex2_forall_mem_spectrum_norm_div_le_cube_root`,
  `Papers.arxiv_2512_18848.ex2_forall_mem_spectrum_cube_div_mem_steinerDeltoid`,
  `Papers.arxiv_2512_18848.ex2_practicalThreshold_cube_root_lt`,
  `Papers.arxiv_2512_18848.ex2_a2AsymptoticFactor_bounds`,
  `Papers.arxiv_2512_18848.ex2_spectralRadius_a2AsymptoticCompanion_cube`,
  `Papers.arxiv_2512_18848.tendsto_ex2_a2ChebyshevSimpleIter_cube`,
  `Papers.arxiv_2512_18848.tendsto_ex2_a2ChebyshevExactIter_cube`,
  `Papers.arxiv_2512_18848.exists_ex2_sparseNormalMatrix_witness`.

## Source correspondence

- `chebydisc.tex` (`arXiv:2512.18848v1`):
  - Section 3.1, Example 1 (, lines 252–337):
    `Papers.arxiv_2512_18848.ex1Matrix`, `Papers.arxiv_2512_18848.ex1BasisP`,
    `Papers.arxiv_2512_18848.ex1BasisPInv`, `Papers.arxiv_2512_18848.ex1DiagVec`,
    `Papers.arxiv_2512_18848.ex1DiagD`, `Papers.arxiv_2512_18848.ex1ConjPartner`,
    `Papers.arxiv_2512_18848.isUnit_ex1BasisP`,
    `Papers.arxiv_2512_18848.ex1BasisP_inv_mul_ex1Matrix_mul_eq`,
    `Papers.arxiv_2512_18848.not_isStarNormal_ex1Matrix`,
    `Papers.arxiv_2512_18848.isConjugateEigenPartner_ex1Matrix`,
    `Papers.arxiv_2512_18848.spectrum_ex1Matrix`,
    `Papers.arxiv_2512_18848.ex1_eigenvalue_norm_strict_order`,
    `Papers.arxiv_2512_18848.dominantEigenvalues_ex1Matrix`,
    `Papers.arxiv_2512_18848.spectralRadius_ex1Matrix`,
    `Papers.arxiv_2512_18848.spectralRadius_ex1Matrix_lt_one`,
    `Papers.arxiv_2512_18848.ex1_quotient_two_notMem_steinerDeltoid`,
    `Papers.arxiv_2512_18848.ex1_quotient_three_notMem_steinerDeltoid`,
    `Papers.arxiv_2512_18848.ex1_quotient_four_notMem_steinerDeltoid`,
    `Papers.arxiv_2512_18848.ex1_forall_mem_spectrum_sq_div_mem_steinerDeltoid`,
    `Papers.arxiv_2512_18848.ex1_quotient_two_norm_bounds`,
    `Papers.arxiv_2512_18848.ex1_forall_norm_div_le_iff_ten_le`,
    `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_ex1Matrix_sq`,
    `Papers.arxiv_2512_18848.tendsto_a2ChebyshevExactIter_ex1Matrix_sq`,
    `Papers.arxiv_2512_18848.ex1_a2HyperbolicAlpha_bounds`,
    `Papers.arxiv_2512_18848.spectralRadius_a2AsymptoticCompanion_ex1Matrix_sq`,
    `Papers.arxiv_2512_18848.ex1_asymptoticRate_comparison`.
  - Section 4.2, Example 2 (lines 396–417):
    `Papers.arxiv_2512_18848.ex2_discSample_ne_zero_and_norm_le`,
    `Papers.arxiv_2512_18848.ex2_card_index`,
    `Papers.arxiv_2512_18848.ex2_card_support_sparseNormalMatrix_le`,
    `Papers.arxiv_2512_18848.ex2_card_support_conjTranspose_sparseNormalMatrix_le`,
    `Papers.arxiv_2512_18848.ex2_zero_notMem_spectrum_and_isUnit`,
    `Papers.arxiv_2512_18848.ex2_dominantEigenvalues_sparseNormalMatrix`,
    `Papers.arxiv_2512_18848.ex2_spectralRadius_sparseNormalMatrix`,
    `Papers.arxiv_2512_18848.ex2_spectralRadius_sparseNormalMatrix_lt_one`,
    `Papers.arxiv_2512_18848.ex2_forall_mem_spectrum_norm_div_le_cube_root`,
    `Papers.arxiv_2512_18848.ex2_forall_mem_spectrum_cube_div_mem_steinerDeltoid`,
    `Papers.arxiv_2512_18848.ex2_practicalThreshold_cube_root_lt`,
    `Papers.arxiv_2512_18848.ex2_a2AsymptoticFactor_bounds`,
    `Papers.arxiv_2512_18848.ex2_spectralRadius_a2AsymptoticCompanion_cube`,
    `Papers.arxiv_2512_18848.tendsto_ex2_a2ChebyshevSimpleIter_cube`,
    `Papers.arxiv_2512_18848.tendsto_ex2_a2ChebyshevExactIter_cube`,
    `Papers.arxiv_2512_18848.exists_ex2_sparseNormalMatrix_witness`.

## Formalization Notes

- Formalization notes on `arXiv:2512.18848v1`:
  - In Section 3.1 (, line 266), $|\lambda_2 / \lambda_1| = 0.895$ is a rounded
    three-decimal display for $\sqrt{65} / 9 \approx 0.8958064$, which satisfies the strict
    inequalities $3^{-1/9} < \|\lambda_2 / \lambda_1\| < 3^{-1/10}$
    (`Papers.arxiv_2512_18848.ex1_quotient_two_norm_bounds`).
  - In Section 4.2 (line 398), sampling $0.6 \, a \exp(2\pi i b)$ from $(a, b) \in [0, 1]^2$
    produces nonzero diagonal entries when $0 < a$
    (`Papers.arxiv_2512_18848.ex2_discSample_ne_zero_and_norm_le`), whereas $a = 0$ evaluates to
    $0$.
  - In Section 4.2 (line 407), extending a $100 \times 100$ unitary block by $I_{900}$ and
    permuting coordinates yields at most $100^2 + 900 = 10900$ nonzero entries ("around 10000") in
    both $M$ and $M^*$ (`Papers.arxiv_2512_18848.ex2_card_support_sparseNormalMatrix_le`,
    `Papers.arxiv_2512_18848.ex2_card_support_conjTranspose_sparseNormalMatrix_le`).
-/

public section

namespace Papers.arxiv_2512_18848

open Filter Matrix
open scoped NNReal ENNReal Topology

/-! ### Section 3.1: Example 1 (`4 × 4` non-normal iteration matrix) -/

/-- Concrete $4 \times 4$ non-normal complex iteration matrix with spectrum
$\{9/10, 2/5 \pm 7i/10, -1/2\}$. -/
noncomputable def ex1Matrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![7 / 5 + 7 / 10 * Complex.I, -9 / 5 - 14 / 5 * Complex.I,
        6 / 5 - 14 / 5 * Complex.I, 1 / 5],
      ![1 / 4 + 7 / 20 * Complex.I, -19 / 20 - 21 / 20 * Complex.I,
        -3 / 5 - 7 / 10 * Complex.I, -17 / 20 + 7 / 20 * Complex.I],
      ![0, 9 / 10 + 7 / 10 * Complex.I, 13 / 10 + 7 / 5 * Complex.I,
        9 / 10 + 7 / 10 * Complex.I],
      ![-1 / 4 - 7 / 20 * Complex.I, -9 / 20 + 7 / 20 * Complex.I,
        -6 / 5 - 7 / 10 * Complex.I, -11 / 20 - 21 / 20 * Complex.I]]

/-- Definitional formula for `Papers.arxiv_2512_18848.ex1Matrix`. -/
theorem ex1Matrix_def :
    ex1Matrix =
      Matrix.of
        ![![7 / 5 + 7 / 10 * Complex.I, -9 / 5 - 14 / 5 * Complex.I,
            6 / 5 - 14 / 5 * Complex.I, 1 / 5],
          ![1 / 4 + 7 / 20 * Complex.I, -19 / 20 - 21 / 20 * Complex.I,
            -3 / 5 - 7 / 10 * Complex.I, -17 / 20 + 7 / 20 * Complex.I],
          ![0, 9 / 10 + 7 / 10 * Complex.I, 13 / 10 + 7 / 5 * Complex.I,
            9 / 10 + 7 / 10 * Complex.I],
          ![-1 / 4 - 7 / 20 * Complex.I, -9 / 20 + 7 / 20 * Complex.I,
            -6 / 5 - 7 / 10 * Complex.I, -11 / 20 - 21 / 20 * Complex.I]] := by
  rfl

/-- The eigenvector basis matrix $P$ diagonalizing `Papers.arxiv_2512_18848.ex1Matrix`. -/
noncomputable def ex1BasisP : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![-2, 3, 1, -1], ![-1 / 2, 1, 1 / 2, -3 / 4], ![0, -1, 0, 1 / 2],
    ![1 / 2, 0, -1 / 2, -1 / 4]]

/-- Definitional formula for `Papers.arxiv_2512_18848.ex1BasisP`. -/
theorem ex1BasisP_def :
    ex1BasisP = Matrix.of ![![-2, 3, 1, -1], ![-1 / 2, 1, 1 / 2, -3 / 4], ![0, -1, 0, 1 / 2],
      ![1 / 2, 0, -1 / 2, -1 / 4]] := by rfl

/-- Explicit integer inverse matrix $P^{-1}$ of `Papers.arxiv_2512_18848.ex1BasisP`. -/
noncomputable def ex1BasisPInv : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![-1, 0, -3, -2], ![0, -1, -2, -1], ![-1, 1, -2, -3], ![0, -2, -2, -2]]

/-- Definitional formula for `Papers.arxiv_2512_18848.ex1BasisPInv`. -/
theorem ex1BasisPInv_def :
    ex1BasisPInv =
      Matrix.of ![![-1, 0, -3, -2], ![0, -1, -2, -1], ![-1, 1, -2, -3], ![0, -2, -2, -2]] := by rfl

/-- Vector of eigenvalues $(9/10, 2/5 + 7/10\,i, 2/5 - 7/10\,i, -1/2)$ of
`Papers.arxiv_2512_18848.ex1Matrix`. -/
noncomputable def ex1DiagVec : Fin 4 → ℂ :=
  ![9 / 10, 2 / 5 + 7 / 10 * Complex.I, 2 / 5 - 7 / 10 * Complex.I, -1 / 2]

/-- Definitional formula for `Papers.arxiv_2512_18848.ex1DiagVec`. -/
theorem ex1DiagVec_def :
    ex1DiagVec = ![9 / 10, 2 / 5 + 7 / 10 * Complex.I, 2 / 5 - 7 / 10 * Complex.I, -1 / 2] := by rfl

/-- Diagonal eigenvalue matrix $D = \mathrm{diag}(9/10, 2/5 + 7/10\,i, 2/5 - 7/10\,i, -1/2)$ of
`Papers.arxiv_2512_18848.ex1Matrix`. -/
noncomputable def ex1DiagD : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ex1DiagVec

/-- Definitional formula for `Papers.arxiv_2512_18848.ex1DiagD`. -/
theorem ex1DiagD_def : ex1DiagD = Matrix.diagonal ex1DiagVec := by rfl

/-- Conjugate-eigenvalue partner matrix $\widetilde{M} = P \overline{D} P^{-1}$ associated with
`Papers.arxiv_2512_18848.ex1Matrix`. -/
noncomputable def ex1ConjPartner : Matrix (Fin 4) (Fin 4) ℂ :=
  ex1BasisP * Matrix.diagonal (star ex1DiagVec) * ex1BasisP⁻¹

/-- Definitional formula for `Papers.arxiv_2512_18848.ex1ConjPartner`. -/
theorem ex1ConjPartner_def :
    ex1ConjPartner = ex1BasisP * Matrix.diagonal (star ex1DiagVec) * ex1BasisP⁻¹ := by rfl

/-- Right-inverse identity $P P^{-1} = I$ between `Papers.arxiv_2512_18848.ex1BasisP` and
`Papers.arxiv_2512_18848.ex1BasisPInv`. -/
theorem ex1BasisP_mul_ex1BasisPInv : ex1BasisP * ex1BasisPInv = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, ex1BasisP_def, ex1BasisPInv_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Left-inverse identity $P^{-1} P = I$ between `Papers.arxiv_2512_18848.ex1BasisPInv` and
`Papers.arxiv_2512_18848.ex1BasisP`. -/
theorem ex1BasisPInv_mul_ex1BasisP : ex1BasisPInv * ex1BasisP = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, ex1BasisP_def, ex1BasisPInv_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The eigenvector basis matrix `Papers.arxiv_2512_18848.ex1BasisP` is invertible. -/
theorem isUnit_ex1BasisP : IsUnit ex1BasisP :=
  isUnit_iff_exists_inv.mpr ⟨ex1BasisPInv, ex1BasisP_mul_ex1BasisPInv⟩

/-- The nonsingular inverse `ex1BasisP⁻¹` equals `Papers.arxiv_2512_18848.ex1BasisPInv`. -/
theorem ex1BasisP_inv_eq : ex1BasisP⁻¹ = ex1BasisPInv :=
  inv_eq_right_inv ex1BasisP_mul_ex1BasisPInv

/-- Eigenvector matrix equation $M P = P D$ for `Papers.arxiv_2512_18848.ex1Matrix`. -/
theorem ex1Matrix_mul_ex1BasisP : ex1Matrix * ex1BasisP = ex1BasisP * ex1DiagD := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, ex1DiagD_def, mul_diagonal, ex1Matrix_def,
    ex1BasisP_def, ex1DiagVec_def]
  fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff]

/-- Similarity diagonalization $P^{-1} M P = D$ of `Papers.arxiv_2512_18848.ex1Matrix`. -/
theorem ex1BasisP_inv_mul_ex1Matrix_mul_eq :
    ex1BasisP⁻¹ * ex1Matrix * ex1BasisP = ex1DiagD := by
  rw [ex1BasisP_inv_eq, Matrix.mul_assoc, ex1Matrix_mul_ex1BasisP, ← Matrix.mul_assoc,
    ex1BasisPInv_mul_ex1BasisP, Matrix.one_mul]

/-- The `4 × 4` matrix `Papers.arxiv_2512_18848.ex1Matrix` is genuinely non-normal
(`¬ IsStarNormal ex1Matrix`). -/
theorem not_isStarNormal_ex1Matrix : ¬ IsStarNormal ex1Matrix := by
  intro h
  have hcomm : ex1Matrixᴴ * ex1Matrix = ex1Matrix * ex1Matrixᴴ := by
    simpa only [star_eq_conjTranspose] using h.star_comm_self.eq
  have h00 : ((ex1Matrixᴴ * ex1Matrix) 0 0).re = ((ex1Matrix * ex1Matrixᴴ) 0 0).re :=
    congr_arg (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ (A 0 0).re) hcomm
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four] at h00
  norm_num [ex1Matrix_def, conjTranspose_apply, Complex.star_def] at h00

/-- `Papers.arxiv_2512_18848.ex1ConjPartner` is a genuine conjugate-eigenvalue partner of
`Papers.arxiv_2512_18848.ex1Matrix`. -/
theorem isConjugateEigenPartner_ex1Matrix :
    IsConjugateEigenPartner ex1Matrix ex1ConjPartner := by
  rw [isConjugateEigenPartner_iff]
  exact ⟨ex1BasisP, isUnit_ex1BasisP, ex1DiagVec,
    ex1BasisP_inv_mul_ex1Matrix_mul_eq.trans rfl, ex1ConjPartner_def⟩

/-- Exact four-point spectrum of `Papers.arxiv_2512_18848.ex1Matrix`. -/
theorem spectrum_ex1Matrix :
    spectrum ℂ ex1Matrix =
      {9 / 10, 2 / 5 + 7 / 10 * Complex.I, 2 / 5 - 7 / 10 * Complex.I, -1 / 2} := by
  let u : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
    ⟨ex1BasisP, ex1BasisPInv, ex1BasisP_mul_ex1BasisPInv, ex1BasisPInv_mul_ex1BasisP⟩
  have hconj :
      spectrum ℂ (((u⁻¹ : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ) *
        ex1Matrix * (u : Matrix (Fin 4) (Fin 4) ℂ)) = spectrum ℂ ex1DiagD := by
    change spectrum ℂ (ex1BasisPInv * ex1Matrix * ex1BasisP) = spectrum ℂ ex1DiagD
    rw [← ex1BasisP_inv_eq, ex1BasisP_inv_mul_ex1Matrix_mul_eq]
  rw [spectrum.units_conjugate'] at hconj
  rw [hconj, ex1DiagD_def, spectrum_diagonal]
  ext μ
  simp only [Set.mem_range, ex1DiagVec_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma norm_sq_ex1_eig2 : ‖(2 / 5 + 7 / 10 * Complex.I : ℂ)‖ ^ 2 = 65 / 100 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

private lemma norm_sq_ex1_eig3 : ‖(2 / 5 - 7 / 10 * Complex.I : ℂ)‖ ^ 2 = 65 / 100 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

/-- Strict modulus ordering $\|\lambda_4\| < \|\lambda_3\| = \|\lambda_2\| < \|\lambda_1\|$ across
the four eigenvalues of `Papers.arxiv_2512_18848.ex1Matrix`. -/
theorem ex1_eigenvalue_norm_strict_order :
    ‖(-1 / 2 : ℂ)‖ < ‖(2 / 5 - 7 / 10 * Complex.I : ℂ)‖ ∧
      ‖(2 / 5 - 7 / 10 * Complex.I : ℂ)‖ = ‖(2 / 5 + 7 / 10 * Complex.I : ℂ)‖ ∧
      ‖(2 / 5 + 7 / 10 * Complex.I : ℂ)‖ < ‖(9 / 10 : ℂ)‖ := by
  have hn1 : ‖(9 / 10 : ℂ)‖ = 9 / 10 := by norm_num
  have hn4 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hsq2 := norm_sq_ex1_eig2
  have hsq3 := norm_sq_ex1_eig3
  have hn2_nn : 0 ≤ ‖(2 / 5 + 7 / 10 * Complex.I : ℂ)‖ := norm_nonneg _
  have hn3_nn : 0 ≤ ‖(2 / 5 - 7 / 10 * Complex.I : ℂ)‖ := norm_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [hn4]
    nlinarith
  · nlinarith
  · rw [hn1]
    nlinarith

/-- The set of dominant eigenvalues of `Papers.arxiv_2512_18848.ex1Matrix` is the singleton
`{9 / 10}`. -/
theorem dominantEigenvalues_ex1Matrix :
    dominantEigenvalues ex1Matrix = {9 / 10} := by
  obtain ⟨hlt43, heq32, hlt21⟩ := ex1_eigenvalue_norm_strict_order
  have hlt31 : ‖(2 / 5 - 7 / 10 * Complex.I : ℂ)‖ < ‖(9 / 10 : ℂ)‖ := heq32.trans_lt hlt21
  have hlt41 : ‖(-1 / 2 : ℂ)‖ < ‖(9 / 10 : ℂ)‖ := hlt43.trans hlt31
  ext μ
  rw [mem_dominantEigenvalues_iff, spectrum_ex1Matrix, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hμ, hmax⟩
    have hge : ‖(9 / 10 : ℂ)‖ ≤ ‖μ‖ := hmax (9 / 10) (by simp)
    rcases hμ with rfl | rfl | rfl | rfl
    · rfl
    · linarith
    · linarith
    · linarith
  · rintro rfl
    refine ⟨by simp, fun ν hν ↦ ?_⟩
    rcases hν with rfl | rfl | rfl | rfl <;> linarith

/-- The spectral radius of `Papers.arxiv_2512_18848.ex1Matrix` equals `9 / 10`. -/
theorem spectralRadius_ex1Matrix :
    spectralRadius ℂ ex1Matrix = ENNReal.ofReal (9 / 10) := by
  have hdom : (9 / 10 : ℂ) ∈ dominantEigenvalues ex1Matrix := by
    rw [dominantEigenvalues_ex1Matrix]
    exact Set.mem_singleton _
  rw [← (mem_dominantEigenvalues_iff_spectralRadius.mp hdom).2, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm]
  congr 1
  norm_num

/-- The spectral radius of `Papers.arxiv_2512_18848.ex1Matrix` is strictly less than $1$. -/
theorem spectralRadius_ex1Matrix_lt_one : spectralRadius ℂ ex1Matrix < 1 := by
  rw [spectralRadius_ex1Matrix, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)

private lemma steinerDiscriminant_eq_re_im (z : ℂ) :
    Complex.steinerDiscriminant z =
      1 - 6 * (z.re ^ 2 + z.im ^ 2) +
        8 * (z.re ^ 3 - 3 * z.re * z.im ^ 2) -
        3 * (z.re ^ 2 + z.im ^ 2) ^ 2 := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h4 : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    calc
      ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
      _ = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [hsq]
  have hre3 : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
    rw [pow_three, Complex.mul_re, Complex.mul_re, Complex.mul_im]
    ring
  rw [Complex.steinerDiscriminant_def, hsq, h4, hre3]

private lemma re_im_div_nine_tenths (a b : ℝ) :
    (((a : ℂ) + b * Complex.I) / (9 / 10 : ℂ)).re = 10 * a / 9 ∧
      (((a : ℂ) + b * Complex.I) / (9 / 10 : ℂ)).im = 10 * b / 9 := by
  have h : ((a : ℂ) + b * Complex.I) / (9 / 10 : ℂ) =
      ((10 * a / 9 : ℝ) : ℂ) + ((10 * b / 9 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  simp

/-- At $k = 1$, the eigenvalue quotient $\lambda_2 / \lambda_1 = (2/5 + 7/10\,i) / (9/10)$ lies
outside `Complex.steinerDeltoid`, so generalized Chebyshev acceleration is not directly applicable
to `Papers.arxiv_2512_18848.ex1Matrix`. -/
theorem ex1_quotient_two_notMem_steinerDeltoid :
    ((2 / 5 + 7 / 10 * Complex.I) / (9 / 10 : ℂ)) ∉ Complex.steinerDeltoid := by
  rw [Complex.mem_steinerDeltoid_iff_steinerDiscriminant_nonneg, steinerDiscriminant_eq_re_im]
  obtain ⟨hre, him⟩ := re_im_div_nine_tenths (2 / 5) (7 / 10)
  push_cast at hre him
  rw [hre, him]
  norm_num

/-- At $k = 1$, the conjugate eigenvalue quotient $\lambda_3 / \lambda_1 = (2/5 - 7/10\,i) / (9/10)$
also lies outside `Complex.steinerDeltoid`. -/
theorem ex1_quotient_three_notMem_steinerDeltoid :
    ((2 / 5 - 7 / 10 * Complex.I) / (9 / 10 : ℂ)) ∉ Complex.steinerDeltoid := by
  have h := re_im_div_nine_tenths (2 / 5) (-7 / 10)
  have heq : (2 / 5 - 7 / 10 * Complex.I : ℂ) / (9 / 10 : ℂ) =
      (((2 / 5 : ℝ) : ℂ) + ((-7 / 10 : ℝ) : ℂ) * Complex.I) / (9 / 10 : ℂ) := by
    push_cast
    ring
  rw [heq, Complex.mem_steinerDeltoid_iff_steinerDiscriminant_nonneg,
    steinerDiscriminant_eq_re_im, h.1, h.2]
  norm_num

/-- At $k = 1$, the real eigenvalue quotient $\lambda_4 / \lambda_1 = (-1/2) / (9/10) = -5/9$ lies
outside `Complex.steinerDeltoid`. -/
theorem ex1_quotient_four_notMem_steinerDeltoid :
    ((-1 / 2 : ℂ) / (9 / 10 : ℂ)) ∉ Complex.steinerDeltoid := by
  have heq : (-1 / 2 : ℂ) / (9 / 10 : ℂ) = -((5 / 9 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq]
  exact Complex.neg_ofReal_notMem_steinerDeltoid_of_one_third_lt (by norm_num)

/-- At $k = 2$, every eigenvalue $\mu \in \sigma(M)$ of `Papers.arxiv_2512_18848.ex1Matrix`
satisfies $(\mu / (9/10))^2 \in \Delta$. -/
theorem ex1_forall_mem_spectrum_sq_div_mem_steinerDeltoid :
    ∀ μ ∈ spectrum ℂ ex1Matrix, (μ / (9 / 10 : ℂ)) ^ 2 ∈ Complex.steinerDeltoid := by
  intro μ hμ
  rw [spectrum_ex1Matrix] at hμ
  rcases hμ with rfl | rfl | rfl | rfl
  · rw [div_self (by norm_num), one_pow]
    exact Complex.one_mem_steinerDeltoid
  · have hq : ((2 / 5 + 7 / 10 * Complex.I : ℂ) / (9 / 10 : ℂ)) ^ 2 =
        ((-33 / 81 : ℝ) : ℂ) + ((56 / 81 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hq, Complex.mem_steinerDeltoid_iff_steinerDiscriminant_nonneg,
      steinerDiscriminant_eq_re_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    norm_num
  · have hq : ((2 / 5 - 7 / 10 * Complex.I : ℂ) / (9 / 10 : ℂ)) ^ 2 =
        ((-33 / 81 : ℝ) : ℂ) + ((-56 / 81 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hq, Complex.mem_steinerDeltoid_iff_steinerDiscriminant_nonneg,
      steinerDiscriminant_eq_re_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    norm_num
  · refine Complex.mem_steinerDeltoid_of_norm_le_one_third ?_
    rw [norm_pow]
    norm_num

/-- Sharp modulus enclosure $3^{-1/9} < \|\lambda_2 / \lambda_1\| < 3^{-1/10}$ showing that the
inscribed-disc sufficient bound requires $k = 10$ on `Papers.arxiv_2512_18848.ex1Matrix`. -/
theorem ex1_quotient_two_norm_bounds :
    (1 : ℝ) / (3 : ℝ) ^ ((1 : ℝ) / 9) < ‖(2 / 5 + 7 / 10 * Complex.I) / (9 / 10 : ℂ)‖ ∧
      ‖(2 / 5 + 7 / 10 * Complex.I) / (9 / 10 : ℂ)‖ < (1 : ℝ) / (3 : ℝ) ^ ((1 : ℝ) / 10) := by
  set q : ℂ := (2 / 5 + 7 / 10 * Complex.I) / (9 / 10 : ℂ)
  have hq_sq : ‖q‖ ^ 2 = 65 / 81 := by
    dsimp [q]
    rw [norm_div, sq, ← mul_div_mul_comm, ← sq, ← sq, norm_sq_ex1_eig2]
    norm_num
  have hq_nn : 0 ≤ ‖q‖ := norm_nonneg q
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have hr9_pos : 0 < (1 : ℝ) / (3 : ℝ) ^ ((1 : ℝ) / 9) :=
    div_pos one_pos (Real.rpow_pos_of_pos h3_pos _)
  have hr10_pos : 0 < (1 : ℝ) / (3 : ℝ) ^ ((1 : ℝ) / 10) :=
    div_pos one_pos (Real.rpow_pos_of_pos h3_pos _)
  have hp9 : ((1 : ℝ) / (3 : ℝ) ^ ((1 : ℝ) / 9)) ^ 18 = 1 / 9 := by
    rw [div_pow, one_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 9)) 18,
      ← Real.rpow_mul h3_pos.le, show (1 : ℝ) / 9 * (18 : ℕ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hp10 : ((1 : ℝ) / (3 : ℝ) ^ ((1 : ℝ) / 10)) ^ 20 = 1 / 9 := by
    rw [div_pow, one_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 10)) 20,
      ← Real.rpow_mul h3_pos.le, show (1 : ℝ) / 10 * (20 : ℕ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hq18 : ‖q‖ ^ 18 = (65 / 81 : ℝ) ^ 9 := by
    calc
      ‖q‖ ^ 18 = (‖q‖ ^ 2) ^ 9 := by ring
      _ = (65 / 81 : ℝ) ^ 9 := by rw [hq_sq]
  have hq20 : ‖q‖ ^ 20 = (65 / 81 : ℝ) ^ 10 := by
    calc
      ‖q‖ ^ 20 = (‖q‖ ^ 2) ^ 10 := by ring
      _ = (65 / 81 : ℝ) ^ 10 := by rw [hq_sq]
  refine ⟨?_, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 18 hq_nn ?_
    rw [hp9, hq18]
    norm_num
  · refine lt_of_pow_lt_pow_left₀ 20 hr10_pos.le ?_
    rw [hq20, hp10]
    norm_num

/-- Minimality of $k = 10$ for the inscribed-disc modulus criterion on
`Papers.arxiv_2512_18848.ex1Matrix`: for any positive integer $k$, every non-dominant eigenvalue
$\mu \in \sigma(M)$ satisfies $\|\mu / (9/10)\| \le 3^{-1/k}$ if and only if $10 \le k$. -/
theorem ex1_forall_norm_div_le_iff_ten_le {k : ℕ} (hk : 0 < k) :
    (∀ μ ∈ spectrum ℂ ex1Matrix, μ ≠ 9 / 10 →
        ‖μ / (9 / 10 : ℂ)‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k)) ↔
      10 ≤ k := by
  obtain ⟨hgt9, hlt10⟩ := ex1_quotient_two_norm_bounds
  obtain ⟨hlt43, heq32, _⟩ := ex1_eigenvalue_norm_strict_order
  have h3_gt1 : (1 : ℝ) ≤ 3 := by norm_num
  constructor
  · intro hall
    by_contra hk_lt
    have hk9 : (k : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ (not_le.mp hk_lt)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hdiv : (1 : ℝ) / 9 ≤ (1 : ℝ) / k := one_div_le_one_div_of_le hk_pos hk9
    have hrpow : (3 : ℝ) ^ ((1 : ℝ) / 9) ≤ (3 : ℝ) ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow_of_exponent_le h3_gt1 hdiv
    have hinv : 1 / (3 : ℝ) ^ ((1 : ℝ) / k) ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / 9) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num) _) hrpow
    have hmem : (2 / 5 + 7 / 10 * Complex.I : ℂ) ∈ spectrum ℂ ex1Matrix := by
      rw [spectrum_ex1Matrix]
      simp
    have hne : (2 / 5 + 7 / 10 * Complex.I : ℂ) ≠ 9 / 10 := by
      intro heq
      have him := congr_arg Complex.im heq
      norm_num at him
    linarith [hall _ hmem hne]
  · intro hk10 μ hμ hne
    have hk10_r : (10 : ℝ) ≤ k := by exact_mod_cast hk10
    have hdiv : (1 : ℝ) / k ≤ (1 : ℝ) / 10 :=
      one_div_le_one_div_of_le (by norm_num) hk10_r
    have hrpow : (3 : ℝ) ^ ((1 : ℝ) / k) ≤ (3 : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le h3_gt1 hdiv
    have hinv : 1 / (3 : ℝ) ^ ((1 : ℝ) / 10) ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num) _) hrpow
    have hn9 : (0 : ℝ) < ‖(9 / 10 : ℂ)‖ := by norm_num
    rw [spectrum_ex1Matrix] at hμ
    rcases hμ with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hlt10.le.trans hinv
    · rw [norm_div, heq32, ← norm_div]
      exact hlt10.le.trans hinv
    · have hle42 : ‖(-1 / 2 : ℂ) / (9 / 10 : ℂ)‖ ≤
          ‖(2 / 5 + 7 / 10 * Complex.I : ℂ) / (9 / 10 : ℂ)‖ := by
        rw [norm_div (-1 / 2 : ℂ) (9 / 10 : ℂ),
          norm_div (2 / 5 + 7 / 10 * Complex.I : ℂ) (9 / 10 : ℂ)]
        exact div_le_div_of_nonneg_right (hlt43.trans_eq heq32).le hn9.le
      exact (hle42.trans hlt10.le).trans hinv

private lemma ex1Matrix_sq_deltoid :
    ∀ ξ ∈ spectrum ℂ (ex1Matrix ^ 2),
      ξ / ((9 / 10 : ℂ) ^ 2) ∈ Complex.steinerDeltoid := by
  intro ξ hξ
  rw [spectrum_pow_matrix ex1Matrix 2] at hξ
  rcases hξ with ⟨μ, hμ, rfl⟩
  rw [← div_pow]
  exact ex1_forall_mem_spectrum_sq_div_mem_steinerDeltoid μ hμ

/-- End-to-end global convergence of the simplified generalized $A_2$ Chebyshev iteration applied
to `ex1Matrix ^ 2` and `ex1ConjPartner ^ 2` toward `stationarySol ex1Matrix g` for every
right-hand side `g` and initial vector `x₀`. -/
theorem tendsto_a2ChebyshevSimpleIter_ex1Matrix_sq (g x₀ : Fin 4 → ℂ) :
    Tendsto
      (a2ChebyshevSimpleIter (ex1Matrix ^ 2) (ex1ConjPartner ^ 2)
        (powerIterRhs ex1Matrix g 2)
        ((1 - ex1ConjPartner ^ 2) *ᵥ stationarySol ex1Matrix g)
        ((9 / 10 : ℂ) ^ 2) x₀)
      atTop (nhds (stationarySol ex1Matrix g)) := by
  have hρ2 : spectralRadius ℂ (ex1Matrix ^ 2) < 1 :=
    spectralRadius_pow_lt_one spectralRadius_ex1Matrix_lt_one (by norm_num)
  have hx : stationarySol ex1Matrix g =
      (ex1Matrix ^ 2) *ᵥ stationarySol ex1Matrix g + powerIterRhs ex1Matrix g 2 := by
    have hsol :=
      stationarySol_pow_powerIterRhs spectralRadius_ex1Matrix_lt_one (by norm_num : 0 < 2) g
    rw [← hsol]
    exact stationarySol_eq_mulVec_add hρ2 (powerIterRhs ex1Matrix g 2)
  have hxt : stationarySol ex1Matrix g =
      (ex1ConjPartner ^ 2) *ᵥ stationarySol ex1Matrix g +
        (1 - ex1ConjPartner ^ 2) *ᵥ stationarySol ex1Matrix g := by
    rw [← add_mulVec, add_sub_cancel, one_mulVec]
  exact tendsto_a2ChebyshevSimpleIter_of_mem_steinerDeltoid
    (by norm_num) (by norm_num) (isConjugateEigenPartner_ex1Matrix.pow 2)
    ex1Matrix_sq_deltoid hx hxt x₀

/-- End-to-end global convergence of the exact $f_2$-initialized generalized $A_2$ Chebyshev
iteration applied to `ex1Matrix ^ 2` and `ex1ConjPartner ^ 2` toward `stationarySol ex1Matrix g`
for every right-hand side `g` and initial vector `x₀`. -/
theorem tendsto_a2ChebyshevExactIter_ex1Matrix_sq (g x₀ : Fin 4 → ℂ) :
    Tendsto
      (a2ChebyshevExactIter (ex1Matrix ^ 2) (ex1ConjPartner ^ 2)
        (powerIterRhs ex1Matrix g 2)
        ((1 - ex1ConjPartner ^ 2) *ᵥ stationarySol ex1Matrix g)
        ((9 / 10 : ℂ) ^ 2) x₀)
      atTop (nhds (stationarySol ex1Matrix g)) := by
  have hρ2 : spectralRadius ℂ (ex1Matrix ^ 2) < 1 :=
    spectralRadius_pow_lt_one spectralRadius_ex1Matrix_lt_one (by norm_num)
  have hx : stationarySol ex1Matrix g =
      (ex1Matrix ^ 2) *ᵥ stationarySol ex1Matrix g + powerIterRhs ex1Matrix g 2 := by
    have hsol :=
      stationarySol_pow_powerIterRhs spectralRadius_ex1Matrix_lt_one (by norm_num : 0 < 2) g
    rw [← hsol]
    exact stationarySol_eq_mulVec_add hρ2 (powerIterRhs ex1Matrix g 2)
  have hxt : stationarySol ex1Matrix g =
      (ex1ConjPartner ^ 2) *ᵥ stationarySol ex1Matrix g +
        (1 - ex1ConjPartner ^ 2) *ᵥ stationarySol ex1Matrix g := by
    rw [← add_mulVec, add_sub_cancel, one_mulVec]
  exact tendsto_a2ChebyshevExactIter_of_mem_steinerDeltoid
    (by norm_num) (by norm_num) (isConjugateEigenPartner_ex1Matrix.pow 2)
    ex1Matrix_sq_deltoid hx hxt x₀

/-- Tight three-decimal enclosure $0.816 < \alpha(81/100) < 0.817$ for the hyperbolic parameter of
`ex1Matrix ^ 2`. -/
theorem ex1_a2HyperbolicAlpha_bounds :
    (816 : ℝ) / 1000 < a2HyperbolicAlpha (81 / 100) ∧
      a2HyperbolicAlpha (81 / 100) < 817 / 1000 := by
  have hsqrt_lo : (49122 : ℝ) / 1000 < Real.sqrt 2413 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt_hi : Real.sqrt 2413 < (49123 : ℝ) / 1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ht_eq :
      (3 / ((81 : ℝ) / 100) - 1 + Real.sqrt ((3 / ((81 : ℝ) / 100) - 1) ^ 2 - 4)) / 2 =
        (73 + Real.sqrt 2413) / 54 := by
    have hsq : (3 / ((81 : ℝ) / 100) - 1) ^ 2 - 4 = 2413 / 27 ^ 2 := by norm_num
    rw [hsq, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  rw [a2HyperbolicAlpha_def, ht_eq]
  have ht_pos : 0 < (73 + Real.sqrt 2413) / 54 := by positivity
  have hexp_lo := Real.exp_bound' (x := (816 : ℝ) / 1000) (by norm_num) (by norm_num)
    (n := 6) (by norm_num)
  have hexp_lo_num :
      (∑ m ∈ Finset.range 6, ((816 : ℝ) / 1000) ^ m / m.factorial) +
        ((816 : ℝ) / 1000) ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6) <
        (73 + (49122 : ℝ) / 1000) / 54 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hexp_lt_t : Real.exp ((816 : ℝ) / 1000) < (73 + Real.sqrt 2413) / 54 := by
    linarith
  have hexp_hi := Real.sum_le_exp_of_nonneg (x := (817 : ℝ) / 1000) (by norm_num) 6
  have hexp_hi_num :
      (73 + (49123 : ℝ) / 1000) / 54 <
        ∑ m ∈ Finset.range 6, ((817 : ℝ) / 1000) ^ m / m.factorial := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have ht_lt_exp : (73 + Real.sqrt 2413) / 54 < Real.exp ((817 : ℝ) / 1000) := by
    linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.log_exp ((816 : ℝ) / 1000)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt_t
  · rw [← Real.log_exp ((817 : ℝ) / 1000)]
    exact Real.log_lt_log ht_pos ht_lt_exp

/-- Exact spectral radius `Papers.arxiv_2512_18848.a2AsymptoticFactor (81 / 100)` of the
`12 × 12` asymptotic companion matrix associated with `ex1Matrix ^ 2` and `ex1ConjPartner ^ 2`. -/
theorem spectralRadius_a2AsymptoticCompanion_ex1Matrix_sq :
    spectralRadius ℂ
        (a2AsymptoticCompanion (ex1Matrix ^ 2) (ex1ConjPartner ^ 2)
          (a2HyperbolicAlpha (81 / 100))) =
      ENNReal.ofReal (a2AsymptoticFactor (81 / 100)) := by
  refine spectralRadius_a2AsymptoticCompanion (isConjugateEigenPartner_ex1Matrix.pow 2)
    (by norm_num) (by norm_num) ?_
  intro lam hlam
  have hcast : (((81 : ℝ) / 100 : ℝ) : ℂ) = (9 / 10 : ℂ) ^ 2 := by
    push_cast
    norm_num
  rw [hcast]
  exact ex1Matrix_sq_deltoid lam hlam

/-- Numerical enclosure $0.442 < g(81/100) < 0.443$ and fair-comparison improvement
$g(81/100) < (81/100)^2$ for `ex1Matrix ^ 2`. -/
theorem ex1_asymptoticRate_comparison :
    (442 : ℝ) / 1000 < a2AsymptoticFactor (81 / 100) ∧
      a2AsymptoticFactor (81 / 100) < 443 / 1000 ∧
      a2AsymptoticFactor (81 / 100) < (81 / 100 : ℝ) ^ 2 :=
  a2AsymptoticFactor_eighty_one_div_hundred_bounds

/-! ### Section 4.2: Example 2 (`1000 × 1000` normal sparse matrix family) -/

/-- Polar disc sampling check: for any $(a, b) \in [0, 1] \times [0, 1]$ with $0 < a$, the sampled
eigenvalue $(3/5) \, a \, \exp(2\pi i b)$ is nonzero and lies in the closed disc of radius $3/5$. -/
theorem ex2_discSample_ne_zero_and_norm_le {a b : ℝ}
    (hab : (a, b) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (ha : 0 < a) :
    (3 / 5 : ℂ) * a * Complex.exp (2 * Real.pi * Complex.I * b) ≠ 0 ∧
      ‖(3 / 5 : ℂ) * a * Complex.exp (2 * Real.pi * Complex.I * b)‖ ≤ 3 / 5 := by
  have ha1 : a ≤ 1 := hab.1.2
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne'))
    (Complex.exp_ne_zero _), ?_⟩
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * b)‖ = 1 := by
    have h : (2 : ℂ) * Real.pi * Complex.I * b =
        ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h35 : ‖(3 / 5 : ℂ)‖ = 3 / 5 := by norm_num
  rw [h35]
  linarith

/-- The block index type `Fin 100 ⊕ Fin 900` has cardinality `1000`. -/
theorem ex2_card_index : Fintype.card (Fin 100 ⊕ Fin 900) = 1000 := by
  simp

/-- Every `1000 × 1000` matrix `sparseNormalMatrix d U₀ σ` with a `100 × 100` unitary block has at
most `10900` nonzero entries. -/
theorem ex2_card_support_sparseNormalMatrix_le (d : Fin 100 ⊕ Fin 900 → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    (Finset.univ.filter fun ij : (Fin 100 ⊕ Fin 900) × (Fin 100 ⊕ Fin 900) ↦
      sparseNormalMatrix d U₀ σ ij.1 ij.2 ≠ 0).card ≤ 10900 := by
  simpa using card_support_sparseNormalMatrix_le d U₀ σ

/-- The conjugate transpose `(sparseNormalMatrix d U₀ σ)ᴴ` also has at most `10900` nonzero
entries. -/
theorem ex2_card_support_conjTranspose_sparseNormalMatrix_le (d : Fin 100 ⊕ Fin 900 → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    (Finset.univ.filter fun ij : (Fin 100 ⊕ Fin 900) × (Fin 100 ⊕ Fin 900) ↦
      (sparseNormalMatrix d U₀ σ)ᴴ ij.1 ij.2 ≠ 0).card ≤ 10900 := by
  rw [conjTranspose_sparseNormalMatrix]
  exact ex2_card_support_sparseNormalMatrix_le (star d) U₀ σ

/-- When every diagonal entry `d i` is nonzero, `0` lies outside the spectrum of
`sparseNormalMatrix d U₀ σ` and the matrix is invertible. -/
theorem ex2_zero_notMem_spectrum_and_isUnit {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd_ne : ∀ i, d i ≠ 0) (U₀ : Matrix.unitaryGroup (Fin 100) ℂ)
    (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    0 ∉ spectrum ℂ (sparseNormalMatrix d U₀ σ) ∧ IsUnit (sparseNormalMatrix d U₀ σ) := by
  have h0 : (0 : ℂ) ∉ spectrum ℂ (sparseNormalMatrix d U₀ σ) := by
    rw [spectrum_sparseNormalMatrix]
    rintro ⟨i, hi⟩
    exact hd_ne i hi
  have hunit : IsUnit (sparseNormalMatrix d U₀ σ) := by
    simpa using spectrum.notMem_iff.mp h0
  exact ⟨h0, hunit⟩

/-- Unique dominant eigenvalue `{9 / 10}` of `sparseNormalMatrix d U₀ σ` when
`d (Sum.inl 0) = 9 / 10` and all other diagonal entries satisfy `‖d i‖ ≤ 3 / 5`. -/
theorem ex2_dominantEigenvalues_sparseNormalMatrix {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    dominantEigenvalues (sparseNormalMatrix d U₀ σ) = {9 / 10} := by
  have hn9 : ‖(9 / 10 : ℂ)‖ = 9 / 10 := by norm_num
  ext μ
  rw [mem_dominantEigenvalues_iff, spectrum_sparseNormalMatrix, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, hmax⟩
    by_contra hne
    have h1 : ‖d i‖ ≤ 3 / 5 := hd_le i (fun h ↦ hne (h ▸ hd0))
    have h2 : ‖(9 / 10 : ℂ)‖ ≤ ‖d i‖ := hmax (9 / 10) ⟨Sum.inl 0, hd0⟩
    linarith
  · rintro rfl
    refine ⟨⟨Sum.inl 0, hd0⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = Sum.inl 0
    · rw [hi, hd0]
    · linarith [hd_le i hi]

/-- Exact spectral radius `9 / 10` of `sparseNormalMatrix d U₀ σ` when `d (Sum.inl 0) = 9 / 10`
and all other diagonal entries satisfy `‖d i‖ ≤ 3 / 5`. -/
theorem ex2_spectralRadius_sparseNormalMatrix {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    spectralRadius ℂ (sparseNormalMatrix d U₀ σ) = ENNReal.ofReal (9 / 10) := by
  have hdom : (9 / 10 : ℂ) ∈ dominantEigenvalues (sparseNormalMatrix d U₀ σ) := by
    rw [ex2_dominantEigenvalues_sparseNormalMatrix hd0 hd_le U₀ σ]
    exact Set.mem_singleton _
  rw [← (mem_dominantEigenvalues_iff_spectralRadius.mp hdom).2, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm]
  congr 1
  norm_num

/-- The spectral radius of `sparseNormalMatrix d U₀ σ` is strictly less than $1$ when
`d (Sum.inl 0) = 9 / 10` and all other diagonal entries satisfy `‖d i‖ ≤ 3 / 5`. -/
theorem ex2_spectralRadius_sparseNormalMatrix_lt_one {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    spectralRadius ℂ (sparseNormalMatrix d U₀ σ) < 1 := by
  rw [ex2_spectralRadius_sparseNormalMatrix hd0 hd_le U₀ σ, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)

private lemma ex2_norm_div_le_two_thirds {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    {U₀ : Matrix.unitaryGroup (Fin 100) ℂ} {σ : Equiv.Perm (Fin 100 ⊕ Fin 900)}
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (sparseNormalMatrix d U₀ σ)) (hne : μ ≠ 9 / 10) :
    ‖μ / (9 / 10 : ℂ)‖ ≤ 2 / 3 := by
  rw [spectrum_sparseNormalMatrix] at hμ
  rcases hμ with ⟨i, rfl⟩
  have hi : i ≠ Sum.inl 0 := fun h ↦ hne (h ▸ hd0)
  have hdi : ‖d i‖ ≤ 3 / 5 := hd_le i hi
  rw [norm_div]
  have hn9 : ‖(9 / 10 : ℂ)‖ = 9 / 10 := by norm_num
  rw [hn9]
  linarith

/-- At $k = 3$, every non-dominant eigenvalue $\mu$ of `sparseNormalMatrix d U₀ σ` satisfies the
inscribed-disc modulus bound $\|\mu / (9/10)\| \le 3^{-1/3}$. -/
theorem ex2_forall_mem_spectrum_norm_div_le_cube_root {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    ∀ μ ∈ spectrum ℂ (sparseNormalMatrix d U₀ σ),
      μ ≠ 9 / 10 → ‖μ / (9 / 10 : ℂ)‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / 3) := by
  intro μ hμ hne
  have h23 : ‖μ / (9 / 10 : ℂ)‖ ≤ 2 / 3 := ex2_norm_div_le_two_thirds hd0 hd_le hμ hne
  have hr_pos : 0 < 1 / (3 : ℝ) ^ ((1 : ℝ) / 3) :=
    div_pos one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hcube : (1 / (3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 1 / 3 := by
    rw [div_pow, one_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hle_cube : (2 / 3 : ℝ) ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / 3) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hr_pos.le ?_
    rw [hcube]
    norm_num
  exact h23.trans hle_cube

/-- At $k = 3$, every eigenvalue $\mu$ of `sparseNormalMatrix d U₀ σ` satisfies
$(\mu / (9/10))^3 \in \Delta$. -/
theorem ex2_forall_mem_spectrum_cube_div_mem_steinerDeltoid {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    ∀ μ ∈ spectrum ℂ (sparseNormalMatrix d U₀ σ),
      (μ / (9 / 10 : ℂ)) ^ 3 ∈ Complex.steinerDeltoid := by
  intro μ hμ
  by_cases hne : μ = 9 / 10
  · rw [hne, div_self (by norm_num), one_pow]
    exact Complex.one_mem_steinerDeltoid
  · refine Complex.mem_steinerDeltoid_of_norm_le_one_third ?_
    rw [norm_pow]
    have h23 : ‖μ / (9 / 10 : ℂ)‖ ≤ 2 / 3 := ex2_norm_div_le_two_thirds hd0 hd_le hμ hne
    have hpow : ‖μ / (9 / 10 : ℂ)‖ ^ 3 ≤ (2 / 3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) h23 3
    linarith [show (2 / 3 : ℝ) ^ 3 ≤ 1 / 3 by norm_num]

/-- Practicality inequality $z_*^{1/3} < 9 / 10$ for the cube-stepped threshold `k = 3`. -/
theorem ex2_practicalThreshold_cube_root_lt :
    a2PracticalThreshold ^ ((1 : ℝ) / 3) < 9 / 10 := by
  have h := (a2PracticalThreshold_table_bounds 3 (732 / 1000) (by simp)).2
  linarith

/-- Numerical enclosure $0.363 < g(729/1000) < 0.364$ and fair-comparison inequality
$g((9/10)^3) < ((9/10)^3)^2$ at $k = 3$ (`(9/10)^3 = 729/1000`). -/
theorem ex2_a2AsymptoticFactor_bounds :
    (9 / 10 : ℝ) ^ 3 = 729 / 1000 ∧
      (363 : ℝ) / 1000 < a2AsymptoticFactor (729 / 1000) ∧
      a2AsymptoticFactor (729 / 1000) < 364 / 1000 ∧
      a2AsymptoticFactor (729 / 1000) < ((9 / 10 : ℝ) ^ 3) ^ 2 := by
  have hsqrt_lo : (58039 : ℝ) / 100 < Real.sqrt 336853 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt_hi : Real.sqrt 336853 < (58040 : ℝ) / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_div : Real.sqrt (1 - (2 * ((729 : ℝ) / 1000) / (3 - 729 / 1000)) ^ 2) =
      Real.sqrt 336853 / 757 := by
    rw [show (1 : ℝ) - (2 * ((729 : ℝ) / 1000) / (3 - 729 / 1000)) ^ 2 =
        336853 / 757 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hg : a2AsymptoticFactor (729 / 1000) = (757 - Real.sqrt 336853) / 486 := by
    rw [a2AsymptoticFactor_def, hsqrt_div,
      show 2 * ((729 : ℝ) / 1000) / (3 - 729 / 1000) = 486 / 757 by norm_num]
    ring
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;>
    linarith [hg, hsqrt_lo, hsqrt_hi, show (364 : ℝ) / 1000 < ((9 / 10 : ℝ) ^ 3) ^ 2 by norm_num]

private lemma ex2_cube_deltoid {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    ∀ ξ ∈ spectrum ℂ (sparseNormalMatrix d U₀ σ ^ 3),
      ξ / ((9 / 10 : ℂ) ^ 3) ∈ Complex.steinerDeltoid := by
  intro ξ hξ
  rw [spectrum_pow_matrix (sparseNormalMatrix d U₀ σ) 3] at hξ
  rcases hξ with ⟨μ, hμ, rfl⟩
  rw [← div_pow]
  exact ex2_forall_mem_spectrum_cube_div_mem_steinerDeltoid hd0 hd_le U₀ σ μ hμ

/-- Exact spectral radius `Papers.arxiv_2512_18848.a2AsymptoticFactor (729 / 1000)` of the
`3000 × 3000` asymptotic companion matrix associated with `(sparseNormalMatrix d U₀ σ) ^ 3` and its
conjugate-transpose cube. -/
theorem ex2_spectralRadius_a2AsymptoticCompanion_cube {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)) :
    spectralRadius ℂ
        (a2AsymptoticCompanion (sparseNormalMatrix d U₀ σ ^ 3)
          ((sparseNormalMatrix d U₀ σ)ᴴ ^ 3)
          (a2HyperbolicAlpha (729 / 1000))) =
      ENNReal.ofReal (a2AsymptoticFactor (729 / 1000)) := by
  set M := sparseNormalMatrix d U₀ σ
  refine spectralRadius_a2AsymptoticCompanion
    ((isConjugateEigenPartner_conjTranspose_of_isStarNormal M).pow 3)
    (by norm_num) (by norm_num) fun lam hlam ↦ ?_
  have hcast : (((729 : ℝ) / 1000 : ℝ) : ℂ) = (9 / 10 : ℂ) ^ 3 := by push_cast; norm_num
  rw [hcast]
  exact ex2_cube_deltoid hd0 hd_le U₀ σ lam hlam

private lemma mulVec_pow_add_powerIterRhs_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (v : n → ℂ) (k : ℕ) :
    v = (A ^ k) *ᵥ v + powerIterRhs A ((1 - A) *ᵥ v) k := by
  rw [powerIterRhs_def, mulVec_mulVec, geom_sum_mul_neg A k, sub_mulVec, one_mulVec,
    add_sub_cancel]

/-- End-to-end global convergence of the simplified generalized $A_2$ Chebyshev iteration on
`(sparseNormalMatrix d U₀ σ) ^ 3` toward the all-ones solution vector `fun _ ↦ 1` for every initial
vector `x₀`. -/
theorem tendsto_ex2_a2ChebyshevSimpleIter_cube {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900))
    (x₀ : Fin 100 ⊕ Fin 900 → ℂ) :
    Tendsto
      (a2ChebyshevSimpleIter (sparseNormalMatrix d U₀ σ ^ 3)
        ((sparseNormalMatrix d U₀ σ)ᴴ ^ 3)
        (powerIterRhs (sparseNormalMatrix d U₀ σ)
          ((1 - sparseNormalMatrix d U₀ σ) *ᵥ fun _ ↦ (1 : ℂ)) 3)
        (powerIterRhs (sparseNormalMatrix d U₀ σ)ᴴ
          ((1 - (sparseNormalMatrix d U₀ σ)ᴴ) *ᵥ fun _ ↦ (1 : ℂ)) 3)
        ((9 / 10 : ℂ) ^ 3) x₀)
      atTop (nhds fun _ : Fin 100 ⊕ Fin 900 ↦ (1 : ℂ)) := by
  set M := sparseNormalMatrix d U₀ σ
  let xTrue : Fin 100 ⊕ Fin 900 → ℂ := fun _ ↦ 1
  exact tendsto_a2ChebyshevSimpleIter_of_mem_steinerDeltoid
    (by norm_num) (by norm_num)
    ((isConjugateEigenPartner_conjTranspose_of_isStarNormal M).pow 3)
    (ex2_cube_deltoid hd0 hd_le U₀ σ) (mulVec_pow_add_powerIterRhs_one_sub M xTrue 3)
    (mulVec_pow_add_powerIterRhs_one_sub Mᴴ xTrue 3) x₀

/-- End-to-end global convergence of the exact $f_2$-initialized generalized $A_2$ Chebyshev
iteration on `(sparseNormalMatrix d U₀ σ) ^ 3` toward the all-ones solution vector `fun _ ↦ 1` for
every initial vector `x₀`. -/
theorem tendsto_ex2_a2ChebyshevExactIter_cube {d : Fin 100 ⊕ Fin 900 → ℂ}
    (hd0 : d (Sum.inl 0) = 9 / 10) (hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5)
    (U₀ : Matrix.unitaryGroup (Fin 100) ℂ) (σ : Equiv.Perm (Fin 100 ⊕ Fin 900))
    (x₀ : Fin 100 ⊕ Fin 900 → ℂ) :
    Tendsto
      (a2ChebyshevExactIter (sparseNormalMatrix d U₀ σ ^ 3)
        ((sparseNormalMatrix d U₀ σ)ᴴ ^ 3)
        (powerIterRhs (sparseNormalMatrix d U₀ σ)
          ((1 - sparseNormalMatrix d U₀ σ) *ᵥ fun _ ↦ (1 : ℂ)) 3)
        (powerIterRhs (sparseNormalMatrix d U₀ σ)ᴴ
          ((1 - (sparseNormalMatrix d U₀ σ)ᴴ) *ᵥ fun _ ↦ (1 : ℂ)) 3)
        ((9 / 10 : ℂ) ^ 3) x₀)
      atTop (nhds fun _ : Fin 100 ⊕ Fin 900 ↦ (1 : ℂ)) := by
  set M := sparseNormalMatrix d U₀ σ
  let xTrue : Fin 100 ⊕ Fin 900 → ℂ := fun _ ↦ 1
  exact tendsto_a2ChebyshevExactIter_of_mem_steinerDeltoid
    (by norm_num) (by norm_num)
    ((isConjugateEigenPartner_conjTranspose_of_isStarNormal M).pow 3)
    (ex2_cube_deltoid hd0 hd_le U₀ σ) (mulVec_pow_add_powerIterRhs_one_sub M xTrue 3)
    (mulVec_pow_add_powerIterRhs_one_sub Mᴴ xTrue 3) x₀

/-- Explicit $1000 \times 1000$ block-permuted sparse normal matrix witness with nonzero diagonal
entries, unique dominant eigenvalue `9 / 10`, and subdominant modulus bound `≤ 3 / 5`. -/
theorem exists_ex2_sparseNormalMatrix_witness :
    ∃ (d : Fin 100 ⊕ Fin 900 → ℂ) (U₀ : Matrix.unitaryGroup (Fin 100) ℂ)
      (σ : Equiv.Perm (Fin 100 ⊕ Fin 900)),
      (∀ i, d i ≠ 0) ∧
      d (Sum.inl 0) = 9 / 10 ∧
      (∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5) ∧
      IsStarNormal (sparseNormalMatrix d U₀ σ) ∧
      IsUnit (sparseNormalMatrix d U₀ σ) ∧
      spectralRadius ℂ (sparseNormalMatrix d U₀ σ) = ENNReal.ofReal (9 / 10) ∧
      dominantEigenvalues (sparseNormalMatrix d U₀ σ) = {9 / 10} := by
  let sample : ℂ :=
    (3 / 5 : ℂ) * ((1 / 2 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ))
  have hsample := ex2_discSample_ne_zero_and_norm_le (a := 1 / 2) (b := 1 / 4)
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩ (by norm_num)
  let d : Fin 100 ⊕ Fin 900 → ℂ := fun i ↦ if i = Sum.inl 0 then 9 / 10 else sample
  have hd_ne : ∀ i, d i ≠ 0 := by
    intro i
    dsimp [d]
    split_ifs
    · norm_num
    · exact hsample.1
  have hd0 : d (Sum.inl 0) = 9 / 10 := by simp [d]
  have hd_le : ∀ i, i ≠ Sum.inl 0 → ‖d i‖ ≤ 3 / 5 := by
    intro i hi
    simp only [d, hi, ↓reduceIte]
    exact hsample.2
  refine ⟨d, 1, 1, hd_ne, hd0, hd_le, isStarNormal_sparseNormalMatrix d 1 1,
    (ex2_zero_notMem_spectrum_and_isUnit hd_ne 1 1).2,
    ex2_spectralRadius_sparseNormalMatrix hd0 hd_le 1 1,
    ex2_dominantEigenvalues_sparseNormalMatrix hd0 hd_le 1 1⟩

end Papers.arxiv_2512_18848
