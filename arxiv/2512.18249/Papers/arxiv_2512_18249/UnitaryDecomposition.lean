module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuradha Mahasinghe, Kaushika De Silva,
   Xavier Cadet, Peter Chin, Frederic Cadet, Jingbo Wang, "Hermitian Matrix Function Synthesis
   without Block-Encoding", arXiv:2512.18249, https://arxiv.org/abs/2512.18249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Unitary Decomposition of Hermitian Contractions

This module formalizes the algebraic unitary decomposition of Hermitian contractions
(`main.tex`, Section 3.1, Eqs. (1)–(3)), the spectral
characterization and low-rank/kernel action of $\sqrt{I - A^2}$ (Section 4.1, `main.tex:521-573`),
the connection to the Halmos unitary dilation (`main.tex:565-572`), and the exponential unitary
identity $e^{iA} + (e^{iA})^\dagger = 2 \cos(A)$ (Section 5, `main.tex:633-641`) for
`arXiv:2512.18249`.

## Main definitions

* `Papers.arxiv_2512_18249.sqrtOneSubSq`: the positive semidefinite square root
  $\sqrt{I - A^2} = \mathrm{CFC.sqrt}(1 - A^2)$.
* `Papers.arxiv_2512_18249.hermitianUnitary`: the unitary operator $U = A + i\sqrt{I - A^2}$
  from Eq. (1).
* `Papers.arxiv_2512_18249.halmosDilation` and
  `Papers.arxiv_2512_18249.symmetricHalmosDilation`: the $2 \times 2$ block Halmos unitary
  dilations of a Hermitian contraction.
* `Papers.arxiv_2512_18249.expHermitianUnitary`: the exponential unitary $e^{iA}$
  from Section 5.

## Main results

* `Papers.arxiv_2512_18249.posSemidef_one_sub_sq_of_norm_le_one`: for Hermitian `A` with
  spectral norm `‖A‖ ≤ 1`, `1 - A ^ 2` is positive semidefinite.
* `Papers.arxiv_2512_18249.hermitianUnitary_mem_unitaryGroup`,
  `Papers.arxiv_2512_18249.hermitianUnitary_conjTranspose`,
  `Papers.arxiv_2512_18249.hermitianUnitary_add_conjTranspose`: Eqs. (1)–(3) showing `U` is
  unitary, `Uᴴ = A - i√(I - A²)`, and `A = (U + Uᴴ) / 2`.
* `Papers.arxiv_2512_18249.sqrtOneSubSq_eq_cfc`,
  `Papers.arxiv_2512_18249.sqrtOneSubSq_mulVec_eigenvectorBasis`: spectral characterization of
  $\sqrt{I - A^2}$ on the eigenbasis of `A`.
* `Papers.arxiv_2512_18249.sqrtOneSubSq_mulVec_of_mulVec_eq_zero`: on $\ker A$, $\sqrt{I - A^2}$
  acts as the identity (Section 4.1 low-rank/kernel property).
* `Papers.arxiv_2512_18249.halmosDilation_mem_unitaryGroup` and
  `Papers.arxiv_2512_18249.hadamard_conj_symmetricHalmosDilation`: unitarity of the Halmos
  dilation and Hadamard diagonalization to $\mathrm{diag}(U, U^\dagger)$.
* `Papers.arxiv_2512_18249.expHermitianUnitary_add_conjTranspose`: $e^{iA} + (e^{iA})^\dagger =
  2\cos(A)$ and recovery of $P(A)$ via $\arccos$ on spectrum $[0, \pi]$.
-/

public section

namespace Papers.arxiv_2512_18249

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

section UnitaryDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive semidefinite matrix square root $\sqrt{I - A^2}$ defined via the continuous
functional calculus `CFC.sqrt`. -/
noncomputable def sqrtOneSubSq (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  CFC.sqrt (1 - A ^ 2)

/-- The unitary operator $U = A + i\sqrt{I - A^2}$ associated to a Hermitian contraction $A$
(`main.tex`, Section 3.1, Eq. (1)). -/
noncomputable def hermitianUnitary (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A + Complex.I • sqrtOneSubSq A

/-- For a Hermitian matrix `A` with spectral (`ℓ²` operator) norm `‖A‖ ≤ 1`, every
eigenvalue satisfies `|λ_i| ≤ 1`. -/
theorem abs_eigenvalues_le_one_of_norm_le_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) (i : ι) : |hA.eigenvalues i| ≤ 1 := by
  have hdiag_norm :
      ‖(diagonal (Complex.ofReal ∘ hA.eigenvalues) : Matrix ι ι ℂ)‖ = ‖A‖ := by
    calc
      ‖(diagonal (Complex.ofReal ∘ hA.eigenvalues) : Matrix ι ι ℂ)‖
          = ‖Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
              (diagonal (RCLike.ofReal ∘ hA.eigenvalues))‖ := by
            rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
              CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
            rfl
      _ = ‖A‖ := congrArg norm hA.spectral_theorem.symm
  rw [Matrix.l2_opNorm_diagonal] at hdiag_norm
  have hi : ‖(Complex.ofReal ∘ hA.eigenvalues) i‖ ≤ ‖A‖ := by
    rw [← hdiag_norm]
    exact norm_le_pi_norm (Complex.ofReal ∘ hA.eigenvalues) i
  simpa [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hi.trans hnorm

/-- For a Hermitian matrix `A` with `‖A‖ ≤ 1`, every eigenvalue satisfies
`0 ≤ 1 - λ_i ^ 2`. -/
theorem one_sub_eigenvalues_sq_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) (i : ι) : 0 ≤ 1 - hA.eigenvalues i ^ 2 := by
  have h := abs_eigenvalues_le_one_of_norm_le_one hA hnorm i
  have hsq : hA.eigenvalues i ^ 2 ≤ 1 := by
    nlinarith [sq_abs (hA.eigenvalues i), abs_nonneg (hA.eigenvalues i)]
  linarith

/-- If `A` is Hermitian, then `1 - A ^ 2` equals the functional calculus
`hA.cfc (fun x ↦ 1 - x ^ 2)`. -/
theorem one_sub_sq_eq_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    1 - A ^ 2 = hA.cfc (fun x : ℝ ↦ 1 - x ^ 2) := by
  have hsq : A ^ 2 = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal (fun i ↦ ((hA.eigenvalues i ^ 2 : ℝ) : ℂ))) := by
    calc
      A ^ 2 = A * A := sq A
      _ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) *
          Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
          conv_lhs => rw [hA.spectral_theorem]
      _ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
              diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := (map_mul _ _ _).symm
      _ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
            (diagonal (fun i ↦ ((hA.eigenvalues i ^ 2 : ℝ) : ℂ))) := by
          rw [diagonal_mul_diagonal]
          congr 2
          ext i
          simp [Function.comp_apply, sq]
  calc
    1 - A ^ 2 = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary 1 -
        Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (diagonal (fun i ↦ ((hA.eigenvalues i ^ 2 : ℝ) : ℂ))) := by
        rw [map_one, hsq]
    _ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (1 - diagonal (fun i ↦ ((hA.eigenvalues i ^ 2 : ℝ) : ℂ))) := (map_sub _ _ _).symm
    _ = hA.cfc (fun x : ℝ ↦ 1 - x ^ 2) := by
        rw [Matrix.IsHermitian.cfc]
        congr 1
        ext i j
        by_cases hij : i = j <;> simp [hij]

/-- For a Hermitian contraction `A` (`‖A‖ ≤ 1`), `1 - A ^ 2` is positive semidefinite. -/
theorem posSemidef_one_sub_sq_of_norm_le_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) : (1 - A ^ 2).PosSemidef := by
  rw [one_sub_sq_eq_cfc hA, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag : (diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ 1 - x ^ 2) ∘ hA.eigenvalues) :
      Matrix ι ι ℂ).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact Complex.zero_le_real.mpr (one_sub_eigenvalues_sq_nonneg hA hnorm i)
  simpa [Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc] using
    hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι ℂ)

/-- For a Hermitian contraction `A`, `sqrtOneSubSq A` equals
`hA.cfc (fun x ↦ Real.sqrt (1 - x ^ 2))` (`main.tex`, Section 4.1, lines 531–535). -/
theorem sqrtOneSubSq_eq_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hnorm : ‖A‖ ≤ 1) :
    sqrtOneSubSq A = hA.cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) := by
  have hB_psd : (hA.cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))).PosSemidef := by
    rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hdiag : (diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) ∘
        hA.eigenvalues) : Matrix ι ι ℂ).PosSemidef := by
      rw [posSemidef_diagonal_iff]
      intro i
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
    simpa [Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_assoc] using
      hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hB_sq : hA.cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) *
      hA.cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) = 1 - A ^ 2 := by
    rw [one_sub_sq_eq_cfc hA, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, ← map_mul,
      diagonal_mul_diagonal]
    congr 2
    ext i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]
    congr 1
    exact Real.mul_self_sqrt (one_sub_eigenvalues_sq_nonneg hA hnorm i)
  rw [sqrtOneSubSq]
  exact CFC.sqrt_unique hB_sq hB_psd.nonneg

/-- `sqrtOneSubSq A` is always positive semidefinite. -/
theorem sqrtOneSubSq_posSemidef (A : Matrix ι ι ℂ) : (sqrtOneSubSq A).PosSemidef :=
  (CFC.sqrt_nonneg (1 - A ^ 2)).posSemidef

/-- `sqrtOneSubSq A` is always Hermitian. -/
theorem sqrtOneSubSq_isHermitian (A : Matrix ι ι ℂ) : (sqrtOneSubSq A).IsHermitian :=
  (sqrtOneSubSq_posSemidef A).isHermitian

/-- For a Hermitian contraction `A`, `(sqrtOneSubSq A) ^ 2 = 1 - A ^ 2`. -/
theorem sqrtOneSubSq_sq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hnorm : ‖A‖ ≤ 1) :
    sqrtOneSubSq A ^ 2 = 1 - A ^ 2 := by
  rw [sq, sqrtOneSubSq]
  exact CFC.sqrt_mul_sqrt_self (1 - A ^ 2) (posSemidef_one_sub_sq_of_norm_le_one hA hnorm).nonneg

/-- For a Hermitian contraction `A`, `A` commutes with `sqrtOneSubSq A`. -/
theorem commute_sqrtOneSubSq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hnorm : ‖A‖ ≤ 1) :
    Commute A (sqrtOneSubSq A) := by
  rw [Commute, SemiconjBy, sqrtOneSubSq_eq_cfc hA hnorm]
  calc
    A * hA.cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
        = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) *
          Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) ∘
              hA.eigenvalues)) := by
          rw [Matrix.IsHermitian.cfc]
          exact congrArg (· * _) hA.spectral_theorem
    _ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) ∘ hA.eigenvalues) *
            diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
          rw [← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 2; ext i; exact mul_comm _ _
    _ = hA.cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) * A := by
          rw [map_mul, ← Matrix.IsHermitian.cfc]
          exact congrArg (_ * ·) hA.spectral_theorem.symm

/-- Conjugate transpose of $U = A + i\sqrt{I - A^2}$ is $U^\dagger = A - i\sqrt{I - A^2}$
(`main.tex`, Section 3.1, Eq. (2)). -/
theorem hermitianUnitary_conjTranspose {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (hermitianUnitary A)ᴴ = A - Complex.I • sqrtOneSubSq A := by
  rw [hermitianUnitary, conjTranspose_add, conjTranspose_smul, hA.eq,
    (sqrtOneSubSq_isHermitian A).eq]
  simp [sub_eq_add_neg]

/-- For a Hermitian contraction `A` (`‖A‖ ≤ 1`), $U = A + i\sqrt{I - A^2}$ is unitary
(`main.tex`, Section 3.1, Eq. (1)). -/
theorem hermitianUnitary_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) : hermitianUnitary A ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, hermitianUnitary_conjTranspose hA,
    hermitianUnitary]
  have hcomm := commute_sqrtOneSubSq hA hnorm
  have hsq := sqrtOneSubSq_sq hA hnorm
  calc
    (A - Complex.I • sqrtOneSubSq A) * (A + Complex.I • sqrtOneSubSq A)
        = A * A + Complex.I • (A * sqrtOneSubSq A - sqrtOneSubSq A * A) -
            (Complex.I * Complex.I) • (sqrtOneSubSq A * sqrtOneSubSq A) := by
          simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
          abel
    _ = A ^ 2 + 0 - (-1 : ℂ) • (1 - A ^ 2) := by
          rw [← sq A, ← sq (sqrtOneSubSq A), hsq, hcomm.eq, sub_self, smul_zero,
            Complex.I_mul_I]
    _ = 1 := by
          simp

/-- Symmetric recovery of a Hermitian matrix from its unitary decomposition:
$A = \frac{1}{2}(U + U^\dagger)$ (`main.tex`, Section 3.1, Eq. (3)). -/
theorem hermitianUnitary_add_conjTranspose {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (1 / 2 : ℂ) • (hermitianUnitary A + (hermitianUnitary A)ᴴ) = A := by
  rw [hermitianUnitary_conjTranspose hA, hermitianUnitary]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Spectral diagonalization of `hermitianUnitary A` in the eigenbasis of `A`. -/
theorem hermitianUnitary_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) :
    hermitianUnitary A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun i ↦ (hA.eigenvalues i : ℂ) +
        Complex.I * (Real.sqrt (1 - hA.eigenvalues i ^ 2) : ℂ)) := by
  calc
    hermitianUnitary A = A + Complex.I • hA.cfc (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) := by
      rw [hermitianUnitary, sqrtOneSubSq_eq_cfc hA hnorm]
    _ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) +
        Complex.I • Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) ∘
            hA.eigenvalues)) := by
      rw [Matrix.IsHermitian.cfc]
      exact congrArg (· + _) hA.spectral_theorem
    _ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (diagonal fun i ↦ (hA.eigenvalues i : ℂ) +
            Complex.I * (Real.sqrt (1 - hA.eigenvalues i ^ 2) : ℂ)) := by
      rw [← map_smul, ← map_add]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij]

/-- Action of $\sqrt{I - A^2}$ on an eigenvector of `A`: multiplies by $\sqrt{1 - \lambda_i^2}$
(`main.tex`, Section 4.1, lines 531–535). -/
theorem sqrtOneSubSq_mulVec_eigenvectorBasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) (j : ι) :
    sqrtOneSubSq A *ᵥ (hA.eigenvectorBasis j : ι → ℂ) =
      (Real.sqrt (1 - hA.eigenvalues j ^ 2) : ℂ) • (hA.eigenvectorBasis j : ι → ℂ) := by
  rw [sqrtOneSubSq_eq_cfc hA hnorm, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA.star_eigenvectorUnitary_mulVec]
  have hsingle : diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) ∘
      hA.eigenvalues) *ᵥ Pi.single j (1 : ℂ) =
      (Real.sqrt (1 - hA.eigenvalues j ^ 2) : ℂ) • Pi.single j (1 : ℂ) := by
    ext i
    rw [mulVec_diagonal]
    by_cases hi : i = j
    · subst hi
      simp [Function.comp_apply]
    · simp [Pi.single_eq_of_ne hi]
  rw [hsingle, mulVec_smul, hA.eigenvectorUnitary_mulVec]

/-- Action of $U = A + i\sqrt{I - A^2}$ on an eigenvector of `A`: multiplies by the unit-modulus
eigenvalue $\lambda_j + i\sqrt{1 - \lambda_j^2}$. -/
theorem hermitianUnitary_mulVec_eigenvectorBasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) (j : ι) :
    hermitianUnitary A *ᵥ (hA.eigenvectorBasis j : ι → ℂ) =
      ((hA.eigenvalues j : ℂ) + Complex.I * (Real.sqrt (1 - hA.eigenvalues j ^ 2) : ℂ)) •
        (hA.eigenvectorBasis j : ι → ℂ) := by
  rw [hermitianUnitary, add_mulVec, smul_mulVec, hA.mulVec_eigenvectorBasis,
    sqrtOneSubSq_mulVec_eigenvectorBasis hA hnorm, smul_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), ← add_smul]
  rfl

/-- Every eigenvalue $\lambda_j + i\sqrt{1 - \lambda_j^2}$ of `hermitianUnitary A` has unit norm. -/
theorem norm_eigenvalue_hermitianUnitary {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) (j : ι) :
    ‖(hA.eigenvalues j : ℂ) +
      Complex.I * (Real.sqrt (1 - hA.eigenvalues j ^ 2) : ℂ)‖ = 1 := by
  have hnonneg := one_sub_eigenvalues_sq_nonneg hA hnorm j
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  rw [← sq, ← sq, Real.sq_sqrt hnonneg]
  ring_nf
  exact Real.sqrt_one

/-- Low-rank / kernel property (`main.tex`, Section 4.1, lines 553–558): on $\ker A$,
$\sqrt{I - A^2}$ acts as the identity. -/
theorem sqrtOneSubSq_mulVec_of_mulVec_eq_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) {v : ι → ℂ} (hv : A *ᵥ v = 0) :
    sqrtOneSubSq A *ᵥ v = v := by
  let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hsum : ∑ j, (inner ℂ (hA.eigenvectorBasis j) vE) •
      (hA.eigenvectorBasis j : ι → ℂ) = v := by
    have hrepr := hA.eigenvectorBasis.sum_repr' vE
    have hof := congrArg WithLp.ofLp hrepr
    simpa [vE, WithLp.ofLp_sum, WithLp.ofLp_smul] using hof
  have hcoeff : ∀ j, hA.eigenvalues j = 0 ∨ inner ℂ (hA.eigenvectorBasis j) vE = 0 := by
    intro j
    have h0 : inner ℂ (hA.eigenvectorBasis j) (WithLp.toLp 2 (A *ᵥ v)) = 0 := by
      rw [hv]
      simp
    have hAij : ∀ x y, A x y = star (A y x) := fun x y ↦ by
      simpa [conjTranspose_apply] using congrFun (congrFun hA.eq.symm x) y
    have hadj : inner ℂ (hA.eigenvectorBasis j) (WithLp.toLp 2 (A *ᵥ v)) =
        (hA.eigenvalues j : ℂ) * inner ℂ (hA.eigenvectorBasis j) vE := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [vE, dotProduct, mulVec, Pi.star_apply]
      calc
        ∑ i, (∑ k, A i k * v k) * star ((hA.eigenvectorBasis j).ofLp i)
            = ∑ k, v k * ∑ i, A i k * star ((hA.eigenvectorBasis j).ofLp i) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = ∑ k, v k * star ((A *ᵥ (hA.eigenvectorBasis j : ι → ℂ)) k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              congr 1
              simp only [mulVec, dotProduct, star_sum, star_mul']
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hAij i k, mul_comm]
        _ = (hA.eigenvalues j : ℂ) * ∑ k, v k * star ((hA.eigenvectorBasis j).ofLp k) := by
              rw [hA.mulVec_eigenvectorBasis, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul,
                Complex.star_def, map_mul, RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal]
              ring
    rw [hadj] at h0
    rcases mul_eq_zero.mp h0 with hlam | hinn
    · exact Or.inl (Complex.ofReal_eq_zero.mp hlam)
    · exact Or.inr hinn
  conv_lhs => rw [← hsum]
  rw [mulVec_sum]
  conv_rhs => rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_smul, sqrtOneSubSq_mulVec_eigenvectorBasis hA hnorm]
  rcases hcoeff j with hlam | hinn
  · simp [hlam]
  · simp [hinn]

/-- On $\ker A$, the unitary operator $U = A + i\sqrt{I - A^2}$ acts as multiplication by $i$. -/
theorem hermitianUnitary_mulVec_of_mulVec_eq_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) {v : ι → ℂ} (hv : A *ᵥ v = 0) :
    hermitianUnitary A *ᵥ v = Complex.I • v := by
  rw [hermitianUnitary, add_mulVec, hv, zero_add, smul_mulVec,
    sqrtOneSubSq_mulVec_of_mulVec_eq_zero hA hnorm hv]

/-- Standard $2 \times 2$ block Halmos unitary dilation of a Hermitian contraction `A`:
$\begin{pmatrix} A & \sqrt{I - A^2} \\ \sqrt{I - A^2} & -A \end{pmatrix}$
(`main.tex`, Section 4.1, lines 565–572). -/
noncomputable def halmosDilation (A : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun ⟨a, i⟩ ⟨b, j⟩ ↦
    match a, b with
    | false, false => A i j
    | false, true => sqrtOneSubSq A i j
    | true, false => sqrtOneSubSq A i j
    | true, true => -A i j

/-- Symmetric Halmos unitary dilation $\begin{pmatrix} A & i\sqrt{I - A^2} \\
i\sqrt{I - A^2} & A \end{pmatrix}$, whose Hadamard conjugation is $\mathrm{diag}(U, U^\dagger)$. -/
noncomputable def symmetricHalmosDilation (A : Matrix ι ι ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun ⟨a, i⟩ ⟨b, j⟩ ↦
    match a, b with
    | false, false => A i j
    | false, true => Complex.I * sqrtOneSubSq A i j
    | true, false => Complex.I * sqrtOneSubSq A i j
    | true, true => A i j

/-- The top-left block of `halmosDilation A` recovers `A`. -/
theorem halmosDilation_topLeft (A : Matrix ι ι ℂ) (i j : ι) :
    halmosDilation A (false, i) (false, j) = A i j := by
  simp [halmosDilation]

/-- `halmosDilation A` is unitary whenever `A` is a Hermitian contraction (`‖A‖ ≤ 1`). -/
theorem halmosDilation_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) : halmosDilation A ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hS := sqrtOneSubSq_isHermitian A
  have hsq := sqrtOneSubSq_sq hA hnorm
  have hcomm := commute_sqrtOneSubSq hA hnorm
  have hAij : ∀ x y, star (A x y) = A y x := fun x y ↦ by
    simpa [conjTranspose_apply] using congrFun (congrFun hA.eq y) x
  have hSij : ∀ x y, star (sqrtOneSubSq A x y) = sqrtOneSubSq A y x := fun x y ↦ by
    simpa [conjTranspose_apply] using congrFun (congrFun hS.eq y) x
  have hsq_ij : ∀ i j, ∑ k, A i k * A k j + ∑ k, sqrtOneSubSq A i k * sqrtOneSubSq A k j =
      if i = j then 1 else 0 := fun i j ↦ by
    have h := congrFun (congrFun (show A * A + sqrtOneSubSq A * sqrtOneSubSq A = 1 by
      rw [← sq, ← sq, hsq, add_sub_cancel]) i) j
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] using h
  have hcomm_ij : ∀ i j,
      ∑ k, A i k * sqrtOneSubSq A k j - ∑ k, sqrtOneSubSq A i k * A k j = 0 :=
    fun i j ↦ by
      have h := congrFun (congrFun (show A * sqrtOneSubSq A - sqrtOneSubSq A * A = 0 by
        rw [hcomm.eq, sub_self]) i) j
      simpa [Matrix.sub_apply, Matrix.mul_apply] using h
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, conjTranspose_apply,
    halmosDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  cases a <;> cases b
  · simp only [true_and, hAij, hSij]
    rw [add_comm]
    exact hsq_ij i j
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, hAij, hSij, mul_neg,
      Finset.sum_neg_distrib]
    rw [add_comm, ← sub_eq_add_neg]
    exact hcomm_ij i j
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte, hAij, hSij, star_neg, neg_mul,
      Finset.sum_neg_distrib]
    have h := congrArg Neg.neg (hcomm_ij i j)
    simpa [sub_eq_add_neg, add_comm] using h
  · simp only [true_and, hAij, hSij, star_neg, neg_mul, mul_neg, neg_neg]
    exact hsq_ij i j

/-- `symmetricHalmosDilation A` is unitary whenever `A` is a Hermitian contraction
(`‖A‖ ≤ 1`). -/
theorem symmetricHalmosDilation_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hnorm : ‖A‖ ≤ 1) :
    symmetricHalmosDilation A ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hS := sqrtOneSubSq_isHermitian A
  have hsq := sqrtOneSubSq_sq hA hnorm
  have hcomm := commute_sqrtOneSubSq hA hnorm
  have hAij : ∀ x y, star (A x y) = A y x := fun x y ↦ by
    simpa [conjTranspose_apply] using congrFun (congrFun hA.eq y) x
  have hSij : ∀ x y, star (sqrtOneSubSq A x y) = sqrtOneSubSq A y x := fun x y ↦ by
    simpa [conjTranspose_apply] using congrFun (congrFun hS.eq y) x
  have hsq_ij : ∀ i j, ∑ k, A i k * A k j + ∑ k, sqrtOneSubSq A i k * sqrtOneSubSq A k j =
      if i = j then 1 else 0 := fun i j ↦ by
    have h := congrFun (congrFun (show A * A + sqrtOneSubSq A * sqrtOneSubSq A = 1 by
      rw [← sq, ← sq, hsq, add_sub_cancel]) i) j
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] using h
  have hcomm_ij : ∀ i j,
      ∑ k, A i k * sqrtOneSubSq A k j - ∑ k, sqrtOneSubSq A i k * A k j = 0 :=
    fun i j ↦ by
      have h := congrFun (congrFun (show A * sqrtOneSubSq A - sqrtOneSubSq A * A = 0 by
        rw [hcomm.eq, sub_self]) i) j
      simpa [Matrix.sub_apply, Matrix.mul_apply] using h
  have hstar_IS : ∀ x y, star (Complex.I * sqrtOneSubSq A x y) =
      -(Complex.I * sqrtOneSubSq A y x) := fun x y ↦ by
    rw [star_mul', hSij, Complex.star_def, Complex.conj_I, neg_mul]
  have hI_prod : ∀ i j k, star (Complex.I * sqrtOneSubSq A k i) *
      (Complex.I * sqrtOneSubSq A k j) = sqrtOneSubSq A i k * sqrtOneSubSq A k j := by
    intro i j k
    rw [hstar_IS]
    ring_nf
    simp
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, conjTranspose_apply,
    symmetricHalmosDilation, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  cases a <;> cases b
  · simp only [true_and, hAij, hI_prod]
    rw [add_comm]
    exact hsq_ij i j
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    have h := congrArg (Complex.I * ·) (hcomm_ij i j)
    rw [mul_zero, mul_sub, Finset.mul_sum, Finset.mul_sum] at h
    calc
      ∑ k, star (Complex.I * sqrtOneSubSq A k i) * A k j +
          ∑ k, star (A k i) * (Complex.I * sqrtOneSubSq A k j)
          = ∑ k, Complex.I * (A i k * sqrtOneSubSq A k j) -
            ∑ k, Complex.I * (sqrtOneSubSq A i k * A k j) := by
          rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hAij]; ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hstar_IS]; ring
      _ = 0 := h
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
    have h := congrArg (Complex.I * ·) (hcomm_ij i j)
    rw [mul_zero, mul_sub, Finset.mul_sum, Finset.mul_sum] at h
    calc
      ∑ k, star (A k i) * (Complex.I * sqrtOneSubSq A k j) +
          ∑ k, star (Complex.I * sqrtOneSubSq A k i) * A k j
          = ∑ k, Complex.I * (A i k * sqrtOneSubSq A k j) -
            ∑ k, Complex.I * (sqrtOneSubSq A i k * A k j) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hAij]; ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hstar_IS]; ring
      _ = 0 := h
  · simp only [true_and, hAij, hI_prod]
    exact hsq_ij i j

/-- Conjugating `symmetricHalmosDilation A` by $H \otimes I$ yields the block-diagonal unitary
$\mathrm{diag}(U, U^\dagger)$ with $U = A + i\sqrt{I - A^2}$. -/
theorem hadamard_conj_symmetricHalmosDilation {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) * symmetricHalmosDilation A *
      (Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) =
      Matrix.of fun ⟨a, i⟩ ⟨b, j⟩ ↦
        match a, b with
        | false, false => hermitianUnitary A i j
        | false, true => 0
        | true, false => 0
        | true, true => (hermitianUnitary A)ᴴ i j := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2⁻¹ : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hH : ∀ a b : Bool, Cslib.Quantum.Gate.hadamardMatrix a b =
      (if a && b then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := fun a b ↦ by
    simp [Cslib.Quantum.Gate.hadamardMatrix]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, kroneckerMap_apply,
    hH, symmetricHalmosDilation, Matrix.of_apply, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, ite_mul,
    zero_mul, mul_zero, mul_one]
  cases a <;> cases b
  · rw [hermitianUnitary]
    simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) * A i j +
          ((Real.sqrt 2)⁻¹ : ℝ) * (Complex.I * sqrtOneSubSq A i j)) *
            ((Real.sqrt 2)⁻¹ : ℝ) +
        (((Real.sqrt 2)⁻¹ : ℝ) * (Complex.I * sqrtOneSubSq A i j) +
          ((Real.sqrt 2)⁻¹ : ℝ) * A i j) * ((Real.sqrt 2)⁻¹ : ℝ)
          = 2 * (A i j + Complex.I * sqrtOneSubSq A i j) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 := by
            ring
      _ = A i j + Complex.I * sqrtOneSubSq A i j := by
            rw [h2]; ring
  · simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
    ring
  · simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
    ring
  · rw [hermitianUnitary_conjTranspose hA]
    simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      (-(((Real.sqrt 2)⁻¹ : ℝ) * A i j) +
          ((Real.sqrt 2)⁻¹ : ℝ) * (Complex.I * sqrtOneSubSq A i j)) *
            -((Real.sqrt 2)⁻¹ : ℝ) +
        (-(((Real.sqrt 2)⁻¹ : ℝ) * (Complex.I * sqrtOneSubSq A i j)) +
          ((Real.sqrt 2)⁻¹ : ℝ) * A i j) * ((Real.sqrt 2)⁻¹ : ℝ)
          = 2 * (A i j - Complex.I * sqrtOneSubSq A i j) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 := by
            ring
      _ = A i j - Complex.I * sqrtOneSubSq A i j := by
            rw [h2]; ring

/-- Exponential unitary operator $V = e^{i A}$ (`main.tex`, Section 5, line 634). -/
noncomputable def expHermitianUnitary (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  NormedSpace.exp (Complex.I • A)

/-- For any Hermitian matrix `A`, $e^{i A}$ is diagonalized in the eigenbasis of `A` with
eigenvalues $e^{i \lambda_j}$. -/
theorem expHermitianUnitary_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    expHermitianUnitary A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun j ↦ Complex.exp (Complex.I * (hA.eigenvalues j : ℂ))) := by
  rw [expHermitianUnitary]
  let u : (Matrix ι ι ℂ)ˣ := Unitary.toUnits hA.eigenvectorUnitary
  have hu_val : (u : Matrix ι ι ℂ) = hA.eigenvectorUnitary := rfl
  have hu_inv :
      (↑u⁻¹ : Matrix ι ι ℂ) = star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := rfl
  have hI : Complex.I • A = (u : Matrix ι ι ℂ) *
      (diagonal fun j ↦ Complex.I * (hA.eigenvalues j : ℂ)) *
        (↑u⁻¹ : Matrix ι ι ℂ) := by
    calc
      Complex.I • A = Complex.I • Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ hA.eigenvalues)) :=
          congrArg (Complex.I • ·) hA.spectral_theorem
      _ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (diagonal fun j ↦ Complex.I * (hA.eigenvalues j : ℂ)) := by
          rw [← map_smul]
          congr 1
          ext i j
          by_cases hij : i = j <;> simp [hij]
      _ = (u : Matrix ι ι ℂ) * (diagonal fun j ↦ Complex.I * (hA.eigenvalues j : ℂ)) *
          (↑u⁻¹ : Matrix ι ι ℂ) := by
          rw [Unitary.conjStarAlgAut_apply, hu_val, hu_inv]
  rw [hI, Matrix.exp_units_conj, Matrix.exp_diagonal, Unitary.conjStarAlgAut_apply, hu_val, hu_inv]
  congr 2
  have hexp_pi : NormedSpace.exp (fun j ↦ Complex.I * (hA.eigenvalues j : ℂ)) =
      fun j ↦ Complex.exp (Complex.I * (hA.eigenvalues j : ℂ)) := by
    ext j
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (Pi.evalAlgHom ℚ (fun _ : ι ↦ ℂ) j)
      (continuous_apply j) (fun k ↦ Complex.I * (hA.eigenvalues k : ℂ))
  rw [hexp_pi]

/-- For any Hermitian matrix `A`, $(e^{i A})^\dagger = e^{-i A}$. -/
theorem expHermitianUnitary_conjTranspose {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (expHermitianUnitary A)ᴴ = NormedSpace.exp (-(Complex.I • A)) := by
  rw [expHermitianUnitary, ← Matrix.exp_conjTranspose, conjTranspose_smul, hA.eq]
  simp

/-- For any Hermitian matrix `A`, $e^{i A}$ is unitary (`main.tex`, Section 5, line 634). -/
theorem expHermitianUnitary_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    expHermitianUnitary A ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, expHermitianUnitary_conjTranspose hA,
    expHermitianUnitary,
    ← Matrix.exp_add_of_commute (-(Complex.I • A)) (Complex.I • A)
      (Commute.refl (Complex.I • A)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

/-- For any Hermitian matrix `A`, $e^{iA} + (e^{iA})^\dagger = 2 \cos(A)$
(`main.tex`, Section 5, line 636). -/
theorem expHermitianUnitary_add_conjTranspose {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    expHermitianUnitary A + (expHermitianUnitary A)ᴴ = (2 : ℂ) • hA.cfc Real.cos := by
  have h1 := expHermitianUnitary_spectral hA
  have h2 : (expHermitianUnitary A)ᴴ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun j ↦ Complex.exp (-(Complex.I * (hA.eigenvalues j : ℂ)))) := by
    rw [h1, ← star_eq_conjTranspose, ← map_star]
    congr 1
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    ext j
    simp [Pi.star_apply, ← Complex.exp_conj]
  rw [h2, h1, ← map_add, Matrix.IsHermitian.cfc, ← map_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [Complex.ofReal_cos, Complex.cos]
    have hpos : (hA.eigenvalues i : ℂ) * Complex.I = Complex.I * (hA.eigenvalues i : ℂ) :=
      mul_comm _ _
    have hneg :
        -(hA.eigenvalues i : ℂ) * Complex.I = -(Complex.I * (hA.eigenvalues i : ℂ)) := by
      ring
    rw [hpos, hneg]
    ring
  · simp [hij]

/-- Recovery of `A` from $\frac{1}{2}(e^{iA} + (e^{iA})^\dagger) = \cos(A)$ via `Real.arccos` when
all eigenvalues of `A` lie in $[0, \pi]$ (`main.tex`, Section 5, line 640). -/
theorem cfc_arccos_half_expHermitianUnitary_add_conjTranspose {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hspec : ∀ j, hA.eigenvalues j ∈ Set.Icc 0 Real.pi) :
    cfc Real.arccos
      ((1 / 2 : ℂ) • (expHermitianUnitary A + (expHermitianUnitary A)ᴴ)) = A := by
  have hhalf : (1 / 2 : ℂ) • (expHermitianUnitary A + (expHermitianUnitary A)ᴴ) =
      cfc Real.cos A := by
    rw [expHermitianUnitary_add_conjTranspose hA, smul_smul, hA.cfc_eq]
    norm_num
  have hcos_cont : ContinuousOn Real.cos (spectrum ℝ A) := Real.continuous_cos.continuousOn
  have harccos_cont : ContinuousOn Real.arccos (Real.cos '' spectrum ℝ A) :=
    Real.continuous_arccos.continuousOn
  have hcomp : cfc (Real.arccos ∘ Real.cos) A = cfc Real.arccos (cfc Real.cos A) :=
    cfc_comp Real.arccos Real.cos A hA.isSelfAdjoint harccos_cont hcos_cont
  rw [hhalf, ← hcomp, hA.cfc_eq, Matrix.IsHermitian.cfc]
  conv_rhs => rw [hA.spectral_theorem]
  congr 2
  ext j
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  congr 1
  exact Real.arccos_cos (hspec j).1 (hspec j).2

end UnitaryDecomposition

end Papers.arxiv_2512_18249
