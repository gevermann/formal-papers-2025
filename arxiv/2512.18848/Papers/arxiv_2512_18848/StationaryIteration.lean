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

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Normal

/-!
# Stationary Iterations, Classical Chebyshev Acceleration, and Sparse Normal Matrices

Foundational matrix-iterative, semi-iterative, spectral, and sparse-normal infrastructure for
Nurgül Gökgöz, *Generalized Chebyshev Acceleration on the unit disc* (`arXiv:2512.18848v1`):

1. **Stationary and power-stepped linear iterations**: the basic affine iteration
   $\mathbf{x}^{(m)} = M \mathbf{x}^{(m-1)} + \mathbf{g}$, invertibility of $I - M$ under
   $\rho(M) < 1$, unique fixed-point solution $\mathbf{x} = (I - M)^{-1}\mathbf{g}$, exact error
   propagation $\mathbf{x} - \mathbf{x}^{(m)} = M^m(\mathbf{x} - \mathbf{x}^{(0)})$, necessary and
   sufficient convergence criterion $\rho(M) < 1$, and equivalence with the $k$-step iteration
   $\mathbf{x}^{(m)} = M^k \mathbf{x}^{(m-1)} + (I + M + \dots + M^{k-1})\mathbf{g}$.
2. **General semi-iterative methods**: weighted combinations
   $\mathbf{y}^{(m)} = \sum_{j=0}^m \nu_j(m)\mathbf{x}^{(j)}$, consistency $\sum_{j=0}^m \nu_j(m)
   = 1$, associated residual polynomial $p_m(\lambda) = \sum_{j=0}^m \nu_j(m)\lambda^j$ with
   $p_m(1) = 1$, exact error identity $\boldsymbol{\eta}^{(m)} = p_m(M)\boldsymbol{\epsilon}^{(0)}$,
   and Euclidean operator-norm bound $\|\boldsymbol{\eta}^{(m)}\|_2 \le \|p_m(M)\|_2
   \|\boldsymbol{\epsilon}^{(0)}\|_2$.
3. **Classical Chebyshev acceleration**: strict positivity $T_m(1/\rho) \ge 1 > 0$ for
   $0 < \rho < 1$, normalized Chebyshev polynomial $p_m(\lambda) = T_m(\lambda/\rho)/T_m(1/\rho)$,
   three-term polynomial and vector recurrences, exact error identity for all $m \in \mathbb{N}$,
   and asymptotic convergence factor $(1 - \sqrt{1 - r^2})/r = e^{-\alpha}$ when
   $1/r = \cosh\alpha$.
4. **Dominant eigenvalues, conjugate-eigenvalue partners, and sparse normal matrices**: dominant
   spectrum $S = \{\mu \in \sigma(M) : |\mu| = \rho(M)\}$ (finiteness, nonemptiness, nonvanishing
   when $|S| \ge 2$, and power-map spectral identity), conjugate-eigenvalue partner relation
   $P^{-1} M P = D_0$ and $\widetilde{M} = P \overline{D}_0 P^{-1}$ (commutativity, powers,
   conjugate spectrum, spectral radius, and $\widetilde{M} = M^*$ for normal $M$), and the
   block-permuted unitary generator $M = U^* D U$ producing normal matrices with spectrum
   $\mathrm{range}(d)$ and at most $m^2 + r$ nonzero entries.

## Main declarations

- `Papers.arxiv_2512_18848.semiIterativePoly`,
  `Papers.arxiv_2512_18848.semiIterativePoly_eval_one`,
  `Papers.arxiv_2512_18848.aeval_semiIterativePoly`.
- `Papers.arxiv_2512_18848.one_le_chebyshev_T_eval_one_div`,
  `Papers.arxiv_2512_18848.chebyshev_T_eval_one_div_pos`,
  `Papers.arxiv_2512_18848.classicalChebyshevSemiPoly`,
  `Papers.arxiv_2512_18848.classicalChebyshevSemiPoly_eval_one`,
  `Papers.arxiv_2512_18848.classicalChebyshevSemiPoly_add_two`,
  `Papers.arxiv_2512_18848.classicalChebyshevFactor_eq_exp_neg`.
- `Papers.arxiv_2512_18848.stationaryIter`,
  `Papers.arxiv_2512_18848.isUnit_one_sub_of_spectralRadius_lt_one`,
  `Papers.arxiv_2512_18848.stationarySol`,
  `Papers.arxiv_2512_18848.one_sub_mulVec_eq_iff_eq_stationarySol`,
  `Papers.arxiv_2512_18848.stationarySol_eq_mulVec_add`,
  `Papers.arxiv_2512_18848.stationaryIter_sub_eq_pow_mulVec`,
  `Papers.arxiv_2512_18848.forall_tendsto_stationaryIter_iff_spectralRadius_lt_one`,
  `Papers.arxiv_2512_18848.tendsto_stationaryIter_stationarySol`.
- `Papers.arxiv_2512_18848.powerIterRhs`,
  `Papers.arxiv_2512_18848.spectralRadius_pow_lt_one`,
  `Papers.arxiv_2512_18848.isUnit_geom_sum_of_spectralRadius_lt_one`,
  `Papers.arxiv_2512_18848.stationarySol_pow_powerIterRhs`,
  `Papers.arxiv_2512_18848.stationaryIter_mul_eq_stationaryIter_pow`,
  `Papers.arxiv_2512_18848.tendsto_stationaryIter_and_powerIter_same_limit`.
- `Papers.arxiv_2512_18848.semiIterativeVec`,
  `Papers.arxiv_2512_18848.sub_semiIterativeVec_eq_aeval_mulVec`,
  `Papers.arxiv_2512_18848.l2Norm_sub_semiIterativeVec_le`,
  `Papers.arxiv_2512_18848.classicalChebyshevIter`,
  `Papers.arxiv_2512_18848.sub_classicalChebyshevIter_eq_aeval_mulVec`.
- `Papers.arxiv_2512_18848.dominantEigenvalues`,
  `Papers.arxiv_2512_18848.mem_dominantEigenvalues_iff_spectralRadius`,
  `Papers.arxiv_2512_18848.finite_dominantEigenvalues`,
  `Papers.arxiv_2512_18848.dominantEigenvalues_nonempty`,
  `Papers.arxiv_2512_18848.ne_zero_of_mem_dominantEigenvalues_of_two_le_ncard`,
  `Papers.arxiv_2512_18848.spectrum_pow_matrix`,
  `Papers.arxiv_2512_18848.dominantEigenvalues_pow`,
  `Papers.arxiv_2512_18848.spectralRadius_pow`.
- `Papers.arxiv_2512_18848.IsConjugateEigenPartner`,
  `Papers.arxiv_2512_18848.IsConjugateEigenPartner.commute`,
  `Papers.arxiv_2512_18848.IsConjugateEigenPartner.pow`,
  `Papers.arxiv_2512_18848.IsConjugateEigenPartner.spectrum_eq`,
  `Papers.arxiv_2512_18848.IsConjugateEigenPartner.spectralRadius_eq`,
  `Papers.arxiv_2512_18848.isConjugateEigenPartner_conjTranspose_of_isStarNormal`.
- `Papers.arxiv_2512_18848.extendedUnitary`,
  `Papers.arxiv_2512_18848.extendedUnitary_mem_unitaryGroup`,
  `Papers.arxiv_2512_18848.sparseNormalMatrix`,
  `Papers.arxiv_2512_18848.conjTranspose_sparseNormalMatrix`,
  `Papers.arxiv_2512_18848.isStarNormal_sparseNormalMatrix`,
  `Papers.arxiv_2512_18848.spectrum_sparseNormalMatrix`,
  `Papers.arxiv_2512_18848.card_support_sparseNormalMatrix_le`.

## Source correspondence

- `chebydisc.tex` (`arXiv:2512.18848v1`):
  - Section 1 (, , lines 65–78) & Section 2 (,
    lines 87–92): `Papers.arxiv_2512_18848.stationaryIter`,
    `Papers.arxiv_2512_18848.isUnit_one_sub_of_spectralRadius_lt_one`,
    `Papers.arxiv_2512_18848.stationarySol`,
    `Papers.arxiv_2512_18848.one_sub_mulVec_eq_iff_eq_stationarySol`,
    `Papers.arxiv_2512_18848.stationarySol_eq_mulVec_add`,
    `Papers.arxiv_2512_18848.stationaryIter_sub_eq_pow_mulVec`,
    `Papers.arxiv_2512_18848.forall_tendsto_stationaryIter_iff_spectralRadius_lt_one`,
    `Papers.arxiv_2512_18848.tendsto_stationaryIter_stationarySol`,
    `Papers.arxiv_2512_18848.powerIterRhs`.
  - Section 3, Lemma 1 (lines 201–210): `Papers.arxiv_2512_18848.spectralRadius_pow_lt_one`,
    `Papers.arxiv_2512_18848.isUnit_geom_sum_of_spectralRadius_lt_one`,
    `Papers.arxiv_2512_18848.stationarySol_pow_powerIterRhs`,
    `Papers.arxiv_2512_18848.tendsto_stationaryIter_and_powerIter_same_limit`.
  - Section 2 (, , , lines 93–114):
    `Papers.arxiv_2512_18848.semiIterativeVec`,
    `Papers.arxiv_2512_18848.semiIterativePoly`,
    `Papers.arxiv_2512_18848.semiIterativePoly_eval_one`,
    `Papers.arxiv_2512_18848.sub_semiIterativeVec_eq_aeval_mulVec`,
    `Papers.arxiv_2512_18848.l2Norm_sub_semiIterativeVec_le`.
  - Section 2.1 (, , lines 115–132) & Section 4.1 (line 360):
    `Papers.arxiv_2512_18848.one_le_chebyshev_T_eval_one_div`,
    `Papers.arxiv_2512_18848.chebyshev_T_eval_one_div_pos`,
    `Papers.arxiv_2512_18848.classicalChebyshevSemiPoly`,
    `Papers.arxiv_2512_18848.classicalChebyshevSemiPoly_eval_one`,
    `Papers.arxiv_2512_18848.classicalChebyshevSemiPoly_add_two`,
    `Papers.arxiv_2512_18848.classicalChebyshevIter`,
    `Papers.arxiv_2512_18848.sub_classicalChebyshevIter_eq_aeval_mulVec`,
    `Papers.arxiv_2512_18848.classicalChebyshevFactor_eq_exp_neg`.
  - Section 2.2 (lines 179–181), Section 3 (lines 212, 341), & Section 4.2 (lines 389–408):
    `Papers.arxiv_2512_18848.dominantEigenvalues`,
    `Papers.arxiv_2512_18848.ne_zero_of_mem_dominantEigenvalues_of_two_le_ncard`,
    `Papers.arxiv_2512_18848.spectrum_pow_matrix`,
    `Papers.arxiv_2512_18848.IsConjugateEigenPartner`,
    `Papers.arxiv_2512_18848.isConjugateEigenPartner_conjTranspose_of_isStarNormal`,
    `Papers.arxiv_2512_18848.extendedUnitary`,
    `Papers.arxiv_2512_18848.sparseNormalMatrix`,
    `Papers.arxiv_2512_18848.isStarNormal_sparseNormalMatrix`,
    `Papers.arxiv_2512_18848.spectrum_sparseNormalMatrix`,
    `Papers.arxiv_2512_18848.card_support_sparseNormalMatrix_le`.

## Formalization Notes

- Formalization notes on `arXiv:2512.18848v1`:
  - In Section 2.2 (lines 179–180) and Section 3 (line 197), the algebraic partner
    $\widetilde{M} = P \overline{D}_0 P^{-1}$ for $D_0 = P^{-1} M P$ keeps the columns of $P$ as
    eigenvectors while conjugating the eigenvalues, so
    $\sigma(\widetilde{M}) = \overline{\sigma(M)}$
    (`Papers.arxiv_2512_18848.IsConjugateEigenPartner.spectrum_eq`);
    this coincides with $\sigma(M)$ when $\sigma(M)$ is closed under complex conjugation.
  - In Section 4.2 (line 394), for $M = U^* D U$ with unitary $U$ and diagonal $D$, the conjugate
    transpose is $M^* = U^* \overline{D} U$
    (`Papers.arxiv_2512_18848.conjTranspose_sparseNormalMatrix`) rather than $U D U^*$.
-/

public section

namespace Papers.arxiv_2512_18848

open Filter Polynomial Matrix
open scoped NNReal ENNReal Topology

/-! ### Semi-iterative residual polynomials and classical Chebyshev polynomials -/

/-- The semi-iterative polynomial $p_m(\lambda) = \sum_{j=0}^m \nu_j(m) \lambda^j$ associated with
a triangular weight array `ν`. -/
noncomputable def semiIterativePoly (ν : ℕ → ℕ → ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (m + 1), C (ν m j) * X ^ j

/-- Definitional formula for `Papers.arxiv_2512_18848.semiIterativePoly`. -/
theorem semiIterativePoly_def (ν : ℕ → ℕ → ℂ) (m : ℕ) :
    semiIterativePoly ν m = ∑ j ∈ Finset.range (m + 1), C (ν m j) * X ^ j := by rfl

@[simp, grind =] theorem semiIterativePoly_eval (ν : ℕ → ℕ → ℂ) (m : ℕ) (z : ℂ) :
    (semiIterativePoly ν m).eval z = ∑ j ∈ Finset.range (m + 1), ν m j * z ^ j := by
  simp [semiIterativePoly_def, eval_finsetSum]

/-- Under the consistency condition $\sum_{j=0}^m \nu_j(m) = 1$, the semi-iterative polynomial
satisfies $p_m(1) = 1$. -/
theorem semiIterativePoly_eval_one {ν : ℕ → ℕ → ℂ} {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) : (semiIterativePoly ν m).eval 1 = 1 := by
  simpa using hν

/-- Algebra evaluation of `Papers.arxiv_2512_18848.semiIterativePoly` at any element `a` of a
`ℂ`-algebra. -/
@[simp, grind =] theorem aeval_semiIterativePoly {A : Type*} [Ring A] [Algebra ℂ A]
    (ν : ℕ → ℕ → ℂ) (m : ℕ) (a : A) :
    aeval a (semiIterativePoly ν m) = ∑ j ∈ Finset.range (m + 1), ν m j • a ^ j := by
  rw [semiIterativePoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_one_mul]

private lemma one_le_eval_T_real_nat {x : ℝ} (hx : 1 ≤ x) :
    ∀ m : ℕ, 1 ≤ (Chebyshev.T ℝ m).eval x ∧
      (Chebyshev.T ℝ m).eval x ≤ (Chebyshev.T ℝ (m + 1 : ℕ)).eval x
  | 0 => by simp [hx]
  | m + 1 => by
    obtain ⟨h1, hle⟩ := one_le_eval_T_real_nat hx m
    refine ⟨h1.trans hle, ?_⟩
    have hrec : (Chebyshev.T ℝ ((m : ℤ) + 2)).eval x =
        2 * x * (Chebyshev.T ℝ ((m : ℤ) + 1)).eval x - (Chebyshev.T ℝ m).eval x := by
      rw [Chebyshev.T_add_two]; simp
    have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_add_one m
    have hcast2 : ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    rw [hcast2, hrec, ← hcast1]; nlinarith

/-- For $0 < \rho < 1$ and every $m \in \mathbb{N}$, the Chebyshev polynomial of the first kind
satisfies $1 \le T_m(1/\rho)$. -/
theorem one_le_chebyshev_T_eval_one_div {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m : ℕ) :
    1 ≤ (Chebyshev.T ℝ m).eval (1 / ρ) :=
  (one_le_eval_T_real_nat ((one_le_div hρ₀).mpr hρ₁.le) m).1

/-- For $0 < \rho < 1$ and every $m \in \mathbb{N}$, the normalization denominator $T_m(1/\rho)$ is
strictly positive. -/
theorem chebyshev_T_eval_one_div_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m : ℕ) :
    0 < (Chebyshev.T ℝ m).eval (1 / ρ) :=
  zero_lt_one.trans_le (one_le_chebyshev_T_eval_one_div hρ₀ hρ₁ m)

/-- Classical Chebyshev semi-iterative polynomial $p_m(\lambda) = T_m(\lambda/\rho) / T_m(1/\rho)$
over $\mathbb{C}$. -/
noncomputable def classicalChebyshevSemiPoly (ρ : ℝ) (m : ℕ) : Polynomial ℂ :=
  C ((((Chebyshev.T ℝ m).eval (1 / ρ) : ℝ) : ℂ)⁻¹) *
    (Chebyshev.T ℂ m).comp (C ((ρ : ℂ)⁻¹) * X)

/-- Definitional formula for `Papers.arxiv_2512_18848.classicalChebyshevSemiPoly`. -/
theorem classicalChebyshevSemiPoly_def (ρ : ℝ) (m : ℕ) :
    classicalChebyshevSemiPoly ρ m =
      C ((((Chebyshev.T ℝ m).eval (1 / ρ) : ℝ) : ℂ)⁻¹) *
        (Chebyshev.T ℂ m).comp (C ((ρ : ℂ)⁻¹) * X) := by rfl

@[simp, grind =] theorem classicalChebyshevSemiPoly_zero (ρ : ℝ) :
    classicalChebyshevSemiPoly ρ 0 = 1 := by simp [classicalChebyshevSemiPoly_def]

/-- For $\rho \ne 0$, the first classical Chebyshev semi-iterative polynomial is $p_1(\lambda) =
\lambda$. -/
theorem classicalChebyshevSemiPoly_one {ρ : ℝ} (hρ : ρ ≠ 0) :
    classicalChebyshevSemiPoly ρ 1 = X := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  rw [classicalChebyshevSemiPoly_def]
  simp only [Nat.cast_one, Chebyshev.T_one, eval_X, one_div, Complex.ofReal_inv, inv_inv, X_comp,
    ← mul_assoc, ← C_mul, mul_inv_cancel₀ hρc, C_1, one_mul]

@[simp, grind =] theorem classicalChebyshevSemiPoly_eval (ρ : ℝ) (m : ℕ) (z : ℂ) :
    (classicalChebyshevSemiPoly ρ m).eval z =
      (Chebyshev.T ℂ m).eval (z / ρ) / (((Chebyshev.T ℝ m).eval (1 / ρ) : ℝ) : ℂ) := by
  rw [classicalChebyshevSemiPoly_def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    show (ρ : ℂ)⁻¹ * z = z / (ρ : ℂ) by ring]
  ring

/-- For $0 < \rho < 1$ and every $m \in \mathbb{N}$, the classical Chebyshev semi-iterative
polynomial satisfies the consistency condition $p_m(1) = 1$. -/
theorem classicalChebyshevSemiPoly_eval_one {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m : ℕ) :
    (classicalChebyshevSemiPoly ρ m).eval 1 = 1 := by
  have hpos : (((Chebyshev.T ℝ m).eval (1 / ρ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (chebyshev_T_eval_one_div_pos hρ₀ hρ₁ m).ne'
  rw [classicalChebyshevSemiPoly_eval, show (1 : ℂ) / (ρ : ℂ) = ((1 / ρ : ℝ) : ℂ) by simp,
    ← Chebyshev.complex_ofReal_eval_T, div_self hpos]

/-- Three-term recurrence for the classical Chebyshev semi-iterative polynomials:
$$p_{m+2}(\lambda) = \frac{2 T_{m+1}(1/\rho)}{\rho T_{m+2}(1/\rho)} \lambda p_{m+1}(\lambda) -
  \frac{T_m(1/\rho)}{T_{m+2}(1/\rho)} p_m(\lambda).$$ -/
theorem classicalChebyshevSemiPoly_add_two {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (m : ℕ) :
    classicalChebyshevSemiPoly ρ (m + 2) =
      C ((2 * (Chebyshev.T ℝ (m + 1 : ℕ)).eval (1 / ρ) /
          (ρ * (Chebyshev.T ℝ (m + 2 : ℕ)).eval (1 / ρ)) : ℝ) : ℂ) *
        X * classicalChebyshevSemiPoly ρ (m + 1) -
      C (((Chebyshev.T ℝ m).eval (1 / ρ) /
          (Chebyshev.T ℝ (m + 2 : ℕ)).eval (1 / ρ) : ℝ) : ℂ) *
        classicalChebyshevSemiPoly ρ m := by
  set q : Polynomial ℂ := C ((ρ : ℂ)⁻¹) * X
  have ht0 : (((Chebyshev.T ℝ m).eval (1 / ρ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (chebyshev_T_eval_one_div_pos hρ₀ hρ₁ m).ne'
  have ht1 : (((Chebyshev.T ℝ (m + 1 : ℕ)).eval (1 / ρ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (chebyshev_T_eval_one_div_pos hρ₀ hρ₁ (m + 1)).ne'
  have hcomp0 : (Chebyshev.T ℂ m).comp q =
      C (((Chebyshev.T ℝ m).eval (1 / ρ) : ℝ) : ℂ) * classicalChebyshevSemiPoly ρ m := by
    rw [classicalChebyshevSemiPoly_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ht0, C_1, one_mul]
  have hcomp1 : (Chebyshev.T ℂ (m + 1 : ℕ)).comp q =
      C (((Chebyshev.T ℝ (m + 1 : ℕ)).eval (1 / ρ) : ℝ) : ℂ) *
        classicalChebyshevSemiPoly ρ (m + 1) := by
    rw [classicalChebyshevSemiPoly_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ht1, C_1, one_mul]
  have hTrec : (Chebyshev.T ℂ (m + 2 : ℕ)).comp q =
      2 * q * (Chebyshev.T ℂ (m + 1 : ℕ)).comp q - (Chebyshev.T ℂ m).comp q := by
    have h2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    have h1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_add_one m
    rw [h2, Chebyshev.T_add_two, ← h1]; simp [sub_comp, mul_comp]
  rw [classicalChebyshevSemiPoly_def, hTrec, hcomp1, hcomp0]
  push_cast
  simp only [q, div_eq_mul_inv, mul_inv, map_mul, map_ofNat]
  ring

/-- Classical Chebyshev asymptotic convergence factor identity: when $0 < r < 1$, $0 < \alpha$, and
$1 / r = \cosh\alpha$, one has $(1 - \sqrt{1 - r^2}) / r = e^{-\alpha}$. -/
theorem classicalChebyshevFactor_eq_exp_neg {r α : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hα : 0 < α) (hcosh : 1 / r = Real.cosh α) :
    (1 - Real.sqrt (1 - r ^ 2)) / r = Real.exp (-α) := by
  have hne : r ≠ 0 := hr₀.ne'
  have hrad_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hexp_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hexp_pos : 0 < Real.exp (-α) := Real.exp_pos (-α)
  have hrhs_nn : 0 ≤ 1 - r * Real.exp (-α) := by nlinarith
  have hsum : r * (Real.exp α + Real.exp (-α)) = 2 := by
    rw [Real.cosh_eq] at hcosh; field_simp [hne] at hcosh; linarith
  have hexp_mul : Real.exp α * Real.exp (-α) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsqrt : Real.sqrt (1 - r ^ 2) = 1 - r * Real.exp (-α) := by
    rw [Real.sqrt_eq_iff_eq_sq hrad_nn hrhs_nn]
    calc
      1 - r ^ 2 = 1 - r ^ 2 * (Real.exp α * Real.exp (-α)) := by rw [hexp_mul, mul_one]
      _ = 1 - r * (Real.exp α + Real.exp (-α)) * (r * Real.exp (-α)) +
            (r * Real.exp (-α)) ^ 2 := by ring
      _ = (1 - r * Real.exp (-α)) ^ 2 := by rw [hsum]; ring
  rw [div_eq_iff hne, hsqrt]; ring

/-! ### Stationary linear iteration and power-stepped equivalence -/

section StationaryIterDef

variable {n : Type*} [Fintype n]

/-- Stationary linear iteration $\mathbf{x}^{(m)} = M \mathbf{x}^{(m-1)} + \mathbf{g}$ starting from
initial vector $\mathbf{x}^{(0)} = x_0$. -/
def stationaryIter (M : Matrix n n ℂ) (g x₀ : n → ℂ) : ℕ → n → ℂ
  | 0 => x₀
  | m + 1 => M *ᵥ stationaryIter M g x₀ m + g

@[simp, grind =] theorem stationaryIter_zero (M : Matrix n n ℂ) (g x₀ : n → ℂ) :
    stationaryIter M g x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem stationaryIter_succ (M : Matrix n n ℂ) (g x₀ : n → ℂ) (m : ℕ) :
    stationaryIter M g x₀ (m + 1) = M *ᵥ stationaryIter M g x₀ m + g := by rfl

/-- First iterate of `Papers.arxiv_2512_18848.stationaryIter`:
$\mathbf{x}^{(1)} = M x_0 + g$. -/
theorem stationaryIter_one (M : Matrix n n ℂ) (g x₀ : n → ℂ) :
    stationaryIter M g x₀ 1 = M *ᵥ x₀ + g := by rfl

/-- Necessary and sufficient condition for global convergence of the stationary error vectors: for
any fixed point $x = M x + g$, the error $x - \mathbf{x}^{(m)}$ converges to $0$ for every initial
vector $x_0$ if and only if $\rho(M) < 1$. -/
theorem forall_tendsto_stationaryIter_iff_spectralRadius_lt_one {M : Matrix n n ℂ}
    {g x : n → ℂ} (hx : x = M *ᵥ x + g) :
    (∀ x₀ : n → ℂ, Tendsto (fun m ↦ x - stationaryIter M g x₀ m) atTop (nhds 0)) ↔
      spectralRadius ℂ M < 1 := by
  classical
  have herr : ∀ (x₀ : n → ℂ) (m : ℕ),
      x - stationaryIter M g x₀ m = (M ^ m) *ᵥ (x - x₀) := by
    intro x₀ m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [stationaryIter_succ, pow_succ', ← mulVec_mulVec, ← ih]
      conv_lhs => rw [hx]
      rw [add_sub_add_right_eq_sub, ← mulVec_sub]
  rw [← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
  refine ⟨fun h v ↦ ?_, fun h x₀ ↦ ?_⟩
  · simpa [herr (x - v), sub_sub_cancel] using h (x - v)
  · simp_rw [herr x₀]; exact h (x - x₀)

end StationaryIterDef

section StationaryConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact error recurrence for `Papers.arxiv_2512_18848.stationaryIter`: for any fixed point
$x = M x + g$, the $m$-th error vector satisfies $x - \mathbf{x}^{(m)} = M^m (x - x_0)$. -/
theorem stationaryIter_sub_eq_pow_mulVec {M : Matrix n n ℂ} {g x : n → ℂ}
    (hx : x = M *ᵥ x + g) (x₀ : n → ℂ) (m : ℕ) :
    x - stationaryIter M g x₀ m = (M ^ m) *ᵥ (x - x₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [stationaryIter_succ, pow_succ', ← mulVec_mulVec, ← ih]
    conv_lhs => rw [hx]
    rw [add_sub_add_right_eq_sub, ← mulVec_sub]

/-- If $\rho(M) < 1$, then $I - M$ is invertible in `Matrix n n ℂ`. -/
theorem isUnit_one_sub_of_spectralRadius_lt_one {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) : IsUnit (1 - M) := by
  rw [← map_one (algebraMap ℂ (Matrix n n ℂ)), ← spectrum.notMem_iff]
  intro hmem
  have hle : (‖(1 : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) 1 hmem
  simp only [nnNorm_one, ENNReal.coe_one] at hle
  exact not_lt_of_ge hle hρ

/-- The canonical solution vector $(I - M)^{-1} \mathbf{g}$ of $(I - M)\mathbf{x} = \mathbf{g}$. -/
noncomputable def stationarySol (M : Matrix n n ℂ) (g : n → ℂ) : n → ℂ := (1 - M)⁻¹ *ᵥ g

/-- Definitional formula for `Papers.arxiv_2512_18848.stationarySol`. -/
theorem stationarySol_def (M : Matrix n n ℂ) (g : n → ℂ) :
    stationarySol M g = (1 - M)⁻¹ *ᵥ g := by rfl

@[simp, grind =] theorem stationarySol_zero (M : Matrix n n ℂ) : stationarySol M 0 = 0 := by
  simp [stationarySol_def]

/-- When $\rho(M) < 1$, `stationarySol M g` solves $(I - M)\mathbf{x} = \mathbf{g}$. -/
theorem one_sub_mulVec_stationarySol {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) (g : n → ℂ) : (1 - M) *ᵥ stationarySol M g = g := by
  have hdet : IsUnit (1 - M).det :=
    (1 - M).isUnit_iff_isUnit_det.mp (isUnit_one_sub_of_spectralRadius_lt_one hρ)
  rw [stationarySol_def, mulVec_mulVec, mul_nonsing_inv (1 - M) hdet, one_mulVec]

/-- Unique solution characterization: when $\rho(M) < 1$, $(I - M)\mathbf{x} = \mathbf{g}$ holds if
and only if $\mathbf{x} = (I - M)^{-1}\mathbf{g}$. -/
theorem one_sub_mulVec_eq_iff_eq_stationarySol {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) (g x : n → ℂ) : (1 - M) *ᵥ x = g ↔ x = stationarySol M g := by
  have hdet : IsUnit (1 - M).det :=
    (1 - M).isUnit_iff_isUnit_det.mp (isUnit_one_sub_of_spectralRadius_lt_one hρ)
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ one_sub_mulVec_stationarySol hρ g⟩
  rw [stationarySol_def, ← hx, mulVec_mulVec, nonsing_inv_mul (1 - M) hdet, one_mulVec]

/-- Fixed-point relation: when $\rho(M) < 1$, `stationarySol M g` satisfies
$\mathbf{x} = M \mathbf{x} + \mathbf{g}$. -/
theorem stationarySol_eq_mulVec_add {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) (g : n → ℂ) :
    stationarySol M g = M *ᵥ stationarySol M g + g := by
  have h := one_sub_mulVec_stationarySol hρ g
  rwa [sub_mulVec, one_mulVec, sub_eq_iff_eq_add'] at h

/-- Fixed-point uniqueness: when $\rho(M) < 1$, $\mathbf{x} = M \mathbf{x} + \mathbf{g}$ holds if
and only if $\mathbf{x} = (I - M)^{-1}\mathbf{g}$. -/
theorem eq_mulVec_add_iff_eq_stationarySol {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) (g x : n → ℂ) : x = M *ᵥ x + g ↔ x = stationarySol M g := by
  have hsub : x - M *ᵥ x = (1 - M) *ᵥ x := by rw [sub_mulVec, one_mulVec]
  rw [← sub_eq_iff_eq_add', hsub, one_sub_mulVec_eq_iff_eq_stationarySol hρ]

/-- When $\rho(M) < 1$, for every right-hand side $g$ and initial vector $x_0$, the stationary
iteration `stationaryIter M g x₀` converges to `stationarySol M g`. -/
theorem tendsto_stationaryIter_stationarySol {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) (g x₀ : n → ℂ) :
    Tendsto (stationaryIter M g x₀) atTop (nhds (stationarySol M g)) := by
  have herr :=
    (forall_tendsto_stationaryIter_iff_spectralRadius_lt_one
      (stationarySol_eq_mulVec_add hρ g)).mpr hρ x₀
  simpa only [sub_zero, sub_sub_cancel] using
    (tendsto_const_nhds (x := stationarySol M g)).sub herr

/-- Right-hand side $\mathbf{h} = (I + M + \dots + M^{k-1})\mathbf{g}$ of the $k$-step stationary
iteration $\mathbf{x}^{(m)} = M^k \mathbf{x}^{(m-1)} + \mathbf{h}$. -/
def powerIterRhs (M : Matrix n n ℂ) (g : n → ℂ) (k : ℕ) : n → ℂ :=
  (∑ j ∈ Finset.range k, M ^ j) *ᵥ g

/-- Definitional formula for `Papers.arxiv_2512_18848.powerIterRhs`. -/
theorem powerIterRhs_def (M : Matrix n n ℂ) (g : n → ℂ) (k : ℕ) :
    powerIterRhs M g k = (∑ j ∈ Finset.range k, M ^ j) *ᵥ g := by rfl

@[simp, grind =] theorem powerIterRhs_zero (M : Matrix n n ℂ) (g : n → ℂ) :
    powerIterRhs M g 0 = 0 := by simp [powerIterRhs_def]

@[simp, grind =] theorem powerIterRhs_one (M : Matrix n n ℂ) (g : n → ℂ) :
    powerIterRhs M g 1 = g := by simp [powerIterRhs_def]

/-- If $\rho(M) < 1$ and $0 < k$, then $\rho(M^k) < 1$. -/
theorem spectralRadius_pow_lt_one {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) {k : ℕ} (hk : 0 < k) : spectralRadius ℂ (M ^ k) < 1 := by
  rw [← tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one] at hρ ⊢
  have hmono : StrictMono (fun m : ℕ ↦ k * m) := fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab hk
  simpa only [Function.comp_def, pow_mul] using hρ.comp hmono.tendsto_atTop

/-- If $\rho(M) < 1$ and $0 < k$, then the geometric-sum matrix $\sum_{j=0}^{k-1} M^j$ is
invertible. -/
theorem isUnit_geom_sum_of_spectralRadius_lt_one {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) {k : ℕ} (hk : 0 < k) :
    IsUnit (∑ j ∈ Finset.range k, M ^ j) := by
  have hunit_pow : IsUnit (1 - M ^ k) :=
    isUnit_one_sub_of_spectralRadius_lt_one (spectralRadius_pow_lt_one hρ hk)
  have hcomm : Commute (1 - M) (∑ j ∈ Finset.range k, M ^ j) :=
    (mul_neg_geom_sum M k).trans (geom_sum_mul_neg M k).symm
  rw [← mul_neg_geom_sum M k] at hunit_pow
  exact (hcomm.isUnit_mul_iff.mp hunit_pow).2

/-- When $\rho(M) < 1$ and $0 < k$, the $k$-step iteration system $(I - M^k)\mathbf{x} =
(I + M + \dots + M^{k-1})\mathbf{g}$ has the exact same canonical solution as $(I - M)\mathbf{x} =
\mathbf{g}$. -/
theorem stationarySol_pow_powerIterRhs {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) {k : ℕ} (hk : 0 < k) (g : n → ℂ) :
    stationarySol (M ^ k) (powerIterRhs M g k) = stationarySol M g := by
  symm
  rw [← one_sub_mulVec_eq_iff_eq_stationarySol (spectralRadius_pow_lt_one hρ hk),
    ← geom_sum_mul_neg M k, ← mulVec_mulVec, one_sub_mulVec_stationarySol hρ g, powerIterRhs_def]

/-- Exact subsequence identity: $m$ steps of the $k$-step iteration starting at $x_0$ equal step
$k m$ of the basic stationary iteration starting at $x_0$. -/
theorem stationaryIter_mul_eq_stationaryIter_pow (M : Matrix n n ℂ) (g x₀ : n → ℂ) (k m : ℕ) :
    stationaryIter M g x₀ (k * m) = stationaryIter (M ^ k) (powerIterRhs M g k) x₀ m := by
  have hstep : ∀ r : ℕ, stationaryIter M g x₀ (r + k) =
      (M ^ k) *ᵥ stationaryIter M g x₀ r + powerIterRhs M g k := by
    intro r
    induction k with
    | zero => simp [powerIterRhs_def]
    | succ l ihl =>
      have hrhs : M *ᵥ powerIterRhs M g l + g = powerIterRhs M g (l + 1) := by
        rw [powerIterRhs_def, powerIterRhs_def, Finset.sum_range_succ', add_mulVec, pow_zero,
          one_mulVec, mulVec_mulVec, Finset.mul_sum]
        simp_rw [pow_succ']
      rw [← add_assoc, stationaryIter_succ, ihl, mulVec_add, mulVec_mulVec, ← pow_succ',
        add_assoc, hrhs]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, hstep (k * m), ih, stationaryIter_succ]

/-- Equivalence of basic and power-stepped stationary iterations: when $\rho(M) < 1$ and $0 < k$,
both `stationaryIter M g x₀` and `stationaryIter (M ^ k) (powerIterRhs M g k) y₀` converge as
$m \to \infty$ to the same unique solution `stationarySol M g` of $(I - M)\mathbf{x} =
\mathbf{g}$. -/
theorem tendsto_stationaryIter_and_powerIter_same_limit {M : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) {k : ℕ} (hk : 0 < k) (g x₀ y₀ : n → ℂ) :
    Tendsto (stationaryIter M g x₀) atTop (nhds (stationarySol M g)) ∧
      Tendsto (stationaryIter (M ^ k) (powerIterRhs M g k) y₀) atTop
        (nhds (stationarySol M g)) :=
  ⟨tendsto_stationaryIter_stationarySol hρ g x₀,
    stationarySol_pow_powerIterRhs hρ hk g ▸
      tendsto_stationaryIter_stationarySol (spectralRadius_pow_lt_one hρ hk)
        (powerIterRhs M g k) y₀⟩

end StationaryConvergence

/-! ### General semi-iterative methods and classical Chebyshev acceleration -/

section SemiIterativeDef

variable {n : Type*}

/-- General semi-iterative sequence $\mathbf{y}^{(m)} = \sum_{j=0}^m \nu_j(m)\mathbf{x}^{(j)}$
formed from an underlying vector sequence `xSeq` and coefficient array `ν`. -/
def semiIterativeVec (xSeq : ℕ → n → ℂ) (ν : ℕ → ℕ → ℂ) (m : ℕ) : n → ℂ :=
  ∑ j ∈ Finset.range (m + 1), ν m j • xSeq j

/-- Definitional formula for `Papers.arxiv_2512_18848.semiIterativeVec`. -/
theorem semiIterativeVec_def (xSeq : ℕ → n → ℂ) (ν : ℕ → ℕ → ℂ) (m : ℕ) :
    semiIterativeVec xSeq ν m = ∑ j ∈ Finset.range (m + 1), ν m j • xSeq j := by rfl

@[simp, grind =] theorem semiIterativeVec_apply (xSeq : ℕ → n → ℂ) (ν : ℕ → ℕ → ℂ)
    (m : ℕ) (i : n) : semiIterativeVec xSeq ν m i = ∑ j ∈ Finset.range (m + 1), ν m j * xSeq j i :=
  by simp [semiIterativeVec_def]

@[simp, grind =] theorem semiIterativeVec_zero (xSeq : ℕ → n → ℂ) (ν : ℕ → ℕ → ℂ) :
    semiIterativeVec xSeq ν 0 = ν 0 0 • xSeq 0 := by simp [semiIterativeVec_def]

/-- Under $\sum_{j=0}^m \nu_j(m) = 1$, the semi-iterative error decomposes as
$\mathbf{x} - \mathbf{y}^{(m)} = \sum_{j=0}^m \nu_j(m)(\mathbf{x} - \mathbf{x}^{(j)})$. -/
theorem sub_semiIterativeVec_eq_sum {xSeq : ℕ → n → ℂ} {ν : ℕ → ℕ → ℂ} {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) (x : n → ℂ) :
    x - semiIterativeVec xSeq ν m = ∑ j ∈ Finset.range (m + 1), ν m j • (x - xSeq j) := by
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hν, one_smul, semiIterativeVec_def]

end SemiIterativeDef

section SemiIterativeMatrix

open scoped Matrix.Norms.L2Operator

private lemma sum_mulVec_finset {n ι : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix n n ℂ) (v : n → ℂ) :
    (∑ j ∈ s, f j) *ᵥ v = ∑ j ∈ s, f j *ᵥ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact semi-iterative error identity: if $\sum_{j=0}^m \nu_j(m) = 1$ and $x = M x + g$, then
$x - \mathbf{y}^{(m)} = p_m(M)(x - x_0)$. -/
theorem sub_semiIterativeVec_eq_aeval_mulVec {M : Matrix n n ℂ} {g x : n → ℂ}
    (hx : x = M *ᵥ x + g) (x₀ : n → ℂ) {ν : ℕ → ℕ → ℂ} {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) :
    x - semiIterativeVec (stationaryIter M g x₀) ν m =
      (aeval M (semiIterativePoly ν m)) *ᵥ (x - x₀) := by
  rw [sub_semiIterativeVec_eq_sum hν x, aeval_semiIterativePoly, sum_mulVec_finset]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stationaryIter_sub_eq_pow_mulVec hx x₀ j, smul_mulVec]

/-- Euclidean operator-norm bound on the semi-iterative error vector:
$\|\boldsymbol{\eta}^{(m)}\|_2 \le \|p_m(M)\|_2 \|\boldsymbol{\epsilon}^{(0)}\|_2$. -/
theorem l2Norm_sub_semiIterativeVec_le {M : Matrix n n ℂ} {g x : n → ℂ}
    (hx : x = M *ᵥ x + g) (x₀ : n → ℂ) {ν : ℕ → ℕ → ℂ} {m : ℕ}
    (hν : ∑ j ∈ Finset.range (m + 1), ν m j = 1) :
    ‖(EuclideanSpace.equiv n ℂ).symm (x - semiIterativeVec (stationaryIter M g x₀) ν m)‖ ≤
      ‖aeval M (semiIterativePoly ν m)‖ * ‖(EuclideanSpace.equiv n ℂ).symm (x - x₀)‖ := by
  rw [sub_semiIterativeVec_eq_aeval_mulVec hx x₀ hν]
  exact (aeval M (semiIterativePoly ν m)).l2_opNorm_mulVec
    ((EuclideanSpace.equiv n ℂ).symm (x - x₀))

end SemiIterativeMatrix

section ClassicalChebyshevIterDef

variable {n : Type*} [Fintype n]

/-- Classical three-term Chebyshev semi-iterative vector sequence:
$\mathbf{y}^{(0)} = x_0$, $\mathbf{y}^{(1)} = M x_0 + g$, and
$$\mathbf{y}^{(m+2)} = \frac{2 T_{m+1}(1/\rho)}{\rho T_{m+2}(1/\rho)} (M \mathbf{y}^{(m+1)} + g) -
  \frac{T_m(1/\rho)}{T_{m+2}(1/\rho)} \mathbf{y}^{(m)}.$$ -/
noncomputable def classicalChebyshevIter (M : Matrix n n ℂ) (g : n → ℂ) (ρ : ℝ)
    (x₀ : n → ℂ) : ℕ → n → ℂ
  | 0 => x₀
  | 1 => M *ᵥ x₀ + g
  | m + 2 =>
    ((2 * (Chebyshev.T ℝ (m + 1 : ℕ)).eval (1 / ρ) /
        (ρ * (Chebyshev.T ℝ (m + 2 : ℕ)).eval (1 / ρ)) : ℝ) : ℂ) •
      (M *ᵥ classicalChebyshevIter M g ρ x₀ (m + 1) + g) -
    (((Chebyshev.T ℝ m).eval (1 / ρ) /
        (Chebyshev.T ℝ (m + 2 : ℕ)).eval (1 / ρ) : ℝ) : ℂ) •
      classicalChebyshevIter M g ρ x₀ m

@[simp, grind =] theorem classicalChebyshevIter_zero (M : Matrix n n ℂ) (g : n → ℂ) (ρ : ℝ)
    (x₀ : n → ℂ) : classicalChebyshevIter M g ρ x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem classicalChebyshevIter_one (M : Matrix n n ℂ) (g : n → ℂ) (ρ : ℝ)
    (x₀ : n → ℂ) : classicalChebyshevIter M g ρ x₀ 1 = M *ᵥ x₀ + g := by rfl

@[simp, grind =] theorem classicalChebyshevIter_add_two (M : Matrix n n ℂ) (g : n → ℂ) (ρ : ℝ)
    (x₀ : n → ℂ) (m : ℕ) :
    classicalChebyshevIter M g ρ x₀ (m + 2) =
      ((2 * (Chebyshev.T ℝ (m + 1 : ℕ)).eval (1 / ρ) /
          (ρ * (Chebyshev.T ℝ (m + 2 : ℕ)).eval (1 / ρ)) : ℝ) : ℂ) •
        (M *ᵥ classicalChebyshevIter M g ρ x₀ (m + 1) + g) -
      (((Chebyshev.T ℝ m).eval (1 / ρ) /
          (Chebyshev.T ℝ (m + 2 : ℕ)).eval (1 / ρ) : ℝ) : ℂ) •
        classicalChebyshevIter M g ρ x₀ m := by rfl

end ClassicalChebyshevIterDef

section ClassicalChebyshevError

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact polynomial error representation for classical Chebyshev acceleration: when $0 < \rho < 1$
and $x = M x + g$, every iterate $m \in \mathbb{N}$ satisfies
$x - \mathbf{y}^{(m)} = p_m(M)(x - x_0)$ where $p_m(\lambda) = T_m(\lambda/\rho)/T_m(1/\rho)$. -/
theorem sub_classicalChebyshevIter_eq_aeval_mulVec {M : Matrix n n ℂ} {g x : n → ℂ}
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hx : x = M *ᵥ x + g) (x₀ : n → ℂ) (m : ℕ) :
    x - classicalChebyshevIter M g ρ x₀ m =
      (aeval M (classicalChebyshevSemiPoly ρ m)) *ᵥ (x - x₀) := by
  suffices ∀ k : ℕ,
      (x - classicalChebyshevIter M g ρ x₀ k =
        (aeval M (classicalChebyshevSemiPoly ρ k)) *ᵥ (x - x₀)) ∧
      (x - classicalChebyshevIter M g ρ x₀ (k + 1) =
        (aeval M (classicalChebyshevSemiPoly ρ (k + 1))) *ᵥ (x - x₀)) from (this m).1
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [classicalChebyshevIter_one, classicalChebyshevSemiPoly_one hρ₀.ne', aeval_X]
    conv_lhs => rw [hx]
    rw [add_sub_add_right_eq_sub, ← mulVec_sub]
  | succ k ih =>
    obtain ⟨ih₀, ih₁⟩ := ih
    refine ⟨ih₁, ?_⟩
    set α : ℂ := ((2 * (Chebyshev.T ℝ (k + 1 : ℕ)).eval (1 / ρ) /
        (ρ * (Chebyshev.T ℝ (k + 2 : ℕ)).eval (1 / ρ)) : ℝ) : ℂ)
    set β : ℂ := (((Chebyshev.T ℝ k).eval (1 / ρ) /
        (Chebyshev.T ℝ (k + 2 : ℕ)).eval (1 / ρ) : ℝ) : ℂ)
    have hαβ : α - β = 1 := by
      have heval := congrArg (Polynomial.eval 1) (classicalChebyshevSemiPoly_add_two hρ₀ hρ₁ k)
      simpa [classicalChebyshevSemiPoly_eval_one hρ₀ hρ₁, α, β] using heval.symm
    have herr1 : x - (M *ᵥ classicalChebyshevIter M g ρ x₀ (k + 1) + g) =
        M *ᵥ (x - classicalChebyshevIter M g ρ x₀ (k + 1)) := by
      conv_lhs => rw [hx]; rw [add_sub_add_right_eq_sub, ← mulVec_sub]
    have hsplit : x - classicalChebyshevIter M g ρ x₀ (k + 2) =
        α • (x - (M *ᵥ classicalChebyshevIter M g ρ x₀ (k + 1) + g)) -
          β • (x - classicalChebyshevIter M g ρ x₀ k) := by
      rw [classicalChebyshevIter_add_two]
      change x - (α • (M *ᵥ classicalChebyshevIter M g ρ x₀ (k + 1) + g) -
        β • classicalChebyshevIter M g ρ x₀ k) = _
      conv_lhs => rw [show x = (α - β) • x by rw [hαβ, one_smul]]
      rw [sub_smul, smul_sub, smul_sub]; abel
    rw [hsplit, herr1, ih₁, ih₀, classicalChebyshevSemiPoly_add_two hρ₀ hρ₁ k]
    change α • (M *ᵥ ((aeval M (classicalChebyshevSemiPoly ρ (k + 1))) *ᵥ (x - x₀))) -
        β • ((aeval M (classicalChebyshevSemiPoly ρ k)) *ᵥ (x - x₀)) =
      (aeval M (C α * X * classicalChebyshevSemiPoly ρ (k + 1) -
        C β * classicalChebyshevSemiPoly ρ k)) *ᵥ (x - x₀)
    rw [map_sub, map_mul, map_mul, aeval_C, aeval_X, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_one_mul, smul_one_mul, smul_mul_assoc, sub_mulVec, smul_mulVec, smul_mulVec,
      mulVec_mulVec]

end ClassicalChebyshevError

/-! ### Dominant eigenvalues and power-spectrum mapping -/

section DominantEigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The set of dominant eigenvalues of $M$: eigenvalues attaining the maximal modulus across
`spectrum ℂ M`. -/
def dominantEigenvalues (M : Matrix n n ℂ) : Set ℂ :=
  {μ ∈ spectrum ℂ M | ∀ ν ∈ spectrum ℂ M, ‖ν‖ ≤ ‖μ‖}

/-- Definitional formula for `Papers.arxiv_2512_18848.dominantEigenvalues`. -/
theorem dominantEigenvalues_def (M : Matrix n n ℂ) :
    dominantEigenvalues M = {μ ∈ spectrum ℂ M | ∀ ν ∈ spectrum ℂ M, ‖ν‖ ≤ ‖μ‖} := by rfl

@[simp, grind =] theorem mem_dominantEigenvalues_iff {M : Matrix n n ℂ} {μ : ℂ} :
    μ ∈ dominantEigenvalues M ↔ μ ∈ spectrum ℂ M ∧ ∀ ν ∈ spectrum ℂ M, ‖ν‖ ≤ ‖μ‖ := by rfl

/-- Characterization of dominant eigenvalues in terms of `spectralRadius ℂ M`: an eigenvalue $\mu$
is dominant if and only if $\|\mu\|_+ = \rho(M)$. -/
theorem mem_dominantEigenvalues_iff_spectralRadius {M : Matrix n n ℂ} {μ : ℂ} :
    μ ∈ dominantEigenvalues M ↔ μ ∈ spectrum ℂ M ∧ (‖μ‖₊ : ℝ≥0∞) = spectralRadius ℂ M := by
  rw [mem_dominantEigenvalues_iff, spectralRadius_eq_of_unital]
  refine ⟨fun ⟨hμ, hmax⟩ ↦ ⟨hμ, le_antisymm ?_ ?_⟩, fun ⟨hμ, heq⟩ ↦ ⟨hμ, fun ν hν ↦ ?_⟩⟩
  · exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  · refine iSup₂_le fun ν hν ↦ ?_; exact_mod_cast hmax ν hν
  · have hle : (‖ν‖₊ : ℝ≥0∞) ≤ (‖μ‖₊ : ℝ≥0∞) := by
      rw [heq]; exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) ν hν
    exact_mod_cast hle

/-- The set `dominantEigenvalues M` is finite. -/
theorem finite_dominantEigenvalues (M : Matrix n n ℂ) : (dominantEigenvalues M).Finite :=
  M.finite_spectrum.subset fun _ h ↦ h.1

/-- On a nonempty index type `n`, every complex matrix `M` has at least one dominant eigenvalue. -/
theorem dominantEigenvalues_nonempty [Nonempty n] (M : Matrix n n ℂ) :
    (dominantEigenvalues M).Nonempty := by
  have hspec_ne : (spectrum ℂ M).Nonempty :=
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ M
  have hfin_ne : M.finite_spectrum.toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty M.finite_spectrum).mpr hspec_ne
  obtain ⟨μ, hμ_mem, hμ_max⟩ := M.finite_spectrum.toFinset.exists_max_image (‖·‖) hfin_ne
  exact ⟨μ, (Set.Finite.mem_toFinset M.finite_spectrum).mp hμ_mem,
    fun ν hν ↦ hμ_max ν ((Set.Finite.mem_toFinset M.finite_spectrum).mpr hν)⟩

/-- If $M$ has at least two distinct dominant eigenvalues, then every dominant eigenvalue is nonzero
and `0 < spectralRadius ℂ M`. -/
theorem ne_zero_of_mem_dominantEigenvalues_of_two_le_ncard {M : Matrix n n ℂ} {μ : ℂ}
    (hcard : 2 ≤ (dominantEigenvalues M).ncard) (hμ : μ ∈ dominantEigenvalues M) :
    μ ≠ 0 ∧ 0 < spectralRadius ℂ M := by
  have hne : μ ≠ 0 := by
    rintro rfl
    have hsub : dominantEigenvalues M ⊆ ({0} : Set ℂ) := fun ν hν ↦ by
      have hle := hμ.2 ν hν.1; rw [norm_zero] at hle
      exact Set.mem_singleton_iff.mpr (norm_le_zero_iff.mp hle)
    have hle1 : (dominantEigenvalues M).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsub (Set.finite_singleton (0 : ℂ))
    omega
  refine ⟨hne, ?_⟩
  rw [← (mem_dominantEigenvalues_iff_spectralRadius.mp hμ).2]
  exact ENNReal.coe_pos.mpr (nnNorm_pos.mpr hne)

/-- Spectral mapping theorem for matrix powers on a nonempty finite index type:
$\sigma(M^k) = \{\mu^k : \mu \in \sigma(M)\}$. -/
theorem spectrum_pow_matrix [Nonempty n] (M : Matrix n n ℂ) (k : ℕ) :
    spectrum ℂ (M ^ k) = (· ^ k) '' spectrum ℂ M :=
  spectrum.map_pow_of_nonempty (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ M) k

/-- For $0 < k$ on a nonempty index type, the dominant eigenvalues of $M^k$ are the $k$-th powers
of the dominant eigenvalues of $M$. -/
theorem dominantEigenvalues_pow [Nonempty n] (M : Matrix n n ℂ) {k : ℕ} (hk : 0 < k) :
    dominantEigenvalues (M ^ k) = (· ^ k) '' dominantEigenvalues M := by
  ext ξ
  simp only [mem_dominantEigenvalues_iff, spectrum_pow_matrix M k, Set.mem_image]
  constructor
  · rintro ⟨⟨μ, hμ, rfl⟩, hmax⟩
    refine ⟨μ, ⟨hμ, fun ν hν ↦ ?_⟩, rfl⟩
    have hpow : ‖ν‖ ^ k ≤ ‖μ‖ ^ k := by simpa [norm_pow] using hmax (ν ^ k) ⟨ν, hν, rfl⟩
    exact le_of_pow_le_pow_left₀ hk.ne' (norm_nonneg μ) hpow
  · rintro ⟨μ, ⟨hμ, hmax⟩, rfl⟩
    refine ⟨⟨μ, hμ, rfl⟩, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg ν) (hmax ν hν) k

/-- On a nonempty finite index type, $\rho(M^k) = \rho(M)^k$ for every $k \in \mathbb{N}$. -/
theorem spectralRadius_pow [Nonempty n] (M : Matrix n n ℂ) (k : ℕ) :
    spectralRadius ℂ (M ^ k) = spectralRadius ℂ M ^ k := by
  obtain ⟨μ, hμ⟩ := dominantEigenvalues_nonempty M
  obtain ⟨_, hρ⟩ := mem_dominantEigenvalues_iff_spectralRadius.mp hμ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [spectralRadius_eq_of_unital]
  · have hμk : μ ^ k ∈ dominantEigenvalues (M ^ k) := by
      rw [dominantEigenvalues_pow M hk]; exact ⟨μ, hμ, rfl⟩
    rw [← (mem_dominantEigenvalues_iff_spectralRadius.mp hμk).2, ← hρ, nnNorm_pow, ENNReal.coe_pow]

end DominantEigenvalues

/-! ### Conjugate-eigenvalue partner matrices -/

section ConjugateEigenPartner

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `IsConjugateEigenPartner M Mtilde` states that $M$ and $\widetilde{M}$ are simultaneously
diagonalized by the same invertible eigenvector matrix $P$ with complex-conjugate diagonal entries:
$P^{-1} M P = \mathrm{diag}(d)$ and $\widetilde{M} = P \mathrm{diag}(\overline{d}) P^{-1}$. -/
def IsConjugateEigenPartner (M Mtilde : Matrix n n ℂ) : Prop :=
  ∃ P : Matrix n n ℂ, IsUnit P ∧
    ∃ d : n → ℂ, P⁻¹ * M * P = Matrix.diagonal d ∧ Mtilde = P * Matrix.diagonal (star d) * P⁻¹

/-- Definitional formula for `Papers.arxiv_2512_18848.IsConjugateEigenPartner`. -/
theorem isConjugateEigenPartner_def (M Mtilde : Matrix n n ℂ) :
    IsConjugateEigenPartner M Mtilde ↔
      ∃ P : Matrix n n ℂ, IsUnit P ∧
        ∃ d : n → ℂ, P⁻¹ * M * P = Matrix.diagonal d ∧
          Mtilde = P * Matrix.diagonal (star d) * P⁻¹ := by rfl

@[simp, grind =] theorem isConjugateEigenPartner_iff {M Mtilde : Matrix n n ℂ} :
    IsConjugateEigenPartner M Mtilde ↔
      ∃ P : Matrix n n ℂ, IsUnit P ∧
        ∃ d : n → ℂ, P⁻¹ * M * P = Matrix.diagonal d ∧
          Mtilde = P * Matrix.diagonal (star d) * P⁻¹ := by rfl

/-- Explicit simultaneous similarity form $M = P \mathrm{diag}(d) P^{-1}$ and
$\widetilde{M} = P \mathrm{diag}(\overline{d}) P^{-1}$ extracted from
`IsConjugateEigenPartner`. -/
theorem IsConjugateEigenPartner.exists_eq_mul_diagonal_mul_inv {M Mtilde : Matrix n n ℂ}
    (h : IsConjugateEigenPartner M Mtilde) :
    ∃ P : Matrix n n ℂ, IsUnit P ∧
      ∃ d : n → ℂ, M = P * Matrix.diagonal d * P⁻¹ ∧
        Mtilde = P * Matrix.diagonal (star d) * P⁻¹ := by
  obtain ⟨P, hP, d, hM, hMtilde⟩ := h
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  refine ⟨P, hP, d, ?_, hMtilde⟩
  calc
    M = (P * P⁻¹) * M * (P * P⁻¹) := by
      rw [mul_nonsing_inv P hdet, Matrix.one_mul, Matrix.mul_one]
    _ = P * (P⁻¹ * M * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = P * Matrix.diagonal d * P⁻¹ := by rw [hM]

/-- Symmetry of `Papers.arxiv_2512_18848.IsConjugateEigenPartner`. -/
theorem IsConjugateEigenPartner.symm {M Mtilde : Matrix n n ℂ}
    (h : IsConjugateEigenPartner M Mtilde) : IsConjugateEigenPartner Mtilde M := by
  obtain ⟨P, hP, d, hM, hMtilde⟩ := h.exists_eq_mul_diagonal_mul_inv
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  refine ⟨P, hP, star d, ?_, ?_⟩
  · rw [hMtilde]
    calc
      P⁻¹ * (P * Matrix.diagonal (star d) * P⁻¹) * P =
          (P⁻¹ * P) * Matrix.diagonal (star d) * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (star d) := by
        rw [nonsing_inv_mul P hdet, Matrix.one_mul, Matrix.mul_one]
  · simpa [star_star] using hM

/-- A matrix `M` commutes with any conjugate-eigenvalue partner `Mtilde`. -/
theorem IsConjugateEigenPartner.commute {M Mtilde : Matrix n n ℂ}
    (h : IsConjugateEigenPartner M Mtilde) : Commute M Mtilde := by
  obtain ⟨P, hP, d, hM, hMtilde⟩ := h.exists_eq_mul_diagonal_mul_inv
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  rw [commute_iff_eq, hM, hMtilde]
  have hdiag : Matrix.diagonal d * Matrix.diagonal (star d) =
      Matrix.diagonal (star d) * Matrix.diagonal d := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; exact mul_comm _ _
  calc
    (P * Matrix.diagonal d * P⁻¹) * (P * Matrix.diagonal (star d) * P⁻¹) =
        P * (Matrix.diagonal d * (P⁻¹ * P) * Matrix.diagonal (star d)) * P⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = P * (Matrix.diagonal d * Matrix.diagonal (star d)) * P⁻¹ := by
      rw [nonsing_inv_mul P hdet, Matrix.mul_one]
    _ = P * (Matrix.diagonal (star d) * Matrix.diagonal d) * P⁻¹ := by rw [hdiag]
    _ = P * (Matrix.diagonal (star d) * (P⁻¹ * P) * Matrix.diagonal d) * P⁻¹ := by
      rw [nonsing_inv_mul P hdet, Matrix.mul_one]
    _ = (P * Matrix.diagonal (star d) * P⁻¹) * (P * Matrix.diagonal d * P⁻¹) := by
      simp only [Matrix.mul_assoc]

/-- Taking $k$-th powers preserves `Papers.arxiv_2512_18848.IsConjugateEigenPartner`. -/
theorem IsConjugateEigenPartner.pow {M Mtilde : Matrix n n ℂ}
    (h : IsConjugateEigenPartner M Mtilde) (k : ℕ) :
    IsConjugateEigenPartner (M ^ k) (Mtilde ^ k) := by
  obtain ⟨P, hP, d, hM, hMtilde⟩ := h
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hconj_pow : ∀ (A : Matrix n n ℂ) (m : ℕ), (P * A * P⁻¹) ^ m = P * A ^ m * P⁻¹ := by
    intro A m
    induction m with
    | zero => simp [mul_nonsing_inv P hdet]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        (P * A ^ m * P⁻¹) * (P * A * P⁻¹) = P * (A ^ m * (P⁻¹ * P) * A) * P⁻¹ := by
          simp only [Matrix.mul_assoc]
        _ = P * (A ^ m * A) * P⁻¹ := by rw [nonsing_inv_mul P hdet, Matrix.mul_one]
  have hconj_pow' : ∀ m : ℕ, P⁻¹ * M ^ m * P = (P⁻¹ * M * P) ^ m := by
    intro m
    induction m with
    | zero => simp [nonsing_inv_mul P hdet]
    | succ m ih =>
      calc
        P⁻¹ * M ^ (m + 1) * P = (P⁻¹ * M ^ m * (P * P⁻¹)) * M * P := by
          rw [pow_succ, mul_nonsing_inv P hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (P⁻¹ * M ^ m * P) * (P⁻¹ * M * P) := by simp only [Matrix.mul_assoc]
        _ = (P⁻¹ * M * P) ^ (m + 1) := by rw [ih, ← pow_succ]
  refine ⟨P, hP, d ^ k, ?_, ?_⟩
  · rw [hconj_pow' k, hM, diagonal_pow]
  · rw [hMtilde, hconj_pow, diagonal_pow, star_pow]

/-- The spectrum of a conjugate-eigenvalue partner `Mtilde` is the complex-conjugate image of the
spectrum of `M`. -/
theorem IsConjugateEigenPartner.spectrum_eq {M Mtilde : Matrix n n ℂ}
    (h : IsConjugateEigenPartner M Mtilde) : spectrum ℂ Mtilde = star '' spectrum ℂ M := by
  obtain ⟨P, hP, d, hM, hMtilde⟩ := h
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  let u : (Matrix n n ℂ)ˣ := ⟨P, P⁻¹, mul_nonsing_inv P hdet, nonsing_inv_mul P hdet⟩
  have hspecM : spectrum ℂ M = Set.range d := by
    have h1 : spectrum ℂ (((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * M *
        (u : Matrix n n ℂ)) = spectrum ℂ (Matrix.diagonal d) := by
      change spectrum ℂ (P⁻¹ * M * P) = _; rw [hM]
    simpa only [spectrum.units_conjugate', spectrum_diagonal] using h1
  have hspecMt : spectrum ℂ Mtilde = Set.range (star d) := by
    rw [hMtilde]
    change spectrum ℂ ((u : Matrix n n ℂ) * Matrix.diagonal (star d) *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) = _
    rw [spectrum.units_conjugate, spectrum_diagonal]
  rw [hspecM, hspecMt, ← Set.range_comp]; rfl

/-- Conjugate-eigenvalue partners have equal spectral radii. -/
theorem IsConjugateEigenPartner.spectralRadius_eq {M Mtilde : Matrix n n ℂ}
    (h : IsConjugateEigenPartner M Mtilde) : spectralRadius ℂ Mtilde = spectralRadius ℂ M := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, h.spectrum_eq]
  refine le_antisymm (iSup₂_le ?_) (iSup₂_le fun μ hμ ↦ ?_)
  · rintro _ ⟨μ, hμ, rfl⟩; rw [nnNorm_star]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  · rw [← nnNorm_star]
    exact le_iSup₂ (f := fun k (_ : k ∈ star '' spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞))
      (star μ) ⟨μ, hμ, rfl⟩

/-- For any normal complex matrix `M`, its conjugate transpose `Mᴴ` is a conjugate-eigenvalue
partner of `M`. -/
theorem isConjugateEigenPartner_conjTranspose_of_isStarNormal (M : Matrix n n ℂ)
    [IsStarNormal M] : IsConjugateEigenPartner M Mᴴ := by
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal M
  have hU_mul : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨star U, hU_mul⟩
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU_mul
  have hM_eq : M = U * Matrix.diagonal d * star U := by
    calc
      M = (U * star U) * M * (U * star U) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * M * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * star U := by rw [hd]
  refine ⟨U, hU_unit, d, ?_, ?_⟩
  · rwa [hU_inv]
  · rw [hU_inv, ← star_eq_conjTranspose, hM_eq, star_mul, star_mul, star_star,
      star_eq_conjTranspose (Matrix.diagonal d), diagonal_conjTranspose, Matrix.mul_assoc]

end ConjugateEigenPartner

/-! ### Sparse normal matrix generator -/

section SparseNormal

/-- Extended $(m + r) \times (m + r)$ unitary matrix $U = P \, \mathrm{diag}(U_0, I_r)$ built from
a small $m \times m$ unitary matrix `U₀` and a permutation `σ` of `Fin m ⊕ Fin r`. -/
def extendedUnitary {m r : ℕ} (U₀ : Matrix.unitaryGroup (Fin m) ℂ)
    (σ : Equiv.Perm (Fin m ⊕ Fin r)) : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ :=
  (σ.toPEquiv.toMatrix : Matrix _ _ ℂ) *
    Matrix.fromBlocks (U₀ : Matrix (Fin m) (Fin m) ℂ) 0 0 1

/-- Definitional formula for `Papers.arxiv_2512_18848.extendedUnitary`. -/
theorem extendedUnitary_def {m r : ℕ} (U₀ : Matrix.unitaryGroup (Fin m) ℂ)
    (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    extendedUnitary U₀ σ =
      (σ.toPEquiv.toMatrix : Matrix _ _ ℂ) *
        Matrix.fromBlocks (U₀ : Matrix (Fin m) (Fin m) ℂ) 0 0 1 := by rfl

/-- The matrix `Papers.arxiv_2512_18848.extendedUnitary U₀ σ` belongs to
`Matrix.unitaryGroup (Fin m ⊕ Fin r) ℂ`. -/
theorem extendedUnitary_mem_unitaryGroup {m r : ℕ} (U₀ : Matrix.unitaryGroup (Fin m) ℂ)
    (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    extendedUnitary U₀ σ ∈ Matrix.unitaryGroup (Fin m ⊕ Fin r) ℂ := by
  have hP : (σ.toPEquiv.toMatrix : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) ∈
      Matrix.unitaryGroup (Fin m ⊕ Fin r) ℂ := by
    rw [mem_unitaryGroup_iff]
    change σ.permMatrix ℂ * (σ.permMatrix ℂ)ᴴ = 1
    rw [conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  have hB : Matrix.fromBlocks (U₀ : Matrix (Fin m) (Fin m) ℂ) 0 0 (1 : Matrix (Fin r) (Fin r) ℂ) ∈
      Matrix.unitaryGroup (Fin m ⊕ Fin r) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
      conjTranspose_one, fromBlocks_multiply]
    have hU₀ : (U₀ : Matrix (Fin m) (Fin m) ℂ) * (U₀ : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 :=
      Unitary.mul_star_self_of_mem U₀.2
    simp [hU₀]
  exact Submonoid.mul_mem _ hP hB

/-- Sparse normal matrix $M = U^* D U$ generated from diagonal entries `d`, an $m \times m$ unitary
block `U₀`, and a permutation `σ` of `Fin m ⊕ Fin r`. -/
def sparseNormalMatrix {m r : ℕ} (d : Fin m ⊕ Fin r → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ :=
  star (extendedUnitary U₀ σ) * Matrix.diagonal d * extendedUnitary U₀ σ

/-- Definitional formula for `Papers.arxiv_2512_18848.sparseNormalMatrix`. -/
theorem sparseNormalMatrix_def {m r : ℕ} (d : Fin m ⊕ Fin r → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    sparseNormalMatrix d U₀ σ =
      star (extendedUnitary U₀ σ) * Matrix.diagonal d * extendedUnitary U₀ σ := by rfl

/-- Conjugate transposition of `Papers.arxiv_2512_18848.sparseNormalMatrix` conjugates the
diagonal spectrum vector: $(U^* D U)^* = U^* \overline{D} U$. -/
@[simp, grind =] theorem conjTranspose_sparseNormalMatrix {m r : ℕ} (d : Fin m ⊕ Fin r → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    (sparseNormalMatrix d U₀ σ)ᴴ = sparseNormalMatrix (star d) U₀ σ := by
  rw [sparseNormalMatrix_def, sparseNormalMatrix_def, ← star_eq_conjTranspose, star_mul, star_mul,
    star_star, star_eq_conjTranspose (Matrix.diagonal d), diagonal_conjTranspose, Matrix.mul_assoc]

/-- Every matrix constructed by `Papers.arxiv_2512_18848.sparseNormalMatrix` is normal
(`IsStarNormal`). -/
theorem isStarNormal_sparseNormalMatrix {m r : ℕ} (d : Fin m ⊕ Fin r → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    IsStarNormal (sparseNormalMatrix d U₀ σ) := by
  refine ⟨?_⟩
  rw [commute_iff_eq, star_eq_conjTranspose, conjTranspose_sparseNormalMatrix,
    sparseNormalMatrix_def, sparseNormalMatrix_def]
  set U := extendedUnitary U₀ σ
  have hU : U * star U = 1 := Unitary.mul_star_self_of_mem (extendedUnitary_mem_unitaryGroup U₀ σ)
  have hdiag : Matrix.diagonal (star d) * Matrix.diagonal d =
      Matrix.diagonal d * Matrix.diagonal (star d) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext i; exact mul_comm _ _
  calc
    (star U * Matrix.diagonal (star d) * U) * (star U * Matrix.diagonal d * U) =
        star U * (Matrix.diagonal (star d) * (U * star U) * Matrix.diagonal d) * U := by
      simp only [Matrix.mul_assoc]
    _ = star U * (Matrix.diagonal (star d) * Matrix.diagonal d) * U := by rw [hU, Matrix.mul_one]
    _ = star U * (Matrix.diagonal d * Matrix.diagonal (star d)) * U := by rw [hdiag]
    _ = star U * (Matrix.diagonal d * (U * star U) * Matrix.diagonal (star d)) * U := by
      rw [hU, Matrix.mul_one]
    _ = (star U * Matrix.diagonal d * U) * (star U * Matrix.diagonal (star d) * U) := by
      simp only [Matrix.mul_assoc]

/-- Typeclass instance registering `IsStarNormal` for
`Papers.arxiv_2512_18848.sparseNormalMatrix`. -/
scoped instance instIsStarNormalSparseNormalMatrix {m r : ℕ} (d : Fin m ⊕ Fin r → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    IsStarNormal (sparseNormalMatrix d U₀ σ) :=
  isStarNormal_sparseNormalMatrix d U₀ σ

/-- The spectrum of `sparseNormalMatrix d U₀ σ` equals `Set.range d`. -/
@[simp, grind =] theorem spectrum_sparseNormalMatrix {m r : ℕ} (d : Fin m ⊕ Fin r → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    spectrum ℂ (sparseNormalMatrix d U₀ σ) = Set.range d := by
  have hU := extendedUnitary_mem_unitaryGroup U₀ σ
  let u : (Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ)ˣ :=
    ⟨extendedUnitary U₀ σ, star (extendedUnitary U₀ σ),
      Unitary.mul_star_self_of_mem hU, Unitary.star_mul_self_of_mem hU⟩
  rw [sparseNormalMatrix_def]
  change spectrum ℂ (((u⁻¹ : (Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ)ˣ) :
      Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ) * Matrix.diagonal d *
    (u : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ)) = Set.range d
  rw [spectrum.units_conjugate', spectrum_diagonal]

private lemma star_permMatrix_mul_diagonal_mul_permMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℂ) (σ : Equiv.Perm I) :
    star (σ.toPEquiv.toMatrix : Matrix I I ℂ) * Matrix.diagonal d *
        (σ.toPEquiv.toMatrix : Matrix I I ℂ) =
      Matrix.diagonal (fun k ↦ d (σ.symm k)) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [star_eq_conjTranspose, conjTranspose_apply, diagonal_mul, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro b _ hb
    have hbi : σ b ≠ i := fun h ↦ hb (by rw [← h, Equiv.symm_apply_apply])
    simp [hbi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sparseNormalMatrix_eq_fromBlocks {m r : ℕ} (d : Fin m ⊕ Fin r → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    sparseNormalMatrix d U₀ σ =
      Matrix.fromBlocks
        (star (U₀ : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.diagonal (fun a ↦ d (σ.symm (Sum.inl a))) *
          (U₀ : Matrix (Fin m) (Fin m) ℂ))
        0 0
        (Matrix.diagonal (fun b ↦ d (σ.symm (Sum.inr b)))) := by
  rw [sparseNormalMatrix_def, extendedUnitary_def, star_mul]
  set P : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ := σ.toPEquiv.toMatrix
  set B : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℂ :=
    Matrix.fromBlocks (U₀ : Matrix (Fin m) (Fin m) ℂ) 0 0 1
  have hmid : (star B * star P) * Matrix.diagonal d * (P * B) =
      star B * (star P * Matrix.diagonal d * P) * B := by simp only [Matrix.mul_assoc]
  have hdiag_blocks : Matrix.diagonal (fun k ↦ d (σ.symm k)) =
      Matrix.fromBlocks (Matrix.diagonal (fun a ↦ d (σ.symm (Sum.inl a)))) 0 0
        (Matrix.diagonal (fun b ↦ d (σ.symm (Sum.inr b)))) := by
    ext x y
    rcases x with a | b <;> rcases y with a' | b'
    · by_cases h : a = a' <;> simp [h]
    · simp
    · simp
    · by_cases h : b = b' <;> simp [h]
  rw [hmid, star_permMatrix_mul_diagonal_mul_permMatrix d σ, hdiag_blocks]
  simp only [B, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_one, fromBlocks_multiply]
  simp

/-- Sparsity bound for `Papers.arxiv_2512_18848.sparseNormalMatrix`: the number of nonzero entries
of `sparseNormalMatrix d U₀ σ` is at most $m^2 + r$. -/
theorem card_support_sparseNormalMatrix_le {m r : ℕ} (d : Fin m ⊕ Fin r → ℂ)
    (U₀ : Matrix.unitaryGroup (Fin m) ℂ) (σ : Equiv.Perm (Fin m ⊕ Fin r)) :
    (Finset.univ.filter fun ij : (Fin m ⊕ Fin r) × (Fin m ⊕ Fin r) ↦
      sparseNormalMatrix d U₀ σ ij.1 ij.2 ≠ 0).card ≤ m ^ 2 + r := by
  let inlEmb : Fin m × Fin m ↪ (Fin m ⊕ Fin r) × (Fin m ⊕ Fin r) :=
    ⟨fun ab ↦ (Sum.inl ab.1, Sum.inl ab.2), fun ab₁ ab₂ h ↦ by
      injection h with h₁ h₂; exact Prod.ext (Sum.inl.inj h₁) (Sum.inl.inj h₂)⟩
  let inrDiagEmb : Fin r ↪ (Fin m ⊕ Fin r) × (Fin m ⊕ Fin r) :=
    ⟨fun b ↦ (Sum.inr b, Sum.inr b), fun b₁ b₂ h ↦ by
      injection h with h₁ _; exact Sum.inr.inj h₁⟩
  let S₁ : Finset ((Fin m ⊕ Fin r) × (Fin m ⊕ Fin r)) := Finset.univ.map inlEmb
  let S₂ : Finset ((Fin m ⊕ Fin r) × (Fin m ⊕ Fin r)) := Finset.univ.map inrDiagEmb
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ab, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨b, _, heq⟩ := Finset.mem_map.mp hx₂
    exact Sum.inl_ne_inr (congrArg Prod.fst heq).symm
  have hsub : (Finset.univ.filter fun ij : (Fin m ⊕ Fin r) × (Fin m ⊕ Fin r) ↦
      sparseNormalMatrix d U₀ σ ij.1 ij.2 ≠ 0) ⊆ S₁ ∪ S₂ := by
    intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      sparseNormalMatrix_eq_fromBlocks] at hxy
    rcases x with a | b <;> rcases y with a' | b'
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨(a, a'), Finset.mem_univ _, rfl⟩)
    · simp at hxy
    · simp at hxy
    · simp only [fromBlocks_apply₂₂] at hxy
      have hbb : b = b' := by by_contra hne; exact hxy (diagonal_apply_ne _ hne)
      subst hbb
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)
  calc
    (Finset.univ.filter fun ij : (Fin m ⊕ Fin r) × (Fin m ⊕ Fin r) ↦
        sparseNormalMatrix d U₀ σ ij.1 ij.2 ≠ 0).card ≤ (S₁ ∪ S₂).card :=
      Finset.card_le_card hsub
    _ = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    _ = m ^ 2 + r := by simp [S₁, S₂, sq]

end SparseNormal

end Papers.arxiv_2512_18848
