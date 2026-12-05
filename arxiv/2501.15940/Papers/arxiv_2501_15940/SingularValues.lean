module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.ProjectiveLine
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SingularValues

import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Singular Values and SVD Factorization on $\mathrm{M}(2, \mathbb{C})$

This module develops the singular-value theory of Section 2 of
`main.tex` (`arXiv:2501.15940`) directly on top of
`TauCeti.Analysis.Matrix.SingularValues` and `Papers.«arxiv-2501.15940».ProjectiveLine`:

1. **Singular values (`sigma1`, `sigma2`)**: defined by $\sigma_1(A) = \|A\|$ and
   $\sigma_2(A) = \lvert\det A\rvert / \|A\|$, proved equal to
   `A.toEuclideanLin.singularValues 0` and `A.toEuclideanLin.singularValues 1`, together with
   unitary invariance, conjugate-transpose invariance, SVD factorization (`\eqref{eq:svg_decomp}`),
   vector norm bounds (`\eqref{eq:SingularValues}`), multiplicative bounds, inverse identities
   (`\eqref{eq:sv_A_A-1}`), and entrywise maximum-norm equivalence (`maxNorm`).
2. **Trace/determinant formulas and global continuity**: proves
   $\mathrm{tr}(A^* A) = \sigma_1(A)^2 + \sigma_2(A)^2$, explicit quadratic formulas for
   $\sigma_1(A)^2$ and $\sigma_2(A)^2$, and global continuity of `sigma1` and `sigma2` on
   $\mathrm{M}(2, \mathbb{C})$.

## Main declarations

* `Papers.«arxiv-2501.15940».sigma1`, `Papers.«arxiv-2501.15940».sigma2`,
  `sigma1_eq_singularValues_zero`, `sigma2_eq_singularValues_one`, `exists_svd`.
* `sigma1_inv`, `sigma2_inv` (`\eqref{eq:sv_A_A-1}`), `sigma2_mul_norm_le`,
  `norm_toEuclideanLin_le_sigma1` (`\eqref{eq:SingularValues}`).
* `Papers.«arxiv-2501.15940».maxNorm`, `maxNorm_le_sigma1`, `sigma1_le_two_mul_maxNorm`.
* `trace_conjTranspose_mul_self`, `sigma1_sq_eq`, `sigma2_sq_eq`, `continuous_sigma1`,
  `continuous_sigma2`.

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`):
* `\eqref{eq:SingularValues}` & `\eqref{eq:svg_decomp}`: `sigma1`, `sigma2`, `exists_svd`,
  `sigma2_mul_norm_le`, `norm_toEuclideanLin_le_sigma1`.
* `\eqref{eq:sv_A_A-1}`: `sigma1_inv`, `sigma2_inv`.
* Example 1 norm equivalence (L260): `maxNorm`, `maxNorm_le_sigma1`, `sigma1_le_two_mul_maxNorm`.
* Section 2 trace/quadratic identities (L380–381): `trace_conjTranspose_mul_self`,
  `sigma1_sq_eq`, `sigma2_sq_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

/-! ### 1. Singular values `sigma1` and `sigma2` -/

section SingularValuesBasic

/-- Largest singular value $\sigma_1(A) = \|A\|$ of $A \in \mathrm{M}(2, \mathbb{C})$. -/
def sigma1 (A : Mat2ℂ) : ℝ := ‖A‖

/-- Unfolding identity for `sigma1`. -/
theorem sigma1_def (A : Mat2ℂ) : sigma1 A = ‖A‖ := by rfl

/-- Smallest singular value $\sigma_2(A) = \lvert\det A\rvert / \|A\|$ of
$A \in \mathrm{M}(2, \mathbb{C})$ (equal to `0` when `A = 0`). -/
def sigma2 (A : Mat2ℂ) : ℝ := ‖A.det‖ / ‖A‖

/-- Unfolding identity for `sigma2`. -/
theorem sigma2_def (A : Mat2ℂ) : sigma2 A = ‖A.det‖ / ‖A‖ := by rfl

/-- `sigma1 A` is nonnegative. -/
theorem sigma1_nonneg (A : Mat2ℂ) : 0 ≤ sigma1 A := norm_nonneg A

/-- `sigma2 A` is nonnegative. -/
theorem sigma2_nonneg (A : Mat2ℂ) : 0 ≤ sigma2 A :=
  div_nonneg (norm_nonneg A.det) (norm_nonneg A)

/-- `sigma1 A = 0` iff `A = 0`. -/
@[simp, grind =]
theorem sigma1_eq_zero_iff {A : Mat2ℂ} : sigma1 A = 0 ↔ A = 0 := norm_eq_zero

/-- `0 < sigma1 A` iff `A ≠ 0`. -/
theorem sigma1_pos_iff {A : Mat2ℂ} : 0 < sigma1 A ↔ A ≠ 0 := norm_pos_iff

/-- `sigma1 0 = 0`. -/
@[simp, grind =]
theorem sigma1_zero : sigma1 0 = 0 := by simp [sigma1_def]

/-- `sigma2 0 = 0`. -/
@[simp, grind =]
theorem sigma2_zero : sigma2 0 = 0 := by simp [sigma2_def]

/-- `sigma1 1 = 1`. -/
@[simp, grind =]
theorem sigma1_one : sigma1 1 = 1 := by
  rw [sigma1_def, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ : Finset (Fin 2)).sup (fun _ : Fin 2 ↦ (1 : NNReal)) = 1 := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp
  simpa using congrArg NNReal.toReal hsup

/-- `sigma2 1 = 1`. -/
@[simp, grind =]
theorem sigma2_one : sigma2 1 = 1 := by
  rw [sigma2_def, Matrix.det_one, norm_one, ← sigma1_def, sigma1_one, div_one]

/-- `sigma1` is continuous on $\mathrm{M}(2, \mathbb{C})$. -/
@[continuity, fun_prop]
theorem continuous_sigma1 : Continuous sigma1 := continuous_norm

/-- Helper: operator norm of `A` equals the operator norm of `A.toEuclideanCLM`. -/
private theorem sigma1_eq_opNorm (A : Mat2ℂ) :
    sigma1 A = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ := by
  rw [sigma1_def, Matrix.l2_opNorm_toEuclideanCLM]

/-- Upper operator-norm bound: $\|A v\| \le \sigma_1(A) \|v\|$. -/
theorem norm_toEuclideanLin_le_sigma1 (A : Mat2ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖A.toEuclideanLin v‖ ≤ sigma1 A * ‖v‖ := by
  rw [sigma1_eq_opNorm, ← Matrix.toEuclideanCLM_apply]
  exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A).le_opNorm v

/-- Unitary left multiplication preserves `sigma1`. -/
@[simp, grind =]
theorem sigma1_unitary_mul (U : unitaryGroup (Fin 2) ℂ) (A : Mat2ℂ) :
    sigma1 ((U : Mat2ℂ) * A) = sigma1 A := by
  have hnorm (x : EuclideanSpace ℂ (Fin 2)) :
      ‖((U : Mat2ℂ) * A).toEuclideanLin x‖ = ‖A.toEuclideanLin x‖ := by
    have hmul : ((U : Mat2ℂ) * A).toEuclideanLin x =
        UnitaryGroup.toLinearIsometryEquiv U (A.toEuclideanLin x) := by
      ext i
      simp [toEuclideanLin, UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]
    rw [hmul, LinearIsometryEquiv.norm_map]
  rw [sigma1_eq_opNorm, sigma1_eq_opNorm]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply, hnorm, ← Matrix.toEuclideanCLM_apply]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A).le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply, ← hnorm, ← Matrix.toEuclideanCLM_apply]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((U : Mat2ℂ) * A)).le_opNorm x

/-- Conjugate transpose preserves `sigma1`. -/
@[simp, grind =]
theorem sigma1_conjTranspose (A : Mat2ℂ) : sigma1 Aᴴ = sigma1 A := by
  rw [sigma1_eq_opNorm, sigma1_eq_opNorm, ← Matrix.adjoint_toEuclideanCLM]
  exact ContinuousLinearMap.adjoint.norm_map _

/-- Unitary right multiplication preserves `sigma1`. -/
@[simp, grind =]
theorem sigma1_mul_unitary (A : Mat2ℂ) (V : unitaryGroup (Fin 2) ℂ) :
    sigma1 (A * (V : Mat2ℂ)) = sigma1 A := by
  rw [← sigma1_conjTranspose, Matrix.conjTranspose_mul]
  have h := sigma1_unitary_mul (star V) Aᴴ
  simpa [Matrix.star_eq_conjTranspose, sigma1_conjTranspose] using h

/-- Conjugate transpose preserves `sigma2`. -/
@[simp, grind =]
theorem sigma2_conjTranspose (A : Mat2ℂ) : sigma2 Aᴴ = sigma2 A := by
  rw [sigma2_def, sigma2_def, Matrix.det_conjTranspose, norm_star]
  simpa only [sigma1_def] using congrArg (fun x ↦ ‖A.det‖ / x) (sigma1_conjTranspose A)

/-- Determinant of a $2 \times 2$ unitary matrix has norm `1`. -/
theorem norm_det_unitary (U : unitaryGroup (Fin 2) ℂ) : ‖(U : Mat2ℂ).det‖ = 1 := by
  have hmul : (U : Mat2ℂ)ᴴ * (U : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 U.property
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
  have hsq : ‖(U : Mat2ℂ).det‖ ^ 2 = 1 := by
    have h1 := congrArg norm hdet
    rw [norm_mul, norm_star, norm_one] at h1
    linarith [sq ‖(U : Mat2ℂ).det‖]
  nlinarith [norm_nonneg (U : Mat2ℂ).det]

/-- `sigma1 A` equals the canonical `0`-th singular value `(toEuclideanLin A).singularValues 0`. -/
theorem sigma1_eq_singularValues_zero (A : Mat2ℂ) :
    sigma1 A = A.toEuclideanLin.singularValues 0 := by
  obtain ⟨U, V, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let sv := A.toEuclideanLin.singularValues
  have hanti : sv 1 ≤ sv 0 := A.toEuclideanLin.singularValues_antitone (by norm_num : (0 : ℕ) ≤ 1)
  have hnn0 : 0 ≤ sv 0 := A.toEuclideanLin.singularValues_nonneg 0
  have hnn1 : 0 ≤ sv 1 := A.toEuclideanLin.singularValues_nonneg 1
  have h1 : sigma1 A = sigma1 ((U : Mat2ℂ) *
      Matrix.diagonal (fun i : Fin 2 ↦ (sv i : ℂ)) * (V : Mat2ℂ)) := congrArg sigma1 hA
  calc sigma1 A
      = sigma1 ((U : Mat2ℂ) * Matrix.diagonal (fun i : Fin 2 ↦ (sv i : ℂ)) * (V : Mat2ℂ)) := h1
    _ = sigma1 (Matrix.diagonal (fun i : Fin 2 ↦ (sv i : ℂ))) := by
        rw [sigma1_mul_unitary, sigma1_unitary_mul]
    _ = ‖fun i : Fin 2 ↦ (sv i : ℂ)‖ := by
        rw [sigma1_def, Matrix.l2_opNorm_diagonal]
    _ = sv 0 := by
        rw [Pi.norm_def]
        have hsup : (Finset.univ : Finset (Fin 2)).sup (fun i : Fin 2 ↦ ‖(sv i : ℂ)‖₊) =
            max ‖(sv 0 : ℂ)‖₊ ‖(sv 1 : ℂ)‖₊ := by
          rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
          simp
        rw [hsup, NNReal.coe_max, coe_nnNorm, coe_nnNorm, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hnn0, Real.norm_of_nonneg hnn1, max_eq_left hanti]

/-- `sigma2 A` equals the canonical `1`-st singular value `(toEuclideanLin A).singularValues 1`. -/
theorem sigma2_eq_singularValues_one (A : Mat2ℂ) :
    sigma2 A = A.toEuclideanLin.singularValues 1 := by
  obtain ⟨U, V, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let sv := A.toEuclideanLin.singularValues
  have hnn0 : 0 ≤ sv 0 := A.toEuclideanLin.singularValues_nonneg 0
  have hnn1 : 0 ≤ sv 1 := A.toEuclideanLin.singularValues_nonneg 1
  have hanti : sv 1 ≤ sv 0 := A.toEuclideanLin.singularValues_antitone (by norm_num : (0 : ℕ) ≤ 1)
  have hdet : ‖A.det‖ = sv 0 * sv 1 := by
    have h1 : A.det = ((U : Mat2ℂ) *
        Matrix.diagonal (fun i : Fin 2 ↦ (sv i : ℂ)) * (V : Mat2ℂ)).det := congrArg Matrix.det hA
    rw [h1, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, norm_det_unitary U,
      norm_det_unitary V, one_mul, mul_one, Matrix.det_diagonal, Fin.prod_univ_two, norm_mul]
    simp [Complex.norm_real, Real.norm_of_nonneg hnn0, Real.norm_of_nonneg hnn1]
  have hs0 : ‖A‖ = sv 0 := sigma1_eq_singularValues_zero A
  rw [sigma2_def, hdet, hs0]
  by_cases h0 : sv 0 = 0
  · have h1 : sv 1 = 0 := le_antisymm (h0 ▸ hanti) hnn1
    rw [h0, zero_mul, zero_div]
    exact h1.symm
  · exact mul_div_cancel_left₀ _ h0

/-- Ordering of singular values: $\sigma_2(A) \le \sigma_1(A)$. -/
theorem sigma2_le_sigma1 (A : Mat2ℂ) : sigma2 A ≤ sigma1 A := by
  rw [sigma1_eq_singularValues_zero, sigma2_eq_singularValues_one]
  exact A.toEuclideanLin.singularValues_antitone (by norm_num : (0 : ℕ) ≤ 1)

/-- Product of singular values equals $\lvert\det A\rvert$ for all
$A \in \mathrm{M}(2, \mathbb{C})$. -/
theorem sigma1_mul_sigma2 (A : Mat2ℂ) : sigma1 A * sigma2 A = ‖A.det‖ := by
  rw [sigma1_def, sigma2_def]
  by_cases hA : A = 0
  · subst hA; simp
  · exact mul_div_cancel₀ _ (norm_ne_zero_iff.2 hA)

/-- `sigma2 A = 0` iff `A.det = 0`. -/
@[simp, grind =]
theorem sigma2_eq_zero_iff {A : Mat2ℂ} : sigma2 A = 0 ↔ A.det = 0 := by
  constructor
  · intro h
    have hm := sigma1_mul_sigma2 A
    rw [h, mul_zero] at hm
    exact norm_eq_zero.1 hm.symm
  · intro h
    rw [sigma2_def, h, norm_zero, zero_div]

/-- `0 < sigma2 A` iff `A.det ≠ 0`. -/
theorem sigma2_pos_iff {A : Mat2ℂ} : 0 < sigma2 A ↔ A.det ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ ↦ sigma2_eq_zero_iff.not.1 (Ne.symm hne),
    fun h ↦ ⟨sigma2_nonneg A, Ne.symm (sigma2_eq_zero_iff.not.2 h)⟩⟩

/-- Unitary left multiplication preserves `sigma2`. -/
@[simp, grind =]
theorem sigma2_unitary_mul (U : unitaryGroup (Fin 2) ℂ) (A : Mat2ℂ) :
    sigma2 ((U : Mat2ℂ) * A) = sigma2 A := by
  rw [sigma2_def, sigma2_def, Matrix.det_mul, norm_mul, norm_det_unitary U, one_mul]
  simpa only [sigma1_def] using congrArg (fun x ↦ ‖A.det‖ / x) (sigma1_unitary_mul U A)

/-- Unitary right multiplication preserves `sigma2`. -/
@[simp, grind =]
theorem sigma2_mul_unitary (A : Mat2ℂ) (V : unitaryGroup (Fin 2) ℂ) :
    sigma2 (A * (V : Mat2ℂ)) = sigma2 A := by
  rw [sigma2_def, sigma2_def, Matrix.det_mul, norm_mul, norm_det_unitary V, mul_one]
  simpa only [sigma1_def] using congrArg (fun x ↦ ‖A.det‖ / x) (sigma1_mul_unitary A V)

/-- Scaling law for `sigma1`. -/
@[simp, grind =]
theorem sigma1_smul (c : ℂ) (A : Mat2ℂ) : sigma1 (c • A) = ‖c‖ * sigma1 A := by
  simp [sigma1_def, norm_smul]

/-- Scaling law for `sigma2`. -/
@[simp, grind =]
theorem sigma2_smul (c : ℂ) (A : Mat2ℂ) : sigma2 (c • A) = ‖c‖ * sigma2 A := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [sigma2_def, sigma2_def, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, norm_smul]
    field_simp [norm_ne_zero_iff.2 hc]

/-- Singular value decomposition (`\eqref{eq:svg_decomp}`): every $A \in \mathrm{M}(2, \mathbb{C})$
factors as $A = U \mathrm{diag}(\sigma_1(A), \sigma_2(A)) V^*$ with $U, V \in \mathrm{U}(2)$.
-/
theorem exists_svd (A : Mat2ℂ) :
    ∃ U V : unitaryGroup (Fin 2) ℂ,
      A = (U : Mat2ℂ) *
        Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)] * (V : Mat2ℂ)ᴴ := by
  obtain ⟨U, W, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  refine ⟨U, star W, ?_⟩
  have hdiag : Matrix.diagonal (fun i : Fin 2 ↦ ((A.toEuclideanLin.singularValues i : ℝ) : ℂ)) =
      Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)] := by
    congr 1; ext i; fin_cases i
    · simp [sigma1_eq_singularValues_zero]
    · simp [sigma2_eq_singularValues_one]
  have hstar : ((star W : unitaryGroup (Fin 2) ℂ) : Mat2ℂ)ᴴ = (W : Mat2ℂ) := by
    change (star (W : Mat2ℂ))ᴴ = (W : Mat2ℂ)
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [hstar, ← hdiag]
  exact hA

/-- First singular value of a real-nonnegative diagonal matrix with $d_1 \ge d_2 \ge 0$. -/
theorem sigma1_diagonal_of_ge {d₁ d₂ : ℝ} (h₂ : 0 ≤ d₂) (hle : d₂ ≤ d₁) :
    sigma1 (Matrix.diagonal ![(d₁ : ℂ), (d₂ : ℂ)]) = d₁ := by
  rw [sigma1_def, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ : Finset (Fin 2)).sup
      (fun i : Fin 2 ↦ ‖(![(d₁ : ℂ), (d₂ : ℂ)] : Fin 2 → ℂ) i‖₊) =
      max ‖(d₁ : ℂ)‖₊ ‖(d₂ : ℂ)‖₊ := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp
  rw [hsup, NNReal.coe_max, coe_nnNorm, coe_nnNorm, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (h₂.trans hle), Real.norm_of_nonneg h₂, max_eq_left hle]

/-- Second singular value of a real-nonnegative diagonal matrix with $d_1 \ge d_2 \ge 0$. -/
theorem sigma2_diagonal_of_ge {d₁ d₂ : ℝ} (h₂ : 0 ≤ d₂) (hle : d₂ ≤ d₁) :
    sigma2 (Matrix.diagonal ![(d₁ : ℂ), (d₂ : ℂ)]) = d₂ := by
  rw [sigma2_def, ← sigma1_def, sigma1_diagonal_of_ge h₂ hle, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (h₂.trans hle), Real.norm_of_nonneg h₂]
  by_cases h1 : d₁ = 0
  · have h2 : d₂ = 0 := le_antisymm (h1 ▸ hle) h₂
    simp [h1, h2]
  · exact mul_div_cancel_left₀ _ h1

/-- Lower singular-value bound (`\eqref{eq:SingularValues}`):
$\sigma_2(A) \|v\| \le \|A v\|$. -/
theorem sigma2_mul_norm_le (A : Mat2ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    sigma2 A * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := by
  obtain ⟨U, V, hA⟩ := exists_svd A
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]
  let w : EuclideanSpace ℂ (Fin 2) := (V : Mat2ℂ)ᴴ.toEuclideanLin v
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hlin : w = UnitaryGroup.toLinearIsometryEquiv (star V) v := by
      ext i
      simp [w, toEuclideanLin, UnitaryGroup.toLinearIsometryEquiv_apply,
        Matrix.star_eq_conjTranspose]
    rw [hlin, LinearIsometryEquiv.norm_map]
  have hAv_norm : ‖A.toEuclideanLin v‖ = ‖D.toEuclideanLin w‖ := by
    have hmul : A.toEuclideanLin v = UnitaryGroup.toLinearIsometryEquiv U (D.toEuclideanLin w) := by
      have h1 : A.toEuclideanLin v = ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ).toEuclideanLin v :=
        congrArg (fun M : Mat2ℂ ↦ M.toEuclideanLin v) hA
      rw [h1]
      ext i
      simp [D, w, toEuclideanLin, UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]
    rw [hmul, LinearIsometryEquiv.norm_map]
  rw [hAv_norm, ← hw_norm]
  have hsq : (sigma2 A * ‖w‖) ^ 2 ≤ ‖D.toEuclideanLin w‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [D, toEuclideanLin, toLpLin_apply, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (sigma1_nonneg A),
      Real.norm_of_nonneg (sigma2_nonneg A), mul_pow]
    have hle : sigma2 A ^ 2 ≤ sigma1 A ^ 2 :=
      pow_le_pow_left₀ (sigma2_nonneg A) (sigma2_le_sigma1 A) 2
    nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖]
  nlinarith [mul_nonneg (sigma2_nonneg A) (norm_nonneg w), norm_nonneg (D.toEuclideanLin w)]

/-- Submultiplicativity of `sigma1`. -/
theorem sigma1_mul_le (A B : Mat2ℂ) : sigma1 (A * B) ≤ sigma1 A * sigma1 B := by
  simpa [sigma1_def] using norm_mul_le A B

/-- Left singular-value contraction: $\sigma_2(A B) \le \sigma_1(A) \sigma_2(B)$. -/
theorem sigma2_mul_le_left (A B : Mat2ℂ) : sigma2 (A * B) ≤ sigma1 A * sigma2 B := by
  obtain ⟨U, V, hB⟩ := exists_svd B
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 B : ℂ), (sigma2 B : ℂ)]
  let v : EuclideanSpace ℂ (Fin 2) := (V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1)
  have hv_norm : ‖v‖ = 1 := by
    have hlin : v = UnitaryGroup.toLinearIsometryEquiv V (EuclideanSpace.single 1 1) := by
      ext i; simp [v, toEuclideanLin, UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [hlin, LinearIsometryEquiv.norm_map]; simp
  have hVv : (V : Mat2ℂ)ᴴ *ᵥ v.ofLp = (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp := by
    have hmul : (V : Mat2ℂ)ᴴ * (V : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 V.property
    change (V : Mat2ℂ)ᴴ *ᵥ ((V : Mat2ℂ) *ᵥ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp) = _
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hBv : ‖B.toEuclideanLin v‖ = sigma2 B := by
    have h1 : B.toEuclideanLin v =
        UnitaryGroup.toLinearIsometryEquiv U (D.toEuclideanLin (EuclideanSpace.single 1 1)) := by
      have h0 : B.toEuclideanLin v = ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ).toEuclideanLin v :=
        congrArg (fun M : Mat2ℂ ↦ M.toEuclideanLin v) hB
      rw [h0]
      ext i
      simp only [toEuclideanLin, toLpLin_apply, UnitaryGroup.toLinearIsometryEquiv_apply]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVv]
    rw [h1, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [D, toEuclideanLin, Real.norm_of_nonneg (sigma2_nonneg B),
      Real.sqrt_sq (sigma2_nonneg B)]
  have hstep1 : sigma2 (A * B) ≤ ‖(A * B).toEuclideanLin v‖ := by
    simpa [hv_norm] using sigma2_mul_norm_le (A * B) v
  have hstep2 : (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
    ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
  calc sigma2 (A * B)
      ≤ ‖A.toEuclideanLin (B.toEuclideanLin v)‖ := hstep2 ▸ hstep1
    _ ≤ sigma1 A * ‖B.toEuclideanLin v‖ := norm_toEuclideanLin_le_sigma1 A _
    _ = sigma1 A * sigma2 B := by rw [hBv]

/-- Right singular-value contraction: $\sigma_2(A B) \le \sigma_2(A) \sigma_1(B)$. -/
theorem sigma2_mul_le_right (A B : Mat2ℂ) : sigma2 (A * B) ≤ sigma2 A * sigma1 B := by
  have h := sigma2_mul_le_left Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul, sigma2_conjTranspose, sigma1_conjTranspose,
    sigma2_conjTranspose, mul_comm] at h
  exact h

/-- Lower bound $\sigma_2(A) \sigma_1(B) \le \sigma_1(A B)$. -/
theorem sigma2_mul_sigma1_le_sigma1_mul (A B : Mat2ℂ) :
    sigma2 A * sigma1 B ≤ sigma1 (A * B) := by
  obtain ⟨U, V, hBsvd⟩ := exists_svd B
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 B : ℂ), (sigma2 B : ℂ)]
  let v : EuclideanSpace ℂ (Fin 2) := (V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 0 1)
  have hv_norm : ‖v‖ = 1 := by
    have hlin : v = UnitaryGroup.toLinearIsometryEquiv V (EuclideanSpace.single 0 1) := by
      ext i; simp [v, toEuclideanLin, UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [hlin, LinearIsometryEquiv.norm_map]; simp
  have hVv : (V : Mat2ℂ)ᴴ *ᵥ v.ofLp = (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp := by
    have h1 : (V : Mat2ℂ)ᴴ * (V : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 V.property
    change (V : Mat2ℂ)ᴴ *ᵥ ((V : Mat2ℂ) *ᵥ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp) = _
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hBv : ‖B.toEuclideanLin v‖ = sigma1 B := by
    have h1 : B.toEuclideanLin v =
        UnitaryGroup.toLinearIsometryEquiv U (D.toEuclideanLin (EuclideanSpace.single 0 1)) := by
      have h0 : B.toEuclideanLin v = ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ).toEuclideanLin v :=
        congrArg (fun M : Mat2ℂ ↦ M.toEuclideanLin v) hBsvd
      rw [h0]
      ext i
      simp only [toEuclideanLin, toLpLin_apply, UnitaryGroup.toLinearIsometryEquiv_apply]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVv]
    rw [h1, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [D, toEuclideanLin, Real.norm_of_nonneg (sigma1_nonneg B),
      Real.sqrt_sq (sigma1_nonneg B)]
  have hABv : (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
    ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
  calc sigma2 A * sigma1 B
      = sigma2 A * ‖B.toEuclideanLin v‖ := by rw [hBv]
    _ ≤ ‖A.toEuclideanLin (B.toEuclideanLin v)‖ := sigma2_mul_norm_le A _
    _ = ‖(A * B).toEuclideanLin v‖ := by rw [hABv]
    _ ≤ sigma1 (A * B) * ‖v‖ := norm_toEuclideanLin_le_sigma1 (A * B) v
    _ = sigma1 (A * B) := by rw [hv_norm, mul_one]

/-- Symmetric lower bound $\sigma_1(A) \sigma_2(B) \le \sigma_1(A B)$. -/
theorem sigma1_mul_sigma2_le_sigma1_mul (A B : Mat2ℂ) :
    sigma1 A * sigma2 B ≤ sigma1 (A * B) := by
  have h := sigma2_mul_sigma1_le_sigma1_mul Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul, sigma1_conjTranspose, sigma2_conjTranspose,
    sigma1_conjTranspose, mul_comm] at h
  exact h

/-- Supermultiplicativity of `sigma2`: $\sigma_2(A) \sigma_2(B) \le \sigma_2(A B)$. -/
theorem sigma2_mul_sigma2_le_sigma2_mul (A B : Mat2ℂ) :
    sigma2 A * sigma2 B ≤ sigma2 (A * B) := by
  by_cases hAB : A * B = 0
  · have hdet : (A * B).det = 0 := by rw [hAB, Matrix.det_zero]
    rw [Matrix.det_mul, mul_eq_zero] at hdet
    rcases hdet with hA | hB
    · rw [sigma2_eq_zero_iff.2 hA, zero_mul]; exact sigma2_nonneg _
    · rw [sigma2_eq_zero_iff.2 hB, mul_zero]; exact sigma2_nonneg _
  · have hpos : 0 < ‖A * B‖ := norm_pos_iff.2 hAB
    rw [sigma2_def (A * B), le_div_iff₀ hpos]
    have hle : ‖A * B‖ ≤ sigma1 A * sigma1 B := sigma1_mul_le A B
    have hdet : ‖(A * B).det‖ = sigma1 A * sigma2 A * (sigma1 B * sigma2 B) := by
      rw [Matrix.det_mul, norm_mul, sigma1_mul_sigma2, sigma1_mul_sigma2]
    have h1 : sigma2 A * sigma2 B * ‖A * B‖ ≤ sigma2 A * sigma2 B * (sigma1 A * sigma1 B) :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (sigma2_nonneg A) (sigma2_nonneg B))
    have h2 : sigma2 A * sigma2 B * (sigma1 A * sigma1 B) = ‖(A * B).det‖ := by
      rw [hdet]; ring
    exact h1.trans_eq h2

/-- Inverse singular-value identity `\eqref{eq:sv_A_A-1}`:
$\sigma_1(A^{-1}) = 1 / \sigma_2(A)$ for $A \in \mathrm{GL}(2, \mathbb{C})$. -/
theorem sigma1_inv {A : Mat2ℂ} (hA : A.det ≠ 0) : sigma1 A⁻¹ = (sigma2 A)⁻¹ := by
  obtain ⟨U, V, hsvd⟩ := exists_svd A
  let s₁ := sigma1 A
  let s₂ := sigma2 A
  have hs1 : 0 < s₁ := sigma1_pos_iff.2 (fun h ↦ hA (by simp [h]))
  have hs2 : 0 < s₂ := sigma2_pos_iff.2 hA
  let D : Mat2ℂ := Matrix.diagonal ![(s₁ : ℂ), (s₂ : ℂ)]
  let Dinv : Mat2ℂ := Matrix.diagonal ![(s₁ : ℂ)⁻¹, (s₂ : ℂ)⁻¹]
  have hinv_eq : A⁻¹ = (V : Mat2ℂ) * Dinv * (U : Mat2ℂ)ᴴ := by
    have hmul : A * ((V : Mat2ℂ) * Dinv * (U : Mat2ℂ)ᴴ) = 1 := by
      have hV : (V : Mat2ℂ)ᴴ * (V : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 V.property
      have hU : (U : Mat2ℂ) * (U : Mat2ℂ)ᴴ = 1 := mem_unitaryGroup_iff.1 U.property
      have hDD : D * Dinv = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; fin_cases i
        · simp [Complex.ofReal_ne_zero.2 hs1.ne']
        · simp [Complex.ofReal_ne_zero.2 hs2.ne']
      calc A * ((V : Mat2ℂ) * Dinv * (U : Mat2ℂ)ᴴ)
          = ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ) * ((V : Mat2ℂ) * Dinv * (U : Mat2ℂ)ᴴ) :=
            congrArg (fun M ↦ M * _) hsvd
        _ = (U : Mat2ℂ) * D * ((V : Mat2ℂ)ᴴ * (V : Mat2ℂ)) * Dinv * (U : Mat2ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = (U : Mat2ℂ) * (D * Dinv) * (U : Mat2ℂ)ᴴ := by
            rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDD, Matrix.mul_one, hU]
    exact Matrix.inv_eq_right_inv hmul
  have hUstar : (U : Mat2ℂ)ᴴ = ((star U : unitaryGroup (Fin 2) ℂ) : Mat2ℂ) :=
    (Matrix.star_eq_conjTranspose (U : Mat2ℂ)).symm
  rw [hinv_eq, hUstar, sigma1_mul_unitary _ (star U), sigma1_unitary_mul V, sigma1_def,
    Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ : Finset (Fin 2)).sup
      (fun i : Fin 2 ↦ ‖(![(s₁ : ℂ)⁻¹, (s₂ : ℂ)⁻¹] : Fin 2 → ℂ) i‖₊) =
      max ‖(s₁ : ℂ)⁻¹‖₊ ‖(s₂ : ℂ)⁻¹‖₊ := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp
  rw [hsup, NNReal.coe_max, coe_nnNorm, coe_nnNorm, norm_inv, norm_inv, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hs1.le, Real.norm_of_nonneg hs2.le,
    max_eq_right (inv_anti₀ hs2 (sigma2_le_sigma1 A))]

/-- Inverse singular-value identity `\eqref{eq:sv_A_A-1}`:
$\sigma_2(A^{-1}) = 1 / \sigma_1(A)$ for $A \in \mathrm{GL}(2, \mathbb{C})$. -/
theorem sigma2_inv {A : Mat2ℂ} (hA : A.det ≠ 0) : sigma2 A⁻¹ = (sigma1 A)⁻¹ := by
  have hs1 : 0 < sigma1 A := sigma1_pos_iff.2 (fun h ↦ hA (by simp [h]))
  have hs2 : 0 < sigma2 A := sigma2_pos_iff.2 hA
  rw [sigma2_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, ← sigma1_def,
    sigma1_inv hA, ← sigma1_mul_sigma2 A, mul_inv]
  field_simp [hs1.ne', hs2.ne']

/-- Entrywise maximum norm $\|A\|_{\max} = \max_{i, j} \lvert A_{i j}\rvert$. -/
def maxNorm (A : Mat2ℂ) : ℝ :=
  max (max ‖A 0 0‖ ‖A 0 1‖) (max ‖A 1 0‖ ‖A 1 1‖)

/-- Unfolding identity for `maxNorm`. -/
theorem maxNorm_def (A : Mat2ℂ) :
    maxNorm A = max (max ‖A 0 0‖ ‖A 0 1‖) (max ‖A 1 0‖ ‖A 1 1‖) := by rfl

/-- Entrywise norm lower bound: $\|A\|_{\max} \le \|A\|$. -/
theorem maxNorm_le_sigma1 (A : Mat2ℂ) : maxNorm A ≤ sigma1 A := by
  rw [maxNorm_def, sigma1_def]
  exact max_le (max_le (Matrix.norm_apply_le_l2_opNorm A 0 0)
      (Matrix.norm_apply_le_l2_opNorm A 0 1))
    (max_le (Matrix.norm_apply_le_l2_opNorm A 1 0) (Matrix.norm_apply_le_l2_opNorm A 1 1))

/-- Entrywise norm upper bound: $\|A\| \le 2 \|A\|_{\max}$. -/
theorem sigma1_le_two_mul_maxNorm (A : Mat2ℂ) : sigma1 A ≤ 2 * maxNorm A := by
  have hnn : 0 ≤ maxNorm A := by
    rw [maxNorm_def]
    exact le_trans (le_trans (norm_nonneg (A 0 0)) (le_max_left _ _)) (le_max_left _ _)
  rw [sigma1_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  have hentry : ∀ i j : Fin 2, ‖A i j‖ ≤ maxNorm A := fun i j ↦ by
    rw [maxNorm_def]
    fin_cases i <;> fin_cases j
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  simpa using Matrix.norm_toEuclideanLin_le_of_entry_le_square hentry x

end SingularValuesBasic

/-! ### 2. Trace/determinant formulas and global continuity of `sigma2` -/

section TraceFormulas

/-- Real part of $\mathrm{tr}(A^* A)$ equals the Frobenius norm squared
$\sum_{i, j} \lvert A_{i j}\rvert^2$. -/
theorem re_trace_conjTranspose_mul_self_eq_sum_sq (A : Mat2ℂ) :
    ((Aᴴ * A).trace).re = ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.add_re]
  have hre (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre, hre, hre, hre]
  ring

/-- $\mathrm{tr}(A^* A) = \sigma_1(A)^2 + \sigma_2(A)^2$. -/
theorem trace_conjTranspose_mul_self (A : Mat2ℂ) :
    (Aᴴ * A).trace = ((sigma1 A ^ 2 + sigma2 A ^ 2 : ℝ) : ℂ) := by
  obtain ⟨U, V, hA⟩ := exists_svd A
  have hU : (U : Mat2ℂ)ᴴ * (U : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 U.property
  have hV : (V : Mat2ℂ)ᴴ * (V : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 V.property
  let Λ : Mat2ℂ := Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]
  have hΛH : Λᴴ = Λ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Λ]
  have hA' : A = (U : Mat2ℂ) * Λ * (V : Mat2ℂ)ᴴ := hA
  have hAA : Aᴴ * A = (V : Mat2ℂ) * (Λ * Λ) * (V : Mat2ℂ)ᴴ := by
    calc Aᴴ * A
        = ((U : Mat2ℂ) * Λ * (V : Mat2ℂ)ᴴ)ᴴ * ((U : Mat2ℂ) * Λ * (V : Mat2ℂ)ᴴ) :=
          congrArg (fun M ↦ Mᴴ * M) hA'
      _ = (V : Mat2ℂ) * Λ * ((U : Mat2ℂ)ᴴ * (U : Mat2ℂ)) * Λ * (V : Mat2ℂ)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hΛH]
          simp only [Matrix.mul_assoc]
      _ = (V : Mat2ℂ) * (Λ * Λ) * (V : Mat2ℂ)ᴴ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hAA, Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  simp only [Λ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_add,
    sq, Complex.ofReal_mul]

/-- Real part of $\mathrm{tr}(A^* A)$ equals $\sigma_1(A)^2 + \sigma_2(A)^2$. -/
theorem re_trace_conjTranspose_mul_self (A : Mat2ℂ) :
    ((Aᴴ * A).trace).re = sigma1 A ^ 2 + sigma2 A ^ 2 := by
  rw [trace_conjTranspose_mul_self, Complex.ofReal_re]

/-- Discriminant identity:
$(\sigma_1(A)^2 - \sigma_2(A)^2)^2 = \mathrm{tr}(A^* A)^2 - 4\lvert\det A\rvert^2$. -/
theorem sigma1_sq_sub_sigma2_sq_sq (A : Mat2ℂ) :
    (sigma1 A ^ 2 - sigma2 A ^ 2) ^ 2 =
      ((Aᴴ * A).trace).re ^ 2 - 4 * ‖A.det‖ ^ 2 := by
  rw [re_trace_conjTranspose_mul_self, ← sigma1_mul_sigma2 A]
  ring

/-- Nonnegativity of the singular-value discriminant. -/
theorem discriminant_nonneg (A : Mat2ℂ) :
    0 ≤ ((Aᴴ * A).trace).re ^ 2 - 4 * ‖A.det‖ ^ 2 := by
  rw [← sigma1_sq_sub_sigma2_sq_sq A]
  exact sq_nonneg _

/-- Explicit formula for $\sigma_1(A)^2 - \sigma_2(A)^2$. -/
theorem sigma1_sq_sub_sigma2_sq (A : Mat2ℂ) :
    sigma1 A ^ 2 - sigma2 A ^ 2 =
      Real.sqrt (((Aᴴ * A).trace).re ^ 2 - 4 * ‖A.det‖ ^ 2) := by
  rw [← sigma1_sq_sub_sigma2_sq_sq A, Real.sqrt_sq]
  have hle : sigma2 A ^ 2 ≤ sigma1 A ^ 2 :=
    pow_le_pow_left₀ (sigma2_nonneg A) (sigma2_le_sigma1 A) 2
  linarith

/-- Explicit formula for $\sigma_1(A)^2$. -/
theorem sigma1_sq_eq (A : Mat2ℂ) :
    sigma1 A ^ 2 =
      (((Aᴴ * A).trace).re + Real.sqrt (((Aᴴ * A).trace).re ^ 2 - 4 * ‖A.det‖ ^ 2)) / 2 := by
  linarith [re_trace_conjTranspose_mul_self A, sigma1_sq_sub_sigma2_sq A]

/-- Explicit formula for $\sigma_2(A)^2$. -/
theorem sigma2_sq_eq (A : Mat2ℂ) :
    sigma2 A ^ 2 =
      (((Aᴴ * A).trace).re - Real.sqrt (((Aᴴ * A).trace).re ^ 2 - 4 * ‖A.det‖ ^ 2)) / 2 := by
  linarith [re_trace_conjTranspose_mul_self A, sigma1_sq_sub_sigma2_sq A]

/-- Entry extraction on `Mat2ℂ` (under the $\ell^2$ operator norm) is 1-Lipschitz, hence
continuous. -/
theorem continuous_mat2Entry (i j : Fin 2) : Continuous fun A : Mat2ℂ ↦ A i j := by
  refine LipschitzWith.continuous (K := 1) fun A B ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [Matrix.sub_apply] using Matrix.norm_apply_le_l2_opNorm (A - B) i j)

/-- Conjugate transpose on `Mat2ℂ` (under the $\ell^2$ operator norm) is an isometry, hence
continuous. -/
theorem continuous_mat2ConjTranspose : Continuous fun A : Mat2ℂ ↦ Aᴴ := by
  refine LipschitzWith.continuous (K := 1) fun A B ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
  have heq : ‖Aᴴ - Bᴴ‖ = ‖A - B‖ := by
    rw [← Matrix.conjTranspose_sub]
    exact sigma1_conjTranspose (A - B)
  rw [heq]

/-- `sigma2` is globally continuous on $\mathrm{M}(2, \mathbb{C})$. -/
@[continuity, fun_prop]
theorem continuous_sigma2 : Continuous sigma2 := by
  have heq : sigma2 = fun A : Mat2ℂ ↦
      Real.sqrt ((((Aᴴ * A).trace).re -
        Real.sqrt (((Aᴴ * A).trace).re ^ 2 - 4 * ‖A.det‖ ^ 2)) / 2) := by
    ext A
    rw [← sigma2_sq_eq A, Real.sqrt_sq (sigma2_nonneg A)]
  rw [heq]
  have htr : Continuous fun A : Mat2ℂ ↦ ((Aᴴ * A).trace).re := by
    have : (fun A : Mat2ℂ ↦ ((Aᴴ * A).trace).re) =
        fun A : Mat2ℂ ↦ ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
      ext A; exact re_trace_conjTranspose_mul_self_eq_sum_sq A
    rw [this]
    have h00 := continuous_mat2Entry 0 0
    have h01 := continuous_mat2Entry 0 1
    have h10 := continuous_mat2Entry 1 0
    have h11 := continuous_mat2Entry 1 1
    fun_prop
  have hdet : Continuous fun A : Mat2ℂ ↦ ‖A.det‖ := by
    have hdet' : Continuous fun A : Mat2ℂ ↦ A.det := by
      have : (fun A : Mat2ℂ ↦ A.det) = fun A : Mat2ℂ ↦ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
        ext A; exact Matrix.det_fin_two A
      rw [this]
      have h00 := continuous_mat2Entry 0 0
      have h01 := continuous_mat2Entry 0 1
      have h10 := continuous_mat2Entry 1 0
      have h11 := continuous_mat2Entry 1 1
      fun_prop
    exact continuous_norm.comp hdet'
  fun_prop

end TraceFormulas

end Papers.arxiv_2501_15940
