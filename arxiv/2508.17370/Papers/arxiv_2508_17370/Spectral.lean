/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florian Kogelbauer and Ilya Karlin, "A Note on Non-Hydrodynamic Solutions of Kinetic Systems",
arXiv:2508.17370 (staged 2025-10-21), https://arxiv.org/abs/2508.17370. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2508_17370.Defs

/-!
# Three-Component Linear Grad System: Spectral Theory, Localization, and Eigenvectors

This module develops the complete spectral theory of the wave-number matrix `gradMatrix ε k`
(`L_k`) for the 1D three-component linear Grad system (`arXiv:2508.17370`, Section 2 and
Figure 1):

1. **Roots, factorization, and Vieta relations**: verification that `lambdaDiff ε k`,
   `lambdaAc ε k`, and `lambdaAcConj ε k` are the exact roots of `gradCharPoly ε k` and
   `gradCharFun ε k`, real and complex factorizations, splitting of `(gradCharPoly ε k).map`,
   uniqueness of the real root for `k ≠ 0`, and all Vieta symmetric-function identities.
2. **Spectral localization, gap, and `|k| → ∞` limits**: the strict ordering
   `-ε⁻¹ < lambdaDiff ε k < -5 / (9 * ε) < -2 / (9 * ε) < (lambdaAc ε k).re < 0` for `0 < ε`
   and `k ≠ 0`, strict positivity `(lambdaAc ε k).im > 0`, distinctness of all three eigenvalues,
   the quantitative `O(k⁻²)` rate bound on `lambdaDiff ε k + 5 / (9 * ε)`, and the accumulation
   limits `lambdaDiff ε k → -5 / (9 * ε)` and `(lambdaAc ε k).re → -2 / (9 * ε)` as `|k| → ∞`.
3. **Eigenvectors `Q`, invertibility, non-orthogonality, and conjugation symmetries**: the
   eigenvalue family `gradMode ε k`, eigenvector coefficients `eigCoeffA` / `eigCoeffB`, columns
   `eigVec`, eigenvector matrix `eigMatrix` (`Q`), diagonalization `L_k Q = Q diag(λ)`, explicit
   Vandermonde determinant and linear independence for `0 < ε` and `k ≠ 0`, proof that the
   eigenvectors cannot be pairwise orthogonal (using `gradMatrix_non_normal`), nonzero constitutive
   denominators on the fast mode, and wave-number conjugation symmetries.

## Main declarations

* `Papers.arxiv_2508_17370.lambdaDiff_zero`,
  `Papers.arxiv_2508_17370.eval_gradCharPoly_lambdaDiff`,
  `Papers.arxiv_2508_17370.gradCharPoly_eq_zero_iff_lambdaDiff`,
  `Papers.arxiv_2508_17370.gradCharPoly_factor_real`,
  `Papers.arxiv_2508_17370.aeval_gradCharPoly_factor`,
  `Papers.arxiv_2508_17370.gradCharPoly_map_splits`,
  `Papers.arxiv_2508_17370.aeval_gradCharPoly_eq_zero_iff`,
  `Papers.arxiv_2508_17370.gradCharFun_eq_zero_iff`
* `Papers.arxiv_2508_17370.vieta_sum_eigenvalues`,
  `Papers.arxiv_2508_17370.lambdaAc_add_lambdaAcConj_eq`,
  `Papers.arxiv_2508_17370.vieta_pair_eigenvalues`,
  `Papers.arxiv_2508_17370.vieta_prod_eigenvalues`,
  `Papers.arxiv_2508_17370.lambdaAc_mul_lambdaAcConj_eq`
* `Papers.arxiv_2508_17370.neg_inv_lt_lambdaDiff`,
  `Papers.arxiv_2508_17370.lambdaDiff_lt_neg_five_ninths`,
  `Papers.arxiv_2508_17370.lambdaDiff_neg`, `Papers.arxiv_2508_17370.lambdaDiff_ne_zero`,
  `Papers.arxiv_2508_17370.one_add_mul_lambdaDiff_pos`,
  `Papers.arxiv_2508_17370.lambdaAc_im_pos`,
  `Papers.arxiv_2508_17370.neg_two_ninths_lt_lambdaAc_re`,
  `Papers.arxiv_2508_17370.lambdaAc_re_neg`,
  `Papers.arxiv_2508_17370.lambdaDiff_lt_lambdaAc_re`,
  `Papers.arxiv_2508_17370.lambdaDiff_add_five_ninths_bound`,
  `Papers.arxiv_2508_17370.tendsto_lambdaDiff_atTop_abs`,
  `Papers.arxiv_2508_17370.tendsto_lambdaAc_re_atTop_abs`
* `Papers.arxiv_2508_17370.gradMode`, `Papers.arxiv_2508_17370.eigCoeffA`,
  `Papers.arxiv_2508_17370.eigCoeffB`, `Papers.arxiv_2508_17370.eigVec`,
  `Papers.arxiv_2508_17370.eigMatrix`, `Papers.arxiv_2508_17370.gradMatrix_mulVec_eigVec`,
  `Papers.arxiv_2508_17370.gradMatrix_mul_eigMatrix`,
  `Papers.arxiv_2508_17370.det_eigMatrix_eq`,
  `Papers.arxiv_2508_17370.det_eigMatrix_ne_zero`, `Papers.arxiv_2508_17370.isUnit_eigMatrix`,
  `Papers.arxiv_2508_17370.linearIndependent_eigVec`,
  `Papers.arxiv_2508_17370.eigVec_not_pairwise_orthogonal`,
  `Papers.arxiv_2508_17370.eigCoeffB_two_ne_zero`,
  `Papers.arxiv_2508_17370.one_add_eigCoeffA_mul_eigCoeffB_two_ne_zero`,
  `Papers.arxiv_2508_17370.eigVec_two_conj_symm`,
  `Papers.arxiv_2508_17370.eigVec_zero_conj_symm`

## Source correspondence

* `main.tex` (`arXiv:2508.17370`, staged 2025-10-21):
  - `\eqref{charAk}` (lines 106--109): `eval_gradCharPoly_lambdaDiff`,
    `gradCharPoly_eq_zero_iff_lambdaDiff`, `gradCharPoly_map_splits`,
    `aeval_gradCharPoly_eq_zero_iff`, `gradCharFun_eq_zero_iff`, Vieta identities
  - `\eqref{defQ}` (lines 110--122): `gradMode`, `eigCoeffA`, `eigCoeffB`, `eigVec`, `eigMatrix`,
    `gradMatrix_mulVec_eigVec`, `gradMatrix_mul_eigMatrix`, `linearIndependent_eigVec`,
    `eigVec_not_pairwise_orthogonal`
  - Figure 1 caption (lines 128--131): `neg_inv_lt_lambdaDiff`,
    `lambdaDiff_lt_neg_five_ninths`, `neg_two_ninths_lt_lambdaAc_re`, `lambdaAc_re_neg`,
    `lambdaDiff_lt_lambdaAc_re`, `lambdaDiff_add_five_ninths_bound`,
    `tendsto_lambdaDiff_atTop_abs`, `tendsto_lambdaAc_re_atTop_abs`
  - `\eqref{sigmafast}` and `\eqref{lambda3explicit}` (lines 171--174, 233--243):
    `eigCoeffB_two_ne_zero`, `one_add_eigCoeffA_mul_eigCoeffB_two_ne_zero`

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial

namespace Papers.arxiv_2508_17370

/-! ### 1. Roots, Factorization, and Vieta Relations -/

section RootsAndVieta

/-- At wave number `k = 0`, the explicit Cardano formula `lambdaDiff ε 0` evaluates to `-ε⁻¹`. -/
theorem lambdaDiff_zero (ε : ℝ) : lambdaDiff ε 0 = -ε⁻¹ := by
  rw [lambdaDiff_def, gradDiscPoly_def]
  have h1 : Real.signedCbrt (-1 : ℝ) = -1 := by
    rw [Real.signedCbrt_neg, Real.signedCbrt_one]
  norm_num [h1]
  ring

/-- For `0 < ε` and any wave number `k : ℝ`, `lambdaDiff ε k` is a real root of `gradCharPoly`. -/
theorem eval_gradCharPoly_lambdaDiff {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    (gradCharPoly ε k).eval (lambdaDiff ε k) = 0 := by
  have hR : 0 ≤ Real.depressedCubicRadicand (gradDepressedP ε k) (gradDepressedQ ε k) := by
    rw [gradDepressedCubicRadicand_eq]
    have hdisc := gradDiscPoly_nonneg ε k
    positivity
  have hΔ : Real.depressedCubicDiscriminant (gradDepressedP ε k) (gradDepressedQ ε k) ≤ 0 :=
    (Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos _ _).mp hR
  have hroot : Real.depressedCubic (gradDepressedP ε k) (gradDepressedQ ε k)
      (ε * lambdaDiff ε k + 1 / 3) = 0 := by
    have hcard := lambdaDiff_eq_cardanoRoot hε k
    have harg : ε * lambdaDiff ε k + 1 / 3 =
        Real.cardanoRoot (gradDepressedP ε k) (gradDepressedQ ε k) := by
      rw [hcard]
      field_simp [hε.ne']
      ring
    rw [harg]
    exact Real.depressedCubic_cardanoRoot hΔ
  rw [gradDepressedCubic_eq_scaled hε.ne'] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero 3 hε.ne')

/-- For `0 < ε` and nonzero wave number `k ≠ 0`, `lambdaDiff ε k` is the unique real root of
`gradCharPoly ε k`. -/
theorem gradCharPoly_eq_zero_iff_lambdaDiff {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (x : ℝ) :
    (gradCharPoly ε k).eval x = 0 ↔ x = lambdaDiff ε k := by
  have hΔ := gradDepressedCubicDiscriminant_neg hε hk
  have hscale := gradDepressedCubic_eq_scaled hε.ne' k x
  have hcard := lambdaDiff_eq_cardanoRoot hε k
  constructor
  · intro hx
    have hdc : Real.depressedCubic (gradDepressedP ε k) (gradDepressedQ ε k)
        (ε * x + 1 / 3) = 0 := by
      rw [hscale, hx, mul_zero]
    have hlin := (Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ _).mp hdc
    have hmul : ε * x = Real.cardanoRoot (gradDepressedP ε k) (gradDepressedQ ε k) - 1 / 3 := by
      linarith
    rw [hcard]
    calc
      x = ε⁻¹ * (ε * x) := by field_simp [hε.ne']
      _ = ε⁻¹ * (Real.cardanoRoot (gradDepressedP ε k) (gradDepressedQ ε k) - 1 / 3) := by
        rw [hmul]
  · rintro rfl
    exact eval_gradCharPoly_lambdaDiff hε k

/-- Real quadratic factorization of `gradCharPoly ε k` around the diffusion root `lambdaDiff ε k`
for `0 < ε`. -/
theorem gradCharPoly_factor_real {ε : ℝ} (hε : 0 < ε) (k z : ℝ) :
    (gradCharPoly ε k).eval z =
      (z - lambdaDiff ε k) * (z ^ 2 + gradQuadB ε k * z + gradQuadC ε k) := by
  have hr := eval_gradCharPoly_lambdaDiff hε k
  rw [eval_gradCharPoly] at hr
  rw [eval_gradCharPoly, gradQuadB_def, gradQuadC_def]
  linear_combination hr

private lemma lambdaDiff_cubic_eq_complex {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    (lambdaDiff ε k : ℂ) ^ 3 + (ε : ℂ)⁻¹ * (lambdaDiff ε k : ℂ) ^ 2 +
      3 * (k : ℂ) ^ 2 * (lambdaDiff ε k : ℂ) +
      (5 / 3 : ℂ) * (k : ℂ) ^ 2 * (ε : ℂ)⁻¹ = 0 := by
  have hrR := eval_gradCharPoly_lambdaDiff hε k
  rw [eval_gradCharPoly] at hrR
  have hC : ((lambdaDiff ε k ^ 3 + ε⁻¹ * lambdaDiff ε k ^ 2 + 3 * k ^ 2 * lambdaDiff ε k +
      5 / 3 * k ^ 2 * ε⁻¹ : ℝ) : ℂ) = 0 := by
    rw [hrR, Complex.ofReal_zero]
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_ofNat] using hC

/-- Complex quadratic factorization of `aeval z (gradCharPoly ε k)` around `lambdaDiff ε k` for
`0 < ε`. -/
theorem aeval_gradCharPoly_factor {ε : ℝ} (hε : 0 < ε) (k : ℝ) (z : ℂ) :
    aeval z (gradCharPoly ε k) =
      (z - (lambdaDiff ε k : ℂ)) *
        (z ^ 2 + (gradQuadB ε k : ℂ) * z + (gradQuadC ε k : ℂ)) := by
  have hrC := lambdaDiff_cubic_eq_complex hε k
  rw [gradCharPoly_def, gradQuadB_def, gradQuadC_def]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
  push_cast
  linear_combination hrC

/-- For `0 < ε` and any `k : ℝ`, the acoustic quadratic discriminant term `gradQuadDiscPos ε k` is
nonnegative. -/
theorem gradQuadDiscPos_nonneg {ε : ℝ} (hε : 0 < ε) (k : ℝ) : 0 ≤ gradQuadDiscPos ε k := by
  by_cases hk : k = 0
  · subst hk
    rw [gradQuadDiscPos_def, gradQuadC_def, gradQuadB_def, lambdaDiff_zero]
    ring_nf
    exact le_rfl
  · exact (gradQuadDiscPos_pos hε hk).le

/-- Sum of the conjugate pair of acoustic eigenvalues for arbitrary `ε, k : ℝ`. -/
theorem lambdaAc_add_lambdaAcConj_eq (ε k : ℝ) :
    lambdaAc ε k + lambdaAcConj ε k = -((ε⁻¹ + lambdaDiff ε k : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, lambdaAc_re, lambdaAcConj_re, Complex.neg_re, Complex.ofReal_re]
    ring
  · simp only [Complex.add_im, lambdaAc_im, lambdaAcConj_im, Complex.neg_im, Complex.ofReal_im]
    ring

private lemma lambdaAc_mul_lambdaAcConj_eq_gradQuadC {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    lambdaAc ε k * lambdaAcConj ε k = (gradQuadC ε k : ℂ) := by
  have hsq : Real.sqrt (gradQuadDiscPos ε k) ^ 2 = gradQuadDiscPos ε k :=
    Real.sq_sqrt (gradQuadDiscPos_nonneg hε k)
  apply Complex.ext
  · simp only [Complex.mul_re, lambdaAc_re, lambdaAc_im, lambdaAcConj_re, lambdaAcConj_im,
      Complex.ofReal_re]
    have hre : -(ε⁻¹ + lambdaDiff ε k) / 2 * (-(ε⁻¹ + lambdaDiff ε k) / 2) -
        Real.sqrt (gradQuadDiscPos ε k) / 2 * -(Real.sqrt (gradQuadDiscPos ε k) / 2) =
        gradQuadB ε k ^ 2 / 4 + gradQuadDiscPos ε k / 4 := by
      rw [gradQuadB_def]
      linear_combination (1 / 4 : ℝ) * hsq
    rw [hre, gradQuadDiscPos_def]
    ring
  · simp only [Complex.mul_im, lambdaAc_re, lambdaAc_im, lambdaAcConj_re, lambdaAcConj_im,
      Complex.ofReal_im]
    ring

/-- For `0 < ε` and any `k : ℝ`, `(gradCharPoly ε k).map (algebraMap ℝ ℂ)` splits completely into
the three linear factors corresponding to `lambdaAc`, `lambdaAcConj`, and `lambdaDiff`. -/
theorem gradCharPoly_map_splits {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    (gradCharPoly ε k).map (algebraMap ℝ ℂ) =
      (X - C (lambdaAc ε k)) * (X - C (lambdaAcConj ε k)) * (X - C (lambdaDiff ε k : ℂ)) := by
  have hsum : lambdaAc ε k + lambdaAcConj ε k = -((gradQuadB ε k : ℝ) : ℂ) := by
    rw [lambdaAc_add_lambdaAcConj_eq, gradQuadB_def]
  have hprod : lambdaAc ε k * lambdaAcConj ε k = (gradQuadC ε k : ℂ) :=
    lambdaAc_mul_lambdaAcConj_eq_gradQuadC hε k
  have hquad : (X - C (lambdaAc ε k)) * (X - C (lambdaAcConj ε k)) =
      X ^ 2 + C (gradQuadB ε k : ℂ) * X + C (gradQuadC ε k : ℂ) := by
    calc
      (X - C (lambdaAc ε k)) * (X - C (lambdaAcConj ε k))
          = X ^ 2 - C (lambdaAc ε k + lambdaAcConj ε k) * X +
              C (lambdaAc ε k * lambdaAcConj ε k) := by
            simp only [map_add, map_mul]
            ring
      _ = X ^ 2 + C (gradQuadB ε k : ℂ) * X + C (gradQuadC ε k : ℂ) := by
            rw [hsum, hprod, map_neg]
            ring
  rw [hquad]
  have hrC := lambdaDiff_cubic_eq_complex hε k
  have h3 : -((lambdaDiff ε k : ℂ) * (gradQuadC ε k : ℂ)) =
      (5 / 3 : ℂ) * (k : ℂ) ^ 2 * (ε : ℂ)⁻¹ := by
    rw [gradQuadC_def]
    push_cast
    linear_combination -hrC
  rw [gradCharPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Complex.coe_algebraMap]
  have hb : (gradQuadB ε k : ℂ) - (lambdaDiff ε k : ℂ) = (ε : ℂ)⁻¹ := by
    rw [gradQuadB_def]
    push_cast
    ring
  have hc : (gradQuadC ε k : ℂ) - (gradQuadB ε k : ℂ) * (lambdaDiff ε k : ℂ) =
      3 * (k : ℂ) ^ 2 := by
    rw [gradQuadC_def, gradQuadB_def]
    push_cast
    ring
  have hC1 : ((ε⁻¹ : ℝ) : ℂ) = (ε : ℂ)⁻¹ := by push_cast; rfl
  have hC2 : ((3 * k ^ 2 : ℝ) : ℂ) = 3 * (k : ℂ) ^ 2 := by push_cast; rfl
  have hC3 : ((5 / 3 * k ^ 2 * ε⁻¹ : ℝ) : ℂ) = (5 / 3 : ℂ) * (k : ℂ) ^ 2 * (ε : ℂ)⁻¹ := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
  rw [hC1, hC2, hC3, ← h3, ← hb, ← hc]
  simp only [map_sub, map_mul, map_neg]
  ring

/-- Product form of `aeval z (gradCharPoly ε k)` for `0 < ε`. -/
theorem aeval_gradCharPoly_eq_prod {ε : ℝ} (hε : 0 < ε) (k : ℝ) (z : ℂ) :
    aeval z (gradCharPoly ε k) =
      (z - lambdaAc ε k) * (z - lambdaAcConj ε k) * (z - (lambdaDiff ε k : ℂ)) := by
  rw [← Polynomial.eval_map_algebraMap, gradCharPoly_map_splits hε k]
  simp [eval_mul, eval_sub, eval_X, eval_C]

/-- For `0 < ε`, `lambdaAc ε k` is a root of `gradCharPoly ε k`. -/
theorem aeval_gradCharPoly_lambdaAc {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    aeval (lambdaAc ε k) (gradCharPoly ε k) = 0 := by
  rw [aeval_gradCharPoly_eq_prod hε k, sub_self, zero_mul, zero_mul]

/-- For `0 < ε`, `lambdaAcConj ε k` is a root of `gradCharPoly ε k`. -/
theorem aeval_gradCharPoly_lambdaAcConj {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    aeval (lambdaAcConj ε k) (gradCharPoly ε k) = 0 := by
  rw [aeval_gradCharPoly_eq_prod hε k, sub_self, mul_zero, zero_mul]

/-- For `0 < ε`, `(lambdaDiff ε k : ℂ)` is a root of `gradCharPoly ε k`. -/
theorem aeval_gradCharPoly_lambdaDiff {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    aeval (lambdaDiff ε k : ℂ) (gradCharPoly ε k) = 0 := by
  rw [aeval_gradCharPoly_eq_prod hε k, sub_self, mul_zero]

/-- Complete root characterization of `gradCharPoly ε k` over `ℂ` for `0 < ε`. -/
theorem aeval_gradCharPoly_eq_zero_iff {ε : ℝ} (hε : 0 < ε) (k : ℝ) (z : ℂ) :
    aeval z (gradCharPoly ε k) = 0 ↔
      z = lambdaAc ε k ∨ z = lambdaAcConj ε k ∨ z = (lambdaDiff ε k : ℂ) := by
  rw [aeval_gradCharPoly_eq_prod hε k, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_zero, or_assoc]

/-- Product form of `gradCharFun ε k z` for `0 < ε`. -/
theorem gradCharFun_eq_neg_prod {ε : ℝ} (hε : 0 < ε) (k : ℝ) (z : ℂ) :
    gradCharFun ε k z =
      -((z - lambdaAc ε k) * (z - lambdaAcConj ε k) * (z - (lambdaDiff ε k : ℂ))) := by
  rw [gradCharFun_eq_neg_aeval, aeval_gradCharPoly_eq_prod hε k]

/-- For `0 < ε`, `lambdaAc ε k` is a root of `gradCharFun ε k`. -/
theorem gradCharFun_lambdaAc {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    gradCharFun ε k (lambdaAc ε k) = 0 := by
  rw [gradCharFun_eq_neg_aeval, aeval_gradCharPoly_lambdaAc hε k, neg_zero]

/-- For `0 < ε`, `lambdaAcConj ε k` is a root of `gradCharFun ε k`. -/
theorem gradCharFun_lambdaAcConj {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    gradCharFun ε k (lambdaAcConj ε k) = 0 := by
  rw [gradCharFun_eq_neg_aeval, aeval_gradCharPoly_lambdaAcConj hε k, neg_zero]

/-- For `0 < ε`, `(lambdaDiff ε k : ℂ)` is a root of `gradCharFun ε k`. -/
theorem gradCharFun_lambdaDiff {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    gradCharFun ε k (lambdaDiff ε k : ℂ) = 0 := by
  rw [gradCharFun_eq_neg_aeval, aeval_gradCharPoly_lambdaDiff hε k, neg_zero]

/-- Complete root characterization of `gradCharFun ε k` over `ℂ` for `0 < ε`. -/
theorem gradCharFun_eq_zero_iff {ε : ℝ} (hε : 0 < ε) (k : ℝ) (z : ℂ) :
    gradCharFun ε k z = 0 ↔
      z = lambdaAc ε k ∨ z = lambdaAcConj ε k ∨ z = (lambdaDiff ε k : ℂ) := by
  rw [gradCharFun_eq_neg_aeval, neg_eq_zero, aeval_gradCharPoly_eq_zero_iff hε k z]

/-- Vieta sum relation for the three eigenvalues of `gradMatrix ε k` (valid for all `ε, k : ℝ`). -/
theorem vieta_sum_eigenvalues (ε k : ℝ) :
    lambdaAc ε k + lambdaAcConj ε k + (lambdaDiff ε k : ℂ) = -((ε⁻¹ : ℝ) : ℂ) := by
  rw [lambdaAc_add_lambdaAcConj_eq]
  push_cast
  ring

/-- Vieta elementary symmetric relation of degree 2 for the eigenvalues of `gradMatrix ε k` when
`0 < ε`. -/
theorem vieta_pair_eigenvalues {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    lambdaAc ε k * lambdaAcConj ε k +
      (lambdaAc ε k + lambdaAcConj ε k) * (lambdaDiff ε k : ℂ) = (3 * k ^ 2 : ℂ) := by
  rw [lambdaAc_mul_lambdaAcConj_eq_gradQuadC hε k, lambdaAc_add_lambdaAcConj_eq, gradQuadC_def]
  push_cast
  ring

/-- Vieta product relation for the three eigenvalues of `gradMatrix ε k` when `0 < ε`. -/
theorem vieta_prod_eigenvalues {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    lambdaAc ε k * lambdaAcConj ε k * (lambdaDiff ε k : ℂ) =
      -((5 / 3 * k ^ 2 * ε⁻¹ : ℝ) : ℂ) := by
  rw [lambdaAc_mul_lambdaAcConj_eq_gradQuadC hε k, gradQuadC_def]
  have hrC := lambdaDiff_cubic_eq_complex hε k
  push_cast
  linear_combination hrC

end RootsAndVieta

/-! ### 2. Spectral Localization, Spectral Gap, and `|k| → ∞` Accumulation Limits -/

section SpectralLocalization

private lemma gradQuad_nonneg {ε : ℝ} (hε : 0 < ε) (k z : ℝ) :
    0 ≤ z ^ 2 + gradQuadB ε k * z + gradQuadC ε k := by
  have hsq : z ^ 2 + gradQuadB ε k * z + gradQuadC ε k =
      (z + gradQuadB ε k / 2) ^ 2 + gradQuadDiscPos ε k / 4 := by
    rw [gradQuadDiscPos_def]
    ring
  rw [hsq]
  linarith [sq_nonneg (z + gradQuadB ε k / 2), gradQuadDiscPos_nonneg hε k]

/-- For `0 < ε` and `k ≠ 0`, the real diffusion eigenvalue satisfies `-ε⁻¹ < lambdaDiff ε k`. -/
theorem neg_inv_lt_lambdaDiff {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    -ε⁻¹ < lambdaDiff ε k := by
  have heval : (gradCharPoly ε k).eval (-ε⁻¹) = -(4 / 3 : ℝ) * k ^ 2 * ε⁻¹ := by
    rw [eval_gradCharPoly]
    ring
  have hneg : (gradCharPoly ε k).eval (-ε⁻¹) < 0 := by
    rw [heval]
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    have hinv : 0 < ε⁻¹ := inv_pos.mpr hε
    nlinarith
  rw [gradCharPoly_factor_real hε k (-ε⁻¹)] at hneg
  have hlt := neg_of_mul_neg_left hneg (gradQuad_nonneg hε k (-ε⁻¹))
  linarith

/-- For `0 < ε` and any `k : ℝ`, the real diffusion eigenvalue satisfies
`lambdaDiff ε k < -5 / (9 * ε)`. -/
theorem lambdaDiff_lt_neg_five_ninths {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    lambdaDiff ε k < -5 / (9 * ε) := by
  have heval : (gradCharPoly ε k).eval (-5 / (9 * ε)) = 100 / (729 * ε ^ 3) := by
    rw [eval_gradCharPoly]
    field_simp [hε.ne']
    ring
  have hpos : 0 < (gradCharPoly ε k).eval (-5 / (9 * ε)) := by
    rw [heval]
    positivity
  rw [gradCharPoly_factor_real hε k (-5 / (9 * ε))] at hpos
  have hgt := pos_of_mul_pos_left hpos (gradQuad_nonneg hε k (-5 / (9 * ε)))
  linarith

/-- For `0 < ε` and any `k : ℝ`, `lambdaDiff ε k` is strictly negative. -/
theorem lambdaDiff_neg {ε : ℝ} (hε : 0 < ε) (k : ℝ) : lambdaDiff ε k < 0 :=
  lt_trans (lambdaDiff_lt_neg_five_ninths hε k)
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))

/-- For `0 < ε` and any `k : ℝ`, `lambdaDiff ε k` is nonzero. -/
theorem lambdaDiff_ne_zero {ε : ℝ} (hε : 0 < ε) (k : ℝ) : lambdaDiff ε k ≠ 0 :=
  (lambdaDiff_neg hε k).ne

/-- Vieta product expression for `lambdaAc ε k * lambdaAcConj ε k` when `0 < ε`. -/
theorem lambdaAc_mul_lambdaAcConj_eq {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    lambdaAc ε k * lambdaAcConj ε k =
      -(((5 * k ^ 2 : ℝ) / (3 * ε * lambdaDiff ε k) : ℝ) : ℂ) := by
  have hprod := vieta_prod_eigenvalues hε k
  have hne : (lambdaDiff ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambdaDiff_ne_zero hε k)
  apply mul_right_cancel₀ hne
  rw [hprod]
  have hdiv : -(((5 * k ^ 2 : ℝ) / (3 * ε * lambdaDiff ε k) : ℝ) : ℂ) * (lambdaDiff ε k : ℂ) =
      -((5 / 3 * k ^ 2 * ε⁻¹ : ℝ) : ℂ) := by
    push_cast
    have hlam : lambdaDiff ε k ≠ 0 := lambdaDiff_ne_zero hε k
    field_simp [hε.ne', hlam]
  exact hdiv.symm

/-- For `0 < ε` and `k ≠ 0`, `0 < 1 + ε * lambdaDiff ε k`. -/
theorem one_add_mul_lambdaDiff_pos {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    0 < 1 + ε * lambdaDiff ε k := by
  have hlt := neg_inv_lt_lambdaDiff hε hk
  have hmul : -1 < ε * lambdaDiff ε k := by
    calc
      -1 = ε * (-ε⁻¹) := by field_simp [hε.ne']
      _ < ε * lambdaDiff ε k := mul_lt_mul_of_pos_left hlt hε
  linarith

/-- For `0 < ε` and `k ≠ 0`, the acoustic eigenvalue `lambdaAc ε k` has strictly positive
imaginary part. -/
theorem lambdaAc_im_pos {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) : 0 < (lambdaAc ε k).im := by
  rw [lambdaAc_im]
  exact div_pos (Real.sqrt_pos.mpr (gradQuadDiscPos_pos hε hk)) (by norm_num)

/-- For `0 < ε` and `k ≠ 0`, `lambdaAc ε k ≠ lambdaAcConj ε k`. -/
theorem lambdaAc_ne_lambdaAcConj {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    lambdaAc ε k ≠ lambdaAcConj ε k := by
  intro h
  have him := congrArg Complex.im h
  rw [lambdaAc_im, lambdaAcConj_im] at him
  have hpos := lambdaAc_im_pos hε hk
  rw [lambdaAc_im] at hpos
  linarith

/-- For `0 < ε` and `k ≠ 0`, `lambdaAc ε k ≠ (lambdaDiff ε k : ℂ)`. -/
theorem lambdaAc_ne_lambdaDiff {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    lambdaAc ε k ≠ (lambdaDiff ε k : ℂ) := by
  intro h
  have him := congrArg Complex.im h
  rw [Complex.ofReal_im] at him
  linarith [lambdaAc_im_pos hε hk]

/-- For `0 < ε` and `k ≠ 0`, `lambdaAcConj ε k ≠ (lambdaDiff ε k : ℂ)`. -/
theorem lambdaAcConj_ne_lambdaDiff {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    lambdaAcConj ε k ≠ (lambdaDiff ε k : ℂ) := by
  intro h
  have him := congrArg Complex.im h
  rw [lambdaAcConj_im, Complex.ofReal_im] at him
  have hpos := lambdaAc_im_pos hε hk
  rw [lambdaAc_im] at hpos
  linarith

/-- For `0 < ε` and any `k : ℝ`, the acoustic real part satisfies
`-2 / (9 * ε) < (lambdaAc ε k).re`. -/
theorem neg_two_ninths_lt_lambdaAc_re {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    -2 / (9 * ε) < (lambdaAc ε k).re := by
  have hlt := lambdaDiff_lt_neg_five_ninths hε k
  rw [lambdaAc_re]
  have hid : -2 / (9 * ε) = -(ε⁻¹ + (-5 / (9 * ε))) / 2 := by
    field_simp [hε.ne']
    ring
  linarith

/-- For `0 < ε` and `k ≠ 0`, the acoustic real part `(lambdaAc ε k).re` is strictly negative. -/
theorem lambdaAc_re_neg {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) : (lambdaAc ε k).re < 0 := by
  have hlt := neg_inv_lt_lambdaDiff hε hk
  rw [lambdaAc_re]
  linarith

/-- For `0 < ε` and any `k : ℝ`, `lambdaDiff ε k < (lambdaAc ε k).re` (spectral gap separating
the fast diffusion mode from the slow acoustic modes). -/
theorem lambdaDiff_lt_lambdaAc_re {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    lambdaDiff ε k < (lambdaAc ε k).re := by
  have h1 := lambdaDiff_lt_neg_five_ninths hε k
  have h2 := neg_two_ninths_lt_lambdaAc_re hε k
  have hgap : -5 / (9 * ε) < -2 / (9 * ε) := by
    have hinv : 0 < (9 * ε)⁻¹ := by positivity
    linarith [show -5 / (9 * ε) = -5 * (9 * ε)⁻¹ by ring,
      show -2 / (9 * ε) = -2 * (9 * ε)⁻¹ by ring]
  linarith

/-- Quantitative `O(k⁻²)` bound on the distance from `lambdaDiff ε k` to `-5 / (9 * ε)` for
`0 < ε` and `k ≠ 0`. -/
theorem lambdaDiff_add_five_ninths_bound {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    0 < -(lambdaDiff ε k + 5 / (9 * ε)) ∧
      -(lambdaDiff ε k + 5 / (9 * ε)) ≤ 4 / (27 * ε ^ 3 * k ^ 2) := by
  have hlt := lambdaDiff_lt_neg_five_ninths hε k
  have hlt' : lambdaDiff ε k < -(5 / (9 * ε)) := by
    rw [← neg_div]
    exact hlt
  have hpos_diff : 0 < -(lambdaDiff ε k + 5 / (9 * ε)) := by linarith
  refine ⟨hpos_diff, ?_⟩
  have hr := eval_gradCharPoly_lambdaDiff hε k
  rw [eval_gradCharPoly] at hr
  have hmul' : ε * lambdaDiff ε k ^ 3 + lambdaDiff ε k ^ 2 +
      3 * ε * k ^ 2 * lambdaDiff ε k + 5 / 3 * k ^ 2 = 0 := by
    have hε_inv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have hmul : ε * (lambdaDiff ε k ^ 3 + ε⁻¹ * lambdaDiff ε k ^ 2 +
        3 * k ^ 2 * lambdaDiff ε k + 5 / 3 * k ^ 2 * ε⁻¹) = 0 := by
      rw [hr, mul_zero]
    linear_combination hmul - (lambdaDiff ε k ^ 2 + 5 / 3 * k ^ 2) * hε_inv
  have hid : -(lambdaDiff ε k + 5 / (9 * ε)) =
      lambdaDiff ε k ^ 2 * (1 + ε * lambdaDiff ε k) / (3 * ε * k ^ 2) := by
    have hden : 3 * ε * k ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hden]
    have hε_inv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    calc
      -(lambdaDiff ε k + 5 / (9 * ε)) * (3 * ε * k ^ 2)
          = -(3 * ε * k ^ 2 * lambdaDiff ε k + 5 / 3 * k ^ 2 * (ε * ε⁻¹)) := by ring
      _ = -(3 * ε * k ^ 2 * lambdaDiff ε k + 5 / 3 * k ^ 2) := by rw [hε_inv, mul_one]
      _ = lambdaDiff ε k ^ 2 * (1 + ε * lambdaDiff ε k) := by linear_combination -hmul'
  have hlow := neg_inv_lt_lambdaDiff hε hk
  have habs : lambdaDiff ε k ^ 2 < (ε⁻¹) ^ 2 := by
    have h1 : 0 < -lambdaDiff ε k := neg_pos.mpr (lambdaDiff_neg hε k)
    have h2 : -lambdaDiff ε k < ε⁻¹ := by linarith
    calc
      lambdaDiff ε k ^ 2 = (-lambdaDiff ε k) ^ 2 := by ring
      _ < (ε⁻¹) ^ 2 := by nlinarith
  have h1add_pos : 0 < 1 + ε * lambdaDiff ε k := one_add_mul_lambdaDiff_pos hε hk
  have h1add_ub : 1 + ε * lambdaDiff ε k < 4 / 9 := by
    have hmul : ε * lambdaDiff ε k < ε * (-5 / (9 * ε)) := mul_lt_mul_of_pos_left hlt hε
    have hval : ε * (-5 / (9 * ε)) = -5 / 9 := by field_simp [hε.ne']
    linarith
  have hnum : lambdaDiff ε k ^ 2 * (1 + ε * lambdaDiff ε k) ≤ 4 / (9 * ε ^ 2) := by
    have hmul := mul_le_mul habs.le h1add_ub.le h1add_pos.le (by positivity)
    have hsimp : (ε⁻¹) ^ 2 * (4 / 9 : ℝ) = 4 / (9 * ε ^ 2) := by field_simp [hε.ne']
    rwa [hsimp] at hmul
  rw [hid]
  have hden_pos : 0 < 3 * ε * k ^ 2 := by positivity
  calc
    lambdaDiff ε k ^ 2 * (1 + ε * lambdaDiff ε k) / (3 * ε * k ^ 2)
        ≤ (4 / (9 * ε ^ 2)) / (3 * ε * k ^ 2) := div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 4 / (27 * ε ^ 3 * k ^ 2) := by
        field_simp [hε.ne', hk]
        ring

/-- For `0 < ε`, the diffusion eigenvalue `lambdaDiff ε k` converges to `-5 / (9 * ε)` as
`|k| → ∞`. -/
theorem tendsto_lambdaDiff_atTop_abs {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k ↦ lambdaDiff ε k) (Filter.comap abs Filter.atTop)
      (nhds (-5 / (9 * ε))) := by
  have hdom : Filter.Tendsto (fun k : ℝ ↦ 4 / (27 * ε ^ 3 * |k| ^ 2))
      (Filter.comap abs Filter.atTop) (nhds 0) := by
    have hden_atTop : Filter.Tendsto (fun x : ℝ ↦ 27 * ε ^ 3 * x ^ 2)
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨max 1 (b / (27 * ε ^ 3)), fun x hx ↦ ?_⟩
      have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
      have hxb : b / (27 * ε ^ 3) ≤ x := le_trans (le_max_right _ _) hx
      have hx_sq : x ≤ x ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left (le_trans hxb hx_sq) (by positivity : 0 ≤ 27 * ε ^ 3)
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul
    exact tendsto_const_nhds.div_atTop (hden_atTop.comp Filter.tendsto_comap)
  have hev : ∀ᶠ k : ℝ in Filter.comap abs Filter.atTop, 1 ≤ |k| :=
    Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop 1)
  have hsq : Filter.Tendsto (fun k : ℝ ↦ |lambdaDiff ε k - (-5 / (9 * ε))|)
      (Filter.comap abs Filter.atTop) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hev] with k hk1
    have hk : k ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hk1
      linarith
    have hb := lambdaDiff_add_five_ninths_bound hε hk
    have hdiff : lambdaDiff ε k - (-5 / (9 * ε)) = -(-(lambdaDiff ε k + 5 / (9 * ε))) := by ring
    rw [hdiff, abs_neg, abs_of_pos hb.1, sq_abs]
    exact hb.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using hsq

/-- For `0 < ε`, the real part of the acoustic eigenvalue `(lambdaAc ε k).re` converges to
`-2 / (9 * ε)` as `|k| → ∞`. -/
theorem tendsto_lambdaAc_re_atTop_abs {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k ↦ (lambdaAc ε k).re) (Filter.comap abs Filter.atTop)
      (nhds (-2 / (9 * ε))) := by
  have hlim : Filter.Tendsto (fun k : ℝ ↦ -(ε⁻¹ + lambdaDiff ε k) / 2)
      (Filter.comap abs Filter.atTop) (nhds (-(ε⁻¹ + (-5 / (9 * ε))) / 2)) :=
    ((tendsto_const_nhds.add (tendsto_lambdaDiff_atTop_abs hε)).neg).div_const 2
  have hval : -(ε⁻¹ + (-5 / (9 * ε))) / 2 = -2 / (9 * ε) := by
    field_simp [hε.ne']
    ring
  rw [hval] at hlim
  simpa only [lambdaAc_re] using hlim

end SpectralLocalization

/-! ### 3. Eigenvectors `Q`, Invertibility, Non-Orthogonality, and Conjugation Symmetries -/

section Eigenvectors

/-- Indexed triple of eigenvalues `(λ_ac, λ_ac^*, λ_diff)` of `gradMatrix ε k`. -/
def gradMode (ε k : ℝ) (j : Fin 3) : ℂ :=
  match j with
  | 0 => lambdaAc ε k
  | 1 => lambdaAcConj ε k
  | 2 => (lambdaDiff ε k : ℂ)

/-- Definitional formula for `gradMode`. -/
theorem gradMode_def (ε k : ℝ) :
    gradMode ε k = fun j : Fin 3 ↦
      match j with
      | 0 => lambdaAc ε k
      | 1 => lambdaAcConj ε k
      | 2 => (lambdaDiff ε k : ℂ) := rfl

/-- Evaluation of `gradMode ε k` at index `0` (`λ_ac`). -/
@[simp, grind =]
theorem gradMode_zero (ε k : ℝ) : gradMode ε k 0 = lambdaAc ε k := rfl

/-- Evaluation of `gradMode ε k` at index `1` (`λ_ac^*`). -/
@[simp, grind =]
theorem gradMode_one (ε k : ℝ) : gradMode ε k 1 = lambdaAcConj ε k := rfl

/-- Evaluation of `gradMode ε k` at index `2` (`λ_diff`). -/
@[simp, grind =]
theorem gradMode_two (ε k : ℝ) : gradMode ε k 2 = (lambdaDiff ε k : ℂ) := rfl

/-- `gradMode` is even in the wave number `k`. -/
theorem gradMode_neg_k (ε k : ℝ) (j : Fin 3) : gradMode ε (-k) j = gradMode ε k j := by
  fin_cases j <;> simp [lambdaAc_neg_k, lambdaAcConj_neg_k, lambdaDiff_neg_k]

/-- For `0 < ε` and `k ≠ 0`, the three indexed eigenvalues `gradMode ε k` are pairwise
distinct. -/
theorem gradMode_injective {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    Function.Injective (gradMode ε k) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij (lambdaAc_ne_lambdaAcConj hε hk)
  · exact absurd hij (lambdaAc_ne_lambdaDiff hε hk)
  · exact absurd hij.symm (lambdaAc_ne_lambdaAcConj hε hk)
  · rfl
  · exact absurd hij (lambdaAcConj_ne_lambdaDiff hε hk)
  · exact absurd hij.symm (lambdaAc_ne_lambdaDiff hε hk)
  · exact absurd hij.symm (lambdaAcConj_ne_lambdaDiff hε hk)
  · rfl

/-- For `0 < ε`, every mode `gradMode ε k j` is a root of `gradCharPoly ε k`. -/
theorem aeval_gradCharPoly_gradMode {ε : ℝ} (hε : 0 < ε) (k : ℝ) (j : Fin 3) :
    aeval (gradMode ε k j) (gradCharPoly ε k) = 0 := by
  fin_cases j
  · exact aeval_gradCharPoly_lambdaAc hε k
  · exact aeval_gradCharPoly_lambdaAcConj hε k
  · exact aeval_gradCharPoly_lambdaDiff hε k

/-- For `0 < ε`, every mode `gradMode ε k j` is a root of `gradCharFun ε k`. -/
theorem gradCharFun_gradMode {ε : ℝ} (hε : 0 < ε) (k : ℝ) (j : Fin 3) :
    gradCharFun ε k (gradMode ε k j) = 0 := by
  rw [gradCharFun_eq_neg_aeval, aeval_gradCharPoly_gradMode hε k j, neg_zero]

/-- Eigenvector coefficient `a_j = λ_j / k`. -/
def eigCoeffA (ε k : ℝ) (j : Fin 3) : ℂ :=
  gradMode ε k j / (k : ℂ)

/-- Definitional formula for `eigCoeffA`. -/
theorem eigCoeffA_def (ε k : ℝ) (j : Fin 3) :
    eigCoeffA ε k j = gradMode ε k j / (k : ℂ) := rfl

/-- Evaluation of `eigCoeffA`. -/
@[simp, grind =]
theorem eigCoeffA_apply (ε k : ℝ) (j : Fin 3) :
    eigCoeffA ε k j = gradMode ε k j / (k : ℂ) := rfl

/-- Eigenvector coefficient `b_j = (3 / (4 ε k)) (1 + ε λ_j)`. -/
def eigCoeffB (ε k : ℝ) (j : Fin 3) : ℂ :=
  (3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j)

/-- Definitional formula for `eigCoeffB`. -/
theorem eigCoeffB_def (ε k : ℝ) (j : Fin 3) :
    eigCoeffB ε k j = (3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j) :=
  rfl

/-- Evaluation of `eigCoeffB`. -/
@[simp, grind =]
theorem eigCoeffB_apply (ε k : ℝ) (j : Fin 3) :
    eigCoeffB ε k j = (3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j) :=
  rfl

/-- Explicit eigenvector column `(-1 - a_j b_j, i b_j, 1)` of `gradMatrix ε k` associated to
`gradMode ε k j`. -/
def eigVec (ε k : ℝ) (j : Fin 3) : Fin 3 → ℂ :=
  fun i ↦
    match i with
    | 0 => -1 - eigCoeffA ε k j * eigCoeffB ε k j
    | 1 => Complex.I * eigCoeffB ε k j
    | 2 => 1

/-- Definitional formula for `eigVec`. -/
theorem eigVec_def (ε k : ℝ) (j : Fin 3) :
    eigVec ε k j = fun i : Fin 3 ↦
      match i with
      | 0 => -1 - eigCoeffA ε k j * eigCoeffB ε k j
      | 1 => Complex.I * eigCoeffB ε k j
      | 2 => 1 := rfl

/-- Entrywise evaluation of `eigVec`. -/
@[simp, grind =]
theorem eigVec_apply (ε k : ℝ) (j i : Fin 3) :
    eigVec ε k j i =
      match i with
      | 0 => -1 - eigCoeffA ε k j * eigCoeffB ε k j
      | 1 => Complex.I * eigCoeffB ε k j
      | 2 => 1 := rfl

/-- Entrywise evaluation of `eigVec` at index `0`. -/
theorem eigVec_zero (ε k : ℝ) (j : Fin 3) :
    eigVec ε k j 0 = -1 - eigCoeffA ε k j * eigCoeffB ε k j := rfl

/-- Entrywise evaluation of `eigVec` at index `1`. -/
theorem eigVec_one (ε k : ℝ) (j : Fin 3) :
    eigVec ε k j 1 = Complex.I * eigCoeffB ε k j := rfl

/-- Entrywise evaluation of `eigVec` at index `2`. -/
theorem eigVec_two (ε k : ℝ) (j : Fin 3) : eigVec ε k j 2 = 1 := rfl

/-- The `3 × 3` eigenvector matrix `Q` whose `j`-th column is `eigVec ε k j`. -/
def eigMatrix (ε k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ eigVec ε k j i

/-- Definitional formula for `eigMatrix`. -/
theorem eigMatrix_def (ε k : ℝ) :
    eigMatrix ε k = Matrix.of fun i j ↦ eigVec ε k j i := rfl

/-- Entrywise evaluation of `eigMatrix`. -/
@[simp, grind =]
theorem eigMatrix_apply (ε k : ℝ) (i j : Fin 3) :
    eigMatrix ε k i j = eigVec ε k j i := rfl

/-- Eigenvalue equation `gradMatrix ε k *ᵥ eigVec ε k j = gradMode ε k j • eigVec ε k j` for
`0 < ε`, `k ≠ 0`, and every mode `j : Fin 3`. -/
theorem gradMatrix_mulVec_eigVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (j : Fin 3) :
    gradMatrix ε k *ᵥ eigVec ε k j = gradMode ε k j • eigVec ε k j := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hroot : (ε : ℂ) * gradMode ε k j ^ 3 + gradMode ε k j ^ 2 +
      3 * (ε : ℂ) * (k : ℂ) ^ 2 * gradMode ε k j + (5 / 3 : ℂ) * (k : ℂ) ^ 2 = 0 := by
    have ha := aeval_gradCharPoly_gradMode hε k j
    rw [gradCharPoly_def] at ha
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at ha
    push_cast at ha
    have hmul : (ε : ℂ) * (gradMode ε k j ^ 3 + (ε : ℂ)⁻¹ * gradMode ε k j ^ 2 +
        3 * (k : ℂ) ^ 2 * gradMode ε k j + (5 / 3 : ℂ) * (k : ℂ) ^ 2 * (ε : ℂ)⁻¹) = 0 := by
      rw [ha, mul_zero]
    have hε_inv : (ε : ℂ) * (ε : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hεC
    linear_combination hmul - (gradMode ε k j ^ 2 + (5 / 3 : ℂ) * (k : ℂ) ^ 2) * hε_inv
  have h0 : (gradMatrix ε k *ᵥ eigVec ε k j) 0 = (gradMode ε k j • eigVec ε k j) 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gradMatrix_apply, eigVec_zero,
      eigVec_one, eigVec_two, eigCoeffA_apply, eigCoeffB_apply, Pi.smul_apply, smul_eq_mul,
      zero_mul, add_zero, zero_add]
    have hI : -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * (Complex.I *
        ((3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j))) =
        5 * (1 + (ε : ℂ) * gradMode ε k j) / (4 * (ε : ℂ)) := by
      have hI2 : -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * (Complex.I *
          ((3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j))) =
          (5 / 3 : ℂ) * (k : ℂ) *
            ((3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j)) := by
        linear_combination -(5 / 3 : ℂ) * (k : ℂ) *
          ((3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j)) * Complex.I_sq
      rw [hI2]
      field_simp [hεC, hkC]
    rw [hI]
    field_simp [hεC, hkC]
    linear_combination 3 * hroot
  have h1 : (gradMatrix ε k *ᵥ eigVec ε k j) 1 = (gradMode ε k j • eigVec ε k j) 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gradMatrix_apply, eigVec_zero,
      eigVec_one, eigVec_two, eigCoeffA_apply, eigCoeffB_apply, Pi.smul_apply, smul_eq_mul,
      zero_mul, add_zero]
    field_simp [hεC, hkC]
    ring
  have h2 : (gradMatrix ε k *ᵥ eigVec ε k j) 2 = (gradMode ε k j • eigVec ε k j) 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gradMatrix_apply, eigVec_zero,
      eigVec_one, eigVec_two, eigCoeffA_apply, eigCoeffB_apply, Pi.smul_apply, smul_eq_mul,
      zero_mul, zero_add]
    have hI : -((4 / 3 : ℂ) * Complex.I * (k : ℂ)) * (Complex.I *
        ((3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j))) =
        (1 + (ε : ℂ) * gradMode ε k j) / (ε : ℂ) := by
      have hI2 : -((4 / 3 : ℂ) * Complex.I * (k : ℂ)) * (Complex.I *
          ((3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j))) =
          (4 / 3 : ℂ) * (k : ℂ) *
            ((3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j)) := by
        linear_combination -(4 / 3 : ℂ) * (k : ℂ) *
          ((3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * gradMode ε k j)) * Complex.I_sq
      rw [hI2]
      field_simp [hεC, hkC]
    rw [hI]
    push_cast
    field_simp [hεC]
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Diagonalization identity `L_k * Q = Q * diag(λ)` for `0 < ε` and `k ≠ 0`. -/
theorem gradMatrix_mul_eigMatrix {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    gradMatrix ε k * eigMatrix ε k = eigMatrix ε k * Matrix.diagonal (gradMode ε k) := by
  ext i j
  have hmv := congrFun (gradMatrix_mulVec_eigVec hε hk j) i
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, eigMatrix_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.smul_apply, smul_eq_mul, mul_comm (gradMode ε k j)] using hmv

/-- Explicit Vandermonde determinant formula for `eigMatrix ε k` when `ε ≠ 0` and `k ≠ 0`. -/
theorem det_eigMatrix_eq {ε k : ℝ} (hε : ε ≠ 0) (hk : k ≠ 0) :
    (eigMatrix ε k).det =
      Complex.I * (9 / (16 * (k : ℂ) ^ 3)) *
        (gradMode ε k 0 - gradMode ε k 1) *
        (gradMode ε k 1 - gradMode ε k 2) *
        (gradMode ε k 2 - gradMode ε k 0) := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [Matrix.det_fin_three]
  simp only [eigMatrix_apply, eigVec_apply, eigCoeffA_apply, eigCoeffB_apply]
  field_simp [hεC, hkC]
  ring

/-- For `0 < ε` and `k ≠ 0`, the eigenvector matrix `eigMatrix ε k` has nonzero determinant. -/
theorem det_eigMatrix_ne_zero {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    (eigMatrix ε k).det ≠ 0 := by
  rw [det_eigMatrix_eq hε.ne' hk]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have h01 : gradMode ε k 0 - gradMode ε k 1 ≠ 0 :=
    sub_ne_zero.mpr (lambdaAc_ne_lambdaAcConj hε hk)
  have h12 : gradMode ε k 1 - gradMode ε k 2 ≠ 0 :=
    sub_ne_zero.mpr (lambdaAcConj_ne_lambdaDiff hε hk)
  have h20 : gradMode ε k 2 - gradMode ε k 0 ≠ 0 :=
    sub_ne_zero.mpr (lambdaAc_ne_lambdaDiff hε hk).symm
  have hfrac : (9 : ℂ) / (16 * (k : ℂ) ^ 3) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hkC))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hfrac) h01) h12) h20

/-- For `0 < ε` and `k ≠ 0`, the eigenvector matrix `eigMatrix ε k` is a unit (invertible). -/
theorem isUnit_eigMatrix {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) : IsUnit (eigMatrix ε k) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_eigMatrix_ne_zero hε hk))

/-- For `0 < ε` and `k ≠ 0`, the three eigenvectors `eigVec ε k` are linearly independent over
`ℂ`. -/
theorem linearIndependent_eigVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    LinearIndependent ℂ (eigVec ε k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hmul : eigMatrix ε k *ᵥ c = 0 := by
    ext i
    have hi := congrFun hc i
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, eigMatrix_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm (c _)] using hi
  have hunit := isUnit_eigMatrix hε hk
  have hdet_unit : IsUnit (eigMatrix ε k).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hc0 : c = 0 := by
    calc
      c = (eigMatrix ε k)⁻¹ *ᵥ (eigMatrix ε k *ᵥ c) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact congrFun hc0 j

/-- For `0 < ε` and `k ≠ 0`, the eigenvectors `eigVec ε k` are not pairwise orthogonal with
respect to the standard Hermitian inner product on `ℂ³`, because `gradMatrix ε k` is non-normal. -/
theorem eigVec_not_pairwise_orthogonal {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    ¬ (∀ i j : Fin 3, i ≠ j →
      ∑ m : Fin 3, starRingEnd ℂ (eigVec ε k i m) * eigVec ε k j m = 0) := by
  intro horth
  let Q := eigMatrix ε k
  let D := Matrix.diagonal (gradMode ε k)
  let d : Fin 3 → ℂ := fun i ↦ ∑ m : Fin 3, starRingEnd ℂ (eigVec ε k i m) * eigVec ε k i m
  have hd_re : ∀ i : Fin 3, 1 ≤ (d i).re := by
    intro i
    simp only [d, Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, neg_mul, sub_neg_eq_add]
    have h2 : (eigVec ε k i 2).re * (eigVec ε k i 2).re +
        (eigVec ε k i 2).im * (eigVec ε k i 2).im = 1 := by
      simp [eigVec_apply]
    nlinarith [mul_self_nonneg (eigVec ε k i 0).re, mul_self_nonneg (eigVec ε k i 0).im,
      mul_self_nonneg (eigVec ε k i 1).re, mul_self_nonneg (eigVec ε k i 1).im]
  have hd_im : ∀ i : Fin 3, (d i).im = 0 := by
    intro i
    simp only [d, Fin.sum_univ_three, Complex.add_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hd_star : ∀ i : Fin 3, starRingEnd ℂ (d i) = d i := by
    intro i
    apply Complex.ext
    · rw [Complex.conj_re]
    · rw [Complex.conj_im, hd_im i, neg_zero]
  have hd_ne : ∀ i : Fin 3, d i ≠ 0 := by
    intro i hi
    have hre := congrArg Complex.re hi
    rw [Complex.zero_re] at hre
    linarith [hd_re i]
  have hQQ : Qᴴ * Q = Matrix.diagonal d := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q, eigMatrix_apply, Complex.star_def,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp only [hij, ↓reduceIte]
      exact horth i j hij
  let Ninv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i ↦ (d i)⁻¹)
  have hNNinv : Matrix.diagonal d * Ninv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Ninv, mul_inv_cancel₀ (hd_ne i)]
    · simp [Ninv, hij]
  have hNinvH : Ninvᴴ = Ninv := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Ninv, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte,
        Complex.star_def, map_inv₀, hd_star i]
    · simp [Ninv, hij, Ne.symm hij]
  have hQinv : Q * Ninv * Qᴴ = 1 := by
    have hmul : (Q * Ninv * Qᴴ) * Q = 1 * Q := by
      calc
        (Q * Ninv * Qᴴ) * Q = Q * Ninv * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
        _ = Q * (Ninv * Matrix.diagonal d) := by rw [hQQ, Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal d * Ninv) := by
          congr 1
          ext i j
          by_cases hij : i = j <;> simp [Ninv, hij, mul_comm]
        _ = 1 * Q := by rw [hNNinv, Matrix.mul_one, Matrix.one_mul]
    exact (isUnit_eigMatrix hε hk).mul_right_cancel hmul
  have hL : gradMatrix ε k = Q * D * Ninv * Qᴴ := by
    calc
      gradMatrix ε k = gradMatrix ε k * 1 := (Matrix.mul_one _).symm
      _ = gradMatrix ε k * (Q * Ninv * Qᴴ) := by rw [hQinv]
      _ = (gradMatrix ε k * Q) * Ninv * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * D * Ninv * Qᴴ := by rw [gradMatrix_mul_eigMatrix hε hk]
  have hLH : (gradMatrix ε k)ᴴ = Q * Ninv * Dᴴ * Qᴴ := by
    rw [hL]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hNinvH,
      Matrix.mul_assoc]
  have hLLH : gradMatrix ε k * (gradMatrix ε k)ᴴ = Q * (D * Ninv * Dᴴ) * Qᴴ := by
    calc
      gradMatrix ε k * (gradMatrix ε k)ᴴ
          = (Q * D * Ninv * Qᴴ) * (Q * Ninv * Dᴴ * Qᴴ) := by rw [hLH, hL]
      _ = Q * D * Ninv * (Qᴴ * Q) * Ninv * Dᴴ * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * D * Ninv * Matrix.diagonal d * Ninv * Dᴴ * Qᴴ := by rw [hQQ]
      _ = Q * D * Ninv * (Matrix.diagonal d * Ninv) * Dᴴ * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (D * Ninv * Dᴴ) * Qᴴ := by rw [hNNinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hLHL : (gradMatrix ε k)ᴴ * gradMatrix ε k = Q * (Ninv * Dᴴ * D) * Qᴴ := by
    calc
      (gradMatrix ε k)ᴴ * gradMatrix ε k
          = (Q * Ninv * Dᴴ * Qᴴ) * (Q * D * Ninv * Qᴴ) := by rw [hLH, hL]
      _ = Q * Ninv * Dᴴ * (Qᴴ * Q) * D * Ninv * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * Ninv * Dᴴ * (Matrix.diagonal d * D * Ninv) * Qᴴ := by
        rw [hQQ]; simp only [Matrix.mul_assoc]
      _ = Q * Ninv * Dᴴ * (D * (Matrix.diagonal d * Ninv)) * Qᴴ := by
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [D, Ninv, hij, mul_assoc, mul_left_comm]
      _ = Q * (Ninv * Dᴴ * D) * Qᴴ := by rw [hNNinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDH : Dᴴ = Matrix.diagonal (fun i ↦ star (gradMode ε k i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hdiag_comm : D * Ninv * Dᴴ = Ninv * Dᴴ * D := by
    rw [hDH]
    simp only [D, Ninv, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    ring
  have hnorm : gradMatrix ε k * (gradMatrix ε k)ᴴ = (gradMatrix ε k)ᴴ * gradMatrix ε k := by
    rw [hLLH, hLHL, hdiag_comm]
  exact gradMatrix_non_normal hk hnorm

/-- For `0 < ε` and `k ≠ 0`, the fast-mode constitutive coefficient `eigCoeffB ε k 2` (`b_3`) is
nonzero. -/
theorem eigCoeffB_two_ne_zero {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    eigCoeffB ε k 2 ≠ 0 := by
  rw [eigCoeffB_apply, gradMode_two]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hfrac : (3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) hεC) hkC)
  have hadd : (1 + (ε : ℂ) * (lambdaDiff ε k : ℂ)) ≠ 0 := by
    have hpos := one_add_mul_lambdaDiff_pos hε hk
    exact_mod_cast hpos.ne'
  exact mul_ne_zero hfrac hadd

/-- For `0 < ε` and `k ≠ 0`, the fast-mode pressure coefficient `1 + eigCoeffA ε k 2 *
eigCoeffB ε k 2` (`1 + a_3 b_3`) is nonzero. -/
theorem one_add_eigCoeffA_mul_eigCoeffB_two_ne_zero {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    1 + eigCoeffA ε k 2 * eigCoeffB ε k 2 ≠ 0 := by
  have hmv := congrFun (gradMatrix_mulVec_eigVec hε hk 2) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gradMatrix_apply, eigVec_apply,
    gradMode_two, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, zero_add] at hmv
  have hL : -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * (Complex.I * eigCoeffB ε k 2) =
      (5 / 3 : ℂ) * (k : ℂ) * eigCoeffB ε k 2 := by
    linear_combination -(5 / 3 : ℂ) * (k : ℂ) * eigCoeffB ε k 2 * Complex.I_sq
  have hR : (lambdaDiff ε k : ℂ) * (-1 - eigCoeffA ε k 2 * eigCoeffB ε k 2) =
      -(lambdaDiff ε k : ℂ) * (1 + eigCoeffA ε k 2 * eigCoeffB ε k 2) := by
    ring
  rw [hL, hR] at hmv
  intro h0
  rw [h0, mul_zero] at hmv
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hb : eigCoeffB ε k 2 ≠ 0 := eigCoeffB_two_ne_zero hε hk
  have hne : (5 / 3 : ℂ) * (k : ℂ) * eigCoeffB ε k 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hkC) hb
  exact hne hmv

private lemma eigCoeffA_two_conj (ε k : ℝ) :
    star (eigCoeffA ε k 2) = -eigCoeffA ε (-k) 2 := by
  simp only [eigCoeffA_apply, gradMode_two, Complex.star_def, map_div₀, Complex.conj_ofReal,
    lambdaDiff_neg_k, Complex.ofReal_neg, div_neg, neg_neg]

private lemma eigCoeffB_two_conj (ε k : ℝ) :
    star (eigCoeffB ε k 2) = -eigCoeffB ε (-k) 2 := by
  simp only [eigCoeffB_apply, gradMode_two, Complex.star_def, map_mul, map_div₀, map_add,
    map_one, map_ofNat, Complex.conj_ofReal, lambdaDiff_neg_k, Complex.ofReal_neg]
  ring

private lemma eigCoeffA_zero_conj (ε k : ℝ) :
    star (eigCoeffA ε k 0) = -eigCoeffA ε (-k) 1 := by
  simp only [eigCoeffA_apply, gradMode_zero, gradMode_one, Complex.star_def, map_div₀,
    Complex.conj_ofReal, ← lambdaAcConj_def, lambdaAcConj_neg_k, Complex.ofReal_neg, div_neg,
    neg_neg]

private lemma eigCoeffB_zero_conj (ε k : ℝ) :
    star (eigCoeffB ε k 0) = -eigCoeffB ε (-k) 1 := by
  simp only [eigCoeffB_apply, gradMode_zero, gradMode_one, Complex.star_def, map_mul, map_div₀,
    map_add, map_one, map_ofNat, Complex.conj_ofReal, ← lambdaAcConj_def, lambdaAcConj_neg_k,
    Complex.ofReal_neg]
  ring

/-- Conjugation symmetry of the diffusion eigenvector: `star (eigVec ε k 2 i) = eigVec ε (-k) 2 i`
for all `ε, k : ℝ` and `i : Fin 3`. -/
theorem eigVec_two_conj_symm (ε k : ℝ) (i : Fin 3) :
    star (eigVec ε k 2 i) = eigVec ε (-k) 2 i := by
  have h0 : star (eigVec ε k 2 0) = eigVec ε (-k) 2 0 := by
    rw [eigVec_zero, eigVec_zero, star_sub, star_neg, star_one, star_mul, eigCoeffA_two_conj,
      eigCoeffB_two_conj]
    ring
  have h1 : star (eigVec ε k 2 1) = eigVec ε (-k) 2 1 := by
    rw [eigVec_one, eigVec_one, star_mul, show star Complex.I = -Complex.I by simp,
      eigCoeffB_two_conj]
    ring
  have h2 : star (eigVec ε k 2 2) = eigVec ε (-k) 2 2 := by
    rw [eigVec_two, eigVec_two, star_one]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Conjugation symmetry swapping the acoustic eigenvectors:
`star (eigVec ε k 0 i) = eigVec ε (-k) 1 i` for all `ε, k : ℝ` and `i : Fin 3`. -/
theorem eigVec_zero_conj_symm (ε k : ℝ) (i : Fin 3) :
    star (eigVec ε k 0 i) = eigVec ε (-k) 1 i := by
  have h0 : star (eigVec ε k 0 0) = eigVec ε (-k) 1 0 := by
    rw [eigVec_zero, eigVec_zero, star_sub, star_neg, star_one, star_mul, eigCoeffA_zero_conj,
      eigCoeffB_zero_conj]
    ring
  have h1 : star (eigVec ε k 0 1) = eigVec ε (-k) 1 1 := by
    rw [eigVec_one, eigVec_one, star_mul, show star Complex.I = -Complex.I by simp,
      eigCoeffB_zero_conj]
    ring
  have h2 : star (eigVec ε k 0 2) = eigVec ε (-k) 1 2 := by
    rw [eigVec_two, eigVec_two, star_one]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Conjugation symmetry swapping the conjugate acoustic eigenvector back:
`star (eigVec ε k 1 i) = eigVec ε (-k) 0 i` for all `ε, k : ℝ` and `i : Fin 3`. -/
theorem eigVec_one_conj_symm (ε k : ℝ) (i : Fin 3) :
    star (eigVec ε k 1 i) = eigVec ε (-k) 0 i := by
  have h := congrArg star (eigVec_zero_conj_symm ε (-k) i)
  rw [neg_neg, star_star] at h
  exact h.symm

end Eigenvectors

end Papers.arxiv_2508_17370

end
