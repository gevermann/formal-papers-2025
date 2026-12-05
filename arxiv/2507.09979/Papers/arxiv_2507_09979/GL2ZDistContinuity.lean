module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2ZDistribution

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Linearity, Continuity, and Non-Vanishing of the $\mathrm{GL}_2(\mathbb{Z})$-Invariant Distribution

This module establishes the analytical foundations for Lemma 3.1 (Part 2, `\label{SphVect2}`) from
Section 3 of Anton A. Gerasimov, Dmitry R. Lebedev, and Sergey V. Oblezin,
*Global $\mathrm{GL}_2$ Hecke-Baxter operator* (`arXiv:2507.09979v2`): vector-space closure of
`IsInPrincipalSeries γ₁ γ₂`, $\mathbb{C}$-linearity of `gl2ZDist γ₁ γ₂`, the $O_2(\mathbb{R})$
supremum-norm continuity bound, the Iwasawa $O_2(\mathbb{R})$ factor and projective cusp coordinate
`uCoord`, cusp cutoff test functions `cuspBump`, and non-vanishing of `gl2ZDist γ₁ γ₂` for every
`1 < (γ₁ - γ₂).im`. All declarations are verified under standard Lean axioms.

## Main declarations

- `HeckeBaxter.isInPrincipalSeries_add`, `HeckeBaxter.isInPrincipalSeries_smul`: vector-space
  closure of `IsInPrincipalSeries γ₁ γ₂`.
- `HeckeBaxter.gl2ZDist_add`, `HeckeBaxter.gl2ZDist_smul`: $\mathbb{C}$-linearity of
  `gl2ZDist γ₁ γ₂` on principal series vectors (with `1 < (γ₁ - γ₂).im` for additivity).
- `HeckeBaxter.gl2ZDist_o2_bound`: $O_2(\mathbb{R})$ supremum-norm continuity bound for
  `gl2ZDist γ₁ γ₂` when `1 < (γ₁ - γ₂).im`.
- `HeckeBaxter.iwasawaO2`, `HeckeBaxter.rowNorm`, `HeckeBaxter.uCoord`, `HeckeBaxter.flatBump`,
  `HeckeBaxter.cuspBump`: Iwasawa $O_2(\mathbb{R})$ projection, projective cusp coordinate, and
  cusp cutoff test vectors.
- `HeckeBaxter.tendsto_gl2ZDist_cuspBump`, `HeckeBaxter.gl2ZDist_ne_zero_of_im_gt_one`: cusp
  limit and non-vanishing of `gl2ZDist γ₁ γ₂` for `1 < (γ₁ - γ₂).im`.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 3, Lemma 3.1 Part 2 (`HBGL2Qv2.tex:1119-1142`, `\label{SphVect2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix MeasureTheory
open scoped Papers.arxiv_2507_09979.HeckeBaxter

/-! ### 1. Basic `O₂(ℝ)` / Iwasawa helpers and `gl2ZDist` linearity/continuity bounds -/

/-- Continuity of the `(i, j)` matrix entry projection on `GL (Fin 2) ℝ`. -/
theorem gl2R_entry_continuous (i j : Fin 2) :
    Continuous (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
  have hval : Continuous (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) :=
    Units.continuous_val
  exact (continuous_apply j).comp ((continuous_apply i).comp hval)

/-- Row orthonormality identities for an element of `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem orthogonal_entries {k : Matrix (Fin 2) (Fin 2) ℝ}
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    k 0 0 ^ 2 + k 0 1 ^ 2 = 1 ∧
      k 1 0 ^ 2 + k 1 1 ^ 2 = 1 ∧
      k 0 0 * k 1 0 + k 0 1 * k 1 1 = 0 := by
  have h1 : k * k.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hk
  have e00 : (k * k.transpose) 0 0 = 1 := by rw [h1]; rfl
  have e11 : (k * k.transpose) 1 1 = 1 := by rw [h1]; rfl
  have e01 : (k * k.transpose) 0 1 = 0 := by rw [h1]; rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at e00 e11 e01
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private def rotMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (a ^ 2 + b ^ 2))⁻¹ • Matrix.of ![![a, b], ![-b, a]]

private lemma rotMatrix_mem_orthogonalGroup {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    rotMatrix a b ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
  have hr : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp
  · simp [hr]
  · ring
  · ring
  · simp [hr]; ring

/-- Lift of an orthogonal matrix `k ∈ O₂(ℝ)` to `GL (Fin 2) ℝ`. -/
def orthogonalGL2R (k : Matrix (Fin 2) (Fin 2) ℝ)
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : GL (Fin 2) ℝ :=
  ⟨k, k.transpose,
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hk,
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hk⟩

/-- Matrix coercion of `orthogonalGL2R`. -/
@[simp] theorem orthogonalGL2R_coe (k : Matrix (Fin 2) (Fin 2) ℝ)
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    (orthogonalGL2R k hk : Matrix (Fin 2) (Fin 2) ℝ) = k := by rfl

/-- Inverse matrix coercion of `orthogonalGL2R`. -/
theorem orthogonalGL2R_inv_coe (k : Matrix (Fin 2) (Fin 2) ℝ)
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    (((orthogonalGL2R k hk)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = k.transpose := by rfl

/-- Positivity of the first-row squared Euclidean norm for any `g : GL (Fin 2) ℝ`. -/
theorem row_sq_sum_pos (g : GL (Fin 2) ℝ) :
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 := by
  by_contra hle
  have ha : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 :=
    by nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
      sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)]
  have hb : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 :=
    by nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
      sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)]
  apply g.det_ne_zero
  change (g : Matrix (Fin 2) (Fin 2) ℝ).det = 0
  rw [Matrix.det_fin_two, ha, hb, zero_mul, zero_mul, sub_zero]

/-- The Iwasawa $O_2(\mathbb{R})$ factor aligning the first row of `g : GL (Fin 2) ℝ` along
`(1, 0)`. -/
def iwasawaO2 (g : GL (Fin 2) ℝ) : GL (Fin 2) ℝ :=
  orthogonalGL2R
    (rotMatrix ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1))
    (rotMatrix_mem_orthogonalGroup (row_sq_sum_pos g))

/-- Membership of `iwasawaO2 g` in `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem iwasawaO2_mem (g : GL (Fin 2) ℝ) :
    (iwasawaO2 g : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  rotMatrix_mem_orthogonalGroup (row_sq_sum_pos g)

/-- Factorization of a principal series vector `F` via `sphericalInduced` and `F (iwasawaO2 g)`. -/
theorem eq_sphericalInduced_mul_iwasawaO2 (γ₁ γ₂ : ℂ) {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsInPrincipalSeries γ₁ γ₂ F) (g : GL (Fin 2) ℝ) :
    F g = sphericalInduced γ₁ γ₂ g * F (iwasawaO2 g) := by
  set a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set k : GL (Fin 2) ℝ := iwasawaO2 g
  set b₀ : GL (Fin 2) ℝ := g * k⁻¹
  have hk_orth := iwasawaO2_mem g
  have hk_inv : ((k⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (rotMatrix a b).transpose := rfl
  have hb01 : (b₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    simp only [b₀, Matrix.GeneralLinearGroup.coe_mul, hk_inv, rotMatrix, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue]
    change a * ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * -b) +
      b * ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * a) = 0
    ring
  have hg_eq : g = b₀ * k := by simp [b₀]
  have hSg : sphericalInduced γ₁ γ₂ g = borelChar γ₁ γ₂ b₀ := by
    rw [hg_eq, sphericalInduced_mul_orthogonal γ₁ γ₂ b₀ k hk_orth]
    nth_rw 1 [← mul_one b₀]
    rw [isInPrincipalSeries_sphericalInduced γ₁ γ₂ b₀ hb01 1, sphericalInduced_one, mul_one]
  conv_lhs => rw [hg_eq]
  rw [hF b₀ hb01 k, ← hSg]

/-- Explicit norm formula for `sphericalInduced γ₁ γ₂ g`. -/
theorem norm_sphericalInduced (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    ‖sphericalInduced γ₁ γ₂ g‖ =
      |(g : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (1 / 2 - γ₂.im) *
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) ^ (-(1 + (γ₁ - γ₂).im) / 2) := by
  have hdet_pos : (0 : ℝ) < |(g : Matrix (Fin 2) (Fin 2) ℝ).det| := abs_pos.mpr g.det_ne_zero
  rw [sphericalInduced_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hdet_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos (row_sq_sum_pos g)]
  have hre1 : (Complex.I * γ₂ + 1 / 2).re = 1 / 2 - γ₂.im := by simp; ring
  have hre2 : ((Complex.I * (γ₁ - γ₂) - 1) / 2).re = -(1 + (γ₁ - γ₂).im) / 2 := by
    simp only [Complex.div_ofNat, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, zero_sub, Complex.one_re]
    ring
  rw [hre1, hre2]

/-- Continuity of `sphericalInduced γ₁ γ₂` on `GL (Fin 2) ℝ`. -/
theorem continuous_sphericalInduced (γ₁ γ₂ : ℂ) : Continuous (sphericalInduced γ₁ γ₂) := by
  have hdet_r : Continuous (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ).det) := by
    simp_rw [Matrix.det_fin_two]
    exact ((gl2R_entry_continuous 0 0).mul (gl2R_entry_continuous 1 1)).sub
      ((gl2R_entry_continuous 0 1).mul (gl2R_entry_continuous 1 0))
  have hdet := Complex.continuous_ofReal.comp (continuous_abs.comp hdet_r)
  have hrow := Complex.continuous_ofReal.comp
    (((gl2R_entry_continuous 0 0).pow 2).add ((gl2R_entry_continuous 0 1).pow 2))
  exact (hdet.cpow continuous_const fun g ↦
      Complex.ofReal_mem_slitPlane.mpr (abs_pos.mpr g.det_ne_zero)).mul
    (hrow.cpow continuous_const fun g ↦ Complex.ofReal_mem_slitPlane.mpr (row_sq_sum_pos g))

/-- The swap element `w₀ = [[0, 1], [1, 0]]` belongs to `O₂(ℝ)`. -/
theorem w0_mem_orthogonal :
    ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HeckeBaxter.swapGL2Z_coe, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

/-- Pointwise addition preserves `IsInPrincipalSeries γ₁ γ₂`. -/
theorem isInPrincipalSeries_add {γ₁ γ₂ : ℂ} {F₁ F₂ : GL (Fin 2) ℝ → ℂ}
    (hF₁ : IsInPrincipalSeries γ₁ γ₂ F₁) (hF₂ : IsInPrincipalSeries γ₁ γ₂ F₂) :
    IsInPrincipalSeries γ₁ γ₂ (F₁ + F₂) := fun b hb g ↦ by
  simp only [Pi.add_apply, hF₁ b hb g, hF₂ b hb g, mul_add]

/-- Pointwise scalar multiplication preserves `IsInPrincipalSeries γ₁ γ₂`. -/
theorem isInPrincipalSeries_smul {γ₁ γ₂ : ℂ} (a : ℂ) {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsInPrincipalSeries γ₁ γ₂ F) :
    IsInPrincipalSeries γ₁ γ₂ (a • F) := fun b hb g ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hF b hb g]
  ring

/-- Additivity of `gl2ZDist γ₁ γ₂` on continuous principal series vectors when
`1 < (γ₁ - γ₂).im`. -/
theorem gl2ZDist_add {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    {F₁ F₂ : GL (Fin 2) ℝ → ℂ}
    (hF₁_cont : Continuous F₁) (hF₁_ps : IsInPrincipalSeries γ₁ γ₂ F₁)
    (hF₂_cont : Continuous F₂) (hF₂_ps : IsInPrincipalSeries γ₁ γ₂ F₂) :
    gl2ZDist γ₁ γ₂ (F₁ + F₂) (isInPrincipalSeries_add hF₁_ps hF₂_ps) =
      gl2ZDist γ₁ γ₂ F₁ hF₁_ps + gl2ZDist γ₁ γ₂ F₂ hF₂_ps := by
  have hs₁ := summable_gl2ZDistTermQuot hγ hF₁_cont hF₁_ps
  have hs₂ := summable_gl2ZDistTermQuot hγ hF₂_cont hF₂_ps
  rw [gl2ZDist_def, gl2ZDist_def, gl2ZDist_def, ← hs₁.tsum_add hs₂]
  refine tsum_congr fun q ↦ ?_
  induction q using Quotient.inductionOn' with
  | h α => simp only [gl2ZDistTermQuot_mk, Pi.add_apply]

/-- `ℂ`-homogeneity of `gl2ZDist γ₁ γ₂` on principal series vectors. -/
theorem gl2ZDist_smul {γ₁ γ₂ : ℂ} (a : ℂ)
    {F : GL (Fin 2) ℝ → ℂ} (hF_ps : IsInPrincipalSeries γ₁ γ₂ F) :
    gl2ZDist γ₁ γ₂ (a • F) (isInPrincipalSeries_smul a hF_ps) =
      a * gl2ZDist γ₁ γ₂ F hF_ps := by
  rw [gl2ZDist_def, gl2ZDist_def, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  induction q using Quotient.inductionOn' with
  | h α => simp only [gl2ZDistTermQuot_mk, Pi.smul_apply, smul_eq_mul]

/-- Summability of primitive-pair norms for `1 < (γ₁ - γ₂).im`. -/
theorem summable_prim_norm {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) :
    Summable fun u : { u : PrimitivePair // u.1.2 ≠ 0 } ↦
      ((u.1.1.2 : ℝ) ^ 2 + (u.1.1.1 : ℝ) ^ 2) ^ (-(1 + (γ₁ - γ₂).im) / 2) := by
  set σ : ℝ := (γ₁ - γ₂).im
  have hγ' : 1 < (σ * Complex.I - (0 : ℂ)).im := by simpa [σ] using hγ
  have hsum_eis := Complex.reCLM.summable (summable_gl2EisensteinTerm (σ * Complex.I) 0 hγ' 1)
  have hinj : Function.Injective
      (fun u : { u : PrimitivePair // u.1.2 ≠ 0 } ↦
        (⟨u.1.1, (isPrimitiveRep_iff u.1.1.1 u.1.1.2).mpr u.1.2⟩ :
          { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 })) := fun _ _ h ↦ by
    ext1; exact Subtype.ext (congrArg Subtype.val h)
  refine (hsum_eis.comp_injective hinj).congr fun u ↦ ?_
  dsimp only [Function.comp_def]
  have hexp : (Complex.I * (σ * Complex.I - 0) - 1) / 2 = ((-(1 + σ) / 2 : ℝ) : ℂ) := by
    calc (Complex.I * (σ * Complex.I - 0) - 1) / 2
        = ((σ : ℂ) * (Complex.I * Complex.I) - 1) / 2 := by ring
      _ = (-(1 + (σ : ℂ))) / 2 := by rw [Complex.I_mul_I]; ring
      _ = ((-(1 + σ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hnn : 0 ≤ (u.1.1.2 : ℝ) ^ 2 + (u.1.1.1 : ℝ) ^ 2 := by positivity
  simp only [gl2EisensteinTerm_def, Matrix.GeneralLinearGroup.coe_one, Matrix.det_one, abs_one,
    Complex.ofReal_one, Complex.one_cpow, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne,
    Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, mul_one, mul_zero, add_zero,
    zero_add, hexp, ← Complex.ofReal_cpow hnn, Complex.reCLM_apply, Complex.ofReal_re]

/-- Norm identity relating `gl2ZDistTerm` coefficients and primitive-pair Euclidean norms. -/
theorem norm_gl2ZDistTerm_base (γ₁ γ₂ : ℂ) (m n : ℤ) (hn : n ≠ 0) :
    ‖((|(n : ℝ)| : ℝ) : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1)‖ *
        (1 + (-(m : ℝ) / n) ^ 2) ^ (-(1 + (γ₁ - γ₂).im) / 2) =
      ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) ^ (-(1 + (γ₁ - γ₂).im) / 2) := by
  set σ : ℝ := (γ₁ - γ₂).im
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr hnR
  have hre : (Complex.I * (γ₁ - γ₂) - 1).re = -(1 + σ) := by simp [σ]; ring
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hre]
  have hsq : |(n : ℝ)| ^ (-(1 + σ)) = ((n : ℝ) ^ 2) ^ (-(1 + σ) / 2) := by
    rw [← sq_abs, show |(n : ℝ)| ^ (2 : ℕ) = |(n : ℝ)| ^ (2 : ℝ) from
      (Real.rpow_natCast _ 2).symm, ← Real.rpow_mul hn_pos.le]
    ring_nf
  rw [hsq, ← Real.mul_rpow (sq_nonneg _) (by positivity)]
  congr 1; field_simp [hnR]

/-- Continuity bound for `gl2ZDist γ₁ γ₂` in terms of the `O₂(ℝ)` supremum norm when
`1 < (γ₁ - γ₂).im`. -/
theorem gl2ZDist_o2_bound {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : GL (Fin 2) ℝ → ℂ},
      Continuous F → ∀ (hF_ps : IsInPrincipalSeries γ₁ γ₂ F) (M : ℝ),
      (∀ k : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → ‖F k‖ ≤ M) →
      ‖gl2ZDist γ₁ γ₂ F hF_ps‖ ≤ C * M := by
  set σ : ℝ := (γ₁ - γ₂).im
  set S : ℝ := ∑' u : { u : PrimitivePair // u.1.2 ≠ 0 },
    ((u.1.1.2 : ℝ) ^ 2 + (u.1.1.1 : ℝ) ^ 2) ^ (-(1 + σ) / 2)
  have hS_sum := summable_prim_norm hγ
  have hS0 : 0 ≤ S := tsum_nonneg fun u ↦
    Real.rpow_nonneg (add_nonneg (sq_nonneg (u.1.1.2 : ℝ)) (sq_nonneg (u.1.1.1 : ℝ))) _
  refine ⟨1 + S, by linarith, fun {F} hF_cont hF_ps M hM ↦ ?_⟩
  have h_unip : ∀ x : ℝ, ‖F (unipotentGL2R x)‖ ≤ (1 + x ^ 2) ^ (-(1 + σ) / 2) * M := fun x ↦ by
    rw [eq_sphericalInduced_mul_iwasawaO2 γ₁ γ₂ hF_ps (unipotentGL2R x), norm_mul,
      norm_sphericalInduced, unipotentGL2R_coe, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      sub_zero, abs_one, Real.one_rpow, one_mul, one_pow]
    exact mul_le_mul_of_nonneg_left (hM _ (iwasawaO2_mem _)) (Real.rpow_nonneg (by positivity) _)
  have hterm_le : ∀ u : { u : PrimitivePair // u.1.2 ≠ 0 },
      ‖gl2ZDistTerm γ₁ γ₂ u.1.1.1 u.1.1.2 (fun x ↦ F (unipotentGL2R x))‖ ≤
        ((u.1.1.2 : ℝ) ^ 2 + (u.1.1.1 : ℝ) ^ 2) ^ (-(1 + σ) / 2) * M := fun u ↦ by
    rw [gl2ZDistTerm_def, norm_mul, ← norm_gl2ZDistTerm_base γ₁ γ₂ u.1.1.1 u.1.1.2 u.2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h_unip _) (norm_nonneg _)
  have hsum_term := (hS_sum.mul_right M).of_norm_bounded hterm_le
  rw [gl2ZDist_eq_cusp_add_tsum hγ hF_cont hF_ps]
  calc ‖F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z) +
        ∑' u : { u : PrimitivePair // u.1.2 ≠ 0 },
          gl2ZDistTerm γ₁ γ₂ u.1.1.1 u.1.1.2 (fun x ↦ F (unipotentGL2R x))‖
      ≤ ‖F (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z)‖ +
        ‖∑' u : { u : PrimitivePair // u.1.2 ≠ 0 },
          gl2ZDistTerm γ₁ γ₂ u.1.1.1 u.1.1.2 (fun x ↦ F (unipotentGL2R x))‖ := norm_add_le _ _
    _ ≤ M + ∑' u : { u : PrimitivePair // u.1.2 ≠ 0 },
          ‖gl2ZDistTerm γ₁ γ₂ u.1.1.1 u.1.1.2 (fun x ↦ F (unipotentGL2R x))‖ :=
        add_le_add (hM _ w0_mem_orthogonal) (norm_tsum_le_tsum_norm hsum_term.norm)
    _ ≤ M + ∑' u : { u : PrimitivePair // u.1.2 ≠ 0 },
          ((u.1.1.2 : ℝ) ^ 2 + (u.1.1.1 : ℝ) ^ 2) ^ (-(1 + σ) / 2) * M :=
        add_le_add le_rfl (Summable.tsum_le_tsum hterm_le hsum_term.norm (hS_sum.mul_right M))
    _ = (1 + S) * M := by rw [tsum_mul_right]; ring

/-! ### 2. Left-`B`-invariant projective coordinates and cusp bumps -/

/-- Upper-left entry of an invertible lower-triangular matrix `b ∈ B ⊂ GL₂(ℝ)` is nonzero. -/
theorem borel_zero_zero_ne_zero {b : GL (Fin 2) ℝ}
    (hb : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0) :
    (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := fun h0 ↦ b.det_ne_zero <| by
  change (b : Matrix (Fin 2) (Fin 2) ℝ).det = 0
  rw [Matrix.det_fin_two, h0, hb, zero_mul, zero_mul, sub_zero]

/-- Action of left multiplication by lower-triangular `b` on the first row of `g`. -/
theorem borel_mul_row0 {b : GL (Fin 2) ℝ}
    (hb : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0) (g : GL (Fin 2) ℝ) :
    ((b * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
      ((b * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
  rw [Matrix.GeneralLinearGroup.coe_mul]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb]

/-- Euclidean norm of the first row `(g 0 0, g 0 1)` of `g : GL (Fin 2) ℝ`. -/
def rowNorm (g : GL (Fin 2) ℝ) : ℝ :=
  Real.sqrt ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2)

/-- Defining equation for `rowNorm`. -/
theorem rowNorm_def (g : GL (Fin 2) ℝ) :
    rowNorm g = Real.sqrt ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) := by rfl

/-- Strict positivity of `rowNorm g` for `g : GL (Fin 2) ℝ`. -/
theorem rowNorm_pos (g : GL (Fin 2) ℝ) : 0 < rowNorm g :=
  Real.sqrt_pos.mpr (row_sq_sum_pos g)

/-- Continuity of `rowNorm` on `GL (Fin 2) ℝ`. -/
theorem continuous_rowNorm : Continuous rowNorm :=
  (((gl2R_entry_continuous 0 0).pow 2).add ((gl2R_entry_continuous 0 1).pow 2)).sqrt

/-- Scaling law of `rowNorm` under left multiplication by lower-triangular `b`. -/
theorem rowNorm_borel_mul {b : GL (Fin 2) ℝ}
    (hb : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0) (g : GL (Fin 2) ℝ) :
    rowNorm (b * g) = |(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| * rowNorm g := by
  obtain ⟨h00, h01⟩ := borel_mul_row0 hb g
  rw [rowNorm_def, h00, h01]
  have hsq : ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
      ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 =
      (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 *
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, rowNorm_def]

/-- `rowNorm` equals `1` on `O₂(ℝ)`. -/
theorem rowNorm_orthogonal {k : GL (Fin 2) ℝ}
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    rowNorm k = 1 := by
  rw [rowNorm_def, (orthogonal_entries hk).1, Real.sqrt_one]

/-- Projective distance-to-cusp coordinate `|g 0 0| / rowNorm g` on `B \ GL₂(ℝ)`. -/
def uCoord (g : GL (Fin 2) ℝ) : ℝ :=
  |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 0| / rowNorm g

/-- Defining equation for `uCoord`. -/
theorem uCoord_def (g : GL (Fin 2) ℝ) :
    uCoord g = |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 0| / rowNorm g := by rfl

/-- Continuity of `uCoord` on `GL (Fin 2) ℝ`. -/
theorem continuous_uCoord : Continuous uCoord :=
  (continuous_abs.comp (gl2R_entry_continuous 0 0)).div continuous_rowNorm
    fun g ↦ (rowNorm_pos g).ne'

/-- Nonnegativity of `uCoord`. -/
theorem uCoord_nonneg (g : GL (Fin 2) ℝ) : 0 ≤ uCoord g :=
  div_nonneg (abs_nonneg _) (rowNorm_pos g).le

/-- Left `B`-invariance of `uCoord`. -/
theorem uCoord_borel_mul {b : GL (Fin 2) ℝ}
    (hb : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0) (g : GL (Fin 2) ℝ) :
    uCoord (b * g) = uCoord g := by
  obtain ⟨h00, _⟩ := borel_mul_row0 hb g
  have hb00 : |(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| ≠ 0 :=
    abs_ne_zero.mpr (borel_zero_zero_ne_zero hb)
  rw [uCoord_def, h00, abs_mul, rowNorm_borel_mul hb g, mul_div_mul_left _ _ hb00, uCoord_def]

/-- Explicit value of `uCoord` on upper unipotent matrices `unipotentGL2R x`. -/
theorem uCoord_unipotent (x : ℝ) :
    uCoord (unipotentGL2R x) = 1 / Real.sqrt (1 + x ^ 2) := by
  simp [uCoord_def, rowNorm_def, unipotentGL2R_coe]

/-- Vanishing of `uCoord` at the swap cusp element `w₀`. -/
theorem uCoord_w0 :
    uCoord (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z) = 0 := by
  simp [uCoord_def, HeckeBaxter.swapGL2Z_coe]

/-- Piecewise-linear plateau cutoff function `t ↦ min 1 (max 0 (2 - t))`. -/
def flatBump (t : ℝ) : ℝ := min 1 (max 0 (2 - t))

/-- Defining equation for `flatBump`. -/
theorem flatBump_def (t : ℝ) : flatBump t = min 1 (max 0 (2 - t)) := by rfl

/-- Continuity of `flatBump`. -/
theorem continuous_flatBump : Continuous flatBump :=
  continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))

/-- Nonnegativity of `flatBump`. -/
theorem flatBump_nonneg (t : ℝ) : 0 ≤ flatBump t := le_min zero_le_one (le_max_left _ _)

/-- Upper bound `flatBump t ≤ 1`. -/
theorem flatBump_le_one (t : ℝ) : flatBump t ≤ 1 := min_le_left _ _

/-- `flatBump t = 1` for `t ≤ 1`. -/
theorem flatBump_eq_one_of_le_one {t : ℝ} (ht : t ≤ 1) : flatBump t = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

/-- `flatBump t = 0` for `2 ≤ t`. -/
theorem flatBump_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : flatBump t = 0 := by
  rw [flatBump_def, max_eq_left (by linarith)]; norm_num

/-- Principal series cusp-cutoff test vector
`g ↦ flatBump (r * uCoord g) * sphericalInduced γ₁ γ₂ g`. -/
def cuspBump (γ₁ γ₂ : ℂ) (r : ℝ) (g : GL (Fin 2) ℝ) : ℂ :=
  ((flatBump (r * uCoord g) : ℝ) : ℂ) * sphericalInduced γ₁ γ₂ g

/-- Defining equation for `cuspBump`. -/
theorem cuspBump_def (γ₁ γ₂ : ℂ) (r : ℝ) (g : GL (Fin 2) ℝ) :
    cuspBump γ₁ γ₂ r g =
      ((flatBump (r * uCoord g) : ℝ) : ℂ) * sphericalInduced γ₁ γ₂ g := by rfl

/-- Continuity of `cuspBump γ₁ γ₂ r`. -/
theorem continuous_cuspBump (γ₁ γ₂ : ℂ) (r : ℝ) : Continuous (cuspBump γ₁ γ₂ r) :=
  (Complex.continuous_ofReal.comp
    (continuous_flatBump.comp (continuous_const.mul continuous_uCoord))).mul
    (continuous_sphericalInduced γ₁ γ₂)

/-- `cuspBump γ₁ γ₂ r` lies in `IsInPrincipalSeries γ₁ γ₂`. -/
theorem isInPrincipalSeries_cuspBump (γ₁ γ₂ : ℂ) (r : ℝ) :
    IsInPrincipalSeries γ₁ γ₂ (cuspBump γ₁ γ₂ r) := fun b hb g ↦ by
  simp only [cuspBump_def, uCoord_borel_mul hb, isInPrincipalSeries_sphericalInduced γ₁ γ₂ b hb g]
  ring

/-- `O₂(ℝ)` supremum bound `‖cuspBump γ₁ γ₂ r k‖ ≤ 1`. -/
theorem cuspBump_o2_le_one (γ₁ γ₂ : ℂ) (r : ℝ) {k : GL (Fin 2) ℝ}
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    ‖cuspBump γ₁ γ₂ r k‖ ≤ 1 := by
  have hsph : sphericalInduced γ₁ γ₂ k = 1 := by
    simpa only [one_mul, sphericalInduced_one] using sphericalInduced_mul_orthogonal γ₁ γ₂ 1 k hk
  rw [cuspBump_def, hsph, mul_one, Complex.norm_real, Real.norm_of_nonneg (flatBump_nonneg _)]
  exact flatBump_le_one _

/-- Normalization `cuspBump γ₁ γ₂ r w₀ = 1` at the cusp `w₀`. -/
theorem cuspBump_w0 (γ₁ γ₂ : ℂ) (r : ℝ) :
    cuspBump γ₁ γ₂ r
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z) = 1 := by
  have hsph : sphericalInduced γ₁ γ₂
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) HeckeBaxter.swapGL2Z) = 1 := by
    simpa only [one_mul, sphericalInduced_one] using
      sphericalInduced_mul_orthogonal γ₁ γ₂ 1 _ w0_mem_orthogonal
  rw [cuspBump_def, uCoord_w0, mul_zero, flatBump_eq_one_of_le_one zero_le_one,
    Complex.ofReal_one, one_mul, hsph]

/-- Convergence of `gl2ZDist γ₁ γ₂ (cuspBump γ₁ γ₂ r)` to `1` as `r → +∞` when
`1 < (γ₁ - γ₂).im`. -/
theorem tendsto_gl2ZDist_cuspBump {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) :
    Filter.Tendsto
      (fun r : ℝ ↦ gl2ZDist γ₁ γ₂ (cuspBump γ₁ γ₂ r) (isInPrincipalSeries_cuspBump γ₁ γ₂ r))
      Filter.atTop (nhds 1) := by
  set σ : ℝ := (γ₁ - γ₂).im
  set T : { u : PrimitivePair // u.1.2 ≠ 0 } → ℂ := fun u ↦
    gl2ZDistTerm γ₁ γ₂ u.1.1.1 u.1.1.2 (fun x ↦ sphericalInduced γ₁ γ₂ (unipotentGL2R x))
  have hT_norm : ∀ u : { u : PrimitivePair // u.1.2 ≠ 0 },
      ‖T u‖ = ((u.1.1.2 : ℝ) ^ 2 + (u.1.1.1 : ℝ) ^ 2) ^ (-(1 + σ) / 2) := fun u ↦ by
    have hre2 : ((Complex.I * (γ₁ - γ₂) - 1) / 2).re = -(1 + σ) / 2 := by
      simp only [Complex.div_ofNat, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, zero_sub, Complex.one_re]; ring
    have hpos : (0 : ℝ) < 1 + (-(u.1.1.1 : ℝ) / u.1.1.2) ^ 2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
    have h2 : ‖((1 + (-(u.1.1.1 : ℝ) / u.1.1.2) ^ 2 : ℝ) : ℂ) ^
          ((Complex.I * (γ₁ - γ₂) - 1) / 2)‖ =
        (1 + (-(u.1.1.1 : ℝ) / u.1.1.2) ^ 2) ^ (-(1 + σ) / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre2]
    rw [show T u = gl2ZDistTerm γ₁ γ₂ u.1.1.1 u.1.1.2
        (fun x ↦ sphericalInduced γ₁ γ₂ (unipotentGL2R x)) from rfl,
      gl2ZDistTerm_def, norm_mul, sphericalInduced_unipotent, sphericalVector_def, h2]
    exact norm_gl2ZDistTerm_base γ₁ γ₂ u.1.1.1 u.1.1.2 u.2
  have hbound_sum : Summable (fun u ↦ ‖T u‖) :=
    (summable_prim_norm hγ).congr fun u ↦ (hT_norm u).symm
  let f : ℝ → { u : PrimitivePair // u.1.2 ≠ 0 } → ℂ := fun r u ↦
    gl2ZDistTerm γ₁ γ₂ u.1.1.1 u.1.1.2 (fun x ↦ cuspBump γ₁ γ₂ r (unipotentGL2R x))
  have hf_eq : ∀ r u,
      f r u = ((flatBump (r * uCoord (unipotentGL2R (-(u.1.1.1 : ℝ) / u.1.1.2))) : ℝ) : ℂ) *
        T u := fun r u ↦ by simp only [f, T, gl2ZDistTerm_def, cuspBump_def]; ring
  have hf_tendsto : ∀ u, Filter.Tendsto (fun r : ℝ ↦ f r u) Filter.atTop (nhds 0) := fun u ↦ by
    have hu_pos : 0 < uCoord (unipotentGL2R (-(u.1.1.1 : ℝ) / u.1.1.2)) := by
      rw [uCoord_unipotent]; positivity
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop
      (2 / uCoord (unipotentGL2R (-(u.1.1.1 : ℝ) / u.1.1.2)))] with r hr
    rw [hf_eq, flatBump_eq_zero_of_two_le ((div_le_iff₀ hu_pos).mp hr),
      Complex.ofReal_zero, zero_mul]
  have hf_bound : ∀ᶠ r in Filter.atTop, ∀ u, ‖f r u‖ ≤ ‖T u‖ :=
    Filter.Eventually.of_forall fun r u ↦ by
      rw [hf_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (flatBump_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (flatBump_le_one _)
  have htsum_tendsto : Filter.Tendsto (fun r : ℝ ↦ ∑' u, f r u) Filter.atTop (nhds 0) := by
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence hbound_sum hf_tendsto hf_bound
  have hadd := (tendsto_const_nhds (x := (1 : ℂ))).add htsum_tendsto
  rw [add_zero] at hadd
  refine hadd.congr fun r ↦ ?_
  rw [gl2ZDist_eq_cusp_add_tsum hγ (continuous_cuspBump γ₁ γ₂ r)
    (isInPrincipalSeries_cuspBump γ₁ γ₂ r), cuspBump_w0]

/-- Non-vanishing of `gl2ZDist γ₁ γ₂` for every `1 < (γ₁ - γ₂).im`. -/
theorem gl2ZDist_ne_zero_of_im_gt_one {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) :
    ∃ F : GL (Fin 2) ℝ → ℂ, Continuous F ∧
      ∃ hF_ps : IsInPrincipalSeries γ₁ γ₂ F, gl2ZDist γ₁ γ₂ F hF_ps ≠ 0 := by
  obtain ⟨r, hr⟩ := (tendsto_gl2ZDist_cuspBump hγ).eventually_ne one_ne_zero |>.exists
  exact ⟨cuspBump γ₁ γ₂ r, continuous_cuspBump γ₁ γ₂ r, isInPrincipalSeries_cuspBump γ₁ γ₂ r, hr⟩

end HeckeBaxter
end Papers.arxiv_2507_09979
