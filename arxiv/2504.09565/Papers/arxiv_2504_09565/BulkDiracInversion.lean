module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.BulkGap
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Double Dirac Cone and $\Gamma$-Point Band Inversion

Appendix A Theorem (double Dirac cone at $\mathbf{k} = 0$ for $\varepsilon = 0$ with slope
$\lambda^{\sharp} = b / 2 > 0$ and $\mathcal{O}(|\mathbf{k}|^2)$ remainder) and Appendix A
Proposition 2 ($\Gamma$-point band inversion across $\varepsilon = 0$) in Borui Miao and Yi Zhu,
*Zero-energy Edge States of Tight-Binding Models for Generalized Honeycomb-Structured Materials*
(`arXiv:2504.09565v2`, `Manuscript_rev2.tex`, Appendix A,
`\label{apsec:bulk}`).

## Main declarations & source correspondence

* `Papers.«arxiv-2504.09565».bulk_double_dirac_cone_at_half`,
  `Papers.«arxiv-2504.09565».bulk_double_dirac_cone` (`L1738–1747`, Thm.): double Dirac cone
  $\lambda_{2,3}(\mathbf{k}) = -(b/2)|\mathbf{k}| + \mathcal{O}(|\mathbf{k}|^2)$ and
  $\lambda_{4,5}(\mathbf{k}) = (b/2)|\mathbf{k}| + \mathcal{O}(|\mathbf{k}|^2)$ at
  $\varepsilon = 0$ ($\lambda^{\sharp} = b / 2 > 0$).
* `Papers.«arxiv-2504.09565».bulkOp_zero_band_inversion`,
  `Papers.«arxiv-2504.09565».bulkOp_zero_printed_eigenvectors` (`L1769–1784`, Prop.): orthonormal
  eigenbasis, $-|\varepsilon|, |\varepsilon|$ eigenspace inversion across $\varepsilon = 0$, and
  exact unnormalized $\Gamma$-point eigenvectors $\nu_2, \dots, \nu_5$.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Topology Matrix
open scoped InnerProduct InnerProductSpace

namespace Papers.arxiv_2504_09565

/-! ### 1. Geometry and Gram characteristic polynomial (Appendix A Theorem) -/

private lemma angle_abs_le_norm (k : EuclideanSpace ℝ (Fin 2)) :
    |⟪k, vAlpha⟫_ℝ| ≤ ‖k‖ ∧ |⟪k, vBeta⟫_ℝ| ≤ ‖k‖ ∧ |⟪k, vAlpha⟫_ℝ - ⟪k, vBeta⟫_ℝ| ≤ ‖k‖ := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ^ 2 + v 1 ^ 2 = 1 → |⟪k, v⟫_ℝ| ≤ ‖k‖ :=
    fun v hv ↦ by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simpa [Real.norm_eq_abs, sq_abs] using hv
      simpa [show ‖v‖ = 1 by nlinarith [norm_nonneg v]] using abs_real_inner_le_norm k v
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨hn vAlpha ?_, hn vBeta ?_, ?_⟩
  · simp only [vAlpha_zero, vAlpha_one]; ring_nf; rw [h3]; norm_num
  · simp only [vBeta_zero, vBeta_one]; ring_nf; rw [h3]; norm_num
  · rw [← inner_sub_right]; refine hn (vAlpha - vBeta) ?_
    simp only [PiLp.sub_apply, vAlpha_zero, vBeta_zero, vAlpha_one, vBeta_one]; norm_num

private lemma norm_sq_k_eq_angles (k : EuclideanSpace ℝ (Fin 2)) :
    ⟪k, vAlpha⟫_ℝ ^ 2 - ⟪k, vAlpha⟫_ℝ * ⟪k, vBeta⟫_ℝ + ⟪k, vBeta⟫_ℝ ^ 2 =
      (3 / 4 : ℝ) * ‖k‖ ^ 2 := by
  have hk0 : ⟪k, vAlpha⟫_ℝ = (Real.sqrt 3 / 2) * k 0 - (1 / 2 : ℝ) * k 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, vAlpha_zero, vAlpha_one]; ring
  have hk1 : ⟪k, vBeta⟫_ℝ = (Real.sqrt 3 / 2) * k 0 + (1 / 2 : ℝ) * k 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, vBeta_zero, vBeta_one]
  rw [hk0, hk1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

private lemma abs_one_sub_cos_sub_sq_div_two_le (x : ℝ) :
    |1 - Real.cos x - x ^ 2 / 2| ≤ x ^ 4 / 24 := by
  have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hs := Real.sin_sq_eq_half_sub (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hs; linarith
  have hsum : |x / 2 + Real.sin (x / 2)| ≤ |x| := by
    have h1 := abs_add_le (x / 2) (Real.sin (x / 2))
    have h2 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1 h2; linarith
  have hsqdiff : |(x / 2) ^ 2 - Real.sin (x / 2) ^ 2| ≤ x ^ 4 / 48 := by
    rw [sq_sub_sq, abs_mul]
    calc |x / 2 + Real.sin (x / 2)| * |x / 2 - Real.sin (x / 2)|
        ≤ |x| * (|x / 2| ^ 3 / 6) :=
          mul_le_mul hsum (Real.abs_sub_sin_le (x / 2)) (abs_nonneg _) (abs_nonneg _)
      _ = x ^ 4 / 48 := by
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
            show |x| * ((|x| / 2) ^ 3 / 6) = (|x| ^ 2) ^ 2 / 48 by ring, sq_abs]; ring
  rw [show 1 - Real.cos x - x ^ 2 / 2 = -2 * ((x / 2) ^ 2 - Real.sin (x / 2) ^ 2) by
    rw [hcos]; ring, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

private lemma bulk_a_bounds (k : EuclideanSpace ℝ (Fin 2)) :
    let θ₁ := ⟪k, vAlpha⟫_ℝ
    let θ₂ := ⟪k, vBeta⟫_ℝ
    let a : ℝ := 3 - (Real.cos θ₁ + Real.cos (θ₁ - θ₂) + Real.cos θ₂)
    a ≤ (3 / 4 : ℝ) * ‖k‖ ^ 2 ∧ |a - (3 / 4 : ℝ) * ‖k‖ ^ 2| ≤ (1 / 8 : ℝ) * ‖k‖ ^ 4 := by
  intro θ₁ θ₂ a
  have hsum_sq : θ₁ ^ 2 + (θ₁ - θ₂) ^ 2 + θ₂ ^ 2 = (3 / 2 : ℝ) * ‖k‖ ^ 2 := by
    have h := norm_sq_k_eq_angles k
    change θ₁ ^ 2 - θ₁ * θ₂ + θ₂ ^ 2 = (3 / 4 : ℝ) * ‖k‖ ^ 2 at h; linarith
  have hle : a ≤ (3 / 4 : ℝ) * ‖k‖ ^ 2 := by
    dsimp [a]; linarith [Real.one_sub_sq_div_two_le_cos (x := θ₁),
      Real.one_sub_sq_div_two_le_cos (x := θ₁ - θ₂), Real.one_sub_sq_div_two_le_cos (x := θ₂)]
  obtain ⟨hθ₁, hθ₂, hθd⟩ := angle_abs_le_norm k
  have hpow4 : ∀ t : ℝ, |t| ≤ ‖k‖ → |1 - Real.cos t - t ^ 2 / 2| ≤ ‖k‖ ^ 4 / 24 := fun t ht ↦ by
    have hsq : t ^ 2 ≤ ‖k‖ ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    refine (abs_one_sub_cos_sub_sq_div_two_le t).trans ?_
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg t) hsq 2) (by norm_num)
  have herr : |a - (3 / 4 : ℝ) * ‖k‖ ^ 2| ≤ (1 / 8 : ℝ) * ‖k‖ ^ 4 := by
    rw [show a - (3 / 4 : ℝ) * ‖k‖ ^ 2 = (1 - Real.cos θ₁ - θ₁ ^ 2 / 2) +
      (1 - Real.cos (θ₁ - θ₂) - (θ₁ - θ₂) ^ 2 / 2) +
      (1 - Real.cos θ₂ - θ₂ ^ 2 / 2) by dsimp [a]; linarith]
    have t1 := abs_add_le ((1 - Real.cos θ₁ - θ₁ ^ 2 / 2) +
      (1 - Real.cos (θ₁ - θ₂) - (θ₁ - θ₂) ^ 2 / 2)) (1 - Real.cos θ₂ - θ₂ ^ 2 / 2)
    have t2 := abs_add_le (1 - Real.cos θ₁ - θ₁ ^ 2 / 2)
      (1 - Real.cos (θ₁ - θ₂) - (θ₁ - θ₂) ^ 2 / 2)
    linarith [hpow4 θ₁ hθ₁, hpow4 (θ₁ - θ₂) hθd, hpow4 θ₂ hθ₂]
  exact ⟨hle, herr⟩

private def unitGramMatrix (k : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℂ :=
  (bulkOffDiag 1 0 k) * (bulkOffDiag 1 0 k)ᴴ

private lemma isHermitian_unitGramMatrix (k : EuclideanSpace ℝ (Fin 2)) :
    (unitGramMatrix k).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (bulkOffDiag 1 0 k)

private lemma gram_offdiag_prod {x y z : ℂ} (hx : x * star x = 1) (hy : y * star y = 1)
    (hprod : x * y * z = 1) (hsz : star z = x * y) :
    (1 + x + star y) * (1 + star x + y) = 3 + (x + y + z + star x + star y + star z) := by
  have hsxy : star x * star y = z := by
    calc star x * star y = star x * (star y * (x * y * z)) := by rw [hprod, mul_one]
      _ = (x * star x) * (y * star y) * z := by ring
      _ = z := by rw [hx, hy, one_mul, one_mul]
  linear_combination hx + hy - hsz + hsxy

private lemma unitGramMatrix_charpoly (k : EuclideanSpace ℝ (Fin 2)) :
    let θ₁ := ⟪k, vAlpha⟫_ℝ
    let θ₂ := ⟪k, vBeta⟫_ℝ
    let a : ℝ := 3 - (Real.cos θ₁ + Real.cos (θ₁ - θ₂) + Real.cos θ₂)
    let u : ℝ := -Real.sin θ₁ + Real.sin (θ₁ - θ₂) + Real.sin θ₂
    (unitGramMatrix k).charpoly =
      Polynomial.X ^ 3 - Polynomial.C 9 * Polynomial.X ^ 2 +
        Polynomial.C (6 * (a : ℂ)) * Polynomial.X -
        Polynomial.C ((a ^ 2 + u ^ 2 : ℝ) : ℂ) := by
  intro θ₁ θ₂ a u
  let z₁ : ℂ := Complex.exp (-Complex.I * θ₁)
  let z₂ : ℂ := Complex.exp (Complex.I * (θ₁ - θ₂))
  let z₃ : ℂ := Complex.exp (Complex.I * θ₂)
  have hunit : ∀ θ : ℝ, Complex.exp (Complex.I * θ) * star (Complex.exp (Complex.I * θ)) = 1 :=
    fun θ ↦ by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      rw [show Complex.I * θ + -Complex.I * θ = 0 by ring, Complex.exp_zero]
  have hz₁ : z₁ * star z₁ = 1 := by simpa [z₁, neg_mul] using hunit (-θ₁)
  have hz₂ : z₂ * star z₂ = 1 := by simpa [z₂] using hunit (θ₁ - θ₂)
  have hz₃ : z₃ * star z₃ = 1 := hunit θ₂
  have hzprod : z₁ * z₂ * z₃ = 1 := by
    simp only [z₁, z₂, z₃, ← Complex.exp_add]
    rw [show -Complex.I * θ₁ + Complex.I * (θ₁ - θ₂) + Complex.I * θ₂ = 0 by ring,
      Complex.exp_zero]
  have hstar_of : ∀ {x y z : ℂ}, x * star x = 1 → x * y * z = 1 → star x = y * z :=
    fun {x y z} hx hp ↦ by
      calc star x = star x * (x * y * z) := by rw [hp, mul_one]
        _ = x * star x * (y * z) := by ring
        _ = y * z := by rw [hx, one_mul]
  have hs12 : star z₃ = z₁ * z₂ := hstar_of hz₃ (by linear_combination hzprod)
  have hs23 : star z₁ = z₂ * z₃ := hstar_of hz₁ hzprod
  have hs13 : star z₂ = z₁ * z₃ := hstar_of hz₂ (by linear_combination hzprod)
  have hzsum : z₁ + z₂ + z₃ = ((3 - a : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
    simp only [z₁, z₂, z₃]
    rw [show -Complex.I * (θ₁ : ℂ) = ((-θ₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * ((θ₁ : ℂ) - (θ₂ : ℂ)) = ((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show Complex.I * (θ₂ : ℂ) = (θ₂ : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_neg, Real.sin_neg]
    dsimp [a, u]; push_cast; ring
  have hSstar : star z₁ + star z₂ + star z₃ = ((3 - a : ℝ) : ℂ) - (u : ℂ) * Complex.I := by
    have h := congrArg star hzsum
    simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I] at h
    rw [Complex.star_def]; convert h using 1; ring
  have hsum_all : z₁ + z₂ + z₃ + star z₁ + star z₂ + star z₃ = 6 - 2 * (a : ℂ) := by
    have h := congrArg₂ (· + ·) hzsum hSstar; push_cast at h; linear_combination h
  have hM : bulkOffDiag 1 0 k = Matrix.of fun
      | 0, 0 => (-1 : ℂ) | 0, 1 => -1 | 0, 2 => -z₁ | 1, 0 => -1 | 1, 1 => -z₂ | 1, 2 => -1
      | 2, 0 => -z₃ | 2, 1 => -1 | 2, 2 => -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bulkOffDiag_apply, z₁, z₂, z₃, θ₁, θ₂]
  have hA : unitGramMatrix k = Matrix.of fun
      | 0, 0 => (3 : ℂ) | 0, 1 => 1 + z₁ + star z₂ | 0, 2 => 1 + z₁ + star z₃
      | 1, 0 => 1 + star z₁ + z₂ | 1, 1 => 3 | 1, 2 => 1 + z₂ + star z₃
      | 2, 0 => 1 + star z₁ + z₃ | 2, 1 => 1 + star z₂ + z₃ | 2, 2 => 3 := by
    rw [unitGramMatrix, hM]; ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_neg, star_one, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
        hz₁, hz₂, hz₃]; ring
  let B := unitGramMatrix k
  have hid1 : B 0 1 * B 1 0 = 9 - 2 * (a : ℂ) := by
    dsimp [B]; rw [hA]; simp only [Matrix.of_apply]
    rw [gram_offdiag_prod hz₁ hz₂ hzprod hs12]; linear_combination hsum_all
  have hid2 : B 0 2 * B 2 0 = 9 - 2 * (a : ℂ) := by
    dsimp [B]; rw [hA]; simp only [Matrix.of_apply]
    rw [gram_offdiag_prod hz₁ hz₃ (by linear_combination hzprod) hs13]
    linear_combination hsum_all
  have hid3 : B 1 2 * B 2 1 = 9 - 2 * (a : ℂ) := by
    dsimp [B]; rw [hA]; simp only [Matrix.of_apply]
    rw [gram_offdiag_prod hz₂ hz₃ (by linear_combination hzprod) hs23]
    linear_combination hsum_all
  have hdiag : ∀ i : Fin 3, B i i = 3 := fun i ↦ by fin_cases i <;> simp [B, hA]
  let c₀ : ℂ := -B 0 1 * B 1 2 * B 2 0 - B 0 2 * B 1 0 * B 2 1
  let d : ℂ := 54 - 18 * (a : ℂ) + c₀
  let p : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C 9 * Polynomial.X ^ 2 +
    Polynomial.C (6 * (a : ℂ)) * Polynomial.X
  have hchar_const : B.charpoly = p + Polynomial.C d := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, zero_sub, hdiag 0, hdiag 1, hdiag 2]
    have hc_pair : ∀ {i j : Fin 3}, B i j * B j i = 9 - 2 * (a : ℂ) →
        Polynomial.C (B i j) * Polynomial.C (B j i) = 9 - 2 * Polynomial.C (a : ℂ) := by
      intro i j h; rw [← map_mul, h]; simp only [map_sub, map_mul, map_ofNat]
    have hcc0 : Polynomial.C c₀ =
        -(Polynomial.C (B 0 1) * Polynomial.C (B 1 2) * Polynomial.C (B 2 0)) -
          Polynomial.C (B 0 2) * Polynomial.C (B 1 0) * Polynomial.C (B 2 1) := by
      dsimp [c₀]; simp only [map_sub, map_neg, map_mul]; ring
    dsimp [p, d]; simp only [map_add, map_sub, map_mul, map_ofNat]
    linear_combination -(Polynomial.X - 3) * (hc_pair hid1 + hc_pair hid2 + hc_pair hid3) - hcc0
  have hMdet : (bulkOffDiag 1 0 k).det = (a : ℂ) - (u : ℂ) * Complex.I := by
    rw [hM, Matrix.det_fin_three]; simp only [Matrix.of_apply]
    have h1 : -(z₁ + z₂ + z₃) + (z₁ * z₂ * z₃ + 2) = (a : ℂ) - (u : ℂ) * Complex.I := by
      rw [hzprod, hzsum]; push_cast; ring
    linear_combination h1
  have heval0 : B.charpoly.eval 0 = -((a ^ 2 + u ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, diagonal_zero, zero_sub,
      Matrix.det_neg, Fintype.card_fin]
    have hBdet : B.det = ((a ^ 2 + u ^ 2 : ℝ) : ℂ) := by
      dsimp [B, unitGramMatrix]; rw [Matrix.det_mul, Matrix.det_conjTranspose, hMdet]
      simp only [map_sub, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      have hI : (u : ℂ) ^ 2 * Complex.I ^ 2 = -((u : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      push_cast; linear_combination -hI
    rw [hBdet]; norm_num
  have hd : d = -((a ^ 2 + u ^ 2 : ℝ) : ℂ) := by
    have h0 := congrArg (Polynomial.eval 0) hchar_const
    rw [heval0] at h0; simpa [p] using h0.symm
  rw [hchar_const, hd]; dsimp [p]; simp only [map_neg]; ring

/-! ### 2. Chiral SVD reduction from `unitGramMatrix` to `bulkOp` -/

private def pairSite (w v : EuclideanSpace ℂ (Fin 3)) : SiteVec :=
  WithLp.toLp 2 fun j : Fin 6 ↦
    if hj : j.1 < 3 then w ⟨j.1, hj⟩ else v ⟨j.1 - 3, by omega⟩

private lemma inner_pairSite (w₁ w₂ v₁ v₂ : EuclideanSpace ℂ (Fin 3)) :
    ⟪pairSite w₁ v₁, pairSite w₂ v₂⟫_ℂ = ⟪w₁, w₂⟫_ℂ + ⟪v₁, v₂⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [pairSite]; ring

private lemma bulkOp_zero_eps_pairSite (b : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (w v : EuclideanSpace ℂ (Fin 3)) :
    bulkOp b 0 k (pairSite w v) =
      (b : ℂ) • pairSite ((bulkOffDiag 1 0 k).toEuclideanLin v)
        ((bulkOffDiag 1 0 k)ᴴ.toEuclideanLin w) := by
  have hM : bulkOffDiag b 0 k = (b : ℂ) • bulkOffDiag 1 0 k := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bulkOffDiag_apply]
  ext j
  rw [bulkOp_def, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_six, PiLp.smul_apply,
    smul_eq_mul]
  fin_cases j <;>
  · simp only [bulkMatrix_def, Matrix.of_apply, hM, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, pairSite, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.conjTranspose_apply, Fin.isValue]; norm_num; ring

private noncomputable def unitGramEig (k : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) : ℝ :=
  (isHermitian_unitGramMatrix k).eigenvalues₀ ((Fin.castOrderIso (Fintype.card_fin 3)).symm i)

private noncomputable def unitGramVec (k : EuclideanSpace ℝ (Fin 2)) :
    OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_unitGramMatrix k)).eigenvectorBasis
    finrank_euclideanSpace).reindex (Fin.castOrderIso (Fintype.card_fin 3))

private lemma unitGramEig_antitone (k : EuclideanSpace ℝ (Fin 2)) : Antitone (unitGramEig k) :=
  (isHermitian_unitGramMatrix k).eigenvalues₀_antitone.comp_monotone
    (Fin.castOrderIso (Fintype.card_fin 3)).symm.monotone

private lemma unitGramMatrix_apply_vec (k : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    (unitGramMatrix k).toEuclideanLin (unitGramVec k i) =
      ((unitGramEig k i : ℝ) : ℂ) • unitGramVec k i := by
  rw [unitGramVec, OrthonormalBasis.reindex_apply]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_unitGramMatrix k)).apply_eigenvectorBasis
    finrank_euclideanSpace ((Fin.castOrderIso (Fintype.card_fin 3)).symm i)

private lemma unitGramMatrix_eigen_props (k : EuclideanSpace ℝ (Fin 2)) :
    let r := unitGramEig k
    let θ₁ := ⟪k, vAlpha⟫_ℝ
    let θ₂ := ⟪k, vBeta⟫_ℝ
    let a : ℝ := 3 - (Real.cos θ₁ + Real.cos (θ₁ - θ₂) + Real.cos θ₂)
    let u : ℝ := -Real.sin θ₁ + Real.sin (θ₁ - θ₂) + Real.sin θ₂
    (∀ i : Fin 3, 0 ≤ r i) ∧
    (∀ i : Fin 3, r i ^ 3 - 9 * r i ^ 2 + 6 * a * r i - (a ^ 2 + u ^ 2) = 0) ∧
    (r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = 6 * a) ∧
    (r 0 * r 1 * r 2 = a ^ 2 + u ^ 2) := by
  intro r θ₁ θ₂ a u
  have hr_nonneg : ∀ i : Fin 3, 0 ≤ r i := fun i ↦ by
    have h1 : ⟪unitGramVec k i, (unitGramMatrix k).toEuclideanLin (unitGramVec k i)⟫_ℂ =
        ((r i : ℝ) : ℂ) := by
      rw [unitGramMatrix_apply_vec k i, inner_smul_right,
        (orthonormal_iff_ite.mp (unitGramVec k).orthonormal i i)]; simp [r]
    have h2 : ⟪unitGramVec k i, (unitGramMatrix k).toEuclideanLin (unitGramVec k i)⟫_ℂ =
        ((‖(bulkOffDiag 1 0 k)ᴴ.toEuclideanLin (unitGramVec k i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (unitGramMatrix k).toEuclideanLin (unitGramVec k i) =
          (bulkOffDiag 1 0 k).toEuclideanLin ((bulkOffDiag 1 0 k)ᴴ.toEuclideanLin
            (unitGramVec k i)) by simp [unitGramMatrix, Matrix.toLpLin_mul_same],
        ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        inner_self_eq_norm_sq_to_K]; simp
    have hre := congrArg Complex.re (h1.symm.trans h2)
    simp only [Complex.ofReal_re] at hre; rw [hre]; exact sq_nonneg _
  have hchar : (unitGramMatrix k).charpoly =
      (Polynomial.X - Polynomial.C (r 0 : ℂ)) * (Polynomial.X - Polynomial.C (r 1 : ℂ)) *
        (Polynomial.X - Polynomial.C (r 2 : ℂ)) := by
    have hcp := (isHermitian_unitGramMatrix k).charpoly_eq
    simp only [RCLike.ofReal_eq_complex_ofReal] at hcp; rw [hcp]
    let σ : Fin 3 ≃ Fin 3 := (Fintype.equivOfCardEq (Fintype.card_fin
      (Fintype.card (Fin 3)))).symm.trans (Fin.castOrderIso (Fintype.card_fin 3)).toEquiv
    trans ∏ i : Fin 3, (Polynomial.X - Polynomial.C (r i : ℂ))
    · exact Fintype.prod_equiv σ _ _ fun i ↦ by
        simp only [σ, Equiv.trans_apply, r, unitGramEig]; rfl
    · rw [Fin.prod_univ_three]
  have hpoly_eq := (unitGramMatrix_charpoly k).symm.trans hchar
  have heval : ∀ i : Fin 3, r i ^ 3 - 9 * r i ^ 2 + 6 * a * r i - (a ^ 2 + u ^ 2) = 0 :=
    fun i ↦ by
      have hz := congrArg (Polynomial.eval (r i : ℂ)) hpoly_eq
      have hrhs : ((Polynomial.X - Polynomial.C (r 0 : ℂ)) *
          (Polynomial.X - Polynomial.C (r 1 : ℂ)) *
          (Polynomial.X - Polynomial.C (r 2 : ℂ))).eval (r i : ℂ) = 0 := by
        fin_cases i <;> simp
      rw [hrhs] at hz
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hz
      norm_cast at hz
  have hexp : (Polynomial.X - Polynomial.C (r 0 : ℂ)) *
      (Polynomial.X - Polynomial.C (r 1 : ℂ)) * (Polynomial.X - Polynomial.C (r 2 : ℂ)) =
      Polynomial.X ^ 3 - Polynomial.C ((r 0 + r 1 + r 2 : ℝ) : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C ((r 0 * r 1 + r 0 * r 2 + r 1 * r 2 : ℝ) : ℂ) * Polynomial.X -
        Polynomial.C ((r 0 * r 1 * r 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]; ring
  rw [hexp] at hpoly_eq
  have hc1 := congrArg (fun q ↦ q.coeff 1) hpoly_eq
  have hc0 := congrArg (fun q ↦ q.coeff 0) hpoly_eq
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ↓reduceIte]
    at hc1 hc0
  norm_num at hc1 hc0
  refine ⟨hr_nonneg, heval, Complex.ofReal_inj.mp (by simpa [a] using hc1.symm),
    Complex.ofReal_inj.mp (neg_inj.mp (by simpa [a, u] using hc0.symm))⟩

private lemma bulkEigenvaluesAsc_zero_eps_eq_sqrt {b : ℝ} (hb : 0 < b)
    (k : EuclideanSpace ℝ (Fin 2)) (hr2 : 0 < unitGramEig k 2) :
    let r := unitGramEig k
    bulkEigenvaluesAsc b 0 k 1 = -b * Real.sqrt (r 1) ∧
    bulkEigenvaluesAsc b 0 k 2 = -b * Real.sqrt (r 2) ∧
    bulkEigenvaluesAsc b 0 k 3 = b * Real.sqrt (r 2) ∧
    bulkEigenvaluesAsc b 0 k 4 = b * Real.sqrt (r 1) := by
  intro r
  let w := unitGramVec k
  have hr_anti : Antitone r := unitGramEig_antitone k
  have hr_pos : ∀ i : Fin 3, 0 < r i := fun i ↦ lt_of_lt_of_le hr2 (hr_anti (Fin.le_last i))
  let M := bulkOffDiag 1 0 k
  let v : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun i ↦
    (((Real.sqrt (r i))⁻¹ : ℝ) : ℂ) • Mᴴ.toEuclideanLin (w i)
  have hcomp : ∀ i : Fin 3, M.toEuclideanLin (Mᴴ.toEuclideanLin (w i)) =
      ((r i : ℝ) : ℂ) • w i := fun i ↦ by
    simpa [unitGramMatrix, M, Matrix.toLpLin_mul_same] using unitGramMatrix_apply_vec k i
  have hMv : ∀ i : Fin 3, M.toEuclideanLin (v i) = ((Real.sqrt (r i) : ℝ) : ℂ) • w i :=
    fun i ↦ by
      have hsq : Real.sqrt (r i) ≠ 0 := (Real.sqrt_pos.mpr (hr_pos i)).ne'
      dsimp only [v]; rw [LinearMap.map_smul, hcomp i, smul_smul]; congr 1; norm_cast
      rw [inv_mul_eq_iff_eq_mul₀ hsq, Real.mul_self_sqrt (hr_pos i).le]
  have hMhw : ∀ i : Fin 3, Mᴴ.toEuclideanLin (w i) = ((Real.sqrt (r i) : ℝ) : ℂ) • v i :=
    fun i ↦ by
      have hsq : Real.sqrt (r i) ≠ 0 := (Real.sqrt_pos.mpr (hr_pos i)).ne'
      dsimp only [v]; rw [smul_smul]; norm_cast; rw [mul_inv_cancel₀ hsq, one_smul]
  have hiv : ∀ i j : Fin 3, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 := fun i j ↦ by
    have hinner : ⟪Mᴴ.toEuclideanLin (w i), Mᴴ.toEuclideanLin (w j)⟫_ℂ =
        ((r j : ℝ) : ℂ) * ⟪w i, w j⟫_ℂ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hcomp j, inner_smul_right]
    simp only [v, inner_smul_left, inner_smul_right, hinner,
      orthonormal_iff_ite.mp w.orthonormal i j]
    split_ifs with hij
    · subst hij; have hsq : Real.sqrt (r i) ≠ 0 := (Real.sqrt_pos.mpr (hr_pos i)).ne'
      simp only [Complex.conj_ofReal, mul_one]; norm_cast
      field_simp [hsq]; exact (Real.sq_sqrt (hr_pos i).le).symm
    · simp
  let idx : Fin 6 → Fin 3 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 0
  let sg : Fin 6 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => -1 | 5 => -1
  have hsg : ∀ i : Fin 6, sg i = 1 ∨ sg i = -1 := fun i ↦ by fin_cases i <;> simp [sg]
  let mode : Fin 6 → SiteVec := fun i ↦
    (1 / Real.sqrt 2 : ℂ) • pairSite (w (idx i)) ((sg i : ℂ) • v (idx i))
  have h2sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hortho : Orthonormal ℂ mode := by
    rw [orthonormal_iff_ite]; intro i j
    have hw_orth := orthonormal_iff_ite.mp w.orthonormal
    have hinner_s : ∀ (a c : Fin 3) (s₁ s₂ : ℝ),
        ⟪(1 / Real.sqrt 2 : ℂ) • pairSite (w a) ((s₁ : ℂ) • v a),
          (1 / Real.sqrt 2 : ℂ) • pairSite (w c) ((s₂ : ℂ) • v c)⟫_ℂ =
          (if a = c then (1 + (s₁ : ℂ) * (s₂ : ℂ)) / 2 else 0) := fun a c s₁ s₂ ↦ by
      rw [inner_smul_left, inner_smul_right, inner_pairSite, inner_smul_left, inner_smul_right,
        hw_orth a c, hiv a c]; simp only [map_div₀, map_one, Complex.conj_ofReal]
      split_ifs with hac
      · field_simp [h2ne]; rw [h2sq]; ring
      · simp
    fin_cases i <;> fin_cases j <;> dsimp only [mode] <;> rw [hinner_s] <;> norm_num [idx, sg]
  let onb : OrthonormalBasis (Fin 6) ℂ SiteVec := OrthonormalBasis.mk hortho <| by
    rw [LinearIndependent.span_eq_top_of_card_eq_finrank hortho.linearIndependent (by simp)]
  let μ : Fin 6 → ℝ := fun i ↦ sg i * b * Real.sqrt (r (idx i))
  have hanti : Antitone μ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [μ, idx, sg] at hij ⊢ <;>
      first | (exfalso; revert hij; decide) |
        nlinarith [hb, Real.sqrt_le_sqrt (hr_anti (by decide : (0 : Fin 3) ≤ 1)),
          Real.sqrt_le_sqrt (hr_anti (by decide : (1 : Fin 3) ≤ 2)), Real.sqrt_nonneg (r 2)]
  have hdiag : ∀ i : Fin 6, (bulkOp b 0 k).toLinearMap (onb i) =
      ((μ i : ℝ) : ℂ) • onb i := fun i ↦ by
    rw [OrthonormalBasis.coe_mk]
    change bulkOp b 0 k (mode i) = ((μ i : ℝ) : ℂ) • mode i; dsimp only [mode, μ]
    rw [map_smul, bulkOp_zero_eps_pairSite, LinearMap.map_smul, hMv (idx i), hMhw (idx i)]
    ext coord; rcases hsg i with h1 | h1 <;> rw [h1] <;>
    · simp only [PiLp.smul_apply, smul_eq_mul, pairSite]; split_ifs <;> simp <;> ring
  have heig_eq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (bulkOp_isSymmetric b 0 k) (finrank_euclideanSpace (ι := Fin 6)) onb hanti hdiag
  have hpt : ∀ j : Fin 6, bulkEigenvaluesAsc b 0 k j = μ j.rev := fun j ↦ by
    rw [bulkEigenvaluesAsc_eq_operator, congrFun heig_eq j.rev]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hpt 1]; rw [hpt 2]; rw [hpt 3]; rw [hpt 4]] <;>
    (dsimp [μ, idx, sg]; ring)

/-! ### 3. `rpow`-free Dirac cone asymptotics (Appendix A Theorem) -/

private lemma sqrt_eigenvalue_dirac_bound {k : EuclideanSpace ℝ (Fin 2)}
    (hk0 : 0 < ‖k‖) (hk1 : ‖k‖ < 1 / 3)
    {x a u : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hpoly : x ^ 3 - 9 * x ^ 2 + 6 * a * x - (a ^ 2 + u ^ 2) = 0)
    (ha_le : a ≤ (3 / 4 : ℝ) * ‖k‖ ^ 2)
    (ha_err : |a - (3 / 4 : ℝ) * ‖k‖ ^ 2| ≤ (1 / 8 : ℝ) * ‖k‖ ^ 4) :
    |Real.sqrt x - ‖k‖ / 2| ≤ (3 / 4 : ℝ) * ‖k‖ ^ 2 := by
  have hsq_le_cube : (3 * x - a) ^ 2 ≤ x ^ 3 := by linarith [sq_nonneg u]
  have habs_le_x : |3 * x - a| ≤ x := abs_le.mpr
    (abs_le_of_sq_le_sq' (hsq_le_cube.trans (by nlinarith [sq_nonneg x])) hx0.le)
  have hx_le_k2 : x ≤ ‖k‖ ^ 2 := by
    have : x ≤ a / 2 := by linarith [(abs_le.mp habs_le_x).2]
    nlinarith [sq_nonneg ‖k‖]
  have habs_3x_sub_a : |3 * x - a| ≤ ‖k‖ ^ 3 := abs_le.mpr (abs_le_of_sq_le_sq'
    (hsq_le_cube.trans ((pow_le_pow_left₀ hx0.le hx_le_k2 3).trans_eq (by ring)))
    (pow_nonneg hk0.le 3))
  have hk4_le_k3 : ‖k‖ ^ 4 ≤ ‖k‖ ^ 3 := by nlinarith [pow_nonneg hk0.le 3]
  have hx_k2_err : |x - ‖k‖ ^ 2 / 4| ≤ (3 / 8 : ℝ) * ‖k‖ ^ 3 := by
    have h1 : |x - a / 3| ≤ ‖k‖ ^ 3 / 3 := by
      rw [show x - a / 3 = (3 * x - a) / 3 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have h2 : |a / 3 - ‖k‖ ^ 2 / 4| ≤ (1 / 24 : ℝ) * ‖k‖ ^ 3 := by
      rw [show a / 3 - ‖k‖ ^ 2 / 4 = (a - (3 / 4 : ℝ) * ‖k‖ ^ 2) / 3 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    rw [show x - ‖k‖ ^ 2 / 4 = (x - a / 3) + (a / 3 - ‖k‖ ^ 2 / 4) by ring]
    linarith [abs_add_le (x - a / 3) (a / 3 - ‖k‖ ^ 2 / 4)]
  have hsum_pos : 0 < Real.sqrt x + ‖k‖ / 2 := by linarith [Real.sqrt_nonneg x]
  have hprod : |Real.sqrt x - ‖k‖ / 2| * (Real.sqrt x + ‖k‖ / 2) = |x - ‖k‖ ^ 2 / 4| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]; congr 1; nlinarith [Real.sq_sqrt hx0.le]
  have hlow : |Real.sqrt x - ‖k‖ / 2| * (‖k‖ / 2) ≤ (3 / 8 : ℝ) * ‖k‖ ^ 3 := by
    have hle := mul_le_mul_of_nonneg_left
      (by linarith [Real.sqrt_nonneg x] : ‖k‖ / 2 ≤ Real.sqrt x + ‖k‖ / 2)
      (abs_nonneg (Real.sqrt x - ‖k‖ / 2))
    linarith
  rw [← le_div_iff₀ (by positivity : 0 < ‖k‖ / 2)] at hlow
  calc |Real.sqrt x - ‖k‖ / 2| ≤ (3 / 8 : ℝ) * ‖k‖ ^ 3 / (‖k‖ / 2) := hlow
    _ = (3 / 4 : ℝ) * ‖k‖ ^ 2 := by field_simp [hk0.ne']; ring

/-- **Appendix A Theorem (explicit slope $\lambda^{\sharp} = b / 2$)**: for $b > 0$ and
$\varepsilon = 0$, the four middle eigenvalues of $\widehat{H}_{\mathrm{bulk}}(\mathbf{k})$
satisfy $\lambda_{2,3}(\mathbf{k}) = -(b/2)|\mathbf{k}| + \mathcal{O}(|\mathbf{k}|^2)$ and
$\lambda_{4,5}(\mathbf{k}) = (b/2)|\mathbf{k}| + \mathcal{O}(|\mathbf{k}|^2)$ as
$\mathbf{k} \to 0$. -/
theorem bulk_double_dirac_cone_at_half {b : ℝ} (hb : 0 < b) :
    ((fun k ↦ bulkEigenvaluesAsc b 0 k 1 + (b / 2) * ‖k‖) =O[𝓝 0] (fun k ↦ ‖k‖ ^ 2)) ∧
    ((fun k ↦ bulkEigenvaluesAsc b 0 k 2 + (b / 2) * ‖k‖) =O[𝓝 0] (fun k ↦ ‖k‖ ^ 2)) ∧
    ((fun k ↦ bulkEigenvaluesAsc b 0 k 3 - (b / 2) * ‖k‖) =O[𝓝 0] (fun k ↦ ‖k‖ ^ 2)) ∧
    ((fun k ↦ bulkEigenvaluesAsc b 0 k 4 - (b / 2) * ‖k‖) =O[𝓝 0] (fun k ↦ ‖k‖ ^ 2)) := by
  have hbound : ∀ k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 3),
      |bulkEigenvaluesAsc b 0 k 1 + (b / 2) * ‖k‖| ≤ b * ‖k‖ ^ 2 ∧
      |bulkEigenvaluesAsc b 0 k 2 + (b / 2) * ‖k‖| ≤ b * ‖k‖ ^ 2 ∧
      |bulkEigenvaluesAsc b 0 k 3 - (b / 2) * ‖k‖| ≤ b * ‖k‖ ^ 2 ∧
      |bulkEigenvaluesAsc b 0 k 4 - (b / 2) * ‖k‖| ≤ b * ‖k‖ ^ 2 := by
    intro k hk_ball
    have hk_lt : ‖k‖ < 1 / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hk_ball
    rcases eq_or_ne k 0 with rfl | hk_ne
    · have h0 := bulkEigenvaluesAsc_zero_eq hb (by linarith : 0 < b + 0)
      simp [h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1]
    · have hk0 : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
      obtain ⟨ha_le, ha_err⟩ := bulk_a_bounds k
      let a := 3 - (Real.cos ⟪k, vAlpha⟫_ℝ + Real.cos (⟪k, vAlpha⟫_ℝ - ⟪k, vBeta⟫_ℝ) +
        Real.cos ⟪k, vBeta⟫_ℝ)
      have ha_pos : 0 < a := by
        have h4 : ‖k‖ ^ 4 ≤ ‖k‖ ^ 2 := by
          nlinarith [mul_nonneg (sq_nonneg ‖k‖) (by nlinarith : 0 ≤ 1 - ‖k‖ ^ 2)]
        linarith [(abs_le.mp ha_err).1, (by positivity : 0 < (5 / 8 : ℝ) * ‖k‖ ^ 2)]
      have h6a_lt : 6 * a < 1 := by nlinarith [ha_le, hk_lt, sq_nonneg ‖k‖]
      obtain ⟨hr_nn, heval, hv1, hv0⟩ := unitGramMatrix_eigen_props k
      let r := unitGramEig k
      have hr_anti : Antitone r := unitGramEig_antitone k
      have hprod_pos : 0 < r 0 * r 1 * r 2 := by
        change 0 < unitGramEig k 0 * unitGramEig k 1 * unitGramEig k 2; rw [hv0]; positivity
      have hr2_pos : 0 < r 2 := by
        by_contra! hle; rw [le_antisymm hle (hr_nn 2), mul_zero] at hprod_pos
        exact lt_irrefl 0 hprod_pos
      have hr1_pos : 0 < r 1 := lt_of_lt_of_le hr2_pos (hr_anti (by decide : (1 : Fin 3) ≤ 2))
      have hr1_lt1 : r 1 < 1 := by
        by_contra! hge
        have hr0_ge1 : 1 ≤ r 0 := hge.trans (hr_anti (by decide : (0 : Fin 3) ≤ 1))
        linarith [hv1, (by nlinarith : 1 ≤ r 0 * r 1),
          mul_nonneg (hr_nn 0) (hr_nn 2), mul_nonneg (hr_nn 1) (hr_nn 2)]
      have hr2_lt1 : r 2 < 1 :=
        lt_of_le_of_lt (hr_anti (by decide : (1 : Fin 3) ≤ 2)) hr1_lt1
      have hbd1 := sqrt_eigenvalue_dirac_bound hk0 hk_lt hr1_pos hr1_lt1 (heval 1) ha_le ha_err
      have hbd2 := sqrt_eigenvalue_dirac_bound hk0 hk_lt hr2_pos hr2_lt1 (heval 2) ha_le ha_err
      obtain ⟨he1, he2, he3, he4⟩ := bulkEigenvaluesAsc_zero_eps_eq_sqrt hb k hr2_pos
      have hpos : ∀ {x : ℝ}, |x - ‖k‖ / 2| ≤ (3 / 4 : ℝ) * ‖k‖ ^ 2 →
          |b * x - b / 2 * ‖k‖| ≤ b * ‖k‖ ^ 2 := fun {x} hx ↦ by
        rw [show b * x - b / 2 * ‖k‖ = b * (x - ‖k‖ / 2) by ring, abs_mul, abs_of_pos hb]
        exact (mul_le_mul_of_nonneg_left hx hb.le).trans (by nlinarith [hb, sq_nonneg ‖k‖])
      have hneg : ∀ {x : ℝ}, |x - ‖k‖ / 2| ≤ (3 / 4 : ℝ) * ‖k‖ ^ 2 →
          |-b * x + b / 2 * ‖k‖| ≤ b * ‖k‖ ^ 2 := fun {x} hx ↦ by
        rw [← abs_neg, show -(-b * x + b / 2 * ‖k‖) = b * x - b / 2 * ‖k‖ by ring]; exact hpos hx
      exact ⟨by rw [he1]; exact hneg hbd1, by rw [he2]; exact hneg hbd2,
        by rw [he3]; exact hpos hbd2, by rw [he4]; exact hpos hbd1⟩
  have mkO : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 3), |f k| ≤ b * ‖k‖ ^ 2) →
      f =O[𝓝 0] (fun k ↦ ‖k‖ ^ 2) := fun f hf ↦ by
    refine Asymptotics.IsBigO.of_bound b ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) < 1 / 3)] with k hk
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖k‖)] using hf k hk
  exact ⟨mkO _ fun k hk ↦ (hbound k hk).1, mkO _ fun k hk ↦ (hbound k hk).2.1,
    mkO _ fun k hk ↦ (hbound k hk).2.2.1, mkO _ fun k hk ↦ (hbound k hk).2.2.2⟩

/-- **Appendix A Theorem (double Dirac cone at $\mathbf{k} = 0$)**: for $b > 0$ and
$\varepsilon = 0$, there exists $\lambda^{\sharp} > 0$ (namely $\lambda^{\sharp} = b / 2$) such
that $\lambda_{2,3}(\mathbf{k}) = -\lambda^{\sharp}|\mathbf{k}| + \mathcal{O}(|\mathbf{k}|^2)$
and $\lambda_{4,5}(\mathbf{k}) = \lambda^{\sharp}|\mathbf{k}| + \mathcal{O}(|\mathbf{k}|^2)$ as
$\mathbf{k} \to 0$. -/
theorem bulk_double_dirac_cone {b : ℝ} (hb : 0 < b) :
    ∃ lamSharp > 0,
      ((fun k ↦ bulkEigenvaluesAsc b 0 k 1 + lamSharp * ‖k‖) =O[𝓝 0] (fun k ↦ ‖k‖ ^ 2)) ∧
      ((fun k ↦ bulkEigenvaluesAsc b 0 k 2 + lamSharp * ‖k‖) =O[𝓝 0] (fun k ↦ ‖k‖ ^ 2)) ∧
      ((fun k ↦ bulkEigenvaluesAsc b 0 k 3 - lamSharp * ‖k‖) =O[𝓝 0] (fun k ↦ ‖k‖ ^ 2)) ∧
      ((fun k ↦ bulkEigenvaluesAsc b 0 k 4 - lamSharp * ‖k‖) =O[𝓝 0] (fun k ↦ ‖k‖ ^ 2)) :=
  ⟨b / 2, half_pos hb, bulk_double_dirac_cone_at_half hb⟩

/-! ### 4. $\Gamma$-point band inversion (Appendix A Proposition 2) -/

private lemma gammaVecs_orthonormal (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Orthonormal ℂ ![gammaVec0 1, gammaVecD s, gammaVecP (-s),
      gammaVecP s, gammaVecD (-s), gammaVec0 (-1)] := by
  have h00 : ∀ s₁ s₂ : ℝ, ⟪gammaVec0 s₁, gammaVec0 s₂⟫_ℂ = (3 + 3 * (s₁ : ℂ) * s₂) / 6 :=
    fun s₁ s₂ ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
      simp [gammaVec0_apply, Complex.conj_ofReal]
      field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 6 ≠ 0)]
      rw [show ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = 6 by exact_mod_cast Real.sq_sqrt (by norm_num)]; ring
  have hDD : ∀ s₁ s₂ : ℝ, ⟪gammaVecD s₁, gammaVecD s₂⟫_ℂ = (6 + 6 * (s₁ : ℂ) * s₂) / 12 :=
    fun s₁ s₂ ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
      simp [gammaVecD_apply, Complex.conj_ofReal]
      field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 12 ≠ 0)]
      rw [show ((Real.sqrt 12 : ℝ) : ℂ) ^ 2 = 12 by exact_mod_cast Real.sq_sqrt (by norm_num)]
      ring
  have hPP : ∀ s₁ s₂ : ℝ, ⟪gammaVecP s₁, gammaVecP s₂⟫_ℂ = (2 + 2 * (s₁ : ℂ) * s₂) / 4 :=
    fun s₁ s₂ ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
      simp [gammaVecP_apply, Complex.conj_ofReal]; ring
  have h0D : ∀ s₁ s₂ : ℝ, ⟪gammaVec0 s₁, gammaVecD s₂⟫_ℂ = 0 := fun s₁ s₂ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
    simp [gammaVec0_apply, gammaVecD_apply, Complex.conj_ofReal]; ring
  have h0P : ∀ s₁ s₂ : ℝ, ⟪gammaVec0 s₁, gammaVecP s₂⟫_ℂ = 0 := fun s₁ s₂ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
    simp [gammaVec0_apply, gammaVecP_apply, Complex.conj_ofReal]
  have hDP : ∀ s₁ s₂ : ℝ, ⟪gammaVecD s₁, gammaVecP s₂⟫_ℂ = 0 := fun s₁ s₂ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
    simp [gammaVecD_apply, gammaVecP_apply, Complex.conj_ofReal]
  have hsymm : ∀ {u v : SiteVec}, ⟪u, v⟫_ℂ = 0 → ⟪v, u⟫_ℂ = 0 := fun h ↦ by
    rw [← inner_conj_symm, h, map_zero]
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;>
  · first
      | (rw [h00]; norm_num) | (rw [hDD]; rcases hs with rfl | rfl <;> norm_num)
      | (rw [hPP]; rcases hs with rfl | rfl <;> norm_num)
      | exact h0D _ _ | exact h0P _ _ | exact hDP _ _
      | exact hsymm (h0D _ _) | exact hsymm (h0P _ _) | exact hsymm (hDP _ _)

private lemma span_two_eq_eigenspace_of_onb {b ε : ℝ} (onb : OrthonormalBasis (Fin 6) ℂ SiteVec)
    {p q : Fin 6} (hpq : p ≠ q) {μ : ℝ} (lam : Fin 6 → ℝ)
    (heig : ∀ i : Fin 6, bulkOp b ε 0 (onb i) = (lam i : ℂ) • onb i)
    (hlp : lam p = μ) (hlq : lam q = μ)
    (hne : ∀ i : Fin 6, i ≠ p → i ≠ q → lam i ≠ μ) :
    Submodule.span ℂ {onb p, onb q} =
      Module.End.eigenspace (bulkOp b ε 0).toLinearMap (μ : ℂ) := by
  have hsym := bulkOp_isSymmetric b ε 0
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro x (rfl | rfl) <;>
    · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      change bulkOp b ε 0 _ = _; first | rw [heig p, hlp] | rw [heig q, hlq]
  · intro x hx
    have hTx : (bulkOp b ε 0).toLinearMap x = (μ : ℂ) • x :=
      Module.End.mem_eigenspace_iff.mp hx
    have hc : ∀ i : Fin 6, i ≠ p → i ≠ q → ⟪onb i, x⟫_ℂ = 0 := fun i hip hiq ↦ by
      have h1 : ⟪onb i, (bulkOp b ε 0).toLinearMap x⟫_ℂ = (μ : ℂ) * ⟪onb i, x⟫_ℂ := by
        rw [hTx, inner_smul_right]
      have h2 : ⟪onb i, (bulkOp b ε 0).toLinearMap x⟫_ℂ = (lam i : ℂ) * ⟪onb i, x⟫_ℂ := by
        rw [← hsym (onb i) x]; change ⟪bulkOp b ε 0 (onb i), x⟫_ℂ = _
        rw [heig i, inner_smul_left, Complex.conj_ofReal]
      have hdiff : ((μ - lam i : ℝ) : ℂ) * ⟪onb i, x⟫_ℂ = 0 := by
        push_cast; linear_combination -h1 + h2
      exact (mul_eq_zero.mp hdiff).resolve_left
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hne i hip hiq).symm))
    have hsplit : ∑ i : Fin 6, ⟪onb i, x⟫_ℂ • onb i =
        ⟪onb p, x⟫_ℂ • onb p + ⟪onb q, x⟫_ℂ • onb q := by
      rw [← Finset.sum_erase_add _ (Finset.mem_univ q) (f := fun i ↦ ⟪onb i, x⟫_ℂ • onb i),
        ← Finset.sum_erase_add _ (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)
          (f := fun i ↦ ⟪onb i, x⟫_ℂ • onb i),
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_erase] at hi
          rw [hc i hi.1 (Finset.mem_erase.mp hi.2).1, zero_smul], zero_add]
    rw [← onb.sum_repr' x, hsplit]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma bulkOp_zero_band_modes {b ε s : ℝ} (hb : 0 < b) (hbe : 0 < b + ε)
    (hε : ε ≠ 0) (hs : s = 1 ∨ s = -1) (hs_abs : s * ε = |ε|) :
    Orthonormal ℂ ![gammaVec0 1, gammaVecD s, gammaVecP (-s),
      gammaVecP s, gammaVecD (-s), gammaVec0 (-1)] ∧
    bulkOp b ε 0 (gammaVec0 1) = ((bulkEigenvaluesAsc b ε 0 0 : ℝ) : ℂ) • gammaVec0 1 ∧
    bulkOp b ε 0 (gammaVecD s) = ((bulkEigenvaluesAsc b ε 0 1 : ℝ) : ℂ) • gammaVecD s ∧
    bulkOp b ε 0 (gammaVecP (-s)) = ((bulkEigenvaluesAsc b ε 0 2 : ℝ) : ℂ) • gammaVecP (-s) ∧
    bulkOp b ε 0 (gammaVecP s) = ((bulkEigenvaluesAsc b ε 0 3 : ℝ) : ℂ) • gammaVecP s ∧
    bulkOp b ε 0 (gammaVecD (-s)) = ((bulkEigenvaluesAsc b ε 0 4 : ℝ) : ℂ) • gammaVecD (-s) ∧
    bulkOp b ε 0 (gammaVec0 (-1)) = ((bulkEigenvaluesAsc b ε 0 5 : ℝ) : ℂ) • gammaVec0 (-1) ∧
    Submodule.span ℂ {gammaVecD s, gammaVecP (-s)} =
      Module.End.eigenspace (bulkOp b ε 0).toLinearMap ((-|ε| : ℝ) : ℂ) ∧
    Submodule.span ℂ {gammaVecP s, gammaVecD (-s)} =
      Module.End.eigenspace (bulkOp b ε 0).toLinearMap ((|ε| : ℝ) : ℂ) := by
  have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  have hortho := gammaVecs_orthonormal s hs
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := bulkEigenvaluesAsc_zero_eq hb hbe
  let lam := bulkEigenvaluesAsc b ε 0
  have hv0 : bulkOp b ε 0 (gammaVec0 1) = (lam 0 : ℂ) • gammaVec0 1 := by
    dsimp only [lam]; rw [e0]; convert gammaVec0_eig b ε 1 (Or.inl rfl) using 2; push_cast; ring
  have hv1 : bulkOp b ε 0 (gammaVecD s) = (lam 1 : ℂ) • gammaVecD s := by
    dsimp only [lam]; rw [e1]; convert gammaVecD_eig b ε s hs using 2; norm_cast; linarith
  have hv2 : bulkOp b ε 0 (gammaVecP (-s)) = (lam 2 : ℂ) • gammaVecP (-s) := by
    dsimp only [lam]; rw [e2]; convert gammaVecP_eig b ε (-s) hns using 2; norm_cast; linarith
  have hv3 : bulkOp b ε 0 (gammaVecP s) = (lam 3 : ℂ) • gammaVecP s := by
    dsimp only [lam]; rw [e3]; convert gammaVecP_eig b ε s hs using 2
    norm_cast; exact hs_abs.symm
  have hv4 : bulkOp b ε 0 (gammaVecD (-s)) = (lam 4 : ℂ) • gammaVecD (-s) := by
    dsimp only [lam]; rw [e4]; convert gammaVecD_eig b ε (-s) hns using 2; norm_cast; linarith
  have hv5 : bulkOp b ε 0 (gammaVec0 (-1)) = (lam 5 : ℂ) • gammaVec0 (-1) := by
    dsimp only [lam]; rw [e5]; convert gammaVec0_eig b ε (-1) (Or.inr rfl) using 2
    push_cast; ring
  let onb : OrthonormalBasis (Fin 6) ℂ SiteVec := OrthonormalBasis.mk hortho <| by
    rw [LinearIndependent.span_eq_top_of_card_eq_finrank hortho.linearIndependent (by simp)]
  have honb_eig : ∀ i : Fin 6, bulkOp b ε 0 (onb i) = (lam i : ℂ) • onb i := fun i ↦ by
    rw [OrthonormalBasis.coe_mk]
    fin_cases i <;> [exact hv0; exact hv1; exact hv2; exact hv3; exact hv4; exact hv5]
  have habs_pos : 0 < |ε| := abs_pos.mpr hε
  have hgap : |ε| < 3 * b + ε := by
    by_cases h : 0 ≤ ε <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (lt_of_not_ge h)]] <;> linarith
  have hne_abs : ∀ i : Fin 6, (i ≠ 1 → i ≠ 2 → lam i ≠ -|ε|) ∧
      (i ≠ 3 → i ≠ 4 → lam i ≠ |ε|) := fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine ⟨fun h1 h2 ↦ ?_, fun h3 h4 ↦ ?_⟩ <;>
      · first | exact absurd rfl h1 | exact absurd rfl h2 |
          exact absurd rfl h3 | exact absurd rfl h4 |
          (dsimp only [lam]; simp only [e0, e1, e2, e3, e4, e5]; linarith)
  have hlow_eq : Submodule.span ℂ {gammaVecD s, gammaVecP (-s)} =
      Module.End.eigenspace (bulkOp b ε 0).toLinearMap ((-|ε| : ℝ) : ℂ) := by
    simpa [onb] using span_two_eq_eigenspace_of_onb onb (p := 1) (q := 2) (by decide) lam
      honb_eig e1 e2 fun i ↦ (hne_abs i).1
  have hup_eq : Submodule.span ℂ {gammaVecP s, gammaVecD (-s)} =
      Module.End.eigenspace (bulkOp b ε 0).toLinearMap ((|ε| : ℝ) : ℂ) := by
    simpa [onb] using span_two_eq_eigenspace_of_onb onb (p := 3) (q := 4) (by decide) lam
      honb_eig e3 e4 fun i ↦ (hne_abs i).2
  exact ⟨hortho, hv0, hv1, hv2, hv3, hv4, hv5, hlow_eq, hup_eq⟩

/-- **Appendix A Proposition 2 ($\Gamma$-point band inversion)**: for $b > 0$ and
$\varepsilon > -b$, the six orthonormal modes `gammaVec0 (±1)`, `gammaVecD (±1)`, `gammaVecP (±1)`
diagonalize $\widehat{H}_{\mathrm{bulk}}(0)$ and invert across $\varepsilon = 0$: for
$\varepsilon < 0$ the lower middle bands ($-|\varepsilon| = \varepsilon$) are spanned by
`{gammaVecD (-1), gammaVecP 1}` and the upper middle bands ($|\varepsilon| = -\varepsilon$) by
`{gammaVecP (-1), gammaVecD 1}`, whereas for $\varepsilon > 0$ the lower and upper middle
eigenspaces invert to `{gammaVecD 1, gammaVecP (-1)}` and `{gammaVecP 1, gammaVecD (-1)}`. -/
theorem bulkOp_zero_band_inversion {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) :
    (ε < 0 →
      Orthonormal ℂ ![gammaVec0 1, gammaVecD (-1), gammaVecP 1,
        gammaVecP (-1), gammaVecD 1, gammaVec0 (-1)] ∧
      bulkOp b ε 0 (gammaVec0 1) = ((bulkEigenvaluesAsc b ε 0 0 : ℝ) : ℂ) • gammaVec0 1 ∧
      bulkOp b ε 0 (gammaVecD (-1)) = ((bulkEigenvaluesAsc b ε 0 1 : ℝ) : ℂ) • gammaVecD (-1) ∧
      bulkOp b ε 0 (gammaVecP 1) = ((bulkEigenvaluesAsc b ε 0 2 : ℝ) : ℂ) • gammaVecP 1 ∧
      bulkOp b ε 0 (gammaVecP (-1)) = ((bulkEigenvaluesAsc b ε 0 3 : ℝ) : ℂ) • gammaVecP (-1) ∧
      bulkOp b ε 0 (gammaVecD 1) = ((bulkEigenvaluesAsc b ε 0 4 : ℝ) : ℂ) • gammaVecD 1 ∧
      bulkOp b ε 0 (gammaVec0 (-1)) = ((bulkEigenvaluesAsc b ε 0 5 : ℝ) : ℂ) • gammaVec0 (-1) ∧
      Submodule.span ℂ {gammaVecD (-1), gammaVecP 1} =
        Module.End.eigenspace (bulkOp b ε 0).toLinearMap ((-|ε| : ℝ) : ℂ) ∧
      Submodule.span ℂ {gammaVecP (-1), gammaVecD 1} =
        Module.End.eigenspace (bulkOp b ε 0).toLinearMap ((|ε| : ℝ) : ℂ)) ∧
    (0 < ε →
      Orthonormal ℂ ![gammaVec0 1, gammaVecD 1, gammaVecP (-1),
        gammaVecP 1, gammaVecD (-1), gammaVec0 (-1)] ∧
      bulkOp b ε 0 (gammaVec0 1) = ((bulkEigenvaluesAsc b ε 0 0 : ℝ) : ℂ) • gammaVec0 1 ∧
      bulkOp b ε 0 (gammaVecD 1) = ((bulkEigenvaluesAsc b ε 0 1 : ℝ) : ℂ) • gammaVecD 1 ∧
      bulkOp b ε 0 (gammaVecP (-1)) = ((bulkEigenvaluesAsc b ε 0 2 : ℝ) : ℂ) • gammaVecP (-1) ∧
      bulkOp b ε 0 (gammaVecP 1) = ((bulkEigenvaluesAsc b ε 0 3 : ℝ) : ℂ) • gammaVecP 1 ∧
      bulkOp b ε 0 (gammaVecD (-1)) = ((bulkEigenvaluesAsc b ε 0 4 : ℝ) : ℂ) • gammaVecD (-1) ∧
      bulkOp b ε 0 (gammaVec0 (-1)) = ((bulkEigenvaluesAsc b ε 0 5 : ℝ) : ℂ) • gammaVec0 (-1) ∧
      Submodule.span ℂ {gammaVecD 1, gammaVecP (-1)} =
        Module.End.eigenspace (bulkOp b ε 0).toLinearMap ((-|ε| : ℝ) : ℂ) ∧
      Submodule.span ℂ {gammaVecP 1, gammaVecD (-1)} =
        Module.End.eigenspace (bulkOp b ε 0).toLinearMap ((|ε| : ℝ) : ℂ)) := by
  refine ⟨fun hε ↦ ?_, fun hε ↦ ?_⟩
  · simpa using bulkOp_zero_band_modes hb hbe hε.ne (Or.inr rfl) (by rw [abs_of_neg hε]; ring)
  · simpa using bulkOp_zero_band_modes hb hbe hε.ne' (Or.inl rfl) (by rw [abs_of_pos hε]; ring)

/-- **Appendix A Proposition 2 (unnormalized $\Gamma$-point eigenvectors)**: the exact
unnormalized vectors $\nu_2, \nu_3, \nu_4, \nu_5$ listed in Appendix A Proposition 2 are
eigenvectors of $\widehat{H}_{\mathrm{bulk}}(0)$ for $-|\varepsilon|$ and $|\varepsilon|$,
inverting across $\varepsilon = 0$. -/
theorem bulkOp_zero_printed_eigenvectors (b ε : ℝ) :
    let vA : SiteVec := WithLp.toLp 2 ![1, 0, -1, 1, 0, -1]
    let vB : SiteVec := WithLp.toLp 2 ![1, -2, 1, -1, 2, -1]
    let vC : SiteVec := WithLp.toLp 2 ![1, 0, -1, -1, 0, 1]
    let vD : SiteVec := WithLp.toLp 2 ![1, -2, 1, 1, -2, 1]
    (ε < 0 →
      bulkOp b ε 0 vA = ((-|ε| : ℝ) : ℂ) • vA ∧
      bulkOp b ε 0 vB = ((-|ε| : ℝ) : ℂ) • vB ∧
      bulkOp b ε 0 vC = ((|ε| : ℝ) : ℂ) • vC ∧
      bulkOp b ε 0 vD = ((|ε| : ℝ) : ℂ) • vD) ∧
    (0 < ε →
      bulkOp b ε 0 vC = ((-|ε| : ℝ) : ℂ) • vC ∧
      bulkOp b ε 0 vD = ((-|ε| : ℝ) : ℂ) • vD ∧
      bulkOp b ε 0 vA = ((|ε| : ℝ) : ℂ) • vA ∧
      bulkOp b ε 0 vB = ((|ε| : ℝ) : ℂ) • vB) := by
  intro vA vB vC vD
  have hvA : vA = (2 : ℂ) • gammaVecP 1 := by
    ext j; fin_cases j <;> simp [vA, gammaVecP_apply]
  have hvB : vB = (Real.sqrt 12 : ℂ) • gammaVecD (-1) := by
    ext j; fin_cases j <;> simp [vB, gammaVecD_apply]
  have hvC : vC = (2 : ℂ) • gammaVecP (-1) := by
    ext j; fin_cases j <;> simp [vC, gammaVecP_apply]
  have hvD : vD = (Real.sqrt 12 : ℂ) • gammaVecD 1 := by
    ext j; fin_cases j <;> simp [vD, gammaVecD_apply]
  have hA : bulkOp b ε 0 vA = (ε : ℂ) • vA := by
    rw [hvA, map_smul, gammaVecP_eig b ε 1 (Or.inl rfl), smul_comm]; simp
  have hB : bulkOp b ε 0 vB = (ε : ℂ) • vB := by
    rw [hvB, map_smul, gammaVecD_eig b ε (-1) (Or.inr rfl), smul_comm]; simp
  have hC : bulkOp b ε 0 vC = (-ε : ℂ) • vC := by
    rw [hvC, map_smul, gammaVecP_eig b ε (-1) (Or.inr rfl), smul_comm]; simp
  have hD : bulkOp b ε 0 vD = (-ε : ℂ) • vD := by
    rw [hvD, map_smul, gammaVecD_eig b ε 1 (Or.inl rfl), smul_comm]; simp
  refine ⟨fun hε ↦ ?_, fun hε ↦ ?_⟩
  · simp [hA, hB, hC, hD, abs_of_neg hε]
  · simp [hA, hB, hC, hD, abs_of_pos hε]

end Papers.arxiv_2504_09565

end
