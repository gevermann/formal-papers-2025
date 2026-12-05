module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Stephenson, "A discrete Schwarzian
   derivative via circle packing", arXiv:2503.06334, https://arxiv.org/abs/2503.06334. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06334.FlowerLayout

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Uniform Flowers, the Hidden Disc, and Extremal Univalent Flowers

Formalization of Sections 5.1 and 5.2 of Kenneth Stephenson's "A discrete Schwarzian derivative
via circle packing" (`arXiv:2503.06334`): branched and univalent uniform `n`-flowers with exact
schwarzians (`E:alpha`, `E:S4`), monotonicity and asymptotic limit of `uniformSchwarzian`, the
hidden circumscribing disc (`F:unif_disc`) and its Möbius-geometric converse, extremal univalent
`n`-flowers (`F:extremal`) with sharp upper bound on `u_i`, uniqueness up to `PSL(2, ℂ)`, exact
schwarzian multiset (repaired Lemma of §5.2), and counterexample to the literal final entry
`(n - 2) / √3` (Erratum #2). Verified under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_06334

open Complex Matrix OnePoint Set SphericalPacking
open scoped MatrixGroups Pointwise

/-! ### Part 1: Uniform Flowers and the Hidden Disc (§5.1) -/

/-- Center `((1 + r) : ℂ) * (sin θ - I * cos θ)` of a uniform petal of half-angle `α` at
angular position `θ`. -/
def uniformPetalCenter (α θ : ℝ) : ℂ :=
  ((1 + uniformPetalRadius α : ℝ) : ℂ) * ((Real.sin θ : ℂ) - (Real.cos θ : ℂ) * Complex.I)
theorem uniformPetalCenter_def (α θ : ℝ) :
    uniformPetalCenter α θ =
      ((1 + uniformPetalRadius α : ℝ) : ℂ) *
        ((Real.sin θ : ℂ) - (Real.cos θ : ℂ) * Complex.I) := by rfl

private lemma hermMatrix_psl_sl (m : SL(2, ℂ)) (D : GeneralizedDisc) :
    ((m : PSL(2, ℂ)) • D).hermMatrix =
      (m : Matrix (Fin 2) (Fin 2) ℂ).adjugateᴴ * D.hermMatrix *
        (m : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
  rw [GeneralizedDisc.pslMk_smul, GeneralizedDisc.hermMatrix_smul,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, m.det_coe, norm_one, inv_one, one_smul]

private lemma ofReal_cos_add_sin_mul_I_mul_sub (x : ℝ) :
    ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) *
      ((Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I) = 1 := by
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, mul_one, add_zero, sub_zero] <;>
    nlinarith [Real.sin_sq_add_cos_sq x]

private def rotSL (φ : ℝ) : SL(2, ℂ) :=
  ⟨Matrix.of ![![(Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I, 0],
      ![0, (Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I]],
    by rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero]; exact ofReal_cos_add_sin_mul_I_mul_sub (φ / 2)⟩

private lemma rotSL_smul_ofBall (φ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (rotSL φ : PSL(2, ℂ)) • GeneralizedDisc.ofBall c r hr =
      GeneralizedDisc.ofBall (((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) * c) r hr := by
  set u : ℂ := (Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I
  set v : ℂ := (Real.cos (φ / 2) : ℂ) - (Real.sin (φ / 2) : ℂ) * Complex.I
  set w : ℂ := (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I
  have huv : u * v = 1 := ofReal_cos_add_sin_mul_I_mul_sub (φ / 2)
  have hsu : (starRingEnd ℂ) u = v := by
    simp only [u, v, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hsv : (starRingEnd ℂ) v = u := by
    simp only [u, v, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hu2 : u * u = w := by
    have hc : Real.cos φ = Real.cos (2 * (φ / 2)) := by ring_nf
    have hs : Real.sin φ = Real.sin (2 * (φ / 2)) := by ring_nf
    apply Complex.ext <;>
      simp only [u, w, hc, hs, Real.cos_two_mul, Real.sin_two_mul, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, add_zero, sub_zero] <;>
      nlinarith [Real.sin_sq_add_cos_sq (φ / 2)]
  have hv2 : v * v = (starRingEnd ℂ) w := by rw [← hsu, ← map_mul, hu2]
  have hns : Complex.normSq (w * c) = Complex.normSq c := by
    rw [Complex.normSq_mul, show Complex.normSq w = 1 by
      rw [Complex.normSq_apply]
      simp only [w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        add_zero, sub_zero]; nlinarith [Real.sin_sq_add_cos_sq φ], one_mul]
  apply GeneralizedDisc.hermMatrix_injective; rw [hermMatrix_psl_sl]
  have hmat : (rotSL φ : Matrix (Fin 2) (Fin 2) ℂ) = !![u, 0; 0, v] := rfl
  have hadj : (!![u, 0; 0, v] : Matrix (Fin 2) (Fin 2) ℂ).adjugate = !![v, 0; 0, u] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  rw [hmat, hadj]; ext i j; fin_cases i <;> fin_cases j
  · change (!![v, 0; 0, u]ᴴ * (GeneralizedDisc.ofBall c r hr).hermMatrix * !![v, 0; 0, u]) 0 0 =
      (GeneralizedDisc.ofBall (w * c) r hr).hermMatrix 0 0
    rw [show (!![v, 0; 0, u]ᴴ * (GeneralizedDisc.ofBall c r hr).hermMatrix * !![v, 0; 0, u]) 0 0 =
        u * ((r : ℂ)⁻¹ * v) by
      simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralizedDisc.hermMatrix_def, RCLike.star_def,
        hsv]; ring]
    rw [GeneralizedDisc.hermMatrix_zero_zero, GeneralizedDisc.alpha_ofBall]
    push_cast; linear_combination (1 / (r : ℂ)) * huv
  · change (!![v, 0; 0, u]ᴴ * (GeneralizedDisc.ofBall c r hr).hermMatrix * !![v, 0; 0, u]) 0 1 =
      (GeneralizedDisc.ofBall (w * c) r hr).hermMatrix 0 1
    rw [show (!![v, 0; 0, u]ᴴ * (GeneralizedDisc.ofBall c r hr).hermMatrix * !![v, 0; 0, u]) 0 1 =
        u * (-(c / (r : ℂ)) * u) by
      simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralizedDisc.hermMatrix_def, RCLike.star_def,
        hsv]; ring]
    rw [GeneralizedDisc.hermMatrix_zero_one, GeneralizedDisc.beta_ofBall, ← hu2]; ring
  · change (!![v, 0; 0, u]ᴴ * (GeneralizedDisc.ofBall c r hr).hermMatrix * !![v, 0; 0, u]) 1 0 =
      (GeneralizedDisc.ofBall (w * c) r hr).hermMatrix 1 0
    rw [show (!![v, 0; 0, u]ᴴ * (GeneralizedDisc.ofBall c r hr).hermMatrix * !![v, 0; 0, u]) 1 0 =
        v * (-((starRingEnd ℂ) c / (r : ℂ)) * v) by
      simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralizedDisc.hermMatrix_def, RCLike.star_def,
        hsu]; ring]
    rw [GeneralizedDisc.hermMatrix_one_zero, GeneralizedDisc.beta_ofBall, RCLike.star_def,
      map_div₀, map_neg, map_mul, Complex.conj_ofReal, ← hv2]; ring
  · change (!![v, 0; 0, u]ᴴ * (GeneralizedDisc.ofBall c r hr).hermMatrix * !![v, 0; 0, u]) 1 1 =
      (GeneralizedDisc.ofBall (w * c) r hr).hermMatrix 1 1
    rw [show (!![v, 0; 0, u]ᴴ * (GeneralizedDisc.ofBall c r hr).hermMatrix * !![v, 0; 0, u]) 1 1 =
        v * (((Complex.normSq c : ℂ) - (r : ℂ) ^ 2) / (r : ℂ) * u) by
      simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralizedDisc.hermMatrix_def, RCLike.star_def,
        hsu]; ring]
    rw [GeneralizedDisc.hermMatrix_one_one, GeneralizedDisc.gamma_ofBall, hns]
    push_cast; linear_combination (((Complex.normSq c : ℂ) - (r : ℂ) ^ 2) / (r : ℂ)) * huv

private lemma rot_mul_uniformPetalCenter (α θ φ : ℝ) :
    ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) * uniformPetalCenter α θ =
      uniformPetalCenter α (θ + φ) := by
  rw [uniformPetalCenter_def, uniformPetalCenter_def, Real.sin_add, Real.cos_add]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, add_zero, sub_zero, zero_sub] <;> ring

private lemma dist_zero_uniformPetalCenter {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) (θ : ℝ) :
    dist (0 : ℂ) (uniformPetalCenter α θ) = 1 + uniformPetalRadius α := by
  have hr := uniformPetalRadius_pos hα0 hα
  rw [uniformPetalCenter_def, dist_zero_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith),
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub,
        add_zero]; nlinarith [Real.sin_sq_add_cos_sq θ]), mul_one]

private lemma dist_uniformPetalCenter {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) (θ₁ θ₂ : ℝ) :
    dist (uniformPetalCenter α θ₁) (uniformPetalCenter α θ₂) =
      2 * (1 + uniformPetalRadius α) * |Real.sin ((θ₁ - θ₂) / 2)| := by
  have hr := uniformPetalRadius_pos hα0 hα
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [uniformPetalCenter_def, uniformPetalCenter_def, dist_eq_norm, ← Complex.normSq_eq_norm_sq,
    ← mul_sub, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
  have hre : ((Real.sin θ₁ : ℂ) - (Real.cos θ₁ : ℂ) * Complex.I -
      ((Real.sin θ₂ : ℂ) - (Real.cos θ₂ : ℂ) * Complex.I)).re = Real.sin θ₁ - Real.sin θ₂ := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero]; ring
  have him : ((Real.sin θ₁ : ℂ) - (Real.cos θ₁ : ℂ) * Complex.I -
      ((Real.sin θ₂ : ℂ) - (Real.cos θ₂ : ℂ) * Complex.I)).im = Real.cos θ₂ - Real.cos θ₁ := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero]; ring
  rw [hre, him, mul_pow, mul_pow, sq_abs]
  have hcos : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((θ₁ - θ₂) / 2)
    rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)]
  nlinarith [Real.cos_sub θ₁ θ₂, Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]

private lemma one_add_uniformPetalRadius_mul_sin {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) :
    (1 + uniformPetalRadius α) * Real.sin α = uniformPetalRadius α := by
  have hsin1 : Real.sin α < 1 := by
    simpa using Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hα
  rw [uniformPetalRadius_def]; field_simp [(sub_pos.mpr hsin1).ne']; ring

private lemma uniformPetalCenter_add_int_two_pi (α θ : ℝ) (m : ℤ) :
    uniformPetalCenter α (θ + (m : ℝ) * (2 * Real.pi)) = uniformPetalCenter α θ := by
  rw [uniformPetalCenter_def, uniformPetalCenter_def,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

private lemma uniform_angle_pos {n k : ℕ} (hk : 0 < k) (hkn : 2 * k < n) :
    0 < (k : ℝ) * Real.pi / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have := Real.pi_pos; positivity

private lemma uniform_angle_lt {n k : ℕ} (hkn : 2 * k < n) :
    (k : ℝ) * Real.pi / n < Real.pi / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkn' : (2 : ℝ) * k < n := by exact_mod_cast hkn
  rw [div_lt_div_iff₀ hn (by norm_num)]; nlinarith [Real.pi_pos]

private lemma uniform_patch_intrinsicSchwarzian {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    {P : GeometricPatch} (hr : 0 < uniformPetalRadius α) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hcv : P.cv = GeneralizedDisc.ofBall 0 1 zero_lt_one)
    (hcw : P.cw = GeneralizedDisc.ofBall
      (-((1 + uniformPetalRadius α : ℝ) : ℂ) * Complex.I) (uniformPetalRadius α) hr)
    (hca : P.ca = GeneralizedDisc.ofBall (((1 + uniformPetalRadius α : ℝ) : ℂ) *
      (((σ * Real.sin (2 * α) : ℝ) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I))
      (uniformPetalRadius α) hr)
    (hcb : P.cb = GeneralizedDisc.ofBall (((1 + uniformPetalRadius α : ℝ) : ℂ) *
      (((-(σ * Real.sin (2 * α)) : ℝ) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I))
      (uniformPetalRadius α) hr) :
    P.intrinsicSchwarzian = 1 - 2 * σ * Real.cos α / Real.sqrt 3 := by
  set r := uniformPetalRadius α
  have hsin0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hsin1 : Real.sin α < 1 := by
    simpa using Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hα
  have hsc := Real.sin_sq_add_cos_sq α; have h2s := Real.sin_two_mul α
  have h2c := Real.cos_two_mul α
  have hr_eq : r = Real.sin α / (1 - Real.sin α) := uniformPetalRadius_def α
  generalize hsα : Real.sin α = sα at hsin0 hsin1 hsc h2s hr_eq
  generalize hcα : Real.cos α = cα at hsc h2s h2c
  set u : ℂ := (cα : ℂ) + (sα : ℂ) * Complex.I; set v : ℂ := (cα : ℂ) - (sα : ℂ) * Complex.I
  have h1ms : (1 : ℝ) - sα ≠ 0 := (sub_pos.mpr hsin1).ne'
  have hsC : (sα : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin0.ne'
  have h1r : (1 + r) / r = 1 / sα := by rw [hr_eq]; field_simp [hsin0.ne', h1ms]; ring
  have h12r : ((1 + r) ^ 2 - r ^ 2) / r = (1 + sα) / sα := by
    rw [hr_eq]; field_simp [hsin0.ne', h1ms]; ring
  have hinvr : 1 / r = (1 - sα) / sα := by rw [hr_eq]; field_simp [hsin0.ne', h1ms]
  have hdisc_H (z : ℂ) (hz : Complex.normSq z = 1) :
      (GeneralizedDisc.ofBall (((1 + r : ℝ) : ℂ) * z) r hr).hermMatrix =
        ((1 / sα : ℝ) : ℂ) • Matrix.of ![![((1 - sα : ℝ) : ℂ), -z],
          ![-(starRingEnd ℂ) z, ((1 + sα : ℝ) : ℂ)]] := by
    have hns : Complex.normSq (1 + (r : ℂ)) * Complex.normSq z = (1 + r) ^ 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_ofReal, hz, mul_one, sq]
    ext i j; fin_cases i <;> fin_cases j
    · simpa [GeneralizedDisc.hermMatrix_def] using
        show ((1 / r : ℝ) : ℂ) = ((1 / sα : ℝ) : ℂ) * ((1 - sα : ℝ) : ℂ) by
          rw [hinvr]; push_cast; ring
    · simpa [GeneralizedDisc.hermMatrix_def] using
        show -(((1 + r : ℝ) : ℂ) * z) / (r : ℂ) = ((1 / sα : ℝ) : ℂ) * (-z) by
          rw [neg_div, mul_div_right_comm, ← Complex.ofReal_div, h1r]; push_cast; ring
    · simpa [GeneralizedDisc.hermMatrix_def] using
        show (starRingEnd ℂ) (-(((1 + r : ℝ) : ℂ) * z) / (r : ℂ)) =
            ((1 / sα : ℝ) : ℂ) * (-(starRingEnd ℂ) z) by
          simp only [map_div₀, map_neg, map_mul, Complex.conj_ofReal]
          rw [neg_div, mul_div_right_comm, ← Complex.ofReal_div, h1r]; push_cast; ring
    · simpa [GeneralizedDisc.hermMatrix_def, ← Complex.ofReal_mul, hns] using
        show (((1 + r) ^ 2 - r ^ 2 : ℝ) : ℂ) / (r : ℂ) = ((1 / sα : ℝ) : ℂ) * ((1 + sα : ℝ) : ℂ) by
          rw [← Complex.ofReal_div, h12r]; push_cast; ring
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2 * v, 2 * Complex.I * u], ![1, Complex.I]]
  have hdet : M.det = ((4 * sα : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]; simp only [M, u, v, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rw [hdet]; exact_mod_cast (by linarith :
    4 * sα ≠ 0))
  obtain ⟨s, sc, hsu_gl⟩ :=
    Matrix.GeneralLinearGroup.exists_toGL_mul_scalar_eq (Matrix.GeneralLinearGroup.mk'' M hM)
  have hsmul (D E : GeneralizedDisc)
      (hH : M.adjugateᴴ * D.hermMatrix * M.adjugate = ((4 * sα : ℝ) : ℂ) • E.hermMatrix) :
      (s : PSL(2, ℂ)) • D = E := by
    have hcomm : Matrix.GeneralLinearGroup.scalar (Fin 2) sc * (s : GL (Fin 2) ℂ) =
        (s : GL (Fin 2) ℂ) * Matrix.GeneralLinearGroup.scalar (Fin 2) sc := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    rw [GeneralizedDisc.pslMk_smul, ← GeneralizedDisc.scalar_smul sc ((s : GL (Fin 2) ℂ) • D),
      ← mul_smul, hcomm, hsu_gl]
    apply GeneralizedDisc.hermMatrix_injective; rw [GeneralizedDisc.hermMatrix_smul]
    change (‖M.det‖⁻¹ : ℝ) • (M.adjugateᴴ * D.hermMatrix * M.adjugate) = E.hermMatrix
    rw [hdet, Complex.norm_real, Real.norm_of_nonneg (by linarith), hH]
    ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
    have h4s : ((4 * sα : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [Complex.ofReal_inv, inv_mul_cancel₀ h4s, one_mul]
  have hadj : M.adjugate = Matrix.of ![![Complex.I, -2 * Complex.I * u], ![-1, 2 * v]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.adjugate_fin_two]
  have hsu : (starRingEnd ℂ) u = v := by
    simp only [u, v, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hsv : (starRingEnd ℂ) v = u := by
    simp only [u, v, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hmul_H (z : ℂ) (hz : Complex.normSq z = 1) (E : GeneralizedDisc)
      (hE : M.adjugateᴴ * Matrix.of ![![((1 - sα : ℝ) : ℂ), -z],
        ![-(starRingEnd ℂ) z, ((1 + sα : ℝ) : ℂ)]] * M.adjugate =
        ((4 * sα ^ 2 : ℝ) : ℂ) • E.hermMatrix) :
      (s : PSL(2, ℂ)) • GeneralizedDisc.ofBall (((1 + r : ℝ) : ℂ) * z) r hr = E := by
    refine hsmul _ E ?_
    rw [hdisc_H z hz, Matrix.mul_smul, Matrix.smul_mul, hE, smul_smul]
    congr 1; push_cast; field_simp [hsC]
  have hc2 : cα ^ 2 = 1 - sα ^ 2 := by linarith
  have hc3 : cα ^ 3 = cα * (1 - sα ^ 2) := by rw [pow_succ, hc2]; ring
  have hc4 : cα ^ 4 = (1 - sα ^ 2) ^ 2 := by rw [show cα ^ 4 = (cα ^ 2) ^ 2 by ring, hc2]
  have hm_cv : (s : PSL(2, ℂ)) • GeneralizedDisc.ofBall 0 1 zero_lt_one = normCenter := by
    refine hsmul _ _ ?_; rw [hadj]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [normCenter_def, Matrix.mul_apply, Fin.sum_univ_two, GeneralizedDisc.hermMatrix_def,
        RCLike.star_def, hsu, hsv, u, v] <;> ring
  have hm_cw : (s : PSL(2, ℂ)) • GeneralizedDisc.ofBall
      (-((1 + r : ℝ) : ℂ) * Complex.I) r hr = normC0 := by
    rw [show -((1 + r : ℝ) : ℂ) * Complex.I = ((1 + r : ℝ) : ℂ) * (-Complex.I) by ring]
    refine hmul_H (-Complex.I) (by simp) _ ?_; rw [hadj]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [normC0_def, Matrix.mul_apply, Fin.sum_univ_two, GeneralizedDisc.hermMatrix_def,
        RCLike.star_def, hsu, hsv, u, v, sq] <;> ring
  have hstep_ball (ε : ℝ) (hε : ε ^ 2 = 1) (t : ℝ) (ht : t = 2 * (1 - ε) * cα) :
      (s : PSL(2, ℂ)) • GeneralizedDisc.ofBall (((1 + r : ℝ) : ℂ) *
        (((ε * Real.sin (2 * α) : ℝ) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I)) r hr =
      normPetal t 1 zero_lt_one := by
    set z : ℂ := ((ε * Real.sin (2 * α) : ℝ) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I
    have hz : Complex.normSq z = 1 := by
      rw [Complex.normSq_apply]; simp only [z, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, zero_sub, add_zero]
      nlinarith [hε, Real.sin_sq_add_cos_sq (2 * α)]
    refine hmul_H z hz _ ?_; rw [hadj, ht]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [z, h2s, h2c, normPetal_def, Matrix.mul_apply, Fin.sum_univ_two,
        GeneralizedDisc.hermMatrix_def, RCLike.star_def, Complex.normSq_apply,
        hsu, hsv, u, v, sq] <;>
      ring_nf <;> (try rw [hε]) <;> (try rw [hc4]) <;> (try rw [hc3]) <;> (try rw [hc2]) <;> ring
  have hm_plus := hstep_ball 1 (by norm_num) 0 (by ring)
  have hm_minus := hstep_ball (-1) (by norm_num) (4 * cα) (by ring)
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · have hF : ((s : PSL(2, ℂ)) • P).faceF = sit1Face := TangentTriple.ext
      (by rw [GeometricPatch.faceF_d0, GeometricPatch.cv_smul, hcv, hm_cv, sit1Face_d0])
      (by rw [GeometricPatch.faceF_d1, GeometricPatch.cw_smul, hcw, hm_cw, sit1Face_d1])
      (by rw [GeometricPatch.faceF_d2, GeometricPatch.ca_smul, hca, sit1Face_d2, normC1_def]
          simpa using hm_plus)
    have hcb' : ((s : PSL(2, ℂ)) • P).cb = normPetal (4 * cα) 1 zero_lt_one := by
      rw [GeometricPatch.cb_smul, hcb]; simpa using hm_minus
    rw [← GeometricPatch.intrinsicSchwarzian_smul (s : PSL(2, ℂ)) P,
      sit1_intrinsicSchwarzian hF hcb']; ring
  · set T := Matrix.ProjectiveSpecialLinearGroup.upperRightHom ((-(4 * cα) : ℝ) : ℂ)
    have hTC : T • normCenter = normCenter := by
      rw [normCenter_def]; exact ((exists_real_smul_upperHalfPlane_lowerHalfPlaneAt _).mpr
        ⟨-(4 * cα), rfl⟩).1
    have hT0 : T • normC0 = normC0 := by
      rw [normC0_def]; exact ((exists_real_smul_upperHalfPlane_lowerHalfPlaneAt _).mpr
        ⟨-(4 * cα), rfl⟩).2
    have hTp (a : ℝ) : T • normPetal a 1 zero_lt_one = normPetal (a - 4 * cα) 1 zero_lt_one := by
      apply GeneralizedDisc.hermMatrix_injective
      dsimp only [T]
      rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply, hermMatrix_psl_sl]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, normPetal_def,
          GeneralizedDisc.hermMatrix_def, Matrix.SpecialLinearGroup.transvection_coe,
          Complex.normSq_apply, RCLike.star_def, map_ofNat] <;> ring
    have hF : ((T * (s : PSL(2, ℂ))) • P).faceF = sit1Face := TangentTriple.ext
      (by rw [GeometricPatch.faceF_d0, GeometricPatch.cv_smul, mul_smul, hcv, hm_cv, hTC,
        sit1Face_d0])
      (by rw [GeometricPatch.faceF_d1, GeometricPatch.cw_smul, mul_smul, hcw, hm_cw, hT0,
        sit1Face_d1])
      (by rw [GeometricPatch.faceF_d2, GeometricPatch.ca_smul, mul_smul, hca,
          show (s : PSL(2, ℂ)) • _ = normPetal (4 * cα) 1 zero_lt_one from by simpa using hm_minus,
          hTp, sub_self, sit1Face_d2, normC1_def])
    have hcb' : ((T * (s : PSL(2, ℂ))) • P).cb = normPetal (-(4 * cα)) 1 zero_lt_one := by
      rw [GeometricPatch.cb_smul, mul_smul, hcb,
        show (s : PSL(2, ℂ)) • _ = normPetal 0 1 zero_lt_one from by simpa using hm_plus, hTp,
        zero_sub]
    rw [← GeometricPatch.intrinsicSchwarzian_smul (T * (s : PSL(2, ℂ))) P,
      sit1_intrinsicSchwarzian hF hcb']; ring

/-- Branched uniform `n`-flower of winding number `k` (`0 < k`, `2 k < n`) around the unit disc
`ofBall 0 1`, with all `n` petals of common Euclidean radius `uniformPetalRadius (k π / n)`. -/
def branchedUniformFlower (n k : ℕ) (hk : 0 < k) (hkn : 2 * k < n) : ClosedFlower n (by omega) :=
  let α : ℝ := (k : ℝ) * Real.pi / n
  have hα0 : 0 < α := uniform_angle_pos hk hkn
  have hα : α < Real.pi / 2 := uniform_angle_lt hkn
  let r : ℝ := uniformPetalRadius α; have hr : 0 < r := uniformPetalRadius_pos hα0 hα
  { center := GeneralizedDisc.ofBall 0 1 zero_lt_one
    petal := fun i ↦ GeneralizedDisc.ofBall (uniformPetalCenter α (2 * (i.1 : ℝ) * α)) r hr
    tangCenter := fun i ↦ (GeneralizedDisc.areTangent_ofBall_iff zero_lt_one hr).mpr
      (dist_zero_uniformPetalCenter hα0 hα _)
    tangAdj := fun i ↦ (GeneralizedDisc.areTangent_ofBall_iff hr hr).mpr <| by
      rw [dist_uniformPetalCenter hα0 hα]
      have hsin0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
      have hstep : |Real.sin ((2 * (i.1 : ℝ) * α -
          2 * ((finNext (by omega : 3 ≤ n) i).1 : ℝ) * α) / 2)| = Real.sin α := by
        rw [finNext_val]; by_cases hlt : i.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one,
            show (2 * (i.1 : ℝ) * α - 2 * ((i.1 : ℝ) + 1) * α) / 2 = -α by ring,
            Real.sin_neg, abs_neg, abs_of_pos hsin0]
        · have hi : i.1 + 1 = n := by omega
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have hi' : (i.1 : ℝ) = (n : ℝ) - 1 := by
            have : (i.1 : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hi
            linarith
          rw [hi, Nat.mod_self, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
            show 2 * (i.1 : ℝ) * α / 2 = -α + (k : ℤ) * Real.pi by
              dsimp [α]; rw [hi']; push_cast; field_simp [hn0]; ring,
            Real.sin_add_int_mul_pi, Real.sin_neg, abs_mul, abs_neg, abs_of_pos hsin0,
            show |((-1 : ℝ) ^ (k : ℤ))| = 1 by simp, one_mul]
      rw [hstep, mul_assoc, one_add_uniformPetalRadius_mul_sin hα0 hα]; ring }

@[simp] theorem branchedUniformFlower_center (n k : ℕ) (hk : 0 < k) (hkn : 2 * k < n) :
    (branchedUniformFlower n k hk hkn).center = GeneralizedDisc.ofBall 0 1 zero_lt_one := by rfl

theorem branchedUniformFlower_petal (n k : ℕ) (hk : 0 < k) (hkn : 2 * k < n) (i : Fin n)
    (hr : 0 < uniformPetalRadius ((k : ℝ) * Real.pi / n)) :
    (branchedUniformFlower n k hk hkn).petal i =
      GeneralizedDisc.ofBall
        (uniformPetalCenter ((k : ℝ) * Real.pi / n) (2 * (i.1 : ℝ) * ((k : ℝ) * Real.pi / n)))
        (uniformPetalRadius ((k : ℝ) * Real.pi / n)) hr := by rfl

/-- Univalent uniform `n`-flower (`k = 1`, `n ≥ 3`). -/
def uniformFlower (n : ℕ) (hn : 3 ≤ n) : ClosedFlower n hn :=
  branchedUniformFlower n 1 one_pos (by omega)
theorem uniformFlower_def (n : ℕ) (hn : 3 ≤ n) :
    uniformFlower n hn = branchedUniformFlower n 1 one_pos (by omega) := by rfl

/-- Every spoke of `branchedUniformFlower n k` has intrinsic schwarzian
`uniformSchwarzianAngle (k π / n) = 1 - 2 cos (k π / n) / √3`. -/
theorem branchedUniformFlower_schwarzian (n k : ℕ) (hk : 0 < k) (hkn : 2 * k < n) (i : Fin n) :
    (branchedUniformFlower n k hk hkn).schwarzian i =
      uniformSchwarzianAngle ((k : ℝ) * Real.pi / n) := by
  set α : ℝ := (k : ℝ) * Real.pi / n
  have hα0 : 0 < α := uniform_angle_pos hk hkn; have hα : α < Real.pi / 2 := uniform_angle_lt hkn
  have hr : 0 < uniformPetalRadius α := uniformPetalRadius_pos hα0 hα
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hna : (n : ℝ) * α = (k : ℝ) * Real.pi := by dsimp [α]; field_simp [hn0]
  set φ : ℝ := -(2 * (i.1 : ℝ) * α)
  set Q : GeometricPatch :=
    (rotSL φ : PSL(2, ℂ)) • ((branchedUniformFlower n k hk hkn).patch i).flip
  have hQ_cv : Q.cv = GeneralizedDisc.ofBall 0 1 zero_lt_one := by
    rw [GeometricPatch.cv_smul, GeometricPatch.flip_def]; dsimp only
    rw [ClosedFlower.patch_cw, branchedUniformFlower_center, rotSL_smul_ofBall, mul_zero]
  have hQ_cw : Q.cw = GeneralizedDisc.ofBall
      (-((1 + uniformPetalRadius α : ℝ) : ℂ) * Complex.I) (uniformPetalRadius α) hr := by
    rw [GeometricPatch.cw_smul, GeometricPatch.flip_def]; dsimp only
    rw [ClosedFlower.patch_cv, branchedUniformFlower_petal n k hk hkn i hr, rotSL_smul_ofBall,
      rot_mul_uniformPetalCenter, show 2 * (i.1 : ℝ) * α + φ = 0 by dsimp [φ]; ring]
    congr 1; rw [uniformPetalCenter_def, Real.sin_zero, Real.cos_zero]; push_cast; ring
  have hQ_ca : Q.ca = GeneralizedDisc.ofBall (((1 + uniformPetalRadius α : ℝ) : ℂ) *
      (((1 * Real.sin (2 * α) : ℝ) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I))
      (uniformPetalRadius α) hr := by
    rw [GeometricPatch.ca_smul, GeometricPatch.flip_def]; dsimp only
    rw [ClosedFlower.patch_cb, branchedUniformFlower_petal n k hk hkn _ hr, rotSL_smul_ofBall,
      rot_mul_uniformPetalCenter]
    have harg : uniformPetalCenter α (2 * ((finNext (by omega : 3 ≤ n) i).1 : ℝ) * α + φ) =
        uniformPetalCenter α (2 * α) := by
      rw [finNext_val]; by_cases hlt : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]; congr 1; dsimp [φ]; ring
      · have hi : i.1 + 1 = n := by omega
        have hi' : (i.1 : ℝ) = (n : ℝ) - 1 := by
          have : (i.1 : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hi
          linarith
        rw [hi, Nat.mod_self, Nat.cast_zero, mul_zero, zero_mul, zero_add]
        have hφ_eq : φ = 2 * α + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp [φ]; rw [hi']; push_cast; linarith [hna]
        rw [hφ_eq]; exact uniformPetalCenter_add_int_two_pi α (2 * α) (-(k : ℤ))
    rw [harg, uniformPetalCenter_def, one_mul]
  have hQ_cb : Q.cb = GeneralizedDisc.ofBall (((1 + uniformPetalRadius α : ℝ) : ℂ) *
      (((-(1 * Real.sin (2 * α)) : ℝ) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I))
      (uniformPetalRadius α) hr := by
    rw [GeometricPatch.cb_smul, GeometricPatch.flip_def]; dsimp only
    rw [ClosedFlower.patch_ca, branchedUniformFlower_petal n k hk hkn _ hr, rotSL_smul_ofBall,
      rot_mul_uniformPetalCenter]
    have harg : uniformPetalCenter α (2 * ((finPrev (by omega : 3 ≤ n) i).1 : ℝ) * α + φ) =
        uniformPetalCenter α (-(2 * α)) := by
      rw [finPrev_val]; by_cases h0 : i.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
          linarith
        have hφ_eq : 2 * ((n - 1 : ℕ) : ℝ) * α + φ =
            -(2 * α) + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp [φ]; rw [h0, hn1]; push_cast; linarith [hna]
        rw [hφ_eq]; exact uniformPetalCenter_add_int_two_pi α (-(2 * α)) (k : ℤ)
      · have hmod : (i.1 + n - 1) % n = i.1 - 1 := by
          rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.1 - 1 < n)]
        have hi1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
          have : ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) := by
            exact_mod_cast (by omega : i.1 - 1 + 1 = i.1)
          linarith
        rw [hmod, hi1]; congr 1; dsimp [φ]; ring
    rw [harg]; congr 1; rw [uniformPetalCenter_def, Real.sin_neg, Real.cos_neg]; push_cast; ring
  rw [ClosedFlower.schwarzian_def, ← GeometricPatch.intrinsicSchwarzian_flip,
    ← GeometricPatch.intrinsicSchwarzian_smul (rotSL φ : PSL(2, ℂ)),
    uniform_patch_intrinsicSchwarzian hα0 hα hr (by norm_num) hQ_cv hQ_cw hQ_ca hQ_cb,
    uniformSchwarzianAngle_def]; ring

/-- Every spoke of `uniformFlower n hn` has intrinsic schwarzian `uniformSchwarzian n`. -/
theorem uniformFlower_schwarzian (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (uniformFlower n hn).schwarzian i = uniformSchwarzian n := by
  simpa [uniformFlower_def, uniformSchwarzian_def] using
    branchedUniformFlower_schwarzian n 1 one_pos (by omega) i

/-- Every uniform `n`-flower (`n ≥ 3`) is univalent. -/
theorem uniformFlower_isUnivalent (n : ℕ) (hn : 3 ≤ n) : (uniformFlower n hn).IsUnivalent := by
  set α : ℝ := Real.pi / n
  have hα0 : 0 < α := by simpa using uniform_angle_pos (n := n) (k := 1) one_pos (by omega)
  have hα : α < Real.pi / 2 := by simpa using uniform_angle_lt (n := n) (k := 1) (by omega)
  set r : ℝ := uniformPetalRadius α; have hr : 0 < r := uniformPetalRadius_pos hα0 hα
  rw [ClosedFlower.isUnivalent_iff]; intro i j hij
  rw [uniformFlower_def, branchedUniformFlower_petal n 1 one_pos (by omega) i (by simpa using hr),
    branchedUniformFlower_petal n 1 one_pos (by omega) j (by simpa using hr)]
  simp only [Nat.cast_one, one_mul]
  set c₁ := uniformPetalCenter α (2 * (i.1 : ℝ) * α)
  set c₂ := uniformPetalCenter α (2 * (j.1 : ℝ) * α)
  have hdist : r + r ≤ dist c₁ c₂ := by
    dsimp [c₁, c₂]; rw [dist_uniformPetalCenter hα0 hα]
    set d : ℕ := if j.1 ≤ i.1 then i.1 - j.1 else j.1 - i.1
    have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
    have hdn : d ≤ n - 1 := by dsimp [d]; split_ifs <;> omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsin_eq : |Real.sin ((2 * (i.1 : ℝ) * α - 2 * (j.1 : ℝ) * α) / 2)| =
        Real.sin ((d : ℝ) * α) := by
      have harg : |(2 * (i.1 : ℝ) * α - 2 * (j.1 : ℝ) * α) / 2| = (d : ℝ) * α := by
        rw [show (2 * (i.1 : ℝ) * α - 2 * (j.1 : ℝ) * α) / 2 = ((i.1 : ℝ) - (j.1 : ℝ)) * α by ring,
          abs_mul, abs_of_pos hα0]; congr 1
        dsimp [d]; split_ifs with hji
        · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji)), Nat.cast_sub hji]
        · push Not at hji
          rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hji)), neg_sub, Nat.cast_sub hji.le]
      have hsin_pos : 0 < Real.sin ((d : ℝ) * α) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast (by omega : 0 < d)) hα0) <| by
          have hdn' : (d : ℝ) < n := by exact_mod_cast (by omega : d < n)
          dsimp [α]; rw [mul_div_assoc', div_lt_iff₀ hn0]; nlinarith [Real.pi_pos]
      rw [← abs_of_nonneg hsin_pos.le, ← harg]
      rcases le_or_gt 0 ((2 * (i.1 : ℝ) * α - 2 * (j.1 : ℝ) * α) / 2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, abs_neg]
    have hsin_ge : Real.sin α ≤ Real.sin ((d : ℝ) * α) := by
      have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have hdn' : (d : ℝ) ≤ (n : ℝ) - 1 := by
        have : (d : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ n)
        linarith
      have hlo : α ≤ (d : ℝ) * α := by nlinarith
      have hhi : (d : ℝ) * α ≤ Real.pi - α := by
        dsimp [α]; rw [show Real.pi - Real.pi / n = ((n : ℝ) - 1) * (Real.pi / n) by
          field_simp [hn0.ne']]; nlinarith
      by_cases hmid : (d : ℝ) * α ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid hlo
      · push Not at hmid; rw [← Real.sin_pi_sub ((d : ℝ) * α)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [hsin_eq]; nlinarith [one_add_uniformPetalRadius_mul_sin hα0 hα, hr]
  refine Set.disjoint_left.mpr fun p h1 h2 ↦ ?_
  cases p with
  | infty => exact GeneralizedDisc.infty_notMem_openDisc_ofBall _ _ _ h1
  | coe z =>
    rw [GeneralizedDisc.coe_mem_openDisc_ofBall, Metric.mem_ball] at h1 h2
    linarith [dist_triangle_left c₁ c₂ z]

/-- Uniqueness up to `PSL(2, ℂ)` of any closed `n`-flower with constant schwarzian
`uniformSchwarzian n`. -/
theorem uniformFlower_unique_of_schwarzian {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hs : ∀ i : Fin n, F.schwarzian i = uniformSchwarzian n) :
    ∃! m : PSL(2, ℂ), m • uniformFlower n hn = F :=
  ClosedFlower.existsUnique_psl_smul_of_schwarzian_eq
    (funext fun i ↦ (hs i).trans (uniformFlower_schwarzian n hn i).symm)

/-- `uniformSchwarzian` is strictly decreasing on `{n : ℕ | 3 ≤ n}`. -/
theorem uniformSchwarzian_strictAntiOn : StrictAntiOn uniformSchwarzian {n : ℕ | 3 ≤ n} := by
  intro a ha b hb hab; have ha3 : 3 ≤ a := ha; have hb3 : 3 ≤ b := hb
  rw [uniformSchwarzian_def, uniformSchwarzian_def, uniformSchwarzianAngle_def,
    uniformSchwarzianAngle_def]
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hcos : Real.cos (Real.pi / a) < Real.cos (Real.pi / b) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ a)))
      (div_lt_div_of_pos_left Real.pi_pos ha0 hab')
  linarith [div_lt_div_of_pos_right (by linarith : 2 * Real.cos (Real.pi / a) <
    2 * Real.cos (Real.pi / b)) (by positivity : (0 : ℝ) < Real.sqrt 3)]

/-- Asymptotic limit `uniformSchwarzian n → 1 - 2 / √3` as `n → ∞`. -/
theorem tendsto_uniformSchwarzian :
    Filter.Tendsto uniformSchwarzian Filter.atTop (nhds (1 - 2 / Real.sqrt 3)) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.pi / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcos : Filter.Tendsto (fun n : ℕ ↦ Real.cos (Real.pi / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp h0
    rw [Real.cos_zero] at h; exact h
  have hfun : uniformSchwarzian = fun n : ℕ ↦ 1 - 2 * Real.cos (Real.pi / (n : ℝ)) / Real.sqrt 3 :=
    funext fun n ↦ by rw [uniformSchwarzian_def, uniformSchwarzianAngle_def]
  rw [hfun]
  simpa using tendsto_const_nhds.sub ((tendsto_const_nhds.mul hcos).div_const (Real.sqrt 3))

/-- The hidden circumscribing disc externally tangent to all `n` petals of
`branchedUniformFlower n k`. -/
def uniformHiddenDisc (n k : ℕ) (hk : 0 < k) (hkn : 2 * k < n) : GeneralizedDisc :=
  (GeneralizedDisc.ofBall 0 (1 + 2 * uniformPetalRadius ((k : ℝ) * Real.pi / n))
    (by have := uniformPetalRadius_pos (uniform_angle_pos hk hkn) (uniform_angle_lt hkn); linarith)
    ).compl

/-- The hidden disc is disjoint in closure from the central unit disc and externally tangent to
every petal of `branchedUniformFlower n k`. -/
theorem uniformHiddenDisc_areTangent (n k : ℕ) (hk : 0 < k) (hkn : 2 * k < n) :
    Disjoint (GeneralizedDisc.ofBall 0 1 zero_lt_one).closedDisc
        (uniformHiddenDisc n k hk hkn).closedDisc ∧
      ∀ i : Fin n, (uniformHiddenDisc n k hk hkn).AreTangent
        ((branchedUniformFlower n k hk hkn).petal i) := by
  set α : ℝ := (k : ℝ) * Real.pi / n
  have hα0 : 0 < α := uniform_angle_pos hk hkn; have hα : α < Real.pi / 2 := uniform_angle_lt hkn
  set r : ℝ := uniformPetalRadius α; have hr : 0 < r := uniformPetalRadius_pos hα0 hα
  set R : ℝ := 1 + 2 * r; have hR : 0 < R := by linarith
  refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ ?_, fun i ↦ ?_⟩
  · cases p with
    | infty => exact GeneralizedDisc.infty_notMem_closedDisc_ofBall _ _ _ h1
    | coe z =>
      rw [GeneralizedDisc.coe_mem_closedDisc_ofBall, Metric.mem_closedBall, dist_zero_right] at h1
      rw [uniformHiddenDisc, GeneralizedDisc.closedDisc_compl, Set.mem_compl_iff,
        GeneralizedDisc.coe_mem_openDisc_ofBall, Metric.mem_ball, dist_zero_right, not_lt] at h2
      linarith
  · rw [uniformHiddenDisc, branchedUniformFlower_petal n k hk hkn i hr,
      GeneralizedDisc.areTangent_iff_disjoint_and_inversiveProd]
    set c := uniformPetalCenter α (2 * (i.1 : ℝ) * α)
    have hc : dist 0 c = 1 + r := dist_zero_uniformPetalCenter hα0 hα _
    refine ⟨fun h ↦ ?_, Set.disjoint_left.mpr fun p h1 h2 ↦ ?_, ?_⟩
    · have hαeq := congr_arg GeneralizedDisc.alpha h
      simp only [GeneralizedDisc.alpha_compl, GeneralizedDisc.alpha_ofBall, neg_inj, one_div,
        _root_.inv_inj] at hαeq; linarith
    · cases p with
      | infty => exact GeneralizedDisc.infty_notMem_openDisc_ofBall _ _ _ h2
      | coe z =>
        rw [GeneralizedDisc.openDisc_compl, Set.mem_compl_iff,
          GeneralizedDisc.coe_mem_closedDisc_ofBall, Metric.mem_closedBall, not_le] at h1
        rw [GeneralizedDisc.coe_mem_openDisc_ofBall, Metric.mem_ball] at h2
        have htri : dist z 0 ≤ dist z c + dist c 0 := dist_triangle z c 0
        rw [dist_comm c 0, hc] at htri; linarith
    · rw [GeneralizedDisc.inversiveProd_compl_left, GeneralizedDisc.inversiveProd_ofBall_ofBall, hc]
      change -(((1 + r) ^ 2 - R ^ 2 - r ^ 2) / (2 * R * r)) = 1
      field_simp [hR.ne', hr.ne']; dsimp [R]; ring

private lemma exists_psl_concentric_of_disjoint_closedDisc {D₁ D₂ : GeneralizedDisc}
    (hdisj : Disjoint D₁.closedDisc D₂.closedDisc) :
    ∃ (m : PSL(2, ℂ)) (R : ℝ) (_hR : 1 < R),
      m • D₁ = GeneralizedDisc.ofBall 0 1 zero_lt_one ∧
      m • D₂ = (GeneralizedDisc.ofBall 0 R (by linarith)).compl := by
  obtain ⟨m₁, hm₁⟩ :=
    MulAction.exists_smul_eq (PSL(2, ℂ)) D₁ (GeneralizedDisc.ofBall 0 1 zero_lt_one)
  set E := m₁ • D₂
  have hdisj_smul (g : PSL(2, ℂ)) (A B : GeneralizedDisc) (h : Disjoint A.closedDisc B.closedDisc) :
      Disjoint (g • A).closedDisc (g • B).closedDisc := by
    rw [GeneralizedDisc.closedDisc_psl_smul, GeneralizedDisc.closedDisc_psl_smul]
    exact Set.disjoint_left.mpr fun p h1 h2 ↦ by
      rw [Set.mem_smul_set_iff_inv_smul_mem] at h1 h2; exact Set.disjoint_left.mp h h1 h2
  have hdisjE : Disjoint (GeneralizedDisc.ofBall 0 1 zero_lt_one).closedDisc E.closedDisc :=
    hm₁ ▸ hdisj_smul m₁ D₁ D₂ hdisj
  have haff_of {F : GeneralizedDisc}
      (hF : Disjoint (GeneralizedDisc.ofBall 0 1 zero_lt_one).closedDisc F.closedDisc)
      (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 < F.affineForm z := by
    have hnot : (z : OnePoint ℂ) ∉ F.closedDisc := Set.disjoint_left.mp hF
      ((GeneralizedDisc.coe_mem_closedDisc_ofBall 0 1 zero_lt_one z).mpr
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
    rwa [GeneralizedDisc.coe_mem_closedDisc, not_le] at hnot
  have hof_b0 {F : GeneralizedDisc}
      (hF : Disjoint (GeneralizedDisc.ofBall 0 1 zero_lt_one).closedDisc F.closedDisc)
      (hβ : F.beta = 0) : ∃ (R : ℝ) (_hR : 1 < R),
        F = (GeneralizedDisc.ofBall 0 R (by linarith)).compl := by
    have hγ : 0 < F.gamma := by simpa [GeneralizedDisc.affineForm_def] using haff_of hF 0 (by simp)
    have hsum : 0 < F.alpha + F.gamma := by
      simpa [GeneralizedDisc.affineForm_def, hβ] using haff_of hF 1 (by simp)
    have hdet : F.alpha * F.gamma = -1 := by simpa [hβ] using F.det_eq
    have hα : F.alpha < 0 := by nlinarith
    refine ⟨F.gamma, by nlinarith, ?_⟩
    have hFeq := GeneralizedDisc.eq_compl_ofBall_of_alpha_neg hα
    refine hFeq.trans (congr_arg GeneralizedDisc.compl ?_)
    have hc0 : -F.beta / (F.alpha : ℂ) = 0 := by rw [hβ, neg_zero, zero_div]
    have hr0 : -1 / F.alpha = F.gamma := by rw [div_eq_iff hα.ne, mul_comm, hdet]
    ext <;> simp [hc0, hr0]
  by_cases hβ : E.beta = 0
  · obtain ⟨R, hR, hE⟩ := hof_b0 hdisjE hβ; exact ⟨m₁, R, hR, hm₁, hE⟩
  · have hnb : 0 < ‖E.beta‖ := norm_pos_iff.mpr hβ
    set s : ℝ := E.alpha + E.gamma
    have hs : 2 * ‖E.beta‖ < s := by
      set z : ℂ := -E.beta / (‖E.beta‖ : ℂ)
      have hnz : ‖z‖ = 1 := by
        dsimp [z]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnb.le,
          div_self hnb.ne']
      have hpos := haff_of hdisjE z hnz.le
      rw [GeneralizedDisc.affineForm_def, Complex.normSq_eq_norm_sq, hnz, one_pow, mul_one,
        show (star E.beta * z).re = -‖E.beta‖ by
          rw [RCLike.star_def]; dsimp [z]
          rw [mul_div_assoc', mul_neg, Complex.conj_mul', ← Complex.ofReal_pow,
            ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re]
          field_simp [hnb.ne']] at hpos; dsimp [s]; linarith
    have hdisc : 0 < s ^ 2 - 4 * ‖E.beta‖ ^ 2 := by nlinarith
    set t : ℝ := (s - Real.sqrt (s ^ 2 - 4 * ‖E.beta‖ ^ 2)) / (2 * ‖E.beta‖)
    have ht_quad : ‖E.beta‖ * t ^ 2 - s * t + ‖E.beta‖ = 0 := by
      have hsq : (2 * ‖E.beta‖ * t - s) ^ 2 = s ^ 2 - 4 * ‖E.beta‖ ^ 2 := by
        have hts : 2 * ‖E.beta‖ * t - s = -Real.sqrt (s ^ 2 - 4 * ‖E.beta‖ ^ 2) := by
          dsimp [t]; field_simp [hnb.ne']; ring
        rw [hts, neg_sq, Real.sq_sqrt hdisc.le]
      nlinarith
    have ht_lt1 : t < 1 := by
      dsimp [t]; rw [div_lt_one (by positivity)]
      have hsq : s - 2 * ‖E.beta‖ < Real.sqrt (s ^ 2 - 4 * ‖E.beta‖ ^ 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ s - 2 * ‖E.beta‖)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      linarith
    have ht_pos : 0 < t := by
      dsimp [t]; apply div_pos _ (by positivity)
      have hsq : Real.sqrt (s ^ 2 - 4 * ‖E.beta‖ ^ 2) < Real.sqrt (s ^ 2) :=
        Real.sqrt_lt_sqrt hdisc.le (by nlinarith)
      rw [Real.sqrt_sq (by linarith : 0 ≤ s)] at hsq; linarith
    set a : ℂ := -((t / ‖E.beta‖ : ℝ) : ℂ) * E.beta
    have ha_ns : Complex.normSq a = t ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; dsimp [a]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hnb.ne']
    have h1mt : 0 < 1 - t ^ 2 := by nlinarith
    set k : ℝ := Real.sqrt (1 - t ^ 2); have hk_pos : 0 < k := Real.sqrt_pos.mpr h1mt
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
    have hasa : a * (starRingEnd ℂ) a = ((t ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, ha_ns]
    have hksqC : (k : ℂ) ^ 2 = 1 - ((t ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt h1mt.le
    let B : SL(2, ℂ) :=
      ⟨Matrix.of ![![(1 / k : ℂ), -a / (k : ℂ)], ![-(starRingEnd ℂ) a / (k : ℂ), (1 / k : ℂ)]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; field_simp [hkC]; linear_combination -hasa - hksqC⟩
    have hB_ball : (B : PSL(2, ℂ)) • GeneralizedDisc.ofBall 0 1 zero_lt_one =
        GeneralizedDisc.ofBall 0 1 zero_lt_one := by
      apply GeneralizedDisc.hermMatrix_injective; rw [hermMatrix_psl_sl]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          GeneralizedDisc.hermMatrix_def, RCLike.star_def] <;> field_simp [hkC]
      · linear_combination -hasa - hksqC
      · ring
      · ring
      · linear_combination hasa + hksqC
    have hB_beta : ((B : PSL(2, ℂ)) • E).beta = 0 := by
      have h01 := congr_fun (congr_fun (hermMatrix_psl_sl B E) 0) 1
      have h01' : ((B : PSL(2, ℂ)) • E).beta =
          ((starRingEnd ℂ) E.beta * a ^ 2 + (s : ℂ) * a + E.beta) / ((k : ℂ) ^ 2) := by
        simp only [B, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          GeneralizedDisc.hermMatrix_def, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_div₀, map_neg,
          RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal, map_one] at h01
        rw [h01]; dsimp [s]; push_cast; field_simp [hkC]; ring
      rw [h01', show (starRingEnd ℂ) E.beta * a ^ 2 + (s : ℂ) * a + E.beta = 0 by
        have hbsb : (starRingEnd ℂ) E.beta * E.beta = ((‖E.beta‖ : ℂ) ^ 2) := Complex.conj_mul' _
        have hqC : (‖E.beta‖ : ℂ) * (t : ℂ) ^ 2 - (s : ℂ) * (t : ℂ) + (‖E.beta‖ : ℂ) = 0 := by
          exact_mod_cast ht_quad
        have hnbC : (‖E.beta‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb.ne'
        dsimp [a]; push_cast
        calc (starRingEnd ℂ) E.beta * (-(t / (‖E.beta‖ : ℂ)) * E.beta) ^ 2 +
              (s : ℂ) * (-(t / (‖E.beta‖ : ℂ)) * E.beta) + E.beta
            = ((t : ℂ) ^ 2 / (‖E.beta‖ : ℂ) ^ 2) * ((starRingEnd ℂ) E.beta * E.beta) * E.beta -
              ((s : ℂ) * (t : ℂ) / (‖E.beta‖ : ℂ)) * E.beta + E.beta := by ring
          _ = (((‖E.beta‖ : ℂ) * (t : ℂ) ^ 2 - (s : ℂ) * (t : ℂ) + (‖E.beta‖ : ℂ)) /
              (‖E.beta‖ : ℂ)) * E.beta := by rw [hbsb]; field_simp [hnbC]
          _ = 0 := by rw [hqC, zero_div, zero_mul], zero_div]
    obtain ⟨R, hR, hBE⟩ := hof_b0 (hB_ball ▸ hdisj_smul (B : PSL(2, ℂ)) _ E hdisjE) hB_beta
    exact ⟨(B : PSL(2, ℂ)) * m₁, R, hR, by rw [mul_smul, hm₁, hB_ball],
      by rw [mul_smul]; exact hBE⟩

private lemma patch_intrinsicSchwarzian_eq_one_of_ca_eq_cb {P : GeometricPatch} (h : P.ca = P.cb) :
    P.intrinsicSchwarzian = 1 := by
  set m := TangentTriple.faceMap P.faceF sit2Face
  have hF : (m • P).faceF = sit2Face := by
    rw [GeometricPatch.faceF_smul, TangentTriple.faceMap_smul]
  have hcb : (m • P).cb = normC0 := by
    rw [GeometricPatch.cb_smul, ← h, ← GeometricPatch.ca_smul, ← GeometricPatch.faceF_d2, hF,
      sit2Face_d2]
  by_contra hne
  have hu : 1 - (m • P).intrinsicSchwarzian ≠ 0 := by
    rw [GeometricPatch.intrinsicSchwarzian_smul]; exact sub_ne_zero.mpr (Ne.symm hne)
  have hP := congr_arg GeometricPatch.cb (eq_patchOfFaceAndSchwarzian (m • P))
  rw [hF, sit2_patchOfFaceAndSchwarzian_cb hu, hcb] at hP
  have hα := congr_arg GeneralizedDisc.alpha hP
  rw [normC0_def, GeneralizedDisc.alpha_lowerHalfPlaneAt, normPetal_def,
    GeneralizedDisc.alpha_ofBall] at hα
  exact (show (0 : ℝ) < 1 / (1 / (3 * (1 - (m • P).intrinsicSchwarzian) ^ 2)) by positivity).ne hα

private lemma ofBall_eq_of_areTangent_concentric {R : ℝ} (hR : 1 < R) {P : GeneralizedDisc}
    (h1 : (GeneralizedDisc.ofBall 0 1 zero_lt_one).AreTangent P)
    (h2 : ((GeneralizedDisc.ofBall 0 R (by linarith)).compl).AreTangent P) :
    ∃ c : ℂ, ‖c‖ = (R + 1) / 2 ∧ P = GeneralizedDisc.ofBall c ((R - 1) / 2) (by linarith) := by
  have hα_nn : 0 ≤ P.alpha := not_lt.mp fun hlt ↦
    Set.disjoint_left.mp h2.disjoint
      ((GeneralizedDisc.infty_mem_openDisc _).mpr (by
        simp only [GeneralizedDisc.alpha_compl, GeneralizedDisc.alpha_ofBall, one_div,
          Left.neg_neg_iff, inv_pos]; positivity))
      ((GeneralizedDisc.infty_mem_openDisc _).mpr hlt)
  have hα_pos : 0 < P.alpha := lt_of_le_of_ne hα_nn <| Ne.symm fun h0 ↦ by
    have hnb := GeneralizedDisc.norm_beta_eq_one_of_alpha_eq_zero h0
    set M : ℝ := R + |P.gamma| + 1; set z : ℂ := -((M : ℝ) : ℂ) * P.beta
    have hM : 0 ≤ M := by dsimp [M]; linarith [abs_nonneg P.gamma]
    refine Set.disjoint_left.mp h2.disjoint ?_
      ((GeneralizedDisc.coe_mem_openDisc_of_alpha_eq_zero h0 z).mpr ?_)
    · rw [GeneralizedDisc.openDisc_compl, Set.mem_compl_iff,
        GeneralizedDisc.coe_mem_closedDisc_ofBall, Metric.mem_closedBall, dist_zero_right, not_le]
      dsimp [z]; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hM, hnb, mul_one]
      dsimp [M]; linarith [abs_nonneg P.gamma]
    · have hprod : star P.beta * z = ((-M : ℝ) : ℂ) := by
        rw [RCLike.star_def]; dsimp [z]
        rw [show (starRingEnd ℂ) P.beta * (-((M : ℝ) : ℂ) * P.beta) =
          -((M : ℝ) : ℂ) * ((starRingEnd ℂ) P.beta * P.beta) by ring,
          Complex.conj_mul', hnb]; simp
      rw [hprod, Complex.ofReal_re]; dsimp [M]; linarith [le_abs_self P.gamma]
  set c : ℂ := -P.beta / P.alpha; set r : ℝ := 1 / P.alpha
  have hr : 0 < r := one_div_pos.mpr hα_pos
  have hP : P = GeneralizedDisc.ofBall c r hr := GeneralizedDisc.eq_ofBall_of_alpha_pos hα_pos
  have hnc : ‖c‖ = 1 + r := by
    have h := (GeneralizedDisc.areTangent_ofBall_iff zero_lt_one hr).mp (hP ▸ h1)
    rwa [dist_zero_left] at h
  have hip := (hP ▸ h2).inversiveProd_eq_one
  rw [GeneralizedDisc.inversiveProd_compl_left, GeneralizedDisc.inversiveProd_ofBall_ofBall,
    dist_zero_left, hnc] at hip
  have hR0 : 0 < R := by linarith
  field_simp [hR0.ne', hr.ne'] at hip
  have hr_eq : r = (R - 1) / 2 := by nlinarith
  exact ⟨c, by linarith, hP.trans (by congr 1)⟩

/-- **Converse of the Hidden Disc property**: if an admissible closed `n`-flower `F`
admits a generalized disc `D` disjoint in closure from `F.center` and externally tangent to every
petal `F.petal i`, then `F` is uniform — all `n` intrinsic schwarzians are equal to
`uniformSchwarzianAngle α` for a single half-angle `α ∈ (0, π / 2)`. -/
theorem isUniform_of_exists_common_tangent_disc {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hAdm : F.IsAdmissible) {D : GeneralizedDisc}
    (hdisj : Disjoint F.center.closedDisc D.closedDisc)
    (htang : ∀ i : Fin n, D.AreTangent (F.petal i)) :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi / 2 ∧ ∀ i : Fin n, F.schwarzian i = uniformSchwarzianAngle α := by
  obtain ⟨m, R, hR, hmC, hmD⟩ := exists_psl_concentric_of_disjoint_closedDisc hdisj
  set r : ℝ := (R - 1) / 2; have hr : 0 < r := by dsimp [r]; linarith
  set sα : ℝ := r / (1 + r); have hs0 : 0 < sα := by positivity
  have hs1 : sα < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  set α : ℝ := Real.arcsin sα; have hsinα : Real.sin α = sα := Real.sin_arcsin (by linarith) hs1.le
  have hα0 : 0 < α := Real.arcsin_pos.mpr hs0
  have hα : α < Real.pi / 2 := lt_of_le_of_ne (Real.arcsin_le_pi_div_two sα) fun h ↦ by
    have := Real.sin_pi_div_two; rw [← h, hsinα] at this; linarith
  have hr_eq : r = uniformPetalRadius α := by
    rw [uniformPetalRadius_def, hsinα]; dsimp [sα]; field_simp [(by linarith : 1 + r ≠ 0)]; ring
  refine ⟨α, hα0, hα, fun i ↦ ?_⟩
  set F' := m • F
  have hpet (j : Fin n) : ∃ c : ℂ, ‖c‖ = 1 + r ∧ F'.petal j = GeneralizedDisc.ofBall c r hr := by
    obtain ⟨c, hnc, hpeq⟩ := ofBall_eq_of_areTangent_concentric hR
      (by simpa [F', hmC] using F'.tangCenter j)
      (by rw [← hmD]; exact (GeneralizedDisc.areTangent_psl_smul m D (F.petal j)).mpr (htang j))
    exact ⟨c, by dsimp [r]; linarith, hpeq⟩
  obtain ⟨c₀, hnc₀, hp₀⟩ := hpet i
  obtain ⟨c₁, hnc₁, hp₁⟩ := hpet (finNext hn i)
  obtain ⟨c₂, hnc₂, hp₂⟩ := hpet (finPrev hn i)
  set u : ℂ := -Complex.I * (starRingEnd ℂ) c₀ / ((1 + r : ℝ) : ℂ)
  have hnu : ‖u‖ = 1 := by
    have h1r : (0 : ℝ) < 1 + r := by linarith
    dsimp [u]; rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_conj, hnc₀, Complex.norm_real, Real.norm_of_nonneg h1r.le, div_self h1r.ne']
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I = u := by
    refine ⟨Complex.arg u, ?_⟩
    have := Complex.norm_mul_cos_add_sin_mul_I u
    rw [hnu, Complex.ofReal_one, one_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
    exact this
  have huc₀ : u * c₀ = -((1 + r : ℝ) : ℂ) * Complex.I := by
    have h1rC : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    dsimp [u]; rw [div_mul_eq_mul_div, mul_assoc, Complex.conj_mul', hnc₀]
    field_simp [h1rC]
  have hsolve (z : ℂ) (hz1 : ‖z‖ = 1 + r) (hz2 : dist (-((1 + r : ℝ) : ℂ) * Complex.I) z = r + r) :
      z = ((1 + r : ℝ) : ℂ) * ((Real.sin (2 * α) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I) ∨
      z = ((1 + r : ℝ) : ℂ) * (-(Real.sin (2 * α) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I) := by
    have hns1 : z.re ^ 2 + z.im ^ 2 = (1 + r) ^ 2 := by
      have := congr_arg (· ^ 2) hz1
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
    have hns2 : z.re ^ 2 + (z.im + (1 + r)) ^ 2 = 4 * r ^ 2 := by
      have := congr_arg (· ^ 2) hz2
      rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_sub, add_zero] at this; nlinarith
    have him : z.im = -(1 + r) * Real.cos (2 * α) := by
      rw [Real.cos_two_mul', hsinα]; dsimp [sα]
      have h1r : 1 + r ≠ 0 := by linarith
      have hsc := Real.sin_sq_add_cos_sq α; rw [hsinα] at hsc; dsimp [sα] at hsc
      have hcos2 : Real.cos α ^ 2 = (1 + 2 * r) / (1 + r) ^ 2 := by
        field_simp [h1r] at hsc ⊢; nlinarith
      rw [hcos2]; field_simp [h1r]; nlinarith
    have hre_sq : z.re ^ 2 = ((1 + r) * Real.sin (2 * α)) ^ 2 := by
      rw [him] at hns1; have hsc2 := Real.sin_sq_add_cos_sq (2 * α); nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq with hre | hre <;> [left; right] <;>
      (apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero] <;> linarith)
  have hdist_u (c : ℂ) (ht : (GeneralizedDisc.ofBall c₀ r hr).AreTangent
      (GeneralizedDisc.ofBall c r hr)) :
      dist (-((1 + r : ℝ) : ℂ) * Complex.I) (u * c) = r + r := by
    rw [← huc₀, dist_eq_norm, ← mul_sub, norm_mul, hnu, one_mul, ← dist_eq_norm]
    exact (GeneralizedDisc.areTangent_ofBall_iff hr hr).mp ht
  have ha_cases := hsolve (u * c₁) (by rw [norm_mul, hnu, one_mul, hnc₁])
    (hdist_u c₁ (by simpa [hp₀, hp₁] using F'.tangAdj i))
  have hb_cases := hsolve (u * c₂) (by rw [norm_mul, hnu, one_mul, hnc₂])
    (hdist_u c₂ (by simpa [hp₀, hp₂, finNext_finPrev] using (F'.tangAdj (finPrev hn i)).symm))
  have hne : u * c₁ ≠ u * c₂ := fun heq ↦ by
    have hc12 : c₁ = c₂ := mul_left_cancel₀ (norm_ne_zero_iff.mp (by linarith)) heq
    have hs1 := patch_intrinsicSchwarzian_eq_one_of_ca_eq_cb (P := F'.patch i) (by
      rw [ClosedFlower.patch_ca, ClosedFlower.patch_cb, hp₁, hp₂, hc12])
    have hlt := hAdm i
    rw [← ClosedFlower.schwarzian_smul F m, ClosedFlower.schwarzian_def] at hlt; linarith
  set Q : GeometricPatch := (rotSL φ : PSL(2, ℂ)) • (F'.patch i).flip
  have hQ_sch : Q.intrinsicSchwarzian = F.schwarzian i := by
    simp [Q, F', ClosedFlower.schwarzian_def]
  have hQ_cv : Q.cv = GeneralizedDisc.ofBall 0 1 zero_lt_one := by
    rw [GeometricPatch.cv_smul, GeometricPatch.flip_def]; dsimp only
    rw [ClosedFlower.patch_cw, ClosedFlower.smul_center, hmC, rotSL_smul_ofBall, mul_zero]
  have hQ_cw : Q.cw = GeneralizedDisc.ofBall (-((1 + r : ℝ) : ℂ) * Complex.I) r hr := by
    rw [GeometricPatch.cw_smul, GeometricPatch.flip_def]; dsimp only
    rw [ClosedFlower.patch_cv, hp₀, rotSL_smul_ofBall, hφ, huc₀]
  have hQ_ca : Q.ca = GeneralizedDisc.ofBall (u * c₁) r hr := by
    rw [GeometricPatch.ca_smul, GeometricPatch.flip_def]; dsimp only
    rw [ClosedFlower.patch_cb, hp₁, rotSL_smul_ofBall, hφ]
  have hQ_cb : Q.cb = GeneralizedDisc.ofBall (u * c₂) r hr := by
    rw [GeometricPatch.cb_smul, GeometricPatch.flip_def]; dsimp only
    rw [ClosedFlower.patch_ca, hp₂, rotSL_smul_ofBall, hφ]
  have hr' : 0 < uniformPetalRadius α := hr_eq ▸ hr
  rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · rw [← hQ_sch, uniform_patch_intrinsicSchwarzian hα0 hα hr' (σ := 1) (by norm_num) hQ_cv
      (by simpa [← hr_eq] using hQ_cw) (by simpa [← hr_eq, ha] using hQ_ca)
      (by simpa [← hr_eq, hb] using hQ_cb), uniformSchwarzianAngle_def]; ring
  · exfalso
    have hs_bad := uniform_patch_intrinsicSchwarzian hα0 hα hr' (σ := -1) (by norm_num) hQ_cv
      (by simpa [← hr_eq] using hQ_cw) (by simpa [← hr_eq, ha] using hQ_ca)
      (by simpa [← hr_eq, hb] using hQ_cb)
    rw [hQ_sch, show 1 - 2 * (-1 : ℝ) * Real.cos α / Real.sqrt 3 =
      1 + 2 * Real.cos α / Real.sqrt 3 by ring] at hs_bad
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
    have : 0 < 2 * Real.cos α / Real.sqrt 3 := by positivity
    linarith [hAdm i]
  · exact (hne (ha.trans hb.symm)).elim

/-! ### Part 2: Extremal Univalent Flowers and Erratum #2 (§5.2) -/

/-- Canonical normalized extremal univalent `n`-flower (`n ≥ 3`):
`center = normCenter`, `petal 0 = normC0`, and `petal i = normPetal (2 (i - 1)) 1` for `i ≥ 1`. -/
def extremalFlower (n : ℕ) (hn : 3 ≤ n) : ClosedFlower n hn where
  center := normCenter
  petal := fun i ↦ if i.1 = 0 then normC0 else normPetal (2 * ((i.1 - 1 : ℕ) : ℝ)) 1 zero_lt_one
  tangCenter := fun i ↦ by
    split_ifs
    · exact normCenter_areTangent_normC0
    · exact normCenter_areTangent_normPetal _ zero_lt_one
  tangAdj := fun i ↦ by
    by_cases h0 : i.1 = 0
    · have h1 : (finNext hn i).1 = 1 := by
        rw [finNext_val, h0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
      simp only [h0, h1, ↓reduceIte, one_ne_zero, Nat.sub_self, Nat.cast_zero, mul_zero]
      simpa [normC1_def] using normC0_areTangent_normC1
    · by_cases hlast : i.1 = n - 1
      · have hn0 : (finNext hn i).1 = 0 := by
          rw [finNext_val, hlast, show n - 1 + 1 = n by omega, Nat.mod_self]
        simp only [h0, hn0, ↓reduceIte]
        exact ((normC0_areTangent_normPetal_iff _ zero_lt_one).mpr rfl).symm
      · have hnext : (finNext hn i).1 = i.1 + 1 := by
          rw [finNext_val, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]
        simp only [h0, hnext, show i.1 + 1 ≠ 0 by omega, ↓reduceIte]
        refine (normPetal_areTangent_iff _ _ zero_lt_one zero_lt_one).mpr ?_
        have hsub : ((i.1 + 1 - 1 : ℕ) : ℝ) - ((i.1 - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.add_sub_cancel]
          have : ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) := by
            exact_mod_cast (by omega : i.1 - 1 + 1 = i.1)
          linarith
        nlinarith

@[simp] theorem extremalFlower_center (n : ℕ) (hn : 3 ≤ n) :
    (extremalFlower n hn).center = normCenter := by rfl
@[simp] theorem extremalFlower_petal_zero (n : ℕ) (hn : 3 ≤ n) :
    (extremalFlower n hn).petal ⟨0, by omega⟩ = normC0 := by simp [extremalFlower]
theorem extremalFlower_petal_pos (n : ℕ) (hn : 3 ≤ n) {i : Fin n} (hi : i.1 ≠ 0) :
    (extremalFlower n hn).petal i = normPetal (2 * ((i.1 - 1 : ℕ) : ℝ)) 1 zero_lt_one := by
  simp [extremalFlower, hi]
theorem extremalFlower_isNormalized (n : ℕ) (hn : 3 ≤ n) :
    (extremalFlower n hn).IsNormalized := by
  refine ⟨rfl, extremalFlower_petal_zero n hn, ?_⟩
  simpa [normC1_def] using extremalFlower_petal_pos n hn (i := ⟨1, by omega⟩) (by dsimp; omega)
theorem extremalFlower_isUnbranchedNormalized (n : ℕ) (hn : 3 ≤ n) :
    (extremalFlower n hn).IsUnbranchedNormalized :=
  ⟨extremalFlower_isNormalized n hn, fun i ↦ 2 * ((i.1 - 1 : ℕ) : ℝ), fun _ ↦ 1,
    fun _ _ ↦ zero_lt_one, fun i hi ↦ extremalFlower_petal_pos n hn hi,
    fun i j hi hij ↦ by
      have : ((i.1 - 1 : ℕ) : ℝ) < ((j.1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i.1 - 1 < j.1 - 1)
      linarith⟩
theorem extremalFlower_isUnbranched (n : ℕ) (hn : 3 ≤ n) : (extremalFlower n hn).IsUnbranched :=
  (extremalFlower_isUnbranchedNormalized n hn).isUnbranched

theorem extremalFlower_isUnivalent (n : ℕ) (hn : 3 ≤ n) : (extremalFlower n hn).IsUnivalent := by
  intro i j hij
  by_cases hi : i.1 = 0
  · have hj : j.1 ≠ 0 := fun h0 ↦ hij (Fin.ext (hi.trans h0.symm))
    rw [show i = ⟨0, by omega⟩ from Fin.ext hi, extremalFlower_petal_zero,
      extremalFlower_petal_pos n hn hj, normC0_disjoint_normPetal_iff]
  · by_cases hj : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj, extremalFlower_petal_zero,
        extremalFlower_petal_pos n hn hi]
      exact ((normC0_disjoint_normPetal_iff _ zero_lt_one).mpr le_rfl).symm
    · rw [extremalFlower_petal_pos n hn hi, extremalFlower_petal_pos n hn hj,
        normPetal_disjoint_iff]
      rcases lt_or_gt_of_ne (by omega : (i.1 - 1 : ℕ) ≠ j.1 - 1) with hlt | hgt
      · have : ((i.1 - 1 : ℕ) : ℝ) + 1 ≤ ((j.1 - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have : ((j.1 - 1 : ℕ) : ℝ) + 1 ≤ ((i.1 - 1 : ℕ) : ℝ) := by exact_mod_cast hgt
        nlinarith

private lemma extremalFlower_normRad (n : ℕ) (hn : 3 ≤ n) {i : Fin n} (hi : i.1 ≠ 0) :
    (extremalFlower n hn).normRad i = 1 :=
  ClosedFlower.normRad_of_normPetal zero_lt_one (by
    rw [ClosedFlower.normalize_eq_self_of_isNormalized _ (extremalFlower_isNormalized n hn)]
    exact extremalFlower_petal_pos n hn hi)

private lemma extremalFlower_normTang (n : ℕ) (hn : 3 ≤ n) {i : Fin n} (hi : i.1 ≠ 0) :
    (extremalFlower n hn).normTang i = 2 * ((i.1 - 1 : ℕ) : ℝ) :=
  ClosedFlower.normTang_of_normPetal zero_lt_one (by
    rw [ClosedFlower.normalize_eq_self_of_isNormalized _ (extremalFlower_isNormalized n hn)]
    exact extremalFlower_petal_pos n hn hi)

/-- Exact `u`-parameters of `extremalFlower n hn`. -/
theorem extremalFlower_uParam (n : ℕ) (hn : 3 ≤ n) :
    (extremalFlower n hn).uParam ⟨0, by omega⟩ = ((n - 2 : ℕ) : ℝ) / Real.sqrt 3 ∧
      (extremalFlower n hn).uParam ⟨1, by omega⟩ = 1 / Real.sqrt 3 ∧
      (extremalFlower n hn).uParam ⟨n - 1, by omega⟩ = 1 / Real.sqrt 3 ∧
      ∀ j : ℕ, 1 < j → (hj : j + 1 < n) →
        (extremalFlower n hn).uParam ⟨j, by omega⟩ = 2 / Real.sqrt 3 := by
  have hU := extremalFlower_isUnbranched n hn; have h3 : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, fun j hj1 hj2 ↦ ?_⟩
  · rw [ClosedFlower.uParam_zero_of_isUnbranched hU,
      extremalFlower_normTang n hn (i := ⟨n - 1, by omega⟩) (by dsimp; omega),
      show n - 1 - 1 = n - 2 by omega]; field_simp [h3]
  · rw [(ClosedFlower.uParam_one_of_isUnbranched hU).1,
      extremalFlower_normTang n hn (i := ⟨2, by omega⟩) (by dsimp; omega)]
    norm_num; field_simp [h3]
  · rw [ClosedFlower.uParam_last_of_isUnbranched hU,
      extremalFlower_normRad n hn (i := ⟨n - 2, by omega⟩) (by dsimp; omega),
      Real.sqrt_one, mul_one]
  · rw [ClosedFlower.uParam_mid_of_isUnbranched hU hj1 hj2,
      extremalFlower_normRad n hn (i := ⟨j, by omega⟩) (by dsimp; omega),
      extremalFlower_normRad n hn (i := ⟨j + 1, hj2⟩) (by dsimp; omega),
      extremalFlower_normRad n hn (i := ⟨j - 1, by omega⟩) (by dsimp; omega),
      div_one, Real.sqrt_one]; ring

/-- Exact intrinsic schwarzians of `extremalFlower n hn`. -/
theorem extremalFlower_schwarzian (n : ℕ) (hn : 3 ≤ n) :
    (extremalFlower n hn).schwarzian ⟨0, by omega⟩ = 1 - ((n - 2 : ℕ) : ℝ) / Real.sqrt 3 ∧
      (extremalFlower n hn).schwarzian ⟨1, by omega⟩ = 1 - 1 / Real.sqrt 3 ∧
      (extremalFlower n hn).schwarzian ⟨n - 1, by omega⟩ = 1 - 1 / Real.sqrt 3 ∧
      ∀ j : ℕ, 1 < j → (hj : j + 1 < n) →
        (extremalFlower n hn).schwarzian ⟨j, by omega⟩ = 1 - 2 / Real.sqrt 3 := by
  obtain ⟨h0, h1, hlast, hmid⟩ := extremalFlower_uParam n hn
  have hs (i : Fin n) : (extremalFlower n hn).schwarzian i = 1 - (extremalFlower n hn).uParam i :=
    by rw [ClosedFlower.uParam_def]; ring
  exact ⟨by rw [hs, h0], by rw [hs, h1], by rw [hs, hlast],
    fun j hj1 hj2 ↦ by rw [hs, hmid j hj1 hj2]⟩

private lemma tangencyPoint_congr {A A' B B' : GeneralizedDisc} (hA : A = A') (hB : B = B')
    (h : A.AreTangent B) :
    GeneralizedDisc.tangencyPoint h = GeneralizedDisc.tangencyPoint (hA ▸ hB ▸ h) := by
  subst hA; subst hB; rfl

private lemma isUnbranched_rotate_one {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hU : F.IsUnbranched) : (F.rotate 1).IsUnbranched := by
  set G := F.normalize
  have hGN : G.IsNormalized := F.normalize_isNormalized
  have ht2_pos : 0 < F.normTang ⟨2, by omega⟩ := by
    have := ClosedFlower.normTang_strictMono hU (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
      (by dsimp; omega) (by dsimp; omega); rwa [ClosedFlower.normTang_one] at this
  set t₂ := F.normTang ⟨2, by omega⟩
  let S : SL(2, ℂ) :=
    ⟨Matrix.of ![![((2 / t₂ : ℝ) : ℂ), -2], ![1 / 2, 0]], by rw [Matrix.det_fin_two]; simp⟩
  have hSadj : (S : Matrix (Fin 2) (Fin 2) ℂ).adjugate =
      Matrix.of ![![0, 2], ![-1 / 2, ((2 / t₂ : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.adjugate_fin_two]; ring
  have hS_center : (S : PSL(2, ℂ)) • normCenter = normCenter := by
    apply GeneralizedDisc.hermMatrix_injective; rw [hermMatrix_psl_sl, hSadj]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [normCenter_def, Matrix.mul_apply, Fin.sum_univ_two, GeneralizedDisc.hermMatrix_def,
        RCLike.star_def, map_ofNat] <;> ring
  have hS_c1 : (S : PSL(2, ℂ)) • normC1 = normC0 := by
    apply GeneralizedDisc.hermMatrix_injective; rw [hermMatrix_psl_sl, hSadj]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [normC1_def, normPetal_def, normC0_def, Matrix.mul_apply, Fin.sum_univ_two,
        GeneralizedDisc.hermMatrix_def, RCLike.star_def, map_ofNat] <;> ring
  have hS_mat : ((S : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![((2 / t₂ : ℝ) : ℂ), -2], ![1 / 2, 0]] := rfl
  have hS_coe (x : ℝ) (hx : x ≠ 0) :
      (S : PSL(2, ℂ)) • ((x : ℂ) : OnePoint ℂ) = (((4 / t₂ - 4 / x : ℝ) : ℂ) : OnePoint ℂ) := by
    have hd : (1 / 2 : ℂ) * (x : ℂ) + 0 ≠ 0 := by simp [Complex.ofReal_ne_zero.mpr hx]
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]; split_ifs with h
    · rw [hS_mat] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact absurd h hd
    · rw [hS_mat]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr ht2_pos.ne']; ring
  have hS_inf : (S : PSL(2, ℂ)) • (∞ : OnePoint ℂ) = (((4 / t₂ : ℝ) : ℂ) : OnePoint ℂ) := by
    rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]; split_ifs with h
    · rw [hS_mat] at h; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      norm_num at h
    · rw [hS_mat]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht2_pos.ne']; ring
  set H : ClosedFlower n hn := (S : PSL(2, ℂ)) • (G.rotate 1)
  have hH_center : H.center = normCenter := by
    rw [ClosedFlower.smul_center, ClosedFlower.rotate_center, hGN.1, hS_center]
  have hH_p0 : H.petal ⟨0, by omega⟩ = normC0 := by
    rw [ClosedFlower.smul_petal, ClosedFlower.rotate_petal,
      show finShift hn 1 ⟨0, by omega⟩ = ⟨1, by omega⟩ by
        ext; simp [finShift_val, Nat.mod_eq_of_lt (by omega : 1 < n)], hGN.2.2, hS_c1]
  set τ : Fin n → ℝ := fun i ↦ if hi : i.1 < n - 1 then
    4 / t₂ - 4 / F.normTang ⟨i.1 + 1, by omega⟩ else 4 / t₂
  have hH_pet (i : Fin n) (hi : i.1 ≠ 0) :
      ∃ r : ℝ, ∃ hr : 0 < r, H.petal i = normPetal (τ i) r hr := by
    have hC : normCenter.AreTangent (H.petal i) := hH_center ▸ H.tangCenter i
    have htp : GeneralizedDisc.tangencyPoint hC = ((τ i : ℂ) : OnePoint ℂ) := by
      have hcomm : (S : PSL(2, ℂ)) • G.center = normCenter := by rw [hGN.1, hS_center]
      have hpet_eq : H.petal i = (S : PSL(2, ℂ)) • G.petal (finShift hn 1 i) := by
        rw [ClosedFlower.smul_petal, ClosedFlower.rotate_petal]
      have htp' : GeneralizedDisc.tangencyPoint hC =
          (S : PSL(2, ℂ)) • GeneralizedDisc.tangencyPoint (G.tangCenter (finShift hn 1 i)) := by
        rw [tangencyPoint_congr hcomm.symm hpet_eq hC]
        exact GeneralizedDisc.tangencyPoint_psl_smul (S : PSL(2, ℂ))
          ((GeneralizedDisc.areTangent_psl_smul (S : PSL(2, ℂ)) _ _).mpr
            (G.tangCenter (finShift hn 1 i)))
      rw [htp']
      by_cases hlt : i.1 < n - 1
      · have hsh : finShift hn 1 i = ⟨i.1 + 1, by omega⟩ := by
          ext; simp [finShift_val, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]
        have ht_pos : 0 < F.normTang ⟨i.1 + 1, by omega⟩ := by
          have := ClosedFlower.normTang_strictMono hU (i := ⟨1, by omega⟩)
            (j := ⟨i.1 + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
          rwa [ClosedFlower.normTang_one] at this
        have hg : G.petal (finShift hn 1 i) = normPetal (F.normTang ⟨i.1 + 1, by omega⟩)
            (F.normRad ⟨i.1 + 1, by omega⟩)
            (ClosedFlower.normRad_pos hU ⟨i.1 + 1, by omega⟩ (by dsimp; omega)) := by
          rw [hsh]; exact ClosedFlower.normalize_petal_eq_normPetal hU _ (by dsimp; omega)
        have htg : GeneralizedDisc.tangencyPoint (G.tangCenter (finShift hn 1 i)) =
            ((F.normTang ⟨i.1 + 1, by omega⟩ : ℂ) : OnePoint ℂ) := by
          rw [tangencyPoint_congr hGN.1 hg]
          exact tangencyPoint_normCenter_normPetal _ _
        rw [htg, hS_coe _ ht_pos.ne']; simp [τ, hlt]
      · have hsh : finShift hn 1 i = ⟨0, by omega⟩ := by
          ext; simp [finShift_val, show i.1 + 1 = n by omega]
        have hg0 : G.petal (finShift hn 1 i) = normC0 := by rw [hsh]; exact hGN.2.1
        have htg : GeneralizedDisc.tangencyPoint (G.tangCenter (finShift hn 1 i)) = ∞ := by
          rw [tangencyPoint_congr hGN.1 hg0]; exact tangencyPoint_normCenter_normC0
        rw [htg, hS_inf]; simp [τ, hlt]
    obtain ⟨t', r', hr', hp⟩ := normPetal_eq_of_areTangent_normCenter hC (by rw [htp]; simp)
    have ht_eq : t' = τ i := Complex.ofReal_injective (OnePoint.coe_injective (by
      rw [← tangencyPoint_normCenter_normPetal t' hr', ← tangencyPoint_congr rfl hp hC, htp]))
    exact ⟨r', hr', by rwa [← ht_eq]⟩
  have hH_p1 : H.petal ⟨1, by omega⟩ = normC1 := by
    obtain ⟨r, hr, hp⟩ := hH_pet ⟨1, by omega⟩ (by dsimp; omega)
    have hτ1 : τ ⟨1, by omega⟩ = 0 := by
      simp [τ, show (1 : ℕ) < n - 1 by omega, t₂]
    have h01 : normC0.AreTangent (normPetal 0 r hr) := by
      have h := H.tangAdj ⟨0, by omega⟩
      rwa [hH_p0, show finNext hn ⟨0, by omega⟩ = ⟨1, by omega⟩ by
        ext; simp [finNext_val, Nat.mod_eq_of_lt (by omega : 1 < n)], hp, hτ1] at h
    obtain rfl : r = 1 := (normC0_areTangent_normPetal_iff 0 hr).mp h01
    rw [normC1_def]; rwa [hτ1] at hp
  have hH_unb : H.IsUnbranchedNormalized := by
    let r' : Fin n → ℝ := fun i ↦ if hi : i.1 ≠ 0 then Classical.choose (hH_pet i hi) else 1
    have hr' (i : Fin n) (hi : i.1 ≠ 0) : r' i = Classical.choose (hH_pet i hi) := by simp [r', hi]
    refine ⟨⟨hH_center, hH_p0, hH_p1⟩, τ, r',
      fun i hi ↦ hr' i hi ▸ Classical.choose (Classical.choose_spec (hH_pet i hi)),
      fun i hi ↦ by
        convert Classical.choose_spec (Classical.choose_spec (hH_pet i hi)) using 1
        congr 1; exact hr' i hi,
      fun i j hi hij ↦ ?_⟩
    have hti_pos : 0 < F.normTang ⟨i.1 + 1, by omega⟩ := by
      have := ClosedFlower.normTang_strictMono hU (i := ⟨1, by omega⟩) (j := ⟨i.1 + 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega); rwa [ClosedFlower.normTang_one] at this
    have hi_lt : i.1 < n - 1 := by omega
    simp only [τ, hi_lt, ↓reduceDIte]; split_ifs with hj_lt
    · have hlt := ClosedFlower.normTang_strictMono hU (i := ⟨i.1 + 1, by omega⟩)
        (j := ⟨j.1 + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) hti_pos hlt]
    · linarith [div_pos (by norm_num : (0 : ℝ) < 4) hti_pos]
  obtain ⟨m, hm, -⟩ := ClosedFlower.existsUnique_psl_smul_normalized F
  have hG_eq : m • F = G := by
    rw [← ClosedFlower.normalize_eq_self_of_isNormalized _ hm, ClosedFlower.normalize_smul]
  have hH_eq : H = ((S : PSL(2, ℂ)) * m) • (F.rotate 1) :=
    ClosedFlower.ext (by simp [H, G, ← hG_eq, mul_smul])
      (funext fun i ↦ by simp [H, G, ← hG_eq, mul_smul])
  exact (ClosedFlower.isUnbranched_smul _ (F.rotate 1)).mp (hH_eq ▸ hH_unb.isUnbranched)

private lemma isUnbranched_rotate {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hU : F.IsUnbranched) (k : ℕ) : (F.rotate k).IsUnbranched := by
  induction k with
  | zero =>
    have h0 : F.rotate 0 = F := ClosedFlower.ext (by simp) (funext fun i ↦ by simp)
    rwa [h0]
  | succ k ih =>
    have h1 : F.rotate (k + 1) = (F.rotate k).rotate 1 :=
      ClosedFlower.ext (by simp) (funext fun i ↦ by
        rw [ClosedFlower.rotate_petal, ClosedFlower.rotate_petal, ClosedFlower.rotate_petal]
        congr 1; ext; simp [finShift_val, Nat.mod_add_mod]; congr 1; omega)
    rw [h1]; exact isUnbranched_rotate_one ih

private lemma normTang_le_of_isUnbranched_isUnivalent {n : ℕ} {hn : 3 ≤ n}
    {F : ClosedFlower n hn} (hU : F.IsUnbranched) (hV : F.IsUnivalent) :
    ∀ k : ℕ, 1 ≤ k → (hk : k < n) → F.normTang ⟨k, hk⟩ ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
  have hrad_le (i : Fin n) (hi : i.1 ≠ 0) : F.normRad i ≤ 1 := by
    have h0i := (ClosedFlower.isUnivalent_normalize F).mpr hV ⟨0, by omega⟩ i
      (fun h ↦ hi (congr_arg Fin.val h).symm)
    rwa [F.normalize_isNormalized.2.1, ClosedFlower.normalize_petal_eq_normPetal hU i hi,
      normC0_disjoint_normPetal_iff] at h0i
  intro k; induction k with
  | zero => omega
  | succ k ih =>
    intro _ hkn
    by_cases hk0 : k = 0
    · subst hk0; simp [ClosedFlower.normTang_one]
    · have hprev := ih (by omega) (by omega)
      have hsub := ClosedFlower.normTang_succ_sub hU (j := k) (by omega) hkn
      have hrk := ClosedFlower.normRad_pos hU ⟨k, by omega⟩ (by dsimp; omega)
      have hrk1 := ClosedFlower.normRad_pos hU ⟨k + 1, hkn⟩ (by dsimp; omega)
      have hsq : Real.sqrt (F.normRad ⟨k, by omega⟩ * F.normRad ⟨k + 1, hkn⟩) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by
          nlinarith [hrad_le ⟨k, by omega⟩ (by dsimp; omega),
            hrad_le ⟨k + 1, hkn⟩ (by dsimp; omega)])
      have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.add_sub_cancel]; exact_mod_cast (by omega : k = k - 1 + 1)
      linarith

/-- Sharp upper bound `u_i ≤ (n - 2) / √3` (equivalently `s_i ≥ 1 - (n - 2) / √3`) on every spoke
of an univalent un-branched `n`-flower. -/
theorem uParam_le_of_isUnivalent {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hU : F.IsUnbranched) (hV : F.IsUnivalent) (i : Fin n) :
    F.uParam i ≤ ((n - 2 : ℕ) : ℝ) / Real.sqrt 3 := by
  have hGU : (F.rotate i.1).IsUnbranched := isUnbranched_rotate hU i.1
  have hle := normTang_le_of_isUnbranched_isUnivalent hGU
    ((ClosedFlower.isUnivalent_rotate F i.1).mpr hV) (n - 1) (by omega) (by omega)
  rw [ClosedFlower.normTang_last hGU, show n - 1 - 1 = n - 2 by omega] at hle
  have hG0 : (F.rotate i.1).uParam ⟨0, by omega⟩ = F.uParam i := by
    rw [ClosedFlower.uParam_rotate]; congr 1; ext; simp [finShift_val, Nat.mod_eq_of_lt i.2]
  rw [hG0] at hle; rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 3)]; linarith

/-- Sharp lower bound `1 - (n - 2) / √3 ≤ s_i` on every spoke of a univalent un-branched
`n`-flower. -/
theorem schwarzian_ge_of_isUnivalent {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hU : F.IsUnbranched) (hV : F.IsUnivalent) (i : Fin n) :
    1 - ((n - 2 : ℕ) : ℝ) / Real.sqrt 3 ≤ F.schwarzian i := by
  have h := uParam_le_of_isUnivalent hU hV i; rw [ClosedFlower.uParam_def] at h; linarith

/-- Equality attainment at spoke `0` forces `F` to be uniquely `PSL(2, ℂ)`-equivalent to
`extremalFlower n hn`. -/
theorem existsUnique_psl_smul_extremalFlower {n : ℕ} {hn : 3 ≤ n} {F : ClosedFlower n hn}
    (hU : F.IsUnbranched) (hV : F.IsUnivalent)
    (hs0 : F.schwarzian ⟨0, by omega⟩ = 1 - ((n - 2 : ℕ) : ℝ) / Real.sqrt 3) :
    ∃! m : PSL(2, ℂ), m • extremalFlower n hn = F := by
  have hrad_le (i : Fin n) (hi : i.1 ≠ 0) : F.normRad i ≤ 1 := by
    have h0i := (ClosedFlower.isUnivalent_normalize F).mpr hV ⟨0, by omega⟩ i
      (fun h ↦ hi (congr_arg Fin.val h).symm)
    rwa [F.normalize_isNormalized.2.1, ClosedFlower.normalize_petal_eq_normPetal hU i hi,
      normC0_disjoint_normPetal_iff] at h0i
  have hstep_le {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < n) :
      F.normTang ⟨j + 1, hj2⟩ - F.normTang ⟨j, by omega⟩ ≤ 2 := by
    rw [ClosedFlower.normTang_succ_sub hU hj1 hj2]
    have hr1 := ClosedFlower.normRad_pos hU ⟨j, by omega⟩ (by dsimp; omega)
    have hr2 := ClosedFlower.normRad_pos hU ⟨j + 1, hj2⟩ (by dsimp; omega)
    have : Real.sqrt (F.normRad ⟨j, by omega⟩ * F.normRad ⟨j + 1, hj2⟩) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by
        nlinarith [hrad_le ⟨j, by omega⟩ (by dsimp; omega), hrad_le ⟨j + 1, hj2⟩ (by dsimp; omega)])
    linarith
  have hlast : F.normTang ⟨n - 1, by omega⟩ = 2 * ((n - 2 : ℕ) : ℝ) := by
    rw [ClosedFlower.normTang_last hU, ClosedFlower.uParam_def, hs0]
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h3]; ring
  have htail : ∀ d : ℕ, d ≤ n - 2 →
      F.normTang ⟨n - 1, by omega⟩ - F.normTang ⟨n - 1 - d, by omega⟩ ≤ 2 * (d : ℝ) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd; have hprev := ih (by omega)
      have hst := hstep_le (j := n - 1 - (d + 1)) (by omega) (by omega)
      rw [show (⟨n - 1 - (d + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ by
        ext; simp; omega] at hst; push_cast; linarith
  have ht_eq (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
      F.normTang ⟨k, hkn⟩ = 2 * ((k - 1 : ℕ) : ℝ) := by
    have hle := normTang_le_of_isUnbranched_isUnivalent hU hV k hk1 hkn
    have hge := htail (n - 1 - k) (by omega)
    rw [show (⟨n - 1 - (n - 1 - k), by omega⟩ : Fin n) = ⟨k, hkn⟩ by ext; simp; omega, hlast] at hge
    have hcast : ((n - 1 - k : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (n - 1 - k) + (k - 1) = n - 2)
    linarith
  have hprod_one (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < n) :
      F.normRad ⟨j, by omega⟩ * F.normRad ⟨j + 1, hj2⟩ = 1 := by
    have hsub := ClosedFlower.normTang_succ_sub hU hj1 hj2
    rw [ht_eq (j + 1) (by omega) hj2, ht_eq j hj1 (by omega)] at hsub
    have hcast : ((j + 1 - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.add_sub_cancel]
      have : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast (by omega : j - 1 + 1 = j)
      linarith
    have hsq : Real.sqrt (F.normRad ⟨j, by omega⟩ * F.normRad ⟨j + 1, hj2⟩) = 1 := by linarith
    have hr1 := ClosedFlower.normRad_pos hU ⟨j, by omega⟩ (by dsimp; omega)
    have hr2 := ClosedFlower.normRad_pos hU ⟨j + 1, hj2⟩ (by dsimp; omega)
    nlinarith [Real.sq_sqrt (mul_nonneg hr1.le hr2.le)]
  have hr_eq (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) : F.normRad ⟨k, hkn⟩ = 1 := by
    by_cases hlt : k + 1 < n
    · have hp := hprod_one k hk1 hlt
      have hr1 := ClosedFlower.normRad_pos hU ⟨k, hkn⟩ (by dsimp; omega)
      have hr2 := ClosedFlower.normRad_pos hU ⟨k + 1, hlt⟩ (by dsimp; omega)
      nlinarith [hrad_le ⟨k, hkn⟩ (by dsimp; omega), hrad_le ⟨k + 1, hlt⟩ (by dsimp; omega)]
    · have hk_last : k = n - 1 := by omega
      subst hk_last; exact ClosedFlower.normRad_last hU
  have hnorm : F.normalize = extremalFlower n hn := by
    apply ClosedFlower.ext F.normalize_isNormalized.1; funext i
    by_cases h0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, F.normalize_isNormalized.2.1,
        extremalFlower_petal_zero]
    · rw [ClosedFlower.normalize_petal_eq_normPetal hU i h0, extremalFlower_petal_pos n hn h0,
        normPetal_eq_iff]; exact ⟨ht_eq i.1 (by omega) i.2, hr_eq i.1 (by omega) i.2⟩
  exact ClosedFlower.existsUnique_psl_smul_of_schwarzian_eq
    (by rw [← ClosedFlower.schwarzian_normalize F, hnorm])

/-- **Repaired Extremal Flower Lemma**: for every `n ≥ 3`, `extremalFlower n hn` is an
admissible univalent un-branched `n`-flower attaining the sharp lower bound
`1 - (n - 2) / √3` on spoke `0` with exact schwarzians `1 - (n - 2) / √3`, `1 - 1 / √3` (twice),
and `1 - 2 / √3` (`n - 3` times); conversely, any univalent un-branched `n`-flower attaining the
lower bound at any spoke `k` is uniquely `PSL(2, ℂ)`-equivalent to a cyclic shift of
`extremalFlower n hn`. -/
theorem lemma_extremal_flower_repaired (n : ℕ) (hn : 3 ≤ n) :
    (extremalFlower n hn).IsUnbranched ∧ (extremalFlower n hn).IsUnivalent ∧
      (extremalFlower n hn).schwarzian ⟨0, by omega⟩ = 1 - ((n - 2 : ℕ) : ℝ) / Real.sqrt 3 ∧
      (extremalFlower n hn).schwarzian ⟨1, by omega⟩ = 1 - 1 / Real.sqrt 3 ∧
      (extremalFlower n hn).schwarzian ⟨n - 1, by omega⟩ = 1 - 1 / Real.sqrt 3 ∧
      (∀ j : ℕ, 1 < j → (hj : j + 1 < n) →
        (extremalFlower n hn).schwarzian ⟨j, by omega⟩ = 1 - 2 / Real.sqrt 3) ∧
      (∀ (F : ClosedFlower n hn), F.IsUnbranched → F.IsUnivalent →
        ∀ k : Fin n, F.schwarzian k = 1 - ((n - 2 : ℕ) : ℝ) / Real.sqrt 3 →
          ∃! m : PSL(2, ℂ), m • extremalFlower n hn = F.rotate k.1) := by
  obtain ⟨h0, h1, hlast, hmid⟩ := extremalFlower_schwarzian n hn
  refine ⟨extremalFlower_isUnbranched n hn, extremalFlower_isUnivalent n hn, h0, h1, hlast, hmid,
    fun F hU hV k hk ↦ ?_⟩
  have hG0 : (F.rotate k.1).schwarzian ⟨0, by omega⟩ = 1 - ((n - 2 : ℕ) : ℝ) / Real.sqrt 3 := by
    rw [ClosedFlower.schwarzian_rotate, show finShift hn k.1 ⟨0, by omega⟩ = k by
      ext; simp [finShift_val, Nat.mod_eq_of_lt k.2]]; exact hk
  exact existsUnique_psl_smul_extremalFlower (isUnbranched_rotate hU k.1)
    ((ClosedFlower.isUnivalent_rotate F k.1).mpr hV) hG0

/-- Counterexample to the literal final entry `(n - 2) / √3` in the extremal flower lemma:
for every `n ≥ 3` it differs from every spoke schwarzian of `extremalFlower n hn`, and for every
`n ≥ 4` it strictly exceeds `1`, violating standing admissibility `s < 1`. -/
theorem extremal_lemma_literal_counterexample (n : ℕ) (hn : 3 ≤ n) :
    (∀ i : Fin n, (extremalFlower n hn).schwarzian i ≠ ((n - 2 : ℕ) : ℝ) / Real.sqrt 3) ∧
      (4 ≤ n → 1 < ((n - 2 : ℕ) : ℝ) / Real.sqrt 3) := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3lt2 : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 2)
  obtain ⟨h0, h1, hlast, hmid⟩ := extremalFlower_schwarzian n hn
  refine ⟨fun i hi ↦ ?_, fun hn4 ↦ ?_⟩
  · by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, h0] at hi; field_simp [h3.ne'] at hi; linarith
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, h1] at hi; field_simp [h3.ne'] at hi; linarith
      · by_cases hilast : i.1 = n - 1
        · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hilast, hlast] at hi
          field_simp [h3.ne'] at hi; linarith
        · rw [show i = ⟨i.1, i.2⟩ from rfl, hmid i.1 (by omega) (by omega)] at hi
          field_simp [h3.ne'] at hi; linarith
  · have hge2 : (2 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 2)
    rw [one_lt_div h3]; linarith

end Papers.arxiv_2503_06334
