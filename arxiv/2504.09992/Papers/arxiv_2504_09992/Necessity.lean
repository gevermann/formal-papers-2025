module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zipeng Wang and Kenan Zhang, "Weighted inequality of integral operators induced by Hardy
kernels", arXiv:2504.09992 (v1), https://arxiv.org/abs/2504.09992. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09992.Defs

import Papers.arxiv_2504_09992.Sufficiency
import PaperLib.Analysis.Complex.BekolleBonami.GridGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Necessity of the One-Weight Condition for Hardy-Kernel Operators

Formalizes Section 2.1 (the necessity proof) of Zipeng Wang and Kenan Zhang, *Weighted inequality
of integral operators induced by Hardy kernels* (`arXiv:2504.09992v1`):

1. Lower bound on $|(K_\alpha g)(z)|$ for non-negative functions $g$ supported in a small
   Carleson box $Q_I$ and points $z$ in a shifted box $Q_J$ of equal length $|J| = |I|$
   (`hardyKernelOp_lowerBound_shiftedBox` and `exists_shiftedBox_hardyKernelOp_lowerBound`).
2. Unconditional necessity (without doubling or reverse-doubling assumptions): boundedness of
   $K_\alpha$ on $L^p(\omega)$ implies `diskArea`-integrability of the dual weight
   $\sigma = \omega^{1 - p'}$ (`IsDiskWeight (dualDiskWeight p' ω)`) and finiteness of the
   shifted-box Carleson supremum
   `integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp`.
3. Same-box necessity under doubling (`hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp`):
   when $\omega$ is a doubling weight, adjacent Carleson boxes $Q_I$ and $Q_J$ of equal length have
   comparable $\omega$-measure, yielding $[\omega]_{p,\alpha} < \infty$.

For the explicit counterexample
(`exists_isDiskWeight_shiftedChar_lt_top_and_hardyKernelWeightChar_eq_top`)
showing that without doubling, the shifted-box Carleson bound alone does not imply
$[\omega]_{p,\alpha} < \infty$, see `Papers.«arxiv-2504.09992».Counterexample`.

## Main declarations

* `Papers.«arxiv-2504.09992».hardyKernelOp_lowerBound_shiftedBox`
* `Papers.«arxiv-2504.09992».exists_shiftedBox_hardyKernelOp_lowerBound`
* `Papers.«arxiv-2504.09992».integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp`
* `Papers.«arxiv-2504.09992».hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp`

## Source correspondence

* Zipeng Wang and Kenan Zhang, *Weighted inequality of integral operators induced by Hardy
  kernels*, `arXiv:2504.09992v1`: Section 1 (Theorem 1.1, Remark 1.1) and Section 2.1
  (Lemma 2.1). See `README.md#formalization-notes` for the Section 2.1 shifted-box vs. same-box
  necessity analysis.
-/

@[expose] public section

namespace Papers.arxiv_2504_09992

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

private lemma ae_mem_ball_diskArea : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 := by
  simpa using ae_mem_ball_diskArea_restrict Set.univ

/-! ### 1. Kernel lower bound on shifted Carleson boxes (Lemma 2.1) -/

private lemma norm_mul_argProj_eq' (z : ℂ) : (‖z‖ : ℂ) * argProj z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [argProj_of_ne_zero hz,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

private lemma four_mul_abs_le_norm_exp_two_pi_I_sub' {t₁ t₂ : ℝ} (hd : |t₁ - t₂| ≤ 1 / 2) :
    4 * |t₁ - t₂| ≤ ‖Complex.exp (2 * Real.pi * I * t₁) - Complex.exp (2 * Real.pi * I * t₂)‖ := by
  rw [show Complex.exp (2 * Real.pi * I * t₁) - Complex.exp (2 * Real.pi * I * t₂) =
      Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * I) *
        (Complex.exp (I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> (push_cast; ring),
    norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * (t₁ - t₂) / 2 = Real.pi * (t₁ - t₂) by ring]
  have hsin : |Real.sin (Real.pi * (t₁ - t₂))| = Real.sin (Real.pi * |t₁ - t₂|) := by
    rcases le_total 0 (t₁ - t₂) with h0 | h0
    · rw [abs_of_nonneg h0] at hd ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos]))
    · rw [abs_of_nonpos h0] at hd ⊢
      rw [show Real.pi * (t₁ - t₂) = -(Real.pi * -(t₁ - t₂)) by ring, Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr h0)) (by nlinarith [Real.pi_pos]))
  rw [Real.norm_eq_abs, abs_mul, abs_two, hsin]
  have hpi : Real.pi * |t₁ - t₂| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hpi
  linarith [show 2 / Real.pi * (Real.pi * |t₁ - t₂|) = 2 * |t₁ - t₂| by
    field_simp [Real.pi_ne_zero]]

private lemma norm_one_sub_mul_star_sq_eq' (z w : ℂ) :
    ‖1 - z * star w‖ ^ 2 =
      (1 - ‖z‖ * ‖w‖) ^ 2 + ‖z‖ * ‖w‖ * ‖argProj z - argProj w‖ ^ 2 := by
  set r : ℝ := ‖z‖ * ‖w‖; set u : ℂ := argProj z; set v : ℂ := argProj w
  have hzw : z * star w = (r : ℂ) * (u * conj v) := by
    change z * conj w = (r : ℂ) * (u * conj v); dsimp [r, u, v]
    nth_rw 1 [← norm_mul_argProj_eq' z, ← norm_mul_argProj_eq' w]
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  have hu : Complex.normSq u = 1 := by simp [Complex.normSq_eq_norm_sq, u]
  have hv : Complex.normSq v = 1 := by simp [Complex.normSq_eq_norm_sq, v]
  have huv_sq : ‖u - v‖ ^ 2 = 2 - 2 * (u * conj v).re := by
    have hs := Complex.normSq_sub u v; rw [Complex.normSq_eq_norm_sq, hu, hv] at hs; linarith
  have hre_term : (1 * conj ((r : ℂ) * (u * conj v))).re = r * (u * conj v).re := by
    rw [one_mul, map_mul, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.conj_re]
  rw [← Complex.normSq_eq_norm_sq, hzw, Complex.normSq_sub, Complex.normSq_one,
    map_mul, Complex.normSq_ofReal, map_mul, Complex.normSq_conj, hu, hv, mul_one, mul_one,
    hre_term, huv_sq]
  ring

private noncomputable def carlesonCenter (a len : ℝ) : ℂ :=
  ((1 - len / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ))

private lemma carlesonCenter_mem_ball {a len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    carlesonCenter a len ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, carlesonCenter, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith),
    show 2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) =
      ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one]
  linarith

private lemma norm_carlesonCenter_sub_le {a len : ℝ} (hlen1 : len ≤ 1) {w : ℂ}
    (hw : w ∈ carlesonSquare a len) :
    ‖carlesonCenter a len - w‖ ≤ 5 * len := by
  obtain ⟨t₂, ht₂, hw_exp⟩ := mem_circleArc_iff.mp hw.2.1
  have hwn_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have hwn_ge : 1 - len ≤ ‖w‖ := by linarith [hw.2.2]
  have hlen0 : 0 < len := by linarith [ht₂.1, ht₂.2]
  have hrad : |1 - len / 2 - ‖w‖| ≤ len / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hang : |a + len / 2 - t₂| ≤ len / 2 := abs_le.mpr ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
  have hdecomp : carlesonCenter a len - w =
      ((1 - len / 2 - ‖w‖ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) +
        (‖w‖ : ℂ) * (Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) - argProj w) := by
    have hw_eq : w = (‖w‖ : ℂ) * argProj w := (norm_mul_argProj_eq' w).symm
    calc carlesonCenter a len - w
        = ((1 - len / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) -
            (‖w‖ : ℂ) * argProj w := by dsimp [carlesonCenter]; rw [← hw_eq]
      _ = ((1 - len / 2 - ‖w‖ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) +
            (‖w‖ : ℂ) * (Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) - argProj w) := by
          push_cast; ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show 2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) =
      ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg w),
    show ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I =
      2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) by push_cast; ring,
    hw_exp]
  have hexp_le : ‖Complex.exp (2 * Real.pi * I * ((a + len / 2 : ℝ) : ℂ)) -
      Complex.exp (2 * Real.pi * I * (t₂ : ℂ))‖ ≤ 4 * len := by
    have hpi : 2 * Real.pi * |a + len / 2 - t₂| ≤ 8 * (len / 2) :=
      mul_le_mul (by linarith [Real.pi_lt_four]) hang (abs_nonneg _) (by norm_num)
    exact (norm_exp_two_pi_I_sub_le (a + len / 2) t₂).trans (by linarith)
  nlinarith [norm_nonneg w]

private lemma shiftedBox_norm_one_sub_mul_star_bounds {d : ℕ} (hd : 3 ≤ d) {a len : ℝ}
    (hlen0 : 0 < len) (hlen_hi : len ≤ 1 / (8 * ((d : ℝ) + 1))) {z w : ℂ}
    (hz : z ∈ carlesonSquare (a + (d : ℝ) * len) len) (hw : w ∈ carlesonSquare a len) :
    3 * ((d : ℝ) - 1) * len ≤ ‖1 - z * star w‖ ∧
      ‖1 - z * star w‖ ≤ (2 + 8 * ((d : ℝ) + 1)) * len := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlen1 : len ≤ 1 := hlen_hi.trans (by
    rw [div_le_one (by positivity)]; linarith)
  have hlen_small : len ≤ 1 / 32 := hlen_hi.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  obtain ⟨t₁, ht₁, hz_exp⟩ := mem_circleArc_iff.mp hz.2.1
  obtain ⟨t₂, ht₂, hw_exp⟩ := mem_circleArc_iff.mp hw.2.1
  have ht_lo : ((d : ℝ) - 1) * len ≤ t₁ - t₂ := by linarith [ht₁.1, ht₂.2]
  have ht_hi : t₁ - t₂ ≤ ((d : ℝ) + 1) * len := by linarith [ht₁.2, ht₂.1]
  have ht_half : |t₁ - t₂| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by nlinarith)]
    have h1 : ((d : ℝ) + 1) * len ≤ 1 / 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((d : ℝ) + 1))).mp hlen_hi
      linarith
    linarith
  have harg_lo : 4 * ((d : ℝ) - 1) * len ≤ ‖argProj z - argProj w‖ := by
    rw [hz_exp, hw_exp]
    have h4 := four_mul_abs_le_norm_exp_two_pi_I_sub' ht_half
    rw [abs_of_nonneg (by nlinarith)] at h4
    linarith
  have harg_hi : ‖argProj z - argProj w‖ ≤ 8 * ((d : ℝ) + 1) * len := by
    rw [hz_exp, hw_exp]
    have h2pi := norm_exp_two_pi_I_sub_le t₁ t₂
    rw [abs_of_nonneg (by nlinarith)] at h2pi
    have hpi : 2 * Real.pi * (t₁ - t₂) ≤ 8 * (((d : ℝ) + 1) * len) :=
      mul_le_mul (by linarith [Real.pi_lt_four]) ht_hi (by nlinarith) (by norm_num)
    linarith
  have hzn_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hwn_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
  have hzn_ge : 31 / 32 ≤ ‖z‖ := by linarith [hz.2.2]
  have hwn_ge : 31 / 32 ≤ ‖w‖ := by linarith [hw.2.2]
  refine ⟨?_, ?_⟩
  · have hsq := norm_one_sub_mul_star_sq_eq' z w
    have hzw_ge : (31 / 32 : ℝ) ^ 2 ≤ ‖z‖ * ‖w‖ := by nlinarith
    have harg_sq : (4 * ((d : ℝ) - 1) * len) ^ 2 ≤ ‖argProj z - argProj w‖ ^ 2 :=
      (sq_le_sq₀ (by nlinarith) (norm_nonneg _)).mpr harg_lo
    have htot : (3 * ((d : ℝ) - 1) * len) ^ 2 ≤ ‖1 - z * star w‖ ^ 2 := by
      nlinarith [sq_nonneg (1 - ‖z‖ * ‖w‖), sq_nonneg ‖argProj z - argProj w‖,
        sq_nonneg ((d : ℝ) - 1), sq_nonneg len]
    nlinarith [norm_nonneg (1 - z * star w)]
  · have h1mr : 1 - ‖z‖ * ‖w‖ ≤ 2 * len := by
      nlinarith [hz.2.2, hw.2.2, norm_nonneg z]
    have htri : ‖1 - z * star w‖ ≤ (1 - ‖z‖ * ‖w‖) + ‖argProj z - argProj w‖ := by
      have hid : 1 - z * star w =
          ((1 - ‖z‖ * ‖w‖ : ℝ) : ℂ) +
            ((‖z‖ * ‖w‖ : ℝ) : ℂ) * (1 - argProj z * star (argProj w)) := by
        change 1 - z * conj w = ((1 - ‖z‖ * ‖w‖ : ℝ) : ℂ) +
          ((‖z‖ * ‖w‖ : ℝ) : ℂ) * (1 - argProj z * conj (argProj w))
        nth_rw 1 [← norm_mul_argProj_eq' z, ← norm_mul_argProj_eq' w]
        rw [map_mul, Complex.conj_ofReal]; push_cast; ring
      have harg_id : ‖1 - argProj z * star (argProj w)‖ = ‖argProj z - argProj w‖ := by
        have h1 : 1 - argProj z * star (argProj w) =
            (argProj w - argProj z) * star (argProj w) := by
          change 1 - argProj z * conj (argProj w) = (argProj w - argProj z) * conj (argProj w)
          rw [sub_mul, mul_comm (argProj w), ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq, norm_argProj]
          simp
        rw [h1, norm_mul, norm_star, norm_argProj, mul_one, norm_sub_rev]
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      have hzw_le1 : ‖z‖ * ‖w‖ ≤ 1 :=
        (mul_le_mul hzn_lt.le hwn_lt.le (norm_nonneg w) zero_le_one).trans_eq (mul_one 1)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith),
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), harg_id]
      nlinarith [norm_nonneg (argProj z - argProj w)]
    linarith

private lemma norm_hardyKernel_sub_carlesonCenter_le {α : ℝ} (hα : 0 < α) {d : ℕ} (hd : 3 ≤ d)
    (hd_large : 80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) ≤ 3 * ((d : ℝ) - 1))
    {a len : ℝ} (hlen0 : 0 < len) (hlen_hi : len ≤ 1 / (8 * ((d : ℝ) + 1)))
    {z w : ℂ} (hz : z ∈ carlesonSquare (a + (d : ℝ) * len) len) (hw : w ∈ carlesonSquare a len) :
    ‖hardyKernel α z w - hardyKernel α z (carlesonCenter a len)‖ ≤
      (1 / 2) * ‖hardyKernel α z (carlesonCenter a len)‖ := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hlen1 : len ≤ 1 := hlen_hi.trans (by rw [div_le_one (by positivity)]; linarith)
  set c := carlesonCenter a len
  have hc_ball : c ∈ ball (0 : ℂ) 1 := carlesonCenter_mem_ball hlen0 hlen1
  have hcw : ‖c - w‖ ≤ 5 * len := norm_carlesonCenter_sub_le hlen1 hw
  obtain ⟨hzw_lo, _⟩ := shiftedBox_norm_one_sub_mul_star_bounds hd hlen0 hlen_hi hz hw
  have hzw_pos : 0 < ‖1 - z * star w‖ := lt_of_lt_of_le (by positivity) hzw_lo
  have h6len : 6 * len ≤ ‖1 - z * star w‖ := by nlinarith
  let ξ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * c
  have hξ_ball : ∀ t ∈ Icc (0 : ℝ) 1, ξ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff]; dsimp [ξ]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
    have hcn : ‖c‖ < 1 := mem_ball_zero_iff.mp hc_ball
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hwn
    · calc (1 - t) * ‖w‖ + t * ‖c‖ < (1 - t) * 1 + t * 1 :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hwn.le (by linarith [ht.2]))
            (mul_lt_mul_of_pos_left hcn ht0)
        _ = 1 := by ring
  have hξ_sub : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 6) * ‖1 - z * star w‖ ≤ ‖1 - z * star (ξ t)‖ ∧
        ‖1 - z * star (ξ t)‖ ≤ 2 * ‖1 - z * star w‖ := fun t ht ↦ by
    have hdiff : (1 - z * star (ξ t)) - (1 - z * star w) =
        -((t : ℂ) * z * star (c - w)) := by
      dsimp [ξ]; rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, map_sub]
      push_cast; ring
    have hdn : ‖(1 - z * star (ξ t)) - (1 - z * star w)‖ ≤ 5 * len := by
      rw [hdiff, norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1, norm_star]
      have hzn : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz.1).le
      calc t * ‖z‖ * ‖c - w‖ ≤ 1 * 1 * (5 * len) :=
            mul_le_mul (mul_le_mul ht.2 hzn (norm_nonneg z) zero_le_one) hcw
              (norm_nonneg _) (by positivity)
        _ = 5 * len := by ring
    refine ⟨?_, ?_⟩
    · have h1 := norm_sub_norm_le (1 - z * star w) (1 - z * star (ξ t))
      rw [norm_sub_rev] at hdn; linarith
    · have h1 := norm_sub_norm_le (1 - z * star (ξ t)) (1 - z * star w)
      linarith
  have hc_bounds := hξ_sub 1 ⟨zero_le_one, le_rfl⟩
  have hξ1 : ξ 1 = c := by simp [ξ]
  rw [hξ1] at hc_bounds
  let u : ℝ → ℂ := fun t ↦ (1 - z * star w) - (t : ℂ) * (z * star (c - w))
  have hu_eq : ∀ t : ℝ, u t = 1 - z * star (ξ t) := fun t ↦ by
    dsimp [u, ξ]; rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, map_sub]
    push_cast; ring
  let φ : ℝ → ℂ := fun t ↦ u t ^ (-(α : ℂ))
  have hφ0 : φ 0 = hardyKernel α z w := by
    simp [φ, u, hardyKernel_eq_cpow_neg]
  have hφ1 : φ 1 = hardyKernel α z c := by
    simp [φ, hu_eq 1, hξ1, hardyKernel_eq_cpow_neg]
  let M : ℝ := (1 / 2) * ‖hardyKernel α z c‖
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ
        (-(α : ℂ) * u t ^ (-(α : ℂ) - 1) * (-(z * star (c - w)))) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hu_deriv : HasDerivAt u (-(z * star (c - w))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (z * star (c - w)))
          ((1 : ℂ) * (z * star (c - w))) t :=
        Complex.ofRealCLM.hasDerivAt.mul_const _
      convert (hasDerivAt_const t (1 - z * star w)).sub h1 using 1; ring
    have hslit : u t ∈ Complex.slitPlane := by
      rw [hu_eq t]
      exact Or.inl (re_one_sub_mul_star_pos hz.1 (ball_subset_closedBall (hξ_ball t ht)))
    have hcpow := ((hasDerivAt_id (u t)).cpow_const (c := -(α : ℂ)) hslit).comp t hu_deriv
    convert hcpow.hasDerivWithinAt using 1
    · rfl
    · dsimp [id]; ring
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖-(α : ℂ) * u t ^ (-(α : ℂ) - 1) * (-(z * star (c - w)))‖ ≤ M := fun t ht ↦ by
    have hu_ne : u t ≠ 0 := by
      rw [hu_eq t]
      exact Complex.slitPlane_ne_zero (Or.inl (re_one_sub_mul_star_pos hz.1
        (ball_subset_closedBall (hξ_ball t ht))))
    rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.le,
      Complex.norm_cpow_of_ne_zero hu_ne, norm_mul, norm_star]
    have hre : (-(α : ℂ) - 1).re = -α - 1 := by simp
    have him : (-(α : ℂ) - 1).im = 0 := by simp
    simp only [hre, him, mul_zero, Real.exp_zero, div_one]
    rw [hu_eq t]
    obtain ⟨hξ_lo, _⟩ := hξ_sub t ht
    have hrpow_le : ‖1 - z * star (ξ t)‖ ^ (-α - 1) ≤
        ((1 / 6) * ‖1 - z * star w‖) ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hξ_lo (by linarith)
    have hrpow_eq : ((1 / 6) * ‖1 - z * star w‖) ^ (-α - 1) =
        (6 : ℝ) ^ (α + 1) * (‖1 - z * star w‖⁻¹ * ‖1 - z * star w‖ ^ (-α)) := by
      rw [Real.mul_rpow (by positivity) hzw_pos.le,
        show (1 / 6 : ℝ) ^ (-α - 1) = (6 : ℝ) ^ (α + 1) by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          congr 1; ring,
        show -α - 1 = (-1 : ℝ) + -α by ring, Real.rpow_add hzw_pos, Real.rpow_neg_one]
    have hlen_div : len * ‖1 - z * star w‖⁻¹ ≤ (3 * ((d : ℝ) - 1))⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hzw_pos]
      have h1 := mul_le_mul_of_nonneg_left hzw_lo
        (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 3 * ((d : ℝ) - 1)))
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h1
    have hzw_le_c : ‖1 - z * star w‖ ^ (-α) ≤ (2 : ℝ) ^ α * ‖hardyKernel α z c‖ := by
      rw [norm_hardyKernel_of_mem_ball hz.1 hc_ball]
      have h1 := Real.rpow_le_rpow_of_nonpos
        (norm_pos_iff.mpr (Complex.slitPlane_ne_zero
          (Or.inl (re_one_sub_mul_star_pos hz.1 (ball_subset_closedBall hc_ball)))))
        hc_bounds.2 (neg_nonpos.mpr hα.le)
      rw [Real.mul_rpow (by positivity) hzw_pos.le, Real.rpow_neg (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ α)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2
    have hzn : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz.1).le
    calc α * ‖1 - z * star (ξ t)‖ ^ (-α - 1) * (‖z‖ * ‖c - w‖)
        ≤ α * (((1 / 6) * ‖1 - z * star w‖) ^ (-α - 1)) * (1 * (5 * len)) := by
          gcongr
      _ = 5 * α * (6 : ℝ) ^ (α + 1) * (len * ‖1 - z * star w‖⁻¹) * ‖1 - z * star w‖ ^ (-α) := by
          rw [hrpow_eq]; ring
      _ ≤ 5 * α * (6 : ℝ) ^ (α + 1) * (3 * ((d : ℝ) - 1))⁻¹ *
            ((2 : ℝ) ^ α * ‖hardyKernel α z c‖) := by
          gcongr
      _ = (5 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / (3 * ((d : ℝ) - 1))) *
            ‖hardyKernel α z c‖ := by
          rw [div_eq_mul_inv]; ring
      _ ≤ M := by
          dsimp [M]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  rw [hφ0, hφ1, zero_sub, norm_neg, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
  exact hmvt

/-- **Lemma 2.1 (uniform small-box form)**: for every `α > 0`, there exist an integer shift
`d ≥ 3`, a threshold `θ₀ ∈ (0, 1)`, and a constant `C₁ > 0` depending only on `α` such that for
every `a ∈ ℝ`, every `0 < len ≤ θ₀`, every `diskArea`-integrable `g : ℂ → ℝ` that is
non-negative on `carlesonSquare a len` and vanishes almost everywhere outside it, and every
`z ∈ carlesonSquare (a + d * len) len`,
`‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ ≥`
`C₁ * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ * ∫ w, g w ∂diskArea`. -/
theorem hardyKernelOp_lowerBound_shiftedBox {α : ℝ} (hα : 0 < α) :
    ∃ (d : ℕ) (θ₀ C₁ : ℝ), 3 ≤ d ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 < C₁ ∧
      ∀ (a len : ℝ), 0 < len → len ≤ θ₀ →
        ∀ {g : ℂ → ℝ}, Integrable g diskArea →
          (∀ w ∈ carlesonSquare a len, 0 ≤ g w) →
          (∀ᵐ w ∂diskArea, w ∉ carlesonSquare a len → g w = 0) →
          ∀ z ∈ carlesonSquare (a + (d : ℝ) * len) len,
            C₁ * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ *
              ∫ w, g w ∂diskArea ≤ ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
  let d : ℕ := max 3 (⌈80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / 3⌉₊ + 1)
  have hd : 3 ≤ d := le_max_left 3 _
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_large : 80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) ≤ 3 * ((d : ℝ) - 1) := by
    have hceil := Nat.le_ceil (80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / 3)
    have hge : (⌈80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / 3⌉₊ + 1 : ℕ) ≤ d := le_max_right 3 _
    have hgeR : (⌈80 * (2 : ℝ) ^ α * α * (6 : ℝ) ^ (α + 1) / 3⌉₊ : ℝ) + 1 ≤ d := by
      exact_mod_cast hge
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hceil]
  let θ₀ : ℝ := 1 / (8 * ((d : ℝ) + 1))
  let C₁ : ℝ := (1 / 2) * (7 + 8 * ((d : ℝ) + 1)) ^ (-α)
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
  have hθ₀_le : θ₀ ≤ 1 := by dsimp [θ₀]; rw [div_le_one (by positivity)]; linarith
  refine ⟨d, θ₀, C₁, hd, hθ₀_pos, hθ₀_le, by dsimp [C₁]; positivity,
    fun a len hlen0 hlen_hi {g} hg_int hg_nn hg_supp z hz ↦ ?_⟩
  have hlen1 : len ≤ 1 := hlen_hi.trans hθ₀_le
  set c := carlesonCenter a len
  have hc_ball : c ∈ ball (0 : ℂ) 1 := carlesonCenter_mem_ball hlen0 hlen1
  have hdecomp : hardyKernelOp α (fun w ↦ (g w : ℂ)) z =
      ((∫ w, g w ∂diskArea : ℝ) : ℂ) * hardyKernel α z c +
        ∫ w, (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c) ∂diskArea := by
    have h1 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z w) diskArea :=
      (integrable_mul_hardyKernel_iff hz.1).mpr (Complex.ofRealCLM.integrable_comp hg_int)
    have h2 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z c) diskArea :=
      (Complex.ofRealCLM.integrable_comp hg_int).mul_const _
    have hsub_eq : ∫ w, (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c) ∂diskArea =
        ∫ w, ((g w : ℂ) * hardyKernel α z w - (g w : ℂ) * hardyKernel α z c) ∂diskArea :=
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
    rw [hardyKernelOp_def, hsub_eq, integral_sub h1 h2, integral_mul_const,
      integral_complex_ofReal]
    ring
  have hg_ae_nn : 0 ≤ᵐ[diskArea] g := by
    filter_upwards [hg_supp] with w hw
    by_cases hwm : w ∈ carlesonSquare a len
    · exact hg_nn w hwm
    · simp [hw hwm]
  have hint_nn : 0 ≤ ∫ w, g w ∂diskArea := integral_nonneg_of_ae hg_ae_nn
  have herr_le : ‖∫ w, (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c) ∂diskArea‖ ≤
      (1 / 2) * ‖hardyKernel α z c‖ * ∫ w, g w ∂diskArea := by
    have h1 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z w) diskArea :=
      (integrable_mul_hardyKernel_iff hz.1).mpr (Complex.ofRealCLM.integrable_comp hg_int)
    have h2 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z c) diskArea :=
      (Complex.ofRealCLM.integrable_comp hg_int).mul_const _
    have hint_diff :
        Integrable (fun w ↦ (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c)) diskArea :=
      (h1.sub h2).congr (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.sub_apply]; ring)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hint_diff.norm (hg_int.const_mul _) ?_
    filter_upwards [hg_supp] with w hw
    by_cases hwm : w ∈ carlesonSquare a len
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn w hwm)]
      rw [mul_comm (g w)]
      exact mul_le_mul_of_nonneg_right
        (norm_hardyKernel_sub_carlesonCenter_le hα hd hd_large hlen0 hlen_hi hz hwm) (hg_nn w hwm)
    · simp [hw hwm]
  have hmain_norm : ‖((∫ w, g w ∂diskArea : ℝ) : ℂ) * hardyKernel α z c‖ =
      ‖hardyKernel α z c‖ * ∫ w, g w ∂diskArea := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hint_nn, mul_comm]
  have hrev : (1 / 2) * ‖hardyKernel α z c‖ * ∫ w, g w ∂diskArea ≤
      ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
    rw [hdecomp]
    have htri := norm_sub_norm_le
      (((∫ w, g w ∂diskArea : ℝ) : ℂ) * hardyKernel α z c)
      (-∫ w, (g w : ℂ) * (hardyKernel α z w - hardyKernel α z c) ∂diskArea)
    rw [sub_neg_eq_add, norm_neg, hmain_norm] at htri
    linarith
  have hker_lo : (7 + 8 * ((d : ℝ) + 1)) ^ (-α) *
      ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ ≤ ‖hardyKernel α z c‖ := by
    have hw_ex : ∃ w, w ∈ carlesonSquare a len := ⟨c, hc_ball, by
      dsimp [c, carlesonCenter]
      rw [argProj_mul_ofReal (Complex.exp_ne_zero _) (by linarith),
        show 2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) =
          ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I by push_cast; ring,
        argProj_exp_mul_I]
      exact mem_circleArc_iff.mpr
        ⟨a + len / 2, ⟨by linarith, by linarith⟩, by congr 1; push_cast; ring⟩, by
      dsimp [c, carlesonCenter]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        show 2 * (Real.pi : ℂ) * I * ((a + len / 2 : ℝ) : ℂ) =
          ((2 * Real.pi * (a + len / 2) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]; linarith⟩
    obtain ⟨w₀, hw₀⟩ := hw_ex
    obtain ⟨_, hzw₀_hi⟩ := shiftedBox_norm_one_sub_mul_star_bounds hd hlen0 hlen_hi hz hw₀
    have hzc_hi : ‖1 - z * star c‖ ≤ (7 + 8 * ((d : ℝ) + 1)) * len := by
      have hdiff : 1 - z * star c = (1 - z * star w₀) - z * star (c - w₀) := by
        rw [star_sub]; ring
      have hzn : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz.1).le
      rw [hdiff]
      refine (norm_sub_le (1 - z * star w₀) (z * star (c - w₀))).trans ?_
      rw [norm_mul, norm_star]
      nlinarith [norm_carlesonCenter_sub_le hlen1 hw₀, norm_nonneg (c - w₀)]
    have hzc_pos : 0 < ‖1 - z * star c‖ := norm_pos_iff.mpr
      (Complex.slitPlane_ne_zero
        (Or.inl (re_one_sub_mul_star_pos hz.1 (ball_subset_closedBall hc_ball))))
    obtain ⟨harea_lo, _⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le (a := a) hlen0.le hlen1
    have harea_pos : 0 < (diskArea (carlesonSquare a len)).toReal :=
      lt_of_lt_of_le (sq_pos_of_pos hlen0) harea_lo
    have harea_rpow : (diskArea (carlesonSquare a len)).toReal ^ (α / 2) ≥ len ^ α := by
      have hr := Real.rpow_le_rpow (sq_nonneg len) harea_lo (by positivity : 0 ≤ α / 2)
      rwa [← Real.rpow_natCast len 2, ← Real.rpow_mul hlen0.le,
        show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring] at hr
    rw [norm_hardyKernel_of_mem_ball hz.1 hc_ball]
    calc (7 + 8 * ((d : ℝ) + 1)) ^ (-α) * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹
        ≤ (7 + 8 * ((d : ℝ) + 1)) ^ (-α) * (len ^ α)⁻¹ := by
          gcongr
      _ = ((7 + 8 * ((d : ℝ) + 1)) * len) ^ (-α) := by
          rw [Real.mul_rpow (by positivity) hlen0.le, Real.rpow_neg (by positivity),
            Real.rpow_neg hlen0.le]
      _ ≤ ‖1 - z * star c‖ ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hzc_pos hzc_hi (neg_nonpos.mpr hα.le)
  calc C₁ * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ * ∫ w, g w ∂diskArea
      = ((1 / 2) * ((7 + 8 * ((d : ℝ) + 1)) ^ (-α) *
          ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹)) * ∫ w, g w ∂diskArea := by
        dsimp [C₁]; ring
    _ ≤ ((1 / 2) * ‖hardyKernel α z c‖) * ∫ w, g w ∂diskArea := by
        gcongr
    _ ≤ ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := hrev

/-- **Lemma 2.1 (existential form)**: for every `α > 0`, there exist Carleson boxes
`carlesonSquare a len` and `carlesonSquare b len` of equal normalized length `0 < len ≤ 1` and a
constant `C₁ > 0` depending only on `α` such that for every `diskArea`-integrable `g : ℂ → ℝ`
supported and non-negative on `carlesonSquare a len` and every `z ∈ carlesonSquare b len`,
`‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ ≥`
`C₁ * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ * ∫ w, g w ∂diskArea`. -/
theorem exists_shiftedBox_hardyKernelOp_lowerBound {α : ℝ} (hα : 0 < α) :
    ∃ (a b len C₁ : ℝ), 0 < len ∧ len ≤ 1 ∧ 0 < C₁ ∧
      ∀ {g : ℂ → ℝ}, Integrable g diskArea →
        (∀ w ∈ carlesonSquare a len, 0 ≤ g w) →
        (∀ᵐ w ∂diskArea, w ∉ carlesonSquare a len → g w = 0) →
        ∀ z ∈ carlesonSquare b len,
          C₁ * ((diskArea (carlesonSquare a len)).toReal ^ (α / 2))⁻¹ *
            ∫ w, g w ∂diskArea ≤ ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
  obtain ⟨d, θ₀, C₁, _, hθ₀_pos, hθ₀_le, hC₁_pos, hbd⟩ := hardyKernelOp_lowerBound_shiftedBox hα
  exact ⟨0, (d : ℝ) * θ₀, θ₀, C₁, hθ₀_pos, hθ₀_le, hC₁_pos, fun hg_int hg_nn hg_supp z hz ↦ by
    have hz' : z ∈ carlesonSquare (0 + (d : ℝ) * θ₀) θ₀ := by simpa using hz
    exact hbd 0 θ₀ hθ₀_pos le_rfl hg_int hg_nn hg_supp z hz'⟩

/-! ### 2. Unconditional necessity: integrability of `σ` and shifted-box bound -/

private lemma hardyKernelOp_ball_lowerBound_of_small_radius {α : ℝ} (hα : 0 < α) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∃ c₀ > (0 : ℝ),
      ∀ {g : ℂ → ℝ}, Integrable g diskArea →
        (∀ w ∈ ball (0 : ℂ) 1, 0 ≤ g w) →
        ∀ z ∈ ball (0 : ℂ) r₀,
          c₀ * ∫ w, g w ∂diskArea ≤ ‖hardyKernelOp α (fun w ↦ (g w : ℂ)) z‖ := by
  let r₀ : ℝ := min (1 / 2) (1 / (4 * (2 : ℝ) ^ (α + 1) * max α 1))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_lt : r₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, 1 / 2, by norm_num, fun {g} hg_int hg_nn z hz ↦ ?_⟩
  have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzn.trans hr₀_lt)
  have hker_diff : ∀ w ∈ ball (0 : ℂ) 1, ‖hardyKernel α z w - 1‖ ≤ 1 / 2 := fun w hw ↦ by
    have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hzw : ‖z * star w‖ ≤ r₀ := by
      rw [norm_mul, norm_star]; nlinarith [norm_nonneg z, norm_nonneg w]
    let ξ : ℝ → ℂ := fun t ↦ (t : ℂ) * w
    have hξ_ball : ∀ t ∈ Icc (0 : ℝ) 1, ξ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff]; dsimp [ξ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hwn
    let u : ℝ → ℂ := fun t ↦ 1 - (t : ℂ) * (z * star w)
    have hu_eq : ∀ t : ℝ, u t = 1 - z * star (ξ t) := fun t ↦ by
      dsimp [u, ξ]; rw [map_mul, Complex.conj_ofReal]; ring
    let φ : ℝ → ℂ := fun t ↦ u t ^ (-(α : ℂ))
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ
          (-(α : ℂ) * u t ^ (-(α : ℂ) - 1) * (-(z * star w))) (Icc (0 : ℝ) 1) t := by
      intro t ht
      have hu_d : HasDerivAt u (-(z * star w)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (z * star w)) ((1 : ℂ) * (z * star w)) t :=
          Complex.ofRealCLM.hasDerivAt.mul_const _
        convert (hasDerivAt_const t (1 : ℂ)).sub h1 using 1; ring
      have hslit : u t ∈ Complex.slitPlane := by
        rw [hu_eq t]
        exact Or.inl (re_one_sub_mul_star_pos hzb (ball_subset_closedBall (hξ_ball t ht)))
      have hcpow := ((hasDerivAt_id (u t)).cpow_const (c := -(α : ℂ)) hslit).comp t hu_d
      convert hcpow.hasDerivWithinAt using 1
      · rfl
      · dsimp [id]; ring
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖-(α : ℂ) * u t ^ (-(α : ℂ) - 1) * (-(z * star w))‖ ≤ 1 / 2 := fun t ht ↦ by
      have hu_ne : u t ≠ 0 := by
        rw [hu_eq t]; exact Complex.slitPlane_ne_zero
          (Or.inl (re_one_sub_mul_star_pos hzb (ball_subset_closedBall (hξ_ball t ht))))
      rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα.le,
        Complex.norm_cpow_of_ne_zero hu_ne]
      have hre : (-(α : ℂ) - 1).re = -α - 1 := by simp
      have him : (-(α : ℂ) - 1).im = 0 := by simp
      simp only [hre, him, mul_zero, Real.exp_zero, div_one]
      rw [hu_eq t]
      have hlo : 1 / 2 ≤ ‖1 - z * star (ξ t)‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (z * star (ξ t))
        rw [norm_one] at h1
        have h2 : ‖z * star (ξ t)‖ ≤ r₀ := by
          dsimp [ξ]; rw [norm_mul, map_mul, Complex.conj_ofReal, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1, Complex.norm_conj]
          calc ‖z‖ * (t * ‖w‖) ≤ ‖z‖ * (1 * ‖w‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w))
                  (norm_nonneg z)
            _ = ‖z * star w‖ := by rw [one_mul, norm_mul, norm_star]
            _ ≤ r₀ := hzw
        have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
        linarith
      have hrpow_le : ‖1 - z * star (ξ t)‖ ^ (-α - 1) ≤ (2 : ℝ) ^ (α + 1) := by
        refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo (by linarith)).trans_eq ?_
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
      have hr₀_α : r₀ ≤ 1 / (4 * (2 : ℝ) ^ (α + 1) * α) :=
        (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) (by
          have := le_max_left α 1; gcongr))
      calc α * ‖1 - z * star (ξ t)‖ ^ (-α - 1) * ‖z * star w‖
          ≤ α * (2 : ℝ) ^ (α + 1) * (1 / (4 * (2 : ℝ) ^ (α + 1) * α)) := by
            gcongr; exact hzw.trans hr₀_α
        _ = 1 / 4 := by field_simp
        _ ≤ 1 / 2 := by norm_num
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hφ0 : φ 0 = 1 := by simp [φ, u, Complex.one_cpow]
    have hφ1 : φ 1 = hardyKernel α z w := by simp [φ, u, hardyKernel_eq_cpow_neg]
    rw [hφ0, hφ1, norm_sub_rev, zero_sub, norm_neg, Real.norm_of_nonneg zero_le_one,
      mul_one] at hmvt
    exact hmvt
  have hdecomp : hardyKernelOp α (fun w ↦ (g w : ℂ)) z =
      ((∫ w, g w ∂diskArea : ℝ) : ℂ) +
        ∫ w, (g w : ℂ) * (hardyKernel α z w - 1) ∂diskArea := by
    have h1 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z w) diskArea :=
      (integrable_mul_hardyKernel_iff hzb).mpr (Complex.ofRealCLM.integrable_comp hg_int)
    have h2 : Integrable (fun w ↦ (g w : ℂ)) diskArea := Complex.ofRealCLM.integrable_comp hg_int
    have hsub_eq : ∫ w, (g w : ℂ) * (hardyKernel α z w - 1) ∂diskArea =
        ∫ w, ((g w : ℂ) * hardyKernel α z w - (g w : ℂ)) ∂diskArea :=
      integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
    rw [hardyKernelOp_def, hsub_eq, integral_sub h1 h2, integral_complex_ofReal]; ring
  have hg_ae_nn : 0 ≤ᵐ[diskArea] g := ae_mem_ball_diskArea.mono hg_nn
  have hint_nn : 0 ≤ ∫ w, g w ∂diskArea := integral_nonneg_of_ae hg_ae_nn
  have herr_le : ‖∫ w, (g w : ℂ) * (hardyKernel α z w - 1) ∂diskArea‖ ≤
      (1 / 2) * ∫ w, g w ∂diskArea := by
    have h1 : Integrable (fun w ↦ (g w : ℂ) * hardyKernel α z w) diskArea :=
      (integrable_mul_hardyKernel_iff hzb).mpr (Complex.ofRealCLM.integrable_comp hg_int)
    have h2 : Integrable (fun w ↦ (g w : ℂ)) diskArea := Complex.ofRealCLM.integrable_comp hg_int
    have hint_diff : Integrable (fun w ↦ (g w : ℂ) * (hardyKernel α z w - 1)) diskArea :=
      (h1.sub h2).congr (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.sub_apply]; ring)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hint_diff.norm (hg_int.const_mul _)
      (ae_mem_ball_diskArea.mono fun w hw ↦ ?_)
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_nn w hw), mul_comm (g w)]
    exact mul_le_mul_of_nonneg_right (hker_diff w hw) (hg_nn w hw)
  rw [hdecomp]
  have htri := norm_sub_norm_le (((∫ w, g w ∂diskArea : ℝ) : ℂ))
    (-∫ w, (g w : ℂ) * (hardyKernel α z w - 1) ∂diskArea)
  rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hint_nn] at htri
  linarith

private lemma weakType_weightedHardyKernelOp {α p A : ℝ} (hp : 0 < p) {ω σ : ℂ → ℝ}
    (hA0 : 0 ≤ A)
    (hA : ∀ f : ℂ → ℂ, MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) →
      MemLp (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ∧
        eLpNorm (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω) ≤
          ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ))
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ))
    {γ : ℝ} (hγ : 0 < γ) :
    ENNReal.ofReal (γ ^ p) *
        weightedDiskMeasure ω {z | γ < ‖weightedHardyKernelOp α σ f z‖} ≤
      ENNReal.ofReal (A ^ p) * (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p := by
  obtain ⟨hTf_lp, hTf_norm⟩ := hA f hf
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  let g₀ : ℂ → ℂ := hTf_lp.aestronglyMeasurable.mk (weightedHardyKernelOp α σ f)
  have hg₀_meas : Measurable g₀ := hTf_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : weightedHardyKernelOp α σ f =ᵐ[weightedDiskMeasure ω] g₀ :=
    hTf_lp.aestronglyMeasurable.ae_eq_mk
  have hmeas_eq : weightedDiskMeasure ω {z | γ < ‖weightedHardyKernelOp α σ f z‖} =
      weightedDiskMeasure ω {z | γ < ‖g₀ z‖} :=
    measure_congr (hae.mono fun _ hz ↦ iff_of_eq (congrArg (fun x ↦ γ < ‖x‖) hz))
  have hsub : {z | γ < ‖g₀ z‖} ⊆ {z | ENNReal.ofReal (γ ^ p) ≤ ‖g₀ z‖ₑ ^ p} := fun z hz ↦ by
    have hγ_le : ENNReal.ofReal γ ≤ ‖g₀ z‖ₑ := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_of_lt hz)
    rw [← ENNReal.ofReal_rpow_of_pos hγ]
    exact ENNReal.rpow_le_rpow hγ_le hp.le
  have hcheb : ENNReal.ofReal (γ ^ p) * weightedDiskMeasure ω {z | γ < ‖g₀ z‖} ≤
      ∫⁻ z, ‖g₀ z‖ₑ ^ p ∂weightedDiskMeasure ω :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral (hg₀_meas.eNorm.pow_const p) (ENNReal.ofReal (γ ^ p)))
  have hlint_eq : ∫⁻ z, ‖g₀ z‖ₑ ^ p ∂weightedDiskMeasure ω =
      (eLpNorm (weightedHardyKernelOp α σ f) (ENNReal.ofReal p) (weightedDiskMeasure ω)) ^ p := by
    rw [eLpNorm_congr_ae hae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
        hg₀_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rw [hmeas_eq]
  calc ENNReal.ofReal (γ ^ p) * weightedDiskMeasure ω {z | γ < ‖g₀ z‖}
      ≤ ∫⁻ z, ‖g₀ z‖ₑ ^ p ∂weightedDiskMeasure ω := hcheb
    _ = (eLpNorm (weightedHardyKernelOp α σ f) (ENNReal.ofReal p)
          (weightedDiskMeasure ω)) ^ p := hlint_eq
    _ ≤ (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p :=
        ENNReal.rpow_le_rpow hTf_norm hp.le
    _ = ENNReal.ofReal (A ^ p) * (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg hA0 hp.le]

/-- **Unconditional necessity (without doubling or reverse doubling)**: if `0 < α`,
`p.HolderConjugate p'`, `IsDiskWeight ω`, and `IsBoundedHardyKernelOp α p ω`, then:
1. the dual weight `dualDiskWeight p' ω` is `diskArea`-integrable (hence `IsDiskWeight`), and
2. there exist `d ≥ 3`, `θ₀ ∈ (0, 1]`, and `C₂ ≥ 0` such that the shifted-box inequality
   `|Q_{a + d·len, len}|_ω · |Q_{a, len}|_σ^{p - 1} ≤ C₂ · |Q_{a, len}|^{pα/2}`
   holds for all `a ∈ ℝ` and `0 < len ≤ θ₀`. -/
theorem integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp {α p p' : ℝ}
    (hα : 0 < α) (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDiskWeight ω)
    (hbd : IsBoundedHardyKernelOp α p ω) :
    Integrable (dualDiskWeight p' ω) diskArea ∧
      ∃ (d : ℕ) (θ₀ C₂ : ℝ), 3 ≤ d ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 0 ≤ C₂ ∧
        ∀ (a len : ℝ), 0 < len → len ≤ θ₀ →
          weightedDiskMeasure ω (carlesonSquare (a + (d : ℝ) * len) len) *
            (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
              ENNReal.ofReal C₂ * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
  have hp0 : 0 < p := hp.pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  have hqp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  set σ : ℂ → ℝ := dualDiskWeight p' ω
  have hσ_meas : Measurable σ := measurable_dualDiskWeight hω.measurable
  have hσ_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < σ z := fun _ hz ↦ dualDiskWeight_pos hω.forall_pos hz
  have hbd_w : IsBoundedWeightedHardyKernelOp α p ω σ :=
    (isBoundedHardyKernelOp_iff_weighted hp hω).mp hbd
  obtain ⟨A, hA0, hA_spec⟩ := isBoundedWeightedHardyKernelOp_iff.mp hbd_w
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω
  have hσ_int : Integrable σ diskArea := by
    obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, c₀, hc₀_pos, hball⟩ :=
      hardyKernelOp_ball_lowerBound_of_small_radius hα
    have hω_r₀_pos : 0 < (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal := by
      refine ENNReal.toReal_pos
        (weightedDiskMeasure_pos_of_diskArea_pos hω.measurable hω.forall_pos ?_).ne'
        (measure_ne_top _ _)
      rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr (ball_subset_ball hr₀_lt.le), Complex.volume_ball,
        ← ENNReal.ofReal_pow hr₀_pos.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
      positivity
    let gN : ℕ → ℂ → ℝ := fun N ↦ (ball (0 : ℂ) 1).indicator (fun w ↦ min (σ w) ((N : ℝ) + 1))
    let fN : ℕ → ℂ → ℂ := fun N w ↦ (((σ w)⁻¹ * gN N w : ℝ) : ℂ)
    have hgN_meas : ∀ N, Measurable (gN N) := fun N ↦
      (hσ_meas.min measurable_const).indicator isOpen_ball.measurableSet
    have hgN_nn : ∀ N w, 0 ≤ gN N w := fun N w ↦ by
      dsimp [gN]; by_cases hw : w ∈ ball (0 : ℂ) 1
      · simp only [Set.indicator_of_mem hw]; exact le_min (hσ_pos w hw).le (by positivity)
      · simp [hw]
    have hgN_le_σ : ∀ N, ∀ w ∈ ball (0 : ℂ) 1, gN N w ≤ σ w := fun N w hw ↦ by
      simp [gN, hw]
    have hgN_int : ∀ N, Integrable (gN N) diskArea := fun N ↦
      Integrable.of_bound (hgN_meas N).aestronglyMeasurable ((N : ℝ) + 1)
        (Filter.Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (hgN_nn N w)]; dsimp [gN]
          by_cases hw : w ∈ ball (0 : ℂ) 1
          · simp only [Set.indicator_of_mem hw]; exact min_le_right _ _
          · simp only [Set.indicator_of_notMem hw]; positivity)
    have hgN_pos : ∀ N, 0 < ∫ w, gN N w ∂diskArea := fun N ↦ by
      rw [integral_pos_iff_support_of_nonneg (hgN_nn N) (hgN_int N)]
      have hsub : ball (0 : ℂ) 1 ⊆ Function.support (gN N) := fun w hw ↦ by
        simp only [Function.mem_support, ne_eq, gN, Set.indicator_of_mem hw]
        exact (lt_min (hσ_pos w hw) (by positivity)).ne'
      exact lt_of_lt_of_le (by rw [diskArea_ball]; exact one_pos) (measure_mono hsub)
    let M₀ : ℝ := (2 * A / c₀) ^ (p / (p - 1)) *
      (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal ^ (-(1 / (p - 1)))
    have hIN_le : ∀ N, ∫ w, gN N w ∂diskArea ≤ M₀ := fun N ↦ by
      set IN : ℝ := ∫ w, gN N w ∂diskArea
      have hIN_pos : 0 < IN := hgN_pos N
      have hfN_meas : Measurable (fN N) :=
        Complex.measurable_ofReal.comp (hσ_meas.inv.mul (hgN_meas N))
      have hfN_bd : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (σ w)⁻¹ * gN N w ∧ (σ w)⁻¹ * gN N w ≤ 1 :=
        fun w hw ↦ ⟨mul_nonneg (inv_nonneg.mpr (hσ_pos w hw).le) (hgN_nn N w), by
          rw [inv_mul_le_iff₀ (hσ_pos w hw), mul_one]; exact hgN_le_σ N w hw⟩
      have hfN_lint : ∫⁻ w, ‖fN N w‖ₑ ^ p ∂weightedDiskMeasure σ ≤ ENNReal.ofReal IN := by
        rw [weightedDiskMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
          hσ_meas.ennreal_ofReal.aemeasurable (hfN_meas.eNorm.pow_const p).aemeasurable,
          show IN = ∫ w, gN N w ∂diskArea from rfl,
          ofReal_integral_eq_lintegral_ofReal (hgN_int N)
            (Filter.Eventually.of_forall (hgN_nn N))]
        refine lintegral_mono_ae (ae_mem_ball_diskArea.mono fun w hw ↦ ?_)
        obtain ⟨hlo, hhi⟩ := hfN_bd w hw
        have hnorm : ‖fN N w‖ = (σ w)⁻¹ * gN N w := by
          dsimp [fN]; rw [Complex.norm_real, Real.norm_of_nonneg hlo]
        rw [Pi.mul_apply, ← ofReal_norm, hnorm,
          ENNReal.ofReal_rpow_of_nonneg hlo hp0.le,
          ← ENNReal.ofReal_mul (hσ_pos w hw).le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc σ w * ((σ w)⁻¹ * gN N w) ^ p
            ≤ σ w * ((σ w)⁻¹ * gN N w) ^ (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hlo hhi zero_le_one
                hp.lt.le) (hσ_pos w hw).le
          _ = gN N w := by
              rw [Real.rpow_one, ← mul_assoc, mul_inv_cancel₀ (hσ_pos w hw).ne', one_mul]
      have hfN_lp : MemLp (fN N) (ENNReal.ofReal p) (weightedDiskMeasure σ) := by
        refine memLp_iff.mpr ?_
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
          hfN_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (hfN_lint.trans_lt ENNReal.ofReal_lt_top).ne
      have heLp_pow : (eLpNorm (fN N) (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p ≤
          ENNReal.ofReal IN := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
          hfN_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        exact hfN_lint
      let γ : ℝ := (c₀ / 2) * IN
      have hγ_pos : 0 < γ := by dsimp [γ]; positivity
      have hweak := weakType_weightedHardyKernelOp hp0 hA0 hA_spec hfN_lp hγ_pos
      have hball_sub : ball (0 : ℂ) r₀ ⊆ {z | γ < ‖weightedHardyKernelOp α σ (fN N) z‖} :=
        fun z hz ↦ by
          have hop_eq : weightedHardyKernelOp α σ (fN N) z =
              hardyKernelOp α (fun w ↦ (gN N w : ℂ)) z := by
            rw [weightedHardyKernelOp_eq_hardyKernelOp_mul]
            refine hardyKernelOp_congr_ae (ae_mem_ball_diskArea.mono fun w hw ↦ ?_) z
            dsimp [fN]
            rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (hσ_pos w hw).ne', one_mul]
          change γ < ‖weightedHardyKernelOp α σ (fN N) z‖; rw [hop_eq]
          have hlo := hball (hgN_int N) (fun w hw ↦ hgN_nn N w) z hz
          dsimp [γ]; nlinarith
      have hmeas_le : ENNReal.ofReal (γ ^ p) * weightedDiskMeasure ω (ball (0 : ℂ) r₀) ≤
          ENNReal.ofReal (A ^ p) * ENNReal.ofReal IN :=
        ((mul_le_mul_right (measure_mono hball_sub) _).trans hweak).trans
          (mul_le_mul_right heLp_pow _)
      have hreal_le : γ ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal ≤ A ^ p * IN := by
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top) hmeas_le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hIN_pos.le] at htr
      have hIN_pow : IN ^ (p - 1) * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal ≤
          (2 * A / c₀) ^ p := by
        have h1 : ((c₀ / 2) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal) *
            (IN ^ (p - 1) * IN) ≤ A ^ p * IN := by
          have hp_split : IN ^ (p - 1) * IN = IN ^ p := by
            rw [← Real.rpow_add_one hIN_pos.ne', sub_add_cancel]
          calc ((c₀ / 2) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal) *
                (IN ^ (p - 1) * IN)
              = ((c₀ / 2) * IN) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal := by
                  rw [hp_split, Real.mul_rpow (by positivity) hIN_pos.le]; ring
            _ ≤ A ^ p * IN := hreal_le
        have h2 : ((c₀ / 2) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal) *
            IN ^ (p - 1) ≤ A ^ p :=
          le_of_mul_le_mul_right (by linarith) hIN_pos
        calc IN ^ (p - 1) * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal
            = (((c₀ / 2) ^ p)⁻¹) *
                (((c₀ / 2) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal) *
                  IN ^ (p - 1)) := by
                field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < c₀ / 2) p).ne']
          _ ≤ (((c₀ / 2) ^ p)⁻¹) * A ^ p := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 * A / c₀) ^ p := by
                rw [← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) hA0]
                congr 1; field_simp
      have hIN_rpow : IN ^ (p - 1) ≤
          (2 * A / c₀) ^ p * (weightedDiskMeasure ω (ball (0 : ℂ) r₀)).toReal ^ (-1 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hIN_pow (inv_nonneg.mpr hω_r₀_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hω_r₀_pos.ne', mul_one, ← Real.rpow_neg_one] at hm
      have hr := Real.rpow_le_rpow (by positivity) hIN_rpow (one_div_nonneg.mpr hp1.le)
      rwa [← Real.rpow_mul hIN_pos.le, mul_one_div_cancel hp1.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul ENNReal.toReal_nonneg,
        show p * (1 / (p - 1)) = p / (p - 1) by ring,
        show (-1 : ℝ) * (1 / (p - 1)) = -(1 / (p - 1)) by ring] at hr
    have hlint_σ : ∫⁻ w, ENNReal.ofReal (σ w) ∂diskArea ≤ ENNReal.ofReal M₀ := by
      have hmono : Monotone (fun N w ↦ ENNReal.ofReal (gN N w)) := fun m n hmn w ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [gN]; by_cases hw : w ∈ ball (0 : ℂ) 1
        · simp only [Set.indicator_of_mem hw]
          exact min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hmn 1)
        · simp [hw]
      have hsup : (fun w ↦ ⨆ N, ENNReal.ofReal (gN N w)) =ᵐ[diskArea]
          fun w ↦ ENNReal.ofReal (σ w) := ae_mem_ball_diskArea.mono fun w hw ↦ by
        refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (hgN_le_σ N w hw)) ?_
        obtain ⟨N, hN⟩ := exists_nat_ge (σ w)
        refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal ?_)
        simp only [gN, Set.indicator_of_mem hw, le_min_iff, le_rfl, true_and]; linarith
      rw [← lintegral_congr_ae hsup,
        lintegral_iSup (fun N ↦ (hgN_meas N).ennreal_ofReal) hmono]
      refine iSup_le fun N ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hgN_int N)
        (Filter.Eventually.of_forall (hgN_nn N))]
      exact ENNReal.ofReal_le_ofReal (hIN_le N)
    exact ⟨hσ_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_mem_ball_diskArea.mono fun _ hw ↦ (hσ_pos _ hw).le)).mpr
      (hlint_σ.trans_lt ENNReal.ofReal_lt_top)⟩
  have hσ_wt : IsDiskWeight σ := hω.dualDiskWeight hσ_int
  have _ : IsFiniteMeasure (weightedDiskMeasure σ) := isFiniteMeasure_weightedDiskMeasure hσ_wt
  obtain ⟨d, θ₀, C₁, hd, hθ₀_pos, hθ₀_le, hC₁_pos, hbox⟩ := hardyKernelOp_lowerBound_shiftedBox hα
  refine ⟨hσ_int, d, θ₀, (2 * A / C₁) ^ p, hd, hθ₀_pos, hθ₀_le, by positivity,
    fun a len hlen0 hlen_hi ↦ ?_⟩
  have hlen1 : len ≤ 1 := hlen_hi.trans hθ₀_le
  set QI : Set ℂ := carlesonSquare a len
  set QJ : Set ℂ := carlesonSquare (a + (d : ℝ) * len) len
  let f : ℂ → ℂ := QI.indicator 1
  let g : ℂ → ℝ := QI.indicator σ
  have hg_int : Integrable g diskArea := hσ_int.indicator measurableSet_carlesonSquare
  have hg_nn : ∀ w ∈ QI, 0 ≤ g w := fun w hw ↦ by
    simp only [g, Set.indicator_of_mem hw]; exact (hσ_pos w (carlesonSquare_subset_ball hw)).le
  have hg_supp : ∀ᵐ w ∂diskArea, w ∉ QI → g w = 0 :=
    Filter.Eventually.of_forall fun w hw ↦ Set.indicator_of_notMem hw _
  have hg_int_eq : ∫ w, g w ∂diskArea = (weightedDiskMeasure σ QI).toReal := by
    rw [toReal_weightedDiskMeasure_apply hσ_wt measurableSet_carlesonSquare,
      ← integral_indicator measurableSet_carlesonSquare]
  have hf_lp : MemLp f (ENNReal.ofReal p) (weightedDiskMeasure σ) :=
    MemLp.of_bound (measurable_const.indicator measurableSet_carlesonSquare).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w ↦ by
        dsimp [f]; by_cases hw : w ∈ QI <;> simp [hw])
  have heLp_f : (eLpNorm f (ENNReal.ofReal p) (weightedDiskMeasure σ)) ^ p =
      weightedDiskMeasure σ QI := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp0 ENNReal.ofReal_ne_top
      hf_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ← lintegral_indicator_one measurableSet_carlesonSquare]
    refine lintegral_congr fun w ↦ ?_
    dsimp [f]; by_cases hw : w ∈ QI
    · simp [QI, hw]
    · simp [QI, hw, ENNReal.zero_rpow_of_pos hp0]
  have hQI_pos : 0 < (weightedDiskMeasure σ QI).toReal := ENNReal.toReal_pos
    (weightedDiskMeasure_carlesonSquare_pos hσ_meas hσ_pos hlen0 hlen1).ne'
    (measure_ne_top _ _)
  have hAI_pos : 0 < (diskArea QI).toReal := ENNReal.toReal_pos
    (diskArea_carlesonSquare_pos hlen0 hlen1).ne' (measure_ne_top _ _)
  let γ : ℝ := (C₁ / 2) * ((diskArea QI).toReal ^ (α / 2))⁻¹ * (weightedDiskMeasure σ QI).toReal
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hweak := weakType_weightedHardyKernelOp hp0 hA0 hA_spec hf_lp hγ_pos
  have hQJ_sub : QJ ⊆ {z | γ < ‖weightedHardyKernelOp α σ f z‖} := fun z hz ↦ by
    have hop_eq : weightedHardyKernelOp α σ f z = hardyKernelOp α (fun w ↦ (g w : ℂ)) z := by
      rw [weightedHardyKernelOp_eq_hardyKernelOp_mul]
      refine hardyKernelOp_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_) z
      dsimp [f, g]; by_cases hw : w ∈ QI <;> simp [hw]
    change γ < ‖weightedHardyKernelOp α σ f z‖; rw [hop_eq]
    have hlo := hbox a len hlen0 hlen_hi hg_int hg_nn hg_supp z hz
    rw [hg_int_eq] at hlo
    dsimp [γ]; nlinarith [mul_pos hC₁_pos (inv_pos.mpr (Real.rpow_pos_of_pos hAI_pos (α / 2)))]
  have hmeas_le : ENNReal.ofReal (γ ^ p) * weightedDiskMeasure ω QJ ≤
      ENNReal.ofReal (A ^ p) * weightedDiskMeasure σ QI :=
    ((mul_le_mul_right (measure_mono hQJ_sub) _).trans hweak).trans
      (mul_le_mul_right heLp_f.le _)
  have hreal_le : γ ^ p * (weightedDiskMeasure ω QJ).toReal ≤
      A ^ p * (weightedDiskMeasure σ QI).toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) hmeas_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at htr
  set S : ℝ := (weightedDiskMeasure σ QI).toReal
  set W : ℝ := (weightedDiskMeasure ω QJ).toReal
  set D : ℝ := (diskArea QI).toReal
  set K₀ : ℝ := (C₁ / 2) * (D ^ (α / 2))⁻¹
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hcancel : (K₀ ^ p * W) * (S ^ (p - 1) * S) ≤ (A ^ p) * S := by
    have hp_split : S ^ (p - 1) * S = S ^ p := by
      rw [← Real.rpow_add_one hQI_pos.ne', sub_add_cancel]
    calc (K₀ ^ p * W) * (S ^ (p - 1) * S)
        = (K₀ * S) ^ p * W := by rw [hp_split, Real.mul_rpow hK₀_pos.le hQI_pos.le]; ring
      _ ≤ A ^ p * S := hreal_le
  have hW_S : W * S ^ (p - 1) ≤ (2 * A / C₁) ^ p * D ^ (p * α / 2) := by
    have h1 : (K₀ ^ p * W) * S ^ (p - 1) ≤ A ^ p := le_of_mul_le_mul_right (by linarith) hQI_pos
    calc W * S ^ (p - 1)
        = (K₀ ^ p)⁻¹ * ((K₀ ^ p * W) * S ^ (p - 1)) := by
            field_simp [(Real.rpow_pos_of_pos hK₀_pos p).ne']
      _ ≤ (K₀ ^ p)⁻¹ * A ^ p := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * A / C₁) ^ p * D ^ (p * α / 2) := by
            dsimp [K₀]
            rw [Real.mul_rpow (by positivity) (by positivity), mul_inv,
              ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity), inv_inv,
              ← Real.rpow_mul hAI_pos.le, show (α / 2) * p = p * α / 2 by ring]
            calc (C₁ / 2)⁻¹ ^ p * D ^ (p * α / 2) * A ^ p
                = ((C₁ / 2)⁻¹ * A) ^ p * D ^ (p * α / 2) := by
                    rw [Real.mul_rpow (by positivity) hA0]; ring
              _ = (2 * A / C₁) ^ p * D ^ (p * α / 2) := by congr 1; field_simp
  have hS_pow : ENNReal.ofReal S ^ (p - 1) = ENNReal.ofReal (S ^ (p - 1)) :=
    ENNReal.ofReal_rpow_of_pos hQI_pos
  have hD_pow : ENNReal.ofReal D ^ (p * α / 2) = ENNReal.ofReal (D ^ (p * α / 2)) :=
    ENNReal.ofReal_rpow_of_pos hAI_pos
  rw [← ENNReal.ofReal_toReal (measure_ne_top (weightedDiskMeasure ω) QJ),
    ← ENNReal.ofReal_toReal (measure_ne_top (weightedDiskMeasure σ) QI),
    ← ENNReal.ofReal_toReal (measure_ne_top diskArea QI)]
  change ENNReal.ofReal W * ENNReal.ofReal S ^ (p - 1) ≤
    ENNReal.ofReal ((2 * A / C₁) ^ p) * ENNReal.ofReal D ^ (p * α / 2)
  rw [hS_pow, hD_pow, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hW_S

private lemma measure_ball_two_pow_mul_le' {μ : Measure ℂ} {C : ℝ} (hC : 0 ≤ C)
    {z : ℂ} (hstep : ∀ r > 0, μ (ball z (2 * r)) ≤ ENNReal.ofReal C * μ (ball z r)) :
    ∀ (m : ℕ) {r : ℝ}, 0 < r →
      μ (ball z ((2 : ℝ) ^ m * r)) ≤ ENNReal.ofReal (C ^ m) * μ (ball z r) := by
  intro m; induction m with
  | zero => intro r _; simp
  | succ m ih =>
    intro r hr
    rw [pow_succ', mul_assoc, pow_succ', ENNReal.ofReal_mul hC, mul_assoc]
    exact (hstep ((2 : ℝ) ^ m * r) (by positivity)).trans
      (mul_le_mul_right (ih hr) (ENNReal.ofReal C))

private lemma norm_argProj_sub_le_two_mul_norm_sub_div' {u z : ℂ} (hz : z ≠ 0) :
    ‖argProj u - argProj z‖ ≤ 2 * ‖u - z‖ / ‖z‖ := by
  by_cases hu : u = 0
  · subst hu
    have hnorm : ‖argProj 0 - argProj z‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_argProj, norm_argProj]; norm_num)
    rw [zero_sub, norm_neg, mul_div_cancel_right₀ 2 (norm_ne_zero_iff.mpr hz)]; exact hnorm
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [le_div_iff₀ hzn]
    have hid : (‖z‖ : ℂ) * (argProj u - argProj z) =
        (u - z) + ((‖z‖ - ‖u‖ : ℝ) : ℂ) * argProj u := by
      calc (‖z‖ : ℂ) * (argProj u - argProj z)
          = (‖z‖ : ℂ) * argProj u - (‖z‖ : ℂ) * argProj z := mul_sub _ _ _
        _ = (‖z‖ : ℂ) * argProj u - z := by rw [norm_mul_argProj_eq']
        _ = (‖u‖ : ℂ) * argProj u - z + ((‖z‖ - ‖u‖ : ℝ) : ℂ) * argProj u := by push_cast; ring
        _ = (u - z) + ((‖z‖ - ‖u‖ : ℝ) : ℂ) * argProj u := by rw [norm_mul_argProj_eq']
    have h1 := congrArg norm hid
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hzn.le, mul_comm ‖z‖] at h1
    have h2 : ‖(u - z) + ((‖z‖ - ‖u‖ : ℝ) : ℂ) * argProj u‖ ≤ 2 * ‖u - z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_argProj, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      linarith [abs_norm_sub_norm_le u z]
    linarith

private lemma exists_shifted_turn_eq_turnDist' (z w : ℂ) :
    ∃ s : ℝ, Complex.exp (2 * Real.pi * I * s) = argProj w ∧ |argTurn z - s| = turnDist z w := by
  obtain ⟨_, _⟩ := argTurn_mem_Ico z; obtain ⟨_, _⟩ := argTurn_mem_Ico w
  let m : ℤ := if 1 / 2 < argTurn z - argTurn w then 1
    else if 1 / 2 < argTurn w - argTurn z then -1 else 0
  refine ⟨argTurn w + m,
    (by rw [← exp_two_pi_I_mul_argTurn w, exp_two_pi_I_eq_iff]; exact ⟨m, rfl⟩), ?_⟩
  dsimp [m]; rw [turnDist_def]; split_ifs <;> push_cast
  · rw [abs_of_neg (by linarith), abs_of_pos (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_pos (by linarith), abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  · have hle : |argTurn z - argTurn w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [add_zero, min_eq_left (by linarith)]

private lemma four_mul_turnDist_le_norm_argProj_sub'' (z w : ℂ) :
    4 * turnDist z w ≤ ‖argProj z - argProj w‖ := by
  obtain ⟨s, hs_exp, hs_dist⟩ := exists_shifted_turn_eq_turnDist' z w
  rw [← exp_two_pi_I_mul_argTurn z, ← hs_exp, ← hs_dist]
  exact four_mul_abs_le_norm_exp_two_pi_I_sub' (hs_dist.trans_le (turnDist_le_half z w))

private lemma weightedDiskMeasure_carlesonSquare_le_shifted {ω : ℂ → ℝ}
    (hω : IsDoublingDiskWeight ω) (d : ℕ) :
    ∃ K > (0 : ℝ), ∀ (a len : ℝ), 0 < len → len ≤ 1 →
      weightedDiskMeasure ω (carlesonSquare a len) ≤
        ENNReal.ofReal K * weightedDiskMeasure ω (carlesonSquare (a + (d : ℝ) * len) len) := by
  obtain ⟨_, ⟨C, hC_pos, hdoub⟩⟩ := isDoublingDiskWeight_iff.mp hω
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (16 * (8 * ((d : ℝ) + 1) + 1)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨C ^ m, by positivity, fun a len hlen0 hlen1 ↦ ?_⟩
  let aJ : ℝ := a + (d : ℝ) * len
  let cJ : ℝ := aJ + len / 2
  let r₀ : ℝ := 1 - len / 2
  let zJ : ℂ := (r₀ : ℂ) * Complex.exp (2 * Real.pi * I * (cJ : ℂ))
  have hr₀_lo : 1 / 2 ≤ r₀ := by dsimp [r₀]; linarith
  have hr₀_hi : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hexp_c : 2 * (Real.pi : ℂ) * I * (cJ : ℂ) = ((2 * Real.pi * cJ : ℝ) : ℂ) * I := by
    push_cast; ring
  have hzJ_norm : ‖zJ‖ = r₀ := by
    dsimp [zJ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
      hexp_c, norm_exp_ofReal_mul_I, mul_one]
  have hzJ_ne : zJ ≠ 0 := norm_ne_zero_iff.mp (hzJ_norm ▸ hr₀_pos.ne')
  have hzJ_ball : zJ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzJ_norm ▸ hr₀_hi)
  have hzJ_arg : argProj zJ = Complex.exp (2 * Real.pi * I * (cJ : ℂ)) := by
    dsimp [zJ]; rw [argProj_mul_ofReal (Complex.exp_ne_zero _) hr₀_pos, hexp_c, argProj_exp_mul_I]
  have hball_sub_QJ : ball zJ (len / 16) ⊆ carlesonSquare aJ len := fun u hu ↦ by
    have hud : ‖u - zJ‖ < len / 16 := mem_ball_iff_norm.mp hu
    have hun_hi : ‖u‖ < r₀ + len / 16 := by
      have h := norm_sub_norm_le u zJ; rw [hzJ_norm] at h; linarith
    have hun_lo : r₀ - len / 16 < ‖u‖ := by
      have h := norm_sub_norm_le zJ u; rw [hzJ_norm, norm_sub_rev] at h; linarith
    have hu_arc : argProj u ∈ circleArc aJ len := by
      rcases eq_or_lt_of_le hlen1 with rfl | hlen_lt
      · rw [circleArc_len_one, mem_sphere_zero_iff_norm]; exact norm_argProj u
      · have harg_diff : ‖argProj u - argProj zJ‖ < len / 4 := by
          have h1 := norm_argProj_sub_le_two_mul_norm_sub_div' (u := u) hzJ_ne
          rw [hzJ_norm] at h1
          have h2 : 2 * ‖u - zJ‖ / r₀ < 2 * (len / 16) / (1 / 2) :=
            lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) hr₀_pos)
              (div_le_div_of_nonneg_left (by positivity) (by norm_num) hr₀_lo)
          linarith
        obtain ⟨s, hs_exp, hs_dist⟩ := exists_shifted_turn_eq_turnDist' u zJ
        have hturn_lt : turnDist u zJ < len / 2 := by
          have h4 := four_mul_turnDist_le_norm_argProj_sub'' u zJ
          linarith [turnDist_nonneg u zJ]
        obtain ⟨m₁, hm₁⟩ := exp_two_pi_I_eq_iff.mp ((exp_two_pi_I_mul_argTurn zJ).trans hzJ_arg)
        obtain ⟨m₂, hm₂⟩ :=
          exp_two_pi_I_eq_iff.mp (hs_exp.trans (exp_two_pi_I_mul_argTurn zJ).symm)
        let t : ℝ := argTurn u - s + cJ
        have ht_diff : |t - cJ| < len / 2 := by
          dsimp [t]; rw [add_sub_cancel_right, hs_dist]; exact hturn_lt
        refine mem_circleArc_iff.mpr ⟨t, ⟨?_, ?_⟩, ?_⟩
        · have := (abs_lt.mp ht_diff).1; dsimp [cJ] at this; linarith
        · have := (abs_lt.mp ht_diff).2; dsimp [cJ] at this; linarith
        · rw [← exp_two_pi_I_mul_argTurn u]
          exact exp_two_pi_I_eq_iff.mpr ⟨m₁ + m₂, by dsimp [t]; push_cast; linarith⟩
    exact ⟨mem_ball_zero_iff.mpr (hun_hi.trans (by dsimp [r₀]; linarith)),
      hu_arc, by dsimp [r₀] at hun_lo; linarith⟩
  have hQI_sub_ball : carlesonSquare a len ⊆ ball zJ ((2 : ℝ) ^ m * (len / 16)) :=
    fun w ⟨hwb, hwa, hwr⟩ ↦ by
      obtain ⟨t, ht, hw_exp⟩ := mem_circleArc_iff.mp hwa
      have hwn_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hwb
      have htc : |t - cJ| ≤ ((d : ℝ) + 1) * len := abs_le.mpr ⟨by
        dsimp [cJ, aJ]; nlinarith [ht.1], by dsimp [cJ, aJ]; nlinarith [ht.2]⟩
      have harg_le : ‖argProj w - argProj zJ‖ ≤ 8 * ((d : ℝ) + 1) * len := by
        rw [hw_exp, hzJ_arg]
        have hpi : 2 * Real.pi * |t - cJ| ≤ 8 * (((d : ℝ) + 1) * len) :=
          mul_le_mul (by linarith [Real.pi_lt_four]) htc (abs_nonneg _) (by norm_num)
        exact (norm_exp_two_pi_I_sub_le t cJ).trans (by linarith)
      have hw_sub : w - zJ =
          ((‖w‖ - r₀ : ℝ) : ℂ) * argProj w + (r₀ : ℂ) * (argProj w - argProj zJ) := by
        have hzJ_eq : zJ = (r₀ : ℂ) * argProj zJ := by dsimp [zJ]; rw [hzJ_arg]
        nth_rw 1 [← norm_mul_argProj_eq' w, hzJ_eq]
        push_cast; ring
      rw [mem_ball_iff_norm, hw_sub]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_argProj, mul_one, Complex.norm_real, Real.norm_eq_abs,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      have hrad_abs : |‖w‖ - r₀| ≤ len / 2 := abs_le.mpr ⟨by dsimp [r₀]; linarith,
        by dsimp [r₀]; linarith⟩
      have hrad_lt : |‖w‖ - r₀| + r₀ * ‖argProj w - argProj zJ‖ <
          (8 * ((d : ℝ) + 1) + 1) * len := by
        have h1 : r₀ * ‖argProj w - argProj zJ‖ ≤ 1 * ‖argProj w - argProj zJ‖ :=
          mul_le_mul_of_nonneg_right hr₀_hi.le (norm_nonneg _)
        have hpos : 0 < 8 * ((d : ℝ) + 1) * len := by positivity
        linarith
      have hpow_le : (8 * ((d : ℝ) + 1) + 1) * len ≤ (2 : ℝ) ^ m * (len / 16) := by
        have h1 : (8 * ((d : ℝ) + 1) + 1) * 16 ≤ (2 : ℝ) ^ m := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ len / 16)]
      exact hrad_lt.trans_le hpow_le
  have hiter := measure_ball_two_pow_mul_le' hC_pos.le (hdoub zJ hzJ_ball) m
    (r := len / 16) (by positivity)
  exact (measure_mono hQI_sub_ball).trans
    (hiter.trans (mul_le_mul_right (measure_mono hball_sub_QJ) _))

/-! ### 3. Same-box necessity under doubling -/

/-- **Necessity of `[\omega]_{p,\alpha} < \infty` under doubling (Theorem 1.1, "only if" part)**:
if `0 < α`, `p.HolderConjugate p'`, `IsDoublingDiskWeight ω`, and `IsBoundedHardyKernelOp α p ω`,
then `hardyKernelWeightChar p p' α ω < ∞`. -/
theorem hardyKernelWeightChar_lt_top_of_isBoundedHardyKernelOp {α p p' : ℝ} (hα : 0 < α)
    (hp : p.HolderConjugate p') {ω : ℂ → ℝ} (hω : IsDoublingDiskWeight ω)
    (hbd : IsBoundedHardyKernelOp α p ω) :
    hardyKernelWeightChar p p' α ω < ∞ := by
  have hp0 : 0 < p := hp.pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hp.lt
  obtain ⟨hω_wt, _⟩ := isDoublingDiskWeight_iff.mp hω
  obtain ⟨hσ_int, d, θ₀, C₂, _, hθ₀_pos, hθ₀_le, hC₂_nn, hshift⟩ :=
    integrable_dualDiskWeight_and_shiftedBox_le_of_isBoundedHardyKernelOp hα hp hω_wt hbd
  have hσ_wt : IsDiskWeight (dualDiskWeight p' ω) := hω_wt.dualDiskWeight hσ_int
  have _ : IsFiniteMeasure (weightedDiskMeasure ω) := isFiniteMeasure_weightedDiskMeasure hω_wt
  have _ : IsFiniteMeasure (weightedDiskMeasure (dualDiskWeight p' ω)) :=
    isFiniteMeasure_weightedDiskMeasure hσ_wt
  obtain ⟨K, hK_pos, hdoub_box⟩ := weightedDiskMeasure_carlesonSquare_le_shifted hω d
  let M_small : ℝ := K * C₂
  let M_large : ℝ := (weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal *
    (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal ^ (p - 1) *
    (θ₀ ^ 2) ^ (-(p * α / 2))
  let M : ℝ := max M_small M_large
  refine lt_of_le_of_lt (hardyKernelWeightChar_le_iff.mpr fun a len hlen0 hlen1 ↦ ?_)
    (ENNReal.ofReal_lt_top (r := M))
  rcases le_or_gt len θ₀ with hlen_sm | hlen_lg
  · calc weightedDiskMeasure ω (carlesonSquare a len) *
          (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1)
        ≤ (ENNReal.ofReal K * weightedDiskMeasure ω (carlesonSquare (a + (d : ℝ) * len) len)) *
            (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) :=
          mul_le_mul_left (hdoub_box a len hlen0 hlen1) _
      _ = ENNReal.ofReal K *
            (weightedDiskMeasure ω (carlesonSquare (a + (d : ℝ) * len) len) *
              (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1)) := by
          ring
      _ ≤ ENNReal.ofReal K *
            (ENNReal.ofReal C₂ * (diskArea (carlesonSquare a len)) ^ (p * α / 2)) :=
          mul_le_mul_right (hshift a len hlen0 hlen_sm) _
      _ = ENNReal.ofReal M_small * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK_pos.le]
      _ ≤ ENNReal.ofReal M * (diskArea (carlesonSquare a len)) ^ (p * α / 2) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left M_small M_large)) _
  · have hω_le : weightedDiskMeasure ω (carlesonSquare a len) ≤
        ENNReal.ofReal (weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal :=
      (measure_mono carlesonSquare_subset_ball).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hσ_le : (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
        ENNReal.ofReal ((weightedDiskMeasure (dualDiskWeight p' ω)
          (ball (0 : ℂ) 1)).toReal ^ (p - 1)) := by
      have hm : weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len) ≤
          ENNReal.ofReal (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal :=
        (measure_mono carlesonSquare_subset_ball).trans_eq
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      exact (ENNReal.rpow_le_rpow hm hp1.le).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp1.le)
    have harea_lo : ENNReal.ofReal (θ₀ ^ 2) ≤ diskArea (carlesonSquare a len) := by
      obtain ⟨hlo, _⟩ := len_sq_le_toReal_diskArea_carlesonSquare_and_le (a := a) hlen0.le hlen1
      rw [← ENNReal.ofReal_toReal (measure_ne_top diskArea (carlesonSquare a len))]
      exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ hθ₀_pos.le hlen0.le).mpr hlen_lg.le |>.trans hlo)
    have harea_pow : ENNReal.ofReal ((θ₀ ^ 2) ^ (p * α / 2)) ≤
        (diskArea (carlesonSquare a len)) ^ (p * α / 2) :=
      (ENNReal.ofReal_rpow_of_pos (by positivity)).symm.trans_le
        (ENNReal.rpow_le_rpow harea_lo (mul_nonneg (mul_nonneg hp0.le hα.le) (by norm_num)))
    have hprod_le : weightedDiskMeasure ω (carlesonSquare a len) *
          (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1) ≤
        ENNReal.ofReal ((weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal *
          (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal ^ (p - 1)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact mul_le_mul' hω_le hσ_le
    have hθ_inv : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((θ₀ ^ 2) ^ (-(p * α / 2))) *
        (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((θ₀ ^ 2) ^ (-(p * α / 2))) *
            ENNReal.ofReal ((θ₀ ^ 2) ^ (p * α / 2)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity),
                neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal ((θ₀ ^ 2) ^ (-(p * α / 2))) *
              (diskArea (carlesonSquare a len)) ^ (p * α / 2) :=
            mul_le_mul_right harea_pow _
    calc weightedDiskMeasure ω (carlesonSquare a len) *
          (weightedDiskMeasure (dualDiskWeight p' ω) (carlesonSquare a len)) ^ (p - 1)
        ≤ ENNReal.ofReal ((weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal *
            (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal ^ (p - 1)) *
            1 := by rwa [mul_one]
      _ ≤ ENNReal.ofReal ((weightedDiskMeasure ω (ball (0 : ℂ) 1)).toReal *
            (weightedDiskMeasure (dualDiskWeight p' ω) (ball (0 : ℂ) 1)).toReal ^ (p - 1)) *
            (ENNReal.ofReal ((θ₀ ^ 2) ^ (-(p * α / 2))) *
              (diskArea (carlesonSquare a len)) ^ (p * α / 2)) :=
          mul_le_mul_right hθ_inv _
      _ = ENNReal.ofReal M_large * (diskArea (carlesonSquare a len)) ^ (p * α / 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal M * (diskArea (carlesonSquare a len)) ^ (p * α / 2) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end Papers.arxiv_2504_09992
