module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05128.PartialDataSymbolKernelAsymp

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Rouché Zero Localization and Linear Zero Density for `mellinSymbolExt`

This module combines the upper-half-plane asymptotic `mellinSymbolExt_asymp` with Rouché's theorem
(`TauCeti.rouche_exists_eq_zero_iff`) and Schwarz conjugation (`mellinSymbolExt_conj`) to prove
the sharp linear zero-density lower bound `exists_many_zeros_mellinSymbolExt` for `arXiv:2502.05128`
under standard Lean axioms: for every $\theta \in (0, \pi / 2)$, $n \in \mathbb{Z}$, and
$\alpha \in \mathbb{C}$ with $\|\alpha\| = 1$, there exist $C, R_0 \in \mathbb{R}$ ($R_0 > 0$) such
that for every $r \ge R_0$, `mellinSymbolExt θ n α` has at least
$(-\log(\sin\theta) / \pi)\,r - C$ distinct non-real zeros inside $\|z\| \le r$.
-/

public section

open MeasureTheory Set Filter Real Complex
open scoped Topology

namespace Papers.arxiv_2502_05128

section RoucheZeroDensity

private lemma norm_one_sub_exp_ge_quarter {ζ : ℂ} (hζ : ‖ζ‖ = 1 / 2) :
    (1 / 4 : ℝ) ≤ ‖1 - Complex.exp ζ‖ := by
  have hb := Complex.exp_bound (x := ζ) (by linarith) (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, ζ ^ m / (m.factorial : ℂ)) = 1 + ζ := by
    simp [Finset.sum_range_succ]
  rw [hsum, hζ] at hb
  have hnum : (1 / 2 : ℝ) ^ 2 * ((2 : ℕ).succ * (((2 : ℕ).factorial : ℝ) * (2 : ℕ))⁻¹) =
      3 / 16 := by norm_num
  rw [hnum] at hb
  have htri : ‖ζ‖ ≤ ‖Complex.exp ζ - 1‖ + ‖Complex.exp ζ - (1 + ζ)‖ := by
    have h := norm_sub_le (Complex.exp ζ - 1) (Complex.exp ζ - (1 + ζ))
    have heq : (Complex.exp ζ - 1) - (Complex.exp ζ - (1 + ζ)) = ζ := by ring
    rwa [heq] at h
  rw [norm_sub_rev 1 (Complex.exp ζ)]
  linarith

private lemma cpow_neg_half_I_mul {τ : ℝ} (hτ : 0 < τ) :
    ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) =
      ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  have hne : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne') Complex.I_ne_zero
  have hpolar : (τ : ℂ) * Complex.I =
      Complex.exp ((Real.log τ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hτ, Complex.exp_mul_I]
    simp
  have hlog : Complex.log ((τ : ℂ) * Complex.I) =
      (Real.log τ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hpolar]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [Real.pi_pos]
  have hpow : ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      Complex.exp ((Real.log τ * (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos hτ]
  rw [Complex.cpow_def_of_ne_zero hne, hlog, hpow, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma cpow_half_I_mul {τ : ℝ} (hτ : 0 < τ) :
    ((τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
      ((τ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  have hne : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne') Complex.I_ne_zero
  have hpolar : (τ : ℂ) * Complex.I =
      Complex.exp ((Real.log τ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hτ, Complex.exp_mul_I]
    simp
  have hlog : Complex.log ((τ : ℂ) * Complex.I) =
      (Real.log τ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hpolar]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [Real.pi_pos]
  have hpow : ((τ ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      Complex.exp ((Real.log τ * (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos hτ]
  rw [Complex.cpow_def_of_ne_zero hne, hlog, hpow, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma norm_cpow_neg_half_sub_le {z : ℂ} {τ : ℝ} (hz : 0 < z.im) (hτ : 0 < τ)
    (hτz : τ / 2 ≤ z.im) :
    ‖z ^ (-(1 / 2 : ℂ)) - ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ ≤
      2 * ‖z - (τ : ℂ) * Complex.I‖ / τ ^ (3 / 2 : ℝ) := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have hτI_ne : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne') Complex.I_ne_zero
  set u : ℂ := z ^ (1 / 2 : ℂ)
  set v : ℂ := ((τ : ℂ) * Complex.I) ^ (1 / 2 : ℂ)
  have hu_ne : u ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz_ne)
  have hv_ne : v ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hτI_ne)
  have hu_sq : u * u = z := by
    dsimp only [u]; rw [← Complex.cpow_add _ _ hz_ne]; norm_num
  have hv_sq : v * v = (τ : ℂ) * Complex.I := by
    dsimp only [v]; rw [← Complex.cpow_add _ _ hτI_ne]; norm_num
  have hu_inv : z ^ (-(1 / 2 : ℂ)) = u⁻¹ := Complex.cpow_neg z (1 / 2 : ℂ)
  have hv_inv : ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) = v⁻¹ :=
    Complex.cpow_neg ((τ : ℂ) * Complex.I) (1 / 2 : ℂ)
  have hu_re_pos : 0 < u.re := by
    have harg_lt : z.arg < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi z) ?_
      intro hpi; rw [Complex.arg_eq_pi_iff] at hpi; linarith [hpi.2]
    have harg_pos : 0 < z.arg := by
      have hsin : 0 < Real.sin z.arg := by
        rw [Complex.sin_arg]; exact div_pos hz (norm_pos_iff.mpr hz_ne)
      by_contra hle; push Not at hle
      have hneg := Complex.neg_pi_lt_arg z
      have hsin_nn : 0 ≤ Real.sin (-z.arg) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hsin_nn; linarith
    have hu_exp : u = ((‖z‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((z.arg / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [u]
      rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.log, add_mul, Complex.exp_add]
      congr 1
      · rw [show (Real.log ‖z‖ : ℂ) * (1 / 2 : ℂ) = ((Real.log ‖z‖ * (1 / 2 : ℝ) : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz_ne)]
      · congr 1; push_cast; ring
    rw [hu_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hv_re : v.re = τ ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2) := by
    dsimp only [v]
    rw [cpow_half_I_mul hτ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero,
      Real.cos_pi_div_four]
  have huv_re_pos : 0 < (u + v).re := by
    rw [Complex.add_re, hv_re]
    have : 0 < τ ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2) := by positivity
    linarith
  have huv_ne : u + v ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at huv_re_pos; exact lt_irrefl 0 huv_re_pos
  have halg : u⁻¹ - v⁻¹ = ((τ : ℂ) * Complex.I - z) / (u * v * (u + v)) := by
    have hdiff : v * v - u * u = (v - u) * (u + v) := by ring
    rw [← hu_sq, ← hv_sq, hdiff]
    field_simp [hu_ne, hv_ne, huv_ne]
  rw [hu_inv, hv_inv, halg, norm_div, norm_sub_rev ((τ : ℂ) * Complex.I) z, norm_mul, norm_mul]
  have hu_norm : (τ / 2) ^ (1 / 2 : ℝ) ≤ ‖u‖ := by
    dsimp only [u]
    rw [Complex.norm_cpow_of_ne_zero hz_ne]
    simp only [one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat, Complex.inv_im,
      Complex.im_ofNat, neg_zero, zero_div, mul_zero, Real.exp_zero, div_one]
    have hle : τ / 2 ≤ ‖z‖ := hτz.trans ((le_abs_self z.im).trans (Complex.abs_im_le_norm z))
    rw [show (2 : ℝ) / (2 * 2) = (2⁻¹ : ℝ) by norm_num]
    exact Real.rpow_le_rpow (by positivity) hle (by positivity)
  have hv_norm : ‖v‖ = τ ^ (1 / 2 : ℝ) := by
    dsimp only [v]
    rw [Complex.norm_cpow_of_ne_zero hτI_ne]
    simp [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have huv_norm : τ ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2) ≤ ‖u + v‖ := by
    calc τ ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2)
        ≤ (u + v).re := by rw [Complex.add_re, hv_re]; linarith
      _ ≤ |(u + v).re| := le_abs_self _
      _ ≤ ‖u + v‖ := Complex.abs_re_le_norm _
  have hden_ge : τ ^ (3 / 2 : ℝ) / 2 ≤ ‖u‖ * ‖v‖ * ‖u + v‖ := by
    have hprod_eq : (τ / 2) ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) *
        (τ ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2)) = τ ^ (3 / 2 : ℝ) / 2 := by
      rw [Real.div_rpow hτ.le zero_le_two, ← Real.sqrt_eq_rpow 2]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hrp : τ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) = τ ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]; norm_num
      calc τ ^ (1 / 2 : ℝ) / Real.sqrt 2 * τ ^ (1 / 2 : ℝ) *
              (τ ^ (1 / 2 : ℝ) * (Real.sqrt 2 / 2))
          = (τ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ)) *
              (Real.sqrt 2 / Real.sqrt 2) / 2 := by ring
        _ = τ ^ (3 / 2 : ℝ) / 2 := by rw [hrp, div_self h2ne, mul_one]
    rw [← hprod_eq, hv_norm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hu_norm (by positivity)) huv_norm
      (by positivity) (by positivity)
  calc ‖z - (τ : ℂ) * Complex.I‖ / (‖u‖ * ‖v‖ * ‖u + v‖)
      ≤ ‖z - (τ : ℂ) * Complex.I‖ / (τ ^ (3 / 2 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_ge
    _ = 2 * ‖z - (τ : ℂ) * Complex.I‖ / τ ^ (3 / 2 : ℝ) := by ring

private lemma log_le_two_mul_rpow_half {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 2 : ℝ))
  rw [Real.log_rpow hx] at h1
  linarith

private lemma rouche_zero_near_center {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) (α : ℂ) {a : ℝ} (ha_pos : 0 < a)
    {C₁ C₂ : ℂ} (hC₁_ne : C₁ ≠ 0) (hC₂_ne : C₂ ≠ 0)
    {K₁ K₂ K₃ : ℝ} (hK₁_nn : 0 ≤ K₁) (hK₂_nn : 0 ≤ K₂) (hK₃_nn : 0 ≤ K₃)
    (hasymp : ∀ z : ℂ, z.re < 0 → 0 < z.im →
      ‖mellinSymbolExt θ n α z -
        (C₁ / z + C₂ * z ^ (-(1 / 2 : ℂ)) * Complex.exp ((a : ℂ) * z))‖ ≤
        (K₁ / z.im + K₂ * Real.exp (z.re * a / 2) + K₃ / (-z.re)) / ‖z‖)
    (k : ℕ) :
    let w₀ : ℂ := -C₁ / C₂
    let τ : ℝ := (2 * Real.pi * (k : ℝ) + w₀.arg - Real.pi / 4) / a
    let σ : ℝ := (Real.log ‖w₀‖ - Real.log τ / 2) / a
    let zC : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
    let r : ℝ := 1 / (2 * a)
    2 * r < τ → 1 ≤ τ → σ + r < 0 →
    2 * ‖C₁‖ * ((|σ| + r) / τ) +
      2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * ((|σ| + r) / τ) +
      (4 * K₁ / τ + 2 * K₂ * Real.exp ((σ + r) * a / 2) + 2 * K₃ / (-(σ + r))) <
        ‖C₁‖ / 4 →
    ∃ w ∈ Metric.ball zC r, mellinSymbolExt θ n α w = 0 := by
  intro w₀ τ σ zC r hτ_big hτ_ge1 hσ_neg herr
  have hw₀_ne : w₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hC₁_ne) hC₂_ne
  have hw₀_norm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ_ge1
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hτI_ne : (τ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ_pos.ne') Complex.I_ne_zero
  let fk : ℂ → ℂ := fun z ↦
    C₁ / ((τ : ℂ) * Complex.I) +
      C₂ * (((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) * Complex.exp ((a : ℂ) * z)
  have hfk_zero : fk zC = 0 := by
    have hexp_zC : Complex.exp ((a : ℂ) * zC) =
        w₀ * (((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) := by
      have harg : (a : ℂ) * zC =
          ((Real.log ‖w₀‖ - Real.log τ / 2 : ℝ) : ℂ) +
          ((2 * Real.pi * (k : ℝ) + w₀.arg - Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        dsimp only [zC, σ, τ]
        have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
        push_cast; field_simp [ha_ne]
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_sub, Real.exp_log hw₀_norm_pos]
      have h1 : Real.exp (Real.log τ / 2) = τ ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hτ_pos]; congr 1; ring
      have h2 : (((‖w₀‖ / Real.exp (Real.log τ / 2) : ℝ) : ℂ)) =
          (‖w₀‖ : ℂ) * ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [h1, Real.rpow_neg hτ_pos.le, div_eq_mul_inv, Complex.ofReal_mul]
      have h3 : Complex.exp (((2 * Real.pi * (k : ℝ) + w₀.arg - Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((w₀.arg : ℂ) * Complex.I) *
            Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
        have hper : Complex.exp (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
              (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
        calc Complex.exp (((2 * Real.pi * (k : ℝ) + w₀.arg - Real.pi / 4 : ℝ) : ℂ) * Complex.I)
            = Complex.exp (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) *
                (Complex.exp ((w₀.arg : ℂ) * Complex.I) *
                  Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          _ = _ := by rw [hper, one_mul]
      rw [h2, h3, cpow_neg_half_I_mul hτ_pos]
      calc (‖w₀‖ : ℂ) * ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              (Complex.exp ((w₀.arg : ℂ) * Complex.I) *
                Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I))
          = ((‖w₀‖ : ℂ) * Complex.exp ((w₀.arg : ℂ) * Complex.I)) *
              (((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by ring
        _ = w₀ * (((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I w₀]
    have hsq : (((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        (((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) = ((τ : ℂ) * Complex.I)⁻¹ := by
      rw [← Complex.cpow_add _ _ hτI_ne,
        show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
    dsimp only [fk]
    rw [hexp_zC]
    calc C₁ / ((τ : ℂ) * Complex.I) +
            C₂ * ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
              (w₀ * ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
        = C₁ / ((τ : ℂ) * Complex.I) +
            (C₂ * w₀) * (((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) *
              ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) := by ring
      _ = C₁ / ((τ : ℂ) * Complex.I) + (-C₁) * ((τ : ℂ) * Complex.I)⁻¹ := by
          rw [hsq, show C₂ * w₀ = -C₁ by dsimp only [w₀]; field_simp [hC₂_ne]]
      _ = 0 := by ring
  have hfk_an : AnalyticOnNhd ℂ fk (Metric.closedBall zC r) := fun z _ ↦
    analyticAt_const.add
      (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp))
  have hsym_an : AnalyticOnNhd ℂ (mellinSymbolExt θ n α) (Metric.closedBall zC r) :=
    (analyticOnNhd_mellinSymbolExt hθ₀ hθ₁ n α).mono fun z hz ↦ by
      have hd : ‖z - zC‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
      have him_diff : |z.im - τ| ≤ r := by
        have : (z - zC).im = z.im - τ := by simp [zC]
        rw [← this]; exact (Complex.abs_im_le_norm _).trans hd
      have hz_im : 0 < z.im := by linarith [(abs_le.mp him_diff).1]
      exact hz_im.ne'
  have hstrict : ∀ z ∈ Metric.sphere zC r,
      ‖fk z - mellinSymbolExt θ n α z‖ < ‖fk z‖ := by
    intro z hz
    have hdist : ‖z - zC‖ = r := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hz
    have hfk_factor : fk z = (C₁ / ((τ : ℂ) * Complex.I)) *
        (1 - Complex.exp ((a : ℂ) * (z - zC))) := by
      have h0 : C₂ * ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.exp ((a : ℂ) * zC) =
          -(C₁ / ((τ : ℂ) * Complex.I)) := by
        have h := hfk_zero; dsimp only [fk] at h; linear_combination h
      have hexp_split : Complex.exp ((a : ℂ) * z) =
          Complex.exp ((a : ℂ) * zC) * Complex.exp ((a : ℂ) * (z - zC)) := by
        rw [← Complex.exp_add]; congr 1; ring
      dsimp only [fk]
      rw [hexp_split, ← mul_assoc, h0]
      ring
    have hfk_low : ‖C₁‖ / (4 * τ) ≤ ‖fk z‖ := by
      rw [hfk_factor, norm_mul, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hτ_pos.le, Complex.norm_I, mul_one]
      have hζ : ‖(a : ℂ) * (z - zC)‖ = 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, hdist]
        dsimp only [r]; field_simp [ha_pos.ne']
      calc ‖C₁‖ / (4 * τ) = ‖C₁‖ / τ * (1 / 4) := by ring
        _ ≤ ‖C₁‖ / τ * ‖1 - Complex.exp ((a : ℂ) * (z - zC))‖ :=
            mul_le_mul_of_nonneg_left (norm_one_sub_exp_ge_quarter hζ) (by positivity)
    have hre_diff : |z.re - σ| ≤ r := by
      have : (z - zC).re = z.re - σ := by simp [zC]
      rw [← this]; exact (Complex.abs_re_le_norm _).trans hdist.le
    have him_diff : |z.im - τ| ≤ r := by
      have : (z - zC).im = z.im - τ := by simp [zC]
      rw [← this]; exact (Complex.abs_im_le_norm _).trans hdist.le
    have hz_im_ge : τ / 2 ≤ z.im := by linarith [(abs_le.mp him_diff).1]
    have hz_im_pos : 0 < z.im := by linarith
    have hz_re_le : z.re ≤ σ + r := by linarith [(abs_le.mp hre_diff).2]
    have hz_re_neg : z.re < 0 := hz_re_le.trans_lt hσ_neg
    have hz_norm_ge : τ / 2 ≤ ‖z‖ :=
      hz_im_ge.trans ((le_abs_self z.im).trans (Complex.abs_im_le_norm z))
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hdist_τI : ‖z - (τ : ℂ) * Complex.I‖ ≤ |σ| + r := by
      have heq : z - (τ : ℂ) * Complex.I = (z - zC) + (σ : ℂ) := by
        dsimp only [zC]; ring
      rw [heq]
      calc ‖(z - zC) + (σ : ℂ)‖
          ≤ ‖z - zC‖ + ‖(σ : ℂ)‖ := norm_add_le _ _
        _ = |σ| + r := by rw [hdist, Complex.norm_real, Real.norm_eq_abs]; ring
    have hexp_bound : ‖Complex.exp ((a : ℂ) * z)‖ ≤
        Real.exp (1 / 2) * ‖w₀‖ * τ ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_exp]
      have hre_az : ((a : ℂ) * z).re = a * z.re := by simp
      rw [hre_az]
      have h1 : a * z.re ≤ a * σ + 1 / 2 := by
        have har : a * r = 1 / 2 := by dsimp only [r]; field_simp [ha_pos.ne']
        nlinarith
      have h2 : Real.exp (a * σ) = ‖w₀‖ * τ ^ (-(1 / 2 : ℝ)) := by
        have harg : a * σ = Real.log ‖w₀‖ - Real.log τ / 2 := by
          dsimp only [σ]; field_simp [ha_pos.ne']
        rw [harg, Real.exp_sub, Real.exp_log hw₀_norm_pos, Real.rpow_neg hτ_pos.le,
          div_eq_mul_inv, Real.rpow_def_of_pos hτ_pos]
        congr 2; ring
      calc Real.exp (a * z.re)
          ≤ Real.exp (a * σ + 1 / 2) := Real.exp_le_exp.mpr h1
        _ = Real.exp (1 / 2) * Real.exp (a * σ) := by rw [Real.exp_add, mul_comm]
        _ = Real.exp (1 / 2) * ‖w₀‖ * τ ^ (-(1 / 2 : ℝ)) := by rw [h2]; ring
    have hT1 : ‖C₁ / z - C₁ / ((τ : ℂ) * Complex.I)‖ ≤
        2 * ‖C₁‖ * ((|σ| + r) / τ) / τ := by
      have halg : C₁ / z - C₁ / ((τ : ℂ) * Complex.I) =
          C₁ * ((τ : ℂ) * Complex.I - z) / (z * ((τ : ℂ) * Complex.I)) := by
        have hτc_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
        field_simp [hz_ne, hτc_ne, Complex.I_ne_zero]
      rw [halg, norm_div, norm_mul, norm_mul, norm_sub_rev ((τ : ℂ) * Complex.I) z,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, Complex.norm_I, mul_one]
      calc ‖C₁‖ * ‖z - (τ : ℂ) * Complex.I‖ / (‖z‖ * τ)
          ≤ ‖C₁‖ * (|σ| + r) / ((τ / 2) * τ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdist_τI (norm_nonneg _))
              (by positivity) (mul_le_mul_of_nonneg_right hz_norm_ge hτ_pos.le)
        _ = 2 * ‖C₁‖ * ((|σ| + r) / τ) / τ := by ring
    have hT2 : ‖C₂ * (z ^ (-(1 / 2 : ℂ)) - ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        Complex.exp ((a : ℂ) * z)‖ ≤
        2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * ((|σ| + r) / τ) / τ := by
      rw [norm_mul, norm_mul]
      have hcp := norm_cpow_neg_half_sub_le hz_im_pos hτ_pos hz_im_ge
      have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hcp (norm_nonneg C₂)) hexp_bound
        (norm_nonneg _) (by positivity)
      have hpow_comb : τ ^ (-(1 / 2 : ℝ)) / τ ^ (3 / 2 : ℝ) = τ⁻¹ * τ⁻¹ := by
        rw [← Real.rpow_sub hτ_pos, show -(1 / 2 : ℝ) - 3 / 2 = (-2 : ℝ) by norm_num,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          mul_inv]
      calc ‖C₂‖ * ‖z ^ (-(1 / 2 : ℂ)) - ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ *
              ‖Complex.exp ((a : ℂ) * z)‖
          ≤ ‖C₂‖ * (2 * ‖z - (τ : ℂ) * Complex.I‖ / τ ^ (3 / 2 : ℝ)) *
              (Real.exp (1 / 2) * ‖w₀‖ * τ ^ (-(1 / 2 : ℝ))) := hstep
        _ ≤ ‖C₂‖ * (2 * (|σ| + r) / τ ^ (3 / 2 : ℝ)) *
              (Real.exp (1 / 2) * ‖w₀‖ * τ ^ (-(1 / 2 : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * (|σ| + r) *
              (τ ^ (-(1 / 2 : ℝ)) / τ ^ (3 / 2 : ℝ)) := by ring
        _ = 2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * ((|σ| + r) / τ) / τ := by
            rw [hpow_comb]; ring
    have hT3 : ‖mellinSymbolExt θ n α z - (C₁ / z + C₂ * z ^ (-(1 / 2 : ℂ)) *
        Complex.exp ((a : ℂ) * z))‖ ≤
        (4 * K₁ / τ + 2 * K₂ * Real.exp ((σ + r) * a / 2) + 2 * K₃ / (-(σ + r))) / τ := by
      have h0 := hasymp z hz_re_neg hz_im_pos
      have hneg_pos : 0 < -(σ + r) := by linarith
      have hnum_le : K₁ / z.im + K₂ * Real.exp (z.re * a / 2) + K₃ / (-z.re) ≤
          2 * K₁ / τ + K₂ * Real.exp ((σ + r) * a / 2) + K₃ / (-(σ + r)) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · calc K₁ / z.im ≤ K₁ / (τ / 2) :=
            div_le_div_of_nonneg_left hK₁_nn (by positivity) hz_im_ge
            _ = 2 * K₁ / τ := by ring
        · exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) hK₂_nn
        · exact div_le_div_of_nonneg_left hK₃_nn hneg_pos (by linarith)
      have hnum_nn : 0 ≤ 2 * K₁ / τ + K₂ * Real.exp ((σ + r) * a / 2) + K₃ / (-(σ + r)) := by
        positivity
      calc ‖mellinSymbolExt θ n α z - (C₁ / z + C₂ * z ^ (-(1 / 2 : ℂ)) *
              Complex.exp ((a : ℂ) * z))‖
          ≤ (K₁ / z.im + K₂ * Real.exp (z.re * a / 2) + K₃ / (-z.re)) / ‖z‖ := h0
        _ ≤ (2 * K₁ / τ + K₂ * Real.exp ((σ + r) * a / 2) + K₃ / (-(σ + r))) /
              (τ / 2) :=
            div_le_div₀ hnum_nn hnum_le (by positivity) hz_norm_ge
        _ = (4 * K₁ / τ + 2 * K₂ * Real.exp ((σ + r) * a / 2) +
              2 * K₃ / (-(σ + r))) / τ := by ring
    have hsplit_diff : mellinSymbolExt θ n α z - fk z =
        (C₁ / z - C₁ / ((τ : ℂ) * Complex.I)) +
        (C₂ * (z ^ (-(1 / 2 : ℂ)) - ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
          Complex.exp ((a : ℂ) * z)) +
        (mellinSymbolExt θ n α z - (C₁ / z + C₂ * z ^ (-(1 / 2 : ℂ)) *
          Complex.exp ((a : ℂ) * z))) := by
      dsimp only [fk]; ring
    rw [norm_sub_rev (fk z), hsplit_diff]
    calc ‖(C₁ / z - C₁ / ((τ : ℂ) * Complex.I)) +
            (C₂ * (z ^ (-(1 / 2 : ℂ)) - ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
              Complex.exp ((a : ℂ) * z)) +
            (mellinSymbolExt θ n α z - (C₁ / z + C₂ * z ^ (-(1 / 2 : ℂ)) *
              Complex.exp ((a : ℂ) * z)))‖
        ≤ ‖C₁ / z - C₁ / ((τ : ℂ) * Complex.I)‖ +
            ‖C₂ * (z ^ (-(1 / 2 : ℂ)) - ((τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
              Complex.exp ((a : ℂ) * z)‖ +
            ‖mellinSymbolExt θ n α z - (C₁ / z + C₂ * z ^ (-(1 / 2 : ℂ)) *
              Complex.exp ((a : ℂ) * z))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * ‖C₁‖ * ((|σ| + r) / τ) / τ +
            2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * ((|σ| + r) / τ) / τ +
            (4 * K₁ / τ + 2 * K₂ * Real.exp ((σ + r) * a / 2) +
              2 * K₃ / (-(σ + r))) / τ := add_le_add (add_le_add hT1 hT2) hT3
      _ = (2 * ‖C₁‖ * ((|σ| + r) / τ) +
            2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * ((|σ| + r) / τ) +
            (4 * K₁ / τ + 2 * K₂ * Real.exp ((σ + r) * a / 2) +
              2 * K₃ / (-(σ + r)))) / τ := by ring
      _ < (‖C₁‖ / 4) / τ := div_lt_div_of_pos_right herr hτ_pos
      _ = ‖C₁‖ / (4 * τ) := by ring
      _ ≤ ‖fk z‖ := hfk_low
  exact (TauCeti.rouche_exists_eq_zero_iff hfk_an hsym_an hstrict).mp
    ⟨zC, Metric.mem_ball_self hr_pos, hfk_zero⟩

private lemma upper_zero_norm_bound {a φ₀ L r : ℝ} (ha_pos : 0 < a) (k : ℕ) {w : ℂ}
    (hτ_big : 2 * r < (2 * Real.pi * (k : ℝ) + φ₀ - Real.pi / 4) / a)
    (hτ_ge1 : 1 ≤ (2 * Real.pi * (k : ℝ) + φ₀ - Real.pi / 4) / a)
    (hw_ball : w ∈ Metric.ball
      ((((L - Real.log ((2 * Real.pi * (k : ℝ) + φ₀ - Real.pi / 4) / a) / 2) / a : ℝ) : ℂ) +
        (((2 * Real.pi * (k : ℝ) + φ₀ - Real.pi / 4) / a : ℝ) : ℂ) * Complex.I) r) :
    0 < w.im ∧
    ‖w‖ ≤ (2 * Real.pi * (k : ℝ)) / a +
      ((|φ₀| + Real.pi / 4) / a + ((|L| / a) ^ 2 + (1 / a) ^ 2) + r) := by
  set τ : ℝ := (2 * Real.pi * (k : ℝ) + φ₀ - Real.pi / 4) / a
  set σ : ℝ := (L - Real.log τ / 2) / a
  set zC : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ_ge1
  have hd : ‖w - zC‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw_ball
  have him_pos : 0 < w.im := by
    have him_diff : |w.im - τ| < r := by
      have : (w - zC).im = w.im - τ := by simp [zC]
      rw [← this]; exact (Complex.abs_im_le_norm _).trans_lt hd
    linarith [(abs_lt.mp him_diff).1]
  have hpyth : ‖zC‖ ≤ τ + σ ^ 2 / (2 * τ) := by
    have hsq : ‖zC‖ ^ 2 = σ ^ 2 + τ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [zC, sq]
    have hle_sq : ‖zC‖ ^ 2 ≤ (τ + σ ^ 2 / (2 * τ)) ^ 2 := by
      rw [hsq]
      have hnn : 0 ≤ (σ ^ 2 / (2 * τ)) ^ 2 := sq_nonneg _
      have hexp : (τ + σ ^ 2 / (2 * τ)) ^ 2 = τ ^ 2 + σ ^ 2 + (σ ^ 2 / (2 * τ)) ^ 2 := by
        field_simp [hτ_pos.ne']; ring
      linarith
    exact le_of_sq_le_sq hle_sq (by positivity)
  have hσ_sq_bound : σ ^ 2 / (2 * τ) ≤ (|L| / a) ^ 2 + (1 / a) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log τ := Real.log_nonneg hτ_ge1
    have hlog_le : Real.log τ ≤ 2 * τ ^ (1 / 2 : ℝ) := log_le_two_mul_rpow_half hτ_pos
    have hσ_abs : |σ| ≤ |L| / a + (1 / a) * τ ^ (1 / 2 : ℝ) := by
      dsimp only [σ]
      rw [abs_div, abs_of_pos ha_pos]
      have htri : |L - Real.log τ / 2| ≤ |L| + Real.log τ / 2 := by
        calc |L - Real.log τ / 2|
            ≤ |L| + |Real.log τ / 2| := abs_sub _ _
          _ = |L| + Real.log τ / 2 := by rw [abs_of_nonneg (div_nonneg hlog_nn zero_le_two)]
      calc |L - Real.log τ / 2| / a
          ≤ (|L| + Real.log τ / 2) / a := div_le_div_of_nonneg_right htri ha_pos.le
        _ ≤ (|L| + τ ^ (1 / 2 : ℝ)) / a := div_le_div_of_nonneg_right (by linarith) ha_pos.le
        _ = |L| / a + (1 / a) * τ ^ (1 / 2 : ℝ) := by ring
    have hsq_le : σ ^ 2 ≤ 2 * (|L| / a) ^ 2 + 2 * (1 / a) ^ 2 * τ := by
      have hrp_sq : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le]; norm_num
      have h1 : σ ^ 2 = |σ| ^ 2 := (sq_abs σ).symm
      have h2 : |σ| ^ 2 ≤ (|L| / a + (1 / a) * τ ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hσ_abs 2
      have h3 : (|L| / a + (1 / a) * τ ^ (1 / 2 : ℝ)) ^ 2 ≤
          2 * (|L| / a) ^ 2 + 2 * ((1 / a) * τ ^ (1 / 2 : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (|L| / a - (1 / a) * τ ^ (1 / 2 : ℝ))]
      have h4 : ((1 / a) * τ ^ (1 / 2 : ℝ)) ^ 2 = (1 / a) ^ 2 * τ := by
        rw [mul_pow, hrp_sq]
      linarith
    calc σ ^ 2 / (2 * τ)
        ≤ (2 * (|L| / a) ^ 2 + 2 * (1 / a) ^ 2 * τ) / (2 * τ) :=
          div_le_div_of_nonneg_right hsq_le (by positivity)
      _ = (|L| / a) ^ 2 / τ + (1 / a) ^ 2 := by field_simp [hτ_pos.ne']
      _ ≤ (|L| / a) ^ 2 / 1 + (1 / a) ^ 2 :=
          add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hτ_ge1) le_rfl
      _ = (|L| / a) ^ 2 + (1 / a) ^ 2 := by rw [div_one]
  have hτ_le : τ ≤ (2 * Real.pi * (k : ℝ)) / a + (|φ₀| + Real.pi / 4) / a := by
    dsimp only [τ]
    have h1 : φ₀ - Real.pi / 4 ≤ |φ₀| + Real.pi / 4 := by
      linarith [le_abs_self φ₀, Real.pi_pos]
    calc (2 * Real.pi * (k : ℝ) + φ₀ - Real.pi / 4) / a
        ≤ (2 * Real.pi * (k : ℝ) + (|φ₀| + Real.pi / 4)) / a :=
          div_le_div_of_nonneg_right (by linarith) ha_pos.le
      _ = (2 * Real.pi * (k : ℝ)) / a + (|φ₀| + Real.pi / 4) / a := by ring
  have hw_norm : ‖w‖ ≤ (2 * Real.pi * (k : ℝ)) / a +
      ((|φ₀| + Real.pi / 4) / a + ((|L| / a) ^ 2 + (1 / a) ^ 2) + r) := by
    have htri : ‖w‖ ≤ ‖zC‖ + r := by
      have h := norm_add_le (w - zC) zC
      rw [sub_add_cancel] at h; linarith
    linarith
  exact ⟨him_pos, hw_norm⟩

private lemma exists_upper_zeros_mellinSymbolExt {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {α : ℂ} (hα : ‖α‖ = 1) :
    ∃ (K₀ : ℕ) (B : ℝ) (w : ℕ → ℂ),
      0 ≤ B ∧
      (∀ k : ℕ, K₀ ≤ k →
        0 < (w k).im ∧
        ‖w k‖ ≤ (2 * Real.pi * (k : ℝ)) / (-Real.log (Real.sin θ)) + B ∧
        mellinSymbolExt θ n α (w k) = 0) ∧
      Set.InjOn w {k : ℕ | K₀ ≤ k} := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hsin_lt : Real.sin θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hcos_lt : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  set a : ℝ := -Real.log (Real.sin θ)
  have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg hsin_pos hsin_lt)
  set C₁ : ℂ := 1 - α / (Real.cos θ : ℂ)
  set C₂ : ℂ := α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ))
  have hC₁_norm_pos : 0 < ‖C₁‖ := by
    have h1 : (Real.cos θ)⁻¹ - 1 ≤ ‖C₁‖ := by
      have htri := norm_sub_norm_le (α / (Real.cos θ : ℂ)) 1
      rw [norm_sub_rev (α / (Real.cos θ : ℂ)) 1, norm_div, hα, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hcos_pos.le, one_div] at htri
      exact htri
    have hgt1 : 1 < (Real.cos θ)⁻¹ := (one_lt_inv₀ hcos_pos).mpr hcos_lt
    linarith
  have hC₁_ne : C₁ ≠ 0 := norm_pos_iff.mp hC₁_norm_pos
  have hC₂_norm : ‖C₂‖ = Real.sqrt (2 * Real.pi) := by
    dsimp only [C₂]
    rw [norm_mul, norm_mul, hα, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    have hre : (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, Real.exp_zero, mul_one]
  have hC₂_norm_pos : 0 < ‖C₂‖ := by rw [hC₂_norm]; exact Real.sqrt_pos.mpr (by positivity)
  have hC₂_ne : C₂ ≠ 0 := norm_pos_iff.mp hC₂_norm_pos
  set w₀ : ℂ := -C₁ / C₂
  set φ₀ : ℝ := w₀.arg
  let τ : ℕ → ℝ := fun k ↦ (2 * Real.pi * (k : ℝ) + φ₀ - Real.pi / 4) / a
  let σ : ℕ → ℝ := fun k ↦ (Real.log ‖w₀‖ - Real.log (τ k) / 2) / a
  let zC : ℕ → ℂ := fun k ↦ (σ k : ℂ) + (τ k : ℂ) * Complex.I
  set r : ℝ := 1 / (2 * a)
  have hr_pos : 0 < r := by positivity
  have hτ_atTop : Tendsto τ atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact ((h1.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds).atTop_div_const ha_pos
  have hlogτ_atTop : Tendsto (fun k : ℕ ↦ Real.log (τ k)) atTop atTop :=
    Real.tendsto_log_atTop.comp hτ_atTop
  have hσ_atBot : Tendsto σ atTop atBot := by
    have h1 : Tendsto (fun k : ℕ ↦ Real.log ‖w₀‖ - Real.log (τ k) / 2) atTop atBot := by
      have hhalf : Tendsto (fun k : ℕ ↦ Real.log (τ k) / 2) atTop atTop :=
        hlogτ_atTop.atTop_div_const two_pos
      have hneg : Tendsto (fun k : ℕ ↦ -(Real.log (τ k) / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hhalf
      exact (tendsto_const_nhds.add_atBot hneg).congr fun k ↦ (sub_eq_add_neg _ _).symm
    exact h1.atBot_div_const ha_pos
  obtain ⟨K₁, K₂, K₃, hK₁_nn, hK₂_nn, hK₃_nn, hasymp⟩ := mellinSymbolExt_asymp hθ₀ hθ₁ n α
  have hlog_div_zero : Tendsto (fun k : ℕ ↦ (|σ k| + r) / τ k) atTop (𝓝 0) := by
    have hbound : ∀ᶠ k : ℕ in atTop,
        (|σ k| + r) / τ k ≤
          ((|Real.log ‖w₀‖| / a + r) / τ k) + (1 / a) * (τ k) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [hτ_atTop.eventually_ge_atTop 1] with k hk1
      have hτ_pos : 0 < τ k := zero_lt_one.trans_le hk1
      have hlog_nn : 0 ≤ Real.log (τ k) := Real.log_nonneg hk1
      have hσ_le : |σ k| ≤ |Real.log ‖w₀‖| / a + Real.log (τ k) / (2 * a) := by
        dsimp only [σ]
        rw [abs_div, abs_of_pos ha_pos]
        have htri : |Real.log ‖w₀‖ - Real.log (τ k) / 2| ≤
          |Real.log ‖w₀‖| + Real.log (τ k) / 2 := by
          calc |Real.log ‖w₀‖ - Real.log (τ k) / 2|
              ≤ |Real.log ‖w₀‖| + |Real.log (τ k) / 2| := abs_sub _ _
            _ = |Real.log ‖w₀‖| + Real.log (τ k) / 2 := by
                rw [abs_of_nonneg (div_nonneg hlog_nn zero_le_two)]
        calc |Real.log ‖w₀‖ - Real.log (τ k) / 2| / a
            ≤ (|Real.log ‖w₀‖| + Real.log (τ k) / 2) / a :=
              div_le_div_of_nonneg_right htri ha_pos.le
          _ = |Real.log ‖w₀‖| / a + Real.log (τ k) / (2 * a) := by ring
      have hlog_div : Real.log (τ k) / (2 * a * τ k) ≤ (1 / a) * (τ k) ^ (-(1 / 2 : ℝ)) := by
        have hle := log_le_two_mul_rpow_half hτ_pos
        have hrp : (τ k) ^ (1 / 2 : ℝ) / τ k = (τ k) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hτ_pos.le, div_eq_mul_inv]
          have hsq : τ k = (τ k) ^ (1 / 2 : ℝ) * (τ k) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hτ_pos]; norm_num
          conv_lhs => rhs; rw [hsq]
          have hne : (τ k) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos _).ne'
          field_simp [hne]
        calc Real.log (τ k) / (2 * a * τ k)
            ≤ (2 * (τ k) ^ (1 / 2 : ℝ)) / (2 * a * τ k) :=
              div_le_div_of_nonneg_right hle (by positivity)
          _ = (1 / a) * ((τ k) ^ (1 / 2 : ℝ) / τ k) := by ring
          _ = (1 / a) * (τ k) ^ (-(1 / 2 : ℝ)) := by rw [hrp]
      calc (|σ k| + r) / τ k
          ≤ ((|Real.log ‖w₀‖| / a + r) + Real.log (τ k) / (2 * a)) / τ k := by
            refine div_le_div_of_nonneg_right (by linarith) hτ_pos.le
        _ = (|Real.log ‖w₀‖| / a + r) / τ k + Real.log (τ k) / (2 * a * τ k) := by ring
        _ ≤ (|Real.log ‖w₀‖| / a + r) / τ k + (1 / a) * (τ k) ^ (-(1 / 2 : ℝ)) :=
            add_le_add le_rfl hlog_div
    have hzero1 : Tendsto (fun k : ℕ ↦ (|Real.log ‖w₀‖| / a + r) / τ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hτ_atTop
    have hzero2 : Tendsto (fun k : ℕ ↦ (1 / a) * (τ k) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hτ_atTop
      simpa using h.const_mul (1 / a)
    have hnn : ∀ᶠ k : ℕ in atTop, 0 ≤ (|σ k| + r) / τ k := by
      filter_upwards [hτ_atTop.eventually_ge_atTop 1] with k hk1
      exact div_nonneg (by positivity) (by linarith)
    exact squeeze_zero' hnn hbound (by simpa using hzero1.add hzero2)
  have hsmall_err : ∀ᶠ k : ℕ in atTop,
      2 * ‖C₁‖ * ((|σ k| + r) / τ k) +
      2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * ((|σ k| + r) / τ k) +
      (4 * K₁ / τ k + 2 * K₂ * Real.exp ((σ k + r) * a / 2) + 2 * K₃ / (-(σ k + r))) <
        ‖C₁‖ / 4 := by
    have h1 : Tendsto (fun k : ℕ ↦ 2 * ‖C₁‖ * ((|σ k| + r) / τ k)) atTop (𝓝 0) := by
      simpa using hlog_div_zero.const_mul (2 * ‖C₁‖)
    have h2 : Tendsto (fun k : ℕ ↦ 2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * ((|σ k| + r) / τ k))
        atTop (𝓝 0) := by
      simpa using hlog_div_zero.const_mul (2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖)
    have h3 : Tendsto (fun k : ℕ ↦ 4 * K₁ / τ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hτ_atTop
    have h4 : Tendsto (fun k : ℕ ↦ 2 * K₂ * Real.exp ((σ k + r) * a / 2)) atTop (𝓝 0) := by
      have hexp_arg : Tendsto (fun k : ℕ ↦ (σ k + r) * a / 2) atTop atBot :=
        ((hσ_atBot.atBot_add tendsto_const_nhds).atBot_mul_const ha_pos).atBot_div_const two_pos
      simpa using (Real.tendsto_exp_atBot.comp hexp_arg).const_mul (2 * K₂)
    have h5 : Tendsto (fun k : ℕ ↦ 2 * K₃ / (-(σ k + r))) atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ ↦ -(σ k + r)) atTop atTop :=
        tendsto_neg_atBot_atTop.comp (hσ_atBot.atBot_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hden
    have htot : Tendsto (fun k : ℕ ↦
        2 * ‖C₁‖ * ((|σ k| + r) / τ k) +
        2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * ((|σ k| + r) / τ k) +
        (4 * K₁ / τ k + 2 * K₂ * Real.exp ((σ k + r) * a / 2) + 2 * K₃ / (-(σ k + r))))
        atTop (𝓝 0) := by
      simpa using (h1.add h2).add ((h3.add h4).add h5)
    exact htot.eventually (gt_mem_nhds (by positivity))
  have hcond : ∀ᶠ k : ℕ in atTop,
      2 * r < τ k ∧ 1 ≤ τ k ∧ σ k + r < 0 ∧
      2 * ‖C₁‖ * ((|σ k| + r) / τ k) +
      2 * ‖C₂‖ * Real.exp (1 / 2) * ‖w₀‖ * ((|σ k| + r) / τ k) +
      (4 * K₁ / τ k + 2 * K₂ * Real.exp ((σ k + r) * a / 2) + 2 * K₃ / (-(σ k + r))) <
        ‖C₁‖ / 4 := by
    have hτ_big : ∀ᶠ k : ℕ in atTop, max (2 * r + 1) 1 ≤ τ k :=
      hτ_atTop.eventually_ge_atTop (max (2 * r + 1) 1)
    have hσ_neg : ∀ᶠ k : ℕ in atTop, σ k + r < 0 :=
      (hσ_atBot.atBot_add tendsto_const_nhds).eventually (Filter.eventually_lt_atBot 0)
    filter_upwards [hτ_big, hσ_neg, hsmall_err] with k hτk hσk herr
    exact ⟨lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hτk),
      (le_max_right _ _).trans hτk, hσk, herr⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hcond
  have hexists_zero : ∀ k : ℕ, K₀ ≤ k →
      ∃ w ∈ Metric.ball (zC k) r, mellinSymbolExt θ n α w = 0 := by
    intro k hk
    obtain ⟨hτ_big, hτ_ge1, hσ_neg, herr⟩ := hK₀ k hk
    exact rouche_zero_near_center hθ₀ hθ₁ n α ha_pos hC₁_ne hC₂_ne
      hK₁_nn hK₂_nn hK₃_nn hasymp k hτ_big hτ_ge1 hσ_neg herr
  classical
  let w : ℕ → ℂ := fun k ↦
    if hk : K₀ ≤ k then (hexists_zero k hk).choose else 0
  have hw_spec : ∀ k : ℕ, K₀ ≤ k →
      w k ∈ Metric.ball (zC k) r ∧ mellinSymbolExt θ n α (w k) = 0 := fun k hk ↦ by
    dsimp only [w]
    simp only [hk, ↓reduceDIte]
    exact (hexists_zero k hk).choose_spec
  set B : ℝ := (|φ₀| + Real.pi / 4) / a +
    ((|Real.log ‖w₀‖| / a) ^ 2 + (1 / a) ^ 2) + r
  refine ⟨K₀, B, w, by positivity, fun k hk ↦ ?_, ?_⟩
  · obtain ⟨hw_ball, hw_zero⟩ := hw_spec k hk
    obtain ⟨hτ_big, hτ_ge1, _, _⟩ := hK₀ k hk
    obtain ⟨him_pos, hw_norm⟩ := upper_zero_norm_bound ha_pos k hτ_big hτ_ge1 hw_ball
    exact ⟨him_pos, hw_norm, hw_zero⟩
  · intro j hj k hk hjk
    by_contra hne
    have hdj : ‖w j - zC j‖ < r := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp (hw_spec j hj).1
    have hdk : ‖w k - zC k‖ < r := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp (hw_spec k hk).1
    rw [hjk] at hdj
    have hdist_centers : ‖zC j - zC k‖ < 2 * r := by
      have h := norm_add_le (zC j - w k) (w k - zC k)
      rw [show zC j - w k + (w k - zC k) = zC j - zC k by ring, norm_sub_rev (zC j) (w k)] at h
      linarith
    have him_ge : 2 * Real.pi / a ≤ |(zC j - zC k).im| := by
      have him_eq : (zC j - zC k).im = (2 * Real.pi / a) * ((j : ℝ) - (k : ℝ)) := by
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
          zC, τ]
        ring
      rw [him_eq, abs_mul, abs_of_pos (div_pos (by positivity) ha_pos)]
      have hjk_ge1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      calc 2 * Real.pi / a = 2 * Real.pi / a * 1 := (mul_one _).symm
        _ ≤ 2 * Real.pi / a * |(j : ℝ) - (k : ℝ)| :=
            mul_le_mul_of_nonneg_left hjk_ge1 (by positivity)
    have h2r_eq : 2 * r = 1 / a := by dsimp only [r]; field_simp [ha_pos.ne']
    have hlt : 2 * Real.pi / a < 1 / a := by
      calc 2 * Real.pi / a ≤ |(zC j - zC k).im| := him_ge
        _ ≤ ‖zC j - zC k‖ := Complex.abs_im_le_norm _
        _ < 2 * r := hdist_centers
        _ = 1 / a := h2r_eq
    have hpi : 2 * Real.pi < 1 := by
      have := mul_lt_mul_of_pos_right hlt ha_pos
      rwa [div_mul_cancel₀ _ ha_pos.ne', div_mul_cancel₀ _ ha_pos.ne'] at this
    have hpi_ge : 2 ≤ Real.pi := by
      have h := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      rw [Real.sin_pi_div_two] at h
      linarith
    linarith

/-- **Sharp linear zero density of `mellinSymbolExt`**: for every `0 < θ < π / 2`, `n : ℤ`, and
`α : ℂ` with `‖α‖ = 1`, there exist `C, R₀ : ℝ` (`0 < R₀`) such that for every `r ≥ R₀`,
`mellinSymbolExt θ n α` has at least `((-Real.log (Real.sin θ)) / Real.pi) * r - C` distinct
non-real zeros inside the closed disk `‖z‖ ≤ r`. -/
theorem exists_many_zeros_mellinSymbolExt {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) {α : ℂ} (hα : ‖α‖ = 1) :
    ∃ (C : ℝ) (R₀ : ℝ), 0 < R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      ∃ S : Finset ℂ,
        (∀ z ∈ S, z.im ≠ 0 ∧ ‖z‖ ≤ r ∧ mellinSymbolExt θ n α z = 0) ∧
        ((-Real.log (Real.sin θ)) / Real.pi) * r - C ≤ (S.card : ℝ) := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hsin_lt : Real.sin θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  set a : ℝ := -Real.log (Real.sin θ)
  have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg hsin_pos hsin_lt)
  obtain ⟨K₁, B₁, w₁, hB₁_nn, hw₁, hw₁_inj⟩ :=
    exists_upper_zeros_mellinSymbolExt hθ₀ hθ₁ n hα
  have hα_conj : ‖starRingEnd ℂ α‖ = 1 := by rwa [Complex.norm_conj]
  obtain ⟨K₂, B₂, w₂', hB₂_nn, hw₂', hw₂'_inj⟩ :=
    exists_upper_zeros_mellinSymbolExt hθ₀ hθ₁ (-n) hα_conj
  let w₂ : ℕ → ℂ := fun k ↦ starRingEnd ℂ (w₂' k)
  have hw₂_inj : Set.InjOn w₂ {k : ℕ | K₂ ≤ k} := fun j hj k hk hjk ↦
    hw₂'_inj hj hk (starRingEnd ℂ |>.injective hjk)
  set C : ℝ := (K₁ : ℝ) + (K₂ : ℝ) + (a / (2 * Real.pi)) * (B₁ + B₂) + 2
  set R₀ : ℝ := max 1 (max ((2 * Real.pi * ((K₁ : ℝ) + 1)) / a + B₁)
    ((2 * Real.pi * ((K₂ : ℝ) + 1)) / a + B₂))
  refine ⟨C, R₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr ↦ ?_⟩
  have hr1 : (2 * Real.pi * ((K₁ : ℝ) + 1)) / a + B₁ ≤ r :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr2 : (2 * Real.pi * ((K₂ : ℝ) + 1)) / a + B₂ ≤ r :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  set N₁ : ℕ := Nat.floor (a * (r - B₁) / (2 * Real.pi))
  set N₂ : ℕ := Nat.floor (a * (r - B₂) / (2 * Real.pi))
  have hN₁_ge : K₁ ≤ N₁ := by
    refine Nat.le_floor ?_
    have h1 : 2 * Real.pi * (K₁ : ℝ) / a ≤ r - B₁ := by
      have : (2 * Real.pi * (K₁ : ℝ)) / a ≤ (2 * Real.pi * ((K₁ : ℝ) + 1)) / a :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ha_pos.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ha_pos.le
    rw [mul_div_cancel₀ _ ha_pos.ne'] at h2
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr (by linarith)
  have hN₂_ge : K₂ ≤ N₂ := by
    refine Nat.le_floor ?_
    have h1 : 2 * Real.pi * (K₂ : ℝ) / a ≤ r - B₂ := by
      have : (2 * Real.pi * (K₂ : ℝ)) / a ≤ (2 * Real.pi * ((K₂ : ℝ) + 1)) / a :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) ha_pos.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ha_pos.le
    rw [mul_div_cancel₀ _ ha_pos.ne'] at h2
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr (by linarith)
  classical
  let S₁ : Finset ℂ := (Finset.Icc K₁ N₁).image w₁
  let S₂ : Finset ℂ := (Finset.Icc K₂ N₂).image w₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hz₂
    have him1 : 0 < (w₁ k₁).im := (hw₁ k₁ (Finset.mem_Icc.mp hk₁).1).1
    have him2 : (w₂ k₂).im < 0 := by
      have h := (hw₂' k₂ (Finset.mem_Icc.mp hk₂).1).1
      dsimp only [w₂]; simp only [Complex.conj_im]; linarith
    rw [← heq] at him1
    linarith
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz₁ | hz₂
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz₁
      have hk_mem := Finset.mem_Icc.mp hk
      obtain ⟨him, hnorm, hzero⟩ := hw₁ k hk_mem.1
      have hk_le : (k : ℝ) ≤ a * (r - B₁) / (2 * Real.pi) :=
        (Nat.cast_le.mpr hk_mem.2).trans (Nat.floor_le (by
          have : 0 ≤ r - B₁ := by
            linarith [div_nonneg (by positivity : 0 ≤ 2 * Real.pi * ((K₁ : ℝ) + 1)) ha_pos.le]
          positivity))
      have hnorm_r : ‖w₁ k‖ ≤ r := by
        have h1 : (2 * Real.pi * (k : ℝ)) / a ≤ r - B₁ := by
          have hmul := mul_le_mul_of_nonneg_left hk_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at hmul
          exact (div_le_iff₀ ha_pos).mpr (by linarith)
        dsimp only [a] at h1
        linarith
      exact ⟨him.ne', hnorm_r, hzero⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz₂
      have hk_mem := Finset.mem_Icc.mp hk
      obtain ⟨him', hnorm', hzero'⟩ := hw₂' k hk_mem.1
      have him_neg : (w₂ k).im < 0 := by
        dsimp only [w₂]; simp only [Complex.conj_im]; linarith
      have hk_le : (k : ℝ) ≤ a * (r - B₂) / (2 * Real.pi) :=
        (Nat.cast_le.mpr hk_mem.2).trans (Nat.floor_le (by
          have : 0 ≤ r - B₂ := by
            linarith [div_nonneg (by positivity : 0 ≤ 2 * Real.pi * ((K₂ : ℝ) + 1)) ha_pos.le]
          positivity))
      have hnorm_r : ‖w₂ k‖ ≤ r := by
        have h1 : (2 * Real.pi * (k : ℝ)) / a ≤ r - B₂ := by
          have hmul := mul_le_mul_of_nonneg_left hk_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at hmul
          exact (div_le_iff₀ ha_pos).mpr (by linarith)
        have hnc : ‖w₂ k‖ = ‖w₂' k‖ := Complex.norm_conj (w₂' k)
        dsimp only [a] at h1
        linarith
      have hzero : mellinSymbolExt θ n α (w₂ k) = 0 := by
        have hconj := mellinSymbolExt_conj hθ₀ hθ₁ (-n) (starRingEnd ℂ α) (w₂ k)
        simp only [neg_neg, Complex.conj_conj] at hconj
        rw [← hconj]
        have heq : starRingEnd ℂ (w₂ k) = w₂' k := Complex.conj_conj (w₂' k)
        rw [heq, hzero', map_zero]
      exact ⟨him_neg.ne, hnorm_r, hzero⟩
  · have hcard1 : S₁.card = N₁ + 1 - K₁ := by
      dsimp only [S₁]
      rw [Finset.card_image_of_injOn (hw₁_inj.mono fun k hk ↦ (Finset.mem_Icc.mp hk).1),
        Nat.card_Icc]
    have hcard2 : S₂.card = N₂ + 1 - K₂ := by
      dsimp only [S₂]
      rw [Finset.card_image_of_injOn (hw₂_inj.mono fun k hk ↦ (Finset.mem_Icc.mp hk).1),
        Nat.card_Icc]
    have hcard_union : ((S₁ ∪ S₂).card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hc1_ge : a * (r - B₁) / (2 * Real.pi) - (K₁ : ℝ) ≤ (S₁.card : ℝ) := by
      rw [hcard1, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hlt : a * (r - B₁) / (2 * Real.pi) < (N₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hc2_ge : a * (r - B₂) / (2 * Real.pi) - (K₂ : ℝ) ≤ (S₂.card : ℝ) := by
      rw [hcard2, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hlt : a * (r - B₂) / (2 * Real.pi) < (N₂ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    rw [hcard_union]
    dsimp only [C]
    have halg : (a * (r - B₁) / (2 * Real.pi) - (K₁ : ℝ)) +
        (a * (r - B₂) / (2 * Real.pi) - (K₂ : ℝ)) =
        a / Real.pi * r - ((K₁ : ℝ) + (K₂ : ℝ) + a / (2 * Real.pi) * (B₁ + B₂)) := by ring
    calc a / Real.pi * r - ((K₁ : ℝ) + (K₂ : ℝ) + a / (2 * Real.pi) * (B₁ + B₂) + 2)
        ≤ (a * (r - B₁) / (2 * Real.pi) - (K₁ : ℝ)) +
            (a * (r - B₂) / (2 * Real.pi) - (K₂ : ℝ)) := by linarith
      _ ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := add_le_add hc1_ge hc2_ge

end RoucheZeroDensity

end Papers.arxiv_2502_05128
