module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Gjokaj, David Kalaj, Djordjije
   Vujadinovic, "On generalized M. Riesz conjugate function theorem for harmonic mappings",
   arXiv:2511.01084, https://arxiv.org/abs/2511.01084. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01084.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic
import Papers.arxiv_2511_01084.PointwiseDiscriminant
import Papers.arxiv_2511_01084.PointwiseLemmas

/-!
# Pointwise Sharp Majorant Inequalities for `arXiv:2511.01084`

This module proves the main pointwise inequalities of Gjokaj–Kalaj–Vujadinovic (`arXiv:2511.01084`):
- `theorem_theo123`, `theorem_theo123_eq`, and `theorem_theo123_eq_iff` (Theorem 1.4 and its
  sharp equality characterization for `p > 2`);
- `lemma_medium`, `lemma_medium_polar`, `lemma_medium_eq`, and `lemma_medium_eq_iff` (Lemma 1.3
  in both `G_kernel` and explicit polar coordinate forms, with sharp equality characterization).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2511_01084

open Real Complex Set

public section

/-! ### Private analytic helpers -/

private lemma cos_pi_div_pos' {p : ℝ} (hp : 2 < p) : 0 < Real.cos (Real.pi / p) := by
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by linarith : (0 : ℝ) < p)], ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  nlinarith [Real.pi_pos]

private lemma sin_pi_div_pos' {p : ℝ} (hp : 2 ≤ p) : 0 < Real.sin (Real.pi / p) := by
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

private lemma mono_nonneg_of_deriv {f f' : ℝ → ℝ} {a x : ℝ} (hax : a ≤ x)
    (hf : ∀ t ∈ Icc a x, HasDerivAt f (f' t) t) (hnonneg : ∀ t ∈ Icc a x, 0 ≤ f' t) :
    f a ≤ f x := by
  have hmono : MonotoneOn f (Icc a x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
    · exact fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hf t (Ioo_subset_Icc_self ht)).deriv]
      exact hnonneg t (Ioo_subset_Icc_self ht)
  exact hmono (left_mem_Icc.mpr hax) (right_mem_Icc.mpr hax) hax

private lemma strict_mono_of_deriv_pos {f f' : ℝ → ℝ} {a x : ℝ} (hax : a < x)
    (hf : ∀ t ∈ Icc a x, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo a x, 0 < f' t) :
    f a < f x := by
  have hmono : StrictMonoOn f (Icc a x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a x)
    · exact fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hf t (Ioo_subset_Icc_self ht)).deriv]
      exact hpos t ht
  exact hmono (left_mem_Icc.mpr hax.le) (right_mem_Icc.mpr hax.le) hax

private lemma quad_pos_of_disc_lt {a b c : ℝ} (hc : 0 < c)
    (hdisc : b ^ 2 < 4 * a * c) (t : ℝ) : 0 < a + b * t + c * t ^ 2 := by
  have h : 4 * c * (a + b * t + c * t ^ 2) = (2 * c * t + b) ^ 2 + (4 * a * c - b ^ 2) := by ring
  nlinarith only [hc, h, hdisc, sq_nonneg (2 * c * t + b)]

private lemma rpow_ge_tangent {p a v : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hv : 0 ≤ v) :
    a ^ (p / 2) + p / 2 * a ^ (p / 2 - 1) * (v - a) ≤ v ^ (p / 2) := by
  rcases eq_or_lt_of_le hv with rfl | hv0
  · have hmul : a ^ (p / 2 - 1) * a = a ^ (p / 2) := by
      rw [← Real.rpow_add_one ha.ne']; congr 1; ring
    have h1 : a ^ (p / 2) + p / 2 * a ^ (p / 2 - 1) * (0 - a) = (1 - p / 2) * a ^ (p / 2) := by
      linear_combination -(p / 2) * hmul
    rw [Real.zero_rpow (by linarith), h1]
    nlinarith only [hp, Real.rpow_nonneg ha.le (p / 2)]
  · let g : ℝ → ℝ := fun u ↦ u ^ (p / 2) - a ^ (p / 2) - p / 2 * a ^ (p / 2 - 1) * (u - a)
    let g' : ℝ → ℝ := fun u ↦ p / 2 * (u ^ (p / 2 - 1) - a ^ (p / 2 - 1))
    have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt g (g' u) u := fun u hu ↦ by
      have hpow : HasDerivAt (fun w : ℝ ↦ w ^ (p / 2)) (p / 2 * u ^ (p / 2 - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu.ne')
      have hlin : HasDerivAt (fun w : ℝ ↦ p / 2 * a ^ (p / 2 - 1) * (w - a))
          (p / 2 * a ^ (p / 2 - 1)) u := by
        simpa using ((hasDerivAt_id' u).sub_const a).const_mul (p / 2 * a ^ (p / 2 - 1))
      convert (hpow.sub_const (a ^ (p / 2))).fun_sub hlin using 1; simp only [g']; ring
    rcases le_total a v with hav | hva
    · have h := mono_nonneg_of_deriv hav (fun u hu ↦ hderiv u (ha.trans_le hu.1)) (fun u hu ↦ by
        simp only [g']
        nlinarith only [hp, Real.rpow_le_rpow ha.le hu.1 (show 0 ≤ p / 2 - 1 by linarith)])
      simp only [g] at h; linarith
    · have h := mono_nonneg_of_deriv hva (f := fun u ↦ -g u) (f' := fun u ↦ -g' u)
        (fun u hu ↦ (hderiv u (hv0.trans_le hu.1)).neg) (fun u hu ↦ by
        simp only [g']
        have hle := Real.rpow_le_rpow (hv0.trans_le hu.1).le hu.2 (show 0 ≤ p / 2 - 1 by linarith)
        nlinarith only [hp, hle])
      simp only [g] at h; linarith

private lemma rpow_ge_taylor2 {p P Q v : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4)
    (hP : 0 < P) (hPv : P ≤ v) (hvQ : v ≤ Q) :
    P ^ (p / 2) + p / 2 * P ^ (p / 2 - 1) * (v - P) +
      p * (p - 2) / 8 * Q ^ (p / 2 - 2) * (v - P) ^ 2 ≤ v ^ (p / 2) := by
  let g : ℝ → ℝ := fun s ↦ s ^ (p / 2) - P ^ (p / 2) - p / 2 * P ^ (p / 2 - 1) * (s - P) -
    p * (p - 2) / 8 * Q ^ (p / 2 - 2) * (s - P) ^ 2
  let g' : ℝ → ℝ := fun s ↦ p / 2 * (s ^ (p / 2 - 1) - P ^ (p / 2 - 1)) -
    p * (p - 2) / 4 * Q ^ (p / 2 - 2) * (s - P)
  let g'' : ℝ → ℝ := fun s ↦ p * (p - 2) / 4 * (s ^ (p / 2 - 2) - Q ^ (p / 2 - 2))
  have hg'_deriv : ∀ s ∈ Icc P v, HasDerivAt g' (g'' s) s := fun s hs ↦ by
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (p / 2 - 1)) ((p / 2 - 1) * s ^ (p / 2 - 1 - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl (hP.trans_le hs.1).ne')
    have hlin : HasDerivAt (fun u : ℝ ↦ p * (p - 2) / 4 * Q ^ (p / 2 - 2) * (u - P))
        (p * (p - 2) / 4 * Q ^ (p / 2 - 2)) s := by
      simpa using ((hasDerivAt_id' s).sub_const P).const_mul (p * (p - 2) / 4 * Q ^ (p / 2 - 2))
    convert ((hpow.sub_const _).const_mul (p / 2)).fun_sub hlin using 1
    simp only [g'']; rw [show p / 2 - 1 - 1 = p / 2 - 2 by ring]; ring
  have hg_deriv : ∀ s ∈ Icc P v, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (p / 2)) (p / 2 * s ^ (p / 2 - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl (hP.trans_le hs.1).ne')
    have hlin : HasDerivAt (fun u : ℝ ↦ p / 2 * P ^ (p / 2 - 1) * (u - P))
        (p / 2 * P ^ (p / 2 - 1)) s := by
      simpa using ((hasDerivAt_id' s).sub_const P).const_mul (p / 2 * P ^ (p / 2 - 1))
    have hsq : HasDerivAt (fun u : ℝ ↦ p * (p - 2) / 8 * Q ^ (p / 2 - 2) * (u - P) ^ 2)
        (p * (p - 2) / 4 * Q ^ (p / 2 - 2) * (s - P)) s := by
      convert (((hasDerivAt_id' s).sub_const P).pow 2).const_mul
        (p * (p - 2) / 8 * Q ^ (p / 2 - 2)) using 1; ring
    convert ((hpow.sub_const _).fun_sub hlin).fun_sub hsq using 1; simp only [g']; ring
  have hg'_nonneg : ∀ s ∈ Icc P v, 0 ≤ g' s := fun s hs ↦ by
    have h := mono_nonneg_of_deriv hs.1 (fun u hu ↦ hg'_deriv u ⟨hu.1, hu.2.trans hs.2⟩)
      (fun u hu ↦ by
        simp only [g'']
        have hle := Real.rpow_le_rpow_of_nonpos (hP.trans_le hu.1)
          ((hu.2.trans hs.2).trans hvQ) (show p / 2 - 2 ≤ 0 by linarith)
        have hcoeff : 0 ≤ p * (p - 2) / 4 := by nlinarith only [hp2]
        nlinarith only [hcoeff, hle])
    have h0 : g' P = 0 := by simp [g']
    linarith only [h, h0]
  have h := mono_nonneg_of_deriv hPv hg_deriv hg'_nonneg
  have h0 : g P = 0 := by simp [g]
  simp only [g] at h h0
  linarith only [h, h0]

private lemma sinh_mul_le {lam u : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hu : 0 ≤ u) :
    Real.sinh (lam * u) ≤ lam * Real.sinh u := by
  have h := mono_nonneg_of_deriv hu
    (f := fun t ↦ lam * Real.sinh t - Real.sinh (lam * t))
    (f' := fun t ↦ lam * (Real.cosh t - Real.cosh (lam * t)))
    (fun t _ ↦ by
      have hlin : HasDerivAt (fun s ↦ lam * s) lam t := by
        simpa using (hasDerivAt_id' t).const_mul lam
      have hc : HasDerivAt (fun s ↦ Real.sinh (lam * s)) (Real.cosh (lam * t) * lam) t :=
        ((Real.hasDerivAt_sinh (lam * t)).comp t hlin).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      convert ((Real.hasDerivAt_sinh t).const_mul lam).fun_sub hc using 1; ring)
    (fun t ht ↦ by
      have hcosh : Real.cosh (lam * t) ≤ Real.cosh t := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg h0 ht.1), abs_of_nonneg ht.1]
        nlinarith only [h1, ht.1]
      exact mul_nonneg h0 (sub_nonneg.mpr hcosh))
  simp only [mul_zero, Real.sinh_zero, sub_self] at h
  linarith only [h]

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht ↦ by
    have := mono_nonneg_of_deriv ht
      (f := fun u ↦ Real.cos u - (1 - u ^ 2 / 2)) (f' := fun u ↦ u - Real.sin u)
      (fun u _ ↦ by
        convert (Real.hasDerivAt_cos u).fun_sub
          ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 u).div_const 2)) using 1
        norm_num; ring)
      (fun u hu ↦ by linarith [Real.sin_le hu.1])
    simpa using this
  have h2 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht ↦ by
    have := mono_nonneg_of_deriv ht
      (f := fun u ↦ Real.sin u - (u - u ^ 3 / 6)) (f' := fun u ↦ Real.cos u - (1 - u ^ 2 / 2))
      (fun u _ ↦ by
        convert (Real.hasDerivAt_sin u).fun_sub
          ((hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 6)) using 1
        norm_num; ring)
      (fun u hu ↦ by linarith [h1 u hu.1])
    simpa using this
  have := mono_nonneg_of_deriv hx
    (f := fun u ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
    (f' := fun u ↦ Real.sin u - (u - u ^ 3 / 6))
    (fun u _ ↦ by
      convert (((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 u).div_const 2)).fun_add
        ((hasDerivAt_pow 4 u).div_const 24)).fun_sub (Real.hasDerivAt_cos u) using 1
      norm_num; ring)
    (fun u hu ↦ by linarith [h2 u hu.1])
  simpa using this

private lemma low_p_c_const_lt_two_cos_div_sq {p : ℝ} (hp : 2 < p) (hp11 : p ≤ 11 / 4) :
    -1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p <
      2 * Real.cos (Real.pi / p) / p ^ 2 := by
  set x := Real.pi / 2 - Real.pi / p
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by
    have : Real.pi / p < Real.pi / 2 := by
      rw [div_lt_div_iff₀ hp0 (by norm_num)]; nlinarith [Real.pi_pos]
    simp only [x]; linarith
  have hx_hi : x ≤ 0.43 := by
    have h1 : Real.pi / (11 / 4 : ℝ) ≤ Real.pi / p := by
      rw [div_le_div_iff₀ (by norm_num) hp0]; nlinarith [Real.pi_pos]
    have h2 : x ≤ 3 * Real.pi / 22 := by simp only [x]; linarith
    linarith [Real.pi_lt_d4]
  have hcos : Real.cos (Real.pi / p) = Real.sin x := by
    rw [show Real.pi / p = Real.pi / 2 - x by simp only [x]; ring, Real.cos_pi_div_two_sub]
  have hsin : Real.sin (Real.pi / p) = Real.cos x := by
    rw [show Real.pi / p = Real.pi / 2 - x by simp only [x]; ring, Real.sin_pi_div_two_sub]
  have h2p : 2 / p = 1 - 2 * x / Real.pi := by
    simp only [x]; field_simp [Real.pi_pos.ne', hp0.ne']; ring
  have h2psq : 2 / p ^ 2 = (1 - 2 * x / Real.pi) ^ 2 / 2 := by
    rw [show 2 / p ^ 2 = (2 / p) ^ 2 / 2 by ring, h2p]
  rw [show 2 * Real.sin (Real.pi / p) / p = (2 / p) * Real.sin (Real.pi / p) by ring,
    show 2 * Real.cos (Real.pi / p) / p ^ 2 = (2 / p ^ 2) * Real.cos (Real.pi / p) by ring,
    hcos, hsin, h2p, h2psq]
  set invp := 1 / Real.pi
  have hinv_lo : (0.3183 : ℝ) < invp := by
    simp only [invp]; rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d4]
  have hinv_hi : invp < 0.3184 := by
    simp only [invp]; rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
  have h1m_pos : 0 < 1 - 2 * x * invp := by nlinarith only [hx0, hx_hi, hinv_lo, hinv_hi]
  have h1m_lt : 1 - 2 * x * invp < 1 := by nlinarith only [hx0, hinv_lo]
  have hcoef_pos : 0 < 1 - (1 - 2 * x * invp) ^ 2 / 2 := by nlinarith only [h1m_pos, h1m_lt]
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx0.le
  have hcos_le : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := cos_le_taylor4 hx0.le
  have hpoly :
      (1 - (1 - 2 * x * invp) ^ 2 / 2) * x +
        (1 - 2 * x * invp) * (1 - x ^ 2 / 2 + x ^ 4 / 24) - 1 =
      x * ((1 / 2 - 2 * invp) * (1 - x) + (invp - 2 * invp ^ 2) * x ^ 2 +
        x ^ 3 / 24 - invp * x ^ 4 / 12) := by ring
  have hbrack :
      (1 / 2 - 2 * invp) * (1 - x) + (invp - 2 * invp ^ 2) * x ^ 2 +
        x ^ 3 / 24 - invp * x ^ 4 / 12 < 0 := by
    have ht1 : (1 / 2 - 2 * invp) * (1 - x) < -0.077 := by
      nlinarith only [hx0, hx_hi, hinv_lo, hinv_hi]
    have hx2 : x ^ 2 ≤ 0.43 ^ 2 := by nlinarith only [hx0, hx_hi]
    have hx3 : x ^ 3 ≤ 0.43 ^ 3 := by nlinarith only [hx0, hx_hi, hx2]
    have ht2 : (invp - 2 * invp ^ 2) * x ^ 2 ≤ 0.116 * 0.43 ^ 2 := by
      have h1 : 0 ≤ invp - 2 * invp ^ 2 := by nlinarith only [hinv_lo, hinv_hi]
      have h2 : invp - 2 * invp ^ 2 ≤ 0.116 := by nlinarith only [hinv_lo, hinv_hi]
      nlinarith only [hx2, h1, h2, sq_nonneg x]
    have ht4 : 0 ≤ invp * x ^ 4 / 12 := by
      have : 0 ≤ invp := by linarith only [hinv_lo]
      positivity
    linarith only [ht1, ht2, hx3, ht4]
  have hprod : x * ((1 / 2 - 2 * invp) * (1 - x) + (invp - 2 * invp ^ 2) * x ^ 2 +
      x ^ 3 / 24 - invp * x ^ 4 / 12) < 0 := mul_neg_of_pos_of_neg hx0 hbrack
  rw [show 2 * x / Real.pi = 2 * x * invp by simp only [invp]; ring]
  nlinarith only [hcoef_pos, h1m_pos, hsin_le, hcos_le, hpoly, hprod]

/-- Strict discriminant inequality for the low-`p` (`2 < p ≤ 11 / 4`, `w > 1`) negative-`y`
subcase. -/
private lemma low_p_neg_y_discriminant_lt {p w : ℝ} (hp : 2 < p) (hp11 : p ≤ 11 / 4)
    (hw1 : 1 < w) :
    Real.sin (Real.pi / p) ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2 <
      Real.cos (Real.pi / p) * ((w - 1) ^ 2 / (2 * w)) *
        ((-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) +
          2 * (p - 2) * Real.cos (Real.pi / p) / p ^ 2 * w ^ (p / 2 - 1)) := by
  set q := Real.pi / p
  set a := (p - 2) / 2
  set s := Real.log w
  set u := s / 4
  set v := Real.exp u
  set c_const := -1 + Real.cos q + 2 * Real.sin q / p
  set c_w := 2 * (p - 2) * Real.cos q / p ^ 2
  set L := (p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2)
  have hp0 : 0 < p := by linarith
  have hw : 0 < w := by linarith
  have ha0 : 0 < a := by simp only [a]; linarith
  have ha_hi : a ≤ 3 / 8 := by simp only [a]; linarith
  have hs0 : 0 < s := Real.log_pos hw1
  have hu0 : 0 < u := by simp only [u]; positivity
  have hv0 : 0 < v := Real.exp_pos u
  have hcos : 0 < Real.cos q := cos_pi_div_pos' hp
  have hcc0 : 0 < c_const := one_sub_cos_lt_two_sin_div hp
  have hcw0 : 0 < c_w := by
    simp only [c_w]
    have : 0 < p - 2 := by linarith
    positivity
  have hwm1 : (w - 1) ^ 2 / (2 * w) = 2 * Real.sinh (s / 2) ^ 2 := by
    have hew : w = Real.exp s := (Real.exp_log hw).symm
    have h1 : Real.exp (s / 2) ^ 2 = Real.exp s := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hne : Real.exp (s / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [hew, Real.sinh_eq, Real.exp_neg, ← h1]; field_simp
  have h1mw : (1 - w ^ (p / 2 - 1)) ^ 2 = 4 * Real.exp (a * s) * Real.sinh (a * s / 2) ^ 2 := by
    have hwa : w ^ (p / 2 - 1) = Real.exp (a * s) := by
      rw [Real.rpow_def_of_pos hw]; congr 1; simp only [a, s]; ring
    have h1 : Real.exp (a * s / 2) ^ 2 = Real.exp (a * s) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hne : Real.exp (a * s / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [hwa, Real.sinh_eq, Real.exp_neg, ← h1]; field_simp; ring
  have hsinh_le : Real.sinh (a * s / 2) ≤ a * Real.sinh (s / 2) / Real.cosh u := by
    have h1 := sinh_mul_le (show 0 ≤ 2 * a by linarith) (show 2 * a ≤ 1 by linarith) hu0.le
    have h2 : Real.sinh (s / 2) = 2 * Real.sinh u * Real.cosh u := by
      rw [show s / 2 = 2 * u by simp only [u]; ring, Real.sinh_two_mul]
    rw [show a * s / 2 = (2 * a) * u by simp only [u]; ring, h2, le_div_iff₀ (Real.cosh_pos u)]
    nlinarith only [h1, Real.cosh_pos u]
  have hsinh_ratio :
      Real.sin q ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2 ≤
        ((w - 1) ^ 2 / (2 * w)) * (L * Real.exp (a * s) / Real.cosh u ^ 2) := by
    rw [h1mw, hwm1]
    have hsq := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hsinh_le 2
    have hmul :
        Real.sin q ^ 2 / p ^ 2 * (4 * Real.exp (a * s) * Real.sinh (a * s / 2) ^ 2) ≤
          Real.sin q ^ 2 / p ^ 2 *
            (4 * Real.exp (a * s) * (a * Real.sinh (s / 2) / Real.cosh u) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
    have hrhs_eq :
        Real.sin q ^ 2 / p ^ 2 *
            (4 * Real.exp (a * s) * (a * Real.sinh (s / 2) / Real.cosh u) ^ 2) =
          2 * Real.sinh (s / 2) ^ 2 * (L * Real.exp (a * s) / Real.cosh u ^ 2) := by
      rw [div_pow, mul_pow]
      have : 4 * Real.sin q ^ 2 / p ^ 2 * a ^ 2 = 2 * L := by simp only [L, a]; ring
      linear_combination Real.exp (a * s) * Real.sinh (s / 2) ^ 2 / Real.cosh u ^ 2 * this
    linarith only [hmul, hrhs_eq]
  have hwm1_pos : 0 < (w - 1) ^ 2 / (2 * w) := by
    have : 0 < (w - 1) ^ 2 := sq_pos_of_ne_zero (by linarith); positivity
  suffices hdiv :
      L * Real.exp (a * s) / Real.cosh u ^ 2 <
        Real.cos q * (c_const + c_w * w ^ (p / 2 - 1)) by
    have hmul := mul_lt_mul_of_pos_left hdiv hwm1_pos
    have hrew : Real.cos q * ((w - 1) ^ 2 / (2 * w)) * (c_const + c_w * w ^ (p / 2 - 1)) =
        ((w - 1) ^ 2 / (2 * w)) * (Real.cos q * (c_const + c_w * w ^ (p / 2 - 1))) := by ring
    linarith only [hsinh_ratio, hmul, hrew]
  have hwa : w ^ (p / 2 - 1) = v ^ (4 * a) := by
    rw [Real.rpow_def_of_pos hw, Real.rpow_def_of_pos hv0, Real.log_exp]
    congr 1; simp only [u, s, a]; ring
  have hexp_as : Real.exp (a * s) = v ^ (4 * a) := by
    rw [Real.rpow_def_of_pos hv0, Real.log_exp]; congr 1; simp only [u]; ring
  set S := v ^ (1 - 2 * a) + v ^ (-(1 + 2 * a))
  have hS_pos : 0 < S := add_pos (Real.rpow_pos_of_pos hv0 _) (Real.rpow_pos_of_pos hv0 _)
  have hSv_sq : v ^ (4 * a) * S ^ 2 = (v + v⁻¹) ^ 2 := by
    have hmul : S * v ^ (2 * a) = v + v⁻¹ := by
      simp only [S]
      rw [add_mul, ← Real.rpow_add hv0, ← Real.rpow_add hv0,
        show 1 - 2 * a + 2 * a = (1 : ℝ) by ring, show -(1 + 2 * a) + 2 * a = (-1 : ℝ) by ring,
        Real.rpow_one, Real.rpow_neg_one]
    rw [← hmul, mul_pow, ← Real.rpow_natCast (v ^ (2 * a)) 2, ← Real.rpow_mul hv0.le,
      show (2 * a) * (2 : ℕ) = 4 * a by push_cast; ring]; ring
  have hfrac : L * Real.exp (a * s) / Real.cosh u ^ 2 = 4 * L / S ^ 2 := by
    have hcosh_sq : Real.cosh u ^ 2 = (v + v⁻¹) ^ 2 / 4 := by
      rw [Real.cosh_eq, Real.exp_neg, show Real.exp u = v by rfl, div_pow]; ring
    rw [hexp_as, hcosh_sq, ← hSv_sq]
    have hne1 : v ^ (4 * a) ≠ 0 := (Real.rpow_pos_of_pos hv0 _).ne'
    have hne2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS_pos.ne'
    field_simp
  rw [hfrac, div_lt_iff₀ (sq_pos_of_pos hS_pos)]
  set w1 := (1 + 2 * a) / 2
  set w2 := (1 - 2 * a) / 2
  have hw1_pos : 0 < w1 := by simp only [w1]; linarith
  have hw2_pos : 0 < w2 := by simp only [w2]; linarith
  have hw12 : w1 + w2 = 1 := by simp only [w1, w2]; ring
  have hS_ge : 2 / (1 + 4 * a ^ 2) ≤ S := by
    have hamgm1 : 1 / (w1 ^ w1 * w2 ^ w2) ≤ S := by
      have h := Real.geom_mean_le_arith_mean2_weighted hw1_pos.le hw2_pos.le
        (div_nonneg (Real.rpow_pos_of_pos hv0 (1 - 2 * a)).le hw1_pos.le)
        (div_nonneg (Real.rpow_pos_of_pos hv0 (-(1 + 2 * a))).le hw2_pos.le) hw12
      have hrhs : w1 * (v ^ (1 - 2 * a) / w1) + w2 * (v ^ (-(1 + 2 * a)) / w2) = S := by
        simp only [S]; rw [mul_div_cancel₀ _ hw1_pos.ne', mul_div_cancel₀ _ hw2_pos.ne']
      have hlhs :
          (v ^ (1 - 2 * a) / w1) ^ w1 * (v ^ (-(1 + 2 * a)) / w2) ^ w2 =
            1 / (w1 ^ w1 * w2 ^ w2) := by
        rw [Real.div_rpow (Real.rpow_pos_of_pos hv0 _).le hw1_pos.le,
          Real.div_rpow (Real.rpow_pos_of_pos hv0 _).le hw2_pos.le,
          ← Real.rpow_mul hv0.le, ← Real.rpow_mul hv0.le, div_mul_div_comm, ← Real.rpow_add hv0,
          show (1 - 2 * a) * w1 + -(1 + 2 * a) * w2 = 0 by simp only [w1, w2]; ring,
          Real.rpow_zero]
      linarith only [h, hrhs, hlhs]
    have hamgm2 : w1 ^ w1 * w2 ^ w2 ≤ (1 + 4 * a ^ 2) / 2 := by
      have h := Real.geom_mean_le_arith_mean2_weighted hw1_pos.le hw2_pos.le
        hw1_pos.le hw2_pos.le hw12
      have hrhs : w1 * w1 + w2 * w2 = (1 + 4 * a ^ 2) / 2 := by simp only [w1, w2]; ring
      linarith only [h, hrhs]
    have h1 := one_div_le_one_div_of_le
      (mul_pos (Real.rpow_pos_of_pos hw1_pos _) (Real.rpow_pos_of_pos hw2_pos _)) hamgm2
    have h2 : 1 / ((1 + 4 * a ^ 2) / 2) = 2 / (1 + 4 * a ^ 2) := by field_simp
    linarith only [hamgm1, h1, h2]
  have hS_sq_ge : 4 - 8 * a ≤ S ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hS_ge 2
    have h2 : 4 - 8 * a ≤ (2 / (1 + 4 * a ^ 2)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hpoly : 4 - (4 - 8 * a) * (1 + 4 * a ^ 2) ^ 2 =
          8 * a * ((1 - 2 * a) ^ 2 + 4 * a ^ 2 * (1 - 2 * a) + 16 * a ^ 4) := by ring
      have hnonneg : 0 ≤ 8 * a * ((1 - 2 * a) ^ 2 + 4 * a ^ 2 * (1 - 2 * a) + 16 * a ^ 4) := by
        have : 0 ≤ 1 - 2 * a := by linarith
        positivity
      linarith only [hpoly, hnonneg]
    linarith only [h1, h2]
  have hvS_sq : 4 ≤ w ^ (p / 2 - 1) * S ^ 2 := by
    rw [hwa, hSv_sq]
    have hsq : (v + v⁻¹) ^ 2 = (v - v⁻¹) ^ 2 + 4 := by field_simp [hv0.ne']; ring
    linarith only [hsq, sq_nonneg (v - v⁻¹)]
  have hL_le : L ≤ Real.cos q * c_const := low_p_c_const_bound hp.le hp11
  have hcc_lt : c_const < 2 * Real.cos q / p ^ 2 := low_p_c_const_lt_two_cos_div_sq hp hp11
  have h8a_lt : 8 * a * c_const < 4 * c_w := by
    rw [show 4 * c_w = 8 * a * (2 * Real.cos q / p ^ 2) by simp only [c_w, a]; ring]
    exact mul_lt_mul_of_pos_left hcc_lt (by linarith)
  have hstep1 : 4 * L < (4 - 8 * a) * (Real.cos q * c_const) + 4 * (Real.cos q * c_w) := by
    have hmul := mul_lt_mul_of_pos_left h8a_lt hcos
    linarith only [hL_le, hmul]
  have hstep2 : (4 - 8 * a) * (Real.cos q * c_const) ≤ Real.cos q * c_const * S ^ 2 :=
    (mul_le_mul_of_nonneg_right hS_sq_ge (mul_pos hcos hcc0).le).trans_eq (mul_comm _ _)
  have hstep3 : 4 * (Real.cos q * c_w) ≤ Real.cos q * (c_w * w ^ (p / 2 - 1)) * S ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvS_sq (mul_pos hcos hcw0).le
    linarith only [hmul]
  have hrhs_eq :
      Real.cos q * (c_const + c_w * w ^ (p / 2 - 1)) * S ^ 2 =
        Real.cos q * c_const * S ^ 2 + Real.cos q * (c_w * w ^ (p / 2 - 1)) * S ^ 2 := by ring
  linarith only [hstep1, hstep2, hstep3, hrhs_eq]

/-! ### Core cosine inequality for `p > 2` on `x ∈ [0, π]` -/

/-- Nonnegative-`y` subcase of the core cosine inequality. -/
private lemma core_cosine_ineq_nonneg_y {p r c x P Q a₀ y : ℝ} (hp : 2 < p) (hr : 0 < r)
    (hx : x ∈ Icc 0 Real.pi)
    (hP_pos : 0 < P) (hQ_pos : 0 < Q)
    (ha₀_nonneg : 0 ≤ a₀)
    (ha₀_bound : Real.cos (Real.pi / p) * ((Q / P - 1) ^ 2 / (2 * (Q / P))) ≤ a₀)
    (hsin_div_Q : 2 * Real.cos (Real.pi / p) < Real.sin (Real.pi / p) ^ 2 / Q)
    (hP_eq_β : P + a₀ = (r + r⁻¹) / 2 - Real.cos (Real.pi / p))
    (ha₀_pos_of_ne : r ≠ R_const p c → 0 < a₀)
    (hy_eq : y = Real.cos (p * x / 2)) (hy0 : 0 ≤ y)
    (hne : r ≠ R_const p c ∨ x ≠ Real.pi / p) :
    0 < ((r + r⁻¹) / 2 - Real.cos x) ^ (p / 2) - P ^ (p / 2) +
      Q ^ (p / 2 - 1) * y * Real.sin (Real.pi / p) := by
  set q := Real.pi / p
  set R := R_const p c
  set β := (r + r⁻¹) / 2
  set w := Q / P
  set c_const := -1 + Real.cos q + 2 * Real.sin q / p
  have hp0 : 0 < p := by linarith
  have hcos : 0 < Real.cos q := cos_pi_div_pos' hp
  have hsin : 0 < Real.sin q := sin_pi_div_pos' hp.le
  have hw_pos : 0 < w := div_pos hQ_pos hP_pos
  have hcc_pos : 0 < c_const := one_sub_cos_lt_two_sin_div hp
  have hβ_sub_cos_nonneg : 0 ≤ β - Real.cos x := by
    have hβ1 : 1 ≤ β := by
      have : β - 1 = (r - 1) ^ 2 / (2 * r) := by simp only [β]; field_simp [hr.ne']; ring
      have : 0 ≤ (r - 1) ^ 2 / (2 * r) := by positivity
      linarith
    linarith [Real.cos_le_one x]
  have hlema : P + a₀ - 2 * y * Real.sin q / p + c_const * y ^ 2 ≤ β - Real.cos x := by
    have h1 := lemma_lemaimpo hp.le hx
    rw [← hy_eq] at h1
    linarith only [h1, hP_eq_β]
  set k := Q ^ (p / 2 - 1) * Real.sin q / P ^ (p / 2)
  have hk_pos : 0 < k := by simp only [k]; positivity
  by_cases hky : 1 < k * y
  · have hterm : P ^ (p / 2) - Q ^ (p / 2 - 1) * y * Real.sin q < 0 := by
      have h1 : P ^ (p / 2) * k = Q ^ (p / 2 - 1) * Real.sin q := by
        simp only [k]; field_simp [(Real.rpow_pos_of_pos hP_pos _).ne']
      have h2 := lt_mul_of_one_lt_right (Real.rpow_pos_of_pos hP_pos (p / 2)) hky
      have h3 : P ^ (p / 2) * (k * y) = Q ^ (p / 2 - 1) * y * Real.sin q := by
        linear_combination y * h1
      linarith only [h2, h3]
    linarith only [hterm, Real.rpow_nonneg hβ_sub_cos_nonneg (p / 2)]
  · have hky_le : k * y ≤ 1 := not_lt.mp hky
    have h1m_nonneg : 0 ≤ 1 - k * y := sub_nonneg.mpr hky_le
    rcases eq_or_lt_of_le hy0 with hy_zero | hy_pos
    · rw [← hy_zero, mul_zero, zero_mul, add_zero]
      suffices hlt : P < β - Real.cos x by
        linarith only [Real.rpow_lt_rpow hP_pos.le hlt (show 0 < p / 2 by linarith)]
      rcases eq_or_ne r R with rfl | hrR
      · have hxq : x ≠ q := hne.resolve_left (not_not.mpr rfl)
        have hq_lt_x : q < x := by
          by_contra hle
          have hx_lt_q : x < q := lt_of_le_of_ne (not_lt.mp hle) hxq
          have harg_lt : p * x / 2 < Real.pi / 2 := by
            have : p * x < p * q := mul_lt_mul_of_pos_left hx_lt_q hp0
            have hpq : p * q = Real.pi := by simp only [q]; field_simp [hp0.ne']
            linarith only [this, hpq]
          have hcos_pos : 0 < Real.cos (p * x / 2) :=
            Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1, Real.pi_pos], harg_lt⟩
          exact absurd (hy_zero.trans hy_eq).symm hcos_pos.ne'
        have hq_mem : q ∈ Icc (0 : ℝ) Real.pi :=
          ⟨div_nonneg Real.pi_pos.le hp0.le, div_le_self Real.pi_pos.le (by linarith)⟩
        have hcos_lt : Real.cos x < Real.cos q := Real.strictAntiOn_cos hq_mem hx hq_lt_x
        linarith only [hP_eq_β, ha₀_nonneg, hcos_lt]
      · have ha₀_pos : 0 < a₀ := ha₀_pos_of_ne hrR
        rw [← hy_zero] at hlema
        have hzero_simp :
            P + a₀ - 2 * 0 * Real.sin q / p + c_const * 0 ^ 2 = P + a₀ := by ring
        linarith only [hlema, hzero_simp, ha₀_pos]
    · suffices hbase : P * (1 - k * y) ^ (2 / p) < β - Real.cos x by
        have h1 := Real.rpow_lt_rpow
          (mul_nonneg hP_pos.le (Real.rpow_nonneg h1m_nonneg _)) hbase (show 0 < p / 2 by linarith)
        rw [Real.mul_rpow hP_pos.le (Real.rpow_nonneg h1m_nonneg _),
          ← Real.rpow_mul h1m_nonneg, show 2 / p * (p / 2) = 1 by field_simp [hp0.ne'],
          Real.rpow_one] at h1
        have hPk : P ^ (p / 2) * (1 - k * y) =
            P ^ (p / 2) - Q ^ (p / 2 - 1) * y * Real.sin q := by
          simp only [k]; field_simp [(Real.rpow_pos_of_pos hP_pos _).ne']
        linarith only [h1, hPk]
      have hPk_eq : P * k = w ^ (p / 2 - 1) * Real.sin q := by
        simp only [k, w]; rw [Real.div_rpow hQ_pos.le hP_pos.le]
        have hPmul : P ^ (p / 2) = P * P ^ (p / 2 - 1) := by
          rw [mul_comm, ← Real.rpow_add_one hP_pos.ne']; congr 1; ring
        rw [hPmul]; field_simp [hP_pos.ne', (Real.rpow_pos_of_pos hP_pos _).ne']
      have hPk2_gt : 2 * Real.cos q * w ^ (p - 1) < P * k ^ 2 := by
        have hrew : P * k ^ 2 = w ^ (p - 1) * (Real.sin q ^ 2 / Q) := by
          rw [show P * k ^ 2 = (P * k) ^ 2 / P by field_simp [hP_pos.ne'], hPk_eq, mul_pow,
            ← Real.rpow_natCast (w ^ (p / 2 - 1)) 2, ← Real.rpow_mul hw_pos.le]
          have h2 : w ^ (p - 1) = w ^ (p - 2) * w := by
            rw [← Real.rpow_add_one hw_pos.ne']; congr 1; ring
          rw [show (p / 2 - 1) * (2 : ℕ) = p - 2 by push_cast; ring, h2]
          simp only [w]; field_simp [hP_pos.ne', hQ_pos.ne']
        rw [hrew]
        have := mul_lt_mul_of_pos_left hsin_div_Q (Real.rpow_pos_of_pos hw_pos (p - 1))
        linarith only [this]
      have hquad_step :
          P * (1 - k * y) ^ (2 / p) ≤
            P - 2 * w ^ (p / 2 - 1) * Real.sin q * y / p -
              (p - 2) * (P * k ^ 2) * y ^ 2 / p ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left
          (claim_rpow_le_quad hp.le ⟨mul_nonneg hk_pos.le hy0, hky_le⟩) hP_pos.le
        have hrhs :
            P * (1 - 2 * (k * y) / p - (p - 2) * (k * y) ^ 2 / p ^ 2) =
              P - 2 * (P * k) * y / p - (p - 2) * (P * k ^ 2) * y ^ 2 / p ^ 2 := by ring
        rw [hrhs, hPk_eq] at hmul
        have hrew :
            P - 2 * (w ^ (p / 2 - 1) * Real.sin q) * y / p -
                (p - 2) * (P * k ^ 2) * y ^ 2 / p ^ 2 =
              P - 2 * w ^ (p / 2 - 1) * Real.sin q * y / p -
                (p - 2) * (P * k ^ 2) * y ^ 2 / p ^ 2 := by ring
        linarith only [hmul, hrew]
      suffices hqpos :
          0 < a₀ + 2 * Real.sin q / p * (w ^ (p / 2 - 1) - 1) * y +
            (c_const + (p - 2) * (P * k ^ 2) / p ^ 2) * y ^ 2 by
        have hdiff :
            (P + a₀ - 2 * y * Real.sin q / p + c_const * y ^ 2) -
                (P - 2 * w ^ (p / 2 - 1) * Real.sin q * y / p -
                  (p - 2) * (P * k ^ 2) * y ^ 2 / p ^ 2) =
              a₀ + 2 * Real.sin q / p * (w ^ (p / 2 - 1) - 1) * y +
                (c_const + (p - 2) * (P * k ^ 2) / p ^ 2) * y ^ 2 := by ring
        linarith only [hlema, hquad_step, hqpos, hdiff]
      by_cases hw1 : w = 1
      · rw [hw1, Real.one_rpow, sub_self, mul_zero, zero_mul, add_zero]
        have hterm2 : 0 < (c_const + (p - 2) * (P * k ^ 2) / p ^ 2) * y ^ 2 := by
          have : 0 < p - 2 := sub_pos.mpr hp
          have : 0 < P * k ^ 2 := by positivity
          positivity
        linarith only [ha₀_nonneg, hterm2]
      · have hdisc := master_discriminant_lt hp hw_pos hw1
        have hC_pos : 0 < c_const + 2 * (p - 2) * Real.cos q / p ^ 2 * w ^ (p - 1) := by
          have : 0 < p - 2 := sub_pos.mpr hp; positivity
        have hdisc4 :
            (2 * Real.sin q / p * (w ^ (p / 2 - 1) - 1)) ^ 2 <
              4 * (Real.cos q * ((w - 1) ^ 2 / (2 * w))) *
                (c_const + 2 * (p - 2) * Real.cos q / p ^ 2 * w ^ (p - 1)) := by
          have hlhs : (2 * Real.sin q / p * (w ^ (p / 2 - 1) - 1)) ^ 2 =
              4 * (Real.sin q ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2) := by ring
          linarith only [hdisc, hlhs]
        have hqp := quad_pos_of_disc_lt hC_pos hdisc4 y
        have hC_le : c_const + 2 * (p - 2) * Real.cos q / p ^ 2 * w ^ (p - 1) ≤
            c_const + (p - 2) * (P * k ^ 2) / p ^ 2 := by
          have h1 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPk2_gt.le (show 0 ≤ p - 2 by linarith)) (sq_nonneg p)
          have h2 : 2 * (p - 2) * Real.cos q / p ^ 2 * w ^ (p - 1) =
              (p - 2) * (2 * Real.cos q * w ^ (p - 1)) / p ^ 2 := by ring
          linarith only [h1, h2]
        nlinarith only [hqp, ha₀_bound, hC_le, sq_nonneg y]

/-- Negative-`y` subcase of the core cosine inequality (always strict). -/
private lemma core_cosine_ineq_neg_y {p r x P Q a₀ y : ℝ} (hp : 2 < p)
    (hx : x ∈ Icc 0 Real.pi)
    (hP_pos : 0 < P) (hQ_pos : 0 < Q)
    (ha₀_nonneg : 0 ≤ a₀)
    (ha₀_bound : Real.cos (Real.pi / p) * ((Q / P - 1) ^ 2 / (2 * (Q / P))) ≤ a₀)
    (hQ_lt_sin : Q < Real.sin (Real.pi / p) ^ 2 / (2 * Real.cos (Real.pi / p)))
    (hP_eq_β : P + a₀ = (r + r⁻¹) / 2 - Real.cos (Real.pi / p))
    (hy_eq : y = Real.cos (p * x / 2)) (hy_neg : y < 0) :
    0 < ((r + r⁻¹) / 2 - Real.cos x) ^ (p / 2) - P ^ (p / 2) +
      Q ^ (p / 2 - 1) * y * Real.sin (Real.pi / p) := by
  set q := Real.pi / p
  set β := (r + r⁻¹) / 2
  set w := Q / P
  set c_const := -1 + Real.cos q + 2 * Real.sin q / p
  set z := -y
  have hp0 : 0 < p := by linarith
  have hz0 : 0 < z := by simp only [z]; linarith
  have hcos : 0 < Real.cos q := cos_pi_div_pos' hp
  have hsin : 0 < Real.sin q := sin_pi_div_pos' hp.le
  have hcc_pos : 0 < c_const := one_sub_cos_lt_two_sin_div hp
  have hsin_div_Q : 2 * Real.cos q < Real.sin q ^ 2 / Q := by
    rw [lt_div_iff₀ hQ_pos]
    linarith only [(lt_div_iff₀ (by positivity)).mp hQ_lt_sin]
  let u : ℝ → ℝ := fun t ↦ P + a₀ + 2 * t * Real.sin q / p + c_const * t ^ 2
  have huz_le : u z ≤ β - Real.cos x := by
    have h1 := lemma_lemaimpo hp.le hx
    rw [← hy_eq] at h1
    have hrew : u z = P + a₀ - 2 * y * Real.sin q / p + c_const * y ^ 2 := by
      simp only [u, z]; ring
    linarith only [h1, hP_eq_β, hrew]
  have hu_pos : ∀ t : ℝ, 0 ≤ t → 0 < u t := fun t ht ↦ by
    simp only [u]
    have : 0 ≤ 2 * t * Real.sin q / p := by positivity
    have : 0 ≤ c_const * t ^ 2 := by positivity
    linarith only [hP_pos, ha₀_nonneg, ‹0 ≤ 2 * t * Real.sin q / p›, ‹0 ≤ c_const * t ^ 2›]
  suffices hFu : P ^ (p / 2) + Q ^ (p / 2 - 1) * z * Real.sin q < u z ^ (p / 2) by
    have hpow := Real.rpow_le_rpow (hu_pos z hz0.le).le huz_le (show 0 ≤ p / 2 by linarith)
    have hzy : Q ^ (p / 2 - 1) * z * Real.sin q = -(Q ^ (p / 2 - 1) * y * Real.sin q) := by
      simp only [z]; ring
    linarith only [hFu, hpow, hzy]
  by_cases hQP : Q ≤ P
  · have htan := rpow_ge_tangent hp.le hP_pos (hu_pos z hz0.le).le
    have hdiff : u z - P = a₀ + 2 * z * Real.sin q / p + c_const * z ^ 2 := by simp only [u]; ring
    have hQpow := Real.rpow_le_rpow hQ_pos.le hQP (show 0 ≤ p / 2 - 1 by linarith)
    have hmul_eq : p / 2 * P ^ (p / 2 - 1) * (2 * z * Real.sin q / p) =
        P ^ (p / 2 - 1) * z * Real.sin q := by field_simp [hp0.ne']
    have hpos_rem : 0 < p / 2 * P ^ (p / 2 - 1) * (a₀ + c_const * z ^ 2) := by
      have : 0 < a₀ + c_const * z ^ 2 := by positivity
      positivity
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQpow hz0.le) hsin.le
    rw [hdiff] at htan
    linarith only [htan, hmul_eq, hpos_rem, h1]
  · have hPQ : P < Q := lt_of_not_ge hQP
    have hw_gt1 : 1 < w := (one_lt_div hP_pos).mpr hPQ
    by_cases hp11 : 11 / 4 ≤ p
    · have htan := rpow_ge_tangent hp.le hQ_pos (hu_pos z hz0.le).le
      have hrt := rpow_tangent_bound hp.le ⟨div_pos hP_pos hQ_pos, (div_le_one hQ_pos).mpr hPQ.le⟩
      have hrt_scaled :
          P ^ (p / 2) - Q ^ (p / 2) - p / 2 * Q ^ (p / 2 - 1) * (P - Q) ≤
            p * (p - 2) / 8 * Q ^ (p / 2 - 1) * ((Q - P) ^ 2 / P) := by
        have hmul := mul_le_mul_of_nonneg_left hrt (Real.rpow_pos_of_pos hQ_pos (p / 2)).le
        have hQ1 : Q ^ (p / 2) = Q ^ (p / 2 - 1) * Q := by
          rw [← Real.rpow_add_one hQ_pos.ne']; congr 1; ring
        have hlhs : Q ^ (p / 2) * ((P / Q) ^ (p / 2) - 1 - p / 2 * (P / Q - 1)) =
            P ^ (p / 2) - Q ^ (p / 2) - p / 2 * Q ^ (p / 2 - 1) * (P - Q) := by
          rw [Real.div_rpow hP_pos.le hQ_pos.le]
          have h1 : Q ^ (p / 2) * (P ^ (p / 2) / Q ^ (p / 2)) = P ^ (p / 2) :=
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hQ_pos _).ne'
          have h2 : Q ^ (p / 2) * (P / Q - 1) = Q ^ (p / 2 - 1) * (P - Q) := by
            rw [hQ1]; field_simp [hQ_pos.ne']
          linear_combination h1 - p / 2 * h2
        have hrhs : Q ^ (p / 2) * (p * (p - 2) / 8 * ((1 - P / Q) ^ 2 / (P / Q))) =
            p * (p - 2) / 8 * Q ^ (p / 2 - 1) * ((Q - P) ^ 2 / P) := by
          rw [hQ1]; field_simp [hP_pos.ne', hQ_pos.ne']
        linarith only [hmul, hlhs, hrhs]
      have hcos_div_Q : (p - 2) / 4 ≤ Real.cos q / (2 * Q) := by
        have htan_sq := tan_sq_bound hp11
        rw [Real.tan_eq_sin_div_cos, div_pow, ← mul_div_assoc] at htan_sq
        have h1 := (div_le_iff₀ (sq_pos_of_pos hcos)).mp htan_sq
        have h2 := (lt_div_iff₀ (by positivity)).mp hQ_lt_sin
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith only [h1, h2, hp, hcos, hQ_pos]
      have ha₀_ge : (p - 2) / 4 * ((Q - P) ^ 2 / P) ≤ a₀ := by
        have hrew : Real.cos q * ((w - 1) ^ 2 / (2 * w)) =
            Real.cos q / (2 * Q) * ((Q - P) ^ 2 / P) := by
          simp only [w]; field_simp [hP_pos.ne', hQ_pos.ne']
        have h2 := mul_le_mul_of_nonneg_right hcos_div_Q (show 0 ≤ (Q - P) ^ 2 / P by positivity)
        linarith only [ha₀_bound, hrew, h2]
      have hrem : 0 < p / 2 * Q ^ (p / 2 - 1) * (c_const * z ^ 2) := by positivity
      have hlin : p / 2 * Q ^ (p / 2 - 1) * (u z - Q) =
          p / 2 * Q ^ (p / 2 - 1) * (P - Q) + Q ^ (p / 2 - 1) * z * Real.sin q +
            p / 2 * Q ^ (p / 2 - 1) * a₀ + p / 2 * Q ^ (p / 2 - 1) * (c_const * z ^ 2) := by
        simp only [u]; field_simp [hp0.ne']; ring
      have ha₀_scaled := mul_le_mul_of_nonneg_left ha₀_ge
        (mul_nonneg (by positivity : 0 ≤ p / 2) (Real.rpow_pos_of_pos hQ_pos (p / 2 - 1)).le)
      linarith only [htan, hrt_scaled, hrem, hlin, ha₀_scaled]
    · have hp11' : p ≤ 11 / 4 := le_of_not_ge hp11
      let F : ℝ → ℝ := fun t ↦ u t ^ (p / 2) - P ^ (p / 2) - Q ^ (p / 2 - 1) * t * Real.sin q
      let F' : ℝ → ℝ := fun t ↦
        Real.sin q * (u t ^ (p / 2 - 1) - Q ^ (p / 2 - 1)) + p * c_const * t * u t ^ (p / 2 - 1)
      have hF_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt F (F' t) t := fun t ht ↦ by
        have hu_deriv : HasDerivAt u (2 * Real.sin q / p + 2 * c_const * t) t := by
          have h1 : HasDerivAt (fun s ↦ 2 * s * Real.sin q / p) (2 * Real.sin q / p) t := by
            simpa using (((hasDerivAt_id' t).const_mul 2).mul_const (Real.sin q)).div_const p
          have h2 : HasDerivAt (fun s ↦ c_const * s ^ 2) (2 * c_const * t) t := by
            convert (hasDerivAt_pow 2 t).const_mul c_const using 1; ring
          convert ((hasDerivAt_const t (P + a₀)).fun_add h1).fun_add h2 using 1
          simp only [zero_add]
        have hpow : HasDerivAt (fun s ↦ u s ^ (p / 2))
            (p / 2 * u t ^ (p / 2 - 1) * (2 * Real.sin q / p + 2 * c_const * t)) t := by
          convert hu_deriv.rpow_const (p := p / 2) (Or.inl (hu_pos t ht).ne') using 1; ring
        have hlin : HasDerivAt (fun s ↦ Q ^ (p / 2 - 1) * s * Real.sin q)
            (Q ^ (p / 2 - 1) * Real.sin q) t := by
          simpa using ((hasDerivAt_id' t).const_mul (Q ^ (p / 2 - 1))).mul_const (Real.sin q)
        convert (hpow.sub_const (P ^ (p / 2))).fun_sub hlin using 1
        simp only [F']; field_simp [hp0.ne']; ring
      have hu_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → u s ≤ u t := fun {s t} hs hst ↦ by
        simp only [u]
        have h1 : 2 * s * Real.sin q / p ≤ 2 * t * Real.sin q / p := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by norm_num)) hsin.le) hp0.le
        have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith only [hs, hst]
        nlinarith only [h1, hcc_pos, hsq]
      have hF_pos_of_le_Q : ∀ t : ℝ, 0 < t → u t ≤ Q → 0 < F t := fun t ht hutQ ↦ by
        have hPut : P ≤ u t := by
          simp only [u]
          have : 0 ≤ 2 * t * Real.sin q / p := by positivity
          have : 0 ≤ c_const * t ^ 2 := by positivity
          linarith only [ha₀_nonneg, ‹0 ≤ 2 * t * Real.sin q / p›, ‹0 ≤ c_const * t ^ 2›]
        have htay := rpow_ge_taylor2 hp.le (by linarith) hP_pos hPut hutQ
        have hsq_ge : (2 * t * Real.sin q / p) ^ 2 ≤ (u t - P) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          simp only [u]; have : 0 ≤ c_const * t ^ 2 := by positivity
          linarith only [ha₀_nonneg, this]
        have hF_ge :
            p / 2 * P ^ (p / 2 - 1) *
                (a₀ + 2 * Real.sin q / p * (1 - w ^ (p / 2 - 1)) * t +
                  (c_const + (p - 2) / p ^ 2 * w ^ (p / 2 - 1) * (Real.sin q ^ 2 / Q)) *
                    t ^ 2) ≤ F t := by
          have h1 := mul_le_mul_of_nonneg_left hsq_ge
            (show 0 ≤ p * (p - 2) / 8 * Q ^ (p / 2 - 2) by
              have : 0 ≤ p - 2 := by linarith
              positivity)
          have hQ_ident : Q ^ (p / 2 - 1) = P ^ (p / 2 - 1) * w ^ (p / 2 - 1) := by
            simp only [w]; rw [Real.div_rpow hQ_pos.le hP_pos.le]
            field_simp [(Real.rpow_pos_of_pos hP_pos _).ne']
          have hQ_ident2 : Q ^ (p / 2 - 2) = P ^ (p / 2 - 1) * w ^ (p / 2 - 1) / Q := by
            rw [← hQ_ident, ← Real.rpow_sub_one hQ_pos.ne']; congr 1; ring
          have hlin_eq :
              p / 2 * P ^ (p / 2 - 1) * (u t - P) - Q ^ (p / 2 - 1) * t * Real.sin q =
                p / 2 * P ^ (p / 2 - 1) *
                  (a₀ + 2 * Real.sin q / p * (1 - w ^ (p / 2 - 1)) * t + c_const * t ^ 2) := by
            rw [hQ_ident]; simp only [u]; field_simp [hp0.ne']; ring
          have hquad_eq :
              p * (p - 2) / 8 * Q ^ (p / 2 - 2) * (2 * t * Real.sin q / p) ^ 2 =
                p / 2 * P ^ (p / 2 - 1) *
                  ((p - 2) / p ^ 2 * w ^ (p / 2 - 1) * (Real.sin q ^ 2 / Q) * t ^ 2) := by
            rw [hQ_ident2]; field_simp [hp0.ne', hQ_pos.ne']; ring
          simp only [F]; linarith only [htay, h1, hlin_eq, hquad_eq]
        have hdisc := low_p_neg_y_discriminant_lt hp hp11' hw_gt1
        have hC_pos : 0 < c_const + 2 * (p - 2) * Real.cos q / p ^ 2 * w ^ (p / 2 - 1) := by
          have : 0 < p - 2 := sub_pos.mpr hp
          have : 0 < w := by linarith
          positivity
        have hdisc4 :
            (2 * Real.sin q / p * (1 - w ^ (p / 2 - 1))) ^ 2 <
              4 * (Real.cos q * ((w - 1) ^ 2 / (2 * w))) *
                (c_const + 2 * (p - 2) * Real.cos q / p ^ 2 * w ^ (p / 2 - 1)) := by
          have hlhs : (2 * Real.sin q / p * (1 - w ^ (p / 2 - 1))) ^ 2 =
              4 * (Real.sin q ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2) := by ring
          linarith only [hdisc, hlhs]
        have hqp := quad_pos_of_disc_lt hC_pos hdisc4 t
        have hC_le :
            c_const + 2 * (p - 2) * Real.cos q / p ^ 2 * w ^ (p / 2 - 1) ≤
              c_const + (p - 2) / p ^ 2 * w ^ (p / 2 - 1) * (Real.sin q ^ 2 / Q) := by
          have h1 : 2 * (p - 2) * Real.cos q / p ^ 2 * w ^ (p / 2 - 1) =
              (p - 2) / p ^ 2 * w ^ (p / 2 - 1) * (2 * Real.cos q) := by ring
          have hcoeff : 0 ≤ (p - 2) / p ^ 2 * w ^ (p / 2 - 1) := by
            have : 0 ≤ p - 2 := by linarith
            have : 0 < w := by linarith
            positivity
          linarith only [h1, mul_le_mul_of_nonneg_left hsin_div_Q.le hcoeff]
        have hq_pos :
            0 < a₀ + 2 * Real.sin q / p * (1 - w ^ (p / 2 - 1)) * t +
              (c_const + (p - 2) / p ^ 2 * w ^ (p / 2 - 1) * (Real.sin q ^ 2 / Q)) * t ^ 2 := by
          nlinarith only [hqp, ha₀_bound, hC_le, sq_nonneg t]
        exact lt_of_lt_of_le (mul_pos (by positivity) hq_pos) hF_ge
      suffices hFz : 0 < F z by simp only [F] at hFz; linarith only [hFz]
      by_cases hQu0 : Q ≤ u 0
      · have hF0 : 0 ≤ F 0 := by
          simp only [F, u, mul_zero, zero_mul, zero_div, add_zero, sq, sub_zero]
          linarith only [Real.rpow_le_rpow hP_pos.le (by linarith : P ≤ P + a₀)
            (show 0 ≤ p / 2 by linarith)]
        have hlt := strict_mono_of_deriv_pos hz0 (fun t ht ↦ hF_deriv t ht.1) (fun t ht ↦ by
          simp only [F']
          have hpow := Real.rpow_le_rpow hQ_pos.le (hQu0.trans (hu_mono le_rfl ht.1.le))
            (show 0 ≤ p / 2 - 1 by linarith)
          have hterm2 : 0 < p * c_const * t * u t ^ (p / 2 - 1) := by
            have := hu_pos t ht.1.le; have ht0 := ht.1; positivity
          nlinarith only [hsin, hpow, hterm2])
        linarith only [hF0, hlt]
      · have hu0Q : u 0 < Q := lt_of_not_ge hQu0
        by_cases huzQ : u z ≤ Q
        · exact hF_pos_of_le_Q z hz0 huzQ
        · have hu_cont : ContinuousOn u (Icc 0 z) := by
            have hcu : Continuous (fun t : ℝ ↦ P + a₀ + 2 * t * Real.sin q / p + c_const * t ^ 2) :=
              by fun_prop
            exact hcu.continuousOn
          obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
            intermediate_value_Icc hz0.le hu_cont ⟨hu0Q.le, (lt_of_not_ge huzQ).le⟩
          have ht₁_pos : 0 < t₁ :=
            lt_of_le_of_ne ht₁_mem.1 (fun h ↦ by rw [← h] at ht₁_eq; linarith)
          have ht₁_lt : t₁ < z :=
            lt_of_le_of_ne ht₁_mem.2 (fun h ↦ by rw [h] at ht₁_eq; linarith)
          have hFt₁ := hF_pos_of_le_Q t₁ ht₁_pos ht₁_eq.le
          have hlt := strict_mono_of_deriv_pos ht₁_lt
            (fun t ht ↦ hF_deriv t (ht₁_pos.le.trans ht.1)) (fun t ht ↦ by
            simp only [F']
            have hut : Q ≤ u t := by rw [← ht₁_eq]; exact hu_mono ht₁_pos.le ht.1.le
            have hpow := Real.rpow_le_rpow hQ_pos.le hut (show 0 ≤ p / 2 - 1 by linarith)
            have hterm2 : 0 < p * c_const * t * u t ^ (p / 2 - 1) := by
              have ht0 := ht₁_pos.trans ht.1; have := hu_pos t ht0.le; positivity
            nlinarith only [hsin, hpow, hterm2])
          linarith only [hFt₁, hlt]

/-- Core normalized cosine inequality for `p > 2`, `r > 0`, `c > 0`, `x ∈ [0, π]`. -/
private lemma core_cosine_ineq {p r c x : ℝ} (hp : 2 < p) (hr : 0 < r) (hc : 0 < c)
    (hx : x ∈ Icc 0 Real.pi) :
    let q := Real.pi / p
    let R := R_const p c
    let α := (R + R⁻¹) / 2
    let β := (r + r⁻¹) / 2
    let δ := (r / R + R / r) / 2
    let P := β - δ * Real.cos q
    let Q := α - Real.cos q
    0 ≤ (β - Real.cos x) ^ (p / 2) - P ^ (p / 2) +
          Q ^ (p / 2 - 1) * Real.cos (p * x / 2) * Real.sin q ∧
      ((β - Real.cos x) ^ (p / 2) - P ^ (p / 2) +
          Q ^ (p / 2 - 1) * Real.cos (p * x / 2) * Real.sin q = 0 ↔
        r = R ∧ x = q) := by
  intro q R α β δ P Q
  have hp0 : 0 < p := by linarith
  have hcos : 0 < Real.cos q := cos_pi_div_pos' hp
  have hsin : 0 < Real.sin q := sin_pi_div_pos' hp.le
  have hR_bounds := R_const_bounds hp hc
  have hRpos : 0 < R := R_const_pos hp hc
  have hRcos : 0 < R - Real.cos q := sub_pos.mpr hR_bounds.1
  have h1Rcos : 0 < 1 - R * Real.cos q := by
    have h := mul_lt_mul_of_pos_right hR_bounds.2 hcos
    rw [inv_mul_cancel₀ hcos.ne'] at h; linarith
  have hfactor_pos : 0 < 1 + Real.cos q ^ 2 - 2 * Real.cos q * α := by
    have hrew : 1 + Real.cos q ^ 2 - 2 * Real.cos q * α =
        (R - Real.cos q) * (1 - R * Real.cos q) / R := by
      simp only [α]; field_simp [hRpos.ne']; ring
    rw [hrew]; positivity
  have hP_pos : 0 < P := by
    have hP_eq : P = (c + r ^ 2) / (2 * r) * ((R - Real.cos q) / R) := by
      have hcR := c_eq_of_R_const hp hc
      simp only [P, β, δ]
      rw [show c = R * (1 - R * Real.cos q) / (R - Real.cos q) from hcR]
      field_simp [hr.ne', hRpos.ne', hRcos.ne']; ring
    rw [hP_eq]; positivity
  have hQ_pos : 0 < Q := by
    have hQ_eq : Q = ((R - Real.cos q) ^ 2 + Real.sin q ^ 2) / (2 * R) := by
      have h1 : Real.sin q ^ 2 = 1 - Real.cos q ^ 2 := by linarith [Real.sin_sq_add_cos_sq q]
      simp only [Q, α]; rw [h1]; field_simp [hRpos.ne']; ring
    rw [hQ_eq]; positivity
  have hδ_ge_one : 1 ≤ δ := by
    have hrew : δ - 1 = (r - R) ^ 2 / (2 * r * R) := by
      simp only [δ]; field_simp [hr.ne', hRpos.ne']; ring
    have : 0 ≤ (r - R) ^ 2 / (2 * r * R) := by positivity
    linarith
  have hδ_bound : (Q - P) ^ 2 / (2 * P * Q) ≤ δ - 1 := by
    have hid1 : 2 * P * Q * (δ - 1) - (Q - P) ^ 2 =
        ((r / R - R / r) / 2) ^ 2 * (1 + Real.cos q ^ 2 - 2 * Real.cos q * α) := by
      simp only [P, Q, α, β, δ]; field_simp [hr.ne', hRpos.ne']; ring
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ ((r / R - R / r) / 2) ^ 2 * (1 + Real.cos q ^ 2 - 2 * Real.cos q * α) := by
      positivity
    linarith only [hid1, this]
  have hQ_lt_sin : Q < Real.sin q ^ 2 / (2 * Real.cos q) := by
    have hdiff : Real.sin q ^ 2 / (2 * Real.cos q) - Q =
        (1 + Real.cos q ^ 2 - 2 * Real.cos q * α) / (2 * Real.cos q) := by
      have hsin2 : Real.sin q ^ 2 = 1 - Real.cos q ^ 2 := by linarith [Real.sin_sq_add_cos_sq q]
      simp only [Q]; rw [hsin2]; field_simp [hcos.ne']; ring
    have hpos : 0 < (1 + Real.cos q ^ 2 - 2 * Real.cos q * α) / (2 * Real.cos q) := by positivity
    linarith only [hdiff, hpos]
  have hsin_div_Q : 2 * Real.cos q < Real.sin q ^ 2 / Q := by
    rw [lt_div_iff₀ hQ_pos]; linarith only [(lt_div_iff₀ (by positivity)).mp hQ_lt_sin]
  set a₀ := (δ - 1) * Real.cos q
  have ha₀_nonneg : 0 ≤ a₀ := mul_nonneg (by linarith) hcos.le
  have ha₀_bound : Real.cos q * ((Q / P - 1) ^ 2 / (2 * (Q / P))) ≤ a₀ := by
    have hrew : (Q / P - 1) ^ 2 / (2 * (Q / P)) = (Q - P) ^ 2 / (2 * P * Q) := by
      field_simp [hP_pos.ne', hQ_pos.ne']
    rw [hrew]; simp only [a₀]
    exact (mul_le_mul_of_nonneg_left hδ_bound hcos.le).trans_eq (mul_comm _ _)
  have hP_eq_β : P + a₀ = β - Real.cos q := by simp only [P, a₀]; ring
  have ha₀_pos_of_ne : r ≠ R → 0 < a₀ := fun hrR ↦ by
    have hrew : δ - 1 = (r - R) ^ 2 / (2 * r * R) := by
      simp only [δ]; field_simp [hr.ne', hRpos.ne']; ring
    have hpos : 0 < (r - R) ^ 2 / (2 * r * R) := by
      have : 0 < (r - R) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hrR); positivity
    simp only [a₀]; rw [hrew]; exact mul_pos hpos hcos
  have hstrict_of_ne : r ≠ R ∨ x ≠ q →
      0 < (β - Real.cos x) ^ (p / 2) - P ^ (p / 2) +
        Q ^ (p / 2 - 1) * Real.cos (p * x / 2) * Real.sin q := fun hne ↦ by
    rcases le_or_gt 0 (Real.cos (p * x / 2)) with hy0 | hy_neg
    · exact core_cosine_ineq_nonneg_y hp hr hx hP_pos hQ_pos ha₀_nonneg ha₀_bound hsin_div_Q
        hP_eq_β ha₀_pos_of_ne rfl hy0 hne
    · exact core_cosine_ineq_neg_y hp hx hP_pos hQ_pos ha₀_nonneg ha₀_bound hQ_lt_sin
        hP_eq_β rfl hy_neg
  have heq_at : r = R ∧ x = q →
      (β - Real.cos x) ^ (p / 2) - P ^ (p / 2) +
        Q ^ (p / 2 - 1) * Real.cos (p * x / 2) * Real.sin q = 0 := by
    rintro ⟨rfl, rfl⟩
    have hy0 : Real.cos (p * q / 2) = 0 := by
      rw [show p * q / 2 = Real.pi / 2 by simp only [q]; field_simp [hp0.ne'], Real.cos_pi_div_two]
    have hP_eq : P = β - Real.cos q := by simp only [P, δ]; field_simp [hRpos.ne']; ring
    rw [hy0, hP_eq]; ring
  constructor
  · by_cases h : r = R ∧ x = q
    · exact (heq_at h).ge
    · exact (hstrict_of_ne (by tauto)).le
  · constructor
    · intro hzero; by_contra h; linarith only [hzero, hstrict_of_ne (by tauto)]
    · exact heq_at

/-! ### Theorem 1.4 (`KVGJ.tex:372-386`) and its equality characterization -/

private lemma theorem_theo123_two {r t c : ℝ} (hr : 0 < r) :
    0 ≤ A_const 2 c * ((1 + r ^ 2 + 2 * r * Real.cos t) / (2 * r)) ^ ((2 : ℝ) / 2) -
      B_const 2 c * h_fn 2 t - ((c + r ^ 2) / (2 * r)) ^ ((2 : ℝ) / 2) := by
  have hh : h_fn 2 t = Real.cos t := by
    have hbase : ∀ u : ℝ, h_base 2 u = Real.cos u := fun u ↦ by
      rw [h_base_of_le_four (by norm_num),
        show (2 : ℝ) / 2 * (Real.pi - u) = Real.pi - u by ring, Real.cos_pi_sub, neg_neg]
    rw [h_fn_def]
    split_ifs
    · rw [hbase, Real.cos_abs]
    · rw [hbase, Real.cos_two_pi_sub, Real.cos_abs]
  rw [A_const_two, B_const_two, hh, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  have hrew :
      max 1 c * ((1 + r ^ 2 + 2 * r * Real.cos t) / (2 * r)) - max 1 c * Real.cos t -
          (c + r ^ 2) / (2 * r) =
        ((max 1 c - c) + (max 1 c - 1) * r ^ 2) / (2 * r) := by
    field_simp [hr.ne']; ring
  rw [hrew]
  have h1 : 0 ≤ max 1 c - c := sub_nonneg.mpr (le_max_right 1 c)
  have h2 : 0 ≤ max 1 c - 1 := sub_nonneg.mpr (le_max_left 1 c)
  positivity

private lemma theorem_theo123_Icc_zero_pi_gt_two {p r t c : ℝ} (hp : 2 < p) (hr : 0 < r)
    (ht : t ∈ Icc 0 Real.pi) (hc : 0 < c) :
    0 ≤ A_const p c * ((1 + r ^ 2 + 2 * r * Real.cos t) / (2 * r)) ^ (p / 2) -
        B_const p c * h_fn p t - ((c + r ^ 2) / (2 * r)) ^ (p / 2) ∧
      (A_const p c * ((1 + r ^ 2 + 2 * r * Real.cos t) / (2 * r)) ^ (p / 2) -
          B_const p c * h_fn p t - ((c + r ^ 2) / (2 * r)) ^ (p / 2) = 0 ↔
        r = R_const p c ∧ t = Real.pi - Real.pi / p) := by
  have hp0 : 0 < p := by linarith
  have hApos : 0 < A_const p c := A_const_pos hp.le hc
  set q := Real.pi / p
  set R := R_const p c
  have hcos : 0 < Real.cos q := cos_pi_div_pos' hp
  have hsin : 0 < Real.sin q := sin_pi_div_pos' hp.le
  have hR_bounds := R_const_bounds hp hc
  have hRpos : 0 < R := R_const_pos hp hc
  have hRcos : 0 < R - Real.cos q := sub_pos.mpr hR_bounds.1
  have hnorm_case :
      ∀ u ∈ Icc (0 : ℝ) Real.pi, h_fn p u = -Real.cos (p / 2 * (Real.pi - u)) →
        0 ≤ A_const p c * ((1 + r ^ 2 + 2 * r * Real.cos u) / (2 * r)) ^ (p / 2) -
            B_const p c * h_fn p u - ((c + r ^ 2) / (2 * r)) ^ (p / 2) ∧
          (A_const p c * ((1 + r ^ 2 + 2 * r * Real.cos u) / (2 * r)) ^ (p / 2) -
              B_const p c * h_fn p u - ((c + r ^ 2) / (2 * r)) ^ (p / 2) = 0 ↔
            r = R ∧ u = Real.pi - q) := fun u hu hhu ↦ by
    set x := Real.pi - u
    have hx : x ∈ Icc 0 Real.pi := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    set α := (R + R⁻¹) / 2
    set β := (r + r⁻¹) / 2
    set δ := (r / R + R / r) / 2
    set P := β - δ * Real.cos q
    set Q := α - Real.cos q
    have hcore := core_cosine_ineq hp hr hc hx
    have hterm1 : (1 + r ^ 2 + 2 * r * Real.cos u) / (2 * r) = β - Real.cos x := by
      have hcu : Real.cos u = -Real.cos x := by
        rw [show u = Real.pi - x by simp only [x]; ring, Real.cos_pi_sub]
      rw [hcu]; simp only [β]; field_simp [hr.ne']; ring
    have hP_eq : P = (c + r ^ 2) / (2 * r) * ((R - Real.cos q) / R) := by
      have hcR := c_eq_of_R_const hp hc
      simp only [P, β, δ]
      rw [show c = R * (1 - R * Real.cos q) / (R - Real.cos q) from hcR]
      field_simp [hr.ne', hRpos.ne', hRcos.ne']; ring
    have hterm3 : ((c + r ^ 2) / (2 * r)) ^ (p / 2) = A_const p c * P ^ (p / 2) := by
      rw [A_const_eq_of_R_const hp hc, hP_eq,
        Real.mul_rpow (by positivity) (by positivity)]
      rw [← mul_comm (((R - Real.cos q) / R) ^ (p / 2)), ← mul_assoc,
        ← Real.mul_rpow (by positivity) (by positivity)]
      have h1 : R_const p c / (R_const p c - Real.cos (Real.pi / p)) * ((R - Real.cos q) / R) =
          1 := by
        simp only [R, q]
        rw [div_mul_div_comm, mul_comm (R_const p c - Real.cos (Real.pi / p)),
          div_self (mul_pos hRpos hRcos).ne']
      rw [h1, Real.one_rpow, one_mul]
    have hQ_eq : Q = (1 + R ^ 2 - 2 * R * Real.cos q) / (2 * R) := by
      simp only [Q, α]; field_simp [hRpos.ne']; ring
    have hB_div_A : B_const p c = A_const p c * (Q ^ (p / 2 - 1) * Real.sin q) := by
      rw [A_const_eq_of_R_const hp hc, B_const_eq_of_R_const hp hc, hQ_eq]
      have hquad : 0 < 1 + R ^ 2 - 2 * R * Real.cos q := by
        have : 1 + R ^ 2 - 2 * R * Real.cos q = (R - Real.cos q) ^ 2 + Real.sin q ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq q]
        rw [this]; positivity
      rw [Real.div_rpow hRpos.le hRcos.le, Real.div_rpow hquad.le (by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hRpos.le,
        show (p - 2) / 2 = p / 2 - 1 by ring]
      have h2pow : (2 : ℝ) ^ (1 - p / 2) = ((2 : ℝ) ^ (p / 2 - 1))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
      have hRpow : R = R ^ (p / 2) * (R ^ (p / 2 - 1))⁻¹ := by
        rw [← Real.rpow_neg hRpos.le, ← Real.rpow_add hRpos,
          show p / 2 + -(p / 2 - 1) = (1 : ℝ) by ring, Real.rpow_one]
      have hRcpow : (R - Real.cos q) ^ (-(p / 2)) = ((R - Real.cos q) ^ (p / 2))⁻¹ :=
        Real.rpow_neg hRcos.le _
      simp only [R, q] at h2pow hRpow hRcpow ⊢
      rw [h2pow, hRcpow]
      have hmulR :
          ((2 : ℝ) ^ (p / 2 - 1))⁻¹ * R_const p c =
            ((2 : ℝ) ^ (p / 2 - 1))⁻¹ * (R_const p c ^ (p / 2) *
              (R_const p c ^ (p / 2 - 1))⁻¹) := congrArg _ hRpow
      rw [hmulR]
      ring
    have hexpr :
        A_const p c * ((1 + r ^ 2 + 2 * r * Real.cos u) / (2 * r)) ^ (p / 2) -
            B_const p c * h_fn p u - ((c + r ^ 2) / (2 * r)) ^ (p / 2) =
          A_const p c *
            ((β - Real.cos x) ^ (p / 2) - P ^ (p / 2) +
              Q ^ (p / 2 - 1) * Real.cos (p * x / 2) * Real.sin q) := by
      rw [hterm1, hterm3, hB_div_A, hhu,
        show p / 2 * (Real.pi - u) = p * x / 2 by simp only [x]; ring]
      ring
    rw [hexpr]
    refine ⟨mul_nonneg hApos.le hcore.1, ?_⟩
    rw [mul_eq_zero, or_iff_right hApos.ne', hcore.2]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simp only [x] at h2; linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by simp only [x]; linarith⟩⟩
  by_cases h4 : p ≤ 4
  · exact hnorm_case t ht (by rw [h_fn_of_mem_Icc ht.1 ht.2, h_base_of_le_four h4])
  · have h4lt : 4 < p := lt_of_not_ge h4
    by_cases hge : Real.pi - 2 * Real.pi / p ≤ t
    · exact hnorm_case t ht (by rw [h_fn_of_mem_Icc ht.1 ht.2, h_base_of_gt_four_right h4lt hge])
    · have ht_lt : t < Real.pi - 2 * Real.pi / p := lt_of_not_ge hge
      set t' := Real.pi - 2 / p * Real.arccos (-h_fn p t)
      have hneg_mem : -h_fn p t ∈ Icc (-1 : ℝ) 1 := by
        have h := abs_le.mp (abs_h_fn_le_one p t); exact ⟨by linarith, by linarith⟩
      have harc0 : 0 ≤ Real.arccos (-h_fn p t) := Real.arccos_nonneg _
      have harcpi : Real.arccos (-h_fn p t) ≤ Real.pi := Real.arccos_le_pi _
      have ht'_ge : Real.pi - 2 * Real.pi / p ≤ t' := by
        simp only [t']
        have hmul := mul_le_mul_of_nonneg_left harcpi (show 0 ≤ 2 / p by positivity)
        linarith only [hmul, show 2 * Real.pi / p = 2 / p * Real.pi by ring]
      have ht'_le : t' ≤ Real.pi := by
        have hnonneg : 0 ≤ 2 / p * Real.arccos (-h_fn p t) := by positivity
        simp only [t']; linarith only [hnonneg]
      have ht'_mem : t' ∈ Icc 0 Real.pi := ⟨by linarith [ht.1], ht'_le⟩
      have hh_eq : h_fn p t' = h_fn p t := by
        rw [h_fn_of_mem_Icc ht'_mem.1 ht'_mem.2, h_base_of_gt_four_right h4lt ht'_ge,
          show p / 2 * (Real.pi - t') = Real.arccos (-h_fn p t) by
            simp only [t']; field_simp [hp0.ne']; ring,
          Real.cos_arccos hneg_mem.1 hneg_mem.2, neg_neg]
      have hcore_t' := (hnorm_case t' ht'_mem
        (by rw [h_fn_of_mem_Icc ht'_mem.1 ht'_mem.2, h_base_of_gt_four_right h4lt ht'_ge])).1
      have hcos_lt : Real.cos t' < Real.cos t :=
        Real.strictAntiOn_cos ht ht'_mem (lt_of_lt_of_le ht_lt ht'_ge)
      have harg_nonneg : 0 ≤ (1 + r ^ 2 + 2 * r * Real.cos t') / (2 * r) := by
        apply div_nonneg _ (by positivity)
        nlinarith [Real.neg_one_le_cos t', sq_nonneg (1 - r)]
      have harg_lt :
          (1 + r ^ 2 + 2 * r * Real.cos t') / (2 * r) <
            (1 + r ^ 2 + 2 * r * Real.cos t) / (2 * r) :=
        div_lt_div_of_pos_right (by nlinarith only [hr, hcos_lt]) (by positivity)
      have hpow_lt := Real.rpow_lt_rpow harg_nonneg harg_lt (show 0 < p / 2 by linarith)
      have hstrict :
          0 < A_const p c * ((1 + r ^ 2 + 2 * r * Real.cos t) / (2 * r)) ^ (p / 2) -
            B_const p c * h_fn p t - ((c + r ^ 2) / (2 * r)) ^ (p / 2) := by
        rw [← hh_eq]
        linarith only [hcore_t', mul_lt_mul_of_pos_left hpow_lt hApos]
      refine ⟨hstrict.le, ⟨fun h0 ↦ by linarith only [h0, hstrict], fun ⟨_, hteq⟩ ↦ ?_⟩⟩
      have hqpos : 0 < Real.pi / p := div_pos Real.pi_pos hp0
      have h2q : 2 * Real.pi / p = 2 * (Real.pi / p) := by ring
      simp only [q] at hteq
      linarith only [ht_lt, hteq, hqpos, h2q]

/-- Sharp pointwise trigonometric-radial majorant inequality for `p ≥ 2`, `r > 0`,
`t ∈ [-2π, 2π]`, and `c > 0`. -/
theorem theorem_theo123 {p r t c : ℝ} (hp : 2 ≤ p) (hr : 0 < r)
    (ht : t ∈ Set.Icc (-(2 * Real.pi)) (2 * Real.pi)) (hc : 0 < c) :
    0 ≤ A_const p c * ((1 + r ^ 2 + 2 * r * Real.cos t) / (2 * r)) ^ (p / 2) -
      B_const p c * h_fn p t - ((c + r ^ 2) / (2 * r)) ^ (p / 2) := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · exact theorem_theo123_two hr
  · have hcos_abs : Real.cos |t| = Real.cos t := Real.cos_abs t
    have hh_abs : h_fn p |t| = h_fn p t := by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0]
      · rw [abs_of_nonpos ht0, h_fn_neg]
    rw [← hcos_abs, ← hh_abs]
    by_cases hpi : |t| ≤ Real.pi
    · exact (theorem_theo123_Icc_zero_pi_gt_two hgt hr ⟨abs_nonneg t, hpi⟩ hc).1
    · have habs_le : |t| ≤ 2 * Real.pi := abs_le.mpr ht
      have hmem : 2 * Real.pi - |t| ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      rw [← Real.cos_two_pi_sub |t|, ← h_fn_two_pi_sub (abs_nonneg t) habs_le]
      exact (theorem_theo123_Icc_zero_pi_gt_two hgt hr hmem hc).1

/-- Sharp equality characterization on `t ∈ [-π, π]` for `p > 2` in the trigonometric-radial
majorant inequality. -/
theorem theorem_theo123_eq_iff {p r t c : ℝ} (hp : 2 < p) (hr : 0 < r)
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (hc : 0 < c) :
    A_const p c * ((1 + r ^ 2 + 2 * r * Real.cos t) / (2 * r)) ^ (p / 2) -
        B_const p c * h_fn p t - ((c + r ^ 2) / (2 * r)) ^ (p / 2) = 0 ↔
      r = R_const p c ∧ |t| = Real.pi - Real.pi / p := by
  have hcos_abs : Real.cos |t| = Real.cos t := Real.cos_abs t
  have hh_abs : h_fn p |t| = h_fn p t := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
    · rw [abs_of_nonpos ht0, h_fn_neg]
  rw [← hcos_abs, ← hh_abs]
  exact (theorem_theo123_Icc_zero_pi_gt_two hp hr ⟨abs_nonneg t, abs_le.mpr ht⟩ hc).2

/-- Equality attainment at `r = R_const p c` and `t = π - π / p` for `p > 2` in the
trigonometric-radial majorant inequality. -/
theorem theorem_theo123_eq {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    A_const p c *
        ((1 + R_const p c ^ 2 + 2 * R_const p c * Real.cos (Real.pi - Real.pi / p)) /
          (2 * R_const p c)) ^ (p / 2) -
      B_const p c * h_fn p (Real.pi - Real.pi / p) -
      ((c + R_const p c ^ 2) / (2 * R_const p c)) ^ (p / 2) = 0 := by
  have h0 : 0 ≤ Real.pi - Real.pi / p := by
    linarith [div_le_self Real.pi_pos.le (show 1 ≤ p by linarith)]
  have hpi : Real.pi - Real.pi / p ≤ Real.pi := by
    linarith [div_nonneg Real.pi_pos.le (show 0 ≤ p by linarith)]
  exact (theorem_theo123_eq_iff hp (R_const_pos hp hc) ⟨by linarith, hpi⟩ hc).mpr
    ⟨rfl, abs_of_nonneg h0⟩

/-! ### Lemma 1.3 (`KVGJ.tex:328-366`) and its equality characterization -/

private lemma A_const_gt_one_and_c_rpow {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    1 < A_const p c ∧ c ^ (p / 2) < A_const p c := by
  rw [A_const_eq_of_R_const hp hc]
  have hcos : 0 < Real.cos (Real.pi / p) := cos_pi_div_pos' hp
  have hRpos : 0 < R_const p c := R_const_pos hp hc
  have hRcos : 0 < R_const p c - Real.cos (Real.pi / p) := sub_pos.mpr (R_const_bounds hp hc).1
  constructor
  · have h1 : 1 < R_const p c / (R_const p c - Real.cos (Real.pi / p)) := by
      rw [one_lt_div hRcos]; linarith
    simpa using Real.rpow_lt_rpow (by norm_num) h1 (show 0 < p / 2 by linarith)
  · have hc_lt : c < R_const p c / (R_const p c - Real.cos (Real.pi / p)) := by
      conv_lhs => rw [c_eq_of_R_const hp hc]
      apply div_lt_div_of_pos_right _ hRcos
      have hpos : 0 < R_const p c ^ 2 * Real.cos (Real.pi / p) := by positivity
      nlinarith only [hpos]
    exact Real.rpow_lt_rpow hc.le hc_lt (show 0 < p / 2 by linarith)

private lemma A_const_ge_one_and_c_rpow {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) :
    1 ≤ A_const p c ∧ c ^ (p / 2) ≤ A_const p c := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rw [A_const_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    exact ⟨le_max_left 1 c, le_max_right 1 c⟩
  · have h := A_const_gt_one_and_c_rpow hgt hc; exact ⟨h.1.le, h.2.le⟩

private lemma norm_add_star_sq (z w : ℂ) :
    ‖z + star w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * w).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re]
  ring

private lemma lemma_medium_nonzero_scale {p c : ℝ} (hc : 0 < c) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    a_const p c ^ p * ‖z + star w‖ ^ p - b_const p c * G_kernel p z w -
        (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) =
      (2 * ‖z‖ * ‖w‖) ^ (p / 2) *
        (A_const p c *
            ((1 + (‖z‖ / ‖w‖) ^ 2 + 2 * (‖z‖ / ‖w‖) * Real.cos (Complex.arg (z * w))) /
              (2 * (‖z‖ / ‖w‖))) ^ (p / 2) -
          B_const p c * h_fn p (Complex.arg (z * w)) -
          ((c + (‖z‖ / ‖w‖) ^ 2) / (2 * (‖z‖ / ‖w‖))) ^ (p / 2)) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hre : (z * w).re = ‖z‖ * ‖w‖ * Real.cos (Complex.arg (z * w)) := by
    have hcos := Complex.cos_arg (mul_ne_zero hz hw)
    rw [norm_mul] at hcos; rw [hcos]; field_simp [(mul_pos hz0 hw0).ne']
  have h1 :
      (2 * ‖z‖ * ‖w‖) *
          ((1 + (‖z‖ / ‖w‖) ^ 2 + 2 * (‖z‖ / ‖w‖) * Real.cos (Complex.arg (z * w))) /
            (2 * (‖z‖ / ‖w‖))) = ‖z + star w‖ ^ 2 := by
    rw [norm_add_star_sq, hre]; field_simp [hz0.ne', hw0.ne']; ring
  have h2 :
      (2 * ‖z‖ * ‖w‖) * ((c + (‖z‖ / ‖w‖) ^ 2) / (2 * (‖z‖ / ‖w‖))) =
        ‖z‖ ^ 2 + c * ‖w‖ ^ 2 := by
    field_simp [hz0.ne', hw0.ne']; ring
  have hterm1 :
      (2 * ‖z‖ * ‖w‖) ^ (p / 2) *
          ((1 + (‖z‖ / ‖w‖) ^ 2 + 2 * (‖z‖ / ‖w‖) * Real.cos (Complex.arg (z * w))) /
            (2 * (‖z‖ / ‖w‖))) ^ (p / 2) = ‖z + star w‖ ^ p := by
    have hnonneg :
        0 ≤ (1 + (‖z‖ / ‖w‖) ^ 2 + 2 * (‖z‖ / ‖w‖) * Real.cos (Complex.arg (z * w))) /
          (2 * (‖z‖ / ‖w‖)) := by
      have : 0 ≤ ‖z + star w‖ ^ 2 := sq_nonneg _; rw [← h1] at this
      exact nonneg_of_mul_nonneg_right this (by positivity)
    rw [← Real.mul_rpow (by positivity) hnonneg, h1, ← Real.rpow_natCast ‖z + star w‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hterm3 :
      (2 * ‖z‖ * ‖w‖) ^ (p / 2) * ((c + (‖z‖ / ‖w‖) ^ 2) / (2 * (‖z‖ / ‖w‖))) ^ (p / 2) =
        (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), h2]
  have hterm2 :
      (2 * ‖z‖ * ‖w‖) ^ (p / 2) * (B_const p c * h_fn p (Complex.arg (z * w))) =
        b_const p c * G_kernel p z w := by
    rw [G_kernel_def, Psi_def, norm_mul, B_const_def,
      show 2 * ‖z‖ * ‖w‖ = 2 * (‖z‖ * ‖w‖) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have h2cancel : (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (-(p / 2)) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    linear_combination (‖z‖ * ‖w‖) ^ (p / 2) * b_const p c * h_fn p (Complex.arg (z * w)) * h2cancel
  rw [a_const_rpow_eq_A_const hc]
  linear_combination A_const p c * (-hterm1) + hterm2 + hterm3

/-- Pointwise sharp majorant inequality in plurisubharmonic kernel form `G_kernel p z w`
for `p ≥ 2`, `c > 0`, and `z, w : ℂ`. -/
theorem lemma_medium {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) (z w : ℂ) :
    (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) ≤
      a_const p c ^ p * ‖z + star w‖ ^ p - b_const p c * G_kernel p z w := by
  have hp0 : 0 < p := by linarith
  by_cases hz : z = 0
  · subst hz
    rw [G_kernel_zero_left hp0, mul_zero, sub_zero, norm_zero, zero_add, zero_pow two_ne_zero,
      zero_add, norm_star, a_const_rpow_eq_A_const hc, Real.mul_rpow hc.le (sq_nonneg _),
      ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * (p / 2) = p by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (A_const_ge_one_and_c_rpow hp hc).2
      (Real.rpow_nonneg (norm_nonneg _) _)
  · by_cases hw : w = 0
    · subst hw
      rw [G_kernel_zero_right hp0, mul_zero, sub_zero, norm_zero, star_zero, add_zero,
        zero_pow two_ne_zero, mul_zero, add_zero, a_const_rpow_eq_A_const hc,
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * (p / 2) = p by push_cast; ring]
      nlinarith [(A_const_ge_one_and_c_rpow hp hc).1, Real.rpow_nonneg (norm_nonneg z) p]
    · have hscale := lemma_medium_nonzero_scale (p := p) hc hz hw
      have harg_mem : Complex.arg (z * w) ∈ Icc (-(2 * Real.pi)) (2 * Real.pi) := by
        have h := Complex.arg_mem_Ioc (z * w)
        exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
      have htheo := theorem_theo123 hp (div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw))
        harg_mem hc
      have hnonneg : 0 ≤ (2 * ‖z‖ * ‖w‖) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
      linarith only [hscale, mul_nonneg hnonneg htheo]

/-- Pointwise sharp majorant inequality in explicit polar coordinates `s, t ∈ [-π, π]`
for `p ≥ 2` and `c > 0`. -/
theorem lemma_medium_polar {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) (z w : ℂ) {s t : ℝ}
    (hs : s ∈ Set.Icc (-Real.pi) Real.pi) (ht : t ∈ Set.Icc (-Real.pi) Real.pi)
    (hz : z = (‖z‖ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
    (hw : w = (‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :
    (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) ≤
      a_const p c ^ p * ‖z + star w‖ ^ p -
        b_const p c * ‖z * w‖ ^ (p / 2) * h_fn p (s + t) := by
  have hmed := lemma_medium hp hc z w
  have hp0 : 0 < p := by linarith
  by_cases hzw : z * w = 0
  · rw [G_kernel_def, hzw, Psi_zero hp0, mul_zero] at hmed
    rw [hzw, norm_zero, Real.zero_rpow (by positivity), mul_zero, zero_mul]
    exact hmed
  · have hnorm : 0 < ‖z * w‖ := norm_pos_iff.mpr hzw
    have hexp :
        z * w = ((‖z * w‖ : ℝ) : ℂ) *
          (Complex.cos ((s + t : ℝ) : ℂ) + Complex.sin ((s + t : ℝ) : ℂ) * Complex.I) := by
      rw [norm_mul, ← Complex.exp_mul_I]
      calc
        z * w = ((‖z‖ : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) *
            ((‖w‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by rw [← hz, ← hw]
        _ = ((‖z‖ * ‖w‖ : ℝ) : ℂ) *
            (Complex.exp ((s : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I)) := by
              push_cast; ring
        _ = ((‖z‖ * ‖w‖ : ℝ) : ℂ) * Complex.exp (((s + t : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hh_eq : h_fn p (s + t) = h_fn p (Complex.arg (z * w)) := by
      set u := s + t
      have hu_lo : -(2 * Real.pi) ≤ u := by linarith [hs.1, ht.1]
      have hu_hi : u ≤ 2 * Real.pi := by linarith [hs.2, ht.2]
      by_cases hu1 : u ≤ -Real.pi
      · have harg : Complex.arg (z * w) = u + 2 * Real.pi := by
          rw [hexp, show Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I =
              Complex.cos ((u + 2 * Real.pi : ℝ) : ℂ) +
                Complex.sin ((u + 2 * Real.pi : ℝ) : ℂ) * Complex.I by
            push_cast; rw [Complex.cos_add_two_pi, Complex.sin_add_two_pi]]
          exact Complex.arg_mul_cos_add_sin_mul_I hnorm ⟨by linarith [Real.pi_pos], by linarith⟩
        rw [harg, show u + 2 * Real.pi = 2 * Real.pi - (-u) by ring,
          h_fn_two_pi_sub (by linarith [Real.pi_pos]) (by linarith), h_fn_neg]
      · by_cases hu2 : Real.pi < u
        · have harg : Complex.arg (z * w) = u - 2 * Real.pi := by
            rw [hexp, show Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I =
                Complex.cos ((u - 2 * Real.pi : ℝ) : ℂ) +
                  Complex.sin ((u - 2 * Real.pi : ℝ) : ℂ) * Complex.I by
              push_cast; rw [Complex.cos_sub_two_pi, Complex.sin_sub_two_pi]]
            exact Complex.arg_mul_cos_add_sin_mul_I hnorm ⟨by linarith, by linarith [Real.pi_pos]⟩
          rw [harg, ← h_fn_neg p (u - 2 * Real.pi),
            show -(u - 2 * Real.pi) = 2 * Real.pi - u by ring,
            h_fn_two_pi_sub (by linarith [Real.pi_pos]) hu_hi]
        · have harg : Complex.arg (z * w) = u := by
            rw [hexp]
            exact Complex.arg_mul_cos_add_sin_mul_I hnorm ⟨lt_of_not_ge hu1, not_lt.mp hu2⟩
          rw [harg]
    rw [G_kernel_def, Psi_def] at hmed
    rw [hh_eq]; linarith only [hmed]

/-- Sharp equality characterization in the pointwise complex majorant inequality for `p > 2`. -/
theorem lemma_medium_eq_iff {p c : ℝ} (hp : 2 < p) (hc : 0 < c) (z w : ℂ) :
    (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) =
        a_const p c ^ p * ‖z + star w‖ ^ p - b_const p c * G_kernel p z w ↔
      (z = 0 ∧ w = 0) ∨
        (z ≠ 0 ∧ w ≠ 0 ∧ ‖z‖ = R_const p c * ‖w‖ ∧
          |Complex.arg (z * w)| = Real.pi - Real.pi / p) := by
  have hp0 : 0 < p := by linarith
  by_cases hz : z = 0
  · subst hz
    by_cases hw : w = 0
    · subst hw
      simp only [norm_zero, star_zero, add_zero, G_kernel_zero_left hp0, mul_zero, sub_zero,
        zero_pow two_ne_zero, Real.zero_rpow (by linarith : p / 2 ≠ 0),
        Real.zero_rpow hp0.ne', true_and, ne_eq, not_true_eq_false, false_and, or_false]
    · have hlt :
          (‖(0 : ℂ)‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) <
            a_const p c ^ p * ‖(0 : ℂ) + star w‖ ^ p - b_const p c * G_kernel p 0 w := by
        rw [G_kernel_zero_left hp0, mul_zero, sub_zero, norm_zero, zero_add, zero_pow two_ne_zero,
          zero_add, norm_star, a_const_rpow_eq_A_const hc, Real.mul_rpow hc.le (sq_nonneg _),
          ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show (2 : ℕ) * (p / 2) = p by push_cast; ring]
        exact mul_lt_mul_of_pos_right (A_const_gt_one_and_c_rpow hp hc).2
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) p)
      exact ⟨fun heq ↦ by linarith only [heq, hlt],
        fun h ↦ by rcases h with ⟨_, rfl⟩ | ⟨h0, _⟩ <;> exact absurd rfl (by assumption)⟩
  · by_cases hw : w = 0
    · subst hw
      have hlt :
          (‖z‖ ^ 2 + c * ‖(0 : ℂ)‖ ^ 2) ^ (p / 2) <
            a_const p c ^ p * ‖z + star (0 : ℂ)‖ ^ p - b_const p c * G_kernel p z 0 := by
        rw [G_kernel_zero_right hp0, mul_zero, sub_zero, norm_zero, star_zero, add_zero,
          zero_pow two_ne_zero, mul_zero, add_zero, a_const_rpow_eq_A_const hc,
          ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show (2 : ℕ) * (p / 2) = p by push_cast; ring]
        nlinarith [(A_const_gt_one_and_c_rpow hp hc).1,
          Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) p]
      exact ⟨fun heq ↦ by linarith only [heq, hlt],
        fun h ↦ h.elim (fun ⟨h0, _⟩ ↦ absurd h0 hz) (fun ⟨_, h0, _⟩ ↦ absurd rfl h0)⟩
    · have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hscale := lemma_medium_nonzero_scale (p := p) hc hz hw
      have hfac_pos : 0 < (2 * ‖z‖ * ‖w‖) ^ (p / 2) := Real.rpow_pos_of_pos (by positivity) _
      have harg_mem : Complex.arg (z * w) ∈ Icc (-Real.pi) Real.pi := by
        have h := Complex.arg_mem_Ioc (z * w); exact ⟨h.1.le, h.2⟩
      have heq_sub :
          ((‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) =
              a_const p c ^ p * ‖z + star w‖ ^ p - b_const p c * G_kernel p z w) ↔
            a_const p c ^ p * ‖z + star w‖ ^ p - b_const p c * G_kernel p z w -
              (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq_sub, hscale, mul_eq_zero, or_iff_right hfac_pos.ne',
        theorem_theo123_eq_iff hp (div_pos hz0 hw0) harg_mem hc, div_eq_iff hw0.ne']
      exact ⟨fun h ↦ Or.inr ⟨hz, hw, h.1, h.2⟩,
        fun h ↦ h.elim (fun ⟨h0, _⟩ ↦ absurd h0 hz) (fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩)⟩

/-- Equality attainment in the pointwise complex majorant inequality when
`‖z‖ = R_const p c * ‖w‖` and `|arg (z * w)| = π - π / p` for `p > 2`. -/
theorem lemma_medium_eq {p c : ℝ} (hp : 2 < p) (hc : 0 < c) {z w : ℂ}
    (hr : ‖z‖ = R_const p c * ‖w‖)
    (harg : |Complex.arg (z * w)| = Real.pi - Real.pi / p) :
    (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2) =
      a_const p c ^ p * ‖z + star w‖ ^ p - b_const p c * G_kernel p z w := by
  rw [lemma_medium_eq_iff hp hc z w]
  by_cases hw : w = 0
  · left
    have hz : z = 0 := by rw [hw, norm_zero, mul_zero] at hr; exact norm_eq_zero.mp hr
    exact ⟨hz, hw⟩
  · right
    have hz : z ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hr
      nlinarith [R_const_pos hp hc, norm_pos_iff.mpr hw]
    exact ⟨hz, hw, hr, harg⟩

end

end Papers.arxiv_2511_01084
