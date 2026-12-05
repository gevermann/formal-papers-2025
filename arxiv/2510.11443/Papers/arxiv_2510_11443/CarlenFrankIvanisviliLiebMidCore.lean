module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLieb

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mid-Interval Core Taylor Estimates for the Carlen–Frank–Ivanisvili–Lieb Inequality

This module establishes the centered Taylor reduction (`cfil_mid_delta_reduce`), grid exponential
and fractional-power bounds (`exp_24_bounds`, `rpow_two_sub_bounds`), and the quadratic constant
term lower bound (`cfil_mid_d0_quad`) on $r \in (1, 2)$ and $t \in [1/2, 3/2]$.

## Main declarations

* `Papers.arxiv_2510_11443.exp_24_bounds`, `rpow_two_sub_bounds`: grid point exponential and
  $2^{1 - m/24}$ certification helpers.
* `Papers.arxiv_2510_11443.cfil_mid_delta_reduce`, `cfil_mid_delta_ring`: centered
  $\delta$-expansion lower bound for `cfilHtilde (r0 + δ) t`.
* `Papers.arxiv_2510_11443.cfil_mid_d0_quad`: quadratic lower bound on the constant term in
  $\delta$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

private lemma nonneg_of_hasDerivAt_Ici_mid (f f' : ℝ → ℝ) (hf0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hd s hs.le).deriv]
        exact hpos s hs
  exact hf0.trans (hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx)

private lemma rpow_one_add_le_binom2 {r x : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hx : 0 ≤ x) :
    (1 + x) ^ r ≤ 1 + r * x + r * (r - 1) / 2 * x ^ 2 := by
  have hr0 : 0 ≤ r := by linarith only [hr1]
  have hr1' : 0 ≤ r - 1 := sub_nonneg.mpr hr1
  suffices h : 0 ≤ 1 + r * x + r * (r - 1) / 2 * x ^ 2 - (1 + x) ^ r by linarith only [h]
  refine nonneg_of_hasDerivAt_Ici_mid
    (fun s ↦ 1 + r * s + r * (r - 1) / 2 * s ^ 2 - (1 + s) ^ r)
    (fun s ↦ r + r * (r - 1) * s - r * (1 + s) ^ (r - 1))
    (by simp) (fun s hs ↦ ?_) (fun s hs ↦ ?_) hx
  · have hs0 : (1 + s) ≠ 0 := by linarith only [hs.out]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + r * s + r * (r - 1) / 2 * s ^ 2)
        (r + r * (r - 1) * s) s := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 + r * s) r s := by
        simpa using ((hasDerivAt_id' s).const_mul r).const_add 1
      have hb : HasDerivAt (fun s : ℝ ↦ r * (r - 1) / 2 * s ^ 2) (r * (r - 1) * s) s := by
        convert ((hasDerivAt_id' s).pow 2).const_mul (r * (r - 1) / 2) using 1; ring
      exact ha.add hb
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ r) (r * (1 + s) ^ (r - 1)) s := by
      convert ((hasDerivAt_id' s).const_add 1).rpow_const (Or.inl hs0) using 1; ring
    exact h1.sub h2
  · refine nonneg_of_hasDerivAt_Ici_mid
      (fun u ↦ r + r * (r - 1) * u - r * (1 + u) ^ (r - 1))
      (fun u ↦ r * (r - 1) * (1 - (1 + u) ^ (r - 2)))
      (by simp) (fun u hu ↦ ?_) (fun u hu ↦ ?_) hs.le
    · have hu0 : (1 + u) ≠ 0 := by linarith only [hu.out]
      have h1 : HasDerivAt (fun u : ℝ ↦ r + r * (r - 1) * u) (r * (r - 1)) u := by
        simpa using ((hasDerivAt_id' u).const_mul (r * (r - 1))).const_add r
      have h2 : HasDerivAt (fun u : ℝ ↦ r * (1 + u) ^ (r - 1))
          (r * ((r - 1) * (1 + u) ^ (r - 2))) u := by
        have hp := (((hasDerivAt_id' u).const_add 1).rpow_const (Or.inl hu0) :
          HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (r - 1)) _ u)
        convert hp.const_mul r using 1
        rw [show r - 1 - 1 = r - 2 by ring]; ring
      convert h1.sub h2 using 1; ring
    · have hu1 : 1 ≤ 1 + u := by linarith only [hu.out]
      have hpow : (1 + u) ^ (r - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith only [hr2])
      exact mul_nonneg (mul_nonneg hr0 hr1') (sub_nonneg.mpr hpow)

private lemma cosh_rpow_le_binom2 {r t : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    2 * (Real.cosh t) ^ r ≤
      2 ^ (1 - r) * Real.exp (r * t) *
        (1 + r * Real.exp (-2 * t) + r * (r - 1) / 2 * (Real.exp (-2 * t)) ^ 2) := by
  have h1 : Real.cosh t = (1 / 2 : ℝ) * Real.exp t * (1 + Real.exp (-2 * t)) := cosh_eq_half_exp t
  have hcr : (Real.cosh t) ^ r =
      (2 : ℝ) ^ (-r) * Real.exp (r * t) * (1 + Real.exp (-2 * t)) ^ r := by
    rw [h1, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (Real.exp_pos t).le,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, ← Real.exp_mul, mul_comm t r]
  have h2r : 2 * (2 : ℝ) ^ (-r) = (2 : ℝ) ^ (1 - r) := by
    rw [show 2 * (2 : ℝ) ^ (-r) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-r) by norm_num,
      ← Real.rpow_add zero_lt_two, show (1 : ℝ) + -r = 1 - r by ring]
  have hbin := rpow_one_add_le_binom2 hr1 hr2 (Real.exp_pos (-2 * t)).le
  calc 2 * (Real.cosh t) ^ r
      = (2 * (2 : ℝ) ^ (-r)) * Real.exp (r * t) * (1 + Real.exp (-2 * t)) ^ r := by
          rw [hcr]; ring
    _ = 2 ^ (1 - r) * Real.exp (r * t) * (1 + Real.exp (-2 * t)) ^ r := by rw [h2r]
    _ ≤ 2 ^ (1 - r) * Real.exp (r * t) *
          (1 + r * Real.exp (-2 * t) + r * (r - 1) / 2 * (Real.exp (-2 * t)) ^ 2) := by
          exact mul_le_mul_of_nonneg_left hbin (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (Real.exp_pos _).le)

lemma exp_quad_abs_le {z : ℝ} (hz : |z| ≤ 1 / 5) :
    1 + z + (11 / 24) * z ^ 2 ≤ Real.exp z ∧ Real.exp z ≤ 1 + z + (13 / 24) * z ^ 2 := by
  have hb := Real.exp_bound (by linarith only [hz] : |z| ≤ 1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
  rw [abs_le] at hb
  have hz3 : |z ^ 3 / 6| ≤ (1 / 30) * z ^ 2 := by
    have h1 : |z| ^ 3 ≤ (1 / 5) * z ^ 2 := by
      calc |z| ^ 3 = |z| * |z| ^ 2 := by ring
        _ ≤ (1 / 5) * |z| ^ 2 := by gcongr
        _ = (1 / 5) * z ^ 2 := by rw [sq_abs]
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith only [h1]
  have hz4 : |z| ^ 4 * (5 / 96) ≤ (5 / 2400) * z ^ 2 := by
    have h1 : |z| ^ 4 ≤ (1 / 25) * z ^ 2 := by
      have hsq : |z| ^ 2 ≤ 1 / 25 := by nlinarith only [hz, abs_nonneg z]
      calc |z| ^ 4 = |z| ^ 2 * |z| ^ 2 := by ring
        _ ≤ (1 / 25) * |z| ^ 2 := by gcongr
        _ = (1 / 25) * z ^ 2 := by rw [sq_abs]
    linarith only [h1]
  have hrem : |z ^ 3 / 6| + |z| ^ 4 * (5 / 96) ≤ (1 / 24) * z ^ 2 := by
    linarith only [hz3, hz4, sq_nonneg z]
  have hab3 := abs_le.mp (le_refl |z ^ 3 / 6|)
  exact ⟨by linarith only [hb.1, hab3.1, hrem], by linarith only [hb.2, hab3.2, hrem]⟩

lemma exp_tau_quad_pos {c τ : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 12) :
    1 + c * τ + (c ^ 2 / 2) * τ ^ 2 ≤ Real.exp (c * τ) ∧
      Real.exp (c * τ) ≤ 1 + c * τ + (54 / 100) * c ^ 2 * τ ^ 2 := by
  have hx0 : 0 ≤ c * τ := mul_nonneg hc0 hτ0
  have hx16 : c * τ ≤ 1 / 6 := by nlinarith only [hc0, hc2, hτ0, hτ1]
  have hs := Real.sum_le_exp_of_nonneg hx0 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs; norm_num at hs
  have hb := Real.exp_bound' hx0 (by linarith only [hx16]) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
  have hx3 : (c * τ) ^ 3 ≤ (1 / 6) * (c * τ) ^ 2 := by
    calc (c * τ) ^ 3 = (c * τ) * (c * τ) ^ 2 := by ring
      _ ≤ (1 / 6) * (c * τ) ^ 2 := by gcongr
  have hx4 : (c * τ) ^ 4 ≤ (1 / 36) * (c * τ) ^ 2 := by
    have h2 : (c * τ) ^ 2 ≤ 1 / 36 := by nlinarith only [hx0, hx16]
    calc (c * τ) ^ 4 = (c * τ) ^ 2 * (c * τ) ^ 2 := by ring
      _ ≤ (1 / 36) * (c * τ) ^ 2 := by gcongr
  refine ⟨by linarith only [hs], by linarith only [hb, hx3, hx4, sq_nonneg (c * τ)]⟩

lemma exp_tau_quad_neg {u τ : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 12) :
    1 - u * τ + (44 / 100) * u ^ 2 * τ ^ 2 ≤ Real.exp (-u * τ) ∧
      Real.exp (-u * τ) ≤ 1 - u * τ + (1 / 2) * u ^ 2 * τ ^ 2 := by
  have hx0 : 0 ≤ u * τ := mul_nonneg hu0 hτ0
  have hx13 : u * τ ≤ 1 / 3 := by nlinarith only [hu0, hu4, hτ0, hτ1]
  have hlo := exp_neg_ge_poly3 hx0
  have hhi := exp_neg_le_poly2 hx0
  rw [show -(u * τ) = -u * τ by ring] at hlo hhi
  have hx3 : (u * τ) ^ 3 ≤ (1 / 3) * (u * τ) ^ 2 := by
    calc (u * τ) ^ 3 = (u * τ) * (u * τ) ^ 2 := by ring
      _ ≤ (1 / 3) * (u * τ) ^ 2 := by gcongr
  exact ⟨by linarith only [hlo, hx3, sq_nonneg (u * τ)], by linarith only [hhi]⟩

lemma exp_tau_lin_bounds {c τ : ℝ} (hc_lo : -4 ≤ c) (hc_hi : c ≤ 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 12) :
    1 + c * τ ≤ Real.exp (c * τ) ∧
      Real.exp (c * τ) ≤ 1 + (c + (9 / 200) * c ^ 2) * τ := by
  refine ⟨by linarith only [Real.add_one_le_exp (c * τ)], ?_⟩
  rcases le_or_gt 0 c with hc0 | hc_neg
  · have hq := (exp_tau_quad_pos hc0 hc_hi hτ0 hτ1).2
    have hτ2 : τ ^ 2 ≤ (1 / 12) * τ := by nlinarith only [hτ0, hτ1]
    nlinarith only [hq, hτ2, sq_nonneg c]
  · have hu0 : 0 ≤ -c := by linarith only [hc_neg]
    have hu4 : -c ≤ 4 := by linarith only [hc_lo]
    have hq := (exp_tau_quad_neg hu0 hu4 hτ0 hτ1).2
    rw [show -(-c) * τ = c * τ by ring] at hq
    have hτ2 : τ ^ 2 ≤ (1 / 12) * τ := by nlinarith only [hτ0, hτ1]
    nlinarith only [hq, hτ2, sq_nonneg c]

lemma exp_24_bounds {a s_lo s_hi si_lo si_hi : ℝ} (_ha0 : 0 ≤ a) (ha32 : a ≤ 3 / 2)
    (hs0 : 0 < s_lo) (hsi0 : 0 ≤ si_lo)
    (hs_p1 : s_lo ≤ 1 + (a / 24) + (a / 24) ^ 2 / 2 + (a / 24) ^ 3 / 6 +
      (a / 24) ^ 4 / 24 + (a / 24) ^ 5 / 120)
    (hs_p2 : 1 + (a / 24) + (a / 24) ^ 2 / 2 + (a / 24) ^ 3 / 6 + (a / 24) ^ 4 / 24 +
      (a / 24) ^ 5 / 120 + (a / 24) ^ 6 / 617 ≤ s_hi)
    (hsi1 : si_lo * s_hi ≤ 1) (hsi2 : 1 ≤ s_lo * si_hi) :
    (s_lo ≤ Real.exp (a / 24) ∧ Real.exp (a / 24) ≤ s_hi) ∧
      (si_lo ≤ Real.exp (-(a / 24)) ∧ Real.exp (-(a / 24)) ≤ si_hi) := by
  have hz0 : 0 ≤ a / 24 := by positivity
  have hz1 : a / 24 ≤ 1 := by linarith only [ha32]
  have hs := Real.sum_le_exp_of_nonneg hz0 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs; norm_num at hs
  have hb := Real.exp_bound' hz0 hz1 (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
  have hz6 : (a / 24) ^ 6 * 7 / 4320 ≤ (a / 24) ^ 6 / 617 := by
    have := pow_nonneg hz0 6; linarith only [this]
  have hs_lo : s_lo ≤ Real.exp (a / 24) := by linarith only [hs_p1, hs]
  have hs_hi : Real.exp (a / 24) ≤ s_hi := by linarith only [hb, hz6, hs_p2]
  have hmul : Real.exp (a / 24) * Real.exp (-(a / 24)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he_pos := Real.exp_pos (a / 24)
  have hsi_lo : si_lo ≤ Real.exp (-(a / 24)) := by
    have h1 : si_lo * Real.exp (a / 24) ≤ Real.exp (-(a / 24)) * Real.exp (a / 24) := by
      rw [mul_comm (Real.exp _), hmul]
      exact (mul_le_mul_of_nonneg_left hs_hi hsi0).trans hsi1
    exact le_of_mul_le_mul_right h1 he_pos
  have hsi_hi : Real.exp (-(a / 24)) ≤ si_hi := by
    have h1 : s_lo * Real.exp (-(a / 24)) ≤ s_lo * si_hi := by
      have hle : s_lo * Real.exp (-(a / 24)) ≤ Real.exp (a / 24) * Real.exp (-(a / 24)) :=
        mul_le_mul_of_nonneg_right hs_lo (Real.exp_pos _).le
      rw [hmul] at hle
      exact hle.trans hsi2
    exact le_of_mul_le_mul_left h1 hs0
  exact ⟨⟨hs_lo, hs_hi⟩, ⟨hsi_lo, hsi_hi⟩⟩

lemma rpow_two_sub_bounds {m : ℕ} {c_lo c_hi : ℝ} (_hm : 24 ≤ m) (_hc0 : 0 ≤ c_lo)
    (hc_hi0 : 0 ≤ c_hi)
    (h1 : c_lo ^ 24 ≤ (2 : ℝ) ^ (24 - (m : ℤ))) (h2 : (2 : ℝ) ^ (24 - (m : ℤ)) ≤ c_hi ^ 24) :
    c_lo ≤ (2 : ℝ) ^ (1 - (m : ℝ) / 24) ∧ (2 : ℝ) ^ (1 - (m : ℝ) / 24) ≤ c_hi := by
  have h2p : ((2 : ℝ) ^ (1 - (m : ℝ) / 24)) ^ 24 = (2 : ℝ) ^ (24 - (m : ℤ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - (m : ℝ) / 24)) 24, ← Real.rpow_mul zero_le_two]
    have hexp : (1 - (m : ℝ) / 24) * (24 : ℕ) = ((24 - (m : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_intCast]
  have hpow1 : c_lo ^ 24 ≤ ((2 : ℝ) ^ (1 - (m : ℝ) / 24)) ^ 24 := by rw [h2p]; exact h1
  have hpow2 : ((2 : ℝ) ^ (1 - (m : ℝ) / 24)) ^ 24 ≤ c_hi ^ 24 := by rw [h2p]; exact h2
  have hlo : c_lo ≤ (2 : ℝ) ^ (1 - (m : ℝ) / 24) := by
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg zero_le_two _) (by norm_num : 24 ≠ 0)
    linarith only [this, hpow1]
  have hhi : (2 : ℝ) ^ (1 - (m : ℝ) / 24) ≤ c_hi := by
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt hc_hi0 (by norm_num : 24 ≠ 0)
    linarith only [this, hpow2]
  exact ⟨hlo, hhi⟩

lemma cfil_mid_delta_ring (r0 δ t L2 c E1 E2 E3 E4 E5 E6 E7 E8 : ℝ)
    (hE4 : E4 = E1 * E2) (hE5 : E5 = E4 * E2)
    (hE6 : E6 = E1 * E3) (hE7 : E7 = E6 * E2) (hE8 : E8 = E7 * E2) :
    (2 - (r0 + δ)) * (E1 * (1 + δ * t + (11 / 24) * (δ * t) ^ 2) - E2) -
      (r0 + δ) * (1 - E3 * (1 + δ * t + (11 / 24) * (δ * t) ^ 2)) -
      c * (1 + δ * (t - L2) + (13 / 24) * (δ * (t - L2)) ^ 2) *
        (E1 + (r0 + δ) * E4 + ((r0 + δ) * (r0 + δ - 1) / 2) * E5) +
      c * (1 + δ * (2 * t - L2) + (11 / 24) * (δ * (2 * t - L2)) ^ 2) *
        (E6 + (r0 + δ) * E7 + ((r0 + δ) * (r0 + δ - 1) / 2) * E8) =
    ((2 - r0 - c) * E1 - (2 - r0) * E2 - r0 + r0 * E3 - c * r0 * E4 -
      c * (r0 * (r0 - 1) / 2) * E5 + c * E6 + c * r0 * E7 + c * (r0 * (r0 - 1) / 2) * E8) +
    δ * ((-1 + (2 - r0) * t - c * (t - L2)) * E1 + E2 - 1 + (1 + r0 * t) * E3 +
      (-c * r0 * (t - L2) - c) * E4 + (-c * (r0 * (r0 - 1) / 2) * (t - L2) -
        c * (r0 - 1 / 2)) * E5 +
      c * (2 * t - L2) * E6 + (c * r0 * (2 * t - L2) + c) * E7 +
      (c * (r0 * (r0 - 1) / 2) * (2 * t - L2) + c * (r0 - 1 / 2)) * E8) +
    δ ^ 2 * (((2 - r0) * (11 / 24) * t ^ 2 - t) * E1 + (r0 * (11 / 24) * t ^ 2 + t) * E3 -
      c * (13 / 24) * (t - L2) ^ 2 * (E1 + r0 * E4 + (r0 * (r0 - 1) / 2) * E5) -
      c * (t - L2) * (E4 + (r0 - 1 / 2) * E5) - c / 2 * E5 +
      c * (11 / 24) * (2 * t - L2) ^ 2 * (E6 + r0 * E7 + (r0 * (r0 - 1) / 2) * E8) +
      c * (2 * t - L2) * (E7 + (r0 - 1 / 2) * E8) + c / 2 * E8) +
    δ ^ 3 * (-(11 / 24) * t ^ 2 * E1 + (11 / 24) * t ^ 2 * E3 -
      c * (13 / 24) * (t - L2) ^ 2 * (E4 + (r0 - 1 / 2) * E5) - c / 2 * (t - L2) * E5 +
      c * (11 / 24) * (2 * t - L2) ^ 2 * (E7 + (r0 - 1 / 2) * E8) + c / 2 * (2 * t - L2) * E8) +
    δ ^ 4 * (-c * (13 / 24) * (t - L2) ^ 2 * (E5 / 2) +
      c * (11 / 24) * (2 * t - L2) ^ 2 * (E8 / 2)) := by
  subst hE5 hE4 hE8 hE7 hE6; ring

lemma cfil_mid_delta_reduce {r0 δ t : ℝ} (hr0_lo : 9 / 8 ≤ r0) (hr0_hi : r0 ≤ 15 / 8)
    (hδ : |δ| ≤ 1 / 12) (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    let c := (2 : ℝ) ^ (1 - r0)
    let L2 := Real.log 2
    let E1 := Real.exp (r0 * t)
    let E2 := Real.exp (-2 * t)
    let E3 := Real.exp (-(2 - r0) * t)
    let E4 := Real.exp ((r0 - 2) * t)
    let E5 := Real.exp ((r0 - 4) * t)
    let E6 := Real.exp ((2 * r0 - 2) * t)
    let E7 := Real.exp ((2 * r0 - 4) * t)
    let E8 := Real.exp ((2 * r0 - 6) * t)
    (2 - (r0 + δ)) * (E1 * (1 + δ * t + (11 / 24) * (δ * t) ^ 2) - E2) -
      (r0 + δ) * (1 - E3 * (1 + δ * t + (11 / 24) * (δ * t) ^ 2)) -
      c * (1 + δ * (t - L2) + (13 / 24) * (δ * (t - L2)) ^ 2) *
        (E1 + (r0 + δ) * E4 + ((r0 + δ) * (r0 + δ - 1) / 2) * E5) +
      c * (1 + δ * (2 * t - L2) + (11 / 24) * (δ * (2 * t - L2)) ^ 2) *
        (E6 + (r0 + δ) * E7 + ((r0 + δ) * (r0 + δ - 1) / 2) * E8) ≤
    cfilHtilde (r0 + δ) t := by
  have hδ_le := abs_le.mp hδ
  have hr1 : 1 ≤ r0 + δ := by linarith only [hr0_lo, hδ_le.1]
  have hr2 : r0 + δ ≤ 2 := by linarith only [hr0_hi, hδ_le.2]
  have ht0 : 0 ≤ t := by linarith only [ht1]
  have h2r0 : 0 ≤ 2 - (r0 + δ) := by linarith only [hr2]
  have hr_nn : 0 ≤ r0 + δ := by linarith only [hr1]
  have h1mx_nn : 0 ≤ 1 - Real.exp (-(2 - (r0 + δ)) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [h2r0, ht0]))
  have hz1 : |δ * t| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_nonneg ht0]; nlinarith only [hδ, ht0, ht2]
  have hz2 : |δ * (t - Real.log 2)| ≤ 1 / 5 := by
    rw [abs_mul]
    have htl : |t - Real.log 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [ht1, ht2, log_two_bounds.1, log_two_bounds.2]
    exact (mul_le_mul hδ htl (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hz3 : |δ * (2 * t - Real.log 2)| ≤ 1 / 5 := by
    rw [abs_mul]
    have htl : |2 * t - Real.log 2| ≤ 231 / 100 := by
      rw [abs_le]; constructor <;> linarith only [ht1, ht2, log_two_bounds.1, log_two_bounds.2]
    exact (mul_le_mul hδ htl (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hb1 := (exp_quad_abs_le hz1).1
  have hb2 := (exp_quad_abs_le hz2).2
  have hb3 := (exp_quad_abs_le hz3).1
  have hcoshr := cosh_rpow_le_binom2 (t := t) hr1 hr2
  have h1 := mul_le_mul_of_nonneg_left hcoshr h1mx_nn
  have hsplit1 : Real.exp ((r0 + δ) * t) = Real.exp (r0 * t) * Real.exp (δ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit3 : Real.exp (-(2 - (r0 + δ)) * t) =
      Real.exp (-(2 - r0) * t) * Real.exp (δ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit_c : (2 : ℝ) ^ (1 - (r0 + δ)) * Real.exp ((r0 + δ) * t) =
      2 ^ (1 - r0) * Real.exp (r0 * t) * Real.exp (δ * (t - Real.log 2)) := by
    rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos zero_lt_two,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hsplit_cm : (2 : ℝ) ^ (1 - (r0 + δ)) * Real.exp ((r0 + δ) * t) *
      Real.exp (-(2 - (r0 + δ)) * t) =
      2 ^ (1 - r0) * (Real.exp (r0 * t) * Real.exp (-(2 - r0) * t)) *
        Real.exp (δ * (2 * t - Real.log 2)) := by
    rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos zero_lt_two,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hQ_nn : 0 ≤ 1 + (r0 + δ) * Real.exp (-2 * t) +
      (r0 + δ) * ((r0 + δ) - 1) / 2 * (Real.exp (-2 * t)) ^ 2 := by positivity
  have hQ_exp1 : Real.exp (r0 * t) *
      (1 + (r0 + δ) * Real.exp (-2 * t) + (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) =
      Real.exp (r0 * t) + (r0 + δ) * Real.exp ((r0 - 2) * t) +
        (r0 + δ) * (r0 + δ - 1) / 2 * Real.exp ((r0 - 4) * t) := by
    have h4 : Real.exp (r0 * t) * Real.exp (-2 * t) = Real.exp ((r0 - 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (r0 * t) * (Real.exp (-2 * t)) ^ 2 = Real.exp ((r0 - 4) * t) := by
      rw [sq, ← mul_assoc, h4, ← Real.exp_add]; congr 1; ring
    linear_combination (r0 + δ) * h4 + ((r0 + δ) * (r0 + δ - 1) / 2) * h5
  have hQ_exp2 : (Real.exp (r0 * t) * Real.exp (-(2 - r0) * t)) *
      (1 + (r0 + δ) * Real.exp (-2 * t) + (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) =
      Real.exp ((2 * r0 - 2) * t) + (r0 + δ) * Real.exp ((2 * r0 - 4) * t) +
        (r0 + δ) * (r0 + δ - 1) / 2 * Real.exp ((2 * r0 - 6) * t) := by
    have h6 : Real.exp (r0 * t) * Real.exp (-(2 - r0) * t) = Real.exp ((2 * r0 - 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h7 : Real.exp ((2 * r0 - 2) * t) * Real.exp (-2 * t) = Real.exp ((2 * r0 - 4) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h8 : Real.exp ((2 * r0 - 2) * t) * (Real.exp (-2 * t)) ^ 2 =
        Real.exp ((2 * r0 - 6) * t) := by
      rw [sq, ← mul_assoc, h7, ← Real.exp_add]; congr 1; ring
    rw [h6]; linear_combination (r0 + δ) * h7 + ((r0 + δ) * (r0 + δ - 1) / 2) * h8
  have hT1 : (2 - (r0 + δ)) * (Real.exp (r0 * t) *
      (1 + δ * t + (11 / 24) * (δ * t) ^ 2) - Real.exp (-2 * t)) ≤
      (2 - (r0 + δ)) * (Real.exp ((r0 + δ) * t) - Real.exp (-2 * t)) := by
    rw [hsplit1]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (mul_le_mul_of_nonneg_left hb1 (Real.exp_pos _).le) _) h2r0
  have hT2 : -(r0 + δ) * (1 - Real.exp (-(2 - r0) * t) * (1 + δ * t + (11 / 24) * (δ * t) ^ 2)) ≤
      -(r0 + δ) * (1 - Real.exp (-(2 - (r0 + δ)) * t)) := by
    rw [hsplit3]
    have hle := mul_le_mul_of_nonneg_left hb1 (Real.exp_pos (-(2 - r0) * t)).le
    nlinarith only [hr_nn, hle]
  have hT3 : 2 ^ (1 - r0) * (1 + δ * (t - Real.log 2) + (13 / 24) * (δ * (t - Real.log 2)) ^ 2) *
      (Real.exp (r0 * t) + (r0 + δ) * Real.exp ((r0 - 2) * t) +
        (r0 + δ) * (r0 + δ - 1) / 2 * Real.exp ((r0 - 4) * t)) ≥
      2 ^ (1 - (r0 + δ)) * Real.exp ((r0 + δ) * t) *
        (1 + (r0 + δ) * Real.exp (-2 * t) +
          (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) := by
    rw [← hQ_exp1, hsplit_c]
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb2 (Real.rpow_nonneg zero_le_two (1 - r0)))
      (mul_nonneg (Real.exp_pos (r0 * t)).le hQ_nn)
    linarith only [this]
  have hT4 : 2 ^ (1 - r0) *
      (1 + δ * (2 * t - Real.log 2) + (11 / 24) * (δ * (2 * t - Real.log 2)) ^ 2) *
      (Real.exp ((2 * r0 - 2) * t) + (r0 + δ) * Real.exp ((2 * r0 - 4) * t) +
        (r0 + δ) * (r0 + δ - 1) / 2 * Real.exp ((2 * r0 - 6) * t)) ≤
      2 ^ (1 - (r0 + δ)) * Real.exp ((r0 + δ) * t) *
        (1 + (r0 + δ) * Real.exp (-2 * t) +
          (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) *
        Real.exp (-(2 - (r0 + δ)) * t) := by
    have hL : 2 ^ (1 - r0) *
        (1 + δ * (2 * t - Real.log 2) + (11 / 24) * (δ * (2 * t - Real.log 2)) ^ 2) *
        (Real.exp ((2 * r0 - 2) * t) + (r0 + δ) * Real.exp ((2 * r0 - 4) * t) +
          (r0 + δ) * (r0 + δ - 1) / 2 * Real.exp ((2 * r0 - 6) * t)) =
        (2 ^ (1 - r0) * (Real.exp (r0 * t) * Real.exp (-(2 - r0) * t)) *
          (1 + δ * (2 * t - Real.log 2) + (11 / 24) * (δ * (2 * t - Real.log 2)) ^ 2)) *
          (1 + (r0 + δ) * Real.exp (-2 * t) +
            (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) := by
      rw [← hQ_exp2]; ring
    have hR : 2 ^ (1 - (r0 + δ)) * Real.exp ((r0 + δ) * t) *
        (1 + (r0 + δ) * Real.exp (-2 * t) +
          (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) *
        Real.exp (-(2 - (r0 + δ)) * t) =
        (2 ^ (1 - r0) * (Real.exp (r0 * t) * Real.exp (-(2 - r0) * t)) *
          Real.exp (δ * (2 * t - Real.log 2))) *
          (1 + (r0 + δ) * Real.exp (-2 * t) +
            (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) := by
      rw [← hsplit_cm]; ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb3 (by positivity)) hQ_nn
  rw [cfilHtilde_def]
  have hid : 2 ^ (1 - (r0 + δ)) * Real.exp ((r0 + δ) * t) *
      (1 + (r0 + δ) * Real.exp (-2 * t) +
        (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) *
      (1 - Real.exp (-(2 - (r0 + δ)) * t)) =
      2 ^ (1 - (r0 + δ)) * Real.exp ((r0 + δ) * t) *
        (1 + (r0 + δ) * Real.exp (-2 * t) +
          (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) -
      2 ^ (1 - (r0 + δ)) * Real.exp ((r0 + δ) * t) *
        (1 + (r0 + δ) * Real.exp (-2 * t) +
          (r0 + δ) * (r0 + δ - 1) / 2 * (Real.exp (-2 * t)) ^ 2) *
        Real.exp (-(2 - (r0 + δ)) * t) := by ring
  linarith only [h1, hid, hT1, hT2, hT3, hT4]

lemma cfil_mid_d0_quad {r0 c_lo c_hi a t E1_lo E1_hi E2_lo E2_hi E3_lo E3_hi
    E5_lo E5_hi E6_lo E6_hi E7_lo E7_hi E8_lo E8_hi : ℝ}
    (hr0_lo : 9 / 8 ≤ r0) (hr0_hi : r0 ≤ 15 / 8) (hc0 : 0 ≤ c_lo)
    (hc_bd : c_lo ≤ 2 ^ (1 - r0) ∧ 2 ^ (1 - r0) ≤ c_hi) (hc_neg : 2 - r0 - c_hi ≤ 0)
    (hat : a ≤ t) (htb : t ≤ a + 1 / 12)
    (hE0 : 0 ≤ E1_lo ∧ 0 ≤ E2_lo ∧ 0 ≤ E3_lo ∧ 0 ≤ E5_lo ∧ 0 ≤ E6_lo ∧ 0 ≤ E7_lo ∧ 0 ≤ E8_lo)
    (hE1 : E1_lo ≤ Real.exp (r0 * a) ∧ Real.exp (r0 * a) ≤ E1_hi)
    (hE2 : E2_lo ≤ Real.exp (-2 * a) ∧ Real.exp (-2 * a) ≤ E2_hi)
    (hE3 : E3_lo ≤ Real.exp (-(2 - r0) * a) ∧ Real.exp (-(2 - r0) * a) ≤ E3_hi)
    (hE5 : E5_lo ≤ Real.exp ((r0 - 4) * a) ∧ Real.exp ((r0 - 4) * a) ≤ E5_hi)
    (hE6 : E6_lo ≤ Real.exp ((2 * r0 - 2) * a) ∧ Real.exp ((2 * r0 - 2) * a) ≤ E6_hi)
    (hE7 : E7_lo ≤ Real.exp ((2 * r0 - 4) * a) ∧ Real.exp ((2 * r0 - 4) * a) ≤ E7_hi)
    (hE8 : E8_lo ≤ Real.exp ((2 * r0 - 6) * a) ∧ Real.exp ((2 * r0 - 6) * a) ≤ E8_hi) :
    let c := (2 : ℝ) ^ (1 - r0)
    let q0 := r0 * (r0 - 1) / 2
    let τ := t - a
    let A0 := -r0 + (2 - r0 - c_hi) * E1_hi - (2 - r0) * E2_hi + r0 * E3_lo -
      c_hi * r0 * E3_hi - c_hi * q0 * E5_hi + c_lo * E6_lo + c_lo * r0 * E7_lo +
      c_lo * q0 * E8_lo
    let B0 := (2 - r0 - c_hi) * E1_hi * r0 + (2 - r0) * E2_lo * 2 -
      r0 * E3_hi * (2 - r0) + c_lo * r0 * E3_lo * (2 - r0) +
      c_lo * q0 * E5_lo * (4 - r0) + c_lo * E6_lo * (2 * r0 - 2) -
      c_hi * r0 * E7_hi * (4 - 2 * r0) - c_hi * q0 * E8_hi * (6 - 2 * r0)
    let C0 := (2 - r0 - c_hi) * E1_hi * (54 / 100) * r0 ^ 2 - (2 - r0) * E2_hi * 2 +
      r0 * E3_lo * (44 / 100) * (2 - r0) ^ 2 - c_hi * r0 * E3_hi * (1 / 2) * (2 - r0) ^ 2 -
      c_hi * q0 * E5_hi * (1 / 2) * (4 - r0) ^ 2 + c_lo * E6_lo * (1 / 2) * (2 * r0 - 2) ^ 2 +
      c_lo * r0 * E7_lo * (44 / 100) * (4 - 2 * r0) ^ 2 +
      c_lo * q0 * E8_lo * (44 / 100) * (6 - 2 * r0) ^ 2
    A0 + B0 * τ + C0 * τ ^ 2 ≤
      (2 - r0 - c) * Real.exp (r0 * t) - (2 - r0) * Real.exp (-2 * t) - r0 +
        r0 * Real.exp (-(2 - r0) * t) - c * r0 * Real.exp ((r0 - 2) * t) -
        c * q0 * Real.exp ((r0 - 4) * t) + c * Real.exp ((2 * r0 - 2) * t) +
        c * r0 * Real.exp ((2 * r0 - 4) * t) + c * q0 * Real.exp ((2 * r0 - 6) * t) := by
  set τ := t - a with hτ_def
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr hat
  have hτ1 : τ ≤ 1 / 12 := by linarith only [htb, hτ_def]
  have hq0_nn : 0 ≤ r0 * (r0 - 1) / 2 := by nlinarith only [hr0_lo]
  have hr0_nn : 0 ≤ r0 := by linarith only [hr0_lo]
  have h2r0_nn : 0 ≤ 2 - r0 := by linarith only [hr0_hi]
  have hc_hi_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - r0) := Real.rpow_nonneg zero_le_two _
  have hsplit : ∀ ce : ℝ, Real.exp (ce * t) = Real.exp (ce * a) * Real.exp (ce * τ) :=
    fun ce ↦ by rw [← Real.exp_add]; congr 1; linarith only [hτ_def]
  have ht1 : (2 - r0 - c_hi) * E1_hi * (1 + r0 * τ + (54 / 100) * r0 ^ 2 * τ ^ 2) ≤
      (2 - r0 - 2 ^ (1 - r0)) * Real.exp (r0 * t) := by
    rw [hsplit r0]
    have hq := (exp_tau_quad_pos hr0_nn (by linarith only [hr0_hi]) hτ0 hτ1).2
    have he1 : (2 - r0 - c_hi) * E1_hi ≤ (2 - r0 - 2 ^ (1 - r0)) * Real.exp (r0 * a) := by
      calc (2 - r0 - c_hi) * E1_hi ≤ (2 - r0 - c_hi) * Real.exp (r0 * a) :=
            mul_le_mul_of_nonpos_left hE1.2 hc_neg
        _ ≤ (2 - r0 - 2 ^ (1 - r0)) * Real.exp (r0 * a) :=
            mul_le_mul_of_nonneg_right (by linarith only [hc_bd.2]) (Real.exp_pos _).le
    have hle1 : (2 - r0 - c_hi) * E1_hi * Real.exp (r0 * τ) ≤
        (2 - r0 - 2 ^ (1 - r0)) * Real.exp (r0 * a) * Real.exp (r0 * τ) :=
      mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
    have hle2 : (2 - r0 - c_hi) * E1_hi * (1 + r0 * τ + (54 / 100) * r0 ^ 2 * τ ^ 2) ≤
        (2 - r0 - c_hi) * E1_hi * Real.exp (r0 * τ) :=
      mul_le_mul_of_nonpos_left hq
        (mul_nonpos_of_nonpos_of_nonneg hc_neg (hE0.1.trans (hE1.1.trans hE1.2)))
    linarith only [hle1, hle2]
  have ht2 : -(2 - r0) * E2_hi + (2 - r0) * E2_lo * 2 * τ - (2 - r0) * E2_hi * 2 * τ ^ 2 ≤
      -(2 - r0) * Real.exp (-2 * t) := by
    rw [hsplit (-2)]
    have hq := (exp_tau_quad_neg (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hτ0 hτ1).2
    rw [show -(2 : ℝ) * τ = -2 * τ by ring] at hq
    have h1 : Real.exp (-2 * a) * Real.exp (-2 * τ) ≤
        Real.exp (-2 * a) * (1 - 2 * τ + 2 * τ ^ 2) := by
      nlinarith only [hq, Real.exp_pos (-2 * a)]
    have h2 : -(2 - r0) * (Real.exp (-2 * a) * (1 - 2 * τ + 2 * τ ^ 2)) =
        -(2 - r0) * Real.exp (-2 * a) + (2 - r0) * Real.exp (-2 * a) * 2 * τ -
          (2 - r0) * Real.exp (-2 * a) * 2 * τ ^ 2 := by ring
    have ha : -(2 - r0) * E2_hi ≤ -(2 - r0) * Real.exp (-2 * a) := by
      have : (2 - r0) * Real.exp (-2 * a) ≤ (2 - r0) * E2_hi := by gcongr; exact hE2.2
      linarith only [this]
    have hb : (2 - r0) * E2_lo * 2 * τ ≤ (2 - r0) * Real.exp (-2 * a) * 2 * τ := by
      gcongr; exact hE2.1
    have hc' : -(2 - r0) * E2_hi * 2 * τ ^ 2 ≤ -(2 - r0) * Real.exp (-2 * a) * 2 * τ ^ 2 := by
      have : (2 - r0) * Real.exp (-2 * a) * 2 * τ ^ 2 ≤ (2 - r0) * E2_hi * 2 * τ ^ 2 := by
        gcongr; exact hE2.2
      linarith only [this]
    have h1' := mul_le_mul_of_nonneg_left h1 h2r0_nn
    linarith only [h1', h2, ha, hb, hc']
  have ht3 : r0 * E3_lo - r0 * E3_hi * (2 - r0) * τ +
      r0 * E3_lo * (44 / 100) * (2 - r0) ^ 2 * τ ^ 2 ≤ r0 * Real.exp (-(2 - r0) * t) := by
    rw [hsplit (-(2 - r0))]
    have hq := (exp_tau_quad_neg h2r0_nn (by linarith only [hr0_lo]) hτ0 hτ1).1
    have h1 : Real.exp (-(2 - r0) * a) * (1 - (2 - r0) * τ + (44 / 100) * (2 - r0) ^ 2 * τ ^ 2) ≤
        Real.exp (-(2 - r0) * a) * Real.exp (-(2 - r0) * τ) :=
      mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    have ha : r0 * E3_lo ≤ r0 * Real.exp (-(2 - r0) * a) := by gcongr; exact hE3.1
    have hb : -r0 * E3_hi * (2 - r0) * τ ≤ -r0 * Real.exp (-(2 - r0) * a) * (2 - r0) * τ := by
      have : r0 * Real.exp (-(2 - r0) * a) * (2 - r0) * τ ≤ r0 * E3_hi * (2 - r0) * τ := by
        gcongr; exact hE3.2
      linarith only [this]
    have hc' : r0 * E3_lo * (44 / 100) * (2 - r0) ^ 2 * τ ^ 2 ≤
        r0 * Real.exp (-(2 - r0) * a) * (44 / 100) * (2 - r0) ^ 2 * τ ^ 2 := by gcongr
    have h1' := mul_le_mul_of_nonneg_left h1 hr0_nn
    linarith only [h1', ha, hb, hc']
  have ht4 : -c_hi * r0 * E3_hi + c_lo * r0 * E3_lo * (2 - r0) * τ -
      c_hi * r0 * E3_hi * (1 / 2) * (2 - r0) ^ 2 * τ ^ 2 ≤
      -(2 ^ (1 - r0)) * r0 * Real.exp ((r0 - 2) * t) := by
    rw [show (r0 - 2) * t = -(2 - r0) * t by ring, hsplit (-(2 - r0))]
    have hq := (exp_tau_quad_neg h2r0_nn (by linarith only [hr0_lo]) hτ0 hτ1).2
    have h1 : Real.exp (-(2 - r0) * a) * Real.exp (-(2 - r0) * τ) ≤
        Real.exp (-(2 - r0) * a) * (1 - (2 - r0) * τ + (1 / 2) * (2 - r0) ^ 2 * τ ^ 2) :=
      mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc_hi_nn hr0_nn)
    have hca : c_lo * E3_lo ≤ 2 ^ (1 - r0) * Real.exp (-(2 - r0) * a) :=
      mul_le_mul hc_bd.1 hE3.1 hE0.2.2.1 hc_hi_nn
    have hcb : 2 ^ (1 - r0) * Real.exp (-(2 - r0) * a) ≤ c_hi * E3_hi :=
      mul_le_mul hc_bd.2 hE3.2 (Real.exp_pos _).le (hc0.trans (hc_bd.1.trans hc_bd.2))
    have ha : -c_hi * r0 * E3_hi ≤ -(2 : ℝ) ^ (1 - r0) * r0 * Real.exp (-(2 - r0) * a) := by
      nlinarith only [hcb, hr0_nn]
    have hb : c_lo * r0 * E3_lo * (2 - r0) * τ ≤
        (2 : ℝ) ^ (1 - r0) * r0 * Real.exp (-(2 - r0) * a) * (2 - r0) * τ := by
      have h' : c_lo * E3_lo * (r0 * (2 - r0) * τ) ≤
          (2 : ℝ) ^ (1 - r0) * Real.exp (-(2 - r0) * a) * (r0 * (2 - r0) * τ) :=
        mul_le_mul_of_nonneg_right hca (by positivity)
      linarith only [h']
    have hc' : -c_hi * r0 * E3_hi * (1 / 2) * (2 - r0) ^ 2 * τ ^ 2 ≤
        -(2 : ℝ) ^ (1 - r0) * r0 * Real.exp (-(2 - r0) * a) * (1 / 2) * (2 - r0) ^ 2 * τ ^ 2 := by
      have h' : (2 : ℝ) ^ (1 - r0) * Real.exp (-(2 - r0) * a) *
            (r0 * (1 / 2) * (2 - r0) ^ 2 * τ ^ 2) ≤
          c_hi * E3_hi * (r0 * (1 / 2) * (2 - r0) ^ 2 * τ ^ 2) :=
        mul_le_mul_of_nonneg_right hcb (by positivity)
      linarith only [h']
    linarith only [h1', ha, hb, hc']
  have ht5 : -c_hi * (r0 * (r0 - 1) / 2) * E5_hi +
      c_lo * (r0 * (r0 - 1) / 2) * E5_lo * (4 - r0) * τ -
      c_hi * (r0 * (r0 - 1) / 2) * E5_hi * (1 / 2) * (4 - r0) ^ 2 * τ ^ 2 ≤
      -(2 ^ (1 - r0)) * (r0 * (r0 - 1) / 2) * Real.exp ((r0 - 4) * t) := by
    rw [hsplit (r0 - 4)]
    have h4r_nn : 0 ≤ 4 - r0 := by linarith only [hr0_hi]
    have hq := (exp_tau_quad_neg h4r_nn (by linarith only [hr0_lo]) hτ0 hτ1).2
    rw [show -(4 - r0) * τ = (r0 - 4) * τ by ring] at hq
    have h1 : Real.exp ((r0 - 4) * a) * Real.exp ((r0 - 4) * τ) ≤
        Real.exp ((r0 - 4) * a) * (1 - (4 - r0) * τ + (1 / 2) * (4 - r0) ^ 2 * τ ^ 2) :=
      mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc_hi_nn hq0_nn)
    have hca : c_lo * E5_lo ≤ 2 ^ (1 - r0) * Real.exp ((r0 - 4) * a) :=
      mul_le_mul hc_bd.1 hE5.1 hE0.2.2.2.1 hc_hi_nn
    have hcb : 2 ^ (1 - r0) * Real.exp ((r0 - 4) * a) ≤ c_hi * E5_hi :=
      mul_le_mul hc_bd.2 hE5.2 (Real.exp_pos _).le (hc0.trans (hc_bd.1.trans hc_bd.2))
    have ha : -c_hi * (r0 * (r0 - 1) / 2) * E5_hi ≤
        -(2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * Real.exp ((r0 - 4) * a) := by
      nlinarith only [hcb, hq0_nn]
    have hb : c_lo * (r0 * (r0 - 1) / 2) * E5_lo * (4 - r0) * τ ≤
        (2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * Real.exp ((r0 - 4) * a) * (4 - r0) * τ := by
      have h' : c_lo * E5_lo * ((r0 * (r0 - 1) / 2) * (4 - r0) * τ) ≤
          (2 : ℝ) ^ (1 - r0) * Real.exp ((r0 - 4) * a) * ((r0 * (r0 - 1) / 2) * (4 - r0) * τ) :=
        mul_le_mul_of_nonneg_right hca (by positivity)
      linarith only [h']
    have hc' : -c_hi * (r0 * (r0 - 1) / 2) * E5_hi * (1 / 2) * (4 - r0) ^ 2 * τ ^ 2 ≤
        -(2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * Real.exp ((r0 - 4) * a) *
          (1 / 2) * (4 - r0) ^ 2 * τ ^ 2 := by
      have h' : (2 : ℝ) ^ (1 - r0) * Real.exp ((r0 - 4) * a) *
            ((r0 * (r0 - 1) / 2) * (1 / 2) * (4 - r0) ^ 2 * τ ^ 2) ≤
          c_hi * E5_hi * ((r0 * (r0 - 1) / 2) * (1 / 2) * (4 - r0) ^ 2 * τ ^ 2) :=
        mul_le_mul_of_nonneg_right hcb (by positivity)
      linarith only [h']
    linarith only [h1', ha, hb, hc']
  have ht6 : c_lo * E6_lo + c_lo * E6_lo * (2 * r0 - 2) * τ +
      c_lo * E6_lo * (1 / 2) * (2 * r0 - 2) ^ 2 * τ ^ 2 ≤
      2 ^ (1 - r0) * Real.exp ((2 * r0 - 2) * t) := by
    rw [hsplit (2 * r0 - 2)]
    have hq := (exp_tau_quad_pos (c := 2 * r0 - 2) (by linarith only [hr0_lo])
      (by linarith only [hr0_hi]) hτ0 hτ1).1
    have hca : c_lo * E6_lo ≤ 2 ^ (1 - r0) * Real.exp ((2 * r0 - 2) * a) :=
      mul_le_mul hc_bd.1 hE6.1 hE0.2.2.2.2.1 hc_hi_nn
    have hle := mul_le_mul hca hq
      (by nlinarith only [hr0_lo, hτ0, sq_nonneg τ, sq_nonneg (2 * r0 - 2)])
      (mul_nonneg hc_hi_nn (Real.exp_pos ((2 * r0 - 2) * a)).le)
    linarith only [hle]
  have ht7 : c_lo * r0 * E7_lo - c_hi * r0 * E7_hi * (4 - 2 * r0) * τ +
      c_lo * r0 * E7_lo * (44 / 100) * (4 - 2 * r0) ^ 2 * τ ^ 2 ≤
      2 ^ (1 - r0) * r0 * Real.exp ((2 * r0 - 4) * t) := by
    rw [hsplit (2 * r0 - 4)]
    have h42_nn : 0 ≤ 4 - 2 * r0 := by linarith only [hr0_hi]
    have hq := (exp_tau_quad_neg h42_nn (by linarith only [hr0_lo]) hτ0 hτ1).1
    rw [show -(4 - 2 * r0) * τ = (2 * r0 - 4) * τ by ring] at hq
    have h1 := mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg hc_hi_nn hr0_nn)
      (Real.exp_pos ((2 * r0 - 4) * a)).le)
    have hca : c_lo * E7_lo ≤ 2 ^ (1 - r0) * Real.exp ((2 * r0 - 4) * a) :=
      mul_le_mul hc_bd.1 hE7.1 hE0.2.2.2.2.2.1 hc_hi_nn
    have hcb : 2 ^ (1 - r0) * Real.exp ((2 * r0 - 4) * a) ≤ c_hi * E7_hi :=
      mul_le_mul hc_bd.2 hE7.2 (Real.exp_pos _).le (hc0.trans (hc_bd.1.trans hc_bd.2))
    have ha : c_lo * r0 * E7_lo ≤ (2 : ℝ) ^ (1 - r0) * r0 * Real.exp ((2 * r0 - 4) * a) := by
      nlinarith only [hca, hr0_nn]
    have hb : -c_hi * r0 * E7_hi * (4 - 2 * r0) * τ ≤
        -(2 : ℝ) ^ (1 - r0) * r0 * Real.exp ((2 * r0 - 4) * a) * (4 - 2 * r0) * τ := by
      have h' : (2 : ℝ) ^ (1 - r0) * Real.exp ((2 * r0 - 4) * a) * (r0 * (4 - 2 * r0) * τ) ≤
          c_hi * E7_hi * (r0 * (4 - 2 * r0) * τ) :=
        mul_le_mul_of_nonneg_right hcb (by positivity)
      linarith only [h']
    have hc' : c_lo * r0 * E7_lo * (44 / 100) * (4 - 2 * r0) ^ 2 * τ ^ 2 ≤
        (2 : ℝ) ^ (1 - r0) * r0 * Real.exp ((2 * r0 - 4) * a) * (44 / 100) *
          (4 - 2 * r0) ^ 2 * τ ^ 2 := by
      have h' : c_lo * E7_lo * (r0 * (44 / 100) * (4 - 2 * r0) ^ 2 * τ ^ 2) ≤
          (2 : ℝ) ^ (1 - r0) * Real.exp ((2 * r0 - 4) * a) *
            (r0 * (44 / 100) * (4 - 2 * r0) ^ 2 * τ ^ 2) :=
        mul_le_mul_of_nonneg_right hca (by positivity)
      linarith only [h']
    linarith only [h1, ha, hb, hc']
  have ht8 : c_lo * (r0 * (r0 - 1) / 2) * E8_lo -
      c_hi * (r0 * (r0 - 1) / 2) * E8_hi * (6 - 2 * r0) * τ +
      c_lo * (r0 * (r0 - 1) / 2) * E8_lo * (44 / 100) * (6 - 2 * r0) ^ 2 * τ ^ 2 ≤
      2 ^ (1 - r0) * (r0 * (r0 - 1) / 2) * Real.exp ((2 * r0 - 6) * t) := by
    rw [hsplit (2 * r0 - 6)]
    have h62_nn : 0 ≤ 6 - 2 * r0 := by linarith only [hr0_hi]
    have hq := (exp_tau_quad_neg h62_nn (by linarith only [hr0_lo]) hτ0 hτ1).1
    rw [show -(6 - 2 * r0) * τ = (2 * r0 - 6) * τ by ring] at hq
    have h1 := mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg hc_hi_nn hq0_nn)
      (Real.exp_pos ((2 * r0 - 6) * a)).le)
    have hca : c_lo * E8_lo ≤ 2 ^ (1 - r0) * Real.exp ((2 * r0 - 6) * a) :=
      mul_le_mul hc_bd.1 hE8.1 hE0.2.2.2.2.2.2 hc_hi_nn
    have hcb : 2 ^ (1 - r0) * Real.exp ((2 * r0 - 6) * a) ≤ c_hi * E8_hi :=
      mul_le_mul hc_bd.2 hE8.2 (Real.exp_pos _).le (hc0.trans (hc_bd.1.trans hc_bd.2))
    have ha : c_lo * (r0 * (r0 - 1) / 2) * E8_lo ≤
        (2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * Real.exp ((2 * r0 - 6) * a) := by
      nlinarith only [hca, hq0_nn]
    have hb : -c_hi * (r0 * (r0 - 1) / 2) * E8_hi * (6 - 2 * r0) * τ ≤
        -(2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * Real.exp ((2 * r0 - 6) * a) *
          (6 - 2 * r0) * τ := by
      have h' : (2 : ℝ) ^ (1 - r0) * Real.exp ((2 * r0 - 6) * a) *
            ((r0 * (r0 - 1) / 2) * (6 - 2 * r0) * τ) ≤
          c_hi * E8_hi * ((r0 * (r0 - 1) / 2) * (6 - 2 * r0) * τ) :=
        mul_le_mul_of_nonneg_right hcb (by positivity)
      linarith only [h']
    have hc' : c_lo * (r0 * (r0 - 1) / 2) * E8_lo * (44 / 100) * (6 - 2 * r0) ^ 2 * τ ^ 2 ≤
        (2 : ℝ) ^ (1 - r0) * (r0 * (r0 - 1) / 2) * Real.exp ((2 * r0 - 6) * a) * (44 / 100) *
          (6 - 2 * r0) ^ 2 * τ ^ 2 := by
      have h' : c_lo * E8_lo * ((r0 * (r0 - 1) / 2) * (44 / 100) * (6 - 2 * r0) ^ 2 * τ ^ 2) ≤
          (2 : ℝ) ^ (1 - r0) * Real.exp ((2 * r0 - 6) * a) *
            ((r0 * (r0 - 1) / 2) * (44 / 100) * (6 - 2 * r0) ^ 2 * τ ^ 2) :=
        mul_le_mul_of_nonneg_right hca (by positivity)
      linarith only [h']
    linarith only [h1, ha, hb, hc']
  linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

end Papers.arxiv_2510_11443
