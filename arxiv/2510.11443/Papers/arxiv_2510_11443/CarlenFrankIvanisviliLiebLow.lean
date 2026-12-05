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
# Low-Exponent Estimates for the Carlen–Frank–Ivanisvili–Lieb Inequality

This module establishes the positivity of `cfilHtilde r t` on $r \in (1, 13/12]$ and
$t \in [1/2, 3/2]$, used in `CarlenFrankIvanisviliLiebMid` for Equation (6.1) when $p \in (1, 2]$.

## Main declarations

* `Papers.arxiv_2510_11443.cfilHtilde_nonneg_branch1`: nonnegativity of `cfilHtilde r t` for
  $r \in (1, 13/12]$ and $t \in [1/2, 3/2]$.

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

private lemma nonneg_of_hasDerivAt_Ici_low (f f' : ℝ → ℝ) (hf0 : 0 ≤ f 0)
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

private lemma log_one_add_le_poly3 {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have hf : 0 ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x) := by
    refine nonneg_of_hasDerivAt_Ici_low
      (fun s ↦ s - s ^ 2 / 2 + s ^ 3 / 3 - Real.log (1 + s))
      (fun s ↦ 1 - s + s ^ 2 - (1 + s)⁻¹) (by simp) (fun s hs ↦ ?_) (fun s hs ↦ ?_) hx
    · have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) s s := by
        convert ((hasDerivAt_id' s).pow 2).div_const 2 using 1; norm_num
      have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (s ^ 2) s := by
        convert ((hasDerivAt_id' s).pow 3).div_const 3 using 1; norm_num
      have hp : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3) (1 - s + s ^ 2) s :=
        ((hasDerivAt_id' s).sub hd2).add hd3
      have hs0 : 1 + s ≠ 0 := by linarith only [hs.out]
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + s)⁻¹) s := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 s := (hasDerivAt_id' s).const_add 1
        convert h1.log hs0 using 1; ring
      exact hp.sub hl
    · have hs0 : 0 < 1 + s := by linarith only [hs.out]
      have heq : 1 - s + s ^ 2 - (1 + s)⁻¹ = s ^ 3 / (1 + s) := by
        field_simp [hs0.ne']; ring
      rw [heq]; have : 0 ≤ s := hs.out.le; positivity
  linarith only [hf]

private lemma log_cosh_le_tight (t : ℝ) :
    Real.log (Real.cosh t) ≤ t - 69314 / 100000 +
      (Real.exp (-t)) ^ 2 - (Real.exp (-t)) ^ 4 / 2 + (Real.exp (-t)) ^ 6 / 3 := by
  have heq : Real.log (Real.cosh t) = t - Real.log 2 + Real.log (1 + Real.exp (-2 * t)) := by
    rw [cosh_eq_half_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_ne_zero t), one_div, Real.log_inv, Real.log_exp]; ring
  have hlog := log_one_add_le_poly3 (Real.exp_pos (-2 * t)).le
  have hem2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
    rw [show -2 * t = -t + -t by ring, Real.exp_add, sq]
  rw [hem2] at heq hlog
  have hpow4 : ((Real.exp (-t)) ^ 2) ^ 2 = (Real.exp (-t)) ^ 4 := by ring
  have hpow6 : ((Real.exp (-t)) ^ 2) ^ 3 = (Real.exp (-t)) ^ 6 := by ring
  rw [hpow4, hpow6] at hlog
  linarith only [heq, hlog, log_two_bounds.1]

private lemma exp_half_bounds {z lo hi : ℝ} (hz0 : 0 ≤ z) (hz32 : z ≤ 3 / 2)
    (hlo : lo ≤ (1 + (z / 2) + (z / 2) ^ 2 / 2 + (z / 2) ^ 3 / 6 + (z / 2) ^ 4 / 24 +
      (z / 2) ^ 5 / 120 + (z / 2) ^ 6 / 720) ^ 2)
    (hhi : (1 + (z / 2) + (z / 2) ^ 2 / 2 + (z / 2) ^ 3 / 6 + (z / 2) ^ 4 / 24 +
      (z / 2) ^ 5 / 120 + (z / 2) ^ 6 / 720 + (z / 2) ^ 7 / 4410) ^ 2 ≤ hi) :
    lo ≤ Real.exp z ∧ Real.exp z ≤ hi := by
  have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ z / 2) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs; norm_num at hs
  have hb := Real.exp_bound' (by positivity : 0 ≤ z / 2) (by linarith only [hz32]) (n := 7)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
  have hz7 : (z / 2) ^ 7 * 8 / 35280 ≤ (z / 2) ^ 7 / 4410 := by
    have := pow_nonneg (by positivity : 0 ≤ z / 2) 7; linarith only [this]
  have hez : Real.exp z = (Real.exp (z / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hez]
  refine ⟨hlo.trans ?_, ?_⟩
  · have hpos : 0 ≤ 1 + z / 2 + (z / 2) ^ 2 / 2 + (z / 2) ^ 3 / 6 + (z / 2) ^ 4 / 24 +
        (z / 2) ^ 5 / 120 + (z / 2) ^ 6 / 720 := by positivity
    nlinarith only [hs, hpos, Real.exp_pos (z / 2)]
  · have hup : Real.exp (z / 2) ≤ 1 + (z / 2) + (z / 2) ^ 2 / 2 + (z / 2) ^ 3 / 6 +
        (z / 2) ^ 4 / 24 + (z / 2) ^ 5 / 120 + (z / 2) ^ 6 / 720 + (z / 2) ^ 7 / 4410 := by
      linarith only [hb, hz7]
    exact le_trans (by nlinarith only [hup, Real.exp_pos (z / 2)]) hhi

private lemma inv_bounds_of_prod {x lo hi : ℝ} (hx_pos : 0 < x) (_hlo0 : 0 ≤ lo)
    (h1 : lo * x ≤ 1) (h2 : 1 ≤ x * hi) : lo ≤ x⁻¹ ∧ x⁻¹ ≤ hi := by
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
  refine ⟨?_, ?_⟩
  · exact le_of_mul_le_mul_right (by linarith only [h1, hxx] : lo * x ≤ x⁻¹ * x) hx_pos
  · exact le_of_mul_le_mul_left (by linarith only [h2, hxx] : x * x⁻¹ ≤ x * hi) hx_pos

private lemma cfil_mid_poly1 (ε t E Em L : ℝ) :
    (1 - ε) * (E * (1 + ε * t + (ε * t) ^ 2 / 2 + (ε * t) ^ 3 / 6) - Em ^ 2) -
      ((1 + ε) + 2 * ((E + Em) / 2) * (1 + ε * L + (13 / 18) * ε ^ 2 * L ^ 2)) *
        (1 - Em * (1 + ε * t + (ε * t) ^ 2 / 2 + (ε * t) ^ 3 / 6)) =
    (E * Em - 1) +
      ε * ((t - 1) * E + Em ^ 2 - (1 + (E + Em) * L) * (1 - Em) + (1 + E + Em) * t * Em +
        ε * ((t ^ 2 / 2 - t) * E - (13 / 18) * (E + Em) * L ^ 2 * (1 - Em) +
          (1 + (E + Em) * L) * t * Em + (1 + E + Em) * (t ^ 2 / 2) * Em) +
        ε ^ 2 * ((t ^ 3 / 6 - t ^ 2 / 2) * E + (13 / 18) * (E + Em) * L ^ 2 * t * Em +
          (1 + (E + Em) * L) * (t ^ 2 / 2) * Em + (1 + E + Em) * (t ^ 3 / 6) * Em) +
        ε ^ 3 * (-(t ^ 3 / 6) * E + (13 / 18) * (E + Em) * L ^ 2 * (t ^ 2 / 2) * Em +
          (1 + (E + Em) * L) * (t ^ 3 / 6) * Em) +
        ε ^ 4 * ((13 / 18) * (E + Em) * L ^ 2 * (t ^ 3 / 6) * Em)) := by ring

private lemma cfil_low_c1_poly (a τ Ea_ub Ema_lo Ema_ub Emb_lo : ℝ) :
    (69314 / 100000 - 1 : ℝ) * (Ea_ub * (1 + τ + (55 / 100) * τ ^ 2)) + 2 * (a + τ) -
      (1 + 69314 / 100000) +
      (69314 / 100000) * (Ema_lo * (1 - τ + (45 / 100) * τ ^ 2)) +
      (2 * (a + τ) + 2 - 69314 / 100000) * (Ema_lo ^ 2 * (1 - 2 * τ + (166 / 100) * τ ^ 2)) -
      (Ema_ub ^ 3 * (1 - 3 * τ + (9 / 2) * τ ^ 2)) / 2 +
      (Ema_lo ^ 4 * (1 - 4 * τ)) / 2 + Emb_lo ^ 5 / 6 -
      (Ema_ub ^ 6 * (1 - 6 * τ + 18 * τ ^ 2)) / 6 -
      (Ema_ub ^ 7 * (1 - 7 * τ + (49 / 2) * τ ^ 2)) / 3 + Emb_lo ^ 8 / 3 =
    ((69314 / 100000 - 1 : ℝ) * Ea_ub + 2 * a - (1 + 69314 / 100000) +
      (69314 / 100000) * Ema_lo + (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 -
      Ema_ub ^ 3 / 2 + Ema_lo ^ 4 / 2 + Emb_lo ^ 5 / 6 - Ema_ub ^ 6 / 6 -
      Ema_ub ^ 7 / 3 + Emb_lo ^ 8 / 3) +
    ((69314 / 100000 - 1 : ℝ) * Ea_ub + 2 - (69314 / 100000) * Ema_lo -
      2 * (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 + 2 * Ema_lo ^ 2 +
      3 * Ema_ub ^ 3 / 2 - 2 * Ema_lo ^ 4 + Ema_ub ^ 6 + 7 * Ema_ub ^ 7 / 3) * τ +
    ((69314 / 100000 - 1 : ℝ) * Ea_ub * (55 / 100) + (69314 / 100000) * Ema_lo * (45 / 100) +
      (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 * (166 / 100) - 4 * Ema_lo ^ 2 -
      (9 / 2) * Ema_ub ^ 3 / 2 - 3 * Ema_ub ^ 6 - (49 / 2) * Ema_ub ^ 7 / 3) * τ ^ 2 +
    (2 * Ema_lo ^ 2 * (166 / 100)) * τ ^ 3 := by ring

private lemma sum4_le_exp_low {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  linarith only [h]

private lemma exp_le_quad_of_Icc_low {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + (13 / 18) * x ^ 2 := by
  have hb := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
  have hcube : x ^ 3 ≤ x ^ 2 := by
    calc x ^ 3 = x * x ^ 2 := by ring
      _ ≤ 1 * x ^ 2 := by gcongr
      _ = x ^ 2 := one_mul _
  nlinarith only [hb, hcube]

private lemma exp_sum7_sq_le {z lo : ℝ}
    (hlo : lo ≤ (1 + (z / 2) + (z / 2) ^ 2 / 2 + (z / 2) ^ 3 / 6 + (z / 2) ^ 4 / 24 +
      (z / 2) ^ 5 / 120 + (z / 2) ^ 6 / 720) ^ 2) (hz0 : 0 ≤ z) :
    lo ≤ Real.exp z := by
  have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ z / 2) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs; norm_num at hs
  have hez : Real.exp z = (Real.exp (z / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hez]
  have hpos : 0 ≤ 1 + z / 2 + (z / 2) ^ 2 / 2 + (z / 2) ^ 3 / 6 +
      (z / 2) ^ 4 / 24 + (z / 2) ^ 5 / 120 + (z / 2) ^ 6 / 720 := by positivity
  exact hlo.trans (by nlinarith only [hs, hpos, Real.exp_pos (z / 2)])

private lemma cfil_low_exp_log_bounds {t a b Ea_lb Ea_ub Eb_lb Eb_ub Ema_lo Ema_ub
    Emb_lo Emb_ub La_lo Lb_ub : ℝ}
    (ha12 : 1 / 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb32 : b ≤ 3 / 2)
    (hEa0 : 0 ≤ Ea_lb) (hEb0 : 0 ≤ Eb_lb) (hEma0 : 0 ≤ Ema_lo) (hEmb0 : 0 ≤ Emb_lo)
    (hLa0 : 0 ≤ La_lo) (hLa32 : La_lo ≤ 3 / 2) (hLb0 : 0 ≤ Lb_ub)
    (hEa_p1 : Ea_lb ≤ (1 + (a / 2) + (a / 2) ^ 2 / 2 + (a / 2) ^ 3 / 6 + (a / 2) ^ 4 / 24 +
      (a / 2) ^ 5 / 120 + (a / 2) ^ 6 / 720) ^ 2)
    (hEa_p2 : (1 + (a / 2) + (a / 2) ^ 2 / 2 + (a / 2) ^ 3 / 6 + (a / 2) ^ 4 / 24 +
      (a / 2) ^ 5 / 120 + (a / 2) ^ 6 / 720 + (a / 2) ^ 7 / 4410) ^ 2 ≤ Ea_ub)
    (hEb_p1 : Eb_lb ≤ (1 + (b / 2) + (b / 2) ^ 2 / 2 + (b / 2) ^ 3 / 6 + (b / 2) ^ 4 / 24 +
      (b / 2) ^ 5 / 120 + (b / 2) ^ 6 / 720) ^ 2)
    (hEb_p2 : (1 + (b / 2) + (b / 2) ^ 2 / 2 + (b / 2) ^ 3 / 6 + (b / 2) ^ 4 / 24 +
      (b / 2) ^ 5 / 120 + (b / 2) ^ 6 / 720 + (b / 2) ^ 7 / 4410) ^ 2 ≤ Eb_ub)
    (hEma1 : Ema_lo * Ea_ub ≤ 1) (hEma2 : 1 ≤ Ea_lb * Ema_ub)
    (hEmb1 : Emb_lo * Eb_ub ≤ 1) (hEmb2 : 1 ≤ Eb_lb * Emb_ub)
    (hLa_p : (1 + (La_lo / 2) + (La_lo / 2) ^ 2 / 2 + (La_lo / 2) ^ 3 / 6 + (La_lo / 2) ^ 4 / 24 +
      (La_lo / 2) ^ 5 / 120 + (La_lo / 2) ^ 6 / 720 + (La_lo / 2) ^ 7 / 4410) ^ 2 ≤
      (Ea_lb + Ema_lo) / 2)
    (hLb_p : (Eb_ub + Emb_ub) / 2 ≤ (1 + (Lb_ub / 2) + (Lb_ub / 2) ^ 2 / 2 + (Lb_ub / 2) ^ 3 / 6 +
      (Lb_ub / 2) ^ 4 / 24 + (Lb_ub / 2) ^ 5 / 120 + (Lb_ub / 2) ^ 6 / 720) ^ 2) :
    (Ea_lb ≤ Real.exp a ∧ Real.exp a ≤ Ea_ub) ∧
      (Eb_lb ≤ Real.exp b ∧ Real.exp b ≤ Eb_ub) ∧
      (Ema_lo ≤ Real.exp (-a) ∧ Real.exp (-a) ≤ Ema_ub) ∧
      (Emb_lo ≤ Real.exp (-b) ∧ Real.exp (-b) ≤ Emb_ub) ∧
      La_lo ≤ Real.log (Real.cosh t) ∧ Real.log (Real.cosh t) ≤ Lb_ub := by
  have ha0 : 0 ≤ a := by linarith only [ha12]
  have ht0 : 0 < t := by linarith only [ha12, hat]
  have hb0 : 0 ≤ b := by linarith only [ha0, hat, htb]
  have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hEa := exp_half_bounds ha0 (by linarith only [hat, htb, hb32]) hEa_p1 hEa_p2
  have hEb := exp_half_bounds hb0 hb32 hEb_p1 hEb_p2
  have hEma_bd := inv_bounds_of_prod (Real.exp_pos a) hEma0
    (mul_le_mul_of_nonneg_left hEa.2 hEma0 |>.trans hEma1)
    (hEma2.trans (mul_le_mul_of_nonneg_right hEa.1 (by nlinarith only [hEa0, hEma2])))
  rw [← Real.exp_neg] at hEma_bd
  have hEmb_bd := inv_bounds_of_prod (Real.exp_pos b) hEmb0
    (mul_le_mul_of_nonneg_left hEb.2 hEmb0 |>.trans hEmb1)
    (hEmb2.trans (mul_le_mul_of_nonneg_right hEb.1 (by nlinarith only [hEb0, hEmb2])))
  rw [← Real.exp_neg] at hEmb_bd
  have hLa_exp := exp_half_bounds hLa0 hLa32 (sq_nonneg _) hLa_p
  have hLa_lo : La_lo ≤ Real.log (Real.cosh t) := by
    have hca : Real.exp La_lo ≤ Real.cosh a := by
      rw [Real.cosh_eq]; linarith only [hLa_exp.2, hEa.1, hEma_bd.1]
    have hct : Real.cosh a ≤ Real.cosh t := Real.cosh_le_cosh.mpr
      (by rw [abs_of_pos (by linarith only [ha12]), abs_of_pos ht0]; exact hat)
    exact (Real.le_log_iff_exp_le hc_pos).mpr (hca.trans hct)
  have hLb_exp : (Eb_ub + Emb_ub) / 2 ≤ Real.exp Lb_ub := exp_sum7_sq_le hLb_p hLb0
  have hLb_ub : Real.log (Real.cosh t) ≤ Lb_ub := by
    have hct : Real.cosh t ≤ Real.cosh b := Real.cosh_le_cosh.mpr
      (by rw [abs_of_pos ht0, abs_of_pos (by linarith only [ha12, hat, htb])]; exact htb)
    have hcb : Real.cosh b ≤ (Eb_ub + Emb_ub) / 2 := by
      rw [Real.cosh_eq]; linarith only [hEb.2, hEmb_bd.2]
    exact (Real.log_le_iff_le_exp hc_pos).mpr (hct.trans (hcb.trans hLb_exp))
  exact ⟨hEa, hEb, hEma_bd, hEmb_bd, hLa_lo, hLb_ub⟩

private lemma cfil_low_hc1_bound {t a b Ea_ub Ema_lo Ema_ub Emb_lo c1_lo : ℝ}
    (ha12 : 1 / 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hw : b - a ≤ 1 / 4)
    (hEma0 : 0 ≤ Ema_lo) (hEmb0 : 0 ≤ Emb_lo)
    (hEa_ub : Real.exp a ≤ Ea_ub)
    (hEma_bd : Ema_lo ≤ Real.exp (-a) ∧ Real.exp (-a) ≤ Ema_ub)
    (hEmb_lo : Emb_lo ≤ Real.exp (-b))
    (hB_nn : 0 ≤ (69314 / 100000 - 1 : ℝ) * Ea_ub + 2 - (69314 / 100000) * Ema_lo -
      2 * (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 + 2 * Ema_lo ^ 2 +
      3 * Ema_ub ^ 3 / 2 - 2 * Ema_lo ^ 4 + Ema_ub ^ 6 + 7 * Ema_ub ^ 7 / 3)
    (hC_np : (69314 / 100000 - 1 : ℝ) * Ea_ub * (55 / 100) +
      (69314 / 100000) * Ema_lo * (45 / 100) +
      (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 * (166 / 100) - 4 * Ema_lo ^ 2 -
      (9 / 2) * Ema_ub ^ 3 / 2 - 3 * Ema_ub ^ 6 - (49 / 2) * Ema_ub ^ 7 / 3 ≤ 0)
    (hc1_num : c1_lo ≤
      ((69314 / 100000 - 1 : ℝ) * Ea_ub + 2 * a - (1 + 69314 / 100000) +
        (69314 / 100000) * Ema_lo + (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 -
        Ema_ub ^ 3 / 2 + Ema_lo ^ 4 / 2 + Emb_lo ^ 5 / 6 - Ema_ub ^ 6 / 6 -
        Ema_ub ^ 7 / 3 + Emb_lo ^ 8 / 3) +
      ((69314 / 100000 - 1 : ℝ) * Ea_ub * (55 / 100) +
        (69314 / 100000) * Ema_lo * (45 / 100) +
        (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 * (166 / 100) - 4 * Ema_lo ^ 2 -
        (9 / 2) * Ema_ub ^ 3 / 2 - 3 * Ema_ub ^ 6 - (49 / 2) * Ema_ub ^ 7 / 3) * (b - a) ^ 2) :
    c1_lo ≤ (t - 1) * Real.exp t + (Real.exp (-t)) ^ 2 -
      (1 + (Real.exp t + Real.exp (-t)) * Real.log (Real.cosh t)) * (1 - Real.exp (-t)) +
      (1 + Real.exp t + Real.exp (-t)) * t * Real.exp (-t) := by
  have ht0 : 0 < t := by linarith only [ha12, hat]
  have hEma_ub_nn : 0 ≤ Ema_ub := (Real.exp_pos (-a)).le.trans hEma_bd.2
  have hEmt_lo : Emb_lo ≤ Real.exp (-t) :=
    hEmb_lo.trans (Real.exp_le_exp.mpr (by linarith only [htb]))
  have hEEm : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  set τ := t - a with hτ_def
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr hat
  have hτw : τ ≤ b - a := by linarith only [hτ_def, htb]
  have hτ14 : τ ≤ 1 / 4 := hτw.trans hw
  have hE_split : Real.exp t = Real.exp a * Real.exp τ := by
    rw [← Real.exp_add]; congr 1; linarith only [hτ_def]
  have hEm_split : Real.exp (-t) = Real.exp (-a) * Real.exp (-τ) := by
    rw [← Real.exp_add]; congr 1; linarith only [hτ_def]
  have hE_tau : Real.exp τ ≤ 1 + τ + (55 / 100) * τ ^ 2 := by
    have hb := Real.exp_bound' hτ0 (by linarith only [hτ14]) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
    have hτ3 : τ ^ 3 ≤ (1 / 4) * τ ^ 2 := by
      calc τ ^ 3 = τ * τ ^ 2 := by ring
        _ ≤ (1 / 4) * τ ^ 2 := by gcongr
    have hτ4 : τ ^ 4 ≤ (1 / 16) * τ ^ 2 := by
      have h2 : τ ^ 2 ≤ 1 / 16 := by nlinarith only [hτ0, hτ14]
      calc τ ^ 4 = τ ^ 2 * τ ^ 2 := by ring
        _ ≤ (1 / 16) * τ ^ 2 := by gcongr
    linarith only [hb, hτ3, hτ4, sq_nonneg τ]
  have hEm_tau : 1 - τ + (45 / 100) * τ ^ 2 ≤ Real.exp (-τ) := by
    have h := exp_neg_ge_poly3 hτ0
    have hτ3 : τ ^ 3 ≤ (1 / 4) * τ ^ 2 := by
      calc τ ^ 3 = τ * τ ^ 2 := by ring
        _ ≤ (1 / 4) * τ ^ 2 := by gcongr
    linarith only [h, hτ3, sq_nonneg τ]
  have hEm2_tau : 1 - 2 * τ + (166 / 100) * τ ^ 2 ≤ Real.exp (-(2 * τ)) := by
    have h := exp_neg_ge_poly3 (show 0 ≤ 2 * τ by positivity)
    have hτ3 : τ ^ 3 ≤ (1 / 4) * τ ^ 2 := by
      calc τ ^ 3 = τ * τ ^ 2 := by ring
        _ ≤ (1 / 4) * τ ^ 2 := by gcongr
    linarith only [h, hτ3, sq_nonneg τ]
  have hEm3_tau : Real.exp (-(3 * τ)) ≤ 1 - 3 * τ + (9 / 2) * τ ^ 2 := by
    have h := exp_neg_le_poly2 (show 0 ≤ 3 * τ by positivity); linarith only [h]
  have hEm4_tau : 1 - 4 * τ ≤ Real.exp (-(4 * τ)) := by
    linarith only [Real.add_one_le_exp (-(4 * τ))]
  have hEm6_tau : Real.exp (-(6 * τ)) ≤ 1 - 6 * τ + 18 * τ ^ 2 := by
    have h := exp_neg_le_poly2 (show 0 ≤ 6 * τ by positivity); linarith only [h]
  have hEm7_tau : Real.exp (-(7 * τ)) ≤ 1 - 7 * τ + (49 / 2) * τ ^ 2 := by
    have h := exp_neg_le_poly2 (show 0 ≤ 7 * τ by positivity); linarith only [h]
  have hEt_tau : Real.exp t ≤ Ea_ub * (1 + τ + (55 / 100) * τ ^ 2) := by
    rw [hE_split]
    exact mul_le_mul hEa_ub hE_tau (Real.exp_pos _).le ((Real.exp_pos a).le.trans hEa_ub)
  have hEm_pow_tau : ∀ (k : ℕ), Real.exp (-t) ^ k = Real.exp (-a) ^ k * Real.exp (-((k : ℝ) * τ)) :=
    fun k ↦ by rw [hEm_split, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 2; ring
  have hEm1_lb : Ema_lo * (1 - τ + (45 / 100) * τ ^ 2) ≤ Real.exp (-t) := by
    rw [hEm_split]; exact mul_le_mul hEma_bd.1 hEm_tau (by nlinarith only [sq_nonneg (τ - 1)])
      (Real.exp_pos _).le
  have hEm2_lb : Ema_lo ^ 2 * (1 - 2 * τ + (166 / 100) * τ ^ 2) ≤ Real.exp (-t) ^ 2 := by
    rw [hEm_pow_tau 2, Nat.cast_ofNat]
    exact mul_le_mul (pow_le_pow_left₀ hEma0 hEma_bd.1 2) hEm2_tau
      (by nlinarith only [sq_nonneg (τ - 1)]) (pow_nonneg (Real.exp_pos _).le 2)
  have hEm3_ub : Real.exp (-t) ^ 3 ≤ Ema_ub ^ 3 * (1 - 3 * τ + (9 / 2) * τ ^ 2) := by
    rw [hEm_pow_tau 3, Nat.cast_ofNat]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hEma_bd.2 3) hEm3_tau
      (Real.exp_pos _).le (pow_nonneg hEma_ub_nn 3)
  have hEm4_lb : Ema_lo ^ 4 * (1 - 4 * τ) ≤ Real.exp (-t) ^ 4 := by
    rw [hEm_pow_tau 4, Nat.cast_ofNat]
    exact mul_le_mul (pow_le_pow_left₀ hEma0 hEma_bd.1 4) hEm4_tau
      (by linarith only [hτ14]) (pow_nonneg (Real.exp_pos _).le 4)
  have hEm6_ub : Real.exp (-t) ^ 6 ≤ Ema_ub ^ 6 * (1 - 6 * τ + 18 * τ ^ 2) := by
    rw [hEm_pow_tau 6, Nat.cast_ofNat]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hEma_bd.2 6) hEm6_tau
      (Real.exp_pos _).le (pow_nonneg hEma_ub_nn 6)
  have hEm7_ub : Real.exp (-t) ^ 7 ≤ Ema_ub ^ 7 * (1 - 7 * τ + (49 / 2) * τ ^ 2) := by
    rw [hEm_pow_tau 7, Nat.cast_ofNat]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hEma_bd.2 7) hEm7_tau
      (Real.exp_pos _).le (pow_nonneg hEma_ub_nn 7)
  have hEm5_lb : Emb_lo ^ 5 ≤ Real.exp (-t) ^ 5 := pow_le_pow_left₀ hEmb0 hEmt_lo 5
  have hEm8_lb : Emb_lo ^ 8 ≤ Real.exp (-t) ^ 8 := pow_le_pow_left₀ hEmb0 hEmt_lo 8
  set E := Real.exp t; set Em := Real.exp (-t)
  set dL := t - 69314 / 100000 + Em ^ 2 - Em ^ 4 / 2 + Em ^ 6 / 3
  have h1mEm_nn : 0 ≤ 1 - Em := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [ht0]))
  have hL_dL : Real.log (Real.cosh t) ≤ dL := log_cosh_le_tight t
  have hL_step : (t - 1) * E + Em ^ 2 - (1 + (E + Em) * dL) * (1 - Em) + (1 + E + Em) * t * Em ≤
      (t - 1) * E + Em ^ 2 - (1 + (E + Em) * Real.log (Real.cosh t)) * (1 - Em) +
      (1 + E + Em) * t * Em := by
    have hpos_coef : 0 ≤ (E + Em) * (1 - Em) := mul_nonneg (by positivity) h1mEm_nn
    have hm := mul_le_mul_of_nonneg_left hL_dL hpos_coef
    linarith only [hm]
  have hid_dL : (t - 1) * E + Em ^ 2 - (1 + (E + Em) * dL) * (1 - Em) + (1 + E + Em) * t * Em =
      (69314 / 100000 - 1 : ℝ) * E + 2 * t - (1 + 69314 / 100000) +
        (69314 / 100000) * Em + (2 * t + 2 - 69314 / 100000) * Em ^ 2 -
        Em ^ 3 / 2 + Em ^ 4 / 2 + Em ^ 5 / 6 - Em ^ 6 / 6 - Em ^ 7 / 3 + Em ^ 8 / 3 := by
    dsimp only [dL]
    linear_combination (dL + t - Em + Em ^ 3 / 2 - Em ^ 5 / 3) * hEEm
  have h2t_pos : 0 ≤ 2 * (a + τ) + 2 - 69314 / 100000 := by linarith only [ha12, hτ0]
  have ht_eq : t = a + τ := by linarith only [hτ_def]
  have hpoly_le : (69314 / 100000 - 1 : ℝ) * (Ea_ub * (1 + τ + (55 / 100) * τ ^ 2)) +
      2 * (a + τ) - (1 + 69314 / 100000) +
      (69314 / 100000) * (Ema_lo * (1 - τ + (45 / 100) * τ ^ 2)) +
      (2 * (a + τ) + 2 - 69314 / 100000) * (Ema_lo ^ 2 * (1 - 2 * τ + (166 / 100) * τ ^ 2)) -
      (Ema_ub ^ 3 * (1 - 3 * τ + (9 / 2) * τ ^ 2)) / 2 +
      (Ema_lo ^ 4 * (1 - 4 * τ)) / 2 + Emb_lo ^ 5 / 6 -
      (Ema_ub ^ 6 * (1 - 6 * τ + 18 * τ ^ 2)) / 6 -
      (Ema_ub ^ 7 * (1 - 7 * τ + (49 / 2) * τ ^ 2)) / 3 + Emb_lo ^ 8 / 3 ≤
      (69314 / 100000 - 1 : ℝ) * E + 2 * t - (1 + 69314 / 100000) +
        (69314 / 100000) * Em + (2 * t + 2 - 69314 / 100000) * Em ^ 2 -
        Em ^ 3 / 2 + Em ^ 4 / 2 + Em ^ 5 / 6 - Em ^ 6 / 6 - Em ^ 7 / 3 + Em ^ 8 / 3 := by
    rw [← ht_eq]
    have hterm_E : (69314 / 100000 - 1 : ℝ) * (Ea_ub * (1 + τ + (55 / 100) * τ ^ 2)) ≤
        (69314 / 100000 - 1 : ℝ) * E :=
      mul_le_mul_of_nonpos_left hEt_tau (by norm_num)
    have hterm_Em2 : (2 * t + 2 - 69314 / 100000) *
        (Ema_lo ^ 2 * (1 - 2 * τ + (166 / 100) * τ ^ 2)) ≤
        (2 * t + 2 - 69314 / 100000) * Em ^ 2 :=
      mul_le_mul_of_nonneg_left hEm2_lb (by rw [ht_eq]; exact h2t_pos)
    linarith only [hterm_E, hterm_Em2, hEm1_lb, hEm3_ub, hEm4_lb, hEm5_lb, hEm6_ub, hEm7_ub,
      hEm8_lb]
  have hpoly_id := cfil_low_c1_poly a τ Ea_ub Ema_lo Ema_ub Emb_lo
  have hτ_B : 0 ≤ ((69314 / 100000 - 1 : ℝ) * Ea_ub + 2 - (69314 / 100000) * Ema_lo -
      2 * (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 + 2 * Ema_lo ^ 2 +
      3 * Ema_ub ^ 3 / 2 - 2 * Ema_lo ^ 4 + Ema_ub ^ 6 + 7 * Ema_ub ^ 7 / 3) * τ :=
    mul_nonneg hB_nn hτ0
  have hτ_C : ((69314 / 100000 - 1 : ℝ) * Ea_ub * (55 / 100) +
      (69314 / 100000) * Ema_lo * (45 / 100) +
      (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 * (166 / 100) - 4 * Ema_lo ^ 2 -
      (9 / 2) * Ema_ub ^ 3 / 2 - 3 * Ema_ub ^ 6 - (49 / 2) * Ema_ub ^ 7 / 3) * (b - a) ^ 2 ≤
      ((69314 / 100000 - 1 : ℝ) * Ea_ub * (55 / 100) +
        (69314 / 100000) * Ema_lo * (45 / 100) +
        (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 * (166 / 100) - 4 * Ema_lo ^ 2 -
        (9 / 2) * Ema_ub ^ 3 / 2 - 3 * Ema_ub ^ 6 - (49 / 2) * Ema_ub ^ 7 / 3) * τ ^ 2 := by
    have hsq : τ ^ 2 ≤ (b - a) ^ 2 := by gcongr
    exact mul_le_mul_of_nonpos_left hsq hC_np
  have hτ_D : 0 ≤ (2 * Ema_lo ^ 2 * (166 / 100)) * τ ^ 3 := by positivity
  linarith only [hc1_num, hL_step, hid_dL, hpoly_le, hpoly_id, hτ_B, hτ_C, hτ_D]

private lemma cfil_low_hc2_bound {t a b Eb_ub Ema_ub Emb_lo La_lo Lb_ub c2_lo : ℝ}
    (ha12 : 1 / 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb32 : b ≤ 3 / 2)
    (hside : b ≤ 1 ∨ 1 ≤ a) (hEmb0 : 0 ≤ Emb_lo) (hLa0 : 0 ≤ La_lo)
    (hEt_ub : Real.exp t ≤ Eb_ub) (hEmt_lo : Emb_lo ≤ Real.exp (-t))
    (hEmt_ub : Real.exp (-t) ≤ Ema_ub)
    (hLa_lo : La_lo ≤ Real.log (Real.cosh t)) (hLb_ub : Real.log (Real.cosh t) ≤ Lb_ub)
    (hc2_num : c2_lo ≤ min (a ^ 2 / 2 - a) (b ^ 2 / 2 - b) * Eb_ub + a * La_lo + a ^ 2 / 2 +
      (a + a ^ 2 / 2) * Emb_lo + (a * La_lo + a ^ 2 / 2) * Emb_lo ^ 2 -
      (13 / 18) * (Eb_ub + Ema_ub) * Lb_ub ^ 2 * (1 - Emb_lo)) :
    c2_lo ≤ (t ^ 2 / 2 - t) * Real.exp t -
      (13 / 18) * (Real.exp t + Real.exp (-t)) * (Real.log (Real.cosh t)) ^ 2 *
        (1 - Real.exp (-t)) +
      (1 + (Real.exp t + Real.exp (-t)) * Real.log (Real.cosh t)) * t * Real.exp (-t) +
      (1 + Real.exp t + Real.exp (-t)) * (t ^ 2 / 2) * Real.exp (-t) := by
  have ha0 : 0 ≤ a := by linarith only [ha12]
  have ht0 : 0 < t := by linarith only [ha12, hat]
  have ht1 : 1 / 2 ≤ t := by linarith only [ha12, hat]
  have ht2 : t ≤ 3 / 2 := by linarith only [htb, hb32]
  have hL0 : 0 ≤ Real.log (Real.cosh t) := Real.log_nonneg (Real.one_le_cosh t)
  have hEb_ub_nn : 0 ≤ Eb_ub := (Real.exp_pos t).le.trans hEt_ub
  have hEma_ub_nn : 0 ≤ Ema_ub := (Real.exp_pos (-t)).le.trans hEmt_ub
  have hEEm : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  set E := Real.exp t; set Em := Real.exp (-t); set L := Real.log (Real.cosh t)
  have hid : (t ^ 2 / 2 - t) * E - (13 / 18) * (E + Em) * L ^ 2 * (1 - Em) +
      (1 + (E + Em) * L) * t * Em + (1 + E + Em) * (t ^ 2 / 2) * Em =
      (t ^ 2 / 2 - t) * E + t * L + t ^ 2 / 2 + (t + t ^ 2 / 2) * Em +
        (t * L + t ^ 2 / 2) * Em ^ 2 - (13 / 18) * (E + Em) * L ^ 2 * (1 - Em) := by
    linear_combination (t * L + t ^ 2 / 2) * hEEm
  have hqt_le : min (a ^ 2 / 2 - a) (b ^ 2 / 2 - b) ≤ t ^ 2 / 2 - t := by
    rcases hside with hb1 | ha1
    · exact (min_le_right _ _).trans (by nlinarith only [htb, hb1])
    · exact (min_le_left _ _).trans (by nlinarith only [hat, ha1])
  have hqt_np : t ^ 2 / 2 - t ≤ 0 := by nlinarith only [ht1, ht2]
  have hmin_np : min (a ^ 2 / 2 - a) (b ^ 2 / 2 - b) ≤ 0 := hqt_le.trans hqt_np
  have hterm_E : min (a ^ 2 / 2 - a) (b ^ 2 / 2 - b) * Eb_ub ≤ (t ^ 2 / 2 - t) * E := by
    calc min (a ^ 2 / 2 - a) (b ^ 2 / 2 - b) * Eb_ub
        ≤ min (a ^ 2 / 2 - a) (b ^ 2 / 2 - b) * E :=
          mul_le_mul_of_nonpos_left hEt_ub hmin_np
      _ ≤ (t ^ 2 / 2 - t) * E := mul_le_mul_of_nonneg_right hqt_le (Real.exp_pos t).le
  have htL : a * La_lo ≤ t * L := by gcongr
  have ht2' : a ^ 2 / 2 ≤ t ^ 2 / 2 := by gcongr
  have hEm1 : (a + a ^ 2 / 2) * Emb_lo ≤ (t + t ^ 2 / 2) * Em := by gcongr
  have hEm2' : (a * La_lo + a ^ 2 / 2) * Emb_lo ^ 2 ≤ (t * L + t ^ 2 / 2) * Em ^ 2 := by gcongr
  have h1mEm_nn : 0 ≤ 1 - Em := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [ht0]))
  have hpen : (13 / 18 : ℝ) * (E + Em) * L ^ 2 * (1 - Em) ≤
      (13 / 18 : ℝ) * (Eb_ub + Ema_ub) * Lb_ub ^ 2 * (1 - Emb_lo) := by
    have hEbEma : 0 ≤ Eb_ub + Ema_ub := add_nonneg hEb_ub_nn hEma_ub_nn
    gcongr
  linarith only [hc2_num, hid, hterm_E, htL, ht2', hEm1, hEm2', hpen]

private lemma cfil_low_hc34_bound {t a b Eb_ub c3_lo c4_lo : ℝ}
    (ha12 : 1 / 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb32 : b ≤ 3 / 2)
    (hEt_ub : Real.exp t ≤ Eb_ub)
    (hc3_num : c3_lo ≤ (a ^ 3 / 6 - b ^ 2 / 2) * Eb_ub)
    (hc4_num : c4_lo ≤ -(b ^ 3 / 6) * Eb_ub) :
    (c3_lo ≤ (t ^ 3 / 6 - t ^ 2 / 2) * Real.exp t +
        (13 / 18) * (Real.exp t + Real.exp (-t)) * (Real.log (Real.cosh t)) ^ 2 *
          t * Real.exp (-t) +
        (1 + (Real.exp t + Real.exp (-t)) * Real.log (Real.cosh t)) * (t ^ 2 / 2) * Real.exp (-t) +
        (1 + Real.exp t + Real.exp (-t)) * (t ^ 3 / 6) * Real.exp (-t)) ∧
    (c4_lo ≤ -(t ^ 3 / 6) * Real.exp t +
        (13 / 18) * (Real.exp t + Real.exp (-t)) * (Real.log (Real.cosh t)) ^ 2 *
          (t ^ 2 / 2) * Real.exp (-t) +
        (1 + (Real.exp t + Real.exp (-t)) * Real.log (Real.cosh t)) *
          (t ^ 3 / 6) * Real.exp (-t)) := by
  have ha0 : 0 ≤ a := by linarith only [ha12]
  have ht0 : 0 < t := by linarith only [ha12, hat]
  have hb0 : 0 ≤ b := by linarith only [ha0, hat, htb]
  have ht1 : 1 / 2 ≤ t := by linarith only [ha12, hat]
  have ht2 : t ≤ 3 / 2 := by linarith only [htb, hb32]
  have hL0 : 0 ≤ Real.log (Real.cosh t) := Real.log_nonneg (Real.one_le_cosh t)
  refine ⟨?_, ?_⟩
  · have hpos : 0 ≤ (13 / 18 : ℝ) * (Real.exp t + Real.exp (-t)) *
        (Real.log (Real.cosh t)) ^ 2 * t * Real.exp (-t) +
        (1 + (Real.exp t + Real.exp (-t)) * Real.log (Real.cosh t)) *
          (t ^ 2 / 2) * Real.exp (-t) +
        (1 + Real.exp t + Real.exp (-t)) * (t ^ 3 / 6) * Real.exp (-t) := by positivity
    have h1 : a ^ 3 / 6 - b ^ 2 / 2 ≤ t ^ 3 / 6 - t ^ 2 / 2 := by
      have ha3 : a ^ 3 ≤ t ^ 3 := by gcongr
      have hb2 : t ^ 2 ≤ b ^ 2 := by gcongr
      linarith only [ha3, hb2]
    have h2 : t ^ 3 / 6 - t ^ 2 / 2 ≤ 0 := by nlinarith only [ht1, ht2, sq_nonneg t]
    have h3 : (a ^ 3 / 6 - b ^ 2 / 2) * Eb_ub ≤ (t ^ 3 / 6 - t ^ 2 / 2) * Real.exp t := by
      calc (a ^ 3 / 6 - b ^ 2 / 2) * Eb_ub ≤ (a ^ 3 / 6 - b ^ 2 / 2) * Real.exp t :=
            mul_le_mul_of_nonpos_left hEt_ub (h1.trans h2)
        _ ≤ (t ^ 3 / 6 - t ^ 2 / 2) * Real.exp t :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
    linarith only [hc3_num, h3, hpos]
  · have hpos : 0 ≤ (13 / 18 : ℝ) * (Real.exp t + Real.exp (-t)) *
        (Real.log (Real.cosh t)) ^ 2 * (t ^ 2 / 2) * Real.exp (-t) +
        (1 + (Real.exp t + Real.exp (-t)) * Real.log (Real.cosh t)) *
          (t ^ 3 / 6) * Real.exp (-t) := by positivity
    have h1 : t ^ 3 * Real.exp t ≤ b ^ 3 * Eb_ub := by gcongr
    linarith only [hc4_num, h1, hpos]

private lemma cfilHtilde_low_sub {r t : ℝ} (hr1 : 1 < r) (hr_lo : r ≤ 13 / 12)
    (a b Ea_lb Ea_ub Eb_lb Eb_ub Ema_lo Ema_ub Emb_lo Emb_ub La_lo Lb_ub
      c1_lo c2_lo c3_lo c4_lo : ℝ)
    (ha12 : 1 / 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb32 : b ≤ 3 / 2) (hw : b - a ≤ 1 / 4)
    (hside : b ≤ 1 ∨ 1 ≤ a)
    (hEa0 : 0 ≤ Ea_lb) (hEb0 : 0 ≤ Eb_lb) (hEma0 : 0 ≤ Ema_lo) (hEmb0 : 0 ≤ Emb_lo)
    (hLa0 : 0 ≤ La_lo) (hLa32 : La_lo ≤ 3 / 2) (hLb0 : 0 ≤ Lb_ub) (_hLb32 : Lb_ub ≤ 3 / 2)
    (hEa_p1 : Ea_lb ≤ (1 + (a / 2) + (a / 2) ^ 2 / 2 + (a / 2) ^ 3 / 6 + (a / 2) ^ 4 / 24 +
      (a / 2) ^ 5 / 120 + (a / 2) ^ 6 / 720) ^ 2)
    (hEa_p2 : (1 + (a / 2) + (a / 2) ^ 2 / 2 + (a / 2) ^ 3 / 6 + (a / 2) ^ 4 / 24 +
      (a / 2) ^ 5 / 120 + (a / 2) ^ 6 / 720 + (a / 2) ^ 7 / 4410) ^ 2 ≤ Ea_ub)
    (hEb_p1 : Eb_lb ≤ (1 + (b / 2) + (b / 2) ^ 2 / 2 + (b / 2) ^ 3 / 6 + (b / 2) ^ 4 / 24 +
      (b / 2) ^ 5 / 120 + (b / 2) ^ 6 / 720) ^ 2)
    (hEb_p2 : (1 + (b / 2) + (b / 2) ^ 2 / 2 + (b / 2) ^ 3 / 6 + (b / 2) ^ 4 / 24 +
      (b / 2) ^ 5 / 120 + (b / 2) ^ 6 / 720 + (b / 2) ^ 7 / 4410) ^ 2 ≤ Eb_ub)
    (hEma1 : Ema_lo * Ea_ub ≤ 1) (hEma2 : 1 ≤ Ea_lb * Ema_ub)
    (hEmb1 : Emb_lo * Eb_ub ≤ 1) (hEmb2 : 1 ≤ Eb_lb * Emb_ub)
    (hLa_p : (1 + (La_lo / 2) + (La_lo / 2) ^ 2 / 2 + (La_lo / 2) ^ 3 / 6 + (La_lo / 2) ^ 4 / 24 +
      (La_lo / 2) ^ 5 / 120 + (La_lo / 2) ^ 6 / 720 + (La_lo / 2) ^ 7 / 4410) ^ 2 ≤
      (Ea_lb + Ema_lo) / 2)
    (hLb_p : (Eb_ub + Emb_ub) / 2 ≤ (1 + (Lb_ub / 2) + (Lb_ub / 2) ^ 2 / 2 + (Lb_ub / 2) ^ 3 / 6 +
      (Lb_ub / 2) ^ 4 / 24 + (Lb_ub / 2) ^ 5 / 120 + (Lb_ub / 2) ^ 6 / 720) ^ 2)
    (hB_nn : 0 ≤ (69314 / 100000 - 1 : ℝ) * Ea_ub + 2 - (69314 / 100000) * Ema_lo -
      2 * (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 + 2 * Ema_lo ^ 2 +
      3 * Ema_ub ^ 3 / 2 - 2 * Ema_lo ^ 4 + Ema_ub ^ 6 + 7 * Ema_ub ^ 7 / 3)
    (hC_np : (69314 / 100000 - 1 : ℝ) * Ea_ub * (55 / 100) +
      (69314 / 100000) * Ema_lo * (45 / 100) +
      (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 * (166 / 100) - 4 * Ema_lo ^ 2 -
      (9 / 2) * Ema_ub ^ 3 / 2 - 3 * Ema_ub ^ 6 - (49 / 2) * Ema_ub ^ 7 / 3 ≤ 0)
    (hc1_num : c1_lo ≤
      ((69314 / 100000 - 1 : ℝ) * Ea_ub + 2 * a - (1 + 69314 / 100000) +
        (69314 / 100000) * Ema_lo + (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 -
        Ema_ub ^ 3 / 2 + Ema_lo ^ 4 / 2 + Emb_lo ^ 5 / 6 - Ema_ub ^ 6 / 6 -
        Ema_ub ^ 7 / 3 + Emb_lo ^ 8 / 3) +
      ((69314 / 100000 - 1 : ℝ) * Ea_ub * (55 / 100) +
        (69314 / 100000) * Ema_lo * (45 / 100) +
        (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 * (166 / 100) - 4 * Ema_lo ^ 2 -
        (9 / 2) * Ema_ub ^ 3 / 2 - 3 * Ema_ub ^ 6 - (49 / 2) * Ema_ub ^ 7 / 3) * (b - a) ^ 2)
    (hc2_num : c2_lo ≤ min (a ^ 2 / 2 - a) (b ^ 2 / 2 - b) * Eb_ub + a * La_lo + a ^ 2 / 2 +
      (a + a ^ 2 / 2) * Emb_lo + (a * La_lo + a ^ 2 / 2) * Emb_lo ^ 2 -
      (13 / 18) * (Eb_ub + Ema_ub) * Lb_ub ^ 2 * (1 - Emb_lo))
    (hc2_np : c2_lo ≤ 0)
    (hc3_num : c3_lo ≤ (a ^ 3 / 6 - b ^ 2 / 2) * Eb_ub) (hc3_np : c3_lo ≤ 0)
    (hc4_num : c4_lo ≤ -(b ^ 3 / 6) * Eb_ub) (hc4_np : c4_lo ≤ 0)
    (hmargin : 0 < c1_lo + (1 / 12 : ℝ) * c2_lo + (1 / 144 : ℝ) * c3_lo +
      (1 / 1728 : ℝ) * c4_lo) :
    0 ≤ cfilHtilde r t := by
  have ht0 : 0 < t := by linarith only [ha12, hat]
  have ht1 : 1 / 2 ≤ t := by linarith only [ha12, hat]
  have ht2 : t ≤ 3 / 2 := by linarith only [htb, hb32]
  have hc_pos : 0 < Real.cosh t := Real.cosh_pos t
  set L := Real.log (Real.cosh t)
  have hL0 : 0 ≤ L := Real.log_nonneg (Real.one_le_cosh t)
  have hEEm : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hEm2 : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
    rw [show -2 * t = -t + -t by ring, Real.exp_add, sq]
  obtain ⟨hEa, hEb, hEma_bd, hEmb_bd, hLa_lo, hLb_ub⟩ :=
    cfil_low_exp_log_bounds ha12 hat htb hb32 hEa0 hEb0 hEma0 hEmb0 hLa0 hLa32 hLb0
      hEa_p1 hEa_p2 hEb_p1 hEb_p2 hEma1 hEma2 hEmb1 hEmb2 hLa_p hLb_p
  have hEt_ub : Real.exp t ≤ Eb_ub := (Real.exp_le_exp.mpr htb).trans hEb.2
  have hEmt_lo : Emb_lo ≤ Real.exp (-t) :=
    hEmb_bd.1.trans (Real.exp_le_exp.mpr (by linarith only [htb]))
  have hEmt_ub : Real.exp (-t) ≤ Ema_ub :=
    (Real.exp_le_exp.mpr (by linarith only [hat])).trans hEma_bd.2
  have hc1_lb := cfil_low_hc1_bound ha12 hat htb hw hEma0 hEmb0 hEa.2 hEma_bd hEmb_bd.1
    hB_nn hC_np hc1_num
  have hc2_lb := cfil_low_hc2_bound ha12 hat htb hb32 hside hEmb0 hLa0 hEt_ub hEmt_lo hEmt_ub
    hLa_lo hLb_ub hc2_num
  obtain ⟨hc3_lb, hc4_lb⟩ := cfil_low_hc34_bound ha12 hat htb hb32 hEt_ub hc3_num hc4_num
  set ε := r - 1 with hε_def
  have hε0 : 0 < ε := sub_pos.mpr hr1
  have hε1 : ε ≤ 1 / 12 := by linarith only [hε_def, hr_lo]
  have hε2 : ε ^ 2 ≤ 1 / 144 := by nlinarith only [hε0, hε1]
  have hε3 : ε ^ 3 ≤ 1 / 1728 := by nlinarith only [hε0, hε1, hε2]
  have hL_ub : L ≤ t - 31 / 100 := (mid_exp_bounds ht1 ht2).2.2.2.2
  have hL_le : L ≤ 6 / 5 := by linarith only [hL_ub, ht2]
  have hsum4 : 1 + ε * t + (ε * t) ^ 2 / 2 + (ε * t) ^ 3 / 6 ≤ Real.exp (ε * t) :=
    sum4_le_exp_low (mul_nonneg hε0.le ht0.le)
  have hcoshr_ub : (Real.cosh t) ^ r ≤
      (Real.exp t + Real.exp (-t)) / 2 * (1 + ε * L + (13 / 18) * ε ^ 2 * L ^ 2) := by
    rw [← Real.cosh_eq, show r = 1 + ε by linarith only [hε_def], Real.rpow_add hc_pos,
      Real.rpow_one, Real.rpow_def_of_pos hc_pos, mul_comm L ε]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    have hεL1 : ε * L ≤ 1 := (mul_le_mul hε1 hL_le hL0 (by norm_num)).trans (by norm_num)
    convert exp_le_quad_of_Icc_low (mul_nonneg hε0.le hL0) hεL1 using 1; ring
  have hert : Real.exp t * (1 + ε * t + (ε * t) ^ 2 / 2 + (ε * t) ^ 3 / 6) ≤ Real.exp (r * t) := by
    rw [show r * t = t + ε * t by linarith only [hε_def], Real.exp_add]
    exact mul_le_mul_of_nonneg_left hsum4 (Real.exp_pos t).le
  have h1mx : 1 - Real.exp (-(2 - r) * t) ≤
      1 - Real.exp (-t) * (1 + ε * t + (ε * t) ^ 2 / 2 + (ε * t) ^ 3 / 6) := by
    have heq : -(2 - r) * t = -t + ε * t := by linarith only [hε_def]
    rw [heq, Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_left hsum4 (Real.exp_pos (-t)).le]
  have h1mx_nn : 0 ≤ 1 - Real.exp (-(2 - r) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr_lo, ht0]))
  have hid := cfil_mid_poly1 ε t (Real.exp t) (Real.exp (-t)) L
  rw [hEEm, sub_self, zero_add] at hid
  have hinner_pos : 0 <
      ((t - 1) * Real.exp t + (Real.exp (-t)) ^ 2 -
        (1 + (Real.exp t + Real.exp (-t)) * L) * (1 - Real.exp (-t)) +
        (1 + Real.exp t + Real.exp (-t)) * t * Real.exp (-t)) +
      ε * ((t ^ 2 / 2 - t) * Real.exp t -
        (13 / 18) * (Real.exp t + Real.exp (-t)) * L ^ 2 * (1 - Real.exp (-t)) +
        (1 + (Real.exp t + Real.exp (-t)) * L) * t * Real.exp (-t) +
        (1 + Real.exp t + Real.exp (-t)) * (t ^ 2 / 2) * Real.exp (-t)) +
      ε ^ 2 * ((t ^ 3 / 6 - t ^ 2 / 2) * Real.exp t +
        (13 / 18) * (Real.exp t + Real.exp (-t)) * L ^ 2 * t * Real.exp (-t) +
        (1 + (Real.exp t + Real.exp (-t)) * L) * (t ^ 2 / 2) * Real.exp (-t) +
        (1 + Real.exp t + Real.exp (-t)) * (t ^ 3 / 6) * Real.exp (-t)) +
      ε ^ 3 * (-(t ^ 3 / 6) * Real.exp t +
        (13 / 18) * (Real.exp t + Real.exp (-t)) * L ^ 2 * (t ^ 2 / 2) * Real.exp (-t) +
        (1 + (Real.exp t + Real.exp (-t)) * L) * (t ^ 3 / 6) * Real.exp (-t)) +
      ε ^ 4 * ((13 / 18) * (Real.exp t + Real.exp (-t)) * L ^ 2 * (t ^ 3 / 6) *
        Real.exp (-t)) := by
    have hm1 : (1 / 12 : ℝ) * c2_lo ≤ ε * ((t ^ 2 / 2 - t) * Real.exp t -
        (13 / 18) * (Real.exp t + Real.exp (-t)) * L ^ 2 * (1 - Real.exp (-t)) +
        (1 + (Real.exp t + Real.exp (-t)) * L) * t * Real.exp (-t) +
        (1 + Real.exp t + Real.exp (-t)) * (t ^ 2 / 2) * Real.exp (-t)) :=
      (mul_le_mul_of_nonpos_right hε1 hc2_np).trans (mul_le_mul_of_nonneg_left hc2_lb hε0.le)
    have hm2 : (1 / 144 : ℝ) * c3_lo ≤
        ε ^ 2 * ((t ^ 3 / 6 - t ^ 2 / 2) * Real.exp t +
          (13 / 18) * (Real.exp t + Real.exp (-t)) * L ^ 2 * t * Real.exp (-t) +
          (1 + (Real.exp t + Real.exp (-t)) * L) * (t ^ 2 / 2) * Real.exp (-t) +
          (1 + Real.exp t + Real.exp (-t)) * (t ^ 3 / 6) * Real.exp (-t)) :=
      (mul_le_mul_of_nonpos_right hε2 hc3_np).trans (mul_le_mul_of_nonneg_left hc3_lb (sq_nonneg _))
    have hm3 : (1 / 1728 : ℝ) * c4_lo ≤
        ε ^ 3 * (-(t ^ 3 / 6) * Real.exp t +
          (13 / 18) * (Real.exp t + Real.exp (-t)) * L ^ 2 * (t ^ 2 / 2) * Real.exp (-t) +
          (1 + (Real.exp t + Real.exp (-t)) * L) * (t ^ 3 / 6) * Real.exp (-t)) :=
      (mul_le_mul_of_nonpos_right hε3 hc4_np).trans
        (mul_le_mul_of_nonneg_left hc4_lb (pow_nonneg hε0.le 3))
    have hm4 : 0 ≤ ε ^ 4 * ((13 / 18) * (Real.exp t + Real.exp (-t)) * L ^ 2 * (t ^ 3 / 6) *
        Real.exp (-t)) := by positivity
    linarith only [hc1_lb, hm1, hm2, hm3, hm4, hmargin]
  have hpoly_pos : 0 < (1 - ε) * (Real.exp t * (1 + ε * t + (ε * t) ^ 2 / 2 + (ε * t) ^ 3 / 6) -
      (Real.exp (-t)) ^ 2) -
      ((1 + ε) + 2 * ((Real.exp t + Real.exp (-t)) / 2) *
        (1 + ε * L + (13 / 18) * ε ^ 2 * L ^ 2)) *
        (1 - Real.exp (-t) * (1 + ε * t + (ε * t) ^ 2 / 2 + (ε * t) ^ 3 / 6)) := by
    rw [hid]; exact mul_pos hε0 hinner_pos
  rw [cfilHtilde_def]
  have hprod := mul_le_mul
    (show r + 2 * (Real.cosh t) ^ r ≤ (1 + ε) + 2 * ((Real.exp t + Real.exp (-t)) / 2) *
        (1 + ε * L + (13 / 18) * ε ^ 2 * L ^ 2) by linarith only [hε_def, hcoshr_ub])
    h1mx h1mx_nn (by positivity)
  have hert' : (1 - ε) * (Real.exp t * (1 + ε * t + (ε * t) ^ 2 / 2 + (ε * t) ^ 3 / 6)) ≤
      (1 - ε) * Real.exp (r * t) :=
    mul_le_mul_of_nonneg_left hert (by linarith only [hε1])
  rw [show 2 - r = 1 - ε by linarith only [hε_def]] at hprod
  rw [show 2 - r = 1 - ε by linarith only [hε_def], hEm2]
  linarith only [hert', hprod, hpoly_pos]

lemma cfilHtilde_nonneg_branch1 {r t : ℝ} (hr1 : 1 < r) (hr_lo : r ≤ 13 / 12)
    (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) : 0 ≤ cfilHtilde r t := by
  have step : ∀ (a b Ea_lb Ea_ub Eb_lb Eb_ub Ema_lo Ema_ub Emb_lo Emb_ub La_lo Lb_ub
      c1_lo c2_lo c3_lo c4_lo : ℝ), a ≤ t → t ≤ b →
      (1 / 2 ≤ a ∧ b ≤ 3 / 2 ∧ b - a ≤ 1 / 4 ∧ (b ≤ 1 ∨ 1 ≤ a) ∧
        0 ≤ Ea_lb ∧ 0 ≤ Eb_lb ∧ 0 ≤ Ema_lo ∧ 0 ≤ Emb_lo ∧
        0 ≤ La_lo ∧ La_lo ≤ 3 / 2 ∧ 0 ≤ Lb_ub ∧ Lb_ub ≤ 3 / 2 ∧
        Ea_lb ≤ (1 + (a / 2) + (a / 2) ^ 2 / 2 + (a / 2) ^ 3 / 6 + (a / 2) ^ 4 / 24 +
          (a / 2) ^ 5 / 120 + (a / 2) ^ 6 / 720) ^ 2 ∧
        (1 + (a / 2) + (a / 2) ^ 2 / 2 + (a / 2) ^ 3 / 6 + (a / 2) ^ 4 / 24 +
          (a / 2) ^ 5 / 120 + (a / 2) ^ 6 / 720 + (a / 2) ^ 7 / 4410) ^ 2 ≤ Ea_ub ∧
        Eb_lb ≤ (1 + (b / 2) + (b / 2) ^ 2 / 2 + (b / 2) ^ 3 / 6 + (b / 2) ^ 4 / 24 +
          (b / 2) ^ 5 / 120 + (b / 2) ^ 6 / 720) ^ 2 ∧
        (1 + (b / 2) + (b / 2) ^ 2 / 2 + (b / 2) ^ 3 / 6 + (b / 2) ^ 4 / 24 +
          (b / 2) ^ 5 / 120 + (b / 2) ^ 6 / 720 + (b / 2) ^ 7 / 4410) ^ 2 ≤ Eb_ub ∧
        Ema_lo * Ea_ub ≤ 1 ∧ 1 ≤ Ea_lb * Ema_ub ∧
        Emb_lo * Eb_ub ≤ 1 ∧ 1 ≤ Eb_lb * Emb_ub ∧
        (1 + (La_lo / 2) + (La_lo / 2) ^ 2 / 2 + (La_lo / 2) ^ 3 / 6 + (La_lo / 2) ^ 4 / 24 +
          (La_lo / 2) ^ 5 / 120 + (La_lo / 2) ^ 6 / 720 + (La_lo / 2) ^ 7 / 4410) ^ 2 ≤
          (Ea_lb + Ema_lo) / 2 ∧
        (Eb_ub + Emb_ub) / 2 ≤ (1 + (Lb_ub / 2) + (Lb_ub / 2) ^ 2 / 2 + (Lb_ub / 2) ^ 3 / 6 +
          (Lb_ub / 2) ^ 4 / 24 + (Lb_ub / 2) ^ 5 / 120 + (Lb_ub / 2) ^ 6 / 720) ^ 2 ∧
        0 ≤ (69314 / 100000 - 1 : ℝ) * Ea_ub + 2 - (69314 / 100000) * Ema_lo -
          2 * (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 + 2 * Ema_lo ^ 2 +
          3 * Ema_ub ^ 3 / 2 - 2 * Ema_lo ^ 4 + Ema_ub ^ 6 + 7 * Ema_ub ^ 7 / 3 ∧
        (69314 / 100000 - 1 : ℝ) * Ea_ub * (55 / 100) +
          (69314 / 100000) * Ema_lo * (45 / 100) +
          (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 * (166 / 100) - 4 * Ema_lo ^ 2 -
          (9 / 2) * Ema_ub ^ 3 / 2 - 3 * Ema_ub ^ 6 - (49 / 2) * Ema_ub ^ 7 / 3 ≤ 0 ∧
        c1_lo ≤
          ((69314 / 100000 - 1 : ℝ) * Ea_ub + 2 * a - (1 + 69314 / 100000) +
            (69314 / 100000) * Ema_lo + (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 -
            Ema_ub ^ 3 / 2 + Ema_lo ^ 4 / 2 + Emb_lo ^ 5 / 6 - Ema_ub ^ 6 / 6 -
            Ema_ub ^ 7 / 3 + Emb_lo ^ 8 / 3) +
          ((69314 / 100000 - 1 : ℝ) * Ea_ub * (55 / 100) +
            (69314 / 100000) * Ema_lo * (45 / 100) +
            (2 * a + 2 - 69314 / 100000) * Ema_lo ^ 2 * (166 / 100) - 4 * Ema_lo ^ 2 -
            (9 / 2) * Ema_ub ^ 3 / 2 - 3 * Ema_ub ^ 6 - (49 / 2) * Ema_ub ^ 7 / 3) * (b - a) ^ 2 ∧
        c2_lo ≤ min (a ^ 2 / 2 - a) (b ^ 2 / 2 - b) * Eb_ub + a * La_lo + a ^ 2 / 2 +
          (a + a ^ 2 / 2) * Emb_lo + (a * La_lo + a ^ 2 / 2) * Emb_lo ^ 2 -
          (13 / 18) * (Eb_ub + Ema_ub) * Lb_ub ^ 2 * (1 - Emb_lo) ∧
        c2_lo ≤ 0 ∧
        c3_lo ≤ (a ^ 3 / 6 - b ^ 2 / 2) * Eb_ub ∧ c3_lo ≤ 0 ∧
        c4_lo ≤ -(b ^ 3 / 6) * Eb_ub ∧ c4_lo ≤ 0 ∧
        0 < c1_lo + (1 / 12 : ℝ) * c2_lo + (1 / 144 : ℝ) * c3_lo + (1 / 1728 : ℝ) * c4_lo) →
      0 ≤ cfilHtilde r t := by
    intro a b Ea_lb Ea_ub Eb_lb Eb_ub Ema_lo Ema_ub Emb_lo Emb_ub La_lo Lb_ub
      c1_lo c2_lo c3_lo c4_lo hat htb
      ⟨ha12, hb32, hw, hside, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
    exact cfilHtilde_low_sub hr1 hr_lo a b Ea_lb Ea_ub Eb_lb Eb_ub Ema_lo Ema_ub Emb_lo Emb_ub
      La_lo Lb_ub c1_lo c2_lo c3_lo c4_lo ha12 hat htb hb32 hw hside h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  rcases le_or_gt t (9 / 16) with h1 | h1
  · exact step (1 / 2) (9 / 16) (1648 / 1000) (1649 / 1000) (1755 / 1000) (1756 / 1000)
      (606 / 1000) (607 / 1000) (569 / 1000) (570 / 1000) (119 / 1000) (152 / 1000)
      (146 / 10000) (-13 / 100) (-25 / 100) (-1 / 10) ht1 h1 (by norm_num)
  rcases le_or_gt t (5 / 8) with h2 | h2
  · exact step (9 / 16) (5 / 8) (1755 / 1000) (1756 / 1000) (1868 / 1000) (1869 / 1000)
      (569 / 1000) (570 / 1000) (535 / 1000) (536 / 1000) (150 / 1000) (185 / 1000)
      (287 / 10000) (-14 / 100) (-35 / 100) (-1 / 10) h1.le h2 (by norm_num)
  rcases le_or_gt t (3 / 4) with h3 | h3
  · exact step (5 / 8) (3 / 4) (1868 / 1000) (1869 / 1000) (2116 / 1000) (2118 / 1000)
      (535 / 1000) (536 / 1000) (472 / 1000) (473 / 1000) (183 / 1000) (259 / 1000)
      (371 / 10000) (-30 / 100) (-55 / 100) (-2 / 10) h2.le h3 (by norm_num)
  rcases le_or_gt t (7 / 8) with h4 | h4
  · exact step (3 / 4) (7 / 8) (2116 / 1000) (2118 / 1000) (2398 / 1000) (2399 / 1000)
      (472 / 1000) (473 / 1000) (416 / 1000) (418 / 1000) (257 / 1000) (343 / 1000)
      (741 / 10000) (-34 / 100) (-80 / 100) (-3 / 10) h3.le h4 (by norm_num)
  rcases le_or_gt t 1 with h5 | h5
  · exact step (7 / 8) 1 (2398 / 1000) (2399 / 1000) (2718 / 1000) (2719 / 1000)
      (416 / 1000) (418 / 1000) (367 / 1000) (368 / 1000) (341 / 1000) (435 / 1000)
      (1116 / 10000) (-40 / 100) (-11 / 10) (-5 / 10) h4.le h5 (by norm_num)
  rcases le_or_gt t (5 / 4) with h6 | h6
  · exact step 1 (5 / 4) (2718 / 1000) (2719 / 1000) (3490 / 1000) (3491 / 1000)
      (367 / 1000) (368 / 1000) (286 / 1000) (287 / 1000) (433 / 1000) (637 / 1000)
      (1391 / 10000) (-112 / 100) (-22 / 10) (-12 / 10) h5.le h6 (by norm_num)
  · exact step (5 / 4) (3 / 2) (3490 / 1000) (3491 / 1000) (4481 / 1000) (4482 / 1000)
      (286 / 1000) (287 / 1000) (223 / 1000) (224 / 1000) (635 / 1000) (856 / 1000)
      (2138 / 10000) (-196 / 100) (-36 / 10) (-26 / 10) h6.le ht2 (by norm_num)

end Papers.arxiv_2510_11443
