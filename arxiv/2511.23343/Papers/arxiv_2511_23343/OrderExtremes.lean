module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.EntireGrowthOrder
public import PaperLib.Dynamics.Complex.WanderingDomain
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Complex.SubharmonicGluing.Radial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2511_23343.ApproxMethod
import Papers.arxiv_2511_23343.LocalLemma
import Papers.arxiv_2511_23343.OrderExtremesAux
import Papers.arxiv_2511_23343.OrderExtremesEngine
import Papers.arxiv_2511_23343.OrderExtremesScale
import Papers.arxiv_2511_23343.Parameters
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Wandering Domains of Orders `0`, `ρ ≥ 1`, and `∞` (`arXiv:2511.23343v1`, Corollary)

Formalizes the extreme-order cases of the Corollary (`Boundaries_of_WD_v16.tex`, lines 98–99)
outside `(0, 1)`, constructing entire functions `f : ℂ → ℂ` of growth orders `0`, `ρ` (for every
`1 ≤ ρ`), and `⊤` admitting `U = Metric.ball 0 1` as a bounded simply connected wandering domain
with univalent iterates, proved under standard Lean axioms via `exists_wandering_of_radial_weight`.
-/

public section

namespace Papers.arxiv_2511_23343

open Complex Filter Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Laplacian Real Topology

/-! ### 1. Unit-Disc Simple Connectedness and Shared Scale Helpers -/

/-- The open unit disc `Metric.ball (0 : ℂ) 1` is simply connected. -/
theorem isSimplyConnected_unitBall : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
  @SimplyConnectedSpace.ofContractible _ _
    ((convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩)

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x :=
  (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
    (Real.sum_le_exp_of_nonneg hx (n + 1))

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_add_two_le {A : ℝ} (hA : 1 ≤ A) : Real.exp A + 2 ≤ Real.exp (A + 1) := by
  have := Real.exp_le_exp.mpr hA; rw [Real.exp_add]; nlinarith [Real.exp_one_gt_d9]

private lemma neg_one_le_log_of_ge_half {c : ℝ} (hc : 1 / 2 ≤ c) : -1 ≤ Real.log c := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < c))
  have : c⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  rw [Real.log_inv] at h; linarith

private lemma log_div_ge_half {x c : ℝ} (hx0 : 0 < x) (hx : 1000 < Real.log x)
    (hc0 : 0 < c) (hc : c ≤ 16) : Real.log x / 2 ≤ Real.log (x / c) := by
  rw [Real.log_div hx0.ne' hc0.ne']; linarith [Real.log_le_sub_one_of_pos hc0]

private lemma rpow_one_third_ge_of_cube_le {a x : ℝ} (ha : 0 ≤ a) (hx : a ^ 3 ≤ x) :
    a ≤ x ^ (1 / 3 : ℝ) := by
  have h1 := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast a 3, ← Real.rpow_mul ha] at h1; norm_num at h1; exact h1

private lemma pow_eq_exp_nat_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ n = Real.exp ((n : ℝ) * Real.log x) := by rw [Real.exp_nat_mul, Real.exp_log hx]

private lemma rpow_le_self_of_ge_one {x p : ℝ} (hx : 1 ≤ x) (hp : p ≤ 1) : x ^ p ≤ x := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hp

private lemma le_rpow_self_of_ge_one {x p : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ p) : x ≤ x ^ p := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hp

private lemma mvt_step_bound_two {φ : ℝ → ℝ} {R Q_R : ℝ} (hQ : 0 < Q_R)
    (hdiff : ∀ x ∈ Icc R (R + 1 / Q_R), DifferentiableAt ℝ φ x)
    (hder : ∀ x ∈ Icc R (R + 1 / Q_R), deriv φ x ≤ 2 * Q_R) : φ (R + 1 / Q_R) ≤ φ R + 2 := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ (lt_add_of_pos_right R (one_div_pos.mpr hQ))
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdiff x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  have h1 := hder ξ (Ioo_subset_Icc_self hξ)
  rw [hslope, show R + 1 / Q_R - R = 1 / Q_R by ring, div_le_iff₀ (one_div_pos.mpr hQ),
    mul_assoc, mul_one_div_cancel hQ.ne', mul_one] at h1; linarith

private lemma laplacian_congr_of_eventuallyEq {f g : ℂ → ℝ} {z : ℂ} (hfg : f =ᶠ[𝓝 z] g) :
    Δ f z = Δ g z := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hfg.fderiv.fderiv_eq]

private lemma norm_bounds_of_mem_ball_pm {τk r : ℝ} (hτ : 0 ≤ τk) {c z : ℂ}
    (hc : c ∈ ({(τk : ℂ), -(τk : ℂ)} : Set ℂ)) (hz : z ∈ ball c r) :
    τk - r < ‖z‖ ∧ ‖z‖ < τk + r := by
  have hcn : ‖c‖ = τk := by rcases hc with rfl | rfl <;> simp [hτ]
  have hd : ‖z - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
  have hlo := norm_sub_norm_le c z; rw [norm_sub_rev, hcn] at hlo
  have hhi := norm_le_norm_add_norm_sub' z c; rw [hcn] at hhi; exact ⟨by linarith, by linarith⟩

private lemma maxModulus_ge_of_neg_approx {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r v : ℝ}
    (hr : 0 < r) (hv : 1 ≤ v) (hclose : ‖f (-(r : ℂ)) - (v : ℂ)‖ < 1 / 2) :
    (1 / 2 : ℝ) * v ≤ Complex.maxModulus f r := by
  have hvn : ‖(v : ℂ)‖ = v := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have htri := norm_sub_norm_le (v : ℂ) (f (-(r : ℂ))); rw [norm_sub_rev, hvn] at htri
  have hnorm_neg : ‖-(r : ℂ)‖ = r := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact (by linarith : (1 / 2 : ℝ) * v ≤ ‖f (-(r : ℂ))‖).trans
    (by simpa only [hnorm_neg] using Complex.norm_le_maxModulus_self hf.continuous (-(r : ℂ)))

private lemma norm_real_exp_sq_le {a b x : ℝ} (hab : 2 * a ≤ b) :
    ‖((Real.exp a : ℝ) : ℂ)‖ ^ 2 ≤ (1 + x ^ 2) ^ 2 * Real.exp b := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  exact (Real.exp_le_exp.mpr (by simpa only [Nat.cast_ofNat] using hab)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [sq_nonneg x]))

/-! ### 2. Order `0` Wandering Domain -/

private lemma rpow_two_thirds_add_one_le {a : ℝ} (ha : 1 ≤ a) :
    (a + 1) ^ (2 / 3 : ℝ) ≤ a ^ (2 / 3 : ℝ) + 1 := by
  have ha0 : 0 < a := by linarith
  have ha23 : 1 ≤ a ^ (2 / 3 : ℝ) := Real.one_le_rpow ha (by norm_num)
  have ha43 : a ≤ a ^ (4 / 3 : ℝ) := le_rpow_self_of_ge_one ha (by norm_num)
  have hsq : (a ^ (2 / 3 : ℝ)) ^ (2 : ℕ) = a ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  have hcb : (a ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = a ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast]; norm_num
  have hcub : (a + 1) ^ (2 : ℕ) ≤ (a ^ (2 / 3 : ℝ) + 1) ^ (3 : ℕ) := by
    rw [show (a ^ (2 / 3 : ℝ) + 1) ^ (3 : ℕ) = (a ^ (2 / 3 : ℝ)) ^ (3 : ℕ) +
      3 * (a ^ (2 / 3 : ℝ)) ^ (2 : ℕ) + 3 * a ^ (2 / 3 : ℝ) + 1 by ring, hcb, hsq]; nlinarith
  have h1 := Real.rpow_le_rpow (by positivity) hcub (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast (a + 1), ← Real.rpow_mul (by linarith),
    ← Real.rpow_natCast (a ^ (2 / 3 : ℝ) + 1), ← Real.rpow_mul (by linarith)] at h1
  norm_num at h1; exact h1

private lemma orderZero_g_props :
    let g : ℝ → ℝ := fun s ↦ Real.exp (s ^ (2 / 3 : ℝ))
    let g' : ℝ → ℝ := fun s ↦ (2 / 3 : ℝ) * s ^ (-(1 / 3 : ℝ)) * Real.exp (s ^ (2 / 3 : ℝ))
    let g'' : ℝ → ℝ := fun s ↦
      (2 / 9 : ℝ) * s ^ (-(4 / 3 : ℝ)) * (2 * s ^ (2 / 3 : ℝ) - 1) * Real.exp (s ^ (2 / 3 : ℝ))
    (∀ s > 0, HasDerivAt g (g' s) s) ∧ (∀ s > 0, HasDerivAt g' (g'' s) s) ∧
    MonotoneOn g' (Ici 8) ∧ ConvexOn ℝ univ (fun s ↦ g (max 8 s)) ∧ ContDiffOn ℝ 2 g (Ioi 0) := by
  intro g g' g''
  have hg_d : ∀ s > 0, HasDerivAt g (g' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) ((2 / 3 : ℝ) * s ^ (2 / 3 - 1 : ℝ)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    convert h1.exp using 1; dsimp [g']; rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num]; ring
  have hg'_d : ∀ s > 0, HasDerivAt g' (g'' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ)))
        (-(1 / 3 : ℝ) * s ^ (-(1 / 3 : ℝ) - 1)) s := Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    convert (h1.const_mul (2 / 3 : ℝ)).mul (hg_d s hs) using 1
    dsimp [g, g', g'']
    have hpow : s ^ (-(1 / 3 : ℝ)) * s ^ (-(1 / 3 : ℝ)) = s ^ (-(4 / 3 : ℝ)) * s ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num
    rw [show -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) by norm_num]
    linear_combination -(4 / 9 : ℝ) * Real.exp (s ^ (2 / 3 : ℝ)) * hpow
  have hg'_mono : MonotoneOn g' (Ici 8) := monotoneOn_of_deriv_nonneg (convex_Ici 8)
    (fun s hs ↦ (hg'_d s (by linarith [mem_Ici.mp hs])).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hg'_d s (by linarith [mem_Ici.mp (interior_subset hs)])).differentiableAt
      |>.differentiableWithinAt)
    (fun s hs ↦ by
      have hmem := interior_subset hs
      have hs0 : 0 < s := by linarith [mem_Ici.mp hmem]
      rw [(hg'_d s hs0).deriv]; dsimp [g'']
      have : 1 ≤ s ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith [mem_Ici.mp hmem]) (by norm_num)
      have : 0 ≤ 2 * s ^ (2 / 3 : ℝ) - 1 := by linarith
      positivity)
  have hg_mono : MonotoneOn g (Ici 8) := fun a ha _ _ hab ↦
    Real.exp_le_exp.mpr (Real.rpow_le_rpow (by linarith [mem_Ici.mp ha]) hab (by norm_num))
  have hg_conv : ConvexOn ℝ (Ici 8) g :=
    (hg'_mono.mono interior_subset |>.congr fun s hs ↦
      (hg_d s (by linarith [mem_Ici.mp (interior_subset hs)])).deriv.symm).convexOn_of_deriv
      (convex_Ici 8)
      (fun s hs ↦ (hg_d s (by linarith [mem_Ici.mp hs])).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_d s (by linarith [mem_Ici.mp (interior_subset hs)])).differentiableAt
        |>.differentiableWithinAt)
  have hmax_conv : ConvexOn ℝ univ (fun s ↦ g (max 8 s)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hmax_le : max 8 (a * x + b * y) ≤ a * max 8 x + b * max 8 y := max_le
      (by nlinarith [le_max_left 8 x, le_max_left 8 y])
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
    exact (hg_mono (le_max_left _ _) ((le_max_left _ _).trans hmax_le)
      (by simpa only [smul_eq_mul] using hmax_le)).trans
      (hg_conv.2 (le_max_left _ _) (le_max_left _ _) ha hb hab)
  exact ⟨hg_d, hg'_d, hg'_mono, hmax_conv, Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_id.rpow_const_of_ne fun s hs ↦ (mem_Ioi.mp hs).ne')⟩

private lemma orderZero_laplacian_ball {τk : ℝ} (hτk : 1000 < τk) (hLk : 1000 < Real.log τk)
    {c : ℂ} (hc : c ∈ ({(τk : ℂ), -(τk : ℂ)} : Set ℂ)) :
    let φ : ℝ → ℝ := fun r ↦ Real.exp ((max 8 (Real.log r)) ^ (2 / 3 : ℝ))
    ContDiffOn ℝ 2 (fun z : ℂ ↦ φ ‖z‖) (ball c (τk / 4)) ∧
      ∀ z ∈ ball c (τk / 4),
        Real.exp (Real.log (3 / 4 * τk) ^ (2 / 3 : ℝ)) / (16 * τk ^ 2 * Real.log τk ^ (2 / 3 : ℝ)) ≤
          Δ (fun z : ℂ ↦ φ ‖z‖) z := by
  intro φ; let g : ℝ → ℝ := fun s ↦ Real.exp (s ^ (2 / 3 : ℝ))
  obtain ⟨hg_d, hg'_d, _, _, hg_c2⟩ := orderZero_g_props
  have hlog34_ge : Real.log τk - 1 ≤ Real.log (3 / 4 * τk) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [neg_one_le_log_of_ge_half (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
  have hnb : ∀ z ∈ ball c (τk / 4), 3 / 4 * τk < ‖z‖ ∧ ‖z‖ < 5 / 4 * τk := fun z hz ↦ by
    have h := norm_bounds_of_mem_ball_pm (by linarith) hc hz; exact ⟨by linarith, by linarith⟩
  have heq : ∀ z ∈ ball c (τk / 4), φ ‖z‖ = g (Real.log ‖z‖) := fun z hz ↦ by
    have hlog : 8 ≤ Real.log ‖z‖ := by linarith [Real.log_lt_log (by linarith) (hnb z hz).1]
    simp [φ, g, max_eq_right hlog]
  have hc2 : ContDiffOn ℝ 2 (fun w : ℂ ↦ g (Real.log ‖w‖)) (ball c (τk / 4)) := fun z hz ↦ by
    have hzn : 0 < ‖z‖ := by linarith [(hnb z hz).1]
    have hlogz : 0 < Real.log ‖z‖ := by linarith [Real.log_lt_log (by linarith) (hnb z hz).1]
    exact ((hg_c2.contDiffAt (Ioi_mem_nhds hlogz)).comp z
      ((Real.contDiffAt_log.mpr hzn.ne').comp z
        (contDiffAt_id.norm ℝ (norm_ne_zero_iff.mp hzn.ne')))).contDiffWithinAt
  refine ⟨hc2.congr heq, fun z hz ↦ ?_⟩
  have ⟨hzn_lo, hzn_hi⟩ := hnb z hz
  have hzn_pos : 0 < ‖z‖ := by linarith
  set s := Real.log ‖z‖
  have hs_lo : Real.log (3 / 4 * τk) ≤ s := Real.log_le_log (by linarith) hzn_lo.le
  have hs_pos : 0 < s := by linarith
  have hs_hi : s ≤ 10 / 9 * Real.log τk := by
    have h1 := Real.log_le_log hzn_pos hzn_hi.le
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  rw [laplacian_congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq),
    Complex.laplacian_comp_log_norm_complex_eq
      (hg_c2.contDiffAt (Ioi_mem_nhds hs_pos)) (norm_ne_zero_iff.mp hzn_pos.ne')]
  have hdg : deriv g =ᶠ[𝓝 s] fun t ↦
      (2 / 3 : ℝ) * t ^ (-(1 / 3 : ℝ)) * Real.exp (t ^ (2 / 3 : ℝ)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs_pos) fun t ht ↦ (hg_d t ht).deriv
  rw [hdg.deriv_eq, (hg'_d s hs_pos).deriv]
  have hs23_ge1 : 1 ≤ s ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hnum_ge : (2 / 9 : ℝ) * s ^ (-(2 / 3 : ℝ)) * Real.exp (s ^ (2 / 3 : ℝ)) ≤
      (2 / 9 : ℝ) * s ^ (-(4 / 3 : ℝ)) * (2 * s ^ (2 / 3 : ℝ) - 1) *
        Real.exp (s ^ (2 / 3 : ℝ)) := by
    have hpow : s ^ (-(4 / 3 : ℝ)) * s ^ (2 / 3 : ℝ) = s ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hs_pos]; norm_num
    rw [← hpow, show (2 / 9 : ℝ) * (s ^ (-(4 / 3 : ℝ)) * s ^ (2 / 3 : ℝ)) *
      Real.exp (s ^ (2 / 3 : ℝ)) = (2 / 9 : ℝ) * s ^ (-(4 / 3 : ℝ)) * s ^ (2 / 3 : ℝ) *
      Real.exp (s ^ (2 / 3 : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.exp_pos _).le
  have hden_s : s ^ (2 / 3 : ℝ) ≤ (10 / 9 : ℝ) * Real.log τk ^ (2 / 3 : ℝ) := by
    have h1 := Real.rpow_le_rpow hs_pos.le hs_hi (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (rpow_le_self_of_ge_one (by norm_num) (by norm_num)) (by positivity))
  have hinv_s : (9 / 10 : ℝ) / Real.log τk ^ (2 / 3 : ℝ) ≤ s ^ (-(2 / 3 : ℝ)) := by
    rw [Real.rpow_neg hs_pos.le, ← one_div,
      div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hs_pos _)]; linarith
  have hstep1 : (1 / 5 : ℝ) * Real.exp (Real.log (3 / 4 * τk) ^ (2 / 3 : ℝ)) /
      Real.log τk ^ (2 / 3 : ℝ) ≤
      (2 / 9 : ℝ) * s ^ (-(2 / 3 : ℝ)) * Real.exp (s ^ (2 / 3 : ℝ)) := by
    have hexp_ge := Real.exp_le_exp.mpr
      (Real.rpow_le_rpow (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 / 4 * τk)) hs_lo
        (by norm_num : (0 : ℝ) ≤ 2 / 3))
    calc _ = (2 / 9 : ℝ) * ((9 / 10 : ℝ) / Real.log τk ^ (2 / 3 : ℝ)) *
          Real.exp (Real.log (3 / 4 * τk) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hinv_s (by norm_num)) hexp_ge
          (Real.exp_pos _).le (by positivity)
  have hsq_z : ‖z‖ ^ 2 ≤ (25 / 16 : ℝ) * τk ^ 2 := by
    have := pow_le_pow_left₀ hzn_pos.le hzn_hi.le 2; linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hnum_ge (sq_nonneg _))
  calc _ ≤ ((1 / 5 : ℝ) * Real.exp (Real.log (3 / 4 * τk) ^ (2 / 3 : ℝ)) /
          Real.log τk ^ (2 / 3 : ℝ)) / ((25 / 16 : ℝ) * τk ^ 2) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < Real.exp (Real.log (3 / 4 * τk) ^ (2 / 3 : ℝ)) *
            (τk ^ 2 * Real.log τk ^ (2 / 3 : ℝ)) := by positivity
        nlinarith
    _ ≤ _ := div_le_div₀ (by positivity) hstep1 (sq_pos_of_pos hzn_pos) hsq_z

private lemma orderZero_growthOrder_eq_zero {M : ℕ} (hM4 : 4 ≤ M) {K_stage : ℝ} (hK : 1 ≤ K_stage)
    {R_split : ℕ → ℝ} {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hL1000 : ∀ k ≥ 1, 1000 < Real.log (doubleExpScaleSeq M k)) (hRpos : ∀ k ≥ 1, 0 < R_split k)
    (hlog_R_split : ∀ k ≥ 1, Real.log (doubleExpScaleSeq M k) / 2 ≤ Real.log (R_split k))
    (hI_bd : ∀ k ≥ 1, stageIseq K_stage (doubleExpScaleSeq M) (fun _ ↦ 1) k ≤
      Real.exp (3 * Real.log (doubleExpScaleSeq M k) ^ 2))
    (hf_ann : ∀ k ≥ 2, ∀ z : ℂ, 2 * doubleExpScaleSeq M (k - 1) ≤ ‖z‖ →
      ‖z‖ ≤ 2 * doubleExpScaleSeq M k →
      (‖z‖ ≤ R_split k → ‖f z‖ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * 1 *
          stageIseq K_stage (doubleExpScaleSeq M) (fun _ ↦ 1) (k - 1) *
          Real.exp (2⁻¹ * Real.exp (max 8 (Real.log ‖z‖) ^ (2 / 3 : ℝ))) + 2) ∧
      (R_split k ≤ ‖z‖ → ‖f z‖ ≤ Real.exp 1 * (2 + 2 * (2 * doubleExpScaleSeq M k) ^ 2) * 1 *
          stageIseq K_stage (doubleExpScaleSeq M) (fun _ ↦ 1) k *
          Real.exp (2⁻¹ * Real.exp (max 8 (Real.log (2 * doubleExpScaleSeq M k)) ^ (2 / 3 : ℝ))) +
          1)) :
    Complex.exactGrowthOrder f = 0 := by
  have hτ := doubleExp_isCollarScaleSeq hM4
  have hI_nn : ∀ m, 0 ≤ stageIseq K_stage (doubleExpScaleSeq M) (fun _ ↦ 1) m := fun m ↦ by
    linarith [one_le_stageIseq (τ := doubleExpScaleSeq M) (Q := fun _ ↦ 1) hK (fun _ _ ↦ le_rfl) m]
  refine Complex.exactGrowthOrder_eq_zero_of_eventually_maxModulus_le hf_diff fun ε hε ↦ ?_
  refine Filter.eventually_atTop.mpr ⟨max (2 * doubleExpScaleSeq M 1 + 10)
    (Real.exp (max (max 10 (360 / ε ^ 3)) (max (2 * Real.log 2 / ε) ((6 / ε) ^ 3)))),
    fun r hr ↦ ?_⟩
  simp only [max_le_iff] at hr
  have hr_gt_tau : 2 * doubleExpScaleSeq M 1 < r := by linarith
  have hr_pos : 0 < r := by linarith [collar_seq_tau_gt_thousand hτ le_rfl]
  have hlogr := (Real.le_log_iff_exp_le hr_pos).mpr hr.2; simp only [max_le_iff] at hlogr
  obtain ⟨⟨hlogr10, hlog360⟩, ⟨hlog2ε, hlog6ε⟩⟩ := hlogr
  obtain ⟨k, hk2, hk_lo, hk_hi⟩ := exists_bracket_doubleExp hr_gt_tau
  have hcomb : ∀ {u B : ℝ}, 10 ≤ u → 8 ≤ Real.log u → Real.log u ≤ 3 * Real.log r →
      0 ≤ B → B ≤ Real.exp (12 * Real.log r ^ 2) →
      Real.exp 1 * (2 + 2 * u ^ 2) * 1 * B *
        Real.exp (2⁻¹ * Real.exp (max 8 (Real.log u) ^ (2 / 3 : ℝ))) + 2 ≤
      Real.exp (30 * Real.log r ^ 2 + Real.exp ((3 * Real.log r) ^ (2 / 3 : ℝ))) :=
    fun {u B} hu hlu_lo hlu_hi hB0 hB_le ↦ by
      have hpre : Real.exp 1 * (2 + 2 * u ^ 2) * 1 ≤ Real.exp (12 * Real.log r) := by
        rw [mul_one]
        have hu2 : 100 ≤ u ^ 2 := by nlinarith
        have hu4 : Real.exp 1 * (2 + 2 * u ^ 2) ≤ u ^ 4 := by
          have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
          nlinarith [Real.exp_one_lt_d9]
        exact (hu4.trans_eq (pow_eq_exp_nat_mul_log (by linarith) 4)).trans
          (Real.exp_le_exp.mpr (by norm_num; linarith))
      have hφu : Real.exp (max 8 (Real.log u) ^ (2 / 3 : ℝ)) ≤
          Real.exp ((3 * Real.log r) ^ (2 / 3 : ℝ)) := by
        rw [max_eq_right hlu_lo]
        exact Real.exp_le_exp.mpr (Real.rpow_le_rpow (by linarith) hlu_hi (by norm_num))
      have hprod : Real.exp 1 * (2 + 2 * u ^ 2) * 1 * B *
          Real.exp (2⁻¹ * Real.exp (max 8 (Real.log u) ^ (2 / 3 : ℝ))) ≤
          Real.exp (12 * Real.log r + 12 * Real.log r ^ 2 +
            2⁻¹ * Real.exp ((3 * Real.log r) ^ (2 / 3 : ℝ))) := by
        calc _ ≤ Real.exp (12 * Real.log r) * Real.exp (12 * Real.log r ^ 2) *
              Real.exp (2⁻¹ * Real.exp ((3 * Real.log r) ^ (2 / 3 : ℝ))) :=
            mul_le_mul (mul_le_mul hpre hB_le hB0 (by positivity))
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
      have hE3 : 0 < Real.exp ((3 * Real.log r) ^ (2 / 3 : ℝ)) := Real.exp_pos _
      refine (add_le_add hprod le_rfl).trans
        ((exp_add_two_le (by nlinarith only [hlogr10, hE3])).trans (Real.exp_le_exp.mpr ?_))
      have hlog_sq_ge : 10 * Real.log r ≤ Real.log r ^ 2 := by nlinarith only [hlogr10]
      nlinarith only [hlogr10, hlog_sq_ge, hE3]
  have hM_le : Complex.maxModulus f r ≤
      Real.exp (30 * Real.log r ^ 2 + Real.exp ((3 * Real.log r) ^ (2 / 3 : ℝ))) := by
    refine (Complex.maxModulus_le_iff hf_diff.continuous hr_pos.le).mpr fun z hz ↦ ?_
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hann := hf_ann k hk2 z (by linarith) (by linarith)
    by_cases hsp : r ≤ R_split k
    · have h1 := hann.1 (by linarith); rw [hzn] at h1
      have hτp_gt := collar_seq_tau_gt_thousand hτ (show 1 ≤ k - 1 by omega)
      have hLp := Real.log_le_log (by linarith) (by linarith : doubleExpScaleSeq M (k - 1) ≤ r)
      have hIp : stageIseq K_stage (doubleExpScaleSeq M) (fun _ ↦ 1) (k - 1) ≤
          Real.exp (12 * Real.log r ^ 2) :=
        (hI_bd (k - 1) (by omega)).trans (Real.exp_le_exp.mpr (by
          have h0 : 0 ≤ Real.log (doubleExpScaleSeq M (k - 1)) := by
            linarith [hL1000 (k - 1) (by omega)]
          nlinarith [pow_le_pow_left₀ h0 hLp 2]))
      have hr10 : 10 ≤ r := by linarith [Real.add_one_le_exp (Real.log r), Real.exp_log hr_pos]
      exact h1.trans (hcomb hr10 (by linarith) (by linarith) (hI_nn _) hIp)
    · have h1 := hann.2 (by linarith)
      have hτk_gt := collar_seq_tau_gt_thousand hτ (show 1 ≤ k by omega)
      have hLk_le : Real.log (doubleExpScaleSeq M k) ≤ 2 * Real.log r := by
        linarith [hlog_R_split k (by omega),
          Real.log_le_log (hRpos k (by omega)) (by linarith : _ ≤ r)]
      have hlog2τ : Real.log (2 * doubleExpScaleSeq M k) ≤ 3 * Real.log r := by
        rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_le_sub_one_of_pos two_pos]
      have hlog2τ_ge : 8 ≤ Real.log (2 * doubleExpScaleSeq M k) := by
        rw [Real.log_mul two_ne_zero (by linarith)]
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), hL1000 k (by omega)]
      have hIk : stageIseq K_stage (doubleExpScaleSeq M) (fun _ ↦ 1) k ≤
          Real.exp (12 * Real.log r ^ 2) := (hI_bd k (by omega)).trans (Real.exp_le_exp.mpr (by
        have h0 : 0 ≤ Real.log (doubleExpScaleSeq M k) := by linarith [hL1000 k (by omega)]
        have := pow_le_pow_left₀ h0 hLk_le 2; linarith))
      exact (by linarith only [h1] : ‖f z‖ ≤ _ + 2).trans
        (hcomb (by linarith) hlog2τ_ge hlog2τ (hI_nn _) hIk)
  refine hM_le.trans (Real.exp_le_exp.mpr ?_)
  have hrε : Real.exp (ε * Real.log r) = r ^ ε := by rw [Real.rpow_def_of_pos hr_pos, mul_comm]
  have hpart1 : 30 * Real.log r ^ 2 ≤ r ^ ε / 2 := by
    have h3 := pow_div_factorial_le_exp (show 0 ≤ ε * Real.log r by positivity) 3
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial], hrε] at h3
    have h1 : 360 ≤ ε ^ 3 * Real.log r := by rw [div_le_iff₀ (by positivity)] at hlog360; linarith
    have h2 : 60 * Real.log r ^ 2 ≤ (ε * Real.log r) ^ 3 / 6 := by
      rw [le_div_iff₀ (by norm_num), mul_pow]; nlinarith
    linarith
  have hpart2 : Real.exp ((3 * Real.log r) ^ (2 / 3 : ℝ)) ≤ r ^ ε / 2 := by
    have h13 := rpow_one_third_ge_of_cube_le (a := 6 / ε) (by positivity) hlog6ε
    have h3le : (3 * Real.log r) ^ (2 / 3 : ℝ) ≤ (ε / 2) * Real.log r := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      have h323 : (3 : ℝ) ^ (2 / 3 : ℝ) ≤ 3 := rpow_le_self_of_ge_one (by norm_num) (by norm_num)
      have h2 : 6 ≤ ε * Real.log r ^ (1 / 3 : ℝ) := by rw [div_le_iff₀ hε] at h13; linarith
      have hmul := mul_le_mul_of_nonneg_right h2
        (Real.rpow_nonneg (by linarith : 0 ≤ Real.log r) (2 / 3 : ℝ))
      rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < Real.log r)] at hmul; norm_num at hmul
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ Real.log r) (2 / 3 : ℝ)]
    have hlog2 : Real.log 2 ≤ (ε / 2) * Real.log r := by rw [div_le_iff₀ hε] at hlog2ε; linarith
    have hexp := Real.exp_le_exp.mpr (show (3 * Real.log r) ^ (2 / 3 : ℝ) ≤
      ε * Real.log r - Real.log 2 by linarith)
    rwa [Real.exp_sub, Real.exp_log two_pos, hrε] at hexp
  linarith

/-- **Corollary (order `0`):** There exists an entire function `f : ℂ → ℂ` of growth order `0`
admitting a bounded simply connected wandering domain `U` on which all iterates `f^[n]` are
injective. -/
theorem exists_order_zero_wandering_domain :
    ∃ (f : ℂ → ℂ) (U : Set ℂ), Differentiable ℂ f ∧ Complex.exactGrowthOrder f = 0 ∧
      IsOpen U ∧ Bornology.IsBounded U ∧ IsSimplyConnected U ∧
      Dynamics.DisjointIterateWanderingDomain f U ∧ ∀ n : ℕ, Set.InjOn (f^[n]) U := by
  obtain ⟨T_stage, _, K_stage, hK_ge1, h_engine⟩ := exists_wandering_of_radial_weight
  set fac21 : ℝ := (Nat.factorial 21 : ℝ) with hfac21_def
  have hfac21_pos : 0 < fac21 := by rw [hfac21_def]; positivity
  obtain ⟨M, hM4, hLT, hL2K, hL1000, hL_punc, hL_D, _⟩ := exists_doubleExp_ge6
    T_stage (2 * K_stage) 1000 ((20000 : ℝ) ^ 3) ((2 : ℝ) ^ 14 * fac21 * (21 * localConstD)) 0
  let τ : ℕ → ℝ := doubleExpScaleSeq M; have hτ := doubleExp_isCollarScaleSeq hM4
  have hT1 : T_stage < τ 1 := (hLT 1 le_rfl).trans_le (doubleExp_basic hM4 le_rfl).2.2.2.1
  let g : ℝ → ℝ := fun s ↦ Real.exp (s ^ (2 / 3 : ℝ))
  let g' : ℝ → ℝ := fun s ↦ (2 / 3 : ℝ) * s ^ (-(1 / 3 : ℝ)) * Real.exp (s ^ (2 / 3 : ℝ))
  let φ : ℝ → ℝ := fun r ↦ Real.exp ((max 8 (Real.log r)) ^ (2 / 3 : ℝ))
  let r_p : ℕ → ℝ := fun k ↦ τ k / 4
  let m_p : ℕ → ℝ := fun k ↦ Real.exp ((Real.log ((3 / 4 : ℝ) * τ k)) ^ (2 / 3 : ℝ)) /
    (16 * τ k ^ 2 * Real.log (τ k) ^ (2 / 3 : ℝ))
  let R_split : ℕ → ℝ := fun k ↦ τ k / Real.exp (6 * Real.log (τ k) ^ (1 / 3 : ℝ))
  let D_p : ℕ → ℝ := fun k ↦ Real.exp ((Real.log (τ k / 4)) ^ (2 / 3 : ℝ))
  obtain ⟨hg_d, _, hg'_mono8, hmax_conv, _⟩ := orderZero_g_props
  have hτ1_gt : 1000 < τ 1 := collar_seq_tau_gt_thousand hτ le_rfl
  have hτ1_log4 : 8 ≤ Real.log (τ 1 / 4) := by
    have := log_div_ge_half (by linarith) (hL1000 1 le_rfl)
      (by norm_num : (0 : ℝ) < 4) (by norm_num)
    linarith [hL1000 1 le_rfl]
  have hφ_cont : Continuous (fun z : ℂ ↦ φ ‖z‖) := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : ‖z‖ < Real.exp 8
    · refine (continuousAt_const (y := Real.exp ((8 : ℝ) ^ (2 / 3 : ℝ)))).congr ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
      have hlog : Real.log ‖w‖ ≤ 8 := by
        by_cases hw0 : w = 0
        · simp [hw0]
        · exact ((Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hw0)).mpr (mem_ball_zero_iff.mp hw)).le
      simp [φ, max_eq_left hlog]
    · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [Real.exp_pos 8, not_lt.mp hz])
      exact Real.continuous_exp.continuousAt.comp
        ((continuousAt_id.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3))).comp
          (continuousAt_const.max ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz0)).comp
            continuous_norm.continuousAt)))
  have hφ_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (φ ‖z‖ : EReal)) Set.univ := by
    refine Complex.isPlurisubharmonicOn_of_continuousOn_sdiff_singleton isOpen_univ
      hφ_cont.continuousOn (z₀ := (0 : ℂ)) ?_
    rw [← Set.compl_eq_univ_sdiff]
    exact Complex.isPlurisubharmonicOn_comp_log_norm_of_convexOn_univ hmax_conv
  have hφ_log : ∀ r : ℝ, τ 1 / 4 ≤ r → φ r = g (Real.log r) := fun r hr ↦ by
    simp [φ, g, max_eq_right (hτ1_log4.trans (Real.log_le_log (by linarith) hr))]
  have hφ_step : ∀ R ≥ 2 * τ 1, φ (R + 1 / 1) ≤ φ R + 2 := fun R hR ↦ by
    have hlogR : 8 ≤ Real.log R := hτ1_log4.trans (Real.log_le_log (by linarith) (by linarith))
    have hdiff : ∀ x ∈ Icc R (R + 1 / 1), HasDerivAt φ (g' (Real.log x) / x) x := fun x hx ↦ by
      have hev : φ =ᶠ[𝓝 x] fun t ↦ g (Real.log t) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (show τ 1 / 4 < x by linarith [hx.1]))
          fun t ht ↦ hφ_log t ht.le
      have hlogx : 0 < Real.log x := by linarith [hlogR.trans (Real.log_le_log (by linarith) hx.1)]
      have hcomp := (hg_d (Real.log x) hlogx).comp x (Real.hasDerivAt_log (by linarith [hx.1]))
      rw [← div_eq_mul_inv] at hcomp; exact hcomp.congr_of_eventuallyEq hev
    exact mvt_step_bound_two one_pos (fun x hx ↦ (hdiff x hx).differentiableAt) fun x hx ↦ by
      rw [(hdiff x hx).deriv]; dsimp [g']
      have hx_pos : 0 < x := by linarith [hx.1]
      have hlogx : 8 ≤ Real.log x := hlogR.trans (Real.log_le_log (by linarith) hx.1)
      have h1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ Real.log x)
        (by norm_num : -(1 / 3 : ℝ) ≤ 0)
      have h2 : Real.exp (Real.log x ^ (2 / 3 : ℝ)) ≤ x :=
        (Real.exp_le_exp.mpr (rpow_le_self_of_ge_one (by linarith) (by norm_num))).trans_eq
          (Real.exp_log hx_pos)
      rw [div_le_iff₀ hx_pos]; nlinarith [Real.exp_pos (Real.log x ^ (2 / 3 : ℝ))]
  have hlog_R_split : ∀ k ≥ 1, Real.log (τ k) / 2 ≤ Real.log (R_split k) ∧
      Real.log (R_split k) = Real.log (τ k) - 6 * Real.log (τ k) ^ (1 / 3 : ℝ) := fun k hk ↦ by
    have hLk : 1000 < Real.log (τ k) := hL1000 k hk
    have heq : Real.log (R_split k) = Real.log (τ k) - 6 * Real.log (τ k) ^ (1 / 3 : ℝ) := by
      dsimp [R_split]
      rw [Real.log_div ((Real.exp_pos _).trans (collar_seq_tau_gt hτ hk)).ne' (Real.exp_pos _).ne',
        Real.log_exp]
    have hL2 : (12 : ℝ) ^ 3 ≤ Real.log (τ k) ^ 2 := by nlinarith
    have h2 := Real.rpow_le_rpow (by positivity) (by nlinarith : (12 : ℝ) ^ 3 * Real.log (τ k) ≤
      Real.log (τ k) ^ 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast (12 : ℝ),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (Real.log (τ k)),
      ← Real.rpow_mul (by linarith)] at h2; norm_num at h2
    exact ⟨by linarith, heq⟩
  have hI_bd : ∀ k ≥ 1, stageIseq K_stage τ (fun _ ↦ 1) k ≤
      Real.exp (3 * Real.log (τ k) ^ 2) := fun k hk ↦ by
    have hτk_gt := collar_seq_tau_gt_thousand hτ hk
    have h2K : 2 * K_stage ≤ τ k := (hL2K k hk).le.trans (doubleExp_basic hM4 hk).2.2.2.1
    refine stageIseq_le_exp hK_ge1 hM4 (fun _ _ ↦ le_rfl) monotoneOn_const hk (by norm_num)
      ((doubleExp_basic hM4 hk).2.1.trans (doubleExp_basic hM4 hk).2.2.1) ?_
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_right h2K (sq_nonneg _)).trans_eq (by
      rw [show τ k * τ k ^ 2 = τ k ^ 3 by ring]
      simpa only [Nat.cast_ofNat] using pow_eq_exp_nat_mul_log (by linarith) 3)
  have hR_le_hun : ∀ k ≥ 1, R_split k ≤ τ k / 100 := fun k hk ↦ by
    have hLk := hL1000 k hk
    have h13 : (1 : ℝ) ≤ Real.log (τ k) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have h6 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9] : (2.5 : ℝ) ≤ Real.exp 1) 6
    rw [← Real.exp_nat_mul] at h6; norm_num at h6
    exact div_le_div_of_nonneg_left (by linarith [collar_seq_tau_gt_thousand hτ hk]) (by norm_num)
      ((by linarith : (100 : ℝ) ≤ Real.exp 6).trans (Real.exp_le_exp.mpr (by linarith)))
  obtain ⟨f, hf_diff, hf_wd, hf_inj, _, hf_ann⟩ :=
    h_engine hτ hT1 (fun k hk ↦ (doubleExp_basic hM4 hk).2.2.2.2.1)
      (φ := φ) (g := g) (g' := g') (Q := fun _ ↦ 1) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun a ha _ _ hab ↦ Real.exp_le_exp.mpr (Real.rpow_le_rpow (by positivity) (by
        rcases eq_or_lt_of_le (mem_Ici.mp ha) with rfl | ha0
        · simp [Real.log_zero]
        · exact max_le_max_left 8 (Real.log_le_log ha0 hab)) (by norm_num)))
      hφ_cont hφ_psh hφ_log (fun s hs ↦ hg_d s (by linarith))
      (hg'_mono8.mono fun _ hs ↦ hτ1_log4.trans (mem_Ici.mp hs))
      (by dsimp [g']; exact mul_pos (mul_pos (by norm_num)
        (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _))
      (fun _ _ ↦ le_rfl) monotoneOn_const hφ_step
      (r_p := r_p) (m_p := m_p) (D_p := D_p) (R_split := R_split) (val_neg := fun _ ↦ 0)
      (fun k hk ↦ by dsimp [r_p]; linarith [collar_seq_tau_gt_thousand hτ hk])
      (fun _ _ ↦ le_rfl) (fun k hk ↦ by have := hL1000 k hk; dsimp [m_p]; positivity)
      (by
        have hRpos : 0 < R_split 1 := div_pos (by linarith) (Real.exp_pos _)
        have h2 := Real.exp_le_exp.mpr (show Real.log 2 ≤ Real.log (R_split 1) by
          linarith [(hlog_R_split 1 le_rfl).1, hL1000 1 le_rfl, Real.log_le_sub_one_of_pos two_pos])
        rwa [Real.exp_log two_pos, Real.exp_log hRpos] at h2)
      (fun k hk ↦ by
        have hτp_gt := collar_seq_tau_gt_thousand hτ (show 1 ≤ k - 1 by omega)
        have hRpos : 0 < R_split k :=
          div_pos ((Real.exp_pos _).trans (collar_seq_tau_gt hτ (by omega))) (Real.exp_pos _)
        have hLp := hL1000 (k - 1) (by omega)
        have hLk_sq : Real.log (τ k) = Real.log (τ (k - 1)) ^ 2 := by
          have hk1 : k - 1 + 1 = k := by omega
          conv_lhs => rw [← hk1, doubleExp_log_succ]
        have h1 := Real.log_le_log (by linarith : 0 < 2 * τ (k - 1) + 1)
          (by linarith : 2 * τ (k - 1) + 1 ≤ 3 * τ (k - 1))
        rw [Real.log_mul (by norm_num) (by linarith)] at h1
        have h4 := (hlog_R_split k (by omega)).1; rw [hLk_sq] at h4
        have h5 := Real.exp_le_exp.mpr (show Real.log (2 * τ (k - 1) + 1) ≤ Real.log (R_split k) by
          nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])
        rwa [Real.exp_log (by linarith), Real.exp_log hRpos] at h5)
      (fun k hk ↦ by linarith [hR_le_hun k hk, collar_seq_tau_gt_thousand hτ hk])
      (fun k hk c hc ↦ orderZero_laplacian_ball (collar_seq_tau_gt_thousand hτ hk) (hL1000 k hk) hc)
      (fun k hk ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk; have hLk := hL1000 k hk
        have hRpos : 0 < R_split k := div_pos (by linarith) (Real.exp_pos _)
        have hR_ge2 : 2 ≤ R_split k := by
          have h2 := Real.exp_le_exp.mpr (show Real.log 2 ≤ Real.log (R_split k) by
            linarith [(hlog_R_split k hk).1, Real.log_le_sub_one_of_pos two_pos])
          rwa [Real.exp_log two_pos, Real.exp_log hRpos] at h2
        set s₀ := Real.log (τ k / 4); set s₁ := Real.log (R_split k + 1)
        have hs1_le : s₁ ≤ s₀ := Real.log_le_log (by linarith) (by linarith [hR_le_hun k hk])
        rw [logTangentFn_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs1_le h]
        have hs0_eq : s₀ = Real.log (τ k) - Real.log 4 := Real.log_div (by linarith) (by norm_num)
        have hs0_pos : 0 < s₀ := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hs0_le : s₀ ≤ Real.log (τ k) := by
          linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
        have hs1_hi : s₁ ≤ Real.log 2 + Real.log (R_split k) :=
          (Real.log_le_log (by linarith) (by linarith : R_split k + 1 ≤ 2 * R_split k)).trans_eq
            (Real.log_mul two_ne_zero hRpos.ne')
        have hgap : 3 * s₀ ^ (1 / 3 : ℝ) ≤ s₀ - s₁ := by
          have h13_le := Real.rpow_le_rpow hs0_pos.le hs0_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
          have h13_ge := rpow_one_third_ge_of_cube_le (a := 10) (x := Real.log (τ k))
            (by norm_num) (by norm_num; linarith)
          linarith [(hlog_R_split k hk).2, Real.log_le_sub_one_of_pos two_pos,
            Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hmul : 2 ≤ (2 / 3 : ℝ) * s₀ ^ (-(1 / 3 : ℝ)) * (s₀ - s₁) := by
          have h1 := mul_le_mul_of_nonneg_left hgap
            (show (0 : ℝ) ≤ (2 / 3 : ℝ) * s₀ ^ (-(1 / 3 : ℝ)) by positivity)
          have hcancel : (2 / 3 : ℝ) * s₀ ^ (-(1 / 3 : ℝ)) * (3 * s₀ ^ (1 / 3 : ℝ)) = 2 := by
            rw [show (2 / 3 : ℝ) * s₀ ^ (-(1 / 3 : ℝ)) * (3 * s₀ ^ (1 / 3 : ℝ)) =
              2 * (s₀ ^ (-(1 / 3 : ℝ)) * s₀ ^ (1 / 3 : ℝ)) by ring, ← Real.rpow_add hs0_pos]
            norm_num
          linarith
        dsimp [g, g', D_p]; nlinarith [Real.exp_pos (s₀ ^ (2 / 3 : ℝ))])
      (fun k hk ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk; have hLk := hL1000 k hk
        set E := Real.exp (Real.log ((3 / 4 : ℝ) * τ k) ^ (2 / 3 : ℝ))
        have hE_pos : 0 < E := Real.exp_pos _
        have hlog34_ge1 : 1 ≤ Real.log ((3 / 4 : ℝ) * τ k) := by
          rw [Real.log_mul (by norm_num) (by linarith)]
          linarith [neg_one_le_log_of_ge_half (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
        have hφ_hi : φ (τ k + r_p k) ≤ 3 * E := by
          rw [show τ k + r_p k = (5 / 4 : ℝ) * τ k by dsimp [r_p]; ring,
            hφ_log _ (by linarith [doubleExp_mono (M := M) hk])]
          have hlog_hi : Real.log ((5 / 4 : ℝ) * τ k) ≤ Real.log ((3 / 4 : ℝ) * τ k) + 1 := by
            rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
            have h1 : Real.log (5 / 4) - Real.log (3 / 4) = Real.log (5 / 3) := by
              rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 3)]
          have hlog54_nn : 0 ≤ Real.log ((5 / 4 : ℝ) * τ k) := by
            linarith [Real.log_le_log (by linarith : (0 : ℝ) < 3 / 4 * τ k)
              (by linarith : (3 / 4 : ℝ) * τ k ≤ 5 / 4 * τ k)]
          have hexp1 := Real.exp_le_exp.mpr
            ((Real.rpow_le_rpow hlog54_nn hlog_hi (by norm_num)).trans
              (rpow_two_thirds_add_one_le hlog34_ge1))
          rw [Real.exp_add] at hexp1; exact hexp1.trans (by nlinarith [Real.exp_one_lt_d9])
        have hD_le : D_p k ≤ E := Real.exp_le_exp.mpr (Real.rpow_le_rpow (by
          linarith [log_div_ge_half (by linarith) hLk (by norm_num : (0 : ℝ) < 4) (by norm_num)])
          (Real.log_le_log (by linarith) (by linarith)) (by norm_num))
        have hlog_r4 : Real.log (τ k) / 2 ≤ Real.log (r_p k / 4) := by
          dsimp [r_p]; rw [show τ k / 4 / 4 = τ k / 16 by ring]
          exact log_div_ge_half (by linarith) hLk (by norm_num) (by norm_num)
        have h13_big := rpow_one_third_ge_of_cube_le (a := 20000) (by norm_num) (hL_punc k hk).le
        have hpunc : 4 * E ≤ punctureConstC * r_p k ^ 2 * m_p k * Real.log (r_p k / 4) := by
          rw [punctureConstC_def]
          have hLdiv : Real.log (τ k) / Real.log (τ k) ^ (2 / 3 : ℝ) =
              Real.log (τ k) ^ (1 / 3 : ℝ) := by
            rw [div_eq_iff (Real.rpow_pos_of_pos (by linarith) _).ne',
              ← Real.rpow_add (by linarith)]
            norm_num
          have hsimp : (3 / 16 : ℝ) * r_p k ^ 2 * m_p k * (Real.log (τ k) / 2) =
              (3 / 8192 : ℝ) * Real.log (τ k) ^ (1 / 3 : ℝ) * E := by
            dsimp [r_p, m_p, E]
            have hLne := (Real.rpow_pos_of_pos (by linarith : 0 < Real.log (τ k)) (2 / 3 : ℝ)).ne'
            have hτne : τ k ≠ 0 := by linarith
            calc _ = (3 / 8192 : ℝ) * (Real.log (τ k) / Real.log (τ k) ^ (2 / 3 : ℝ)) *
                    Real.exp (Real.log (3 / 4 * τ k) ^ (2 / 3 : ℝ)) := by
                    field_simp [hLne, hτne]; ring
              _ = _ := by rw [hLdiv]
          calc 4 * E ≤ (3 / 8192 : ℝ) * Real.log (τ k) ^ (1 / 3 : ℝ) * E := by nlinarith
            _ = (3 / 16 : ℝ) * r_p k ^ 2 * m_p k * (Real.log (τ k) / 2) := hsimp.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hlog_r4 (by dsimp [r_p, m_p]; positivity)
        linarith)
      (fun k hk ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk; have hLk := hL1000 k hk
        have hI0 : 0 ≤ stageIseq K_stage τ (fun _ ↦ 1) k := by
          linarith [one_le_stageIseq (τ := τ) (Q := fun _ ↦ 1) hK_ge1 (fun _ _ ↦ le_rfl) k]
        refine doubleExp_err_combine hM4 hk le_rfl hI0 (hI_bd k hk) ?_
        have hlog4_ge := log_div_ge_half (by linarith) hLk (by norm_num : (0 : ℝ) < 4) (by norm_num)
        have hpow6 := pow_div_factorial_le_exp
          (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (τ k) / 2) (2 / 3 : ℝ)) 6
        have heq6 : ((Real.log (τ k) / 2) ^ (2 / 3 : ℝ)) ^ (6 : ℕ) = (Real.log (τ k) / 2) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num
        rw [heq6, show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial]] at hpow6
        have h1 : 12 * Real.log (τ k) ^ 2 ≤ (Real.log (τ k) / 2) ^ 4 / 720 := by
          rw [show (Real.log (τ k) / 2) ^ 4 / 720 =
            Real.log (τ k) ^ 2 * (Real.log (τ k) ^ 2 / 11520) by ring]
          have hbig : (12 : ℝ) ≤ Real.log (τ k) ^ 2 / 11520 := by nlinarith only [hLk]
          nlinarith only [hbig, sq_nonneg (Real.log (τ k))]
        have hD := h1.trans (hpow6.trans (Real.exp_le_exp.mpr
          (Real.rpow_le_rpow (by linarith) hlog4_ge (by norm_num))))
        dsimp [D_p]; linarith)
      (fun k hk ↦ by
        refine (doubleExp_gk_lhs_le hM4 hk).trans (Real.exp_le_exp.mpr ?_)
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk; have hLk := hL1000 k hk
        have hlog_ge : Real.log (τ k) / 2 ≤ Real.log ((25 / 36 : ℝ) * τ k) := by
          rw [Real.log_mul (by norm_num) (by linarith)]
          linarith [neg_one_le_log_of_ge_half (by norm_num : (1 / 2 : ℝ) ≤ 25 / 36)]
        have hpow21 := pow_div_factorial_le_exp
          (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (τ k) / 2) (2 / 3 : ℝ)) 21
        have heq21 : ((Real.log (τ k) / 2) ^ (2 / 3 : ℝ)) ^ (21 : ℕ) =
            (Real.log (τ k) / 2) ^ 14 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num
        rw [heq21, ← hfac21_def] at hpow21
        have hL14 : 21 * localConstD * Real.log (τ k) ^ 12 ≤ (Real.log (τ k) / 2) ^ 14 / fac21 := by
          rw [le_div_iff₀ hfac21_pos, div_pow, le_div_iff₀ (by positivity)]
          have hL2 : Real.log (τ k) ≤ Real.log (τ k) ^ 2 := by nlinarith only [hLk]
          calc _ = ((2 : ℝ) ^ 14 * fac21 * (21 * localConstD)) * Real.log (τ k) ^ 12 := by ring
            _ ≤ Real.log (τ k) ^ 2 * Real.log (τ k) ^ 12 :=
                mul_le_mul_of_nonneg_right ((hL_D k hk).le.trans hL2) (by positivity)
            _ = Real.log (τ k) ^ 14 := by ring
        rw [hφ_log _ (by linarith [doubleExp_mono (M := M) hk])]
        exact hL14.trans (hpow21.trans (Real.exp_le_exp.mpr
          (Real.rpow_le_rpow (by linarith) hlog_ge (by norm_num)))))
      (fun _ _ ↦ by rw [norm_zero, zero_pow two_ne_zero]; positivity)
  have hord := orderZero_growthOrder_eq_zero hM4 hK_ge1 hf_diff hL1000
    (fun k hk ↦ div_pos ((Real.exp_pos _).trans (collar_seq_tau_gt hτ hk)) (Real.exp_pos _))
    (fun k hk ↦ (hlog_R_split k hk).1) hI_bd hf_ann
  exact ⟨f, Metric.ball 0 1, hf_diff, hord, isOpen_ball, isBounded_ball, isSimplyConnected_unitBall,
    hf_wd, hf_inj⟩

/-! ### 3. Finite Order `1 ≤ ρ < ∞` Wandering Domain -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 / (1 - x) ≤ Real.exp (2 * x) := by
    have : 1 / (1 - x) = 1 + x / (1 - x) := by field_simp [show 1 - x ≠ 0 by linarith]; ring
    have : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith [Real.add_one_le_exp (2 * x)]
  have h4 := one_div_le_one_div_of_le (one_div_pos.mpr (by linarith : 0 < 1 - x)) h1
  rwa [one_div_one_div, one_div, ← Real.exp_neg, show -(2 * x) = -2 * x by ring] at h4

private lemma orderGeOne_growthOrder_le {ρ : ℝ} (hρ : 1 ≤ ρ) {M : ℕ} (hM4 : 4 ≤ M)
    {K_stage : ℝ} (hK : 1 ≤ K_stage) {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hL1000 : ∀ k ≥ 1, 1000 < Real.log (doubleExpScaleSeq M k))
    (hI_bd : ∀ k ≥ 1, stageIseq K_stage (doubleExpScaleSeq M) (fun R ↦ ρ * (1 + R ^ ρ)) k ≤
      Real.exp ((ρ + 3) * Real.log (doubleExpScaleSeq M k) ^ 2))
    (hf_ann : ∀ k ≥ 2, ∀ z : ℂ, 2 * doubleExpScaleSeq M (k - 1) ≤ ‖z‖ →
      ‖z‖ ≤ 2 * doubleExpScaleSeq M k →
      (‖z‖ ≤ doubleExpScaleSeq M k / 100 →
        ‖f z‖ ≤ Real.exp 1 * (2 + 2 * ‖z‖ ^ 2) * (ρ * (1 + ‖z‖ ^ ρ)) *
          stageIseq K_stage (doubleExpScaleSeq M) (fun R ↦ ρ * (1 + R ^ ρ)) (k - 1) *
          Real.exp (2⁻¹ * ‖z‖ ^ ρ) + 2) ∧
      (doubleExpScaleSeq M k / 100 ≤ ‖z‖ →
        ‖f z‖ ≤ Real.exp 1 * (2 + 2 * (2 * doubleExpScaleSeq M k) ^ 2) *
          (ρ * (1 + (2 * doubleExpScaleSeq M k) ^ ρ)) *
          stageIseq K_stage (doubleExpScaleSeq M) (fun R ↦ ρ * (1 + R ^ ρ)) k *
          Real.exp (2⁻¹ * (2 * doubleExpScaleSeq M k) ^ ρ) + 1)) :
    Complex.exactGrowthOrder f ≤ (ρ : EReal) := by
  have hτ := doubleExp_isCollarScaleSeq hM4; let Q : ℝ → ℝ := fun R ↦ ρ * (1 + R ^ ρ)
  have hI_nn : ∀ m, 0 ≤ stageIseq K_stage (doubleExpScaleSeq M) Q m := fun m ↦ by
    linarith [one_le_stageIseq (τ := doubleExpScaleSeq M) (Q := Q) hK (fun j hj ↦ by
      have := collar_seq_tau_gt_thousand hτ hj
      change 1 ≤ ρ * (1 + doubleExpScaleSeq M j ^ ρ)
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ doubleExpScaleSeq M j) ρ]) m]
  refine (Complex.exactGrowthOrder_le_of_eventually_maxModulus_le_exp hf_diff
    (by linarith : 0 ≤ ρ) (C := (200 : ℝ) ^ ρ + 4) (by positivity) ?_).2
  refine Filter.eventually_atTop.mpr ⟨max (2 * doubleExpScaleSeq M 1 + 100)
    (Real.exp (max 100 (24 * (ρ + 5) + 48 * (ρ + 3)))), fun r hr ↦ ?_⟩
  simp only [max_le_iff] at hr
  have hr_gt_tau : 2 * doubleExpScaleSeq M 1 < r := by linarith
  have hr100 : 100 ≤ r := by linarith [collar_seq_tau_gt_thousand hτ le_rfl]
  have hlogr := (Real.le_log_iff_exp_le (by linarith)).mpr hr.2; simp only [max_le_iff] at hlogr
  obtain ⟨hlogr100, hlogr_rho⟩ := hlogr
  have hlog_sq_le : Real.log r ≤ Real.log r ^ 2 := by nlinarith
  have hlogr_sq : (4 * (ρ + 3) + 2 * (ρ + 5)) * Real.log r ^ 2 ≤ r ^ ρ := by
    have h3 := pow_div_factorial_le_exp (show 0 ≤ Real.log r by linarith) 3
    rw [Real.exp_log (by linarith),
      show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at h3
    exact (by nlinarith : _ ≤ r).trans (le_rpow_self_of_ge_one (by linarith) hρ)
  have hρ_le_r : ρ ≤ r := by
    linarith [Real.add_one_le_exp (Real.log r), Real.exp_log (by linarith : 0 < r)]
  have hr1 : 1 ≤ r ^ ρ := Real.one_le_rpow (by linarith) (by linarith)
  have h200 : 0 ≤ (200 : ℝ) ^ ρ := by positivity
  have hcomb : ∀ {u B : ℝ}, 100 ≤ u → ρ ≤ u → Real.log u ≤ 2 * Real.log r →
      u ^ ρ ≤ (200 : ℝ) ^ ρ * r ^ ρ → 0 ≤ B → B ≤ Real.exp (4 * (ρ + 3) * Real.log r ^ 2) →
      Real.exp 1 * (2 + 2 * u ^ 2) * Q u * B * Real.exp (2⁻¹ * u ^ ρ) + 2 ≤
        Real.exp (((200 : ℝ) ^ ρ + 4) * r ^ ρ) :=
    fun {u B} hu hρu hlu huρ hB0 hB_le ↦ by
      have hpreQ : Real.exp 1 * (2 + 2 * u ^ 2) * Q u ≤ Real.exp (2 * (ρ + 5) * Real.log r) := by
        have h1 : 1 ≤ u ^ ρ := Real.one_le_rpow (by linarith) (by linarith)
        have h2a : Real.exp 1 * (2 + 2 * u ^ 2) ≤ u ^ 3 := by nlinarith [Real.exp_one_lt_d9]
        have h2b : Q u ≤ u ^ 2 * u ^ ρ := by
          have : 2 * ρ ≤ u ^ 2 := by nlinarith
          dsimp [Q]; nlinarith [h1]
        have hpow : u ^ 3 * (u ^ 2 * u ^ ρ) = u ^ (ρ + 5) := by
          rw [← mul_assoc, ← Real.rpow_natCast u 3, ← Real.rpow_natCast u 2,
            ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
        exact (((mul_le_mul h2a h2b (by dsimp [Q]; positivity) (by positivity)).trans_eq
          hpow).trans_eq (by rw [Real.rpow_def_of_pos (by linarith), mul_comm])).trans
            (Real.exp_le_exp.mpr (by nlinarith))
      have hprod : Real.exp 1 * (2 + 2 * u ^ 2) * Q u * B * Real.exp (2⁻¹ * u ^ ρ) ≤
          Real.exp (2 * (ρ + 5) * Real.log r + 4 * (ρ + 3) * Real.log r ^ 2 +
            2⁻¹ * ((200 : ℝ) ^ ρ * r ^ ρ)) := by
        calc _ ≤ Real.exp (2 * (ρ + 5) * Real.log r) * Real.exp (4 * (ρ + 3) * Real.log r ^ 2) *
              Real.exp (2⁻¹ * ((200 : ℝ) ^ ρ * r ^ ρ)) :=
            mul_le_mul (mul_le_mul hpreQ hB_le hB0 (by positivity))
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
      have hA1 : 1 ≤ 2 * (ρ + 5) * Real.log r + 4 * (ρ + 3) * Real.log r ^ 2 +
          2⁻¹ * ((200 : ℝ) ^ ρ * r ^ ρ) := by nlinarith only [hρ, hlogr100, hr1, h200]
      have hlin1 : 2 * (ρ + 5) * Real.log r ≤ 2 * (ρ + 5) * Real.log r ^ 2 := by nlinarith
      refine (add_le_add hprod le_rfl).trans
        ((exp_add_two_le hA1).trans (Real.exp_le_exp.mpr ?_))
      nlinarith only [hlin1, hlogr_sq, hr1, h200]
  obtain ⟨k, hk2, hk_lo, hk_hi⟩ := exists_bracket_doubleExp hr_gt_tau
  refine (Complex.maxModulus_le_iff hf_diff.continuous (by linarith)).mpr fun z hz ↦ ?_
  have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
  have hann := hf_ann k hk2 z (by linarith) (by linarith)
  by_cases hsp : r ≤ doubleExpScaleSeq M k / 100
  · have h1 := hann.1 (by linarith); rw [hzn] at h1
    have hτp_gt := collar_seq_tau_gt_thousand hτ (show 1 ≤ k - 1 by omega)
    have hLp := Real.log_le_log (by linarith) (by linarith : doubleExpScaleSeq M (k - 1) ≤ r)
    have hIp : stageIseq K_stage (doubleExpScaleSeq M) Q (k - 1) ≤
        Real.exp (4 * (ρ + 3) * Real.log r ^ 2) := (hI_bd (k - 1) (by omega)).trans
      (Real.exp_le_exp.mpr (by
        have h0 : 0 ≤ Real.log (doubleExpScaleSeq M (k - 1)) := by
          linarith [hL1000 (k - 1) (by omega)]
        nlinarith [pow_le_pow_left₀ h0 hLp 2]))
    have hrρ : r ^ ρ ≤ (200 : ℝ) ^ ρ * r ^ ρ :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by linarith))
    exact h1.trans (hcomb hr100 hρ_le_r (by linarith) hrρ (hI_nn _) hIp)
  · have h1 := hann.2 (by linarith)
    have hτk_gt := collar_seq_tau_gt_thousand hτ (show 1 ≤ k by omega)
    have hr200 : 200 ≤ r := by
      have h2 := pow_div_factorial_le_exp (show 0 ≤ Real.log r by linarith) 2
      rw [Real.exp_log (by linarith),
        show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] at h2
      nlinarith
    have hlog2τ : Real.log (2 * doubleExpScaleSeq M k) ≤ 2 * Real.log r :=
      (Real.log_le_log (by linarith) (by nlinarith : 2 * doubleExpScaleSeq M k ≤ r ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have hLk_le : Real.log (doubleExpScaleSeq M k) ≤ 2 * Real.log r :=
      (Real.log_le_log (by linarith) (by linarith)).trans hlog2τ
    have hIk : stageIseq K_stage (doubleExpScaleSeq M) Q k ≤
        Real.exp (4 * (ρ + 3) * Real.log r ^ 2) :=
      (hI_bd k (by omega)).trans (Real.exp_le_exp.mpr (by
      have h0 : 0 ≤ Real.log (doubleExpScaleSeq M k) := by linarith [hL1000 k (by omega)]
      have := pow_le_pow_left₀ h0 hLk_le 2; nlinarith))
    have hφ2τ : (2 * doubleExpScaleSeq M k) ^ ρ ≤ (200 : ℝ) ^ ρ * r ^ ρ := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    exact (by linarith only [h1] : ‖f z‖ ≤ _ + 2).trans
      (hcomb (by linarith) (by linarith) hlog2τ hφ2τ (hI_nn _) hIk)

/-- **Corollary (finite order `1 ≤ ρ`):** For every real `ρ ≥ 1`, there exists an entire function
`f : ℂ → ℂ` of growth order `ρ` admitting a bounded simply connected wandering domain `U` on which
all iterates `f^[n]` are injective. -/
theorem exists_order_ge_one_wandering_domain {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ (f : ℂ → ℂ) (U : Set ℂ), Differentiable ℂ f ∧ Complex.exactGrowthOrder f = (ρ : EReal) ∧
      IsOpen U ∧ Bornology.IsBounded U ∧ IsSimplyConnected U ∧
      Dynamics.DisjointIterateWanderingDomain f U ∧ ∀ n : ℕ, Set.InjOn (f^[n]) U := by
  obtain ⟨T_stage, _, K_stage, hK_ge1, h_engine⟩ := exists_wandering_of_radial_weight
  obtain ⟨M, hM4, hLT, hL1000, hLpuncL, hL4KL, hL_err, hL_D⟩ := exists_doubleExp_ge6
    T_stage 1000 (16 * ρ * Real.exp 2048) (4 * K_stage * ρ) (48 * (ρ + 6))
    (21 * localConstD * (Nat.factorial 13 : ℝ) / (25 / 36 : ℝ))
  let τ : ℕ → ℝ := doubleExpScaleSeq M; have hτ := doubleExp_isCollarScaleSeq hM4
  have hT1 : T_stage < τ 1 := (hLT 1 le_rfl).trans_le (doubleExp_basic hM4 le_rfl).2.2.2.1
  have hL_punc : ∀ k ≥ 1, 16 * ρ * Real.exp 2048 < τ k := fun k hk ↦
    (hLpuncL k hk).trans_le (doubleExp_basic hM4 hk).2.2.2.1
  have hL_4K : ∀ k ≥ 1, 4 * K_stage * ρ < τ k := fun k hk ↦
    (hL4KL k hk).trans_le (doubleExp_basic hM4 hk).2.2.2.1
  let φ : ℝ → ℝ := fun r ↦ r ^ ρ
  let g : ℝ → ℝ := fun s ↦ Real.exp (ρ * s); let g' : ℝ → ℝ := fun s ↦ ρ * Real.exp (ρ * s)
  let Q : ℝ → ℝ := fun R ↦ ρ * (1 + R ^ ρ); let r_p : ℕ → ℝ := fun k ↦ τ k / (4 * ρ)
  let m_p : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * ρ ^ 2 * (τ k - r_p k) ^ ρ / τ k ^ 2
  let R_split : ℕ → ℝ := fun k ↦ τ k / 100; let D_p : ℕ → ℝ := fun k ↦ (τ k / 4) ^ ρ
  let val_neg : ℕ → ℂ := fun k ↦ ((Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ ρ) : ℝ) : ℂ)
  have hφ_c2_pos : ContDiffOn ℝ 2 φ (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun r hr ↦ (mem_Ioi.mp hr).ne'
  have hφ_deriv1 : ∀ r > 0, HasDerivAt φ (ρ * r ^ (ρ - 1)) r := fun r hr ↦
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hφ_lap : ∀ r > 0, deriv (deriv φ) r + deriv φ r / r = ρ ^ 2 * r ^ (ρ - 2) := fun r hr ↦ by
    have hev : deriv φ =ᶠ[𝓝 r] fun t ↦ ρ * t ^ (ρ - 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦ (hφ_deriv1 t ht).deriv
    have hd2 := (Real.hasDerivAt_rpow_const (p := ρ - 1) (Or.inl hr.ne')).const_mul ρ
    rw [hev.deriv_eq, hd2.deriv, (hφ_deriv1 r hr).deriv, show ρ - 1 - 1 = ρ - 2 by ring,
      show ρ * r ^ (ρ - 1) / r = ρ * (r ^ (ρ - 1) / r ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_sub hr, show ρ - 1 - 1 = ρ - 2 by ring]; ring
  have hφ_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (φ ‖z‖ : EReal)) Set.univ :=
    Complex.isPlurisubharmonicOn_radial_of_laplacian_nonneg
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn hφ_c2_pos
      (fun r hr ↦ by rw [hφ_lap r hr]; positivity)
  have hτ1_gt : 1000 < τ 1 := collar_seq_tau_gt_thousand hτ le_rfl
  have hQ_ge1 : ∀ R ≥ τ 1 / 4, 1 ≤ Q R := fun R hR ↦ by
    dsimp [Q]; nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ R) ρ]
  have hQ_mono : MonotoneOn Q (Ici (τ 1 / 4)) := fun a ha _ _ hab ↦ by
    dsimp [Q]; nlinarith [Real.rpow_le_rpow (by linarith [mem_Ici.mp ha]) hab (by linarith : 0 ≤ ρ)]
  have hφ_step : ∀ R ≥ 2 * τ 1, φ (R + 1 / Q R) ≤ φ R + 2 := fun R hR ↦ by
    have hQR_pos : 0 < Q R := by linarith [hQ_ge1 R (by linarith)]
    have hR_le_pow : R ≤ R ^ ρ := le_rpow_self_of_ge_one (by linarith) hρ
    have hδ_le : 1 / Q R ≤ 1 / (ρ * R) :=
      one_div_le_one_div_of_le (by nlinarith) (by dsimp [Q]; nlinarith)
    exact mvt_step_bound_two hQR_pos
      (fun x hx ↦ (hφ_deriv1 x (by linarith [hx.1])).differentiableAt) fun x hx ↦ by
        rw [(hφ_deriv1 x (by linarith [hx.1])).deriv]
        have hxR : x / R ≤ Real.exp (1 / (ρ * R)) := by
          have h1 : x / R ≤ 1 + 1 / (ρ * R) := by
            rw [div_le_iff₀ (by linarith)]
            have h2 : 1 / Q R ≤ 1 / ρ := hδ_le.trans
              (one_div_le_one_div_of_le (by linarith) (by nlinarith))
            have h3 : (1 + 1 / (ρ * R)) * R = R + 1 / ρ := by
              field_simp [show R ≠ 0 by linarith, show ρ ≠ 0 by linarith]
            linarith [hx.2]
          exact h1.trans (by linarith [Real.add_one_le_exp (1 / (ρ * R))])
        have hpow : (x / R) ^ (ρ - 1) ≤ 2 := by
          calc (x / R) ^ (ρ - 1) ≤ (Real.exp (1 / (ρ * R))) ^ (ρ - 1) :=
                Real.rpow_le_rpow (div_nonneg (by linarith [hx.1]) (by linarith)) hxR (by linarith)
            _ = Real.exp ((ρ - 1) / (ρ * R)) := by rw [← Real.exp_mul]; congr 1; ring
            _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by
                rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith)
            _ ≤ 2 := exp_half_le_two
        have hx_le : x ^ (ρ - 1) ≤ 2 * R ^ ρ := by
          have h1 : x ^ (ρ - 1) = (x / R) ^ (ρ - 1) * R ^ (ρ - 1) := by
            rw [Real.div_rpow (by linarith [hx.1]) (by linarith),
              div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne']
          have h2 : R ^ (ρ - 1) ≤ R ^ ρ :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [h1]; nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < R) (ρ - 1)]
        dsimp [Q]; nlinarith
  have hI_bd : ∀ k ≥ 1, stageIseq K_stage τ Q k ≤ Real.exp ((ρ + 3) * Real.log (τ k) ^ 2) :=
    fun k hk ↦ by
      have hτk_gt := collar_seq_tau_gt_thousand hτ hk
      have hQk : Q (τ k) ≤ 2 * ρ * τ k ^ ρ := by
        dsimp [Q]; nlinarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ τ k) (by linarith : 0 ≤ ρ)]
      refine stageIseq_le_exp hK_ge1 hM4 hQ_ge1 hQ_mono hk (by linarith)
        ((doubleExp_basic hM4 hk).2.1.trans (doubleExp_basic hM4 hk).2.2.1) ?_
      have hpow2 : τ k ^ 2 * τ k ^ ρ = τ k ^ (ρ + 2) := by
        rw [← Real.rpow_natCast (τ k) 2, ← Real.rpow_add (by linarith)]; congr 1; ring
      have hpow3 : τ k * τ k ^ (ρ + 2) = τ k ^ (ρ + 3) := by
        have h := (Real.rpow_add (by linarith : 0 < τ k) (1 : ℝ) (ρ + 2)).symm
        rw [Real.rpow_one] at h; exact h.trans (by congr 1; ring)
      calc 2 * K_stage * τ k ^ 2 * Q (τ k) ≤ 2 * K_stage * τ k ^ 2 * (2 * ρ * τ k ^ ρ) :=
            mul_le_mul_of_nonneg_left hQk (by positivity)
        _ = (4 * K_stage * ρ) * τ k ^ (ρ + 2) := by rw [← hpow2]; ring
        _ ≤ τ k * τ k ^ (ρ + 2) := mul_le_mul_of_nonneg_right (hL_4K k hk).le (by positivity)
        _ = Real.exp ((ρ + 3) * Real.log (τ k)) := by
            rw [hpow3, Real.rpow_def_of_pos (by linarith), mul_comm]
  obtain ⟨f, hf_diff, hf_wd, hf_inj, hf_neg, hf_ann⟩ :=
    h_engine hτ hT1 (fun k hk ↦ (doubleExp_basic hM4 hk).2.2.2.2.1)
      (φ := φ) (g := g) (g' := g') (Q := Q) (fun r hr ↦ Real.rpow_nonneg hr ρ)
      (fun a ha _ _ hab ↦ Real.rpow_le_rpow (mem_Ici.mp ha) hab (by linarith))
      (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)) hφ_psh
      (fun r hr ↦ by dsimp [φ, g]; rw [Real.rpow_def_of_pos (by linarith), mul_comm])
      (fun s _ ↦ by simpa [g', mul_comm] using ((hasDerivAt_id s).const_mul ρ).exp)
      (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (by linarith))) (by linarith))
      (by dsimp [g']; positivity) hQ_ge1 hQ_mono hφ_step
      (r_p := r_p) (m_p := m_p) (D_p := D_p) (R_split := R_split) (val_neg := val_neg)
      (fun k hk ↦ by
        have h2 : 16 * ρ < τ k := by
          nlinarith [hL_punc k hk, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2048)]
        dsimp [r_p]; rw [lt_div_iff₀ (by positivity)]; linarith)
      (fun k hk ↦ div_le_div_of_nonneg_left (by linarith [collar_seq_tau_gt_thousand hτ hk])
        (by norm_num) (by linarith))
      (fun k hk ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk
        have : r_p k ≤ τ k / 4 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        have : 0 ≤ τ k - r_p k := by linarith
        dsimp [m_p]; positivity)
      (by dsimp [R_split]; linarith)
      (fun k hk ↦ doubleExp_div_ge_prev hM4 hk (by norm_num) le_rfl)
      (fun k hk ↦ by dsimp [R_split]; linarith [collar_seq_tau_gt_thousand hτ hk])
      (fun k hk c hc ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk
        have hrp_le : r_p k ≤ τ k / 4 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        have hnb : ∀ z ∈ ball c (r_p k), τ k - r_p k < ‖z‖ ∧ ‖z‖ < τ k + r_p k :=
          fun z hz ↦ norm_bounds_of_mem_ball_pm (by linarith) hc hz
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · have hzn : 0 < ‖z‖ := by linarith [(hnb z hz).1]
          exact ((hφ_c2_pos.contDiffAt (Ioi_mem_nhds hzn)).comp z
            (contDiffAt_id.norm ℝ (norm_ne_zero_iff.mp hzn.ne'))).contDiffWithinAt
        · have ⟨hzn_lo, hzn_hi⟩ := hnb z hz
          have hzn_pos : 0 < ‖z‖ := by linarith
          rw [Complex.laplacian_comp_norm_complex_eq
            (hφ_c2_pos.contDiffAt (Ioi_mem_nhds hzn_pos)) (norm_ne_zero_iff.mp hzn_pos.ne'),
            hφ_lap ‖z‖ hzn_pos,
            show ‖z‖ ^ (ρ - 2) = ‖z‖ ^ ρ / ‖z‖ ^ 2 by rw [Real.rpow_sub hzn_pos, Real.rpow_two]]
          have hnum : (τ k - r_p k) ^ ρ ≤ ‖z‖ ^ ρ :=
            Real.rpow_le_rpow (by linarith) hzn_lo.le (by linarith)
          have hden : ‖z‖ ^ 2 ≤ 4 * τ k ^ 2 := by
            have := pow_le_pow_left₀ hzn_pos.le (by linarith : ‖z‖ ≤ 2 * τ k) 2; linarith
          dsimp [m_p]
          rw [show (1 / 4 : ℝ) * ρ ^ 2 * (τ k - r_p k) ^ ρ / τ k ^ 2 =
            ρ ^ 2 * (τ k - r_p k) ^ ρ / (4 * τ k ^ 2) by ring, ← mul_div_assoc]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (sq_nonneg ρ))
            (sq_pos_of_pos hzn_pos) hden)
      (fun k hk ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk
        have hs_le : Real.log (R_split k + 1) ≤ Real.log (τ k / 4) :=
          Real.log_le_log (by dsimp [R_split]; linarith) (by dsimp [R_split]; linarith)
        rw [logTangentFn_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs_le h]
        have hgap : 2 ≤ Real.log (τ k / 4) - Real.log (R_split k + 1) := by
          rw [← Real.log_div (by linarith) (by dsimp [R_split]; linarith)]
          have he2 : Real.exp 2 ≤ 12 := by
            have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
            rw [← Real.exp_nat_mul] at h1; norm_num at h1; linarith
          have h2 : (12 : ℝ) ≤ (τ k / 4) / (R_split k + 1) := by
            rw [le_div_iff₀ (by dsimp [R_split]; linarith)]; dsimp [R_split]; linarith
          exact (Real.le_log_iff_exp_le (by dsimp [R_split]; positivity)).mpr (he2.trans h2)
        have hD_eq : Real.exp (ρ * Real.log (τ k / 4)) = D_p k := by
          dsimp [D_p]; rw [Real.rpow_def_of_pos (by linarith), mul_comm]
        dsimp [g, g']; rw [hD_eq]
        have hD_pos : 0 < D_p k := Real.rpow_pos_of_pos (by linarith) ρ
        have : 2 ≤ ρ * (Real.log (τ k / 4) - Real.log (R_split k + 1)) := by nlinarith
        nlinarith)
      (fun k hk ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk; have hτ_big := hL_punc k hk
        have hφ_hi : φ (τ k + r_p k) ≤ 2 * τ k ^ ρ := by
          have hfac : τ k + r_p k = τ k * (1 + 1 / (4 * ρ)) := by dsimp [r_p]; ring
          dsimp only [φ]; rw [hfac, Real.mul_rpow (by linarith) (by positivity)]
          have hpow : (1 + 1 / (4 * ρ)) ^ ρ ≤ 2 := by
            calc _ ≤ (Real.exp (1 / (4 * ρ))) ^ ρ := Real.rpow_le_rpow (by positivity)
                  (by linarith [Real.add_one_le_exp (1 / (4 * ρ))]) (by linarith)
              _ = Real.exp (1 / 4) := by
                  rw [← Real.exp_mul]; congr 1; field_simp [show ρ ≠ 0 by linarith]
              _ ≤ 2 := (Real.exp_le_exp.mpr (by norm_num)).trans exp_half_le_two
          nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < τ k) ρ]
        have hD_le : D_p k ≤ τ k ^ ρ := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have hsub_ge : (1 / 2 : ℝ) * τ k ^ ρ ≤ (τ k - r_p k) ^ ρ := by
          have h14 : 1 / (4 * ρ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          rw [show τ k - r_p k = τ k * (1 - 1 / (4 * ρ)) by dsimp [r_p]; ring,
            Real.mul_rpow (by linarith) (by linarith)]
          have h1 : (1 / 2 : ℝ) ≤ (1 - 1 / (4 * ρ)) ^ ρ := by
            have he := exp_neg_two_mul_le_one_sub (x := 1 / (4 * ρ)) (by positivity) (by linarith)
            calc (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
                  rw [Real.exp_neg, ← one_div]
                  exact one_div_le_one_div_of_le (Real.exp_pos _) exp_half_le_two
              _ = Real.exp (-2 * (1 / (4 * ρ))) ^ ρ := by
                  rw [← Real.exp_mul]; congr 1; field_simp [show ρ ≠ 0 by linarith]; ring
              _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le he (by linarith)
          nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < τ k) ρ]
        have hlog_ge : (2048 : ℝ) ≤ Real.log (r_p k / 4) :=
          (Real.le_log_iff_exp_le (by dsimp [r_p]; positivity)).mpr (by
            dsimp [r_p]; rw [div_div, le_div_iff₀ (by positivity)]; linarith)
        have hpunc : 3 * τ k ^ ρ ≤ punctureConstC * r_p k ^ 2 * m_p k * Real.log (r_p k / 4) := by
          rw [punctureConstC_def, show (3 / 16 : ℝ) * r_p k ^ 2 * m_p k =
            (3 / 1024 : ℝ) * (τ k - r_p k) ^ ρ by
              dsimp [r_p, m_p]; field_simp [show ρ ≠ 0 by linarith, show τ k ≠ 0 by linarith]; ring]
          have : r_p k ≤ τ k / 4 :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
          have hsub_nn : 0 ≤ (τ k - r_p k) ^ ρ := Real.rpow_nonneg (by linarith) ρ
          calc 3 * τ k ^ ρ = (3 / 1024 : ℝ) * ((1 / 2 : ℝ) * τ k ^ ρ) * 2048 := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsub_ge (by norm_num)) hlog_ge
                (by norm_num) (by positivity)
        linarith)
      (fun k hk ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk
        have hI0 : 0 ≤ stageIseq K_stage τ Q k := by
          linarith [one_le_stageIseq hK_ge1 (fun j hj ↦ hQ_ge1 (τ j)
            (by linarith [doubleExp_mono (M := M) hj])) k]
        refine doubleExp_err_combine hM4 hk le_rfl hI0 (hI_bd k hk) ?_
        have h1 : τ k / 4 ≤ D_p k := le_rpow_self_of_ge_one (by linarith) hρ
        have h3 := pow_div_factorial_le_exp (show 0 ≤ Real.log (τ k) by linarith [hL1000 k hk]) 3
        rw [Real.exp_log (by linarith),
          show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at h3
        have hmul : (ρ + 6) * Real.log (τ k) ^ 2 ≤ Real.log (τ k) ^ 3 / 48 := by
          rw [le_div_iff₀ (by norm_num)]
          have := mul_le_mul_of_nonneg_right (hL_err k hk).le (sq_nonneg (Real.log (τ k)))
          linarith [show Real.log (τ k) * Real.log (τ k) ^ 2 = Real.log (τ k) ^ 3 by ring]
        linarith)
      (fun k hk ↦ doubleExp_gk_of_linear hM4 (c := 25 / 36) (by norm_num) hk (hL_D k hk) (by
        have := collar_seq_tau_gt_thousand hτ hk; exact le_rpow_self_of_ge_one (by linarith) hρ))
      (fun k hk ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ (show 1 ≤ k by omega)
        refine norm_real_exp_sq_le ?_
        rw [show 2 * ((1 / 2 : ℝ) * (τ k / 2) ^ ρ) = (τ k / 2) ^ ρ by ring]
        exact Real.rpow_le_rpow (by linarith) (by linarith : τ k / 2 ≤ 25 / 36 * τ k) (by linarith))
  have hord_le := orderGeOne_growthOrder_le hρ hM4 hK_ge1 hf_diff hL1000 hI_bd hf_ann
  have hord_ge : (ρ : EReal) ≤ Complex.exactGrowthOrder f := by
    refine Complex.le_exactGrowthOrder_of_maxModulus_ge_seq (by linarith : 0 < ρ)
      (c := 1 / 2) (d := 1 / 4) (by norm_num) (by norm_num) (doubleExp_tendsto_atTop M) ?_
    refine Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hτk_gt := collar_seq_tau_gt_thousand hτ (show 1 ≤ k by omega)
    have hpow : ((1 / 4 : ℝ) * τ k) ^ ρ ≤ (1 / 2 : ℝ) * (τ k / 2) ^ ρ := by
      rw [show (1 / 4 : ℝ) * τ k = (1 / 2 : ℝ) * (τ k / 2) by ring,
        Real.mul_rpow (by norm_num) (by linarith)]
      have hhalf : (1 / 2 : ℝ) ^ ρ ≤ 1 / 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hρ
      exact mul_le_mul_of_nonneg_right hhalf (by positivity)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) (by norm_num)).trans
      (maxModulus_ge_of_neg_approx hf_diff (by linarith) (Real.one_le_exp (by positivity))
        (hf_neg k hk))
  exact ⟨f, Metric.ball 0 1, hf_diff, le_antisymm hord_le hord_ge, isOpen_ball, isBounded_ball,
    isSimplyConnected_unitBall, hf_wd, hf_inj⟩

/-! ### 4. Infinite Order (`⊤`) Wandering Domain -/

/-- **Corollary (order `⊤`):** There exists an entire function `f : ℂ → ℂ` of infinite growth order
`⊤` admitting a bounded simply connected wandering domain `U` on which all iterates `f^[n]` are
injective. -/
theorem exists_order_top_wandering_domain :
    ∃ (f : ℂ → ℂ) (U : Set ℂ), Differentiable ℂ f ∧ Complex.exactGrowthOrder f = ⊤ ∧
      IsOpen U ∧ Bornology.IsBounded U ∧ IsSimplyConnected U ∧
      Dynamics.DisjointIterateWanderingDomain f U ∧ ∀ n : ℕ, Set.InjOn (f^[n]) U := by
  obtain ⟨T_stage, _, K_stage, hK_ge1, h_engine⟩ := exists_wandering_of_radial_weight
  let B : ℝ := max 100 (8 * Real.exp (16 * Real.exp 1 / punctureConstC))
  have hB100 : 100 ≤ B := le_max_left _ _; have hB_pos : 0 < B := by linarith
  obtain ⟨M, hM4, hLT, hL1000, hL_B, hL_4K, hL_D, _⟩ := exists_doubleExp_ge6
    T_stage 1000 (4608 * B) (4 * K_stage * B)
    (21 * localConstD * (Nat.factorial 13 : ℝ) / (25 / (36 * B))) 0
  let τ : ℕ → ℝ := doubleExpScaleSeq M; have hτ := doubleExp_isCollarScaleSeq hM4
  have hT1 : T_stage < τ 1 := (hLT 1 le_rfl).trans_le (doubleExp_basic hM4 le_rfl).2.2.2.1
  have hτ_B : ∀ k ≥ 1, 4608 * B < τ k := fun k hk ↦
    (hL_B k hk).trans_le (doubleExp_basic hM4 hk).2.2.2.1
  let φ : ℝ → ℝ := fun r ↦ Real.exp (r / B); let g : ℝ → ℝ := fun s ↦ Real.exp (Real.exp s / B)
  let g' : ℝ → ℝ := fun s ↦ (Real.exp s / B) * Real.exp (Real.exp s / B)
  let Q : ℝ → ℝ := fun R ↦ Real.exp (R / B) / B + 1; let r_p : ℕ → ℝ := fun _ ↦ B / 2
  let m_p : ℕ → ℝ := fun k ↦ Real.exp ((τ k - B / 2) / B) / B ^ 2
  let R_split : ℕ → ℝ := fun k ↦ τ k / 8; let D_p : ℕ → ℝ := fun k ↦ Real.exp (τ k / (4 * B))
  let val_neg : ℕ → ℂ := fun k ↦ ((Real.exp (Real.exp (τ k / (4 * B))) : ℝ) : ℂ)
  have hφ_c2 : ContDiff ℝ 2 φ := Real.contDiff_exp.comp (contDiff_id.div_const B)
  have hφ_d1 : ∀ r : ℝ, HasDerivAt φ (Real.exp (r / B) / B) r := fun r ↦ by
    simpa only [φ, id_eq, one_div, one_mul, mul_comm, div_eq_mul_inv] using
      ((hasDerivAt_id r).div_const B).exp
  have hφ_d2 : ∀ r : ℝ, deriv (deriv φ) r = Real.exp (r / B) / B ^ 2 := fun r ↦ by
    have h1 : deriv φ = fun t ↦ Real.exp (t / B) / B := funext fun t ↦ (hφ_d1 t).deriv
    rw [h1, ((hφ_d1 r).div_const B).deriv, div_div, sq]
  have hφ_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ (φ ‖z‖ : EReal)) Set.univ :=
    Complex.isPlurisubharmonicOn_radial_of_laplacian_nonneg hφ_c2.continuous.continuousOn
      hφ_c2.contDiffOn (fun r hr ↦ by rw [hφ_d2 r, (hφ_d1 r).deriv]; positivity)
  have hQ_ge1 : ∀ R ≥ τ 1 / 4, 1 ≤ Q R := fun R _ ↦ by
    dsimp [Q]; linarith [div_nonneg (Real.exp_pos (R / B)).le hB_pos.le]
  have hQ_mono : MonotoneOn Q (Ici (τ 1 / 4)) := fun _ _ _ _ hab ↦ by
    dsimp [Q]; linarith [div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hab hB_pos.le)) hB_pos.le]
  have hφ_step : ∀ R ≥ 2 * τ 1, φ (R + 1 / Q R) ≤ φ R + 2 := fun R hR ↦ by
    have hQR1 : 1 ≤ Q R := hQ_ge1 R (by linarith [collar_seq_tau_gt_thousand hτ le_rfl])
    have hQR_pos : 0 < Q R := by linarith
    have hδ1 : 1 / Q R ≤ 1 := div_le_one_of_le₀ hQR1 hQR_pos.le
    exact mvt_step_bound_two hQR_pos (fun x _ ↦ (hφ_d1 x).differentiableAt) fun x hx ↦ by
      rw [(hφ_d1 x).deriv]
      have hxB : x / B ≤ R / B + 1 / 2 := by
        have h1 : x / B ≤ (R + 1) / B := div_le_div_of_nonneg_right (by linarith [hx.2]) hB_pos.le
        have h2 : 1 / B ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        rw [add_div] at h1; linarith
      have hexp : Real.exp (x / B) ≤ 2 * Real.exp (R / B) := by
        have h1 := Real.exp_le_exp.mpr hxB; rw [Real.exp_add] at h1
        exact h1.trans (by nlinarith [exp_half_le_two, Real.exp_pos (R / B)])
      have hdiv : Real.exp (x / B) / B ≤ 2 * (Real.exp (R / B) / B) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hexp hB_pos.le
      dsimp [Q]; linarith
  obtain ⟨f, hf_diff, hf_wd, hf_inj, hf_neg, _⟩ :=
    h_engine hτ hT1 (fun k hk ↦ (doubleExp_basic hM4 hk).2.2.2.2.1)
      (φ := φ) (g := g) (g' := g') (Q := Q) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun _ _ _ _ hab ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hab hB_pos.le))
      (hφ_c2.continuous.comp continuous_norm) hφ_psh
      (fun r hr ↦ by
        dsimp [φ, g]; rw [Real.exp_log (by linarith [collar_seq_tau_gt_thousand hτ le_rfl])])
      (fun s _ ↦ by convert ((Real.hasDerivAt_exp s).div_const B).exp using 1; dsimp [g']; ring)
      (fun _ _ _ _ hab ↦ mul_le_mul
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hab) hB_pos.le)
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hab) hB_pos.le))
        (Real.exp_pos _).le (by positivity))
      (by dsimp [g']; positivity) hQ_ge1 hQ_mono hφ_step
      (r_p := r_p) (m_p := m_p) (D_p := D_p) (R_split := R_split) (val_neg := val_neg)
      (fun _ _ ↦ by dsimp [r_p]; linarith) (fun k hk ↦ by dsimp [r_p]; linarith [hτ_B k hk])
      (fun _ _ ↦ by dsimp [m_p]; positivity)
      (by dsimp [R_split]; linarith [collar_seq_tau_gt_thousand hτ le_rfl])
      (fun k hk ↦ doubleExp_div_ge_prev hM4 hk (by norm_num) (by norm_num))
      (fun k hk ↦ by dsimp [R_split]; linarith [collar_seq_tau_gt_thousand hτ hk])
      (fun k hk c hc ↦ by
        have hτB := hτ_B k hk
        have hnb : ∀ z ∈ ball c (r_p k), τ k - r_p k < ‖z‖ ∧ ‖z‖ < τ k + r_p k :=
          fun z hz ↦ norm_bounds_of_mem_ball_pm (by linarith) hc hz
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · have hzn : 0 < ‖z‖ := by have := (hnb z hz).1; dsimp [r_p] at this; linarith
          exact (hφ_c2.contDiffAt.comp z
            (contDiffAt_id.norm ℝ (norm_ne_zero_iff.mp hzn.ne'))).contDiffWithinAt
        · have hzn_lo := (hnb z hz).1; dsimp [r_p] at hzn_lo
          have hzn_pos : 0 < ‖z‖ := by linarith
          rw [Complex.laplacian_comp_norm_complex_eq hφ_c2.contDiffAt
            (norm_ne_zero_iff.mp hzn_pos.ne'), hφ_d2, (hφ_d1 _).deriv]
          have hterm1 : m_p k ≤ Real.exp (‖z‖ / B) / B ^ 2 := div_le_div_of_nonneg_right
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hzn_lo.le hB_pos.le)) (sq_nonneg B)
          linarith [show 0 ≤ Real.exp (‖z‖ / B) / B / ‖z‖ by positivity])
      (fun k hk ↦ by
        have hτB := hτ_B k hk
        have hs_le : Real.log (R_split k + 1) ≤ Real.log (τ k / 4) :=
          Real.log_le_log (by dsimp [R_split]; linarith) (by dsimp [R_split]; linarith)
        rw [logTangentFn_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs_le h]
        have hgap : (1 / 4 : ℝ) ≤ Real.log (τ k / 4) - Real.log (R_split k + 1) := by
          rw [← Real.log_div (by linarith) (by dsimp [R_split]; linarith)]
          have hratio : (4 / 3 : ℝ) ≤ (τ k / 4) / (R_split k + 1) := by
            rw [le_div_iff₀ (by dsimp [R_split]; linarith)]; dsimp [R_split]; linarith
          have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
            rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
          exact hlog43.trans (Real.log_le_log (by norm_num) hratio)
        dsimp [g, g', D_p]
        rw [Real.exp_log (by linarith : 0 < τ k / 4), show τ k / 4 / B = τ k / (4 * B) by ring]
        have hbig : 2 ≤ (τ k / (4 * B)) * (1 / 4 : ℝ) := by
          rw [show τ k / (4 * B) * (1 / 4 : ℝ) = τ k / (16 * B) by ring,
            le_div_iff₀ (by positivity)]; linarith
        have hτk_pos : 0 < τ k := by linarith
        have := hbig.trans (mul_le_mul_of_nonneg_left hgap (by positivity))
        nlinarith [Real.exp_pos (τ k / (4 * B))])
      (fun k hk ↦ by
        have hB_ge : 8 * Real.exp (16 * Real.exp 1 / punctureConstC) ≤ B := le_max_right _ _
        have hlogB : 16 * Real.exp 1 / punctureConstC ≤ Real.log (r_p k / 4) :=
          (Real.le_log_iff_exp_le (by dsimp [r_p]; positivity)).mpr (by dsimp [r_p]; linarith)
        set E := Real.exp ((τ k - B / 2) / B); have hE_pos : 0 < E := Real.exp_pos _
        have hφ_eq : φ (τ k + r_p k) = Real.exp 1 * E := by
          dsimp [φ, r_p, E]; rw [← Real.exp_add]; congr 1; field_simp [hB_pos.ne']; ring
        have hD_le : D_p k ≤ Real.exp 1 * E := by
          rw [← hφ_eq]; have : 0 < τ k := by linarith [hτ_B k hk]
          exact Real.exp_le_exp.mpr (by
            dsimp [r_p]; rw [div_le_div_iff₀ (by positivity) hB_pos]; nlinarith)
        have hpunc : 4 * Real.exp 1 * E ≤
            punctureConstC * r_p k ^ 2 * m_p k * Real.log (r_p k / 4) := by
          rw [show punctureConstC * r_p k ^ 2 * m_p k = (1 / 4 : ℝ) * punctureConstC * E by
            dsimp [r_p, m_p, E]; field_simp [hB_pos.ne']; ring]
          have h1 := mul_le_mul_of_nonneg_left hlogB
            (show 0 ≤ (1 / 4 : ℝ) * punctureConstC * E by have := punctureConstC_pos; positivity)
          have : (1 / 4 : ℝ) * punctureConstC * E * (16 * Real.exp 1 / punctureConstC) =
              4 * Real.exp 1 * E := by field_simp [punctureConstC_pos.ne']; ring
          linarith
        linarith [mul_pos (Real.exp_pos 1) hE_pos])
      (fun k hk ↦ by
        have hτk_gt := collar_seq_tau_gt_thousand hτ hk
        have hLk_B := hL_B k hk; have h4K := hL_4K k hk
        have h2L_le : 2 * Real.log (τ k) ≤ τ k / B := by
          have h2 := pow_div_factorial_le_exp (show 0 ≤ Real.log (τ k) by linarith) 2
          rw [Real.exp_log (by linarith),
            show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] at h2
          rw [le_div_iff₀ hB_pos]; nlinarith
        have h4K_le : 4 * K_stage ≤ Real.exp (τ k / B) := by
          have : 4 * K_stage ≤ τ k / B := by
            rw [le_div_iff₀ hB_pos]; linarith [(doubleExp_basic hM4 hk).2.2.2.1]
          linarith [Real.add_one_le_exp (τ k / B)]
        have hτ2_le : τ k ^ 2 ≤ Real.exp (τ k / B) := by
          rw [pow_eq_exp_nat_mul_log (by linarith) 2]
          exact Real.exp_le_exp.mpr (by norm_num; linarith)
        have hQk : Q (τ k) ≤ 2 * Real.exp (τ k / B) := by
          dsimp [Q]
          linarith [div_le_self (Real.exp_pos (τ k / B)).le (by linarith : (1 : ℝ) ≤ B),
            Real.one_le_exp (show 0 ≤ τ k / B by positivity)]
        have hIk : stageIseq K_stage τ Q k ≤ Real.exp (3 * (τ k / B) ^ 2) :=
          stageIseq_le_exp hK_ge1 hM4 hQ_ge1 hQ_mono hk (by norm_num)
            (by linarith [(doubleExp_basic hM4 hk).2.1.trans (doubleExp_basic hM4 hk).2.2.1]) (by
              calc 2 * K_stage * τ k ^ 2 * Q (τ k)
                  ≤ 2 * K_stage * τ k ^ 2 * (2 * Real.exp (τ k / B)) :=
                    mul_le_mul_of_nonneg_left hQk (by positivity)
                _ = (4 * K_stage) * τ k ^ 2 * Real.exp (τ k / B) := by ring
                _ ≤ Real.exp (τ k / B) * Real.exp (τ k / B) * Real.exp (τ k / B) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul h4K_le hτ2_le (by positivity) (by positivity)) (Real.exp_pos _).le
                _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
        have hI0 : 0 ≤ stageIseq K_stage τ Q k := by
          have hτ1_gt := collar_seq_tau_gt_thousand hτ le_rfl
          linarith [one_le_stageIseq hK_ge1 (fun j hj ↦ hQ_ge1 (τ j)
            (by linarith [doubleExp_mono (M := M) hj])) k]
        refine doubleExp_err_combine hM4 hk (by linarith) hI0 hIk ?_
        set u := τ k / (4 * B)
        have hu : 1152 ≤ u := by dsimp [u]; rw [le_div_iff₀ (by positivity)]; linarith [hτ_B k hk]
        have h3 := pow_div_factorial_le_exp (show 0 ≤ u by linarith) 3
        rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at h3
        rw [show (3 + 3 : ℝ) * (τ k / B) ^ 2 = 96 * u ^ 2 by dsimp [u]; ring]
        dsimp [D_p]; nlinarith)
      (fun k hk ↦ doubleExp_gk_of_linear hM4 (c := 25 / (36 * B)) (by positivity) hk (hL_D k hk) (by
        dsimp [φ]; rw [show 25 / (36 * B) * τ k = 25 / 36 * τ k / B by ring]
        linarith [Real.add_one_le_exp (25 / 36 * τ k / B)]))
      (fun k hk ↦ by
        have hτB := hτ_B k (by omega)
        exact norm_real_exp_sq_le (by
          dsimp [φ]
          rw [show (25 / 36 : ℝ) * τ k / B = (4 / 9 : ℝ) * τ k / B + τ k / (4 * B) by
            field_simp [hB_pos.ne']; ring, Real.exp_add]
          have : 1 ≤ (4 / 9 : ℝ) * τ k / B := by rw [le_div_iff₀ hB_pos]; linarith
          exact mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp ((4 / 9 : ℝ) * τ k / B)])
            (Real.exp_pos _).le))
  have hord : Complex.exactGrowthOrder f = ⊤ := by
    refine (Complex.exactGrowthOrder_eq_top_of_maxModulus_ge_exp_exp_seq hf_diff
      (c := 1 / 2) (d := 1 / (4 * B)) (by norm_num) (by positivity)
      (doubleExp_tendsto_atTop M) ?_).1
    refine Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hτk_pos : 0 < τ k := (Real.exp_pos _).trans (collar_seq_tau_gt hτ (by omega))
    have hge := maxModulus_ge_of_neg_approx hf_diff hτk_pos
      (Real.one_le_exp (Real.exp_pos _).le) (hf_neg k hk)
    rwa [show τ k / (4 * B) = 1 / (4 * B) * τ k by ring] at hge
  exact ⟨f, Metric.ball 0 1, hf_diff, hord, isOpen_ball, isBounded_ball, isSimplyConnected_unitBall,
    hf_wd, hf_inj⟩

/-! ### 5. Combined Non-Unit-Order Theorem -/

/-- **Corollary (`ρ = 0 ∨ 1 ≤ ρ`):** For every `ρ : EReal` outside `(0, 1)` (i.e., `ρ = 0` or
`1 ≤ ρ`, including `ρ = ⊤`), there exists an entire function `f : ℂ → ℂ` of extended-real growth
order `ρ` admitting a bounded simply connected wandering domain `U` on which all iterates `f^[n]`
are injective. -/
theorem exists_wandering_domain_of_non_unit_order {ρ : EReal} (hρ : ρ = 0 ∨ (1 : EReal) ≤ ρ) :
    ∃ (f : ℂ → ℂ) (U : Set ℂ), Differentiable ℂ f ∧ Complex.exactGrowthOrder f = ρ ∧
      IsOpen U ∧ Bornology.IsBounded U ∧ IsSimplyConnected U ∧
      Dynamics.DisjointIterateWanderingDomain f U ∧ ∀ n : ℕ, Set.InjOn (f^[n]) U := by
  rcases hρ with rfl | h1
  · exact exists_order_zero_wandering_domain
  · induction ρ using EReal.rec with
    | bot => exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot 1)
    | coe r =>
      have hr : (1 : ℝ) ≤ r := by exact_mod_cast h1
      exact exists_order_ge_one_wandering_domain hr
    | top => exact exists_order_top_wandering_domain

end Papers.arxiv_2511_23343
