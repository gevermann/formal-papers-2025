module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumit Roy, "A mathematical model to predict
   growth and treatment for UPS cancer", arXiv:2512.21620 (v3),
   https://arxiv.org/abs/2512.21620. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2512_21620.Defs
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2512_21620.GrowthDynamics
import TauCeti.Analysis.ODE.Gronwall

/-!
# Surgical Resection Operator and Postoperative Stability Analysis

This module formalizes Section 3 of Sumit Roy,
*A mathematical model to predict growth and treatment for UPS cancer* (`arXiv:2512.21620v3`,
`FINAL_afterreview2_unmarked_.tex:373-660`), analyzing postoperative equilibrium stability and
exponential decay rates `(3.1)`-`(3.2)`, the linear surgical resection operator (`Theorem 3.2`), its
critical resection ratio, adjuvant kill-rate requirements `(3.3)`, and the conservative therapeutic
delay window `(3.4)`-`(3.7)`.

## Main declarations

* `postop_equilibrium_existsUnique`, `postop_linearized_exp_decay`,
  `postop_nonlinear_exp_decay_above`, `postop_nonlinear_local_exp_decay`,
  `postop_nonlinear_local_exp_decay_exactRate`,
  `postop_nonlinear_local_exp_decay_exactRate_witness`: postoperative equilibrium, linearized decay,
  exact exponential decay from above via concavity, two-sided local exponential decay (both
  sub-asymptotic and exact asymptotic rate `α_p`), and Table 3 non-vacuity witness.
* `resectionOp_fixedPoint_iff`, `resectionOp_contractingWith`,
  `resectionOp_restrict_contractingWith`, `resectionOp_gt_eps`, `resectionOp_ge_eps`: fixed point,
  `ContractingWith` Lipschitz contraction, and residual lower bound.
* `criticalResectionRatio_trichotomy`: exact trichotomy for the critical resection ratio
  `ζ = η V_pre / ε`.
* `adjuvant_kill_rate_iff`, `ups_adjuvant_kill_rate_gt`, `adjuvant_invariant_below_threshold`,
  `adjuvant_not_invariant_of_lt_threshold`: necessary and sufficient adjuvant kill rate `δ` for
  volume stabilization at `V_crit`, UPS parameter verification, forward invariance of `(0, V_crit]`,
  and escape above `V_crit` below threshold.
* `therapeuticWindow_hitting_time_gt`, `therapeuticWindow_safety_guarantee`,
  `ups_therapeuticWindowBound_bounds`: exact hitting-time lower bound, clinical safety window
  guarantee `(3.4)`, and Table 3 numerical verification.

## Source correspondence

* Theorem 3.1 (`\label{thm:postop_dynamics}`, `FINAL_afterreview2_unmarked_.tex:385-417`):
  `postop_equilibrium_existsUnique`, `postop_linearized_exp_decay`,
  `postop_nonlinear_exp_decay_above`, `postop_nonlinear_local_exp_decay`,
  `postop_nonlinear_local_exp_decay_exactRate`,
  `postop_nonlinear_local_exp_decay_exactRate_witness`.
* Theorem 3.2 (`\label{Res_op}`, `FINAL_afterreview2_unmarked_.tex:479-493`):
  `resectionOp_fixedPoint_iff`, `resectionOp_contractingWith`,
  `resectionOp_restrict_contractingWith`, `resectionOp_gt_eps`, `resectionOp_ge_eps`.
* Table 3 (`\label{tab:resection_params}`, `FINAL_afterreview2_unmarked_.tex:517-534`):
  parameter instantiations in `ups_adjuvant_kill_rate_gt`, `ups_therapeuticWindowBound_bounds`,
  and `postop_nonlinear_local_exp_decay_exactRate_witness`.
* Proposition 1 (`\label{prop:critical}`, `FINAL_afterreview2_unmarked_.tex:555-570`):
  `criticalResectionRatio_trichotomy`.
* Proposition 2 (`\label{prop:adjuvant}`, `FINAL_afterreview2_unmarked_.tex:602-609`):
  `adjuvant_kill_rate_iff`, `ups_adjuvant_kill_rate_gt`, `adjuvant_invariant_below_threshold`,
  `adjuvant_not_invariant_of_lt_threshold`.
* Corollary 3.2.1 (`\label{cor:window}`, `FINAL_afterreview2_unmarked_.tex:626-633`):
  `therapeuticWindow_hitting_time_gt`, `therapeuticWindow_safety_guarantee`,
  `ups_therapeuticWindowBound_bounds`.

## Formalization notes

In Corollary 3.2.1 (`\label{cor:window}`, `FINAL_afterreview2_unmarked_.tex:626-633`), under
Table 3's `r_p = 0.10, K_post = 300` with `V_res = 25, V_limit = 150`, the conservative window
evaluates to `therapeuticWindowBound 0.10 300 25 150 = 10 ln(ln 12 / ln 2) ∈ (12.7, 12.8)`
(`ups_therapeuticWindowBound_bounds`), so the paper's `Δt ≈ 10.3` days lies strictly inside the
analytical conservative bound; also in `(3.7)`, the necrosis term `-λ V^{2/3}` yields strict
inequality `therapeuticWindowBound < t_int - t_op` (`therapeuticWindow_hitting_time_gt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21620

open Filter Set Topology

/-! ### 4. Postoperative Equilibrium and Exponential Stability -/

/-- **Postoperative equilibrium existence, uniqueness, and linearized rate**: for
`0 < λ < 3 r_p e^{-1} K_post^{1/3}`, there exists a unique stable equilibrium
`V_{∞,p} ∈ (K_post e^{-3}, K_post)` satisfying `r_p ln(K_post / V_{∞,p}) = λ V_{∞,p}^{-1/3}`,
with positive linearized decay rate `α_p = r_p (1 - (1 / 3) ln(K_post / V_{∞,p})) > 0`. -/
theorem postop_equilibrium_existsUnique {rp Kpost lam : ℝ}
    (hrp : 0 < rp) (hKpost : 0 < Kpost) (hlam_pos : 0 < lam)
    (hlam_lt : lam < gompertzMaxThreshold rp Kpost) :
    ∃ V_inf_p ∈ Ioo (Kpost * Real.exp (-3)) Kpost,
      rp * Real.log (Kpost / V_inf_p) = lam * V_inf_p ^ (-(1 : ℝ) / 3) ∧
      gompertzNecrosisRhs rp Kpost lam V_inf_p = 0 ∧
      (∀ V ∈ Ici (Kpost * Real.exp (-3)),
        gompertzNecrosisRhs rp Kpost lam V = 0 → V = V_inf_p) ∧
      0 < rp * (1 - ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p)) ∧
      HasDerivAt (gompertzNecrosisRhs rp Kpost lam)
        (-(rp * (1 - ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p)))) V_inf_p := by
  obtain ⟨V_min, hVmin_mem, V_inf_p, hVinf_mem, _, _, _, hVinf_f, huniq_all, _⟩ :=
    existsUnique_gompertzNecrosis_equilibria hrp hKpost hlam_pos hlam_lt
  have hVpeak_pos : 0 < Kpost * Real.exp (-3) := mul_pos hKpost (Real.exp_pos (-3))
  have hVinf_pos : 0 < V_inf_p := hVpeak_pos.trans hVinf_mem.1
  obtain ⟨hlog_eq, hderiv, _, halpha2, halpha_pos⟩ :=
    gompertzNecrosis_linearizedRate_eq hrp hKpost hVinf_pos hVinf_f
  refine ⟨V_inf_p, hVinf_mem, hlog_eq, hVinf_f, fun V hV_ge hV0 ↦ ?_,
    halpha2 ▸ halpha_pos hVinf_mem.1, ?_⟩
  · have hV_pos : 0 < V := lt_of_lt_of_le hVpeak_pos hV_ge
    rcases (huniq_all V hV_pos).mp hV0 with rfl | rfl
    · linarith [hVmin_mem.2, mem_Ici.mp hV_ge]
    · rfl
  · simpa [halpha2] using hderiv

/-- **Linearized postoperative exponential decay**: any solution of `x'(t) = -α_p x(t)` on
`[t_op, ∞)` satisfies `x(t) = x(t_op) e^{-α_p (t - t_op)}` and
`|x(t)| = |x(t_op)| e^{-α_p (t - t_op)}`. -/
theorem postop_linearized_exp_decay {alpha_p t_op : ℝ} {x : ℝ → ℝ}
    (hx_deriv : ∀ t ∈ Ici t_op, HasDerivWithinAt x (-alpha_p * x t) (Ici t_op) t)
    {t : ℝ} (ht : t_op ≤ t) :
    x t = x t_op * Real.exp (-alpha_p * (t - t_op)) ∧
      |x t| = |x t_op| * Real.exp (-alpha_p * (t - t_op)) := by
  have he : ∀ s, HasDerivAt (fun r ↦ Real.exp (alpha_p * (r - t_op)))
      (Real.exp (alpha_p * (s - t_op)) * (alpha_p * 1)) s :=
    fun s ↦ (((hasDerivAt_id s).sub_const t_op).const_mul alpha_p).exp
  have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ici t_op)
    (f := fun s ↦ x s * Real.exp (alpha_p * (s - t_op)))
    (fun s hs ↦ ((hx_deriv s hs).mul (he s).hasDerivWithinAt).differentiableWithinAt)
    (fun s hs ↦ by
      have hd : HasDerivWithinAt (fun r ↦ x r * Real.exp (alpha_p * (r - t_op))) 0 (Ici t_op) s :=
        ((hx_deriv s hs).mul (he s).hasDerivWithinAt).congr_deriv (by ring)
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
        hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici t_op s hs))
    ht le_rfl
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hconst
  have hxt : x t = x t_op * Real.exp (-alpha_p * (t - t_op)) := by
    have hmul := congrArg (· * Real.exp (-alpha_p * (t - t_op))) hconst
    have hexp : Real.exp (alpha_p * (t - t_op)) * Real.exp (-alpha_p * (t - t_op)) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      x t = (x t * Real.exp (alpha_p * (t - t_op))) * Real.exp (-alpha_p * (t - t_op)) := by
              rw [mul_assoc, hexp, mul_one]
      _ = x t_op * Real.exp (-alpha_p * (t - t_op)) := hmul
  exact ⟨hxt, by rw [hxt, abs_mul, abs_of_pos (Real.exp_pos _)]⟩

/-- **Exact nonlinear exponential decay from above**: because `f_p` is strictly concave on
`[V_{∞,p}, ∞)` (`f_p''(V) < 0`), `f_p(V) ≤ -α_p (V - V_{∞,p})` holds for all `V ≥ V_{∞,p}`, so
any postoperative trajectory with `V_res ≥ V_{∞,p}` satisfies
`|V(t) - V_{∞,p}| ≤ |V_res - V_{∞,p}| e^{-α_p (t - t_op)}` for all `t ≥ t_op`. -/
theorem postop_nonlinear_exp_decay_above {rp Kpost lam V_inf_p t_op V_res : ℝ} {V : ℝ → ℝ}
    (hrp : 0 < rp) (hKpost : 0 < Kpost)
    (hVinf_mem : V_inf_p ∈ Ioo (Kpost * Real.exp (-3)) Kpost)
    (hVinf_f : gompertzNecrosisRhs rp Kpost lam V_inf_p = 0)
    (hVres_ge : V_inf_p ≤ V_res)
    (hV_top : V t_op = V_res)
    (hV_ge : ∀ t ∈ Ici t_op, V_inf_p ≤ V t)
    (hV_deriv : ∀ t ∈ Ici t_op,
      HasDerivWithinAt V (gompertzNecrosisRhs rp Kpost lam (V t)) (Ici t_op) t) :
    let alpha_p : ℝ := rp * (1 - ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p))
    ∀ t ∈ Ici t_op, |V t - V_inf_p| ≤ |V_res - V_inf_p| * Real.exp (-alpha_p * (t - t_op)) := by
  intro alpha_p
  have hVpeak_pos : 0 < Kpost * Real.exp (-3) := mul_pos hKpost (Real.exp_pos (-3))
  have hVinf_pos : 0 < V_inf_p := hVpeak_pos.trans hVinf_mem.1
  obtain ⟨hlog_eq, hderiv_inf, _, halpha2, _⟩ :=
    gompertzNecrosis_linearizedRate_eq hrp hKpost hVinf_pos hVinf_f
  have hderiv_inf' : HasDerivAt (gompertzNecrosisRhs rp Kpost lam) (-alpha_p) V_inf_p := by
    simpa [alpha_p, halpha2] using hderiv_inf
  let fp' : ℝ → ℝ := fun x ↦
    rp * Real.log (Kpost / x) - rp - ((2 : ℝ) / 3) * lam * x ^ (-(1 : ℝ) / 3)
  have hfp'_deriv : ∀ x > 0, HasDerivAt fp'
      (-rp * x⁻¹ + ((2 : ℝ) / 9) * lam * x ^ (-(4 : ℝ) / 3)) x := by
    intro x hx
    have hlog : HasDerivAt (fun y ↦ Real.log (Kpost / y)) (-x⁻¹) x := by
      have hdiv : HasDerivAt (fun y ↦ Kpost / y) (Kpost * (-x ^ 2)⁻¹) x := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id x).inv hx.ne').const_mul Kpost
      convert hdiv.log (div_ne_zero hKpost.ne' hx.ne') using 1
      field_simp [hKpost.ne', hx.ne']
    have hrpow : HasDerivAt (fun y ↦ ((2 : ℝ) / 3) * lam * y ^ (-(1 : ℝ) / 3))
        (((2 : ℝ) / 3) * lam * ((-(1 : ℝ) / 3) * x ^ ((-(1 : ℝ) / 3) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (((2 : ℝ) / 3) * lam)
    convert ((hlog.const_mul rp).sub_const rp).sub hrpow using 1
    rw [show (-(1 : ℝ) / 3) - 1 = -(4 : ℝ) / 3 by norm_num]; ring
  have hlam_bound : ((2 : ℝ) / 9) * lam < rp * V_inf_p ^ ((1 : ℝ) / 3) := by
    have hdiv_lt : Kpost / V_inf_p < Real.exp 3 := by
      rw [div_lt_iff₀ hVinf_pos]
      have hmul := mul_lt_mul_of_pos_right hVinf_mem.1 (Real.exp_pos 3)
      have hexp : Real.exp (-3) * Real.exp 3 = 1 := by rw [← Real.exp_add]; simp
      linarith [show Kpost * Real.exp (-3) * Real.exp 3 = Kpost by rw [mul_assoc, hexp, mul_one]]
    have hlog_lt : Real.log (Kpost / V_inf_p) < 3 := by
      simpa [Real.log_exp] using Real.log_lt_log (div_pos hKpost hVinf_pos) hdiv_lt
    have hlam_eq : lam = rp * V_inf_p ^ ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p) := by
      have hmul := congrArg (· * V_inf_p ^ ((1 : ℝ) / 3)) hlog_eq
      have hcancel : V_inf_p ^ (-(1 : ℝ) / 3) * V_inf_p ^ ((1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hVinf_pos]; norm_num
      calc
        lam = (lam * V_inf_p ^ (-(1 : ℝ) / 3)) * V_inf_p ^ ((1 : ℝ) / 3) := by
                rw [mul_assoc, hcancel, mul_one]
        _ = rp * V_inf_p ^ ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p) := by linarith
    have hrp_pos : 0 < rp * V_inf_p ^ ((1 : ℝ) / 3) :=
      mul_pos hrp (Real.rpow_pos_of_pos hVinf_pos _)
    nlinarith
  have hfp'_anti : AntitoneOn fp' (Ici V_inf_p) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici V_inf_p)
      (fun x hx ↦ (hfp'_deriv x (lt_of_lt_of_le hVinf_pos hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦
        (hfp'_deriv x (lt_trans hVinf_pos (by rwa [interior_Ici] at hx))).hasDerivWithinAt)
      ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hVinf_pos.trans hx
    have hx_rpow : V_inf_p ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hVinf_pos.le hx.le (by norm_num)
    have hsplit : x⁻¹ = x ^ ((1 : ℝ) / 3) * x ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]; norm_num
    have hx4_pos : 0 < x ^ (-(4 : ℝ) / 3) := Real.rpow_pos_of_pos hx_pos _
    rw [hsplit]
    have hinner : ((2 : ℝ) / 9) * lam - rp * x ^ ((1 : ℝ) / 3) ≤ 0 := by nlinarith
    calc
      -rp * (x ^ ((1 : ℝ) / 3) * x ^ (-(4 : ℝ) / 3)) + ((2 : ℝ) / 9) * lam * x ^ (-(4 : ℝ) / 3)
          = (((2 : ℝ) / 9) * lam - rp * x ^ ((1 : ℝ) / 3)) * x ^ (-(4 : ℝ) / 3) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hinner hx4_pos.le
  have hfp'_inf : fp' V_inf_p = -alpha_p := by
    change rp * Real.log (Kpost / V_inf_p) - rp - ((2 : ℝ) / 3) * lam * V_inf_p ^ (-(1 : ℝ) / 3) =
      -(rp * (1 - ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p)))
    linarith [hlog_eq]
  have hfp_le : ∀ x ≥ V_inf_p, gompertzNecrosisRhs rp Kpost lam x ≤ -alpha_p * (x - V_inf_p) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hgt
    · rw [hVinf_f]; simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gompertzNecrosisRhs rp Kpost lam)
        fp' hgt
        (fun y hy ↦ (hasDerivAt_gompertzNecrosisRhs hKpost
          (lt_of_lt_of_le hVinf_pos hy.1)).continuousAt.continuousWithinAt)
        (fun y hy ↦ hasDerivAt_gompertzNecrosisRhs hKpost (hVinf_pos.trans hy.1))
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne'), hVinf_f, sub_zero] at hslope
      have hfpξ : fp' ξ ≤ -alpha_p := hfp'_inf ▸ hfp'_anti le_rfl hξ.1.le hξ.1.le
      rw [← hslope]
      exact mul_le_mul_of_nonneg_right hfpξ (sub_nonneg.mpr hx)
  let u : ℝ → ℝ := fun t ↦ V t - V_inf_p
  have hu_cont : ContinuousOn u (Ici t_op) :=
    (show ContinuousOn V (Ici t_op) from
      fun t ht ↦ (hV_deriv t ht).continuousWithinAt).sub continuousOn_const
  have hu_rd : ∀ s ∈ Ici t_op,
      HasDerivWithinAt u (gompertzNecrosisRhs rp Kpost lam (V s)) (Ici s) s :=
    fun s hs ↦ ((hV_deriv s hs).sub_const V_inf_p).mono (Ici_subset_Ici.mpr hs)
  intro t ht
  have hb := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hu_cont hu_rd
    (fun s hs ↦ hfp_le (V s) (hV_ge s hs)) ht
  rw [abs_of_nonneg (sub_nonneg.mpr (hV_ge t ht)), abs_of_nonneg (sub_nonneg.mpr hVres_ge)]
  dsimp only [u] at hb
  rw [hV_top] at hb
  convert hb using 2

/-- **Two-sided local exponential stability**: for any sub-asymptotic rate `α_tilde ∈ (0, α_p)`,
there exists `δ > 0` such that any positive trajectory starting within `|V_res - V_{∞,p}| < δ`
satisfies `|V(t) - V_{∞,p}| ≤ |V_res - V_{∞,p}| e^{-α_tilde (t - t_op)}` for all `t ≥ t_op`. -/
theorem postop_nonlinear_local_exp_decay {rp Kpost lam V_inf_p alpha_tilde : ℝ}
    (hrp : 0 < rp) (hKpost : 0 < Kpost)
    (hVinf_mem : V_inf_p ∈ Ioo (Kpost * Real.exp (-3)) Kpost)
    (hVinf_f : gompertzNecrosisRhs rp Kpost lam V_inf_p = 0)
    (halpha_tilde_pos : 0 < alpha_tilde)
    (halpha_tilde_lt : alpha_tilde < rp * (1 - ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p))) :
    ∃ δ > 0, ∀ (t_op : ℝ) (V : ℝ → ℝ),
      |V t_op - V_inf_p| < δ →
      (∀ t ∈ Ici t_op, 0 < V t ∧
        HasDerivWithinAt V (gompertzNecrosisRhs rp Kpost lam (V t)) (Ici t_op) t) →
      ∀ t ∈ Ici t_op,
        |V t - V_inf_p| ≤ |V t_op - V_inf_p| * Real.exp (-alpha_tilde * (t - t_op)) := by
  let alpha_p : ℝ := rp * (1 - ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p))
  have hVpeak_pos : 0 < Kpost * Real.exp (-3) := mul_pos hKpost (Real.exp_pos (-3))
  have hVinf_pos : 0 < V_inf_p := hVpeak_pos.trans hVinf_mem.1
  obtain ⟨_, hderiv_inf, _, halpha2, _⟩ :=
    gompertzNecrosis_linearizedRate_eq hrp hKpost hVinf_pos hVinf_f
  have hderiv_inf' : HasDerivAt (gompertzNecrosisRhs rp Kpost lam) (-alpha_p) V_inf_p := by
    simpa [alpha_p, halpha2] using hderiv_inf
  let eta_err : ℝ := alpha_p - alpha_tilde
  have heta_pos : 0 < eta_err := sub_pos.mpr halpha_tilde_lt
  have ho := hderiv_inf'.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp (ho heta_pos)
  let δ : ℝ := min δ₀ (V_inf_p / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (half_pos hVinf_pos)
  refine ⟨δ, hδ_pos, fun t_op V hV0 hV_sol t ht ↦ ?_⟩
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hf_sector : ∀ x : ℝ, |x - V_inf_p| < δ →
      (V_inf_p ≤ x → gompertzNecrosisRhs rp Kpost lam x ≤ -alpha_tilde * (x - V_inf_p)) ∧
      (x ≤ V_inf_p → -gompertzNecrosisRhs rp Kpost lam x ≤ -alpha_tilde * (V_inf_p - x)) := by
    intro x hx
    have hrem := hball (by rw [Real.dist_eq]; exact hx.trans_le hδ_le_δ₀)
    rw [hVinf_f, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hrem
    refine ⟨fun hge ↦ ?_, fun hle ↦ ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hrem
      have hup := (abs_le.mp hrem).2; dsimp only [eta_err] at hup; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hrem
      have hlow := (abs_le.mp hrem).1; dsimp only [eta_err] at hlow; linarith
  let W : ℝ → ℝ := fun s ↦ (V s - V_inf_p) ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * (V s - V_inf_p) * gompertzNecrosisRhs rp Kpost lam (V s)
  have hW_cont : ContinuousOn W (Ici t_op) :=
    ((show ContinuousOn V (Ici t_op) from
      fun s hs ↦ (hV_sol s hs).2.continuousWithinAt).sub continuousOn_const).pow 2
  have hW_rd : ∀ s ∈ Ici t_op, HasDerivWithinAt W (W' s) (Ici s) s := by
    intro s hs
    convert (((hV_sol s hs).2.sub_const V_inf_p).mono (Ici_subset_Ici.mpr hs)).pow 2 using 1
    dsimp [W']; ring
  let B : ℝ := ((|V t_op - V_inf_p| + δ) / 2) ^ 2
  have hB_pos : 0 < B := by
    have : 0 < (|V t_op - V_inf_p| + δ) / 2 := by linarith [abs_nonneg (V t_op - V_inf_p)]
    positivity
  have hW0_le : W t_op ≤ B := by
    dsimp [W, B]; rw [← sq_abs]; nlinarith [abs_nonneg (V t_op - V_inf_p)]
  have hdec : ∀ s ∈ Ici t_op, W s ≤ B → W' s ≤ -(2 * alpha_tilde) * W s := by
    intro s _ hWs
    dsimp only [W', W] at hWs ⊢
    have habs_lt : |V s - V_inf_p| < δ := by
      have hB_lt : B < δ ^ 2 := by dsimp [B]; nlinarith [abs_nonneg (V t_op - V_inf_p)]
      nlinarith [hδ_pos, abs_nonneg (V s - V_inf_p), sq_abs (V s - V_inf_p), hWs.trans_lt hB_lt]
    rcases le_total V_inf_p (V s) with hge | hle
    · have h1 := (hf_sector (V s) habs_lt).1 hge
      have hsub_nn : 0 ≤ V s - V_inf_p := sub_nonneg.mpr hge; nlinarith
    · have h2 := (hf_sector (V s) habs_lt).2 hle
      have hsub_nn : 0 ≤ V_inf_p - V s := sub_nonneg.mpr hle; nlinarith
  have hbound := (ODE.le_of_hasDerivWithinAt_le_neg_below_barrier (by positivity) hB_pos
    hW_cont hW_rd hW0_le hdec ht).2
  refine le_of_sq_le_sq ?_ (by positivity)
  have hexp_sq : (Real.exp (-alpha_tilde * (t - t_op))) ^ 2 =
      Real.exp (-(2 * alpha_tilde) * (t - t_op)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    |V t - V_inf_p| ^ 2 = (V t - V_inf_p) ^ 2 := sq_abs _
    _ ≤ (V t_op - V_inf_p) ^ 2 * Real.exp (-(2 * alpha_tilde) * (t - t_op)) := hbound
    _ = (|V t_op - V_inf_p| * Real.exp (-alpha_tilde * (t - t_op))) ^ 2 := by
          rw [mul_pow, sq_abs, hexp_sq]

/-- **Two-sided local exponential stability at the exact asymptotic rate `α_p`**: for every
prescribed ball radius `rad > 0`, there exist `δ ∈ (0, rad)` and `C ≥ 1` such that any
postoperative trajectory starting within `|V(t_op) - V_{∞,p}| < δ` remains in the `rad`-ball
around `V_{∞,p}` and decays at the exact linearized rate `α_p`:
`|V(t) - V_{∞,p}| ≤ C |V(t_op) - V_{∞,p}| e^{-α_p (t - t_op)}` for all `t ≥ t_op`. -/
theorem postop_nonlinear_local_exp_decay_exactRate {rp Kpost lam V_inf_p rad : ℝ}
    (hrp : 0 < rp) (hKpost : 0 < Kpost)
    (hVinf_mem : V_inf_p ∈ Ioo (Kpost * Real.exp (-3)) Kpost)
    (hVinf_f : gompertzNecrosisRhs rp Kpost lam V_inf_p = 0)
    (hrad : 0 < rad) :
    let alpha_p : ℝ := rp * (1 - ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p))
    ∃ δ ∈ Ioo (0 : ℝ) rad, ∃ C ≥ (1 : ℝ),
      ∀ (t_op : ℝ) (V : ℝ → ℝ),
        ContinuousOn V (Ici t_op) →
        (∀ t ∈ Ici t_op,
          HasDerivWithinAt V (gompertzNecrosisRhs rp Kpost lam (V t)) (Ici t_op) t) →
        |V t_op - V_inf_p| < δ →
        ∀ t ∈ Ici t_op,
          |V t - V_inf_p| < rad ∧
          |V t - V_inf_p| ≤ C * Real.exp (-alpha_p * (t - t_op)) * |V t_op - V_inf_p| := by
  intro alpha_p
  have hVpeak_pos : 0 < Kpost * Real.exp (-3) := mul_pos hKpost (Real.exp_pos (-3))
  have hVinf_pos : 0 < V_inf_p := hVpeak_pos.trans hVinf_mem.1
  obtain ⟨_, hderiv_inf, _, halpha2, halpha_pos⟩ :=
    gompertzNecrosis_linearizedRate_eq hrp hKpost hVinf_pos hVinf_f
  have halpha_p_pos : 0 < alpha_p := by
    rw [show alpha_p = rp * (1 - ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p)) from rfl, ← halpha2]
    exact halpha_pos hVinf_mem.1
  have hderiv_inf' : HasDerivAt (gompertzNecrosisRhs rp Kpost lam) (-alpha_p) V_inf_p := by
    simpa [alpha_p, halpha2] using hderiv_inf
  let r : ℝ := min rad (V_inf_p / 2)
  have hr_pos : 0 < r := lt_min hrad (half_pos hVinf_pos)
  have hr_le_rad : r ≤ rad := min_le_left _ _
  have hr_le_half : r ≤ V_inf_p / 2 := min_le_right _ _
  have ho := hderiv_inf'.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨δ_o, hδ_o, hball⟩ := Metric.eventually_nhds_iff.mp (ho (half_pos halpha_p_pos))
  let δ₀ : ℝ := min (δ_o / 2) (r / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_o) (half_pos hr_pos)
  have hδ₀_lt_o : δ₀ < δ_o := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_o)
  have hδ₀_lt_r : δ₀ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  obtain ⟨δ₁, hδ₁_pos, hdecay₁⟩ :=
    postop_nonlinear_local_exp_decay hrp hKpost hVinf_mem hVinf_f
      (alpha_tilde := ((3 : ℝ) / 4) * alpha_p)
      (by dsimp [alpha_p] at halpha_p_pos ⊢; linarith)
      (by dsimp [alpha_p] at halpha_p_pos ⊢; linarith)
  let fp' : ℝ → ℝ := fun x ↦
    rp * Real.log (Kpost / x) - rp - ((2 : ℝ) / 3) * lam * x ^ (-(1 : ℝ) / 3)
  let M₂ : ℝ :=
    rp * (V_inf_p / 2)⁻¹ + ((2 : ℝ) / 9) * |lam| * (V_inf_p / 2) ^ (-(4 : ℝ) / 3)
  have hM₂_nonneg : 0 ≤ M₂ := by
    have h1 : 0 ≤ rp * (V_inf_p / 2)⁻¹ := by positivity
    have h2 : 0 ≤ ((2 : ℝ) / 9) * |lam| * (V_inf_p / 2) ^ (-(4 : ℝ) / 3) := by positivity
    dsimp [M₂]; linarith
  have hfp'_deriv : ∀ x > 0, HasDerivAt fp'
      (-rp * x⁻¹ + ((2 : ℝ) / 9) * lam * x ^ (-(4 : ℝ) / 3)) x := by
    intro x hx
    have hlog : HasDerivAt (fun y ↦ Real.log (Kpost / y)) (-x⁻¹) x := by
      have hdiv : HasDerivAt (fun y ↦ Kpost / y) (Kpost * (-x ^ 2)⁻¹) x := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id x).inv hx.ne').const_mul Kpost
      convert hdiv.log (div_ne_zero hKpost.ne' hx.ne') using 1
      field_simp [hKpost.ne', hx.ne']
    have hrpow : HasDerivAt (fun y ↦ ((2 : ℝ) / 3) * lam * y ^ (-(1 : ℝ) / 3))
        (((2 : ℝ) / 3) * lam * ((-(1 : ℝ) / 3) * x ^ ((-(1 : ℝ) / 3) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (((2 : ℝ) / 3) * lam)
    convert ((hlog.const_mul rp).sub_const rp).sub hrpow using 1
    rw [show (-(1 : ℝ) / 3) - 1 = -(4 : ℝ) / 3 by norm_num]; ring
  have hfp'_lip : ∀ x ∈ Ici (V_inf_p / 2), |fp' x + alpha_p| ≤ M₂ * |x - V_inf_p| := by
    intro x hx
    have hVinf_mem_half : V_inf_p ∈ Ici (V_inf_p / 2) := by
      simp only [mem_Ici]; linarith
    have hbound_d : ∀ y ∈ Ici (V_inf_p / 2),
        ‖-rp * y⁻¹ + ((2 : ℝ) / 9) * lam * y ^ (-(4 : ℝ) / 3)‖ ≤ M₂ := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (half_pos hVinf_pos) hy
      rw [Real.norm_eq_abs]
      have hinv : y⁻¹ ≤ (V_inf_p / 2)⁻¹ := inv_anti₀ (half_pos hVinf_pos) hy
      have hrp_le : y ^ (-(4 : ℝ) / 3) ≤ (V_inf_p / 2) ^ (-(4 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hVinf_pos) hy (by norm_num)
      calc
        |-rp * y⁻¹ + ((2 : ℝ) / 9) * lam * y ^ (-(4 : ℝ) / 3)|
            ≤ |-rp * y⁻¹| + |((2 : ℝ) / 9) * lam * y ^ (-(4 : ℝ) / 3)| := abs_add_le _ _
        _ = rp * y⁻¹ + ((2 : ℝ) / 9) * |lam| * y ^ (-(4 : ℝ) / 3) := by
              rw [abs_mul, abs_neg, abs_of_pos hrp, abs_of_pos (inv_pos.mpr hy_pos),
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ) / 9),
                abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
        _ ≤ rp * (V_inf_p / 2)⁻¹ + ((2 : ℝ) / 9) * |lam| * (V_inf_p / 2) ^ (-(4 : ℝ) / 3) := by
              gcongr
    have hmvt := (convex_Ici (V_inf_p / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hfp'_deriv y (lt_of_lt_of_le (half_pos hVinf_pos) hy)).hasDerivWithinAt)
      hbound_d hVinf_mem_half hx
    have hfp'_inf : fp' V_inf_p = -alpha_p := by
      dsimp [fp', alpha_p]
      have hlog_eq : rp * Real.log (Kpost / V_inf_p) = lam * V_inf_p ^ (-(1 : ℝ) / 3) :=
        (gompertzNecrosis_linearizedRate_eq hrp hKpost hVinf_pos hVinf_f).1
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hfp'_inf, sub_neg_eq_add] at hmvt
    exact hmvt
  have hrem_quad : ∀ y ∈ Ici (V_inf_p / 2),
      |gompertzNecrosisRhs rp Kpost lam y + alpha_p * (y - V_inf_p)| ≤
        M₂ * |y - V_inf_p| ^ 2 := by
    intro y hy
    let g : ℝ → ℝ := fun w ↦ gompertzNecrosisRhs rp Kpost lam w + alpha_p * (w - V_inf_p)
    have hg_deriv : ∀ w ∈ Ici (V_inf_p / 2),
        HasDerivWithinAt g (fp' w + alpha_p) (Ici (V_inf_p / 2)) w := by
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le (half_pos hVinf_pos) hw
      have hd1 :=
        (hasDerivAt_gompertzNecrosisRhs (r := rp) (lam := lam) hKpost hw_pos).hasDerivWithinAt
          (s := Ici (V_inf_p / 2))
      have hd2 := (((hasDerivAt_id w).sub_const V_inf_p).const_mul alpha_p).hasDerivWithinAt
        (s := Ici (V_inf_p / 2))
      refine (hd1.add hd2).congr_deriv ?_
      dsimp [fp']; ring
    let box : Set ℝ := Icc (min V_inf_p y) (max V_inf_p y)
    have hbox_sub : box ⊆ Ici (V_inf_p / 2) := by
      intro w hw
      simp only [box, mem_Icc, mem_Ici] at hw ⊢
      have hy' : V_inf_p / 2 ≤ y := mem_Ici.mp hy
      have hmin : V_inf_p / 2 ≤ min V_inf_p y := le_min (by linarith) hy'
      linarith [hw.1]
    have hbox_bound : ∀ w ∈ box, ‖fp' w + alpha_p‖ ≤ M₂ * |y - V_inf_p| := by
      intro w hw
      rw [Real.norm_eq_abs]
      simp only [box, mem_Icc] at hw
      have hw_dist : |w - V_inf_p| ≤ |y - V_inf_p| := by
        have h1 : w - V_inf_p ≤ |y - V_inf_p| := by
          have hmax : max V_inf_p y - V_inf_p ≤ |y - V_inf_p| := by
            rcases max_cases V_inf_p y with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h, sub_self]; exact abs_nonneg _
            · rw [h]; exact le_abs_self _
          linarith [hw.2]
        have h2 : -(w - V_inf_p) ≤ |y - V_inf_p| := by
          have hmin : V_inf_p - min V_inf_p y ≤ |y - V_inf_p| := by
            rcases min_cases V_inf_p y with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h, sub_self]; exact abs_nonneg _
            · rw [h]; linarith [neg_le_abs (y - V_inf_p)]
          linarith [hw.1]
        exact abs_le.mpr ⟨by linarith, h1⟩
      exact (hfp'_lip w (hbox_sub hw)).trans (mul_le_mul_of_nonneg_left hw_dist hM₂_nonneg)
    have hmvt :=
      (convex_Icc (min V_inf_p y) (max V_inf_p y)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw ↦ (hg_deriv w (hbox_sub hw)).mono hbox_sub)
        hbox_bound ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hg0 : g V_inf_p = 0 :=
      show gompertzNecrosisRhs rp Kpost lam V_inf_p + alpha_p * (V_inf_p - V_inf_p) = 0 by
        rw [hVinf_f]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hg0, sub_zero] at hmvt
    calc
      |g y| ≤ M₂ * |y - V_inf_p| * |y - V_inf_p| := hmvt
      _ = M₂ * |y - V_inf_p| ^ 2 := by ring
  let δ : ℝ := min δ₀ δ₁
  let C : ℝ := 1 + 2 * M₂ * r / alpha_p
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  have hδ_lt_rad : δ < rad := (min_le_left _ _).trans_lt (hδ₀_lt_r.trans_le hr_le_rad)
  have hC_ge : 1 ≤ C := by
    have hnonneg : 0 ≤ 2 * M₂ * r / alpha_p := by positivity
    dsimp [C]; linarith
  refine ⟨δ, ⟨hδ_pos, hδ_lt_rad⟩, C, hC_ge, fun t_op V hV_cont hV_deriv hV0 t ht ↦ ?_⟩
  let W : ℝ → ℝ := fun s ↦ (V s - V_inf_p) ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * (V s - V_inf_p) * gompertzNecrosisRhs rp Kpost lam (V s)
  have hW_cont : ContinuousOn W (Ici t_op) := (hV_cont.sub continuousOn_const).pow 2
  have hW_rd : ∀ s ∈ Ici t_op, HasDerivWithinAt W (W' s) (Ici s) s := by
    intro s hs
    convert (((hV_deriv s hs).sub_const V_inf_p).mono (Ici_subset_Ici.mpr hs)).pow 2 using 1
    dsimp [W']; ring
  have hW0_le : W t_op ≤ δ₀ ^ 2 := by
    dsimp [W]
    rw [← sq_abs]
    have hle : |V t_op - V_inf_p| ≤ δ₀ := (hV0.trans_le (min_le_left _ _)).le
    nlinarith [abs_nonneg (V t_op - V_inf_p)]
  have hdec : ∀ s ∈ Ici t_op, W s ≤ δ₀ ^ 2 → W' s ≤ -alpha_p * W s := by
    intro s _ hWs
    have habs_le : |V s - V_inf_p| ≤ δ₀ := by
      refine le_of_sq_le_sq ?_ hδ₀_pos.le
      simpa [W, sq_abs] using hWs
    have hrem := hball (by rw [Real.dist_eq]; exact habs_le.trans_lt hδ₀_lt_o)
    rw [hVinf_f, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hrem
    let u : ℝ := V s - V_inf_p
    let err : ℝ := gompertzNecrosisRhs rp Kpost lam (V s) + alpha_p * u
    have herr : |err| ≤ (alpha_p / 2) * |u| := by
      rw [show err = gompertzNecrosisRhs rp Kpost lam (V s) - (V s - V_inf_p) * (-alpha_p) by
        dsimp [err, u]; ring]
      exact hrem
    have hcross : u * err ≤ (alpha_p / 2) * u ^ 2 := by
      calc
        u * err ≤ |u * err| := le_abs_self _
        _ = |u| * |err| := abs_mul u err
        _ ≤ |u| * ((alpha_p / 2) * |u|) := mul_le_mul_of_nonneg_left herr (abs_nonneg u)
        _ = (alpha_p / 2) * u ^ 2 := by rw [← sq_abs u]; ring
    have hW'_eq : W' s = -2 * alpha_p * u ^ 2 + 2 * (u * err) := by
      dsimp [W', err, u]; ring
    dsimp only [W]
    change W' s ≤ -alpha_p * u ^ 2
    linarith
  have hball_all : ∀ s ∈ Ici t_op, |V s - V_inf_p| < r := by
    intro s hs
    have hWs := (ODE.le_of_hasDerivWithinAt_le_neg_below_barrier halpha_p_pos
      (sq_pos_of_pos hδ₀_pos) hW_cont hW_rd hW0_le hdec hs).1
    have hle : |V s - V_inf_p| ≤ δ₀ := by
      refine le_of_sq_le_sq ?_ hδ₀_pos.le
      simpa [W, sq_abs] using hWs
    exact hle.trans_lt hδ₀_lt_r
  refine ⟨(hball_all t ht).trans_le hr_le_rad, ?_⟩
  have hV_half_all : ∀ s ∈ Ici t_op, V_inf_p / 2 ≤ V s := by
    intro s hs
    have hlt := (hball_all s hs).trans_le hr_le_half
    linarith [(abs_lt.mp hlt).1]
  have hsub_decay : ∀ s ∈ Ici t_op,
      |V s - V_inf_p| ≤ |V t_op - V_inf_p| * Real.exp (-(((3 : ℝ) / 4) * alpha_p) * (s - t_op)) :=
    hdecay₁ t_op V (hV0.trans_le (min_le_right _ _)) fun s hs ↦
      ⟨lt_of_lt_of_le (half_pos hVinf_pos) (hV_half_all s hs), hV_deriv s hs⟩
  let z : ℝ → ℝ := fun s ↦ (V s - V_inf_p) * Real.exp (alpha_p * (s - t_op))
  let z' : ℝ → ℝ := fun s ↦
    (gompertzNecrosisRhs rp Kpost lam (V s) + alpha_p * (V s - V_inf_p)) *
      Real.exp (alpha_p * (s - t_op))
  have hz_cont : ContinuousOn z (Ici t_op) :=
    (hV_cont.sub continuousOn_const).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hz_deriv : ∀ s ∈ Ici t_op, HasDerivWithinAt z (z' s) (Ici t_op) s := by
    intro s hs
    have he : HasDerivAt (fun u ↦ Real.exp (alpha_p * (u - t_op)))
        (Real.exp (alpha_p * (s - t_op)) * (alpha_p * 1)) s :=
      (((hasDerivAt_id s).sub_const t_op).const_mul alpha_p).exp
    convert ((hV_deriv s hs).sub_const V_inf_p).mul he.hasDerivWithinAt using 1
    dsimp [z']; ring
  let A₀ : ℝ := M₂ * |V t_op - V_inf_p| ^ 2
  have hz'_bound : ∀ s ∈ Ici t_op,
      |z' s| ≤ A₀ * Real.exp (-(alpha_p / 2) * (s - t_op)) := by
    intro s hs
    have hrem := hrem_quad (V s) (hV_half_all s hs)
    have hdec := hsub_decay s hs
    have hsq : |V s - V_inf_p| ^ 2 ≤
        |V t_op - V_inf_p| ^ 2 * Real.exp (-((3 : ℝ) / 2) * alpha_p * (s - t_op)) := by
      calc
        |V s - V_inf_p| ^ 2
            ≤ (|V t_op - V_inf_p| * Real.exp (-(((3 : ℝ) / 4) * alpha_p) * (s - t_op))) ^ 2 := by
              gcongr
        _ = |V t_op - V_inf_p| ^ 2 *
              (Real.exp (-(((3 : ℝ) / 4) * alpha_p) * (s - t_op))) ^ 2 := by ring
        _ = |V t_op - V_inf_p| ^ 2 * Real.exp (-((3 : ℝ) / 2) * alpha_p * (s - t_op)) := by
              rw [← Real.exp_nat_mul]; congr 2; ring
    have hexp_combine :
        Real.exp (-((3 : ℝ) / 2) * alpha_p * (s - t_op)) * Real.exp (alpha_p * (s - t_op)) =
          Real.exp (-(alpha_p / 2) * (s - t_op)) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [z', A₀]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |gompertzNecrosisRhs rp Kpost lam (V s) + alpha_p * (V s - V_inf_p)| *
          Real.exp (alpha_p * (s - t_op))
          ≤ (M₂ * |V s - V_inf_p| ^ 2) * Real.exp (alpha_p * (s - t_op)) := by gcongr
      _ ≤ (M₂ * (|V t_op - V_inf_p| ^ 2 *
            Real.exp (-((3 : ℝ) / 2) * alpha_p * (s - t_op)))) *
            Real.exp (alpha_p * (s - t_op)) := by gcongr
      _ = M₂ * |V t_op - V_inf_p| ^ 2 *
            (Real.exp (-((3 : ℝ) / 2) * alpha_p * (s - t_op)) *
              Real.exp (alpha_p * (s - t_op))) := by ring
      _ = M₂ * |V t_op - V_inf_p| ^ 2 * Real.exp (-(alpha_p / 2) * (s - t_op)) := by
            rw [hexp_combine]
  let φ : ℝ → ℝ := fun s ↦ -(2 * A₀ / alpha_p) * Real.exp (-(alpha_p / 2) * (s - t_op))
  have hφ_deriv : ∀ s, HasDerivAt φ (A₀ * Real.exp (-(alpha_p / 2) * (s - t_op))) s := by
    intro s
    have he : HasDerivAt (fun u ↦ Real.exp (-(alpha_p / 2) * (u - t_op)))
        (Real.exp (-(alpha_p / 2) * (s - t_op)) * (-(alpha_p / 2) * 1)) s :=
      (((hasDerivAt_id s).sub_const t_op).const_mul (-(alpha_p / 2))).exp
    convert he.const_mul (-(2 * A₀ / alpha_p)) using 1
    field_simp [halpha_p_pos.ne']
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ_deriv s).continuousAt
  have hmono_sub : MonotoneOn (fun s ↦ φ s - z s) (Ici t_op) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t_op)
      (hφ_cont.continuousOn.sub hz_cont)
      (fun s hs ↦ ((hφ_deriv s).hasDerivWithinAt).sub
        ((hz_deriv s (interior_subset hs)).mono interior_subset)) ?_
    intro s hs
    have hbd := (abs_le.mp (hz'_bound s (interior_subset hs))).2
    linarith
  have hmono_add : MonotoneOn (fun s ↦ φ s + z s) (Ici t_op) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t_op)
      (hφ_cont.continuousOn.add hz_cont)
      (fun s hs ↦ ((hφ_deriv s).hasDerivWithinAt).add
        ((hz_deriv s (interior_subset hs)).mono interior_subset)) ?_
    intro s hs
    have hbd := (abs_le.mp (hz'_bound s (interior_subset hs))).1
    linarith
  have h1 := hmono_sub le_rfl ht ht
  have h2 := hmono_add le_rfl ht ht
  have hφ_diff : φ t - φ t_op ≤ 2 * A₀ / alpha_p := by
    dsimp [φ]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hnonneg : 0 ≤ (2 * A₀ / alpha_p) * Real.exp (-(alpha_p / 2) * (t - t_op)) := by
      have : 0 ≤ A₀ := by dsimp [A₀]; positivity
      positivity
    linarith
  have hz_abs : |z t - z t_op| ≤ 2 * A₀ / alpha_p := abs_le.mpr ⟨by linarith, by linarith⟩
  have hquad_lin : 2 * A₀ / alpha_p ≤ (2 * M₂ * r / alpha_p) * |V t_op - V_inf_p| := by
    have hV0_le_r : |V t_op - V_inf_p| ≤ r := (hball_all t_op le_rfl).le
    have hsq_le : |V t_op - V_inf_p| ^ 2 ≤ r * |V t_op - V_inf_p| := by
      calc
        |V t_op - V_inf_p| ^ 2 = |V t_op - V_inf_p| * |V t_op - V_inf_p| := sq _
        _ ≤ r * |V t_op - V_inf_p| := mul_le_mul_of_nonneg_right hV0_le_r (abs_nonneg _)
    have hA₀_le : A₀ ≤ M₂ * (r * |V t_op - V_inf_p|) :=
      mul_le_mul_of_nonneg_left hsq_le hM₂_nonneg
    calc
      2 * A₀ / alpha_p ≤ 2 * (M₂ * (r * |V t_op - V_inf_p|)) / alpha_p := by
        exact div_le_div_of_nonneg_right (by linarith) halpha_p_pos.le
      _ = (2 * M₂ * r / alpha_p) * |V t_op - V_inf_p| := by ring
  have hz_t_le : |z t| ≤ C * |V t_op - V_inf_p| := by
    have htri : |z t| ≤ |z t_op| + |z t - z t_op| := by
      calc
        |z t| = |z t_op + (z t - z t_op)| := by ring_nf
        _ ≤ |z t_op| + |z t - z t_op| := abs_add_le _ _
    have hz0 : |z t_op| = |V t_op - V_inf_p| := by
      simp [z]
    dsimp [C]
    linarith
  have hmul_exp := mul_le_mul_of_nonneg_right hz_t_le (Real.exp_pos (-alpha_p * (t - t_op))).le
  have hexp_cancel : Real.exp (alpha_p * (t - t_op)) * Real.exp (-alpha_p * (t - t_op)) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    |V t - V_inf_p|
        = |z t| * Real.exp (-alpha_p * (t - t_op)) := by
            dsimp [z]
            rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, hexp_cancel, mul_one]
    _ ≤ (C * |V t_op - V_inf_p|) * Real.exp (-alpha_p * (t - t_op)) := hmul_exp
    _ = C * Real.exp (-alpha_p * (t - t_op)) * |V t_op - V_inf_p| := by ring

/-- **Standing-hypothesis non-vacuity witness for postoperative stability**: under Table 3's
UPS parameters `r_p = 0.10`, `K_post = 300`, and `λ = 0.05 < gompertzMaxThreshold 0.10 300`,
there exist an equilibrium `V_{∞,p} ∈ (K_post e^{-3}, K_post)`, radius `rad = 1`, stability
constants `δ ∈ (0, 1)`, `C ≥ 1`, initial time `t_op ≥ 0`, and non-equilibrium postoperative
trajectory `V` with `V_{∞,p} < V(t_op)` and `|V(t_op) - V_{∞,p}| < δ` jointly satisfying all
hypotheses and decay conclusions of `postop_nonlinear_local_exp_decay_exactRate` and
`postop_nonlinear_exp_decay_above`. -/
theorem postop_nonlinear_local_exp_decay_exactRate_witness :
    let rp : ℝ := 0.10
    let Kpost : ℝ := 300
    let lam : ℝ := 0.05
    0 < rp ∧ 0 < Kpost ∧ 0 < lam ∧ lam < gompertzMaxThreshold rp Kpost ∧
    ∃ V_inf_p ∈ Ioo (Kpost * Real.exp (-3)) Kpost,
      gompertzNecrosisRhs rp Kpost lam V_inf_p = 0 ∧
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∃ t_op ≥ (0 : ℝ), ∃ V : ℝ → ℝ,
        V_inf_p < V t_op ∧
        |V t_op - V_inf_p| < δ ∧
        ContinuousOn V (Ici t_op) ∧
        (∀ t ∈ Ici t_op, V_inf_p ≤ V t ∧
          HasDerivWithinAt V (gompertzNecrosisRhs rp Kpost lam (V t)) (Ici t_op) t) ∧
        let alpha_p : ℝ := rp * (1 - ((1 : ℝ) / 3) * Real.log (Kpost / V_inf_p))
        ∀ t ∈ Ici t_op,
          |V t - V_inf_p| < 1 ∧
          |V t - V_inf_p| ≤ C * Real.exp (-alpha_p * (t - t_op)) * |V t_op - V_inf_p| ∧
          |V t - V_inf_p| ≤ |V t_op - V_inf_p| * Real.exp (-alpha_p * (t - t_op)) := by
  let rp : ℝ := 0.10
  let Kpost : ℝ := 300
  let lam : ℝ := 0.05
  have hrp : 0 < rp := by norm_num [rp]
  have hKpost : 0 < Kpost := by norm_num [Kpost]
  have hlam : 0 < lam := by norm_num [lam]
  have hlam_lt : lam < gompertzMaxThreshold rp Kpost := by
    rw [gompertzMaxThreshold_def]
    have hpow : (6 : ℝ) < Kpost ^ ((1 : ℝ) / 3) := by
      have h1 : ((6 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) < Kpost ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by positivity) (by norm_num [Kpost]) (by norm_num)
      rw [← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    have hexp : (0.36 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
    have hprod : (0.36 : ℝ) * 6 < Real.exp (-1) * Kpost ^ ((1 : ℝ) / 3) :=
      mul_lt_mul' hexp.le hpow (by positivity) (by positivity)
    dsimp [rp, lam]
    nlinarith
  obtain ⟨V_inf_p, hVinf_mem, _, hVinf_f, huniq, _, _⟩ :=
    postop_equilibrium_existsUnique hrp hKpost hlam hlam_lt
  obtain ⟨V_inf, hVinf'_mem, V₀, hV₀_mem, _, V, hV0, hV_sol, htend⟩ :=
    exists_neg_net_growth_without_extinction hrp hKpost hlam hlam_lt
  have hVinf'_pos : 0 < V_inf := (mul_pos hKpost (Real.exp_pos (-3))).trans hVinf'_mem.1
  have hf_zero : gompertzNecrosisRhs rp Kpost lam V_inf = 0 := by
    by_contra hne
    have hf_cont : ContinuousAt (gompertzNecrosisRhs rp Kpost lam) V_inf :=
      (hasDerivAt_gompertzNecrosisRhs hKpost hVinf'_pos).continuousAt
    have hftend : Tendsto (fun s ↦ gompertzNecrosisRhs rp Kpost lam (V s)) atTop
        (𝓝 (gompertzNecrosisRhs rp Kpost lam V_inf)) := hf_cont.tendsto.comp htend
    have hadd1 : Tendsto (fun s : ℝ ↦ s + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b - 1, fun s hs ↦ by linarith⟩
    have hdiff_tend : Tendsto (fun s ↦ V (s + 1) - V s) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self] using (htend.comp hadd1).sub htend
    have hhalf_pos : 0 < |gompertzNecrosisRhs rp Kpost lam V_inf| / 2 :=
      half_pos (abs_pos.mpr hne)
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hftend _ hhalf_pos
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hdiff_tend _ hhalf_pos
    let T : ℝ := max (max T₁ T₂) 0
    have hT0 : 0 ≤ T := le_max_right _ _
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope V
      (fun s ↦ gompertzNecrosisRhs rp Kpost lam (V s)) (lt_add_one T)
      (fun s hs ↦ (hV_sol s (hT0.trans hs.1)).2.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hV_sol s (hT0.trans hs.1.le)).2)
    rw [add_sub_cancel_left, div_one] at hslope
    have hd1 : |gompertzNecrosisRhs rp Kpost lam (V ξ) -
        gompertzNecrosisRhs rp Kpost lam V_inf| <
        |gompertzNecrosisRhs rp Kpost lam V_inf| / 2 := by
      simpa only [Real.dist_eq] using
        hT₁ ξ (((le_max_left T₁ T₂).trans (le_max_left _ 0)).trans hξ.1.le)
    have hd2 : |V (T + 1) - V T| < |gompertzNecrosisRhs rp Kpost lam V_inf| / 2 := by
      simpa only [Real.dist_eq, sub_zero] using
        hT₂ T ((le_max_right T₁ T₂).trans (le_max_left _ 0))
    have htri : |gompertzNecrosisRhs rp Kpost lam V_inf| ≤
        |gompertzNecrosisRhs rp Kpost lam (V ξ)| +
          |gompertzNecrosisRhs rp Kpost lam (V ξ) -
            gompertzNecrosisRhs rp Kpost lam V_inf| := by
      calc
        |gompertzNecrosisRhs rp Kpost lam V_inf|
            = |gompertzNecrosisRhs rp Kpost lam (V ξ) -
                (gompertzNecrosisRhs rp Kpost lam (V ξ) -
                  gompertzNecrosisRhs rp Kpost lam V_inf)| := by ring_nf
        _ ≤ |gompertzNecrosisRhs rp Kpost lam (V ξ)| +
              |gompertzNecrosisRhs rp Kpost lam (V ξ) -
                gompertzNecrosisRhs rp Kpost lam V_inf| := abs_sub _ _
    rw [hslope] at htri hd1
    exact lt_irrefl _ (htri.trans_lt ((add_lt_add hd2 hd1).trans_eq (add_halves _)))
  have hVinf_eq : V_inf = V_inf_p := huniq V_inf hVinf'_mem.1.le hf_zero
  subst hVinf_eq
  obtain ⟨δ, hδ_mem, C, hC_ge, hexact⟩ :=
    postop_nonlinear_local_exp_decay_exactRate hrp hKpost hVinf_mem hVinf_f zero_lt_one
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend δ hδ_mem.1
  let t_op : ℝ := max T 0
  have ht_op_nonneg : 0 ≤ t_op := le_max_right _ _
  have hVtop_lt : |V t_op - V_inf| < δ := by
    simpa only [Real.dist_eq] using hT t_op (le_max_left _ _)
  have hVtop_ge : V_inf ≤ V t_op := (hV_sol t_op ht_op_nonneg).1.1
  have hVtop_gt : V_inf < V t_op := by
    refine lt_of_le_of_ne hVtop_ge fun heq ↦ ?_
    let f' : ℝ → ℝ :=
      fun x ↦ rp * Real.log (Kpost / x) - rp - ((2 : ℝ) / 3) * lam * x ^ (-(1 : ℝ) / 3)
    have hf'_cont : ContinuousOn f' (Icc V_inf Kpost) := by
      have hdiv : ContinuousOn (fun x : ℝ ↦ Kpost / x) (Icc V_inf Kpost) :=
        continuousOn_const.div continuousOn_id (fun _ hx ↦ (hVinf'_pos.trans_le hx.1).ne')
      have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (Kpost / x)) (Icc V_inf Kpost) :=
        hdiv.log (fun _ hx ↦ (div_pos hKpost (hVinf'_pos.trans_le hx.1)).ne')
      have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) (Icc V_inf Kpost) :=
        continuousOn_id.rpow_const (fun _ hx ↦ Or.inl (hVinf'_pos.trans_le hx.1).ne')
      exact ((continuousOn_const.mul hlog).sub continuousOn_const).sub
        (continuousOn_const.mul hrpow)
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      ⟨V_inf, left_mem_Icc.mpr hVinf_mem.2.le⟩ hf'_cont.norm
    have hf_lip : ∀ y ∈ Icc V_inf Kpost,
        ‖gompertzNecrosisRhs rp Kpost lam y‖ ≤ ‖f' x₀‖ * ‖y - V_inf‖ := by
      intro y hy
      have hmvt := (convex_Icc V_inf Kpost).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z (hz : z ∈ Icc V_inf Kpost) ↦ (hasDerivAt_gompertzNecrosisRhs hKpost
          (hVinf'_pos.trans_le hz.1)).hasDerivWithinAt)
        (fun z hz ↦ hx₀ hz) ⟨le_rfl, hVinf_mem.2.le⟩ hy
      simpa only [hVinf_f, sub_zero] using hmvt
    let E : ℝ → ℝ := fun s ↦ V s - V_inf
    let E' : ℝ → ℝ := fun s ↦ gompertzNecrosisRhs rp Kpost lam (V s)
    have hE_zero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (K := ‖f' x₀‖) (a := 0) (b := t_op) (c := t_op) (f := E) (f' := E')
      (fun s hs ↦ ((hV_sol s hs.1).2.hasDerivWithinAt.mono Icc_subset_Ici_self).sub_const V_inf)
      (fun s hs ↦ hf_lip (V s) ⟨(hV_sol s hs.1).1.1, (hV_sol s hs.1).1.2.le⟩)
      ⟨ht_op_nonneg, le_rfl⟩ (by simp [E, heq.symm]) 0 ⟨le_rfl, ht_op_nonneg⟩
    dsimp [E] at hE_zero
    linarith [hV0, hV₀_mem.1]
  have hV_cont : ContinuousOn V (Ici t_op) :=
    fun t ht ↦ (hV_sol t (ht_op_nonneg.trans ht)).2.continuousAt.continuousWithinAt
  have hV_cond : ∀ t ∈ Ici t_op, V_inf ≤ V t ∧
      HasDerivWithinAt V (gompertzNecrosisRhs rp Kpost lam (V t)) (Ici t_op) t :=
    fun t ht ↦ ⟨(hV_sol t (ht_op_nonneg.trans ht)).1.1,
      (hV_sol t (ht_op_nonneg.trans ht)).2.hasDerivWithinAt⟩
  have h_exact := hexact t_op V hV_cont (fun t ht ↦ (hV_cond t ht).2) hVtop_lt
  have h_above := postop_nonlinear_exp_decay_above hrp hKpost hVinf_mem hVinf_f
    hVtop_ge rfl (fun t ht ↦ (hV_cond t ht).1) (fun t ht ↦ (hV_cond t ht).2)
  refine ⟨hrp, hKpost, hlam, hlam_lt, V_inf, hVinf_mem, hVinf_f, δ, hδ_mem, C, hC_ge,
    t_op, ht_op_nonneg, V, hVtop_gt, hVtop_lt, hV_cont, hV_cond, fun t ht ↦ ?_⟩
  exact ⟨(h_exact t ht).1, (h_exact t ht).2, h_above t ht⟩

/-! ### 5. Surgical Resection Operator Properties -/

/-- **Unique fixed point of the resection operator**: for `0 < η`, `R(V) = V` if and only if
`V = ε / η`. -/
theorem resectionOp_fixedPoint_iff {eta eps V : ℝ} (h_eta : 0 < eta) :
    resectionOp eta eps V = V ↔ V = resectionFixedPoint eta eps := by
  rw [resectionOp_apply, resectionFixedPoint_def]
  constructor
  · intro h
    have hmul : eta * V = eps := by linarith
    rw [eq_div_iff h_eta.ne']; linarith
  · intro h
    rw [h, one_sub_mul, sub_add_eq_add_sub, mul_div_cancel₀ _ h_eta.ne', add_sub_cancel_right]

/-- **Global contraction on `ℝ`**: for `0 < η < 1`, `resectionOp eta eps` is a strict contraction
with Lipschitz constant `1 - η`, so iterates converge to `resectionFixedPoint eta eps`. -/
theorem resectionOp_contractingWith {eta : ℝ} (h_eta_pos : 0 < eta) (h_eta_lt : eta < 1)
    (eps : ℝ) :
    ContractingWith ⟨1 - eta, sub_nonneg.mpr h_eta_lt.le⟩ (resectionOp eta eps) := by
  refine ⟨Subtype.mk_lt_mk.mpr (by linarith), lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, resectionOp_apply, resectionOp_apply]
  have hdiff : (1 - eta) * x + eps - ((1 - eta) * y + eps) = (1 - eta) * (x - y) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr h_eta_lt.le)]
  rfl

/-- **Forward invariance of `(0, ∞)` under resection**: for `η < 1` and `ε > 0`, `resectionOp`
maps `(0, ∞)` into `(0, ∞)`. -/
theorem resectionOp_mapsTo_Ioi {eta eps : ℝ} (h_eta_lt : eta < 1) (h_eps : 0 < eps) :
    MapsTo (resectionOp eta eps) (Ioi 0) (Ioi 0) := by
  intro V hV
  rw [mem_Ioi] at hV
  rw [mem_Ioi, resectionOp_apply]
  have h1 : 0 < 1 - eta := sub_pos.mpr h_eta_lt
  positivity

/-- **Global contraction on `(0, ∞)`**: restriction of `resectionOp eta eps` to `(0, ∞)` is a
`ContractingWith` map with Lipschitz constant `1 - η`. -/
theorem resectionOp_restrict_contractingWith {eta eps : ℝ}
    (h_eta_pos : 0 < eta) (h_eta_lt : eta < 1) (h_eps : 0 < eps) :
    ContractingWith ⟨1 - eta, sub_nonneg.mpr h_eta_lt.le⟩
      ((resectionOp_mapsTo_Ioi h_eta_lt h_eps).restrict (resectionOp eta eps) (Ioi 0) (Ioi 0)) :=
  (resectionOp_contractingWith h_eta_pos h_eta_lt eps).restrict
    (resectionOp_mapsTo_Ioi h_eta_lt h_eps)

/-- **Strict residual lower bound**: for `η < 1` and `V > 0`, `ε < R(V)`. -/
theorem resectionOp_gt_eps {eta eps V : ℝ} (h_eta_lt : eta < 1) (hV : 0 < V) :
    eps < resectionOp eta eps V := by
  rw [resectionOp_apply]; linarith [mul_pos (sub_pos.mpr h_eta_lt) hV]

/-- **Nonstrict residual lower bound**: for `η ≤ 1` and `0 ≤ V`, `ε ≤ R(V)`. -/
theorem resectionOp_ge_eps {eta eps V : ℝ} (h_eta_le : eta ≤ 1) (hV : 0 ≤ V) :
    eps ≤ resectionOp eta eps V := by
  rw [resectionOp_apply]; linarith [mul_nonneg (sub_nonneg.mpr h_eta_le) hV]

/-! ### 6. Critical Resection Ratio Trichotomy -/

/-- Exact net volume change `R(V_pre) - V_pre = η (V* - V_pre)` relative to the resection fixed
point `V* = ε / η`. -/
theorem resectionOp_sub_self {eta eps Vpre : ℝ} (h_eta : 0 < eta) :
    resectionOp eta eps Vpre - Vpre = eta * (resectionFixedPoint eta eps - Vpre) := by
  rw [resectionOp_apply, resectionFixedPoint_def]; field_simp [h_eta.ne']; ring

/-- Exact contraction error `R(V_pre) - V* = (1 - η)(V_pre - V*)` relative to `V* = ε / η`. -/
theorem resectionOp_sub_fixedPoint {eta eps Vpre : ℝ} (h_eta : 0 < eta) :
    resectionOp eta eps Vpre - resectionFixedPoint eta eps =
      (1 - eta) * (Vpre - resectionFixedPoint eta eps) := by
  rw [resectionOp_apply, resectionFixedPoint_def]; field_simp [h_eta.ne']; ring

/-- **Critical resection ratio trichotomy**: for `0 < η < 1`, `ε > 0`, and `V_pre > 0`, the ratio
`ζ = η V_pre / ε` classifies immediate surgical reduction (`ζ > 1`, `V* < R(V_pre) < V_pre`),
invariance (`ζ = 1`, `R(V_pre) = V*`), and residual-dominated increase (`ζ < 1`,
`V_pre < R(V_pre) < V*`). -/
theorem criticalResectionRatio_trichotomy {eta eps Vpre : ℝ}
    (h_eta_pos : 0 < eta) (h_eta_lt : eta < 1) (h_eps : 0 < eps) :
    let Vstar := resectionFixedPoint eta eps
    let zeta := criticalResectionRatio eta eps Vpre
    let Vres := resectionOp eta eps Vpre
    (1 < zeta ↔ Vstar < Vpre) ∧
      (1 < zeta → Vstar < Vres ∧ Vres < Vpre) ∧
      (zeta = 1 ↔ Vpre = Vstar) ∧
      (zeta = 1 → Vres = Vstar) ∧
      (zeta < 1 ↔ Vpre < Vstar) ∧
      (zeta < 1 → Vpre < Vres ∧ Vres < Vstar) := by
  intro Vstar zeta Vres
  have h1_eta : 0 < 1 - eta := sub_pos.mpr h_eta_lt
  have hgt : 1 < zeta ↔ Vstar < Vpre := by
    dsimp [zeta, Vstar]
    rw [criticalResectionRatio_def, resectionFixedPoint_def,
      one_lt_div h_eps, div_lt_iff₀ h_eta_pos]
    ring_nf
  have heq : zeta = 1 ↔ Vpre = Vstar := by
    dsimp [zeta, Vstar]
    rw [criticalResectionRatio_def, resectionFixedPoint_def, div_eq_one_iff_eq h_eps.ne',
      eq_div_iff h_eta_pos.ne']
    ring_nf
  have hlt : zeta < 1 ↔ Vpre < Vstar := by
    dsimp [zeta, Vstar]
    rw [criticalResectionRatio_def, resectionFixedPoint_def,
      div_lt_one h_eps, lt_div_iff₀ h_eta_pos]
    ring_nf
  refine ⟨hgt, fun h ↦ ?_, heq, fun h ↦ ?_, hlt, fun h ↦ ?_⟩
  · have hV : Vstar < Vpre := hgt.mp h
    have hd1 : Vres - Vpre = eta * (Vstar - Vpre) := resectionOp_sub_self h_eta_pos
    have hd2 : Vres - Vstar = (1 - eta) * (Vpre - Vstar) := resectionOp_sub_fixedPoint h_eta_pos
    exact ⟨by nlinarith, by nlinarith⟩
  · have hV : Vpre = Vstar := heq.mp h
    have hd2 : Vres - Vstar = (1 - eta) * (Vpre - Vstar) := resectionOp_sub_fixedPoint h_eta_pos
    rw [hV, sub_self, mul_zero, sub_eq_zero] at hd2; exact hd2
  · have hV : Vpre < Vstar := hlt.mp h
    have hd1 : Vres - Vpre = eta * (Vstar - Vpre) := resectionOp_sub_self h_eta_pos
    have hd2 : Vres - Vstar = (1 - eta) * (Vpre - Vstar) := resectionOp_sub_fixedPoint h_eta_pos
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### 7. Adjuvant Kill-Rate Threshold and Therapeutic Window -/

/-- **Adjuvant kill-rate condition**: for `V_crit > 0`, the augmented postoperative growth rate
`f_p(V_crit) - δ V_crit` is nonpositive if and only if
`δ ≥ r_p ln(K_post / V_crit) - λ V_crit^{-1/3}`. -/
theorem adjuvant_kill_rate_iff {rp Kpost lam Vcrit delta : ℝ} (hVcrit : 0 < Vcrit) :
    gompertzNecrosisRhs rp Kpost lam Vcrit - delta * Vcrit ≤ 0 ↔
      rp * Real.log (Kpost / Vcrit) - lam * Vcrit ^ (-(1 : ℝ) / 3) ≤ delta := by
  rw [gompertzNecrosisRhs_apply]
  have hdiv_rpow : Vcrit ^ ((2 : ℝ) / 3) / Vcrit = Vcrit ^ (-(1 : ℝ) / 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one Vcrit, ← Real.rpow_add hVcrit]; norm_num
  have hquot : (rp * Vcrit * Real.log (Kpost / Vcrit) - lam * Vcrit ^ ((2 : ℝ) / 3) -
      delta * Vcrit) / Vcrit =
      rp * Real.log (Kpost / Vcrit) - lam * Vcrit ^ (-(1 : ℝ) / 3) - delta := by
    calc
      (rp * Vcrit * Real.log (Kpost / Vcrit) - lam * Vcrit ^ ((2 : ℝ) / 3) - delta * Vcrit) / Vcrit
          = rp * Real.log (Kpost / Vcrit) * (Vcrit / Vcrit) -
              lam * (Vcrit ^ ((2 : ℝ) / 3) / Vcrit) - delta * (Vcrit / Vcrit) := by ring
      _ = rp * Real.log (Kpost / Vcrit) - lam * Vcrit ^ (-(1 : ℝ) / 3) - delta := by
            rw [div_self hVcrit.ne', hdiv_rpow]; ring
  constructor
  · intro h
    have hq := div_nonpos_of_nonpos_of_nonneg h hVcrit.le; rw [hquot] at hq; linarith
  · intro h
    have hq : rp * Real.log (Kpost / Vcrit) - lam * Vcrit ^ (-(1 : ℝ) / 3) - delta ≤ 0 := by
      linarith
    rw [← hquot] at hq
    exact (div_nonpos_iff.mp hq).elim (fun h1 ↦ by linarith [h1.2]) (fun h2 ↦ h2.1)

/-- **UPS numerical adjuvant threshold check**: for `r_p = 0.10`, `K_post = 300`, `λ = 0.05`, and
`V_crit = 24.6`, the required adjuvant kill rate exceeds `0.23 day^{-1}`. -/
theorem ups_adjuvant_kill_rate_gt :
    (23 : ℝ) / 100 < (0.10 : ℝ) * Real.log (300 / 24.6) - 0.05 * (24.6 : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hlog : (5 : ℝ) / 2 < Real.log (300 / 24.6) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp5 : (Real.exp ((5 : ℝ) / 2)) ^ 2 < (300 / 24.6 : ℝ) ^ 2 := by
      have hsq : (Real.exp ((5 : ℝ) / 2)) ^ 2 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      rw [hsq]
      calc
        (Real.exp 1) ^ 5 < (2.7182818286 : ℝ) ^ 5 := by gcongr
        _ < (300 / 24.6 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.exp_pos ((5 : ℝ) / 2)]
  have hrpow : (24.6 : ℝ) ^ (-(1 : ℝ) / 3) < 10 / 29 := by
    have hcube : (2.9 : ℝ) < (24.6 : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : ((2.9 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) < (24.6 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h1; simpa using h1
    have hneg : (24.6 : ℝ) ^ (-(1 : ℝ) / 3) = ((24.6 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (by norm_num)]
    rw [hneg]
    calc
      ((24.6 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ < (2.9 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hcube
      _ = 10 / 29 := by norm_num
  linarith

/-- **Forward invariance under supercritical adjuvant therapy**: if `V_crit > 0` and
`δ ≥ r_p ln(K_post / V_crit) - λ V_crit^{-1/3}`, then any positive postoperative trajectory under
adjuvant therapy `V'(t) = f_p(V(t)) - δ V(t)` with `V(t_op) ≤ V_crit` satisfies
`V(t) ≤ V_crit` for all `t ≥ t_op`. -/
theorem adjuvant_invariant_below_threshold {rp Kpost lam Vcrit delta t_op : ℝ} {V : ℝ → ℝ}
    (hrp : 0 < rp) (hKpost : 0 < Kpost) (hlam : 0 < lam) (hVcrit : 0 < Vcrit)
    (hdelta : rp * Real.log (Kpost / Vcrit) - lam * Vcrit ^ (-(1 : ℝ) / 3) ≤ delta)
    (hV_op : V t_op ≤ Vcrit)
    (hV_pos : ∀ t ∈ Ici t_op, 0 < V t)
    (hV_deriv : ∀ t ∈ Ici t_op,
      HasDerivWithinAt V (gompertzNecrosisRhs rp Kpost lam (V t) - delta * V t) (Ici t_op) t) :
    ∀ t ∈ Ici t_op, V t ≤ Vcrit := by
  let F : ℝ → ℝ := fun x ↦ gompertzNecrosisRhs rp Kpost lam x - delta * x
  have hscale_pos : 0 < rp * Vcrit + lam := by positivity
  have hscaled : F Vcrit / (rp * Vcrit + lam) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg ((adjuvant_kill_rate_iff hVcrit).mpr hdelta) hscale_pos.le
  have hF_le : F Vcrit ≤ 0 :=
    (div_nonpos_iff.mp hscaled).elim (fun h ↦ by linarith [h.2]) (fun h ↦ h.1)
  have hF_contDiff : ContDiffOn ℝ 1 F (Ioi 0) := by
    have h1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ rp * x * Real.log (Kpost / x)) (Ioi 0) :=
      ((contDiff_const.mul contDiff_id).contDiffOn).mul
        ((contDiff_const.contDiffOn.div contDiff_id.contDiffOn fun _ hx ↦ ne_of_gt hx).log
          fun _ hx ↦ div_ne_zero hKpost.ne' (ne_of_gt hx))
    have h2 : ContDiffOn ℝ 1 (fun x : ℝ ↦ lam * x ^ ((2 : ℝ) / 3)) (Ioi 0) :=
      contDiff_const.contDiffOn.mul fun _ hx ↦
        (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
    have h3 : ContDiffOn ℝ 1 (fun x : ℝ ↦ delta * x) (Ioi 0) :=
      contDiff_const.contDiffOn.mul contDiff_id.contDiffOn
    have hfun : F =
        fun x ↦ rp * x * Real.log (Kpost / x) - lam * x ^ ((2 : ℝ) / 3) - delta * x := by
      ext x; rfl
    rw [hfun]
    exact (h1.sub h2).sub h3
  have hV_cont : ContinuousOn V (Ici t_op) := fun t ht ↦ (hV_deriv t ht).continuousWithinAt
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁_ge, ht₁_gt⟩ := hnot
  let S : Set ℝ := {s ∈ Icc t_op t₁ | V s ≤ Vcrit}
  have hS_closed : IsClosed S :=
    (hV_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨t_op, ⟨le_rfl, ht₁_ge⟩, hV_op⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let tstar : ℝ := sSup S
  have htstar : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_lt : tstar < t₁ :=
    lt_of_le_of_ne htstar.1.2 (fun h ↦ by linarith [h ▸ htstar.2, ht₁_gt])
  have hgt_above : ∀ s ∈ Ioc tstar t₁, Vcrit < V s := by
    intro s hs
    by_contra hle
    have hs_mem : s ∈ S := ⟨⟨htstar.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩
    exact not_lt_of_ge (le_csSup hS_bdd hs_mem) hs.1
  have htstar_V : V tstar = Vcrit := by
    refine le_antisymm htstar.2 ?_
    by_contra hlt
    have hlt' : V tstar < Vcrit := not_le.mp hlt
    obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := Metric.continuousWithinAt_iff.mp
      ((hV_cont.mono Icc_subset_Ici_self) tstar htstar.1) (Vcrit - V tstar) (sub_pos.mpr hlt')
    let s : ℝ := min t₁ (tstar + δ₀ / 2)
    have htstar_lt_s : tstar < s := lt_min htstar_lt (by linarith)
    have hs_le_t₁ : s ≤ t₁ := min_le_left _ _
    have hs_mem : s ∈ Icc t_op t₁ := ⟨htstar.1.1.trans htstar_lt_s.le, hs_le_t₁⟩
    have hdist_s : dist s tstar < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htstar_lt_s)]
      have : s ≤ tstar + δ₀ / 2 := min_le_right _ _
      linarith
    have hVs_lt : V s < Vcrit := by
      have hd := hδ₀_lt hs_mem hdist_s
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    linarith [hgt_above s ⟨htstar_lt_s, hs_le_t₁⟩]
  rcases lt_or_eq_of_le hF_le with hF_lt | hF_eq
  · have hF_contAt : ContinuousAt F Vcrit :=
      hF_contDiff.continuousOn.continuousAt (Ioi_mem_nhds hVcrit)
    have hFV_contWithin : ContinuousWithinAt (fun s ↦ F (V s)) (Icc t_op t₁) tstar := by
      have h1 : ContinuousAt F (V tstar) := by rwa [htstar_V]
      exact h1.comp_continuousWithinAt (hV_cont.mono Icc_subset_Ici_self tstar htstar.1)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_neg⟩ := Metric.continuousWithinAt_iff.mp
      hFV_contWithin (-F Vcrit) (neg_pos.mpr hF_lt)
    let t₂ : ℝ := min t₁ (tstar + δ₂ / 2)
    have htstar_lt_t₂ : tstar < t₂ := lt_min htstar_lt (by linarith)
    have ht₂_le_t₁ : t₂ ≤ t₁ := min_le_left _ _
    have hanti : AntitoneOn V (Icc tstar t₂) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc tstar t₂)
        (hV_cont.mono fun _ hu ↦ htstar.1.1.trans (mem_Icc.mp hu).1)
        (fun s hs ↦ ((hV_deriv s (htstar.1.1.trans (interior_subset hs).1)).mono
          fun _ hu ↦ htstar.1.1.trans (mem_Icc.mp hu).1).mono interior_subset) ?_
      intro s hs
      rw [interior_Icc] at hs
      have hs_mem : s ∈ Icc t_op t₁ := ⟨htstar.1.1.trans hs.1.le, hs.2.le.trans ht₂_le_t₁⟩
      have hdist : dist s tstar < δ₂ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have : t₂ ≤ tstar + δ₂ / 2 := min_le_right _ _
        linarith [hs.2]
      have hd := hδ₂_neg hs_mem hdist
      rw [Real.dist_eq, htstar_V] at hd
      linarith [(abs_lt.mp hd).2]
    have hV_t₂_le : V t₂ ≤ V tstar :=
      hanti ⟨le_rfl, htstar_lt_t₂.le⟩ ⟨htstar_lt_t₂.le, le_rfl⟩ htstar_lt_t₂.le
    linarith [htstar_V, hgt_above t₂ ⟨htstar_lt_t₂, ht₂_le_t₁⟩]
  · let T : ℝ := t₁ - tstar
    have hT_pos : 0 < T := sub_pos.mpr htstar_lt
    let γ₁ : ℝ → ℝ := fun u ↦ V (tstar + u)
    have hsub_Icc : ∀ u ∈ Icc 0 T, tstar + u ∈ Ici t_op := fun u hu ↦ by
      simp only [mem_Ici]
      linarith [htstar.1.1, hu.1]
    have hγ₁_cont : ContinuousOn γ₁ (Icc 0 T) :=
      hV_cont.comp (continuous_const.add continuous_id).continuousOn hsub_Icc
    have hγ₁_deriv : ∀ u ∈ Icc 0 T, HasDerivWithinAt γ₁ (F (γ₁ u)) (Icc 0 T) u := by
      intro u hu
      have hshift : HasDerivWithinAt (fun w : ℝ ↦ tstar + w) 1 (Icc 0 T) u :=
        ((hasDerivAt_id u).const_add tstar).hasDerivWithinAt
      have hcomp := (hV_deriv (tstar + u) (hsub_Icc u hu)).comp u hshift hsub_Icc
      simpa only [Function.comp_def, mul_one] using hcomp
    obtain ⟨u_min, hu_min, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT_pos.le⟩ hγ₁_cont
    obtain ⟨u_max, _, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT_pos.le⟩ hγ₁_cont
    let m : ℝ := min (γ₁ u_min) Vcrit
    let M : ℝ := max (γ₁ u_max) Vcrit
    have hm_pos : 0 < m := lt_min (hV_pos _ (hsub_Icc u_min hu_min)) hVcrit
    have hm_le_M : m ≤ M :=
      (min_le_right _ _).trans (le_max_right _ _)
    have hγ₁_box : ∀ u ∈ Icc 0 T, γ₁ u ∈ Icc m M := fun u hu ↦
      ⟨(min_le_left _ _).trans (hmin hu), (hmax hu).trans (le_max_left _ _)⟩
    have hVcrit_box : Vcrit ∈ Icc m M := ⟨min_le_right _ _, le_max_right _ _⟩
    let F' : ℝ → ℝ := fun x ↦
      rp * Real.log (Kpost / x) - rp - ((2 : ℝ) / 3) * lam * x ^ (-(1 : ℝ) / 3) - delta
    have hF_deriv : ∀ x ∈ Icc m M, HasDerivAt F (F' x) x := by
      intro x hx
      have hx_pos : 0 < x := hm_pos.trans_le hx.1
      refine ((hasDerivAt_gompertzNecrosisRhs hKpost hx_pos).sub
        ((hasDerivAt_id x).const_mul delta)).congr_deriv ?_
      dsimp [F']; ring
    have hF'_cont : ContinuousOn F' (Icc m M) := by
      have hdiv : ContinuousOn (fun x : ℝ ↦ Kpost / x) (Icc m M) :=
        continuousOn_const.div continuousOn_id (fun _ hx ↦ (hm_pos.trans_le hx.1).ne')
      have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (Kpost / x)) (Icc m M) :=
        hdiv.log (fun _ hx ↦ (div_pos hKpost (hm_pos.trans_le hx.1)).ne')
      have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) (Icc m M) :=
        continuousOn_id.rpow_const (fun _ hx ↦ Or.inl (hm_pos.trans_le hx.1).ne')
      exact (((continuousOn_const.mul hlog).sub continuousOn_const).sub
        (continuousOn_const.mul hrpow)).sub continuousOn_const
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨Vcrit, hVcrit_box⟩ hF'_cont.norm
    have hF_lip : ∀ y ∈ Icc m M, ‖F y‖ ≤ ‖F' x₀‖ * ‖y - Vcrit‖ := by
      intro y hy
      have hmvt := (convex_Icc m M).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hF_deriv z hz).hasDerivWithinAt) (fun z hz ↦ hx₀ hz) hVcrit_box hy
      simpa only [hF_eq, sub_zero] using hmvt
    let E : ℝ → ℝ := fun u ↦ γ₁ u - Vcrit
    let E' : ℝ → ℝ := fun u ↦ F (γ₁ u)
    have hE_zero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (K := ‖F' x₀‖) (a := 0) (b := T) (c := 0) (f := E) (f' := E')
      (fun u hu ↦ (hγ₁_deriv u hu).sub_const Vcrit)
      (fun u hu ↦ hF_lip (γ₁ u) (hγ₁_box u hu))
      ⟨le_rfl, hT_pos.le⟩ (by simp [E, γ₁, htstar_V]) T ⟨hT_pos.le, le_rfl⟩
    simp only [E, γ₁, T, add_sub_cancel] at hE_zero
    linarith

/-- **Necessity of the adjuvant kill-rate threshold**: if `V_crit > 0` and
`δ < r_p ln(K_post / V_crit) - λ V_crit^{-1/3}`, then any positive trajectory starting at
`V(t_op) = V_crit` satisfies `V(t) > V_crit` for all `t > t_op`, so `(0, V_crit]` is not
forward invariant under `V'(t) = f_p(V(t)) - δ V(t)`. -/
theorem adjuvant_not_invariant_of_lt_threshold {rp Kpost lam Vcrit delta t_op : ℝ} {V : ℝ → ℝ}
    (hVcrit : 0 < Vcrit)
    (hdelta : delta < rp * Real.log (Kpost / Vcrit) - lam * Vcrit ^ (-(1 : ℝ) / 3))
    (hV_op : V t_op = Vcrit)
    (hV_sol : ∀ t ∈ Ici t_op, 0 < V t ∧
      HasDerivWithinAt V (gompertzNecrosisRhs rp Kpost lam (V t) - delta * V t) (Ici t_op) t) :
    ∀ t > t_op, Vcrit < V t := by
  let F : ℝ → ℝ := fun x ↦ gompertzNecrosisRhs rp Kpost lam x - delta * x
  have hF_pos : 0 < F Vcrit :=
    not_le.mp ((mt (adjuvant_kill_rate_iff hVcrit).mp) (not_le.mpr hdelta))
  have hV_cont : ContinuousOn V (Ici t_op) := fun t ht ↦ (hV_sol t ht).2.continuousWithinAt
  have hslope_top : Tendsto (slope V t_op) (𝓝[>] t_op) (𝓝 (F Vcrit)) := by
    have hd : HasDerivWithinAt V (F Vcrit) (Ici t_op) t_op := by
      simpa only [F, hV_op] using (hV_sol t_op le_rfl).2
    exact (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono t_op (fun _ (hs : t_op < _) ↦ ⟨hs.le, hs.ne'⟩))
  obtain ⟨r, hr_pos, hr_gt⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hslope_top.eventually (Ioi_mem_nhds hF_pos)))
  intro t₁ ht₁
  by_contra hnot
  have ht₁_le : V t₁ ≤ Vcrit := not_lt.mp hnot
  let a : ℝ := t_op + min (r / 2) ((t₁ - t_op) / 2)
  have ht_op_lt_a : t_op < a := by
    have hmin_pos : 0 < min (r / 2) ((t₁ - t_op) / 2) :=
      lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr ht₁))
    linarith
  have ha_lt_t₁ : a < t₁ := by
    have hmin_le : min (r / 2) ((t₁ - t_op) / 2) ≤ (t₁ - t_op) / 2 := min_le_right _ _
    linarith
  have hgt_early : ∀ s ∈ Ioc t_op a, Vcrit < V s := by
    intro s hs
    have hdist : dist s t_op < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      have hmin_le : min (r / 2) ((t₁ - t_op) / 2) ≤ r / 2 := min_le_left _ _
      linarith [hs.2]
    have hsl := hr_gt hdist hs.1
    rw [slope_def_field, hV_op] at hsl
    have hnum_pos : 0 < V s - Vcrit :=
      (div_pos_iff.mp hsl).elim (fun h ↦ h.1) (fun h ↦ by linarith [hs.1, h.2])
    linarith
  let S : Set ℝ := {s ∈ Icc a t₁ | V s ≤ Vcrit}
  have hS_closed : IsClosed S :=
    (hV_cont.mono fun _ (hu : _ ∈ Icc a t₁) ↦
      ht_op_lt_a.le.trans hu.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨t₁, ⟨ha_lt_t₁.le, le_rfl⟩, ht₁_le⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  let tstar : ℝ := sInf S
  have htstar : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ha_lt_tstar : a < tstar := lt_of_le_of_ne htstar.1.1 fun h ↦ by
    have ha_gt := hgt_early a ⟨ht_op_lt_a, le_rfl⟩
    linarith [h ▸ htstar.2]
  have ht_op_lt_tstar : t_op < tstar := ht_op_lt_a.trans ha_lt_tstar
  have hgt_before : ∀ s ∈ Ico a tstar, Vcrit < V s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.2)
      (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstar.1.2⟩, not_lt.mp hle⟩)
  have htstar_V : V tstar = Vcrit := by
    refine le_antisymm htstar.2 ?_
    have hcont : ContinuousWithinAt V (Ico a tstar) tstar :=
      (hV_cont tstar ht_op_lt_tstar.le).mono fun _ hs ↦ ht_op_lt_a.le.trans hs.1
    have hne : (𝓝[Ico a tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ha_lt_tstar]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt_before s hs).le)
  have hd_at : HasDerivAt V (F Vcrit) tstar := by
    simpa only [F, htstar_V] using (hV_sol tstar ht_op_lt_tstar.le).2.hasDerivAt
      (Ici_mem_nhds ht_op_lt_tstar)
  have hslope_tstar : Tendsto (slope V tstar) (𝓝[<] tstar) (𝓝 (F Vcrit)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
      (nhdsWithin_mono tstar fun _ (hs : _ < tstar) ↦ ne_of_lt hs)
  obtain ⟨s, hs_pos, hs_Ioo⟩ :=
    ((hslope_tstar.eventually (Ioi_mem_nhds hF_pos)).and (Ioo_mem_nhdsLT ha_lt_tstar)).exists
  rw [slope_def_field, htstar_V] at hs_pos
  have hVs_lt : V s < Vcrit := by
    rcases div_pos_iff.mp hs_pos with h1 | h2
    · linarith [hs_Ioo.2, h1.2]
    · linarith [h2.1]
  linarith [hgt_before s ⟨hs_Ioo.1.le, hs_Ioo.2⟩]

/-- Positivity of the Gompertz therapeutic window bound for `0 < r_p` and
`0 < V_res < V_limit < K_post`. -/
theorem therapeuticWindowBound_pos {rp Kpost Vres Vlimit : ℝ}
    (hrp : 0 < rp) (hVres : 0 < Vres) (hVres_lt : Vres < Vlimit) (hVlimit_lt : Vlimit < Kpost) :
    0 < therapeuticWindowBound rp Kpost Vres Vlimit := by
  rw [therapeuticWindowBound_def]
  have hVlimit_pos : 0 < Vlimit := hVres.trans hVres_lt
  have h1 : 1 < Kpost / Vlimit := (one_lt_div hVlimit_pos).mpr hVlimit_lt
  have h2 : Kpost / Vlimit < Kpost / Vres :=
    div_lt_div_of_pos_left (hVlimit_pos.trans hVlimit_lt) hVres hVres_lt
  have hlog_lim : 0 < Real.log (Kpost / Vlimit) := Real.log_pos h1
  have hlog_lt : Real.log (Kpost / Vlimit) < Real.log (Kpost / Vres) :=
    Real.log_lt_log (by positivity) h2
  have hquot : 1 < Real.log (Kpost / Vres) / Real.log (Kpost / Vlimit) :=
    (one_lt_div hlog_lim).mpr hlog_lt
  exact mul_pos (one_div_pos.mpr hrp) (Real.log_pos hquot)

/-- Helper: Gompertz log-time potential `W(V) = -(1 / r_p) ln(ln(K_post / V))` on `(0, K_post)`. -/
private def gompertzLogPotential (rp Kpost V : ℝ) : ℝ :=
  -(1 / rp) * Real.log (Real.log (Kpost / V))

private lemma hasDerivAt_gompertzLogPotential {rp Kpost V : ℝ}
    (hrp : 0 < rp) (hV_pos : 0 < V) (hV_lt : V < Kpost) :
    HasDerivAt (gompertzLogPotential rp Kpost)
      (1 / (rp * V * Real.log (Kpost / V))) V := by
  have hK_pos : 0 < Kpost := hV_pos.trans hV_lt
  have hlog1_pos : 0 < Real.log (Kpost / V) :=
    Real.log_pos ((one_lt_div hV_pos).mpr hV_lt)
  have hlog1 : HasDerivAt (fun x ↦ Real.log (Kpost / x)) (-V⁻¹) V := by
    have hdiv : HasDerivAt (fun x ↦ Kpost / x) (Kpost * (-V ^ 2)⁻¹) V := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id V).inv hV_pos.ne').const_mul Kpost
    convert hdiv.log (div_ne_zero hK_pos.ne' hV_pos.ne') using 1
    field_simp [hK_pos.ne', hV_pos.ne']
  have hlog2 : HasDerivAt (fun x ↦ Real.log (Real.log (Kpost / x)))
      ((-V⁻¹) / Real.log (Kpost / V)) V :=
    hlog1.log hlog1_pos.ne'
  change HasDerivAt (fun x ↦ -(1 / rp) * Real.log (Real.log (Kpost / x))) _ V
  convert hlog2.const_mul (-(1 / rp)) using 1
  field_simp [hrp.ne', hV_pos.ne', hlog1_pos.ne']

private lemma gompertzLogPotential_sub_eq_window (rp Kpost Vres Vlimit : ℝ)
    (hVres : 0 < Vres) (hVres_lt : Vres < Vlimit) (hVlimit_lt : Vlimit < Kpost) :
    gompertzLogPotential rp Kpost Vlimit - gompertzLogPotential rp Kpost Vres =
      therapeuticWindowBound rp Kpost Vres Vlimit := by
  have hVlimit_pos : 0 < Vlimit := hVres.trans hVres_lt
  have hlog_lim : 0 < Real.log (Kpost / Vlimit) :=
    Real.log_pos ((one_lt_div hVlimit_pos).mpr hVlimit_lt)
  have hlog_res : 0 < Real.log (Kpost / Vres) :=
    Real.log_pos ((one_lt_div hVres).mpr (hVres_lt.trans hVlimit_lt))
  dsimp [gompertzLogPotential]
  rw [therapeuticWindowBound_def, Real.log_div hlog_res.ne' hlog_lim.ne']
  ring

private lemma gompertzLogPotential_strictMonoOn {rp Kpost : ℝ} (hrp : 0 < rp) :
    StrictMonoOn (gompertzLogPotential rp Kpost) (Ioo 0 Kpost) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 Kpost)
    (f' := fun V ↦ 1 / (rp * V * Real.log (Kpost / V)))
    (fun V hV ↦ (hasDerivAt_gompertzLogPotential hrp hV.1 hV.2).continuousAt.continuousWithinAt)
    (fun V hV ↦ by
      rw [interior_Ioo] at hV
      exact (hasDerivAt_gompertzLogPotential hrp hV.1 hV.2).hasDerivWithinAt) ?_
  intro V hV
  rw [interior_Ioo] at hV
  have hlog_pos : 0 < Real.log (Kpost / V) := Real.log_pos ((one_lt_div hV.1).mpr hV.2)
  exact one_div_pos.mpr (mul_pos (mul_pos hrp hV.1) hlog_pos)

private lemma gompertzLogPotential_sub_self_strictAntiOn {rp Kpost lam t_op t_int : ℝ}
    {V : ℝ → ℝ} (hrp : 0 < rp) (hlam : 0 < lam)
    (hV_sol : ∀ t ∈ Icc t_op t_int, 0 < V t ∧ V t < Kpost ∧
      HasDerivAt V (gompertzNecrosisRhs rp Kpost lam (V t)) t) :
    StrictAntiOn (fun t ↦ gompertzLogPotential rp Kpost (V t) - t) (Icc t_op t_int) := by
  have hΦ_deriv : ∀ t ∈ Icc t_op t_int,
      HasDerivAt (fun s ↦ gompertzLogPotential rp Kpost (V s) - s)
        (-(lam * (V t) ^ ((2 : ℝ) / 3)) / (rp * V t * Real.log (Kpost / V t))) t := by
    intro t ht
    obtain ⟨hVt_pos, hVt_lt, hVt_d⟩ := hV_sol t ht
    have hlog_pos : 0 < Real.log (Kpost / V t) := Real.log_pos ((one_lt_div hVt_pos).mpr hVt_lt)
    have hcomp := (hasDerivAt_gompertzLogPotential hrp hVt_pos hVt_lt).comp t hVt_d
    refine (hcomp.sub (hasDerivAt_id t)).congr_deriv ?_
    rw [gompertzNecrosisRhs_apply]
    field_simp [hrp.ne', hVt_pos.ne', hlog_pos.ne']
    ring
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t_op t_int)
    (fun t ht ↦ (hΦ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hΦ_deriv t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  obtain ⟨hVt_pos, hVt_lt, _⟩ := hV_sol t (interior_subset ht)
  have hlog_pos : 0 < Real.log (Kpost / V t) := Real.log_pos ((one_lt_div hVt_pos).mpr hVt_lt)
  have hnum : 0 < lam * (V t) ^ ((2 : ℝ) / 3) := by positivity
  have hden : 0 < rp * V t * Real.log (Kpost / V t) := by positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

/-- **Hitting-time lower bound**: because surface necrosis (`λ > 0`) slows growth below pure
Gompertz kinetics, the true time `t_int - t_op` to reach `V_limit` from `V_res` strictly exceeds
`therapeuticWindowBound rp Kpost Vres Vlimit`. -/
theorem therapeuticWindow_hitting_time_gt {rp Kpost lam Vres Vlimit t_op t_int : ℝ} {V : ℝ → ℝ}
    (hrp : 0 < rp) (hlam : 0 < lam) (hVres : 0 < Vres) (hVres_lt : Vres < Vlimit)
    (hVlimit_lt : Vlimit < Kpost) (ht_le : t_op ≤ t_int)
    (hV_op : V t_op = Vres) (hV_int : V t_int = Vlimit)
    (hV_sol : ∀ t ∈ Icc t_op t_int, 0 < V t ∧ V t < Kpost ∧
      HasDerivAt V (gompertzNecrosisRhs rp Kpost lam (V t)) t) :
    therapeuticWindowBound rp Kpost Vres Vlimit < t_int - t_op := by
  have ht_lt : t_op < t_int := lt_of_le_of_ne ht_le (fun h ↦ by linarith [h ▸ hV_op, hV_int])
  have hlt := gompertzLogPotential_sub_self_strictAntiOn hrp hlam hV_sol
    ⟨le_rfl, ht_lt.le⟩ ⟨ht_lt.le, le_rfl⟩ ht_lt
  dsimp only at hlt
  rw [hV_op, hV_int] at hlt
  rw [← gompertzLogPotential_sub_eq_window rp Kpost Vres Vlimit hVres hVres_lt hVlimit_lt]
  linarith

/-- **Clinical safety window guarantee**: if the delay `t_int - t_op` does not exceed
`therapeuticWindowBound rp Kpost Vres Vlimit`, then `V(t) ≤ V_limit` holds throughout
`[t_op, t_int]` (with strict inequality `V(t) < V_limit` for every `t ∈ (t_op, t_int]`). -/
theorem therapeuticWindow_safety_guarantee {rp Kpost lam Vres Vlimit t_op t_int : ℝ} {V : ℝ → ℝ}
    (hrp : 0 < rp) (hlam : 0 < lam) (hVres : 0 < Vres) (hVres_lt : Vres < Vlimit)
    (hVlimit_lt : Vlimit < Kpost) (ht_le : t_op ≤ t_int)
    (hwindow : t_int - t_op ≤ therapeuticWindowBound rp Kpost Vres Vlimit)
    (hV_op : V t_op = Vres)
    (hV_sol : ∀ t ∈ Icc t_op t_int, 0 < V t ∧ V t < Kpost ∧
      HasDerivAt V (gompertzNecrosisRhs rp Kpost lam (V t)) t) :
    (∀ t ∈ Icc t_op t_int, V t ≤ Vlimit) ∧
      (∀ t ∈ Ioc t_op t_int, V t < Vlimit) := by
  have hΦ_anti := gompertzLogPotential_sub_self_strictAntiOn hrp hlam hV_sol
  have hstrict : ∀ t ∈ Ioc t_op t_int, V t < Vlimit := by
    intro t ht
    have hlt := hΦ_anti ⟨le_rfl, ht_le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    dsimp only at hlt
    rw [hV_op] at hlt
    have hW_lt : gompertzLogPotential rp Kpost (V t) < gompertzLogPotential rp Kpost Vlimit := by
      have hw := hwindow
      rw [← gompertzLogPotential_sub_eq_window rp Kpost Vres Vlimit hVres hVres_lt hVlimit_lt] at hw
      linarith [ht.2]
    by_contra hnot
    have hge : Vlimit ≤ V t := not_lt.mp hnot
    have hmono := (gompertzLogPotential_strictMonoOn hrp).monotoneOn
      ⟨hVres.trans hVres_lt, hVlimit_lt⟩
      ⟨(hV_sol t ⟨ht.1.le, ht.2⟩).1, (hV_sol t ⟨ht.1.le, ht.2⟩).2.1⟩ hge
    linarith
  refine ⟨fun t ht ↦ ?_, hstrict⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · linarith [hV_op, hVres_lt]
  · exact (hstrict t ⟨hgt, ht.2⟩).le

/-- **UPS numerical therapeutic window check (`Corollary 3.2.1`)**: under Table 3's
`r_p = 0.10`, `K_post = 300`, `V_res = 25`, and `V_limit = 150`, the conservative window
`therapeuticWindowBound 0.10 300 25 150 = 10 ln(ln 12 / ln 2)` satisfies
`12.7 < therapeuticWindowBound 0.10 300 25 150 < 12.8`, so the clinical delay estimate
`Δt ≈ 10.3` days lies strictly inside the conservative window. -/
theorem ups_therapeuticWindowBound_bounds :
    (12.7 : ℝ) < therapeuticWindowBound 0.10 300 25 150 ∧
      therapeuticWindowBound 0.10 300 25 150 < 12.8 ∧
      (10.3 : ℝ) ≤ therapeuticWindowBound 0.10 300 25 150 := by
  rw [therapeuticWindowBound_def]
  have h300_25 : (300 : ℝ) / 25 = 2 ^ 2 * 3 := by norm_num
  have h300_150 : (300 : ℝ) / 150 = 2 := by norm_num
  have hlog12 : Real.log ((300 : ℝ) / 25) = 2 * Real.log 2 + Real.log 3 := by
    rw [h300_25, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog3_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hlog3_hi : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hquot_lo : (3.58 : ℝ) < Real.log ((300 : ℝ) / 25) / Real.log ((300 : ℝ) / 150) := by
    rw [hlog12, h300_150, lt_div_iff₀ hlog2_pos]
    nlinarith
  have hquot_hi : Real.log ((300 : ℝ) / 25) / Real.log ((300 : ℝ) / 150) < 3.585 := by
    rw [hlog12, h300_150, div_lt_iff₀ hlog2_pos]
    nlinarith
  have hexp_27_hi : Real.exp 0.27 < 1.311 := by
    have hbd := Real.exp_bound' (x := (0.27 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      pow_zero, pow_one] at hbd
    linarith
  have hexp_127_lt : Real.exp 1.27 < 3.58 := by
    have h127 : Real.exp (1.27 : ℝ) = Real.exp 1 * Real.exp 0.27 := by
      rw [← Real.exp_add]; norm_num
    rw [h127]
    nlinarith [Real.exp_one_lt_d9, hexp_27_hi, Real.exp_pos (0.27 : ℝ)]
  have hexp_28_lo : (1.3192 : ℝ) ≤ Real.exp 0.28 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (0.28 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one] at hsum
    linarith
  have hexp_128_gt : (3.585 : ℝ) < Real.exp 1.28 := by
    have h128 : Real.exp (1.28 : ℝ) = Real.exp 1 * Real.exp 0.28 := by
      rw [← Real.exp_add]; norm_num
    rw [h128]
    nlinarith [Real.exp_one_gt_d9, hexp_28_lo]
  have hlog_lo :
      (1.27 : ℝ) < Real.log (Real.log ((300 : ℝ) / 25) / Real.log ((300 : ℝ) / 150)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact hexp_127_lt.trans hquot_lo
  have hlog_hi : Real.log (Real.log ((300 : ℝ) / 25) / Real.log ((300 : ℝ) / 150)) < 1.28 := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    exact hquot_hi.trans hexp_128_gt
  refine ⟨by linarith, by linarith, by linarith⟩

end Papers.arxiv_2512_21620
