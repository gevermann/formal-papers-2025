module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Papers.arxiv_2510_22428.RegularityAndDerivatives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reference Profile, Small-`p₁` Exponent Matching, and Elementary Bounds

Foundational definitions and exact closed-form calculations for the heteroclinic counterexample
to `thm:GSP`, `rem:weaker`, and `lem:wm-var` (`arXiv:2510.22428`).

## Main declarations
- `rpow_sub_self_le`: elementary power inequality.
- `exists_p2_of_small_p1`, `abs_powerLawLambda_sub_half_le`: existence of $p_2 \in (1-10p_1, 1)$
  matching $\lambda(p_2) = \lambda(p_1) < 1/2$ for $0 < p_1 \le 1/200$.
- `fRef`, `wFn`, `fBase`, `fPert`, `tildeE`, `linKernel`: reference profile $1 + x$,
  decaying weight $\sqrt{x}/(1+x)$, multiplicative perturbation family, and linearization kernel.
- `fnF_fRef`, `fnH_fRef`, `fnG_fRef`, `normMomentA_fRef`, `normMomentB_fRef`,
  `normMomentC_fRef`, `theta_fRef`, `xBar_fRef`, `quadNormalizerD_fRef`,
  `hasGeometricScaling_fRef`, `linKernel_fRef`, `weightedKernelNorm_fRef_lt`,
  `ref_wm_discrepancy_at_one`: exact reference identities and $< 98/100$ contraction bound.
-/

public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Elementary Power and Exponential Inequalities -/

/-- For $z \in (0, 1]$ and $\varepsilon \in [0, 1/2]$,
$0 \le z^{1-\varepsilon} - z \le 2\varepsilon$. -/
theorem rpow_sub_self_le {z ε : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    0 ≤ z ^ (1 - ε) - z ∧ z ^ (1 - ε) - z ≤ 2 * ε := by
  have h_le : z ≤ z ^ (1 - ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by linarith : 1 - ε ≤ (1 : ℝ))
  refine ⟨sub_nonneg.mpr h_le, ?_⟩
  set t : ℝ := -Real.log z
  have ht0 : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hz0.le hz1)
  have hz_eq : z = Real.exp (-t) := by simp [t, Real.exp_log hz0]
  have hzr_eq : z ^ (1 - ε) = Real.exp (-(1 - ε) * t) := by
    rw [Real.rpow_def_of_pos hz0]; congr 1; dsimp [t]; ring
  have h_exp1 : 1 - ε * t ≤ Real.exp (-(ε * t)) := by
    linarith [Real.add_one_le_exp (-(ε * t))]
  have h_exp_pos1 : 0 < Real.exp (ε * t) := Real.exp_pos _
  have h_mul1 : (1 - ε * t) * Real.exp (ε * t) ≤ 1 := by
    calc (1 - ε * t) * Real.exp (ε * t) ≤ Real.exp (-(ε * t)) * Real.exp (ε * t) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_sub : Real.exp (ε * t) - 1 ≤ ε * t * Real.exp (ε * t) := by linarith
  have h_exp2 : 1 + (1 - ε) * t ≤ Real.exp ((1 - ε) * t) := by
    linarith [Real.add_one_le_exp ((1 - ε) * t)]
  have h_exp_pos2 : 0 < Real.exp (-((1 - ε) * t)) := Real.exp_pos _
  have h_te : (1 - ε) * t * Real.exp (-((1 - ε) * t)) ≤ 1 := by
    have hmul : (1 + (1 - ε) * t) * Real.exp (-((1 - ε) * t)) ≤
        Real.exp ((1 - ε) * t) * Real.exp (-((1 - ε) * t)) := by gcongr
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have h_te2 : t * Real.exp (-((1 - ε) * t)) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) * (t * Real.exp (-((1 - ε) * t))) ≤
        (1 - ε) * (t * Real.exp (-((1 - ε) * t))) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ht0 h_exp_pos2.le)
    linarith
  have h_factor : Real.exp (-(1 - ε) * t) - Real.exp (-t) =
      Real.exp (-t) * (Real.exp (ε * t) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; ring
  have h_recombine : Real.exp (-t) * (ε * t * Real.exp (ε * t)) =
      ε * (t * Real.exp (-((1 - ε) * t))) := by
    calc Real.exp (-t) * (ε * t * Real.exp (ε * t))
        = ε * (t * (Real.exp (-t) * Real.exp (ε * t))) := by ring
      _ = ε * (t * Real.exp (-t + ε * t)) := by rw [← Real.exp_add]
      _ = ε * (t * Real.exp (-((1 - ε) * t))) := by congr 3; ring
  calc z ^ (1 - ε) - z
      = Real.exp (-t) * (Real.exp (ε * t) - 1) := by rw [hzr_eq, hz_eq, h_factor]
    _ ≤ Real.exp (-t) * (ε * t * Real.exp (ε * t)) := by gcongr
    _ = ε * (t * Real.exp (-((1 - ε) * t))) := h_recombine
    _ ≤ ε * 2 := by gcongr
    _ = 2 * ε := by ring

/-! ### 2. Second Power-Law Exponent `p₂` for Small `p₁` -/

private noncomputable def logLam (p : ℝ) : ℝ :=
  Real.log (p + 1) - Real.log 2 - Real.log (2 * p + 1) + p * Real.log ((p + 2) / (p + 1))

private lemma powerLawLambda_eq_exp_logLam {p : ℝ} (hp : 0 ≤ p) :
    powerLawLambda p = Real.exp (logLam p) := by
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < p + 2 := by linarith
  have h2p1 : 0 < 2 * p + 1 := by linarith
  rw [powerLawLambda_def, Real.rpow_def_of_pos (div_pos hp2 hp1)]
  rw [logLam, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hp1,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log h2p1, mul_comm _ p]
  field_simp [hp1.ne', h2p1.ne']

private lemma logLam_zero : logLam 0 = -Real.log 2 := by simp [logLam]

private lemma logLam_one : logLam 1 = -Real.log 2 := by
  have h : Real.log (((1 : ℝ) + 2) / (1 + 1)) = Real.log 3 - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]; norm_num
  simp only [logLam]; norm_num [Real.log_div] at h ⊢; linarith

private noncomputable def logLamDeriv (p : ℝ) : ℝ :=
  Real.log ((p + 2) / (p + 1)) + (1 - p) / (p + 1) - 2 / (2 * p + 1) + p / (p + 2)

private lemma hasDerivAt_logLam {p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt logLam (logLamDeriv p) p := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have hp2 : p + 2 ≠ 0 := by linarith
  have h2p1 : 2 * p + 1 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (p + 1)) p := by
    simpa [one_div] using ((hasDerivAt_id p).add_const 1).log hp1
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (2 * x + 1)) (2 / (2 * p + 1)) p := by
    have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 p := by
      simpa using ((hasDerivAt_id p).const_mul 2).add_const 1
    simpa [div_eq_mul_inv, mul_comm] using h2x.log h2p1
  have hd_ratio : HasDerivAt (fun x : ℝ ↦ (x + 2) / (x + 1)) (-1 / (p + 1) ^ 2) p := by
    refine (((hasDerivAt_id p).add_const 2).div ((hasDerivAt_id p).add_const 1) hp1).congr_deriv ?_
    dsimp; field_simp [hp1]; ring
  have hd_mul : HasDerivAt (fun x : ℝ ↦ x * Real.log ((x + 2) / (x + 1)))
      (1 * Real.log ((p + 2) / (p + 1)) +
        p * ((-1 / (p + 1) ^ 2) * ((p + 2) / (p + 1))⁻¹)) p :=
    (hasDerivAt_id p).mul (hd_ratio.log (div_ne_zero hp2 hp1))
  refine (((hd1.sub_const (Real.log 2)).sub hd2).add hd_mul).congr_deriv ?_
  simp only [logLamDeriv]; field_simp [hp1, hp2, h2p1]; ring

private lemma two_div_le_log_add_two_div {p : ℝ} (hp : 0 ≤ p) :
    2 / (2 * p + 3) ≤ Real.log ((p + 2) / (p + 1)) := by
  set t : ℝ := 1 / (2 * p + 3)
  have ht0 : 0 < t := by positivity
  have ht_lt : t ≤ 1 / 3 := by
    dsimp [t]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  let h : ℝ → ℝ := fun s ↦ Real.log (1 + s) - Real.log (1 - s) - 2 * s
  let h' : ℝ → ℝ := fun s ↦ 2 * s ^ 2 / (1 - s ^ 2)
  have hderiv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt h (h' s) s := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hs2 : 1 - s ≠ 0 := by linarith [hs.2, ht_lt]
    have hs2sq : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2, ht_lt]
    have d1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa [one_div] using ((hasDerivAt_id s).const_add 1).log hs1
    have d2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - s)) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).const_sub 1).log hs2
    have d3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    refine ((d1.sub d2).sub d3).congr_deriv ?_
    dsimp [h']; field_simp [hs1, hs2, hs2sq]; ring
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope h h' ht0
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
  have hc_nonneg : 0 ≤ h' c := by
    have hc2 : c ^ 2 < 1 := by nlinarith [hc.1, hc.2, ht_lt]
    dsimp [h']; positivity
  have h_slope : 0 ≤ (h t - h 0) / (t - 0) := by rw [← hc_eq]; exact hc_nonneg
  have h_nonneg : 0 ≤ h t := by
    have hh0 : h 0 = 0 := by simp [h]
    rw [hh0, sub_zero, sub_zero, div_nonneg_iff] at h_slope
    rcases h_slope with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact hnum
    · linarith
  have h1t : 1 - t ≠ 0 := by linarith [ht_lt]
  have h2p3 : (2 * p + 3 : ℝ) ≠ 0 := by linarith
  have hp1 : p + 1 ≠ 0 := by linarith
  have h_ratio : (1 + t) / (1 - t) = (p + 2) / (p + 1) := by
    rw [div_eq_div_iff h1t hp1]
    dsimp [t]
    field_simp [h2p3]
    ring
  have h_log_eq : h t = Real.log ((p + 2) / (p + 1)) - 2 / (2 * p + 3) := by
    dsimp [h]; rw [← h_ratio, Real.log_div (by linarith) (by linarith [ht_lt])]; dsimp [t]; ring
  linarith

private lemma logLamDeriv_small_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 200) :
    -7 / 20 ≤ logLamDeriv p ∧ logLamDeriv p ≤ -1 / 4 := by
  have hlog_ub : Real.log ((p + 2) / (p + 1)) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hlog_lb : 2 / (2 * p + 3) ≤ Real.log ((p + 2) / (p + 1)) :=
    two_div_le_log_add_two_div hp0
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hrat_lb : -101 / 100 ≤ (1 - p) / (p + 1) - 2 / (2 * p + 1) + p / (p + 2) := by
    have h1 : 0 ≤ p / (p + 2) := by positivity
    have h2 : 0 ≤ (1 - p) / (p + 1) - 2 / (2 * p + 1) + 101 / 100 := by
      have heq : (1 - p) / (p + 1) - 2 / (2 * p + 1) + 101 / 100 =
          (2 * p ^ 2 + 203 * p + 1) / (100 * (p + 1) * (2 * p + 1)) := by
        field_simp [show p + 1 ≠ 0 by linarith, show 2 * p + 1 ≠ 0 by linarith]; ring
      rw [heq]; positivity
    linarith
  have hrat_ub : (1 - p) / (p + 1) - 2 / (2 * p + 1) + p / (p + 2) ≤ -95 / 100 := by
    have hdiv : 196 / 100 ≤ 2 / (2 * p + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hq1 : (1 - p) / (p + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : p / (p + 2) ≤ 1 / 100 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h2div : 66 / 100 ≤ 2 / (2 * p + 3) := by rw [le_div_iff₀ (by linarith)]; linarith
  exact ⟨by dsimp [logLamDeriv]; linarith, by dsimp [logLamDeriv]; linarith⟩

private lemma logLamDeriv_near_one_ge {p : ℝ} (hp0 : 19 / 20 ≤ p) (hp1 : p ≤ 1) :
    1 / 20 ≤ logLamDeriv p := by
  have hlog_lb : 2 / (2 * p + 3) ≤ Real.log ((p + 2) / (p + 1)) :=
    two_div_le_log_add_two_div (by linarith)
  have hd1 : (0 : ℝ) < 2 * p + 3 := by linarith
  have hd2 : (0 : ℝ) < p + 1 := by linarith
  have hd3 : (0 : ℝ) < 2 * p + 1 := by linarith
  have hd4 : (0 : ℝ) < p + 2 := by linarith
  have h_alg : 1 / 20 ≤
      2 / (2 * p + 3) + (1 - p) / (p + 1) - 2 / (2 * p + 1) + p / (p + 2) := by
    rw [← sub_nonneg]
    have heq : 2 / (2 * p + 3) + (1 - p) / (p + 1) - 2 / (2 * p + 1) + p / (p + 2) - 1 / 20 =
        (-4 * p ^ 4 - 20 * p ^ 3 + 45 * p ^ 2 + 55 * p - 46) /
          (20 * (2 * p + 3) * (p + 1) * (2 * p + 1) * (p + 2)) := by field_simp; ring
    rw [heq]; apply div_nonneg _ (by positivity)
    have hp_sq : p ^ 2 ≤ 1 := by nlinarith
    have hp_cu : p ^ 3 ≤ 1 := by nlinarith
    have hp_qu : p ^ 4 ≤ 1 := by nlinarith
    nlinarith
  dsimp [logLamDeriv]; linarith

private lemma logLam_small_bounds {p₁ : ℝ} (hp_pos : 0 < p₁) (hp1 : p₁ ≤ 1 / 200) :
    -(7 / 20 : ℝ) * p₁ ≤ logLam p₁ - logLam 0 ∧
      logLam p₁ - logLam 0 ≤ -(1 / 4 : ℝ) * p₁ := by
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope logLam logLamDeriv hp_pos
    (fun x hx ↦ (hasDerivAt_logLam hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_logLam hx.1.le)
  have hcb := logLamDeriv_small_bounds hc.1.le (hc.2.le.trans hp1)
  have h1 : logLam p₁ - logLam 0 = logLamDeriv c * p₁ := by
    rw [sub_zero] at hc_eq; rw [hc_eq]; field_simp [hp_pos.ne']
  rw [h1]; constructor <;> nlinarith

/-- Bound $| \lambda(p_1) - 1/2 | \le p_1$ for $0 \le p_1 \le 1/200$. -/
theorem abs_powerLawLambda_sub_half_le {p₁ : ℝ} (hp0 : 0 ≤ p₁) (hp1 : p₁ ≤ 1 / 200) :
    |powerLawLambda p₁ - 1 / 2| ≤ p₁ := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [powerLawLambda_def]
  have hb := logLam_small_bounds hp_pos hp1
  have h_abs_log : |logLam p₁ - logLam 0| ≤ p₁ := by
    rw [abs_le]; constructor <;> linarith
  have h_exp : powerLawLambda p₁ = (1 / 2 : ℝ) * Real.exp (logLam p₁ - logLam 0) := by
    rw [powerLawLambda_eq_exp_logLam hp_pos.le, logLam_zero, sub_neg_eq_add, Real.exp_add,
      Real.exp_log (by norm_num)]
    ring
  rw [h_exp]
  have hsub : (1 / 2 : ℝ) * Real.exp (logLam p₁ - logLam 0) - 1 / 2 =
      (1 / 2 : ℝ) * (Real.exp (logLam p₁ - logLam 0) - 1) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h_exp_bd := Real.abs_exp_sub_one_le (by linarith : |logLam p₁ - logLam 0| ≤ 1)
  linarith

/-- For $0 < p_1 \le 1/200$, there exists $p_2 \in (1 - 10p_1, 1)$ with
$\lambda(p_2) = \lambda(p_1) < 1/2$. -/
theorem exists_p2_of_small_p1 {p₁ : ℝ} (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1 / 200) :
    ∃ p₂ : ℝ, 1 - 10 * p₁ < p₂ ∧ p₂ < 1 ∧
      powerLawLambda p₂ = powerLawLambda p₁ ∧ powerLawLambda p₁ < 1 / 2 := by
  have hb := logLam_small_bounds hp1_pos hp1_le
  have hlam_lt : powerLawLambda p₁ < 1 / 2 := by
    rw [powerLawLambda_eq_exp_logLam hp1_pos.le]
    have h_l : logLam p₁ < -Real.log 2 := by linarith [logLam_zero]
    calc Real.exp (logLam p₁) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr h_l
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  set q : ℝ := 1 - 10 * p₁
  have hq_ge : 19 / 20 ≤ q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  obtain ⟨c', hc', hc'_eq⟩ := exists_hasDerivAt_eq_slope logLam logLamDeriv hq_lt1
    (fun x hx ↦ (hasDerivAt_logLam (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_logLam (by linarith [hx.1]))
  have hc'_bd := logLamDeriv_near_one_ge (by linarith [hc'.1]) hc'.2.le
  have h_near1 : (1 / 2 : ℝ) * p₁ ≤ logLam 1 - logLam q := by
    have h1 : logLam 1 - logLam q = logLamDeriv c' * (1 - q) := by
      rw [hc'_eq]; field_simp [sub_ne_zero.mpr hq_lt1.ne']
    have h1q : 1 - q = 10 * p₁ := by dsimp [q]; ring
    rw [h1, h1q]; nlinarith
  have h_log_lt : logLam q < logLam p₁ := by
    have h01 : logLam 1 = logLam 0 := by rw [logLam_one, logLam_zero]
    linarith
  have hlam_q_lt : powerLawLambda q < powerLawLambda p₁ := by
    rw [powerLawLambda_eq_exp_logLam (by linarith), powerLawLambda_eq_exp_logLam hp1_pos.le]
    exact Real.exp_lt_exp.mpr h_log_lt
  have hlam_1 : powerLawLambda 1 = 1 / 2 := by
    rw [powerLawLambda_eq_exp_logLam (by norm_num), logLam_one, Real.exp_neg,
      Real.exp_log (by norm_num), one_div]
  have hcont_lam : ContinuousOn powerLawLambda (Icc q 1) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    refine (Real.continuous_exp.continuousAt.comp
      (hasDerivAt_logLam hx0).continuousAt).continuousWithinAt.congr ?_
      (powerLawLambda_eq_exp_logLam hx0)
    intro y hy; exact powerLawLambda_eq_exp_logLam (by linarith [hy.1])
  obtain ⟨p₂, hp2_mem, hp2_eq⟩ := intermediate_value_Icc hq_lt1.le hcont_lam
    (⟨hlam_q_lt.le, hlam_1 ▸ hlam_lt.le⟩ :
      powerLawLambda p₁ ∈ Icc (powerLawLambda q) (powerLawLambda 1))
  exact ⟨p₂, lt_of_le_of_ne hp2_mem.1 (fun h ↦ by rw [← h] at hp2_eq; linarith),
    lt_of_le_of_ne hp2_mem.2 (fun h ↦ by rw [h, hlam_1] at hp2_eq; linarith), hp2_eq, hlam_lt⟩

/-! ### 3. Core Reference and Perturbation Definitions -/

/-- Reference affine profile $f_{\mathrm{ref}}(x) = 1 + x$. -/
@[expose] noncomputable def fRef (x : ℝ) : ℝ := 1 + x

theorem fRef_def (x : ℝ) : fRef x = 1 + x := rfl

/-- Weight $w(x) = \frac{\sqrt{x}}{1 + x} = \frac{1}{2}\mathrm{sech}(\frac{1}{2}\log x)$. -/
@[expose] noncomputable def wFn (x : ℝ) : ℝ := Real.sqrt x / (1 + x)

theorem wFn_def (x : ℝ) : wFn x = Real.sqrt x / (1 + x) := rfl

/-- Positivity $w(x) > 0$ for all $x > 0$. -/
theorem wFn_pos {x : ℝ} (hx : 0 < x) : 0 < wFn x := by
  rw [wFn_def]; exact div_pos (Real.sqrt_pos.mpr hx) (by linarith)

/-- Uniform upper bound $w(x) \le 1/2$ for all $x \ge 0$. -/
theorem wFn_le_half {x : ℝ} (hx : 0 ≤ x) : wFn x ≤ 1 / 2 := by
  rw [wFn_def, div_le_iff₀ (by linarith)]
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1)]

/-- Base heteroclinic ansatz $f_0(x) = x^{p_1} (1 + x)^{p_2 - p_1}$. -/
@[expose] noncomputable def fBase (p₁ p₂ x : ℝ) : ℝ := x ^ p₁ * (1 + x) ^ (p₂ - p₁)

theorem fBase_def (p₁ p₂ x : ℝ) : fBase p₁ p₂ x = x ^ p₁ * (1 + x) ^ (p₂ - p₁) := rfl

/-- Positivity $f_{\mathrm{Base}}(p_1, p_2, x) > 0$ for all $x > 0$. -/
theorem fBase_pos {p₁ p₂ x : ℝ} (hx : 0 < x) : 0 < fBase p₁ p₂ x := by
  rw [fBase_def]; exact mul_pos (Real.rpow_pos_of_pos hx p₁) (Real.rpow_pos_of_pos (by linarith) _)

/-- Continuity of $x \mapsto f_{\mathrm{Base}}(p_1, p_2, x)$ on $(0, \infty)$. -/
theorem continuousOn_fBase (p₁ p₂ : ℝ) : ContinuousOn (fBase p₁ p₂) (Ioi 0) := by
  intro x hx
  have hx_pos : 0 < x := hx
  have hc1 : ContinuousAt (fun t : ℝ ↦ t ^ p₁) x :=
    Real.continuousAt_rpow_const x p₁ (Or.inl hx_pos.ne')
  have hc2 : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ (p₂ - p₁)) x :=
    (Real.continuousAt_rpow_const (1 + x) (p₂ - p₁) (Or.inl (by linarith))).comp
      (continuousAt_const.add continuousAt_id)
  exact (hc1.mul hc2).continuousWithinAt

/-- Right limit $\lim_{x \to 0^+} f_{\mathrm{Base}}(p_1, p_2, x) = 0$ for $p_1 > 0$. -/
theorem tendsto_fBase_zero {p₁ p₂ : ℝ} (hp1 : 0 < p₁) :
    Tendsto (fBase p₁ p₂) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ p₁) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc := (Real.continuousAt_rpow_const 0 p₁ (Or.inr hp1.le)).tendsto
    rw [Real.zero_rpow hp1.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (p₂ - p₁)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hc := ((Real.continuousAt_rpow_const (1 + 0) (p₂ - p₁) (Or.inl (by norm_num))).comp
      (continuousAt_const.add continuousAt_id : ContinuousAt (fun t : ℝ ↦ 1 + t) 0)).tendsto
    simpa [Function.comp_def] using hc.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun x : ℝ ↦ x ^ p₁ * (1 + x) ^ (p₂ - p₁))
      (nhdsWithin 0 (Ioi 0)) (nhds (0 * 1)) := h1.mul h2
  rw [mul_one] at hm
  exact hm.congr (fun x ↦ (fBase_def p₁ p₂ x).symm)

/-- Multiplicative perturbation $f_u(x) = f_{\mathrm{Base}}(p_1, p_2, x) \exp(w(x) u(\log x))$. -/
@[expose] noncomputable def fPert (p₁ p₂ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  fBase p₁ p₂ x * Real.exp (wFn x * u (Real.log x))

theorem fPert_def (p₁ p₂ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fPert p₁ p₂ u x = fBase p₁ p₂ x * Real.exp (wFn x * u (Real.log x)) := rfl

/-- Positivity $f_u(x) > 0$ for all $x > 0$. -/
theorem fPert_pos {p₁ p₂ : ℝ} {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    0 < fPert p₁ p₂ u x := by
  rw [fPert_def]; exact mul_pos (fBase_pos hx) (Real.exp_pos _)

/-- Continuity of $x \mapsto f_u(x)$ on $(0, \infty)$ when $u$ is continuous. -/
theorem continuousOn_fPert {p₁ p₂ : ℝ} {u : ℝ → ℝ} (hu : Continuous u) :
    ContinuousOn (fPert p₁ p₂ u) (Ioi 0) := by
  intro x hx
  have hx_pos : 0 < x := hx
  have hc_base : ContinuousAt (fBase p₁ p₂) x :=
    (continuousOn_fBase p₁ p₂).continuousAt (isOpen_Ioi.mem_nhds hx_pos)
  have hc_w : ContinuousAt wFn x :=
    Real.continuous_sqrt.continuousAt.div (continuousAt_const.add continuousAt_id) (by linarith)
  have hc_exp : ContinuousAt (fun t ↦ Real.exp (wFn t * u (Real.log t))) x :=
    Real.continuous_exp.continuousAt.comp
      (hc_w.mul (hu.continuousAt.comp (Real.continuousAt_log hx_pos.ne')))
  exact (hc_base.mul hc_exp).continuousWithinAt

/-- Right limit $\lim_{x \to 0^+} f_u(x) = 0$ when $p_1 > 0$ and $|u| \le R$. -/
theorem tendsto_fPert_zero {p₁ p₂ R : ℝ} {u : ℝ → ℝ} (hp1 : 0 < p₁)
    (hu : ∀ τ, |u τ| ≤ R) :
    Tendsto (fPert p₁ p₂ u) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h_bound : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0),
      fPert p₁ p₂ u x ≤ fBase p₁ p₂ x * Real.exp (R / 2) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    rw [fPert_def]; gcongr
    · exact (fBase_pos hx0).le
    · have hw0 : 0 ≤ wFn x := (wFn_pos hx0).le
      have hwh : wFn x ≤ 1 / 2 := wFn_le_half hx0.le
      calc wFn x * u (Real.log x) ≤ |wFn x * u (Real.log x)| := le_abs_self _
        _ = wFn x * |u (Real.log x)| := by rw [abs_mul, abs_of_nonneg hw0]
        _ ≤ (1 / 2 : ℝ) * R := mul_le_mul hwh (hu _) (abs_nonneg _) (by norm_num)
        _ = R / 2 := by ring
  refine squeeze_zero' ?_ h_bound
    (by simpa using (tendsto_fBase_zero hp1).mul_const (Real.exp (R / 2)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (fPert_pos hx).le

/-- Predicted output elasticity $\tilde E(\bar x(a)) = \frac{\theta(a)}{1-\theta(a)}
\big(\frac{A(a)}{C(a)} - 1\big)$. -/
@[expose] noncomputable def tildeE (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  (theta f a / (1 - theta f a)) * (normMomentA f a / normMomentC f a - 1)

theorem tildeE_def (f : ℝ → ℝ) (a : ℝ) :
    tildeE f a = (theta f a / (1 - theta f a)) * (normMomentA f a / normMomentC f a - 1) := rfl

/-- Linearization kernel $\mathcal{K}_f(a, s)$ of $\log\mathcal{T}_\lambda$ at $f$. -/
@[expose] noncomputable def linKernel (f : ℝ → ℝ) (a s : ℝ) : ℝ :=
  rescaledShape f a s *
    (2 / normMomentC f a * rescaledShape f a s -
      (1 - tildeE f a) / normMomentA f a -
      tildeE f a / normMomentB f a * s)

theorem linKernel_def (f : ℝ → ℝ) (a s : ℝ) :
    linKernel f a s = rescaledShape f a s *
      (2 / normMomentC f a * rescaledShape f a s -
        (1 - tildeE f a) / normMomentA f a -
        tildeE f a / normMomentB f a * s) := rfl

/-! ### 4. Closed-Form Calculations for `fRef x = 1 + x` -/

/-- Exact primitive $F_{\mathrm{ref}}(a) = a + a^2/2$ for $f_{\mathrm{ref}}(x) = 1 + x$. -/
theorem fnF_fRef (a : ℝ) : fnF fRef a = a + a ^ 2 / 2 := by
  rw [fnF_def]
  have heq : (fun x : ℝ ↦ fRef x) = fun x ↦ (1 : ℝ) + x := rfl
  rw [heq, intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ x)
    intervalIntegrable_const (continuous_id.intervalIntegrable 0 a)]
  simp [integral_id]

/-- Exact first-moment primitive $H_{\mathrm{ref}}(a) = a^2/2 + a^3/3$ for
$f_{\mathrm{ref}}(x) = 1 + x$. -/
theorem fnH_fRef (a : ℝ) : fnH fRef a = a ^ 2 / 2 + a ^ 3 / 3 := by
  rw [fnH_def]
  have heq : (fun x : ℝ ↦ x * fRef x) = fun x ↦ x + x ^ 2 := by
    ext x; simp [fRef_def]; ring
  rw [heq, intervalIntegral.integral_add (f := fun x ↦ x) (g := fun x ↦ x ^ 2)
    (continuous_id.intervalIntegrable 0 a) ((continuous_id.pow 2).intervalIntegrable 0 a)]
  simp [integral_id, integral_pow]; norm_num

/-- Exact second-power primitive $G_{\mathrm{ref}}(a) = a + a^2 + a^3/3$ for
$f_{\mathrm{ref}}(x) = 1 + x$. -/
theorem fnG_fRef (a : ℝ) : fnG fRef a = a + a ^ 2 + a ^ 3 / 3 := by
  rw [fnG_def]
  have heq : (fun x : ℝ ↦ fRef x ^ 2) = fun x ↦ (1 + 2 * x) + x ^ 2 := by
    ext x; simp [fRef_def]; ring
  rw [heq, intervalIntegral.integral_add (f := fun x ↦ 1 + 2 * x) (g := fun x ↦ x ^ 2)
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 a)
    ((continuous_id.pow 2).intervalIntegrable 0 a),
    intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ 2 * x)
    intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable 0 a),
    intervalIntegral.integral_const_mul]
  simp [integral_id, integral_pow]; ring

/-- Exact zeroth normalized moment $A_{\mathrm{ref}}(a) = (a + 2)/(2(a + 1))$ for $a > 0$. -/
theorem normMomentA_fRef {a : ℝ} (ha : 0 < a) :
    normMomentA fRef a = (a + 2) / (2 * (a + 1)) := by
  rw [normMomentA_eq_div ha.ne', fnF_fRef, fRef_def]
  field_simp [ha.ne', show 1 + a ≠ 0 by linarith]; ring

/-- Exact first normalized moment $B_{\mathrm{ref}}(a) = (2a + 3)/(6(a + 1))$ for $a > 0$. -/
theorem normMomentB_fRef {a : ℝ} (ha : 0 < a) :
    normMomentB fRef a = (2 * a + 3) / (6 * (a + 1)) := by
  rw [normMomentB_eq_div ha.ne', fnH_fRef, fRef_def]
  field_simp [ha.ne', show 1 + a ≠ 0 by linarith]; ring

/-- Exact second normalized moment $C_{\mathrm{ref}}(a) = (a^2 + 3a + 3)/(3(a + 1)^2)$ for
$a > 0$. -/
theorem normMomentC_fRef {a : ℝ} (ha : 0 < a) :
    normMomentC fRef a = (a ^ 2 + 3 * a + 3) / (3 * (a + 1) ^ 2) := by
  rw [normMomentC_eq_div ha.ne', fnG_fRef, fRef_def]
  field_simp [ha.ne', show 1 + a ≠ 0 by linarith]; ring

/-- Exact scale-free centroid abscissa $\theta_{\mathrm{ref}}(a) = (2a + 3)/(3(a + 2))$ for
$a > 0$. -/
theorem theta_fRef {a : ℝ} (ha : 0 < a) :
    theta fRef a = (2 * a + 3) / (3 * (a + 2)) := by
  rw [theta_def, normMomentA_fRef ha, normMomentB_fRef ha]
  field_simp [show a + 1 ≠ 0 by linarith, show a + 2 ≠ 0 by linarith]; ring

/-- Exact centroid abscissa $\bar x_{\mathrm{ref}}(a) = a(2a + 3)/(3(a + 2))$ for $a > 0$. -/
theorem xBar_fRef {a : ℝ} (ha : 0 < a) :
    xBar fRef a = a * (2 * a + 3) / (3 * (a + 2)) := by
  rw [xBar_def, fnH_fRef, fnF_fRef]
  field_simp [ha.ne', show a + 2 ≠ 0 by linarith]; ring

/-- Exact quadratic normalizer $D_{\mathrm{ref}}(a) = (a^2 + 6a + 6)/(36(a + 1)(a + 2))$ for
$a > 0$. -/
theorem quadNormalizerD_fRef {a : ℝ} (ha : 0 < a) :
    quadNormalizerD fRef a = (a ^ 2 + 6 * a + 6) / (36 * (a + 1) * (a + 2)) := by
  rw [quadNormalizerD_def]
  set th : ℝ := theta fRef a
  have hth : th = (2 * a + 3) / (3 * (a + 2)) := theta_fRef ha
  have heq : (fun s : ℝ ↦ (s - th) ^ 2 * rescaledShape fRef a s) =
      fun s ↦ (((a / (1 + a)) * s ^ 3 + ((1 - 2 * a * th) / (1 + a)) * s ^ 2) +
        ((a * th ^ 2 - 2 * th) / (1 + a)) * s ^ 1) + th ^ 2 / (1 + a) := by
    ext s; rw [rescaledShape_def, fRef_def, fRef_def]
    field_simp [show 1 + a ≠ 0 by linarith]; ring
  have hint : ∀ (c : ℝ) (n : ℕ), IntervalIntegrable (fun s : ℝ ↦ c * s ^ n) volume 0 1 :=
    fun c n ↦ (continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_add (g := fun _ ↦ th ^ 2 / (1 + a))
    (((hint _ 3).add (hint _ 2)).add (hint _ 1)) intervalIntegrable_const,
    intervalIntegral.integral_add (g := fun s ↦ ((a * th ^ 2 - 2 * th) / (1 + a)) * s ^ 1)
    ((hint _ 3).add (hint _ 2)) (hint _ 1),
    intervalIntegral.integral_add (f := fun s ↦ (a / (1 + a)) * s ^ 3)
    (g := fun s ↦ ((1 - 2 * a * th) / (1 + a)) * s ^ 2) (hint _ 3) (hint _ 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [integral_pow, zero_pow (by positivity : 4 ≠ 0),
    zero_pow (by positivity : 3 ≠ 0), zero_pow (by positivity : 2 ≠ 0),
    one_pow, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
  rw [hth]; field_simp [show 1 + a ≠ 0 by linarith, show a + 2 ≠ 0 by linarith]; ring

/-- The affine reference profile $f_{\mathrm{ref}}(x) = 1 + x$ satisfies the Geometric Scaling
Property with constant $\lambda = 1/2$. -/
theorem hasGeometricScaling_fRef : HasGeometricScaling fRef (1 / 2) := by
  rw [hasGeometricScaling_def]; intro a ha
  rw [yBar_def, xBar_fRef ha, fnG_fRef, fnF_fRef, fRef_def]
  field_simp [ha.ne', show a + 2 ≠ 0 by linarith]; ring

/-- Exact predicted elasticity $\tilde E_{\mathrm{ref}}(a) = a(2a + 3)/(2(a^2 + 3a + 3))$ for
$a > 0$. -/
theorem tildeE_fRef {a : ℝ} (ha : 0 < a) :
    tildeE fRef a = a * (2 * a + 3) / (2 * (a ^ 2 + 3 * a + 3)) := by
  rw [tildeE_def, theta_fRef ha, normMomentA_fRef ha, normMomentC_fRef ha]
  have h1 : (0 : ℝ) < a + 1 := by linarith
  have h2 : (0 : ℝ) < a + 2 := by linarith
  have h3 : (0 : ℝ) < a ^ 2 + 3 * a + 3 := by positivity
  have hsub1 : 1 - (2 * a + 3) / (3 * (a + 2)) = (a + 3) / (3 * (a + 2)) := by
    field_simp [h2.ne']; ring
  have hsub2 : (a + 2) / (2 * (a + 1)) / ((a ^ 2 + 3 * a + 3) / (3 * (a + 1) ^ 2)) - 1 =
      a * (a + 3) / (2 * (a ^ 2 + 3 * a + 3)) := by
    field_simp [h1.ne', h3.ne']; ring
  have ha3 : (a + 3 : ℝ) ≠ 0 := by linarith
  rw [hsub1, hsub2]
  field_simp [h2.ne', h3.ne', ha3]

/-- Exact linearization kernel $\mathcal{K}_{f_{\mathrm{ref}}}(a, s) = 3(1 + as)^2/(a^2 + 3a + 3)$
for $a > 0$. -/
theorem linKernel_fRef {a s : ℝ} (ha : 0 < a) :
    linKernel fRef a s = 3 * (1 + a * s) ^ 2 / (a ^ 2 + 3 * a + 3) := by
  rw [linKernel_def, rescaledShape_def, fRef_def, fRef_def, normMomentA_fRef ha,
    normMomentB_fRef ha, normMomentC_fRef ha, tildeE_fRef ha]
  have h1 : (0 : ℝ) < 1 + a := by linarith
  have h2 : (0 : ℝ) < 2 * a + 3 := by linarith
  have h3 : (0 : ℝ) < a ^ 2 + 3 * a + 3 := by positivity
  field_simp [h1.ne', h2.ne', h3.ne', show a + 2 ≠ 0 by linarith]; ring

/-- Uniform strict contraction bound $< 98/100$ for the weighted linearization kernel norm at
$f_{\mathrm{ref}}$ for all $a > 0$. -/
theorem weightedKernelNorm_fRef_lt {a : ℝ} (ha : 0 < a) :
    (1 / wFn (xBar fRef a)) *
      ∫ s in (0 : ℝ)..1, |linKernel fRef a s| * wFn (a * s) < 98 / 100 := by
  have hden : (0 : ℝ) < a ^ 2 + 3 * a + 3 := by positivity
  have h_uIoo : EqOn (fun s ↦ |linKernel fRef a s| * wFn (a * s))
      (fun s ↦ (3 * Real.sqrt a / (a ^ 2 + 3 * a + 3)) *
        (s ^ (1 / 2 : ℝ) + a * s ^ (3 / 2 : ℝ))) (uIoo 0 1) := by
    intro s hs
    rw [uIoo_of_le (by norm_num)] at hs
    have hs0 : 0 < s := hs.1
    have hK_pos : 0 < linKernel fRef a s := by rw [linKernel_fRef ha]; positivity
    dsimp only
    rw [abs_of_pos hK_pos, linKernel_fRef ha, wFn_def, Real.sqrt_mul ha.le]
    have h1as : 0 < 1 + a * s := by nlinarith
    have hsr : Real.sqrt s = s ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow s
    have hsr3 : s * Real.sqrt s = s ^ (3 / 2 : ℝ) := by
      rw [hsr]
      calc s * s ^ (1 / 2 : ℝ) = s ^ (1 : ℝ) * s ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hs0 1 (1 / 2)).symm
        _ = s ^ (3 / 2 : ℝ) := by norm_num
    field_simp [h1as.ne', hden.ne']; rw [← hsr, ← hsr3]; ring
  rw [intervalIntegral.integral_congr_uIoo h_uIoo, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ a * s ^ (3 / 2 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul a
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
  norm_num
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsa : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs2 : (0 : ℝ) < Real.sqrt (a + 2) := Real.sqrt_pos.mpr (by linarith)
  have hs23 : (0 : ℝ) < Real.sqrt (2 * a + 3) := Real.sqrt_pos.mpr (by linarith)
  have hw_xb : (wFn (xBar fRef a))⁻¹ =
      2 * (a ^ 2 + 3 * a + 3) * Real.sqrt 3 /
        (3 * Real.sqrt a * Real.sqrt (a + 2) * Real.sqrt (2 * a + 3)) := by
    rw [wFn_def, inv_div, xBar_fRef ha]
    have h1 : 1 + a * (2 * a + 3) / (3 * (a + 2)) =
        2 * (a ^ 2 + 3 * a + 3) / (3 * (a + 2)) := by
      field_simp [show a + 2 ≠ 0 by linarith]; ring
    have hsqrt : Real.sqrt (a * (2 * a + 3) / (3 * (a + 2))) =
        Real.sqrt a * Real.sqrt (2 * a + 3) / (Real.sqrt 3 * Real.sqrt (a + 2)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul ha.le, Real.sqrt_mul (by norm_num)]
    rw [h1, hsqrt]
    field_simp [hs3.ne', hsa.ne', hs2.ne', hs23.ne', show a + 2 ≠ 0 by linarith]
    rw [Real.sq_sqrt (by linarith : 0 ≤ a + 2)]
  rw [hw_xb]
  have h_eq : 2 * (a ^ 2 + 3 * a + 3) * Real.sqrt 3 /
      (3 * Real.sqrt a * Real.sqrt (a + 2) * Real.sqrt (2 * a + 3)) *
      (3 * Real.sqrt a / (a ^ 2 + 3 * a + 3) * (2 / 3 + a * (2 / 5))) =
      4 * Real.sqrt 3 * (3 * a + 5) / (15 * Real.sqrt (a + 2) * Real.sqrt (2 * a + 3)) := by
    field_simp [hs3.ne', hsa.ne', hs2.ne', hs23.ne', hden.ne']; ring
  rw [h_eq]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by linarith : 0 ≤ a + 2), Real.sq_sqrt (by linarith : 0 ≤ 2 * a + 3),
    div_lt_iff₀ (by positivity)]
  nlinarith

/-- Exact weighted-elasticity discrepancy $41/546$ for $f_{\mathrm{ref}}$ at $a = 1$. -/
theorem ref_wm_discrepancy_at_one :
    elasticity fRef (1 * theta fRef 1) -
      ((1 - theta fRef 1) ^ 2 / quadNormalizerD fRef 1 - 3) = 41 / 546 := by
  have hderiv : ∀ x : ℝ, deriv fRef x = 1 := fun x ↦ by
    have hf : fRef = fun t : ℝ ↦ 1 + t := rfl
    rw [hf]
    exact ((hasDerivAt_id x).const_add 1).deriv
  rw [elasticity_def, hderiv, theta_fRef (by norm_num), quadNormalizerD_fRef (by norm_num),
    fRef_def]
  norm_num

end Papers.arxiv_2510_22428
