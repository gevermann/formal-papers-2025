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

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Papers.arxiv_2511_01084.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Subharmonicity and Plurisubharmonicity of $\Phi_p$, $\Psi_p$, and $\mathcal{G}_p$

This module proves the circle sub-mean value property for subharmonic functions on disks,
continuity and angular mean-value positivity of `Phi` and `Psi`, the general holomorphic
composition theorem `subharmonicOn_Psi_comp`, Lemmas 1.5 and 1.6 (subharmonicity and
plurisubharmonicity of `Phi`, `Psi`, and `G_kernel`), and the circle sub-mean value inequality
for `G_kernel` composed with holomorphic functions on the unit disk.
-/

namespace Papers.arxiv_2511_01084

open Real Complex Set Metric Filter MeasureTheory
open scoped Topology

public section

/-! ### Circle sub-mean value property for subharmonic functions -/

/-- A function subharmonic on `ball c R` and continuous on `closedBall c R` satisfies the
circle sub-mean value inequality `u c ≤ Real.circleAverage u c R`. -/
theorem subharmonicOn_le_circleAverage {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hu : TauCeti.SubharmonicOn u (Metric.ball c R))
    (huc : ContinuousOn u (Metric.closedBall c R)) (hR : 0 < R) :
    u c ≤ Real.circleAverage u c R := by
  classical
  let h : ℂ → ℝ := fun w ↦
    if w ∈ Metric.ball c R then TauCeti.planarPoissonIntegral u c R w else u w
  have habsR : |R| = R := abs_of_pos hR
  have hsph_cont : ContinuousOn u (Metric.sphere c |R|) := by
    rw [habsR]
    exact huc.mono Metric.sphere_subset_closedBall
  have hint : CircleIntegrable u c R := hsph_cont.circleIntegrable'
  have hP_harm : InnerProductSpace.HarmonicOnNhd
      (TauCeti.planarPoissonIntegral u c R) (Metric.ball c R) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral hint).mono fun w hw hws ↦ by
      rw [habsR, Metric.mem_sphere] at hws
      rw [Metric.mem_ball] at hw
      linarith
  have hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball c R) := fun w hw ↦
    (InnerProductSpace.harmonicAt_congr_nhds <|
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun y hy ↦ by
        simp only [h, hy, ↓reduceIte]).mpr (hP_harm w hw)
  have hh_cont : ContinuousOn h (Metric.closedBall c R) := by
    intro w hw
    by_cases hwb : w ∈ Metric.ball c R
    · have hcont_at : ContinuousAt h w :=
        (hh_harm w hwb).1.continuousAt
      exact hcont_at.continuousWithinAt
    · have hws : w ∈ Metric.sphere c R := by
        rw [Metric.mem_sphere]
        rw [Metric.mem_closedBall] at hw
        rw [Metric.mem_ball, not_lt] at hwb
        exact le_antisymm hw hwb
      have hw_val : h w = u w := by simp only [h, hwb, ↓reduceIte]
      have hcb_eq : Metric.closedBall c R = Metric.ball c R ∪ Metric.sphere c R :=
        (Metric.ball_union_sphere).symm
      rw [ContinuousWithinAt, hw_val, hcb_eq, nhdsWithin_union, tendsto_sup]
      constructor
      · have h1 := TauCeti.tendsto_planarPoissonIntegral hsph_cont (by rwa [habsR])
        rw [habsR] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [h, hy, ↓reduceIte]
      · have h2 : Tendsto u (𝓝[Metric.sphere c R] w) (𝓝 (u w)) :=
          (huc.mono Metric.sphere_subset_closedBall) w hws
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyn : y ∉ Metric.ball c R := by
          rw [Metric.mem_sphere] at hy
          rw [Metric.mem_ball, not_lt]
          exact hy.ge
        simp only [h, hyn, ↓reduceIte]
  have hle_sph : ∀ x ∈ Metric.sphere c R, u x ≤ h x := by
    intro x hx
    have hxn : x ∉ Metric.ball c R := by
      rw [Metric.mem_sphere] at hx
      rw [Metric.mem_ball, not_lt]
      exact hx.ge
    simp only [h, hxn, ↓reduceIte, le_rfl]
  have hle_c : u c ≤ h c :=
    hu.le_of_le_sphere huc hh_harm hh_cont hle_sph c (Metric.mem_closedBall_self hR.le)
  have hhc : h c = TauCeti.planarPoissonIntegral u c R c := by
    simp only [h, Metric.mem_ball_self hR, ↓reduceIte]
  rw [hhc, TauCeti.planarPoissonIntegral_def] at hle_c
  have hker : Real.circleAverage (poissonKernel c c • u) c R = Real.circleAverage u c R := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [habsR, Metric.mem_sphere, dist_eq_norm] at hz
    change poissonKernel c c z * u z = u z
    rw [poissonKernel_def]
    simp only [sub_self, norm_zero, sq, mul_zero, sub_zero]
    rw [div_self (mul_ne_zero (by rw [hz]; exact hR.ne') (by rw [hz]; exact hR.ne')), one_mul]
  rwa [hker] at hle_c

/-! ### Auxiliary lemmas on `Complex.arg`, `h_base`, `h_fn`, `Phi`, and `Psi` -/

private lemma abs_arg_neg_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    |Complex.arg (-w)| = Real.pi - |Complex.arg w| := by
  rcases lt_trichotomy w.im 0 with him | him | him
  · have harg_neg : Complex.arg w < 0 := Complex.arg_neg_iff.mpr him
    have hneg : Complex.arg (-w) = Complex.arg w + Real.pi :=
      Complex.arg_neg_eq_arg_add_pi_of_im_neg him
    have hpos : 0 < Complex.arg (-w) := by
      rw [hneg]; linarith [(Complex.arg_mem_Ioc w).1]
    rw [abs_of_pos hpos, abs_of_neg harg_neg, hneg]
    ring
  · have hre : w.re ≠ 0 := fun hr ↦ hw (Complex.ext hr him)
    rcases lt_or_gt_of_ne hre with hr | hr
    · have h1 : Complex.arg w = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hr, him⟩
      have h2 : Complex.arg (-w) = 0 :=
        Complex.arg_eq_zero_iff.mpr ⟨by simp [hr.le], by simp [him]⟩
      rw [h1, h2, abs_zero, abs_of_pos Real.pi_pos, sub_self]
    · have h1 : Complex.arg w = 0 := Complex.arg_eq_zero_iff.mpr ⟨hr.le, him⟩
      have h2 : Complex.arg (-w) = Real.pi :=
        Complex.arg_eq_pi_iff.mpr ⟨by simp [hr], by simp [him]⟩
      rw [h1, h2, abs_zero, abs_of_pos Real.pi_pos, sub_zero]
  · have harg_pos : 0 < Complex.arg w :=
      lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
        (fun h ↦ him.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
    have hneg : Complex.arg (-w) = Complex.arg w - Real.pi :=
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
    have hnonpos : Complex.arg (-w) ≤ 0 := by
      rw [hneg]; linarith [(Complex.arg_mem_Ioc w).2]
    rw [abs_of_nonpos hnonpos, abs_of_pos harg_pos, hneg]
    ring

private lemma continuous_h_base (p : ℝ) : Continuous (h_base p) := by
  by_cases h4 : p ≤ 4
  · have heq : h_base p = fun t ↦ -Real.cos (p / 2 * (Real.pi - t)) := by
      ext t; exact h_base_of_le_four h4 t
    rw [heq]; fun_prop
  · have h4lt : 4 < p := lt_of_not_ge h4
    have hp0 : 0 < p := by linarith
    set a := 2 * Real.pi / p
    set b := Real.pi - 2 * Real.pi / p
    have hab : a < b := by
      have h1 : 4 * Real.pi / p < Real.pi := by
        rw [div_lt_iff₀ hp0]; nlinarith [Real.pi_pos]
      have h2 : 2 * a = 4 * Real.pi / p := by simp [a]; ring
      linarith
    have ha_val : -Real.cos (p * a / 2) = 1 := by
      have : p * a / 2 = Real.pi := by simp [a]; field_simp
      rw [this, Real.cos_pi, neg_neg]
    have hb_val : -Real.cos (p / 2 * (Real.pi - b)) = 1 := by
      have : p / 2 * (Real.pi - b) = Real.pi := by simp [b]; field_simp
      rw [this, Real.cos_pi, neg_neg]
    have ha_mid : max |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - a))| |Real.cos (p * a / 2)| = 1 := by
      have h1 : |Real.cos (p * a / 2)| = 1 := by
        have : p * a / 2 = Real.pi := by simp [a]; field_simp
        rw [this, Real.cos_pi, abs_neg, abs_one]
      rw [h1]
      exact max_eq_right (Real.abs_cos_le_one _)
    have hb_mid : max |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - b))| |Real.cos (p * b / 2)| = 1 := by
      have h1 : |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - b))| = 1 := by
        have : (1 / 2 : ℝ) * p * (Real.pi - b) = Real.pi := by simp [b]; field_simp
        rw [this, Real.cos_pi, abs_neg, abs_one]
      rw [h1]
      exact max_eq_left (Real.abs_cos_le_one _)
    have heq : h_base p = fun t ↦
        if t ≤ a then -Real.cos (p * t / 2)
        else if b ≤ t then -Real.cos (p / 2 * (Real.pi - t))
        else max |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - t))| |Real.cos (p * t / 2)| := by
      ext t
      by_cases ht1 : t ≤ a
      · simp only [ht1, ↓reduceIte]
        exact h_base_of_gt_four_left h4lt ht1
      · by_cases ht2 : b ≤ t
        · simp only [ht1, ht2, ↓reduceIte]
          exact h_base_of_gt_four_right h4lt ht2
        · simp only [ht1, ht2, ↓reduceIte]
          exact h_base_of_gt_four_mid h4lt (lt_of_not_ge ht1) (lt_of_not_ge ht2)
    rw [heq]
    have hcont_inner : Continuous (fun t ↦
        if b ≤ t then -Real.cos (p / 2 * (Real.pi - t))
        else max |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - t))| |Real.cos (p * t / 2)|) := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
      intro t ht
      have htb : t = b := ht.symm
      rw [htb, hb_val, hb_mid]
    refine Continuous.if_le (by fun_prop) hcont_inner continuous_id continuous_const ?_
    intro t ht
    rw [ht, ha_val]
    have hnab : ¬ (b ≤ a) := not_le.mpr hab
    simp only [hnab, ↓reduceIte, ha_mid]

private lemma continuous_h_fn (p : ℝ) : Continuous (h_fn p) := by
  have heq : h_fn p = fun t ↦
      if |t| ≤ Real.pi then h_base p |t| else h_base p (2 * Real.pi - |t|) := by
    ext t; exact h_fn_def p t
  rw [heq]
  refine Continuous.if_le ((continuous_h_base p).comp continuous_abs)
    ((continuous_h_base p).comp (continuous_const.sub continuous_abs))
    continuous_abs continuous_const ?_
  intro t ht
  rw [ht]
  congr 1; ring

private lemma Psi_neg_of_gt_four {p : ℝ} (hp : 4 < p) (z : ℂ) : Psi p (-z) = Psi p z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Psi_def, Psi_def, norm_neg, h_fn_of_abs_le_pi (Complex.abs_arg_le_pi (-z)),
      h_fn_of_abs_le_pi (Complex.abs_arg_le_pi z), abs_arg_neg_of_ne_zero hz,
      h_base_pi_sub hp]

private lemma Psi_real_mul {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (z : ℂ) :
    Psi p ((t : ℂ) * z) = t ^ (p / 2) * Psi p z := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [Psi_zero hp, Real.zero_rpow (by positivity : p / 2 ≠ 0)]
  · rw [Psi_def, Psi_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
      Real.mul_rpow ht (norm_nonneg z), Complex.arg_real_mul z htpos]
    ring

/-! ### Continuity of `Phi` and `Psi` -/

/-- `Phi p` is continuous on `ℂ` for all `p > 0`. -/
theorem continuous_Phi {p : ℝ} (hp : 0 < p) : Continuous (Phi p) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz0 : z = 0
  · subst hz0
    rw [ContinuousAt, Phi_zero hp, Metric.tendsto_nhds_nhds]
    intro ε hε
    have hpow : Tendsto (fun w : ℂ ↦ ‖w‖ ^ (p / 2)) (𝓝 0) (𝓝 0) := by
      have h1 : Continuous (fun w : ℂ ↦ ‖w‖ ^ (p / 2)) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)
      have h2 := (h1.continuousAt (x := (0 : ℂ))).tendsto
      simpa [Real.zero_rpow (by positivity : p / 2 ≠ 0)] using h2
    rw [Metric.tendsto_nhds_nhds] at hpow
    obtain ⟨δ, hδ, hball⟩ := hpow ε hε
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    have h1 := hball hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)] at h1
    rw [Real.dist_eq, sub_zero, Phi_def, abs_mul, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
    calc
      ‖w‖ ^ (p / 2) * |Real.cos (p / 2 * (Real.pi - |Complex.arg w|))|
        ≤ ‖w‖ ^ (p / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.rpow_nonneg (norm_nonneg w) _)
      _ = ‖w‖ ^ (p / 2) := mul_one _
      _ < ε := h1
  · by_cases hslit : z ∈ Complex.slitPlane
    · have h1 : ContinuousAt (fun w : ℂ ↦ -(‖w‖ ^ (p / 2))) z :=
        ((continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)).neg).continuousAt
      have h2 : ContinuousAt (fun w : ℂ ↦ Real.cos (p / 2 * (Real.pi - |Complex.arg w|))) z := by
        refine (Real.continuous_cos.continuousAt).comp ?_
        exact continuousAt_const.mul (continuousAt_const.sub
          (continuous_abs.continuousAt.comp (Complex.continuousAt_arg hslit)))
      have heq : Phi p =
          fun w ↦ -(‖w‖ ^ (p / 2)) * Real.cos (p / 2 * (Real.pi - |Complex.arg w|)) :=
        funext (Phi_def p)
      rw [heq]
      exact h1.mul h2
    · have hneg_slit : -z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hslit ⊢
        push Not at hslit
        left
        have hre : z.re < 0 := lt_of_le_of_ne hslit.1 (fun hr ↦ hz0 (Complex.ext hr hslit.2))
        simp [hre]
      have hcont : ContinuousAt
          (fun w : ℂ ↦ -(‖w‖ ^ (p / 2)) * Real.cos (p / 2 * Complex.arg (-w))) z := by
        have h1 : ContinuousAt (fun w : ℂ ↦ -(‖w‖ ^ (p / 2))) z :=
          ((continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)).neg).continuousAt
        refine h1.mul ?_
        refine Real.continuous_cos.continuousAt.comp (continuousAt_const.mul ?_)
        exact (Complex.continuousAt_arg hneg_slit).comp continuous_neg.continuousAt
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      rw [Phi_def]
      have habs_eq : Real.pi - |Complex.arg w| = |Complex.arg (-w)| := by
        linarith [abs_arg_neg_of_ne_zero hw]
      rw [habs_eq]
      congr 1
      rcases le_total 0 (Complex.arg (-w)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]

/-- `Psi p` is continuous on `ℂ` for all `p ≥ 2`. -/
theorem continuous_Psi {p : ℝ} (hp : 2 ≤ p) : Continuous (Psi p) := by
  by_cases h4 : p ≤ 4
  · have heq : Psi p = Phi p := funext (Psi_eq_Phi_of_le_four h4)
    rw [heq]
    exact continuous_Phi (by linarith)
  · have h4lt : 4 < p := lt_of_not_ge h4
    have hp0 : 0 < p := by linarith
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      rw [ContinuousAt, Psi_zero hp0, Metric.tendsto_nhds_nhds]
      intro ε hε
      have hpow : Tendsto (fun w : ℂ ↦ ‖w‖ ^ (p / 2)) (𝓝 0) (𝓝 0) := by
        have h1 : Continuous (fun w : ℂ ↦ ‖w‖ ^ (p / 2)) :=
          continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)
        have h2 := (h1.continuousAt (x := (0 : ℂ))).tendsto
        simpa [Real.zero_rpow (by positivity : p / 2 ≠ 0)] using h2
      rw [Metric.tendsto_nhds_nhds] at hpow
      obtain ⟨δ, hδ, hball⟩ := hpow ε hε
      refine ⟨δ, hδ, fun w hw ↦ ?_⟩
      have h1 := hball hw
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)] at h1
      rw [Real.dist_eq, sub_zero, Psi_def, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
      calc
        ‖w‖ ^ (p / 2) * |h_fn p (Complex.arg w)|
          ≤ ‖w‖ ^ (p / 2) * 1 :=
            mul_le_mul_of_nonneg_left (abs_h_fn_le_one p _) (Real.rpow_nonneg (norm_nonneg w) _)
        _ = ‖w‖ ^ (p / 2) := mul_one _
        _ < ε := h1
    · by_cases hslit : z ∈ Complex.slitPlane
      · have heq : Psi p = fun w ↦ ‖w‖ ^ (p / 2) * h_fn p (Complex.arg w) := funext (Psi_def p)
        rw [heq]
        refine ((continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt).mul ?_
        exact (continuous_h_fn p).continuousAt.comp (Complex.continuousAt_arg hslit)
      · have hneg_slit : -z ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff] at hslit ⊢
          push Not at hslit
          left
          have hre : z.re < 0 := lt_of_le_of_ne hslit.1 (fun hr ↦ hz0 (Complex.ext hr hslit.2))
          simp [hre]
        have hcont_at_neg : ContinuousAt (Psi p) (-z) := by
          have heq : Psi p = fun w ↦ ‖w‖ ^ (p / 2) * h_fn p (Complex.arg w) := funext (Psi_def p)
          rw [heq]
          refine ((continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt).mul ?_
          exact (continuous_h_fn p).continuousAt.comp (Complex.continuousAt_arg hneg_slit)
        have hcomp : ContinuousAt (fun w ↦ Psi p (-w)) z :=
          hcont_at_neg.comp continuous_neg.continuousAt
        exact hcomp.congr (Filter.Eventually.of_forall fun w ↦ Psi_neg_of_gt_four h4lt w)

/-! ### Explicit harmonic formulas at `p = 2, 4` and angular mean-value positivity -/

/-- At `p = 2`, `Phi 2 z = z.re`. -/
theorem Phi_two (z : ℂ) : Phi 2 z = z.re := by
  rw [Phi_def]
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h1, Real.rpow_one, one_mul, Real.cos_pi_sub, neg_mul_neg]
  rcases le_total 0 (Complex.arg z) with h | h
  · rw [abs_of_nonneg h, Complex.norm_mul_cos_arg]
  · rw [abs_of_nonpos h, Real.cos_neg, Complex.norm_mul_cos_arg]

/-- At `p = 4`, `Phi 4 z = -(z ^ 2).re`. -/
theorem Phi_four (z : ℂ) : Phi 4 z = -(z ^ 2).re := by
  rw [Phi_def]
  have h2 : (4 : ℝ) / 2 = 2 := by norm_num
  rw [h2, Real.rpow_two]
  have hcos : Real.cos (2 * (Real.pi - |Complex.arg z|)) = Real.cos (2 * Complex.arg z) := by
    have hsub : 2 * (Real.pi - |Complex.arg z|) = 2 * Real.pi - 2 * |Complex.arg z| := by ring
    rw [hsub, Real.cos_two_pi_sub]
    rcases le_total 0 (Complex.arg z) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [hcos, Real.cos_two_mul]
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  rw [hsq, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  have hcs := Real.sin_sq_add_cos_sq (Complex.arg z)
  linear_combination -‖z‖ ^ 2 * hcs

private lemma integral_h_fn_eq_two_mul_h_base (p : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, h_fn p θ = 2 * ∫ t in (0 : ℝ)..Real.pi, h_base p t := by
  have hcont : Continuous (h_fn p) := continuous_h_fn p
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
  rw [← hsplit]
  have hneg : ∫ θ in (-Real.pi)..0, h_fn p θ = ∫ t in (0 : ℝ)..Real.pi, h_fn p t := by
    have h1 := intervalIntegral.integral_comp_neg (f := h_fn p) (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg, h_fn_neg] at h1
    exact h1
  rw [hneg, ← two_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le Real.pi_pos.le] at ht
  exact h_fn_of_mem_Icc ht.1 ht.2

/-- Strict positivity of the angular integral of `h_fn p` for `2 < p < 4`. -/
theorem integral_h_fn_pos_of_lt_four {p : ℝ} (hp2 : 2 < p) (hp4 : p < 4) :
    0 < ∫ θ in (-Real.pi)..Real.pi, h_fn p θ := by
  rw [integral_h_fn_eq_two_mul_h_base]
  have hp0 : 0 < p := by linarith
  have hbase : ∫ t in (0 : ℝ)..Real.pi, h_base p t = -(2 / p) * Real.sin (p * Real.pi / 2) := by
    have heq : EqOn (h_base p) (fun t ↦ -Real.cos (p / 2 * (Real.pi - t)))
        (Set.uIcc 0 Real.pi) := fun t _ ↦ h_base_of_le_four hp4.le t
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun s ↦ (2 / p) * Real.sin (p / 2 * (Real.pi - s)))
          (-Real.cos (p / 2 * (Real.pi - t))) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ p / 2 * (Real.pi - s)) (-(p / 2)) t := by
        simpa using ((hasDerivAt_const t Real.pi).sub (hasDerivAt_id t)).const_mul (p / 2)
      have h3 := h1.sin.const_mul (2 / p)
      convert h3 using 1
      field_simp
    have hint : IntervalIntegrable (fun t ↦ -Real.cos (p / 2 * (Real.pi - t)))
        volume 0 Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sub_self, mul_zero, Real.sin_zero, sub_zero]
    have : p / 2 * Real.pi = p * Real.pi / 2 := by ring
    rw [this]; ring
  rw [hbase]
  have hsin_neg : Real.sin (p * Real.pi / 2) < 0 := by
    have hlo : Real.pi < p * Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hhi : p * Real.pi / 2 < 2 * Real.pi := by nlinarith [Real.pi_pos]
    have hsub : Real.sin (p * Real.pi / 2) = -Real.sin (p * Real.pi / 2 - Real.pi) := by
      have : p * Real.pi / 2 = (p * Real.pi / 2 - Real.pi) + Real.pi := by ring
      conv_lhs => rw [this]
      rw [Real.sin_add_pi]
    rw [hsub, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpos : 0 < 2 / p := by positivity
  nlinarith

/-- Strict positivity of the angular integral of `h_fn p` for `4 < p`. -/
theorem integral_h_fn_pos_of_gt_four {p : ℝ} (hp4 : 4 < p) :
    0 < ∫ θ in (-Real.pi)..Real.pi, h_fn p θ := by
  rw [integral_h_fn_eq_two_mul_h_base]
  have hp0 : 0 < p := by linarith
  set a := 2 * Real.pi / p
  set b := Real.pi - 2 * Real.pi / p
  have ha0 : 0 < a := by positivity
  have hab : a < b := by
    have h1 : 4 * Real.pi / p < Real.pi := by
      rw [div_lt_iff₀ hp0]; nlinarith [Real.pi_pos]
    have h2 : 2 * a = 4 * Real.pi / p := by simp [a]; ring
    linarith
  have hcont : Continuous (h_base p) := continuous_h_base p
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a)
    (hcont.intervalIntegrable (μ := volume) a Real.pi)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) a b)
    (hcont.intervalIntegrable (μ := volume) b Real.pi)
  rw [← hsplit1, ← hsplit2]
  have hleft : ∫ t in (0 : ℝ)..a, h_base p t = 0 := by
    have heq : EqOn (h_base p) (fun t ↦ -Real.cos (p * t / 2)) (Set.uIcc 0 a) := by
      intro t ht
      rw [Set.uIcc_of_le ha0.le] at ht
      exact h_base_of_gt_four_left hp4 ht.2
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun s ↦ -(2 / p) * Real.sin (p * s / 2)) (-Real.cos (p * t / 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ p * s / 2) (p / 2) t := by
        simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul p).div_const 2
      have h2 := h1.sin.const_mul (-(2 / p))
      convert h2 using 1
      field_simp
    have hint : IntervalIntegrable (fun t ↦ -Real.cos (p * t / 2)) volume 0 a :=
      Continuous.intervalIntegrable (by fun_prop) 0 a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpa : p * a / 2 = Real.pi := by simp [a]; field_simp
    simp [hpa, Real.sin_pi, Real.sin_zero]
  have hright : ∫ t in b..Real.pi, h_base p t = 0 := by
    have hbpi : b ≤ Real.pi := sub_le_self _ (by positivity)
    have heq : EqOn (h_base p) (fun t ↦ -Real.cos (p / 2 * (Real.pi - t)))
        (Set.uIcc b Real.pi) := by
      intro t ht
      rw [Set.uIcc_of_le hbpi] at ht
      exact h_base_of_gt_four_right hp4 ht.1
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ t ∈ Set.uIcc b Real.pi,
        HasDerivAt (fun s ↦ (2 / p) * Real.sin (p / 2 * (Real.pi - s)))
          (-Real.cos (p / 2 * (Real.pi - t))) t := by
      intro t _
      have h1 : HasDerivAt (fun s ↦ p / 2 * (Real.pi - s)) (-(p / 2)) t := by
        simpa using ((hasDerivAt_const t Real.pi).sub (hasDerivAt_id t)).const_mul (p / 2)
      have h2 := h1.sin.const_mul (2 / p)
      convert h2 using 1
      field_simp
    have hint : IntervalIntegrable (fun t ↦ -Real.cos (p / 2 * (Real.pi - t)))
        volume b Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) b Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpb : p / 2 * (Real.pi - b) = Real.pi := by simp [b]; field_simp
    simp [hpb, Real.sin_pi, Real.sin_zero]
  have hmid : 0 < ∫ t in a..b, h_base p t := by
    refine intervalIntegral.integral_pos hab hcont.continuousOn ?_ ?_
    · intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | htb
      · rw [h_base_of_gt_four_right hp4 le_rfl]
        have : p / 2 * (Real.pi - b) = Real.pi := by simp [b]; field_simp
        rw [this, Real.cos_pi]; norm_num
      · rw [h_base_of_gt_four_mid hp4 ht.1 htb]
        exact le_max_of_le_left (abs_nonneg _)
    · refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
      rw [h_base_of_gt_four_left hp4 le_rfl]
      have : p * a / 2 = Real.pi := by simp [a]; field_simp
      rw [this, Real.cos_pi]; norm_num
  linarith

/-- Strict positivity of the angular integral of `h_fn p` for all `p > 2` with `p ≠ 4`. -/
theorem integral_h_fn_pos {p : ℝ} (hp2 : 2 < p) (hp4 : p ≠ 4) :
    0 < ∫ θ in (-Real.pi)..Real.pi, h_fn p θ := by
  rcases lt_or_gt_of_ne hp4 with h | h
  · exact integral_h_fn_pos_of_lt_four hp2 h
  · exact integral_h_fn_pos_of_gt_four h

/-! ### Supporting harmonic functions and local subharmonicity away from zeros -/

private lemma re_exp_mul_cpow_of_ne_zero {w : ℂ} (hw : w ≠ 0) (a α : ℝ) :
    (Complex.exp ((α : ℂ) * Complex.I) * w ^ (a : ℂ)).re =
      ‖w‖ ^ a * Real.cos (a * Complex.arg w + α) := by
  rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add]
  have hlog : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have hexp_arg : (α : ℂ) * Complex.I + Complex.log w * (a : ℂ) =
      ((a * Real.log ‖w‖ : ℝ) : ℂ) + ((a * Complex.arg w + α : ℝ) : ℂ) * Complex.I := by
    rw [hlog]; push_cast; ring
  rw [hexp_arg, Complex.exp_add, Complex.exp_mul_I]
  have hre : Complex.exp ((a * Real.log ‖w‖ : ℝ) : ℂ) = ((Real.exp (a * Real.log ‖w‖) : ℝ) : ℂ) :=
    (Complex.ofReal_exp _).symm
  rw [hre]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  rw [mul_comm a (Real.log ‖w‖), ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

private lemma subharmonicOn_re_of_differentiableOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) :
    TauCeti.SubharmonicOn (fun z ↦ (g z).re) U := by
  have hh : InnerProductSpace.HarmonicOnNhd (fun z ↦ (g z).re) U := fun z hz ↦
    (hg.analyticAt (hU.mem_nhds hz)).harmonicAt_re
  exact hh.subharmonicOn

private lemma frequently_le_setAverage_Psi_comp_of_ne_zero {p : ℝ} (hp2 : 2 < p) (hp4 : p ≠ 4)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hFz₀ : F z₀ ≠ 0) :
    ∃ᶠ r in 𝓝[>] 0, Psi p (F z₀) ≤ ⨍ y in Metric.ball z₀ r, Psi p (F y) := by
  have hp0 : 0 < p := by linarith
  have hcont_comp : ContinuousOn (fun z ↦ Psi p (F z)) U :=
    (continuous_Psi hp2.le).comp_continuousOn hF.continuousOn
  have helper : ∀ (W : Set ℂ) (g : ℂ → ℂ),
      IsOpen W → F z₀ ∈ W → DifferentiableOn ℂ g W →
      (∀ w ∈ W, (g w).re ≤ Psi p w) → (g (F z₀)).re = Psi p (F z₀) →
      ∃ᶠ r in 𝓝[>] 0, Psi p (F z₀) ≤ ⨍ y in Metric.ball z₀ r, Psi p (F y) := by
    intro W g hW hFW hgW hle heq
    set V := U ∩ F ⁻¹' W
    have hV_open : IsOpen V := hF.continuousOn.isOpen_inter_preimage hU hW
    have hz₀V : z₀ ∈ V := ⟨hz₀, hFW⟩
    have hsub_v : TauCeti.SubharmonicOn (fun z ↦ (g (F z)).re) V := by
      refine subharmonicOn_re_of_differentiableOn hV_open ?_
      exact hgW.comp (hF.mono inter_subset_left) (fun z hz ↦ hz.2)
    exact hsub_v.frequently_le_setAverage_of_le hV_open (hcont_comp.mono inter_subset_left)
      (fun y hy ↦ hle (F y) hy.2) hz₀V heq.symm
  rcases lt_or_gt_of_ne hp4 with hlt4 | hgt4
  · -- Case 2 < p < 4: Psi p = Phi p
    by_cases hneg_slit : -(F z₀) ∈ Complex.slitPlane
    · refine helper {w : ℂ | -w ∈ Complex.slitPlane}
        (fun w ↦ -((-w) ^ ((p / 2 : ℝ) : ℂ)))
        (Complex.isOpen_slitPlane.preimage continuous_neg) hneg_slit ?_ ?_ ?_
      · intro w hw
        have hdiff : DifferentiableAt ℂ (fun u : ℂ ↦ -((-u) ^ ((p / 2 : ℝ) : ℂ))) w :=
          (differentiableAt_id.neg.cpow_const hw).neg
        exact hdiff.differentiableWithinAt
      · intro w hw
        have hw0 : w ≠ 0 := by
          intro h0; subst h0; simp at hw
        have h1 := re_exp_mul_cpow_of_ne_zero (neg_ne_zero.mpr hw0) (p / 2) 0
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, norm_neg,
          add_zero] at h1
        rw [Complex.neg_re, h1, Psi_eq_Phi_of_le_four hlt4.le, Phi_def]
        have habs : Real.pi - |Complex.arg w| = |Complex.arg (-w)| := by
          linarith [abs_arg_neg_of_ne_zero hw0]
        rw [habs]
        have hcos : Real.cos (p / 2 * |Complex.arg (-w)|) =
            Real.cos (p / 2 * Complex.arg (-w)) := by
          rcases le_total 0 (Complex.arg (-w)) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
        rw [hcos]; ring_nf; exact le_rfl
      · have h1 := re_exp_mul_cpow_of_ne_zero (neg_ne_zero.mpr hFz₀) (p / 2) 0
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, norm_neg,
          add_zero] at h1
        rw [Complex.neg_re, h1, Psi_eq_Phi_of_le_four hlt4.le, Phi_def]
        have habs : Real.pi - |Complex.arg (F z₀)| = |Complex.arg (-F z₀)| := by
          linarith [abs_arg_neg_of_ne_zero hFz₀]
        rw [habs]
        have hcos : Real.cos (p / 2 * |Complex.arg (-F z₀)|) =
            Real.cos (p / 2 * Complex.arg (-F z₀)) := by
          rcases le_total 0 (Complex.arg (-F z₀)) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
        rw [hcos]; ring
    · -- F z₀ ∈ (0, ∞), so arg (F z₀) = 0 and F z₀ ∈ slitPlane
      have hFz₀_re : 0 < (F z₀).re ∧ (F z₀).im = 0 := by
        rw [Complex.mem_slitPlane_iff] at hneg_slit
        push Not at hneg_slit
        have him : (F z₀).im = 0 := by simpa using hneg_slit.2
        have hre_nonneg : 0 ≤ (F z₀).re := by simpa using hneg_slit.1
        exact ⟨lt_of_le_of_ne hre_nonneg (fun h ↦ hFz₀ (Complex.ext h.symm him)), him⟩
      have harg0 : Complex.arg (F z₀) = 0 :=
        Complex.arg_eq_zero_iff.mpr ⟨hFz₀_re.1.le, hFz₀_re.2⟩
      have hslit0 : F z₀ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hFz₀_re.1)
      set W := {w : ℂ | w ∈ Complex.slitPlane ∧ |Complex.arg w| < 2 * Real.pi / p}
      have hW_open : IsOpen W := by
        rw [isOpen_iff_mem_nhds]
        intro w hw
        have hcont_arg : ContinuousAt (fun u ↦ |Complex.arg u|) w :=
          continuous_abs.continuousAt.comp (Complex.continuousAt_arg hw.1)
        have h1 : {u : ℂ | |Complex.arg u| < 2 * Real.pi / p} ∈ 𝓝 w :=
          hcont_arg.preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2)
        exact Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hw.1) h1
      have hFW : F z₀ ∈ W := ⟨hslit0, by rw [harg0, abs_zero]; positivity⟩
      refine helper W
        (fun w ↦ -(Complex.exp (((-(p * Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
          w ^ ((p / 2 : ℝ) : ℂ))) hW_open hFW ?_ ?_ ?_
      · intro w hw
        have hdiff : DifferentiableAt ℂ
            (fun u : ℂ ↦ -(Complex.exp (((-(p * Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
              u ^ ((p / 2 : ℝ) : ℂ))) w :=
          ((differentiableAt_id.cpow_const hw.1).const_mul _).neg
        exact hdiff.differentiableWithinAt
      · intro w hw
        have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw.1
        rw [Complex.neg_re, re_exp_mul_cpow_of_ne_zero hw0 (p / 2) (-(p * Real.pi / 2)),
          Psi_eq_Phi_of_le_four hlt4.le, Phi_def]
        have harg_eq : p / 2 * Complex.arg w + -(p * Real.pi / 2) =
            -(p / 2 * (Real.pi - Complex.arg w)) := by ring
        rw [harg_eq, Real.cos_neg]
        rcases le_or_gt 0 (Complex.arg w) with hge | hlt
        · rw [abs_of_nonneg hge]; ring_nf; exact le_rfl
        · rw [abs_of_neg hlt]
          have hdiff : Real.cos (p / 2 * (Real.pi - Complex.arg w)) -
              Real.cos (p / 2 * (Real.pi - -Complex.arg w)) =
              2 * Real.sin (p * Real.pi / 2) * Real.sin (p * Complex.arg w / 2) := by
            have h1 : p / 2 * (Real.pi - Complex.arg w) =
                p * Real.pi / 2 - p * Complex.arg w / 2 := by ring
            have h2 : p / 2 * (Real.pi - -Complex.arg w) =
                p * Real.pi / 2 + p * Complex.arg w / 2 := by ring
            rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
          have hsin1 : Real.sin (p * Real.pi / 2) < 0 := by
            have hsub : Real.sin (p * Real.pi / 2) = -Real.sin (p * Real.pi / 2 - Real.pi) := by
              have : p * Real.pi / 2 = (p * Real.pi / 2 - Real.pi) + Real.pi := by ring
              conv_lhs => rw [this]; rw [Real.sin_add_pi]
            rw [hsub, neg_lt_zero]
            exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
              (by nlinarith [Real.pi_pos])
          have hsin2 : Real.sin (p * Complex.arg w / 2) < 0 := by
            have hlo : -Real.pi < p * Complex.arg w / 2 := by
              have habs_lt : -Complex.arg w < 2 * Real.pi / p := by
                simpa [abs_of_neg hlt] using hw.2
              have hmul : p * (-Complex.arg w) < 2 * Real.pi := by
                have := mul_lt_mul_of_pos_left habs_lt hp0
                rwa [mul_div_cancel₀ _ hp0.ne'] at this
              linarith
            have hhi : p * Complex.arg w / 2 < 0 := by nlinarith
            have : Real.sin (p * Complex.arg w / 2) = -Real.sin (-(p * Complex.arg w / 2)) := by
              rw [Real.sin_neg, neg_neg]
            rw [this, neg_lt_zero]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hpos_diff : 0 ≤ Real.cos (p / 2 * (Real.pi - Complex.arg w)) -
              Real.cos (p / 2 * (Real.pi - -Complex.arg w)) := by
            rw [hdiff]; nlinarith
          have hrpow : 0 ≤ ‖w‖ ^ (p / 2) := Real.rpow_nonneg (norm_nonneg w) _
          nlinarith
      · rw [Complex.neg_re, re_exp_mul_cpow_of_ne_zero hFz₀ (p / 2) (-(p * Real.pi / 2)),
          Psi_eq_Phi_of_le_four hlt4.le, Phi_def, harg0, abs_zero]
        have : p / 2 * 0 + -(p * Real.pi / 2) = -(p / 2 * (Real.pi - 0)) := by ring
        rw [this, Real.cos_neg]; ring
  · -- Case 4 < p
    set a := 2 * Real.pi / p
    set b := Real.pi - 2 * Real.pi / p
    have ha_pos : 0 < a := by positivity
    have hab : a < b := by
      have h1 : 4 * Real.pi / p < Real.pi := by
        rw [div_lt_iff₀ hp0]; nlinarith [Real.pi_pos]
      have h2 : 2 * a = 4 * Real.pi / p := by simp [a]; ring
      linarith
    have hb_lt_pi : b < Real.pi := sub_lt_self _ (by positivity)
    have hcase_left : ∀ {G : ℂ → ℂ}, DifferentiableOn ℂ G U → G z₀ ≠ 0 →
        |Complex.arg (G z₀)| ≤ a →
        ∃ᶠ r in 𝓝[>] 0, Psi p (G z₀) ≤ ⨍ y in Metric.ball z₀ r, Psi p (G y) := by
      intro G hG hGz₀ hle_a
      have hcont_G : ContinuousOn (fun z ↦ Psi p (G z)) U :=
        (continuous_Psi hp2.le).comp_continuousOn hG.continuousOn
      set W := {w : ℂ | w ∈ Complex.slitPlane ∧ |Complex.arg w| < b}
      have hW_open : IsOpen W := by
        rw [isOpen_iff_mem_nhds]
        intro w hw
        have hcont_arg : ContinuousAt (fun u ↦ |Complex.arg u|) w :=
          continuous_abs.continuousAt.comp (Complex.continuousAt_arg hw.1)
        exact Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hw.1)
          (hcont_arg.preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2))
      have hG_slit : G z₀ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff_not_le_zero]
        intro hle0
        have harg_pi : Complex.arg (G z₀) = Real.pi :=
          Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hle0.1 (fun hr ↦ hGz₀ (Complex.ext hr hle0.2)),
            hle0.2⟩
        rw [harg_pi, abs_of_pos Real.pi_pos] at hle_a
        linarith
      have hGW : G z₀ ∈ W := ⟨hG_slit, lt_of_le_of_lt hle_a hab⟩
      set V := U ∩ G ⁻¹' W
      have hV_open : IsOpen V := hG.continuousOn.isOpen_inter_preimage hU hW_open
      have hsub_v : TauCeti.SubharmonicOn (fun z ↦ (-((G z) ^ ((p / 2 : ℝ) : ℂ))).re) V := by
        refine subharmonicOn_re_of_differentiableOn hV_open ?_
        intro z hz
        have hdiffG : DifferentiableWithinAt ℂ G V z := (hG z hz.1).mono inter_subset_left
        have hdiff_cpow : DifferentiableAt ℂ (fun u : ℂ ↦ -(u ^ ((p / 2 : ℝ) : ℂ))) (G z) :=
          (differentiableAt_id.cpow_const hz.2.1).neg
        exact hdiff_cpow.comp_differentiableWithinAt z hdiffG
      have hle_V : ∀ y ∈ V, (-((G y) ^ ((p / 2 : ℝ) : ℂ))).re ≤ Psi p (G y) := by
        intro y hy
        have hy0 : G y ≠ 0 := Complex.slitPlane_ne_zero hy.2.1
        have hre := re_exp_mul_cpow_of_ne_zero hy0 (p / 2) 0
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, add_zero] at hre
        rw [Complex.neg_re, hre, Psi_def, h_fn_of_abs_le_pi (Complex.abs_arg_le_pi (G y))]
        have hcos_abs : Real.cos (p / 2 * Complex.arg (G y)) =
            Real.cos (p * |Complex.arg (G y)| / 2) := by
          have h1 : p * |Complex.arg (G y)| / 2 = p / 2 * |Complex.arg (G y)| := by ring
          rw [h1]
          rcases le_total 0 (Complex.arg (G y)) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
        rw [hcos_abs]
        by_cases ha_le : |Complex.arg (G y)| ≤ a
        · rw [h_base_of_gt_four_left hgt4 ha_le]; ring_nf; exact le_rfl
        · rw [h_base_of_gt_four_mid hgt4 (lt_of_not_ge ha_le) hy.2.2]
          have h1 : -Real.cos (p * |Complex.arg (G y)| / 2) ≤
              |Real.cos (p * |Complex.arg (G y)| / 2)| := neg_le_abs _
          have h2 : |Real.cos (p * |Complex.arg (G y)| / 2)| ≤
              max |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - |Complex.arg (G y)|))|
                |Real.cos (p * |Complex.arg (G y)| / 2)| := le_max_right _ _
          have hrpow : 0 ≤ ‖G y‖ ^ (p / 2) := Real.rpow_nonneg (norm_nonneg _) _
          nlinarith
      have heq_z₀ : Psi p (G z₀) = (-((G z₀) ^ ((p / 2 : ℝ) : ℂ))).re := by
        have hre := re_exp_mul_cpow_of_ne_zero hGz₀ (p / 2) 0
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, add_zero] at hre
        rw [Complex.neg_re, hre, Psi_def, h_fn_of_abs_le_pi (Complex.abs_arg_le_pi (G z₀)),
          h_base_of_gt_four_left hgt4 hle_a]
        have hcos_abs : Real.cos (p / 2 * Complex.arg (G z₀)) =
            Real.cos (p * |Complex.arg (G z₀)| / 2) := by
          have h1 : p * |Complex.arg (G z₀)| / 2 = p / 2 * |Complex.arg (G z₀)| := by ring
          rw [h1]
          rcases le_total 0 (Complex.arg (G z₀)) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
        rw [hcos_abs]; ring
      exact hsub_v.frequently_le_setAverage_of_le hV_open (hcont_G.mono inter_subset_left)
        hle_V ⟨hz₀, hGW⟩ heq_z₀
    by_cases h1 : |Complex.arg (F z₀)| ≤ a
    · exact hcase_left hF hFz₀ h1
    · by_cases h2 : b ≤ |Complex.arg (F z₀)|
      · have hle_neg : |Complex.arg (-(F z₀))| ≤ a := by
          rw [abs_arg_neg_of_ne_zero hFz₀]; simp only [a, b] at h2 ⊢; linarith
        have hres := hcase_left hF.neg (neg_ne_zero.mpr hFz₀) hle_neg
        refine hres.mono fun r hr ↦ ?_
        have hfn_eq : (fun y ↦ Psi p (-F y)) = (fun y ↦ Psi p (F y)) :=
          funext fun y ↦ Psi_neg_of_gt_four hgt4 (F y)
        simpa [Psi_neg_of_gt_four hgt4, hfn_eq] using hr
      · -- Middle open sector: a < |arg (F z₀)| < b
        have ha_lt : a < |Complex.arg (F z₀)| := lt_of_not_ge h1
        have hb_lt : |Complex.arg (F z₀)| < b := lt_of_not_ge h2
        set W := {w : ℂ | w ∈ Complex.slitPlane ∧ -w ∈ Complex.slitPlane ∧
          a < |Complex.arg w| ∧ |Complex.arg w| < b}
        have hW_open : IsOpen W := by
          rw [isOpen_iff_mem_nhds]
          intro w hw
          have hcont_arg : ContinuousAt (fun u ↦ |Complex.arg u|) w :=
            continuous_abs.continuousAt.comp (Complex.continuousAt_arg hw.1)
          have h1' := Complex.isOpen_slitPlane.mem_nhds hw.1
          have h2' := (Complex.isOpen_slitPlane.preimage continuous_neg).mem_nhds hw.2.1
          have h3' := hcont_arg.preimage_mem_nhds (isOpen_Ioi.mem_nhds hw.2.2.1)
          have h4' := hcont_arg.preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2.2.2)
          exact Filter.inter_mem h1' (Filter.inter_mem h2' (Filter.inter_mem h3' h4'))
        have hFz₀_slit : F z₀ ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff_not_le_zero]
          intro hle0
          have harg_pi : Complex.arg (F z₀) = Real.pi :=
            Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hle0.1
              (fun hr ↦ hFz₀ (Complex.ext hr hle0.2)), hle0.2⟩
          rw [harg_pi, abs_of_pos Real.pi_pos] at hb_lt
          linarith
        have hnegFz₀_slit : -(F z₀) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff_not_le_zero]
          intro hle0
          have hre_nonneg : 0 ≤ (F z₀).re := by simpa using hle0.1
          have him : (F z₀).im = 0 := by simpa using hle0.2
          have harg0 : Complex.arg (F z₀) = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre_nonneg, him⟩
          rw [harg0, abs_zero] at ha_lt
          linarith
        have hFW : F z₀ ∈ W := ⟨hFz₀_slit, hnegFz₀_slit, ha_lt, hb_lt⟩
        have hPsi_W : ∀ w ∈ W, Psi p w = ‖w‖ ^ (p / 2) *
            max |Real.cos ((1 / 2 : ℝ) * p * (Real.pi - |Complex.arg w|))|
              |Real.cos (p * |Complex.arg w| / 2)| := fun w hw ↦ by
          rw [Psi_def, h_fn_of_abs_le_pi (Complex.abs_arg_le_pi w),
            h_base_of_gt_four_mid hgt4 hw.2.2.1 hw.2.2.2]
        have hre_pos : ∀ w ∈ W, (w ^ ((p / 2 : ℝ) : ℂ)).re =
            ‖w‖ ^ (p / 2) * Real.cos (p * |Complex.arg w| / 2) := by
          intro w hw
          have h := re_exp_mul_cpow_of_ne_zero (Complex.slitPlane_ne_zero hw.1) (p / 2) 0
          simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, add_zero] at h
          rw [h]
          congr 1
          have h1' : p * |Complex.arg w| / 2 = p / 2 * |Complex.arg w| := by ring
          rw [h1']
          rcases le_total 0 (Complex.arg w) with hc | hc
          · rw [abs_of_nonneg hc]
          · rw [abs_of_nonpos hc, mul_neg, Real.cos_neg]
        have hre_neg : ∀ w ∈ W, ((-w) ^ ((p / 2 : ℝ) : ℂ)).re =
            ‖w‖ ^ (p / 2) * Real.cos ((1 / 2 : ℝ) * p * (Real.pi - |Complex.arg w|)) := by
          intro w hw
          have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw.1
          have h := re_exp_mul_cpow_of_ne_zero (neg_ne_zero.mpr hw0) (p / 2) 0
          simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, norm_neg,
            add_zero] at h
          rw [h]
          congr 1
          have habs : Real.pi - |Complex.arg w| = |Complex.arg (-w)| := by
            linarith [abs_arg_neg_of_ne_zero hw0]
          rw [habs]
          have h1' : (1 / 2 : ℝ) * p * |Complex.arg (-w)| = p / 2 * |Complex.arg (-w)| := by ring
          rw [h1']
          rcases le_total 0 (Complex.arg (-w)) with hc | hc
          · rw [abs_of_nonneg hc]
          · rw [abs_of_nonpos hc, mul_neg, Real.cos_neg]
        set c₁ := Real.cos ((1 / 2 : ℝ) * p * (Real.pi - |Complex.arg (F z₀)|))
        set c₂ := Real.cos (p * |Complex.arg (F z₀)| / 2)
        rcases le_total |c₂| |c₁| with hmax | hmax
        · rcases le_total 0 c₁ with hc1 | hc1
          · refine helper W (fun w ↦ (-w) ^ ((p / 2 : ℝ) : ℂ)) hW_open hFW
              (fun w hw ↦ (differentiableAt_id.neg.cpow_const hw.2.1).differentiableWithinAt)
              (fun w hw ↦ ?_) ?_
            · rw [hre_neg w hw, hPsi_W w hw]
              exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (le_max_left _ _))
                (Real.rpow_nonneg (norm_nonneg w) _)
            · rw [hre_neg (F z₀) hFW, hPsi_W (F z₀) hFW, max_eq_left hmax, abs_of_nonneg hc1]
          · refine helper W (fun w ↦ -((-w) ^ ((p / 2 : ℝ) : ℂ))) hW_open hFW
              (fun w hw ↦ (differentiableAt_id.neg.cpow_const hw.2.1).neg.differentiableWithinAt)
              (fun w hw ↦ ?_) ?_
            · rw [Complex.neg_re, hre_neg w hw, hPsi_W w hw, ← mul_neg]
              exact mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) (le_max_left _ _))
                (Real.rpow_nonneg (norm_nonneg w) _)
            · rw [Complex.neg_re, hre_neg (F z₀) hFW, hPsi_W (F z₀) hFW, max_eq_left hmax,
                abs_of_nonpos hc1, mul_neg]
        · rcases le_total 0 c₂ with hc2 | hc2
          · refine helper W (fun w ↦ w ^ ((p / 2 : ℝ) : ℂ)) hW_open hFW
              (fun w hw ↦ (differentiableAt_id.cpow_const hw.1).differentiableWithinAt)
              (fun w hw ↦ ?_) ?_
            · rw [hre_pos w hw, hPsi_W w hw]
              exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (le_max_right _ _))
                (Real.rpow_nonneg (norm_nonneg w) _)
            · rw [hre_pos (F z₀) hFW, hPsi_W (F z₀) hFW, max_eq_right hmax, abs_of_nonneg hc2]
          · refine helper W (fun w ↦ -(w ^ ((p / 2 : ℝ) : ℂ))) hW_open hFW
              (fun w hw ↦ (differentiableAt_id.cpow_const hw.1).neg.differentiableWithinAt)
              (fun w hw ↦ ?_) ?_
            · rw [Complex.neg_re, hre_pos w hw, hPsi_W w hw, ← mul_neg]
              exact mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) (le_max_right _ _))
                (Real.rpow_nonneg (norm_nonneg w) _)
            · rw [Complex.neg_re, hre_pos (F z₀) hFW, hPsi_W (F z₀) hFW, max_eq_right hmax,
                abs_of_nonpos hc2, mul_neg]

/-! ### Polar-coordinate integral at a zero of a holomorphic function -/

private lemma integral_periodic_mul_add {H : ℝ → ℝ} (hH_per : Function.Periodic H (2 * Real.pi))
    (hH_int : ∀ a b, IntervalIntegrable H volume a b) {m : ℕ} (hm : 0 < m) (φ : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, H ((m : ℝ) * θ + φ) = ∫ θ in (-Real.pi)..Real.pi, H θ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [intervalIntegral.integral_comp_mul_add H hm0 φ]
  have hlen : ∀ (k : ℕ) (a : ℝ),
      ∫ u in a..(a + (k : ℝ) * (2 * Real.pi)), H u =
        (k : ℝ) * ∫ u in (-Real.pi)..Real.pi, H u := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have heq : a + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (a + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [heq]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hH_int a (a + (k : ℝ) * (2 * Real.pi)))
        (hH_int (a + (k : ℝ) * (2 * Real.pi)) ((a + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi))
      rw [← hsplit, ih a]
      have hshift := hH_per.intervalIntegral_add_eq (a + (k : ℝ) * (2 * Real.pi)) (-Real.pi)
      have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [hpi] at hshift
      rw [hshift]
      push_cast; ring
  have hend : (m : ℝ) * Real.pi + φ = ((m : ℝ) * (-Real.pi) + φ) + (m : ℝ) * (2 * Real.pi) := by
    ring
  rw [hend, hlen m ((m : ℝ) * (-Real.pi) + φ), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm0,
    one_mul]

private lemma setIntegral_ball_zero_polar (r : ℝ) (f : ℂ → ℝ) :
    ∫ w in Metric.ball (0 : ℂ) r, f w =
      ∫ p in Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * f (Complex.polarCoord.symm p) := by
  rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    Complex.polarCoord_target
  rw [htarget]
  rw [← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
    ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  congr 1
  ext ⟨ρ, θ⟩
  simp only [Set.indicator, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, Metric.mem_ball,
    dist_zero_right, Complex.norm_polarCoord_symm, smul_eq_mul]
  by_cases h1 : 0 < ρ ∧ -Real.pi < θ ∧ θ < Real.pi
  · have hρ : |ρ| = ρ := abs_of_pos h1.1
    rw [hρ]
    by_cases h2 : ρ < r
    · simp [h1.1, h1.2.1, h1.2.2, h2]
    · simp [h1.1, h1.2.1, h1.2.2, h2]
  · have hn1 : ¬ ((0 < ρ ∧ ρ < r) ∧ (-Real.pi < θ ∧ θ < Real.pi)) := fun ⟨⟨a, _⟩, c, d⟩ ↦
      h1 ⟨a, c, d⟩
    simp only [h1, hn1, ↓reduceIte]

private lemma frequently_le_setAverage_Psi_comp_of_eq_zero {p : ℝ} (hp2 : 2 < p) (hp4 : p ≠ 4)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hFz₀ : F z₀ = 0) :
    ∃ᶠ r in 𝓝[>] 0, Psi p (F z₀) ≤ ⨍ y in Metric.ball z₀ r, Psi p (F y) := by
  have hp0 : 0 < p := by linarith
  rw [hFz₀, Psi_zero hp0]
  have hFa : AnalyticAt ℂ F z₀ := hF.analyticAt (hU.mem_nhds hz₀)
  by_cases htop : analyticOrderAt F z₀ = ⊤
  · have hev : ∀ᶠ z in 𝓝 z₀, F z = 0 := analyticOrderAt_eq_top.mp htop
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hzero⟩ := hev
    refine Filter.Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have havg : ⨍ y in Metric.ball z₀ r, Psi p (F y) = 0 := by
      have heq : ∀ y ∈ Metric.ball z₀ r, Psi p (F y) = (0 : ℝ) := by
        intro y hy
        have hy' : dist y z₀ < δ := lt_trans hy hr.2
        rw [hzero hy', Psi_zero hp0]
      rw [MeasureTheory.setAverage_congr_fun Metric.isOpen_ball.measurableSet
        (Filter.Eventually.of_forall heq)]
      simp
    rw [havg]
  · obtain ⟨G, hGa, hGz₀, hFG⟩ := hFa.analyticOrderAt_ne_top.mp htop
    set m := analyticOrderNatAt F z₀
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
      have hself : F z₀ = (z₀ - z₀) ^ m • G z₀ := hFG.self_of_nhds
      rw [hm_eq, pow_zero, one_smul] at hself
      exact hGz₀ (hself.symm.trans hFz₀)
    set c := G z₀
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hGz₀
    set I₀ := ∫ θ in (-Real.pi)..Real.pi, h_fn p θ
    have hI₀_pos : 0 < I₀ := integral_h_fn_pos hp2 hp4
    set ε := ‖c‖ ^ (p / 2) * I₀ / (4 * Real.pi)
    have hε_pos : 0 < ε := by positivity
    have huc : UniformContinuousOn (Psi p) (Metric.closedBall (0 : ℂ) (‖c‖ + 1)) :=
      (isCompact_closedBall (0 : ℂ) (‖c‖ + 1)).uniformContinuousOn_of_continuous
        (continuous_Psi hp2.le).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, huc_bound⟩ := huc ε hε_pos
    have hG_cont : ContinuousAt G z₀ := hGa.continuousAt
    have hG_close : ∀ᶠ z in 𝓝 z₀, ‖G z - c‖ < min η 1 := by
      have h := hG_cont.eventually (Metric.ball_mem_nhds c (lt_min hη zero_lt_one))
      exact h.mono fun z hz ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hcomb : ∀ᶠ z in 𝓝 z₀,
        z ∈ U ∧ F z = (z - z₀) ^ m * G z ∧ ‖G z - c‖ < min η 1 := by
      filter_upwards [hU.mem_nhds hz₀, hFG, hG_close] with z h0 h1 h2
      exact ⟨h0, by simpa [smul_eq_mul] using h1, h2⟩
    rw [Metric.eventually_nhds_iff] at hcomb
    obtain ⟨δ, hδ, hball_δ⟩ := hcomb
    have hlow : ∀ w ∈ Metric.ball (0 : ℂ) δ,
        Psi p (w ^ m * c) - ε * ‖w‖ ^ ((m : ℝ) * (p / 2)) ≤ Psi p (F (z₀ + w)) := by
      intro w hw
      have hdist : dist (z₀ + w) z₀ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      obtain ⟨_, hFw, hGw⟩ := hball_δ hdist
      have hFw' : F (z₀ + w) = w ^ m * G (z₀ + w) := by simpa using hFw
      rw [hFw']
      by_cases hw0 : w = 0
      · subst hw0
        rw [zero_pow hm_pos.ne', zero_mul, zero_mul, Psi_zero hp0, norm_zero,
          Real.zero_rpow (by positivity : (m : ℝ) * (p / 2) ≠ 0), mul_zero, sub_zero]
      · set u : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
        have hw_eq : w = ((‖w‖ : ℝ) : ℂ) * u := by
          simp only [u, ← mul_assoc, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), Complex.ofReal_one, one_mul]
        have hpow_eq : w ^ m = ((‖w‖ ^ m : ℝ) : ℂ) * u ^ m := by
          conv_lhs => rw [hw_eq]
          rw [mul_pow, Complex.ofReal_pow]
        have h1 : Psi p (w ^ m * G (z₀ + w)) =
            ‖w‖ ^ ((m : ℝ) * (p / 2)) * Psi p (u ^ m * G (z₀ + w)) := by
          rw [hpow_eq, mul_assoc, Psi_real_mul hp0 (pow_nonneg (norm_nonneg w) m),
            ← Real.rpow_natCast ‖w‖ m, ← Real.rpow_mul (norm_nonneg w)]
        have h2 : Psi p (w ^ m * c) =
            ‖w‖ ^ ((m : ℝ) * (p / 2)) * Psi p (u ^ m * c) := by
          rw [hpow_eq, mul_assoc, Psi_real_mul hp0 (pow_nonneg (norm_nonneg w) m),
            ← Real.rpow_natCast ‖w‖ m, ← Real.rpow_mul (norm_nonneg w)]
        rw [h1, h2]
        have ha_mem : u ^ m * G (z₀ + w) ∈ Metric.closedBall (0 : ℂ) (‖c‖ + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_pow, hu_norm, one_pow,
            one_mul]
          have htri : ‖G (z₀ + w)‖ ≤ ‖c‖ + ‖G (z₀ + w) - c‖ := by
            simpa [add_comm] using norm_le_norm_sub_add (G (z₀ + w)) c
          linarith [lt_of_lt_of_le hGw (min_le_right η 1)]
        have hb_mem : u ^ m * c ∈ Metric.closedBall (0 : ℂ) (‖c‖ + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_pow, hu_norm, one_pow,
            one_mul]
          linarith
        have hdist_u : dist (u ^ m * G (z₀ + w)) (u ^ m * c) < η := by
          rw [dist_eq_norm, ← mul_sub, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
          exact lt_of_lt_of_le hGw (min_le_left η 1)
        have hdiff_lt : |Psi p (u ^ m * G (z₀ + w)) - Psi p (u ^ m * c)| < ε := by
          simpa [Real.dist_eq] using huc_bound _ ha_mem _ hb_mem hdist_u
        have hle_sub : Psi p (u ^ m * c) - ε ≤ Psi p (u ^ m * G (z₀ + w)) := by
          linarith [(abs_lt.mp hdiff_lt).1]
        have hrpow_nn : 0 ≤ ‖w‖ ^ ((m : ℝ) * (p / 2)) := Real.rpow_nonneg (norm_nonneg w) _
        nlinarith
    -- Compute the polar integral of the lower bound on ball 0 r for 0 < r < δ
    set H : ℝ → ℝ := fun θ ↦ Psi p (Complex.exp ((θ : ℂ) * Complex.I))
    have hH_cont : Continuous H :=
      (continuous_Psi hp2.le).comp
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hH_per : Function.Periodic H (2 * Real.pi) := fun θ ↦ by
      simp only [H]
      congr 1
      have harg : (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hH_eq_I₀ : ∫ θ in (-Real.pi)..Real.pi, H θ = I₀ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      simp only [H, Psi_def, Complex.norm_exp_ofReal_mul_I, Real.one_rpow, one_mul]
      rcases eq_or_lt_of_le hθ.1 with rfl | hgt
      · have hexp : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
          rw [Complex.exp_mul_I]
          simp [Complex.cos_neg, Complex.sin_neg]
        rw [hexp, Complex.arg_neg_one, h_fn_neg]
      · have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
            (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := Complex.exp_mul_I _
        rw [hexp, Complex.arg_cos_add_sin_mul_I ⟨hgt, hθ.2⟩]
    set φ : ℝ := Complex.arg c
    set L : ℂ → ℝ := fun w ↦ Psi p (w ^ m * c) - ε * ‖w‖ ^ ((m : ℝ) * (p / 2))
    have hcont_L : Continuous L := by
      refine ((continuous_Psi hp2.le).comp ((continuous_id.pow m).mul continuous_const)).sub ?_
      exact continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity))
    refine Filter.Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [MeasureTheory.setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
    -- Translate integral from ball z₀ r to ball 0 r
    have htrans : ∫ y in Metric.ball z₀ r, Psi p (F y) =
        ∫ w in Metric.ball (0 : ℂ) r, Psi p (F (z₀ + w)) := by
      rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet,
        ← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet,
        ← MeasureTheory.integral_add_left_eq_self
          ((Metric.ball z₀ r).indicator (fun y ↦ Psi p (F y))) z₀]
      congr 1; ext w
      simp only [Set.indicator, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
    rw [htrans]
    have hF_cb : ContinuousOn (fun w ↦ F (z₀ + w)) (Metric.closedBall (0 : ℂ) r) := by
      refine hF.continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_
      intro w hw
      have hdist : dist (z₀ + w) z₀ < δ := by
        rw [dist_eq_norm, add_sub_cancel_left]
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        exact lt_of_le_of_lt hw hr.2
      exact (hball_δ hdist).1
    have hcont_F : ContinuousOn (fun w ↦ Psi p (F (z₀ + w))) (Metric.closedBall (0 : ℂ) r) :=
      (continuous_Psi hp2.le).comp_continuousOn hF_cb
    have hint_F : IntegrableOn (fun w ↦ Psi p (F (z₀ + w))) (Metric.ball (0 : ℂ) r) volume :=
      (hcont_F.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
        Metric.ball_subset_closedBall
    have hint_L : IntegrableOn L (Metric.ball (0 : ℂ) r) volume :=
      (hcont_L.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
        Metric.ball_subset_closedBall
    have hmono : ∫ w in Metric.ball (0 : ℂ) r, L w ≤
        ∫ w in Metric.ball (0 : ℂ) r, Psi p (F (z₀ + w)) :=
      MeasureTheory.setIntegral_mono_on hint_L hint_F Metric.isOpen_ball.measurableSet
        fun w hw ↦ hlow w (Metric.ball_subset_ball hr.2.le hw)
    refine le_trans ?_ hmono
    rw [setIntegral_ball_zero_polar r L]
    have hpolar_eq :
        ∫ q in Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi,
          q.1 * L (Complex.polarCoord.symm q) =
        ∫ q in Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (q.1 * q.1 ^ ((m : ℝ) * (p / 2))) *
            (‖c‖ ^ (p / 2) * H ((m : ℝ) * q.2 + φ) - ε) := by
      refine MeasureTheory.setIntegral_congr_fun
        (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨ρ, θ⟩ hq ↦ ?_
      have hρ0 : 0 < ρ := hq.1.1
      have hsymm : Complex.polarCoord.symm (ρ, θ) =
          (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
      have hprod : (Complex.polarCoord.symm (ρ, θ)) ^ m * c =
          ((ρ ^ m * ‖c‖ : ℝ) : ℂ) *
            Complex.exp ((((m : ℝ) * θ + φ : ℝ) : ℂ) * Complex.I) := by
        rw [hsymm, mul_pow, ← Complex.exp_nat_mul]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
        have hexp :
            Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp ((φ : ℂ) * Complex.I) =
            Complex.exp ((((m : ℝ) * θ + φ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        calc
          (ρ : ℂ) ^ m * Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
              ((‖c‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
            = ((ρ : ℂ) ^ m * (‖c‖ : ℂ)) *
                (Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
                  Complex.exp ((φ : ℂ) * Complex.I)) := by ring
          _ = ((ρ ^ m * ‖c‖ : ℝ) : ℂ) *
                Complex.exp ((((m : ℝ) * θ + φ : ℝ) : ℂ) * Complex.I) := by
              rw [hexp]; push_cast; rfl
      have hPsi_val : Psi p ((Complex.polarCoord.symm (ρ, θ)) ^ m * c) =
          ρ ^ ((m : ℝ) * (p / 2)) * (‖c‖ ^ (p / 2) * H ((m : ℝ) * θ + φ)) := by
        rw [hprod, Psi_real_mul hp0 (mul_nonneg (pow_nonneg hρ0.le m) (norm_nonneg c)),
          Real.mul_rpow (pow_nonneg hρ0.le m) (norm_nonneg c),
          ← Real.rpow_natCast ρ m, ← Real.rpow_mul hρ0.le]
        simp only [H]; ring
      simp only [L, hnorm, hPsi_val]
      ring
    rw [hpolar_eq, Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod_mul (f := fun ρ : ℝ ↦ ρ * ρ ^ ((m : ℝ) * (p / 2)))
        (g := fun θ : ℝ ↦ ‖c‖ ^ (p / 2) * H ((m : ℝ) * θ + φ) - ε)]
    refine mul_nonneg ?_ ?_
    · exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦
        mul_nonneg hρ.1.le (Real.rpow_nonneg hρ.1.le _)
    · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hH_comp_int : IntervalIntegrable
          (fun θ ↦ ‖c‖ ^ (p / 2) * H ((m : ℝ) * θ + φ)) volume (-Real.pi) Real.pi := by
        refine Continuous.intervalIntegrable ?_ (-Real.pi) Real.pi
        exact continuous_const.mul
          (hH_cont.comp ((continuous_const.mul continuous_id).add continuous_const))
      rw [intervalIntegral.integral_sub hH_comp_int intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        integral_periodic_mul_add hH_per (fun a b ↦ hH_cont.intervalIntegrable a b) hm_pos φ,
        hH_eq_I₀]
      have hval : ‖c‖ ^ (p / 2) * I₀ - (Real.pi - -Real.pi) * ε =
          ‖c‖ ^ (p / 2) * I₀ / 2 := by
        simp only [ε]
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      rw [hval]
      positivity

/-! ### General holomorphic composition theorem -/

/-- For `p ≥ 2`, `IsOpen U`, and `DifferentiableOn ℂ F U`, the composition `Psi p ∘ F` is
subharmonic on `U`. -/
theorem subharmonicOn_Psi_comp {p : ℝ} (hp : 2 ≤ p) {U : Set ℂ} (hU : IsOpen U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
    TauCeti.SubharmonicOn (fun z ↦ Psi p (F z)) U := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have heq : (fun z ↦ Psi 2 (F z)) = (fun z ↦ (F z).re) := by
      ext z; rw [Psi_eq_Phi_of_le_four (by norm_num), Phi_two]
    rw [heq]
    exact subharmonicOn_re_of_differentiableOn hU hF
  · by_cases hp4 : p = 4
    · subst hp4
      have heq : (fun z ↦ Psi 4 (F z)) = (fun z ↦ (-(F z) ^ 2).re) := by
        ext z; rw [Psi_eq_Phi_of_le_four le_rfl, Phi_four, Complex.neg_re]
      rw [heq]
      exact subharmonicOn_re_of_differentiableOn hU (hF.pow 2).neg
    · refine ⟨(continuous_Psi hp).comp_continuousOn hF.continuousOn, fun z₀ hz₀ ↦ ?_⟩
      by_cases hFz₀ : F z₀ = 0
      · exact frequently_le_setAverage_Psi_comp_of_eq_zero hp2 hp4 hU hF hz₀ hFz₀
      · exact frequently_le_setAverage_Psi_comp_of_ne_zero hp2 hp4 hU hF hz₀ hFz₀

/-! ### Lemmas 1.5 and 1.6 (`lemma_lemsub`, `lemma_lemsub2`) and `G_kernel` sub-mean value -/

/-- Lemma 1.5 (`lemma_lemsub`): `Phi p` is subharmonic on `ℂ` for `2 ≤ p ≤ 4`. -/
theorem lemma_lemsub_subharmonic {p : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) :
    TauCeti.SubharmonicOn (Phi p) Set.univ := by
  have heq : Phi p = fun z ↦ Psi p (id z) := by
    ext z; exact (Psi_eq_Phi_of_le_four hp4 z).symm
  rw [heq]
  exact subharmonicOn_Psi_comp hp2 isOpen_univ differentiableOn_id

/-- Plurisubharmonicity of `(z, w) ↦ Psi p (z * w)` on `ℂ × ℂ` for all `p ≥ 2`. -/
private theorem isPlurisubharmonicOn_Psi_mul {p : ℝ} (hp : 2 ≤ p) :
    Complex.IsPlurisubharmonicOn (fun zw : ℂ × ℂ ↦ (Psi p (zw.1 * zw.2) : EReal)) Set.univ := by
  have hcont : ContinuousOn (fun zw : ℂ × ℂ ↦ Psi p (zw.1 * zw.2)) Set.univ :=
    ((continuous_Psi hp).comp (continuous_fst.mul continuous_snd)).continuousOn
  rw [Complex.isPlurisubharmonicOn_coe_iff hcont]
  intro zw _ v _
  let F : ℂ → ℂ := fun ζ ↦ (zw.1 + ζ * v.1) * (zw.2 + ζ * v.2)
  have hF : DifferentiableOn ℂ F Set.univ := by
    refine ((differentiableOn_const zw.1).add (differentiableOn_id.mul_const v.1)).mul ?_
    exact (differentiableOn_const zw.2).add (differentiableOn_id.mul_const v.2)
  have hsub := subharmonicOn_Psi_comp hp isOpen_univ hF
  have hle := subharmonicOn_le_circleAverage (c := 0) (hsub.mono (subset_univ _))
    (hsub.continuousOn.mono (subset_univ _)) zero_lt_one
  simpa [F, Prod.smul_def, smul_eq_mul] using hle

/-- Lemma 1.5 (`lemma_lemsub`): `(z, w) ↦ Phi p (z * w)` is plurisubharmonic on `ℂ × ℂ` for
`2 ≤ p ≤ 4`. -/
theorem lemma_lemsub_plurisubharmonic {p : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) :
    Complex.IsPlurisubharmonicOn (fun zw : ℂ × ℂ ↦ (Phi p (zw.1 * zw.2) : EReal)) Set.univ := by
  have heq : (fun zw : ℂ × ℂ ↦ (Phi p (zw.1 * zw.2) : EReal)) =
      (fun zw : ℂ × ℂ ↦ (Psi p (zw.1 * zw.2) : EReal)) := by
    ext zw; rw [Psi_eq_Phi_of_le_four hp4]
  rw [heq]
  exact isPlurisubharmonicOn_Psi_mul hp2

/-- Lemma 1.6 (`lemma_lemsub2`): `Psi p` is subharmonic on `ℂ` for `4 ≤ p`. -/
theorem lemma_lemsub2_subharmonic {p : ℝ} (hp4 : 4 ≤ p) :
    TauCeti.SubharmonicOn (Psi p) Set.univ :=
  subharmonicOn_Psi_comp (by linarith) isOpen_univ differentiableOn_id

/-- Lemma 1.6 (`lemma_lemsub2`): `(z, w) ↦ Psi p (z * w)` is plurisubharmonic on `ℂ × ℂ` for
`4 ≤ p`. -/
theorem lemma_lemsub2_plurisubharmonic {p : ℝ} (hp4 : 4 ≤ p) :
    Complex.IsPlurisubharmonicOn (fun zw : ℂ × ℂ ↦ (Psi p (zw.1 * zw.2) : EReal)) Set.univ :=
  isPlurisubharmonicOn_Psi_mul (by linarith)

/-- Composition of `G_kernel p` with two holomorphic functions `g, h` on an open set `U` is
subharmonic on `U` for all `p ≥ 2`. -/
theorem subharmonicOn_G_kernel_comp {p : ℝ} (hp : 2 ≤ p) {U : Set ℂ} (hU : IsOpen U)
    {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hh : DifferentiableOn ℂ h U) :
    TauCeti.SubharmonicOn (fun z ↦ G_kernel p (g z) (h z)) U := by
  have heq : (fun z ↦ G_kernel p (g z) (h z)) = fun z ↦ Psi p (g z * h z) :=
    funext fun z ↦ G_kernel_def p (g z) (h z)
  rw [heq]
  exact subharmonicOn_Psi_comp hp hU (hg.mul hh)

/-- Circle sub-mean value inequality for `G_kernel p (g z) (h z)` on concentric circles inside
the unit disk `Metric.ball 0 1`. -/
theorem G_kernel_zero_le_circleAverage {p : ℝ} (hp : 2 ≤ p) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    G_kernel p (g 0) (h 0) ≤ Real.circleAverage (fun z ↦ G_kernel p (g z) (h z)) 0 r := by
  have hsub := subharmonicOn_G_kernel_comp hp Metric.isOpen_ball hg hh
  exact subharmonicOn_le_circleAverage
    (hsub.mono (Metric.ball_subset_ball hr1.le))
    (hsub.continuousOn.mono (Metric.closedBall_subset_ball hr1))
    hr0

end

end Papers.arxiv_2511_01084
