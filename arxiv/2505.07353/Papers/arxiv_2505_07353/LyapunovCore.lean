module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import Papers.arxiv_2505_07353.Defs
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Scalar Lyapunov Dissipation, Error-System `V₃` Analysis, and Transport Characteristics

Develops the scalar Lyapunov integrating-factor and Barbalat-type decay tools (Krstić–Kokotović–
Kanellakopoulos Lemma B.6, `L¹ ∩ L∞` and `→ 0` conclusions, and window-supremum `L¹` bounds),
projection operator inequalities, weighted `L²`-energy differentiation and error-system `V₃`
Lyapunov dissipation (`\eqref{eq:V_1_1}`–`\eqref{eq:dotV_1(0)}`), and characteristic-line
pointwise `L∞` transport bounds (`\eqref{eq:alpha_solution}`–`\eqref{eq:alpha_solution_2}`) for
`arXiv:2505.07353v1` (`IFAC_TrafficFlow.tex`, Section 4).
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology

/-! ## Spatial Norm & Improper Integral Helpers -/

section Helpers

theorem spatialLinfNorm_nonneg (f : ℝ → ℝ) : 0 ≤ spatialLinfNorm f := by
  rw [spatialLinfNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg (f x))

theorem spatialLinfNorm_le_of_forall {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ B) : spatialLinfNorm f ≤ B := by
  rw [spatialLinfNorm_def]
  refine csSup_le ⟨|f 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hf x hx

theorem abs_le_spatialLinfNorm {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |f x| ≤ spatialLinfNorm f := by
  rw [spatialLinfNorm_def]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨x, hx, rfl⟩

theorem continuousOn_spatialLinfNorm {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) spaceTimeStrip) :
    ContinuousOn (fun t ↦ spatialLinfNorm (fun x ↦ f x t)) (Ici (0 : ℝ)) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous (hf.mono (prod_mono Subset.rfl Icc_subset_Ici_self)))
    (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have ht_mem : t ∈ Icc (0 : ℝ) (t₀ + 1) :=
    ⟨ht, by linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_right δ 1))).2]⟩
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hpair : ∀ x ∈ Icc (0 : ℝ) 1, |f x t - f x t₀| ≤ ε / 2 := fun x hx ↦
    (hδ (x, t) ⟨hx, ht_mem⟩ (x, t₀) ⟨hx, ht₀_mem⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact lt_of_lt_of_le hdist (min_le_left δ 1))).le
  have h1 : spatialLinfNorm (fun x ↦ f x t) ≤ spatialLinfNorm (fun x ↦ f x t₀) + ε / 2 :=
    spatialLinfNorm_le_of_forall fun x hx ↦ by
      have hx₀ := abs_le_spatialLinfNorm (intervalIntegral.continuousOn_slice_left hf ht₀) hx
      linarith [abs_sub_abs_le_abs_sub (f x t) (f x t₀), hpair x hx]
  have h2 : spatialLinfNorm (fun x ↦ f x t₀) ≤ spatialLinfNorm (fun x ↦ f x t) + ε / 2 :=
    spatialLinfNorm_le_of_forall fun x hx ↦ by
      have hxt := abs_le_spatialLinfNorm (intervalIntegral.continuousOn_slice_left hf ht) hx
      have htr : |f x t₀| - |f x t| ≤ |f x t - f x t₀| := by
        simpa only [abs_sub_comm (f x t)] using abs_sub_abs_le_abs_sub (f x t₀) (f x t)
      linarith [hpair x hx]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem spatialL2Sq_nonneg (f : ℝ → ℝ) : 0 ≤ spatialL2Sq f := by
  rw [spatialL2Sq_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

theorem spatialL2Sq_le_varpiNormSq_left (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    spatialL2Sq (fun x ↦ u x t) ≤ varpiNormSq u v t := by
  rw [varpiNormSq_def]; exact le_add_of_nonneg_right (spatialL2Sq_nonneg _)

theorem spatialL2Sq_le_varpiNormSq_right (u v : ℝ → ℝ → ℝ) (t : ℝ) :
    spatialL2Sq (fun x ↦ v x t) ≤ varpiNormSq u v t := by
  rw [varpiNormSq_def]; exact le_add_of_nonneg_left (spatialL2Sq_nonneg _)

lemma intervalIntegral_cauchy_schwarz {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, |f x| * |g x|) ^ 2 ≤
      (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  let A : ℝ := ∫ x in a..b, (f x) ^ 2
  let B : ℝ := ∫ x in a..b, (g x) ^ 2
  let C : ℝ := ∫ x in a..b, |f x| * |g x|
  have hf_int : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg_int : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg_int : IntervalIntegrable (fun x ↦ |f x| * |g x|) volume a b :=
    (hf.abs.mul hg.abs).intervalIntegrable_of_Icc hab
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * C + B := fun s ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (s * |f x| - |g x|) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have h1 : (fun x ↦ (s * |f x| - |g x|) ^ 2) =
        fun x ↦ s ^ 2 * (f x) ^ 2 - 2 * s * (|f x| * |g x|) + (g x) ^ 2 := by
      ext x; rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
    rw [h1, intervalIntegral.integral_add ((hf_int.const_mul _).sub (hfg_int.const_mul _)) hg_int,
      intervalIntegral.integral_sub (hf_int.const_mul _) (hfg_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  change C ^ 2 ≤ A * B
  by_cases hA0 : A = 0
  · have hq := fun s ↦ (hquad s)
    simp only [hA0, mul_zero, zero_sub] at hq
    have hC0 : C = 0 := by
      by_contra hne
      have hbad := hq ((B + 1) / (2 * C))
      have h2C : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : -(2 * ((B + 1) / (2 * C)) * C) + B = -1 := by field_simp [h2C]; ring
      linarith
    rw [hA0, hC0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hval := hquad (C / A)
    have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hval
    rcases hval with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact sub_nonneg.mp hnum
    · linarith

private lemma intervalIntegral_le_integral_Ici {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntegrableOn f (Ici a) volume) (hf_nn : ∀ x ∈ Ici a, 0 ≤ f x) :
    ∫ x in a..b, f x ≤ ∫ x in Ici a, f x := by
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_mono_set hf_int ?_ (Eventually.of_forall fun _ hx ↦ hx.1.le)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx using hf_nn x hx

private lemma tendsto_intervalIntegral_Ici_atTop_local {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Ici a) volume) :
    Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 (∫ s in Ici a, f s)) := by
  have h_eq : ∫ s in Ici a, f s = ∫ s in Ioi a, f s := MeasureTheory.integral_Ici_eq_integral_Ioi
  rw [h_eq]
  exact intervalIntegral_tendsto_integral_Ioi a ((integrableOn_Ici_iff_integrableOn_Ioi).mp hf)
    tendsto_id

private lemma integrableOn_Ici_of_intervalIntegral_le {f : ℝ → ℝ} {a M : ℝ}
    (hcont : ContinuousOn f (Ici a)) (hnn : ∀ t ∈ Ici a, 0 ≤ f t)
    (hbound : ∀ T ≥ a, ∫ t in a..T, f t ≤ M) :
    IntegrableOn f (Ici a) volume ∧ ∫ t in Ici a, f t ≤ M := by
  have hint_T : ∀ T : ℝ, IntegrableOn f (Ioc a (max a T)) volume := fun T ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left a T)).mp
      ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_max_left a T))
  have hnorm_bound : ∀ᶠ T in atTop, ∫ t in a..(max a T), ‖f t‖ ≤ M := by
    filter_upwards [eventually_ge_atTop a] with T hT
    rw [max_eq_right hT, intervalIntegral.integral_of_le hT]
    have hcongr : ∫ t in Ioc a T, ‖f t‖ = ∫ t in Ioc a T, f t :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ Real.norm_of_nonneg (hnn t ht.1.le)
    rw [hcongr, ← intervalIntegral.integral_of_le hT]
    exact hbound T hT
  have hint_Ici : IntegrableOn f (Ici a) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_Ioi_of_intervalIntegral_norm_bounded M a hint_T
        (tendsto_atTop_mono (fun T ↦ le_max_right a T) tendsto_id) hnorm_bound)
  exact ⟨hint_Ici, le_of_tendsto (tendsto_intervalIntegral_Ici_atTop_local hint_Ici)
    (eventually_ge_atTop a |>.mono hbound)⟩

private lemma continuousOn_of_hasDerivWithinAt_Ici {V V' : ℝ → ℝ} {a : ℝ}
    (hV : ∀ t ∈ Ici a, HasDerivWithinAt V (V' t) (Ici a) t) : ContinuousOn V (Ici a) :=
  fun t ht ↦ (hV t ht).continuousWithinAt

private lemma intervalIntegral_sub_of_hasDerivWithinAt_Ici {V V' : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ))) :
    ∫ t in a..b, V' t = V b - V a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((continuousOn_of_hasDerivWithinAt_Ici hV_deriv).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha)))
    (fun t ht ↦ (hV_deriv t (ha.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt ht.1)))
    ((hV'_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).intervalIntegrable_of_Icc
      hab)

end Helpers

/-! ## Section 1: Krstić–Kokotović–Kanellakopoulos Lemma B.6 & Scalar Dissipation Lemmas -/

section ScalarDissipation

theorem lyapunov_integrating_factor_bound {V V' l6 l7 : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hV_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hl6_cont : ContinuousOn l6 (Ici (0 : ℝ))) (hl7_cont : ContinuousOn l7 (Ici (0 : ℝ)))
    (hl6_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l6 t) (hl7_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l7 t)
    (hl6_int : IntegrableOn l6 (Ici (0 : ℝ)) volume)
    (hl7_int : IntegrableOn l7 (Ici (0 : ℝ)) volume)
    (hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(d * V t) + l6 t * V t + l7 t) :
    ∀ t ∈ Ici (0 : ℝ),
      V t ≤ (Real.exp (-(d * t)) * V 0 + ∫ s in Ici (0 : ℝ), l7 s) *
        Real.exp (∫ s in Ici (0 : ℝ), l6 s) := by
  intro t ht
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) := continuousOn_of_hasDerivWithinAt_Ici hV_deriv
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · have hI7 : 0 ≤ ∫ s in Ici (0 : ℝ), l7 s := setIntegral_nonneg measurableSet_Ici hl7_nn
    have hI6 : 0 ≤ ∫ s in Ici (0 : ℝ), l6 s := setIntegral_nonneg measurableSet_Ici hl6_nn
    have hexp1 : 1 ≤ Real.exp (∫ s in Ici (0 : ℝ), l6 s) := Real.one_le_exp hI6
    have hV0 := hV_nn 0 self_mem_Ici
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]
    nlinarith
  · let phi : ℝ → ℝ := fun s ↦ d * s - ∫ u in (0 : ℝ)..s, l6 u
    let w : ℝ → ℝ := fun s ↦ Real.exp (phi s) * l7 s
    let G : ℝ → ℝ := fun s ↦ V s * Real.exp (phi s) - ∫ u in (0 : ℝ)..s, w u
    have hl6_Icc : IntervalIntegrable l6 volume 0 t :=
      (hl6_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le
    have hphi_cont : ContinuousOn phi (Icc 0 t) :=
      (continuousOn_const.mul continuousOn_id).sub (by
        simpa only [uIcc_of_le ht_pos.le] using
          intervalIntegral.continuousOn_primitive_interval' hl6_Icc left_mem_uIcc)
    have hw_cont : ContinuousOn w (Icc 0 t) :=
      (Real.continuous_exp.comp_continuousOn hphi_cont).mul (hl7_cont.mono Icc_subset_Ici_self)
    have hw_Icc : IntervalIntegrable w volume 0 t := hw_cont.intervalIntegrable_of_Icc ht_pos.le
    have hG_cont : ContinuousOn G (Icc 0 t) :=
      ((hV_cont.mono Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp_continuousOn hphi_cont)).sub (by
        simpa only [uIcc_of_le ht_pos.le] using
          intervalIntegral.continuousOn_primitive_interval' hw_Icc left_mem_uIcc)
    have hG_anti : AntitoneOn G (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hG_cont (f' := fun s ↦
        (V' s + (d - l6 s) * V s - l7 s) * Real.exp (phi s)) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hI6_d : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, l6 u) (l6 s) s :=
          intervalIntegral.integral_hasDerivAt_right
            ((hl6_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1.le)
            (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
              (fun τ hτ ↦ (hl6_cont τ hτ.le).continuousAt (Ici_mem_nhds hτ)) s hs.1)
            ((hl6_cont s hs.1.le).continuousAt (Ici_mem_nhds hs.1))
        have hphi_d : HasDerivAt phi (d - l6 s) s :=
          (((hasDerivAt_id s).const_mul d).fun_sub hI6_d).congr_deriv (by ring)
        have hexp_d : HasDerivAt (fun τ ↦ Real.exp (phi τ)) ((d - l6 s) * Real.exp (phi s)) s :=
          (HasDerivAt.exp hphi_d).congr_deriv (mul_comm _ _)
        have hV_d : HasDerivAt V (V' s) s := (hV_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        have hw_at : ContinuousAt w s :=
          (Real.continuous_exp.continuousAt.comp hphi_d.continuousAt).mul
            ((hl7_cont s hs.1.le).continuousAt (Ici_mem_nhds hs.1))
        have hw_meas : StronglyMeasurableAtFilter w (𝓝 s) volume :=
          ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo (fun τ hτ ↦
            (Real.continuous_exp.continuousAt.comp
              ((hphi_cont τ (Ioo_subset_Icc_self hτ)).continuousAt
                (Icc_mem_nhds hτ.1 hτ.2))).mul
              ((hl7_cont τ hτ.1.le).continuousAt (Ici_mem_nhds hτ.1))) s hs
        have hw_d : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, w u) (w s) s :=
          intervalIntegral.integral_hasDerivAt_right
            ((hw_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
            hw_meas hw_at
        refine (((hV_d.mul hexp_d).fun_sub hw_d).hasDerivWithinAt).congr_deriv ?_
        dsimp only [w]; ring
      · intro s hs
        rw [interior_Icc] at hs
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq s hs.1.le]) (Real.exp_pos _).le
    have hGt0 : G t ≤ G 0 :=
      hG_anti (a := 0) (b := t) ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    have hG0 : G 0 = V 0 := by simp [G, phi]
    have hVt_bound : V t * Real.exp (phi t) ≤ V 0 + ∫ u in (0 : ℝ)..t, w u := by
      have hle : G t ≤ V 0 := hGt0.trans_eq hG0
      dsimp only [G] at hle; linarith
    have hw_le : ∫ u in (0 : ℝ)..t, w u ≤ Real.exp (d * t) * ∫ u in (0 : ℝ)..t, l7 u := by
      have hrhs : IntervalIntegrable (fun u ↦ Real.exp (d * t) * l7 u) volume 0 t :=
        ((hl7_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_pos.le).const_mul _
      calc ∫ u in (0 : ℝ)..t, w u
          ≤ ∫ u in (0 : ℝ)..t, Real.exp (d * t) * l7 u := by
            refine intervalIntegral.integral_mono_on ht_pos.le hw_Icc hrhs fun u hu ↦ ?_
            have hI6u : 0 ≤ ∫ τ in (0 : ℝ)..u, l6 τ :=
              intervalIntegral.integral_nonneg hu.1 fun τ hτ ↦ hl6_nn τ hτ.1
            have hphi_le : phi u ≤ d * t := by dsimp [phi]; nlinarith [hu.2, hd]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hphi_le) (hl7_nn u hu.1)
        _ = Real.exp (d * t) * ∫ u in (0 : ℝ)..t, l7 u := intervalIntegral.integral_const_mul _ _
    have hmult : V t ≤ Real.exp (-phi t) * (V 0 + Real.exp (d * t) * ∫ u in (0 : ℝ)..t, l7 u) := by
      calc V t = (V t * Real.exp (phi t)) * Real.exp (-phi t) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (V 0 + ∫ u in (0 : ℝ)..t, w u) * Real.exp (-phi t) :=
            mul_le_mul_of_nonneg_right hVt_bound (Real.exp_pos _).le
        _ ≤ (V 0 + Real.exp (d * t) * ∫ u in (0 : ℝ)..t, l7 u) * Real.exp (-phi t) :=
            mul_le_mul_of_nonneg_right (add_le_add le_rfl hw_le) (Real.exp_pos _).le
        _ = Real.exp (-phi t) * (V 0 + Real.exp (d * t) * ∫ u in (0 : ℝ)..t, l7 u) := mul_comm _ _
    have hexp_neg_phi : Real.exp (-phi t) =
        Real.exp (-(d * t)) * Real.exp (∫ u in (0 : ℝ)..t, l6 u) := by
      dsimp [phi]; rw [← Real.exp_add]; congr 1; ring
    have hI6_le : ∫ u in (0 : ℝ)..t, l6 u ≤ ∫ s in Ici (0 : ℝ), l6 s :=
      intervalIntegral_le_integral_Ici ht_pos.le hl6_int hl6_nn
    have hI7_le : ∫ u in (0 : ℝ)..t, l7 u ≤ ∫ s in Ici (0 : ℝ), l7 s :=
      intervalIntegral_le_integral_Ici ht_pos.le hl7_int hl7_nn
    rw [hexp_neg_phi] at hmult
    have hexp_dt_prod : Real.exp (-(d * t)) * Real.exp (d * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsimp : Real.exp (-(d * t)) * Real.exp (∫ u in (0 : ℝ)..t, l6 u) *
        (V 0 + Real.exp (d * t) * ∫ u in (0 : ℝ)..t, l7 u) =
        (Real.exp (-(d * t)) * V 0 + ∫ u in (0 : ℝ)..t, l7 u) *
          Real.exp (∫ u in (0 : ℝ)..t, l6 u) := by
      calc _ = (Real.exp (-(d * t)) * V 0 +
            (Real.exp (-(d * t)) * Real.exp (d * t)) * ∫ u in (0 : ℝ)..t, l7 u) *
            Real.exp (∫ u in (0 : ℝ)..t, l6 u) := by ring
        _ = _ := by rw [hexp_dt_prod, one_mul]
    rw [hsimp] at hmult
    exact hmult.trans (mul_le_mul (add_le_add le_rfl hI7_le) (Real.exp_le_exp.mpr hI6_le)
      (Real.exp_pos _).le (add_nonneg (mul_nonneg (Real.exp_pos _).le (hV_nn 0 self_mem_Ici))
        (setIntegral_nonneg measurableSet_Ici hl7_nn)))

theorem lyapunov_bound_const {V V' l6 l7 : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hV_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hl6_cont : ContinuousOn l6 (Ici (0 : ℝ))) (hl7_cont : ContinuousOn l7 (Ici (0 : ℝ)))
    (hl6_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l6 t) (hl7_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l7 t)
    (hl6_int : IntegrableOn l6 (Ici (0 : ℝ)) volume)
    (hl7_int : IntegrableOn l7 (Ici (0 : ℝ)) volume)
    (hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(d * V t) + l6 t * V t + l7 t) :
    ∀ t ∈ Ici (0 : ℝ),
      V t ≤ (V 0 + ∫ s in Ici (0 : ℝ), l7 s) * Real.exp (∫ s in Ici (0 : ℝ), l6 s) := by
  intro t ht
  have h := lyapunov_integrating_factor_bound hd hV_nn hV_deriv hl6_cont hl7_cont hl6_nn hl7_nn
    hl6_int hl7_int hineq t ht
  have h1 : Real.exp (-(d * t)) * V 0 ≤ V 0 :=
    mul_le_of_le_one_left (hV_nn 0 self_mem_Ici)
      (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp ht]))
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add h1 le_rfl) (Real.exp_pos _).le)

theorem lyapunov_isLinfInTime {V V' l6 l7 : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hV_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hl6_cont : ContinuousOn l6 (Ici (0 : ℝ))) (hl7_cont : ContinuousOn l7 (Ici (0 : ℝ)))
    (hl6_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l6 t) (hl7_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l7 t)
    (hl6_int : IntegrableOn l6 (Ici (0 : ℝ)) volume)
    (hl7_int : IntegrableOn l7 (Ici (0 : ℝ)) volume)
    (hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(d * V t) + l6 t * V t + l7 t) :
    IsLinfInTime V := by
  rw [isLinfInTime_iff]
  refine ⟨(V 0 + ∫ s in Ici (0 : ℝ), l7 s) * Real.exp (∫ s in Ici (0 : ℝ), l6 s), fun t ht ↦ ?_⟩
  rw [abs_of_nonneg (hV_nn t ht)]
  exact lyapunov_bound_const hd hV_nn hV_deriv hl6_cont hl7_cont hl6_nn hl7_nn hl6_int hl7_int
    hineq t ht

theorem lyapunov_L1_integral_le {V V' l6 l7 : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hV_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ)))
    (hl6_cont : ContinuousOn l6 (Ici (0 : ℝ))) (hl7_cont : ContinuousOn l7 (Ici (0 : ℝ)))
    (hl6_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l6 t) (hl7_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l7 t)
    (hl6_int : IntegrableOn l6 (Ici (0 : ℝ)) volume)
    (hl7_int : IntegrableOn l7 (Ici (0 : ℝ)) volume)
    (hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(d * V t) + l6 t * V t + l7 t) :
    IntegrableOn V (Ici (0 : ℝ)) volume ∧
      ∫ t in Ici (0 : ℝ), V t ≤
        (V 0 + ((V 0 + ∫ s in Ici (0 : ℝ), l7 s) * Real.exp (∫ s in Ici (0 : ℝ), l6 s)) *
          (∫ s in Ici (0 : ℝ), l6 s) + ∫ s in Ici (0 : ℝ), l7 s) / d := by
  let M : ℝ := (V 0 + ∫ s in Ici (0 : ℝ), l7 s) * Real.exp (∫ s in Ici (0 : ℝ), l6 s)
  have hM_bound : ∀ t ∈ Ici (0 : ℝ), V t ≤ M :=
    lyapunov_bound_const hd hV_nn hV_deriv hl6_cont hl7_cont hl6_nn hl7_nn hl6_int hl7_int hineq
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) := continuousOn_of_hasDerivWithinAt_Ici hV_deriv
  refine integrableOn_Ici_of_intervalIntegral_le hV_cont hV_nn fun T hT ↦ ?_
  have hint_V : IntervalIntegrable V volume 0 T :=
    (hV_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hint_V' : IntervalIntegrable V' volume 0 T :=
    (hV'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hint_l6 : IntervalIntegrable l6 volume 0 T :=
    (hl6_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hint_l7 : IntervalIntegrable l7 volume 0 T :=
    (hl7_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hmono : ∫ t in (0 : ℝ)..T, d * V t ≤ ∫ t in (0 : ℝ)..T, (-V' t + M * l6 t + l7 t) :=
    intervalIntegral.integral_mono_on hT (hint_V.const_mul d)
      ((hint_V'.neg.add (hint_l6.const_mul M)).add hint_l7) fun t ht ↦ by
        have hl6V : l6 t * V t ≤ M * l6 t := by nlinarith [hl6_nn t ht.1, hM_bound t ht.1]
        linarith [hineq t ht.1]
  have h_lhs_eq : (∫ t in (0 : ℝ)..T, d * V t) = d * ∫ t in (0 : ℝ)..T, V t :=
    intervalIntegral.integral_const_mul d V
  have h_rhs_eq : (∫ t in (0 : ℝ)..T, (-V' t + M * l6 t + l7 t)) =
      (-(∫ t in (0 : ℝ)..T, V' t) + (M * ∫ t in (0 : ℝ)..T, l6 t)) +
        ∫ t in (0 : ℝ)..T, l7 t := by
    have h1 : IntervalIntegrable (fun t ↦ -V' t) volume 0 T := hint_V'.neg
    have h2 : IntervalIntegrable (fun t ↦ M * l6 t) volume 0 T := hint_l6.const_mul M
    rw [intervalIntegral.integral_add (h1.add h2) hint_l7,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hV'_eq : ∫ t in (0 : ℝ)..T, V' t = V T - V 0 :=
    intervalIntegral_sub_of_hasDerivWithinAt_Ici le_rfl hT hV_deriv hV'_cont
  have hI6_le : ∫ t in (0 : ℝ)..T, l6 t ≤ ∫ s in Ici (0 : ℝ), l6 s :=
    intervalIntegral_le_integral_Ici hT hl6_int hl6_nn
  have hI7_le : ∫ t in (0 : ℝ)..T, l7 t ≤ ∫ s in Ici (0 : ℝ), l7 s :=
    intervalIntegral_le_integral_Ici hT hl7_int hl7_nn
  have hM_nn : 0 ≤ M := (hV_nn 0 self_mem_Ici).trans (hM_bound 0 self_mem_Ici)
  have hVT : 0 ≤ V T := hV_nn T hT
  have hM_mul : M * ∫ t in (0 : ℝ)..T, l6 t ≤ M * ∫ s in Ici (0 : ℝ), l6 s :=
    mul_le_mul_of_nonneg_left hI6_le hM_nn
  have hbound_num : d * ∫ t in (0 : ℝ)..T, V t ≤
      V 0 + M * (∫ s in Ici (0 : ℝ), l6 s) + ∫ s in Ici (0 : ℝ), l7 s := by
    have hV_step : -(V T - V 0) ≤ V 0 := by linarith [hVT]
    have hsum := add_le_add (add_le_add hV_step hM_mul) hI7_le
    calc d * ∫ t in (0 : ℝ)..T, V t
        = ∫ t in (0 : ℝ)..T, d * V t := h_lhs_eq.symm
      _ ≤ ∫ t in (0 : ℝ)..T, (-V' t + M * l6 t + l7 t) := hmono
      _ = (-(V T - V 0) + (M * ∫ t in (0 : ℝ)..T, l6 t)) + ∫ t in (0 : ℝ)..T, l7 t := by
          rw [h_rhs_eq, hV'_eq]
      _ ≤ V 0 + M * (∫ s in Ici (0 : ℝ), l6 s) + ∫ s in Ici (0 : ℝ), l7 s := hsum
  exact (le_div_iff₀' hd).mpr hbound_num

theorem lyapunov_isL1InTime {V V' l6 l7 : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hV_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ)))
    (hl6_cont : ContinuousOn l6 (Ici (0 : ℝ))) (hl7_cont : ContinuousOn l7 (Ici (0 : ℝ)))
    (hl6_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l6 t) (hl7_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l7 t)
    (hl6_int : IntegrableOn l6 (Ici (0 : ℝ)) volume)
    (hl7_int : IntegrableOn l7 (Ici (0 : ℝ)) volume)
    (hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(d * V t) + l6 t * V t + l7 t) :
    IsL1InTime V := by
  rw [isL1InTime_iff]
  exact (lyapunov_L1_integral_le hd hV_nn hV_deriv hV'_cont hl6_cont hl7_cont hl6_nn hl7_nn
    hl6_int hl7_int hineq).1

theorem tendsto_zero_of_nonneg_integrable_deriv_le {V V' h : ℝ → ℝ}
    (hV_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ)))
    (hV_int : IntegrableOn V (Ici (0 : ℝ)) volume)
    (hh_cont : ContinuousOn h (Ici (0 : ℝ))) (hh_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ h t)
    (hh_int : IntegrableOn h (Ici (0 : ℝ)) volume)
    (hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ h t) :
    Tendsto V atTop (𝓝 0) := by
  let W : ℝ → ℝ := fun t ↦ V t - ∫ s in (0 : ℝ)..t, h s
  have hW_anti : AntitoneOn W (Ici (0 : ℝ)) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    have hV_diff : V t₂ - V t₁ = ∫ s in t₁..t₂, V' s :=
      (intervalIntegral_sub_of_hasDerivWithinAt_Ici ht₁ h12 hV_deriv hV'_cont).symm
    have hIcc12 : Icc t₁ t₂ ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁)
    have hle : ∫ s in t₁..t₂, V' s ≤ ∫ s in t₁..t₂, h s :=
      intervalIntegral.integral_mono_on h12
        ((hV'_cont.mono hIcc12).intervalIntegrable_of_Icc h12)
        ((hh_cont.mono hIcc12).intervalIntegrable_of_Icc h12) fun s hs ↦ hineq s (ht₁.trans hs.1)
    have hadd : (∫ s in (0 : ℝ)..t₁, h s) + ∫ s in t₁..t₂, h s = ∫ s in (0 : ℝ)..t₂, h s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hh_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁)
        ((hh_cont.mono hIcc12).intervalIntegrable_of_Icc h12)
    dsimp [W]; linarith [hV_diff, hle, hadd]
  have hWn_lim : Tendsto (fun n : ℕ ↦ W (n : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ W (n : ℝ)) '' Ici 0))) :=
    Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
      (fun m _ n _ hmn ↦ hW_anti (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_le.mpr hmn))
      ⟨-(∫ s in Ici (0 : ℝ), h s), by
        rintro _ ⟨n, _, rfl⟩
        have hI := intervalIntegral_le_integral_Ici (Nat.cast_nonneg n) hh_int hh_nn
        dsimp [W]; linarith [hV_nn n (Nat.cast_nonneg n), hI]⟩
  have hW_lim : Tendsto W atTop (𝓝 (sInf ((fun n : ℕ ↦ W (n : ℝ)) '' Ici 0))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hWn_lim ε hε
    refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
    have hnt : 0 ≤ t := (Nat.cast_nonneg N).trans ht
    have hN_le_fl : N ≤ ⌊t⌋₊ := Nat.le_floor ht
    have hw1 : W (⌊t⌋₊ + 1 : ℕ) ≤ W t :=
      hW_anti hnt (Nat.cast_nonneg _) (by push_cast; linarith [Nat.lt_floor_add_one t])
    have hw2 : W t ≤ W (⌊t⌋₊ : ℕ) := hW_anti (Nat.cast_nonneg _) hnt (Nat.floor_le hnt)
    have hd1 := Real.dist_eq _ _ ▸ hN ⌊t⌋₊ hN_le_fl
    have hd2 := Real.dist_eq _ _ ▸ hN (⌊t⌋₊ + 1) (Nat.le_succ_of_le hN_le_fl)
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hd2).1, hw1], by linarith [(abs_lt.mp hd1).2, hw2]⟩
  let L' : ℝ := sInf ((fun n : ℕ ↦ W (n : ℝ)) '' Ici 0) + ∫ s in Ici (0 : ℝ), h s
  have hV_lim : Tendsto V atTop (𝓝 L') :=
    (hW_lim.add (tendsto_intervalIntegral_Ici_atTop_local hh_int)).congr fun t ↦ by
      dsimp [W]; ring
  have hL'_nn : 0 ≤ L' := ge_of_tendsto hV_lim (eventually_ge_atTop 0 |>.mono hV_nn)
  by_cases hL'0 : L' = 0
  · rwa [hL'0] at hV_lim
  · exfalso
    have hL'_pos : 0 < L' := lt_of_le_of_ne hL'_nn (Ne.symm hL'0)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (hV_lim.eventually (lt_mem_nhds (half_lt_self hL'_pos)))
    set T : ℝ := max T₀ 0
    have hT : 0 ≤ T := le_max_right _ _
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt ((∫ t in Ici (0 : ℝ), V t) / (L' / 2))
    have h_int_sub : (N : ℝ) * (L' / 2) ≤ ∫ t in T..(T + N), V t := by
      have hc : (N : ℝ) * (L' / 2) = ∫ _ in T..(T + N), (L' / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hc]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (((continuousOn_of_hasDerivWithinAt_Ici hV_deriv).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT))).intervalIntegrable_of_Icc
            (by linarith))
        fun t ht ↦ (hT₀ t ((le_max_left _ _).trans ht.1)).le
    have h_le_tot : ∫ t in T..(T + N), V t ≤ ∫ t in Ici (0 : ℝ), V t := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_set hV_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx using hV_nn x hx)
        (Eventually.of_forall fun x hx ↦ hT.trans hx.1.le)
    have hbad : (∫ t in Ici (0 : ℝ), V t) < (N : ℝ) * (L' / 2) :=
      (div_lt_iff₀ (half_pos hL'_pos)).mp hN
    linarith [h_int_sub, h_le_tot, hbad]

theorem lyapunov_tendsto_zero {V V' l6 l7 : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hV_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ)))
    (hl6_cont : ContinuousOn l6 (Ici (0 : ℝ))) (hl7_cont : ContinuousOn l7 (Ici (0 : ℝ)))
    (hl6_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l6 t) (hl7_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l7 t)
    (hl6_int : IntegrableOn l6 (Ici (0 : ℝ)) volume)
    (hl7_int : IntegrableOn l7 (Ici (0 : ℝ)) volume)
    (hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(d * V t) + l6 t * V t + l7 t) :
    Tendsto V atTop (𝓝 0) := by
  let M : ℝ := (V 0 + ∫ s in Ici (0 : ℝ), l7 s) * Real.exp (∫ s in Ici (0 : ℝ), l6 s)
  have hM_bound : ∀ t ∈ Ici (0 : ℝ), V t ≤ M :=
    lyapunov_bound_const hd hV_nn hV_deriv hl6_cont hl7_cont hl6_nn hl7_nn hl6_int hl7_int hineq
  have hV_int : IntegrableOn V (Ici (0 : ℝ)) volume :=
    (lyapunov_L1_integral_le hd hV_nn hV_deriv hV'_cont hl6_cont hl7_cont hl6_nn hl7_nn hl6_int
      hl7_int hineq).1
  let h : ℝ → ℝ := fun t ↦ M * l6 t + l7 t
  have hh_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ h t := fun t ht ↦
    add_nonneg (mul_nonneg ((hV_nn 0 self_mem_Ici).trans (hM_bound 0 self_mem_Ici))
      (hl6_nn t ht)) (hl7_nn t ht)
  refine tendsto_zero_of_nonneg_integrable_deriv_le hV_nn hV_deriv hV'_cont hV_int
    ((continuousOn_const.mul hl6_cont).add hl7_cont) hh_nn ((hl6_int.const_mul M).add hl7_int)
    fun t ht ↦ ?_
  have hl6V : l6 t * V t ≤ M * l6 t := by nlinarith [hl6_nn t ht, hM_bound t ht]
  have hdV : 0 ≤ d * V t := mul_nonneg hd.le (hV_nn t ht)
  dsimp [h]; linarith [hineq t ht, hl6V, hdV]

theorem window_integral_integrableOn {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf_cont : ContinuousOn f (Ici (0 : ℝ))) (hf_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    (hf_int : IntegrableOn f (Ici (0 : ℝ)) volume) :
    IntegrableOn (fun t ↦ ∫ τ in (t - a)..t, f τ) (Ici a) volume ∧
      ∫ t in Ici a, (∫ τ in (t - a)..t, f τ) ≤ a * ∫ τ in Ici (0 : ℝ), f τ := by
  let g : ℝ → ℝ := fun t ↦ ∫ τ in (t - a)..t, f τ
  have hg_cont : ContinuousOn g (Ici a) := fun t₀ ht₀ ↦ by
    have hrect : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) (Icc 0 (t₀ + 1) ×ˢ Icc a (t₀ + 1)) :=
      hf_cont.comp continuousOn_fst fun _ hp ↦ Icc_subset_Ici_self hp.1
    have hcont_sub := intervalIntegral.continuousOn_integral_of_continuousOn
      (F := fun τ _ ↦ f τ) (r := fun t ↦ t - a) (s := id) hrect
      (continuousOn_id.sub continuousOn_const) continuousOn_id
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht ↦ ⟨ha.le.trans ht.1, ht.2⟩)
    exact (hcont_sub t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio (t₀ + 1), Iio_mem_nhds (by linarith), fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩)
  have hg_nn : ∀ t ∈ Ici a, 0 ≤ g t := fun t ht ↦ by
    have ht_ge : a ≤ t := mem_Ici.mp ht
    exact intervalIntegral.integral_nonneg (by linarith) fun τ hτ ↦
      hf_nn τ (mem_Ici.mpr (by linarith [ht_ge, hτ.1]))
  refine integrableOn_Ici_of_intervalIntegral_le hg_cont hg_nn fun T hT ↦ ?_
  have hT0 : 0 ≤ T := ha.le.trans hT
  have hf_Ioc : IntegrableOn f (Ioc 0 T) volume := hf_int.mono_set (fun _ h ↦ h.1.le)
  let μt : Measure ℝ := volume.restrict (Ioc a T)
  let μτ : Measure ℝ := volume.restrict (Ioc 0 T)
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ f p.2) (μt.prod μτ) := by
    have : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Ioc]⟩
    exact Integrable.comp_snd hf_Ioc.integrable μt
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - a < p.2 ∧ p.2 ≤ p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  let F : ℝ → ℝ → ℝ := fun t τ ↦ if t - a < τ ∧ τ ≤ t then f τ else 0
  have hF_int : Integrable (Function.uncurry F) (μt.prod μτ) := by
    have hF_eq : Function.uncurry F = S.indicator (fun p : ℝ × ℝ ↦ f p.2) := by
      ext ⟨t, τ⟩; simp [F, S, Set.indicator]
    rw [hF_eq]; exact h_prod_int.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have h_lhs : (∫ t in a..T, g t) = ∫ t, ∫ τ, F t τ ∂μτ ∂μt := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [g]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext τ
    by_cases hτ_sub : τ ∈ Ioc (t - a) t
    · have hτ_big : τ ∈ Ioc 0 T := ⟨by linarith [ht.1, hτ_sub.1], hτ_sub.2.trans ht.2⟩
      simp [Set.indicator, hτ_sub, hτ_big, F, hτ_sub.1, hτ_sub.2]
    · by_cases hτ_big : τ ∈ Ioc 0 T
      · have h_neg : ¬(t - a < τ ∧ τ ≤ t) := fun h ↦ hτ_sub h
        simp [Set.indicator, hτ_sub, hτ_big, F, h_neg]
      · simp [Set.indicator, hτ_sub, hτ_big]
  have h_rhs : (∫ τ, ∫ t, F t τ ∂μt ∂μτ) ≤ a * ∫ τ in Ici (0 : ℝ), f τ := by
    have h_inner : ∀ τ ∈ Ioc 0 T, (∫ t, F t τ ∂μt) ≤ a * f τ := fun τ hτ ↦ by
      have hfτ : 0 ≤ f τ := hf_nn τ hτ.1.le
      have hF_slice_eq : (fun t ↦ F t τ) = (Ico τ (τ + a)).indicator (fun _ ↦ f τ) := by
        ext t
        by_cases ht_mem : t ∈ Ico τ (τ + a)
        · simp [F, ht_mem, show t - a < τ ∧ τ ≤ t from ⟨by linarith [ht_mem.2], ht_mem.1⟩]
        · simp [F, ht_mem, show ¬(t - a < τ ∧ τ ≤ t) from fun h ↦ ht_mem ⟨h.2, by linarith [h.1]⟩]
      rw [hF_slice_eq, integral_indicator measurableSet_Ico]
      have h_sub_bound : ∫ t in Ico τ (τ + a), f τ ∂μt ≤ ∫ t in Ico τ (τ + a), f τ := by
        rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.toReal_mono (by simp [Real.volume_Ico]) (Measure.restrict_apply_le _ _)) hfτ
      have h_vol : (∫ t in Ico τ (τ + a), f τ) = a * f τ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ τ + a - τ)]
        ring
      linarith [h_sub_bound, h_vol]
    calc (∫ τ, ∫ t, F t τ ∂μt ∂μτ)
        ≤ ∫ τ in Ioc 0 T, a * f τ :=
          setIntegral_mono_on (Integrable.integral_prod_right hF_int) (hf_Ioc.const_mul a)
            measurableSet_Ioc h_inner
      _ = a * ∫ τ in Ioc 0 T, f τ := integral_const_mul _ _
      _ ≤ a * ∫ τ in Ici (0 : ℝ), f τ := mul_le_mul_of_nonneg_left
          (by rw [← intervalIntegral.integral_of_le hT0]
              exact intervalIntegral_le_integral_Ici hT0 hf_int hf_nn) ha.le
  linarith [h_lhs, hswap, h_rhs]

theorem window_sup_le_of_deriv_le {V V' h : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ)))
    (hh_cont : ContinuousOn h (Ici (0 : ℝ))) (hh_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ h t)
    (hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ h t) :
    ∀ t ≥ 2 * Δ,
      sSup (V '' Icc (t - Δ) t) ≤
        (1 / Δ) * (∫ τ in (t - 2 * Δ)..(t - Δ), V τ) + ∫ τ in (t - 2 * Δ)..t, h τ := by
  intro t ht
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) := continuousOn_of_hasDerivWithinAt_Ici hV_deriv
  have ht2 : 0 ≤ t - 2 * Δ := by linarith
  have ht1 : t - 2 * Δ ≤ t - Δ := by linarith
  have hV_int : IntervalIntegrable V volume (t - 2 * Δ) (t - Δ) :=
    (hV_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht2))).intervalIntegrable_of_Icc
      ht1
  refine csSup_le ⟨V t, t, ⟨by linarith, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have hpt : ∀ τ ∈ Icc (t - 2 * Δ) (t - Δ),
      V s ≤ V τ + ∫ u in (t - 2 * Δ)..t, h u := fun τ hτ ↦ by
    have hτs : τ ≤ s := hτ.2.trans hs.1
    have hV_diff : V s - V τ = ∫ u in τ..s, V' u :=
      (intervalIntegral_sub_of_hasDerivWithinAt_Ici (ht2.trans hτ.1) hτs hV_deriv hV'_cont).symm
    have hIcc_τs : Icc τ s ⊆ Ici (0 : ℝ) :=
      Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (ht2.trans hτ.1))
    have h1 : ∫ u in τ..s, V' u ≤ ∫ u in τ..s, h u :=
      intervalIntegral.integral_mono_on hτs ((hV'_cont.mono hIcc_τs).intervalIntegrable_of_Icc hτs)
        ((hh_cont.mono hIcc_τs).intervalIntegrable_of_Icc hτs)
        fun u hu ↦ hineq u (ht2.trans (hτ.1.trans hu.1))
    have h2 : ∫ u in τ..s, h u ≤ ∫ u in (t - 2 * Δ)..t, h u := by
      rw [intervalIntegral.integral_of_le hτs, intervalIntegral.integral_of_le (by linarith)]
      have hIcc_2t : Icc (t - 2 * Δ) t ⊆ Ici (0 : ℝ) :=
        Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht2)
      refine setIntegral_mono_set
        (((hh_cont.mono hIcc_2t).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact hh_nn u (ht2.trans hu.1.le))
        (Eventually.of_forall fun u hu ↦ ⟨hτ.1.trans_lt hu.1, hu.2.trans hs.2⟩)
    linarith [hV_diff, h1, h2]
  have hint_pt := intervalIntegral.integral_mono_on ht1 intervalIntegrable_const
    (hV_int.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add hV_int intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint_pt
  have hlen : (t - Δ) - (t - 2 * Δ) = Δ := by ring
  rw [hlen] at hint_pt
  have hdiv : Δ * V s ≤ (∫ τ in (t - 2 * Δ)..(t - Δ), V τ) + Δ * ∫ u in (t - 2 * Δ)..t, h u := by
    linarith
  rw [← le_div_iff₀' hΔ, add_div, mul_div_cancel_left₀ _ hΔ.ne', div_eq_mul_one_div,
    mul_comm _ (1 / Δ)] at hdiv
  exact hdiv

private lemma continuousOn_window_sSup {V : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hV_cont : ContinuousOn V (Ici (0 : ℝ))) :
    ContinuousOn (fun t ↦ sSup (V '' Icc (t - Δ) t)) (Ici (2 * Δ)) := by
  let Wsup : ℝ → ℝ := fun t ↦ sSup (V '' Icc (t - Δ) t)
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hV_cont.mono Icc_subset_Ici_self))
    (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have htd : |t - t₀| < δ := lt_of_lt_of_le hdist (min_le_left δ 1)
  have ht_le : t ≤ t₀ + 1 := by
    linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_right δ 1))).2]
  have hV_bdd : ∀ u, u ∈ Ici (2 * Δ) → BddAbove (V '' Icc (u - Δ) u) := fun u hu ↦
    (isCompact_Icc.image_of_continuousOn
      (hV_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (by linarith [mem_Ici.mp hu]))))).bddAbove
  have hstep : ∀ a b : ℝ, a ∈ Ici (2 * Δ) → b ∈ Ici (2 * Δ) → a ≤ t₀ + 1 → b ≤ t₀ + 1 →
      |a - b| < δ → Wsup a ≤ Wsup b + ε / 2 := fun a b ha hb ha1 hb1 hab ↦ by
    refine csSup_le ⟨V a, a, ⟨by linarith, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    let y : ℝ := max (b - Δ) (min x b)
    have hy_mem : y ∈ Icc (b - Δ) b :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have hxy : dist x y < δ := by
      rw [Real.dist_eq]
      have hdiff : |x - y| ≤ |a - b| := by
        dsimp [y]
        rcases le_total x b with hxb | hbx
        · rw [min_eq_left hxb]
          rcases le_total (b - Δ) x with h1 | h1
          · rw [max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg _
          · rw [max_eq_left h1, abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
            have : b - Δ - x ≤ b - a := by linarith [hx.1]
            exact this.trans (by rw [← neg_sub a b]; exact neg_le_abs _)
        · rw [min_eq_right hbx, max_eq_right (by linarith : b - Δ ≤ b),
            abs_of_nonneg (sub_nonneg.mpr hbx)]
          have : x - b ≤ a - b := by linarith [hx.2]
          exact this.trans (le_abs_self _)
      exact lt_of_le_of_lt hdiff hab
    have hx_mem : x ∈ Icc 0 (t₀ + 1) := ⟨by linarith [hx.1, mem_Ici.mp ha], hx.2.trans ha1⟩
    have hy_rect : y ∈ Icc 0 (t₀ + 1) := ⟨by linarith [hy_mem.1, mem_Ici.mp hb], hy_mem.2.trans hb1⟩
    have hVxy : |V x - V y| ≤ ε / 2 := (hδ x hx_mem y hy_rect hxy).le
    have hVy : V y ≤ Wsup b := le_csSup (hV_bdd b hb) ⟨y, hy_mem, rfl⟩
    linarith [(abs_sub_le_iff.mp hVxy).1]
  have h1 := hstep t t₀ ht ht₀ ht_le (by linarith) htd
  have h2 := hstep t₀ t ht₀ ht (by linarith) ht_le (by rwa [abs_sub_comm])
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem window_sup_integrable_of_deriv_le {V V' h : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hV_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t)
    (hV'_cont : ContinuousOn V' (Ici (0 : ℝ)))
    (hV_int : IntegrableOn V (Ici (0 : ℝ)) volume)
    (hh_cont : ContinuousOn h (Ici (0 : ℝ))) (hh_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ h t)
    (hh_int : IntegrableOn h (Ici (0 : ℝ)) volume)
    (hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ h t) :
    IntegrableOn (fun t ↦ sSup (V '' Icc (t - Δ) t)) (Ici (2 * Δ)) volume := by
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) := continuousOn_of_hasDerivWithinAt_Ici hV_deriv
  have hW_cont := continuousOn_window_sSup hΔ hV_cont
  have h_win_V := (window_integral_integrableOn (by positivity : 0 < 2 * Δ) hV_cont hV_nn hV_int).1
  have h_win_h := (window_integral_integrableOn (by positivity : 0 < 2 * Δ) hh_cont hh_nn hh_int).1
  let maj : ℝ → ℝ := fun t ↦ (1 / Δ) * (∫ τ in (t - 2 * Δ)..t, V τ) + ∫ τ in (t - 2 * Δ)..t, h τ
  refine ((h_win_V.const_mul (1 / Δ)).add h_win_h).mono'
    (hW_cont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht2 : 2 * Δ ≤ t := mem_Ici.mp ht
  have hW_nn : 0 ≤ sSup (V '' Icc (t - Δ) t) := by
    refine le_csSup_of_le ?_ ⟨t, ⟨by linarith, le_rfl⟩, rfl⟩ (hV_nn t (mem_Ici.mpr (by linarith)))
    exact (isCompact_Icc.image_of_continuousOn
      (hV_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))))).bddAbove
  have hW_le := window_sup_le_of_deriv_le hΔ hV_deriv hV'_cont hh_cont hh_nn hineq t ht2
  have hV_sub_le : ∫ τ in (t - 2 * Δ)..(t - Δ), V τ ≤ ∫ τ in (t - 2 * Δ)..t, V τ := by
    have hV1 : IntervalIntegrable V volume (t - 2 * Δ) (t - Δ) :=
      (hV_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (by linarith)))).intervalIntegrable_of_Icc (by linarith)
    have hV2 : IntervalIntegrable V volume (t - Δ) t :=
      (hV_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (by linarith)))).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hV1 hV2]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg (by linarith) fun τ hτ ↦
        hV_nn τ (mem_Ici.mpr (by linarith [ht2, hΔ, hτ.1])))
  rw [Real.norm_of_nonneg hW_nn]
  have hmul_sub : (1 / Δ) * ∫ τ in (t - 2 * Δ)..(t - Δ), V τ ≤
      (1 / Δ) * ∫ τ in (t - 2 * Δ)..t, V τ :=
    mul_le_mul_of_nonneg_left hV_sub_le (one_div_pos.mpr hΔ).le
  dsimp [maj]; linarith [hW_le, hmul_sub]

end ScalarDissipation

/-! ## Section 2: Projection Inequalities, `IsC1OnStrip` Calculus, and `V₃` Analysis -/

section ErrorLyapunov

lemma continuousOn_strip_integral {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F spaceTimeStrip) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..1, F (x, t)) (Ici (0 : ℝ)) := by
  intro t₀ ht₀
  have hrect : ContinuousOn (Function.uncurry fun x t ↦ F (x, t))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t₀ + 1)) :=
    hF.mono (prod_mono Subset.rfl Icc_subset_Ici_self)
  have hc := intervalIntegral.continuousOn_integral_of_continuousOn hrect continuousOn_const
    continuousOn_const (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
  exact (hc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (t₀ + 1), Iio_mem_nhds (by linarith), fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩)

theorem projOp_mul_le {cBar c y cHat : ℝ} (hc : |c| ≤ cBar) :
    -((c - cHat) * projOp cBar y cHat) ≤ -((c - cHat) * y) := by
  rw [projOp_def]
  split_ifs with h
  · rcases h with ⟨hc1, hy⟩ | ⟨hc2, hy⟩
    · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((abs_le.mp hc).2.trans hc1)) hy.le]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hc2.trans (abs_le.mp hc).1)) hy.le]
  · exact le_rfl

theorem abs_projOp_le (cBar y cHat : ℝ) : |projOp cBar y cHat| ≤ |y| := by
  rw [projOp_def]; split_ifs
  · simp
  · exact le_rfl

theorem IsC1OnStrip.hasDerivWithinAt_x {f fx ft : ℝ → ℝ → ℝ} (hf : IsC1OnStrip f fx ft)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ f y t) (fx x t) (Icc (0 : ℝ) 1) x := by
  have hfd := ((isC1OnStrip_iff _ _ _).mp hf).2.2.2 x hx t ht
  have hpath : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) (1, 0) (Icc (0 : ℝ) 1) x :=
    (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ t)
  have hmap : MapsTo (fun y : ℝ ↦ (y, t)) (Icc (0 : ℝ) 1) spaceTimeStrip := fun _ hy ↦ ⟨hy, ht⟩
  have hc : HasDerivWithinAt (Function.uncurry f ∘ fun y : ℝ ↦ (y, t))
      ((fx x t • ContinuousLinearMap.fst ℝ ℝ ℝ + ft x t • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0))
      (Icc (0 : ℝ) 1) x := hfd.comp_hasDerivWithinAt x hpath hmap
  exact hc.congr_deriv (by simp)

theorem IsC1OnStrip.hasDerivWithinAt_t {f fx ft : ℝ → ℝ → ℝ} (hf : IsC1OnStrip f fx ft)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ f x s) (ft x t) (Ici (0 : ℝ)) t := by
  have hfd := ((isC1OnStrip_iff _ _ _).mp hf).2.2.2 x hx t ht
  have hpath : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) (0, 1) (Ici (0 : ℝ)) t :=
    (hasDerivWithinAt_const t _ x).prodMk (hasDerivWithinAt_id t _)
  have hmap : MapsTo (fun s : ℝ ↦ (x, s)) (Ici (0 : ℝ)) spaceTimeStrip := fun _ hs ↦ ⟨hx, hs⟩
  have hc : HasDerivWithinAt (Function.uncurry f ∘ fun s : ℝ ↦ (x, s))
      ((fx x t • ContinuousLinearMap.fst ℝ ℝ ℝ + ft x t • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1))
      (Ici (0 : ℝ)) t := hfd.comp_hasDerivWithinAt t hpath hmap
  exact hc.congr_deriv (by simp)

theorem IsC1OnStrip.sub {f fx ft g gx gt : ℝ → ℝ → ℝ}
    (hf : IsC1OnStrip f fx ft) (hg : IsC1OnStrip g gx gt) :
    IsC1OnStrip (fun x t ↦ f x t - g x t) (fun x t ↦ fx x t - gx x t)
      (fun x t ↦ ft x t - gt x t) := by
  rcases (isC1OnStrip_iff _ _ _).mp hf with ⟨hf0, hfx, hft, hfd⟩
  rcases (isC1OnStrip_iff _ _ _).mp hg with ⟨hg0, hgx, hgt, hgd⟩
  refine (isC1OnStrip_iff _ _ _).mpr ⟨hf0.sub hg0, hfx.sub hgx, hft.sub hgt, fun x hx t ht ↦ ?_⟩
  refine ((hfd x hx t ht).fun_sub (hgd x hx t ht)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun p ↦ by simp; ring

private lemma isC1OnStrip_of_xOnly {c c' : ℝ → ℝ}
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) (hc' : ContinuousOn c' (Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (c' x) (Icc (0 : ℝ) 1) x) :
    IsC1OnStrip (fun x _ ↦ c x) (fun x _ ↦ c' x) (fun _ _ ↦ 0) := by
  refine (isC1OnStrip_iff _ _ _).mpr
    ⟨hc.comp continuousOn_fst (fun _ hp ↦ hp.1), hc'.comp continuousOn_fst (fun _ hp ↦ hp.1),
      continuousOn_const, fun x hx t _ ↦ ?_⟩
  have h1 : HasFDerivWithinAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      spaceTimeStrip (x, t) := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt
  refine ((hderiv x hx).comp_hasFDerivWithinAt (x, t) h1 (fun _ hp ↦ hp.1)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun p ↦ by simp

theorem hasDerivWithinAt_weighted_L2_integral {f fx ft : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hf : IsC1OnStrip f fx ft) (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..1, w x * (f x s) ^ 2)
      (∫ x in (0 : ℝ)..1, 2 * w x * f x t * ft x t) (Ici (0 : ℝ)) t := by
  rcases (isC1OnStrip_iff _ _ _).mp hf with ⟨hf0, _, hft0, _⟩
  have hsub : spaceTimeStrip ⊇ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t + 1) :=
    prod_mono Subset.rfl Icc_subset_Ici_self
  have hw_rect : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t + 1)) :=
    hw.comp continuousOn_fst (fun _ hp ↦ hp.1)
  have hF : ContinuousOn (Function.uncurry fun x s ↦ w x * (f x s) ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t + 1)) := hw_rect.mul ((hf0.mono hsub).pow 2)
  have hFt : ContinuousOn (Function.uncurry fun x s ↦ 2 * w x * f x s * ft x s)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t + 1)) :=
    ((continuousOn_const.mul hw_rect).mul (hf0.mono hsub)).mul (hft0.mono hsub)
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) (t + 1),
      HasDerivWithinAt (fun τ ↦ w x * (f x τ) ^ 2) (2 * w x * f x s * ft x s)
        (Icc (0 : ℝ) (t + 1)) s := fun x hx s hs ↦ by
    have hsub_t : Icc (0 : ℝ) (t + 1) ⊆ Ici (0 : ℝ) := fun _ h ↦ h.1
    have h1 := (hf.hasDerivWithinAt_t hx hs.1).mono hsub_t
    have hsq : HasDerivWithinAt (fun τ ↦ (f x τ) ^ 2) (ft x s * f x s + f x s * ft x s)
        (Icc (0 : ℝ) (t + 1)) s :=
      (h1.mul h1).congr (fun τ _ ↦ sq (f x τ)) (sq (f x s))
    exact (hsq.const_mul (w x)).congr_deriv (by ring)
  have hrect_d := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hF hFt hd
    ⟨le_rfl, zero_le_one⟩ ⟨ht, by linarith⟩
    (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hasDerivWithinAt_const t _ 1)
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
  refine (hrect_d.mono_of_mem_nhdsWithin hmem).congr_deriv ?_
  simp only [mul_zero, zero_add]

theorem integral_exp_mul_deriv_sq {f fx : ℝ → ℝ} (α : ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hfx : ContinuousOn fx (Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (fx x) (Icc (0 : ℝ) 1) x) :
    ∫ x in (0 : ℝ)..1, 2 * Real.exp (α * x) * f x * fx x =
      Real.exp α * (f 1) ^ 2 - (f 0) ^ 2 -
        α * ∫ x in (0 : ℝ)..1, Real.exp (α * x) * (f x) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (α * x) * (f x) ^ 2
  let g' : ℝ → ℝ := fun x ↦
    α * Real.exp (α * x) * (f x) ^ 2 + 2 * Real.exp (α * x) * f x * fx x
  have hexp : ContinuousOn (fun x ↦ Real.exp (α * x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have h1 : IntervalIntegrable (fun x ↦ α * Real.exp (α * x) * (f x) ^ 2) volume 0 1 :=
    ((continuousOn_const.mul hexp).mul (hf.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun x ↦ 2 * Real.exp (α * x) * f x * fx x) volume 0 1 :=
    (((continuousOn_const.mul hexp).mul hf).mul hfx).intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ x in (0 : ℝ)..1, g' x = g 1 - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hexp.mul (hf.pow 2))
      ?_ (h1.add h2)
    intro x hx
    have hfd : HasDerivAt f (fx x) x :=
      (hderiv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hsq : HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f x * fx x) x := by
      have hm := hfd.mul hfd
      have heq : (fun y ↦ (f y) ^ 2) = fun y ↦ f y * f y := by ext y; ring
      rw [heq]
      exact hm.congr_deriv (by ring)
    have hed : HasDerivAt (fun y ↦ Real.exp (α * y)) (α * Real.exp (α * x)) x :=
      (HasDerivAt.exp ((hasDerivAt_id x).const_mul α)).congr_deriv (by simp; ring)
    exact (hed.mul hsq).congr_deriv (by dsimp only [g']; ring)
  have hadd : ∫ x in (0 : ℝ)..1, g' x =
      (α * ∫ x in (0 : ℝ)..1, Real.exp (α * x) * (f x) ^ 2) +
        ∫ x in (0 : ℝ)..1, 2 * Real.exp (α * x) * f x * fx x := by
    rw [show g' = _ from rfl, intervalIntegral.integral_add h1 h2]
    congr 1
    rw [show (fun x ↦ α * Real.exp (α * x) * (f x) ^ 2) =
        fun x ↦ α * (Real.exp (α * x) * (f x) ^ 2) from by ext x; ring,
      intervalIntegral.integral_const_mul]
  dsimp [g] at hftc
  simp only [mul_one, mul_zero, Real.exp_zero, one_mul] at hftc
  linarith

section ErrorEquations

variable {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
  (sol : ClosedLoopSol P c KuHat KvHat)

theorem error_pde_e {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ici (0 : ℝ)) :
    sol.ut x t - sol.uHat_t x t =
      -(P.lam * (sol.ux x t - sol.uHat_x x t)) -
        P.rho * (sol.u x t - sol.uHat x t) * varpiNormSq sol.u sol.v t := by
  rw [sol.hplant_u x hx t ht, sol.hid_u x hx t ht]; ring

theorem error_pde_eps {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ici (0 : ℝ)) :
    sol.vt x t - sol.vHat_t x t =
      P.mu * (sol.vx x t - sol.vHat_x x t) + (c x - sol.cHat x t) * sol.u x t -
        P.rho * (sol.v x t - sol.vHat x t) * varpiNormSq sol.u sol.v t := by
  rw [sol.hplant_v x hx t ht, sol.hid_v x hx t ht]; ring

theorem error_bc0 {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    sol.u 0 t - sol.uHat 0 t = P.r * (sol.v 0 t - sol.vHat 0 t) := by
  rw [sol.hplant_bc0 t ht, sol.hid_bc0 t ht]; ring

theorem error_bc1 {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    sol.v 1 t - sol.vHat 1 t = 0 := by
  rw [sol.hplant_bc1 t ht, sol.hid_bc1 t ht, sub_self]

end ErrorEquations

/-- Weight `p = (λ r² + 1) / μ > 0` in `V₃(t)` and `E(t)`. -/
def lyapV3Weight (P : SystemParams) : ℝ := (P.lam * P.r ^ 2 + 1) / P.mu

theorem lyapV3Weight_def (P : SystemParams) :
    lyapV3Weight P = (P.lam * P.r ^ 2 + 1) / P.mu := by rfl

theorem lyapV3Weight_pos (P : SystemParams) : 0 < lyapV3Weight P :=
  div_pos (add_pos_of_nonneg_of_pos (mul_nonneg P.hlam.le (sq_nonneg P.r)) one_pos) P.hmu

/-- Error `L²` energy `E(t) = ∫₀¹ e^{-γ x} e(x,t)² dx + p ∫₀¹ e^{γ x} ε(x,t)² dx`. -/
def errorEnergy (P : SystemParams) (e eps : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2) +
    lyapV3Weight P * ∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2

theorem errorEnergy_def (P : SystemParams) (e eps : ℝ → ℝ → ℝ) (t : ℝ) :
    errorEnergy P e eps t =
      (∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2) +
        lyapV3Weight P * ∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2 := by rfl

theorem errorEnergy_nonneg (P : SystemParams) (e eps : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ errorEnergy P e eps t := by
  rw [errorEnergy_def]
  exact add_nonneg
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (mul_nonneg (lyapV3Weight_pos P).le
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))

lemma errorEnergy_hasDerivWithinAt_and_bound {P : SystemParams} {c : ℝ → ℝ}
    {KuHat KvHat : ℝ × ℝ → ℝ → ℝ} (sol : ClosedLoopSol P c KuHat KvHat) :
    let e := fun x t ↦ sol.u x t - sol.uHat x t
    let eps := fun x t ↦ sol.v x t - sol.vHat x t
    let p := lyapV3Weight P
    let E' : ℝ → ℝ := fun t ↦
      (∫ x in (0 : ℝ)..1, 2 * Real.exp (-(P.gamma * x)) * e x t * (sol.ut x t - sol.uHat_t x t)) +
        p * ∫ x in (0 : ℝ)..1, 2 * Real.exp (P.gamma * x) * eps x t * (sol.vt x t - sol.vHat_t x t)
    ContinuousOn E' (Ici (0 : ℝ)) ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (errorEnergy P e eps) (E' t) (Ici (0 : ℝ)) t) ∧
    (∀ t ∈ Ici (0 : ℝ),
      E' t ≤ -(P.lam * Real.exp (-P.gamma) * (e 1 t) ^ 2) - (eps 0 t) ^ 2 -
        P.gamma * P.lam * (∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2) -
        2 * P.rho * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) * varpiNormSq sol.u sol.v t -
        p * P.mu * P.gamma * (∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2) -
        2 * p * P.rho * spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t +
        2 * p * ∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * eps x t * (c x - sol.cHat x t) *
          sol.u x t) := by
  intro e eps p E'
  have he_c1 := sol.hu_c1.sub sol.huHat_c1
  have heps_c1 := sol.hv_c1.sub sol.hvHat_c1
  have hexp_neg : ContinuousOn (fun x ↦ Real.exp (-(P.gamma * x))) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have hexp_pos : ContinuousOn (fun x ↦ Real.exp (P.gamma * x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hE'_cont : ContinuousOn E' (Ici (0 : ℝ)) := by
    have hc1 := continuousOn_strip_integral (F := fun q : ℝ × ℝ ↦
        2 * Real.exp (-(P.gamma * q.1)) * e q.1 q.2 * (sol.ut q.1 q.2 - sol.uHat_t q.1 q.2))
      (((continuousOn_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst).neg).continuousOn)).mul
        ((isC1OnStrip_iff _ _ _).mp he_c1).1).mul ((isC1OnStrip_iff _ _ _).mp he_c1).2.2.1)
    have hc2 := continuousOn_strip_integral (F := fun q : ℝ × ℝ ↦
        2 * Real.exp (P.gamma * q.1) * eps q.1 q.2 * (sol.vt q.1 q.2 - sol.vHat_t q.1 q.2))
      (((continuousOn_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst)).continuousOn)).mul
        ((isC1OnStrip_iff _ _ _).mp heps_c1).1).mul ((isC1OnStrip_iff _ _ _).mp heps_c1).2.2.1)
    exact hc1.add (continuousOn_const.mul hc2)
  refine ⟨hE'_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact ((hasDerivWithinAt_weighted_L2_integral he_c1 hexp_neg ht).add
      ((hasDerivWithinAt_weighted_L2_integral heps_c1 hexp_pos ht).const_mul p)).congr
      (fun s _ ↦ (errorEnergy_def P e eps s).symm) (errorEnergy_def P e eps t).symm
  · have he_s := intervalIntegral.continuousOn_slice_left ((isC1OnStrip_iff _ _ _).mp he_c1).1 ht
    have hex_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp he_c1).2.1 ht
    have heps_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp heps_c1).1 ht
    have hepsx_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp heps_c1).2.1 ht
    have hu_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1 ht
    have hcHat_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).1 ht
    have hibp1 := integral_exp_mul_deriv_sq (-P.gamma) he_s hex_s
      (fun x hx ↦ he_c1.hasDerivWithinAt_x ht hx)
    have hibp2 := integral_exp_mul_deriv_sq P.gamma heps_s hepsx_s
      (fun x hx ↦ heps_c1.hasDerivWithinAt_x ht hx)
    let Ie := ∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2
    let Ieps := ∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2
    let Icross := ∫ x in (0 : ℝ)..1,
      Real.exp (P.gamma * x) * eps x t * (c x - sol.cHat x t) * sol.u x t
    have h_e_int : (∫ x in (0 : ℝ)..1, 2 * Real.exp (-(P.gamma * x)) * e x t *
        (sol.ut x t - sol.uHat_t x t)) =
        -(P.lam * (Real.exp (-P.gamma) * (e 1 t) ^ 2 - (e 0 t) ^ 2 + P.gamma * Ie)) -
          2 * P.rho * varpiNormSq sol.u sol.v t * Ie := by
      have ha1 : IntervalIntegrable (fun x ↦ -P.lam * (2 * Real.exp (-P.gamma * x) * e x t *
          (sol.ux x t - sol.uHat_x x t))) volume 0 1 :=
        ((continuousOn_const.mul (((continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          he_s).mul hex_s))).intervalIntegrable_of_Icc zero_le_one
      have ha2 : IntervalIntegrable (fun x ↦ 2 * P.rho * varpiNormSq sol.u sol.v t *
          (Real.exp (-(P.gamma * x)) * (e x t) ^ 2)) volume 0 1 :=
        (continuousOn_const.mul (hexp_neg.mul (he_s.pow 2))).intervalIntegrable_of_Icc zero_le_one
      have hcongr : ∫ x in (0 : ℝ)..1, 2 * Real.exp (-(P.gamma * x)) * e x t *
          (sol.ut x t - sol.uHat_t x t) =
          ∫ x in (0 : ℝ)..1, (-P.lam * (2 * Real.exp (-P.gamma * x) * e x t *
            (sol.ux x t - sol.uHat_x x t)) -
            2 * P.rho * varpiNormSq sol.u sol.v t * (Real.exp (-(P.gamma * x)) * (e x t) ^ 2)) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le zero_le_one] at hx; rw [error_pde_e sol hx ht]; simp only [neg_mul]; ring
      rw [hcongr, intervalIntegral.integral_sub ha1 ha2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hibp1,
        show (∫ x in (0 : ℝ)..1, Real.exp (-P.gamma * x) * (e x t) ^ 2) = Ie from
          intervalIntegral.integral_congr fun x _ ↦ by simp only [neg_mul]]
      ring
    have h_eps_int : (∫ x in (0 : ℝ)..1, 2 * Real.exp (P.gamma * x) * eps x t *
        (sol.vt x t - sol.vHat_t x t)) =
        P.mu * (Real.exp P.gamma * (eps 1 t) ^ 2 - (eps 0 t) ^ 2 - P.gamma * Ieps) +
          2 * Icross - 2 * P.rho * varpiNormSq sol.u sol.v t * Ieps := by
      have hb1 : IntervalIntegrable (fun x ↦ P.mu * (2 * Real.exp (P.gamma * x) * eps x t *
          (sol.vx x t - sol.vHat_x x t))) volume 0 1 :=
        (continuousOn_const.mul (((continuousOn_const.mul hexp_pos).mul heps_s).mul
          hepsx_s)).intervalIntegrable_of_Icc zero_le_one
      have hb2 : IntervalIntegrable (fun x ↦ 2 * (Real.exp (P.gamma * x) * eps x t *
          (c x - sol.cHat x t) * sol.u x t)) volume 0 1 :=
        (continuousOn_const.mul (((hexp_pos.mul heps_s).mul (sol.hc_cont.sub hcHat_s)).mul
          hu_s)).intervalIntegrable_of_Icc zero_le_one
      have hb3 : IntervalIntegrable (fun x ↦ 2 * P.rho * varpiNormSq sol.u sol.v t *
          (Real.exp (P.gamma * x) * (eps x t) ^ 2)) volume 0 1 :=
        (continuousOn_const.mul (hexp_pos.mul (heps_s.pow 2))).intervalIntegrable_of_Icc zero_le_one
      have hcongr : ∫ x in (0 : ℝ)..1, 2 * Real.exp (P.gamma * x) * eps x t *
          (sol.vt x t - sol.vHat_t x t) =
          ∫ x in (0 : ℝ)..1, (P.mu * (2 * Real.exp (P.gamma * x) * eps x t *
            (sol.vx x t - sol.vHat_x x t)) +
            2 * (Real.exp (P.gamma * x) * eps x t * (c x - sol.cHat x t) * sol.u x t) -
            2 * P.rho * varpiNormSq sol.u sol.v t * (Real.exp (P.gamma * x) * (eps x t) ^ 2)) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le zero_le_one] at hx; rw [error_pde_eps sol hx ht]; ring
      rw [hcongr, intervalIntegral.integral_sub (hb1.add hb2) hb3,
        intervalIntegral.integral_add hb1 hb2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp2]
    have h_low_e : Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) ≤ Ie := by
      rw [spatialL2Sq_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_const.mul (he_s.pow 2)).intervalIntegrable_of_Icc zero_le_one)
        ((hexp_neg.mul (he_s.pow 2)).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [P.hgamma, hx.1, hx.2]))
          (sq_nonneg _)
    have h_low_eps : spatialL2Sq (fun x ↦ eps x t) ≤ Ieps := by
      rw [spatialL2Sq_def]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((heps_s.pow 2).intervalIntegrable_of_Icc zero_le_one)
        ((hexp_pos.mul (heps_s.pow 2)).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦ by
        have h1 : 1 ≤ Real.exp (P.gamma * x) := Real.one_le_exp (mul_nonneg P.hgamma.le hx.1)
        nlinarith [sq_nonneg (eps x t)]
    have hvn : 0 ≤ varpiNormSq sol.u sol.v t := by
      rw [varpiNormSq_def]; exact add_nonneg (spatialL2Sq_nonneg _) (spatialL2Sq_nonneg _)
    have hrho_e : 2 * P.rho * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) *
        varpiNormSq sol.u sol.v t ≤ 2 * P.rho * varpiNormSq sol.u sol.v t * Ie := by
      have h1 := mul_le_mul_of_nonneg_left h_low_e
        (mul_nonneg (mul_nonneg two_pos.le P.hrho.le) hvn)
      linarith
    have hrho_eps : 2 * p * P.rho * spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t ≤
        p * (2 * P.rho * varpiNormSq sol.u sol.v t * Ieps) := by
      have h1 := mul_le_mul_of_nonneg_left h_low_eps
        (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (lyapV3Weight_pos P).le) P.hrho.le) hvn)
      linarith
    have hpmu : p * P.mu = P.lam * P.r ^ 2 + 1 := by
      dsimp [p]; rw [lyapV3Weight_def, div_mul_cancel₀ _ P.hmu.ne']
    have hE'_eq : E' t =
        -(P.lam * Real.exp (-P.gamma) * (e 1 t) ^ 2) - (eps 0 t) ^ 2 - P.gamma * P.lam * Ie -
          2 * P.rho * varpiNormSq sol.u sol.v t * Ie - p * P.mu * P.gamma * Ieps -
          p * (2 * P.rho * varpiNormSq sol.u sol.v t * Ieps) + 2 * p * Icross := by
      dsimp only [E']
      rw [h_e_int, h_eps_int]
      dsimp only [e, eps]
      rw [error_bc0 sol ht, error_bc1 sol ht]
      have h1 : p * P.mu * (sol.v 0 t - sol.vHat 0 t) ^ 2 =
          (P.lam * P.r ^ 2 + 1) * (sol.v 0 t - sol.vHat 0 t) ^ 2 := by rw [hpmu]
      linarith
    linarith [hE'_eq, hrho_e, hrho_eps]

theorem lyapV3_deriv_le {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) :
    let e := fun x t ↦ sol.u x t - sol.uHat x t
    let eps := fun x t ↦ sol.v x t - sol.vHat x t
    let cTilde := fun x t ↦ c x - sol.cHat x t
    let p := lyapV3Weight P
    ∃ V3' : ℝ → ℝ, ContinuousOn V3' (Ici (0 : ℝ)) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (lyapV3 p P.gamma P.gamma1 e eps cTilde) (V3' t) (Ici (0 : ℝ)) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        V3' t ≤ -(P.lam * Real.exp (-P.gamma) * (e 1 t) ^ 2) - (eps 0 t) ^ 2 -
          P.gamma * P.lam * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) -
          2 * P.rho * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) *
            varpiNormSq sol.u sol.v t -
          p * P.mu * P.gamma * spatialL2Sq (fun x ↦ eps x t) -
          2 * p * P.rho * spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t) := by
  intro e eps cTilde p
  rcases errorEnergy_hasDerivWithinAt_and_bound sol with ⟨hE'_cont, hE'_d, hE'_le⟩
  have hcT_c1 := (isC1OnStrip_of_xOnly sol.hc_cont sol.hc'_cont sol.hc_deriv).sub sol.hcHat_c1
  let I3' : ℝ → ℝ :=
    fun t ↦ (p / P.gamma1) * ∫ x in (0 : ℝ)..1, 2 * 1 * cTilde x t * (-sol.cHat_t x t)
  have hI3'_cont : ContinuousOn I3' (Ici (0 : ℝ)) :=
    continuousOn_const.mul (continuousOn_strip_integral (F :=
      fun q : ℝ × ℝ ↦ 2 * 1 * cTilde q.1 q.2 * (-sol.cHat_t q.1 q.2))
      ((continuousOn_const.mul ((isC1OnStrip_iff _ _ _).mp hcT_c1).1).mul
        ((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).2.2.1.neg))
  refine ⟨_, hE'_cont.add hI3'_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hI3_d : HasDerivWithinAt (fun s ↦ (p / P.gamma1) * spatialL2Sq (fun x ↦ cTilde x s))
        (I3' t) (Ici (0 : ℝ)) t := by
      have hd0 := (hasDerivWithinAt_weighted_L2_integral (w := fun _ ↦ (1 : ℝ)) hcT_c1
        continuousOn_const ht).const_mul (p / P.gamma1)
      refine (hd0.congr (fun s _ ↦ ?_) ?_).congr_deriv ?_
      · rw [spatialL2Sq_def]; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      · rw [spatialL2Sq_def]; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      · dsimp only [I3']; congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    exact ((hE'_d t ht).add hI3_d).congr
      (fun s _ ↦ by rw [Pi.add_apply, lyapV3_def, errorEnergy_def])
      (by rw [Pi.add_apply, lyapV3_def, errorEnergy_def])
  · have hcT_s := intervalIntegral.continuousOn_slice_left ((isC1OnStrip_iff _ _ _).mp hcT_c1).1 ht
    have hcHt_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).2.2.1 ht
    have hexp_pos : ContinuousOn (fun x ↦ Real.exp (P.gamma * x)) (Icc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have heps_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp (sol.hv_c1.sub sol.hvHat_c1)).1 ht
    have hu_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1 ht
    have hI3_le : I3' t ≤
        -(2 * p * ∫ x in (0 : ℝ)..1,
          Real.exp (P.gamma * x) * eps x t * cTilde x t * sol.u x t) := by
      have hmono : ∫ x in (0 : ℝ)..1, (-(cTilde x t * sol.cHat_t x t)) ≤
          ∫ x in (0 : ℝ)..1,
            (-(cTilde x t * (P.gamma1 * Real.exp (P.gamma * x) * eps x t * sol.u x t))) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hcT_s.mul hcHt_s).neg.intervalIntegrable_of_Icc zero_le_one)
          ((hcT_s.mul (((continuousOn_const.mul hexp_pos).mul heps_s).mul
            hu_s)).neg.intervalIntegrable_of_Icc zero_le_one)
          fun x hx ↦ by
            dsimp [eps, cTilde]; rw [sol.hupdate x hx t ht]; exact projOp_mul_le (sol.hc_bound x hx)
      have h1 : I3' t =
          (2 * p / P.gamma1) * ∫ x in (0 : ℝ)..1, (-(cTilde x t * sol.cHat_t x t)) := by
        dsimp [I3']
        rw [show (fun x ↦ 2 * 1 * cTilde x t * (-sol.cHat_t x t)) =
            fun x ↦ 2 * (-(cTilde x t * sol.cHat_t x t)) from by ext x; ring,
          intervalIntegral.integral_const_mul]; ring
      have h2 : (2 * p / P.gamma1) * ∫ x in (0 : ℝ)..1, (-(cTilde x t *
            (P.gamma1 * Real.exp (P.gamma * x) * eps x t * sol.u x t))) =
          -(2 * p * ∫ x in (0 : ℝ)..1,
            Real.exp (P.gamma * x) * eps x t * cTilde x t * sol.u x t) := by
        rw [show (fun x ↦
              -(cTilde x t * (P.gamma1 * Real.exp (P.gamma * x) * eps x t * sol.u x t))) =
            fun x ↦ (-P.gamma1) * (Real.exp (P.gamma * x) * eps x t * cTilde x t * sol.u x t)
          from by ext x; ring, intervalIntegral.integral_const_mul]
        field_simp [P.hgamma1.ne']
      rw [h1, ← h2]
      exact mul_le_mul_of_nonneg_left hmono
        (div_nonneg (mul_nonneg two_pos.le (lyapV3Weight_pos P).le) P.hgamma1.le)
    have he_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp (sol.hu_c1.sub sol.huHat_c1)).1 ht
    have h_low_e : Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) ≤
        ∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2 := by
      rw [spatialL2Sq_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_const.mul (he_s.pow 2)).intervalIntegrable_of_Icc zero_le_one)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
          (he_s.pow 2)).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [P.hgamma, hx.1, hx.2]))
          (sq_nonneg _)
    have h_low_eps : spatialL2Sq (fun x ↦ eps x t) ≤
        ∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2 := by
      rw [spatialL2Sq_def]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((heps_s.pow 2).intervalIntegrable_of_Icc zero_le_one)
        ((hexp_pos.mul (heps_s.pow 2)).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦ by
        have h1 : 1 ≤ Real.exp (P.gamma * x) := Real.one_le_exp (mul_nonneg P.hgamma.le hx.1)
        nlinarith [sq_nonneg (eps x t)]
    have hgl := mul_le_mul_of_nonneg_left h_low_e (mul_nonneg P.hgamma.le P.hlam.le)
    have hpmg := mul_le_mul_of_nonneg_left h_low_eps
      (mul_nonneg (mul_nonneg (lyapV3Weight_pos P).le P.hmu.le) P.hgamma.le)
    rw [← mul_assoc] at hgl
    dsimp [cTilde] at hI3_le
    rw [Pi.add_apply]
    linarith [hE'_le t ht, hI3_le, hgl, hpmg]

theorem lyapV3_le_zero {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    lyapV3 (lyapV3Weight P) P.gamma P.gamma1 (fun x s ↦ sol.u x s - sol.uHat x s)
      (fun x s ↦ sol.v x s - sol.vHat x s) (fun x s ↦ c x - sol.cHat x s) t ≤
      lyapV3 (lyapV3Weight P) P.gamma P.gamma1 (fun x s ↦ sol.u x s - sol.uHat x s)
        (fun x s ↦ sol.v x s - sol.vHat x s) (fun x s ↦ c x - sol.cHat x s) 0 := by
  rcases lyapV3_deriv_le sol with ⟨V3', hV3'_cont, hV3'_d, hV3'_le⟩
  have hdiff := intervalIntegral_sub_of_hasDerivWithinAt_Ici le_rfl ht hV3'_d hV3'_cont
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (-V3' s) :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ neg_nonneg.mpr <| by
      have hp := (lyapV3Weight_pos P).le
      have hvn : 0 ≤ varpiNormSq sol.u sol.v s := by
        rw [varpiNormSq_def]; exact add_nonneg (spatialL2Sq_nonneg _) (spatialL2Sq_nonneg _)
      have h1 : 0 ≤ P.lam * Real.exp (-P.gamma) * (sol.u 1 s - sol.uHat 1 s) ^ 2 :=
        mul_nonneg (mul_nonneg P.hlam.le (Real.exp_pos _).le) (sq_nonneg _)
      have h2 : 0 ≤ P.gamma * P.lam * Real.exp (-P.gamma) *
          spatialL2Sq (fun x ↦ sol.u x s - sol.uHat x s) :=
        mul_nonneg (mul_nonneg (mul_nonneg P.hgamma.le P.hlam.le) (Real.exp_pos _).le)
          (spatialL2Sq_nonneg _)
      have h3 : 0 ≤ 2 * P.rho * Real.exp (-P.gamma) *
          spatialL2Sq (fun x ↦ sol.u x s - sol.uHat x s) * varpiNormSq sol.u sol.v s :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le P.hrho.le) (Real.exp_pos _).le)
          (spatialL2Sq_nonneg _)) hvn
      have h4 : 0 ≤ lyapV3Weight P * P.mu * P.gamma *
          spatialL2Sq (fun x ↦ sol.v x s - sol.vHat x s) :=
        mul_nonneg (mul_nonneg (mul_nonneg hp P.hmu.le) P.hgamma.le) (spatialL2Sq_nonneg _)
      have h5 : 0 ≤ 2 * lyapV3Weight P * P.rho *
          spatialL2Sq (fun x ↦ sol.v x s - sol.vHat x s) * varpiNormSq sol.u sol.v s :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp) P.hrho.le)
          (spatialL2Sq_nonneg _)) hvn
      linarith [hV3'_le s hs.1, sq_nonneg (sol.v 0 s - sol.vHat 0 s)]
  rw [intervalIntegral.integral_neg] at hnonneg
  linarith

theorem lyapV3_integrals_le {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) :
    let e := fun x t ↦ sol.u x t - sol.uHat x t
    let eps := fun x t ↦ sol.v x t - sol.vHat x t
    let cTilde := fun x t ↦ c x - sol.cHat x t
    let p := lyapV3Weight P
    let V30 := lyapV3 p P.gamma P.gamma1 e eps cTilde 0
    (IntegrableOn (fun t ↦ spatialL2Sq (fun x ↦ e x t)) (Ici (0 : ℝ)) volume ∧
      P.gamma * P.lam * Real.exp (-P.gamma) *
        ∫ t in Ici (0 : ℝ), spatialL2Sq (fun x ↦ e x t) ≤ V30) ∧
    (IntegrableOn (fun t ↦ spatialL2Sq (fun x ↦ e x t) * varpiNormSq sol.u sol.v t)
        (Ici (0 : ℝ)) volume ∧
      2 * P.rho * Real.exp (-P.gamma) *
        ∫ t in Ici (0 : ℝ), spatialL2Sq (fun x ↦ e x t) * varpiNormSq sol.u sol.v t ≤ V30) ∧
    (IntegrableOn (fun t ↦ spatialL2Sq (fun x ↦ eps x t)) (Ici (0 : ℝ)) volume ∧
      p * P.mu * P.gamma * ∫ t in Ici (0 : ℝ), spatialL2Sq (fun x ↦ eps x t) ≤ V30) ∧
    (IntegrableOn (fun t ↦ spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t)
        (Ici (0 : ℝ)) volume ∧
      2 * p * P.rho *
        ∫ t in Ici (0 : ℝ), spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t ≤ V30) := by
  intro e eps cTilde p V30
  rcases lyapV3_deriv_le sol with ⟨V3', hV3'_cont, hV3'_d, hV3'_le⟩
  have hcont_L2 : ∀ {f fx ft : ℝ → ℝ → ℝ}, IsC1OnStrip f fx ft →
      ContinuousOn (fun t ↦ spatialL2Sq (fun x ↦ f x t)) (Ici (0 : ℝ)) := fun hf ↦
    (continuousOn_strip_integral (((isC1OnStrip_iff _ _ _).mp hf).1.pow 2)).congr
      fun s _ ↦ by rw [spatialL2Sq_def]; rfl
  have he_cont := hcont_L2 (sol.hu_c1.sub sol.huHat_c1)
  have heps_cont := hcont_L2 (sol.hv_c1.sub sol.hvHat_c1)
  have hvarpi_cont : ContinuousOn (varpiNormSq sol.u sol.v) (Ici (0 : ℝ)) :=
    ((hcont_L2 sol.hu_c1).add (hcont_L2 sol.hv_c1)).congr fun s _ ↦ by
      rw [varpiNormSq_def]; rfl
  have hD_bound : ∀ {g : ℝ → ℝ} {k : ℝ}, 0 < k → ContinuousOn g (Ici (0 : ℝ)) →
      (∀ t ∈ Ici (0 : ℝ), 0 ≤ g t) → (∀ t ∈ Ici (0 : ℝ), k * g t ≤ -V3' t) →
      IntegrableOn g (Ici (0 : ℝ)) volume ∧ k * ∫ t in Ici (0 : ℝ), g t ≤ V30 := by
    intro g k hk hg_cont hg_nn hkg
    have hsub := integrableOn_Ici_of_intervalIntegral_le hg_cont hg_nn (M := V30 / k) fun T hT ↦ by
      have hdiff := intervalIntegral_sub_of_hasDerivWithinAt_Ici le_rfl hT hV3'_d hV3'_cont
      have hmono : ∫ t in (0 : ℝ)..T, k * g t ≤ ∫ t in (0 : ℝ)..T, (-V3' t) :=
        intervalIntegral.integral_mono_on (μ := volume) hT
          (((hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT).const_mul k)
          (((hV3'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT).neg)
          fun t ht ↦ hkg t ht.1
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hdiff] at hmono
      have hVT_nn : 0 ≤ lyapV3 p P.gamma P.gamma1 e eps cTilde T := by
        rw [lyapV3_def]
        exact add_nonneg (add_nonneg
          (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
            mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          (mul_nonneg (lyapV3Weight_pos P).le
            (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
              mul_nonneg (Real.exp_pos _).le (sq_nonneg _))))
          (mul_nonneg (div_nonneg (lyapV3Weight_pos P).le P.hgamma1.le) (spatialL2Sq_nonneg _))
      exact (le_div_iff₀' hk).mpr (by linarith [hmono, hVT_nn])
    exact ⟨hsub.1, (le_div_iff₀' hk).mp hsub.2⟩
  have hp := lyapV3Weight_pos P
  have hvn_nn : ∀ t, 0 ≤ varpiNormSq sol.u sol.v t := fun t ↦ by
    rw [varpiNormSq_def]; exact add_nonneg (spatialL2Sq_nonneg _) (spatialL2Sq_nonneg _)
  have h_sum_le : ∀ t ∈ Ici (0 : ℝ),
      P.gamma * P.lam * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) +
        2 * P.rho * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) * varpiNormSq sol.u sol.v t +
        p * P.mu * P.gamma * spatialL2Sq (fun x ↦ eps x t) +
        2 * p * P.rho * spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t ≤ -V3' t := by
    intro t ht
    have h1 : 0 ≤ P.lam * Real.exp (-P.gamma) * (e 1 t) ^ 2 :=
      mul_nonneg (mul_nonneg P.hlam.le (Real.exp_pos _).le) (sq_nonneg _)
    linarith [hV3'_le t ht, h1, sq_nonneg (eps 0 t)]
  have h1 := hD_bound (mul_pos (mul_pos P.hgamma P.hlam) (Real.exp_pos _)) he_cont
    (fun t _ ↦ spatialL2Sq_nonneg _) fun t ht ↦ by
      have ha : 0 ≤ 2 * P.rho * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) *
          varpiNormSq sol.u sol.v t :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le P.hrho.le) (Real.exp_pos _).le)
          (spatialL2Sq_nonneg _)) (hvn_nn t)
      have hb : 0 ≤ p * P.mu * P.gamma * spatialL2Sq (fun x ↦ eps x t) :=
        mul_nonneg (mul_nonneg (mul_nonneg hp.le P.hmu.le) P.hgamma.le) (spatialL2Sq_nonneg _)
      have hc : 0 ≤ 2 * p * P.rho * spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp.le) P.hrho.le)
          (spatialL2Sq_nonneg _)) (hvn_nn t)
      linarith [h_sum_le t ht]
  have h2 := hD_bound (mul_pos (mul_pos two_pos P.hrho) (Real.exp_pos _))
    (he_cont.mul hvarpi_cont) (fun t _ ↦ mul_nonneg (spatialL2Sq_nonneg _) (hvn_nn t)) fun t ht ↦ by
      have ha : 0 ≤ P.gamma * P.lam * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) :=
        mul_nonneg (mul_nonneg (mul_nonneg P.hgamma.le P.hlam.le) (Real.exp_pos _).le)
          (spatialL2Sq_nonneg _)
      have hb : 0 ≤ p * P.mu * P.gamma * spatialL2Sq (fun x ↦ eps x t) :=
        mul_nonneg (mul_nonneg (mul_nonneg hp.le P.hmu.le) P.hgamma.le) (spatialL2Sq_nonneg _)
      have hc : 0 ≤ 2 * p * P.rho * spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp.le) P.hrho.le)
          (spatialL2Sq_nonneg _)) (hvn_nn t)
      have hmul : 2 * P.rho * Real.exp (-P.gamma) *
          (spatialL2Sq (fun x ↦ e x t) * varpiNormSq sol.u sol.v t) =
          2 * P.rho * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) *
            varpiNormSq sol.u sol.v t := by ring
      rw [Pi.mul_apply, hmul]; linarith [h_sum_le t ht]
  have h3 := hD_bound (mul_pos (mul_pos hp P.hmu) P.hgamma) heps_cont
    (fun t _ ↦ spatialL2Sq_nonneg _) fun t ht ↦ by
      have ha : 0 ≤ P.gamma * P.lam * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) :=
        mul_nonneg (mul_nonneg (mul_nonneg P.hgamma.le P.hlam.le) (Real.exp_pos _).le)
          (spatialL2Sq_nonneg _)
      have hb : 0 ≤ 2 * P.rho * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) *
          varpiNormSq sol.u sol.v t :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le P.hrho.le) (Real.exp_pos _).le)
          (spatialL2Sq_nonneg _)) (hvn_nn t)
      have hc : 0 ≤ 2 * p * P.rho * spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hp.le) P.hrho.le)
          (spatialL2Sq_nonneg _)) (hvn_nn t)
      linarith [h_sum_le t ht]
  have h4 := hD_bound (mul_pos (mul_pos two_pos hp) P.hrho) (heps_cont.mul hvarpi_cont)
    (fun t _ ↦ mul_nonneg (spatialL2Sq_nonneg _) (hvn_nn t)) fun t ht ↦ by
      have ha : 0 ≤ P.gamma * P.lam * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) :=
        mul_nonneg (mul_nonneg (mul_nonneg P.hgamma.le P.hlam.le) (Real.exp_pos _).le)
          (spatialL2Sq_nonneg _)
      have hb : 0 ≤ 2 * P.rho * Real.exp (-P.gamma) * spatialL2Sq (fun x ↦ e x t) *
          varpiNormSq sol.u sol.v t :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le P.hrho.le) (Real.exp_pos _).le)
          (spatialL2Sq_nonneg _)) (hvn_nn t)
      have hc : 0 ≤ p * P.mu * P.gamma * spatialL2Sq (fun x ↦ eps x t) :=
        mul_nonneg (mul_nonneg (mul_nonneg hp.le P.hmu.le) P.hgamma.le) (spatialL2Sq_nonneg _)
      have hmul : 2 * p * P.rho *
          (spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t) =
          2 * p * P.rho * spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t := by ring
      rw [Pi.mul_apply, hmul]; linarith [h_sum_le t ht]
  exact ⟨h1, h2, h3, h4⟩

theorem cHat_t_L1_sq_integrable_le {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) :
    let e := fun x t ↦ sol.u x t - sol.uHat x t
    let eps := fun x t ↦ sol.v x t - sol.vHat x t
    let cTilde := fun x t ↦ c x - sol.cHat x t
    let p := lyapV3Weight P
    let V30 := lyapV3 p P.gamma P.gamma1 e eps cTilde 0
    (∀ t ∈ Ici (0 : ℝ), (∫ x in (0 : ℝ)..1, |sol.cHat_t x t|) ^ 2 ≤
      (P.gamma1 * Real.exp P.gamma) ^ 2 *
        spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t) ∧
    IntegrableOn (fun t ↦ (∫ x in (0 : ℝ)..1, |sol.cHat_t x t|) ^ 2) (Ici (0 : ℝ)) volume ∧
    ∫ t in Ici (0 : ℝ), (∫ x in (0 : ℝ)..1, |sol.cHat_t x t|) ^ 2 ≤
      (P.gamma1 * Real.exp P.gamma) ^ 2 / (2 * p * P.rho) * V30 := by
  intro e eps cTilde p V30
  have hcHat_t_cont : ContinuousOn (fun t ↦ (∫ x in (0 : ℝ)..1, |sol.cHat_t x t|) ^ 2)
      (Ici (0 : ℝ)) :=
    (continuousOn_strip_integral (((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).2.2.1.abs)).pow 2
  have hpt : ∀ t ∈ Ici (0 : ℝ), (∫ x in (0 : ℝ)..1, |sol.cHat_t x t|) ^ 2 ≤
      (P.gamma1 * Real.exp P.gamma) ^ 2 *
        spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t := fun t ht ↦ by
    have hcHat_t_s := (intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).2.2.1 ht).abs
    have heps_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp (sol.hv_c1.sub sol.hvHat_c1)).1 ht
    have hu_s := intervalIntegral.continuousOn_slice_left
      ((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1 ht
    have hmono : ∫ x in (0 : ℝ)..1, |sol.cHat_t x t| ≤
        (P.gamma1 * Real.exp P.gamma) * ∫ x in (0 : ℝ)..1, |eps x t| * |sol.u x t| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcHat_t_s.intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.mul (heps_s.abs.mul hu_s.abs)).intervalIntegrable_of_Icc zero_le_one)
        fun x hx ↦ ?_
      rw [sol.hupdate x hx t ht]
      calc |projOp P.cBar
              (P.gamma1 * Real.exp (P.gamma * x) * eps x t * sol.u x t) (sol.cHat x t)|
          ≤ |P.gamma1 * Real.exp (P.gamma * x) * eps x t * sol.u x t| := abs_projOp_le _ _ _
        _ = P.gamma1 * Real.exp (P.gamma * x) * (|eps x t| * |sol.u x t|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos P.hgamma1, abs_of_pos (Real.exp_pos _)]; ring
        _ ≤ P.gamma1 * Real.exp P.gamma * (|eps x t| * |sol.u x t|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [P.hgamma, hx.2])) P.hgamma1.le)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hcs := intervalIntegral_cauchy_schwarz zero_le_one heps_s hu_s
    have hsq : (∫ x in (0 : ℝ)..1, |sol.cHat_t x t|) ^ 2 ≤ (P.gamma1 * Real.exp P.gamma) ^ 2 *
        (spatialL2Sq (fun x ↦ eps x t) * spatialL2Sq (fun x ↦ sol.u x t)) := by
      have h1 := pow_le_pow_left₀
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _) hmono 2
      rw [mul_pow] at h1
      rw [spatialL2Sq_def, spatialL2Sq_def]
      exact h1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left (spatialL2Sq_le_varpiNormSq_left sol.u sol.v t)
      (spatialL2Sq_nonneg (fun x ↦ eps x t))
    exact hsq.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (sq_nonneg _))
  rcases lyapV3_integrals_le sol with ⟨_, _, _, ⟨hint4, hle4⟩⟩
  have hc_int : IntegrableOn (fun t ↦ (∫ x in (0 : ℝ)..1, |sol.cHat_t x t|) ^ 2)
      (Ici (0 : ℝ)) volume := by
    refine (hint4.const_mul ((P.gamma1 * Real.exp P.gamma) ^ 2)).mono'
      (hcHat_t_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
    exact hpt t ht
  have hk_pos : 0 < 2 * p * P.rho := mul_pos (mul_pos two_pos (lyapV3Weight_pos P)) P.hrho
  have hint_le : ∫ t in Ici (0 : ℝ), (∫ x in (0 : ℝ)..1, |sol.cHat_t x t|) ^ 2 ≤
      (P.gamma1 * Real.exp P.gamma) ^ 2 / (2 * p * P.rho) * V30 :=
    calc ∫ t in Ici (0 : ℝ), (∫ x in (0 : ℝ)..1, |sol.cHat_t x t|) ^ 2
        ≤ ∫ t in Ici (0 : ℝ), (P.gamma1 * Real.exp P.gamma) ^ 2 *
            (spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t) :=
          setIntegral_mono_on hc_int (hint4.const_mul _) measurableSet_Ici fun t ht ↦ by
            rw [← mul_assoc]; exact hpt t ht
      _ = (P.gamma1 * Real.exp P.gamma) ^ 2 *
            ∫ t in Ici (0 : ℝ), spatialL2Sq (fun x ↦ eps x t) * varpiNormSq sol.u sol.v t :=
          integral_const_mul _ _
      _ ≤ (P.gamma1 * Real.exp P.gamma) ^ 2 * (V30 / (2 * p * P.rho)) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀' hk_pos).mpr hle4) (sq_nonneg _)
      _ = (P.gamma1 * Real.exp P.gamma) ^ 2 / (2 * p * P.rho) * V30 := by ring
  exact ⟨hpt, hc_int, hint_le⟩


end ErrorLyapunov

end

end

end Papers.arxiv_2505_07353
