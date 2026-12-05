module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2511_07650.DensityLaws
public import TauCeti.Probability.Cdf

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Stieltjes
import Papers.arxiv_2511_07650.Volterra

/-!
# Analytical Helpers for Finite-Buffer Subsequential Fluid Limits

Deterministic limit infrastructure for `arXiv:2511.07650v2` Section 4 and Section 5.2.2:
monotone-to-uniform upgrades, arrival/promotion convolutions, Stieltjes–Radon–Nikodym Volterra
representation, and weak-star lower-envelope criteria.

## Main declarations

- `Papers.«arxiv-2511.07650».tendstoUniformlyOn_of_monotoneOn_ptwise`
- `Papers.«arxiv-2511.07650».arrival_conv_tendstoUniformlyOn`
- `Papers.«arxiv-2511.07650».prom_conv_tendstoUniformlyOn`
- `Papers.«arxiv-2511.07650».dom_tendstoUniformlyOn_of_monotoneOn`
- `Papers.«arxiv-2511.07650».stieltjes_radonNikodym_volterra_rep`
- `Papers.«arxiv-2511.07650».subseq_leftInd_weakStar_env`
- `Papers.«arxiv-2511.07650».subseq_nonProm_w2_env`
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

/-- Pointwise convergence of monotone functions on `[0, T]` to a continuous monotone limit
upgrades to uniform convergence on `[0, T]`. -/
theorem tendstoUniformlyOn_of_monotoneOn_ptwise {T : ℝ} (hT : 0 ≤ T) {F : ℕ → ℝ → ℝ} {L : ℝ → ℝ}
    (hF_mono : ∀ k, MonotoneOn (F k) (Icc 0 T)) (hL_mono : MonotoneOn L (Icc 0 T))
    (hL_cont : ContinuousOn L (Icc 0 T))
    (hpt : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ F k t) atTop (𝓝 (L t))) :
    TendstoUniformlyOn F L atTop (Icc 0 T) := by
  let F₀ : ℕ → ℝ → ℝ := fun k t ↦ F k t - F k 0; let L₀ : ℝ → ℝ := fun t ↦ L t - L 0
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hdiff : TendstoUniformlyOn (fun k t ↦ F₀ k t - L₀ t) (fun _ ↦ 0) atTop (Icc 0 T) := by
    refine tendstoUniformlyOn_of_monotoneOn_grid hT
      (fun k _ ha _ hb hab ↦ sub_le_sub_right (hF_mono k ha hb hab) _)
      (fun _ _ ha _ hb hab ↦ sub_le_sub_right (hL_mono ha hb hab) _) (fun k ↦ by simp [F₀, L₀])
      fun ε hε ↦ ?_
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hL_cont.sub continuousOn_const)) ε hε
    obtain ⟨m, hm_lt⟩ := exists_nat_gt (T / δ); have hstep_lt : T / ((m : ℝ) + 1) < δ :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hδ).mp hm_lt])
    let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / ((m : ℝ) + 1)
    have hs_mem (j : ℕ) (hj : j ≤ m + 1) : s j ∈ Icc 0 T :=
      ⟨by dsimp only [s]; positivity, (div_le_iff₀ (by positivity)).mpr
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hT).trans_eq (mul_comm _ _))⟩
    refine ⟨m + 1, s, Nat.le_add_left 1 m, fun a b hab ↦ by dsimp only [s]; gcongr, by simp [s],
      by dsimp only [s]; push_cast; rw [mul_div_cancel_left₀ _ (by positivity)],
      fun j hj _ ↦ ?_, fun j hj ↦ ?_⟩
    · have hj_mem := Finset.mem_Icc.mp hj; have hmesh : s j - s (j - 1) = T / ((m : ℝ) + 1) := by
        dsimp only [s]; rw [Nat.cast_sub hj_mem.1, Nat.cast_one]; ring
      have hd := huc (s j) (hs_mem j hj_mem.2) (s (j - 1))
        (hs_mem (j - 1) ((Nat.sub_le j 1).trans hj_mem.2))
        (by rw [Real.dist_eq, hmesh, abs_of_nonneg (by positivity)]; exact hstep_lt)
      rw [Real.dist_eq] at hd; exact (le_abs_self _).trans hd.le
    · have hsub := ((hpt (s j) (hs_mem j hj)).sub (hpt 0 h0_mem)).sub_const (L₀ (s j))
      rw [show L (s j) - L 0 - L₀ (s j) = 0 from sub_self _] at hsub
      simpa only [abs_zero] using hsub.abs
  rw [Metric.tendstoUniformlyOn_iff] at hdiff ⊢; intro ε hε
  filter_upwards [hdiff (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp (hpt 0 h0_mem)) (ε / 2) (half_pos hε)] with k hk hk0 t ht
  have hd1 := hk t ht; rw [Real.dist_eq, zero_sub, abs_neg] at hd1; rw [Real.dist_eq] at hk0 ⊢
  rw [show L t - F k t = -(F₀ k t - L₀ t) + (L 0 - F k 0) by dsimp only [F₀, L₀]; ring]
  refine (abs_add_le _ _).trans_lt ?_; rw [abs_neg, abs_sub_comm (L 0)]; linarith

private lemma integrableOn_mul_unit {s : Set ℝ} {f h : ℝ → ℝ} (hf_m : Measurable f)
    (hf_bd : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hh_m : Measurable h) (hh_nn : ∀ u, 0 ≤ h u)
    (hh_int : IntegrableOn h s volume) : IntegrableOn (fun u ↦ f u * h u) s volume :=
  hh_int.mono' (hf_m.fun_mul hh_m).aestronglyMeasurable (ae_of_all _ fun u ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_bd u).1, abs_of_nonneg (hh_nn u)]
    exact mul_le_of_le_one_left (hh_nn u) (hf_bd u).2)

private lemma weakStar_lam_tendstoUniformlyOn {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume) {v : ℕ → ℝ → ℝ} (hv_m : ∀ k, Measurable (v k))
    (hv_bd : ∀ k u, 0 ≤ v k u ∧ v k u ≤ 1) {w : ℝ → ℝ} (hw_m : Measurable w)
    (hw_mem : ∀ u, w u ∈ Icc 0 1) (hw_lim : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u * v k u) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u))) :
    ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, w u * lam u) (Icc 0 T) ∧
      TendstoUniformlyOn (fun k t ↦ ∫ u in Ioc 0 t, v k u * lam u)
        (fun t ↦ ∫ u in Ioc 0 t, w u * lam u) atTop (Icc 0 T) := by
  have hmono_fn {f : ℝ → ℝ} (hf_m : Measurable f) (hf_bd : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
      MonotoneOn (fun t ↦ ∫ u in Ioc 0 t, f u * lam u) (Icc 0 T) := fun _ _ _ ht hst ↦
    setIntegral_mono_set ((integrableOn_mul_unit hf_m hf_bd hlam_meas hlam_nn hlam_int).mono_set
      (Ioc_subset_Ioc_right ht.2)) (ae_of_all _ fun u ↦ mul_nonneg (hf_bd u).1 (hlam_nn u))
      (Ioc_subset_Ioc_right hst).eventuallySubset
  have hL_cont := continuousOn_integral_Ioc hT
    (integrableOn_mul_unit hw_m hw_mem hlam_meas hlam_nn hlam_int)
  refine ⟨hL_cont, tendstoUniformlyOn_of_monotoneOn_ptwise hT (fun k ↦ hmono_fn (hv_m k) (hv_bd k))
    (hmono_fn hw_m hw_mem) hL_cont fun t ht ↦ ?_⟩
  let ψ : ℝ → ℝ := (Ioc 0 t).indicator lam
  have hlam_Icc : IntegrableOn lam (Icc 0 T) volume := by
    rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]; exact hlam_int
  have hψ_int : IntegrableOn ψ (Icc 0 T) volume :=
    hlam_Icc.mono' (hlam_meas.indicator measurableSet_Ioc).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        dsimp only [ψ]; by_cases hu : u ∈ Ioc 0 t
        · rw [indicator_of_mem hu, Real.norm_of_nonneg (hlam_nn u)]
        · rw [indicator_of_notMem hu, norm_zero]; exact hlam_nn u)
  have heq_Icc (f : ℝ → ℝ) : (∫ u in Icc 0 T, ψ u * f u) = ∫ u in Ioc 0 t, f u * lam u := by
    rw [show (fun u ↦ ψ u * f u) = (Ioc 0 t).indicator (fun u ↦ f u * lam u) from
      funext fun u ↦ by dsimp only [ψ]; by_cases hu : u ∈ Ioc 0 t <;> simp [hu, mul_comm],
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))]
  simpa only [heq_Icc] using hw_lim ψ hψ_int

/-- Uniform convergence and continuity on `[0, T]` of all three arrival-driven integral terms. -/
theorem arrival_conv_tendstoUniformlyOn {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {v₁ v₃ : ℕ → ℝ → ℝ} (hv₁_m : ∀ k, Measurable (v₁ k)) (hv₁_bd : ∀ k u, 0 ≤ v₁ k u ∧ v₁ k u ≤ 1)
    (hv₃_m : ∀ k, Measurable (v₃ k)) (hv₃_bd : ∀ k u, 0 ≤ v₃ k u ∧ v₃ k u ≤ 1)
    {w₁ w₃ : ℝ → ℝ} (hw₁_m : Measurable w₁) (hw₁_mem : ∀ u, w₁ u ∈ Icc 0 1)
    (hw₃_m : Measurable w₃) (hw₃_mem : ∀ u, w₃ u ∈ Icc 0 1)
    (hw₁_lim : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u * v₁ k u) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₁ u)))
    (hw₃_lim : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u * v₃ k u) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w₃ u))) :
    ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, w₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) (Icc 0 T) ∧
      TendstoUniformlyOn (fun k t ↦ ∫ u in Ioc 0 t, v₁ k u * (1 - (cdf G (t - u) : ℝ)) * lam u)
        (fun t ↦ ∫ u in Ioc 0 t, w₁ u * (1 - (cdf G (t - u) : ℝ)) * lam u) atTop (Icc 0 T) ∧
      ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) (Icc 0 T) ∧
      TendstoUniformlyOn (fun k t ↦ ∫ u in Ioc 0 t, v₁ k u * (cdf G (t - u) : ℝ) * lam u)
        (fun t ↦ ∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) atTop (Icc 0 T) ∧
      ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) (Icc 0 T) ∧
      TendstoUniformlyOn (fun k t ↦ ∫ u in Ioc 0 t, (v₃ k u - v₁ k u) * lam u)
        (fun t ↦ ∫ u in Ioc 0 t, (w₃ u - w₁ u) * lam u) atTop (Icc 0 T) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hcdf_m : Measurable (fun x : ℝ ↦ (cdf G x : ℝ)) :=
    (Measure.continuous_cdf_of_noAtoms G).measurable
  obtain ⟨hS_cont, hS_unif⟩ := survival_conv_tendstoUniformlyOn hT hlam_meas hlam_nn hlam_int G
    hv₁_m hv₁_bd hw₁_m hw₁_mem hw₁_lim
  obtain ⟨h1_cont, h1_unif⟩ := weakStar_lam_tendstoUniformlyOn hT hlam_meas hlam_nn hlam_int
    hv₁_m hv₁_bd hw₁_m hw₁_mem hw₁_lim
  obtain ⟨h3_cont, h3_unif⟩ := weakStar_lam_tendstoUniformlyOn hT hlam_meas hlam_nn hlam_int
    hv₃_m hv₃_bd hw₃_m hw₃_mem hw₃_lim
  have hcdf_eq {f : ℝ → ℝ} (hf_m : Measurable f) (hf_bd : ∀ u, 0 ≤ f u ∧ f u ≤ 1) {t : ℝ}
      (ht : t ∈ Icc 0 T) : (∫ u in Ioc 0 t, f u * (cdf G (t - u) : ℝ) * lam u) =
        (∫ u in Ioc 0 t, f u * lam u) -
          ∫ u in Ioc 0 t, f u * (1 - (cdf G (t - u) : ℝ)) * lam u := by
    have hl := integrableOn_mul_unit hf_m hf_bd hlam_meas hlam_nn
      (hlam_int.mono_set (Ioc_subset_Ioc_right ht.2))
    have hsm : Measurable fun u ↦ 1 - (cdf G (t - u) : ℝ) :=
      measurable_const.sub (hcdf_m.comp (measurable_const.sub measurable_id))
    have hs : IntegrableOn (fun u ↦ f u * (1 - (cdf G (t - u) : ℝ)) * lam u) (Ioc 0 t) volume :=
      (integrableOn_mul_unit hsm
        (fun u ↦ ⟨sub_nonneg.mpr (cdf_le_one G _), sub_le_self _ (cdf_nonneg G _)⟩)
        (hf_m.fun_mul hlam_meas) (fun u ↦ mul_nonneg (hf_bd u).1 (hlam_nn u)) hl).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Ioc
    rw [← integral_sub hl hs]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hsub_eq {f₁ f₃ : ℝ → ℝ} (hf₁_m : Measurable f₁) (hf₁_bd : ∀ u, 0 ≤ f₁ u ∧ f₁ u ≤ 1)
      (hf₃_m : Measurable f₃) (hf₃_bd : ∀ u, 0 ≤ f₃ u ∧ f₃ u ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
      (∫ u in Ioc 0 t, (f₃ u - f₁ u) * lam u) =
        (∫ u in Ioc 0 t, f₃ u * lam u) - ∫ u in Ioc 0 t, f₁ u * lam u := by
    rw [← integral_sub (integrableOn_mul_unit hf₃_m hf₃_bd hlam_meas hlam_nn
        (hlam_int.mono_set (Ioc_subset_Ioc_right ht.2))) (integrableOn_mul_unit hf₁_m hf₁_bd
        hlam_meas hlam_nn (hlam_int.mono_set (Ioc_subset_Ioc_right ht.2)))]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  exact ⟨hS_cont, hS_unif, (h1_cont.sub hS_cont).congr (fun _ ht ↦ hcdf_eq hw₁_m hw₁_mem ht),
    ((h1_unif.sub hS_unif).congr_right fun _ ht ↦ (hcdf_eq hw₁_m hw₁_mem ht).symm).congr
      (Eventually.of_forall fun k _ ht ↦ (hcdf_eq (hv₁_m k) (hv₁_bd k) ht).symm),
    (h3_cont.sub h1_cont).congr (fun _ ht ↦ hsub_eq hw₁_m hw₁_mem hw₃_m hw₃_mem ht),
    ((h3_unif.sub h1_unif).congr_right fun _ ht ↦
      (hsub_eq hw₁_m hw₁_mem hw₃_m hw₃_mem ht).symm).congr (Eventually.of_forall fun k _ ht ↦
        (hsub_eq (hv₁_m k) (hv₁_bd k) (hv₃_m k) (hv₃_bd k) ht).symm)⟩

/-- Dominated convergence and equicontinuity upgrade for the buffer-promotion convolution. -/
theorem prom_conv_tendstoUniformlyOn {T C : ℝ} (hT : 0 ≤ T)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {B : ℕ → ℝ → ℝ} (hB_m : ∀ k, Measurable (B k))
    (hB_bd : ∀ k, MapsTo (B k) (Icc 0 T) (Icc 0 C)) {B_lim : ℝ → ℝ}
    (hB_pt : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ B k t) atTop (𝓝 (B_lim t)))
    (hY_mono : ∀ k, MonotoneOn (fun t ↦ ∫ u in Ioc 0 t, g (t - u) * B k u) (Icc 0 T))
    (hY_osc : ∀ ε > 0, ∃ δ > 0, ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → t - s < δ →
      (∫ u in Ioc 0 t, g (t - u) * B k u) - (∫ u in Ioc 0 s, g (s - u) * B k u) ≤ ε) :
    ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, g (t - u) * B_lim u) (Icc 0 T) ∧
      TendstoUniformlyOn (fun k t ↦ ∫ u in Ioc 0 t, g (t - u) * B k u)
        (fun t ↦ ∫ u in Ioc 0 t, g (t - u) * B_lim u) atTop (Icc 0 T) := by
  have hY_pt (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun k ↦ ∫ u in Ioc 0 t, g (t - u) * B k u)
      atTop (𝓝 (∫ u in Ioc 0 t, g (t - u) * B_lim u)) := by
    have hg_int : IntegrableOn (fun u ↦ g (t - u)) (Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (by
        simpa using (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
          (hG.integrableOn_Ioc t)).comp_sub_left t).symm)
    have hsub_Icc : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    refine tendsto_integral_of_dominated_convergence (fun u ↦ max C 0 * g (t - u))
      (fun k ↦ ((hG.2.1.comp (measurable_const.sub measurable_id)).mul
        (hB_m k)).aestronglyMeasurable) (hg_int.const_mul (max C 0))
      (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
        have hBu := hB_bd k (hsub_Icc hu)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.1 _), abs_of_nonneg hBu.1]
        exact (mul_le_mul_of_nonneg_left (hBu.2.trans (le_max_left C 0)) (hG.1 _)).trans_eq
          (mul_comm _ _))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ (hB_pt u (hsub_Icc hu)).const_mul _)
  have hYlim_mono : MonotoneOn (fun t ↦ ∫ u in Ioc 0 t, g (t - u) * B_lim u) (Icc 0 T) :=
    fun s hs t ht hst ↦ le_of_tendsto_of_tendsto (hY_pt s hs) (hY_pt t ht)
      (Eventually.of_forall fun k ↦ hY_mono k hs ht hst)
  have hYlim_cont : ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, g (t - u) * B_lim u) (Icc 0 T) := by
    rw [Metric.continuousOn_iff]; intro s hs ε hε
    obtain ⟨δ, hδ, hosc⟩ := hY_osc (ε / 2) (half_pos hε); refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have hstep {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) (hd : b - a < δ) :
        |(∫ u in Ioc 0 b, g (b - u) * B_lim u) - ∫ u in Ioc 0 a, g (a - u) * B_lim u| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hYlim_mono ha hb hab))]
      exact (le_of_tendsto ((hY_pt b hb).sub (hY_pt a ha))
        (Eventually.of_forall fun k ↦ hosc k a ha b hb hab hd)).trans_lt (half_lt_self hε)
    rw [Real.dist_eq] at hdist ⊢; rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hdist; exact hstep hs ht hst hdist
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)] at hdist
      rw [abs_sub_comm]; exact hstep ht hs hts hdist
  exact ⟨hYlim_cont, tendstoUniformlyOn_of_monotoneOn_ptwise
    hT hY_mono hYlim_mono hYlim_cont hY_pt⟩

/-- Increment domination `0 ≤ B k t - B k s ≤ D k t - D k s` transfers to the limit. -/
theorem dom_tendstoUniformlyOn_of_monotoneOn {T : ℝ} (hT : 0 ≤ T)
    {B_k D_k : ℕ → ℝ → ℝ} {B_lim D : ℝ → ℝ} (hBk_mono : ∀ k, MonotoneOn (B_k k) (Icc 0 T))
    (hBlim_mono : MonotoneOn B_lim (Icc 0 T)) (hD_cont : ContinuousOn D (Icc 0 T))
    (hB_pt : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ B_k k t) atTop (𝓝 (B_lim t)))
    (hD_pt : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ D_k k t) atTop (𝓝 (D t)))
    (hdom : ∀ k, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → B_k k t - B_k k s ≤ D_k k t - D_k k s) :
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → B_lim t - B_lim s ≤ D t - D s) ∧
      ContinuousOn B_lim (Icc 0 T) ∧ TendstoUniformlyOn B_k B_lim atTop (Icc 0 T) := by
  have hdom_lim : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → B_lim t - B_lim s ≤ D t - D s :=
    fun s hs t ht hst ↦ le_of_tendsto_of_tendsto ((hB_pt t ht).sub (hB_pt s hs))
      ((hD_pt t ht).sub (hD_pt s hs)) (Eventually.of_forall fun k ↦ hdom k s hs t ht hst)
  have hB_cont : ContinuousOn B_lim (Icc 0 T) := by
    rw [Metric.continuousOn_iff]; intro s hs ε hε
    obtain ⟨δ, hδ, hD_δ⟩ := Metric.continuousOn_iff.mp hD_cont s hs ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩; have hd := hD_δ t ht hdist; rw [Real.dist_eq] at hd ⊢
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr (hBlim_mono hs ht hst))]
      exact (hdom_lim s hs t ht hst).trans_lt ((le_abs_self _).trans_lt hd)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hBlim_mono ht hs hts))]
      rw [abs_sub_comm] at hd; exact (hdom_lim t ht s hs hts).trans_lt ((le_abs_self _).trans_lt hd)
  exact ⟨hdom_lim, hB_cont,
    tendstoUniformlyOn_of_monotoneOn_ptwise hT hBk_mono hBlim_mono hB_cont hB_pt⟩

private def clampIcc (T x : ℝ) : ℝ := max 0 (min T x)

private lemma clampIcc_props {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc T) ∧
    Monotone (clampIcc T) ∧ (∀ x, clampIcc T x ∈ Icc 0 T) ∧ (∀ x ∈ Icc 0 T, clampIcc T x = x) :=
  ⟨continuous_const.max (continuous_const.min continuous_id),
    fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_left T hxy),
    fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩,
    fun _ hx ↦ by simp [clampIcc, min_eq_right hx.2, max_eq_right hx.1]⟩

private lemma clampIcc_Ioc_iff {T a b u : ℝ} (hu : u ∈ Ioc 0 T) :
    u ∈ Ioc a b ↔ u ∈ Ioc (clampIcc T a) (clampIcc T b) := by
  dsimp only [clampIcc, mem_Ioc]; refine and_congr ?_ ?_
  · rw [max_lt_iff, and_iff_right hu.1]
    exact ⟨fun h ↦ (min_le_right T a).trans_lt h, fun h ↦ by
      rcases le_total T a with hTa | haT
      · rw [min_eq_left hTa] at h; exact False.elim (hu.2.not_gt h)
      · rwa [min_eq_right haT] at h⟩
  · exact ⟨fun h ↦ (le_min hu.2 h).trans (le_max_right 0 _), fun h ↦ by
      rcases le_total 0 (min T b) with h0 | h0
      · rw [max_eq_right h0] at h; exact h.trans (min_le_right T b)
      · rw [max_eq_left h0] at h; exact False.elim (hu.1.not_ge h)⟩

private def mkClampedStieltjes {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 T)) (hF_mono : MonotoneOn F (Icc 0 T)) :
    StieltjesFunction ℝ where
  toFun x := F (clampIcc T x)
  mono' _ _ hxy := hF_mono ((clampIcc_props hT).2.2.1 _) ((clampIcc_props hT).2.2.1 _)
    ((clampIcc_props hT).2.1 hxy)
  right_continuous' x := ((hF_cont.comp_continuous (clampIcc_props hT).1
    (clampIcc_props hT).2.2.1).continuousAt (x := x)).continuousWithinAt

private lemma clampedStieltjes_isFiniteMeasure {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 T)) (hF_mono : MonotoneOn F (Icc 0 T)) (hF0 : F 0 = 0) :
    IsFiniteMeasure (mkClampedStieltjes hT hF_cont hF_mono).measure := by
  refine (mkClampedStieltjes hT hF_cont hF_mono).isFiniteMeasure_of_forall_abs_le (C := F T)
    fun x ↦ ?_; have hx := (clampIcc_props hT).2.2.1 x; change |F (clampIcc T x)| ≤ F T
  rw [abs_of_nonneg (hF0 ▸ hF_mono (left_mem_Icc.mpr hT) hx hx.1)]
  exact hF_mono hx (right_mem_Icc.mpr hT) hx.2

private lemma simplex_lintegral_swap {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (t : ℝ)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u in Ioc 0 t, (∫⁻ v in Icc u t, f (u, v) ∂ν) ∂μ) =
      ∫⁻ v in Ioc 0 t, (∫⁻ u in Ioc 0 v, f (u, v) ∂μ) ∂ν := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
  have h1 (u : ℝ) : (∫⁻ v, S.indicator f (u, v) ∂ν) =
      (Ioc 0 t).indicator (fun u ↦ ∫⁻ v in Icc u t, f (u, v) ∂ν) u := by
    by_cases hu : u ∈ Ioc 0 t
    · rw [indicator_of_mem hu, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun v ↦ ?_; by_cases hv : v ∈ Icc u t
      · rw [indicator_of_mem (show (u, v) ∈ S from ⟨hu.1, hv.1, hv.2⟩), indicator_of_mem hv]
      · rw [indicator_of_notMem (fun h : (u, v) ∈ S ↦ hv ⟨h.2.1, h.2.2⟩), indicator_of_notMem hv]
    · rw [indicator_of_notMem hu]; exact (lintegral_congr fun v ↦ indicator_of_notMem
        (fun h : (u, v) ∈ S ↦ hu ⟨h.1, h.2.1.trans h.2.2⟩) _).trans lintegral_zero
  have h2 (v : ℝ) : (∫⁻ u, S.indicator f (u, v) ∂μ) =
      (Ioc 0 t).indicator (fun v ↦ ∫⁻ u in Ioc 0 v, f (u, v) ∂μ) v := by
    by_cases hv : v ∈ Ioc 0 t
    · rw [indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ Ioc 0 v
      · rw [indicator_of_mem (show (u, v) ∈ S from ⟨hu.1, hu.2, hv.2⟩), indicator_of_mem hu]
      · rw [indicator_of_notMem (fun h : (u, v) ∈ S ↦ hu ⟨h.1, h.2.1⟩), indicator_of_notMem hu]
    · rw [indicator_of_notMem hv]; exact (lintegral_congr fun u ↦ indicator_of_notMem
        (fun h : (u, v) ∈ S ↦ hv ⟨h.1.trans_le h.2.1, h.2.2⟩) _).trans lintegral_zero
  simpa only [h1, h2, lintegral_indicator measurableSet_Ioc] using lintegral_lintegral_swap
    (μ := μ) (ν := ν) (f := fun u v ↦ S.indicator f (u, v)) (hf.indicator hS).aemeasurable

/-- **Stieltjes–Radon–Nikodym–Volterra representation** (`\label{eq:D-pre}`–`\label{eq:muD-w2}`). -/
theorem stieltjes_radonNikodym_volterra_rep {T c₀ : ℝ} (hT : 0 ≤ T) (hc₀ : 0 ≤ c₀)
    {lam : ℝ → ℝ} (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    {w₁ : ℝ → ℝ} (hw₁_m : Measurable w₁) (hw₁_mem : ∀ t, w₁ t ∈ Icc 0 1)
    {B_lim D : ℝ → ℝ} (hB_cont : ContinuousOn B_lim (Icc 0 T))
    (hB_mono : MonotoneOn B_lim (Icc 0 T)) (hB0 : B_lim 0 = 0)
    (hD_cont : ContinuousOn D (Icc 0 T)) (hD_mono : MonotoneOn D (Icc 0 T)) (hD0 : D 0 = 0)
    (hdom : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → B_lim t - B_lim s ≤ D t - D s)
    (hD_pre : ∀ t ∈ Icc 0 T, D t = c₀ * (cdf F_lim t : ℝ) +
      (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) + ∫ v in Ioc 0 t, g (t - v) * B_lim v) :
    ∃ (d w₂ : ℝ → ℝ), Measurable d ∧ (∀ t, 0 ≤ d t) ∧ IntegrableOn d (Ioc 0 T) volume ∧
      Measurable w₂ ∧ (∀ t, w₂ t ∈ Icc 0 1) ∧ (∀ t, d t = 0 → w₂ t = 1) ∧
      (∀ t ∈ Icc 0 T, B_lim t = ∫ u in Ioc 0 t, w₂ u * d u) ∧
      (∀ t ∈ Icc 0 T, D t = ∫ u in Ioc 0 t, d u) ∧
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        (D b - B_lim b) - (D a - B_lim a) = ∫ u in Ioc a b, (1 - w₂ u) * d u) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        d t = c₀ * f t + (∫ u in Ioc 0 t, g (t - u) * w₁ u * lam u) +
          ∫ u in Ioc 0 t, g (t - u) * w₂ u * d u) ∧
      (∀ t ∈ Icc 0 T, D t = c₀ * (cdf F_lim t : ℝ) +
        (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) +
        ∫ u in Ioc 0 t, w₂ u * (cdf G (t - u) : ℝ) * d u) ∧
      (∀ t ∈ Icc 0 T, B_lim t - (∫ v in Ioc 0 t, g (t - v) * B_lim v) =
        ∫ u in Ioc 0 t, w₂ u * (1 - (cdf G (t - u) : ℝ)) * d u) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hcdf_m : Measurable (fun x : ℝ ↦ (cdf G x : ℝ)) :=
    (Measure.continuous_cdf_of_noAtoms G).measurable
  have hcl := clampIcc_props hT; let R_lim : ℝ → ℝ := fun t ↦ D t - B_lim t
  have hR_cont : ContinuousOn R_lim (Icc 0 T) := hD_cont.sub hB_cont
  have hR_mono : MonotoneOn R_lim (Icc 0 T) :=
    fun s hs t ht hst ↦ by dsimp only [R_lim]; linarith [hdom s hs t ht hst]
  let B_st := mkClampedStieltjes hT hB_cont hB_mono
  let R_st := mkClampedStieltjes hT hR_cont hR_mono
  let D_st := mkClampedStieltjes hT hD_cont hD_mono
  have hst_add : B_st + R_st = D_st := StieltjesFunction.ext fun x ↦ by
    change B_lim (clampIcc T x) + (D (clampIcc T x) - B_lim (clampIcc T x)) = D (clampIcc T x); ring
  let μ_hat := B_st.measure; let μ_R := R_st.measure; let μ_D0 := D_st.measure
  have : IsFiniteMeasure μ_hat := clampedStieltjes_isFiniteMeasure hT hB_cont hB_mono hB0
  have : IsFiniteMeasure μ_R :=
    clampedStieltjes_isFiniteMeasure hT hR_cont hR_mono (by simp [R_lim, hD0, hB0])
  have : IsFiniteMeasure μ_D0 := clampedStieltjes_isFiniteMeasure hT hD_cont hD_mono hD0
  have hμ_le : μ_hat ≤ μ_D0 := fun _ ↦ by
    have : μ_hat + μ_R = μ_D0 := by rw [← StieltjesFunction.measure_add, hst_add]
    rw [← this]; exact le_self_add
  let T₃ : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ q.2}
  have hd₃_lin_m : Measurable fun s : ℝ ↦ ∫⁻ u in Ioc 0 s, ENNReal.ofReal (g (s - u)) ∂μ_hat := by
    have hK₃ : Measurable fun p : ℝ × ℝ ↦
        T₃.indicator (fun q ↦ ENNReal.ofReal (g (q.2 - q.1))) p :=
      (ENNReal.measurable_ofReal.comp (hG.2.1.comp (measurable_snd.sub measurable_fst))).indicator
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst measurable_snd))
    rw [show (fun s : ℝ ↦ ∫⁻ u in Ioc 0 s, ENNReal.ofReal (g (s - u)) ∂μ_hat) =
        fun s ↦ ∫⁻ u, T₃.indicator (fun q ↦ ENNReal.ofReal (g (q.2 - q.1))) (u, s) ∂μ_hat from
        funext fun s ↦ (lintegral_indicator measurableSet_Ioc _).symm.trans (lintegral_congr
          fun u ↦ by
            by_cases hu : u ∈ Ioc 0 s
            · rw [indicator_of_mem hu, indicator_of_mem (show (u, s) ∈ T₃ from hu)]
            · rw [indicator_of_notMem hu, indicator_of_notMem (fun h : (u, s) ∈ T₃ ↦ hu h)])]
    exact hK₃.lintegral_prod_left'
  let d₃ : ℝ → ℝ := fun s ↦ (∫⁻ u in Ioc 0 s, ENNReal.ofReal (g (s - u)) ∂μ_hat).toReal
  have hd₃_m : Measurable d₃ := ENNReal.measurable_toReal.comp hd₃_lin_m
  have hd₃_nn (s : ℝ) : 0 ≤ d₃ s := ENNReal.toReal_nonneg
  have hcdf_sub {u t : ℝ} (hut : u ≤ t) :
      ∫⁻ v in Icc u t, ENNReal.ofReal (g (t - v)) ∂volume = ENNReal.ofReal (cdf G (t - u) : ℝ) ∧
        ∫⁻ s in Icc u t, ENNReal.ofReal (g (s - u)) ∂volume =
          ENNReal.ofReal (cdf G (t - u) : ℝ) := by
    simp_rw [← restrict_Ioc_eq_restrict_Icc]; have hii : IntervalIntegrable g volume 0 (t - u) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hut)).mpr
        (hG.integrableOn_Ioc (t - u))
    have h1_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hut).mp
      (by simpa [sub_self] using (hii.comp_sub_left t).symm)
    have h2_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hut).mp
      (by simpa [sub_self] using hii.comp_sub_right u)
    have hcdf := hG.cdf_eq_integral (sub_nonneg.mpr hut)
    exact ⟨by rw [← ofReal_integral_eq_lintegral_ofReal h1_int (ae_of_all _ fun _ ↦ hG.1 _), hcdf,
        ← intervalIntegral.integral_of_le hut,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hut),
        intervalIntegral.integral_comp_sub_left g t, sub_self],
      by rw [← ofReal_integral_eq_lintegral_ofReal h2_int (ae_of_all _ fun _ ↦ hG.1 _), hcdf,
        ← intervalIntegral.integral_of_le hut,
        ← intervalIntegral.integral_of_le (sub_nonneg.mpr hut),
        intervalIntegral.integral_comp_sub_right g u, sub_self]⟩
  have hibp_lin (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∫⁻ v in Ioc 0 t, ENNReal.ofReal (g (t - v) * B_lim v) ∂volume =
        ∫⁻ u in Ioc 0 t, ENNReal.ofReal (cdf G (t - u) : ℝ) ∂μ_hat ∧
      ∫⁻ s in Ioc 0 t, (∫⁻ u in Ioc 0 s, ENNReal.ofReal (g (s - u)) ∂μ_hat) ∂volume =
        ∫⁻ u in Ioc 0 t, ENNReal.ofReal (cdf G (t - u) : ℝ) ∂μ_hat := by
    have hs1 := simplex_lintegral_swap (μ := μ_hat) (ν := volume) t
      (f := fun p ↦ ENNReal.ofReal (g (t - p.2)))
      (ENNReal.measurable_ofReal.comp (hG.2.1.comp (measurable_const.sub measurable_snd)))
    have hs2 := simplex_lintegral_swap (μ := μ_hat) (ν := volume) t
      (f := fun p ↦ ENNReal.ofReal (g (p.2 - p.1)))
      (ENNReal.measurable_ofReal.comp (hG.2.1.comp (measurable_snd.sub measurable_fst)))
    have hr1 : (∫⁻ v in Ioc 0 t, (∫⁻ _ in Ioc 0 v, ENNReal.ofReal (g (t - v)) ∂μ_hat) ∂volume) =
        ∫⁻ v in Ioc 0 t, ENNReal.ofReal (g (t - v) * B_lim v) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        rw [setLIntegral_const, StieltjesFunction.measure_Ioc]; change ENNReal.ofReal (g (t - v)) *
          ENNReal.ofReal (B_lim (clampIcc T v) - B_lim (clampIcc T 0)) = _
        rw [hcl.2.2.2 v ⟨hv.1.le, hv.2.trans ht.2⟩, hcl.2.2.2 0 (left_mem_Icc.mpr hT), hB0,
          sub_zero, ← ENNReal.ofReal_mul (hG.1 _)]
    exact ⟨hr1.symm.trans (hs1.symm.trans
        (setLIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ (hcdf_sub hu.2).1)),
      hs2.symm.trans (setLIntegral_congr_fun measurableSet_Ioc fun _ hu ↦ (hcdf_sub hu.2).2)⟩
  have hd₃_lt_top : ∫⁻ s in Ioc 0 T,
      (∫⁻ u in Ioc 0 s, ENNReal.ofReal (g (s - u)) ∂μ_hat) ∂volume < ∞ :=
    (hibp_lin T (right_mem_Icc.mpr hT)).2.trans_lt
      ((setLIntegral_mono' measurableSet_Ioc (g := fun _ ↦ (1 : ℝ≥0∞)) fun u _ ↦ by
        simpa using ENNReal.ofReal_le_ofReal (cdf_le_one G (T - u))).trans_lt
        (by rw [setLIntegral_const, one_mul]; exact measure_lt_top μ_hat _))
  have hd₃_ae_lt : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      ∫⁻ u in Ioc 0 s, ENNReal.ofReal (g (s - u)) ∂μ_hat < ∞ := ae_lt_top hd₃_lin_m hd₃_lt_top.ne
  have hd₃_int : IntegrableOn d₃ (Ioc 0 T) volume :=
    integrable_toReal_of_lintegral_ne_top hd₃_lin_m.aemeasurable hd₃_lt_top.ne
  have hcdf_t_m {t : ℝ} : Measurable fun u ↦ (cdf G (t - u) : ℝ) :=
    hcdf_m.comp (measurable_const.sub measurable_id)
  have hibp (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ v in Ioc 0 t, g (t - v) * B_lim v) = ∫ u in Ioc 0 t, (cdf G (t - u) : ℝ) ∂μ_hat := by
    have hB_m : Measurable fun v ↦ B_lim (clampIcc T v) :=
      (hB_cont.comp_continuous hcl.1 hcl.2.2.1).measurable
    have hg_t_m : Measurable fun v ↦ g (t - v) := hG.2.1.comp (measurable_const.sub measurable_id)
    rw [show (∫ v in Ioc 0 t, g (t - v) * B_lim v) =
        ∫ v in Ioc 0 t, g (t - v) * B_lim (clampIcc T v) from setIntegral_congr_fun
          measurableSet_Ioc fun v hv ↦ by rw [hcl.2.2.2 v ⟨hv.1.le, hv.2.trans ht.2⟩],
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun v _ ↦
        mul_nonneg (hG.1 _) (hB0 ▸ hB_mono (left_mem_Icc.mpr hT) (hcl.2.2.1 v) (hcl.2.2.1 v).1))
        (hg_t_m.fun_mul hB_m).aestronglyMeasurable,
      show ∫⁻ v in Ioc 0 t, ENNReal.ofReal (g (t - v) * B_lim (clampIcc T v)) ∂volume =
        ∫⁻ v in Ioc 0 t, ENNReal.ofReal (g (t - v) * B_lim v) ∂volume from
        setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
          rw [hcl.2.2.2 v ⟨hv.1.le, hv.2.trans ht.2⟩],
      (hibp_lin t ht).1, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ cdf_nonneg G _) hcdf_t_m.aestronglyMeasurable]
  have hfub_hat (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ u in Ioc 0 t, (cdf G (t - u) : ℝ) ∂μ_hat) = ∫ s in Ioc 0 t, d₃ s := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ cdf_nonneg G _)
        hcdf_t_m.aestronglyMeasurable, ← (hibp_lin t ht).2, ← integral_toReal
      hd₃_lin_m.aemeasurable (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc_right ht.2) hd₃_ae_lt)]
  let d₁ : ℝ → ℝ := fun s ↦ c₀ * f s; have hd₁_m : Measurable d₁ := hF_lim.2.1.const_mul c₀
  have hd₁_nn (s : ℝ) : 0 ≤ d₁ s := mul_nonneg hc₀ (hF_lim.1 s)
  have hd₁_int : IntegrableOn d₁ (Ioc 0 T) volume := (hF_lim.integrableOn_Ioc T).const_mul c₀
  have hw₁lam_int : IntegrableOn (fun u ↦ w₁ u * lam u) (Ioc 0 T) volume :=
    integrableOn_mul_unit hw₁_m hw₁_mem hlam_meas hlam_nn hlam_int
  let conv₂ : ℝ → ℝ := fun s ↦ ∫ u in Ioc 0 s, (w₁ u * lam u) * g (s - u)
  have hconv₂_int : IntegrableOn conv₂ (Ioc 0 T) volume :=
    integrableOn_conv_Ioc hT hw₁lam_int (hG.integrableOn_Ioc T)
  let d₂ : ℝ → ℝ := fun s ↦ max 0 (hconv₂_int.aestronglyMeasurable.mk conv₂ s)
  have hd₂_m : Measurable d₂ :=
    measurable_const.max hconv₂_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hd₂_ae_eq : d₂ =ᵐ[volume.restrict (Ioc 0 T)]
      fun s ↦ ∫ u in Ioc 0 s, g (s - u) * w₁ u * lam u := by
    filter_upwards [hconv₂_int.aestronglyMeasurable.ae_eq_mk] with s hs
    dsimp only [d₂]; rw [← hs, max_eq_right (setIntegral_nonneg measurableSet_Ioc fun u _ ↦
      mul_nonneg (mul_nonneg (hw₁_mem u).1 (hlam_nn u)) (hG.1 _))]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hd₂_int : IntegrableOn d₂ (Ioc 0 T) volume := by
    refine hconv₂_int.congr_fun_ae ?_; filter_upwards [hd₂_ae_eq] with s hs
    rw [hs]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  let d : ℝ → ℝ := (Ioc 0 T).indicator fun s ↦ d₁ s + d₂ s + d₃ s
  have hd_m : Measurable d := ((hd₁_m.add hd₂_m).add hd₃_m).indicator measurableSet_Ioc
  have hd_nn (s : ℝ) : 0 ≤ d s := by
    dsimp only [d]; by_cases hs : s ∈ Ioc 0 T
    · rw [indicator_of_mem hs]
      exact add_nonneg (add_nonneg (hd₁_nn s) (le_max_left 0 _)) (hd₃_nn s)
    · rw [indicator_of_notMem hs]
  have hd_int : IntegrableOn d (Ioc 0 T) volume := ((hd₁_int.add hd₂_int).add hd₃_int).congr_fun
    (fun s hs ↦ (indicator_of_mem hs _).symm) measurableSet_Ioc
  have hIoc_sub {h : ℝ → ℝ} (hh : IntegrableOn h (Ioc 0 T) volume) {a b : ℝ} (ha : 0 ≤ a)
      (hab : a ≤ b) (hb : b ≤ T) : (∫ u in Ioc 0 b, h u) - (∫ u in Ioc 0 a, h u) =
        ∫ u in Ioc a b, h u := by
    rw [← Ioc_union_Ioc_eq_Ioc ha hab, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hh.mono_set (Ioc_subset_Ioc_right (hab.trans hb)))
      (hh.mono_set (Ioc_subset_Ioc ha hb)), add_sub_cancel_left]
  have hD_int_eq (t : ℝ) (ht : t ∈ Icc 0 T) : D t = ∫ u in Ioc 0 t, d u := by
    have h1 : c₀ * (cdf F_lim t : ℝ) = ∫ s in Ioc 0 t, d₁ s := by
      rw [hF_lim.cdf_eq_integral ht.1, ← integral_const_mul]
    have h2 : (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) = ∫ s in Ioc 0 t, d₂ s := by
      rw [show (∫ u in Ioc 0 t, w₁ u * (cdf G (t - u) : ℝ) * lam u) =
          ∫ u in Ioc 0 t, (w₁ u * lam u) * ∫ x in Ioc 0 (t - u), g x from
          setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
            rw [hG.cdf_eq_integral (sub_nonneg.mpr hu.2)]; ring,
        integral_Ioc_mul_kernelIntegral_eq hw₁lam_int (hG.integrableOn_Ioc T) ht]
      refine Eq.trans ?_ (integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hd₂_ae_eq)).symm
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦
        setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have h12 : (∫ s in Ioc 0 t, d₁ s) + ∫ s in Ioc 0 t, d₂ s = ∫ s in Ioc 0 t, d₁ s + d₂ s :=
      (integral_add (hd₁_int.mono_set hsub) (hd₂_int.mono_set hsub)).symm
    have h123 : (∫ s in Ioc 0 t, d₁ s + d₂ s) + ∫ s in Ioc 0 t, d₃ s =
        ∫ s in Ioc 0 t, d₁ s + d₂ s + d₃ s := (integral_add
      ((hd₁_int.mono_set hsub).add (hd₂_int.mono_set hsub)) (hd₃_int.mono_set hsub)).symm
    rw [hD_pre t ht, h1, h2, (hibp t ht).trans (hfub_hat t ht), h12, h123]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      (indicator_of_mem (hsub hs) (fun x ↦ d₁ x + d₂ x + d₃ x)).symm
  let μ_D := volume.withDensity fun u ↦ ENNReal.ofReal (d u)
  have hμD_eq : μ_D0 = μ_D := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_; rw [StieltjesFunction.measure_Ioc]
    change ENNReal.ofReal (D (clampIcc T b) - D (clampIcc T a)) = μ_D (Ioc a b)
    rw [withDensity_apply _ measurableSet_Ioc]
    have hsupp : ∫⁻ u in Ioc a b, ENNReal.ofReal (d u) ∂volume =
        ∫⁻ u in Ioc (clampIcc T a) (clampIcc T b), ENNReal.ofReal (d u) ∂volume := by
      simp_rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun u ↦ ?_
      by_cases huT : u ∈ Ioc 0 T
      · by_cases huab : u ∈ Ioc a b
        · rw [indicator_of_mem huab, indicator_of_mem ((clampIcc_Ioc_iff huT).mp huab)]
        · rw [indicator_of_notMem huab,
            indicator_of_notMem (fun h ↦ huab ((clampIcc_Ioc_iff huT).mpr h))]
      · have hd0 : ENNReal.ofReal (d u) = 0 := by simp [d, indicator_of_notMem huT]
        simp only [Set.indicator_apply, hd0, ite_self]
    rw [hsupp, hD_int_eq _ (hcl.2.2.1 b), hD_int_eq _ (hcl.2.2.1 a),
      hIoc_sub hd_int (hcl.2.2.1 a).1 (hcl.2.1 hab.le) (hcl.2.2.1 b).2,
      ofReal_integral_eq_lintegral_ofReal
        (hd_int.mono_set (Ioc_subset_Ioc (hcl.2.2.1 a).1 (hcl.2.2.1 b).2)) (ae_of_all _ hd_nn)]
  have : IsFiniteMeasure μ_D := hμD_eq ▸ inferInstance; have hμ_le' : μ_hat ≤ μ_D := hμD_eq ▸ hμ_le
  let w₂ : ℝ → ℝ := fun u ↦ if d u = 0 then 1 else max 0 (min 1 ((μ_hat.rnDeriv μ_D u).toReal))
  have hw₂_m : Measurable w₂ :=
    Measurable.ite (measurableSet_eq_fun hd_m measurable_const) measurable_const
      (measurable_const.max (measurable_const.min
        (ENNReal.measurable_toReal.comp (μ_hat.measurable_rnDeriv μ_D))))
  have hw₂_mem (u : ℝ) : w₂ u ∈ Icc 0 1 := by
    dsimp only [w₂]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hw₂_zero (u : ℝ) (hu : d u = 0) : w₂ u = 1 := by simp [w₂, hu]
  have hμ_hat_eq : μ_hat = volume.withDensity fun u ↦ ENNReal.ofReal (w₂ u * d u) := by
    have hzero_set : μ_D {u | d u = 0} = 0 := by
      have hm : MeasurableSet {u | d u = 0} := measurableSet_eq_fun hd_m measurable_const
      rw [withDensity_apply _ hm]; exact (setLIntegral_congr_fun hm fun u hu ↦ by
        change d u = 0 at hu; simp [hu]).trans lintegral_zero
    have hae_ne : ∀ᵐ u ∂μ_D, d u ≠ 0 := by
      rw [ae_iff]; simpa only [ne_eq, Classical.not_not] using hzero_set
    have hrn_ae : (fun u ↦ ENNReal.ofReal (w₂ u)) =ᵐ[μ_D] μ_hat.rnDeriv μ_D := by
      filter_upwards [hae_ne, Measure.rnDeriv_le_one_of_le hμ_le'] with u hdu hle1
      have hlt : μ_hat.rnDeriv μ_D u < ∞ := hle1.trans_lt ENNReal.one_lt_top
      have htr_le : (μ_hat.rnDeriv μ_D u).toReal ≤ 1 := by
        simpa using (ENNReal.toReal_le_toReal hlt.ne ENNReal.one_ne_top).mpr hle1
      have hdu' : ¬ (d u = 0) := hdu; dsimp only [w₂]; simp only [hdu', ↓reduceIte]
      rw [min_eq_right htr_le, max_eq_right ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
    rw [(Measure.withDensity_rnDeriv_eq μ_hat μ_D
        (Measure.absolutelyContinuous_of_le hμ_le')).symm.trans (withDensity_congr_ae hrn_ae.symm)]
    refine Measure.ext fun s hs ↦ ?_
    rw [withDensity_apply _ hs, setLIntegral_withDensity_eq_setLIntegral_mul volume
      hd_m.ennreal_ofReal hw₂_m.ennreal_ofReal hs, withDensity_apply _ hs]
    exact setLIntegral_congr_fun hs fun u _ ↦ by
      dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hd_nn u), mul_comm]
  have hw₂d_int : IntegrableOn (fun u ↦ w₂ u * d u) (Ioc 0 T) volume :=
    integrableOn_mul_unit hw₂_m hw₂_mem hd_m hd_nn hd_int
  have hB_int_eq (t : ℝ) (ht : t ∈ Icc 0 T) : B_lim t = ∫ u in Ioc 0 t, w₂ u * d u := by
    have hμ_Ioc : μ_hat (Ioc 0 t) = ENNReal.ofReal (B_lim t) := by
      rw [StieltjesFunction.measure_Ioc]; change ENNReal.ofReal
        (B_lim (clampIcc T t) - B_lim (clampIcc T 0)) = _
      rw [hcl.2.2.2 t ht, hcl.2.2.2 0 (left_mem_Icc.mpr hT), hB0, sub_zero]
    refine (ENNReal.ofReal_eq_ofReal_iff (hB0 ▸ hB_mono (left_mem_Icc.mpr hT) ht ht.1)
      (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ mul_nonneg (hw₂_mem u).1 (hd_nn u))).mp ?_
    rw [← hμ_Ioc, hμ_hat_eq, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (hw₂d_int.mono_set (Ioc_subset_Ioc_right ht.2))
        (ae_of_all _ fun u ↦ mul_nonneg (hw₂_mem u).1 (hd_nn u))]
  have hR_inc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      (D b - B_lim b) - (D a - B_lim a) = ∫ u in Ioc a b, (1 - w₂ u) * d u := by
    have ha_m : a ∈ Icc 0 T := ⟨ha, hab.trans hb⟩; have hb_m : b ∈ Icc 0 T := ⟨ha.trans hab, hb⟩
    rw [show (D b - B_lim b) - (D a - B_lim a) = (D b - D a) - (B_lim b - B_lim a) by ring,
      hD_int_eq b hb_m, hD_int_eq a ha_m, hIoc_sub hd_int ha hab hb,
      hB_int_eq b hb_m, hB_int_eq a ha_m, hIoc_sub hw₂d_int ha hab hb, ← integral_sub
        (hd_int.mono_set (Ioc_subset_Ioc ha hb)) (hw₂d_int.mono_set (Ioc_subset_Ioc ha hb))]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hsetL_hat (t : ℝ) {k : ℝ → ℝ} (hk_m : Measurable k) :
      ∫⁻ u in Ioc 0 t, ENNReal.ofReal (k u) ∂μ_hat =
        ∫⁻ u in Ioc 0 t, ENNReal.ofReal (k u * w₂ u * d u) ∂volume := by
    rw [hμ_hat_eq, setLIntegral_withDensity_eq_setLIntegral_mul volume
      (hw₂_m.fun_mul hd_m).ennreal_ofReal hk_m.ennreal_ofReal measurableSet_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
      dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (mul_nonneg (hw₂_mem u).1 (hd_nn u))]
      congr 1; ring
  have hint_w₂cdf (t : ℝ) (ht : t ∈ Icc 0 T) : IntegrableOn
      (fun u ↦ w₂ u * (cdf G (t - u) : ℝ) * d u) (Ioc 0 t) volume :=
    (hw₂d_int.mono_set (Ioc_subset_Ioc_right ht.2)).mono' (by fun_prop) (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw₂_mem u).1,
        abs_of_nonneg (cdf_nonneg G _), abs_of_nonneg (hd_nn u)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cdf_le_one G _) (hw₂_mem u).1) (hd_nn u)).trans_eq (by ring))
  have hY_eq_w₂ (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ v in Ioc 0 t, g (t - v) * B_lim v) =
      ∫ u in Ioc 0 t, w₂ u * (cdf G (t - u) : ℝ) * d u := by
    rw [hibp t ht, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ cdf_nonneg G _)
        hcdf_t_m.aestronglyMeasurable, hsetL_hat t hcdf_t_m, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun u ↦ mul_nonneg (mul_nonneg (hw₂_mem u).1 (cdf_nonneg G _)) (hd_nn u))
        (hint_w₂cdf t ht).aestronglyMeasurable]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by congr 1; ring
  have hd_ae_volterra : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), d t = c₀ * f t +
      (∫ u in Ioc 0 t, g (t - u) * w₁ u * lam u) + ∫ u in Ioc 0 t, g (t - u) * w₂ u * d u := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hd₂_ae_eq, hd₃_ae_lt] with t ht hd₂_t hd₃_t
    have hg_t_m : Measurable fun u ↦ g (t - u) := hG.2.1.comp (measurable_const.sub measurable_id)
    have hlin_eq := hsetL_hat t hg_t_m
    have hint_t : IntegrableOn (fun u ↦ g (t - u) * w₂ u * d u) (Ioc 0 t) volume :=
      ⟨((hg_t_m.fun_mul hw₂_m).fun_mul hd_m).aestronglyMeasurable, by
        rw [HasFiniteIntegral, show (fun u ↦ ‖g (t - u) * w₂ u * d u‖ₑ) =
          fun u ↦ ENNReal.ofReal (g (t - u) * w₂ u * d u) from funext fun u ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg
              (mul_nonneg (mul_nonneg (hG.1 _) (hw₂_mem u).1) (hd_nn u))], ← hlin_eq]; exact hd₃_t⟩
    have hd₃_eq : d₃ t = ∫ u in Ioc 0 t, g (t - u) * w₂ u * d u := by
      dsimp only [d₃]; rw [hlin_eq, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦
        mul_nonneg (mul_nonneg (hG.1 _) (hw₂_mem u).1) (hd_nn u)) hint_t.aestronglyMeasurable]
    dsimp only [d, d₁]; rw [indicator_of_mem ht, hd₂_t, hd₃_eq]
  refine ⟨d, w₂, hd_m, hd_nn, hd_int, hw₂_m, hw₂_mem, hw₂_zero, hB_int_eq, hD_int_eq,
    hR_inc, hd_ae_volterra, fun t ht ↦ by rw [hD_pre t ht, hY_eq_w₂ t ht], fun t ht ↦ ?_⟩
  rw [hB_int_eq t ht, hY_eq_w₂ t ht,
    ← integral_sub (hw₂d_int.mono_set (Ioc_subset_Ioc_right ht.2)) (hint_w₂cdf t ht)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring

/-- General left-limit weak-star lower-envelope lemma (`\label{eq:w1leq}`, `\label{eq:y<1}`). -/
theorem subseq_leftInd_weakStar_env {T γ : ℝ} {scale_k : ℕ → ℝ}
    (hscale_pos : ∀ᶠ k in atTop, 0 < scale_k k) {cap_k : ℕ → ℕ}
    (hcap_lim : Tendsto (fun k ↦ (cap_k k : ℝ) / scale_k k) atTop (𝓝 γ))
    {X_k : ℕ → ℝ → ℝ} {L_k : ℕ → ℝ → ℕ}
    (hleft_eq : ∀ k, ∀ u > 0, ∀ᶠ s in 𝓝[<] u, (L_k k u : ℝ) / scale_k k = X_k k s)
    (hL_meas : ∀ k, Measurable (L_k k)) {f w : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 T))
    (hX_unif : TendstoUniformlyOn X_k f atTop (Icc 0 T))
    (hw_m : Measurable w) (hw_mem : ∀ u, w u ∈ Icc 0 1)
    (hw_lim : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u * (if L_k k u < cap_k k then (1 : ℝ) else 0))
        atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u))) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if f u < γ then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1 := by
  let H (k : ℕ) (u : ℝ) : ℝ := if L_k k u < cap_k k then 1 else 0
  have hH_meas (k : ℕ) : Measurable (H k) :=
    Measurable.ite (measurableSet_lt (hL_meas k) measurable_const) measurable_const measurable_const
  have hH_bd (k : ℕ) (u : ℝ) : 0 ≤ H k u ∧ H k u ≤ 1 := by dsimp only [H]; split_ifs <;> norm_num
  have hf_aesm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)) :=
    hf_cont.aestronglyMeasurable measurableSet_Icc; let f_m : ℝ → ℝ := hf_aesm.mk f
  have hf_m_meas : Measurable f_m := hf_aesm.stronglyMeasurable_mk.measurable
  have hf_ae : f =ᵐ[volume.restrict (Icc 0 T)] f_m := hf_aesm.ae_eq_mk
  have hr_ae (q : ℕ) : ∀ᵐ u ∂(volume.restrict (Icc 0 T)),
      (if f u < γ - 1 / ((q : ℝ) + 1) then (1 : ℝ) else 0) ≤ w u := by
    let ε : ℝ := 1 / ((q : ℝ) + 1); have hε : 0 < ε := by positivity
    let g_q : ℝ → ℝ := fun u ↦ if f_m u < γ - ε then 1 else 0
    have hg_q_m : Measurable g_q :=
      Measurable.ite (measurableSet_lt hf_m_meas measurable_const) measurable_const measurable_const
    have hg_q_bd (u : ℝ) : 0 ≤ g_q u ∧ g_q u ≤ 1 := by dsimp only [g_q]; split_ifs <;> norm_num
    have hg_le : ∀ᶠ k in atTop, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), g_q u ≤ H k u := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hX_unif) (ε / 3) (by positivity),
        eventually_atTop.mpr ((Metric.tendsto_atTop.mp hcap_lim) (ε / 3) (by positivity)),
        hscale_pos] with k hk_unif hk_cap hk_pos
      have hIoc : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)),
          (if f u < γ - ε then (1 : ℝ) else 0) ≤ H k u := by
        rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun u hu ↦ ?_
        by_cases hfu : f u < γ - ε
        · simp only [hfu, ↓reduceIte]; have h1 : ∀ᶠ s in 𝓝[<] u, s ∈ Icc 0 T :=
            Filter.mem_of_superset (Ioo_mem_nhdsLT hu.1) fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans hu.2⟩
          have hf_left : Tendsto f (𝓝[<] u) (𝓝 (f u)) :=
            (hf_cont.continuousWithinAt ⟨hu.1.le, hu.2⟩).mono_left
              (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr h1))
          obtain ⟨s, ⟨hs_mem, hfs⟩, hcnt_eq⟩ := ((h1.and (hf_left (Iio_mem_nhds
            (show f u < γ - ε + ε / 3 by linarith)))).and (hleft_eq k u hu.1)).exists
          have hdist_u := hk_unif s hs_mem; rw [Real.dist_eq, abs_sub_comm, abs_lt] at hdist_u
          rw [Real.dist_eq, abs_lt] at hk_cap
          have hlt_nat : L_k k u < cap_k k := Nat.cast_lt (α := ℝ).mp
            ((div_lt_div_iff_of_pos_right hk_pos).mp (by
              rw [hcnt_eq]; have hfs' : f s < γ - ε + ε / 3 := hfs; linarith [hdist_u.2, hk_cap.1]))
          dsimp only [H]; simp only [hlt_nat, ↓reduceIte, le_rfl]
        · simp only [hfu, ↓reduceIte]; exact (hH_bd k u).1
      rw [restrict_Ioc_eq_restrict_Icc] at hIoc
      filter_upwards [hIoc, hf_ae] with u hu hf_eq; dsimp only [g_q]; rwa [← hf_eq]
    filter_upwards [l1_subseq_lim_eq_ae hw_m hw_mem H
      (fun k ↦ (hH_meas k).aestronglyMeasurable) hH_bd hw_lim hg_q_m hg_q_bd hg_le, hf_ae]
      with u hu hf_eq; dsimp only [g_q] at hu; rwa [hf_eq]
  filter_upwards [ae_all_iff.mpr hr_ae] with u hu; refine ⟨?_, (hw_mem u).2⟩
  by_cases hfu : f u < γ
  · simp only [hfu, ↓reduceIte]; obtain ⟨q, _⟩ := exists_nat_one_div_lt (sub_pos.mpr hfu)
    simpa only [show f u < γ - 1 / ((q : ℝ) + 1) by linarith, ↓reduceIte] using hu q
  · simp only [hfu, ↓reduceIte]; exact (hw_mem u).1

/-- Riemann–Stieltjes non-promoted emptiness lower-envelope lemma (`\label{eq:nu-weak}`). -/
theorem subseq_nonProm_w2_env {T : ℝ} (hT : 0 ≤ T) {R_k Q_k : ℕ → ℝ → ℝ} {R_lim η d w₂ : ℝ → ℝ}
    (hRk_mono : ∀ k, MonotoneOn (R_k k) (Icc 0 T))
    (hQ_zero_on_jump : ∀ k a b, 0 ≤ a → a ≤ b → b ≤ T → 0 < R_k k b - R_k k a →
      ∃ u ∈ Ioc a b, Q_k k u = 0)
    (hR_pt : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ R_k k t) atTop (𝓝 (R_lim t)))
    (hη_cont : ContinuousOn η (Icc 0 T)) (hη_nn : ∀ t ∈ Icc 0 T, 0 ≤ η t)
    (hQ_unif : TendstoUniformlyOn Q_k η atTop (Icc 0 T))
    (hd_m : Measurable d) (hd_nn : ∀ u, 0 ≤ d u) (hd_int : IntegrableOn d (Ioc 0 T) volume)
    (hw₂_m : Measurable w₂) (hw₂_mem : ∀ u, w₂ u ∈ Icc 0 1) (hw₂_zero : ∀ u, d u = 0 → w₂ u = 1)
    (hR_inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → R_lim b - R_lim a = ∫ u in Ioc a b, (1 - w₂ u) * d u) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if 0 < η u then (1 : ℝ) else 0) ≤ w₂ u ∧ w₂ u ≤ 1 := by
  have h1mw₂d_int : IntegrableOn (fun u ↦ (1 - w₂ u) * d u) (Ioc 0 T) volume :=
    integrableOn_mul_unit (measurable_const.sub hw₂_m)
      (fun u ↦ ⟨sub_nonneg.mpr (hw₂_mem u).2, sub_le_self _ (hw₂_mem u).1⟩) hd_m hd_nn hd_int
  obtain ⟨M_η, hM_η⟩ := isCompact_Icc.bddAbove_image hη_cont
  have hprod_int : IntegrableOn (fun u ↦ η u * ((1 - w₂ u) * d u)) (Ioc 0 T) volume := by
    refine (h1mw₂d_int.const_mul (max M_η 0)).mono'
      (((hη_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self).mul
        h1mw₂d_int.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    have hu_Icc : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
    have h1m : 0 ≤ (1 - w₂ u) * d u := mul_nonneg (sub_nonneg.mpr (hw₂_mem u).2) (hd_nn u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn u hu_Icc), abs_of_nonneg h1m]
    exact mul_le_mul_of_nonneg_right ((hM_η ⟨u, hu_Icc, rfl⟩).trans (le_max_left _ _)) h1m
  have hint_le_eps : ∀ ε > 0, ∫ u in Ioc 0 T, η u * ((1 - w₂ u) * d u) ≤ ε := fun ε hε ↦ by
    rcases eq_or_lt_of_le hT with rfl | _
    · simp [hε.le]
    · have hR_tot_nn : 0 ≤ R_lim T - R_lim 0 := by
        rw [hR_inc 0 T le_rfl hT le_rfl]; exact setIntegral_nonneg measurableSet_Ioc
          fun u _ ↦ mul_nonneg (sub_nonneg.mpr (hw₂_mem u).2) (hd_nn u)
      let M_R : ℝ := (R_lim T - R_lim 0) + 1; have hMR_pos : 0 < M_R := by dsimp [M_R]; linarith
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous hη_cont) (ε / (3 * M_R)) (by positivity)
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (T / δ)
      let m : ℕ := m₀ + 1; have hm_pos : (0 : ℝ) < m := by positivity
      have hstep_lt : T / (m : ℝ) < δ := by
        rw [div_lt_iff₀ hm_pos]; dsimp only [m]; push_cast; linarith [(div_lt_iff₀ hδ).mp hm₀]
      let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / (m : ℝ)
      have hs_mem {j : ℕ} (hj : j ≤ m) : s j ∈ Icc 0 T :=
        ⟨by dsimp only [s]; positivity, (div_le_iff₀ hm_pos).mpr
          ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hT).trans_eq (mul_comm _ _))⟩
      have hs_le {j : ℕ} : s j ≤ s (j + 1) := by dsimp only [s]; gcongr; exact_mod_cast j.le_succ
      have hmesh {j : ℕ} : s (j + 1) - s j = T / (m : ℝ) := by dsimp only [s]; push_cast; ring
      have hsm : s m = T := by dsimp only [s]; rw [mul_div_cancel_left₀ _ hm_pos.ne']
      have hs0 : s 0 = 0 := by simp [s]
      have hpart_int : ∀ j ≤ m, (∫ u in Ioc 0 (s j), η u * ((1 - w₂ u) * d u)) =
          ∑ i ∈ Finset.range j, ∫ u in Ioc (s i) (s (i + 1)), η u * ((1 - w₂ u) * d u) := by
        intro j hj; induction j with | zero => simp [s] | succ j ih =>
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj),
            ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hprod_int.mono_set (Ioc_subset_Ioc_right (hs_mem (Nat.le_of_succ_le hj)).2))
              (hprod_int.mono_set (Ioc_subset_Ioc (hs_mem (Nat.le_of_succ_le hj)).1 (hs_mem hj).2)),
            Ioc_union_Ioc_eq_Ioc (hs_mem (Nat.le_of_succ_le hj)).1 hs_le]
      have hcell_le (j : ℕ) (hj : j < m) :
          (∫ u in Ioc (s j) (s (j + 1)), η u * ((1 - w₂ u) * d u)) ≤
            (η (s (j + 1)) + ε / (3 * M_R)) * (R_lim (s (j + 1)) - R_lim (s j)) := by
        have hj1 : j + 1 ≤ m := Nat.succ_le_of_lt hj
        have hsub : Ioc (s j) (s (j + 1)) ⊆ Ioc 0 T :=
          Ioc_subset_Ioc (hs_mem hj.le).1 (hs_mem hj1).2
        rw [hR_inc (s j) (s (j + 1)) (hs_mem hj.le).1 hs_le (hs_mem hj1).2, ← integral_const_mul]
        refine setIntegral_mono_on (hprod_int.mono_set hsub)
          ((h1mw₂d_int.mono_set hsub).const_mul _) measurableSet_Ioc fun u hu ↦ ?_
        have hd := huc u ⟨(hs_mem hj.le).1.trans hu.1.le, hu.2.trans (hs_mem hj1).2⟩ (s (j + 1))
          (hs_mem hj1) (by rw [Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1, @hmesh j])
        rw [Real.dist_eq] at hd; exact mul_le_mul_of_nonneg_right
          (by linarith [(le_abs_self (η u - η (s (j + 1)))).trans hd.le])
          (mul_nonneg (sub_nonneg.mpr (hw₂_mem u).2) (hd_nn u))
      have hsum_k_lim : ∀ n ≤ m, Tendsto
          (fun k ↦ ∑ j ∈ Finset.range n, η (s (j + 1)) * (R_k k (s (j + 1)) - R_k k (s j))) atTop
          (𝓝 (∑ j ∈ Finset.range n, η (s (j + 1)) * (R_lim (s (j + 1)) - R_lim (s j)))) := by
        intro n hn; induction n with | zero => simp | succ n ih =>
          simp_rw [Finset.sum_range_succ]; exact (ih (Nat.le_of_succ_le hn)).add
            (((hR_pt _ (hs_mem hn)).sub (hR_pt _ (hs_mem (Nat.le_of_succ_le hn)))).const_mul _)
      have hsum_lim_le : ∑ j ∈ Finset.range m, η (s (j + 1)) * (R_lim (s (j + 1)) - R_lim (s j)) ≤
          (2 * (ε / (3 * M_R))) * (R_lim T - R_lim 0) := by
        refine le_of_tendsto_of_tendsto (hsum_k_lim m le_rfl)
          (((hR_pt T (right_mem_Icc.mpr hT)).sub (hR_pt 0 (left_mem_Icc.mpr hT))).const_mul _) ?_
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hQ_unif) (ε / (3 * M_R)) (by positivity)]
          with k hk_Q
        have htel_k : ∑ j ∈ Finset.range m, (R_k k (s (j + 1)) - R_k k (s j)) =
            R_k k T - R_k k 0 := by
          simpa only [hsm, hs0] using Finset.sum_range_sub (fun j ↦ R_k k (s j)) m
        refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (by rw [← Finset.mul_sum, htel_k])
        have hj_lt := Finset.mem_range.mp hj; have hj1 : j + 1 ≤ m := Nat.succ_le_of_lt hj_lt
        have hdiff_nn := sub_nonneg.mpr (hRk_mono k (hs_mem hj_lt.le) (hs_mem hj1) hs_le)
        rcases eq_or_lt_of_le hdiff_nn with hzero | hpos
        · rw [← hzero, mul_zero, mul_zero]
        · obtain ⟨u, hu_ab, hQu⟩ :=
            hQ_zero_on_jump k (s j) (s (j + 1)) (hs_mem hj_lt.le).1 hs_le (hs_mem hj1).2 hpos
          have hu_mem : u ∈ Icc 0 T :=
            ⟨(hs_mem hj_lt.le).1.trans hu_ab.1.le, hu_ab.2.trans (hs_mem hj1).2⟩
          have hd_Q := hk_Q u hu_mem
          rw [Real.dist_eq, hQu, sub_zero, abs_of_nonneg (hη_nn u hu_mem)] at hd_Q
          have hd_η := huc (s (j + 1)) (hs_mem hj1) u hu_mem (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ab.2)]; linarith [hu_ab.1, @hmesh j])
          rw [Real.dist_eq] at hd_η; exact mul_le_mul_of_nonneg_right
            (by linarith [(le_abs_self (η (s (j + 1)) - η u)).trans hd_η.le, hd_Q.le]) hdiff_nn
      have htel_lim : ∑ j ∈ Finset.range m, (R_lim (s (j + 1)) - R_lim (s j)) = R_lim T - R_lim 0 :=
        by simpa only [hsm, hs0] using Finset.sum_range_sub (fun j ↦ R_lim (s j)) m
      calc ∫ u in Ioc 0 T, η u * ((1 - w₂ u) * d u)
          ≤ ∑ j ∈ Finset.range m,
              (η (s (j + 1)) + ε / (3 * M_R)) * (R_lim (s (j + 1)) - R_lim (s j)) := by
            rw [show (∫ u in Ioc 0 T, η u * ((1 - w₂ u) * d u)) = _ by
              simpa [hsm] using hpart_int m le_rfl]
            exact Finset.sum_le_sum fun j hj ↦ hcell_le j (Finset.mem_range.mp hj)
        _ = (∑ j ∈ Finset.range m, η (s (j + 1)) * (R_lim (s (j + 1)) - R_lim (s j))) +
              (ε / (3 * M_R)) * (R_lim T - R_lim 0) := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, htel_lim]
        _ ≤ ε * ((R_lim T - R_lim 0) / M_R) := by
            have : (2 * (ε / (3 * M_R))) * (R_lim T - R_lim 0) + (ε / (3 * M_R)) *
                (R_lim T - R_lim 0) = ε * ((R_lim T - R_lim 0) / M_R) := by field_simp; ring
            linarith [hsum_lim_le]
        _ ≤ ε := (mul_le_mul_of_nonneg_left
            ((div_le_one hMR_pos).mpr (by dsimp only [M_R]; linarith)) hε.le).trans_eq (mul_one ε)
  have hint_zero : ∫ u in Ioc 0 T, η u * ((1 - w₂ u) * d u) = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hint_le_eps ε hε)
      (setIntegral_nonneg measurableSet_Ioc fun u hu ↦ mul_nonneg (hη_nn u (Ioc_subset_Icc_self hu))
        (mul_nonneg (sub_nonneg.mpr (hw₂_mem u).2) (hd_nn u)))
  have hae_zero : (fun u ↦ η u * ((1 - w₂ u) * d u)) =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
      mul_nonneg (hη_nn u (Ioc_subset_Icc_self hu))
        (mul_nonneg (sub_nonneg.mpr (hw₂_mem u).2) (hd_nn u))) hprod_int).mp hint_zero
  rw [← restrict_Ioc_eq_restrict_Icc]; filter_upwards [hae_zero] with u hu
  refine ⟨?_, (hw₂_mem u).2⟩; by_cases hηu : 0 < η u
  · simp only [hηu, ↓reduceIte]; by_cases hdu : d u = 0
    · rw [hw₂_zero u hdu]
    · change η u * ((1 - w₂ u) * d u) = 0 at hu; rcases mul_eq_zero.mp hu with h1 | h2
      · exact absurd h1 hηu.ne'
      · exact (mul_eq_zero.mp h2).elim (fun _ ↦ by linarith) (fun h4 ↦ absurd h4 hdu)
  · simp only [hηu, ↓reduceIte]; exact (hw₂_mem u).1

end Papers.arxiv_2511_07650
