module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MultiAgentHJB
public import Papers.arxiv_2503_16039.PredictableVerification

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Predictable.Measure

/-!
# Multi-Agent Verification Theorem, Attainment, and Uniqueness

Section 2.3 (`Theorem 2.9`, `main.tex` L431–527) of
arXiv:2503.16039v4 (Bank & Sedrakjan):

* Truncation extension of `PredictableVerification` to unbounded power-law lower bounds and
  `L^p(ν)` jump majorants (`integral_predictableExpLevy_le_of_nonneg_rpow_lower`,
  `integral_predictableExpLevy_le_of_nonpos_rpow_lower`).
* Exponential Lévy decomposition of multi-agent CRRA relative utility
  (`multiAgentRelUtility_ae_eq_expLevy`).
* Verification upper bound (`multiAgentObjective_integrable_and_le_valueFn`), optimal best-response
  attainment (`multiAgentObjective_bestResponse_eq_valueFn`), a.e. uniqueness
  (`multiAgentObjective_eq_valueFn_imp_ae_eq_bestResponse`), and combined theorem
  `multiAgentVerification`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

/-! ### 1. Unbounded Jump-Majorant Verification Bounds -/

section RpowLowerVerification

private lemma measurable_piecewise_finset_pv {X E : Type*} [MeasurableSpace E]
    [mX : MeasurableSpace X] {S : Finset ℝ} {ζ : E → ℝ} (hζ : Measurable ζ)
    (hζS : ∀ e, ζ e ∈ S) (proj : X → E) (hp : Measurable proj)
    {F : ℝ → X → ℝ} (hF : ∀ z ∈ S, Measurable (F z)) : Measurable fun x ↦ F (ζ (proj x)) x := by
  classical
  rw [show (fun x ↦ F (ζ (proj x)) x) = fun x ↦ ∑ z : ↥S,
      ({x' : X | ζ (proj x') = z.1}.indicator (F z.1) x) from funext fun x ↦ by
    rw [Finset.sum_eq_single ⟨ζ (proj x), hζS (proj x)⟩]
    · simp
    · exact fun z _ hz ↦ Set.indicator_of_notMem (s := {x' : X | ζ (proj x') = z.1})
        (fun h ↦ hz (Subtype.ext h.symm)) _
    · exact fun h ↦ absurd (Finset.mem_univ _) h]
  exact Finset.measurable_sum Finset.univ fun z _ ↦
    (hF z.1 z.2).indicator ((hζ.comp hp) (measurableSet_singleton z.1))

private lemma measurable_jump_kernel_comp {E : Type*} [MeasurableSpace E] {ζ : E → ℝ}
    (hζ_meas : Measurable ζ) {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S) {G : ℝ → ℝ → E → ℝ}
    (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z))) (ψ : ℝ → ℝ) :
    Measurable fun e ↦ G (ζ e) (ψ (ζ e)) e :=
  measurable_piecewise_finset_pv hζ_meas hζS id measurable_id
    (F := fun z e ↦ G z (ψ z) e) fun z hz ↦
      (hG_meas z hz).comp (measurable_const.prodMk measurable_id)

private lemma measurable_jump_kernel_pred_omega {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ} {ζ : E → ℝ} (hζ_meas : Measurable ζ)
    {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S) {G : ℝ → ℝ → E → ℝ}
    (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ} (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (ω : Ω) :
    Measurable fun p : ℝ≥0 × E ↦ G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2 := by
  have hφ_amb : Measurable φ_hat :=
    hφ_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl
  exact measurable_piecewise_finset_pv hζ_meas hζS Prod.snd measurable_snd
    (F := fun z (p : ℝ≥0 × E) ↦ G z (φ_hat ((p.1, ω), z)) p.2) fun z hz ↦
      (hG_meas z hz).comp (((hφ_amb.comp ((measurable_fst.prodMk measurable_const).prodMk
        measurable_const))).prodMk measurable_snd)

private lemma prod_mul_le_sum_rpow_succ {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ k, 0 ≤ a k) {b : ℝ} (hb : 0 ≤ b) :
    (∏ k : ι, a k) * b ≤ (∑ k : ι, (a k) ^ (Fintype.card ι + 1)) + b ^ (Fintype.card ι + 1) := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' hne a
    let c : ℝ := max (Finset.univ.sup' hne a) b
    have hc_b : b ≤ c := le_max_right _ _
    have hc_a (k : ι) : a k ≤ c :=
      (Finset.le_sup' a (Finset.mem_univ k)).trans (le_max_left _ _)
    have hc0 : 0 ≤ c := hb.trans hc_b
    have hprod : (∏ k : ι, a k) * b ≤ c ^ (Fintype.card ι + 1) := by
      calc (∏ k : ι, a k) * b
          ≤ (∏ _k : ι, c) * c :=
            mul_le_mul (Finset.prod_le_prod₀ (fun k _ ↦ ha k) fun k _ ↦ hc_a k) hc_b hb
              (Finset.prod_nonneg fun _ _ ↦ hc0)
        _ = c ^ Fintype.card ι * c := by rw [Finset.prod_const, Finset.card_univ]
        _ = c ^ (Fintype.card ι + 1) := (pow_succ c _).symm
    refine hprod.trans ?_
    rcases le_total (Finset.univ.sup' hne a) b with hle | hle
    · rw [show c = b from max_eq_right hle]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ pow_nonneg (ha k) _)
    · rw [show c = a k₀ from (max_eq_left hle).trans hk₀]
      exact (Finset.single_le_sum (fun k _ ↦ pow_nonneg (ha k) _)
        (Finset.mem_univ k₀)).trans (le_add_of_nonneg_right (pow_nonneg hb _))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcard : Fintype.card ι = 0 := by rw [← Finset.card_univ, hne, Finset.card_empty]
    simp [hne, hcard]

private lemma tendsto_measure_real_gt {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] {f : E → ℝ} (hf_meas : Measurable f) :
    Tendsto (fun k : ℕ ↦ ν.real {e | (k : ℝ) < f e}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦
      ∫ e, ({e : E | (k : ℝ) < f e} : Set E).indicator (fun _ ↦ (1 : ℝ)) e ∂ν)
      atTop (𝓝 (∫ _e : E, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun k ↦ ?_)
      (integrable_const 1) (fun k ↦ .of_forall fun e ↦ ?_) (.of_forall fun e ↦ ?_)
    · exact ((measurable_const.indicator
        (hf_meas measurableSet_Ioi)).stronglyMeasurable.aestronglyMeasurable)
    · rw [Real.norm_eq_abs]; by_cases he : (k : ℝ) < f e <;> simp [he]
    · obtain ⟨N, hN⟩ := exists_nat_gt (f e)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hnot : ¬((k : ℝ) < f e) := not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hk))
      simp [hnot]
  rw [integral_zero] at h0
  refine h0.congr fun k ↦ ?_
  rw [show ({e : E | (k : ℝ) < f e} : Set E) = f ⁻¹' Set.Ioi (k : ℝ) from rfl,
    integral_indicator (hf_meas measurableSet_Ioi), setIntegral_const, smul_eq_mul, mul_one]

private lemma tendsto_setIntegral_gt {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {f M : E → ℝ} (hf_meas : Measurable f) (hM_int : Integrable M ν) (hM_nn : ∀ e, 0 ≤ M e) :
    Tendsto (fun k : ℕ ↦ ∫ e in {e | (k : ℝ) < f e}, M e ∂ν) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦
      ∫ e, ({e : E | (k : ℝ) < f e} : Set E).indicator M e ∂ν)
      atTop (𝓝 (∫ _e : E, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence M (fun k ↦ ?_)
      hM_int (fun k ↦ .of_forall fun e ↦ ?_) (.of_forall fun e ↦ ?_)
    · exact (hM_int.aestronglyMeasurable.indicator (hf_meas measurableSet_Ioi))
    · rw [Real.norm_eq_abs]; by_cases he : (k : ℝ) < f e
      · simp [he, abs_of_nonneg (hM_nn e)]
      · simpa [he] using hM_nn e
    · obtain ⟨N, hN⟩ := exists_nat_gt (f e)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hnot : ¬((k : ℝ) < f e) := not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hk))
      simp [hnot]
  rw [integral_zero] at h0
  refine h0.congr fun k ↦ ?_
  rw [show ({e : E | (k : ℝ) < f e} : Set E) = f ⁻¹' Set.Ioi (k : ℝ) from rfl,
    integral_indicator (hf_meas measurableSet_Ioi)]

private lemma log_abs_le_of_rpow_bounds {c_lo q_lo f m x : ℝ} (hc_lo : 0 < c_lo)
    (hq_lo : 0 ≤ q_lo) (hf1 : 1 ≤ f) (hm1 : 1 ≤ m) (hlo : c_lo * f ^ (-q_lo) ≤ x) (hhi : x ≤ m) :
    |Real.log x| ≤ |Real.log c_lo| + q_lo * f + m := by
  have hx_pos : 0 < x :=
    (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le hf1) _)).trans_le hlo
  have hlog_f : Real.log f ≤ f := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hf1)).trans
    (by linarith)
  have hlog_m : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm1)).trans
    (by linarith)
  by_cases h1 : x < 1
  · rw [abs_of_neg (Real.log_neg hx_pos h1)]
    have hlog_lo : Real.log (c_lo * f ^ (-q_lo)) ≤ Real.log x :=
      Real.log_le_log (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le hf1) _)) hlo
    rw [Real.log_mul hc_lo.ne' (Real.rpow_pos_of_pos (zero_lt_one.trans_le hf1) _).ne',
      Real.log_rpow (zero_lt_one.trans_le hf1)] at hlog_lo
    have h1' : -Real.log c_lo ≤ |Real.log c_lo| := neg_le_abs _
    have h2' : q_lo * Real.log f ≤ q_lo * f := mul_le_mul_of_nonneg_left hlog_f hq_lo
    linarith [zero_le_one.trans hm1]
  · rw [abs_of_nonneg (Real.log_nonneg (not_lt.mp h1))]
    have hlog_hi : Real.log x ≤ Real.log m := Real.log_le_log hx_pos hhi
    have h0 : 0 ≤ |Real.log c_lo| + q_lo * f :=
      add_nonneg (abs_nonneg _) (mul_nonneg hq_lo (zero_le_one.trans hf1))
    linarith

private lemma setIntegral_Ioc_continuousOn_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {l0 u0 : ℝ} (hlu0 : l0 ≤ u0) {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ0_mem : ∀ s ≤ T, ∀ ω, φ_hat ((s, ω), 0) ∈ Set.Icc l0 u0) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc l0 u0)) (ω : Ω) :
    IntegrableOn (fun s ↦ f (φ_hat ((s, ω), 0))) (Set.Ioc 0 T) nnvolume := by
  let fc (x : ℝ) := f (clampIcc l0 u0 x)
  have hfc_cont : Continuous fc :=
    hf_cont.comp_continuous (continuous_clampIcc l0 u0) (clampIcc_mem hlu0)
  obtain ⟨x_max, -, hx_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu0) hf_cont.abs
  have hfc_bd (x : ℝ) : |fc x| ≤ |f x_max| := hx_max (clampIcc_mem hlu0 x)
  have hφ_amb : Measurable φ_hat :=
    hφ_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl
  have hm_s : Measurable fun s : ℝ≥0 ↦ fc (φ_hat ((s, ω), 0)) :=
    hfc_cont.measurable.comp (hφ_amb.comp ((measurable_id.prodMk measurable_const).prodMk
      measurable_const))
  have hint_fc := integrableOn_Ioc_bound hm_s (fun s ↦ hfc_bd (φ_hat ((s, ω), 0))) 0 T
  exact hint_fc.congr_fun (fun s hs ↦ by
    dsimp only [fc]; rw [clampIcc_eq_self (hφ0_mem s hs.2 ω)]) measurableSet_Ioc

private lemma rpow_lower_gk_props {E : Type*} [MeasurableSpace E] {ν : Measure E} {S : Finset ℝ}
    {l u : ℝ → ℝ} {G : ℝ → ℝ → E → ℝ} {c_lo q_lo : ℝ} (hc_lo : 0 < c_lo) (hq_lo : 0 ≤ q_lo)
    {f_maj M_maj : E → ℝ} (hf_ge : ∀ e, 1 ≤ f_maj e) (hM_ge : ∀ e, 1 ≤ M_maj e) {Bad : Set E}
    (hBad_null : ν Bad = 0)
    (hGood : ∀ e ∉ Bad, ∀ z ∈ S,
      (∀ φ ∈ Set.Icc (l z) (u z), c_lo * (f_maj e) ^ (-q_lo) ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
      ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z)))
    {k : ℕ} (hk : 1 ≤ k) :
    let G_k : ℝ → ℝ → E → ℝ := fun z φ e ↦ if f_maj e ≤ (k : ℝ) then G z φ e else 1
    let δ_k : ℝ := min 1 (c_lo * (k : ℝ) ^ (-q_lo))
    0 < δ_k ∧ ∀ z ∈ S, ∀ᵐ e ∂ν,
      (∀ φ ∈ Set.Icc (l z) (u z), δ_k ≤ G_k z φ e ∧ G_k z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ G_k z φ e) (Set.Icc (l z) (u z)) := by
  intro G_k δ_k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨lt_min one_pos (mul_pos hc_lo (Real.rpow_pos_of_pos hk_pos _)), fun z hz ↦ ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hBad_null] with e he
  have hGe := hGood e he z hz
  by_cases hfk : f_maj e ≤ (k : ℝ)
  · refine ⟨fun φ hφ ↦ ⟨?_, ?_⟩, ?_⟩
    · dsimp only [G_k]; simp only [hfk, ↓reduceIte]
      have hrp := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hf_ge e)) hfk
        (neg_nonpos.mpr hq_lo)
      exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hrp hc_lo.le).trans (hGe.1 φ hφ).1)
    · simpa only [G_k, hfk, ↓reduceIte] using (hGe.1 φ hφ).2
    · simpa only [G_k, hfk, ↓reduceIte] using hGe.2
  · exact ⟨fun _ _ ↦ by simpa only [G_k, hfk, ↓reduceIte] using ⟨min_le_left _ _, hM_ge e⟩,
      by simpa only [G_k, hfk, ↓reduceIte] using continuousOn_const⟩

private lemma rpow_lower_drift_split {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S)
    {l u : ℝ → ℝ} {G : ℝ → ℝ → E → ℝ} (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {c_lo q_lo : ℝ} (hc_lo : 0 < c_lo) {f_maj M_maj : E → ℝ} (hf_meas : Measurable f_maj)
    (hf_ge : ∀ e, 1 ≤ f_maj e) (hM_ge : ∀ e, 1 ≤ M_maj e) (hM_int : Integrable M_maj ν)
    {Bad : Set E} (hBad_null : ν Bad = 0)
    (hGood : ∀ e ∉ Bad, ∀ z ∈ S,
      (∀ φ ∈ Set.Icc (l z) (u z), c_lo * (f_maj e) ^ (-q_lo) ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
      ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z)))
    (k : ℕ) (ψ : ℝ → ℝ) (hψ : ∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) :
    let G_k : ℝ → ℝ → E → ℝ := fun z φ e ↦ if f_maj e ≤ (k : ℝ) then G z φ e else 1
    let A_k : Set E := {e | (k : ℝ) < f_maj e}
    0 ≤ ∫ e in A_k, G (ζ e) (ψ (ζ e)) e ∂ν ∧
      |∫ e in A_k, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν| ≤ ∫ e in A_k, M_maj e ∂ν ∧
      ∫ e, (G_k (ζ e) (ψ (ζ e)) e - 1) ∂ν =
        ∫ e, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν - ∫ e in A_k, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν ∧
      ∫ e in A_k, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν =
        (∫ e in A_k, G (ζ e) (ψ (ζ e)) e ∂ν) - ν.real A_k := by
  intro G_k A_k
  have hGk_meas (z : ℝ) (hz : z ∈ S) : Measurable (Function.uncurry (G_k z)) :=
    Measurable.ite ((hf_meas.comp measurable_snd) measurableSet_Iic) (hG_meas z hz) measurable_const
  have hG_ae : ∀ᵐ e ∂ν, 0 ≤ G (ζ e) (ψ (ζ e)) e ∧ G (ζ e) (ψ (ζ e)) e ≤ M_maj e := by
    filter_upwards [compl_mem_ae_iff.mpr hBad_null] with e he
    obtain ⟨hlo, hhi⟩ := (hGood e he (ζ e) (hζS e)).1 _ (hψ _ (hζS e))
    exact ⟨(mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf_ge e)) _)).le.trans hlo,
      hhi⟩
  have hG_int : Integrable (fun e ↦ G (ζ e) (ψ (ζ e)) e) ν := hM_int.mono'
    (measurable_jump_kernel_comp hζ_meas hζS hG_meas ψ).stronglyMeasurable.aestronglyMeasurable
    (hG_ae.mono fun e ⟨h0, hM⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact hM)
  have hGsub_int : Integrable (fun e ↦ G (ζ e) (ψ (ζ e)) e - 1) ν :=
    hG_int.sub (integrable_const 1)
  have hGk_int : Integrable (fun e ↦ G_k (ζ e) (ψ (ζ e)) e - 1) ν :=
    (hM_int.add (integrable_const 1)).mono'
      ((measurable_jump_kernel_comp hζ_meas hζS hGk_meas ψ).sub
        measurable_const).stronglyMeasurable.aestronglyMeasurable
      (hG_ae.mono fun e ⟨h0, hM⟩ ↦ by
        by_cases hfk : f_maj e ≤ (k : ℝ)
        · simp only [G_k, hfk, ↓reduceIte, Real.norm_eq_abs, Pi.add_apply]
          rw [abs_le]; exact ⟨by linarith [hM_ge e], by linarith⟩
        · simp only [G_k, hfk, ↓reduceIte, sub_self, norm_zero, Pi.add_apply]
          linarith [hM_ge e])
  have hAk_meas : MeasurableSet A_k := hf_meas measurableSet_Ioi
  have hdiff_eq : (fun e ↦ (G (ζ e) (ψ (ζ e)) e - 1) - (G_k (ζ e) (ψ (ζ e)) e - 1)) =
      A_k.indicator (fun e ↦ G (ζ e) (ψ (ζ e)) e - 1) := by
    ext e; by_cases hfk : f_maj e ≤ (k : ℝ)
    · simp only [G_k, hfk, ↓reduceIte, Set.indicator_of_notMem (s := A_k) (not_lt.mpr hfk)]; ring
    · simp only [G_k, hfk, ↓reduceIte, Set.indicator_of_mem (s := A_k) (not_le.mp hfk)]; ring
  refine ⟨setIntegral_nonneg_ae hAk_meas (hG_ae.mono fun _ h _ ↦ h.1),
    (norm_integral_le_integral_norm _).trans (integral_mono_ae hGsub_int.integrableOn.norm
      hM_int.integrableOn (ae_restrict_of_ae hG_ae |>.mono fun e ⟨h0, hM⟩ ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hM_ge e], by linarith⟩)),
    ?_, ?_⟩
  · have hsub := integral_sub hGsub_int hGk_int
    rw [hdiff_eq, integral_indicator hAk_meas] at hsub; linarith
  · rw [integral_sub hG_int.integrableOn (integrable_const (1 : ℝ)).integrableOn,
      setIntegral_const, smul_eq_mul, mul_one]

private lemma tendsto_rpow_lower_poisson_log {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {ζ : E → ℝ} (hζ_meas : Measurable ζ)
    {S : Finset ℝ} (hζS : ∀ e, ζ e ∈ S) {l u : ℝ → ℝ} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ_mem : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z))
    {G : ℝ → ℝ → E → ℝ} (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {c_lo q_lo : ℝ} (hc_lo : 0 < c_lo) (hq_lo : 0 ≤ q_lo) {f_maj M_maj : E → ℝ}
    (hf_meas : Measurable f_maj) (hf_ge : ∀ e, 1 ≤ f_maj e) (hM_ge : ∀ e, 1 ≤ M_maj e)
    {Bad : Set E}
    (hGood : ∀ e ∉ Bad, ∀ z ∈ S,
      (∀ φ ∈ Set.Icc (l z) (u z), c_lo * (f_maj e) ^ (-q_lo) ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
      ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z)))
    {N : Measure (ℝ≥0 × E)}
    (hLω : IntegrableOn (fun p : ℝ≥0 × E ↦ |Real.log c_lo| + q_lo * f_maj p.2 + M_maj p.2)
      (Set.Ioc 0 T ×ˢ Set.univ) N) (hBadω : N (Set.Ioc 0 T ×ˢ Bad) = 0) (ω : Ω) :
    let G_k (k : ℕ) (z φ : ℝ) (e : E) : ℝ := if f_maj e ≤ (k : ℝ) then G z φ e else 1
    Tendsto (fun k ↦ ∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        Real.log (G_k (k + 1) (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂N) atTop
      (𝓝 (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂N)) := by
  intro G_k
  have hae_not : ∀ᵐ p : ℝ≥0 × E ∂(N.restrict (Set.Ioc 0 T ×ˢ Set.univ)),
      p.1 ∈ Set.Ioc 0 T ∧ p.2 ∉ Bad := by
    rw [ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
    have hnotB : ∀ᵐ p : ℝ≥0 × E ∂N, p ∉ Set.Ioc 0 T ×ˢ Bad := by
      rw [ae_iff]; convert hBadω using 2; ext p; simp [Set.mem_prod, and_assoc]
    exact hnotB.mono fun p hp hIoc ↦ ⟨hIoc.1, fun hb ↦ hp ⟨hIoc.1, hb⟩⟩
  have hGk_meas (k : ℕ) (z : ℝ) (hz : z ∈ S) : Measurable (Function.uncurry (G_k k z)) :=
    Measurable.ite ((hf_meas.comp measurable_snd) measurableSet_Iic) (hG_meas z hz) measurable_const
  refine tendsto_integral_of_dominated_convergence
    (fun p ↦ |Real.log c_lo| + q_lo * f_maj p.2 + M_maj p.2)
    (fun k ↦ (Real.measurable_log.comp (measurable_jump_kernel_pred_omega hζ_meas hζS
      (G := G_k (k + 1)) (hGk_meas (k + 1)) hφ_meas ω)).stronglyMeasurable.aestronglyMeasurable)
    hLω (fun k ↦ hae_not.mono fun p ⟨hpI, hpB⟩ ↦ ?_) (hae_not.mono fun p _ ↦ ?_)
  · rw [Real.norm_eq_abs]; by_cases hfk : f_maj p.2 ≤ ((k + 1 : ℕ) : ℝ)
    · dsimp only [G_k]; simp only [hfk, ↓reduceIte]
      obtain ⟨hlo, hhi⟩ := (hGood p.2 hpB (ζ p.2) (hζS p.2)).1 _
        (hφ_mem p.1 hpI.2 ω (ζ p.2) (hζS p.2))
      exact log_abs_le_of_rpow_bounds hc_lo hq_lo (hf_ge p.2) (hM_ge p.2) hlo hhi
    · dsimp only [G_k]; simp only [hfk, ↓reduceIte, Real.log_one, abs_zero]
      exact add_nonneg (add_nonneg (abs_nonneg _)
        (mul_nonneg hq_lo (zero_le_one.trans (hf_ge p.2)))) (zero_le_one.trans (hM_ge p.2))
  · obtain ⟨K, hK⟩ := exists_nat_ge (f_maj p.2)
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hfk : f_maj p.2 ≤ ((k + 1 : ℕ) : ℝ) := hK.trans (by exact_mod_cast (by omega : K ≤ k + 1))
    dsimp only [G_k]; simp only [hfk, ↓reduceIte]

/-- **Unbounded jump-majorant verification bound (nonnegative prefactor, `α < 1` regime)**:
extends `integral_predictableExpLevy_le_of_nonneg` to kernels `G` satisfying a power-law lower
bound `c_lo * (f_maj e) ^ (-q_lo) ≤ G z φ e ≤ M_maj e` with `1 ≤ f_maj`, `1 ≤ M_maj` in `L¹(ν)`.
-/
theorem integral_predictableExpLevy_le_of_nonneg_rpow_lower {ι Ω E : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) {N : Ω → Measure (ℝ≥0 × E)}
    {ν : Measure E} [IsFiniteMeasure ν] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_adap : ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (h_indep_BN : IndepFun (fun ω k t ↦ B k t ω) N P) (hBN_joint : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
        (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance)) (ℱ s) P)
    (T : ℝ≥0) {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ} (h0S : (0 : ℝ) ∈ S)
    (hζS : ∀ e, ζ e ∈ S) {l u : ℝ → ℝ} (hlu : ∀ z ∈ S, l z ≤ u z)
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ} (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ_mem : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z))
    (c_lin c_const : ι → ℝ) {drift0 : ℝ → ℝ}
    (hdrift0_cont : ContinuousOn drift0 (Set.Icc (l 0) (u 0)))
    {G : ℝ → ℝ → E → ℝ} (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {c_lo q_lo : ℝ} (hc_lo : 0 < c_lo) (hq_lo : 0 ≤ q_lo) {f_maj M_maj : E → ℝ}
    (hf_meas : Measurable f_maj) (hf_ge : ∀ e, 1 ≤ f_maj e) (hf_int : Integrable f_maj ν)
    (hM_meas : Measurable M_maj) (hM_ge : ∀ e, 1 ≤ M_maj e) (hM_int : Integrable M_maj ν)
    (hG_props : ∀ z ∈ S, ∀ᵐ e ∂ν,
      (∀ φ ∈ Set.Icc (l z) (u z), c_lo * (f_maj e) ^ (-q_lo) ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z)))
    {V₀ : ℝ} (hV₀ : 0 ≤ V₀) (hdrift_le : ∀ ψ : ℝ → ℝ, (∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) →
      drift0 (ψ 0) + ∫ e, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν ≤ 0) :
    Integrable (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
      (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
        (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
      Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) ∂P ≤ V₀ := by
  classical
  have := hB.isProbabilityMeasure
  let Good (e : E) := ∀ z ∈ S,
    (∀ φ ∈ Set.Icc (l z) (u z), c_lo * (f_maj e) ^ (-q_lo) ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
    ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z))
  let Bad : Set E := toMeasurable ν {e | ¬ Good e}
  have hBad_meas : MeasurableSet Bad := measurableSet_toMeasurable ν _
  have hBad_null : ν Bad = 0 :=
    (measure_toMeasurable _).trans (ae_iff.mp ((ae_ball_iff S.countable_toSet).mpr hG_props))
  have hGood_of {e : E} (he : e ∉ Bad) : Good e := by_contra fun h ↦ he (subset_toMeasurable ν _ h)
  let G_k (k : ℕ) (z φ : ℝ) (e : E) : ℝ := if f_maj e ≤ (k : ℝ) then G z φ e else 1
  let A_k (k : ℕ) : Set E := {e | (k : ℝ) < f_maj e}
  let drift0_k (k : ℕ) (φ : ℝ) : ℝ := drift0 φ - ν.real (A_k k)
  let V_target (ω : Ω) := V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0))
    ∂nnvolume) * (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
      (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
    Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
      Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))
  let V_k (k : ℕ) (ω : Ω) := V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0_k k (φ_hat ((s, ω), 0))
    ∂nnvolume) * (∏ j : ι, (hB.coord_isFilteredPreBrownianReal j).stochasticExp
      (fun s ω' ↦ c_lin j * φ_hat ((s, ω'), 0) + c_const j) T ω) *
    Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
      Real.log (G_k k (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))
  have hGk_meas (k : ℕ) (z : ℝ) (hz : z ∈ S) : Measurable (Function.uncurry (G_k k z)) :=
    Measurable.ite ((hf_meas.comp measurable_snd) measurableSet_Iic) (hG_meas z hz) measurable_const
  have hGk_res (k : ℕ) (hk : 1 ≤ k) : Integrable (V_k k) P ∧ ∫ ω, V_k k ω ∂P ≤ V₀ := by
    obtain ⟨hδk_pos, hGk_props⟩ :=
      rpow_lower_gk_props hc_lo hq_lo hf_ge hM_ge hBad_null (fun _ ↦ hGood_of) hk
    refine integral_predictableExpLevy_le_of_nonneg hB hB_cont hN hN_adap hN_indep h_indep_BN
      hBN_joint T hζ_meas h0S hζS hlu hφ_meas hφ_mem c_lin c_const (drift0 := drift0_k k)
      (hdrift0_cont.sub continuousOn_const) (hGk_meas k) hδk_pos hM_meas hM_ge hM_int hGk_props
      hV₀ fun ψ hψ ↦ ?_
    obtain ⟨hAk_nn, _, hsplit, hsub⟩ := rpow_lower_drift_split hζ_meas hζS hG_meas hc_lo hf_meas
      hf_ge hM_ge hM_int hBad_null (fun _ ↦ hGood_of) k ψ hψ
    have h0_le := hdrift_le ψ hψ; dsimp only [drift0_k]; linarith
  let L_bound (e : E) : ℝ := |Real.log c_lo| + q_lo * f_maj e + M_maj e
  have hL_int : Integrable L_bound ν :=
    ((integrable_const |Real.log c_lo|).add (hf_int.const_mul q_lo)).add hM_int
  have hae_L := ae_integrableOn_L_bound_poisson hN hN_indep (s := 0) (t := T)
    ((measurable_const.add (measurable_const.mul hf_meas)).add hM_meas) hL_int
  have hae_Bad := ae_poisson_null_of_null hN hN_indep T hBad_meas hBad_null
  have hV_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ V_k (k + 1) ω) atTop (𝓝 (V_target ω)) := by
    filter_upwards [hae_L, hae_Bad] with ω hLω hBadω
    have hdr_int := setIntegral_Ioc_continuousOn_comp T (hlu 0 h0S) hφ_meas
      (fun s hs ω' ↦ hφ_mem s hs ω' 0 h0S) hdrift0_cont ω
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
      isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    have hdr_lim : Tendsto (fun k ↦ ∫ s in Set.Ioc 0 T, drift0_k (k + 1) (φ_hat ((s, ω), 0))
        ∂nnvolume) atTop (𝓝 (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume)) := by
      have hdr_eq (k : ℕ) : ∫ s in Set.Ioc 0 T, drift0_k k (φ_hat ((s, ω), 0)) ∂nnvolume =
          (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) -
            (T : ℝ) * ν.real (A_k k) := by
        dsimp only [drift0_k]; rw [integral_sub hdr_int (integrable_const _), setIntegral_const,
          smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
      simp_rw [hdr_eq]; dsimp only [A_k]; push_cast
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul
        ((tendsto_measure_real_gt ν hf_meas).comp (tendsto_add_atTop_nat 1)))
    have hpoi_lim := tendsto_rpow_lower_poisson_log T hζ_meas hζS hφ_meas hφ_mem hG_meas hc_lo
      hq_lo hf_meas hf_ge hM_ge (fun _ ↦ hGood_of) hLω hBadω ω
    exact (((tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp hdr_lim)).mul
      tendsto_const_nhds).mul (Real.continuous_exp.tendsto _ |>.comp hpoi_lim))
  have hVk_nn (k : ℕ) (ω : Ω) : 0 ≤ V_k k ω := mul_nonneg (mul_nonneg (mul_nonneg hV₀
    (Real.exp_pos _).le) (Finset.prod_nonneg fun j _ ↦
      ((hB.coord_isFilteredPreBrownianReal j).stochasticExp_pos _ T ω).le)) (Real.exp_pos _).le
  have hV_nn (ω : Ω) : 0 ≤ V_target ω := mul_nonneg (mul_nonneg (mul_nonneg hV₀
    (Real.exp_pos _).le) (Finset.prod_nonneg fun j _ ↦
      ((hB.coord_isFilteredPreBrownianReal j).stochasticExp_pos _ T ω).le)) (Real.exp_pos _).le
  have hV_asm : AEStronglyMeasurable V_target P := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (hGk_res (k + 1) (by omega)).1.aestronglyMeasurable) hV_lim
  have hfatou : ∫⁻ ω, ‖V_target ω‖ₑ ∂P ≤ ENNReal.ofReal V₀ := calc
    ∫⁻ ω, ‖V_target ω‖ₑ ∂P = ∫⁻ ω, liminf (fun k ↦ ‖V_k (k + 1) ω‖ₑ) atTop ∂P :=
        lintegral_congr_ae ((hV_lim.mono fun ω hω ↦ hω.eNorm).mono fun ω hω ↦ hω.liminf_eq.symm)
    _ ≤ liminf (fun k ↦ ∫⁻ ω, ‖V_k (k + 1) ω‖ₑ ∂P) atTop := lintegral_liminf_le' fun k ↦
        (hGk_res (k + 1) (by omega)).1.aestronglyMeasurable.aemeasurable.eNorm
    _ ≤ ENNReal.ofReal V₀ := liminf_le_of_le (h := fun b hb ↦ by
        obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hb; refine (hk k le_rfl).trans ?_
        have hres := hGk_res (k + 1) (by omega)
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hres.1, integral_congr_ae
          (.of_forall fun ω ↦ Real.norm_of_nonneg (hVk_nn (k + 1) ω))]
        exact ENNReal.ofReal_le_ofReal hres.2)
  have hV_int : Integrable V_target P := ⟨hV_asm, hfatou.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hV_int, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff hV₀, integral_congr_ae
    (.of_forall fun ω ↦ (Real.norm_of_nonneg (hV_nn ω)).symm),
    ofReal_integral_norm_eq_lintegral_eNorm hV_int]

/-- **Unbounded jump-majorant verification bound (nonpositive prefactor, `α > 1` regime)**:
extends `integral_predictableExpLevy_le_of_nonpos` to kernels `G` satisfying a power-law lower
bound `c_lo * (f_maj e) ^ (-q_lo) ≤ G z φ e ≤ M_maj e` with `1 ≤ f_maj`, `1 ≤ M_maj` in
`L^p(ν)` for all `p > 0`. -/
theorem integral_predictableExpLevy_le_of_nonpos_rpow_lower {ι Ω E : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) {N : Ω → Measure (ℝ≥0 × E)}
    {ν : Measure E} [IsFiniteMeasure ν] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_adap : ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (h_indep_BN : IndepFun (fun ω k t ↦ B k t ω) N P) (hBN_joint : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
        (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance)) (ℱ s) P)
    (T : ℝ≥0) {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ} (h0S : (0 : ℝ) ∈ S)
    (hζS : ∀ e, ζ e ∈ S) {l u : ℝ → ℝ} (hlu : ∀ z ∈ S, l z ≤ u z)
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ} (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ_mem : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z))
    (hφ0_all : ∀ s ω, φ_hat ((s, ω), 0) ∈ Set.Icc (l 0) (u 0)) (c_lin c_const : ι → ℝ)
    {drift0 : ℝ → ℝ} (hdrift0_cont : ContinuousOn drift0 (Set.Icc (l 0) (u 0)))
    {G : ℝ → ℝ → E → ℝ} (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {c_lo q_lo : ℝ} (hc_lo : 0 < c_lo) (hq_lo : 0 ≤ q_lo) {f_maj M_maj : E → ℝ}
    (hf_meas : Measurable f_maj) (hf_ge : ∀ e, 1 ≤ f_maj e) (hf_int : Integrable f_maj ν)
    (hM_meas : Measurable M_maj) (hM_ge : ∀ e, 1 ≤ M_maj e)
    (hM_int : ∀ p : ℝ, 0 < p → Integrable (fun e ↦ (M_maj e) ^ p) ν)
    (hG_props : ∀ z ∈ S, ∀ᵐ e ∂ν,
      (∀ φ ∈ Set.Icc (l z) (u z), c_lo * (f_maj e) ^ (-q_lo) ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z)))
    {V₀ K_drift : ℝ} (hV₀ : V₀ ≤ 0) (hK : 0 ≤ K_drift)
    (hdrift_mem : ∀ ψ : ℝ → ℝ, (∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) →
      drift0 (ψ 0) + ∫ e, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν ∈ Set.Icc 0 K_drift) :
    Integrable (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
      (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
        (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
      Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) ∂P ≤ V₀ := by
  classical
  have := hB.isProbabilityMeasure
  have hM1_int : Integrable M_maj ν :=
    (hM_int 1 one_pos).congr (.of_forall fun e ↦ Real.rpow_one (M_maj e))
  have hM3_int : Integrable (fun e ↦ (M_maj e) ^ 3) ν := (hM_int 3 (by norm_num)).congr
    (.of_forall fun e ↦ by
      dsimp only; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  let Good (e : E) := ∀ z ∈ S,
    (∀ φ ∈ Set.Icc (l z) (u z), c_lo * (f_maj e) ^ (-q_lo) ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
    ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z))
  let Bad : Set E := toMeasurable ν {e | ¬ Good e}
  have hBad_meas : MeasurableSet Bad := measurableSet_toMeasurable ν _
  have hBad_null : ν Bad = 0 :=
    (measure_toMeasurable _).trans (ae_iff.mp ((ae_ball_iff S.countable_toSet).mpr hG_props))
  have hGood_of {e : E} (he : e ∉ Bad) : Good e := by_contra fun h ↦ he (subset_toMeasurable ν _ h)
  let G_k (k : ℕ) (z φ : ℝ) (e : E) : ℝ := if f_maj e ≤ (k : ℝ) then G z φ e else 1
  let A_k (k : ℕ) : Set E := {e | (k : ℝ) < f_maj e}
  let ε_k (k : ℕ) : ℝ := ∫ e in A_k k, M_maj e ∂ν
  let drift0_k (k : ℕ) (φ : ℝ) : ℝ := drift0 φ + ε_k k
  have hε_le (k : ℕ) : ε_k k ≤ ∫ e, M_maj e ∂ν :=
    setIntegral_le_integral hM1_int (.of_forall fun e ↦ zero_le_one.trans (hM_ge e))
  let H (k : ι) (s : ℝ≥0) (ω' : Ω) : ℝ := c_lin k * φ_hat ((s, ω'), 0) + c_const k
  let Kθ (k : ι) : ℝ := |c_lin k| * max |l 0| |u 0| + |c_const k|
  have hH_pred (k : ι) : IsStronglyPredictable ℱ (H k) :=
    isStronglyPredictable_lin_phi0 hφ_meas (c_lin k) (c_const k)
  have hH_bd (k : ι) (s : ℝ≥0) (ω' : Ω) : |H k s ω'| ≤ Kθ k := abs_lin_phi_le (hφ0_all s ω')
  have hH_lbi (k : ι) : LocallyBrownianIntegrable ℱ P (H k) :=
    BrownianIntegrable.locallyBrownianIntegrable ⟨hH_pred k, fun _ ↦ MemLp.of_bound
      ((hH_pred k).mono ℱ.predictable_le_prod).aestronglyMeasurable (Kθ k)
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hH_bd k p.1 p.2)⟩
  let V_target (ω : Ω) := V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0))
    ∂nnvolume) * (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H k) T ω) *
    Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
      Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))
  let V_k (k : ℕ) (ω : Ω) := V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0_k k (φ_hat ((s, ω), 0))
    ∂nnvolume) * (∏ j : ι, (hB.coord_isFilteredPreBrownianReal j).stochasticExp (H j) T ω) *
    Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
      Real.log (G_k k (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))
  have hGk_meas (k : ℕ) (z : ℝ) (hz : z ∈ S) : Measurable (Function.uncurry (G_k k z)) :=
    Measurable.ite ((hf_meas.comp measurable_snd) measurableSet_Iic) (hG_meas z hz) measurable_const
  have hGk_res (k : ℕ) (hk : 1 ≤ k) : Integrable (V_k k) P ∧ ∫ ω, V_k k ω ∂P ≤ V₀ := by
    obtain ⟨hδk_pos, hGk_props⟩ :=
      rpow_lower_gk_props hc_lo hq_lo hf_ge hM_ge hBad_null (fun _ ↦ hGood_of) hk
    let K'_drift : ℝ := K_drift + 2 * ∫ e, M_maj e ∂ν
    have hK' : 0 ≤ K'_drift :=
      add_nonneg hK (mul_nonneg (by norm_num) (integral_nonneg fun e ↦ zero_le_one.trans (hM_ge e)))
    refine integral_predictableExpLevy_le_of_nonpos hB hB_cont hN hN_adap hN_indep h_indep_BN
      hBN_joint T hζ_meas h0S hζS hlu hφ_meas hφ_mem c_lin c_const hH_lbi (drift0 := drift0_k k)
      (hdrift0_cont.add continuousOn_const) (hGk_meas k) hδk_pos hM_meas hM_ge hM3_int hGk_props
      hV₀ hK' fun ψ hψ ↦ ?_
    obtain ⟨_, habs_le, hsplit, _⟩ := rpow_lower_drift_split hζ_meas hζS hG_meas hc_lo hf_meas
      hf_ge hM_ge hM1_int hBad_null (fun _ ↦ hGood_of) k ψ hψ
    obtain ⟨h0_lo, h0_hi⟩ := hdrift_mem ψ hψ
    obtain ⟨h1_lo, h1_hi⟩ := abs_le.mp habs_le
    have hε_bound := hε_le k
    dsimp only [drift0_k, K'_drift]; rw [hsplit]; exact ⟨by linarith, by linarith⟩
  let L_bound (e : E) : ℝ := |Real.log c_lo| + q_lo * f_maj e + M_maj e
  have hL_int : Integrable L_bound ν :=
    ((integrable_const |Real.log c_lo|).add (hf_int.const_mul q_lo)).add hM1_int
  have hae_L := ae_integrableOn_L_bound_poisson hN hN_indep (s := 0) (t := T)
    ((measurable_const.add (measurable_const.mul hf_meas)).add hM_meas) hL_int
  have hae_Bad := ae_poisson_null_of_null hN hN_indep T hBad_meas hBad_null
  have hV_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ V_k (k + 1) ω) atTop (𝓝 (V_target ω)) := by
    filter_upwards [hae_L, hae_Bad] with ω hLω hBadω
    have hdr_int := setIntegral_Ioc_continuousOn_comp T (hlu 0 h0S) hφ_meas
      (fun s hs ω' ↦ hφ_mem s hs ω' 0 h0S) hdrift0_cont ω
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
      isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    have hdr_lim : Tendsto (fun k ↦ ∫ s in Set.Ioc 0 T, drift0_k (k + 1) (φ_hat ((s, ω), 0))
        ∂nnvolume) atTop (𝓝 (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume)) := by
      have hdr_eq (k : ℕ) : ∫ s in Set.Ioc 0 T, drift0_k k (φ_hat ((s, ω), 0)) ∂nnvolume =
          (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) + (T : ℝ) * ε_k k := by
        dsimp only [drift0_k]; rw [integral_add hdr_int (integrable_const _), setIntegral_const,
          smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
      simp_rw [hdr_eq]; dsimp only [ε_k, A_k]; push_cast
      have hm_lim := (tendsto_setIntegral_gt ν hf_meas hM1_int fun e ↦ zero_le_one.trans
        (hM_ge e)).comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hm_lim)
    have hpoi_lim := tendsto_rpow_lower_poisson_log T hζ_meas hζS hφ_meas hφ_mem hG_meas hc_lo
      hq_lo hf_meas hf_ge hM_ge (fun _ ↦ hGood_of) hLω hBadω ω
    exact (((tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp hdr_lim)).mul
      tendsto_const_nhds).mul (Real.continuous_exp.tendsto _ |>.comp hpoi_lim))
  obtain ⟨x_max, -, hx_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hlu 0 h0S))
    hdrift0_cont.abs
  let K_drift0 : ℝ := |drift0 x_max|
  let C_W : ℝ := (-V₀) * Real.exp ((K_drift0 + ∫ e, M_maj e ∂ν) * (T : ℝ))
  have hC_W : 0 ≤ C_W := mul_nonneg (neg_nonneg.mpr hV₀) (Real.exp_pos _).le
  let stoExp_j (j : ι) (ω : Ω) := (hB.coord_isFilteredPreBrownianReal j).stochasticExp (H j) T ω
  let B_poi (ω : Ω) := Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (M_maj p.2) ∂(N ω))
  let m : ℕ := Fintype.card ι + 1
  let W_dom (ω : Ω) : ℝ := C_W * ((∑ j : ι, (stoExp_j j ω) ^ m) + (B_poi ω) ^ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have hsto_int (j : ι) : Integrable (fun ω ↦ (stoExp_j j ω) ^ m) P := by
    have hm_rpow : (fun ω ↦ (stoExp_j j ω) ^ m) =ᵐ[P] fun ω ↦
        (hB.coord_isFilteredPreBrownianReal j).stochasticExp (fun s ω' ↦ (m : ℝ) * H j s ω') T ω *
        Real.exp (((m : ℝ) * ((m : ℝ) - 1) / 2) * itoQuadVar (H j) T ω) := by
      filter_upwards [((hB.coord_isFilteredPreBrownianReal j).stochasticExp_rpow_indist
        (hB_cont j) (hH_lbi j) (m : ℝ)).ae_eq_eval T] with ω hω
      simpa only [stoExp_j, Real.rpow_natCast] using hω
    have hKθ_nn : 0 ≤ Kθ j := add_nonneg (mul_nonneg (abs_nonneg _)
      (le_trans (abs_nonneg _) (le_max_left _ _))) (abs_nonneg _)
    have hmart_m := ((hB.coord_isFilteredPreBrownianReal j).martingale_stochasticExp_of_bdd
      (hB_cont j) ((hH_pred j).const_mul (m : ℝ)) (mul_nonneg (Nat.cast_nonneg m) hKθ_nn)
      fun s ω ↦ by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]; exact
        mul_le_mul_of_nonneg_left (hH_bd j s ω) (Nat.cast_nonneg m)).1
    have hqv_bd (ω : Ω) : itoQuadVar (H j) T ω ≤ (Kθ j) ^ 2 * (T : ℝ) := by
      rw [itoQuadVar_apply]
      have hm_s : Measurable fun s : ℝ≥0 ↦ (H j s ω) ^ 2 := (((hH_pred j).mono
        ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)).pow_const 2
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
        isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
      refine (setIntegral_mono_on (integrableOn_Ioc_bound hm_s (fun s ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (neg_le_of_abs_le (hH_bd j s ω)) (le_of_abs_le (hH_bd j s ω))) 0 T)
        (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)) measurableSet_Ioc
        fun s _ ↦ sq_le_sq' (neg_le_of_abs_le (hH_bd j s ω))
          (le_of_abs_le (hH_bd j s ω))).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal, mul_comm])
    have hm1_nn : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    let C_q := Real.exp (((m : ℝ) * ((m : ℝ) - 1) / 2) * ((Kθ j) ^ 2 * (T : ℝ)))
    have hasm : AEStronglyMeasurable (fun ω ↦ (stoExp_j j ω) ^ m) P :=
      ((((hB.coord_isFilteredPreBrownianReal j).stronglyAdapted_stochasticExp
        (hH_pred j) T).mono (ℱ.le T)).pow m).aestronglyMeasurable
    refine ((hmart_m.integrable T).const_mul C_q).mono' hasm (hm_rpow.mono fun ω hω ↦ ?_)
    dsimp only at hω
    rw [hω, Real.norm_of_nonneg (mul_nonneg
      ((hB.coord_isFilteredPreBrownianReal j).stochasticExp_pos _ T ω).le (Real.exp_pos _).le),
      mul_comm C_q]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hqv_bd ω)
      hm1_nn)) ((hB.coord_isFilteredPreBrownianReal j).stochasticExp_pos _ T ω).le
  have hBpoi_int : Integrable (fun ω ↦ (B_poi ω) ^ m) P := by
    rw [show (fun ω ↦ (B_poi ω) ^ m) = fun ω ↦ Real.exp ((m : ℝ) *
        ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (M_maj p.2) ∂(N ω)) from
      funext fun ω ↦ by dsimp only [B_poi]; rw [← Real.exp_nat_mul]]
    exact (integrable_exp_mul_setIntegral_log_poisson hN hM_meas
      (fun e ↦ zero_lt_one.trans_le (hM_ge e)) (m : ℝ) (hM_int (m : ℝ) hm_pos) T).1
  have hW_int : Integrable W_dom P :=
    ((integrable_finsetSum Finset.univ fun j _ ↦ hsto_int j).add hBpoi_int).const_mul C_W
  have hVk_bd (n : ℕ) : ∀ᵐ ω ∂P, ‖V_k (n + 1) ω‖ ≤ W_dom ω := by
    filter_upwards [hae_L, hae_Bad] with ω hLω hBadω
    have hdr_le : ∫ s in Set.Ioc 0 T, drift0_k (n + 1) (φ_hat ((s, ω), 0)) ∂nnvolume ≤
        (K_drift0 + ∫ e, M_maj e ∂ν) * (T : ℝ) := by
      have hdr_int := setIntegral_Ioc_continuousOn_comp T (hlu 0 h0S) hφ_meas
        (fun s hs ω' ↦ hφ_mem s hs ω' 0 h0S) hdrift0_cont ω
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
        isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
      refine (setIntegral_mono_on (hdr_int.add (integrable_const _)) (integrableOn_const
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top) : IntegrableOn
          (fun _ ↦ K_drift0 + ∫ e, M_maj e ∂ν) (Set.Ioc 0 T) nnvolume) measurableSet_Ioc
        fun s hs ↦ add_le_add ((le_abs_self _).trans (hx_max (hφ_mem s hs.2 ω 0 h0S)))
          (hε_le (n + 1))).trans_eq (by rw [setIntegral_const, smul_eq_mul, Measure.real_def,
        nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm])
    have hpoi_le : Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        Real.log (G_k (n + 1) (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) ≤ B_poi ω := by
      have hae_not : ∀ᵐ p : ℝ≥0 × E ∂((N ω).restrict (Set.Ioc 0 T ×ˢ Set.univ)),
          p.1 ∈ Set.Ioc 0 T ∧ p.2 ∉ Bad := by
        rw [ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
        exact (ae_iff.mpr (by convert hBadω using 2; ext p; simp [Set.mem_prod, and_assoc]) :
          ∀ᵐ p ∂(N ω), p ∉ Set.Ioc 0 T ×ˢ Bad).mono fun p hp hIoc ↦
            ⟨hIoc.1, fun hb ↦ hp ⟨hIoc.1, hb⟩⟩
      have hint_Gk : IntegrableOn (fun p : ℝ≥0 × E ↦
          Real.log (G_k (n + 1) (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2))
          (Set.Ioc 0 T ×ˢ Set.univ) (N ω) :=
        hLω.mono' (Real.measurable_log.comp (measurable_jump_kernel_pred_omega hζ_meas hζS
          (G := G_k (n + 1)) (hGk_meas (n + 1)) hφ_meas ω)).stronglyMeasurable.aestronglyMeasurable
          (hae_not.mono fun p ⟨hpI, hpB⟩ ↦ by
            rw [Real.norm_eq_abs]; by_cases hfk : f_maj p.2 ≤ ((n + 1 : ℕ) : ℝ)
            · dsimp only [G_k]; simp only [hfk, ↓reduceIte]
              obtain ⟨hlo, hhi⟩ := (hGood_of hpB (ζ p.2) (hζS p.2)).1 _
                (hφ_mem p.1 hpI.2 ω (ζ p.2) (hζS p.2))
              exact log_abs_le_of_rpow_bounds hc_lo hq_lo (hf_ge p.2) (hM_ge p.2) hlo hhi
            · dsimp only [G_k]; simp only [hfk, ↓reduceIte, Real.log_one, abs_zero]
              exact add_nonneg (add_nonneg (abs_nonneg _)
                (mul_nonneg hq_lo (zero_le_one.trans (hf_ge p.2)))) (zero_le_one.trans (hM_ge p.2)))
      have hint_M : IntegrableOn (fun p : ℝ≥0 × E ↦ Real.log (M_maj p.2))
          (Set.Ioc 0 T ×ˢ Set.univ) (N ω) :=
        hLω.mono' (Real.measurable_log.comp
          (hM_meas.comp measurable_snd)).stronglyMeasurable.aestronglyMeasurable
          (.of_forall fun p ↦ by
            have hm1 := hM_ge p.2; rw [Real.norm_of_nonneg (Real.log_nonneg hm1)]
            have hlog_m :=
              (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm1)).trans (by linarith)
            dsimp only [Pi.add_apply, Pi.mul_apply]
            linarith [abs_nonneg (Real.log c_lo), mul_nonneg hq_lo (zero_le_one.trans (hf_ge p.2))])
      refine Real.exp_le_exp.mpr
        (integral_mono_ae hint_Gk hint_M (hae_not.mono fun p ⟨hpI, hpB⟩ ↦ ?_))
      by_cases hfk : f_maj p.2 ≤ ((n + 1 : ℕ) : ℝ)
      · dsimp only [G_k]; simp only [hfk, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := (hGood_of hpB (ζ p.2) (hζS p.2)).1 _
          (hφ_mem p.1 hpI.2 ω (ζ p.2) (hζS p.2))
        exact Real.log_le_log ((mul_pos hc_lo (Real.rpow_pos_of_pos
          (zero_lt_one.trans_le (hf_ge p.2)) _)).trans_le hlo) hhi
      · dsimp only [G_k]; simp only [hfk, ↓reduceIte, Real.log_one]
        exact Real.log_nonneg (hM_ge p.2)
    have hA_nn : ∀ j : ι, 0 ≤ stoExp_j j ω := fun j ↦
      ((hB.coord_isFilteredPreBrownianReal j).stochasticExp_pos (H j) T ω).le
    have hprod_nn : 0 ≤ ∏ j : ι, stoExp_j j ω := Finset.prod_nonneg fun j _ ↦ hA_nn j
    have hVabs : ‖V_k (n + 1) ω‖ ≤ C_W * ((∏ j : ι, stoExp_j j ω) * B_poi ω) := by
      dsimp only [V_k, stoExp_j]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonpos hV₀,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg hprod_nn, abs_of_pos (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdr_le) (neg_nonneg.mpr hV₀)
      exact (mul_le_mul (mul_le_mul_of_nonneg_right h1 hprod_nn) hpoi_le
        (Real.exp_pos _).le (mul_nonneg hC_W hprod_nn)).trans_eq (by ring)
    exact hVabs.trans (mul_le_mul_of_nonneg_left
      (prod_mul_le_sum_rpow_succ hA_nn (Real.exp_pos _).le) hC_W)
  have hV_asm : AEStronglyMeasurable V_target P := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (hGk_res (k + 1) (by omega)).1.aestronglyMeasurable) hV_lim
  have hV_bd : ∀ᵐ ω ∂P, ‖V_target ω‖ ≤ W_dom ω := by
    filter_upwards [ae_all_iff.mpr hVk_bd, hV_lim] with ω hbd hlim
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp hlim) (.of_forall hbd)
  exact ⟨hW_int.mono' hV_asm hV_bd, le_of_tendsto (tendsto_integral_of_dominated_convergence W_dom
    (fun k ↦ (hGk_res (k + 1) (by omega)).1.aestronglyMeasurable) hW_int hVk_bd hV_lim)
    (.of_forall fun k ↦ (hGk_res (k + 1) (by omega)).2)⟩

end RpowLowerVerification

/-! ### 2. Exponential Lévy Decomposition of Multi-Agent Relative Utility -/

section ExpLevyDecomposition

/-- Multi-agent jump kernel `G` in the predictable exponential-Lévy representation of CRRA
relative utility. -/
def multiAgentVerifyKernel {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (z φ : ℝ) (e : E) : ℝ :=
  if (ty i).ζ e = z then
    (1 + φ * (ty i).η e) ^ (1 - (ty i).α) *
      (peerMeanJumpFactor ty π i e) ^ (-(ty i).θ * (1 - (ty i).α))
  else 1

theorem multiAgentVerifyKernel_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    multiAgentVerifyKernel ty π i = fun z φ e ↦
      if (ty i).ζ e = z then
        (1 + φ * (ty i).η e) ^ (1 - (ty i).α) *
          (peerMeanJumpFactor ty π i e) ^ (-(ty i).θ * (1 - (ty i).α))
      else 1 := by
  rfl

@[simp]
theorem multiAgentVerifyKernel_apply {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (z φ : ℝ) (e : E) :
    multiAgentVerifyKernel ty π i z φ e =
      if (ty i).ζ e = z then
        (1 + φ * (ty i).η e) ^ (1 - (ty i).α) *
          (peerMeanJumpFactor ty π i e) ^ (-(ty i).θ * (1 - (ty i).α))
      else 1 := by
  rfl

/-- Zero-signal drift `drift0` in the predictable exponential-Lévy decomposition, normalized by
subtracting the HJB zero-signal and nonzero-signal suprema. -/
def multiAgentVerifyDrift0 {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (φ : ℝ) : ℝ :=
  (1 - (ty i).α) * (((ty i).κ - (ty i).r) * φ -
    (1 / 2 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 -
    (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * φ * peerMeanCommonVol ty π i -
    sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
    ∫ z in ({0}ᶜ : Set ℝ), sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z)
      ∂(signalMeasure ν (ty i).ζ))

theorem multiAgentVerifyDrift0_def {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    multiAgentVerifyDrift0 ν ty barPhi π i = fun φ ↦
      (1 - (ty i).α) * (((ty i).κ - (ty i).r) * φ -
        (1 / 2 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * φ * peerMeanCommonVol ty π i -
        sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
        ∫ z in ({0}ᶜ : Set ℝ), sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z)
          ∂(signalMeasure ν (ty i).ζ)) := by
  rfl

@[simp]
theorem multiAgentVerifyDrift0_apply {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (φ : ℝ) :
    multiAgentVerifyDrift0 ν ty barPhi π i φ =
      (1 - (ty i).α) * (((ty i).κ - (ty i).r) * φ -
        (1 / 2 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 -
        (ty i).θ * (1 - (ty i).α) * (ty i).σ₀ * φ * peerMeanCommonVol ty π i -
        sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
        ∫ z in ({0}ᶜ : Set ℝ), sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z)
          ∂(signalMeasure ν (ty i).ζ)) := by
  rfl

/-- Linear Brownian coefficient `c_lin k` in the multi-agent predictable exponential-Lévy
decomposition (`k = none` corresponds to `W⁰`, `k = some j` corresponds to `W^j`). -/
def multiAgentVerifyCLin {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (i : Fin (n + 1)) (k : Option (Fin (n + 1))) : ℝ :=
  Option.elim k ((1 - (ty i).α) * (ty i).σ₀) fun j ↦
    if j = i then (1 - (ty i).α) * (ty i).σ else 0

@[simp]
theorem multiAgentVerifyCLin_none {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (i : Fin (n + 1)) :
    multiAgentVerifyCLin ty i none = (1 - (ty i).α) * (ty i).σ₀ := by rfl

@[simp]
theorem multiAgentVerifyCLin_some {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (i j : Fin (n + 1)) :
    multiAgentVerifyCLin ty i (some j) = if j = i then (1 - (ty i).α) * (ty i).σ else 0 := by rfl

/-- Constant Brownian shift `c_const k` induced by peer strategies `π^{-i}` in the multi-agent
predictable exponential-Lévy decomposition. -/
def multiAgentVerifyCConst {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (k : Option (Fin (n + 1))) : ℝ :=
  Option.elim k (-(ty i).θ * (1 - (ty i).α) * peerMeanCommonVol ty π i) fun j ↦
    if j = i then 0 else -(ty i).θ * (1 - (ty i).α) * (n : ℝ)⁻¹ * (ty j).σ * π j 0

@[simp]
theorem multiAgentVerifyCConst_none {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    multiAgentVerifyCConst ty π i none =
      -(ty i).θ * (1 - (ty i).α) * peerMeanCommonVol ty π i := by rfl

@[simp]
theorem multiAgentVerifyCConst_some {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i j : Fin (n + 1)) :
    multiAgentVerifyCConst ty π i (some j) =
      if j = i then 0 else -(ty i).θ * (1 - (ty i).α) * (n : ℝ)⁻¹ * (ty j).σ * π j 0 := by rfl

private lemma continuous_multiAgentVerifyDrift0 {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    Continuous (multiAgentVerifyDrift0 ν ty barPhi π i) := by
  rw [multiAgentVerifyDrift0_def]
  exact continuous_const.mul ((((continuous_const.mul continuous_id).sub
    (continuous_const.mul (continuous_id.pow 2))).sub
    ((continuous_const.mul continuous_id).mul continuous_const)).sub continuous_const |>.sub
    continuous_const)

private lemma measurable_multiAgentVerifyKernel {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} (hfin : ∀ j, (Set.range (ty j).ζ).Finite)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) (z : ℝ) :
    Measurable (Function.uncurry (multiAgentVerifyKernel ty π i z)) := by
  change Measurable fun q : ℝ × E ↦ multiAgentVerifyKernel ty π i z q.1 q.2
  simp_rw [multiAgentVerifyKernel_apply]
  have hζ_eq : MeasurableSet {q : ℝ × E | (ty i).ζ q.2 = z} :=
    ((ty i).ζ_meas (measurableSet_singleton z)).preimage measurable_snd
  have hm_peer : Measurable fun q : ℝ × E ↦ peerMeanJumpFactor ty π i q.2 :=
    (measurable_peerMeanJumpFactor_of_finite hfin π i).comp measurable_snd
  have hm_val : Measurable fun q : ℝ × E ↦
      (1 + q.1 * (ty i).η q.2) ^ (1 - (ty i).α) *
        (peerMeanJumpFactor ty π i q.2) ^ (-(ty i).θ * (1 - (ty i).α)) :=
    ((measurable_const.add (measurable_fst.mul ((ty i).η_meas.comp measurable_snd))).pow_const
      _).mul (hm_peer.pow_const _)
  exact Measurable.ite hζ_eq hm_val measurable_const

private lemma multiAgentVerifyKernel_sub_one_eq_relUtility {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} {π : Fin (n + 1) → ℝ → ℝ} {i : Fin (n + 1)} {φ : ℝ}
    {e : E} (ha : 0 < 1 + φ * (ty i).η e) (hb : 0 < peerMeanJumpFactor ty π i e) :
    multiAgentVerifyKernel ty π i ((ty i).ζ e) φ e - 1 =
      (1 - (ty i).α) * (relUtilityReal (ty i).α (ty i).θ (1 + φ * (ty i).η e)
        (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1) := by
  simp only [multiAgentVerifyKernel_apply, ↓reduceIte]
  rw [mul_sub (1 - (ty i).α), one_sub_mul_relUtilityReal _ _ _ _ (ty i).α_ne_one,
    one_sub_mul_relUtilityReal _ _ _ _ (ty i).α_ne_one, Real.one_rpow, one_mul, Real.one_rpow,
    Real.mul_rpow ha.le (Real.rpow_pos_of_pos hb _).le, ← Real.rpow_mul hb.le,
    show -(ty i).θ * (1 - (ty i).α) = (1 - (ty i).α) * -(ty i).θ by ring]

private lemma multiAgentVerifyKernel_data {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) :
    ∃ (δ_p c_lo : ℝ) (f_maj M_maj : E → ℝ) (Bad : Set E),
      0 < δ_p ∧ δ_p ≤ 1 ∧ 0 < c_lo ∧ c_lo ≤ 1 ∧ Measurable f_maj ∧ (∀ e, 1 ≤ f_maj e) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (f_maj e) ^ p) ν) ∧
      Measurable M_maj ∧ (∀ e, 1 ≤ M_maj e) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (M_maj e) ^ p) ν) ∧ MeasurableSet Bad ∧ ν Bad = 0 ∧
      ∀ e ∉ Bad,
        δ_p ≤ peerMeanJumpFactor ty π i e ∧ peerMeanJumpFactor ty π i e ≤ f_maj e ∧
        (∀ z ∈ insert 0 (Set.range (ty i).ζ), ∀ φ ∈ barPhi i z,
          (z = (ty i).ζ e → δ_p ≤ 1 + φ * (ty i).η e ∧ 1 + φ * (ty i).η e ≤ f_maj e) ∧
          c_lo * (f_maj e) ^ (-|1 - (ty i).α|) ≤ multiAgentVerifyKernel ty π i z φ e ∧
          multiAgentVerifyKernel ty π i z φ e ≤ M_maj e) ∧
        (∀ z ∈ insert 0 (Set.range (ty i).ζ),
          ContinuousOn (fun φ ↦ multiAgentVerifyKernel ty π i z φ e) (barPhi i z)) := by
  classical
  obtain ⟨δ_p, hδp_pos, hδp_le1, hδp_ae⟩ := jump_lower_bound_all_types hTy hPhi
  obtain ⟨f_maj, hf_m, hf1, hf_int, h1_maj, h2_maj⟩ := exists_uniform_jump_majorant hTy hPhi
  let α := (ty i).α; let θ := (ty i).θ; let q_lo : ℝ := |1 - α|
  let c_lo : ℝ := min 1 (min (δ_p ^ (1 - α)) (δ_p ^ (-θ * (1 - α))))
  let C_hi : ℝ := max 1 (max (δ_p ^ (1 - α)) (δ_p ^ (-θ * (1 - α))))
  let M_maj : E → ℝ := fun e ↦ C_hi * (f_maj e) ^ q_lo
  have hq_nn : 0 ≤ q_lo := abs_nonneg _
  have hc_pos : 0 < c_lo := lt_min one_pos (lt_min (Real.rpow_pos_of_pos hδp_pos _)
    (Real.rpow_pos_of_pos hδp_pos _))
  have hC_ge1 : 1 ≤ C_hi := le_max_left _ _
  have hM_m : Measurable M_maj := measurable_const.mul (hf_m.pow_const q_lo)
  have hM_ge1 (e : E) : 1 ≤ M_maj e := by
    have hrp1 : 1 ≤ (f_maj e) ^ q_lo := Real.one_le_rpow (hf1 e) hq_nn; nlinarith
  have hM_int (p : ℝ) (hp : 0 < p) : Integrable (fun e ↦ (M_maj e) ^ p) ν := by
    have hq_pos : 0 < q_lo := abs_pos.mpr (sub_ne_zero.mpr (ty i).α_ne_one.symm)
    refine ((hf_int (q_lo * p) (mul_pos hq_pos hp)).const_mul (C_hi ^ p)).congr
      (.of_forall fun e ↦ ?_)
    dsimp only [M_maj]
    rw [Real.mul_rpow (zero_le_one.trans hC_ge1) (Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _),
      ← Real.rpow_mul (zero_le_one.trans (hf1 e))]
  let Good (e : E) : Prop :=
    (∀ j ∈ Finset.univ.erase i, δ_p ≤ 1 + π j ((ty j).ζ e) * (ty j).η e) ∧
    peerMeanJumpFactor ty π i e ≤ f_maj e ∧
    (∀ x ∈ barPhi i ((ty i).ζ e), δ_p ≤ 1 + x * (ty i).η e) ∧
    (∀ z ∈ insert 0 (Set.range (ty i).ζ), ∀ φ ∈ barPhi i z, 1 + φ * (ty i).η e ≤ f_maj e)
  let Bad : Set E := toMeasurable ν {e | ¬ Good e}
  have hGood_ae : ∀ᵐ e ∂ν, Good e := by
    filter_upwards [ae_all_iff.mpr hδp_ae, h2_maj i π hπ, h1_maj] with e heδ he2 he1
    exact ⟨fun j hj ↦ heδ j _ (hπ j (Finset.ne_of_mem_erase hj) _ (Or.inr ⟨e, rfl⟩)), he2,
      heδ i, fun z hz φ hφ ↦ he1 i z hz φ hφ⟩
  refine ⟨δ_p, c_lo, f_maj, M_maj, Bad, hδp_pos, hδp_le1, hc_pos, min_le_left _ _, hf_m, hf1,
    hf_int, hM_m, hM_ge1, hM_int, measurableSet_toMeasurable ν _,
    (measure_toMeasurable _).trans (ae_iff.mp hGood_ae), fun e he ↦ ?_⟩
  obtain ⟨he_peer, he_pmax, he_self, he_1max⟩ :=
    (by_contra fun h ↦ he (subset_toMeasurable ν _ h) : Good e)
  have hb_ge : δ_p ≤ peerMeanJumpFactor ty π i e := by
    rw [peerMeanJumpFactor_apply]; by_cases hn0 : n = 0
    · subst hn0; have hemp : (Finset.univ.erase i : Finset (Fin 1)) = ∅ := by
        ext j; simp [Subsingleton.elim j i]
      rw [hemp, Finset.prod_empty]; exact hδp_le1
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      refine le_trans ?_ (Finset.prod_le_prod₀ (s := Finset.univ.erase i)
        (fun _ _ ↦ Real.rpow_nonneg hδp_pos.le _) fun j hj ↦
          Real.rpow_le_rpow hδp_pos.le (he_peer j hj) (by positivity))
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        Nat.add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hδp_pos.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
  have hb_pos : 0 < peerMeanJumpFactor ty π i e := hδp_pos.trans_le hb_ge
  have hbd_all : ∀ z ∈ insert 0 (Set.range (ty i).ζ), ∀ φ ∈ barPhi i z,
      c_lo * (f_maj e) ^ (-q_lo) ≤ multiAgentVerifyKernel ty π i z φ e ∧
        multiAgentVerifyKernel ty π i z φ e ≤ M_maj e := by
    intro z hz φ hφ; by_cases hze : (ty i).ζ e = z
    · simp only [multiAgentVerifyKernel_apply, hze, ↓reduceIte]
      have ha_lo := he_self φ (hze ▸ hφ); have ha_hi := he_1max z hz φ hφ
      have ha_pos := hδp_pos.trans_le ha_lo
      have hf_nn : 0 ≤ (f_maj e) ^ (-q_lo) := Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _
      have hfq_nn : 0 ≤ (f_maj e) ^ q_lo := Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _
      rcases lt_or_gt_of_ne (ty i).α_ne_one with hlt | hgt
      · have h1α : 0 < 1 - α := sub_pos.mpr hlt; have hq_eq : q_lo = 1 - α := abs_of_pos h1α
        have ha_r := Real.rpow_le_rpow hδp_pos.le ha_lo h1α.le
        have ha_u : (1 + φ * (ty i).η e) ^ (1 - α) ≤ (f_maj e) ^ q_lo := by
          rw [hq_eq]; exact Real.rpow_le_rpow ha_pos.le ha_hi h1α.le
        have hb_r : (f_maj e) ^ (-q_lo) ≤ (peerMeanJumpFactor ty π i e) ^ (-θ * (1 - α)) :=
          (Real.rpow_le_rpow_of_exponent_le (hf1 e)
              (by rw [hq_eq]; nlinarith [(ty i).θ_le_one])).trans
            (Real.rpow_le_rpow_of_nonpos hb_pos he_pmax
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le))
        have hb_u := Real.rpow_le_rpow_of_nonpos hδp_pos hb_ge
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le)
        refine ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
            hf_nn).trans (mul_le_mul ha_r hb_r hf_nn (Real.rpow_nonneg ha_pos.le _)),
          (mul_le_mul ha_u hb_u (Real.rpow_pos_of_pos hb_pos _).le hfq_nn).trans ?_⟩
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hfq_nn
      · have h1α : 1 - α < 0 := sub_neg.mpr hgt; have hq_eq : q_lo = -(1 - α) := abs_of_neg h1α
        have ha_r : (f_maj e) ^ (-q_lo) ≤ (1 + φ * (ty i).η e) ^ (1 - α) := by
          rw [hq_eq, neg_neg]; exact Real.rpow_le_rpow_of_nonpos ha_pos ha_hi h1α.le
        have ha_u := Real.rpow_le_rpow_of_nonpos hδp_pos ha_lo h1α.le
        have hb_r := Real.rpow_le_rpow hδp_pos.le hb_ge
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le)
        have hb_u : (peerMeanJumpFactor ty π i e) ^ (-θ * (1 - α)) ≤ (f_maj e) ^ q_lo :=
          (Real.rpow_le_rpow hb_pos.le he_pmax
            (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (ty i).θ_nonneg) h1α.le)).trans
            (Real.rpow_le_rpow_of_exponent_le (hf1 e) (by rw [hq_eq]; nlinarith [(ty i).θ_le_one]))
        refine ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
            hf_nn).trans ?_, (mul_le_mul ha_u hb_u (Real.rpow_pos_of_pos hb_pos _).le
            (Real.rpow_pos_of_pos hδp_pos _).le).trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) hfq_nn)⟩
        rw [mul_comm]; exact mul_le_mul ha_r hb_r (Real.rpow_pos_of_pos hδp_pos _).le
          (Real.rpow_nonneg ha_pos.le _)
    · simp only [multiAgentVerifyKernel_apply, hze, ↓reduceIte]
      exact ⟨(mul_le_mul (min_le_left _ _) (Real.rpow_le_one_of_one_le_of_nonpos (hf1 e)
          (neg_nonpos.mpr hq_nn)) (Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _)
          zero_le_one).trans_eq (one_mul 1), hM_ge1 e⟩
  refine ⟨hb_ge, he_pmax, fun z hz φ hφ ↦ ⟨fun hze ↦ ⟨he_self φ (hze ▸ hφ), he_1max z hz φ hφ⟩,
    hbd_all z hz φ hφ⟩, fun z _ ↦ ?_⟩
  by_cases hze : (ty i).ζ e = z
  · simp only [multiAgentVerifyKernel_apply, hze, ↓reduceIte]
    exact (ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.mul
      continuousOn_const)) fun φ hφ ↦ Or.inl (hδp_pos.trans_le (he_self φ (hze ▸ hφ))).ne').mul
      continuousOn_const
  · simp only [multiAgentVerifyKernel_apply, hze, ↓reduceIte]; exact continuousOn_const

/-- Exact HJB-gap representation of `drift0 (ψ 0) + ∫ (G - 1) ∂ν`. -/
theorem multiAgentVerifyDrift0_add_integral_eq {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {ψ : ℝ → ℝ} (hψ : ∀ z ∈ insert 0 (Set.range (ty i).ζ), ψ z ∈ barPhi i z) :
    multiAgentVerifyDrift0 ν ty barPhi π i (ψ 0) +
      ∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν =
      (1 - (ty i).α) * ((multiAgentHJBZeroTarget ν ty π i (ψ 0) -
          sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0)) +
        ∑ z ∈ activeAtomsFinset ν (ty i).ζ
            (((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1 i),
          ν.real {e | (ty i).ζ e = z} * (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
            sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z))) := by
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  have hfin := hTy'.2.2.2.1 i
  obtain ⟨δ_p, _, _, M_maj, Bad, hδp_pos, _, _, _, _, _, _, _, hM_ge1, hM_int, _, hBad0, hBad⟩ :=
    multiAgentVerifyKernel_data hTy hPhi i hπ
  have h1α : 1 - (ty i).α ≠ 0 := sub_ne_zero.mpr (ty i).α_ne_one.symm
  let g (e : E) : ℝ := relUtilityReal (ty i).α (ty i).θ (1 + ψ ((ty i).ζ e) * (ty i).η e)
    (peerMeanJumpFactor ty π i e) - relUtilityReal (ty i).α (ty i).θ 1 1
  have hG_ae : ∀ᵐ e ∂ν,
      0 ≤ multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e ∧
      multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e ≤ M_maj e ∧
      multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1 = (1 - (ty i).α) * g e := by
    filter_upwards [compl_mem_ae_iff.mpr hBad0] with e he
    obtain ⟨hb_ge, _, hz_all, _⟩ := hBad e he
    have hz_mem : (ty i).ζ e ∈ insert (0 : ℝ) (Set.range (ty i).ζ) := Or.inr ⟨e, rfl⟩
    obtain ⟨h_eq, _, hhi⟩ := hz_all _ hz_mem _ (hψ _ hz_mem)
    have ha_pos : 0 < 1 + ψ ((ty i).ζ e) * (ty i).η e := hδp_pos.trans_le (h_eq rfl).1
    have hb_pos : 0 < peerMeanJumpFactor ty π i e := hδp_pos.trans_le hb_ge
    have heq := multiAgentVerifyKernel_sub_one_eq_relUtility (ty := ty) (π := π) (i := i) ha_pos
      hb_pos
    have h1 := one_sub_mul_relUtilityReal (ty i).α (ty i).θ (1 + ψ ((ty i).ζ e) * (ty i).η e)
      (peerMeanJumpFactor ty π i e) (ty i).α_ne_one
    have h2 := one_sub_mul_relUtilityReal (ty i).α (ty i).θ 1 1 (ty i).α_ne_one
    have hp := Real.rpow_pos_of_pos (mul_pos ha_pos (Real.rpow_pos_of_pos hb_pos (-(ty i).θ)))
      (1 - (ty i).α)
    have hnn : 0 ≤ multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e := by
      have h0 := heq
      rw [mul_sub, h1, h2, Real.one_rpow, one_mul, Real.one_rpow] at h0
      linarith
    exact ⟨hnn, hhi, heq⟩
  have hm_G : Measurable fun e ↦ multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e :=
    measurable_jump_kernel_comp (ty i).ζ_meas
      (fun e ↦ (Set.Finite.insert 0 hfin).mem_toFinset.mpr (Or.inr ⟨e, rfl⟩))
      (fun z _ ↦ measurable_multiAgentVerifyKernel hTy'.2.2.2.1 π i z) ψ
  have hGsub_int : Integrable
      (fun e ↦ multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ν :=
    (((hM_int 1 one_pos).congr (.of_forall fun e ↦ Real.rpow_one _)).add
      (integrable_const 1)).mono'
      (hm_G.sub measurable_const).stronglyMeasurable.aestronglyMeasurable
      (hG_ae.mono fun e ⟨_, hM, _⟩ ↦ by
        rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
        exact ⟨by linarith [hM_ge1 e], by linarith⟩)
  have hg_int : Integrable g ν := by
    refine (hGsub_int.const_mul (1 - (ty i).α)⁻¹).congr' ?_ ?_
    · have hψζ := measurable_comp_of_finite_range (ty i).ζ_meas hfin ψ
      have hm_peer := measurable_peerMeanJumpFactor_of_finite hTy'.2.2.2.1 π i
      simp only [g, relUtilityReal_apply]
      exact (((((measurable_const.add (hψζ.mul (ty i).η_meas)).mul
        (hm_peer.pow_const _)).pow_const _).div_const _).sub
        measurable_const).stronglyMeasurable.aestronglyMeasurable
    · exact hG_ae.mono fun e ⟨_, _, heq⟩ ↦ by simp only [heq, inv_mul_cancel_left₀ h1α]
  have hint_eq : ∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν =
      (1 - (ty i).α) * ∫ e, g e ∂ν := by
    rw [← integral_const_mul]; exact integral_congr_ae (hG_ae.mono fun e ⟨_, _, heq⟩ ↦ heq)
  have h0_eq : ∫ e in ((ty i).ζ ⁻¹' {0}), g e ∂ν = ∫ e in {e | (ty i).ζ e = 0},
      (relUtilityReal (ty i).α (ty i).θ (1 + ψ 0 * (ty i).η e) (peerMeanJumpFactor ty π i e) -
        relUtilityReal (ty i).α (ty i).θ 1 1) ∂ν :=
    setIntegral_congr_fun ((ty i).ζ_meas (measurableSet_singleton 0)) fun e (he : (ty i).ζ e = 0) ↦
      by simp [g, he]
  have hnz_eq : ∫ e in ((ty i).ζ ⁻¹' {0})ᶜ, g e ∂ν = ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin,
      ν.real {e | (ty i).ζ e = z} * multiAgentHJBJumpTarget ν ty π i z (ψ z) := by
    change ∫ e in {e | (ty i).ζ e ≠ 0}, g e ∂ν = _
    rw [setIntegral_zeta_ne_zero_eq_sum ν (ty i).η_meas (ty i).ζ_meas hfin hg_int]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨_, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
    have hfib : signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas z
        {e | (ty i).ζ e = z}ᶜ = 0 := by
      have hu := signalKernel_fiber_eq_one_of_pos ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
        hz0 hzpos
      have hum : signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas z Set.univ = 1 :=
        measure_univ
      rw [← Set.union_compl_self {e | (ty i).ζ e = z}, measure_union disjoint_compl_right
        (show MeasurableSet {e | (ty i).ζ e = z}ᶜ from
          ((ty i).ζ_meas (measurableSet_singleton z)).compl), hu] at hum
      exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
        (by simpa using hum.le))
    have hae_z : ∀ᵐ e ∂(signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas z),
        (ty i).ζ e = z := ae_iff.mpr hfib
    rw [multiAgentHJBJumpTarget_apply]
    exact congrArg _ (integral_congr_ae (hae_z.mono fun e he ↦ by simp [g, he]))
  rw [hint_eq, ← integral_add_compl ((ty i).ζ_meas (measurableSet_singleton 0)) hg_int, h0_eq,
    hnz_eq, multiAgentVerifyDrift0_apply, setIntegral_compl_zero_signalMeasure_eq_sum ν
      (ty i).ζ_meas hfin, multiAgentHJBZeroTarget_apply]
  have hsum_eq : ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin,
      ν.real {e | (ty i).ζ e = z} * multiAgentHJBJumpTarget ν ty π i z (ψ z) -
      ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
        sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) =
      ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
        (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
          sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  rw [← mul_add]; exact congrArg ((1 - (ty i).α) * ·) (by linarith [hsum_eq])

/-- Almost-sure exponential-Lévy decomposition of investor `i`'s relative CRRA utility under an
admissible predictable strategy `φ_hat` and signal-driven peer strategies `π^{-i}`. -/
theorem multiAgentRelUtility_ae_eq_expLevy {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hDrv : HasMultiAgentDrivers P ℱ B N ν) {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {T : ℝ≥0} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_adm : IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_hat) :
    (fun ω ↦ relUtilityReal (ty i).α (ty i).θ
      (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
        (some i)) (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal none)
        N (ty i) φ_hat T ω)
      (peerGeometricMeanWealth i
        (fun j ↦ multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
          (some j)) (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal none)
          N (ty j) (signalDrivenLift Ω (π j))) T ω)) =ᵐ[P]
    fun ω ↦ multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T *
      Real.exp (∫ s in Set.Ioc 0 T,
        multiAgentVerifyDrift0 ν ty barPhi π i (φ_hat ((s, ω), 0)) ∂nnvolume) *
      (∏ k : Option (Fin (n + 1)),
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ multiAgentVerifyCLin ty i k * φ_hat ((s, ω'), 0) +
            multiAgentVerifyCConst ty π i k) T ω) *
      Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        Real.log (multiAgentVerifyKernel ty π i ((ty i).ζ p.2)
          (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω)) := by
  classical
  have hB := hDrv.isFilteredIndepPreBrownian; have hB_cont := hDrv.ae_continuous
  have hN := hDrv.isPoissonRandomMeasure; have hN_indep := hDrv.indep_N_restrict
  have := hDrv.isProbabilityMeasure
  let W := fun k ↦ hB.coord_isFilteredPreBrownianReal k
  let c_fn (k : Option (Fin (n + 1))) (s : ℝ≥0) (ω' : Ω) : ℝ :=
    multiAgentVerifyCLin ty i k * φ_hat ((s, ω'), 0) + multiAgentVerifyCConst ty π i k
  obtain ⟨l0, u0, _, hbar0⟩ := barPhi_Icc (hPhi i) (Set.mem_insert 0 _)
  obtain ⟨hφ_meas, hφ_mem, hφ0_all⟩ := (isAdmissibleTypeStrategy_iff ℱ T (barPhi i) φ_hat).mp
    hφ_adm
  let q : ℝ := 1 - (ty i).α
  let H_i : ℝ≥0 → Ω → ℝ := fun s ω' ↦ (ty i).σ * φ_hat ((s, ω'), 0)
  let H_0 : ℝ≥0 → Ω → ℝ := fun s ω' ↦ (ty i).σ₀ * φ_hat ((s, ω'), 0)
  let c0 : ℝ := multiAgentVerifyCConst ty π i none
  have hLBI (c d : ℝ) : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ c * φ_hat ((s, ω'), 0) + d) :=
    BrownianIntegrable.locallyBrownianIntegrable
      ⟨isStronglyPredictable_lin_phi0 hφ_meas c d, fun _ ↦ MemLp.of_bound
        ((isStronglyPredictable_lin_phi0 hφ_meas c d).mono
          ℱ.predictable_le_prod).aestronglyMeasurable (|c| * max |l0| |u0| + |d|)
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact abs_lin_phi_le (hbar0 ▸ hφ0_all p.1 p.2))⟩
  have hWi_rpow := ((W (some i)).stochasticExp_rpow_indist (hB_cont (some i))
    (by simpa only [H_i, add_zero] using hLBI (ty i).σ 0) q).ae_eq_eval T
  have hW0_rpow := ((W none).stochasticExp_rpow_indist (hB_cont none)
    (by simpa only [H_0, add_zero] using hLBI (ty i).σ₀ 0) q).ae_eq_eval T
  have hW0_c := ((W none).stochasticExp_const_indist (hB_cont none) c0).ae_eq_eval T
  have hW0_mul := ((W none).stochasticExp_mul_indist (hB_cont none)
    (by simpa only [H_0, mul_assoc, add_zero] using hLBI (q * (ty i).σ₀) 0)
    (by simpa only [zero_mul, zero_add] using hLBI 0 c0)).ae_eq_eval T
  have hWj_c (j : Fin (n + 1)) := ((W (some j)).stochasticExp_const_indist (hB_cont (some j))
    (multiAgentVerifyCConst ty π i (some j))).ae_eq_eval T
  have hpeer := peerGeometricMeanWealth_eq_exp_levy hB hB_cont hN hTy hPhi i hπ T
  obtain ⟨δ_p, _, f_maj, _, Bad, hδp_pos, _, _, _, hf_m, hf1, hf_int, _, _, _, hBad_m, hBad0,
    hBad⟩ := multiAgentVerifyKernel_data hTy hPhi i hπ
  let L_jmp (e : E) : ℝ := |Real.log δ_p| + f_maj e
  have hL_int : Integrable L_jmp ν :=
    (integrable_const _).add ((hf_int 1 one_pos).congr (.of_forall fun _ ↦ Real.rpow_one _))
  have hae_L := ae_integrableOn_L_bound_poisson hN hN_indep (s := 0) (t := T)
    (measurable_const.add hf_m) hL_int
  have hae_Bad := ae_poisson_null_of_null hN hN_indep T hBad_m hBad0
  filter_upwards [hWi_rpow, hW0_rpow, hW0_c, hW0_mul, ae_all_iff.mpr hWj_c, hpeer, hae_L,
    hae_Bad] with ω hWi_r hW0_r hW0_c hW0_m hWj_c hpeer_ω hLω hBadω
  have hm_phi0 : Measurable fun s : ℝ≥0 ↦ φ_hat ((s, ω), 0) :=
    (hφ_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl).comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hphi0_bd (s : ℝ≥0) : |φ_hat ((s, ω), 0)| ≤ max |l0| |u0| := by
    have hs := hbar0 ▸ hφ0_all s ω
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hs.1),
      hs.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hint_phi0 := integrableOn_Ioc_bound hm_phi0 hphi0_bd 0 T
  have hint_phi0_sq := integrableOn_Ioc_bound (hm_phi0.pow_const 2) (fun s ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (neg_le_of_abs_le (hphi0_bd s)) (le_of_abs_le (hphi0_bd s))) 0 T
  have hI_fin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  let E_x := ∫ s in Set.Ioc 0 T, ((ty i).r + φ_hat ((s, ω), 0) * ((ty i).κ - (ty i).r)) ∂nnvolume
  let E_Jx := ∫ p in Set.Ioc 0 T ×ˢ Set.univ,
    Real.log (1 + φ_hat ((p.1, ω), (ty i).ζ p.2) * (ty i).η p.2) ∂(N ω)
  let E_Jp := ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (peerMeanJumpFactor ty π i p.2) ∂(N ω)
  let Si := (W (some i)).stochasticExp H_i T ω; let S0 := (W none).stochasticExp H_0 T ω
  let B_j := (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (ty j).σ * π j 0 * B (some j) T ω
  let P_exp := peerMeanDrift ty π i * (T : ℝ) + B_j + peerMeanCommonVol ty π i * B none T ω + E_Jp
  have hAx_pos : 0 < Real.exp E_x * Si * S0 * Real.exp E_Jx :=
    mul_pos (mul_pos (mul_pos (Real.exp_pos _) ((W (some i)).stochasticExp_pos _ _ _))
      ((W none).stochasticExp_pos _ _ _)) (Real.exp_pos _)
  have hX_split : multiAgentWealth (W (some i)) (W none) N (ty i) φ_hat T ω =
      (ty i).x₀ * (Real.exp E_x * Si * S0 * Real.exp E_Jx) := by
    rw [multiAgentWealth_def]; dsimp only [E_x, E_Jx, Si, S0, H_i, H_0]; ring
  rw [hX_split, hpeer_ω, relUtilityReal_mul_of_pos (ty i).x₀_pos (peerInitialGeomMean_pos ty i)
    hAx_pos (Real.exp_pos _)]
  have h1α : q ≠ 0 := sub_ne_zero.mpr (ty i).α_ne_one.symm
  have hV_eq : ((ty i).x₀ * peerInitialGeomMean ty i ^ (-(ty i).θ)) ^ q =
      multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T *
        q * Real.exp (-((T : ℝ) * q * ((ty i).r + multiAgentMConst ν ty barPhi π i))) := by
    rw [multiAgentValueFn_apply, relUtilityReal_apply]
    have h1α' : 1 - (ty i).α ≠ 0 := h1α
    dsimp only [q]
    rw [show ((ty i).x₀ * peerInitialGeomMean ty i ^ (-(ty i).θ)) ^ (1 - (ty i).α) /
          (1 - (ty i).α) *
        Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)) *
        (1 - (ty i).α) *
        Real.exp (-((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i))) =
        ((ty i).x₀ * peerInitialGeomMean ty i ^ (-(ty i).θ)) ^ (1 - (ty i).α) *
        (Real.exp ((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i)) *
        Real.exp (-((T : ℝ) * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i))))
        by field_simp [h1α'],
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hAx_rel : q * relUtilityReal (ty i).α (ty i).θ (Real.exp E_x * Si * S0 * Real.exp E_Jx)
      (Real.exp P_exp) = Real.exp (E_x * q) * Si ^ q * S0 ^ q * Real.exp (E_Jx * q) *
        Real.exp (P_exp * (-(ty i).θ * q)) := by
    rw [one_sub_mul_relUtilityReal _ _ _ _ (ty i).α_ne_one, Real.mul_rpow hAx_pos.le
        (Real.rpow_pos_of_pos (Real.exp_pos _) (-(ty i).θ)).le,
      Real.mul_rpow (mul_pos (mul_pos (Real.exp_pos _) ((W (some i)).stochasticExp_pos _ _ _))
        ((W none).stochasticExp_pos _ _ _)).le (Real.exp_pos _).le,
      Real.mul_rpow (mul_pos (Real.exp_pos _) ((W (some i)).stochasticExp_pos _ _ _)).le
        ((W none).stochasticExp_pos _ _ _).le,
      Real.mul_rpow (Real.exp_pos _).le ((W (some i)).stochasticExp_pos _ _ _).le,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, mul_assoc P_exp]
  have hWi_eq : Si ^ q = (W (some i)).stochasticExp (c_fn (some i)) T ω *
      Real.exp ((q * (q - 1) / 2) * itoQuadVar H_i T ω) := by
    simpa [Si, c_fn, H_i, q, mul_assoc] using hWi_r
  have hW0_eq : S0 ^ q * Real.exp (peerMeanCommonVol ty π i * B none T ω * (-(ty i).θ * q)) =
      (W none).stochasticExp (c_fn none) T ω * Real.exp ((q * (q - 1) / 2) * itoQuadVar H_0 T ω +
        itoCovariation (fun s ω' ↦ q * H_0 s ω') (fun _ _ ↦ c0) T ω +
        (1 / 2 : ℝ) * c0 ^ 2 * (T : ℝ)) := by
    have hB0 : Real.exp (peerMeanCommonVol ty π i * B none T ω * (-(ty i).θ * q)) =
        (W none).stochasticExp (fun _ _ ↦ c0) T ω * Real.exp ((1 / 2 : ℝ) * c0 ^ 2 * (T : ℝ)) := by
      rw [hW0_c, exponentialMartingale_def, ← Real.exp_add]; congr 1
      dsimp only [c0]; rw [multiAgentVerifyCConst_none]; ring
    have hc_fn0 : c_fn none = (fun s ω' ↦ q * H_0 s ω') + fun _ _ ↦ c0 := by
      ext s ω'; simp only [Pi.add_apply, c_fn, H_0, c0, multiAgentVerifyCLin_none, q]; ring
    rw [show S0 = (W none).stochasticExp H_0 T ω from rfl, hW0_r, hB0,
      show (W none).stochasticExp (fun s ω' ↦ q * H_0 s ω') T ω * Real.exp ((q * (q - 1) / 2) *
          itoQuadVar H_0 T ω) * ((W none).stochasticExp (fun _ _ ↦ c0) T ω *
          Real.exp ((1 / 2 : ℝ) * c0 ^ 2 * (T : ℝ))) = ((W none).stochasticExp
        (fun s ω' ↦ q * H_0 s ω') T ω * (W none).stochasticExp (fun _ _ ↦ c0) T ω) *
        (Real.exp ((q * (q - 1) / 2) * itoQuadVar H_0 T ω) *
          Real.exp ((1 / 2 : ℝ) * c0 ^ 2 * (T : ℝ))) by ring,
      hW0_m, ← hc_fn0, mul_assoc, ← Real.exp_add, ← Real.exp_add, add_left_comm, ← add_assoc]
  have hprod_B : (∏ k : Option (Fin (n + 1)), (W k).stochasticExp (c_fn k) T ω) =
      (W none).stochasticExp (c_fn none) T ω * ((W (some i)).stochasticExp (c_fn (some i)) T ω *
        ∏ j ∈ Finset.univ.erase i, (W (some j)).stochasticExp (c_fn (some j)) T ω) := by
    rw [Fintype.prod_option, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hWj_prod : Real.exp (B_j * (-(ty i).θ * q)) =
      (∏ j ∈ Finset.univ.erase i, (W (some j)).stochasticExp (c_fn (some j)) T ω) *
      Real.exp ((1 / 2 : ℝ) * (ty i).θ ^ 2 * q ^ 2 * peerMeanIdioVolSq ty π i * (T : ℝ)) := by
    have hterm (j : Fin (n + 1)) (hj : j ∈ Finset.univ.erase i) :
        (W (some j)).stochasticExp (c_fn (some j)) T ω * Real.exp ((1 / 2 : ℝ) *
          (-(ty i).θ * q * (n : ℝ)⁻¹ * (ty j).σ * π j 0) ^ 2 * (T : ℝ)) =
        Real.exp ((-(ty i).θ * q * (n : ℝ)⁻¹ * (ty j).σ * π j 0) * B (some j) T ω) := by
      have hne := Finset.ne_of_mem_erase hj
      have hseq : c_fn (some j) = fun _ _ ↦ multiAgentVerifyCConst ty π i (some j) := by
        ext s ω'; simp [c_fn, hne]
      rw [hseq, hWj_c j, exponentialMartingale_def, ← Real.exp_add]; congr 1; simp [hne]; ring
    have hleft : (∑ j ∈ Finset.univ.erase i, (-(ty i).θ * q * (n : ℝ)⁻¹ * (ty j).σ * π j 0) *
        B (some j) T ω) = B_j * (-(ty i).θ * q) := by
      dsimp only [B_j]; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hleft, Real.exp_sum, ← Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
      ← Real.exp_sum]
    congr 2; rw [peerMeanIdioVolSq_def]
    simp_rw [show ∀ j : Fin (n + 1), (1 / 2 : ℝ) * (-(ty i).θ * q * (n : ℝ)⁻¹ * (ty j).σ *
        π j 0) ^ 2 * (T : ℝ) = ((1 / 2 : ℝ) * (ty i).θ ^ 2 * q ^ 2 * ((n : ℝ)⁻¹) ^ 2 *
        (T : ℝ)) * ((ty j).σ ^ 2 * (π j 0) ^ 2) from fun _ ↦ by ring, ← Finset.mul_sum]; ring
  have hnotB : ∀ᵐ p : ℝ≥0 × E ∂(N ω), p ∉ Set.Ioc 0 T ×ˢ Bad := by
    rw [ae_iff]; convert hBadω using 2; ext p; simp [Set.mem_prod, and_assoc]
  have hae_not_Bad : ∀ᵐ p : ℝ≥0 × E ∂((N ω).restrict (Set.Ioc 0 T ×ˢ Set.univ)), p.2 ∉ Bad :=
    (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
      (hnotB.mono fun p hp hIoc hbad ↦ hp ⟨hIoc.1, hbad⟩)
  have hlog_bd (x : ℝ) (e : E) (hlo : δ_p ≤ x) (hhi : x ≤ f_maj e) :
      0 < x ∧ |Real.log x| ≤ L_jmp e :=
    ⟨hδp_pos.trans_le hlo, by simpa [L_jmp, zero_mul, add_zero] using
      log_abs_le_of_rpow_bounds hδp_pos le_rfl (hf1 e) (hf1 e) (by simpa using hlo) hhi⟩
  have hlog_1 (p : ℝ≥0 × E) (hp : p ∈ Set.Ioc 0 T ×ˢ Set.univ) (hnb : p.2 ∉ Bad) :=
    let ⟨h_eq, _, _⟩ := (hBad p.2 hnb).2.2.1 _ (Or.inr ⟨p.2, rfl⟩) _ (hφ_mem p.1 hp.1.2 ω _)
    hlog_bd _ p.2 (h_eq rfl).1 (h_eq rfl).2
  have hlog_2 (p : ℝ≥0 × E) (hnb : p.2 ∉ Bad) :=
    hlog_bd _ p.2 (hBad p.2 hnb).1 (hBad p.2 hnb).2.1
  have hm_phi : Measurable fun p : ℝ≥0 × E ↦
      Real.log (1 + φ_hat ((p.1, ω), (ty i).ζ p.2) * (ty i).η p.2) :=
    Real.measurable_log.comp (measurable_const.add ((measurable_jump_kernel_pred_omega (ty i).ζ_meas
      (fun e ↦ (Set.Finite.insert 0 (((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1
        i)).mem_toFinset.mpr (Or.inr ⟨e, rfl⟩)) (G := fun _ φ _ ↦ φ) (fun _ _ ↦ measurable_fst)
        hφ_meas ω).mul ((ty i).η_meas.comp measurable_snd)))
  have hm_peer : Measurable fun p : ℝ≥0 × E ↦ Real.log (peerMeanJumpFactor ty π i p.2) :=
    Real.measurable_log.comp ((measurable_peerMeanJumpFactor_of_finite
      ((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1 π i).comp measurable_snd)
  have hint_1 := hLω.mono' hm_phi.stronglyMeasurable.aestronglyMeasurable.restrict
    ((ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
      (hnotB.mono fun p hp hIoc ↦ by
        rw [Real.norm_eq_abs]; exact (hlog_1 p hIoc (fun hb ↦ hp ⟨hIoc.1, hb⟩)).2))
  have hint_2 := hLω.mono' hm_peer.stronglyMeasurable.aestronglyMeasurable.restrict
    (hae_not_Bad.mono fun p hp ↦ by rw [Real.norm_eq_abs]; exact (hlog_2 p hp).2)
  have hpoi_comb : Real.exp (E_Jx * q) * Real.exp (E_Jp * (-(ty i).θ * q)) =
      Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (multiAgentVerifyKernel ty π i
        ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω)) := by
    dsimp only [E_Jx, E_Jp]
    rw [← Real.exp_add, mul_comm _ q, mul_comm _ (-(ty i).θ * q), ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hint_1.const_mul q) (hint_2.const_mul (-(ty i).θ * q))]
    congr 1; refine setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ)
      (hnotB.mono fun p hp hIoc ↦ ?_)
    have hnb : p.2 ∉ Bad := fun hb ↦ hp ⟨hIoc.1, hb⟩
    have ha_pos := (hlog_1 p hIoc hnb).1; have hb_pos := (hlog_2 p hnb).1
    simp only [multiAgentVerifyKernel_apply, ↓reduceIte]
    rw [Real.log_mul (Real.rpow_pos_of_pos ha_pos _).ne' (Real.rpow_pos_of_pos hb_pos _).ne',
      Real.log_rpow ha_pos, Real.log_rpow hb_pos]
  let QV_rest := (q * (q - 1) / 2) * itoQuadVar H_i T ω + ((q * (q - 1) / 2) * itoQuadVar H_0 T ω +
    itoCovariation (fun s ω' ↦ q * H_0 s ω') (fun _ _ ↦ c0) T ω + (1 / 2 : ℝ) * c0 ^ 2 * (T : ℝ)) +
    (1 / 2 : ℝ) * (ty i).θ ^ 2 * q ^ 2 * peerMeanIdioVolSq ty π i * (T : ℝ)
  have hdr_comb : -((T : ℝ) * q * ((ty i).r + multiAgentMConst ν ty barPhi π i)) + E_x * q +
      peerMeanDrift ty π i * (T : ℝ) * (-(ty i).θ * q) + QV_rest =
      ∫ s in Set.Ioc 0 T, multiAgentVerifyDrift0 ν ty barPhi π i (φ_hat ((s, ω), 0)) ∂nnvolume := by
    have hqv_i : itoQuadVar H_i T ω =
        ∫ s in Set.Ioc 0 T, (ty i).σ ^ 2 * φ_hat ((s, ω), 0) ^ 2 ∂nnvolume := by
      rw [itoQuadVar_apply]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        dsimp only [H_i]; ring
    have hqv_0 : itoQuadVar H_0 T ω =
        ∫ s in Set.Ioc 0 T, (ty i).σ₀ ^ 2 * φ_hat ((s, ω), 0) ^ 2 ∂nnvolume := by
      rw [itoQuadVar_apply]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        dsimp only [H_0]; ring
    have hcov_0 : itoCovariation (fun s ω' ↦ q * H_0 s ω') (fun _ _ ↦ c0) T ω =
        ∫ s in Set.Ioc 0 T, (q * (ty i).σ₀ * c0) * φ_hat ((s, ω), 0) ∂nnvolume := by
      rw [itoCovariation_apply]; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        dsimp only [H_0]; ring
    have hconst_T (C : ℝ) : C * (T : ℝ) = ∫ _s in Set.Ioc 0 T, C ∂nnvolume := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, mul_comm]
    have h_int1 : Integrable (fun s ↦ ((ty i).r + φ_hat ((s, ω), 0) *
        ((ty i).κ - (ty i).r)) * q) (nnvolume.restrict (Set.Ioc 0 T)) :=
      ((integrable_const ((ty i).r)).add
        (hint_phi0.mul_const ((ty i).κ - (ty i).r))).mul_const q
    have h_int2 : Integrable (fun s ↦ (q * (q - 1) / 2) *
        ((ty i).σ ^ 2 * φ_hat ((s, ω), 0) ^ 2)) (nnvolume.restrict (Set.Ioc 0 T)) :=
      (hint_phi0_sq.const_mul ((ty i).σ ^ 2)).const_mul (q * (q - 1) / 2)
    have h_int3 : Integrable (fun s ↦ (q * (q - 1) / 2) *
        ((ty i).σ₀ ^ 2 * φ_hat ((s, ω), 0) ^ 2)) (nnvolume.restrict (Set.Ioc 0 T)) :=
      (hint_phi0_sq.const_mul ((ty i).σ₀ ^ 2)).const_mul (q * (q - 1) / 2)
    have h_int4 : Integrable (fun s ↦ (q * (ty i).σ₀ * c0) * φ_hat ((s, ω), 0))
        (nnvolume.restrict (Set.Ioc 0 T)) := hint_phi0.const_mul (q * (ty i).σ₀ * c0)
    dsimp only [QV_rest, E_x]; rw [hqv_i, hqv_0, hcov_0]
    let int1 := ∫ s in Set.Ioc 0 T,
      ((ty i).r + φ_hat ((s, ω), 0) * ((ty i).κ - (ty i).r)) * q ∂nnvolume
    let int2 := ∫ s in Set.Ioc 0 T,
      (q * (q - 1) / 2) * ((ty i).σ ^ 2 * φ_hat ((s, ω), 0) ^ 2) ∂nnvolume
    let int3 := ∫ s in Set.Ioc 0 T,
      (q * (q - 1) / 2) * ((ty i).σ₀ ^ 2 * φ_hat ((s, ω), 0) ^ 2) ∂nnvolume
    let int4 := ∫ s in Set.Ioc 0 T, (q * (ty i).σ₀ * c0) * φ_hat ((s, ω), 0) ∂nnvolume
    have he1 : (∫ s in Set.Ioc 0 T,
        (ty i).r + φ_hat ((s, ω), 0) * ((ty i).κ - (ty i).r) ∂nnvolume) * q = int1 :=
      (integral_mul_const _ _).symm
    have he2 : (q * (q - 1) / 2) *
        ∫ s in Set.Ioc 0 T, (ty i).σ ^ 2 * φ_hat ((s, ω), 0) ^ 2 ∂nnvolume = int2 :=
      (integral_const_mul _ _).symm
    have he3 : (q * (q - 1) / 2) *
        ∫ s in Set.Ioc 0 T, (ty i).σ₀ ^ 2 * φ_hat ((s, ω), 0) ^ 2 ∂nnvolume = int3 :=
      (integral_const_mul _ _).symm
    rw [he1, he2, he3]
    let C_t : ℝ := -q * ((ty i).r + multiAgentMConst ν ty barPhi π i) + (1 / 2 : ℝ) * c0 ^ 2 +
      peerMeanDrift ty π i * (-(ty i).θ * q) +
      (1 / 2 : ℝ) * (ty i).θ ^ 2 * q ^ 2 * peerMeanIdioVolSq ty π i
    have hsplit : -((T : ℝ) * q * ((ty i).r + multiAgentMConst ν ty barPhi π i)) + int1 +
        peerMeanDrift ty π i * (T : ℝ) * (-(ty i).θ * q) +
        (int2 + (int3 + int4 + (1 / 2 : ℝ) * c0 ^ 2 * (T : ℝ)) +
          (1 / 2 : ℝ) * (ty i).θ ^ 2 * q ^ 2 * peerMeanIdioVolSq ty π i * (T : ℝ)) =
        (int1 + int2 + int3 + int4) + C_t * (T : ℝ) := by dsimp only [C_t]; ring
    rw [hsplit, hconst_T C_t]
    have h_sum_int : ∫ s in Set.Ioc 0 T,
        ((((ty i).r + φ_hat ((s, ω), 0) * ((ty i).κ - (ty i).r)) * q +
          (q * (q - 1) / 2) * ((ty i).σ ^ 2 * φ_hat ((s, ω), 0) ^ 2)) +
          (q * (q - 1) / 2) * ((ty i).σ₀ ^ 2 * φ_hat ((s, ω), 0) ^ 2) +
          (q * (ty i).σ₀ * c0) * φ_hat ((s, ω), 0)) + C_t ∂nnvolume =
        (int1 + int2 + int3 + int4) + ∫ _s in Set.Ioc 0 T, C_t ∂nnvolume := by
      have ha12 := integral_add h_int1 h_int2
      have ha123 := integral_add (h_int1.add h_int2) h_int3
      have ha1234 := integral_add ((h_int1.add h_int2).add h_int3) h_int4
      have ha12345 := integral_add (((h_int1.add h_int2).add h_int3).add h_int4)
        (integrable_const C_t)
      dsimp only [Pi.add_apply] at ha12 ha123 ha1234 ha12345
      dsimp only [int1, int2, int3, int4]; linarith
    rw [← h_sum_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [C_t, c0, q]
    rw [multiAgentVerifyDrift0_apply, multiAgentMConst_def, multiAgentVerifyCConst_none]
    ring
  calc _ = multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T *
        Real.exp (-((T : ℝ) * q * ((ty i).r + multiAgentMConst ν ty barPhi π i))) *
        (q * relUtilityReal (ty i).α (ty i).θ (Real.exp E_x * Si * S0 * Real.exp E_Jx)
          (Real.exp P_exp)) := by
        change ((ty i).x₀ * peerInitialGeomMean ty i ^ (-(ty i).θ)) ^ q *
          relUtilityReal (ty i).α (ty i).θ (Real.exp E_x * Si * S0 * Real.exp E_Jx)
            (Real.exp P_exp) = _
        rw [hV_eq]; ring
    _ = multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T *
        (Real.exp (-((T : ℝ) * q * ((ty i).r + multiAgentMConst ν ty barPhi π i))) *
          Real.exp (E_x * q) * Real.exp (peerMeanDrift ty π i * (T : ℝ) * (-(ty i).θ * q))) *
        (Si ^ q * (S0 ^ q * Real.exp (peerMeanCommonVol ty π i * B none T ω * (-(ty i).θ * q))) *
          Real.exp (B_j * (-(ty i).θ * q))) *
        (Real.exp (E_Jx * q) * Real.exp (E_Jp * (-(ty i).θ * q))) := by
        rw [hAx_rel]; dsimp only [P_exp]
        simp only [add_mul, Real.exp_add]; ring
    _ = _ := by
        rw [hWi_eq, hW0_eq, hWj_prod, show (W (some i)).stochasticExp (c_fn (some i)) T ω *
            Real.exp ((q * (q - 1) / 2) * itoQuadVar H_i T ω) * ((W none).stochasticExp (c_fn none)
            T ω * Real.exp ((q * (q - 1) / 2) * itoQuadVar H_0 T ω +
            itoCovariation (fun s ω' ↦ q * H_0 s ω') (fun _ _ ↦ c0) T ω +
            (1 / 2 : ℝ) * c0 ^ 2 * (T : ℝ))) * ((∏ j ∈ Finset.univ.erase i,
            (W (some j)).stochasticExp (c_fn (some j)) T ω) * Real.exp ((1 / 2 : ℝ) *
            (ty i).θ ^ 2 * q ^ 2 * peerMeanIdioVolSq ty π i * (T : ℝ))) =
            (∏ k, (W k).stochasticExp (c_fn k) T ω) * Real.exp QV_rest by
          rw [hprod_B]; dsimp only [QV_rest]; simp only [Real.exp_add]; ring,
          hpoi_comb]
        have hre : Real.exp (-((T : ℝ) * q * ((ty i).r + multiAgentMConst ν ty barPhi π i))) *
            Real.exp (E_x * q) * Real.exp (peerMeanDrift ty π i * (T : ℝ) * (-(ty i).θ * q)) *
            ((∏ k, (W k).stochasticExp (c_fn k) T ω) * Real.exp QV_rest) =
            Real.exp (-((T : ℝ) * q * ((ty i).r + multiAgentMConst ν ty barPhi π i)) + E_x * q +
              peerMeanDrift ty π i * (T : ℝ) * (-(ty i).θ * q) + QV_rest) *
            ∏ k, (W k).stochasticExp (c_fn k) T ω := by
          simp only [Real.exp_add]; ring
        rw [show multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T *
            (Real.exp (-((T : ℝ) * q * ((ty i).r + multiAgentMConst ν ty barPhi π i))) *
              Real.exp (E_x * q) * Real.exp (peerMeanDrift ty π i * (T : ℝ) * (-(ty i).θ * q))) *
            ((∏ k, (W k).stochasticExp (c_fn k) T ω) * Real.exp QV_rest) *
            Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (multiAgentVerifyKernel ty π i
              ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω)) =
            multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T *
            (Real.exp (-((T : ℝ) * q * ((ty i).r + multiAgentMConst ν ty barPhi π i))) *
              Real.exp (E_x * q) * Real.exp (peerMeanDrift ty π i * (T : ℝ) * (-(ty i).θ * q)) *
              ((∏ k, (W k).stochasticExp (c_fn k) T ω) * Real.exp QV_rest)) *
            Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (multiAgentVerifyKernel ty π i
              ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω)) by ring,
          hre, hdr_comb]
        dsimp only [c_fn]; ring

end ExpLevyDecomposition

end Papers.arxiv_2503_16039

end
