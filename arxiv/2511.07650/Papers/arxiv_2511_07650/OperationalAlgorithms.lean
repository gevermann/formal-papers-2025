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
public import Papers.arxiv_2511_07650.FiniteBufferQueue
public import Papers.arxiv_2511_07650.FiniteBufferVolterraDet
public import Papers.arxiv_2511_07650.ZeroBufferQueue
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2511_07650.FiniteBufferAdaptedness
import Papers.arxiv_2511_07650.FiniteBufferMeasurability
import Papers.arxiv_2511_07650.FiniteBufferVolterra
import Papers.arxiv_2511_07650.PointProcessQueue
import Papers.arxiv_2511_07650.Volterra
import Papers.arxiv_2511_07650.ZeroBufferMeasurability
import Papers.arxiv_2511_07650.ZeroBufferVolterra

/-!
# Zero-Buffer Flow-Balance Remarks, Euler Algorithms 1–2, and Empty-Start Acceptance Limits

Formalizes the remaining analytical remarks in Section 3.2 and the numerical discretization and
scaled empty-start equations in Section 5.1–5.2 of `arXiv:2511.07650v2` (`queue_loss_v2.tex`):

- Remark `\label{rk:exit-time}` (`zeroBuffer_rightExit_iff_of_cap`, `zeroBuffer_rightExit_iff`):
  flow-balance integral & a.e. derivative identity, `d ≤ λ` a.e. on `{ρ = c}`, and right-exit
  equivalence at `t₀ ∈ [0, T)` with `ρ t₀ = c`.
- Remark `\label{eq:f,g>0}` (`zeroBuffer_lam_pos_ae_on_full_of_cap`,
  `zeroBuffer_lam_pos_ae_on_full`): strict positivity `0 < λ t` a.e. on `{ρ = c}` when `f, g > 0`
  a.e. on the positive survival support.
- Section 5.1 Algorithms 1 and 2 (`\label{alg:1}`, `\label{alg:2}`): explicit Euler schemes
  `algZeroBufferRho`/`algZeroBufferZ` and `algFiniteBufferRho`/`algFiniteBufferEta`/
  `algFiniteBufferD`/`algFiniteBufferZ1`/`algFiniteBufferZ2`/`algFiniteBufferZ3`, together with
  step equations, `[0, 1]` selector bounds, nonnegativity invariants, and the four-regime branching
  law.
- Section 5.2.1–5.2.2 empty-start canonical characterization (`\label{eq:rho-c}`–`\label{eq:d-c}`,
  `\label{eq:rho-c-b}`–`\label{eq:w-c-b}`) and acceptance-probability corollaries
  (`\label{eq:ap-conv-1}`, `\label{eq:ap-conv-2}`).

-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section Helpers

private lemma ae_zero_one_of_env {T c : ℝ} {ρ z : ℝ → ℝ}
    (hz : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z u ∧ z u ≤ 1 :=
  hz.mono fun _ hu ↦ ⟨le_trans (by split_ifs <;> norm_num) hu.1, hu.2⟩

private lemma measurable_clamp_ae_eq {μ : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AEStronglyMeasurable f μ) (hbd : ∀ᵐ u ∂μ, a ≤ f u ∧ f u ≤ b) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ u, a ≤ g u ∧ g u ≤ b) ∧ f =ᵐ[μ] g := by
  refine ⟨fun u ↦ max a (min b (hf.mk f u)), measurable_const.max (measurable_const.min
    hf.stronglyMeasurable_mk.measurable), fun u ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
    ?_⟩
  filter_upwards [hf.ae_eq_mk, hbd] with u hu h; rw [← hu, min_eq_right h.2, max_eq_right h.1]

private lemma setIntegral_Ioc_sub {T : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T) volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ u in Ioc 0 b, f u) - ∫ u in Ioc 0 a, f u = ∫ u in Ioc a b, f u := by
  have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right (hab.trans hb)))
    (hf.mono_set ((Ioc_subset_Ioc_left ha).trans (Ioc_subset_Ioc_right hb)))
  rw [Ioc_union_Ioc_eq_Ioc ha hab] at hun; linarith

private lemma integrableOn_mul_lam {T : ℝ} {lam z : ℝ → ℝ} (hm : Measurable lam)
    (hnn : ∀ u, 0 ≤ lam u) (hint : IntegrableOn lam (Ioc 0 T) volume)
    (hzm : AEStronglyMeasurable z (volume.restrict (Icc 0 T)))
    (hzb : ∀ᵐ u ∂(volume.restrict (Icc 0 T)), 0 ≤ z u ∧ z u ≤ 1) :
    IntegrableOn (fun u ↦ z u * lam u) (Ioc 0 T) volume := by
  rw [IntegrableOn, restrict_Ioc_eq_restrict_Icc] at hint ⊢
  refine hint.mono' (hzm.mul hm.aestronglyMeasurable) (hzb.mono fun u hu ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (hnn u)]
  exact mul_le_of_le_one_left (hnn u) hu.2

private lemma integral_survival_eq_sub_kernel {T : ℝ} {G : Measure ℝ} [IsProbabilityMeasure G]
    [NullSingletonClass G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ u in Ioc 0 t, f u * (1 - (cdf G (t - u) : ℝ))) =
      (∫ u in Ioc 0 t, f u) - ∫ u in Ioc 0 t, f u * ∫ x in Ioc 0 (t - u), g x := by
  have hcdf_m : Measurable (fun u ↦ (cdf G (t - u) : ℝ)) :=
    ((Measure.continuous_cdf_of_noAtoms G).comp (continuous_const.sub continuous_id)).measurable
  have hf_sub := hf.mono_set (Ioc_subset_Ioc_right ht.2)
  have hi_cdf : IntegrableOn (fun u ↦ f u * (cdf G (t - u) : ℝ)) (Ioc 0 t) volume :=
    hf_sub.norm.mono' (hf_sub.aestronglyMeasurable.mul hcdf_m.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        simp_rw [Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg (cdf_nonneg G _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (cdf_le_one G _))
  rw [show (∫ u in Ioc 0 t, f u * (1 - (cdf G (t - u) : ℝ))) = (∫ u in Ioc 0 t, f u) -
      ∫ u in Ioc 0 t, f u * (cdf G (t - u) : ℝ) by
      rw [← integral_sub hf_sub hi_cdf]; exact setIntegral_congr_fun measurableSet_Ioc
        fun _ _ ↦ by ring]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
    rw [hG.cdf_eq_integral (sub_nonneg.mpr hu.2)]

private lemma measurePreserving_sub_left_vol (c : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ c - x) volume volume := by
  have heq : (fun x : ℝ ↦ c - x) = (fun y : ℝ ↦ c + y) ∘ ((-1 : ℝ) * ·) := by
    ext x; simp [sub_eq_add_neg]
  have hneg : MeasurePreserving ((-1 : ℝ) * ·) volume volume :=
    ⟨by fun_prop, by
      have hm := Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)
      simpa using hm⟩
  rw [heq]
  exact (measurePreserving_add_left volume c).comp hneg

private lemma ae_integrableOn_conv_fiber {T : ℝ} {k g : ℝ → ℝ}
    (hk : IntegrableOn k (Ioc 0 T) volume) (hg : IntegrableOn g (Ioc 0 T) volume) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), IntegrableOn (fun u ↦ k u * g (t - u)) (Ioc 0 t) volume := by
  let k₀ := hk.aestronglyMeasurable.mk k; let g₀ := hg.aestronglyMeasurable.mk g
  have hk_ae : k =ᵐ[volume.restrict (Ioc 0 T)] k₀ := hk.aestronglyMeasurable.ae_eq_mk
  have hg_ae : g =ᵐ[volume.restrict (Ioc 0 T)] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ T}
  have hk₀_m : Measurable k₀ := hk.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_m : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hS_m : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
  let Fm : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p : ℝ × ℝ ↦ ‖k₀ p.1 * g₀ (p.2 - p.1)‖ₑ
  have hFm_m : Measurable Fm := ((hk₀_m.comp measurable_fst).mul
    (hg₀_m.comp (measurable_snd.sub measurable_fst))).eNorm.indicator hS_m
  have hl_fin : (∫⁻ s in Ioc 0 T, ∫⁻ u in Ioc 0 s, ‖k₀ u * g₀ (s - u)‖ₑ) < ∞ := by
    have heq (s : ℝ) (hs : s ∈ Ioc 0 T) :
        (∫⁻ u in Ioc 0 s, ‖k₀ u * g₀ (s - u)‖ₑ) = ∫⁻ u : ℝ, Fm (u, s) := by
      have hfn : (fun u : ℝ ↦ Fm (u, s)) = (Ioo 0 s).indicator (fun u ↦ ‖k₀ u * g₀ (s - u)‖ₑ) := by
        ext u; dsimp only [Fm]; by_cases hu : u ∈ Ioo 0 s
        · rw [indicator_of_mem (show (u, s) ∈ S from ⟨hu.1, hu.2, hs.2⟩), indicator_of_mem hu]
        · rw [indicator_of_notMem (by rintro ⟨h0, h1, _⟩; exact hu ⟨h0, h1⟩),
            indicator_of_notMem hu]
      rw [hfn, lintegral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc]
    have hl1 : ∫⁻ u in Ioc 0 T, ‖k₀ u‖ₑ < ∞ := by
      rw [← lintegral_congr_ae (hk_ae.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]; exact hk.2
    have hl2 : ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ < ∞ := by
      rw [← lintegral_congr_ae (hg_ae.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]; exact hg.2
    have hswap : (∫⁻ s in Ioc 0 T, ∫⁻ u in Ioc 0 s, ‖k₀ u * g₀ (s - u)‖ₑ) =
        ∫⁻ u in Ioc 0 T, ∫⁻ s in Ioc u T, ‖k₀ u‖ₑ * ‖g₀ (s - u)‖ₑ := by
      calc (∫⁻ s in Ioc 0 T, ∫⁻ u in Ioc 0 s, ‖k₀ u * g₀ (s - u)‖ₑ)
          = ∫⁻ s in Ioc 0 T, ∫⁻ u : ℝ, Fm (u, s) :=
            setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ heq s hs
        _ = ∫⁻ s : ℝ, ∫⁻ u : ℝ, Fm (u, s) := by
            rw [← lintegral_indicator measurableSet_Ioc]
            refine lintegral_congr fun s ↦ ?_; by_cases hs : s ∈ Ioc 0 T
            · rw [indicator_of_mem hs]
            · rw [indicator_of_notMem hs]; symm
              refine (lintegral_eq_zero_iff (hFm_m.comp
                (measurable_id.prodMk measurable_const))).mpr (ae_of_all _ fun u ↦ ?_)
              dsimp only [Fm]
              exact indicator_of_notMem (fun (h : (u, s) ∈ S) ↦ hs ⟨h.1.trans h.2.1, h.2.2⟩) _
        _ = ∫⁻ u : ℝ, ∫⁻ s : ℝ, Fm (u, s) :=
            (lintegral_prod_symm Fm hFm_m.aemeasurable).symm.trans
              (lintegral_prod Fm hFm_m.aemeasurable)
        _ = ∫⁻ u in Ioc 0 T, ∫⁻ s in Ioc u T, ‖k₀ u‖ₑ * ‖g₀ (s - u)‖ₑ := by
            rw [← lintegral_indicator measurableSet_Ioc]
            refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ Ioc 0 T
            · rw [indicator_of_mem hu]; have hfn : (fun s : ℝ ↦ Fm (u, s)) =
                  (Ioc u T).indicator (fun s ↦ ‖k₀ u‖ₑ * ‖g₀ (s - u)‖ₑ) := by
                ext s; dsimp only [Fm]; by_cases hs : s ∈ Ioc u T
                · rw [indicator_of_mem (show (u, s) ∈ S from ⟨hu.1, hs.1, hs.2⟩),
                    indicator_of_mem hs, eNorm_mul]
                · rw [indicator_of_notMem (by rintro ⟨_, h1, h2⟩; exact hs ⟨h1, h2⟩),
                    indicator_of_notMem hs]
              rw [hfn, lintegral_indicator measurableSet_Ioc]
            · rw [indicator_of_notMem hu]
              refine (lintegral_eq_zero_iff (hFm_m.comp
                (measurable_const.prodMk measurable_id))).mpr (ae_of_all _ fun s ↦ ?_)
              dsimp only [Fm]
              exact indicator_of_notMem (fun (h : (u, s) ∈ S) ↦ hu ⟨h.1, h.2.1.le.trans h.2.2⟩) _
    rw [hswap]
    have hbd (u : ℝ) (hu : u ∈ Ioc 0 T) :
        (∫⁻ s in Ioc u T, ‖k₀ u‖ₑ * ‖g₀ (s - u)‖ₑ) ≤ ‖k₀ u‖ₑ * ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ := by
      rw [lintegral_const_mul _ (by fun_prop)]
      refine mul_le_mul_right ?_ _
      have hmap : ∫⁻ s in Ioc u T, ‖g₀ (s - u)‖ₑ = ∫⁻ x in Ioc 0 (T - u), ‖g₀ x‖ₑ := by
        have hmp := ((measurePreserving_sub_right volume u).lintegral_comp_emb
          (measurableEmbedding_subRight u) ((Ioc 0 (T - u)).indicator fun x ↦ ‖g₀ x‖ₑ)).symm
        simp only [lintegral_indicator measurableSet_Ioc] at hmp
        rw [← lintegral_indicator measurableSet_Ioc, hmp]
        refine lintegral_congr fun s ↦ ?_
        simp only [Set.indicator_apply, mem_Ioc, sub_pos, tsub_le_iff_right]
        by_cases hs : u < s ∧ s ≤ T <;> simp [hs]
      rw [hmap]
      exact lintegral_mono_set (Ioc_subset_Ioc_right (sub_le_self T hu.1.le))
    calc (∫⁻ u in Ioc 0 T, ∫⁻ s in Ioc u T, ‖k₀ u‖ₑ * ‖g₀ (s - u)‖ₑ)
        ≤ ∫⁻ u in Ioc 0 T, ‖k₀ u‖ₑ * ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ :=
          setLIntegral_mono' measurableSet_Ioc hbd
      _ = (∫⁻ u in Ioc 0 T, ‖k₀ u‖ₑ) * ∫⁻ x in Ioc 0 T, ‖g₀ x‖ₑ := by
          rw [lintegral_mul_const _ hk₀_m.eNorm]
      _ < ∞ := ENNReal.mul_lt_top hl1 hl2
  let S₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}
  have hS₀_m : MeasurableSet S₀ :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hG_m : Measurable fun p : ℝ × ℝ ↦ S₀.indicator (fun p ↦ ‖k₀ p.2 * g₀ (p.1 - p.2)‖ₑ) p :=
    ((hk₀_m.comp measurable_snd).mul
      (hg₀_m.comp (measurable_fst.sub measurable_snd))).eNorm.indicator hS₀_m
  have hfun_m : Measurable fun s ↦ ∫⁻ u in Ioc 0 s, ‖k₀ u * g₀ (s - u)‖ₑ := by
    have heq : (fun s ↦ ∫⁻ u in Ioc 0 s, ‖k₀ u * g₀ (s - u)‖ₑ) =
        fun s ↦ ∫⁻ u, S₀.indicator (fun p : ℝ × ℝ ↦ ‖k₀ p.2 * g₀ (p.1 - p.2)‖ₑ) (s, u) := by
      ext s
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ioc 0 s
      · rw [indicator_of_mem hu, indicator_of_mem (show (s, u) ∈ S₀ from hu)]
      · rw [indicator_of_notMem hu, indicator_of_notMem (show (s, u) ∉ S₀ from hu)]
    rw [heq]
    exact hG_m.lintegral_prod_right'
  have hae := ae_lt_top hfun_m hl_fin.ne
  have h2 : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      (fun u ↦ g (s - u)) =ᵐ[volume.restrict (Ioc 0 s)] fun u ↦ g₀ (s - u) := by
    have hg_vol : ∀ᵐ x ∂volume, x ∈ Ioc 0 T → g x = g₀ x :=
      (ae_restrict_iff' measurableSet_Ioc).mp hg_ae
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun s hs ↦ by
      have hae_s := (measurePreserving_sub_left_vol s).quasiMeasurePreserving.ae hg_vol
      rw [← restrict_Ico_eq_restrict_Ioc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
      exact hae_s.mono fun u hu huI ↦ hu ⟨sub_pos.mpr huI.2, by linarith [huI.1, hs.2]⟩
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [hae, h2, ae_restrict_mem measurableSet_Ioc] with s hs_fin hgs hsI
  have hae_eq : (fun u ↦ k u * g (s - u)) =ᵐ[volume.restrict (Ioc 0 s)]
      fun u ↦ k₀ u * g₀ (s - u) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hsI.2) hk_ae, hgs]
      with u hku hgu; rw [hku, hgu]
  exact IntegrableOn.congr_fun_ae ⟨(hk₀_m.mul
    (hg₀_m.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, hs_fin⟩ hae_eq.symm

private lemma isOrderly_of_prm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ → ℝ}
    (hnn : ∀ u, 0 ≤ lam u) (hint : ∀ S ≥ 0, IntegrableOn lam (Ioc 0 S) volume)
    {A : ℕ → Ω → Measure ℝ} (hA : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
      (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)))) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ((A n ω).restrict (Ioi 0)).IsIntegerValued ∧
      (∀ x > 0, A n ω {x} ≤ 1) ∧ (∀ S ≥ 0, A n ω (Ioc 0 S) < ∞) :=
  ae_all_iff.mpr fun n ↦ @isOrderlyCountingMeasure_of_isPoissonRandomMeasure Ω _ P (A n)
    (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))) (hA n) ⟨fun x ↦ by
      rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
        measure_singleton, zero_smul, lintegral_zero_measure]⟩
    fun S hS ↦ by
      rw [withDensity_apply _ measurableSet_Ioc, show (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u)) =
        fun u ↦ ‖(n : ℝ) * lam u‖ₑ by ext u; rw [← ofReal_norm, Real.norm_of_nonneg
          (mul_nonneg (Nat.cast_nonneg n) (hnn u))]]
      exact ((hint S hS).const_mul (n : ℝ)).2

end Helpers

/-! ### Flow-balance remarks (`\label{rk:exit-time}` and `\label{eq:f,g>0}`) -/

section ZeroBufferRemarks

variable {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
  (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
  {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
include hT hlam_meas hlam_nn hlam_int hG

/-- **Remark `\label{rk:exit-time}` (`c`-scaled)**: flow-balance representation
`ρ t = ρ₀ + ∫_0^t (z u * λ u - d u) du` with `HasDerivAt ρ (z t * λ t - d t) t` a.e. on `(0, T)`,
capacity inequality `d t ≤ λ t` a.e. on `{ρ = c}`, and right-exit equivalence at `t₀ ∈ [0, T)`
where `ρ t₀ = c`. -/
theorem zeroBuffer_rightExit_iff_of_cap {c ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {F_lim : Measure ℝ}
    [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f) {ρ z : ℝ → ℝ}
    (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
    (hz_m : AEStronglyMeasurable z (volume.restrict (Icc 0 T))) (hz_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    let d : ℝ → ℝ := fun t ↦ ρ₀ * f t + ∫ u in Ioc 0 t, z u * lam u * g (t - u)
    (∀ t ∈ Icc 0 T, ρ t = ρ₀ + ∫ s in Ioc 0 t, (z s * lam s - d s)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasDerivAt ρ (z t * lam t - d t) t) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ρ t = c → d t ≤ lam t) ∧
      ∀ t₀ ∈ Ico 0 T, ρ t₀ = c →
        ((∀ ε > 0, ∃ u ∈ Ioc t₀ (min T (t₀ + ε)), ρ u < c) ↔
          ∀ ε > 0, volume {s ∈ Ioc t₀ (min T (t₀ + ε)) | lam s < d s} ≠ 0) := by
  intro d
  have : NullSingletonClass G := hG.nullSingletonClass
  have : NullSingletonClass F_lim := hF_lim.nullSingletonClass
  have hz_01 := ae_zero_one_of_env hz_env
  have hzl_int := integrableOn_mul_lam hlam_meas hlam_nn hlam_int hz_m hz_01
  have hconv_int := integrableOn_conv_Ioc hT hzl_int (hG.integrableOn_Ioc T)
  have hd_int : IntegrableOn d (Ioc 0 T) volume :=
    ((hF_lim.integrableOn_Ioc T).const_mul ρ₀).add hconv_int
  have hdiff_int := hzl_int.sub hd_int
  have hflow (t : ℝ) (ht : t ∈ Icc 0 T) : ρ t = ρ₀ + ∫ s in Ioc 0 t, (z s * lam s - d s) := by
    have hF_eq : ρ₀ * (1 - (cdf F_lim t : ℝ)) = ρ₀ - ∫ s in Ioc 0 t, ρ₀ * f s := by
      rw [hF_lim.survival_eq_one_sub_integral ht.1, mul_sub, mul_one, integral_const_mul]
    have hG_eq : (∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) =
        ∫ u in Ioc 0 t, (z u * lam u) * (1 - (cdf G (t - u) : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have hsub : ∫ s in Ioc 0 t, (z s * lam s - d s) = (∫ s in Ioc 0 t, z s * lam s) -
        ((∫ s in Ioc 0 t, ρ₀ * f s) + ∫ s in Ioc 0 t, ∫ u in Ioc 0 s, z u * lam u * g (s - u)) := by
      rw [integral_sub (hzl_int.mono_set (Ioc_subset_Ioc_right ht.2))
        (hd_int.mono_set (Ioc_subset_Ioc_right ht.2)), integral_add
        (((hF_lim.integrableOn_Ioc T).mono_set (Ioc_subset_Ioc_right ht.2)).const_mul ρ₀)
        (hconv_int.mono_set (Ioc_subset_Ioc_right ht.2))]
    rw [hρ_eq t ht, hF_eq, hG_eq, integral_survival_eq_sub_kernel hG hzl_int ht,
      integral_Ioc_mul_kernelIntegral_eq hzl_int (hG.integrableOn_Ioc T) ht, hsub]; ring
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasDerivAt ρ (z t * lam t - d t) t := by
    filter_upwards [ae_hasDerivAt_integral_Ioc hT hdiff_int, ae_restrict_mem measurableSet_Ioo]
      with t hdt htI
    exact (HasDerivAt.const_add ρ₀ hdt).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioo_mem_nhds htI.1 htI.2) fun s hs ↦ hflow s ⟨hs.1.le, hs.2.le⟩)
  have hchar := (zeroBuffer_volterra_char_of_cap hT hlam_meas hlam_nn hlam_int hG hρ₀ hF_lim
    hρ_bd hz_m hz_env hρ_eq).1
  have hle_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ρ t = c → d t ≤ lam t := by
    filter_upwards [hchar, hz_01] with t htc hz01 hρc
    have hlt : ¬ ρ t < c := by rw [hρc]; exact lt_irrefl c
    simp only [hlt, ↓reduceIte] at htc; dsimp only [d]; rw [← htc]
    exact mul_le_of_le_one_left (hlam_nn t) hz01.2
  have hcont : ContinuousOn ρ (Icc 0 T) :=
    ((continuousOn_const (c := ρ₀)).add (continuousOn_integral_Ioc hT hdiff_int)).congr
      fun t ht ↦ hflow t ht
  have hset_eq (t₀ ε : ℝ) : {a | ¬ d a ≤ lam a} ∩ Ioc t₀ (min T (t₀ + ε)) =
      {s ∈ Ioc t₀ (min T (t₀ + ε)) | lam s < d s} := by ext s; simp [not_le, and_comm]
  refine ⟨hflow, hderiv, hle_ae, fun t₀ ht₀ ht₀c ↦ ⟨fun hexit ε hε hvol0 ↦ ?_, fun hpos ↦ ?_⟩⟩
  · have hbT : min T (t₀ + ε) ≤ T := min_le_left _ _
    have hsub := Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1 hbT)
    have hd_le_ae : ∀ᵐ s ∂(volume.restrict (Ioc t₀ (min T (t₀ + ε)))), d s ≤ lam s := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc, hset_eq]; exact hvol0
    have hρ_int (u v : ℝ) (hu : t₀ ≤ u) (huv : u ≤ v) (hv : v ≤ min T (t₀ + ε)) :
        ρ v - ρ u = ∫ s in Ioc u v, (z s * lam s - d s) := by
      have he := setIntegral_Ioc_sub hdiff_int (ht₀.1.trans hu) huv (hv.trans hbT)
      dsimp only [Pi.sub_apply] at he
      linarith [hflow u ⟨ht₀.1.trans hu, (huv.trans hv).trans hbT⟩,
        hflow v ⟨(ht₀.1.trans hu).trans huv, hv.trans hbT⟩, he]
    have hρ_ge := const_le_integral_Ioc_of_ae_deriv_ge_zero (c := c) (K := ρ)
      (hcont.mono (Icc_subset_Icc ht₀.1 hbT)) hρ_int ht₀c.ge (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hz_env, hd_le_ae]
          with s hzs hdle hlt
        have hz1 : z s = 1 := le_antisymm hzs.2 (by simpa [hlt] using hzs.1)
        rw [hz1, one_mul]; linarith)
    obtain ⟨u, hu, hult⟩ := hexit ε hε
    exact (hρ_ge u ⟨hu.1.le, hu.2⟩).not_gt hult
  · by_contra hnot; push Not at hnot; obtain ⟨ε, hε, hall⟩ := hnot
    have hsub := Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1 (min_le_left T (t₀ + ε)))
    have hd_le_ae : ∀ᵐ s ∂(volume.restrict (Ioc t₀ (min T (t₀ + ε)))), d s ≤ lam s :=
      ((ae_restrict_of_ae_restrict_of_subset hsub hle_ae).and
        (ae_restrict_mem measurableSet_Ioc)).mono fun s ⟨hs, hsI⟩ ↦
          hs (le_antisymm (hρ_bd s (hsub hsI)).2 (hall s hsI))
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc, hset_eq] at hd_le_ae
    exact hpos ε hε hd_le_ae

/-- **Remark `\label{rk:exit-time}` (unit capacity `c = 1`)**: flow-balance and right-exit
characterization for the unit-capacity zero-buffer system. -/
theorem zeroBuffer_rightExit_iff {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {F_lim : Measure ℝ}
    [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f) {ρ z : ℝ → ℝ}
    (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1)
    (hz_m : AEStronglyMeasurable z (volume.restrict (Icc 0 T))) (hz_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < 1 then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    let d : ℝ → ℝ := fun t ↦ ρ₀ * f t + ∫ u in Ioc 0 t, z u * lam u * g (t - u)
    (∀ t ∈ Icc 0 T, ρ t = ρ₀ + ∫ s in Ioc 0 t, (z s * lam s - d s)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), HasDerivAt ρ (z t * lam t - d t) t) ∧
      (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ρ t = 1 → d t ≤ lam t) ∧
      ∀ t₀ ∈ Ico 0 T, ρ t₀ = 1 →
        ((∀ ε > 0, ∃ u ∈ Ioc t₀ (min T (t₀ + ε)), ρ u < 1) ↔
          ∀ ε > 0, volume {s ∈ Ioc t₀ (min T (t₀ + ε)) | lam s < d s} ≠ 0) :=
  zeroBuffer_rightExit_iff_of_cap hT hlam_meas hlam_nn hlam_int hG hρ₀ hF_lim hρ_bd hz_m hz_env
    hρ_eq

/-- **Remark `\label{eq:f,g>0}` (`c`-scaled)**: if `f > 0` a.e. where `1 - F > 0` and `g > 0` a.e.
where `1 - G > 0`, then `0 < λ t` for a.e. `t ∈ [0, T]` with `ρ t = c > 0`. -/
theorem zeroBuffer_lam_pos_ae_on_full_of_cap {c ρ₀ : ℝ} (hc : 0 < c) (hρ₀ : 0 ≤ ρ₀)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    (hf_pos : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), 0 < 1 - (cdf F_lim t : ℝ) → 0 < f t)
    (hg_pos : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), 0 < 1 - (cdf G t : ℝ) → 0 < g t) {ρ z : ℝ → ℝ}
    (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
    (hz_m : AEStronglyMeasurable z (volume.restrict (Icc 0 T))) (hz_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ρ t = c → 0 < lam t := by
  have hz_01 := ae_zero_one_of_env hz_env
  have hzl_int := integrableOn_mul_lam hlam_meas hlam_nn hlam_int hz_m hz_01
  have hfib := ae_integrableOn_conv_fiber hzl_int (hG.integrableOn_Ioc T)
  have hchar := (zeroBuffer_volterra_char_of_cap hT hlam_meas hlam_nn hlam_int hG hρ₀ hF_lim
    hρ_bd hz_m hz_env hρ_eq).1
  have hg_vol : ∀ᵐ x ∂volume, x ∈ Icc 0 T → 0 < 1 - (cdf G x : ℝ) → 0 < g x :=
    (ae_restrict_iff' measurableSet_Icc).mp hg_pos
  filter_upwards [ae_restrict_mem measurableSet_Icc, hchar, hf_pos, hfib, hz_01] with
      t ht hzt hft hfibt hz01 hρc
  have hzt_pos : 0 < z t * lam t := by
    have hlt : ¬ ρ t < c := by rw [hρc]; exact lt_irrefl c
    simp only [hlt, ↓reduceIte] at hzt; rw [hzt]
    have hsum : 0 < ρ₀ * (1 - (cdf F_lim t : ℝ)) +
        ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u := by
      rw [← hρ_eq t ht, hρc]; exact hc
    have ht1_nn : 0 ≤ ρ₀ * (1 - (cdf F_lim t : ℝ)) :=
      mul_nonneg hρ₀ (sub_nonneg.mpr (cdf_le_one F_lim t))
    have ht2_nn : 0 ≤ ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u :=
      setIntegral_nonneg_of_ae_restrict ((ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hz_01).mono fun u hu ↦
          mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr (cdf_le_one G _))) (hlam_nn u))
    have hconv_nn : 0 ≤ ∫ u in Ioc 0 t, z u * lam u * g (t - u) :=
      setIntegral_nonneg_of_ae_restrict ((ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hz_01).mono fun u hu ↦
          mul_nonneg (mul_nonneg hu.1 (hlam_nn u)) (hG.1 _))
    rcases lt_or_eq_of_le ht1_nn with hp1 | h01
    · have hf_gt : 0 < ρ₀ * f t := by
        have hpos_ρ : 0 < ρ₀ := lt_of_le_of_ne hρ₀ fun h ↦ by simp [← h] at hp1
        have hpos_f : 0 < 1 - (cdf F_lim t : ℝ) :=
          lt_of_le_of_ne (sub_nonneg.mpr (cdf_le_one F_lim t)) fun h ↦ by simp [← h] at hp1
        exact mul_pos hpos_ρ (hft hpos_f)
      linarith
    · have hp2 : 0 < ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u := by linarith
      rcases lt_or_eq_of_le hconv_nn with hp_conv | h0_conv
      · have hpf_nn : 0 ≤ ρ₀ * f t := mul_nonneg hρ₀ (hF_lim.1 t); linarith
      · exfalso
        have hae_nn : ∀ᵐ u ∂(volume.restrict (Ioc 0 t)), 0 ≤ z u * lam u * g (t - u) :=
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_right ht.2)) hz_01).mono fun u hu ↦
              mul_nonneg (mul_nonneg hu.1 (hlam_nn u)) (hG.1 _)
        have hconv_zero : (fun u ↦ z u * lam u * g (t - u)) =ᵐ[volume.restrict (Ioc 0 t)] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hae_nn hfibt).mp h0_conv.symm
        have hg_sub : ∀ᵐ u ∂(volume.restrict (Ioc 0 t)),
            0 < 1 - (cdf G (t - u) : ℝ) → 0 < g (t - u) := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact ((measurePreserving_sub_left_vol t).quasiMeasurePreserving.ae
            hg_vol).mono fun u hu huI ↦ hu ⟨sub_nonneg.mpr huI.2, by linarith [huI.1, ht.2]⟩
        have hsurv_zero : (fun u ↦ z u * (1 - (cdf G (t - u) : ℝ)) * lam u)
            =ᵐ[volume.restrict (Ioc 0 t)] 0 := by
          filter_upwards [hconv_zero, hg_sub, ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hz_01] with u hcz hgu hz_u
          rcases eq_or_lt_of_le (mul_nonneg hz_u.1 (hlam_nn u)) with hzl0 | hzl_pos
          · simp only [Pi.zero_apply]; rw [mul_right_comm, ← hzl0, zero_mul]
          · have hg0 : g (t - u) = 0 := (mul_eq_zero.mp hcz).resolve_left hzl_pos.ne'
            have hs0 : 1 - (cdf G (t - u) : ℝ) = 0 := le_antisymm
              (by by_contra hgt; push Not at hgt; exact (hgu hgt).ne' hg0)
              (sub_nonneg.mpr (cdf_le_one G _))
            simp only [Pi.zero_apply]; rw [hs0, mul_zero, zero_mul]
        have hint0 := integral_congr_ae hsurv_zero
        simp only [Pi.zero_apply, integral_zero] at hint0; linarith
  exact lt_of_le_of_ne (hlam_nn t) fun hl0 ↦
    by rw [← hl0, mul_zero] at hzt_pos; exact lt_irrefl 0 hzt_pos

/-- **Remark `\label{eq:f,g>0}` (unit capacity `c = 1`)**: strict positivity `0 < λ t` a.e. on
`{ρ = 1}` when `f, g > 0` a.e. on the positive survival support. -/
theorem zeroBuffer_lam_pos_ae_on_full {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {F_lim : Measure ℝ}
    [IsProbabilityMeasure F_lim] {f : ℝ → ℝ} (hF_lim : HasDensityOnPos F_lim f)
    (hf_pos : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), 0 < 1 - (cdf F_lim t : ℝ) → 0 < f t)
    (hg_pos : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), 0 < 1 - (cdf G t : ℝ) → 0 < g t) {ρ z : ℝ → ℝ}
    (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ 1)
    (hz_m : AEStronglyMeasurable z (volume.restrict (Icc 0 T))) (hz_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < 1 then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ρ₀ * (1 - (cdf F_lim t : ℝ)) +
      ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ρ t = 1 → 0 < lam t :=
  zeroBuffer_lam_pos_ae_on_full_of_cap hT hlam_meas hlam_nn hlam_int hG zero_lt_one hρ₀ hF_lim
    hf_pos hg_pos hρ_bd hz_m hz_env hρ_eq

end ZeroBufferRemarks

/-! ### Section 5.1: Explicit Euler Numerical Discretizations (Algorithms 1 & 2) -/

section NumericalAlgorithms

/-- Explicit Euler state `(ρ_{t_i}, z_{t_i})` for the zero-buffer Volterra integral equation at
grid index `i` on `0 = t 0 < t 1 < ... < t N = T`. -/
def algZeroBufferPair (r₀ eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 =>
    let ρ₀ := r₀ * barF (t 0)
    let z₀ := if ρ₀ < 1 - eps then 1
      else if lam (t 0) = 0 then 1 else min ((1 / lam (t 0)) * (r₀ * f (t 0))) 1
    (ρ₀, z₀)
  | m + 1 =>
    let prev (j : Fin (m + 1)) := algZeroBufferPair r₀ eps f g barF barG lam t j
    let ρ_next := r₀ * barF (t (m + 1)) + ∑ j : Fin (m + 1),
      (prev j).2 * lam (t j) * barG (t (m + 1) - t j) * (t (j + 1) - t j)
    let d_next := r₀ * f (t (m + 1)) + ∑ j : Fin (m + 1),
      (prev j).2 * lam (t j) * g (t (m + 1) - t j) * (t (j + 1) - t j)
    let z_next := if ρ_next < 1 - eps then 1
      else if lam (t (m + 1)) = 0 then 1 else min ((1 / lam (t (m + 1))) * d_next) 1
    (ρ_next, z_next)
termination_by i => i

/-- Discrete fluid occupancy `ρ_{t_i}` for the explicit Euler zero-buffer solver. -/
def algZeroBufferRho (r₀ eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  (algZeroBufferPair r₀ eps f g barF barG lam t i).1

/-- Discrete acceptance selector `z_{t_i}` for the explicit Euler zero-buffer solver. -/
def algZeroBufferZ (r₀ eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  (algZeroBufferPair r₀ eps f g barF barG lam t i).2

theorem algZeroBufferRho_zero (r₀ eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) :
    algZeroBufferRho r₀ eps f g barF barG lam t 0 = r₀ * barF (t 0) := by
  simp [algZeroBufferRho, algZeroBufferPair]

theorem algZeroBufferRho_succ (r₀ eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (m : ℕ) :
    algZeroBufferRho r₀ eps f g barF barG lam t (m + 1) = r₀ * barF (t (m + 1)) +
      ∑ j ∈ Finset.range (m + 1), algZeroBufferZ r₀ eps f g barF barG lam t j * lam (t j) *
        barG (t (m + 1) - t j) * (t (j + 1) - t j) := by
  simp [algZeroBufferRho, algZeroBufferZ, algZeroBufferPair, ← Fin.sum_univ_eq_sum_range]

theorem algZeroBufferZ_eq (r₀ eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) :
    algZeroBufferZ r₀ eps f g barF barG lam t i =
      if algZeroBufferRho r₀ eps f g barF barG lam t i < 1 - eps then 1
      else if lam (t i) = 0 then 1
      else min ((1 / lam (t i)) * (r₀ * f (t i) + ∑ j ∈ Finset.range i,
        algZeroBufferZ r₀ eps f g barF barG lam t j * lam (t j) * g (t i - t j) *
          (t (j + 1) - t j))) 1 := by
  cases i with
  | zero => simp [algZeroBufferZ, algZeroBufferRho, algZeroBufferPair]
  | succ m =>
    simp [algZeroBufferZ, algZeroBufferRho, algZeroBufferPair, ← Fin.sum_univ_eq_sum_range]

/-- Invariants for the explicit Euler zero-buffer solver: under nonnegative initial mass,
densities, survival kernels, arrival rates, and nondecreasing time grid, `0 ≤ ρ_{t_i}` and
`z_{t_i} ∈ [0, 1]` for every step `i`. -/
theorem algZeroBuffer_bounds {r₀ eps : ℝ} (hr₀ : 0 ≤ r₀) {f g barF barG lam : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hF : ∀ x, 0 ≤ barF x) (hG : ∀ x, 0 ≤ barG x)
    (hlam : ∀ x, 0 ≤ lam x) {t : ℕ → ℝ} (ht : Monotone t) (i : ℕ) :
    0 ≤ algZeroBufferRho r₀ eps f g barF barG lam t i ∧
      0 ≤ algZeroBufferZ r₀ eps f g barF barG lam t i ∧
      algZeroBufferZ r₀ eps f g barF barG lam t i ≤ 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hρ : 0 ≤ algZeroBufferRho r₀ eps f g barF barG lam t i := by
      cases i with
      | zero => rw [algZeroBufferRho_zero]; exact mul_nonneg hr₀ (hF _)
      | succ m =>
        rw [algZeroBufferRho_succ]
        refine add_nonneg (mul_nonneg hr₀ (hF _)) (Finset.sum_nonneg fun j hj ↦ ?_)
        have hz := (ih j (Finset.mem_range.mp hj)).2.1
        exact mul_nonneg (mul_nonneg (mul_nonneg hz (hlam _)) (hG _))
          (sub_nonneg.mpr (ht (Nat.le_succ j)))
    refine ⟨hρ, ?_⟩
    rw [algZeroBufferZ_eq]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · refine ⟨le_min (mul_nonneg (one_div_nonneg.mpr (hlam _)) (add_nonneg
        (mul_nonneg hr₀ (hf _)) (Finset.sum_nonneg fun j hj ↦ ?_))) zero_le_one, min_le_right _ _⟩
      have hz := (ih j (Finset.mem_range.mp hj)).2.1
      exact mul_nonneg (mul_nonneg (mul_nonneg hz (hlam _)) (hg _))
        (sub_nonneg.mpr (ht (Nat.le_succ j)))

private def fbEulerStepZ (β eps lam_i ρ_i η_i d_i : ℝ) : ℝ × ℝ × ℝ :=
  if ρ_i < 1 - eps ∧ η_i < eps then (1, 0, 1)
  else if 1 - eps ≤ ρ_i ∧ η_i < eps then (1, 0, 1)
  else if 1 - eps ≤ ρ_i ∧ eps ≤ η_i ∧ η_i < β - eps then (0, 1, 1)
  else if 1 - eps ≤ ρ_i ∧ β - eps ≤ η_i then
    (0, 1, if lam_i = 0 then 1 else min (d_i / lam_i) 1)
  else (0, 1, 1)

/-- Explicit Euler state `(ρ_{t_i}, η_{t_i}, d(t_i), z^1_{t_i}, z^2_{t_i}, z^3_{t_i})` for the
coupled finite-buffer Volterra integral equations. -/
def algFiniteBufferState (r₀ β eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  let s : ℝ × ℝ × ℝ := match i with
    | 0 => (min r₀ 1, max (r₀ - 1) 0, min r₀ 1 * f 0)
    | m + 1 =>
      let prev (j : Fin (m + 1)) := algFiniteBufferState r₀ β eps f g barF barG lam t j
      let d_next := min r₀ 1 * f (t (m + 1)) + ∑ j : Fin (m + 1),
        ((prev j).2.1 * lam (t j) + (prev j).2.2.1 * (prev j).1.2.2) *
          g (t (m + 1) - t j) * (t (j + 1) - t j)
      let ρ_next := min r₀ 1 * barF (t (m + 1)) + ∑ j : Fin (m + 1),
        ((prev j).2.1 * lam (t j) + (prev j).2.2.1 * (prev j).1.2.2) *
          barG (t (m + 1) - t j) * (t (j + 1) - t j)
      let η_next := max (r₀ - 1) 0 + ∑ j : Fin (m + 1),
        (((prev j).2.2.2 - (prev j).2.1) * lam (t j) -
          (prev j).2.2.1 * (prev j).1.2.2) * (t (j + 1) - t j)
      (ρ_next, η_next, d_next)
  (s, fbEulerStepZ β eps (lam (t i)) s.1 s.2.1 s.2.2)
termination_by i

/-- Discrete server occupancy `ρ_{t_i}` produced by the explicit Euler finite-buffer solver. -/
def algFiniteBufferRho (r₀ β eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  (algFiniteBufferState r₀ β eps f g barF barG lam t i).1.1

/-- Discrete buffer occupancy `η_{t_i}` produced by the explicit Euler finite-buffer solver. -/
def algFiniteBufferEta (r₀ β eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  (algFiniteBufferState r₀ β eps f g barF barG lam t i).1.2.1

/-- Discrete departure rate `d(t_i)` produced by the explicit Euler finite-buffer solver. -/
def algFiniteBufferD (r₀ β eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  (algFiniteBufferState r₀ β eps f g barF barG lam t i).1.2.2

/-- Discrete selector `z^1_{t_i}` produced by the explicit Euler finite-buffer solver. -/
def algFiniteBufferZ1 (r₀ β eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  (algFiniteBufferState r₀ β eps f g barF barG lam t i).2.1

/-- Discrete selector `z^2_{t_i}` produced by the explicit Euler finite-buffer solver. -/
def algFiniteBufferZ2 (r₀ β eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  (algFiniteBufferState r₀ β eps f g barF barG lam t i).2.2.1

/-- Discrete selector `z^3_{t_i}` produced by the explicit Euler finite-buffer solver. -/
def algFiniteBufferZ3 (r₀ β eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ :=
  (algFiniteBufferState r₀ β eps f g barF barG lam t i).2.2.2

theorem algFiniteBuffer_init (r₀ β eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) :
    algFiniteBufferRho r₀ β eps f g barF barG lam t 0 = min r₀ 1 ∧
      algFiniteBufferEta r₀ β eps f g barF barG lam t 0 = max (r₀ - 1) 0 ∧
      algFiniteBufferD r₀ β eps f g barF barG lam t 0 = min r₀ 1 * f 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [algFiniteBufferRho, algFiniteBufferEta, algFiniteBufferD, algFiniteBufferState]

theorem algFiniteBuffer_succ (r₀ β eps : ℝ) (f g barF barG lam : ℝ → ℝ) (t : ℕ → ℝ) (m : ℕ) :
    algFiniteBufferD r₀ β eps f g barF barG lam t (m + 1) = min r₀ 1 * f (t (m + 1)) +
        ∑ j ∈ Finset.range (m + 1),
          (algFiniteBufferZ1 r₀ β eps f g barF barG lam t j * lam (t j) +
            algFiniteBufferZ2 r₀ β eps f g barF barG lam t j *
              algFiniteBufferD r₀ β eps f g barF barG lam t j) *
            g (t (m + 1) - t j) * (t (j + 1) - t j) ∧
      algFiniteBufferRho r₀ β eps f g barF barG lam t (m + 1) = min r₀ 1 * barF (t (m + 1)) +
        ∑ j ∈ Finset.range (m + 1),
          (algFiniteBufferZ1 r₀ β eps f g barF barG lam t j * lam (t j) +
            algFiniteBufferZ2 r₀ β eps f g barF barG lam t j *
              algFiniteBufferD r₀ β eps f g barF barG lam t j) *
            barG (t (m + 1) - t j) * (t (j + 1) - t j) ∧
      algFiniteBufferEta r₀ β eps f g barF barG lam t (m + 1) = max (r₀ - 1) 0 +
        ∑ j ∈ Finset.range (m + 1),
          ((algFiniteBufferZ3 r₀ β eps f g barF barG lam t j -
              algFiniteBufferZ1 r₀ β eps f g barF barG lam t j) * lam (t j) -
            algFiniteBufferZ2 r₀ β eps f g barF barG lam t j *
              algFiniteBufferD r₀ β eps f g barF barG lam t j) * (t (j + 1) - t j) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [algFiniteBufferD, algFiniteBufferRho, algFiniteBufferEta,
        algFiniteBufferZ1, algFiniteBufferZ2, algFiniteBufferZ3]
      rw [algFiniteBufferState]
      simp [← Fin.sum_univ_eq_sum_range]

/-- Four-regime branching law and bounds for the explicit Euler finite-buffer solver: whenever
`0 ≤ r₀`, kernels/rates are nonnegative, `t` is monotone, `2 * eps ≤ β`, and
`ρ_{t_i} < 1 - eps → η_{t_i} < eps`, we obtain `0 ≤ ρ_{t_i}`, `0 ≤ d(t_i)`,
`z^1, z^2, z^3 ∈ [0, 1]`, and the exact 4-branch correspondence. -/
theorem algFiniteBuffer_bounds {r₀ β eps : ℝ} (hr₀ : 0 ≤ r₀) (h2e : 2 * eps ≤ β)
    {f g barF barG lam : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hF : ∀ x, 0 ≤ barF x)
    (hG : ∀ x, 0 ≤ barG x) (hlam : ∀ x, 0 ≤ lam x) {t : ℕ → ℝ} (ht : Monotone t) (i : ℕ) :
    0 ≤ algFiniteBufferRho r₀ β eps f g barF barG lam t i ∧
      0 ≤ algFiniteBufferD r₀ β eps f g barF barG lam t i ∧
      algFiniteBufferZ1 r₀ β eps f g barF barG lam t i ∈ Icc 0 1 ∧
      algFiniteBufferZ2 r₀ β eps f g barF barG lam t i ∈ Icc 0 1 ∧
      algFiniteBufferZ3 r₀ β eps f g barF barG lam t i ∈ Icc 0 1 ∧
      ((algFiniteBufferRho r₀ β eps f g barF barG lam t i < 1 - eps →
          algFiniteBufferEta r₀ β eps f g barF barG lam t i < eps) →
        (algFiniteBufferRho r₀ β eps f g barF barG lam t i < 1 - eps ∧
          algFiniteBufferEta r₀ β eps f g barF barG lam t i < eps →
            (algFiniteBufferZ1 r₀ β eps f g barF barG lam t i,
             algFiniteBufferZ2 r₀ β eps f g barF barG lam t i,
             algFiniteBufferZ3 r₀ β eps f g barF barG lam t i) = (1, 0, 1)) ∧
        (1 - eps ≤ algFiniteBufferRho r₀ β eps f g barF barG lam t i ∧
          algFiniteBufferEta r₀ β eps f g barF barG lam t i < eps →
            (algFiniteBufferZ1 r₀ β eps f g barF barG lam t i,
             algFiniteBufferZ2 r₀ β eps f g barF barG lam t i,
             algFiniteBufferZ3 r₀ β eps f g barF barG lam t i) = (1, 0, 1)) ∧
        (1 - eps ≤ algFiniteBufferRho r₀ β eps f g barF barG lam t i ∧
          eps ≤ algFiniteBufferEta r₀ β eps f g barF barG lam t i ∧
          algFiniteBufferEta r₀ β eps f g barF barG lam t i < β - eps →
            (algFiniteBufferZ1 r₀ β eps f g barF barG lam t i,
             algFiniteBufferZ2 r₀ β eps f g barF barG lam t i,
             algFiniteBufferZ3 r₀ β eps f g barF barG lam t i) = (0, 1, 1)) ∧
        (1 - eps ≤ algFiniteBufferRho r₀ β eps f g barF barG lam t i ∧
          β - eps ≤ algFiniteBufferEta r₀ β eps f g barF barG lam t i →
            (algFiniteBufferZ1 r₀ β eps f g barF barG lam t i,
             algFiniteBufferZ2 r₀ β eps f g barF barG lam t i,
             algFiniteBufferZ3 r₀ β eps f g barF barG lam t i) =
              (0, 1, if lam (t i) = 0 then 1
                else min (algFiniteBufferD r₀ β eps f g barF barG lam t i / lam (t i)) 1))) := by
  have hz_step (lam_i ρ_i η_i d_i : ℝ) (hlam_i : 0 ≤ lam_i) (hd_i : 0 ≤ d_i) :
      let z := fbEulerStepZ β eps lam_i ρ_i η_i d_i
      z.1 ∈ Icc 0 1 ∧ z.2.1 ∈ Icc 0 1 ∧ z.2.2 ∈ Icc 0 1 := by
    dsimp only [fbEulerStepZ]; split_ifs
    · exact ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
        ⟨le_min (div_nonneg hd_i hlam_i) zero_le_one, min_le_right _ _⟩⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hρ : 0 ≤ algFiniteBufferRho r₀ β eps f g barF barG lam t i := by
      cases i with
      | zero =>
        rw [(algFiniteBuffer_init r₀ β eps f g barF barG lam t).1]
        exact le_min hr₀ zero_le_one
      | succ m =>
        rw [(algFiniteBuffer_succ r₀ β eps f g barF barG lam t m).2.1]
        refine add_nonneg (mul_nonneg (le_min hr₀ zero_le_one) (hF _))
          (Finset.sum_nonneg fun j hj ↦ ?_)
        have hj' := ih j (Finset.mem_range.mp hj)
        exact mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hj'.2.2.1.1 (hlam _))
          (mul_nonneg hj'.2.2.2.1.1 hj'.2.1)) (hG _)) (sub_nonneg.mpr (ht (Nat.le_succ j)))
    have hd : 0 ≤ algFiniteBufferD r₀ β eps f g barF barG lam t i := by
      cases i with
      | zero =>
        rw [(algFiniteBuffer_init r₀ β eps f g barF barG lam t).2.2]
        exact mul_nonneg (le_min hr₀ zero_le_one) (hf _)
      | succ m =>
        rw [(algFiniteBuffer_succ r₀ β eps f g barF barG lam t m).1]
        refine add_nonneg (mul_nonneg (le_min hr₀ zero_le_one) (hf _))
          (Finset.sum_nonneg fun j hj ↦ ?_)
        have hj' := ih j (Finset.mem_range.mp hj)
        exact mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hj'.2.2.1.1 (hlam _))
          (mul_nonneg hj'.2.2.2.1.1 hj'.2.1)) (hg _)) (sub_nonneg.mpr (ht (Nat.le_succ j)))
    have hzeq : (algFiniteBufferZ1 r₀ β eps f g barF barG lam t i,
        algFiniteBufferZ2 r₀ β eps f g barF barG lam t i,
        algFiniteBufferZ3 r₀ β eps f g barF barG lam t i) =
        fbEulerStepZ β eps (lam (t i)) (algFiniteBufferRho r₀ β eps f g barF barG lam t i)
          (algFiniteBufferEta r₀ β eps f g barF barG lam t i)
          (algFiniteBufferD r₀ β eps f g barF barG lam t i) := by
      simp only [algFiniteBufferZ1, algFiniteBufferZ2, algFiniteBufferZ3, algFiniteBufferRho,
        algFiniteBufferEta, algFiniteBufferD]
      cases i <;> rw [algFiniteBufferState]
    have hzb := hz_step (lam (t i)) (algFiniteBufferRho r₀ β eps f g barF barG lam t i)
      (algFiniteBufferEta r₀ β eps f g barF barG lam t i)
      (algFiniteBufferD r₀ β eps f g barF barG lam t i) (hlam _) hd
    rw [← hzeq] at hzb
    refine ⟨hρ, hd, hzb.1, hzb.2.1, hzb.2.2, fun _ ↦ ?_⟩
    rw [hzeq]; dsimp only [fbEulerStepZ]
    refine ⟨fun ⟨h1, h2⟩ ↦ by simp [h1, h2], fun ⟨h1, h2⟩ ↦ by simp [not_lt.mpr h1, h1, h2],
      fun ⟨h1, h2, h3⟩ ↦ by simp [not_lt.mpr h1, not_lt.mpr h2, h1, h2, h3],
      fun ⟨h1, h2⟩ ↦ by
        have he : ¬ algFiniteBufferEta r₀ β eps f g barF barG lam t i < eps :=
          not_lt.mpr (by linarith)
        by_cases h0 : lam (t i) = 0
        · simp [not_lt.mpr h1, he, h1, not_lt.mpr h2, h2, h0]
        · simp [not_lt.mpr h1, he, h1, not_lt.mpr h2, h2, h0]⟩

end NumericalAlgorithms

/-! ### Section 5.2.1–5.2.2: Empty-Start Canonical Formulas and Acceptance Corollaries -/

section EmptyStartOperational

/-- For any `c`-scaled empty-start zero-buffer Volterra solution `(ρ, z)` on `[0, T]`, the
canonical acceptance probability function `w_c t = 1` if `ρ t < c` else `min (d t / λ t) 1` (with
`1` when `λ t = 0`) reproduces `ρ` and agrees with `z` wherever `λ > 0`. -/
theorem zeroBuffer_canonical_empty_of_cap {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume) {G : Measure ℝ} [IsProbabilityMeasure G]
    {g : ℝ → ℝ} (hG : HasDensityOnPos G g) (c : ℝ) {ρ z : ℝ → ℝ}
    (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
    (hz_m : AEStronglyMeasurable z (volume.restrict (Icc 0 T))) (hz_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    let d : ℝ → ℝ := fun t ↦ ∫ u in Ioc 0 t, z u * lam u * g (t - u)
    let w_c : ℝ → ℝ := fun t ↦
      if ρ t < c then 1 else if lam t = 0 then 1 else min (d t / lam t) 1
    AEStronglyMeasurable w_c (volume.restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, (if ρ t < c then (1 : ℝ) else 0) ≤ w_c t ∧ w_c t ≤ 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, w_c u * (1 - (cdf G (t - u) : ℝ)) * lam u) ∧
      (fun u ↦ w_c u * lam u) =ᵐ[volume.restrict (Icc 0 T)] fun u ↦ z u * lam u := by
  have hres := zeroBuffer_volterra_char_of_cap hT hlam_meas hlam_nn hlam_int hG le_rfl hG
    hρ_bd hz_m hz_env (fun t ht ↦ by simpa using hρ_eq t ht)
  simpa using hres.2

/-- For any `(c, β)`-scaled empty-start finite-buffer Volterra solution
`(ρ, η, D, d, z₁, z₂, z₃)` on `[0, T]`, the canonical four-regime selectors
`(w_{c,β}^1, w_{c,β}^2, w_{c,β}^3)` solve the coupled Volterra system on `[0, T]` with matching
fluxes `z₃ * λ` and `z₁ * λ + z₂ * d`. -/
theorem finiteBuffer_canonical_empty_of_cap {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume) {G : Measure ℝ} [IsProbabilityMeasure G]
    {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {c β : ℝ} (hβ : 0 < β) {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃) :
    let d_can : ℝ → ℝ := fun t ↦ ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u) * g (t - u)
    (d =ᵐ[volume.restrict (Icc 0 T)] d_can) ∧ (∀ t ∈ Icc 0 T, 0 ≤ d_can t) ∧
      IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d_can
        (fbCanonicalZ1 c ρ η) (fbCanonicalZ2 η) (fbCanonicalZ3 c β lam ρ η d_can) ∧
      ((fun u ↦ fbCanonicalZ3 c β lam ρ η d_can u * lam u) =ᵐ[volume.restrict (Icc 0 T)]
        fun u ↦ z₃ u * lam u) := by
  have hc_nn : 0 ≤ c := by
    have hst := (isFiniteBufferVolterraSol_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol
      |>.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hT⟩
    exact hst.1.trans hst.2.1
  have hcan := finiteBuffer_volterra_canonical_of_nonneg_init hT hlam_nn hlam_int hG hlam_meas
    hβ le_rfl hG hsol
  have hchar := finiteBuffer_volterra_char_of_cap hT hlam_nn hlam_int hG hlam_meas hβ hG hsol
  simp only [min_eq_left hc_nn, zero_mul, zero_add] at hcan hchar
  refine ⟨hcan.1, hcan.2.1, hcan.2.2.2, ?_⟩
  refine Filter.EventuallyEq.trans ?_ hchar.2.2.2.2.1
  filter_upwards [hcan.1] with u hu
  change d u = _ at hu
  simp only [fbCanonicalZ3_def, hu]

section AcceptanceCorollariesEmpty

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {lam : ℝ → ℝ} (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
  (hlam_int : ∀ S ≥ 0, IntegrableOn lam (Ioc 0 S) volume) {G : Measure ℝ} [IsProbabilityMeasure G]
  {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {A : ℕ → Ω → Measure ℝ}
  (hA_prm : ∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
    (volume.withDensity (fun u ↦ ENNReal.ofReal ((n : ℝ) * lam u))))
  {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
  (hV_indep : ∀ n, iIndepFun (V n) P) (hV_law : ∀ n i, HasLaw (V n i) G P)
  (hAV_indep : ∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P)
include hlam_meas hlam_nn hlam_int hG hA_prm hV_meas hV_indep hV_law hAV_indep

/-- Empty-start `c`-scaled zero-buffer acceptance probability converges weakly in `L^1[0, T]`
against `λ`: `P(N_{t-}^n < cap n / n) * λ(t) ⇀ w_c(t) * λ(t)`. -/
theorem zeroBuffer_tendsto_acceptProb_weak_of_cap_empty {c : ℝ} {cap : ℕ → ℕ}
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c)) {T : ℝ} (hT : 0 ≤ T)
    {ρ w : ℝ → ℝ} (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
    (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T))) (hw_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) :
    ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
      (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
      Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
        (P.real {ω | zeroBufferLeftCount (cap n) 0 (fun _ ↦ 0) (A n ω)
          (fun i ↦ V n i ω) u < cap n} * lam u))
        atTop (𝓝 (∫ u in Icc 0 T, φ u * (w u * lam u))) := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hInitA_V (n : ℕ) :
      IndepFun (fun ω ↦ (((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)), A n ω)) (fun ω i ↦ V n i ω) P := by
    simpa [Function.comp_def] using (hAV_indep n).comp (Measurable.prodMk
      (measurable_const : Measurable fun _ : Measure ℝ ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)))
      measurable_id) measurable_id
  have hinit_conv : ∀ᵐ _ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ _t : ℝ,
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range 0, (if _t < (0 : ℝ) then (1 : ℝ) else 0) - 0| ≤ ε :=
    ae_of_all _ fun _ ε hε ↦ eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by simpa using hε.le⟩
  exact zeroBuffer_tendsto_acceptProb_weak_of_cap hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hcap_lim (fun _ ↦ measurable_const) (fun _ _ ↦ Nat.zero_le _)
    (fun _ _ ↦ measurable_const) (fun _ ↦ indepFun_const_left _ _) hInitA_V continuous_const
    hinit_conv hT hρ_bd hw_m hw_env (fun t ht ↦ by simpa using hρ_eq t ht)

/-- Empty-start `c`-scaled zero-buffer acceptance probability `P(N_{t-}^n < cap n)` converges to
`1` locally uniformly on compact subsets of `{t ∈ [0, T] | ρ t < c}`. -/
theorem zeroBuffer_tendsto_acceptProb_locallyUniform_of_cap_empty {c : ℝ}
    {cap : ℕ → ℕ} (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    {T : ℝ} (hT : 0 ≤ T) {ρ w : ℝ → ℝ} (hρ_bd : ∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c)
    (hw_m : AEStronglyMeasurable w (volume.restrict (Icc 0 T))) (hw_env :
      ∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ w u ∧ w u ≤ 1)
    (hρ_eq : ∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u)
    {K : Set ℝ} (hK_cpct : IsCompact K) (hK_sub : K ⊆ {t ∈ Icc 0 T | ρ t < c}) :
    TendstoUniformlyOn (fun n t ↦ P.real {ω | zeroBufferLeftCount (cap n) 0 (fun _ ↦ 0) (A n ω)
      (fun i ↦ V n i ω) t < cap n}) (fun _ ↦ 1) atTop K := by
  have : NullSingletonClass G := hG.nullSingletonClass
  have hInitA_V (n : ℕ) :
      IndepFun (fun ω ↦ (((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)), A n ω)) (fun ω i ↦ V n i ω) P := by
    simpa [Function.comp_def] using (hAV_indep n).comp (Measurable.prodMk
      (measurable_const : Measurable fun _ : Measure ℝ ↦ ((0 : ℕ), fun _ : ℕ ↦ (0 : ℝ)))
      measurable_id) measurable_id
  have hinit_conv : ∀ᵐ _ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ _t : ℝ,
      |(1 / (n : ℝ)) * ∑ k ∈ Finset.range 0, (if _t < (0 : ℝ) then (1 : ℝ) else 0) - 0| ≤ ε :=
    ae_of_all _ fun _ ε hε ↦ eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by simpa using hε.le⟩
  exact zeroBuffer_tendsto_acceptProb_locallyUniform_of_cap hlam_meas hlam_nn hlam_int hG hA_prm
    hV_meas hV_indep hV_law hcap_lim (fun _ ↦ measurable_const) (fun _ _ ↦ Nat.zero_le _)
    (fun _ _ ↦ measurable_const) (fun _ ↦ indepFun_const_left _ _) hInitA_V continuous_const
    hinit_conv hT hρ_bd hw_m hw_env (fun t ht ↦ by simpa using hρ_eq t ht)
    (ae_of_all _ fun _ ↦ by simp) rfl hK_cpct hK_sub

/-- Weak `L^1[0, T]` convergence of empty-start `(c, β)`-scaled finite-buffer acceptance
probabilities against `λ`: `P(Q̄_{t-}^n < buf n / n) * λ(t) ⇀ w^3(t) * λ(t)`. -/
theorem finiteBuffer_tendsto_acceptProb_weak_of_cap_empty {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    {cap buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β)) {T : ℝ} (hT : 0 ≤ T)
    {ρ η D d w₁ w₂ w₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d w₁ w₂ w₃) :
    ∀ φ : ℝ → ℝ, AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) →
      (∃ M, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), |φ u| ≤ M) →
      Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u *
        (P.real {ω | fbBufLeftCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
          (fun i ↦ V n i ω) u < buf n} * lam u))
        atTop (𝓝 (∫ u in Icc 0 T, φ u * (w₃ u * lam u))) := by
  have hlim := finiteBuffer_fluidLimit_of_cap_empty hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hc hβ hbuf_pos hcap_lim hbuf_lim hAV_indep hT
  obtain ⟨ρ₀, η₀, D₀, d₀, w₁₀, w₂₀, w₃₀, _, _, _, _, _, _, _, _, _, _, _, hsol₀, _, hω_lim⟩ := hlim
  have hw₃_eq :=
    (finiteBuffer_volterra_unique_of_cap hT hlam_nn (hlam_int T hT) hG hβ hsol₀ hsol).2.2.1
  have hord := isOrderly_of_prm hlam_nn hlam_int hA_prm
  intro φ hφ_m ⟨M, hM⟩
  let μ : Measure ℝ := volume.restrict (Icc 0 T); let M' := max M 0
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  obtain ⟨φ₁, hφ₁_m, hφ₁_bd, hφ_ae⟩ := measurable_clamp_ae_eq (a := -M') (b := M')
    (by linarith [le_max_right M 0]) hφ_m
    (hM.mono fun u hu ↦ abs_le.mp (hu.trans (le_max_left _ _)))
  have hlam_Icc : Integrable lam μ := by
    dsimp only [μ]; rw [← IntegrableOn, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hlam_int T hT
  let L n u ω := fbBufLeftCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
    (fun i ↦ V n i ω) u
  let H_tr n u ω : ℝ := if fbBufLeftCountIic (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
    (fun i ↦ V n i ω) T u < buf n then 1 else 0
  let F n u ω := φ₁ u * (H_tr n u ω * lam u)
  have hH_tr_m (n : ℕ) : Measurable fun q : ℝ × Ω ↦ H_tr n q.1 q.2 := Measurable.ite
    (measurableSet_lt (measurable_fbLeftCountIic_prod (cap n) (buf n) measurable_const
      (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (hA_prm n).measurable
      (hV_meas n) T).2 measurable_const) measurable_const measurable_const
  have hF_bd (n : ℕ) (u : ℝ) (ω : Ω) : |F n u ω| ≤ M' * lam u := by
    have h01 : 0 ≤ H_tr n u ω ∧ H_tr n u ω ≤ 1 := by dsimp only [H_tr]; split_ifs <;> norm_num
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg (hlam_nn u), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) h01.2).trans (abs_le.mpr (hφ₁_bd u))) (hlam_nn u)
  have hF_int (n : ℕ) : Integrable (Function.uncurry (F n)) (μ.prod P) :=
    ((hlam_Icc.const_mul M').smul_prod (integrable_const (1 : ℝ))).mono' ((hφ₁_m.comp
      measurable_fst).mul ((hH_tr_m n).mul (hlam_meas.comp measurable_fst))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs, smul_eq_mul, mul_one] using hF_bd n q.1 q.2)
  have hswap (n : ℕ) : (∫ u in Icc 0 T, φ u * (P.real {ω | L n u ω < buf n} * lam u)) =
      ∫ ω, (∫ u in Icc 0 T, F n u ω) ∂P := by
    rw [← integral_integral_swap (hF_int n)]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hφ_ae] with u hu hφu
    have hH_ae : H_tr n u =ᵐ[P] fun ω ↦ if L n u ω < buf n then (1 : ℝ) else 0 :=
      hord.mono fun ω hω ↦ by
        dsimp only [H_tr, L]
        rw [fbBufLeftCountIic_eq (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (hω n).1 (hω n).2.2 (fun i ↦ V n i ω) hT hu.2]
    have hS_m : MeasurableSet {ω | L n u ω < buf n} :=
      measurableSet_lt ((measurable_fbLeftCount_data (cap n) (buf n) u).2.comp
        ((measurable_const (a := (0 : ℕ))).prodMk
          ((measurable_const (a := fun _ : ℕ ↦ (0 : ℝ))).prodMk
            ((measurable_const (a := fun _ : ℕ ↦ (0 : ℝ))).prodMk ((hA_prm n).measurable.prodMk
              (measurable_pi_iff.mpr (hV_meas n))))))) measurable_const
    have hprob :
        (∫ ω, (if L n u ω < buf n then (1 : ℝ) else 0) ∂P) = P.real {ω | L n u ω < buf n} := by
      rw [show (fun ω ↦ if L n u ω < buf n then (1 : ℝ) else 0) =
          {ω | L n u ω < buf n}.indicator (fun _ ↦ (1 : ℝ)) by ext; simp [Set.indicator_apply],
        integral_indicator hS_m, setIntegral_const, smul_eq_mul, mul_one]
    have hmul : (∫ ω, F n u ω ∂P) = (φ₁ u * lam u) * ∫ ω, H_tr n u ω ∂P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all P fun _ ↦ by dsimp only [F]; ring)
    rw [hmul, integral_congr_ae hH_ae, hprob, hφu]; ring
  have hlim_rhs : ∫ u in Icc 0 T, φ u * (w₃₀ u * lam u) = ∫ u in Icc 0 T, φ u * (w₃ u * lam u) :=
    integral_congr_ae (hw₃_eq.mono fun u hu ↦ by dsimp only at hu ⊢; rw [hu])
  change Tendsto (fun n ↦ ∫ u in Icc 0 T, φ u * (P.real {ω | L n u ω < buf n} * lam u)) atTop _
  simp_rw [hswap]; rw [← hlim_rhs]
  refine (tendsto_integral_of_dominated_convergence (F := fun n ω ↦ ∫ u in Icc 0 T, F n u ω)
    (f := fun _ ↦ ∫ u in Icc 0 T, φ u * (w₃₀ u * lam u))
    (bound := fun _ ↦ M' * ∫ u in Icc 0 T, lam u)
    (fun n ↦ (hF_int n).integral_prod_right.aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all P fun ω ↦ ?_) ?_).trans (by simp)
  · have hFu : Integrable (fun u ↦ F n u ω) μ :=
      (hlam_Icc.const_mul M').mono' ((hφ₁_m.mul (((hH_tr_m n).comp
        (measurable_id.prodMk measurable_const)).mul hlam_meas)).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ hF_bd n u ω)
    rw [Real.norm_eq_abs, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono hFu.abs (hlam_Icc.const_mul M') fun u ↦ hF_bd n u ω)
  · filter_upwards [hω_lim, hord] with ω hω_l hω_ord
    refine (hω_l.2.2.2 φ hφ_m ⟨M, hM⟩).congr fun n ↦ integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hφ_ae] with u hu hφu
    dsimp only [F, H_tr]; simp only [← hφu, fbBufLeftCountIic_eq (cap n) (buf n) 0 (fun _ ↦ 0)
      (fun _ ↦ 0) (hω_ord n).1 (hω_ord n).2.2 (fun i ↦ V n i ω) hT hu.2]

/-- Locally uniform convergence of empty-start `(c, β)`-scaled finite-buffer acceptance
probabilities `P(Q̄_{t-}^n < buf n / n) → 1` on compact subsets of `{t ∈ [0, T] | η t < β}`. -/
theorem finiteBuffer_tendsto_acceptProb_locallyUniform_of_cap_empty {c β : ℝ} (hc : 0 < c)
    (hβ : 0 < β) {cap buf : ℕ → ℕ} (hbuf_pos : ∀ n, 0 < buf n)
    (hcap_lim : Tendsto (fun n : ℕ ↦ (cap n : ℝ) / (n : ℝ)) atTop (𝓝 c))
    (hbuf_lim : Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 β)) {T : ℝ} (hT : 0 ≤ T)
    {ρ η D d w₁ w₂ w₃ : ℝ → ℝ} (hsol : IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d w₁ w₂ w₃)
    {K : Set ℝ} (hK_cpct : IsCompact K) (hK_sub : K ⊆ {t ∈ Icc 0 T | η t < β}) :
    TendstoUniformlyOn (fun n t ↦ P.real {ω | fbBufLeftCount (cap n) (buf n) 0 (fun _ ↦ 0)
      (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω) t < buf n}) (fun _ ↦ 1) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne; · exact tendstoUniformlyOn_empty
  have hlim := finiteBuffer_fluidLimit_of_cap_empty hlam_meas hlam_nn hlam_int hG hA_prm hV_meas
    hV_indep hV_law hc hβ hbuf_pos hcap_lim hbuf_lim hAV_indep hT
  obtain ⟨ρ₀, η₀, D₀, d₀, w₁₀, w₂₀, w₃₀, _, hη₀_c, _, _, _, _, _, _, _, _, _, hsol₀, _, hω_lim⟩ :=
    hlim
  have hη_eq := (finiteBuffer_volterra_unique_of_cap hT hlam_nn (hlam_int T hT) hG hβ hsol₀ hsol).1
  have hcont : ContinuousOn η (Icc 0 T) := hη₀_c.congr fun t ht ↦ (hη_eq t ht).2.1.symm
  obtain ⟨t₀, ht₀, ht₀_min⟩ := hK_cpct.exists_isMinOn hK_ne
    ((continuousOn_const.sub hcont).mono (fun _ h ↦ (hK_sub h).1))
  let ε_K := β - η t₀; have hε_K : 0 < ε_K := sub_pos.mpr (hK_sub ht₀).2
  let L n u ω := fbBufLeftCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
    (fun i ↦ V n i ω) u
  let G_ev (n : ℕ) : Set Ω := {ω |
      (∀ k, ((A k ω).restrict (Ioi 0)).IsIntegerValued ∧ (∀ S ≥ 0, A k ω (Ioc 0 S) < ∞)) ∧
      ∀ m ≥ n, ∀ s ∈ Icc 0 T, |(fbBufCount (cap m) (buf m) 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (A m ω) (fun i ↦ V m i ω) s : ℝ) / (m : ℝ) - η s| < ε_K / 3}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ ⋃ n, G_ev n := by
    filter_upwards [isOrderly_of_prm hlam_nn hlam_int hA_prm, hω_lim] with ω hord hlim
    have hQ_lim := hlim.2.1.congr_right fun s hs ↦ (hη_eq s hs).2.1
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hQ_lim)
      (ε_K / 3) (by positivity))
    refine mem_iUnion.mpr ⟨N₁, fun k ↦ ⟨(hord k).1, (hord k).2.2⟩, fun m hm s hs ↦ ?_⟩
    simpa only [Real.dist_eq, abs_sub_comm] using hN₁ m hm s hs
  have hG_tend : Tendsto (fun n ↦ P.real (G_ev n)) atTop (𝓝 1) := by
    have h1 : P (⋃ n, G_ev n) = 1 := le_antisymm prob_le_one (by
      have hu : (1 : ℝ≥0∞) ≤ P (⋃ n, G_ev n) + P (⋃ n, G_ev n)ᶜ :=
        measure_univ (μ := P) ▸ (measure_mono (fun _ _ ↦ em _)).trans (measure_union_le _ _)
      have hcompl : P (⋃ n, G_ev n)ᶜ = 0 := ae_iff.mp hG_ae
      rwa [hcompl, add_zero] at hu)
    simpa [measureReal_def, Function.comp_def] using (ENNReal.continuousAt_toReal
      ENNReal.one_ne_top).tendsto.comp (h1 ▸ tendsto_measure_iUnion_atTop fun _ b hab _ hω ↦
        ⟨hω.1, fun m hm ↦ hω.2 m (hab.trans hm)⟩)
  have hsub_ev : ∀ᶠ n in atTop, ∀ t ∈ K, G_ev n ⊆ {ω | L n t ω < buf n} := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp hbuf_lim) (ε_K / 3) (by positivity))] with
        n hn1 hn_buf t ht ω hω
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have ht_mem := (hK_sub ht).1
    have hbuf_gt : β - ε_K / 3 < (buf n : ℝ) / (n : ℝ) := by have := (abs_lt.mp hn_buf).1; linarith
    have hgap : ε_K ≤ β - η t := ht₀_min ht
    rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
    · have h0_le : L n 0 ω ≤ 0 := by
        have hdone : fbStepIsDone (A n ω) true 0 (fbInitState (cap n) 0 (fun _ ↦ 0)) = true := by
          rw [fbStepIsDone_iff]
          refine ⟨fun p hp ↦ ?_, fun hfin0 ↦ ?_⟩
          · simp [fbInitState_def] at hp
          · have hpos := ENNReal.toReal_pos (countingJumpTime_pos (hω.1 n).2 0).ne' hfin0
            rw [fbInitState_def, fbCmp_true, decide_eq_false_iff_not]; simp [hpos.le]
        have hstep : fbStepUntil (cap n) (buf n) (fun _ ↦ 0) (A n ω) (fun i ↦ V n i ω) true 0
            (fbInitState (cap n) 0 (fun _ ↦ 0)) = fbInitState (cap n) 0 (fun _ ↦ 0) := by
          rcases fbStepUntil_cases (cap := cap n) (buf := buf n) (V0buf := fun _ ↦ 0)
            (μ := A n ω) (V := fun i ↦ V n i ω) (strict := true) (bound := 0)
            (st := fbInitState (cap n) 0 (fun _ ↦ 0)) with
            ⟨_, heq⟩ | ⟨m, rest, hmin, hc, _, _⟩ | ⟨ta, hfi, hta, hc, _, _⟩
          · exact heq
          · have hm : m ∈ (fbInitState (cap n) 0 (fun _ ↦ 0)).active :=
              (extractMinEntry_perm hmin).symm.subset (by simp)
            exact False.elim
              (Bool.false_ne_true (((fbStepIsDone_iff.mp hdone).1 m hm).symm.trans hc))
          · exact False.elim
              (Bool.false_ne_true ((hta ▸ (fbStepIsDone_iff.mp hdone).2 hfi).symm.trans hc))
        have hrun (k : ℕ) : fbRunSteps (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
            (fun i ↦ V n i ω) true 0 k = fbInitState (cap n) 0 (fun _ ↦ 0) := by
          induction k with
          | zero =>
            exact fbRunSteps_zero (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
              (fun i ↦ V n i ω) true 0
          | succ k ih => rw [fbRunSteps_succ, ih, hstep]
        dsimp only [L]; rw [fbBufLeftCount_def, fbStateLt_def, hrun, fbInitState_def]
        simp
      exact h0_le.trans_lt (hbuf_pos n)
    · have hs1 : ∀ᶠ s in 𝓝[<] t, s ∈ Icc 0 T := Filter.mem_of_superset (Ioo_mem_nhdsLT ht_pos)
        fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht_mem.2⟩
      have hs2 : ∀ᶠ s in 𝓝[<] t, η s < η t + ε_K / 3 :=
        ((hcont.continuousWithinAt ht_mem).mono_left (le_inf nhdsWithin_le_nhds
          (le_principal_iff.mpr hs1))) (Iio_mem_nhds (by linarith))
      have hs3 : ∀ᶠ s in 𝓝[<] t, fbStateAt (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (A n ω) (fun i ↦ V n i ω) s = fbStateLt (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (A n ω) (fun i ↦ V n i ω) t :=
        fbStateAt_eventuallyEq_lt (fun _ ↦ 0) (fun _ ↦ 0) (hω.1 n).1 (hω.1 n).2
          (fun i ↦ V n i ω) ht_pos
      obtain ⟨s, ⟨hs_mem, hηs⟩, hst_eq⟩ := ((hs1.and hs2).and hs3).exists
      have hbar := (abs_lt.mp (hω.2 n le_rfl s hs_mem)).2
      have hcnt_eq : fbBufCount (cap n) (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (A n ω) (fun i ↦ V n i ω) s = L n t ω := by
        dsimp only [L]; rw [fbBufCount_def, fbBufLeftCount_def, hst_eq]
      have hlt_real : (L n t ω : ℝ) / (n : ℝ) < (buf n : ℝ) / (n : ℝ) := by rw [← hcnt_eq]; linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp hlt_real
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hsub_ev, eventually_atTop.mpr ((Metric.tendsto_atTop.mp hG_tend) ε hε)] with
      n hn_sub hn_prob t ht
  have hle := measureReal_mono (hn_sub t ht) (measure_ne_top P _)
  have hle1 : P.real {ω | L n t ω < buf n} ≤ 1 := measureReal_le_one; have hd := abs_lt.mp hn_prob
  change dist (1 : ℝ) (P.real {ω | L n t ω < buf n}) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]; linarith

end AcceptanceCorollariesEmpty

end EmptyStartOperational

end Papers.arxiv_2511_07650
