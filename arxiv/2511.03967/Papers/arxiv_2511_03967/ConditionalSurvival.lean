module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.StochasticMonotonicity
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ProblemFormulation

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Process.StoppedValue

/-!
# Survival-Conditioned Bounds, Head-Started Delay, and Overshoot Lower Bounds

This module formalizes the conditional survival and head-started channel delay lemmas from
Sections A and C of Chen, Moushegian, Tarokh, and Banerjee (`arXiv:2511.03967v1`), proved under
standard Lean axioms:

1. **Lemma C.1 (`lem:main_condition_holds`)**: strict positivity of `P_inf {ν < T(b)}` and the
   Pollak–Siegmund–Ville tail bound `((P_inf)[|{ν < T(b)}]).real {x ≤ Z_i(ν)} ≤ exp(-x)`.
2. **Head-started channel stopping times and `L_{ij}(x; b)`**: finiteness under `postChangeMeasure`
   (`i ≠ j`), antitonicity in `x`, and Lorden's lower bound `exp b ≤ L_{ij}(0; b)`.
3. **Overshoot `ω_i`, `l_{ij}(x; b)`, Lemma A.1, and Lemma C.2**: `0 ≤ ω_i`,
   `l_{ij}(x; b) ≤ L_{ij}(x; b)` on `0 ≤ x ≤ b`, explicit derivative `l'_{ij}(x; b)`, its
   exponential bound, and its interval-integral identity.

## Main declarations

- `Papers.arxiv_2511_03967.prob_minScusumStoppingTime_gt_pos_inf`,
  `Papers.arxiv_2511_03967.cond_measureReal_channelScusum_ge_le_exp_neg`.
- `Papers.arxiv_2511_03967.headChannelScusum`,
  `Papers.arxiv_2511_03967.headChannelStoppingTime`,
  `Papers.arxiv_2511_03967.headExpectedStoppingTime`,
  `Papers.arxiv_2511_03967.prob_pos_channelIncrement_inf_of_mgf_eq`,
  `Papers.arxiv_2511_03967.prob_pos_channelIncrement_postChange_of_ne`,
  `Papers.arxiv_2511_03967.lintegral_headChannelStoppingTime_ne_top_postChange_of_ne`,
  `Papers.arxiv_2511_03967.headExpectedStoppingTime_zero`,
  `Papers.arxiv_2511_03967.headExpectedStoppingTime_nonneg`,
  `Papers.arxiv_2511_03967.headExpectedStoppingTime_antitone_of_lintegral_ne_top`,
  `Papers.arxiv_2511_03967.headExpectedStoppingTime_antitone`,
  `Papers.arxiv_2511_03967.exp_le_headExpectedStoppingTime_zero`.
- `Papers.arxiv_2511_03967.supOvershoot`, `Papers.arxiv_2511_03967.supOvershoot_nonneg`,
  `Papers.arxiv_2511_03967.lowerBoundAux`,
  `Papers.arxiv_2511_03967.lowerBoundAux_le_headExpectedStoppingTime`,
  `Papers.arxiv_2511_03967.headExpectedStoppingTime_zero_sub_lowerBoundAux_zero`,
  `Papers.arxiv_2511_03967.hasDerivAt_lowerBoundAux`,
  `Papers.arxiv_2511_03967.deriv_lowerBoundAux_eq`,
  `Papers.arxiv_2511_03967.neg_deriv_lowerBoundAux_le`,
  `Papers.arxiv_2511_03967.continuous_deriv_lowerBoundAux`,
  `Papers.arxiv_2511_03967.lowerBoundAux_zero_sub_eq_intervalIntegral`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

section SharedHelpers

private lemma measurable_channelIncrement {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {i : ι}
    (hX : ∀ t : ℕ, Measurable (X i t)) (t : ℕ) :
    Measurable (channelIncrement f g lam X i t) := by
  rw [channelIncrement_def]; exact (measurable_scusumIncrement f g lam i).comp (hX t)

private lemma iIndepFun_channelIncrement_of_channel {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω} {i : ι}
    (hind : iIndepFun (X i) P) : iIndepFun (channelIncrement f g lam X i) P := by
  have heq : channelIncrement f g lam X i = fun t ω ↦ scusumIncrement f g lam i (X i t ω) := by
    ext t ω; exact channelIncrement_apply f g lam X i t ω
  rw [heq]
  exact hind.comp (fun _ ↦ scusumIncrement f g lam i)
    (fun _ ↦ measurable_scusumIncrement f g lam i)

private lemma identDistrib_channelIncrement_inf {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) (lam : ι → ℝ) (i : ι) (t : ℕ) :
    IdentDistrib (channelIncrement f g lam X i t) (channelIncrement f g lam X i 0) P_inf P_inf := by
  rw [channelIncrement_def, channelIncrement_def]
  exact (hM.identDistrib_channel_inf i t).comp (measurable_scusumIncrement f g lam i)

private lemma identDistrib_channelIncrement_postChange {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) (lam : ι → ℝ) (j i : ι) (t : ℕ) :
    IdentDistrib (channelIncrement f g lam X i t) (channelIncrement f g lam X i 0)
      (postChangeMeasure P_cp j) (postChangeMeasure P_cp j) := by
  rw [channelIncrement_def, channelIncrement_def]
  exact (hM.identDistrib_channel_postChange j i t).comp (measurable_scusumIncrement f g lam i)

private lemma identDistrib_channelIncrement_postChange_inf {ι : Type*} [Fintype ι] {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) (lam : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (t : ℕ) :
    IdentDistrib (channelIncrement f g lam X i t) (channelIncrement f g lam X i 0)
      (postChangeMeasure P_cp j) P_inf := by
  rw [channelIncrement_def, channelIncrement_def]
  exact ((hM.identDistrib_postChange_inf_of_ne hij t).trans
    (hM.identDistrib_channel_inf i t)).comp (measurable_scusumIncrement f g lam i)

private lemma integrable_of_integral_exp_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hmgf : ∫ ω, Real.exp (Z ω) ∂P = 1) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P := by
  by_contra hni; rw [integral_undef hni] at hmgf; norm_num at hmgf

private lemma exp_channelIncrement_postChange_of_ne {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) (t : ℕ) :
    Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i t ω))
        (postChangeMeasure P_cp j) ∧
      ∫ ω, Real.exp (channelIncrement f g lam X i t ω) ∂(postChangeMeasure P_cp j) = 1 := by
  have hint_inf := integrable_of_integral_exp_eq_one hmgf
  have hid := (identDistrib_channelIncrement_postChange_inf hM lam hij t).comp
    Real.continuous_exp.measurable
  exact ⟨hid.symm.integrable_snd hint_inf, hid.integral_eq.trans hmgf⟩

private lemma ofReal_untopA_eq_toENNReal {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENNReal.ofReal (((t.untopA : ℕ) : ℝ)) = ENat.toENNReal t := by
  cases t with
  | top => exact absurd rfl ht
  | coe k => exact (ENNReal.ofReal_natCast k).trans (ENat.toENNReal_coe k).symm

private lemma integral_untopA_eq_toReal_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    Integrable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) P ∧
      ∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have hae := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hfin
  have hm : Measurable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτ.measurable'
  have hint : Integrable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) P := by
    refine ⟨hm.stronglyMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
    rw [lintegral_congr_ae (hae.mono fun _ ↦ ofReal_untopA_eq_toENNReal)]
    exact hfin.lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P) =
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      lintegral_congr_ae (hae.mono fun _ ↦ ofReal_untopA_eq_toENNReal)]
  rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

private lemma cond_measureReal_eq_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

end SharedHelpers

/-! ### Lemma C.1: Pre-change survival positivity and conditional exponential tail bound -/

section LemmaC1

private lemma channelScusum_eq_zero_of_nonpos {ι Ω : Type*} {m : ℕ}
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {k : ι} {ν : ℕ} {ω : Ω}
    (hnonpos : ∀ t < ν, channelIncrement f g lam X k t ω ≤ 0) :
    ∀ n ≤ ν, channelScusum f g lam X k n ω = 0 := by
  intro n hn; induction n with
  | zero => simp
  | succ n ih =>
    rw [channelScusum_succ, ih ((Nat.le_succ n).trans hn), zero_add]
    exact max_eq_right (hnonpos n hn)

private lemma prob_channelIncrement_nonpos_inf {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {k : ι}
    (hff : InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hDF : 0 < InformationTheory.fisherDivergence (f k) (g k)) (hlam : 0 < lam k) :
    0 < P_inf {ω | channelIncrement f g lam X k 0 ω ≤ 0} := by
  by_contra h0
  have hzero : P_inf {ω | channelIncrement f g lam X k 0 ω ≤ 0} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hae : ∀ᵐ ω ∂P_inf, 0 ≤ channelIncrement f g lam X k 0 ω := by
    have hlt : ∀ᵐ ω ∂P_inf, ¬ (channelIncrement f g lam X k 0 ω ≤ 0) :=
      ae_iff.mpr (by simpa only [not_not] using hzero)
    filter_upwards [hlt] with ω hω using (not_le.mp hω).le
  have hneg := integral_channelIncrement_inf_neg hM hff hfg hlam hDF 0
  have hnonneg : 0 ≤ ∫ ω, channelIncrement f g lam X k 0 ω ∂P_inf := integral_nonneg_of_ae hae
  linarith

/-- Under `IsChangePointFamily`, positive Fisher divergences, and positive multipliers `lam k`,
the pre-change survival event `{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}` has
strictly positive probability for every `b > 0` and `ν : ℕ`. -/
theorem prob_minScusumStoppingTime_gt_pos_inf
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp)
    (hff : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hDF : ∀ k, 0 < InformationTheory.fisherDivergence (f k) (g k))
    (hlam : ∀ k, 0 < lam k) {b : ℝ} (hb : 0 < b) (ν : ℕ) :
    0 < P_inf {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω} := by
  have := hM.prob_inf
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have huniv : {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω} = Set.univ := by
      ext ω; simp [minScusumStoppingTime_def]
    rw [huniv, measure_univ]; exact zero_lt_one
  · let S : Finset (ι × ℕ) := Finset.univ ×ˢ Finset.range ν
    let sets : ι × ℕ → Set (EuclideanSpace ℝ (Fin m)) :=
      fun p ↦ scusumIncrement f g lam p.1 ⁻¹' Set.Iic 0
    have hsets_meas : ∀ p ∈ S, MeasurableSet (sets p) := fun p _ ↦
      measurableSet_Iic.preimage (measurable_scusumIncrement f g lam p.1)
    have hsub : (⋂ p ∈ S, (fun ω ↦ X p.1 p.2 ω) ⁻¹' sets p) ⊆
        {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω} := by
      intro ω hω
      simp only [mem_iInter, mem_preimage, sets, mem_Iic, S, Finset.mem_product, Finset.mem_univ,
        Finset.mem_range, true_and] at hω
      refine lt_minScusumStoppingTime_iff.mpr fun k ↦ ?_
      rw [← not_le, channelStoppingTime_le_iff]; rintro ⟨m, _, hmν, hbm⟩
      have hzero := channelScusum_eq_zero_of_nonpos (fun t ht ↦ by
        rw [channelIncrement_apply]; exact hω (k, t) ht) m hmν
      linarith
    have hind : P_inf (⋂ p ∈ S, (fun ω ↦ X p.1 p.2 ω) ⁻¹' sets p) =
        ∏ p ∈ S, P_inf ((fun ω ↦ X p.1 p.2 ω) ⁻¹' sets p) :=
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hM.indep_inf) S hsets_meas
    have hpos_term : ∀ p ∈ S, P_inf ((fun ω ↦ X p.1 p.2 ω) ⁻¹' sets p) ≠ 0 := by
      intro p _
      have hid : P_inf ((fun ω ↦ X p.1 p.2 ω) ⁻¹' sets p) =
          P_inf ((fun ω ↦ X p.1 0 ω) ⁻¹' sets p) :=
        (hM.identDistrib_channel_inf p.1 p.2).measure_mem_eq
          (measurableSet_Iic.preimage (measurable_scusumIncrement f g lam p.1))
      rw [hid, show ((fun ω ↦ X p.1 0 ω) ⁻¹' sets p) =
          {ω | channelIncrement f g lam X p.1 0 ω ≤ 0} by
        ext ω; simp [sets, channelIncrement_apply]]
      exact (prob_channelIncrement_nonpos_inf hM (hff p.1) (hfg p.1) (hDF p.1) (hlam p.1)).ne'
    have hprod_pos : 0 < P_inf (⋂ p ∈ S, (fun ω ↦ X p.1 p.2 ω) ⁻¹' sets p) := by
      rw [hind, pos_iff_ne_zero]; exact Finset.prod_ne_zero_iff.mpr hpos_term
    exact lt_of_lt_of_le hprod_pos (measure_mono hsub)

/-- **Lemma C.1 (`lem:main_condition_holds`)**: under `IsChangePointFamily` and pre-change
exponential moment condition `E_∞[exp(Y_k(X_{k,0}))] ≤ 1` for all channels `k`, for every
channel `i`, threshold `b > 0`, change point `ν : ℕ`, and `x : ℝ`,
`P_∞(Z_i(ν) ≥ x ∣ T(b) > ν) ≤ exp(-x)`. -/
theorem cond_measureReal_channelScusum_ge_le_exp_neg
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp)
    (hint : ∀ k, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X k 0 ω)) P_inf)
    (hle : ∀ k, ∫ ω, Real.exp (channelIncrement f g lam X k 0 ω) ∂P_inf ≤ 1)
    (i : ι) {b : ℝ} (hb : 0 < b) (ν : ℕ) (x : ℝ) :
    ((P_inf)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]).real
        {ω | x ≤ channelScusum f g lam X i ν ω} ≤ Real.exp (-x) := by
  classical
  have := hM.prob_inf; have : Nonempty ι := ⟨i⟩
  let S_all : Set Ω := {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}
  by_cases hS0 : P_inf S_all = 0
  · rw [cond_eq_zero_of_meas_eq_zero hS0, measureReal_zero]; exact (Real.exp_pos (-x)).le
  · have hS_meas : MeasurableSet S_all := (obsFiltration X hM.measurable_obs).le ν _
      ((isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b).measurableSet_gt ν)
    let traj : ι → Ω → (ℕ → EuclideanSpace ℝ (Fin m)) := fun k ω t ↦ X k t ω
    let inc_k : ι → ℕ → (ℕ → EuclideanSpace ℝ (Fin m)) → ℝ :=
      fun k t u ↦ scusumIncrement f g lam k (u t)
    have hinc_meas : ∀ k t, Measurable (inc_k k t) := fun k t ↦
      (measurable_scusumIncrement f g lam k).comp (measurable_pi_apply t)
    have hW_meas : ∀ k, Measurable (cusumProcess (inc_k k) ν) := fun k ↦
      ((stronglyAdapted_cusumProcess (ℱ := prefixFiltration (inc_k k) (hinc_meas k))
        (fun t ↦ (measurable_prefixFiltration_succ (inc_k k) (hinc_meas k) t).stronglyMeasurable)
        ν).mono ((prefixFiltration (inc_k k) (hinc_meas k)).le ν)).measurable
    have hτ_meas : ∀ k, Measurable (cusumStoppingTime (inc_k k) b) := fun k ↦
      (isStoppingTime_cusumStoppingTime (ℱ := prefixFiltration (inc_k k) (hinc_meas k))
        (fun t ↦ (measurable_prefixFiltration_succ (inc_k k) (hinc_meas k) t).stronglyMeasurable)
        b).measurable'
    have hZ_traj : ∀ k n ω,
        channelScusum f g lam X k n ω = cusumProcess (inc_k k) n (traj k ω) := by
      intro k n ω; induction n with
      | zero => simp [channelScusum_zero]
      | succ n ih => simp [channelScusum_succ, ih, inc_k, traj]
    have hT_traj : ∀ k ω,
        channelStoppingTime f g lam X k b ω = cusumStoppingTime (inc_k k) b (traj k ω) := by
      intro k ω
      rw [channelStoppingTime_eq_cusumStoppingTime_of_pos f g lam X k hb]
      simp only [cusumStoppingTime_def, ← channelScusum_def]
      congr 2; ext n; simp [hZ_traj k n ω]
    let B_k : ι → Set (ℕ → EuclideanSpace ℝ (Fin m)) :=
      fun k ↦ {u | (ν : WithTop ℕ) < cusumStoppingTime (inc_k k) b u}
    let A_i : Set (ℕ → EuclideanSpace ℝ (Fin m)) := {u | x ≤ cusumProcess (inc_k i) ν u} ∩ B_k i
    have hB_meas : ∀ k, MeasurableSet (B_k k) := fun k ↦
      measurableSet_lt measurable_const (hτ_meas k)
    have hA_meas : MeasurableSet A_i :=
      (measurableSet_le measurable_const (hW_meas i)).inter (hB_meas i)
    let sets₁ : ι → Set (ℕ → EuclideanSpace ℝ (Fin m)) := fun k ↦ if k = i then A_i else B_k k
    have hsets₁_meas : ∀ k ∈ (Finset.univ : Finset ι), MeasurableSet (sets₁ k) := fun k _ ↦ by
      by_cases hki : k = i
      · simp [sets₁, hki, hA_meas]
      · simp [sets₁, hki, hB_meas k]
    have hS_eq : S_all = ⋂ k ∈ (Finset.univ : Finset ι), traj k ⁻¹' B_k k := by
      ext ω; simp [S_all, B_k, hT_traj, lt_minScusumStoppingTime_iff]
    have hE_eq : S_all ∩ {ω | x ≤ channelScusum f g lam X i ν ω} =
        ⋂ k ∈ (Finset.univ : Finset ι), traj k ⁻¹' sets₁ k := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, hS_eq, mem_iInter, Finset.mem_univ,
        mem_preimage, forall_true_left, sets₁]
      refine ⟨fun ⟨hB, hx⟩ k ↦ ?_, fun h ↦ ⟨fun k ↦ ?_, ?_⟩⟩
      · split_ifs with hki
        · subst hki; exact ⟨show x ≤ cusumProcess (inc_k k) ν (traj k ω) by rwa [← hZ_traj], hB k⟩
        · exact hB k
      · have hk := h k; split_ifs at hk with hki
        · subst hki; exact hk.2
        · exact hk
      · have hi := h i; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hi
        rw [hZ_traj]; exact hi.1
    have hind := hM.iIndepFun_channelTraj_inf
    have hP_num : P_inf (S_all ∩ {ω | x ≤ channelScusum f g lam X i ν ω}) =
        P_inf (traj i ⁻¹' A_i) * ∏ k ∈ Finset.univ.erase i, P_inf (traj k ⁻¹' B_k k) := by
      rw [hE_eq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ hsets₁_meas,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [sets₁, ↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun k hk ↦ by
        simp only [traj]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1]
    have hP_den : P_inf S_all =
        P_inf (traj i ⁻¹' B_k i) * ∏ k ∈ Finset.univ.erase i, P_inf (traj k ⁻¹' B_k k) := by
      rw [hS_eq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ
        (fun k _ ↦ hB_meas k), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    let p_rest : ℝ≥0∞ := ∏ k ∈ Finset.univ.erase i, P_inf (traj k ⁻¹' B_k k)
    have hPi_pos : 0 < P_inf.real (traj i ⁻¹' B_k i) := by
      have hne0 : P_inf (traj i ⁻¹' B_k i) ≠ 0 := fun h0 ↦ hS0 (by rw [hP_den, h0, zero_mul])
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr hne0, measure_lt_top _ _⟩
    have hPrest_pos : 0 < p_rest.toReal := by
      have hne0 : p_rest ≠ 0 := fun h0 ↦ hS0 (by
        dsimp only [p_rest] at h0; rw [hP_den, h0, mul_zero])
      rw [ENNReal.toReal_pos_iff]
      exact ⟨pos_iff_ne_zero.mpr hne0, (ENNReal.prod_lt_top fun _ _ ↦ measure_lt_top _ _).lt_top⟩
    have hreal_eq : ((P_inf)[|S_all]).real {ω | x ≤ channelScusum f g lam X i ν ω} =
        P_inf.real (traj i ⁻¹' A_i) / P_inf.real (traj i ⁻¹' B_k i) := by
      rw [cond_measureReal_eq_div P_inf hS_meas, measureReal_def, measureReal_def, hP_num, hP_den]
      change (P_inf (traj i ⁻¹' A_i) * p_rest).toReal /
          (P_inf (traj i ⁻¹' B_k i) * p_rest).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        mul_div_mul_right _ _ hPrest_pos.ne']
    have hid_t := fun t ↦ (identDistrib_channelIncrement_inf hM lam i t).comp
      Real.continuous_exp.measurable
    have hPS := measureReal_cusumProcess_ge_inter_lt_le_exp_neg_mul
      (measurable_channelIncrement f g lam (hM.measurable_obs i))
      (iIndepFun_channelIncrement_of_channel f g lam (hM.iIndepFun_channel_inf i))
      (fun t ↦ (hid_t t).symm.integrable_snd (hint i))
      (fun t ↦ (hid_t t).integral_eq.trans_le (hle i)) hb ν x
    have hpreA : traj i ⁻¹' A_i =
        {ω | x ≤ cusumProcess (channelIncrement f g lam X i) ν ω ∧
          (ν : WithTop ℕ) < cusumStoppingTime (channelIncrement f g lam X i) b ω} := by
      ext ω; simp [A_i, B_k, ← hZ_traj, ← hT_traj, channelScusum_def,
        channelStoppingTime_eq_cusumStoppingTime_of_pos f g lam X i hb]
    have hpreB : traj i ⁻¹' B_k i =
        {ω | (ν : WithTop ℕ) < cusumStoppingTime (channelIncrement f g lam X i) b ω} := by
      ext ω; simp [B_k, ← hT_traj, channelStoppingTime_eq_cusumStoppingTime_of_pos f g lam X i hb]
    rw [hreal_eq, div_le_iff₀ hPi_pos, hpreA, hpreB]
    exact hPS

end LemmaC1

/-! ### Head-started channel stopping times and `L_{ij}(x; b)` -/

section HeadStartedStopping

/-- Head-started SCUSUM statistic `Z_i^{(x)}(n)` for channel `i` initialized at `x`. -/
noncomputable def headChannelScusum {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (x : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ProbabilityTheory.headCusumProcess (channelIncrement f g lam X i) x n ω

/-- Definitional bridge from `headChannelScusum` to `ProbabilityTheory.headCusumProcess`. -/
theorem headChannelScusum_def {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (x : ℝ) :
    headChannelScusum f g lam X i x =
      ProbabilityTheory.headCusumProcess (channelIncrement f g lam X i) x := by rfl

/-- At time `0`, `headChannelScusum` equals the initial head-start value `x`. -/
@[simp] theorem headChannelScusum_zero {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (x : ℝ) (ω : Ω) :
    headChannelScusum f g lam X i x 0 ω = x := by
  rw [headChannelScusum_def]; exact ProbabilityTheory.headCusumProcess_zero _ x ω

/-- One-step recursion `Z_i^{(x)}(n + 1) = max (Z_i^{(x)}(n) + Y_i(X_{i, n})) 0`. -/
@[simp] theorem headChannelScusum_succ {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (x : ℝ) (n : ℕ) (ω : Ω) :
    headChannelScusum f g lam X i x (n + 1) ω =
      max (headChannelScusum f g lam X i x n ω + channelIncrement f g lam X i n ω) 0 := by
  rw [headChannelScusum_def]; exact ProbabilityTheory.headCusumProcess_succ _ x n ω

/-- At zero head start `x = 0`, `headChannelScusum` coincides with `channelScusum`. -/
@[simp] theorem headChannelScusum_zero_headStart {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (n : ℕ) (ω : Ω) :
    headChannelScusum f g lam X i 0 n ω = channelScusum f g lam X i n ω := by
  rw [headChannelScusum_def, channelScusum_def]
  exact ProbabilityTheory.headCusumProcess_zero_headStart _ n ω

/-- Positive-time head-started channel stopping time `T_i^{(x)}(b) = inf {n ≥ 1 : b ≤ Z_i^{(x)}(n)}`
in `WithTop ℕ`. -/
noncomputable def headChannelStoppingTime {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (x b : ℝ) (ω : Ω) : WithTop ℕ :=
  ProbabilityTheory.headCusumStoppingTime (channelIncrement f g lam X i) x b ω

/-- Definitional bridge from `headChannelStoppingTime` to `headCusumStoppingTime`. -/
theorem headChannelStoppingTime_def {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (x b : ℝ) :
    headChannelStoppingTime f g lam X i x b =
      ProbabilityTheory.headCusumStoppingTime (channelIncrement f g lam X i) x b := by rfl

/-- For `0 < b`, `headChannelStoppingTime` at head start `0` equals `channelStoppingTime`. -/
theorem headChannelStoppingTime_zero_headStart_of_pos {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) {b : ℝ} (hb : 0 < b) :
    headChannelStoppingTime f g lam X i 0 b = channelStoppingTime f g lam X i b := by
  rw [headChannelStoppingTime_def,
    ProbabilityTheory.headCusumStoppingTime_zero_headStart_eq_cusumStoppingTime hb,
    channelStoppingTime_eq_cusumStoppingTime_of_pos f g lam X i hb]

/-- `headChannelStoppingTime` is antitone in the initial head start `x`. -/
theorem headChannelStoppingTime_antitone_headStart {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (b : ℝ)
    (ω : Ω) :
    headChannelStoppingTime f g lam X i x₂ b ω ≤ headChannelStoppingTime f g lam X i x₁ b ω :=
  ProbabilityTheory.headCusumStoppingTime_antitone_headStart hx _ b ω

/-- Expected head-started channel stopping time `L_{ij}(x; b) = E_j[T_i^{(x)}(b)]` under
`postChangeMeasure P_cp j`. -/
noncomputable def headExpectedStoppingTime {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_cp : ℕ → ι → Measure Ω) (j i : ι)
    (x b : ℝ) : ℝ :=
  ∫ ω, (((headChannelStoppingTime f g lam X i x b ω).untopA : ℕ) : ℝ)
    ∂(postChangeMeasure P_cp j)

/-- Definitional formula for `headExpectedStoppingTime`. -/
theorem headExpectedStoppingTime_def {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_cp : ℕ → ι → Measure Ω) (j i : ι)
    (x b : ℝ) :
    headExpectedStoppingTime f g lam X P_cp j i x b =
      ∫ ω, (((headChannelStoppingTime f g lam X i x b ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure P_cp j) := by rfl

/-- Under negative pre-change drift and `E_∞[exp(Y_i(X_{i,0}))] = 1`, the instantaneous increment
`Y_i(X_{i,0})` has strictly positive probability of being strictly positive under `P_inf`. -/
theorem prob_pos_channelIncrement_inf_of_mgf_eq
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam : 0 < lam i)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) :
    0 < P_inf {ω | 0 < channelIncrement f g lam X i 0 ω} := by
  have := hM.prob_inf
  by_contra h0
  have hzero : P_inf {ω | 0 < channelIncrement f g lam X i 0 ω} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hae_le : ∀ᵐ ω ∂P_inf, channelIncrement f g lam X i 0 ω ≤ 0 := by
    have hnot : ∀ᵐ ω ∂P_inf, ¬ (0 < channelIncrement f g lam X i 0 ω) :=
      ae_iff.mpr (by simpa only [not_not] using hzero)
    filter_upwards [hnot] with ω hω using not_lt.mp hω
  have hint_exp := integrable_of_integral_exp_eq_one hmgf
  let φ : Ω → ℝ := fun ω ↦ 1 - Real.exp (channelIncrement f g lam X i 0 ω)
  have hint_φ : Integrable φ P_inf := (integrable_const 1).sub hint_exp
  have hφ_nn : 0 ≤ᵐ[P_inf] φ := hae_le.mono fun _ hω ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr hω)
  have hφ_int : ∫ ω, φ ω ∂P_inf = 0 := by
    rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul,
      hmgf, sub_self]
  have hφ_ae : φ =ᵐ[P_inf] 0 := (integral_eq_zero_iff_of_nonneg_ae hφ_nn hint_φ).mp hφ_int
  have hY_ae : channelIncrement f g lam X i 0 =ᵐ[P_inf] 0 := by
    filter_upwards [hφ_ae] with ω hω
    exact Real.exp_injective ((by linarith [show 1 - Real.exp (channelIncrement f g lam X i 0 ω) = 0
      from hω] : Real.exp (channelIncrement f g lam X i 0 ω) = 1).trans Real.exp_zero.symm)
  have hzero_int : ∫ ω, channelIncrement f g lam X i 0 ω ∂P_inf = 0 := by
    rw [integral_congr_ae hY_ae]; simp
  have hneg := integral_channelIncrement_inf_neg hM hff hfg hlam hDF 0
  linarith

/-- For an unaffected channel `i ≠ j`, `Y_i(X_{i,0})` has strictly positive probability of being
strictly positive under `postChangeMeasure P_cp j`. -/
theorem prob_pos_channelIncrement_postChange_of_ne
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam : 0 < lam i)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) :
    0 < (postChangeMeasure P_cp j) {ω | 0 < channelIncrement f g lam X i 0 ω} := by
  have hinf := prob_pos_channelIncrement_inf_of_mgf_eq hM hff hfg hDF hlam hmgf
  have heq := (identDistrib_channelIncrement_postChange_inf hM lam hij 0).measure_mem_eq
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
  change (postChangeMeasure P_cp j) {ω | 0 < channelIncrement f g lam X i 0 ω} =
    P_inf {ω | 0 < channelIncrement f g lam X i 0 ω} at heq
  rwa [heq]

/-- For `i ≠ j`, the head-started channel stopping time `headChannelStoppingTime f g lam X i x b`
has finite `ℝ≥0∞` expectation under `postChangeMeasure P_cp j`. -/
theorem lintegral_headChannelStoppingTime_ne_top_postChange_of_ne
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam : 0 < lam i)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) (x b : ℝ) :
    ∫⁻ ω, ENat.toENNReal (headChannelStoppingTime f g lam X i x b ω)
        ∂(postChangeMeasure P_cp j) ≠ ⊤ := by
  have := hM.prob_postChange j
  rw [headChannelStoppingTime_def]
  exact ProbabilityTheory.lintegral_headCusumStoppingTime_ne_top
    (measurable_channelIncrement f g lam (hM.measurable_obs i))
    (iIndepFun_channelIncrement_of_channel f g lam (hM.iIndepFun_channel_postChange j i))
    (identDistrib_channelIncrement_postChange hM lam j i)
    (prob_pos_channelIncrement_postChange_of_ne hM hij hff hfg hDF hlam hmgf) x b

/-- For `0 < b`, `headExpectedStoppingTime` at head start `0` equals `E_j[T_i(b)]`. -/
theorem headExpectedStoppingTime_zero {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_cp : ℕ → ι → Measure Ω) (j i : ι)
    {b : ℝ} (hb : 0 < b) :
    headExpectedStoppingTime f g lam X P_cp j i 0 b =
      ∫ ω, (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure P_cp j) := by
  simp only [headExpectedStoppingTime_def,
    headChannelStoppingTime_zero_headStart_of_pos f g lam X i hb]

/-- `headExpectedStoppingTime` is always nonnegative. -/
theorem headExpectedStoppingTime_nonneg {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_cp : ℕ → ι → Measure Ω) (j i : ι)
    (x b : ℝ) : 0 ≤ headExpectedStoppingTime f g lam X P_cp j i x b :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Antitonicity of `headExpectedStoppingTime` in the head start `x` whenever `L_{ij}(x₁; b)` has
finite `ℝ≥0∞` expectation under `postChangeMeasure P_cp j` (valid for all `i, j : ι`). -/
theorem headExpectedStoppingTime_antitone_of_lintegral_ne_top
    {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_cp : ℕ → ι → Measure Ω} {j i : ι}
    (hX : ∀ t, Measurable (X i t)) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (b : ℝ)
    (hfin : ∫⁻ ω, ENat.toENNReal (headChannelStoppingTime f g lam X i x₁ b ω)
        ∂(postChangeMeasure P_cp j) ≠ ⊤) :
    headExpectedStoppingTime f g lam X P_cp j i x₂ b ≤
      headExpectedStoppingTime f g lam X P_cp j i x₁ b := by
  let Pj := postChangeMeasure P_cp j
  let Z := channelIncrement f g lam X i
  have hZ := measurable_channelIncrement f g lam hX
  let ℱ := prefixFiltration Z hZ
  have hZ_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t) := fun t ↦
    (measurable_prefixFiltration_succ Z hZ t).stronglyMeasurable
  have hmono : ∫⁻ ω, ENat.toENNReal (headChannelStoppingTime f g lam X i x₂ b ω) ∂Pj ≤
      ∫⁻ ω, ENat.toENNReal (headChannelStoppingTime f g lam X i x₁ b ω) ∂Pj :=
    lintegral_mono fun ω ↦
      ENat.toENNReal_mono (headChannelStoppingTime_antitone_headStart f g lam X i hx b ω)
  have hfin₂ : ∫⁻ ω, ENat.toENNReal (headChannelStoppingTime f g lam X i x₂ b ω) ∂Pj ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hmono
  have heq₁ := (integral_untopA_eq_toReal_lintegral
    (ProbabilityTheory.isStoppingTime_headCusumStoppingTime hZ_sm x₁ b) hfin).2
  have heq₂ := (integral_untopA_eq_toReal_lintegral
    (ProbabilityTheory.isStoppingTime_headCusumStoppingTime hZ_sm x₂ b) hfin₂).2
  rw [headExpectedStoppingTime_def, headExpectedStoppingTime_def]
  change ∫ ω, (((headChannelStoppingTime f g lam X i x₂ b ω).untopA : ℕ) : ℝ) ∂Pj ≤
    ∫ ω, (((headChannelStoppingTime f g lam X i x₁ b ω).untopA : ℕ) : ℝ) ∂Pj
  simp_rw [headChannelStoppingTime_def]
  rw [heq₁, heq₂]; exact ENNReal.toReal_mono hfin hmono

/-- Monotonicity (`eq:monotone_Lij`): for `i ≠ j`, `L_{ij}(x₂; b) ≤ L_{ij}(x₁; b)` whenever
`x₁ ≤ x₂`. -/
theorem headExpectedStoppingTime_antitone
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam : 0 < lam i)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (b : ℝ) :
    headExpectedStoppingTime f g lam X P_cp j i x₂ b ≤
      headExpectedStoppingTime f g lam X P_cp j i x₁ b :=
  headExpectedStoppingTime_antitone_of_lintegral_ne_top (hM.measurable_obs i) hx b
    (lintegral_headChannelStoppingTime_ne_top_postChange_of_ne hM hij hff hfg hDF hlam hmgf x₁ b)

/-- Lorden's exponential ARL lower bound (`eq:E_j_sigma_i`): for `i ≠ j` and `0 < b`,
`Real.exp b ≤ L_{ij}(0; b)`. -/
theorem exp_le_headExpectedStoppingTime_zero
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam : 0 < lam i)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1)
    {b : ℝ} (hb : 0 < b) :
    Real.exp b ≤ headExpectedStoppingTime f g lam X P_cp j i 0 b := by
  have := hM.prob_postChange j
  let Pj := postChangeMeasure P_cp j
  let Z := channelIncrement f g lam X i
  have hZ := measurable_channelIncrement f g lam (hM.measurable_obs i)
  let ℱ := prefixFiltration Z hZ
  have hZ_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t) := fun t ↦
    (measurable_prefixFiltration_succ Z hZ t).stronglyMeasurable
  have hind_Z := iIndepFun_channelIncrement_of_channel f g lam
    (hM.iIndepFun_channel_postChange j i)
  have hcond_exp : ∀ t, Pj[fun ω ↦ Real.exp (Z t ω) | ℱ t] ≤ᵐ[Pj] 1 := fun t ↦ by
    have hce := condExp_comp_of_indep hZ_sm (hind_Z.indep_prefixFiltration hZ) Real.exp
      Real.measurable_exp t
    have heq1 := (exp_channelIncrement_postChange_of_ne hM hij hmgf t).2
    filter_upwards [hce] with ω hω; rw [hω, heq1]; rfl
  have hfin : ∫⁻ ω, ENat.toENNReal (cusumStoppingTime Z b ω) ∂Pj ≠ ⊤ := by
    have h := lintegral_headChannelStoppingTime_ne_top_postChange_of_ne
      hM hij hff hfg hDF hlam hmgf 0 b
    rwa [headChannelStoppingTime_zero_headStart_of_pos f g lam X i hb,
      channelStoppingTime_eq_cusumStoppingTime_of_pos f g lam X i hb] at h
  have harl := exp_le_toReal_lintegral_cusumStoppingTime (ℱ := ℱ) (P₀ := Pj) hb hZ_sm
    (fun t ↦ (exp_channelIncrement_postChange_of_ne hM hij hmgf t).1) hcond_exp hfin
  have hτ_eq := (integral_untopA_eq_toReal_lintegral
    (isStoppingTime_cusumStoppingTime hZ_sm b) hfin).2
  rw [headExpectedStoppingTime_zero f g lam X P_cp j i hb,
    channelStoppingTime_eq_cusumStoppingTime_of_pos f g lam X i hb]
  exact harl.trans_eq hτ_eq.symm

end HeadStartedStopping

/-! ### Overshoot supremum `ω_i`, `l_{ij}(x; b)`, Lemma A.1, and Lemma C.2 -/

section OvershootAndBounds

/-- Overshoot supremum `ω_i = sup_{t > 0, P_∞(Y_i ≥ t) > 0} E_∞[Y_i - t ∣ Y_i ≥ t]`. -/
noncomputable def supOvershoot {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω) (i : ι) : ℝ :=
  sSup ((fun t : ℝ ↦
    ∫ ω, (channelIncrement f g lam X i 0 ω - t)
      ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}])) ''
    {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω}})

/-- Definitional formula for `supOvershoot`. -/
theorem supOvershoot_def {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω) (i : ι) :
    supOvershoot f g lam X P_inf i =
      sSup ((fun t : ℝ ↦
        ∫ ω, (channelIncrement f g lam X i 0 ω - t)
          ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}])) ''
        {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω}}) := by rfl

/-- When `0 < P_inf {0 < Y_i}` and the overshoot set is bounded above (`hbdd`, an unstated Case-1
hypothesis required because literal `ω_i < ∞` at `main.tex:1520` fails in general; see Erratum 6
in `README.md#formalization-notes`), `0 ≤ ω_i`. -/
theorem supOvershoot_nonneg {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {i : ι}
    (hX : Measurable (X i 0))
    (hpos : 0 < P_inf {ω | 0 < channelIncrement f g lam X i 0 ω})
    (hbdd : BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X i 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω}})) :
    0 ≤ supOvershoot f g lam X P_inf i := by
  have hex_t : ∃ n : ℕ, 0 < P_inf {ω | 1 / ((n : ℝ) + 1) ≤ channelIncrement f g lam X i 0 ω} := by
    by_contra hno; push Not at hno
    have hunion : {ω | 0 < channelIncrement f g lam X i 0 ω} =
        ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) ≤ channelIncrement f g lam X i 0 ω} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h; exact ⟨n, hn.le⟩
    exact hpos.ne' (hunion ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hno n))
  obtain ⟨n₀, hn₀⟩ := hex_t
  let t₀ : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hmY : Measurable (channelIncrement f g lam X i 0) := by
    rw [channelIncrement_def]; exact (measurable_scusumIncrement f g lam i).comp hX
  have hae : 0 ≤ᵐ[P_inf[|{ω | t₀ ≤ channelIncrement f g lam X i 0 ω}]]
      fun ω ↦ channelIncrement f g lam X i 0 ω - t₀ :=
    (ae_cond_mem (hmY measurableSet_Ici)).mono fun _ hω ↦ sub_nonneg.mpr hω
  rw [supOvershoot_def]
  exact (integral_nonneg_of_ae hae).trans (le_csSup hbdd ⟨t₀, ⟨by positivity, hn₀⟩, rfl⟩)

/-- Auxiliary lower bound function `l_{ij}(x; b)` from Lemma A.1. -/
noncomputable def lowerBoundAux {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) (x b : ℝ) : ℝ :=
  (x - Real.exp (-(b - x)) * (supOvershoot f g lam X P_inf i + b)) /
      (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
    (1 - Real.exp (-(b - x))) * headExpectedStoppingTime f g lam X P_cp j i 0 b

/-- Definitional formula for `lowerBoundAux`. -/
theorem lowerBoundAux_def {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) (x b : ℝ) :
    lowerBoundAux f g lam X P_inf P_cp j i x b =
      (x - Real.exp (-(b - x)) * (supOvershoot f g lam X P_inf i + b)) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
        (1 - Real.exp (-(b - x))) * headExpectedStoppingTime f g lam X P_cp j i 0 b := by rfl

private lemma setIntegral_sub_le_supOvershoot_mul {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} [IsProbabilityMeasure P_inf]
    {i : ι} (hbdd : BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X i 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω}}))
    {t : ℝ} (ht_pos : 0 < t) :
    ∫ ω in {ω | t ≤ channelIncrement f g lam X i 0 ω},
        (channelIncrement f g lam X i 0 ω - t) ∂P_inf ≤
      supOvershoot f g lam X P_inf i *
        P_inf.real {ω | t ≤ channelIncrement f g lam X i 0 ω} := by
  by_cases hP0 : P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω} = 0
  · rw [show P_inf.real {ω | t ≤ channelIncrement f g lam X i 0 ω} = 0 by
          rw [measureReal_def, hP0, ENNReal.toReal_zero],
      mul_zero, setIntegral_measure_zero _ hP0]
  · have hP_pos : 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω} := pos_iff_ne_zero.mpr hP0
    have hP_real_pos : 0 < P_inf.real {ω | t ≤ channelIncrement f g lam X i 0 ω} := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]; exact ⟨hP_pos, measure_lt_top _ _⟩
    have hcond_eq : ∫ ω in {ω | t ≤ channelIncrement f g lam X i 0 ω},
          (channelIncrement f g lam X i 0 ω - t) ∂P_inf =
        P_inf.real {ω | t ≤ channelIncrement f g lam X i 0 ω} *
          ∫ ω, (channelIncrement f g lam X i 0 ω - t)
            ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}]) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def, mul_inv_cancel_left₀ hP_real_pos.ne']
    rw [hcond_eq, mul_comm (supOvershoot f g lam X P_inf i)]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨t, ⟨ht_pos, hP_pos⟩, rfl⟩) measureReal_nonneg

private lemma upperExit_overshoot_setIntegral_le
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hbdd : BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X i 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω}}))
    {b x : ℝ} (hxb : x < b)
    (hfin_σ : ∫⁻ ω, ENat.toENNReal (twoSidedExitTime (channelIncrement f g lam X i) x b ω)
        ∂(postChangeMeasure P_cp j) ≠ ⊤)
    (hint_Sσ : Integrable (stoppedValue (partialSumProcess (channelIncrement f g lam X i))
      (twoSidedExitTime (channelIncrement f g lam X i) x b)) (postChangeMeasure P_cp j)) :
    ∫ ω in {ω | b - x ≤ stoppedValue (partialSumProcess (channelIncrement f g lam X i))
        (twoSidedExitTime (channelIncrement f g lam X i) x b) ω},
      (stoppedValue (partialSumProcess (channelIncrement f g lam X i))
        (twoSidedExitTime (channelIncrement f g lam X i) x b) ω - (b - x))
        ∂(postChangeMeasure P_cp j) ≤
      supOvershoot f g lam X P_inf i * (postChangeMeasure P_cp j).real
        {ω | b - x ≤ stoppedValue (partialSumProcess (channelIncrement f g lam X i))
          (twoSidedExitTime (channelIncrement f g lam X i) x b) ω} := by
  have := hM.prob_inf; have := hM.prob_postChange j
  let Pj := postChangeMeasure P_cp j
  let Z := channelIncrement f g lam X i
  let S := partialSumProcess Z
  let σ := twoSidedExitTime Z x b
  let ω_i := supOvershoot f g lam X P_inf i
  have hZ := measurable_channelIncrement f g lam (hM.measurable_obs i)
  let ℱ := prefixFiltration Z hZ
  have hZ_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t) := fun t ↦
    (measurable_prefixFiltration_succ Z hZ t).stronglyMeasurable
  have hσ_st : IsStoppingTime ℱ σ := isStoppingTime_twoSidedExitTime hZ_sm x b
  have hind_Z := iIndepFun_channelIncrement_of_channel f g lam
    (hM.iIndepFun_channel_postChange j i)
  have hZ0_int_inf := integrable_channelIncrement_inf hM lam hff hfg 0
  have hid_inf_j := identDistrib_channelIncrement_postChange_inf hM lam hij
  have hZ_int : ∀ t, Integrable (Z t) Pj := fun t ↦ (hid_inf_j t).symm.integrable_snd hZ0_int_inf
  let A : ℕ → Set Ω := fun n ↦ {ω | σ ω = ((n + 1 : ℕ) : WithTop ℕ) ∧ b - x ≤ S (n + 1) ω}
  have hS_meas : ∀ n, Measurable[ℱ n] (S n) := fun n ↦
    (stronglyAdapted_partialSumProcess hZ_sm n).measurable
  have hS_amb : ∀ n, Measurable (S n) := fun n ↦ (hS_meas n).mono (ℱ.le n) le_rfl
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    ((ℱ.le (n + 1)) _ (hσ_st.measurableSet_eq (n + 1))).inter ((hS_amb (n + 1)) measurableSet_Ici)
  have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦ Set.disjoint_left.mpr fun ω hm hn ↦
    hmn (Nat.succ.inj (WithTop.coe_inj.mp (hm.1.symm.trans hn.1)))
  have hstep : ∀ n : ℕ, ∫ ω in A n, (S (n + 1) ω - (b - x)) ∂Pj ≤ ω_i * Pj.real (A n) := by
    intro n
    let B : Set Ω := {ω | (n : WithTop ℕ) < σ ω}
    let T : Ω → ℝ := B.indicator (fun ω ↦ b - x - S n ω)
    have hB_fil : MeasurableSet[ℱ n] B := hσ_st.measurableSet_gt n
    have hT_fil : Measurable[ℱ n] T := (measurable_const.sub (hS_meas n)).indicator hB_fil
    have hT_meas : Measurable T := hT_fil.mono (ℱ.le n) le_rfl
    have hB_pos : ∀ ω ∈ B, 0 < b - x - S n ω := by
      intro ω hω
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [S, partialSumProcess_zero, sub_pos.mpr hxb]
      · have hlt : (n : WithTop ℕ) < σ ω := hω
        rw [show σ = hittingAfter S (Set.Iic (-x) ∪ Set.Ici (b - x)) 1 from
          twoSidedExitTime_eq_hittingAfter Z x b] at hlt
        have hnot := notMem_of_lt_hittingAfter hlt hn_pos
        simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at hnot
        exact sub_pos.mpr hnot.2
    have hA_iff : ∀ ω, ω ∈ A n ↔ 0 < T ω ∧ T ω ≤ Z n ω := by
      intro ω; refine ⟨fun ⟨hσn, hSn⟩ ↦ ?_, fun ⟨hpos, hle⟩ ↦ ?_⟩
      · have hBω : ω ∈ B := by
          change (n : WithTop ℕ) < σ ω
          rw [hσn]; exact WithTop.coe_lt_coe.mpr n.lt_succ_self
        have hTω : T ω = b - x - S n ω := Set.indicator_of_mem hBω _
        have hSn' : b - x ≤ S n ω + Z n ω := by simpa [S, partialSumProcess_succ] using hSn
        exact ⟨hTω ▸ hB_pos ω hBω, by linarith⟩
      · have hBω : ω ∈ B := by
          by_contra hnot
          dsimp only [T] at hpos
          rw [Set.indicator_of_notMem hnot] at hpos
          exact lt_irrefl 0 hpos
        have hTω : T ω = b - x - S n ω := Set.indicator_of_mem hBω _
        have hSn : b - x ≤ S (n + 1) ω := by
          rw [show S (n + 1) ω = S n ω + Z n ω from partialSumProcess_succ Z n ω]; linarith
        have hle_σ : σ ω ≤ ((n + 1 : ℕ) : WithTop ℕ) :=
          twoSidedExitTime_le_iff.mpr ⟨n + 1, n.succ_pos, le_rfl, Or.inr hSn⟩
        have heq_σ : σ ω = ((n + 1 : ℕ) : WithTop ℕ) := by
          cases hσ : σ ω with
          | top => rw [hσ] at hle_σ; exact absurd hle_σ (not_le_of_gt (WithTop.coe_lt_top (n + 1)))
          | coe k =>
            change (n : WithTop ℕ) < σ ω at hBω
            rw [hσ] at hBω hle_σ
            have h1 : n < k := WithTop.coe_lt_coe.mp hBω
            have h2 : k ≤ n + 1 := WithTop.coe_le_coe.mp hle_σ
            have : k = n + 1 := by omega
            subst this; rfl
        exact ⟨heq_σ, hSn⟩
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hT_meas.aemeasurable
      (hZ n).aemeasurable).mp (indep_of_indep_of_le_left (hind_Z.indep_prefixFiltration hZ n)
        hT_fil.comap_le)
    rw [(hid_inf_j n).map_eq] at hprod
    let F₁ : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.1 ∧ p.1 ≤ p.2 then p.2 - p.1 else 0
    let F₂ : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.1 ∧ p.1 ≤ p.2 then 1 else 0
    have hsetF : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd)
    have hF₁_meas : Measurable F₁ :=
      Measurable.ite hsetF (measurable_snd.sub measurable_fst) measurable_const
    have hF₂_meas : Measurable F₂ := Measurable.ite hsetF measurable_const measurable_const
    have hF₁_eq : ∀ ω, F₁ (T ω, Z n ω) = (A n).indicator (fun ω ↦ S (n + 1) ω - (b - x)) ω := by
      intro ω; by_cases hω : ω ∈ A n
      · have hBω : ω ∈ B := by
          change (n : WithTop ℕ) < σ ω
          rw [hω.1]; exact WithTop.coe_lt_coe.mpr n.lt_succ_self
        dsimp only [F₁]
        rw [Set.indicator_of_mem hω, ite_eq_left_iff.mpr fun h ↦ absurd ((hA_iff ω).mp hω) h]
        dsimp only [T]
        rw [Set.indicator_of_mem hBω,
          show S (n + 1) ω = S n ω + Z n ω from partialSumProcess_succ Z n ω]; ring
      · rw [Set.indicator_of_notMem hω]
        dsimp only [F₁]
        exact ite_eq_right_iff.mpr fun h ↦ absurd ((hA_iff ω).mpr h) hω
    have hF₂_eq : ∀ ω, F₂ (T ω, Z n ω) = (A n).indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω; by_cases hω : ω ∈ A n
      · rw [Set.indicator_of_mem hω]
        dsimp only [F₂]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ((hA_iff ω).mp hω) h
      · rw [Set.indicator_of_notMem hω]
        dsimp only [F₂]
        exact ite_eq_right_iff.mpr fun h ↦ absurd ((hA_iff ω).mpr h) hω
    have hF₁_comp_int : Integrable (fun ω ↦ F₁ (T ω, Z n ω)) Pj := by
      simp_rw [hF₁_eq]
      exact ((integrable_partialSumProcess hZ_int (n + 1)).sub
        (integrable_const (b - x))).indicator (hA_meas n)
    have hF₂_comp_int : Integrable (fun ω ↦ F₂ (T ω, Z n ω)) Pj := by
      simp_rw [hF₂_eq]; exact (integrable_const (1 : ℝ)).indicator (hA_meas n)
    have hF₁_prod : Integrable F₁ ((Pj.map T).prod (P_inf.map (Z 0))) := by
      rw [← hprod]; exact (integrable_map_measure hF₁_meas.aestronglyMeasurable
        (hT_meas.prodMk (hZ n)).aemeasurable).mpr hF₁_comp_int
    have hF₂_prod : Integrable F₂ ((Pj.map T).prod (P_inf.map (Z 0))) := by
      rw [← hprod]; exact (integrable_map_measure hF₂_meas.aestronglyMeasurable
        (hT_meas.prodMk (hZ n)).aemeasurable).mpr hF₂_comp_int
    have hLHS : ∫ ω in A n, (S (n + 1) ω - (b - x)) ∂Pj =
        ∫ t, (∫ y, F₁ (t, y) ∂(P_inf.map (Z 0))) ∂(Pj.map T) := by
      rw [← integral_indicator (hA_meas n)]; simp_rw [← hF₁_eq]
      rw [← integral_map (hT_meas.prodMk (hZ n)).aemeasurable hF₁_meas.aestronglyMeasurable,
        hprod, integral_prod F₁ hF₁_prod]
    have hRHS : Pj.real (A n) = ∫ t, (∫ y, F₂ (t, y) ∂(P_inf.map (Z 0))) ∂(Pj.map T) := by
      rw [show Pj.real (A n) = ∫ ω, (A n).indicator (fun _ ↦ (1 : ℝ)) ω ∂Pj by
        rw [integral_indicator (hA_meas n), setIntegral_const, smul_eq_mul, mul_one]]
      simp_rw [← hF₂_eq]
      rw [← integral_map (hT_meas.prodMk (hZ n)).aemeasurable hF₂_meas.aestronglyMeasurable,
        hprod, integral_prod F₂ hF₂_prod]
    have hinner : ∀ t : ℝ,
        ∫ y, F₁ (t, y) ∂(P_inf.map (Z 0)) ≤ ω_i * ∫ y, F₂ (t, y) ∂(P_inf.map (Z 0)) := by
      intro t; by_cases ht_pos : 0 < t
      · have hset_m : MeasurableSet {ω' | t ≤ Z 0 ω'} := (hZ 0) measurableSet_Ici
        have hm₁ : Measurable (fun y : ℝ ↦ F₁ (t, y)) :=
          hF₁_meas.comp (measurable_const.prodMk measurable_id)
        have hI1 : ∫ y, F₁ (t, y) ∂(P_inf.map (Z 0)) =
            ∫ ω' in {ω' | t ≤ Z 0 ω'}, (Z 0 ω' - t) ∂P_inf := by
          rw [integral_map (hZ 0).aemeasurable hm₁.aestronglyMeasurable,
            ← integral_indicator hset_m]
          exact integral_congr_ae (Eventually.of_forall fun ω' ↦ by
            dsimp only [F₁]
            by_cases hle : t ≤ Z 0 ω'
            · rw [Set.indicator_of_mem hle]
              exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht_pos, hle⟩ h
            · rw [Set.indicator_of_notMem hle]
              exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hle)
        have hm₂ : Measurable (fun y : ℝ ↦ F₂ (t, y)) :=
          hF₂_meas.comp (measurable_const.prodMk measurable_id)
        have hI2 : ∫ y, F₂ (t, y) ∂(P_inf.map (Z 0)) = P_inf.real {ω' | t ≤ Z 0 ω'} := by
          rw [integral_map (hZ 0).aemeasurable hm₂.aestronglyMeasurable,
            show (fun ω' ↦ F₂ (t, Z 0 ω')) = {ω' | t ≤ Z 0 ω'}.indicator (fun _ ↦ (1 : ℝ)) from
              funext fun ω' ↦ by
                dsimp only [F₂]
                by_cases hle : t ≤ Z 0 ω'
                · rw [Set.indicator_of_mem hle]
                  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht_pos, hle⟩ h
                · rw [Set.indicator_of_notMem hle]
                  exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hle,
            integral_indicator hset_m, setIntegral_const, smul_eq_mul, mul_one]
        rw [hI1, hI2]; exact setIntegral_sub_le_supOvershoot_mul hbdd ht_pos
      · have h1 : (fun y ↦ F₁ (t, y)) = 0 :=
          funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 ht_pos
        have h2 : (fun y ↦ F₂ (t, y)) = 0 :=
          funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 ht_pos
        simp [h1, h2]
    rw [hLHS, hRHS, ← integral_const_mul]
    exact integral_mono hF₁_prod.integral_prod_left
      (hF₂_prod.integral_prod_left.const_mul ω_i) hinner
  let U_ev : Set Ω := {ω | b - x ≤ stoppedValue S σ ω}
  have hae_fin : ∀ᵐ ω ∂Pj, σ ω ≠ ⊤ := hσ_st.ae_ne_top_of_lintegral_toENNReal_ne_top hfin_σ
  have hunion_ae : (⋃ n : ℕ, A n : Set Ω) =ᵐ[Pj] U_ev := by
    filter_upwards [hae_fin] with ω hω
    simp only [mem_iUnion, A, U_ev, mem_ofPred_eq]
    refine ⟨fun ⟨n, hσn, hSn⟩ ↦ ?_, fun hU ↦ ?_⟩
    · have hsv : stoppedValue S σ ω = S (n + 1) ω := by
        change S (σ ω).untopA ω = S (n + 1) ω; rw [hσn]; rfl
      rwa [hsv]
    · have h1 : (1 : WithTop ℕ) ≤ σ ω := one_le_twoSidedExitTime Z x b ω
      cases hσ : σ ω with
      | top => exact absurd hσ hω
      | coe k =>
        rw [hσ] at h1
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_zero_of_lt (WithTop.coe_le_coe.mp h1))
        rw [Nat.succ_eq_add_one] at hn; subst hn
        have hsv : stoppedValue S σ ω = S (n + 1) ω := by
          change S (σ ω).untopA ω = S (n + 1) ω; rw [hσ]; rfl
        exact ⟨n, rfl, hsv ▸ hU⟩
  have hhas_lhs : HasSum (fun n : ℕ ↦ ∫ ω in A n, (S (n + 1) ω - (b - x)) ∂Pj)
      (∫ ω in U_ev, (stoppedValue S σ ω - (b - x)) ∂Pj) := by
    have hsum := hasSum_integral_iUnion hA_meas hA_disj
      (hint_Sσ.sub (integrable_const (b - x))).integrableOn
    rw [setIntegral_congr_set hunion_ae] at hsum
    refine hsum.congr_fun fun n ↦ setIntegral_congr_fun (hA_meas n) fun ω hω ↦ ?_
    have hsv : stoppedValue S σ ω = S (n + 1) ω := by
      change S (σ ω).untopA ω = S (n + 1) ω; rw [hω.1]; rfl
    dsimp only [Pi.sub_apply]; rw [hsv]
  have hhas_rhs : HasSum (fun n : ℕ ↦ ω_i * Pj.real (A n)) (ω_i * Pj.real U_ev) := by
    have h1_int : Integrable (fun _ ↦ (1 : ℝ)) Pj := integrable_const 1
    have hsum := (hasSum_integral_iUnion hA_meas hA_disj h1_int.integrableOn).mul_left ω_i
    rw [setIntegral_congr_set hunion_ae, setIntegral_const, smul_eq_mul, mul_one] at hsum
    exact hsum.congr_fun fun n ↦ by rw [setIntegral_const, smul_eq_mul, mul_one]
  exact hhas_lhs.tsum_eq ▸ hhas_rhs.tsum_eq ▸ hhas_lhs.summable.tsum_le_tsum hstep hhas_rhs.summable

private lemma prob_exists_ge_exp_le_exp_neg
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) (c : ℝ) :
    (postChangeMeasure P_cp j).real
        {ω | ∃ n : ℕ,
          Real.exp c ≤ Real.exp (partialSumProcess (channelIncrement f g lam X i) n ω)} ≤
      Real.exp (-c) := by
  have := hM.prob_postChange j
  let Pj := postChangeMeasure P_cp j
  let Z := channelIncrement f g lam X i
  let S := partialSumProcess Z
  have hZ := measurable_channelIncrement f g lam (hM.measurable_obs i)
  let ℱ := prefixFiltration Z hZ
  have hZ_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t) := fun t ↦
    (measurable_prefixFiltration_succ Z hZ t).stronglyMeasurable
  have hind_Z := iIndepFun_channelIncrement_of_channel f g lam
    (hM.iIndepFun_channel_postChange j i)
  let M : ℕ → Ω → ℝ := fun n ω ↦ Real.exp (S n ω)
  have hM_adp : StronglyAdapted ℱ M := fun n ↦
    Real.continuous_exp.comp_stronglyMeasurable (stronglyAdapted_partialSumProcess hZ_sm n)
  have hM_int : ∀ n, Integrable (M n) Pj := by
    intro n; induction n with
    | zero => simp [M, S]
    | succ n ih =>
      rw [show M (n + 1) = fun ω ↦ M n ω * Real.exp (Z n ω) from
        funext fun ω ↦ by simp [M, S, partialSumProcess_succ, Real.exp_add]]
      have hind_m : IndepFun (M n) (fun ω ↦ Real.exp (Z n ω)) Pj := by
        refine indep_of_indep_of_le_left
          (indep_of_indep_of_le_right (hind_Z.indep_prefixFiltration hZ n) ?_)
          (hM_adp n).measurable.comap_le
        change MeasurableSpace.comap (Real.exp ∘ Z n) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono Real.measurable_exp.comap_le
      exact hind_m.integrable_mul ih (exp_channelIncrement_postChange_of_ne hM hij hmgf n).1
  have hM_super : Supermartingale M ℱ Pj := by
    refine supermartingale_of_condExp_sub_nonneg_nat hM_adp hM_int fun n ↦ ?_
    have hmul : M (n + 1) = M n * fun ω ↦ Real.exp (Z n ω) :=
      funext fun ω ↦ by simp [M, S, partialSumProcess_succ, Real.exp_add]
    have hce_mul := condExp_mul_of_stronglyMeasurable_left (hM_adp n) (hmul ▸ hM_int (n + 1))
      (exp_channelIncrement_postChange_of_ne hM hij hmgf n).1
    have hce_Y := condExp_comp_of_indep hZ_sm (hind_Z.indep_prefixFiltration hZ)
      Real.exp Real.measurable_exp n
    have hce_sub := condExp_sub (hM_int n) (hM_int (n + 1)) (ℱ n)
    have hce_self := condExp_of_stronglyMeasurable (ℱ.le n) (hM_adp n) (hM_int n)
    filter_upwards [hce_sub, hmul ▸ hce_mul, hce_Y] with ω h1 h3 h4
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.mul_apply] at h1 h3 h4 ⊢
    rw [h1, hce_self, h3, h4, (exp_channelIncrement_postChange_of_ne hM hij hmgf n).2,
      mul_one, sub_self]
  have hville := MeasureTheory.Supermartingale.measureReal_exists_ge_le_div hM_super
    (fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos c)
  have hM0 : ∫ ω, M 0 ω ∂Pj = 1 := by simp [M, S]
  rwa [hM0, one_div, ← Real.exp_neg] at hville

/-- **Lemma A.1 (`lem:lowerbound L_ij`)**: for `i ≠ j`, `0 < b`, and `0 ≤ x ≤ b`, under bounded
overshoot (`hbdd`, required by Erratum 6 in `README.md#formalization-notes` since `main.tex:1520`
fails in general),
`l_{ij}(x; b) ≤ L_{ij}(x; b)`. -/
theorem lowerBoundAux_le_headExpectedStoppingTime
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam : 0 < lam i)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1)
    (hbdd : BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X i 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω}}))
    {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    lowerBoundAux f g lam X P_inf P_cp j i x b ≤
      headExpectedStoppingTime f g lam X P_cp j i x b := by
  have := hM.prob_inf; have := hM.prob_postChange j
  let Pj := postChangeMeasure P_cp j
  let Z := channelIncrement f g lam X i
  let S := partialSumProcess Z
  let σ := twoSidedExitTime Z x b
  let ω_i := supOvershoot f g lam X P_inf i
  have hω_nonneg : 0 ≤ ω_i := supOvershoot_nonneg (hM.measurable_obs i 0)
    (prob_pos_channelIncrement_inf_of_mgf_eq hM hff hfg hDF hlam hmgf) hbdd
  have hμ_pos : 0 < lam i * InformationTheory.fisherDivergence (f i) (g i) := mul_pos hlam hDF
  have hfin_x := lintegral_headChannelStoppingTime_ne_top_postChange_of_ne
    hM hij hff hfg hDF hlam hmgf x b
  have hZ := measurable_channelIncrement f g lam (hM.measurable_obs i)
  let ℱ := prefixFiltration Z hZ
  have hZ_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t) := fun t ↦
    (measurable_prefixFiltration_succ Z hZ t).stronglyMeasurable
  rcases eq_or_lt_of_le hxb with rfl | hlt
  · have hl_le : lowerBoundAux f g lam X P_inf P_cp j i x x ≤ 0 := by
      simp only [lowerBoundAux_def, sub_self, neg_zero, Real.exp_zero, one_mul, zero_mul, add_zero]
      rw [show x - (ω_i + x) = -ω_i by ring]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω_nonneg) hμ_pos.le
    have hτ_st : IsStoppingTime ℱ (headChannelStoppingTime f g lam X i x x) :=
      ProbabilityTheory.isStoppingTime_headCusumStoppingTime hZ_sm x x
    have h1_le : (1 : ℝ) ≤ headExpectedStoppingTime f g lam X P_cp j i x x := by
      rw [headExpectedStoppingTime_def]
      calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂Pj := by simp
        _ ≤ ∫ ω, (((headChannelStoppingTime f g lam X i x x ω).untopA : ℕ) : ℝ) ∂Pj := by
          refine integral_mono_ae (integrable_const 1)
            (integral_untopA_eq_toReal_lintegral hτ_st hfin_x).1 ?_
          filter_upwards [hτ_st.ae_ne_top_of_lintegral_toENNReal_ne_top hfin_x] with ω hω
          have h1 := ProbabilityTheory.one_le_headCusumStoppingTime Z x x ω
          cases hτ : headChannelStoppingTime f g lam X i x x ω with
          | top => exact absurd hτ hω
          | coe k =>
            change (1 : WithTop ℕ) ≤ headChannelStoppingTime f g lam X i x x ω at h1
            rw [hτ] at h1; exact_mod_cast WithTop.coe_le_coe.mp h1
    linarith
  · have hind_Z := iIndepFun_channelIncrement_of_channel f g lam
      (hM.iIndepFun_channel_postChange j i)
    have hident_Z : ∀ t, IdentDistrib (Z t) (Z 0) Pj Pj :=
      identDistrib_channelIncrement_postChange hM lam j i
    have hZ0_int_j : Integrable (Z 0) Pj :=
      (identDistrib_channelIncrement_postChange_inf hM lam hij 0).symm.integrable_snd
        (integrable_channelIncrement_inf hM lam hff hfg 0)
    have hfin_0 := lintegral_headChannelStoppingTime_ne_top_postChange_of_ne
      hM hij hff hfg hDF hlam hmgf 0 b
    have hfin_σ : ∫⁻ ω, ENat.toENNReal (σ ω) ∂Pj ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_x (lintegral_mono fun ω ↦
        ENat.toENNReal_mono (twoSidedExitTime_le_headCusumStoppingTime Z x b ω))
    have hσ_st : IsStoppingTime ℱ σ := isStoppingTime_twoSidedExitTime hZ_sm x b
    have hae_fin_σ : ∀ᵐ ω ∂Pj, σ ω ≠ ⊤ := hσ_st.ae_ne_top_of_lintegral_toENNReal_ne_top hfin_σ
    have hren := ProbabilityTheory.integral_headCusumStoppingTime_eq_twoSidedExit
      hZ hind_Z hident_Z hx0 hb hfin_0
    have hwald := ProbabilityTheory.integral_stoppedValue_partialSumProcess_of_iIndepFun
      hZ hind_Z hident_Z hZ0_int_j hσ_st hfin_σ
    have hint_Sσ := ProbabilityTheory.integrable_stoppedValue_partialSumProcess_of_iIndepFun
      hZ hind_Z hident_Z hZ0_int_j hσ_st hfin_σ
    have hdrift : ∫ ω, Z 0 ω ∂Pj = -(lam i * InformationTheory.fisherDivergence (f i) (g i)) := by
      simpa [Z, Pj, neg_mul] using integral_channelIncrement_postChange_of_ne hM lam hij hff hfg 0
    have hσ_toReal := (integral_untopA_eq_toReal_lintegral hσ_st hfin_σ).2
    have hEσ_eq : ∫ ω, (((σ ω).untopA : ℕ) : ℝ) ∂Pj =
        (- ∫ ω, stoppedValue S σ ω ∂Pj) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i)) := by
      rw [← hσ_toReal, hdrift] at hwald
      rw [eq_div_iff hμ_pos.ne']
      linarith
    let U_ev : Set Ω := {ω | b - x ≤ stoppedValue S σ ω}
    let L_ev : Set Ω := {ω | stoppedValue S σ ω < b - x}
    have hSσ_meas : Measurable (stoppedValue S σ) :=
      measurable_stoppedValue_of_countable (fun n ↦
        ((stronglyAdapted_partialSumProcess hZ_sm n).mono (ℱ.le n)).measurable) hσ_st.measurable'
    have hU_meas : MeasurableSet U_ev := hSσ_meas measurableSet_Ici
    have hL_eq_compl : L_ev = U_evᶜ := by
      ext ω; simp only [L_ev, U_ev, mem_compl_iff, mem_ofPred_eq]; exact not_le.symm
    let p : ℝ := Pj.real U_ev
    have hp_compl : Pj.real L_ev = 1 - p :=
      measureReal_stoppedValue_twoSidedExitTime_lt_eq_one_sub hZ x b
    have hsplit_int : - ∫ ω, stoppedValue S σ ω ∂Pj =
        (∫ ω in U_ev, (-stoppedValue S σ ω) ∂Pj) + ∫ ω in L_ev, (-stoppedValue S σ ω) ∂Pj := by
      show - ∫ ω, stoppedValue S σ ω ∂Pj = _
      rw [← integral_neg, hL_eq_compl]
      exact (integral_add_compl (f := fun ω ↦ -stoppedValue S σ ω) hU_meas hint_Sσ.neg).symm
    have hU_bound : -((ω_i + (b - x)) * p) ≤ ∫ ω in U_ev, (-stoppedValue S σ ω) ∂Pj := by
      have hov := upperExit_overshoot_setIntegral_le hM hij hff hfg hbdd hlt hfin_σ hint_Sσ
      have hsub_int : ∫ ω in U_ev, (stoppedValue S σ ω - (b - x)) ∂Pj =
          (∫ ω in U_ev, stoppedValue S σ ω ∂Pj) - (b - x) * p := by
        rw [integral_sub hint_Sσ.integrableOn (integrable_const (b - x)).integrableOn,
          setIntegral_const, smul_eq_mul, mul_comm p]
      have hneg_eq : ∫ ω in U_ev, (-stoppedValue S σ ω) ∂Pj =
          - ∫ ω in U_ev, stoppedValue S σ ω ∂Pj := integral_neg _
      linarith
    have hL_bound : x * (1 - p) ≤ ∫ ω in L_ev, (-stoppedValue S σ ω) ∂Pj := by
      have hae_L : ∀ᵐ ω ∂(Pj.restrict L_ev), x ≤ -stoppedValue S σ ω := by
        rw [ae_restrict_iff' (hL_eq_compl ▸ hU_meas.compl)]
        filter_upwards [hae_fin_σ] with ω hω hLω
        have hmem : stoppedValue S σ ω ∈ Set.Iic (-x) ∪ Set.Ici (b - x) := by
          rw [show σ = hittingAfter S (Set.Iic (-x) ∪ Set.Ici (b - x)) 1 from
            twoSidedExitTime_eq_hittingAfter Z x b] at hω ⊢
          exact hittingAfter_mem_set_of_ne_top hω
        rcases hmem with hle_x | hge_bx
        · linarith [mem_Iic.mp hle_x]
        · exact absurd (mem_Ici.mp hge_bx) hLω.not_ge
      calc x * (1 - p) = ∫ _ in L_ev, x ∂Pj := by
            rw [setIntegral_const, smul_eq_mul, hp_compl, mul_comm]
        _ ≤ ∫ ω in L_ev, (-stoppedValue S σ ω) ∂Pj :=
            setIntegral_mono_ae_restrict (integrable_const x).integrableOn
              hint_Sσ.neg.integrableOn hae_L
    have hp_le_exp : p ≤ Real.exp (-(b - x)) := by
      have hcongr : U_ev =ᵐ[Pj] (U_ev ∩ {ω | σ ω ≠ ⊤} : Set Ω) := by
        filter_upwards [hae_fin_σ] with ω hω; simp [U_ev, hω]
      have hsub_ev : p ≤ Pj.real {ω | ∃ n : ℕ, Real.exp (b - x) ≤ Real.exp (S n ω)} := by
        dsimp only [p]
        rw [measureReal_def, measure_congr hcongr, ← measureReal_def]
        refine measureReal_mono fun ω ⟨hUω, hω_fin⟩ ↦ ?_
        cases hσ : σ ω with
        | top => exact absurd hσ hω_fin
        | coe k =>
          have hsv : stoppedValue S σ ω = S k ω := by
            change S (σ ω).untopA ω = S k ω; rw [hσ]; rfl
          exact ⟨k, Real.exp_le_exp.mpr (hsv ▸ hUω)⟩
      exact hsub_ev.trans (prob_exists_ge_exp_le_exp_neg hM hij hmgf (b - x))
    have hLij_eq : headExpectedStoppingTime f g lam X P_cp j i x b =
        (- ∫ ω, stoppedValue S σ ω ∂Pj) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
          (1 - p) * headExpectedStoppingTime f g lam X P_cp j i 0 b := by
      rw [headExpectedStoppingTime_def, headExpectedStoppingTime_def, headChannelStoppingTime_def,
        headChannelStoppingTime_def, hren, hEσ_eq]
      change _ + Pj.real L_ev * _ = _
      rw [hp_compl]
    have hdiv_ge : (x - p * (ω_i + b)) / (lam i * InformationTheory.fisherDivergence (f i) (g i)) ≤
        (- ∫ ω, stoppedValue S σ ω ∂Pj) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i)) :=
      div_le_div_of_nonneg_right (by linarith) hμ_pos.le
    have hcoef_nn : 0 ≤ (ω_i + b) / (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
        headExpectedStoppingTime f g lam X P_cp j i 0 b :=
      add_nonneg (div_nonneg (add_nonneg hω_nonneg hb.le) hμ_pos.le)
        (headExpectedStoppingTime_nonneg f g lam X P_cp j i 0 b)
    have hlower_eq : lowerBoundAux f g lam X P_inf P_cp j i x b =
        x / (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
          headExpectedStoppingTime f g lam X P_cp j i 0 b - Real.exp (-(b - x)) *
            ((ω_i + b) / (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
              headExpectedStoppingTime f g lam X P_cp j i 0 b) := by
      rw [lowerBoundAux_def]; dsimp only [ω_i]; ring
    have hmid_eq : (x - p * (ω_i + b)) / (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
          (1 - p) * headExpectedStoppingTime f g lam X P_cp j i 0 b =
        x / (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
          headExpectedStoppingTime f g lam X P_cp j i 0 b - p *
            ((ω_i + b) / (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
              headExpectedStoppingTime f g lam X P_cp j i 0 b) := by ring
    have hmul_le := mul_le_mul_of_nonneg_right hp_le_exp hcoef_nn
    linarith

/-- Explicit formula (`eq:L_ij_l_ij`) for `L_{ij}(0; b) - l_{ij}(0; b)`. -/
theorem headExpectedStoppingTime_zero_sub_lowerBoundAux_zero
    {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) (b : ℝ) :
    headExpectedStoppingTime f g lam X P_cp j i 0 b -
        lowerBoundAux f g lam X P_inf P_cp j i 0 b =
      Real.exp (-b) * ((supOvershoot f g lam X P_inf i + b) /
        (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
          headExpectedStoppingTime f g lam X P_cp j i 0 b) := by
  rw [lowerBoundAux_def, sub_zero]; ring

/-- **Lemma C.2 (`lem:bound l_ij`, derivative)**: `l_{ij}(x; b)` is differentiable in `x` with
explicit derivative `l'_{ij}(x; b) =`
`(1 - exp(-(b - x)) * (ω_i + b)) / (λ_i D_F(f_i ‖ g_i)) - exp(-(b - x)) L_{ij}(0; b)`. -/
theorem hasDerivAt_lowerBoundAux {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) (x b : ℝ) :
    HasDerivAt (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b)
      ((1 - Real.exp (-(b - x)) * (supOvershoot f g lam X P_inf i + b)) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i)) -
        Real.exp (-(b - x)) * headExpectedStoppingTime f g lam X P_cp j i 0 b) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ -(b - t)) 1 x := by
    rw [show (fun t : ℝ ↦ -(b - t)) = (fun t : ℝ ↦ t - b) from funext fun t ↦ neg_sub b t]
    exact (hasDerivAt_id x).sub_const b
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(b - t))) (Real.exp (-(b - x))) x := by
    simpa using harg.exp
  have hterm1 : HasDerivAt
      (fun t : ℝ ↦ (t - Real.exp (-(b - t)) * (supOvershoot f g lam X P_inf i + b)) /
        (lam i * InformationTheory.fisherDivergence (f i) (g i)))
      ((1 - Real.exp (-(b - x)) * (supOvershoot f g lam X P_inf i + b)) /
        (lam i * InformationTheory.fisherDivergence (f i) (g i))) x :=
    ((hasDerivAt_id x).sub (hexp.mul_const _)).div_const _
  have hterm2 : HasDerivAt
      (fun t : ℝ ↦ (1 - Real.exp (-(b - t))) * headExpectedStoppingTime f g lam X P_cp j i 0 b)
      ((-Real.exp (-(b - x))) * headExpectedStoppingTime f g lam X P_cp j i 0 b) x := by
    simpa only [Pi.sub_apply, zero_sub] using ((hasDerivAt_const x (1 : ℝ)).sub hexp).mul_const _
  convert hterm1.add hterm2 using 1
  · ext t; exact lowerBoundAux_def f g lam X P_inf P_cp j i t b
  · ring

/-- Explicit formula for `deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x`. -/
theorem deriv_lowerBoundAux_eq {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) (x b : ℝ) :
    deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x =
      (1 - Real.exp (-(b - x)) * (supOvershoot f g lam X P_inf i + b)) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i)) -
        Real.exp (-(b - x)) * headExpectedStoppingTime f g lam X P_cp j i 0 b :=
  (hasDerivAt_lowerBoundAux f g lam X P_inf P_cp j i x b).deriv

/-- **Lemma C.2 (`lem:bound l_ij`, upper bound)**: under `0 < D_F(f_i ‖ g_i)` and `0 < λ_i`,
`-l'_{ij}(x; b) ≤ exp(-(b - x)) * ((ω_i + b) / (λ_i D_F(f_i ‖ g_i)) + L_{ij}(0; b))`. -/
theorem neg_deriv_lowerBoundAux_le {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω}
    {P_cp : ℕ → ι → Measure Ω} {j i : ι}
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam : 0 < lam i) (x b : ℝ) :
    -(deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x) ≤
      Real.exp (-(b - x)) *
        ((supOvershoot f g lam X P_inf i + b) /
            (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
          headExpectedStoppingTime f g lam X P_cp j i 0 b) := by
  rw [deriv_lowerBoundAux_eq]
  have hμ_pos : 0 < lam i * InformationTheory.fisherDivergence (f i) (g i) := mul_pos hlam hDF
  have hinv_nn : 0 ≤ 1 / (lam i * InformationTheory.fisherDivergence (f i) (g i)) := by positivity
  have heq :
      -((1 - Real.exp (-(b - x)) * (supOvershoot f g lam X P_inf i + b)) /
            (lam i * InformationTheory.fisherDivergence (f i) (g i)) -
          Real.exp (-(b - x)) * headExpectedStoppingTime f g lam X P_cp j i 0 b) =
        Real.exp (-(b - x)) * ((supOvershoot f g lam X P_inf i + b) /
            (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
          headExpectedStoppingTime f g lam X P_cp j i 0 b) -
          1 / (lam i * InformationTheory.fisherDivergence (f i) (g i)) := by ring
  linarith

/-- Continuity of `x ↦ deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x`. -/
theorem continuous_deriv_lowerBoundAux {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) (b : ℝ) :
    Continuous (fun x ↦ deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x) := by
  rw [show (fun x ↦ deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x) =
      fun x ↦ (1 - Real.exp (-(b - x)) * (supOvershoot f g lam X P_inf i + b)) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i)) -
        Real.exp (-(b - x)) * headExpectedStoppingTime f g lam X P_cp j i 0 b from
    funext fun x ↦ deriv_lowerBoundAux_eq f g lam X P_inf P_cp j i x b]
  have hexp : Continuous (fun x : ℝ ↦ Real.exp (-(b - x))) :=
    Real.continuous_exp.comp (continuous_const.sub continuous_id).neg
  exact ((continuous_const.sub (hexp.mul continuous_const)).div_const _).sub
    (hexp.mul continuous_const)

/-- Fundamental-theorem-of-calculus identity for `l_{ij}(0; b) - l_{ij}(z; b)`. -/
theorem lowerBoundAux_zero_sub_eq_intervalIntegral {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) (z b : ℝ) :
    lowerBoundAux f g lam X P_inf P_cp j i 0 b -
        lowerBoundAux f g lam X P_inf P_cp j i z b =
      ∫ x in (0 : ℝ)..z, -(deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b)
        (deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x) x := fun x _ ↦
    (hasDerivAt_lowerBoundAux f g lam X P_inf P_cp j i x b).deriv ▸
      hasDerivAt_lowerBoundAux f g lam X P_inf P_cp j i x b
  have hint : IntervalIntegrable
      (fun x ↦ deriv (fun t ↦ lowerBoundAux f g lam X P_inf P_cp j i t b) x) volume 0 z :=
    (continuous_deriv_lowerBoundAux f g lam X P_inf P_cp j i b).intervalIntegrable 0 z
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg, hftc]; ring

end OvershootAndBounds

end Papers.arxiv_2511_03967
