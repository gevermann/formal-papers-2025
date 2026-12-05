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
public import Papers.arxiv_2511_03967.ConditionalSurvival
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ProblemFormulation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2511_03967.DelayAnalysis
import Papers.arxiv_2511_03967.FalseAlarm

/-!
# Shifted-Trajectory Markov Properties and Strict Positivity (Lemma C.3)

This module formalizes the time-shift decomposition of `channelStoppingTime`, post-change
integrability under arbitrary change point `ν : ℕ`, conditional expectation of shifted channel
stopping times past `k ≥ ν`, and Lemma C.3 (`lem:strict_positive_conditional_P`) from Appendix C
of Chen, Moushegian, Tarokh, and Banerjee (`arXiv:2511.03967v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2511_03967.channelScusum_lt_of_lt_channelStoppingTime`,
  `Papers.arxiv_2511_03967.channelStoppingTime_eq_add_shift`,
  `Papers.arxiv_2511_03967.channelStoppingTime_le_add_shift`: shifted-path stopping-time bounds.
- `Papers.arxiv_2511_03967.lintegral_channelStoppingTime_cp_ne_top_of_ne`,
  `Papers.arxiv_2511_03967.lintegral_channelStoppingTime_cp_self_ne_top`,
  `Papers.arxiv_2511_03967.shift_channelStoppingTime_props`: finiteness and independence of
  shifted channel stopping times under `P_cp ν j`.
- `Papers.arxiv_2511_03967.prob_channelStoppingTime_gt_pos_postChange_large`,
  `Papers.arxiv_2511_03967.cond_prob_channelStoppingTime_gt_pos_of_large`: Lemma C.3.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

section ShiftHelpers

private lemma integrable_of_integral_exp_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hmgf : ∫ ω, Real.exp (Z ω) ∂P = 1) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P := by
  by_contra hni; rw [integral_undef hni] at hmgf; norm_num at hmgf

private lemma cond_measureReal_eq_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private lemma measurable_untopA_real {α : Type*} [MeasurableSpace α] {τ : α → WithTop ℕ}
    (hτ : Measurable τ) : Measurable (fun a ↦ (((τ a).untopA : ℕ) : ℝ)) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτ

private lemma measurable_toENNReal {α : Type*} [MeasurableSpace α] {τ : α → WithTop ℕ}
    (hτ : Measurable τ) : Measurable (fun a ↦ ENat.toENNReal (τ a)) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ

private lemma untopA_le_of_le {a b : WithTop ℕ} (h : a ≤ b) (hb : b ≠ ⊤) :
    a.untopA ≤ b.untopA := by
  cases b with
  | top => exact absurd rfl hb
  | coe n =>
    cases a with
    | top => exact absurd (top_le_iff.mp h) WithTop.coe_ne_top
    | coe m => exact WithTop.coe_le_coe.mp h

private lemma channelScusum_eq_comp_canonical {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) :
    ∀ (n : ℕ) (ω : Ω),
      channelScusum f g lam X i n ω =
        channelScusum f g lam canonicalObs i n (fun t c ↦ X c t ω)
  | 0, _ => by simp only [channelScusum_zero]
  | n + 1, ω => by
      rw [channelScusum_succ, channelScusum_succ, channelScusum_eq_comp_canonical f g lam X i n ω]
      simp only [channelIncrement_apply, scusumIncrement_apply, canonicalObs_apply]

private lemma channelStoppingTime_eq_comp_canonical {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (b : ℝ) :
    channelStoppingTime f g lam X i b =
      (channelStoppingTime f g lam canonicalObs i b) ∘ (fun ω t c ↦ X c t ω) := by
  ext ω; simp only [Function.comp_apply, channelStoppingTime_def]
  congr 2; ext n; exact and_congr_right fun _ ↦ by rw [channelScusum_eq_comp_canonical]

private lemma measurable_canonicalObs {ι : Type*} {m : ℕ} (k : ι) (t : ℕ) :
    Measurable (canonicalObs (m := m) k t) := by
  rw [canonicalObs_def]; exact (measurable_pi_apply k).comp (measurable_pi_apply t)

private lemma indep_obsFiltration_shiftedTrajectory_at {ι : Type*} [Fintype ι] {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) (ν k : ℕ) (j : ι) :
    Indep (obsFiltration X hM.measurable_obs k)
      (MeasurableSpace.comap (fun ω (t : ℕ) (c : ι) ↦ X c (k + t) ω) inferInstance)
      (P_cp ν j) := by
  let S : Set (ι × ℕ) := {p | p.2 < k}
  let U : Set (ι × ℕ) := {p | k ≤ p.2}
  have hdisj : Disjoint S U :=
    Set.disjoint_left.mpr fun p (hpS : p.2 < k) (hpU : k ≤ p.2) ↦ not_le_of_gt hpS hpU
  have hind := indep_iSup_of_disjoint
    (fun p : ι × ℕ ↦ (hM.measurable_obs p.1 p.2).comap_le) (hM.indep_cp ν j) hdisj
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
  · let mU : MeasurableSpace Ω := ⨆ i ∈ U, MeasurableSpace.comap (X i.1 i.2) inferInstance
    refine @Measurable.comap_le _ _ mU _ _ ((@measurable_pi_iff _ _ _ mU _ _).mpr fun t ↦
      (@measurable_pi_iff _ _ _ mU _ _).mpr fun c ↦ (comap_measurable (X c (k + t))).mono
        (le_biSup (fun p : ι × ℕ ↦ MeasurableSpace.comap (X p.1 p.2) inferInstance)
          (show ((c, k + t) : ι × ℕ) ∈ U from Nat.le_add_right k t)) le_rfl)
  · rw [obsFiltration_def, ProbabilityTheory.prefixFiltration_def]
    refine iSup₂_le fun r hr ↦ ?_
    let mS : MeasurableSpace Ω := ⨆ i ∈ S, MeasurableSpace.comap (X i.1 i.2) inferInstance
    refine @Measurable.comap_le _ _ mS _ _ ((@measurable_pi_iff _ _ _ mS _ _).mpr fun c ↦ ?_)
    simpa only [obsSlice_apply] using (comap_measurable (X c r)).mono
      (le_biSup (fun p : ι × ℕ ↦ MeasurableSpace.comap (X p.1 p.2) inferInstance)
        (show ((c, r) : ι × ℕ) ∈ S from hr)) le_rfl

private lemma identDistrib_shiftedTrajectory_postChange_of_le {ι : Type*} [Fintype ι] {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {ν k : ℕ} (hνk : ν ≤ k) (j : ι) :
    IdentDistrib (fun ω (t : ℕ) (c : ι) ↦ X c (k + t) ω) (fun ω (t : ℕ) (c : ι) ↦ X c t ω)
      (P_cp ν j) (postChangeMeasure P_cp j) := by
  have := hM.prob_cp ν j; have := hM.prob_postChange j
  let E := EuclideanSpace ℝ (Fin m)
  have hinj_shift : Function.Injective (fun q : ℕ × ι ↦ (q.2, k + q.1)) := by
    rintro ⟨t₁, c₁⟩ ⟨t₂, c₂⟩ heq; simp only [Prod.mk.injEq, add_right_inj] at heq
    exact Prod.ext heq.2 heq.1
  have hind_shift := (hM.indep_cp ν j).precomp hinj_shift
  have hind_zero := (hM.indep_postChange j).precomp (Equiv.prodComm ℕ ι).injective
  have hm_shift : Measurable (fun ω (q : ℕ × ι) ↦ X q.2 (k + q.1) ω) :=
    measurable_pi_iff.mpr fun q ↦ hM.measurable_obs q.2 (k + q.1)
  have hm_zero : Measurable (fun ω (q : ℕ × ι) ↦ X q.2 q.1 ω) :=
    measurable_pi_iff.mpr fun q ↦ hM.measurable_obs q.2 q.1
  refine ⟨(measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun c ↦
      hM.measurable_obs c (k + t)).aemeasurable,
    (measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun c ↦
      hM.measurable_obs c t).aemeasurable, ?_⟩
  rw [show (fun ω (t : ℕ) (c : ι) ↦ X c (k + t) ω) =
        (MeasurableEquiv.curry ℕ ι E) ∘ (fun ω (q : ℕ × ι) ↦ X q.2 (k + q.1) ω) from rfl,
    show (fun ω (t : ℕ) (c : ι) ↦ X c t ω) =
        (MeasurableEquiv.curry ℕ ι E) ∘ (fun ω (q : ℕ × ι) ↦ X q.2 q.1 ω) from rfl,
    ← Measure.map_map (MeasurableEquiv.curry ℕ ι E).measurable hm_shift,
    ← Measure.map_map (MeasurableEquiv.curry ℕ ι E).measurable hm_zero]
  congr 1
  rw [hind_shift.map_fun_eq_infinitePi_map (fun q : ℕ × ι ↦ hM.measurable_obs q.2 (k + q.1)),
    hind_zero.map_fun_eq_infinitePi_map (fun q : ℕ × ι ↦ hM.measurable_obs q.2 q.1)]
  refine congrArg Measure.infinitePi (funext fun q ↦ ?_)
  by_cases hqj : q.2 = j
  · subst hqj; exact (hM.map_cp_of_ge ν q.2 (k + q.1) (hνk.trans (Nat.le_add_right k q.1))).trans
      (hM.map_postChange_self q.2 q.1).symm
  · exact (hM.map_cp_of_ne ν j q.2 (k + q.1) hqj).trans (hM.map_postChange_of_ne hqj q.1).symm

private lemma identDistrib_channelStoppingTime_shift {ι : Type*} [Fintype ι] {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {ν k : ℕ} (hνk : ν ≤ k) (j c : ι) (b : ℝ) :
    IdentDistrib (channelStoppingTime f g lam (fun r t ω' ↦ X r (k + t) ω') c b)
      (channelStoppingTime f g lam X c b) (P_cp ν j) (postChangeMeasure P_cp j) := by
  have hcan := (isStoppingTime_channelStoppingTime f g lam canonicalObs
    (measurable_canonicalObs (ι := ι) (m := m)) c b).measurable'
  rw [channelStoppingTime_eq_comp_canonical f g lam (fun r t ω' ↦ X r (k + t) ω') c b,
    channelStoppingTime_eq_comp_canonical f g lam X c b]
  exact (identDistrib_shiftedTrajectory_postChange_of_le hM hνk j).comp hcan

end ShiftHelpers

section ShiftStoppingTimeAPI

/-- Before `channelStoppingTime`, `channelScusum` stays strictly below `b`. -/
theorem channelScusum_lt_of_lt_channelStoppingTime {ι Ω : Type*} {m : ℕ}
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {i : ι} {b : ℝ} (hb : 0 < b) {k : ℕ} {ω : Ω}
    (hk : (k : WithTop ℕ) < channelStoppingTime f g lam X i b ω) :
    channelScusum f g lam X i k ω < b := by
  rw [channelStoppingTime_eq_cusumStoppingTime_of_pos f g lam X i hb] at hk
  rw [channelScusum_def]; exact ProbabilityTheory.cusumProcess_lt_of_lt_cusumStoppingTime hk

/-- On `{k < T_i(b)}`, `T_i(b)` decomposes as `k` plus the head-started shifted stopping time from
`Z_i(k)`. -/
theorem channelStoppingTime_eq_add_shift {ι Ω : Type*} {m : ℕ}
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {i : ι} {b : ℝ} (hb : 0 < b) {k : ℕ} {ω : Ω}
    (hk : (k : WithTop ℕ) < channelStoppingTime f g lam X i b ω) :
    channelStoppingTime f g lam X i b ω = (k : WithTop ℕ) +
      headChannelStoppingTime f g lam (fun c t ω' ↦ X c (k + t) ω') i
        (channelScusum f g lam X i k ω) b ω := by
  rw [← headChannelStoppingTime_zero_headStart_of_pos f g lam X i hb,
    headChannelStoppingTime_def, headChannelStoppingTime_def]
  have hlt : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      headCusumProcess (channelIncrement f g lam X i) 0 j ω < b := by
    intro j _ hjk
    rw [headCusumProcess_zero_headStart, ← channelScusum_def]
    exact channelScusum_lt_of_lt_channelStoppingTime hb
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hjk) hk)
  have hsh := ProbabilityTheory.headCusumStoppingTime_eq_add_shift hlt
  have hinc : (fun t ω' ↦ channelIncrement f g lam X i (k + t) ω') =
      channelIncrement f g lam (fun c t ω' ↦ X c (k + t) ω') i := by
    ext t ω'; simp [channelIncrement_apply]
  rwa [headCusumProcess_zero_headStart, ← channelScusum_def, hinc] at hsh

/-- Pathwise restart bound: `T_i(b) ≤ k + T_i^{(k)}(b)` for every `k : ℕ` when `0 < b`. -/
theorem channelStoppingTime_le_add_shift {ι Ω : Type*} {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) {b : ℝ} (hb : 0 < b) (k : ℕ) (ω : Ω) :
    channelStoppingTime f g lam X i b ω ≤ (k : WithTop ℕ) +
      channelStoppingTime f g lam (fun c t ω' ↦ X c (k + t) ω') i b ω := by
  rcases le_or_gt (channelStoppingTime f g lam X i b ω) (k : WithTop ℕ) with hle | hgt
  · exact hle.trans le_self_add
  · rw [channelStoppingTime_eq_add_shift hb hgt,
      ← headChannelStoppingTime_zero_headStart_of_pos f g lam _ i hb]
    exact add_le_add_right (headChannelStoppingTime_antitone_headStart f g lam _ i
      (channelScusum_nonneg f g lam X i k ω) b ω) _

private lemma lintegral_channelStoppingTime_ne_top_cp_of_postChange {ι : Type*} [Fintype ι]
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {j c : ι} {b : ℝ} (hb : 0 < b) (ν : ℕ)
    (hfin_post : ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X c b ω)
      ∂(postChangeMeasure P_cp j) ≠ ⊤) :
    ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X c b ω) ∂(P_cp ν j) ≠ ⊤ := by
  have := hM.prob_cp ν j
  let T_sh := channelStoppingTime f g lam (fun r t ω' ↦ X r (ν + t) ω') c b
  have hid_sh : IdentDistrib T_sh (channelStoppingTime f g lam X c b)
      (P_cp ν j) (postChangeMeasure P_cp j) :=
    identDistrib_channelStoppingTime_shift hM le_rfl j c b
  have hid := hid_sh.comp (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t))
  have hfin_sh : ∫⁻ ω, ENat.toENNReal (T_sh ω) ∂(P_cp ν j) ≠ ⊤ := by
    change ∫⁻ ω, ((fun t : WithTop ℕ ↦ ENat.toENNReal t) ∘ T_sh) ω ∂(P_cp ν j) ≠ ⊤
    rwa [hid.lintegral_eq]
  have hle : ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X c b ω) ∂(P_cp ν j) ≤
      (ν : ℝ≥0∞) + ∫⁻ ω, ENat.toENNReal (T_sh ω) ∂(P_cp ν j) := by
    calc ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X c b ω) ∂(P_cp ν j)
        ≤ ∫⁻ ω, ((ν : ℝ≥0∞) + ENat.toENNReal (T_sh ω)) ∂(P_cp ν j) :=
          lintegral_mono fun ω ↦
            (ENat.toENNReal_mono (channelStoppingTime_le_add_shift f g lam X c hb ν ω)).trans_eq
              ((ENat.toENNReal_add (ν : WithTop ℕ) (T_sh ω)).trans
                (congrArg (· + _) (ENat.toENNReal_coe ν)))
      _ = (ν : ℝ≥0∞) + ∫⁻ ω, ENat.toENNReal (T_sh ω) ∂(P_cp ν j) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top ν, hfin_sh⟩) hle

/-- For `i ≠ j` and `0 < b`, `T_i(b)` has finite `ℝ≥0∞` expectation under `P_cp ν j`. -/
theorem lintegral_channelStoppingTime_cp_ne_top_of_ne {ι : Type*} [Fintype ι] {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam : 0 < lam i)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1)
    {b : ℝ} (hb : 0 < b) (ν : ℕ) :
    ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω) ∂(P_cp ν j) ≠ ⊤ := by
  refine lintegral_channelStoppingTime_ne_top_cp_of_postChange hM hb ν ?_
  rw [← headChannelStoppingTime_zero_headStart_of_pos f g lam X i hb]
  exact lintegral_headChannelStoppingTime_ne_top_postChange_of_ne hM hij hff hfg hDF hlam hmgf 0 b

/-- For `0 < b`, affected-channel `T_j(b)` has finite `ℝ≥0∞` expectation under `P_cp ν j`. -/
theorem lintegral_channelStoppingTime_cp_self_ne_top {ι : Type*} [Fintype ι] {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {j : ι}
    (hgf : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hlam : 0 < lam j) (hDF : 0 < InformationTheory.fisherDivergence (g j) (f j))
    {b : ℝ} (hb : 0 < b) (ν : ℕ) :
    ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X j b ω) ∂(P_cp ν j) ≠ ⊤ :=
  lintegral_channelStoppingTime_ne_top_cp_of_postChange hM hb ν
    (lintegral_channelStoppingTime_postChange_self_ne_top hM hgf hgg hlam hDF b)

/-- Integrability, almost-sure finiteness, and `obsFiltration`-set-integral factorization for
the shifted channel stopping time past `k ≥ ν` under `P_cp ν j`. -/
theorem shift_channelStoppingTime_props {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {ν k : ℕ} (hνk : ν ≤ k) (j c : ι) (b : ℝ)
    (hfin_post : ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X c b ω)
      ∂(postChangeMeasure P_cp j) ≠ ⊤)
    (hint_post : Integrable (fun ω ↦ (((channelStoppingTime f g lam X c b ω).untopA : ℕ) : ℝ))
      (postChangeMeasure P_cp j)) :
    let T_sh := channelStoppingTime f g lam (fun r t ω' ↦ X r (k + t) ω') c b
    let ψ_sh : Ω → ℝ := fun ω ↦ (((T_sh ω).untopA : ℕ) : ℝ)
    Integrable ψ_sh (P_cp ν j) ∧ (∀ᵐ ω ∂(P_cp ν j), T_sh ω ≠ ⊤) ∧
      ∀ {A : Set Ω}, MeasurableSet[obsFiltration X hM.measurable_obs k] A →
        ∫ ω in A, ψ_sh ω ∂(P_cp ν j) = (P_cp ν j).real A *
          ∫ ω, (((channelStoppingTime f g lam X c b ω).untopA : ℕ) : ℝ)
            ∂(postChangeMeasure P_cp j) := by
  intro T_sh ψ_sh
  have hid_sh : IdentDistrib T_sh (channelStoppingTime f g lam X c b)
      (P_cp ν j) (postChangeMeasure P_cp j) :=
    identDistrib_channelStoppingTime_shift hM hνk j c b
  have hid_ψ : IdentDistrib ψ_sh
      (fun ω ↦ (((channelStoppingTime f g lam X c b ω).untopA : ℕ) : ℝ))
      (P_cp ν j) (postChangeMeasure P_cp j) :=
    hid_sh.comp (measurable_of_countable fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))
  have hint_ψ : Integrable ψ_sh (P_cp ν j) := hid_ψ.symm.integrable_snd hint_post
  have hTsh_meas : Measurable T_sh :=
    (isStoppingTime_channelStoppingTime f g lam (fun r t ω' ↦ X r (k + t) ω')
      (fun r t ↦ hM.measurable_obs r (k + t)) c b).measurable'
  have hae_fin_sh : ∀ᵐ ω ∂(P_cp ν j), T_sh ω ≠ ⊤ := by
    have hfin_sh : ∫⁻ ω, ENat.toENNReal (T_sh ω) ∂(P_cp ν j) ≠ ⊤ := by
      have hid_e := hid_sh.comp (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t))
      change ∫⁻ ω, ((fun t : WithTop ℕ ↦ ENat.toENNReal t) ∘ T_sh) ω ∂(P_cp ν j) ≠ ⊤
      rwa [hid_e.lintegral_eq]
    filter_upwards [ae_lt_top (measurable_toENNReal hTsh_meas) hfin_sh] with ω hω htop
    exact hω.ne ((congrArg ENat.toENNReal htop).trans ENat.toENNReal_top)
  refine ⟨hint_ψ, hae_fin_sh, fun {A} hA_fil ↦ ?_⟩
  have hA_meas : MeasurableSet A := (obsFiltration X hM.measurable_obs).le k _ hA_fil
  have hψ_comap : StronglyMeasurable[MeasurableSpace.comap
      (fun ω t r ↦ X r (k + t) ω) inferInstance] ψ_sh := by
    let gcan : (ℕ → ι → EuclideanSpace ℝ (Fin m)) → ℝ := fun u ↦
      (((channelStoppingTime f g lam canonicalObs c b u).untopA : ℕ) : ℝ)
    have hgcan_meas : Measurable gcan := measurable_untopA_real
      (isStoppingTime_channelStoppingTime f g lam canonicalObs
        (measurable_canonicalObs (ι := ι) (m := m)) c b).measurable'
    have heq : ψ_sh = gcan ∘ (fun ω t r ↦ X r (k + t) ω) := by
      ext ω; simp only [ψ_sh, T_sh, Function.comp_apply, gcan]
      rw [channelStoppingTime_eq_comp_canonical f g lam (fun r t ω' ↦ X r (k + t) ω') c b]; rfl
    rw [heq]; exact hgcan_meas.stronglyMeasurable.comp_measurable (comap_measurable _)
  have hind_A : IndepFun (A.indicator (fun _ ↦ (1 : ℝ))) ψ_sh (P_cp ν j) :=
    indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (indep_obsFiltration_shiftedTrajectory_at hM ν k j)
        hψ_comap.measurable.comap_le)
      (measurable_const.indicator hA_fil).comap_le
  rw [← integral_indicator hA_meas]
  have hmul_eq : A.indicator ψ_sh = (A.indicator fun _ ↦ (1 : ℝ)) * ψ_sh := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  rw [hmul_eq, hind_A.integral_mul_eq_mul_integral
      ((measurable_const.indicator hA_meas).aestronglyMeasurable) hint_ψ.aestronglyMeasurable,
    integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one, hid_ψ.integral_eq]

end ShiftStoppingTimeAPI

/-! ### Lemma C.3: Strict positivity of `P_{ν, j}(T_i(b) > T_j(b) ∣ T(b) > ν)` -/

section LemmaC3

/-- **Lemma C.3 (`lem:strict_positive_conditional_P`, post-change step)**: for `i ≠ j` and
sufficiently large `b`, `P_j(T_j(b) < T_i(b / 2)) > 0`. -/
theorem prob_channelStoppingTime_gt_pos_postChange_large
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff_i : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg_i : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF_i : 0 < InformationTheory.fisherDivergence (f i) (g i)) (hlam_i : 0 < lam i)
    (hmgf_i : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1)
    (hgf_j : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg_j : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hDF_j : 0 < InformationTheory.fisherDivergence (g j) (f j)) (hlam_j : 0 < lam j) :
    ∀ᶠ b : ℝ in atTop,
      0 < (postChangeMeasure P_cp j).real
        {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i (b / 2) ω} := by
  have := hM.prob_postChange j
  let Pj := postChangeMeasure P_cp j
  obtain ⟨c₁', c₀, _, hc_bound⟩ :=
    exists_linear_bound_integral_untopA_channelStoppingTime_postChange_self
      hM hgf_j hgg_j hlam_j hDF_j
  let c₁ : ℝ := 2 * c₁'
  have hlim_u : Tendsto (fun u : ℝ ↦ 1 - c₁ * (u ^ 1 * Real.exp (-u)) - c₀ * Real.exp (-u))
      atTop (𝓝 1) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul c₁
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c₀
    simpa only [mul_zero, sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2
  have hev_u : ∀ᶠ u : ℝ in atTop, c₁ * u + c₀ < Real.exp u := by
    filter_upwards [(hlim_u.eventually (Ioi_mem_nhds zero_lt_one))] with u hu
    have hmul : 0 < Real.exp u * (1 - c₁ * (u ^ 1 * Real.exp (-u)) - c₀ * Real.exp (-u)) :=
      mul_pos (Real.exp_pos u) hu
    have hexp_inv : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsimp : Real.exp u * (1 - c₁ * (u ^ 1 * Real.exp (-u)) - c₀ * Real.exp (-u)) =
        Real.exp u - (c₁ * u + c₀) := by
      rw [pow_one]; calc
        Real.exp u * (1 - c₁ * (u * Real.exp (-u)) - c₀ * Real.exp (-u))
            = Real.exp u - c₁ * u * (Real.exp u * Real.exp (-u)) -
              c₀ * (Real.exp u * Real.exp (-u)) := by ring
        _ = Real.exp u - (c₁ * u + c₀) := by rw [hexp_inv]; ring
    linarith
  have hev_b : ∀ᶠ b : ℝ in atTop, c₁' * b + c₀ < Real.exp (b / 2) := by
    filter_upwards [(tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2)).eventually hev_u]
      with b hb
    have hrew : c₁' * b + c₀ = c₁ * (b / 2) + c₀ := by dsimp only [c₁]; ring
    rwa [hrew]
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_b] with b hb hgap
  by_contra hnot
  have hzero : Pj.real
      {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i (b / 2) ω} = 0 :=
    le_antisymm (not_lt.mp hnot) measureReal_nonneg
  have hmeas0 : Pj
      {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i (b / 2) ω} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top Pj _)).mp hzero
  have hae_le : ∀ᵐ ω ∂Pj,
      channelStoppingTime f g lam X i (b / 2) ω ≤ channelStoppingTime f g lam X j b ω :=
    (ae_iff.mpr (by simpa only [not_not] using hmeas0)).mono fun _ hω ↦ not_lt.mp hω
  have hae_fin_j := ae_channelStoppingTime_postChange_self_ne_top hM hgf_j hgg_j hlam_j hDF_j b
  have hfin_i : ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i (b / 2) ω) ∂Pj ≠ ⊤ := by
    rw [← headChannelStoppingTime_zero_headStart_of_pos f g lam X i (half_pos hb)]
    exact lintegral_headChannelStoppingTime_ne_top_postChange_of_ne
      hM hij hff_i hfg_i hDF_i hlam_i hmgf_i 0 (b / 2)
  have hint_i := (integrable_untopA_of_lintegral_ne_top
    (isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs i (b / 2)) hfin_i).1
  have hint_j := integrable_untopA_channelStoppingTime_postChange_self hM hgf_j hgg_j hlam_j hDF_j b
  have hE_mono : ∫ ω, (((channelStoppingTime f g lam X i (b / 2) ω).untopA : ℕ) : ℝ) ∂Pj ≤
      ∫ ω, (((channelStoppingTime f g lam X j b ω).untopA : ℕ) : ℝ) ∂Pj := by
    refine integral_mono_ae hint_i hint_j ?_
    filter_upwards [hae_le, hae_fin_j] with ω hle hfj
    exact Nat.cast_le.mpr (untopA_le_of_le hle hfj)
  have hE_low := exp_le_integral_untopA_channelStoppingTime_postChange_of_ne hM hij (half_pos hb).le
    (integrable_of_integral_exp_eq_one hmgf_i) hmgf_i.le hfin_i
  have hE_upp : ∫ ω, (((channelStoppingTime f g lam X j b ω).untopA : ℕ) : ℝ) ∂Pj ≤
      c₁' * b + c₀ :=
    hc_bound hb.le
  linarith

/-- **Lemma C.3 (`lem:strict_positive_conditional_P`)**: for `i ≠ j` and sufficiently large `b`,
`P_{ν, j}(T_j(b) < T_i(b) ∣ T(b) > ν) > 0`. -/
theorem cond_prob_channelStoppingTime_gt_pos_of_large
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hDF_fg : ∀ k, 0 < InformationTheory.fisherDivergence (f k) (g k))
    (hlam : ∀ k, 0 < lam k)
    (hmgf : ∀ k, ∫ ω, Real.exp (channelIncrement f g lam X k 0 ω) ∂P_inf = 1)
    (hgf_j : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg_j : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hDF_gf_j : 0 < InformationTheory.fisherDivergence (g j) (f j)) (ν : ℕ) :
    ∀ᶠ b : ℝ in atTop,
      0 < ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]).real
        {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i b ω} := by
  have := hM.prob_inf; have := hM.prob_cp ν j; have := hM.prob_postChange j
  have hpj := prob_channelStoppingTime_gt_pos_postChange_large hM hij (hff i) (hfg i)
    (hDF_fg i) (hlam i) (hmgf i) hgf_j hgg_j hDF_gf_j (hlam j)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpj] with b hb hPj_pos
  let S_all : Set Ω := {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}
  have hS_fil : MeasurableSet[obsFiltration X hM.measurable_obs ν] S_all :=
    (isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b).measurableSet_gt ν
  have hS_meas : MeasurableSet S_all := (obsFiltration X hM.measurable_obs).le ν _ hS_fil
  have hS_pos_inf : 0 < P_inf S_all :=
    prob_minScusumStoppingTime_gt_pos_inf hM hff hfg hDF_fg hlam hb ν
  have hS_eq : P_cp ν j S_all = P_inf S_all := hM.measure_eq_on_obsFiltration ν j hS_fil
  have hS_pos_cp_real : 0 < (P_cp ν j).real S_all := by
    rw [measureReal_def, hS_eq, ENNReal.toReal_pos_iff]; exact ⟨hS_pos_inf, measure_lt_top _ _⟩
  let A : Set Ω := S_all ∩ {ω | channelScusum f g lam X i ν ω ≤ b / 2}
  have hZ_fil : Measurable[obsFiltration X hM.measurable_obs ν] (channelScusum f g lam X i ν) :=
    (stronglyAdapted_channelScusum f g lam X hM.measurable_obs i ν).measurable
  have hA_fil : MeasurableSet[obsFiltration X hM.measurable_obs ν] A :=
    hS_fil.inter (hZ_fil measurableSet_Iic)
  have hA_eq : P_cp ν j A = P_inf A := hM.measure_eq_on_obsFiltration ν j hA_fil
  have hPS := cond_measureReal_channelScusum_ge_le_exp_neg hM
    (fun k ↦ integrable_of_integral_exp_eq_one (hmgf k)) (fun k ↦ (hmgf k).le) i hb ν (b / 2)
  have hA_pos_inf : 0 < P_inf.real A := by
    have hS_real_pos : 0 < P_inf.real S_all := by rwa [measureReal_def, ← hS_eq, ← measureReal_def]
    have hdiv : P_inf.real (S_all ∩ {ω | b / 2 ≤ channelScusum f g lam X i ν ω}) ≤
        Real.exp (-(b / 2)) * P_inf.real S_all := by
      rw [cond_measureReal_eq_div P_inf hS_meas] at hPS; exact (div_le_iff₀ hS_real_pos).mp hPS
    have hinter_eq : S_all ∩ {ω | b / 2 ≤ channelScusum f g lam X i ν ω} ∪
        (S_all ∩ {ω | channelScusum f g lam X i ν ω < b / 2}) = S_all := by
      ext ω; simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun h ↦ (le_or_gt (b / 2) (channelScusum f g lam X i ν ω)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
    have hdisj : Disjoint (S_all ∩ {ω | b / 2 ≤ channelScusum f g lam X i ν ω})
        (S_all ∩ {ω | channelScusum f g lam X i ν ω < b / 2}) :=
      Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦
        (show channelScusum f g lam X i ν _ < b / 2 from h2).not_ge h1
    have hadd := measureReal_union (μ := P_inf) hdisj (hS_meas.inter (hZ_fil.mono
      ((obsFiltration X hM.measurable_obs).le ν) le_rfl measurableSet_Iio))
      (measure_ne_top P_inf _) (measure_ne_top P_inf _)
    rw [hinter_eq] at hadd
    have hsub_pos : 0 < P_inf.real S_all * (1 - Real.exp (-(b / 2))) :=
      mul_pos hS_real_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    exact lt_of_lt_of_le (by linarith : 0 < P_inf.real
        (S_all ∩ {ω | channelScusum f g lam X i ν ω < b / 2}))
      (measureReal_mono fun ω ⟨h1, h2⟩ ↦
        ⟨h1, Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h2))⟩)
  have hA_pos_cp : 0 < (P_cp ν j).real A := by
    rw [measureReal_def, hA_eq, ← measureReal_def]; exact hA_pos_inf
  let X_sh := fun c t ω ↦ X c (ν + t) ω
  let E_sh : Set Ω := {ω | channelStoppingTime f g lam X_sh j b ω <
    channelStoppingTime f g lam X_sh i (b / 2) ω}
  have hcan_lt_meas : MeasurableSet {u : ℕ → ι → EuclideanSpace ℝ (Fin m) |
      channelStoppingTime f g lam canonicalObs j b u <
        channelStoppingTime f g lam canonicalObs i (b / 2) u} :=
    measurableSet_lt
      (isStoppingTime_channelStoppingTime f g lam canonicalObs
        (measurable_canonicalObs (ι := ι) (m := m)) j b).measurable'
      (isStoppingTime_channelStoppingTime f g lam canonicalObs
        (measurable_canonicalObs (ι := ι) (m := m)) i (b / 2)).measurable'
  have hpre1 : (fun ω t c ↦ X c (ν + t) ω) ⁻¹' {u |
      channelStoppingTime f g lam canonicalObs j b u <
        channelStoppingTime f g lam canonicalObs i (b / 2) u} = E_sh := by
    ext ω; simp only [mem_preimage, Set.mem_ofPred_eq, E_sh]
    rw [channelStoppingTime_eq_comp_canonical f g lam X_sh j b,
      channelStoppingTime_eq_comp_canonical f g lam X_sh i (b / 2)]; rfl
  have hE_comap : MeasurableSet[MeasurableSpace.comap (fun ω t c ↦ X c (ν + t) ω) inferInstance]
      E_sh := ⟨_, hcan_lt_meas, hpre1⟩
  have hind_AE := (Indep_iff _ _ (P_cp ν j)).mp (hM.indep_obsFiltration_shiftedTrajectory ν j)
    A E_sh hA_fil hE_comap
  have hE_eq_Pj : (P_cp ν j).real E_sh = (postChangeMeasure P_cp j).real
      {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i (b / 2) ω} := by
    have heq := (hM.identDistrib_shiftedTrajectory_postChange ν j).measure_mem_eq hcan_lt_meas
    have hpre2 : (fun ω t c ↦ X c t ω) ⁻¹' {u |
        channelStoppingTime f g lam canonicalObs j b u <
          channelStoppingTime f g lam canonicalObs i (b / 2) u} =
        {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i (b / 2) ω} := by
      ext ω; simp only [mem_preimage, Set.mem_ofPred_eq]
      rw [channelStoppingTime_eq_comp_canonical f g lam X j b,
        channelStoppingTime_eq_comp_canonical f g lam X i (b / 2)]; rfl
    rw [hpre1, hpre2] at heq; rw [measureReal_def, heq, ← measureReal_def]
  have hAE_pos : 0 < (P_cp ν j).real (A ∩ E_sh) := by
    rw [measureReal_def, hind_AE, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hE_eq_Pj]
    exact mul_pos hA_pos_cp hPj_pos
  have hsub_ev : A ∩ E_sh ⊆
      S_all ∩ {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i b ω} := by
    rintro ω ⟨⟨hSω, hZiω⟩, hshω⟩
    have hS_i : (ν : WithTop ℕ) < channelStoppingTime f g lam X i b ω :=
      lt_of_lt_of_le hSω (minScusumStoppingTime_le_channelStoppingTime f g lam X i b ω)
    have hTj_le := channelStoppingTime_le_add_shift f g lam X j hb ν ω
    have hTi_ge : (ν : WithTop ℕ) + channelStoppingTime f g lam X_sh i (b / 2) ω ≤
        channelStoppingTime f g lam X i b ω := by
      rw [channelStoppingTime_eq_add_shift hb hS_i]
      refine add_le_add_right ?_ _
      have h1 := headChannelStoppingTime_antitone_headStart f g lam X_sh i
        (show channelScusum f g lam X i ν ω ≤ b / 2 from hZiω) b ω
      have h2 : channelStoppingTime f g lam X_sh i (b / 2) ω ≤
          headChannelStoppingTime f g lam X_sh i (b / 2) b ω := by
        rw [← headChannelStoppingTime_zero_headStart_of_pos f g lam X_sh i (half_pos hb),
          headChannelStoppingTime_def, headChannelStoppingTime_def]
        have hsub := ProbabilityTheory.headCusumStoppingTime_sub_le (half_pos hb).le
          (channelIncrement f g lam X_sh i) b ω
        rwa [(by ring : b - b / 2 = b / 2)] at hsub
      exact h2.trans h1
    exact ⟨hSω, lt_of_le_of_lt hTj_le
      (lt_of_lt_of_le (WithTop.add_lt_add_left WithTop.coe_ne_top hshω) hTi_ge)⟩
  rw [cond_measureReal_eq_div (P_cp ν j) hS_meas]
  exact div_pos (lt_of_lt_of_le hAE_pos (measureReal_mono hsub_ev)) hS_pos_cp_real

end LemmaC3

end Papers.arxiv_2511_03967
