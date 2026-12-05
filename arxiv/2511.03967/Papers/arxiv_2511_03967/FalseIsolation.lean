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
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2511_03967.ConditionalIsolation
import Papers.arxiv_2511_03967.DelayAnalysis
import Papers.arxiv_2511_03967.FalseAlarm
import Papers.arxiv_2511_03967.StrictPositivity

/-!
# False-Isolation Bound and Unified Threshold Calibration (Theorem 3)

This module formalizes the repaired remainder `zetaError`, Theorem 3 (`thm:prob_misisolation`), the
worst-case false-isolation bound (`eq:final_upperbound`), asymptotic vanishing as `α → 0⁺`, and
unified threshold calibration placing `min-SCUSUM` inside `diagnosisClass` from Section V-D of
Chen, Moushegian, Tarokh, and Banerjee (`arXiv:2511.03967v1`), proved under standard Lean axioms.
Bounded overshoot (`hbdd`, Erratum 6) and finite post-change positive-part second moment (`hsq`,
Erratum 5) are explicit Case-1 hypotheses alongside the true second moment in `zetaError`
(Erratum 3); see `README.md#formalization-notes` for compiling disproofs of the literal unguarded
claims.

## Main declarations

- `Papers.arxiv_2511_03967.zetaError`, `Papers.arxiv_2511_03967.zetaError_def`,
  `Papers.arxiv_2511_03967.zetaError_nonneg`,
  `Papers.arxiv_2511_03967.tendsto_zetaError_atTop`: false-isolation remainder term.
- `Papers.arxiv_2511_03967.cond_measureReal_channelStoppingTime_le_le`,
  `Papers.arxiv_2511_03967.cond_prob_misisolation_le`,
  `Papers.arxiv_2511_03967.worstCaseFalseIsolationProb_minScusum_le`,
  `Papers.arxiv_2511_03967.tendsto_worstCaseFalseIsolationProb_log_atTop`,
  `Papers.arxiv_2511_03967.exists_alpha_minScusum_mem_diagnosisClass`: Theorem 3 and unified
  threshold calibration.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

section Helpers

private lemma integrable_of_integral_exp_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hmgf : ∫ ω, Real.exp (Z ω) ∂P = 1) :
    Integrable (fun ω ↦ Real.exp (Z ω)) P := by
  by_contra hni; rw [integral_undef hni] at hmgf; norm_num at hmgf

private lemma ae_cond_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Set Ω)
    {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂(P[|S]), p ω := by
  rw [ae_iff] at hp ⊢
  have h0 : (P.restrict S) {a | ¬p a} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le S _).trans_eq hp)
  rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, h0, mul_zero]

private lemma measurable_untopA_real {α : Type*} [MeasurableSpace α] {τ : α → WithTop ℕ}
    (hτ : Measurable τ) : Measurable (fun a ↦ (((τ a).untopA : ℕ) : ℝ)) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτ

private lemma untopA_le_of_le {a b : WithTop ℕ} (h : a ≤ b) (hb : b ≠ ⊤) :
    a.untopA ≤ b.untopA := by
  cases b with
  | top => exact absurd rfl hb
  | coe n =>
    cases a with
    | top => exact absurd (top_le_iff.mp h) WithTop.coe_ne_top
    | coe m => exact WithTop.coe_le_coe.mp h

private lemma integrable_min_untopA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ₁ τ₂ : Ω → WithTop ℕ} (hτ₁ : Measurable τ₁) (hτ₂ : Measurable τ₂)
    (hint₁ : Integrable (fun ω ↦ (((τ₁ ω).untopA : ℕ) : ℝ)) μ)
    (hae₁ : ∀ᵐ ω ∂μ, τ₁ ω ≠ ⊤) :
    Integrable (fun ω ↦ (((min (τ₁ ω) (τ₂ ω)).untopA : ℕ) : ℝ)) μ := by
  refine hint₁.mono (measurable_untopA_real (hτ₁.min hτ₂)).aestronglyMeasurable ?_
  filter_upwards [hae₁] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (untopA_le_of_le (min_le_left _ _) hω)

private lemma worstCaseFalseIsolationProb_nonneg {ι Ω : Type*} [Nonempty ι] [MeasurableSpace Ω]
    (P_cp : ℕ → ι → Measure Ω) (T : Ω → WithTop ℕ) (D : Ω → ι) :
    0 ≤ worstCaseFalseIsolationProb P_cp T D := by
  let g : ι → ℕ → ℝ := fun j ν ↦ ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < T ω}]).real {ω | D ω ≠ j}
  have hg_le1 : ∀ j ν, g j ν ≤ 1 := fun j ν ↦ by
    rcases eq_zero_or_isProbabilityMeasure ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < T ω}]) with h0 | hp
    · simp [g, h0]
    · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hinner : BddAbove (Set.range (g (Classical.arbitrary ι))) :=
    ⟨1, Set.forall_mem_range.mpr fun ν ↦ hg_le1 _ ν⟩
  have houter : BddAbove (Set.range fun j : ι ↦ ⨆ ν : ℕ, g j ν) :=
    ⟨1, Set.forall_mem_range.mpr fun j ↦ ciSup_le fun ν ↦ hg_le1 j ν⟩
  rw [worstCaseFalseIsolationProb_def]
  exact (le_ciSup_of_le hinner 0 measureReal_nonneg).trans (le_ciSup houter (Classical.arbitrary ι))

private lemma tendsto_sum_nhds_zero {α : Type*} {s : Finset α} {u : α → ℝ → ℝ}
    (hu : ∀ a ∈ s, Tendsto (u a) atTop (𝓝 0)) :
    Tendsto (fun b ↦ ∑ a ∈ s, u a b) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    simpa only [zero_add] using (hu a (Finset.mem_insert_self _ _)).add
      (ih fun k hk ↦ hu k (Finset.mem_insert_of_mem hk))

end Helpers

/-! ### Error term `ζ_{ij}(b)` and its asymptotic vanishing -/

section ZetaError

/-- Repaired false-isolation remainder term `ζ_{ij}(b)` from Theorem 3 (`thm:prob_misisolation`),
using the second positive-part moment `E_j[(U_j^+)^2]` per `eq:E_j_sigma_j`. -/
noncomputable def zetaError {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) (b : ℝ) : ℝ :=
  ((supOvershoot f g lam X P_inf i + b) * Real.exp (-b)) /
      (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
    (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
      (InformationTheory.fisherDivergence (g j) (f j) ^ 2 * (1 + b))

/-- Definitional formula for `zetaError`. -/
theorem zetaError_def {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) (b : ℝ) :
    zetaError f g lam X P_inf P_cp j i b =
      ((supOvershoot f g lam X P_inf i + b) * Real.exp (-b)) /
          (lam i * InformationTheory.fisherDivergence (f i) (g i)) +
        (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
          (InformationTheory.fisherDivergence (g j) (f j) ^ 2 * (1 + b)) := by rfl

/-- Nonnegativity of `zetaError` for `0 ≤ b` under `0 ≤ ω_i`, `0 ≤ λ_i`, and
`0 ≤ D_F(f_i ‖ g_i)`. -/
theorem zetaError_nonneg {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω}
    {P_cp : ℕ → ι → Measure Ω} {j i : ι}
    (hω : 0 ≤ supOvershoot f g lam X P_inf i) (hlam : 0 ≤ lam i)
    (hDF : 0 ≤ InformationTheory.fisherDivergence (f i) (g i)) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ zetaError f g lam X P_inf P_cp j i b := by
  rw [zetaError_def]
  refine add_nonneg (div_nonneg (mul_nonneg (add_nonneg hω hb) (Real.exp_pos _).le)
      (mul_nonneg hlam hDF))
    (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (by linarith)))

/-- Vanishing of `ζ_{ij}(b)` as `b → ∞`. -/
theorem tendsto_zetaError_atTop {ι Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (P_cp : ℕ → ι → Measure Ω) (j i : ι) :
    Tendsto (fun b : ℝ ↦ zetaError f g lam X P_inf P_cp j i b) atTop (𝓝 0) := by
  simp_rw [zetaError_def]
  have hterm1 : Tendsto (fun b : ℝ ↦
      ((supOvershoot f g lam X P_inf i + b) * Real.exp (-b)) /
        (lam i * InformationTheory.fisherDivergence (f i) (g i))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun b : ℝ ↦
        supOvershoot f g lam X P_inf i * Real.exp (-b) + b ^ 1 * Real.exp (-b)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (supOvershoot f g lam X P_inf i)).add
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have hcongr : ∀ b : ℝ, (supOvershoot f g lam X P_inf i + b) * Real.exp (-b) =
        supOvershoot f g lam X P_inf i * Real.exp (-b) + b ^ 1 * Real.exp (-b) := fun b ↦ by ring
    simp_rw [hcongr]
    simpa only [zero_div] using
      hnum.div_const (lam i * InformationTheory.fisherDivergence (f i) (g i))
  have hterm2 : Tendsto (fun b : ℝ ↦
      (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
        (InformationTheory.fisherDivergence (g j) (f j) ^ 2 * (1 + b))) atTop (𝓝 0) := by
    by_cases hI : InformationTheory.fisherDivergence (g j) (f j) = 0
    · simp [hI]
    · have h1b : Tendsto (fun b : ℝ ↦ 1 + b) atTop atTop :=
        Filter.tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id
      exact tendsto_const_nhds.div_atTop (h1b.const_mul_atTop (sq_pos_iff.mpr hI))
  simpa only [add_zero] using hterm1.add hterm2

end ZetaError

/-! ### Theorem 3, worst-case false isolation, and unified threshold calibration -/

section MainTheorem

/-- Intermediate channel-comparison bound in `thm:prob_misisolation`: for `i ≠ j` and `0 < b`,
under `hbdd_i` (`ω_i < ∞`, Erratum 6) and `hsq_j` (`(U_j^+)^2 ∈ L¹(P_j)`, Erratum 5) using the true
second moment in `zetaError` (Erratum 3; see `README.md#formalization-notes`),
`P_{ν,j}(T_i(b) ≤ T_j(b) ∣ T(b) > ν) ≤ exp(-b) * (1 + b) * (1 + 1/(λ_j I_j) + ζ_{ij}(b))`. -/
theorem cond_measureReal_channelStoppingTime_le_le
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hDF_fg : ∀ k, 0 < InformationTheory.fisherDivergence (f k) (g k))
    (hlam : ∀ k, 0 < lam k)
    (hmgf : ∀ k, ∫ ω, Real.exp (channelIncrement f g lam X k 0 ω) ∂P_inf = 1)
    (hbdd_i : BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X i 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω}}))
    (hgf_j : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg_j : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hDF_gf_j : 0 < InformationTheory.fisherDivergence (g j) (f j))
    (hsq_j : Integrable (fun ω ↦ (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2)
      (postChangeMeasure P_cp j)) {b : ℝ} (hb : 0 < b) (ν : ℕ) :
    ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]).real
        {ω | channelStoppingTime f g lam X i b ω ≤ channelStoppingTime f g lam X j b ω} ≤
      Real.exp (-b) * (1 + b) *
        (1 + 1 / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
          zetaError f g lam X P_inf P_cp j i b) := by
  have := hM.prob_inf; have := hM.prob_cp ν j; have := hM.prob_postChange j
  let S : Set Ω := {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}
  let Pνj := P_cp ν j
  let μ := Pνj[|S]
  let μ₀ := P_inf[|S]
  have hS_fil : MeasurableSet[obsFiltration X hM.measurable_obs ν] S :=
    (isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b).measurableSet_gt ν
  have hS_pos_inf : P_inf S ≠ 0 :=
    (prob_minScusumStoppingTime_gt_pos_inf hM hff hfg hDF_fg hlam hb ν).ne'
  have hS_pos_cp : Pνj S ≠ 0 := by rwa [hM.measure_eq_on_obsFiltration ν j hS_fil]
  have : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hS_pos_cp
  have : IsProbabilityMeasure μ₀ := ProbabilityTheory.cond_isProbabilityMeasure hS_pos_inf
  have hTi_st := isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs i b
  have hTj_st := isStoppingTime_channelStoppingTime f g lam X hM.measurable_obs j b
  have hcompl : {ω | channelStoppingTime f g lam X i b ω ≤ channelStoppingTime f g lam X j b ω} =
      {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i b ω}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_compl_iff, not_lt]
  have hlt_meas : MeasurableSet
      {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i b ω} :=
    measurableSet_lt hTj_st.measurable' hTi_st.measurable'
  let q : ℝ := μ.real
    {ω | channelStoppingTime f g lam X j b ω < channelStoppingTime f g lam X i b ω}
  have h_one_sub : μ.real
      {ω | channelStoppingTime f g lam X i b ω ≤ channelStoppingTime f g lam X j b ω} = 1 - q := by
    rw [hcompl, measureReal_compl hlt_meas, probReal_univ]
  have hfin_i := lintegral_channelStoppingTime_cp_ne_top_of_ne
    hM hij (hff i) (hfg i) (hDF_fg i) (hlam i) (hmgf i) hb ν
  have hfin_j := lintegral_channelStoppingTime_cp_self_ne_top hM hgf_j hgg_j (hlam j) hDF_gf_j hb ν
  have hint_i_μ : Integrable
      (fun ω ↦ (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ)) μ :=
    ((integrable_untopA_of_lintegral_ne_top hTi_st hfin_i).1.integrableOn).smul_measure
      (ENNReal.inv_ne_top.mpr hS_pos_cp)
  have hint_j_μ : Integrable
      (fun ω ↦ (((channelStoppingTime f g lam X j b ω).untopA : ℕ) : ℝ)) μ :=
    ((integrable_untopA_of_lintegral_ne_top hTj_st hfin_j).1.integrableOn).smul_measure
      (ENNReal.inv_ne_top.mpr hS_pos_cp)
  have hint_min_μ := integrable_min_untopA hTj_st.measurable' hTi_st.measurable' hint_j_μ
    (ae_cond_of_ae S (hTj_st.ae_ne_top_of_lintegral_toENNReal_ne_top hfin_j))
  have hsum_exp : ∫ ω, (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ) - (ν : ℝ) ∂μ =
      (∫ ω, (((channelStoppingTime f g lam X i b ω).untopA : ℕ) : ℝ) -
        (((min (channelStoppingTime f g lam X j b ω)
          (channelStoppingTime f g lam X i b ω)).untopA : ℕ) : ℝ) ∂μ) +
      ∫ ω, (((min (channelStoppingTime f g lam X j b ω)
        (channelStoppingTime f g lam X i b ω)).untopA : ℕ) : ℝ) - (ν : ℝ) ∂μ := by
    have hadd_int := integral_add (hint_i_μ.sub hint_min_μ)
      (hint_min_μ.sub (integrable_const (ν : ℝ)))
    refine Eq.trans ?_ hadd_int
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have hstep2 := cond_expect_channelStoppingTime_sub_min_le
    hM hij (hff i) (hfg i) (hDF_fg i) (hlam i) (hmgf i) hgf_j hgg_j hDF_gf_j (hlam j) hb ν
  have hstep3 := cond_expect_min_sub_nu_le hM i j hgf_j hgg_j hDF_gf_j (hlam j) hb ν
  have hstep4 := cond_expect_self_sub_nu_ge hM hij (hff i) (hfg i) (hDF_fg i) (hlam i) (hmgf i) hb ν
  have hstep5 := cond_expect_lowerBoundAux_diff_le
    hM j i (hff i) (hfg i) (hDF_fg i) (hlam i) hmgf hbdd_i hb ν
  let Zclip : Ω → ℝ := fun ω ↦ min (channelScusum f g lam X i ν ω) b
  have hZ_meas : Measurable (channelScusum f g lam X i ν) :=
    ((stronglyAdapted_channelScusum f g lam X hM.measurable_obs i ν).mono
      ((obsFiltration X hM.measurable_obs).le ν)).measurable
  have hZclip_meas : Measurable Zclip := hZ_meas.min measurable_const
  let L₀ : ℝ := headExpectedStoppingTime f g lam X P_cp j i 0 b
  have hL_anti : Antitone (fun x : ℝ ↦ headExpectedStoppingTime f g lam X P_cp j i x b) :=
    fun _ _ hxy ↦ headExpectedStoppingTime_antitone hM hij (hff i) (hfg i) (hDF_fg i) (hlam i)
      (hmgf i) hxy b
  have hL_int : Integrable (fun ω ↦ headExpectedStoppingTime f g lam X P_cp j i (Zclip ω) b) μ₀ :=
    Integrable.of_bound (hL_anti.measurable.comp hZclip_meas).aestronglyMeasurable L₀
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (headExpectedStoppingTime_nonneg _ _ _ _ _ _ _ _ _)]
        exact hL_anti (le_min (channelScusum_nonneg f g lam X i ν ω) hb.le))
  have hμi_pos : 0 < lam i * InformationTheory.fisherDivergence (f i) (g i) :=
    mul_pos (hlam i) (hDF_fg i)
  have hl_int := integrable_lowerBoundAux_clip f g lam X P_inf P_cp j i hμi_pos
    hZclip_meas (fun ω ↦ le_min (channelScusum_nonneg f g lam X i ν ω) hb.le)
    (fun ω ↦ min_le_right _ _) (μ := μ₀)
  have hl_le_L : ∫ ω, lowerBoundAux f g lam X P_inf P_cp j i (Zclip ω) b ∂μ₀ ≤
      ∫ ω, headExpectedStoppingTime f g lam X P_cp j i (Zclip ω) b ∂μ₀ :=
    integral_mono hl_int hL_int fun ω ↦
      lowerBoundAux_le_headExpectedStoppingTime hM hij (hff i) (hfg i) (hDF_fg i) (hlam i)
        (hmgf i) hbdd_i hb (le_min (channelScusum_nonneg f g lam X i ν ω) hb.le) (min_le_right _ _)
  have hdiff_split : L₀ - ∫ ω, headExpectedStoppingTime f g lam X P_cp j i (Zclip ω) b ∂μ₀ ≤
      (L₀ - lowerBoundAux f g lam X P_inf P_cp j i 0 b) +
        ∫ ω, (lowerBoundAux f g lam X P_inf P_cp j i 0 b -
          lowerBoundAux f g lam X P_inf P_cp j i (Zclip ω) b) ∂μ₀ := by
    rw [integral_sub (integrable_const _) hl_int, integral_const, probReal_univ, one_smul]; linarith
  have hL_diff_eq := headExpectedStoppingTime_zero_sub_lowerBoundAux_zero
    f g lam X P_inf P_cp j i b
  let ω_i : ℝ := supOvershoot f g lam X P_inf i
  let M : ℝ := (ω_i + b) / (lam i * InformationTheory.fisherDivergence (f i) (g i)) + L₀
  have hfirst_num : L₀ - ∫ ω, headExpectedStoppingTime f g lam X P_cp j i (Zclip ω) b ∂μ₀ ≤
      Real.exp (-b) * (1 + b) * M := by
    calc L₀ - ∫ ω, headExpectedStoppingTime f g lam X P_cp j i (Zclip ω) b ∂μ₀
        ≤ Real.exp (-b) * M + b * Real.exp (-b) * M := by linarith
      _ = Real.exp (-b) * (1 + b) * M := by ring
  have hL0_ge_exp : Real.exp b ≤ L₀ := exp_le_headExpectedStoppingTime_zero
    hM hij (hff i) (hfg i) (hDF_fg i) (hlam i) (hmgf i) hb
  have hL0_pos : 0 < L₀ := (Real.exp_pos b).trans_le hL0_ge_exp
  have hinv_le : L₀⁻¹ ≤ Real.exp (-b) := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos b) hL0_ge_exp
  have hEj_le := integral_untopA_channelStoppingTime_postChange_self_le
    hM hgf_j hgg_j (hlam j) hDF_gf_j hsq_j hb.le
  have hmul_bound : (1 - q) * L₀ ≤ Real.exp (-b) * (1 + b) * M +
      (b / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
        (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
          (InformationTheory.fisherDivergence (g j) (f j)) ^ 2) := by linarith
  have hdiv_bound : 1 - q ≤ (Real.exp (-b) * (1 + b) * M) / L₀ +
      (b / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
        (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
          (InformationTheory.fisherDivergence (g j) (f j)) ^ 2) / L₀ := by
    rw [← add_div]; exact (le_div_iff₀ hL0_pos).mpr hmul_bound
  have hω_nn : 0 ≤ ω_i := supOvershoot_nonneg (hM.measurable_obs i 0)
    (prob_pos_channelIncrement_inf_of_mgf_eq hM (hff i) (hfg i) (hDF_fg i) (hlam i) (hmgf i)) hbdd_i
  have hμj_pos : 0 < lam j * InformationTheory.fisherDivergence (g j) (f j) :=
    mul_pos (hlam j) hDF_gf_j
  have hterm1 : (Real.exp (-b) * (1 + b) * M) / L₀ ≤ Real.exp (-b) * (1 + b) *
      (1 + ((ω_i + b) * Real.exp (-b)) /
        (lam i * InformationTheory.fisherDivergence (f i) (g i))) := by
    have heq1 : (Real.exp (-b) * (1 + b) * M) / L₀ = Real.exp (-b) * (1 + b) *
        (1 + ((ω_i + b) / (lam i * InformationTheory.fisherDivergence (f i) (g i))) * L₀⁻¹) := by
      dsimp only [M]; field_simp [hL0_pos.ne']; ring
    rw [heq1]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (mul_nonneg (Real.exp_pos _).le (by linarith))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_le (add_nonneg hω_nn hb.le)) hμi_pos.le
  have hterm2 : (b / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
        (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
          (InformationTheory.fisherDivergence (g j) (f j)) ^ 2) / L₀ ≤
      Real.exp (-b) * (1 + b) *
        (1 / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
          (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
            (InformationTheory.fisherDivergence (g j) (f j) ^ 2 * (1 + b))) := by
    have hnum_nn : 0 ≤ b / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
        (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
          (InformationTheory.fisherDivergence (g j) (f j)) ^ 2 :=
      add_nonneg (div_nonneg hb.le hμj_pos.le)
        (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    have h1 : (b / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
          (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
            (InformationTheory.fisherDivergence (g j) (f j)) ^ 2) / L₀ ≤
        Real.exp (-b) * (b / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
          (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
            (InformationTheory.fisherDivergence (g j) (f j)) ^ 2) := by
      rw [div_eq_mul_inv, mul_comm (Real.exp (-b))]; exact mul_le_mul_of_nonneg_left hinv_le hnum_nn
    refine (h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (-b)).le)).trans_eq
      (mul_assoc _ _ _).symm
    have h_1b : (0 : ℝ) < 1 + b := by linarith
    have heq2 : (1 + b) * (1 / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
          (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
            (InformationTheory.fisherDivergence (g j) (f j) ^ 2 * (1 + b))) =
        (1 + b) / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
          (∫ ω, (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2 ∂(postChangeMeasure P_cp j)) /
            (InformationTheory.fisherDivergence (g j) (f j)) ^ 2 := by field_simp [h_1b.ne']
    rw [heq2]; exact add_le_add (div_le_div_of_nonneg_right (by linarith) hμj_pos.le) le_rfl
  rw [h_one_sub]
  refine hdiv_bound.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  rw [zetaError_def]; dsimp only [ω_i]; ring

/-- **Theorem 3 (`thm:prob_misisolation`)**: for `i ≠ j`, `b > 0`, `ν : ℕ`, and any `D` satisfying
`IsMinScusumDiagnosis f g lam X b D` (under Case-1 repairs `hbdd_i` and `hsq_j` and true
second moment in `zetaError`; see `README.md#formalization-notes`),
`P_{ν,j}(D = i ∣ T(b) > ν) ≤ exp(-b) * (1 + b) * (1 + 1/(λ_j I_j) + ζ_{ij}(b))`. -/
theorem cond_prob_misisolation_le
    {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {i j : ι} (hij : i ≠ j)
    (hff : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hDF_fg : ∀ k, 0 < InformationTheory.fisherDivergence (f k) (g k))
    (hlam : ∀ k, 0 < lam k)
    (hmgf : ∀ k, ∫ ω, Real.exp (channelIncrement f g lam X k 0 ω) ∂P_inf = 1)
    (hbdd_i : BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X i 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X i 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X i 0 ω}}))
    (hgf_j : InformationTheory.HasHyvarinenRegularity (g j) (f j))
    (hgg_j : InformationTheory.HasHyvarinenRegularity (g j) (g j))
    (hDF_gf_j : 0 < InformationTheory.fisherDivergence (g j) (f j))
    (hsq_j : Integrable (fun ω ↦ (max (scoreDiff f g j (X j 0 ω)) 0) ^ 2)
      (postChangeMeasure P_cp j)) {b : ℝ} (hb : 0 < b) (ν : ℕ) {D : Ω → ι}
    (hD : IsMinScusumDiagnosis f g lam X b D) :
    ((P_cp ν j)[|{ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}]).real
        {ω | D ω = i} ≤
      Real.exp (-b) * (1 + b) *
        (1 + 1 / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
          zetaError f g lam X P_inf P_cp j i b) := by
  have : Nonempty ι := ⟨i⟩
  exact (cond_measureReal_diagnosis_eq_le_channelStoppingTime P_cp ν i j b hD).trans
    (cond_measureReal_channelStoppingTime_le_le hM hij hff hfg hDF_fg hlam hmgf hbdd_i
      hgf_j hgg_j hDF_gf_j hsq_j hb ν)

/-- **Worst-case false-isolation bound (`eq:final_upperbound`)**: for `0 < b` (under Case-1
repairs `hbdd` and `hsq` and true second moment in `zetaError`; see
`README.md#formalization-notes`),
`max_{j ∈ ℐ} sup_{ν ∈ ℕ} P_{ν,j}(D ≠ j ∣ T(b) > ν)` is bounded by
`max_{j ∈ ℐ} ∑_{i ≠ j} exp(-b) * (1 + b) * (1 + 1/(λ_j I_j) + ζ_{ij}(b))`. -/
theorem worstCaseFalseIsolationProb_minScusum_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp)
    (hff : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hDF_fg : ∀ k, 0 < InformationTheory.fisherDivergence (f k) (g k))
    (hlam : ∀ k, 0 < lam k)
    (hmgf : ∀ k, ∫ ω, Real.exp (channelIncrement f g lam X k 0 ω) ∂P_inf = 1)
    (hbdd : ∀ k, BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X k 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X k 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X k 0 ω}}))
    (hgf : ∀ k, InformationTheory.HasHyvarinenRegularity (g k) (f k))
    (hgg : ∀ k, InformationTheory.HasHyvarinenRegularity (g k) (g k))
    (hDF_gf : ∀ k, 0 < InformationTheory.fisherDivergence (g k) (f k))
    (hsq : ∀ k, Integrable (fun ω ↦ (max (scoreDiff f g k (X k 0 ω)) 0) ^ 2)
      (postChangeMeasure P_cp k)) {b : ℝ} (hb : 0 < b) {D : Ω → ι}
    (hD : IsMinScusumDiagnosis f g lam X b D) :
    worstCaseFalseIsolationProb P_cp (minScusumStoppingTime f g lam X b) D ≤
      ⨆ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j),
        Real.exp (-b) * (1 + b) *
          (1 + 1 / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
            zetaError f g lam X P_inf P_cp j i b) := by
  rw [worstCaseFalseIsolationProb_le_iff]
  intro j ν
  have := hM.prob_cp ν j
  have hdecomp : {ω | D ω ≠ j} = ⋃ i ∈ Finset.univ.filter (· ≠ j), {ω | D ω = i} := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne ↦ ⟨D ω, hne, rfl⟩, fun ⟨i, hij, hDi⟩ ↦ hDi ▸ hij⟩
  let S : Set Ω := {ω | (ν : WithTop ℕ) < minScusumStoppingTime f g lam X b ω}
  have hS_fil : MeasurableSet[obsFiltration X hM.measurable_obs ν] S :=
    (isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b).measurableSet_gt ν
  have hS_pos : P_cp ν j S ≠ 0 := by
    rw [hM.measure_eq_on_obsFiltration ν j hS_fil]
    exact (prob_minScusumStoppingTime_gt_pos_inf hM hff hfg hDF_fg hlam hb ν).ne'
  have : IsProbabilityMeasure ((P_cp ν j)[|S]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hS_pos
  have hsum : ((P_cp ν j)[|S]).real {ω | D ω ≠ j} ≤
      ∑ i ∈ Finset.univ.filter (· ≠ j), ((P_cp ν j)[|S]).real {ω | D ω = i} := by
    rw [hdecomp]; exact measureReal_biUnion_finset_le _ _
  let rhs : ι → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (· ≠ k),
    Real.exp (-b) * (1 + b) *
      (1 + 1 / (lam k * InformationTheory.fisherDivergence (g k) (f k)) +
        zetaError f g lam X P_inf P_cp k i b)
  have hterm : ∑ i ∈ Finset.univ.filter (· ≠ j), ((P_cp ν j)[|S]).real {ω | D ω = i} ≤ rhs j :=
    Finset.sum_le_sum fun i hi ↦ cond_prob_misisolation_le hM (Finset.mem_filter.mp hi).2
      hff hfg hDF_fg hlam hmgf (hbdd i) (hgf j) (hgg j) (hDF_gf j) (hsq j) hb ν hD
  exact (hsum.trans hterm).trans
    (le_ciSup (f := rhs) (Set.Finite.bddAbove (Set.finite_range rhs)) j)

/-- Vanishing of the worst-case false-isolation probability of `minScusumDiagnosis` under
logarithmic threshold calibration `b(α) = log (|ℐ| / α)` as `α → 0⁺` (under Case-1 repairs
`hbdd` and `hsq`; see `README.md#formalization-notes`). -/
theorem tendsto_worstCaseFalseIsolationProb_log_atTop
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp)
    (hff : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hDF_fg : ∀ k, 0 < InformationTheory.fisherDivergence (f k) (g k))
    (hlam : ∀ k, 0 < lam k)
    (hmgf : ∀ k, ∫ ω, Real.exp (channelIncrement f g lam X k 0 ω) ∂P_inf = 1)
    (hbdd : ∀ k, BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X k 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X k 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X k 0 ω}}))
    (hgf : ∀ k, InformationTheory.HasHyvarinenRegularity (g k) (f k))
    (hgg : ∀ k, InformationTheory.HasHyvarinenRegularity (g k) (g k))
    (hDF_gf : ∀ k, 0 < InformationTheory.fisherDivergence (g k) (f k))
    (hsq : ∀ k, Integrable (fun ω ↦ (max (scoreDiff f g k (X k 0 ω)) 0) ^ 2)
      (postChangeMeasure P_cp k)) :
    Tendsto (fun α : ℝ ↦
        worstCaseFalseIsolationProb P_cp
          (minScusumStoppingTime f g lam X (Real.log ((Fintype.card ι : ℝ) / α)))
          (minScusumDiagnosis f g lam X (Real.log ((Fintype.card ι : ℝ) / α))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hb_lim : Tendsto (fun b : ℝ ↦
      worstCaseFalseIsolationProb P_cp (minScusumStoppingTime f g lam X b)
        (minScusumDiagnosis f g lam X b)) atTop (𝓝 0) := by
    let T : ι → ι → ℝ → ℝ := fun j i b ↦ Real.exp (-b) * (1 + b) *
      (1 + 1 / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
        zetaError f g lam X P_inf P_cp j i b)
    let U : ℝ → ℝ := fun b ↦ ∑ j : ι, ∑ i ∈ Finset.univ.filter (· ≠ j), T j i b
    have hU_lim : Tendsto U atTop (𝓝 0) := by
      refine tendsto_sum_nhds_zero fun j _ ↦ tendsto_sum_nhds_zero fun i _ ↦ ?_
      have hfac1 : Tendsto (fun b : ℝ ↦ Real.exp (-b) * (1 + b)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun b : ℝ ↦ Real.exp (-b) + b ^ 1 * Real.exp (-b)) atTop (𝓝 0) := by
          simpa only [add_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.add
            (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
        simpa only [show ∀ b : ℝ, Real.exp (-b) * (1 + b) =
            Real.exp (-b) + b ^ 1 * Real.exp (-b) from fun b ↦ by ring] using h1
      have hfac2 : Tendsto (fun b : ℝ ↦
          1 + 1 / (lam j * InformationTheory.fisherDivergence (g j) (f j)) +
            zetaError f g lam X P_inf P_cp j i b) atTop
          (𝓝 (1 + 1 / (lam j * InformationTheory.fisherDivergence (g j) (f j)) + 0)) :=
        tendsto_const_nhds.add (tendsto_zetaError_atTop f g lam X P_inf P_cp j i)
      simpa only [zero_mul] using hfac1.mul hfac2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
      (Eventually.of_forall fun b ↦ worstCaseFalseIsolationProb_nonneg P_cp _ _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hmain := worstCaseFalseIsolationProb_minScusum_le hM hff hfg hDF_fg hlam hmgf hbdd
      hgf hgg hDF_gf hsq hb (isMinScusumDiagnosis_minScusumDiagnosis f g lam X b)
    dsimp only [U]
    refine hmain.trans (ciSup_le fun j ↦
      Finset.single_le_sum (f := fun k ↦ ∑ i ∈ Finset.univ.filter (· ≠ k), T k i b)
        (fun k _ ↦ ?_) (Finset.mem_univ j))
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hω_nn : 0 ≤ supOvershoot f g lam X P_inf i :=
      supOvershoot_nonneg (hM.measurable_obs i 0)
        (prob_pos_channelIncrement_inf_of_mgf_eq hM (hff i) (hfg i) (hDF_fg i) (hlam i)
          (hmgf i)) (hbdd i)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))
      (add_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one
        (mul_pos (hlam k) (hDF_gf k)).le))
        (zetaError_nonneg hω_nn (hlam i).le (hDF_fg i).le hb.le))
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : Tendsto (fun α : ℝ ↦ (Fintype.card ι : ℝ) / α) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [div_eq_mul_inv]; exact tendsto_inv_nhdsGT_zero.const_mul_atTop hcard
  exact hb_lim.comp (Real.tendsto_log_atTop.comp hdiv)

/-- **Unified threshold calibration (`main.tex:1187-1194`)**: for every false-isolation tolerance
`β > 0` (under Case-1 repairs `hbdd` and `hsq`; see `README.md#formalization-notes`), choosing
`b(α) = log (|ℐ| / α)` for sufficiently small `α ∈ (0, 1]` places
`(minScusumStoppingTime, minScusumDiagnosis)` in
`diagnosisClass X hM.measurable_obs P_inf P_cp α β`. -/
theorem exists_alpha_minScusum_mem_diagnosisClass
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
    {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp)
    (hff : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (f k))
    (hfg : ∀ k, InformationTheory.HasHyvarinenRegularity (f k) (g k))
    (hDF_fg : ∀ k, 0 < InformationTheory.fisherDivergence (f k) (g k))
    (hlam : ∀ k, 0 < lam k)
    (hmgf : ∀ k, ∫ ω, Real.exp (channelIncrement f g lam X k 0 ω) ∂P_inf = 1)
    (hbdd : ∀ k, BddAbove ((fun t : ℝ ↦
      ∫ ω, (channelIncrement f g lam X k 0 ω - t)
        ∂(P_inf[|{ω | t ≤ channelIncrement f g lam X k 0 ω}])) ''
      {t : ℝ | 0 < t ∧ 0 < P_inf {ω | t ≤ channelIncrement f g lam X k 0 ω}}))
    (hgf : ∀ k, InformationTheory.HasHyvarinenRegularity (g k) (f k))
    (hgg : ∀ k, InformationTheory.HasHyvarinenRegularity (g k) (g k))
    (hDF_gf : ∀ k, 0 < InformationTheory.fisherDivergence (g k) (f k))
    (hsq : ∀ k, Integrable (fun ω ↦ (max (scoreDiff f g k (X k 0 ω)) 0) ^ 2)
      (postChangeMeasure P_cp k)) {β : ℝ} (hβ : 0 < β) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
      (minScusumStoppingTime f g lam X (Real.log ((Fintype.card ι : ℝ) / α)),
        minScusumDiagnosis f g lam X (Real.log ((Fintype.card ι : ℝ) / α))) ∈
          diagnosisClass X hM.measurable_obs P_inf P_cp α β := by
  have htend := tendsto_worstCaseFalseIsolationProb_log_atTop hM hff hfg hDF_fg hlam hmgf hbdd
    hgf hgg hDF_gf hsq
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (htend.eventually (Iio_mem_nhds hβ))
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one, min_le_right _ _, fun α hα hα_le ↦ ?_⟩
  have hα_lt_δ : α < δ := hα_le.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  have hbound : worstCaseFalseIsolationProb P_cp
      (minScusumStoppingTime f g lam X (Real.log ((Fintype.card ι : ℝ) / α)))
      (minScusumDiagnosis f g lam X (Real.log ((Fintype.card ι : ℝ) / α))) ≤ β :=
    (hδ_prop ⟨hα, hα_lt_δ⟩).le
  rw [mem_diagnosisClass_iff]
  refine ⟨minScusum_mem_falseAlarmClass hM
      (fun k ↦ integrable_of_integral_exp_eq_one (hmgf k)) hmgf hα,
    worstCaseFalseIsolationProb_le_iff.mp hbound⟩

end MainTheorem

end Papers.arxiv_2511_03967
