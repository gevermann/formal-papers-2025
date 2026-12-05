module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Beiglböck, Markus Zona, "Pinsker's
   inequality for adapted total variation", arXiv:2506.22106, https://arxiv.org/abs/2506.22106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22106.CausalCouplings

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Independence.Conditional

/-!
# Iterative Disintegration of Bicausal Couplings

This module proves the coordinate-`0` iterative disintegration characterization of bicausal
couplings on heterogeneous products of standard Borel spaces, together with constructive Markov
kernel gluing.

## Main declarations

* `Papers.arxiv_2506_22106.isBicausalCoupling_iff_head_tail`: a finite measure `π` is a bicausal
  coupling of `μ` and `ν` iff its coordinate-`0` marginal couples `μ₀, ν₀` and its coordinate-`0`
  regular conditional kernel `π_w` is `π₀`-a.e. a bicausal coupling of `μ^{w.1}` and `ν^{w.2}`.
* `Papers.arxiv_2506_22106.isBicausalCoupling_of_kernel`: constructive gluing of a coordinate-`0`
  coupling `π₀` with a Markov kernel `κ` of conditional bicausal couplings.

## Source correspondence

From `Main.tex` (arXiv:2506.22106):
* Section 2 (`eq:iteratechar`): `isBicausalCoupling_iff_head_tail`, `isBicausalCoupling_of_kernel`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_22106

/-! ### Conditional-expectation drop-information and disintegration helpers -/

section Disintegration

section DisintegrationHelpers


private lemma drop_info_iff_condIndep {Ω : Type*} {mG mF mH : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmGF : mG ≤ mF) (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ) :
    (∀ B : Set Ω, MeasurableSet[mH] B →
        μ[B.indicator (fun _ ↦ (1 : ℝ)) | mF] =ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG]) ↔
      ProbabilityTheory.CondIndep mG mF mH hmG μ := by
  have hsup : mF ⊔ mG = mF := sup_eq_left.2 hmGF
  exact ⟨fun h ↦ TauCeti.Probability.condIndep_of_indicator_condExp_eq hmF hmG hmH
      fun H hH ↦ hsup.symm ▸ h H hH, fun h B hB ↦ by
    simpa only [hsup] using TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hmF hmG hmH h hB⟩

private lemma drop_info_induction {Ω : Type*} {m1 m2 mH : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm1 : m1 ≤ mΩ) (hm2 : m2 ≤ mΩ) (hmH : mH ≤ mΩ)
    {C : Set (Set Ω)} (hgen : mH = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (hC : ∀ B ∈ C,
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | m1] =ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | m2]) :
    ∀ B : Set Ω, MeasurableSet[mH] B →
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | m1] =ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | m2] := by
  classical
  intro B hB
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ ↦ μ[S.indicator (fun _ ↦ (1 : ℝ)) | m1] =ᵐ[μ]
      μ[S.indicator (fun _ ↦ (1 : ℝ)) | m2]) hgen hpi ?_ ?_ ?_ ?_ B hB
  · simp [Filter.EventuallyEq]
  · intro S hS
    exact hC S hS
  · intro S hSm hS
    have hSm' : MeasurableSet S := hmH _ (hgen ▸ hSm)
    have hcomp : Sᶜ.indicator (fun _ ↦ (1 : ℝ)) =
        (fun _ ↦ (1 : ℝ)) - S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : ω ∈ S <;> simp [hω]
    have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
    have h2 : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) μ := h1.indicator hSm'
    have hc1 : μ[fun _ : Ω ↦ (1 : ℝ) | m1] =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      Filter.EventuallyEq.of_eq (condExp_const hm1 (1 : ℝ))
    have hc2 : μ[fun _ : Ω ↦ (1 : ℝ) | m2] =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      Filter.EventuallyEq.of_eq (condExp_const hm2 (1 : ℝ))
    rw [hcomp]
    exact (condExp_sub h1 h2 m1).trans
      (((hc1.sub hS).trans (hc2.sub Filter.EventuallyEq.rfl).symm).trans
        (condExp_sub h1 h2 m2).symm)
  · intro S hdisj hSm hS
    have hSm' : ∀ k, MeasurableSet (S k) := fun k ↦ hmH _ (hgen ▸ hSm k)
    have hind : (⋃ k, S k).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ ∑' k, (S k).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      by_cases hω : ω ∈ ⋃ k, S k
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hω
        rw [Set.indicator_of_mem hω, tsum_eq_single k]
        · exact (Set.indicator_of_mem hk (fun _ ↦ (1 : ℝ))).symm
        · intro j hj
          exact Set.indicator_of_notMem (Disjoint.notMem_of_mem_left (hdisj hj.symm) hk) _
      · rw [Set.indicator_of_notMem hω]
        have hnone : ∀ k, ω ∉ S k := fun k hk ↦ hω (mem_iUnion.2 ⟨k, hk⟩)
        simp [hnone]
    have haesm : ∀ k, AEStronglyMeasurable ((S k).indicator (fun _ ↦ (1 : ℝ))) μ :=
      fun k ↦ (stronglyMeasurable_const.indicator (hSm' k)).aestronglyMeasurable
    have hsum_ne : ∑' k, ∫⁻ ω, ‖(S k).indicator (fun _ ↦ (1 : ℝ)) ω‖ₑ ∂μ ≠ ∞ := by
      have hterm (k : ℕ) :
          ∫⁻ ω, ‖(S k).indicator (fun _ ↦ (1 : ℝ)) ω‖ₑ ∂μ = μ (S k) := by
        have hfn : (fun ω ↦ ‖(S k).indicator (fun _ ↦ (1 : ℝ)) ω‖ₑ) =
            (S k).indicator (fun _ ↦ 1) := by
          ext ω; by_cases hω : ω ∈ S k <;> simp [hω]
        rw [hfn, lintegral_indicator (hSm' k), lintegral_const, one_mul,
          Measure.restrict_apply_univ]
      simp_rw [hterm, ← measure_iUnion hdisj hSm']
      exact measure_ne_top μ _
    have h1 := condExp_tsum (m := m1) haesm hsum_ne
    have h2 := condExp_tsum (m := m2) haesm hsum_ne
    have hall : ∀ᵐ ω ∂μ, ∀ k,
        μ[(S k).indicator (fun _ ↦ (1 : ℝ)) | m1] ω =
          μ[(S k).indicator (fun _ ↦ (1 : ℝ)) | m2] ω := ae_all_iff.2 hS
    rw [hind]
    refine h1.trans (Filter.EventuallyEq.trans ?_ h2.symm)
    filter_upwards [hall] with ω hω
    exact tsum_congr hω

private lemma drop_info_sup_left {Ω : Type*} {mG mF mH : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmGF : mG ≤ mF) (hmF : mF ≤ mΩ) (hmH : mH ≤ mΩ)
    (h : ∀ B : Set Ω, MeasurableSet[mH] B →
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | mF] =ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG]) :
    ∀ B : Set Ω, MeasurableSet[mG ⊔ mH] B →
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | mF] =ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG] := by
  have hmG : mG ≤ mΩ := hmGF.trans hmF
  refine drop_info_induction hmF hmG (sup_le hmG hmH)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mG mH)
    (MeasurableSpace.isPiSystem_inter_measurableSet mG mH) ?_
  rintro _ ⟨g, h0, hg, hh, rfl⟩
  have h1 : ((g ∩ h0).indicator (fun _ ↦ (1 : ℝ))) =
      g.indicator (fun _ ↦ (1 : ℝ)) * h0.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hωg : ω ∈ g <;> by_cases hωh : ω ∈ h0 <;> simp [hωg, hωh]
  have hint_prod : Integrable (g.indicator (fun _ ↦ (1 : ℝ)) * h0.indicator (fun _ ↦ (1 : ℝ))) μ :=
    h1 ▸ (integrable_const (1 : ℝ)).indicator ((hmG _ hg).inter (hmH _ hh))
  have hint_h : Integrable (h0.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hmH _ hh)
  have hsm_g : AEStronglyMeasurable[mG] (g.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (stronglyMeasurable_const.indicator hg).aestronglyMeasurable
  rw [h1]
  refine (condExp_mul_of_aestronglyMeasurable_left (hsm_g.mono hmGF) hint_prod hint_h).trans ?_
  refine (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl (h h0 hh)).trans ?_
  exact (condExp_mul_of_aestronglyMeasurable_left hsm_g hint_prod hint_h).symm

private lemma condExp_eq_of_integrable_drop {Ω : Type*} {mG mF mH : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmGF : mG ≤ mF) (hmF : mF ≤ mΩ) (hmH : mH ≤ mΩ)
    (h : ∀ B : Set Ω, MeasurableSet[mH] B →
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | mF] =ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | mG])
    {g : Ω → ℝ} (hg_meas : StronglyMeasurable[mH] g) (hg_int : Integrable g μ) :
    μ[g | mF] =ᵐ[μ] μ[g | mG] := by
  have hmG : mG ≤ mΩ := hmGF.trans hmF
  refine MemLp.induction_stronglyMeasurable (p := 1) hmH ENNReal.one_ne_top
    (fun f ↦ μ[f | mF] =ᵐ[μ] μ[f | mG]) ?_ ?_ ?_
    (fun _ _ hfg _ hP ↦ (condExp_congr_ae hfg.symm).trans (hP.trans (condExp_congr_ae hfg)))
    (memLp_one_iff_integrable.2 hg_int) hg_meas.aestronglyMeasurable
  · intro c s hs _
    rw [show s.indicator (fun _ ↦ c) = c • s.indicator (fun _ ↦ (1 : ℝ)) by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]]
    exact (condExp_smul c _ mF).trans (((h s hs).fun_comp (c • ·)).trans (condExp_smul c _ mG).symm)
  · intro _ _ _ hf₁ hf₂ _ _ h₁ h₂
    have i1 := memLp_one_iff_integrable.1 hf₁
    have i2 := memLp_one_iff_integrable.1 hf₂
    exact (condExp_add i1 i2 mF).trans ((h₁.add h₂).trans (condExp_add i1 i2 mG).symm)
  · have hEq (f : Lp ℝ 1 μ) (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
        (condExpL1CLM ℝ hm μ f : Ω → ℝ) =ᵐ[μ] μ[f | m] := by
      have hf := memLp_one_iff_integrable.1 (Lp.memLp f)
      have hce := condExp_ae_eq_condExpL1CLM hm hf
      rw [show hf.toL1 (f : Ω → ℝ) = f from Lp.ext hf.coeFn_toL1] at hce; exact hce.symm
    change IsClosed {f : lpMeas ℝ ℝ mH 1 μ | μ[(f.1 : Ω → ℝ) | mF] =ᵐ[μ] μ[(f.1 : Ω → ℝ) | mG]}
    rw [show {f : lpMeas ℝ ℝ mH 1 μ | μ[(f.1 : Ω → ℝ) | mF] =ᵐ[μ] μ[(f.1 : Ω → ℝ) | mG]} =
        {f : lpMeas ℝ ℝ mH 1 μ | condExpL1CLM ℝ hmF μ f.1 = condExpL1CLM ℝ hmG μ f.1} by
      ext ⟨f, _⟩; simp only [mem_ofPred_eq, Lp.ext_iff]
      exact ⟨fun h ↦ (hEq f _ hmF).trans (h.trans (hEq f _ hmG).symm),
        fun h ↦ (hEq f _ hmF).symm.trans (h.trans (hEq f _ hmG))⟩]
    exact isClosed_eq ((condExpL1CLM ℝ hmF μ).continuous.comp continuous_subtype_val)
      ((condExpL1CLM ℝ hmG μ).continuous.comp continuous_subtype_val)

private lemma condIndep_sup_right_of_le {Ω : Type*} {mG mF mH mY : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ) (hmYH : mY ≤ mH)
    (hCI : ProbabilityTheory.CondIndep mG mF mH hmG μ) :
    ProbabilityTheory.CondIndep (mG ⊔ mY) mF mH (sup_le hmG (hmYH.trans hmH)) μ := by
  refine ProbabilityTheory.CondIndep.symm ?_
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
    hmH (sup_le hmG (hmYH.trans hmH)) hmF ?_
  intro A hA
  have hsup : mH ⊔ (mG ⊔ mY) = mH ⊔ mG := by
    rw [← sup_assoc, sup_comm mH mG, sup_assoc, sup_eq_left.2 hmYH, sup_comm]
  have hdrop := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    hmH hmG hmF hCI.symm hA
  rw [hsup]
  exact hdrop.trans (TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le
    le_sup_left (sup_le le_sup_right (hmYH.trans le_sup_left)) (sup_le hmH hmG) hdrop).symm

private lemma condIndep_sup_right_of_condIndep_of_condIndep {Ω : Type*}
    {mG mF mH0 mH1 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hmGF : mG ≤ mF) (hmF : mF ≤ mΩ)
    (hmH0 : mH0 ≤ mΩ) (hmH1 : mH1 ≤ mΩ)
    (h0 : ProbabilityTheory.CondIndep mG mF mH0 (hmGF.trans hmF) μ)
    (h1 : ProbabilityTheory.CondIndep (mG ⊔ mH0) mF mH1 (sup_le (hmGF.trans hmF) hmH0) μ) :
    ProbabilityTheory.CondIndep mG mF (mH0 ⊔ mH1) (hmGF.trans hmF) μ := by
  have hmG : mG ≤ mΩ := hmGF.trans hmF
  have hsupF : mF ⊔ mG = mF := sup_eq_left.2 hmGF
  have hsupFH0 : mF ⊔ (mG ⊔ mH0) = mF ⊔ mH0 := by rw [← sup_assoc, hsupF]
  refine (drop_info_iff_condIndep hmGF hmF hmG (sup_le hmH0 hmH1)).1 ?_
  refine drop_info_induction hmF hmG (sup_le hmH0 hmH1)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mH0 mH1)
    (MeasurableSpace.isPiSystem_inter_measurableSet mH0 mH1) ?_
  rintro _ ⟨B₀, B₁, hB₀, hB₁, rfl⟩
  have hdrop0 : ∀ S : Set Ω, MeasurableSet[mH0] S →
      μ[S.indicator (fun _ ↦ (1 : ℝ)) | mF] =ᵐ[μ] μ[S.indicator (fun _ ↦ (1 : ℝ)) | mG] :=
    (drop_info_iff_condIndep hmGF hmF hmG hmH0).2 h0
  have hdrop1 : ∀ S : Set Ω, MeasurableSet[mH1] S →
      μ[S.indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mH0] =ᵐ[μ]
        μ[S.indicator (fun _ ↦ (1 : ℝ)) | mG ⊔ mH0] := by
    intro S hS
    simpa only [hsupFH0] using TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hmF (sup_le hmG hmH0) hmH1 h1 hS
  have h1_ind : (B₀ ∩ B₁).indicator (fun _ ↦ (1 : ℝ)) =
      B₀.indicator (fun _ ↦ (1 : ℝ)) * B₁.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω0 : ω ∈ B₀ <;> by_cases hω1 : ω ∈ B₁ <;> simp [hω0, hω1]
  have hint01 : Integrable
      (B₀.indicator (fun _ ↦ (1 : ℝ)) * B₁.indicator (fun _ ↦ (1 : ℝ))) μ :=
    h1_ind ▸ (integrable_const (1 : ℝ)).indicator ((hmH0 _ hB₀).inter (hmH1 _ hB₁))
  have hint1 : Integrable (B₁.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hmH1 _ hB₁)
  have hsm0 : StronglyMeasurable[mG ⊔ mH0] (B₀.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator ((le_sup_right : mH0 ≤ mG ⊔ mH0) _ hB₀)
  have hf_sm : StronglyMeasurable[mG ⊔ mH0]
      (B₀.indicator (fun _ ↦ (1 : ℝ)) * μ[B₁.indicator (fun _ ↦ (1 : ℝ)) | mG ⊔ mH0]) :=
    hsm0.mul stronglyMeasurable_condExp
  have hf_int : Integrable
      (B₀.indicator (fun _ ↦ (1 : ℝ)) * μ[B₁.indicator (fun _ ↦ (1 : ℝ)) | mG ⊔ mH0]) μ := by
    have hmul_eq : B₀.indicator (fun _ ↦ (1 : ℝ)) *
        μ[B₁.indicator (fun _ ↦ (1 : ℝ)) | mG ⊔ mH0] =
        B₀.indicator (μ[B₁.indicator (fun _ ↦ (1 : ℝ)) | mG ⊔ mH0]) := by
      ext ω; by_cases hω : ω ∈ B₀ <;> simp [hω]
    rw [hmul_eq]
    exact integrable_condExp.indicator (hmH0 _ hB₀)
  have h_tower_F : μ[(B₀ ∩ B₁).indicator (fun _ ↦ (1 : ℝ)) | mF] =ᵐ[μ]
      μ[B₀.indicator (fun _ ↦ (1 : ℝ)) *
        μ[B₁.indicator (fun _ ↦ (1 : ℝ)) | mG ⊔ mH0] | mF] := by
    have htm := (condExp_condExp_of_le (m₁ := mF) (m₂ := mF ⊔ mH0) (m₀ := mΩ)
      le_sup_left (sup_le hmF hmH0) (μ := μ)
      (f := (B₀ ∩ B₁).indicator (fun _ ↦ (1 : ℝ)))).symm
    refine htm.trans (condExp_congr_ae ?_)
    rw [h1_ind]
    exact (condExp_mul_of_aestronglyMeasurable_left
      ((hsm0.mono (sup_le (hmGF.trans le_sup_left) le_sup_right)).aestronglyMeasurable)
      hint01 hint1).trans (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl (hdrop1 B₁ hB₁))
  have h_drop_FG :
      μ[B₀.indicator (fun _ ↦ (1 : ℝ)) *
        μ[B₁.indicator (fun _ ↦ (1 : ℝ)) | mG ⊔ mH0] | mF] =ᵐ[μ]
      μ[B₀.indicator (fun _ ↦ (1 : ℝ)) *
        μ[B₁.indicator (fun _ ↦ (1 : ℝ)) | mG ⊔ mH0] | mG] :=
    condExp_eq_of_integrable_drop hmGF hmF (sup_le hmG hmH0)
      (drop_info_sup_left hmGF hmF hmH0 hdrop0) hf_sm hf_int
  have h_tower_G :
      μ[B₀.indicator (fun _ ↦ (1 : ℝ)) *
        μ[B₁.indicator (fun _ ↦ (1 : ℝ)) | mG ⊔ mH0] | mG] =ᵐ[μ]
      μ[(B₀ ∩ B₁).indicator (fun _ ↦ (1 : ℝ)) | mG] := by
    have htm := condExp_condExp_of_le (m₁ := mG) (m₂ := mG ⊔ mH0) (m₀ := mΩ)
      le_sup_left (sup_le hmG hmH0) (μ := μ)
      (f := (B₀ ∩ B₁).indicator (fun _ ↦ (1 : ℝ)))
    refine (condExp_congr_ae ?_).trans htm
    rw [h1_ind]
    exact (condExp_mul_of_aestronglyMeasurable_left
      hsm0.aestronglyMeasurable hint01 hint1).symm
  exact h_tower_F.trans (h_drop_FG.trans h_tower_G)

private lemma exists_measurable_trim_rnDeriv_density {α β : Type*}
    [mα : MeasurableSpace α] [m₁ : MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β]
    (κ_B κ_sub : ProbabilityTheory.Kernel α β) [IsFiniteKernel κ_sub]
    (hle : ∀ a, κ_B a ≤ κ_sub a) :
    ∃ g : α × β → ℝ≥0∞,
      Measurable g ∧
      (∀ p, g p ≤ 1) ∧
      ∀ a S, MeasurableSet S →
        ∫⁻ b in S, g (a, b) ∂(κ_sub a) = κ_B a S := by
  let _ : IsFiniteKernel κ_B := isFiniteKernel_of_le (ν := κ_sub) hle
  let d : α → β → ℝ≥0∞ := ProbabilityTheory.Kernel.rnDeriv κ_B κ_sub
  let g : α × β → ℝ≥0∞ := fun p ↦ min (d p.1 p.2) 1
  have hd_m : Measurable (fun p : α × β ↦ d p.1 p.2) :=
    ProbabilityTheory.Kernel.measurable_rnDeriv κ_B κ_sub
  refine ⟨g, hd_m.min measurable_const, fun p ↦ min_le_right _ _, fun a S hS ↦ ?_⟩
  have h_ac : κ_B a ≪ κ_sub a := Measure.absolutelyContinuous_of_le (hle a)
  have h_ae_le : d a ≤ᵐ[κ_sub a] 1 :=
    (ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ_B) (η := κ_sub)).le.trans
      (Measure.rnDeriv_le_one_of_le (hle a))
  have h_min_ae : (fun b ↦ g (a, b)) =ᵐ[κ_sub a] d a := by
    filter_upwards [h_ae_le] with b hb
    exact min_eq_left hb
  rw [setLIntegral_congr_fun_ae hS (h_min_ae.mono fun _ hx _ ↦ hx),
    ProbabilityTheory.Kernel.setLIntegral_rnDeriv h_ac hS]

private lemma exists_stronglyMeasurable_prod_condExp_indicator {α β : Type*}
    {m₁ : MeasurableSpace β} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (hm₁ : m₁ ≤ mβ) (hcg₁ : @MeasurableSpace.CountablyGenerated β m₁)
    (κ : ProbabilityTheory.Kernel α β) [IsFiniteKernel κ]
    {B : Set β} (hB : MeasurableSet[mβ] B) :
    ∃ f : α × β → ℝ,
      StronglyMeasurable[mα.prod m₁] f ∧
      (∀ p, 0 ≤ f p ∧ f p ≤ 1) ∧
      ∀ a : α, (fun b ↦ f (a, b)) =ᵐ[κ a]
        (κ a)[B.indicator (fun _ ↦ (1 : ℝ)) | m₁] := by
  let κ_sub : @ProbabilityTheory.Kernel α β mα m₁ :=
    @ProbabilityTheory.Kernel.mk α β mα m₁
      (fun a ↦ Measure.trim (m := m₁) (m0 := mβ) (κ a) hm₁)
      (@Measure.measurable_of_measurable_coe β α m₁ mα _ fun S hS ↦ by
        simp_rw [trim_measurableSet_eq hm₁ hS]
        exact κ.measurable_coe (hm₁ _ hS))
  let κ_B : @ProbabilityTheory.Kernel α β mα m₁ :=
    @ProbabilityTheory.Kernel.mk α β mα m₁
      (fun a ↦ Measure.trim (m := m₁) (m0 := mβ) ((κ a).restrict B) hm₁)
      (@Measure.measurable_of_measurable_coe β α m₁ mα _ fun S hS ↦ by
        simp_rw [trim_measurableSet_eq hm₁ hS, Measure.restrict_apply (hm₁ _ hS)]
        exact κ.measurable_coe ((hm₁ _ hS).inter hB))
  have hfin_sub : @ProbabilityTheory.IsFiniteKernel α β mα m₁ κ_sub :=
    ⟨κ.bound, κ.bound_lt_top, fun a ↦ by
      change (Measure.trim (m := m₁) (m0 := mβ) (κ a) hm₁) univ ≤ κ.bound
      rw [trim_measurableSet_eq hm₁ (@MeasurableSet.univ _ m₁)]
      exact κ.measure_le_bound a univ⟩
  have hle : ∀ a, κ_B a ≤ κ_sub a := fun a ↦
    (@Measure.le_iff _ m₁ (κ_B a) (κ_sub a)).2 fun S hS ↦ by
      change (Measure.trim (m := m₁) (m0 := mβ) ((κ a).restrict B) hm₁) S ≤
        (Measure.trim (m := m₁) (m0 := mβ) (κ a) hm₁) S
      rw [trim_measurableSet_eq hm₁ hS, trim_measurableSet_eq hm₁ hS,
        Measure.restrict_apply (hm₁ _ hS)]
      exact measure_mono inter_subset_left
  obtain ⟨g, hg_m, hg_le, hg_int⟩ :=
    @exists_measurable_trim_rnDeriv_density α β mα m₁ hcg₁ κ_B κ_sub hfin_sub hle
  let f : α × β → ℝ := fun p ↦ (g p).toReal
  have hf_m : @Measurable (α × β) ℝ (mα.prod m₁) _ f := ENNReal.measurable_toReal.comp hg_m
  refine ⟨f, hf_m.stronglyMeasurable, fun p ↦ ⟨ENNReal.toReal_nonneg, ?_⟩, fun a ↦ ?_⟩
  · exact (ENNReal.toReal_mono ENNReal.one_ne_top (hg_le p)).trans_eq ENNReal.toReal_one
  · have hf_a_sm : StronglyMeasurable[m₁] (fun b ↦ f (a, b)) :=
      hf_m.stronglyMeasurable.comp_measurable (@measurable_prodMk_left α β mα m₁ a)
    have hf_a_int : Integrable (fun b ↦ f (a, b)) (κ a) :=
      Integrable.of_bound (hf_a_sm.mono hm₁).aestronglyMeasurable 1 <| .of_forall fun b ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top (hg_le (a, b))).trans_eq ENNReal.toReal_one
    have h1B_int : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) (κ a) :=
      (integrable_const (1 : ℝ)).indicator hB
    refine ae_eq_condExp_of_forall_setIntegral_eq hm₁ h1B_int
      (fun _ _ _ ↦ hf_a_int.integrableOn) (fun S hS _ ↦ ?_)
      hf_a_sm.aestronglyMeasurable
    have hg_a_m1 : Measurable[m₁] (fun b ↦ g (a, b)) :=
      hg_m.comp (@measurable_prodMk_left α β mα m₁ a)
    have hg_lt : ∀ b, g (a, b) < ∞ := fun b ↦ (hg_le (a, b)).trans_lt ENNReal.one_lt_top
    have h_lhs : ∫ b in S, f (a, b) ∂(κ a) = (∫⁻ b in S, g (a, b) ∂(κ a)).toReal := by
      change ∫ b in S, (g (a, b)).toReal ∂(κ a) = _
      exact integral_toReal (hg_a_m1.mono hm₁ le_rfl).aemeasurable (.of_forall hg_lt)
    have h_trim_eq : ∫⁻ b in S, g (a, b) ∂(κ a) = κ a (S ∩ B) := by
      rw [← setLIntegral_trim hm₁ hg_a_m1 hS]
      change ∫⁻ b in S, g (a, b) ∂(κ_sub a) = _
      rw [hg_int a S hS]
      change (Measure.trim (m := m₁) (m0 := mβ) ((κ a).restrict B) hm₁) S = κ a (S ∩ B)
      rw [trim_measurableSet_eq hm₁ hS, Measure.restrict_apply (hm₁ _ hS)]
    have h_rhs : ∫ b in S, B.indicator (fun _ ↦ (1 : ℝ)) b ∂(κ a) = (κ a (S ∩ B)).toReal := by
      rw [setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Set.inter_comm]
    rw [h_lhs, h_trim_eq, h_rhs]

private lemma condExp_compProd_drop_iff_ae_condKernel_drop {α β : Type*}
    {m₁ m₂ : MeasurableSpace β} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {ρ : Measure (α × β)} [IsFiniteMeasure ρ]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mβ) (hcg₁ : @MeasurableSpace.CountablyGenerated β m₁)
    (hcg₂ : @MeasurableSpace.CountablyGenerated β m₂) {B : Set β} (hB : MeasurableSet[mβ] B) :
    ρ[(Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | mα.prod m₂] =ᵐ[ρ]
        ρ[(Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | mα.prod m₁] ↔
      ∀ᵐ a ∂ρ.fst,
        (ρ.condKernel a)[B.indicator (fun _ ↦ (1 : ℝ)) | m₂] =ᵐ[ρ.condKernel a]
          (ρ.condKernel a)[B.indicator (fun _ ↦ (1 : ℝ)) | m₁] := by
  have hm₁ : m₁ ≤ mβ := hm₁₂.trans hm₂
  have hmM₁ : mα.prod m₁ ≤ mα.prod mβ := MeasurableSpace.prod_mono le_rfl hm₁
  have hmM₂ : mα.prod m₂ ≤ mα.prod mβ := MeasurableSpace.prod_mono le_rfl hm₂
  have h1B_ρ : Integrable ((Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) ρ :=
    (integrable_const (1 : ℝ)).indicator (measurable_snd hB)
  constructor
  · intro hdrop
    let g₁ : α × β → ℝ := ρ[(Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | mα.prod m₁]
    have hg1_sm : StronglyMeasurable[mα.prod m₁] g₁ := stronglyMeasurable_condExp
    have hg1_int : Integrable g₁ ρ := integrable_condExp
    have hg1_ae_int : ∀ᵐ a ∂ρ.fst, Integrable (fun b ↦ g₁ (a, b)) (ρ.condKernel a) :=
      hg1_int.condKernel_ae
    obtain ⟨C, hC_count, hC_pi, hunivC, hC_gen⟩ :=
      @MeasurableSpace.exists_countable_isPiSystem_generateFrom β m₂ hcg₂
    have hC_ae : ∀ S ∈ C, ∀ᵐ a ∂ρ.fst,
        ∫ b in S, g₁ (a, b) ∂(ρ.condKernel a) =
          ∫ b in S, B.indicator (fun _ ↦ (1 : ℝ)) b ∂(ρ.condKernel a) := by
      intro S hS
      have hSm2 : MeasurableSet[m₂] S := hC_gen ▸ MeasurableSpace.measurableSet_generateFrom hS
      have hSm : MeasurableSet[mβ] S := hm₂ _ hSm2
      let φS : α × β → ℝ := (univ ×ˢ S).indicator g₁
      let ψS : α × β → ℝ := (univ ×ˢ S).indicator ((Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)))
      have hφ_int : Integrable φS ρ := hg1_int.indicator (MeasurableSet.univ.prod hSm)
      have hψ_int : Integrable ψS ρ := h1B_ρ.indicator (MeasurableSet.univ.prod hSm)
      have hL_int : Integrable (fun a ↦ ∫ b in S, g₁ (a, b) ∂(ρ.condKernel a)) ρ.fst := by
        have hEq : (fun a ↦ ∫ b in S, g₁ (a, b) ∂(ρ.condKernel a)) =
            fun a ↦ ∫ b, φS (a, b) ∂(ρ.condKernel a) := by
          ext a; simp only [φS]; rw [← integral_indicator hSm]
          congr 1; ext b; by_cases hb : b ∈ S <;> simp [hb]
        rw [hEq]
        exact hφ_int.integral_condKernel
      have hR_int : Integrable
          (fun a ↦ ∫ b in S, B.indicator (fun _ ↦ (1 : ℝ)) b ∂(ρ.condKernel a)) ρ.fst := by
        have hEq : (fun a ↦ ∫ b in S, B.indicator (fun _ ↦ (1 : ℝ)) b ∂(ρ.condKernel a)) =
            fun a ↦ ∫ b, ψS (a, b) ∂(ρ.condKernel a) := by
          ext a; simp only [ψS]; rw [← integral_indicator hSm]
          congr 1; ext b
          by_cases hb : b ∈ S <;> by_cases hBb : b ∈ B <;> simp [hb, hBb]
        rw [hEq]
        exact hψ_int.integral_condKernel
      refine hL_int.ae_eq_of_forall_setIntegral_eq _ _ hR_int fun A hA _ ↦ ?_
      have hAS_M2 : MeasurableSet[mα.prod m₂] (A ×ˢ S) := hA.prod hSm2
      have hLHS := Measure.setIntegral_condKernel hA hSm hg1_int.integrableOn
      have hRHS := Measure.setIntegral_condKernel
        (f := (Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) hA hSm h1B_ρ.integrableOn
      change ∫ b in A, ∫ ω in S, g₁ (b, ω) ∂(ρ.condKernel b) ∂ρ.fst =
        ∫ x in A ×ˢ S, g₁ x ∂ρ at hLHS
      rw [hLHS, setIntegral_congr_ae (hmM₂ _ hAS_M2) (hdrop.symm.mono fun _ hx _ ↦ hx),
        setIntegral_condExp hmM₂ h1B_ρ hAS_M2]
      exact hRHS.symm
    have hC_all : ∀ᵐ a ∂ρ.fst, ∀ S ∈ C,
        ∫ b in S, g₁ (a, b) ∂(ρ.condKernel a) =
          ∫ b in S, B.indicator (fun _ ↦ (1 : ℝ)) b ∂(ρ.condKernel a) :=
      (ae_ball_iff hC_count).2 hC_ae
    filter_upwards [hg1_ae_int, hC_all] with a ha_int ha_eq
    have ha_1B : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) (ρ.condKernel a) :=
      (integrable_const (1 : ℝ)).indicator hB
    have ha_all : ∀ S : Set β, MeasurableSet[m₂] S →
        ∫ b in S, g₁ (a, b) ∂(ρ.condKernel a) =
          ∫ b in S, B.indicator (fun _ ↦ (1 : ℝ)) b ∂(ρ.condKernel a) := by
      refine MeasurableSpace.induction_on_inter
        (C := fun S _ ↦ ∫ b in S, g₁ (a, b) ∂(ρ.condKernel a) =
          ∫ b in S, B.indicator (fun _ ↦ (1 : ℝ)) b ∂(ρ.condKernel a))
        hC_gen hC_pi (by simp) ha_eq (fun S hSm hS ↦ ?_) (fun S hdisj hSm hS ↦ ?_)
      · have hSm' : MeasurableSet[mβ] S := hm₂ _ (hC_gen.symm ▸ hSm)
        have ha1 := integral_add_compl hSm' ha_int
        have ha2 := integral_add_compl hSm' ha_1B
        have huniv : ∫ b, g₁ (a, b) ∂(ρ.condKernel a) =
            ∫ b, B.indicator (fun _ ↦ (1 : ℝ)) b ∂(ρ.condKernel a) := by
          have h_un := ha_eq univ hunivC
          simpa only [Measure.restrict_univ] using h_un
        linarith
      · have hSm' : ∀ k, MeasurableSet[mβ] (S k) := fun k ↦ hm₂ _ (hC_gen.symm ▸ hSm k)
        have h1 := hasSum_integral_iUnion hSm' hdisj ha_int.integrableOn
        have h2 := hasSum_integral_iUnion hSm' hdisj ha_1B.integrableOn
        exact h1.unique ((funext hS : (fun k ↦ ∫ b in S k, g₁ (a, b) ∂(ρ.condKernel a)) =
          fun k ↦ ∫ b in S k, B.indicator (fun _ ↦ (1 : ℝ)) b ∂(ρ.condKernel a)) ▸ h2)
    have hg1a_sm1 : StronglyMeasurable[m₁] (fun b ↦ g₁ (a, b)) :=
      hg1_sm.comp_measurable (@measurable_prodMk_left α β mα m₁ a)
    have hg1a_ce1 : (fun b ↦ g₁ (a, b)) =ᵐ[ρ.condKernel a]
        (ρ.condKernel a)[B.indicator (fun _ ↦ (1 : ℝ)) | m₁] :=
      ae_eq_condExp_of_forall_setIntegral_eq hm₁ ha_1B (fun _ _ _ ↦ ha_int.integrableOn)
        (fun S hS _ ↦ ha_all S (hm₁₂ _ hS)) hg1a_sm1.aestronglyMeasurable
    have hg1a_ce2 : (fun b ↦ g₁ (a, b)) =ᵐ[ρ.condKernel a]
        (ρ.condKernel a)[B.indicator (fun _ ↦ (1 : ℝ)) | m₂] :=
      ae_eq_condExp_of_forall_setIntegral_eq hm₂ ha_1B (fun _ _ _ ↦ ha_int.integrableOn)
        (fun S hS _ ↦ ha_all S hS) (hg1a_sm1.mono hm₁₂).aestronglyMeasurable
    exact hg1a_ce2.symm.trans hg1a_ce1
  · intro hae
    obtain ⟨f, hf_sm, hf_bdd, hf_ae⟩ :=
      exists_stronglyMeasurable_prod_condExp_indicator hm₁ hcg₁ ρ.condKernel hB
    have hf_int : Integrable f ρ :=
      Integrable.of_bound (hf_sm.mono hmM₁).aestronglyMeasurable 1 <| .of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bdd p).1]
        exact (hf_bdd p).2
    have hf_rect : ∀ A : Set α, MeasurableSet[mα] A → ∀ T : Set β, MeasurableSet[m₂] T →
        ∫ z in A ×ˢ T, f z ∂ρ =
          ∫ z in A ×ˢ T, (Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) z ∂ρ := by
      intro A hA T hT
      have hTm : MeasurableSet[mβ] T := hm₂ _ hT
      rw [← Measure.setIntegral_condKernel hA hTm hf_int.integrableOn,
        ← Measure.setIntegral_condKernel hA hTm h1B_ρ.integrableOn]
      refine setIntegral_congr_ae hA ?_
      filter_upwards [hae] with a ha_drop _
      have ha_1B : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) (ρ.condKernel a) :=
        (integrable_const (1 : ℝ)).indicator hB
      have h_eq : (fun b ↦ f (a, b)) =ᵐ[ρ.condKernel a]
          (ρ.condKernel a)[B.indicator (fun _ ↦ (1 : ℝ)) | m₂] :=
        (hf_ae a).trans ha_drop.symm
      change ∫ ω in T, f (a, ω) ∂(ρ.condKernel a) =
        ∫ ω in T, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂(ρ.condKernel a)
      rw [setIntegral_congr_ae hTm (h_eq.mono fun _ hx _ ↦ hx),
        setIntegral_condExp hm₂ ha_1B hT]
    have hgen_prod : mα.prod m₂ = MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) {s | MeasurableSet[mα] s} {t | MeasurableSet[m₂] t}) :=
      (@generateFrom_prod α β mα m₂).symm
    have hpi_prod : IsPiSystem
        (Set.image2 (· ×ˢ ·) {s | MeasurableSet[mα] s} {t | MeasurableSet[m₂] t}) :=
      @isPiSystem_prod α β mα m₂
    have hf_all : ∀ S : Set (α × β), MeasurableSet[mα.prod m₂] S →
        ∫ z in S, f z ∂ρ =
          ∫ z in S, (Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) z ∂ρ := by
      refine MeasurableSpace.induction_on_inter
        (C := fun S _ ↦ ∫ z in S, f z ∂ρ =
          ∫ z in S, (Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) z ∂ρ)
        hgen_prod hpi_prod (by simp)
        (fun _ ⟨A, hA, T, hT, hEq⟩ ↦ hEq ▸ hf_rect A hA T hT) (fun S hSm hS ↦ ?_)
        (fun S hdisj hSm hS ↦ ?_)
      · have hSm' : MeasurableSet[mα.prod mβ] S := hmM₂ _ (hgen_prod.symm ▸ hSm)
        have ha1 := integral_add_compl hSm' hf_int
        have ha2 := integral_add_compl hSm' h1B_ρ
        have huniv : ∫ z, f z ∂ρ =
            ∫ z, (Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) z ∂ρ := by
          simpa only [univ_prod_univ, Measure.restrict_univ] using
            hf_rect univ MeasurableSet.univ univ (@MeasurableSet.univ _ m₂)
        linarith
      · have hSm' : ∀ k, MeasurableSet[mα.prod mβ] (S k) :=
          fun k ↦ hmM₂ _ (hgen_prod.symm ▸ hSm k)
        have h1 := hasSum_integral_iUnion hSm' hdisj hf_int.integrableOn
        have h2 := hasSum_integral_iUnion hSm' hdisj h1B_ρ.integrableOn
        exact h1.unique ((funext hS : (fun k ↦ ∫ z in S k, f z ∂ρ) =
          fun k ↦ ∫ z in S k, (Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) z ∂ρ) ▸ h2)
    have hf_ce2 : f =ᵐ[ρ] ρ[(Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | mα.prod m₂] :=
      ae_eq_condExp_of_forall_setIntegral_eq hmM₂ h1B_ρ (fun _ _ _ ↦ hf_int.integrableOn)
        (fun S hS _ ↦ hf_all S hS)
        (hf_sm.mono (MeasurableSpace.prod_mono le_rfl hm₁₂)).aestronglyMeasurable
    have hf_ce1 : f =ᵐ[ρ] ρ[(Prod.snd ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | mα.prod m₁] :=
      ae_eq_condExp_of_forall_setIntegral_eq hmM₁ h1B_ρ (fun _ _ _ ↦ hf_int.integrableOn)
        (fun S hS _ ↦ hf_all S (MeasurableSpace.prod_mono le_rfl hm₁₂ _ hS))
        hf_sm.aestronglyMeasurable
    exact hf_ce2.symm.trans hf_ce1

end DisintegrationHelpers

section HeadTailDisintegration

private lemma condExp_comp_equiv {Ω₁ Ω₂ : Type*} {m : MeasurableSpace Ω₂}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    (e : Ω₁ ≃ᵐ Ω₂) {μ : Measure Ω₁} [IsFiniteMeasure μ]
    (hm : m ≤ m₂) {S : Set Ω₂} (hS : MeasurableSet[m₂] S) :
    (fun ω ↦ (μ.map e)[S.indicator (fun _ ↦ (1 : ℝ)) | m] (e ω)) =ᵐ[μ]
      μ[(e ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) | m.comap e] := by
  have hm_comap : m.comap e ≤ m₁ := (MeasurableSpace.comap_mono hm).trans e.measurable.comap_le
  let g : Ω₂ → ℝ := (μ.map e)[S.indicator (fun _ ↦ (1 : ℝ)) | m]
  have hg_sm : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  have hge_sm : StronglyMeasurable[m.comap e] (g ∘ e) :=
    hg_sm.comp_measurable (comap_measurable e)
  have h_ind_eq : (e ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) = S.indicator (fun _ ↦ (1 : ℝ)) ∘ e := by
    ext ω; by_cases hω : e ω ∈ S <;> simp [Set.mem_preimage, hω]
  have h_int1 : Integrable ((e ⁻¹' S).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (e.measurable hS)
  have h_int_g : Integrable (g ∘ e) μ :=
    (integrable_map_measure (hg_sm.mono hm).aestronglyMeasurable
      e.measurable.aemeasurable).mp (integrable_condExp : Integrable g (μ.map e))
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_comap h_int1
    (fun _ _ _ ↦ h_int_g.integrableOn) (fun _ ⟨A, hA, hEq⟩ _ ↦ ?_)
    hge_sm.aestronglyMeasurable
  subst hEq
  have hAm : MeasurableSet[m₂] A := hm _ hA
  have h1 : ∫ ω in e ⁻¹' A, g (e ω) ∂μ = ∫ y in A, g y ∂(μ.map e) :=
    (setIntegral_map hAm (hg_sm.mono hm).aestronglyMeasurable e.measurable.aemeasurable).symm
  have h_intS : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) (μ.map e) :=
    (integrable_const (1 : ℝ)).indicator hS
  have h2 : ∫ y in A, g y ∂(μ.map e) = ∫ y in A, S.indicator (fun _ ↦ (1 : ℝ)) y ∂(μ.map e) :=
    setIntegral_condExp hm h_intS hA
  have h3 : ∫ y in A, S.indicator (fun _ ↦ (1 : ℝ)) y ∂(μ.map e) =
      ∫ ω in e ⁻¹' A, (e ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    rw [setIntegral_map hAm (stronglyMeasurable_const.indicator hS).aestronglyMeasurable
      e.measurable.aemeasurable]
    refine setIntegral_congr_fun (e.measurable hAm) fun ω _ ↦ ?_
    exact (congrFun h_ind_eq ω).symm
  exact h1.trans (h2.trans h3)

private lemma condIndep_map_equiv_iff {Ω₁ Ω₂ : Type*} {mG mF mH : MeasurableSpace Ω₂}
    [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂]
    (e : Ω₁ ≃ᵐ Ω₂) {μ : Measure Ω₁} [IsFiniteMeasure μ]
    (hmG : mG ≤ m₂) (hmF : mF ≤ m₂) (hmH : mH ≤ m₂) :
    ProbabilityTheory.CondIndep (mG.comap e) (mF.comap e) (mH.comap e)
        ((MeasurableSpace.comap_mono hmG).trans e.measurable.comap_le) μ ↔
      ProbabilityTheory.CondIndep mG mF mH hmG (μ.map e) := by
  have hmG1 : mG.comap e ≤ m₁ := (MeasurableSpace.comap_mono hmG).trans e.measurable.comap_le
  have hmF1 : mF.comap e ≤ m₁ := (MeasurableSpace.comap_mono hmF).trans e.measurable.comap_le
  have hmH1 : mH.comap e ≤ m₁ := (MeasurableSpace.comap_mono hmH).trans e.measurable.comap_le
  constructor
  · intro hCI
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hmF hmG hmH fun H hH ↦ ?_
    have hdrop := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hmF1 hmG1 hmH1 hCI ⟨H, hH, rfl⟩
    rw [← MeasurableSpace.comap_sup] at hdrop
    have h_ae :
        (fun ω ↦ (μ.map e)[H.indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG] (e ω)) =ᵐ[μ]
          (fun ω ↦ (μ.map e)[H.indicator (fun _ ↦ (1 : ℝ)) | mG] (e ω)) :=
      (condExp_comp_equiv e (sup_le hmF hmG) (hmH _ hH)).trans
        (hdrop.trans (condExp_comp_equiv e hmG (hmH _ hH)).symm)
    exact (ae_map_iff e.measurable.aemeasurable (measurableSet_eq_fun
      (stronglyMeasurable_condExp.mono (sup_le hmF hmG)).measurable
      (stronglyMeasurable_condExp.mono hmG).measurable)).2 h_ae
  · intro hCI
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hmF1 hmG1 hmH1 ?_
    rintro _ ⟨H, hH, rfl⟩
    have hdrop := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hmF hmG hmH hCI hH
    have h_ae :
        (fun ω ↦ (μ.map e)[H.indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG] (e ω)) =ᵐ[μ]
          (fun ω ↦ (μ.map e)[H.indicator (fun _ ↦ (1 : ℝ)) | mG] (e ω)) :=
      ae_of_ae_map e.measurable.aemeasurable hdrop
    rw [← MeasurableSpace.comap_sup]
    exact (condExp_comp_equiv e (sup_le hmF hmG) (hmH _ hH)).symm.trans
      (h_ae.trans (condExp_comp_equiv e hmG (hmH _ hH)))

@[instance_reducible]
private def pairHeadX0Meas {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace ((X 0 × X 0) × ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))) :=
  (inferInstance : MeasurableSpace (X 0)).comap (fun p ↦ p.1.1)

@[instance_reducible]
private def pairHeadY0Meas {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace ((X 0 × X 0) × ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))) :=
  (inferInstance : MeasurableSpace (X 0)).comap (fun p ↦ p.1.2)

@[instance_reducible]
private def pairTailXMeas {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace ((X 0 × X 0) × ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))) :=
  MeasurableSpace.pi.comap (fun p ↦ p.2.1)

@[instance_reducible]
private def pairTailYMeas {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace ((X 0 × X 0) × ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))) :=
  MeasurableSpace.pi.comap (fun p ↦ p.2.2)

@[instance_reducible]
private def pairTailXMeasF {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)]
    (j : Fin n) :
    MeasurableSpace ((X 0 × X 0) × ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))) :=
  (coordFiltration (fun u ↦ X u.succ) j).comap (fun p ↦ p.2.1)

@[instance_reducible]
private def pairTailYMeasF {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)]
    (j : Fin n) :
    MeasurableSpace ((X 0 × X 0) × ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))) :=
  (coordFiltration (fun u ↦ X u.succ) j).comap (fun p ↦ p.2.2)

private lemma pairHeadX0Meas_le {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    pairHeadX0Meas X ≤ (inferInstance : MeasurableSpace _) := by
  unfold pairHeadX0Meas
  exact (by fun_prop : Measurable fun p : (X 0 × X 0) ×
    ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) ↦ p.1.1).comap_le

private lemma pairHeadY0Meas_le {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    pairHeadY0Meas X ≤ (inferInstance : MeasurableSpace _) := by
  unfold pairHeadY0Meas
  exact (by fun_prop : Measurable fun p : (X 0 × X 0) ×
    ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) ↦ p.1.2).comap_le

private lemma pairTailXMeas_le {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    pairTailXMeas X ≤ (inferInstance : MeasurableSpace _) := by
  unfold pairTailXMeas
  exact (by fun_prop : Measurable fun p : (X 0 × X 0) ×
    ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) ↦ p.2.1).comap_le

private lemma pairTailYMeas_le {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    pairTailYMeas X ≤ (inferInstance : MeasurableSpace _) := by
  unfold pairTailYMeas
  exact (by fun_prop : Measurable fun p : (X 0 × X 0) ×
    ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) ↦ p.2.2).comap_le

private lemma pairTailXMeasF_le {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)]
    (j : Fin n) : pairTailXMeasF X j ≤ pairTailXMeas X :=
  MeasurableSpace.comap_mono (coordFiltration_le j)

private lemma pairTailYMeasF_le {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)]
    (j : Fin n) : pairTailYMeasF X j ≤ pairTailYMeas X :=
  MeasurableSpace.comap_mono (coordFiltration_le j)

private lemma pairHeadX0Meas_sup_Y0 {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    pairHeadX0Meas X ⊔ pairHeadY0Meas X =
      (inferInstance : MeasurableSpace (X 0 × X 0)).comap Prod.fst := by
  unfold pairHeadX0Meas pairHeadY0Meas
  rw [show (inferInstance : MeasurableSpace (X 0 × X 0)) =
      (inferInstance : MeasurableSpace (X 0)).prod inferInstance from rfl,
    MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_comp]
  rfl

private lemma ae_fst_condKernel_eq_iff_condIndep_zero {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ : Measure (∀ i, X i)}
    [IsFiniteMeasure π] [IsFiniteMeasure μ] (hfst : π.fst = μ) :
    ProbabilityTheory.CondIndep (pairHeadX0Meas X) (pairHeadX0Meas X ⊔ pairTailXMeas X)
        (pairHeadY0Meas X) (pairHeadX0Meas_le X) (π.map (pairHeadTailEquiv X)) ↔
      ∀ᵐ w ∂((π.map (pairHeadTailEquiv X)).fst),
        ((π.map (pairHeadTailEquiv X)).condKernel w).fst =
          (μ.map (headTailEquiv X)).condKernel w.1 := by
  let T := ∀ j : Fin n, X j.succ
  let Ωρ := (X 0 × X 0) × ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))
  let ρ := π.map (pairHeadTailEquiv X)
  let μht := μ.map (headTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure μht := Measure.isFiniteMeasure_map _ _
  have hmX0 := pairHeadX0Meas_le X
  have hmY0 := pairHeadY0Meas_le X
  have hmXtail := pairTailXMeas_le X
  have hmXY0 := pairHeadX0Meas_sup_Y0 X
  have hm_x : Measurable (fun p : Ωρ ↦ (p.1.1, p.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hm_x0 : Measurable (fun p : Ωρ ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hmap_x : ρ.map (fun p : Ωρ ↦ (p.1.1, p.2.1)) = μht := by
    change (π.map (pairHeadTailEquiv X)).map (fun p : Ωρ ↦ (p.1.1, p.2.1)) = μ.map (headTailEquiv X)
    rw [Measure.map_map hm_x (pairHeadTailEquiv X).measurable]
    have hcomp : (fun p : Ωρ ↦ (p.1.1, p.2.1)) ∘ ⇑(pairHeadTailEquiv X) =
        ⇑(headTailEquiv X) ∘ Prod.fst := by
      ext p <;> rfl
    rw [hcomp, ← Measure.map_map (headTailEquiv X).measurable measurable_fst]
    change Measure.map (headTailEquiv X) π.fst = Measure.map (headTailEquiv X) μ
    rw [hfst]
  have hmap_x0 : ρ.map (fun p : Ωρ ↦ p.1.1) = μht.fst := by
    have hcomp0 : (fun p : Ωρ ↦ p.1.1) = Prod.fst ∘ (fun p : Ωρ ↦ (p.1.1, p.2.1)) := rfl
    rw [hcomp0, ← Measure.map_map measurable_fst hm_x, hmap_x, Measure.fst]
  have hce_S (S : Set T) (hS : MeasurableSet S) :
      (fun p : Ωρ ↦ (μht.condKernel p.1.1 S).toReal) =ᵐ[ρ]
          ρ[((fun p : Ωρ ↦ p.2.1) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) | pairHeadX0Meas X] ∧
        (fun p : Ωρ ↦ ((ρ.condKernel p.1).fst S).toReal) =ᵐ[ρ]
          ρ[((fun p : Ωρ ↦ p.2.1) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
            pairHeadX0Meas X ⊔ pairHeadY0Meas X] := by
    let f₁ : X 0 → ℝ := fun x₀ ↦ (μht.condKernel x₀ S).toReal
    have hf1_m : Measurable f₁ := ENNReal.measurable_toReal.comp (Kernel.measurable_coe _ hS)
    have hf1_int : Integrable (fun p : Ωρ ↦ f₁ p.1.1) ρ :=
      Integrable.of_bound (hf1_m.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable 1
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one)
    have hf1_ce : (fun p : Ωρ ↦ f₁ p.1.1) =ᵐ[ρ]
        ρ[((fun p : Ωρ ↦ p.2.1) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) | pairHeadX0Meas X] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hmX0
        ((integrable_const (1 : ℝ)).indicator ((measurable_fst.comp measurable_snd) hS))
        (fun _ _ _ ↦ hf1_int.integrableOn) (fun _ ⟨A, hA, hEq⟩ _ ↦ ?_)
        (hf1_m.stronglyMeasurable.comp_measurable (comap_measurable _)).aestronglyMeasurable
      subst hEq
      have h1 : ∫ p in (fun p : Ωρ ↦ p.1.1) ⁻¹' A, f₁ p.1.1 ∂ρ =
          ∫ x₀ in A, f₁ x₀ ∂μht.fst := by
        rw [← hmap_x0]
        exact (setIntegral_map hA hf1_m.aestronglyMeasurable hm_x0.aemeasurable).symm
      have h2 : ∫ x₀ in A, f₁ x₀ ∂μht.fst = (∫⁻ x₀ in A, μht.condKernel x₀ S ∂μht.fst).toReal :=
        integral_toReal (μ := μht.fst.restrict A)
          (Kernel.measurable_coe μht.condKernel hS).aemeasurable
          (.of_forall fun _ ↦ (prob_le_one.trans_lt ENNReal.one_lt_top))
      have h3 : ∫⁻ x₀ in A, μht.condKernel x₀ S ∂μht.fst = μht (A ×ˢ S) := by
        rw [← Measure.setLIntegral_condKernel_eq_measure_prod hA hS]
      have h4 : μht (A ×ˢ S) = ρ (((fun p : Ωρ ↦ p.1.1) ⁻¹' A) ∩ ((fun p : Ωρ ↦ p.2.1) ⁻¹' S)) := by
        rw [← hmap_x, Measure.map_apply hm_x (hA.prod hS)]
        rfl
      have hpreS : MeasurableSet ((fun p : Ωρ ↦ p.2.1) ⁻¹' S) :=
        (measurable_fst.comp measurable_snd) hS
      rw [h1, h2, h3, h4, setIntegral_indicator hpreS,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    let f₂ : X 0 × X 0 → ℝ := fun w ↦ ((ρ.condKernel w).fst S).toReal
    have hf2_m : Measurable f₂ := by
      simp only [f₂, Measure.fst_apply hS]
      exact ENNReal.measurable_toReal.comp (Kernel.measurable_coe _ (measurable_fst hS))
    have hf2_int : Integrable (fun p : Ωρ ↦ f₂ p.1) ρ :=
      Integrable.of_bound (hf2_m.comp measurable_fst).aestronglyMeasurable 1
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top
            (prob_le_one (μ := (ρ.condKernel p.1).fst) (s := S))).trans_eq ENNReal.toReal_one)
    have hf2_ce : (fun p : Ωρ ↦ f₂ p.1) =ᵐ[ρ]
        ρ[((fun p : Ωρ ↦ p.2.1) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
          pairHeadX0Meas X ⊔ pairHeadY0Meas X] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (sup_le hmX0 hmY0)
        ((integrable_const (1 : ℝ)).indicator ((measurable_fst.comp measurable_snd) hS))
        (fun _ _ _ ↦ hf2_int.integrableOn) (fun _ hs _ ↦ ?_) ?_
      · rw [hmXY0] at hs
        obtain ⟨C, hC, rfl⟩ := hs
        have h1 : ∫ p in Prod.fst ⁻¹' C, f₂ p.1 ∂ρ = ∫ w in C, f₂ w ∂ρ.fst := by
          rw [Measure.fst]
          exact (setIntegral_map hC hf2_m.aestronglyMeasurable measurable_fst.aemeasurable).symm
        have h2 : ∫ w in C, f₂ w ∂ρ.fst =
            (∫⁻ w in C, ρ.condKernel w (Prod.fst ⁻¹' S) ∂ρ.fst).toReal := by
          simp only [f₂, Measure.fst_apply hS]
          exact integral_toReal (μ := ρ.fst.restrict C)
            (Kernel.measurable_coe ρ.condKernel (measurable_fst hS)).aemeasurable
            (.of_forall fun _ ↦ (prob_le_one.trans_lt ENNReal.one_lt_top))
        have h3 : ∫⁻ w in C, ρ.condKernel w (Prod.fst ⁻¹' S) ∂ρ.fst =
            ρ (C ×ˢ (Prod.fst ⁻¹' S)) :=
          Measure.setLIntegral_condKernel_eq_measure_prod hC (measurable_fst hS)
        have hpreS : MeasurableSet ((fun p : Ωρ ↦ p.2.1) ⁻¹' S) :=
          (measurable_fst.comp measurable_snd) hS
        rw [h1, h2, h3, setIntegral_indicator hpreS,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
        congr 2
      · rw [hmXY0]
        exact (hf2_m.stronglyMeasurable.comp_measurable (comap_measurable _)).aestronglyMeasurable
    exact ⟨hf1_ce, hf2_ce⟩
  have hS_iff (S : Set T) (hS : MeasurableSet S) :
      ρ[((fun p : Ωρ ↦ p.2.1) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
            pairHeadX0Meas X ⊔ pairHeadY0Meas X] =ᵐ[ρ]
          ρ[((fun p : Ωρ ↦ p.2.1) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) | pairHeadX0Meas X] ↔
        ∀ᵐ w ∂ρ.fst, (ρ.condKernel w).fst S = μht.condKernel w.1 S := by
    obtain ⟨hf1, hf2⟩ := hce_S S hS
    have hm1 : Measurable fun w : X 0 × X 0 ↦ (μht.condKernel w.1 S).toReal :=
      ENNReal.measurable_toReal.comp ((Kernel.measurable_coe _ hS).comp measurable_fst)
    have hm2 : Measurable fun w : X 0 × X 0 ↦ ((ρ.condKernel w).fst S).toReal := by
      simp only [Measure.fst_apply hS]
      exact ENNReal.measurable_toReal.comp (Kernel.measurable_coe _ (measurable_fst hS))
    constructor
    · intro hdrop
      have hae : (fun w : X 0 × X 0 ↦ ((ρ.condKernel w).fst S).toReal) =ᵐ[ρ.fst]
          fun w ↦ (μht.condKernel w.1 S).toReal := by
        rw [Measure.fst]
        exact (ae_map_iff (μ := ρ) measurable_fst.aemeasurable (measurableSet_eq_fun hm2 hm1)).2
          (hf2.trans (hdrop.trans hf1.symm))
      filter_upwards [hae] with w hw
      have h1 : (ρ.condKernel w).fst S ≠ ∞ := measure_ne_top _ _
      have h2 : μht.condKernel w.1 S ≠ ∞ := measure_ne_top _ _
      exact (ENNReal.toReal_eq_toReal_iff' h1 h2).1 hw
    · intro hae
      have haeR : (fun w : X 0 × X 0 ↦ ((ρ.condKernel w).fst S).toReal) =ᵐ[ρ.fst]
          fun w ↦ (μht.condKernel w.1 S).toReal := hae.mono fun _ hw ↦ congrArg ENNReal.toReal hw
      rw [Measure.fst] at haeR
      have hae_ρ : (fun p : Ωρ ↦ ((ρ.condKernel p.1).fst S).toReal) =ᵐ[ρ]
          fun p ↦ (μht.condKernel p.1.1 S).toReal :=
        (ae_map_iff (μ := ρ) measurable_fst.aemeasurable (measurableSet_eq_fun hm2 hm1)).1 haeR
      exact hf2.symm.trans (hae_ρ.trans hf1)
  constructor
  · intro hCI
    have hCI' : ProbabilityTheory.CondIndep (pairHeadX0Meas X) (pairHeadY0Meas X)
        (pairTailXMeas X) hmX0 ρ := by
      refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hmY0 hmX0 hmXtail ?_
      intro H hH
      exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
        hmY0 hmX0 (sup_le hmX0 hmXtail) hCI.symm
        ((le_sup_right : pairTailXMeas X ≤ pairHeadX0Meas X ⊔ pairTailXMeas X) H hH)
    obtain ⟨C, hC_cnt, hC_pi, _, hC_gen⟩ :=
      @MeasurableSpace.exists_countable_isPiSystem_generateFrom T MeasurableSpace.pi inferInstance
    have hC_ae : ∀ S ∈ C, ∀ᵐ w ∂ρ.fst, (ρ.condKernel w).fst S = μht.condKernel w.1 S := by
      intro S hS
      have hSm : MeasurableSet S := hC_gen ▸ MeasurableSpace.measurableSet_generateFrom hS
      rw [← hS_iff S hSm, sup_comm (pairHeadX0Meas X) (pairHeadY0Meas X)]
      exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
        hmY0 hmX0 hmXtail hCI' ⟨S, hSm, rfl⟩
    filter_upwards [(ae_ball_iff hC_cnt).2 hC_ae] with w hw
    exact ext_of_generate_finite C hC_gen hC_pi hw (by simp)
  · intro hae
    have hCI' : ProbabilityTheory.CondIndep (pairHeadX0Meas X) (pairHeadY0Meas X)
        (pairTailXMeas X) hmX0 ρ := by
      refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hmY0 hmX0 hmXtail ?_
      rintro _ ⟨S, hS, rfl⟩
      rw [sup_comm (pairHeadY0Meas X) (pairHeadX0Meas X)]
      exact (hS_iff S hS).2 (hae.mono fun _ hw ↦ congrArg (fun m : Measure T ↦ m S) hw)
    refine (drop_info_iff_condIndep le_sup_left (sup_le hmX0 hmXtail) hmX0 hmY0).1 ?_
    intro B hB
    rw [sup_comm (pairHeadX0Meas X) (pairTailXMeas X)]
    exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hmXtail hmX0 hmY0 hCI'.symm hB

private lemma condKernel_map_swap_pairHeadTailEquiv {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] :
    let ρ := π.map (pairHeadTailEquiv X)
    let ρs := (π.map Prod.swap).map (pairHeadTailEquiv X)
    ∀ᵐ w ∂ρ.fst, (ρ.condKernel w).map Prod.swap = ρs.condKernel w.swap := by
  intro ρ ρs
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure ρs := Measure.isFiniteMeasure_map _ _
  have hcomp : ((pairHeadTailEquiv X : _ → _) ∘ Prod.swap) =
      Prod.map Prod.swap Prod.swap ∘ pairHeadTailEquiv X := by
    ext p <;> rfl
  have hρs : ρs = ρ.map (Prod.map Prod.swap Prod.swap) := by
    rw [show ρs = (π.map Prod.swap).map (pairHeadTailEquiv X) from rfl,
      Measure.map_map (pairHeadTailEquiv X).measurable measurable_swap, hcomp,
      ← Measure.map_map (measurable_swap.prodMap measurable_swap) (pairHeadTailEquiv X).measurable]
  have hρs_fst : ρs.fst = ρ.fst.map Prod.swap := by
    rw [hρs, Measure.fst, Measure.fst, Measure.map_map measurable_fst
      (measurable_swap.prodMap measurable_swap), Measure.map_map measurable_swap measurable_fst]
    rfl
  let κsw : ProbabilityTheory.Kernel (X 0 × X 0)
      ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) :=
    (ρ.condKernel.map Prod.swap).comap Prod.swap measurable_swap
  have hdis : ρs = ρs.fst ⊗ₘ κsw := by
    ext S hS
    conv_lhs =>
      rw [hρs, Measure.map_apply (measurable_swap.prodMap measurable_swap) hS,
        ← ρ.disintegrate ρ.condKernel,
        Measure.compProd_apply ((measurable_swap.prodMap measurable_swap) hS)]
    conv_rhs =>
      rw [Measure.compProd_apply hS, hρs_fst,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_swap]
    refine lintegral_congr fun w ↦ ?_
    rw [Kernel.comap_apply, Kernel.map_apply _ measurable_swap,
      Measure.map_apply measurable_swap (measurable_prodMk_left hS)]
    congr 1
  have h_ae' := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κsw hdis
  rw [hρs_fst] at h_ae'
  have h_ae := ae_of_ae_map measurable_swap.aemeasurable h_ae'
  filter_upwards [h_ae] with w hw
  simpa [κsw, Kernel.comap_apply, Kernel.map_apply _ measurable_swap] using hw

private lemma map_headTailEquiv_fst_eq {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ : Measure (∀ i, X i)}
    [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (h0 : ((π.map (pairHeadTailEquiv X)).fst).fst = (μ.map (headTailEquiv X)).fst)
    (hk : ∀ᵐ w ∂((π.map (pairHeadTailEquiv X)).fst),
      ((π.map (pairHeadTailEquiv X)).condKernel w).fst =
        (μ.map (headTailEquiv X)).condKernel w.1) :
    π.fst = μ := by
  let ρ := π.map (pairHeadTailEquiv X)
  let μht := μ.map (headTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure μht := Measure.isFiniteMeasure_map _ _
  have hmap_eq : π.fst.map (headTailEquiv X) = μht := by
    ext S hS
    have hm_proj : Measurable (fun p : (X 0 × X 0) ×
        ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) ↦ (p.1.1, p.2.1)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    have hcomp : (⇑(headTailEquiv X) ∘ Prod.fst) =
        (fun p : (X 0 × X 0) × ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) ↦
          (p.1.1, p.2.1)) ∘ ⇑(pairHeadTailEquiv X) := by
      ext p <;> rfl
    rw [Measure.fst, Measure.map_map (headTailEquiv X).measurable measurable_fst, hcomp,
      ← Measure.map_map hm_proj (pairHeadTailEquiv X).measurable,
      Measure.map_apply hm_proj hS]
    change ρ ((fun p ↦ (p.1.1, p.2.1)) ⁻¹' S) = μht S
    have hpre : MeasurableSet ((fun p : (X 0 × X 0) ×
        ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) ↦ (p.1.1, p.2.1)) ⁻¹' S) :=
      hm_proj hS
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel, Measure.compProd_apply hpre]
    conv_rhs => rw [← μht.disintegrate μht.condKernel, Measure.compProd_apply hS]
    have hl : ∫⁻ w, ρ.condKernel w (Prod.fst ⁻¹' {t | (w.1, t) ∈ S}) ∂ρ.fst =
        ∫⁻ w, μht.condKernel w.1 {t | (w.1, t) ∈ S} ∂ρ.fst := by
      refine lintegral_congr_ae (hk.mono fun w hw ↦ ?_)
      dsimp only
      have hmS : MeasurableSet {t : ∀ j : Fin n, X j.succ | (w.1, t) ∈ S} :=
        measurable_prodMk_left hS
      rw [← Measure.fst_apply hmS, hw]
    have hr : ∫⁻ w, μht.condKernel w.1 {t | (w.1, t) ∈ S} ∂ρ.fst =
        ∫⁻ x₀, μht.condKernel x₀ {t | (x₀, t) ∈ S} ∂μht.fst := by
      rw [← h0, Measure.fst]
      exact (lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_fst).symm
    exact hl.trans hr
  have hinv := congrArg (Measure.map (headTailEquiv X).symm) hmap_eq
  rw [Measure.map_map (headTailEquiv X).symm.measurable (headTailEquiv X).measurable,
    Measure.map_map (headTailEquiv X).symm.measurable (headTailEquiv X).measurable] at hinv
  have hid : (⇑(headTailEquiv X).symm ∘ ⇑(headTailEquiv X)) = id :=
    funext (headTailEquiv X).left_inv
  rwa [hid, Measure.map_id, Measure.map_id] at hinv

private lemma isCausalCoupling_head_tail_equiv {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
    [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hπ : TauCeti.IsCoupling π μ ν) :
    IsCausalCoupling π μ ν ↔
      (∀ᵐ w ∂((π.map (pairHeadTailEquiv X)).fst),
          ((π.map (pairHeadTailEquiv X)).condKernel w).fst =
            (μ.map (headTailEquiv X)).condKernel w.1) ∧
        ∀ᵐ w ∂((π.map (pairHeadTailEquiv X)).fst),
          ∀ j : Fin n, ∀ B : Set ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)),
            MeasurableSet[(coordFiltration (fun u ↦ X u.succ) j).comap Prod.snd] B →
            ((π.map (pairHeadTailEquiv X)).condKernel w)[B.indicator (fun _ ↦ (1 : ℝ)) |
                MeasurableSpace.pi.comap Prod.fst] =ᵐ[(π.map (pairHeadTailEquiv X)).condKernel w]
              ((π.map (pairHeadTailEquiv X)).condKernel w)[B.indicator (fun _ ↦ (1 : ℝ)) |
                (coordFiltration (fun u ↦ X u.succ) j).comap Prod.fst] := by
  let T := ∀ j : Fin n, X j.succ
  let Ωρ := (X 0 × X 0) × ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))
  let ρ := π.map (pairHeadTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hmX0 := pairHeadX0Meas_le X
  have hmY0 := pairHeadY0Meas_le X
  have hmXtail := pairTailXMeas_le X
  have hmYtail := pairTailYMeas_le X
  have hmXtailF := pairTailXMeasF_le X
  have hmYtailF := pairTailYMeasF_le X
  have hmXY0 := pairHeadX0Meas_sup_Y0 X
  have hcomp_fst : (Prod.fst : (∀ i, X i) × (∀ i, X i) → ∀ i, X i) =
      ⇑(headTailEquiv X).symm ∘ (fun q : (X 0 × X 0) × (T × T) ↦ (q.1.1, q.2.1)) ∘
        ⇑(pairHeadTailEquiv X) :=
    funext fun p ↦ ((headTailEquiv X).left_inv p.1).symm
  have hcomp_snd : (Prod.snd : (∀ i, X i) × (∀ i, X i) → ∀ i, X i) =
      ⇑(headTailEquiv X).symm ∘ (fun q : (X 0 × X 0) × (T × T) ↦ (q.1.2, q.2.2)) ∘
        ⇑(pairHeadTailEquiv X) :=
    funext fun p ↦ ((headTailEquiv X).left_inv p.2).symm
  have hpiF : MeasurableSpace.pi.comap
      (Prod.fst : (∀ i, X i) × (∀ i, X i) → ∀ i, X i) =
      (pairHeadX0Meas X ⊔ pairTailXMeas X).comap (pairHeadTailEquiv X) := by
    rw [hcomp_fst, ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
    congr 1
    rw [pi_comap_headTailEquiv_symm, MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    unfold pairHeadX0Meas pairTailXMeas
    rfl
  have h0F : (coordFiltration X 0).comap
      (Prod.fst : (∀ i, X i) × (∀ i, X i) → ∀ i, X i) =
      (pairHeadX0Meas X).comap (pairHeadTailEquiv X) := by
    rw [hcomp_fst, ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
    congr 1
    rw [coordFiltration_zero_comap_symm, MeasurableSpace.comap_comp]
    unfold pairHeadX0Meas
    rfl
  have h0S : (coordFiltration X 0).comap
      (Prod.snd : (∀ i, X i) × (∀ i, X i) → ∀ i, X i) =
      (pairHeadY0Meas X).comap (pairHeadTailEquiv X) := by
    rw [hcomp_snd, ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
    congr 1
    rw [coordFiltration_zero_comap_symm, MeasurableSpace.comap_comp]
    unfold pairHeadY0Meas
    rfl
  have hjF (j : Fin n) : (coordFiltration X j.succ).comap
      (Prod.fst : (∀ i, X i) × (∀ i, X i) → ∀ i, X i) =
      (pairHeadX0Meas X ⊔ pairTailXMeasF X j).comap (pairHeadTailEquiv X) := by
    rw [hcomp_fst, ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
    congr 1
    rw [coordFiltration_succ_comap_symm, MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    unfold pairHeadX0Meas pairTailXMeasF
    rfl
  have hjS (j : Fin n) : (coordFiltration X j.succ).comap
      (Prod.snd : (∀ i, X i) × (∀ i, X i) → ∀ i, X i) =
      (pairHeadY0Meas X ⊔ pairTailYMeasF X j).comap (pairHeadTailEquiv X) := by
    rw [hcomp_snd, ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
    congr 1
    rw [coordFiltration_succ_comap_symm, MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    unfold pairHeadY0Meas pairTailYMeasF
    rfl
  have hCI0_iff :
      ProbabilityTheory.CondIndep ((coordFiltration X 0).comap Prod.fst)
          (MeasurableSpace.pi.comap Prod.fst) ((coordFiltration X 0).comap Prod.snd)
          (coordFiltration_comap_fst_le 0) π ↔
        ProbabilityTheory.CondIndep (pairHeadX0Meas X) (pairHeadX0Meas X ⊔ pairTailXMeas X)
          (pairHeadY0Meas X) hmX0 ρ := by
    rw [← condIndep_map_equiv_iff (pairHeadTailEquiv X) hmX0 (sup_le hmX0 hmXtail) hmY0]
    simp only [h0F, hpiF, h0S]
  have hCIj_iff (j : Fin n) :
      ProbabilityTheory.CondIndep ((coordFiltration X j.succ).comap Prod.fst)
          (MeasurableSpace.pi.comap Prod.fst) ((coordFiltration X j.succ).comap Prod.snd)
          (coordFiltration_comap_fst_le j.succ) π ↔
        ProbabilityTheory.CondIndep (pairHeadX0Meas X ⊔ pairTailXMeasF X j)
          (pairHeadX0Meas X ⊔ pairTailXMeas X) (pairHeadY0Meas X ⊔ pairTailYMeasF X j)
          (sup_le hmX0 ((hmXtailF j).trans hmXtail)) ρ := by
    rw [← condIndep_map_equiv_iff (pairHeadTailEquiv X)
      (sup_le hmX0 ((hmXtailF j).trans hmXtail)) (sup_le hmX0 hmXtail)
      (sup_le hmY0 ((hmYtailF j).trans hmYtail))]
    simp only [hjF, hpiF, hjS]
  have hsplit : IsCausalCoupling π μ ν ↔
      ProbabilityTheory.CondIndep (pairHeadX0Meas X) (pairHeadX0Meas X ⊔ pairTailXMeas X)
          (pairHeadY0Meas X) hmX0 ρ ∧
        ∀ j : Fin n, ProbabilityTheory.CondIndep (pairHeadX0Meas X ⊔ pairTailXMeasF X j)
          (pairHeadX0Meas X ⊔ pairTailXMeas X) (pairHeadY0Meas X ⊔ pairTailYMeasF X j)
          (sup_le hmX0 ((hmXtailF j).trans hmXtail)) ρ := by
    rw [isCausalCoupling_iff_condIndep, and_iff_right hπ]
    refine ⟨fun h ↦ ⟨(hCI0_iff).1 (h 0), fun j ↦ (hCIj_iff j).1 (h j.succ)⟩, fun h k ↦ ?_⟩
    cases k using Fin.cases with
    | zero => exact hCI0_iff.2 h.1
    | succ j => exact (hCIj_iff j).2 (h.2 j)
  have h0_iff := ae_fst_condKernel_eq_iff_condIndep_zero hπ.fst_eq
  have hj_iff (j : Fin n) :
      ProbabilityTheory.CondIndep ((pairHeadX0Meas X ⊔ pairTailXMeasF X j) ⊔ pairHeadY0Meas X)
          (pairHeadX0Meas X ⊔ pairTailXMeas X) (pairTailYMeasF X j)
          (sup_le (sup_le hmX0 ((hmXtailF j).trans hmXtail)) hmY0) ρ ↔
        ∀ᵐ w ∂ρ.fst, ∀ B : Set (T × T),
          MeasurableSet[(coordFiltration (fun u ↦ X u.succ) j).comap Prod.snd] B →
          (ρ.condKernel w)[B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.pi.comap Prod.fst] =ᵐ[
              ρ.condKernel w]
            (ρ.condKernel w)[B.indicator (fun _ ↦ (1 : ℝ)) |
              (coordFiltration (fun u ↦ X u.succ) j).comap Prod.fst] := by
    have hm1_sub : (coordFiltration (fun u ↦ X u.succ) j).comap
        (Prod.fst : T × T → T) ≤ MeasurableSpace.pi.comap Prod.fst :=
      MeasurableSpace.comap_mono (coordFiltration_le j)
    have hm2_sub : MeasurableSpace.pi.comap (Prod.fst : T × T → T) ≤
        (inferInstance : MeasurableSpace _) :=
      measurable_fst.comap_le
    have hcg1 : @MeasurableSpace.CountablyGenerated (T × T)
        ((coordFiltration (fun u ↦ X u.succ) j).comap Prod.fst) :=
      @MeasurableSpace.CountablyGenerated.comap _ _
        (coordFiltration (fun u ↦ X u.succ) j) (countablyGenerated_coordFiltration j) Prod.fst
    have hcg2 : @MeasurableSpace.CountablyGenerated (T × T)
        (MeasurableSpace.pi.comap Prod.fst) :=
      @MeasurableSpace.CountablyGenerated.comap _ _ MeasurableSpace.pi inferInstance Prod.fst
    have hsup1 : ((pairHeadX0Meas X ⊔ pairTailXMeasF X j) ⊔ pairHeadY0Meas X) =
        (inferInstance : MeasurableSpace (X 0 × X 0)).prod
          ((coordFiltration (fun u ↦ X u.succ) j).comap Prod.fst) := by
      rw [MeasurableSpace.prod, ← hmXY0, MeasurableSpace.comap_comp]
      change (pairHeadX0Meas X ⊔ pairTailXMeasF X j) ⊔ pairHeadY0Meas X =
        (pairHeadX0Meas X ⊔ pairHeadY0Meas X) ⊔ pairTailXMeasF X j
      ac_rfl
    have hsup2 : (pairHeadX0Meas X ⊔ pairTailXMeas X) ⊔
          ((pairHeadX0Meas X ⊔ pairTailXMeasF X j) ⊔ pairHeadY0Meas X) =
        (inferInstance : MeasurableSpace (X 0 × X 0)).prod
          (MeasurableSpace.pi.comap Prod.fst) := by
      rw [MeasurableSpace.prod, ← hmXY0, MeasurableSpace.comap_comp]
      change (pairHeadX0Meas X ⊔ pairTailXMeas X) ⊔
          ((pairHeadX0Meas X ⊔ pairTailXMeasF X j) ⊔ pairHeadY0Meas X) =
        (pairHeadX0Meas X ⊔ pairHeadY0Meas X) ⊔ pairTailXMeas X
      refine le_antisymm
        (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
          (sup_le (sup_le (le_sup_left.trans le_sup_left) ((hmXtailF j).trans le_sup_right))
            (le_sup_right.trans le_sup_left)))
        (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
          (le_sup_right.trans le_sup_left))
    have h_base (S : Set T) (hS : MeasurableSet[coordFiltration (fun u ↦ X u.succ) j] S) :
        ρ[((fun p : Ωρ ↦ p.2.2) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
            (inferInstance : MeasurableSpace (X 0 × X 0)).prod
              (MeasurableSpace.pi.comap Prod.fst)] =ᵐ[ρ]
          ρ[((fun p : Ωρ ↦ p.2.2) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
            (inferInstance : MeasurableSpace (X 0 × X 0)).prod
              ((coordFiltration (fun u ↦ X u.succ) j).comap Prod.fst)] ↔
          ∀ᵐ w ∂ρ.fst,
            (ρ.condKernel w)[(Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
                MeasurableSpace.pi.comap Prod.fst] =ᵐ[ρ.condKernel w]
              (ρ.condKernel w)[(Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
                (coordFiltration (fun u ↦ X u.succ) j).comap Prod.fst] := by
      have hSm : MeasurableSet S := coordFiltration_le j _ hS
      simpa only [Set.preimage_preimage] using condExp_compProd_drop_iff_ae_condKernel_drop
        hm1_sub hm2_sub hcg1 hcg2 (measurable_snd hSm)
    obtain ⟨C, hC_cnt, hC_pi, _, hC_gen⟩ :=
      @MeasurableSpace.exists_countable_isPiSystem_generateFrom
        T (coordFiltration (fun u ↦ X u.succ) j) (countablyGenerated_coordFiltration j)
    let Cprod : Set (Set (T × T)) := Set.preimage (Prod.snd : T × T → T) '' C
    have hCprod_gen : (coordFiltration (fun u ↦ X u.succ) j).comap (Prod.snd : T × T → T) =
        MeasurableSpace.generateFrom Cprod := by
      rw [hC_gen, MeasurableSpace.comap_generateFrom]
    have hCprod_pi : IsPiSystem Cprod := by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
      have hne' : (s ∩ t).Nonempty := by
        obtain ⟨⟨x, y⟩, hxy⟩ := hne
        exact ⟨y, hxy⟩
      exact ⟨s ∩ t, hC_pi s hs t ht hne', rfl⟩
    let Cρ : Set (Set Ωρ) := Set.preimage (fun p : Ωρ ↦ p.2.2) '' C
    have hmYtailF_gen : pairTailYMeasF X j = MeasurableSpace.generateFrom Cρ := by
      change (coordFiltration (fun u ↦ X u.succ) j).comap (fun p : Ωρ ↦ p.2.2) = _
      rw [hC_gen, MeasurableSpace.comap_generateFrom]
    have hCρ_pi : IsPiSystem Cρ := by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
      have hne' : (s ∩ t).Nonempty := by
        obtain ⟨⟨⟨_, _⟩, _, y⟩, hxy⟩ := hne
        exact ⟨y, hxy⟩
      exact ⟨s ∩ t, hC_pi s hs t ht hne', rfl⟩
    constructor
    · intro hCI
      have hC_ae : ∀ S ∈ C, ∀ᵐ w ∂ρ.fst,
          (ρ.condKernel w)[(Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.pi.comap Prod.fst] =ᵐ[ρ.condKernel w]
            (ρ.condKernel w)[(Prod.snd ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) |
              (coordFiltration (fun u ↦ X u.succ) j).comap Prod.fst] := by
        intro S hS
        have hS' : MeasurableSet[coordFiltration (fun u ↦ X u.succ) j] S :=
          hC_gen ▸ MeasurableSpace.measurableSet_generateFrom hS
        rw [← h_base S hS', ← hsup2, ← hsup1]
        exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep (sup_le hmX0 hmXtail)
          (sup_le (sup_le hmX0 ((hmXtailF j).trans hmXtail)) hmY0)
          ((hmYtailF j).trans hmYtail) hCI ⟨S, hS', rfl⟩
      filter_upwards [(ae_ball_iff hC_cnt).2 hC_ae] with w hw
      refine drop_info_induction hm2_sub (hm1_sub.trans hm2_sub)
        (MeasurableSpace.comap_mono (coordFiltration_le j) |>.trans measurable_snd.comap_le)
        hCprod_gen hCprod_pi ?_
      rintro _ ⟨S, hS, rfl⟩
      exact hw S hS
    · intro hae
      refine TauCeti.Probability.condIndep_of_indicator_condExp_eq (sup_le hmX0 hmXtail)
        (sup_le (sup_le hmX0 ((hmXtailF j).trans hmXtail)) hmY0) ((hmYtailF j).trans hmYtail) ?_
      refine drop_info_induction (sup_le (sup_le hmX0 hmXtail)
          (sup_le (sup_le hmX0 ((hmXtailF j).trans hmXtail)) hmY0))
        (sup_le (sup_le hmX0 ((hmXtailF j).trans hmXtail)) hmY0)
        ((hmYtailF j).trans hmYtail) hmYtailF_gen hCρ_pi ?_
      rintro _ ⟨S, hS, rfl⟩
      have hS' : MeasurableSet[coordFiltration (fun u ↦ X u.succ) j] S :=
        hC_gen ▸ MeasurableSpace.measurableSet_generateFrom hS
      rw [hsup2, hsup1, h_base S hS']
      exact hae.mono fun _ hw ↦ hw (Prod.snd ⁻¹' S) ⟨S, hS', rfl⟩
  rw [hsplit, h0_iff]
  constructor
  · rintro ⟨h0, hj⟩
    refine ⟨h0, ae_all_iff.2 fun j ↦ (hj_iff j).1 ?_⟩
    have hj' := condIndep_sup_right_of_le (sup_le hmX0 hmXtail)
      (sup_le hmX0 ((hmXtailF j).trans hmXtail))
      (sup_le hmY0 ((hmYtailF j).trans hmYtail))
      (le_sup_left : pairHeadY0Meas X ≤ pairHeadY0Meas X ⊔ pairTailYMeasF X j) (hj j)
    exact ProbabilityTheory.condIndep_of_condIndep_of_le_right hj'
      (le_sup_right : pairTailYMeasF X j ≤ pairHeadY0Meas X ⊔ pairTailYMeasF X j)
  · rintro ⟨h0, hj⟩
    have h0' : ProbabilityTheory.CondIndep (pairHeadX0Meas X)
        (pairHeadX0Meas X ⊔ pairTailXMeas X) (pairHeadY0Meas X) hmX0 ρ := h0_iff.2 h0
    refine ⟨h0, fun j ↦ ?_⟩
    have h0_j : ProbabilityTheory.CondIndep (pairHeadX0Meas X ⊔ pairTailXMeasF X j)
        (pairHeadX0Meas X ⊔ pairTailXMeas X) (pairHeadY0Meas X)
        (sup_le hmX0 ((hmXtailF j).trans hmXtail)) ρ :=
      (TauCeti.Probability.condIndep_of_condIndep_of_le_of_le hmY0 hmX0 (sup_le hmX0 hmXtail)
        h0'.symm le_sup_left (sup_le le_sup_left ((hmXtailF j).trans le_sup_right))).symm
    have h1_j : ProbabilityTheory.CondIndep
          ((pairHeadX0Meas X ⊔ pairTailXMeasF X j) ⊔ pairHeadY0Meas X)
          (pairHeadX0Meas X ⊔ pairTailXMeas X) (pairTailYMeasF X j)
        (sup_le (sup_le hmX0 ((hmXtailF j).trans hmXtail)) hmY0) ρ :=
      (hj_iff j).2 (hj.mono fun _ hw ↦ hw j)
    exact condIndep_sup_right_of_condIndep_of_condIndep
      (sup_le le_sup_left ((hmXtailF j).trans le_sup_right)) (sup_le hmX0 hmXtail)
      hmY0 ((hmYtailF j).trans hmYtail) h0_j h1_j

/-- **Iterative disintegration of bicausal couplings**: on heterogeneous products of standard Borel
spaces, a finite measure `π` is a bicausal coupling of `μ` and `ν` if and only if its
coordinate-`0` marginal couples `μ₀` and `ν₀` and its coordinate-`0` regular conditional kernel
is `π₀`-almost everywhere a bicausal coupling of the conditional laws `μ^{x₀}` and `ν^{y₀}`. -/
theorem isBicausalCoupling_iff_head_tail {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
    [IsFiniteMeasure π] [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsBicausalCoupling π μ ν ↔
      TauCeti.IsCoupling ((π.map (pairHeadTailEquiv X)).fst)
          ((μ.map (headTailEquiv X)).fst) ((ν.map (headTailEquiv X)).fst) ∧
        ∀ᵐ w ∂((π.map (pairHeadTailEquiv X)).fst),
          IsBicausalCoupling ((π.map (pairHeadTailEquiv X)).condKernel w)
            ((μ.map (headTailEquiv X)).condKernel w.1)
            ((ν.map (headTailEquiv X)).condKernel w.2) := by
  let T := ∀ j : Fin n, X j.succ
  let ρ := π.map (pairHeadTailEquiv X)
  let ρs := (π.map Prod.swap).map (pairHeadTailEquiv X)
  let μht := μ.map (headTailEquiv X)
  let νht := ν.map (headTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure ρs := Measure.isFiniteMeasure_map _ _
  have hcomp : ((pairHeadTailEquiv X : _ → _) ∘ Prod.swap) =
      Prod.map Prod.swap Prod.swap ∘ pairHeadTailEquiv X := by
    ext p <;> rfl
  have hρs : ρs = ρ.map (Prod.map Prod.swap Prod.swap) := by
    rw [show ρs = (π.map Prod.swap).map (pairHeadTailEquiv X) from rfl,
      Measure.map_map (pairHeadTailEquiv X).measurable measurable_swap, hcomp,
      ← Measure.map_map (measurable_swap.prodMap measurable_swap) (pairHeadTailEquiv X).measurable]
  have hρs_fst : ρs.fst = ρ.fst.map Prod.swap := by
    rw [hρs, Measure.fst, Measure.fst, Measure.map_map measurable_fst
      (measurable_swap.prodMap measurable_swap), Measure.map_map measurable_swap measurable_fst]
    rfl
  have hρ_fst_sw : ρ.fst = ρs.fst.map Prod.swap := by
    rw [hρs_fst, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have hswap := condKernel_map_swap_pairHeadTailEquiv π
  dsimp only at hswap
  change ∀ᵐ w ∂ρ.fst, (ρ.condKernel w).map Prod.swap = ρs.condKernel w.swap at hswap
  have hswap_rev : ∀ᵐ w' ∂ρs.fst, (ρ.condKernel w'.swap).map Prod.swap = ρs.condKernel w' := by
    have h' := ae_of_ae_map measurable_swap.aemeasurable (hρ_fst_sw ▸ hswap)
    filter_upwards [h'] with w' hw'
    simpa [Prod.swap_swap] using hw'
  let P_drop : Measure (T × T) → Prop := fun m ↦
    ∀ j : Fin n, ∀ B : Set (T × T),
      MeasurableSet[(coordFiltration (fun u ↦ X u.succ) j).comap Prod.snd] B →
      m[B.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.pi.comap Prod.fst] =ᵐ[m]
        m[B.indicator (fun _ ↦ (1 : ℝ)) | (coordFiltration (fun u ↦ X u.succ) j).comap Prod.fst]
  have h_drop_swap_iff :
      (∀ᵐ w' ∂ρs.fst, P_drop (ρs.condKernel w')) ↔
        ∀ᵐ w ∂ρ.fst, P_drop ((ρ.condKernel w).map Prod.swap) := by
    constructor
    · intro h
      have h' := ae_of_ae_map measurable_swap.aemeasurable (hρs_fst ▸ h)
      filter_upwards [h', hswap] with w hw heq
      rwa [heq]
    · intro h
      have h' := ae_of_ae_map measurable_swap.aemeasurable (hρ_fst_sw ▸ h)
      filter_upwards [h', hswap_rev] with w' hw' heq
      rwa [← heq]
  have h_snd_swap_iff :
      (∀ᵐ w' ∂ρs.fst, (ρs.condKernel w').fst = νht.condKernel w'.1) ↔
        ∀ᵐ w ∂ρ.fst, (ρ.condKernel w).snd = νht.condKernel w.2 := by
    constructor
    · intro h
      have h' := ae_of_ae_map measurable_swap.aemeasurable (hρs_fst ▸ h)
      filter_upwards [h', hswap] with w hw heq
      rw [← heq, Measure.fst, Measure.map_map measurable_fst measurable_swap] at hw
      exact hw
    · intro h
      have h' := ae_of_ae_map measurable_swap.aemeasurable (hρ_fst_sw ▸ h)
      filter_upwards [h', hswap_rev] with w' hw' heq
      rw [← heq, Measure.fst, Measure.map_map measurable_fst measurable_swap]
      exact hw'
  constructor
  · intro hbc
    have h0_cpl : TauCeti.IsCoupling ρ.fst μht.fst νht.fst := by
      have hf1 := hbc.1.isCoupling.fst_eq
      have hf2 := hbc.1.isCoupling.snd_eq
      have hfst_map : ρ.fst.fst = π.fst.map (fun x : ∀ i, X i ↦ x 0) := by
        rw [Measure.fst, Measure.fst, Measure.fst,
          Measure.map_map measurable_fst measurable_fst,
          Measure.map_map (measurable_fst.comp measurable_fst) (pairHeadTailEquiv X).measurable,
          Measure.map_map (by fun_prop) measurable_fst]
        rfl
      have hsnd_map : ρ.fst.snd = π.snd.map (fun y : ∀ i, X i ↦ y 0) := by
        rw [Measure.snd, Measure.fst, Measure.snd,
          Measure.map_map measurable_snd measurable_fst,
          Measure.map_map (measurable_snd.comp measurable_fst) (pairHeadTailEquiv X).measurable,
          Measure.map_map (by fun_prop) measurable_snd]
        rfl
      have hμ0 : μht.fst = μ.map (fun x : ∀ i, X i ↦ x 0) := by
        rw [Measure.fst, Measure.map_map measurable_fst (headTailEquiv X).measurable]; rfl
      have hν0 : νht.fst = ν.map (fun y : ∀ i, X i ↦ y 0) := by
        rw [Measure.fst, Measure.map_map measurable_fst (headTailEquiv X).measurable]; rfl
      exact ⟨by rw [hfst_map, hμ0, hf1], by rw [hsnd_map, hν0, hf2]⟩
    have h_fwd := (isCausalCoupling_head_tail_equiv hbc.1.isCoupling).1 hbc.1
    have h_bwd := (isCausalCoupling_head_tail_equiv hbc.1.isCoupling.swap).1 hbc.2
    refine ⟨h0_cpl, ?_⟩
    filter_upwards [h_fwd.1, h_fwd.2, h_snd_swap_iff.1 h_bwd.1, h_drop_swap_iff.1 h_bwd.2]
      with w hw_fst hw_drop1 hw_snd hw_drop2
    refine ⟨⟨⟨hw_fst, hw_snd⟩, inferInstance, hw_drop1⟩,
      ⟨(⟨hw_fst, hw_snd⟩ : TauCeti.IsCoupling _ _ _).swap, inferInstance, hw_drop2⟩⟩
  · rintro ⟨h0_cpl, hae⟩
    have hπ_cpl : TauCeti.IsCoupling π μ ν := by
      refine ⟨map_headTailEquiv_fst_eq h0_cpl.fst_eq (hae.mono fun _ hw ↦ hw.1.isCoupling.fst_eq),
        ?_⟩
      have h0_sw : ((ρs.fst).fst) = νht.fst := by
        rw [hρs_fst, Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_swap]
        exact h0_cpl.snd_eq
      have hk_sw : ∀ᵐ w' ∂ρs.fst, (ρs.condKernel w').fst = νht.condKernel w'.1 :=
        h_snd_swap_iff.2 (hae.mono fun _ hw ↦ hw.1.isCoupling.snd_eq)
      have hsw := map_headTailEquiv_fst_eq h0_sw hk_sw
      rw [Measure.fst, Measure.map_map measurable_fst measurable_swap] at hsw
      exact hsw
    have h_fwd : IsCausalCoupling π μ ν :=
      (isCausalCoupling_head_tail_equiv hπ_cpl).2
        ⟨hae.mono fun _ hw ↦ hw.1.isCoupling.fst_eq, hae.mono fun _ hw ↦ hw.1.causal⟩
    have h_bwd : IsCausalCoupling (π.map Prod.swap) ν μ :=
      (isCausalCoupling_head_tail_equiv hπ_cpl.swap).2
        ⟨h_snd_swap_iff.2 (hae.mono fun _ hw ↦ hw.1.isCoupling.snd_eq),
          h_drop_swap_iff.2 (hae.mono fun _ hw ↦ hw.2.causal)⟩
    exact ⟨h_fwd, h_bwd⟩

/-- **Constructive kernel gluing for bicausal couplings**: assembling a coordinate-`0` coupling `π₀`
with a Markov kernel `κ` of conditional bicausal couplings via
`(π₀ ⊗ₘ κ).map (pairHeadTailEquiv X).symm` yields a bicausal coupling of `μ` and `ν`. -/
theorem isBicausalCoupling_of_kernel {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    {μ ν : Measure (∀ i, X i)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {π₀ : Measure (X 0 × X 0)} [IsFiniteMeasure π₀]
    (hπ₀ : TauCeti.IsCoupling π₀
      ((μ.map (headTailEquiv X)).fst) ((ν.map (headTailEquiv X)).fst))
    (κ : ProbabilityTheory.Kernel (X 0 × X 0)
      ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))) [IsMarkovKernel κ]
    (hκ : ∀ᵐ w ∂π₀, IsBicausalCoupling (κ w)
      ((μ.map (headTailEquiv X)).condKernel w.1)
      ((ν.map (headTailEquiv X)).condKernel w.2)) :
    IsBicausalCoupling ((π₀ ⊗ₘ κ).map (pairHeadTailEquiv X).symm) μ ν := by
  let π := (π₀ ⊗ₘ κ).map (pairHeadTailEquiv X).symm
  have hcomp : ((pairHeadTailEquiv X : _ → _) ∘ (pairHeadTailEquiv X).symm) = id :=
    funext (pairHeadTailEquiv X).right_inv
  have hρ : π.map (pairHeadTailEquiv X) = π₀ ⊗ₘ κ := by
    change ((π₀ ⊗ₘ κ).map (pairHeadTailEquiv X).symm).map (pairHeadTailEquiv X) = π₀ ⊗ₘ κ
    rw [Measure.map_map (pairHeadTailEquiv X).measurable (pairHeadTailEquiv X).symm.measurable,
      hcomp, Measure.map_id]
  have hfst : (π.map (pairHeadTailEquiv X)).fst = π₀ := by
    rw [hρ, Measure.fst_compProd]
  have hck : κ =ᵐ[(π.map (pairHeadTailEquiv X)).fst] (π.map (pairHeadTailEquiv X)).condKernel := by
    refine ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ ?_
    rw [hfst, hρ]
  have hπ₀' : TauCeti.IsCoupling ((π.map (pairHeadTailEquiv X)).fst)
      ((μ.map (headTailEquiv X)).fst) ((ν.map (headTailEquiv X)).fst) := by
    rw [hfst]; exact hπ₀
  have hκ' : ∀ᵐ w ∂((π.map (pairHeadTailEquiv X)).fst),
      IsBicausalCoupling ((π.map (pairHeadTailEquiv X)).condKernel w)
        ((μ.map (headTailEquiv X)).condKernel w.1)
        ((ν.map (headTailEquiv X)).condKernel w.2) := by
    have hκ_rw : ∀ᵐ w ∂((π.map (pairHeadTailEquiv X)).fst), IsBicausalCoupling (κ w)
        ((μ.map (headTailEquiv X)).condKernel w.1)
        ((ν.map (headTailEquiv X)).condKernel w.2) := by
      rw [hfst]; exact hκ
    filter_upwards [hκ_rw, hck] with w hw hcw
    rwa [← hcw]
  exact isBicausalCoupling_iff_head_tail.2 ⟨hπ₀', hκ'⟩

end HeadTailDisintegration

end Disintegration

end Papers.arxiv_2506_22106
