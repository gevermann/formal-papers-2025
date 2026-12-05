module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.VerificationTools
public import PaperLib.Probability.BrownianMotion.StrongMarkov

import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stopped-Measurable Itô Integral Extensions and Time-Shift Calculus (`arXiv:2508.02596`)

Technical stochastic-calculus and measure-theoretic prerequisites supporting the proof of the
Dynamic Programming Principle `\eqref{DPP}` via admissible strategy concatenation:
1. Translation and splitting identities for `nnvolume` (`lintegral_nnvolume_Ioi_add`,
   `lintegral_nnvolume_split_at`, `lintegral_nnvolume_Ioc_shift_le`).
2. Brownian driver congruence for `IsItoProcess` (`isItoProcess_of_indist_driver`).
3. Strong predictability, local Brownian integrability, and pathwise stochastic-integral factoring
   for `hσ.measurableSpace`-measurable multipliers supported on `((σ, ∞))`
   (`localItoIntegral_mul_stoppedMeasurable`, `itoProcess_mul_ite_lt`).
4. Strong Markov integral factorization for `shiftedBrownian (contMod W 0) σ`
   (`lintegral_stopped_mul_shiftedBrownian_eq`).

## Main declarations

* `Papers.«arxiv-2508.02596».lintegral_nnvolume_Ioi_add`
* `Papers.«arxiv-2508.02596».lintegral_nnvolume_split_at`
* `Papers.«arxiv-2508.02596».lintegral_nnvolume_Ioc_shift_le`
* `Papers.«arxiv-2508.02596».isItoProcess_of_indist_driver`
* `Papers.«arxiv-2508.02596».isStronglyPredictable_ite_lt_mul_of_measurable_stopped`
* `Papers.«arxiv-2508.02596».locallyBrownianIntegrable_mul_of_measurable_stopped`
* `Papers.«arxiv-2508.02596».localItoIntegral_mul_stoppedMeasurable`
* `Papers.«arxiv-2508.02596».itoProcess_mul_ite_lt`
* `Papers.«arxiv-2508.02596».isFilteredPreBrownianReal_contMod`
* `Papers.«arxiv-2508.02596».shiftedBrownian_contMod_joint_measurable`
* `Papers.«arxiv-2508.02596».lintegral_stopped_mul_shiftedBrownian_eq`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Section 3):
  stochastic-integral splicing and Strong Markov calculus used to prove `\eqref{DPP}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

/-! ### `nnvolume` time-shift and splitting lemmas -/

section NNVolumeShift

private lemma measurableEmbedding_nnreal_add_left (u : ℝ≥0) :
    MeasurableEmbedding (fun r : ℝ≥0 ↦ u + r) where
  injective := add_right_injective u
  measurable := measurable_const.add measurable_id
  measurableSet_image' s hs := by
    have heq : (fun r : ℝ≥0 ↦ u + r) '' s = Ici u ∩ (fun t : ℝ≥0 ↦ t - u) ⁻¹' s := by
      ext t
      simp only [mem_image, mem_inter_iff, mem_Ici, mem_preimage]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨le_self_add, by simpa only [add_tsub_cancel_left] using hr⟩
      · rintro ⟨hut, hsub⟩
        exact ⟨t - u, hsub, add_tsub_cancel_of_le hut⟩
    rw [heq]
    exact measurableSet_Ici.inter ((continuous_id.sub continuous_const).measurable hs)

private lemma map_add_left_nnvolume (u : ℝ≥0) :
    Measure.map (fun r : ℝ≥0 ↦ u + r) nnvolume = nnvolume.restrict (Ioi u) := by
  have hadd : Measurable (fun r : ℝ≥0 ↦ u + r) := measurable_const.add measurable_id
  have h1 : Measure.map (fun r : ℝ≥0 ↦ u + r) nnvolume = nnvolume.restrict (Ici u) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hadd hS, Measure.restrict_apply hS, nnvolume_apply, nnvolume_apply]
    have himg : ((↑) : ℝ≥0 → ℝ) '' ((fun r : ℝ≥0 ↦ u + r) ⁻¹' S) =
        (fun x : ℝ ↦ (u : ℝ) + x) ⁻¹' (((↑) : ℝ≥0 → ℝ) '' (S ∩ Ici u)) := by
      ext x
      simp only [mem_image, mem_preimage, mem_inter_iff, mem_Ici]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨u + r, ⟨hr, le_self_add⟩, by push_cast; rfl⟩
      · rintro ⟨s, ⟨hsS, hus⟩, hux⟩
        have hx0 : 0 ≤ x := by
          have : (u : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hus
          linarith
        refine ⟨x.toNNReal, ?_, Real.coe_toNNReal x hx0⟩
        have heq : u + x.toNNReal = s := NNReal.coe_injective (by
          rw [NNReal.coe_add, Real.coe_toNNReal x hx0]
          exact hux.symm)
        rwa [heq]
    rw [himg, measure_preimage_add]
  have hcongr : nnvolume.restrict (Ici u) = nnvolume.restrict (Ioi u) := by
    refine Measure.restrict_congr_set ?_
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    have heq : {a : ℝ≥0 | ¬ (a ∈ Ici u ↔ a ∈ Ioi u)} = ({u} : Set ℝ≥0) := by
      ext x
      simp only [mem_ofPred_eq, mem_Ici, mem_Ioi, mem_singleton_iff]
      constructor
      · intro h
        by_contra hne
        exact h ⟨fun hle ↦ lt_of_le_of_ne hle (Ne.symm hne), fun hlt ↦ hlt.le⟩
      · intro hxu h
        rw [hxu] at h
        exact lt_irrefl u (h.1 le_rfl)
    rw [heq]
    exact measure_singleton u
  exact h1.trans hcongr

/-- Shifting an `nnvolume` Lebesgue integral on `(u, ∞)` by `u`. -/
theorem lintegral_nnvolume_Ioi_add (u : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ s in Ioi u, f s ∂nnvolume) = ∫⁻ r : ℝ≥0, f (u + r) ∂nnvolume := by
  rw [← map_add_left_nnvolume u, (measurableEmbedding_nnreal_add_left u).lintegral_map]

/-- Splitting an `nnvolume` Lebesgue integral on `(0, ∞)` at `u : ℝ≥0` into `(0, u]` and
`(u, ∞)`. -/
theorem lintegral_nnvolume_split_at (u : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ s in Ioi (0 : ℝ≥0), f s ∂nnvolume) =
      (∫⁻ s in Ioc 0 u, f s ∂nnvolume) + ∫⁻ s in Ioi u, f s ∂nnvolume := by
  have hunion : Ioi (0 : ℝ≥0) = Ioc 0 u ∪ Ioi u := by
    ext s
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hs0
      rcases le_or_gt s u with hsu | hus
      · exact Or.inl ⟨hs0, hsu⟩
      · exact Or.inr hus
    · rintro (⟨hs0, _⟩ | hus)
      · exact hs0
      · exact lt_of_le_of_lt zero_le hus
  have hdisj : Disjoint (Ioc 0 u) (Ioi u) := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    exact not_lt_of_ge hs1.2 hs2
  rw [hunion, lintegral_union measurableSet_Ioi hdisj]

/-- Shifting an `nnvolume` Lebesgue integral on `(u, R]` down to `(0, R]`. -/
theorem lintegral_nnvolume_Ioc_shift_le (u R : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ s in Ioc u R, f s ∂nnvolume) ≤ ∫⁻ r in Ioc 0 R, f (u + r) ∂nnvolume := by
  by_cases huR : R ≤ u
  · have hemp : Ioc u R = ∅ := Ioc_eq_empty (not_lt.mpr huR)
    rw [hemp, setLIntegral_empty]
    exact zero_le
  · push Not at huR
    have hadd : Measurable (fun r : ℝ≥0 ↦ u + r) := measurable_const.add measurable_id
    have hsub_u : Ioc u R ⊆ Ioi u := Ioc_subset_Ioi_self
    have heq_rest : nnvolume.restrict (Ioc u R) =
        (Measure.map (fun r : ℝ≥0 ↦ u + r) nnvolume).restrict (Ioc u R) := by
      rw [map_add_left_nnvolume u, Measure.restrict_restrict_of_subset hsub_u]
    have heq_pre : (fun r : ℝ≥0 ↦ u + r) ⁻¹' Ioc u R = Ioc 0 (R - u) := by
      ext r
      simp only [mem_preimage, mem_Ioc]
      constructor
      · rintro ⟨hur, hrR⟩
        refine ⟨?_, le_tsub_of_add_le_left hrR⟩
        by_contra h0
        have hr0 : r = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        subst hr0
        simp at hur
      · rintro ⟨hr0, hrRu⟩
        exact ⟨lt_add_of_pos_right u hr0, add_le_of_le_tsub_left_of_le huR.le hrRu⟩
    have hmap_rest : (Measure.map (fun r : ℝ≥0 ↦ u + r) nnvolume).restrict (Ioc u R) =
        Measure.map (fun r : ℝ≥0 ↦ u + r) (nnvolume.restrict (Ioc 0 (R - u))) := by
      rw [Measure.restrict_map hadd measurableSet_Ioc, heq_pre]
    rw [heq_rest, hmap_rest, (measurableEmbedding_nnreal_add_left u).lintegral_map]
    exact lintegral_mono_set (Ioc_subset_Ioc_right tsub_le_self)

end NNVolumeShift

/-! ### Driver congruence and stopped-measurable integrand extensions -/

section StoppedIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Replacing the driving Brownian motion `W'` of an `IsItoProcess` by a `P`-indistinguishable
filtered Brownian motion `W` preserves `IsItoProcess`. -/
theorem isItoProcess_of_indist_driver {ℱ : Filtration ℝ≥0 mΩ} {W W' : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W' P X μ σ) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWW' : W ≡ᵐ[P] W') :
    IsItoProcess ℱ W P X μ σ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hcW, hX.isStronglyPredictable_X, hX.ae_continuous_X,
    hX.stronglyPredictable_drift, hX.ae_integrableOn_drift,
    hX.locallyBrownianIntegrable_diff, ?_⟩
  have hloc_eq : hW.localItoIntegral σ ≡ᵐ[P] hX.isFilteredPreBrownian.localItoIntegral σ := by
    obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ :=
      hX.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable
    rw [indist_iff_forall_ae_eq (hW.ae_continuous_localItoIntegral hcW
        hX.locallyBrownianIntegrable_diff)
      (hX.isFilteredPreBrownian.ae_continuous_localItoIntegral hX.ae_continuous_W
        hX.locallyBrownianIntegrable_diff)]
    intro t
    have hstop1 (n : ℕ) := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hcW
      hX.locallyBrownianIntegrable_diff (hτ_loc.isStoppingTime n) (hτ_bi n)
    have hstop2 (n : ℕ) :=
      hX.isFilteredPreBrownian.stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        hX.ae_continuous_W hX.locallyBrownianIntegrable_diff (hτ_loc.isStoppingTime n) (hτ_bi n)
    have hdrv (n : ℕ) := hW.itoIntegral_congr_driver_indist hcW hX.isFilteredPreBrownian
      hX.ae_continuous_W hWW' (hτ_bi n)
    filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr fun n ↦ (hstop1 n).ae_eq_eval t,
      ae_all_iff.mpr fun n ↦ (hstop2 n).ae_eq_eval t,
      ae_all_iff.mpr fun n ↦ (hdrv n).ae_eq_eval t] with ω htop h1 h2 h3
    obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
    have he1 := h1 n
    have he2 := h2 n
    have he3 := h3 n
    rw [stoppedProcess_eq_of_le hn.le] at he1 he2
    exact he1.trans (he3.trans he2.symm)
  filter_upwards [hX.eq_indist, hloc_eq] with ω hω hloc t
  rw [hω t, hloc t]

/-- Multiplying a strongly predictable process `H` by `1_{(σ, ∞)} · K` preserves strong
predictability whenever `K` is measurable with respect to `hσ.measurableSpace`. -/
theorem isStronglyPredictable_ite_lt_mul_of_measurable_stopped {ℱ : Filtration ℝ≥0 mΩ}
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {K : Ω → ℝ}
    (hK : Measurable[hσ.measurableSpace] K) {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) ω ↦ if σ ω < (t : WithTop ℝ≥0) then K ω * H t ω else 0) := by
  let Ktilde : ℝ≥0 → Ω → ℝ := fun t ω ↦ if σ ω < (t : WithTop ℝ≥0) then K ω else 0
  have hKtilde_meas : Measurable[ℱ.predictable] (Function.uncurry Ktilde) := by
    intro s hs
    let A : Set Ω := K ⁻¹' s
    have hA : MeasurableSet[hσ.measurableSpace] A := hK hs
    have hlt_A : MeasurableSet[ℱ.predictable]
        {p : ℝ≥0 × Ω | σ p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} :=
      hσ.measurableSet_predictable_lt_inter hA
    have hlt : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | σ p.2 < (p.1 : WithTop ℝ≥0)} :=
      hσ.measurableSet_predictable_lt
    by_cases h0 : (0 : ℝ) ∈ s
    · have hpre : Function.uncurry Ktilde ⁻¹' s =
          {p : ℝ≥0 × Ω | σ p.2 < (p.1 : WithTop ℝ≥0)}ᶜ ∪
            {p : ℝ≥0 × Ω | σ p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} := by
        ext ⟨t, ω⟩
        simp only [mem_preimage, Function.uncurry_apply_pair, Ktilde, mem_union, mem_compl_iff,
          mem_ofPred_eq, A]
        by_cases ht : σ ω < (t : WithTop ℝ≥0)
        · rw [ite_eq_left ht]
          exact ⟨fun h ↦ Or.inr ⟨ht, h⟩, fun h ↦ h.elim (fun hn ↦ absurd ht hn) (fun h' ↦ h'.2)⟩
        · rw [ite_eq_right ht]
          exact ⟨fun _ ↦ Or.inl ht, fun _ ↦ h0⟩
      rw [hpre]
      exact hlt.compl.union hlt_A
    · have hpre : Function.uncurry Ktilde ⁻¹' s =
          {p : ℝ≥0 × Ω | σ p.2 < (p.1 : WithTop ℝ≥0) ∧ p.2 ∈ A} := by
        ext ⟨t, ω⟩
        simp only [mem_preimage, Function.uncurry_apply_pair, Ktilde, mem_ofPred_eq, A]
        by_cases ht : σ ω < (t : WithTop ℝ≥0)
        · rw [ite_eq_left ht]
          exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩
        · rw [ite_eq_right ht]
          exact ⟨fun h ↦ absurd h h0, fun h ↦ absurd h.1 ht⟩
      rw [hpre]
      exact hlt_A
  have hKtilde_pred : IsStronglyPredictable ℱ Ktilde := hKtilde_meas.stronglyMeasurable
  have heq : (fun (t : ℝ≥0) ω ↦ if σ ω < (t : WithTop ℝ≥0) then K ω * H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ Ktilde t ω * H t ω := by
    ext t ω
    dsimp only [Ktilde]
    split_ifs <;> ring
  rw [heq]
  exact hKtilde_pred.mul hH

/-- Multiplying a `LocallyBrownianIntegrable` process `H` supported on `(σ, ∞)` by an
`hσ.measurableSpace`-measurable random variable `K` preserves `LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_mul_of_measurable_stopped {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {K : Ω → ℝ}
    (hK : Measurable[hσ.measurableSpace] K) {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H)
    (hH_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω → H t ω = 0) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ K ω * H t ω) := by
  have heq : (fun t ω ↦ K ω * H t ω) =
      fun (t : ℝ≥0) ω ↦ if σ ω < (t : WithTop ℝ≥0) then K ω * H t ω else 0 := by
    ext t ω
    by_cases ht : σ ω < (t : WithTop ℝ≥0)
    · rw [ite_eq_left ht]
    · rw [ite_eq_right ht, hH_zero t ω (not_lt.mp ht), mul_zero]
  refine ⟨heq ▸ isStronglyPredictable_ite_lt_mul_of_measurable_stopped hσ hK
    hH.isStronglyPredictable, ?_⟩
  filter_upwards [hH.ae_memLp] with ω hm T
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hm' : MemLp (fun s ↦ H s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T
  exact hm'.const_mul (K ω)

private lemma brownianIntegrable_mul_of_bounded_stopped {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {g : Ω → ℝ}
    (hg : Measurable[hσ.measurableSpace] g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hH_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω → H t ω = 0) :
    BrownianIntegrable ℱ P (fun t ω ↦ g ω * H t ω) := by
  have heq : (fun t ω ↦ g ω * H t ω) =
      fun (t : ℝ≥0) ω ↦ if σ ω < (t : WithTop ℝ≥0) then g ω * H t ω else 0 := by
    ext t ω
    by_cases ht : σ ω < (t : WithTop ℝ≥0)
    · rw [ite_eq_left ht]
    · rw [ite_eq_right ht, hH_zero t ω (not_lt.mp ht), mul_zero]
  have hpred : IsStronglyPredictable ℱ (fun t ω ↦ g ω * H t ω) :=
    heq ▸ isStronglyPredictable_ite_lt_mul_of_measurable_stopped hσ hg hH.1
  refine ⟨hpred, fun R ↦ ?_⟩
  exact ((hH.2 R).const_mul (max C 0)).mono
    ((hpred.mono ℱ.predictable_le_prod).measurable.aestronglyMeasurable)
    (.of_forall fun q ↦ by
      dsimp only [Function.uncurry_def, Pi.smul_apply, smul_eq_mul]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
      exact mul_le_mul_of_nonneg_right ((hC q.2).trans (le_max_left _ _)) (abs_nonneg _))

private lemma brownianIntegrable_sum {ι : Type*} (s : Finset ι) {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] (G : ι → ℝ≥0 → Ω → ℝ)
    (hG : ∀ i ∈ s, BrownianIntegrable ℱ P (G i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, G i t ω) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  | @insert a s ha ih =>
    have ha_bi := hG a (Finset.mem_insert_self a s)
    have hs_bi := ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    have heq : (fun t ω ↦ ∑ i ∈ insert a s, G i t ω) =
        G a + fun t ω ↦ ∑ i ∈ s, G i t ω := by
      ext t ω
      exact Finset.sum_insert ha
    rw [heq]
    exact ha_bi.add hs_bi

private lemma itoIntegral_sum_indist {ι : Type*} (s : Finset ι) {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (G : ι → ℝ≥0 → Ω → ℝ)
    (hG : ∀ i ∈ s, BrownianIntegrable ℱ P (G i)) :
    hW.itoIntegral (fun t ω ↦ ∑ i ∈ s, G i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.itoIntegral (G i) t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = (0 : ℝ≥0 → Ω → ℝ) := rfl
    simp only [Finset.sum_empty]
    rw [h0]
    exact hW.itoIntegral_zero_indist hcW
  | @insert a s ha ih =>
    have ha_bi : BrownianIntegrable ℱ P (G a) := hG a (Finset.mem_insert_self a s)
    have hs_bi : ∀ i ∈ s, BrownianIntegrable ℱ P (G i) := fun i hi ↦
      hG i (Finset.mem_insert_of_mem hi)
    have hsum_bi : BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, G i t ω) :=
      brownianIntegrable_sum s G hs_bi
    have heq_ins : (fun t ω ↦ ∑ i ∈ insert a s, G i t ω) =
        G a + fun t ω ↦ ∑ i ∈ s, G i t ω := by
      ext t ω
      exact Finset.sum_insert ha
    rw [heq_ins]
    refine (hW.itoIntegral_add_indist hcW ha_bi hsum_bi).trans ?_
    filter_upwards [ih hs_bi] with ω hω t
    simp only [Pi.add_apply, hω t, Finset.sum_insert ha]

private lemma itoIntegral_indicator_mul_of_measurableSet_stopped {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hH_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω → H t ω = 0) (T : ℝ≥0) :
    hW.itoIntegral (fun t ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * H t ω) T =ᵐ[P]
      fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * hW.itoIntegral H T ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H_A : ℝ≥0 → Ω → ℝ := fun t ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * H t ω
  let H_Ac : ℝ≥0 → Ω → ℝ := fun t ω ↦ Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * H t ω
  have hind_bd (S : Set Ω) : ∀ ω, |S.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ S <;> simp [hω]
  have hH_A_bi : BrownianIntegrable ℱ P H_A :=
    brownianIntegrable_mul_of_bounded_stopped hσ (measurable_const.indicator hA) (hind_bd A)
      hH hH_zero
  have hH_Ac_bi : BrownianIntegrable ℱ P H_Ac :=
    brownianIntegrable_mul_of_bounded_stopped hσ (measurable_const.indicator hA.compl)
      (hind_bd Aᶜ) hH hH_zero
  have hsum_eq : H = H_A + H_Ac := by
    ext t ω
    simp only [Pi.add_apply, H_A, H_Ac]
    by_cases hω : ω ∈ A <;> simp [hω]
  have hadd := (hsum_eq ▸ hW.itoIntegral_add_indist hcW hH_A_bi hH_Ac_bi).ae_eq_eval T
  have hzA := hW.itoIntegral_eq_zero_on_event_ae hcW hH_A_bi T
  have hzAc := hW.itoIntegral_eq_zero_on_event_ae hcW hH_Ac_bi T
  filter_upwards [hadd, hzA, hzAc] with ω haddω hzAω hzAcω
  by_cases hω : ω ∈ A
  · have hAc0 : hW.itoIntegral H_Ac T ω = 0 := hzAcω fun s _ ↦ by
      dsimp only [H_Ac]
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), zero_mul]
    simp only [Pi.add_apply] at haddω
    rw [Set.indicator_of_mem hω, one_mul]
    linarith
  · have hA0 : hW.itoIntegral H_A T ω = 0 := hzAω fun s _ ↦ by
      dsimp only [H_A]
      rw [Set.indicator_of_notMem hω, zero_mul]
    rw [Set.indicator_of_notMem hω, zero_mul]
    exact hA0

private lemma itoIntegral_bounded_mul_of_measurable_stopped {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {K : Ω → ℝ} (hK : Measurable[hσ.measurableSpace] K)
    {N : ℕ} (hKN : ∀ ω, |K ω| ≤ (N : ℝ)) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hH_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω → H t ω = 0) (T : ℝ≥0) :
    hW.itoIntegral (fun t ω ↦ K ω * H t ω) T =ᵐ[P] fun ω ↦ K ω * hW.itoIntegral H T ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let A (m : ℕ) (k : ℤ) : Set Ω :=
    {ω | (k : ℝ) / (2 : ℝ) ^ m ≤ K ω ∧ K ω < ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m}
  let idx (m : ℕ) : Finset ℤ := Finset.Icc (-((N : ℤ) * 2 ^ m)) ((N : ℤ) * 2 ^ m)
  let s (m : ℕ) (ω : Ω) : ℝ :=
    ∑ k ∈ idx m, ((k : ℝ) / (2 : ℝ) ^ m) * (A m k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hA_meas (m : ℕ) (k : ℤ) : MeasurableSet[hσ.measurableSpace] (A m k) :=
    (hK measurableSet_Ici).inter (hK measurableSet_Iio)
  have hs_approx (m : ℕ) (ω : Ω) : |K ω - s m ω| ≤ (1 : ℝ) / (2 : ℝ) ^ m := by
    let k₀ : ℤ := ⌊K ω * (2 : ℝ) ^ m⌋
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hK_bd := abs_le.mp (hKN ω)
    have hk₀_mem : k₀ ∈ idx m := by
      simp only [idx, Finset.mem_Icc]
      refine ⟨Int.le_floor.mpr (by push_cast; nlinarith [hK_bd.1]), ?_⟩
      have hlt : (k₀ : ℝ) ≤ K ω * (2 : ℝ) ^ m := Int.floor_le _
      have hle : (k₀ : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ m := by nlinarith [hK_bd.2]
      have hle' : (k₀ : ℝ) ≤ (((N : ℤ) * 2 ^ m : ℤ) : ℝ) := by push_cast; exact hle
      exact_mod_cast hle'
    have hω_in : ω ∈ A m k₀ := by
      have h1 : (k₀ : ℝ) ≤ K ω * (2 : ℝ) ^ m := Int.floor_le _
      have h2 : K ω * (2 : ℝ) ^ m < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
      refine ⟨(div_le_iff₀ h2pos).mpr h1, ?_⟩
      rw [lt_div_iff₀ h2pos]
      push_cast
      exact h2
    have hω_not (k : ℤ) (hk : k ≠ k₀) : ω ∉ A m k := by
      intro hmem
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hk1 : k + 1 ≤ k₀ := Int.add_one_le_iff.mpr hlt
        have h1 : ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m ≤ (k₀ : ℝ) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast hk1) h2pos.le
        linarith [hmem.2, hω_in.1]
      · have hk1 : k₀ + 1 ≤ k := Int.add_one_le_iff.mpr hgt
        have h1 : ((k₀ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m ≤ (k : ℝ) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast hk1) h2pos.le
        linarith [hmem.1, hω_in.2]
    have hs_eq : s m ω = (k₀ : ℝ) / (2 : ℝ) ^ m := by
      dsimp only [s]
      rw [Finset.sum_eq_single k₀]
      · simp [hω_in]
      · intro k _ hkne
        simp [hω_not k hkne]
      · intro hnot
        exact absurd hk₀_mem hnot
    rw [hs_eq, abs_of_nonneg (sub_nonneg.mpr hω_in.1)]
    have hsub : ((k₀ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m - (k₀ : ℝ) / (2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by
      push_cast
      ring
    linarith [hω_in.2]
  have hs_meas (m : ℕ) : Measurable[hσ.measurableSpace] (s m) :=
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.indicator (hA_meas m k))
  have hs_bdd (m : ℕ) (ω : Ω) : |s m ω| ≤ (N : ℝ) + 1 := by
    have h1 : |K ω - s m ω| ≤ 1 :=
      (hs_approx m ω).trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
    have h2 := abs_sub_abs_le_abs_sub (s m ω) (K ω)
    rw [abs_sub_comm] at h2
    linarith [hKN ω]
  have hKH_bi : BrownianIntegrable ℱ P (fun t ω ↦ K ω * H t ω) :=
    brownianIntegrable_mul_of_bounded_stopped hσ hK hKN hH hH_zero
  have hsH_bi (m : ℕ) : BrownianIntegrable ℱ P (fun t ω ↦ s m ω * H t ω) :=
    brownianIntegrable_mul_of_bounded_stopped hσ (hs_meas m) (hs_bdd m) hH hH_zero
  have hs_ito (m : ℕ) :
      hW.itoIntegral (fun t ω ↦ s m ω * H t ω) T =ᵐ[P] fun ω ↦ s m ω * hW.itoIntegral H T ω := by
    let G (k : ℤ) (t : ℝ≥0) (ω : Ω) : ℝ :=
      ((k : ℝ) / (2 : ℝ) ^ m) * ((A m k).indicator (fun _ ↦ (1 : ℝ)) ω * H t ω)
    have hG_bi (k : ℤ) (_ : k ∈ idx m) : BrownianIntegrable ℱ P (G k) := by
      have heq_k : G k = fun t ω ↦
          (((k : ℝ) / (2 : ℝ) ^ m) * (A m k).indicator (fun _ ↦ (1 : ℝ)) ω) * H t ω := by
        ext t ω; dsimp only [G]; ring
      rw [heq_k]
      exact brownianIntegrable_mul_of_bounded_stopped hσ
        (measurable_const.mul (measurable_const.indicator (hA_meas m k)))
        (fun ω ↦ by
          dsimp only [Pi.mul_apply]
          rw [abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          by_cases hω : ω ∈ A m k <;> simp [hω])
        hH hH_zero
    have heq_G : (fun t ω ↦ s m ω * H t ω) = fun t ω ↦ ∑ k ∈ idx m, G k t ω := by
      ext t ω
      simp only [s, Finset.sum_mul, G, mul_assoc]
    have hterm_ind (k : ℤ) :
        hW.itoIntegral (G k) T =ᵐ[P] fun ω ↦
          ((k : ℝ) / (2 : ℝ) ^ m) *
            ((A m k).indicator (fun _ ↦ (1 : ℝ)) ω * hW.itoIntegral H T ω) := by
      have hA_bi : BrownianIntegrable ℱ P
          (fun t ω ↦ (A m k).indicator (fun _ ↦ (1 : ℝ)) ω * H t ω) :=
        brownianIntegrable_mul_of_bounded_stopped hσ
          (measurable_const.indicator (hA_meas m k)) (C := 1)
          (fun ω ↦ by by_cases hω : ω ∈ A m k <;> simp [hω]) hH hH_zero
      have hmul := (hW.itoIntegral_const_mul_indist hcW hA_bi ((k : ℝ) / (2 : ℝ) ^ m)).ae_eq_eval T
      have hind := itoIntegral_indicator_mul_of_measurableSet_stopped hW hcW hσ (hA_meas m k)
        hH hH_zero T
      filter_upwards [hmul, hind] with ω hmω hiω
      exact hmω.trans (congrArg (((k : ℝ) / (2 : ℝ) ^ m) * ·) hiω)
    rw [heq_G]
    filter_upwards [(itoIntegral_sum_indist (idx m) hW hcW G hG_bi).ae_eq_eval T,
      ae_all_iff.mpr fun k : idx m ↦ hterm_ind k.1] with ω hsum hterm
    rw [hsum]
    dsimp only [s]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hterm ⟨k, hk⟩, mul_assoc]
  let f (m : ℕ) (ω : Ω) : ℝ := s m ω * hW.itoIntegral H T ω
  let g₁ (ω : Ω) : ℝ := hW.itoIntegral (fun t ω' ↦ K ω' * H t ω') T ω
  let g₂ (ω : Ω) : ℝ := K ω * hW.itoIntegral H T ω
  have hI_mem : MemLp (hW.itoIntegral H T) 2 P := hW.memLp_itoIntegral hcW hH T
  have hf_mem (m : ℕ) : MemLp (f m) 2 P :=
    (hI_mem.const_mul ((N : ℝ) + 1)).mono
      (((hs_meas m).mono hσ.measurableSpace_le le_rfl).aestronglyMeasurable.mul
        hI_mem.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        dsimp only [f]
        have hN1 : |((N : ℝ) + 1)| = (N : ℝ) + 1 := abs_of_nonneg (by positivity)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, hN1]
        exact mul_le_mul_of_nonneg_right (hs_bdd m ω) (abs_nonneg _))
  have hg₁_mem : MemLp g₁ 2 P := hW.memLp_itoIntegral hcW hKH_bi T
  have hg₂_mem : MemLp g₂ 2 P :=
    (hI_mem.const_mul (N : ℝ)).mono
      ((hK.mono hσ.measurableSpace_le le_rfl).aestronglyMeasurable.mul
        hI_mem.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        dsimp only [g₂]
        have hN0 : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, hN0]
        exact mul_le_mul_of_nonneg_right (hKN ω) (abs_nonneg _))
  have hhalf_tend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  have ht₁ : Tendsto (fun m ↦ eLpNorm (f m - g₁) 2 P) atTop (𝓝 0) := by
    let C_H : ℝ≥0∞ := eLpNorm (Function.uncurry H) 2 ((timeMeasure T).prod P)
    have hC_H : C_H ≠ ⊤ := (hH.memLp_timeMeasure T).eLpNorm_ne_top
    have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ m) * C_H)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hhalf_tend (Or.inr hC_H)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) (fun m ↦ ?_)
    have hcongr : f m - g₁ =ᵐ[P] hW.itoIntegral
        ((fun t ω ↦ s m ω * H t ω) - (fun t ω ↦ K ω * H t ω)) T := by
      filter_upwards [hs_ito m,
        (hW.itoIntegral_sub_indist hcW (hsH_bi m) hKH_bi).ae_eq_eval T] with ω h1 h2
      simp only [Pi.sub_apply, f, g₁] at h1 h2 ⊢
      linarith
    rw [eLpNorm_congr_ae hcongr, hW.eLpNorm_itoIntegral_eq hcW ((hsH_bi m).sub hKH_bi) T]
    have hsm_aem : AEStronglyMeasurable
        (Function.uncurry ((fun t ω ↦ s m ω * H t ω) - (fun t ω ↦ K ω * H t ω)))
        ((timeMeasure T).prod P) :=
      (((hsH_bi m).sub hKH_bi).1.mono ℱ.predictable_le_prod).aestronglyMeasurable
    have hmono : eLpNorm (Function.uncurry ((fun t ω ↦ s m ω * H t ω) - (fun t ω ↦ K ω * H t ω)))
        2 ((timeMeasure T).prod P) ≤
        eLpNorm (((1 : ℝ) / (2 : ℝ) ^ m) • Function.uncurry H) 2 ((timeMeasure T).prod P) := by
      refine eLpNorm_mono_eNorm hsm_aem fun p ↦ ?_
      dsimp only [Function.uncurry_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← sub_mul, eNorm_mul, eNorm_mul]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      have hpos_m : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ m := by positivity
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal hpos_m, abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (hs_approx m p.2)
    refine hmono.trans_eq ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
  have ht₂ : Tendsto (fun m ↦ eLpNorm (f m - g₂) 2 P) atTop (𝓝 0) := by
    let C_I : ℝ≥0∞ := eLpNorm (hW.itoIntegral H T) 2 P
    have hC_I : C_I ≠ ⊤ := hI_mem.eLpNorm_ne_top
    have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ m) * C_I)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hhalf_tend (Or.inr hC_I)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) (fun m ↦ ?_)
    have hmono : eLpNorm (f m - g₂) 2 P ≤
        eLpNorm (((1 : ℝ) / (2 : ℝ) ^ m) • hW.itoIntegral H T) 2 P := by
      refine eLpNorm_mono_eNorm ((hf_mem m).aestronglyMeasurable.sub hg₂_mem.aestronglyMeasurable)
        fun ω ↦ ?_
      dsimp only [Pi.sub_apply, f, g₂, Pi.smul_apply, smul_eq_mul]
      rw [← sub_mul, eNorm_mul, eNorm_mul]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      have hpos_m : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ m := by positivity
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal hpos_m, abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (hs_approx m ω)
    refine hmono.trans_eq ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
  exact ae_eq_of_tendsto_eLpNorm_two hf_mem hg₁_mem hg₂_mem ht₁ ht₂

/-- Pathwise stochastic-integral factoring: if `K` is `hσ.measurableSpace`-measurable and
`H ∈ LocallyBrownianIntegrable ℱ P` vanishes on `⟦0, σ⟧`, then
`hW.localItoIntegral (fun t ω ↦ K ω * H t ω) ≡ᵐ[P] fun t ω ↦ K ω * hW.localItoIntegral H t ω`. -/
theorem localItoIntegral_mul_stoppedMeasurable {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {K : Ω → ℝ} (hK : Measurable[hσ.measurableSpace] K)
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H)
    (hH_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω → H t ω = 0) :
    hW.localItoIntegral (fun t ω ↦ K ω * H t ω) ≡ᵐ[P]
      fun t ω ↦ K ω * hW.localItoIntegral H t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hKH_loc := locallyBrownianIntegrable_mul_of_measurable_stopped hσ hK hH hH_zero
  have hcont_lhs := hW.ae_continuous_localItoIntegral hcW hKH_loc
  have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦ K ω * hW.localItoIntegral H t ω) :=
    (hW.ae_continuous_localItoIntegral hcW hH).mono fun _ hω ↦ continuous_const.mul hω
  rw [indist_iff_forall_ae_eq hcont_lhs hcont_rhs]
  intro T
  let K_N (N : ℕ) (ω : Ω) : ℝ := {ω' | |K ω'| ≤ (N : ℝ)}.indicator K ω
  have hK_N_meas (N : ℕ) : Measurable[hσ.measurableSpace] (K_N N) :=
    hK.indicator ((continuous_abs.measurable.comp hK) measurableSet_Iic)
  have hK_N_bd (N : ℕ) (ω : Ω) : |K_N N ω| ≤ (N : ℝ) := by
    dsimp only [K_N]
    by_cases hω : |K ω| ≤ (N : ℝ)
    · rwa [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, abs_zero]
      positivity
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let H_m (m : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := if (t : WithTop ℝ≥0) ≤ τ m ω then H t ω else 0
  have hHm_zero (m : ℕ) (t : ℝ≥0) (ω : Ω) (ht : (t : WithTop ℝ≥0) ≤ σ ω) : H_m m t ω = 0 := by
    dsimp only [H_m]
    split_ifs <;> [exact hH_zero t ω ht; rfl]
  have hKNHm_bi (N m : ℕ) : BrownianIntegrable ℱ P (fun t ω ↦ K_N N ω * H_m m t ω) :=
    brownianIntegrable_mul_of_bounded_stopped hσ (hK_N_meas N) (hK_N_bd N)
      (hτ_bi m) (hHm_zero m)
  have hstep1 (N m : ℕ) : ∀ᵐ ω ∂P,
      (∀ s ∈ Ioc 0 T, K ω * H s ω = K_N N ω * H_m m s ω) →
        hW.localItoIntegral (fun t ω ↦ K ω * H t ω) T ω =
          hW.itoIntegral (fun t ω ↦ K_N N ω * H_m m t ω) T ω :=
    hW.localItoIntegral_eq_itoIntegral_on_event_ae hcW hKH_loc (hKNHm_bi N m) T
  have hstep2 (m : ℕ) : ∀ᵐ ω ∂P,
      (∀ s ∈ Ioc 0 T, H s ω = H_m m s ω) →
        hW.localItoIntegral H T ω = hW.itoIntegral (H_m m) T ω :=
    hW.localItoIntegral_eq_itoIntegral_on_event_ae hcW hH (hτ_bi m) T
  have hstep3 (N m : ℕ) :
      hW.itoIntegral (fun t ω ↦ K_N N ω * H_m m t ω) T =ᵐ[P]
        fun ω ↦ K_N N ω * hW.itoIntegral (H_m m) T ω :=
    itoIntegral_bounded_mul_of_measurable_stopped hW hcW hσ (hK_N_meas N) (hK_N_bd N)
      (hτ_bi m) (hHm_zero m) T
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun p : ℕ × ℕ ↦ hstep1 p.1 p.2,
    ae_all_iff.mpr fun m ↦ hstep2 m,
    ae_all_iff.mpr fun p : ℕ × ℕ ↦ hstep3 p.1 p.2] with ω htop h1 h2 h3
  obtain ⟨N, hN⟩ := exists_nat_ge |K ω|
  obtain ⟨m, hm⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
  have hKeq : K_N N ω = K ω := Set.indicator_of_mem hN K
  have heq_Hm : ∀ s ∈ Ioc 0 T, H s ω = H_m m s ω := fun s hs ↦ by
    dsimp only [H_m]
    exact (ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hm.le)).symm
  have heq_KHm : ∀ s ∈ Ioc 0 T, K ω * H s ω = K_N N ω * H_m m s ω := fun s hs ↦ by
    rw [hKeq, heq_Hm s hs]
  rw [h1 (N, m) heq_KHm, h3 (N, m), hKeq, ← h2 m heq_Hm]

/-- Multiplying a post-stopping vanishing Itô process by an `hσ.measurableSpace`-measurable
random variable `K` preserves `IsItoProcess` with drift `K * μ` and diffusion `K * θ`. -/
theorem itoProcess_mul_ite_lt {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {K : Ω → ℝ}
    (hK : Measurable[hσ.measurableSpace] K) {X μ θ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ θ)
    (hX_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω → X t ω = 0)
    (hμ_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω → μ t ω = 0)
    (hθ_zero : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ σ ω → θ t ω = 0) :
    IsItoProcess ℱ W P (fun t ω ↦ K ω * X t ω) (fun t ω ↦ K ω * μ t ω)
      (fun t ω ↦ K ω * θ t ω) := by
  have heqX : (fun t ω ↦ K ω * X t ω) =
      fun (t : ℝ≥0) ω ↦ if σ ω < (t : WithTop ℝ≥0) then K ω * X t ω else 0 := by
    ext t ω
    by_cases ht : σ ω < (t : WithTop ℝ≥0) <;>
      [rw [ite_eq_left ht]; rw [ite_eq_right ht, hX_zero t ω (not_lt.mp ht), mul_zero]]
  have heqμ : (fun t ω ↦ K ω * μ t ω) =
      fun (t : ℝ≥0) ω ↦ if σ ω < (t : WithTop ℝ≥0) then K ω * μ t ω else 0 := by
    ext t ω
    by_cases ht : σ ω < (t : WithTop ℝ≥0) <;>
      [rw [ite_eq_left ht]; rw [ite_eq_right ht, hμ_zero t ω (not_lt.mp ht), mul_zero]]
  refine ⟨hX.isFilteredPreBrownian, hX.ae_continuous_W,
    heqX ▸ isStronglyPredictable_ite_lt_mul_of_measurable_stopped hσ hK hX.isStronglyPredictable_X,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    heqμ ▸ isStronglyPredictable_ite_lt_mul_of_measurable_stopped hσ hK
      hX.stronglyPredictable_drift,
    hX.ae_integrableOn_drift.mono fun ω hi T ↦ (hi T).const_mul (K ω),
    locallyBrownianIntegrable_mul_of_measurable_stopped hσ hK hX.locallyBrownianIntegrable_diff
      hθ_zero,
    ?_⟩
  have hloc := localItoIntegral_mul_stoppedMeasurable hX.isFilteredPreBrownian
    hX.ae_continuous_W hσ hK hX.locallyBrownianIntegrable_diff hθ_zero
  filter_upwards [hX.eq_indist, hloc] with ω hω hlocω t
  have hX0 : X 0 ω = 0 := hX_zero 0 ω (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)
  have hωt := hω t
  rw [hX0, zero_add] at hωt
  change K ω * X t ω = K ω * X 0 ω + (∫ s in Ioc 0 t, K ω * μ s ω ∂nnvolume) +
    hX.isFilteredPreBrownian.localItoIntegral (fun t ω ↦ K ω * θ t ω) t ω
  rw [hX0, mul_zero, zero_add, integral_const_mul, hlocω t, hωt, mul_add]

end StoppedIntegral

/-! ### Strong Markov factorization on complete filtrations -/

section StrongMarkovFactor

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- On a `P`-complete filtration, `contMod W 0` is a filtered pre-Brownian motion `P`-a.s. equal
to `W` with everywhere-continuous sample paths. -/
theorem isFilteredPreBrownianReal_contMod {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    IsFilteredPreBrownianReal ℱ (contMod W 0) P :=
  hW.congr (contMod_adapted hW.adapted hcW 0)
    fun t ↦ (contMod_ae_eq hcW 0).mono fun _ hω ↦ (hω t).symm

/-- Joint `(t, ω)`-measurability of `shiftedBrownian (contMod W 0) σ` for a bounded stopping
time `σ ≤ h`. -/
theorem shiftedBrownian_contMod_joint_measurable {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {h : ℝ≥0} (hσ_le : ∀ ω, σ ω ≤ (h : WithTop ℝ≥0)) :
    Measurable (Function.uncurry (shiftedBrownian (contMod W 0) σ)) := by
  let W' : ℝ≥0 → Ω → ℝ := contMod W 0
  have hW' := isFilteredPreBrownianReal_contMod hW hcW
  have hcW' : ∀ ω, Continuous (fun t ↦ W' t ω) := contMod_continuous W 0
  have hW'_pred : IsStronglyPredictable ℱ W' :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hW'.adapted t).stronglyMeasurable) hcW'
  have hW'_meas : Measurable (Function.uncurry W') :=
    (hW'_pred.mono ℱ.predictable_le_prod).measurable
  have huntop_eq : (fun ω ↦ (σ ω).untopD 0) = fun ω ↦ (σ ω).untopA := by
    ext ω
    have hfin : σ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top h))
    cases hσ_eq : σ ω with
    | top => exact absurd hσ_eq hfin
    | coe u => rfl
  have huntop_meas : Measurable (fun ω ↦ (σ ω).untopD 0) := by
    rw [huntop_eq]
    exact measurable_untopA_of_isStoppingTime hσ hσ_le
  have heq : Function.uncurry (shiftedBrownian W' σ) =
      fun p : ℝ≥0 × Ω ↦ W' (p.1 + (σ p.2).untopD 0) p.2 - W' ((σ p.2).untopD 0) p.2 := rfl
  rw [heq]
  exact (hW'_meas.comp ((measurable_fst.add (huntop_meas.comp measurable_snd)).prodMk
    measurable_snd)).sub
    (hW'_meas.comp ((huntop_meas.comp measurable_snd).prodMk measurable_snd))

/-- **Strong Markov integral factorization**: for an `hσ.measurableSpace`-measurable nonnegative
function `f` and a jointly measurable `φ`, the expectation of
`f * ∫_S φ(r, shiftedBrownian (contMod W 0) σ r) dr` factors into `(∫ f dP)` times the
`nnvolume × P`-integral of `φ(r, shiftedBrownian (contMod W 0) σ r)`. -/
theorem lintegral_stopped_mul_shiftedBrownian_eq {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {h : ℝ≥0} (hσ_le : ∀ ω, σ ω ≤ (h : WithTop ℝ≥0))
    {f : Ω → ℝ≥0∞} (hf : Measurable[hσ.measurableSpace] f)
    {φ : ℝ≥0 → ℝ → ℝ≥0∞} (hφ : Measurable (Function.uncurry φ))
    {S : Set ℝ≥0} (hS : MeasurableSet S) :
    ∫⁻ ω, f ω * ∫⁻ r in S, φ r (shiftedBrownian (contMod W 0) σ r ω) ∂nnvolume ∂P =
      (∫⁻ ω, f ω ∂P) *
        ∫⁻ r in S, ∫⁻ ω, φ r (shiftedBrownian (contMod W 0) σ r ω) ∂P ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let W' : ℝ≥0 → Ω → ℝ := contMod W 0
  have hW' := isFilteredPreBrownianReal_contMod hW hcW
  have hcW' : ∀ ω, Continuous (fun t ↦ W' t ω) := contMod_continuous W 0
  have hW'_meas : ∀ s, Measurable (W' s) := fun s ↦ (hW'.adapted s).mono (ℱ.le s) le_rfl
  have hσ_fin : ∀ᵐ ω ∂P, σ ω ≠ ⊤ :=
    .of_forall fun ω ↦ ne_of_lt (lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top h))
  have hind := hW'.indep_shiftedBrownian_stoppedMeasurableSpace hcW' hσ hσ_fin
  have hsh_joint := shiftedBrownian_contMod_joint_measurable hW hcW hσ hσ_le
  have hφ_joint : Measurable (fun p : ℝ≥0 × Ω ↦ φ p.1 (shiftedBrownian W' σ p.1 p.2)) :=
    hφ.comp (measurable_fst.prodMk hsh_joint)
  have hΨ_meas : Measurable (fun p : ℝ≥0 × Ω ↦ f p.2 * φ p.1 (shiftedBrownian W' σ p.1 p.2)) :=
    ((hf.mono hσ.measurableSpace_le le_rfl).comp measurable_snd).mul hφ_joint
  have hslice_eq (r : ℝ≥0) :
      ∫⁻ ω, f ω * φ r (shiftedBrownian W' σ r ω) ∂P =
        (∫⁻ ω, f ω ∂P) * ∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P := by
    have hMsh_le :
        MeasurableSpace.comap (fun ω t ↦ shiftedBrownian W' σ t ω) inferInstance ≤ mΩ :=
      measurable_iff_comap_le.mp
        (measurable_pi_iff.mpr fun t ↦ measurable_shiftedBrownian hW'_meas hcW' hσ t)
    have hφr : Measurable[MeasurableSpace.comap
        (fun ω t ↦ shiftedBrownian W' σ t ω) inferInstance]
        (fun ω ↦ φ r (shiftedBrownian W' σ r ω)) := by
      have hcoord : Measurable (fun w : ℝ≥0 → ℝ ↦ φ r (w r)) :=
        (hφ.comp (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply r)
      have hsh_m : Measurable[MeasurableSpace.comap
          (fun ω t ↦ shiftedBrownian W' σ t ω) inferInstance]
          (fun ω t ↦ shiftedBrownian W' σ t ω) :=
        measurable_iff_comap_le.mpr le_rfl
      exact hcoord.comp hsh_m
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      hσ.measurableSpace_le hMsh_le hind.symm hf hφr
  have houter_meas : Measurable (fun r : ℝ≥0 ↦ ∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P) :=
    hφ_joint.lintegral_prod_right'
  have hinner_fac :
      (fun ω ↦ f ω * ∫⁻ r in S, φ r (shiftedBrownian W' σ r ω) ∂nnvolume) =
        fun ω ↦ ∫⁻ r in S, f ω * φ r (shiftedBrownian W' σ r ω) ∂nnvolume := by
    ext ω
    have hmeas_r : Measurable (fun r ↦ φ r (shiftedBrownian W' σ r ω)) :=
      hφ_joint.comp (measurable_id.prodMk measurable_const)
    exact (lintegral_const_mul (f ω) hmeas_r).symm
  rw [hinner_fac, ← lintegral_prod_symm (μ := nnvolume.restrict S) (ν := P)
      (fun p ↦ f p.2 * φ p.1 (shiftedBrownian W' σ p.1 p.2)) hΨ_meas.aemeasurable,
    lintegral_prod _ hΨ_meas.aemeasurable]
  calc ∫⁻ r in S, ∫⁻ ω, f ω * φ r (shiftedBrownian W' σ r ω) ∂P ∂nnvolume
      = ∫⁻ r in S, (∫⁻ ω, f ω ∂P) * ∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P ∂nnvolume :=
        setLIntegral_congr_fun hS fun r _ ↦ hslice_eq r
    _ = (∫⁻ ω, f ω ∂P) * ∫⁻ r in S, ∫⁻ ω, φ r (shiftedBrownian W' σ r ω) ∂P ∂nnvolume :=
        lintegral_const_mul _ houter_meas

end StrongMarkovFactor

end Papers.arxiv_2508_02596
