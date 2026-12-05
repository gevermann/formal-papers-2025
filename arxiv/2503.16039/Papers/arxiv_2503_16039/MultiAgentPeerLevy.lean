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

public import Papers.arxiv_2503_16039.JumpExpectation
public import Papers.arxiv_2503_16039.MeyerMarket
public import Papers.arxiv_2503_16039.PredictableCampbell

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Peer Geometric Mean Wealth Lévy Structure and Uniform Jump Majorants

Section 2.3 of arXiv:2503.16039 (Bank & Sedrakjan), part 1:

* Projection accessors for `HasMultiAgentDrivers` and finite-signal disintegration helpers.
* Peer mean drift (`peerMeanDrift`), common volatility (`peerMeanCommonVol`), idiosyncratic
  variance (`peerMeanIdioVolSq`), jump multiplier (`peerMeanJumpFactor`), and initial geometric
  mean (`peerInitialGeomMean`).
* Uniform `L^p(ν)` jump majorants (`exists_uniform_jump_majorant`,
  `exists_integrable_rpow_jump_majorants`).
* Exponential Lévy formula for peers' geometric mean wealth (`peerGeometricMeanWealth_eq_exp_levy`,
  `\eqref{eq:averageLevyStructure}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 0. Driver Accessors and Finite-Range Measurability Helpers -/

section AccessorsAndHelpers

section Drivers
variable {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

theorem HasMultiAgentDrivers.isProbabilityMeasure (h : HasMultiAgentDrivers P ℱ B N ν) :
    IsProbabilityMeasure P :=
  (hasMultiAgentDrivers_iff P ℱ B N ν).mp h |>.1

theorem HasMultiAgentDrivers.satisfiesStandardHypotheses (h : HasMultiAgentDrivers P ℱ B N ν) :
    ℱ.SatisfiesStandardHypotheses P :=
  (hasMultiAgentDrivers_iff P ℱ B N ν).mp h |>.2.1

theorem HasMultiAgentDrivers.isFilteredIndepPreBrownian (h : HasMultiAgentDrivers P ℱ B N ν) :
    IsFilteredIndepPreBrownian ℱ B P :=
  (hasMultiAgentDrivers_iff P ℱ B N ν).mp h |>.2.2.1

theorem HasMultiAgentDrivers.ae_continuous (h : HasMultiAgentDrivers P ℱ B N ν) :
    ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) :=
  (hasMultiAgentDrivers_iff P ℱ B N ν).mp h |>.2.2.2.1

theorem HasMultiAgentDrivers.isPoissonRandomMeasure (h : HasMultiAgentDrivers P ℱ B N ν) :
    IsPoissonRandomMeasure P N (nnvolume.prod ν) :=
  (hasMultiAgentDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.1

theorem HasMultiAgentDrivers.measurable_N_Ioc (h : HasMultiAgentDrivers P ℱ B N ν) :
    ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A → A ⊆ Set.Ioc 0 s ×ˢ Set.univ →
      Measurable[ℱ s] (fun ω ↦ N ω A) :=
  (hasMultiAgentDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.2.1

theorem HasMultiAgentDrivers.indep_N_restrict (h : HasMultiAgentDrivers P ℱ B N ν) :
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P :=
  (hasMultiAgentDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.2.2.1

theorem HasMultiAgentDrivers.indepFun_BN (h : HasMultiAgentDrivers P ℱ B N ν) :
    IndepFun (fun ω k t ↦ B k t ω) N P :=
  (hasMultiAgentDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.2.2.2.1

theorem HasMultiAgentDrivers.indep_sup_BN_restrict (h : HasMultiAgentDrivers P ℱ B N ν) :
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep ((MeasurableSpace.comap
      (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔ (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance)) (ℱ s) P :=
  (hasMultiAgentDrivers_iff P ℱ B N ν).mp h |>.2.2.2.2.2.2.2.2

end Drivers

theorem measurable_comp_of_finite_range {E : Type*} [MeasurableSpace E]
    {ζ : E → ℝ} (hζ : Measurable ζ) (hfin : (Set.range ζ).Finite) (g : ℝ → ℝ) :
    Measurable (fun e ↦ g (ζ e)) := by
  classical
  have heq : (fun e ↦ g (ζ e)) = fun e ↦ ∑ z ∈ hfin.toFinset, if z = ζ e then g z else 0 := by
    ext e; rw [Finset.sum_ite_eq']
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (hfin.mem_toFinset.mpr ⟨e, rfl⟩) h).symm
  exact heq ▸ Finset.measurable_sum _ fun _ _ ↦
    Measurable.ite (measurableSet_eq_fun measurable_const hζ) measurable_const measurable_const

theorem measurable_override_finite {S : Set ℝ} {_ : DecidablePred (· ∈ S)} (hS : S.Finite)
    {g f : ℝ → ℝ} (hf : Measurable f) : Measurable (fun z ↦ if z ∈ S then g z else f z) := by
  classical
  have heq : (fun z ↦ if z ∈ S then g z else f z) =
      fun z ↦ if z ∈ S then (∑ w ∈ hS.toFinset, if w = z then g w else 0) else f z := by
    ext z; split_ifs with hz
    · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (hS.mem_toFinset.mpr hz) h]
    · rfl
  exact heq ▸ Measurable.ite hS.measurableSet (Finset.measurable_sum _ fun _ _ ↦
    Measurable.ite (measurableSet_eq_fun measurable_const measurable_id)
      measurable_const measurable_const) hf

theorem single_jump_lower_bound_ae {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν] {ty : InvestorType E}
    (hfin : (Set.range ty.ζ).Finite) {barPhi : ℝ → Set ℝ}
    (hPhi : IsAdmissiblePosIntervals ν ty.η ty.ζ
      (signalKernel ν ty.η ty.ζ ty.η_meas ty.ζ_meas) barPhi) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᵐ e ∂ν, ∀ x ∈ barPhi (ty.ζ e), δ ≤ 1 + x * ty.η e := by
  classical
  let K := signalKernel ν ty.η ty.ζ ty.η_meas ty.ζ_meas
  have hS_fin : (insert (0 : ℝ) (Set.range ty.ζ)).Finite := Set.Finite.insert 0 hfin
  let S : Finset ℝ := hS_fin.toFinset
  have hSne : S.attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr ⟨0, hS_fin.mem_toFinset.mpr (Set.mem_insert 0 _)⟩
  choose δz hδz_pos hδz_le1 _ hδz_zero hδz_nz using fun z : {z // z ∈ S} ↦
    signal_jump_factor_lower_bound ν ty.ζ ty.η_meas K hPhi (hS_fin.mem_toFinset.mp z.2)
  let δ : ℝ := S.attach.inf' hSne δz
  refine ⟨δ, (Finset.lt_inf'_iff hSne).mpr fun z _ ↦ hδz_pos z,
    (Finset.inf'_le δz hSne.choose_spec).trans (hδz_le1 _), ?_⟩
  have hfib_ae : ∀ z ∈ S.attach, ∀ᵐ e ∂ν, ty.ζ e = z.1 →
      ∀ x ∈ barPhi z.1, δ ≤ 1 + x * ty.η e := by
    intro z hzS; have hle_δ : δ ≤ δz z := Finset.inf'_le δz hzS
    have hm_fib : MeasurableSet {e : E | ty.ζ e = z.1} := ty.ζ_meas (measurableSet_singleton z.1)
    by_cases hz0 : z.1 = 0
    · filter_upwards [(ae_restrict_iff' hm_fib).mp (hz0 ▸ hδz_zero z hz0)] with e he hze x hx
      exact hle_δ.trans (he hze x (hz0 ▸ hx))
    · by_cases hν_pos : 0 < ν {e | ty.ζ e = z.1}
      · have hKeq := signalKernel_eq_atom_of_pos ν ty.η ty.ζ ty.η_meas ty.ζ_meas hz0 hν_pos
        have haeK := hδz_nz z hz0
        have hae_res : ∀ᵐ e ∂(ν.restrict {e | ty.ζ e = z.1}),
            ∀ x ∈ barPhi z.1, δz z ≤ 1 + x * ty.η e := by
          rw [ae_iff] at haeK ⊢
          rw [show K z.1 = _ from hKeq, smul_apply, smul_eq_mul, mul_eq_zero] at haeK
          exact haeK.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top ν _))
        filter_upwards [(ae_restrict_iff' hm_fib).mp hae_res] with e he hze x hx
        exact hle_δ.trans (he hze x hx)
      · filter_upwards [ae_iff.mpr (show ν {e | ¬(ty.ζ e ≠ z.1)} = 0 by
          simpa using le_antisymm (le_of_not_gt hν_pos) bot_le)] with e he hze
        exact absurd hze he
  filter_upwards [(ae_ball_iff S.attach.countable_toSet).mpr hfib_ae] with e he
  exact he ⟨ty.ζ e, hS_fin.mem_toFinset.mpr (Set.mem_insert_of_mem _ (Set.mem_range_self e))⟩
    (Finset.mem_attach _ _) rfl

theorem jump_lower_bound_all_types {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ j : Fin (n + 1), ∀ᵐ e ∂ν, ∀ x ∈ barPhi j ((ty j).ζ e), δ ≤ 1 + x * (ty j).η e := by
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  choose δj hδj_pos hδj_le1 hδj_ae using fun j : Fin (n + 1) ↦
    single_jump_lower_bound_ae (hTy'.2.2.2.1 j) (hPhi j)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
  refine ⟨δ, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j,
    (Finset.inf'_le δj (Finset.mem_univ 0)).trans (hδj_le1 0), fun j ↦ ?_⟩
  exact (hδj_ae j).mono fun e he x hx ↦ (Finset.inf'_le δj (Finset.mem_univ j)).trans (he x hx)

theorem barPhi_Icc {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {ν : Measure E} [IsFiniteMeasure ν] {ty : InvestorType E} {barPhi : ℝ → Set ℝ}
    (hPhi : IsAdmissiblePosIntervals ν ty.η ty.ζ
      (signalKernel ν ty.η ty.ζ ty.η_meas ty.ζ_meas) barPhi)
    {z : ℝ} (hz : z ∈ insert 0 (Set.range ty.ζ)) :
    ∃ l u : ℝ, l ≤ u ∧ barPhi z = Set.Icc l u := by
  obtain ⟨l, u, hlu, hbar, _⟩ := (isAdmissiblePosIntervals_iff _ _ _ _ _).mp hPhi z hz
  exact ⟨l, u, hlu, hbar⟩

/-- Finite set of active nonzero signal atoms `z ∈ range ζ \ {0}` with `ν {ζ = z} > 0`. -/
def activeAtomsFinset {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (ζ : E → ℝ) (hfin : (Set.range ζ).Finite) : Finset ℝ := by
  classical exact hfin.toFinset.filter (fun z ↦ z ≠ 0 ∧ 0 < ν {e | ζ e = z})

theorem mem_activeAtomsFinset {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {ζ : E → ℝ} {hfin : (Set.range ζ).Finite} {z : ℝ} :
    z ∈ activeAtomsFinset ν ζ hfin ↔ z ∈ Set.range ζ ∧ z ≠ 0 ∧ 0 < ν {e | ζ e = z} := by
  classical simp only [activeAtomsFinset, Finset.mem_filter, Set.Finite.mem_toFinset]

theorem ae_mem_activeAtomsFinset_of_ne_zero {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {ζ : E → ℝ} (hfin : (Set.range ζ).Finite) :
    ∀ᵐ e ∂ν, ζ e ≠ 0 → ζ e ∈ activeAtomsFinset ν ζ hfin := by
  classical
  let Bad0 := ⋃ z ∈ hfin.toFinset.filter (fun w ↦ w ≠ 0 ∧ ν {e | ζ e = w} = 0),
    {e : E | ζ e = z}
  have hnull : ν Bad0 = 0 := (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
    fun w hw ↦ (Finset.mem_filter.mp hw).2.2
  have hsub : {e : E | ¬(ζ e ≠ 0 → ζ e ∈ activeAtomsFinset ν ζ hfin)} ⊆ Bad0 := by
    intro e he; simp only [Set.mem_ofPred_eq, not_imp, mem_activeAtomsFinset] at he
    have h0 : ν {e' | ζ e' = ζ e} = 0 := by
      by_contra hne; exact he.2 ⟨⟨e, rfl⟩, he.1, pos_iff_ne_zero.mpr hne⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨hfin.mem_toFinset.mpr ⟨e, rfl⟩, he.1, h0⟩) rfl
  exact ae_iff.mpr (measure_mono_null hsub hnull)

theorem setIntegral_compl_zero_signalMeasure_eq_sum {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] {ζ : E → ℝ} (hζ : Measurable ζ)
    (hfin : (Set.range ζ).Finite) (g : ℝ → ℝ) :
    ∫ z in ({0}ᶜ : Set ℝ), g z ∂(signalMeasure ν ζ) =
      ∑ z ∈ activeAtomsFinset ν ζ hfin, ν.real {e | ζ e = z} * g z := by
  classical
  set S := activeAtomsFinset ν ζ hfin
  set μ₀ := (signalMeasure ν ζ).restrict ({0}ᶜ : Set ℝ)
  have hae : ∀ᵐ z ∂μ₀, z ∈ (S : Set ℝ) := by
    rw [ae_iff, show {a : ℝ | ¬a ∈ (S : Set ℝ)} = (S : Set ℝ)ᶜ from rfl,
      Measure.restrict_apply S.measurableSet.compl,
      signalMeasure_apply ν hζ.aemeasurable (S.measurableSet.compl.inter
        (measurableSet_singleton 0).compl)]
    exact measure_mono_null (fun e he ↦ by
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff] at he
      exact fun h ↦ he.1 (h he.2)) (ae_iff.mp (ae_mem_activeAtomsFinset_of_ne_zero ν hfin))
  have heq : ∫ z, g z ∂μ₀ = ∫ z in (S : Set ℝ), g z ∂μ₀ := by
    rw [← setIntegral_univ]; exact setIntegral_congr_set (hae.mono fun z hz ↦ by simp [S, hz])
  rw [heq, show (S : Set ℝ) = ⋃ z ∈ S, ({z} : Set ℝ) by ext z; simp,
    integral_biUnion_finset S (fun z _ ↦ measurableSet_singleton z)
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ integrableOn_singleton)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  dsimp only [μ₀]; rw [integral_singleton, smul_eq_mul, Measure.real_def,
    Measure.restrict_apply (measurableSet_singleton z), Set.inter_eq_self_of_subset_left
      (Set.singleton_subset_iff.mpr (mem_activeAtomsFinset.mp hz).2.1),
    signalMeasure_apply ν hζ.aemeasurable (measurableSet_singleton z)]; rfl

theorem setIntegral_zeta_ne_zero_eq_sum {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν]
    {η ζ : E → ℝ} (hη : Measurable η) (hζ : Measurable ζ) (hfin : (Set.range ζ).Finite)
    {h : E → ℝ} (hh : Integrable h ν) :
    ∫ e in {e | ζ e ≠ 0}, h e ∂ν = ∑ z ∈ activeAtomsFinset ν ζ hfin,
      ν.real {e | ζ e = z} * ∫ e, h e ∂(signalKernel ν η ζ hη hζ z) := by
  classical
  set S := activeAtomsFinset ν ζ hfin
  have hset_ae : {e : E | ζ e ≠ 0} =ᵐ[ν] ⋃ z ∈ S, {e : E | ζ e = z} := by
    filter_upwards [ae_mem_activeAtomsFinset_of_ne_zero ν hfin] with e he
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun h0 ↦ ⟨ζ e, he h0, rfl⟩, fun ⟨z, hzS, hze⟩ ↦
      hze ▸ (mem_activeAtomsFinset.mp hzS).2.1⟩
  rw [setIntegral_congr_set hset_ae, integral_biUnion_finset (s := fun z ↦ {e | ζ e = z}) S
    (fun z _ ↦ hζ (measurableSet_singleton z))
    (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun e ha hb ↦ hab (ha.symm.trans hb))
    (fun _ _ ↦ hh.integrableOn)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  obtain ⟨_, hzne, hzpos⟩ := mem_activeAtomsFinset.mp hz
  have hne : ν.real {e | ζ e = z} ≠ 0 := by
    rw [Measure.real_def]; exact (ENNReal.toReal_pos hzpos.ne' (measure_ne_top ν _)).ne'
  rw [signalKernel_eq_atom_of_pos ν η ζ hη hζ hzne hzpos, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ← Measure.real_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem csSup_image_const_mul_of_pos {C : ℝ} (hC : 0 < C) {S : Set ℝ} (hne : S.Nonempty)
    {f : ℝ → ℝ} (hbdd : BddAbove (f '' S)) :
    sSup ((fun φ ↦ C * f φ) '' S) = C * sSup (f '' S) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd' : BddAbove ((fun φ ↦ C * f φ) '' S) :=
    ⟨C * M, fun _ ⟨φ, hφ, hfl⟩ ↦ hfl ▸ mul_le_mul_of_nonneg_left (hM ⟨φ, hφ, rfl⟩) hC.le⟩
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨φ, hφ, hfl⟩ ↦
    hfl ▸ mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ ⟨φ, hφ, rfl⟩) hC.le) ?_
  rw [← le_div_iff₀' hC]
  exact csSup_le (hne.image f) fun _ ⟨φ, hφ, hfl⟩ ↦
    hfl ▸ (le_div_iff₀' hC).mpr (le_csSup hbdd' ⟨φ, hφ, rfl⟩)

theorem rpow_add_le_const_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hm0 : 0 ≤ max a b := le_max_of_le_left ha
  have h2 := Real.rpow_le_rpow (add_nonneg ha hb)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b) hp.le
  rw [Real.mul_rpow (by norm_num) hm0] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) p))
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
  · rw [max_eq_left hab]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)

theorem rpow_finset_sum_le {ι : Type*} (s : Finset ι) {g : ι → ℝ} (hg : ∀ j ∈ s, 0 ≤ g j)
    {p : ℝ} (hp : 0 < p) : (∑ j ∈ s, g j) ^ p ≤ (s.card : ℝ) ^ p * ∑ j ∈ s, (g j) ^ p := by
  by_cases hs : s.Nonempty
  · obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_sup' hs g
    have hsum : ∑ j ∈ s, g j ≤ (s.card : ℝ) * g j₀ := by
      calc ∑ j ∈ s, g j ≤ ∑ _ ∈ s, g j₀ :=
            Finset.sum_le_sum fun j hj ↦ (Finset.le_sup' g hj).trans_eq hj₀eq
        _ = (s.card : ℝ) * g j₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 := (Real.rpow_le_rpow (Finset.sum_nonneg hg) hsum hp.le).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg _) (hg j₀ hj₀))
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (hg j hj) p) hj₀)
      (Real.rpow_nonneg (Nat.cast_nonneg _) p))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp [hp.ne']

end AccessorsAndHelpers

/-! ### 1. Peer Geometric Mean Wealth Lévy Structure (`\eqref{eq:averageLevyStructure}`) -/

section PeerLevyStructure

/-- Average peer continuous drift coefficient `(\overline{\tau\pi})^{-i}`
(`\eqref{eq:averageLevyStructure}`, `main.tex` L346). -/
def peerMeanDrift {n : ℕ} {E : Type*} [MeasurableSpace E] (ty : Fin (n + 1) → InvestorType E)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) : ℝ := by
  classical exact (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ((ty j).r + π j 0 * ((ty j).κ - (ty j).r) -
    (1 / 2 : ℝ) * ((ty j).σ ^ 2 + (ty j).σ₀ ^ 2) * (π j 0) ^ 2)

theorem peerMeanDrift_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    peerMeanDrift ty π i = (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
      ((ty j).r + π j 0 * ((ty j).κ - (ty j).r) -
        (1 / 2 : ℝ) * ((ty j).σ ^ 2 + (ty j).σ₀ ^ 2) * (π j 0) ^ 2) := by
  rfl

/-- Average peer common-noise volatility `(\overline{\sigma^0\pi})^{-i}` (`main.tex` L346). -/
def peerMeanCommonVol {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (ty j).σ₀ * π j 0

theorem peerMeanCommonVol_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    peerMeanCommonVol ty π i =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (ty j).σ₀ * π j 0 := by
  rfl

/-- Peer idiosyncratic quadratic-variation coefficient `(\overline{\sigma^2\pi^2})^{-i}`
(`main.tex` L347). -/
def peerMeanIdioVolSq {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) : ℝ :=
  ((n : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.univ.erase i, (ty j).σ ^ 2 * (π j 0) ^ 2

theorem peerMeanIdioVolSq_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    peerMeanIdioVolSq ty π i =
      ((n : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.univ.erase i, (ty j).σ ^ 2 * (π j 0) ^ 2 := by
  rfl

/-- Geometric-mean peer jump multiplier `(\overline{1 + (\pi \circ \zeta)\eta})^{-i}(e)`
(`main.tex` L347). -/
def peerMeanJumpFactor {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (e : E) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (1 + π j ((ty j).ζ e) * (ty j).η e) ^ ((n : ℝ)⁻¹)

theorem peerMeanJumpFactor_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) :
    peerMeanJumpFactor ty π i = fun e ↦
      ∏ j ∈ Finset.univ.erase i, (1 + π j ((ty j).ζ e) * (ty j).η e) ^ ((n : ℝ)⁻¹) := by
  rfl

@[simp]
theorem peerMeanJumpFactor_apply {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (e : E) : peerMeanJumpFactor ty π i e =
      ∏ j ∈ Finset.univ.erase i, (1 + π j ((ty j).ζ e) * (ty j).η e) ^ ((n : ℝ)⁻¹) := by
  rfl

/-- Geometric mean of peer initial wealths `\bar{x}_0 = (\prod_{j \ne i} x_0^j)^{1/n}`
(`main.tex` L339). -/
def peerInitialGeomMean {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (i : Fin (n + 1)) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, (ty j).x₀) ^ ((n : ℝ)⁻¹)

theorem peerInitialGeomMean_def {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (i : Fin (n + 1)) :
    peerInitialGeomMean ty i = (∏ j ∈ Finset.univ.erase i, (ty j).x₀) ^ ((n : ℝ)⁻¹) := by
  rfl

theorem peerInitialGeomMean_pos {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (i : Fin (n + 1)) : 0 < peerInitialGeomMean ty i :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ (ty j).x₀_pos) _

theorem peerMeanJumpFactor_pos_of_pos {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} {π : Fin (n + 1) → ℝ → ℝ} {i : Fin (n + 1)} {e : E}
    (hpos : ∀ j ≠ i, 0 < 1 + π j ((ty j).ζ e) * (ty j).η e) :
    0 < peerMeanJumpFactor ty π i e :=
  Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos (hpos j (Finset.ne_of_mem_erase hj)) _

theorem measurable_peerMeanJumpFactor {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} {π : Fin (n + 1) → ℝ → ℝ} {i : Fin (n + 1)}
    (hπ : ∀ j ≠ i, Measurable (π j)) : Measurable (peerMeanJumpFactor ty π i) := by
  rw [peerMeanJumpFactor_def]
  exact Finset.measurable_prod _ fun j hj ↦ (measurable_const.add
    (((hπ j (Finset.ne_of_mem_erase hj)).comp (ty j).ζ_meas).mul (ty j).η_meas)).pow_const _

theorem measurable_peerMeanJumpFactor_of_finite {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} (hfin : ∀ j, (Set.range (ty j).ζ).Finite)
    (π : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1)) : Measurable (peerMeanJumpFactor ty π i) := by
  rw [peerMeanJumpFactor_def]
  exact Finset.measurable_prod _ fun j _ ↦ (measurable_const.add
    ((measurable_comp_of_finite_range (ty j).ζ_meas (hfin j) (π j)).mul (ty j).η_meas)).pow_const _

end PeerLevyStructure

/-! ### 2. Uniform `L^p(ν)` Jump Majorants -/

section JumpMajorants

/-- Single `p`-independent measurable majorant `f : E → ℝ` (`1 ≤ f`) whose `p`-th power is
`ν`-integrable for EVERY `p > 0` and which uniformly dominates `1 + φ * η^i(e)` and
`peerMeanJumpFactor ty π i e` (`\label{lemma:majorante}`, `main.tex` L395–415). -/
theorem exists_uniform_jump_majorant {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j)) :
    ∃ f : E → ℝ, Measurable f ∧ (∀ e, 1 ≤ f e) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (f e) ^ p) ν) ∧
      (∀ᵐ e ∂ν, ∀ i : Fin (n + 1), ∀ z ∈ insert 0 (Set.range (ty i).ζ),
        ∀ φ ∈ barPhi i z, 1 + φ * (ty i).η e ≤ f e) ∧
      (∀ i : Fin (n + 1), ∀ π : Fin (n + 1) → ℝ → ℝ,
        (∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) →
        ∀ᵐ e ∂ν, peerMeanJumpFactor ty π i e ≤ f e) := by
  classical
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  have hR_ex : ∀ j : Fin (n + 1), ∃ R : ℝ, 0 ≤ R ∧
      ∀ z ∈ insert 0 (Set.range (ty j).ζ), ∀ φ ∈ barPhi j z, |φ| ≤ R := by
    intro j
    have hS : (insert (0 : ℝ) (Set.range (ty j).ζ)).Finite := Set.Finite.insert 0 (hTy'.2.2.2.1 j)
    let S := hS.toFinset
    choose l u _ hbar _ using fun z : {z // z ∈ S} ↦
      (isAdmissiblePosIntervals_iff _ _ _ _ _).mp (hPhi j) z.1 (hS.mem_toFinset.mp z.2)
    let R : ℝ := S.attach.sup' (Finset.attach_nonempty_iff.mpr
      ⟨0, hS.mem_toFinset.mpr (Set.mem_insert 0 _)⟩) (fun z ↦ max |l z| |u z|)
    refine ⟨R, le_trans (abs_nonneg _) (le_trans (le_max_left _ _)
      (Finset.le_sup' (fun z ↦ max |l z| |u z|) (Finset.mem_attach _ ⟨0,
        hS.mem_toFinset.mpr (Set.mem_insert 0 _)⟩))), fun z hz φ hφ ↦ ?_⟩
    let z' : {z // z ∈ S} := ⟨z, hS.mem_toFinset.mpr hz⟩
    have hmem : φ ∈ Set.Icc (l z') (u z') := (hbar z') ▸ hφ
    exact (abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hmem.1),
      hmem.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩).trans
      (Finset.le_sup' (fun w ↦ max |l w| |u w|) (Finset.mem_attach _ z'))
  choose R hR0 hR using hR_ex
  let f : E → ℝ := fun e ↦ 1 + ∑ j : Fin (n + 1), (1 + R j) * (1 + max 0 (1 + (ty j).η e))
  have hf_meas : Measurable f := measurable_const.add (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_const.add (measurable_const.max
      (measurable_const.add (ty j).η_meas))))
  have hf_ge1 : ∀ e, 1 ≤ f e := fun e ↦ le_add_of_nonneg_right <| Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by linarith [hR0 j]) (by linarith [le_max_left (0 : ℝ) (1 + (ty j).η e)])
  have hnn_ae (j : Fin (n + 1)) : ∀ᵐ e ∂ν, 0 ≤ 1 + (ty j).η e := by
    have h0 := (nonnegJumpCond_iff ν (ty j).η).mp (hTy'.2.1 j)
    rw [ae_iff]
    refine measure_mono_null (fun e he ↦ ?_) h0
    simp only [Set.mem_ofPred_eq, not_le] at he ⊢
    linarith
  have hf_int : ∀ p : ℝ, 0 < p → Integrable (fun e ↦ (f e) ^ p) ν := by
    intro p hp
    have hg_term (j : Fin (n + 1)) :
        Integrable (fun e ↦ ((1 + R j) * (1 + max 0 (1 + (ty j).η e))) ^ p) ν := by
      have hm_j : Measurable fun e ↦ ((1 + R j) * (1 + max 0 (1 + (ty j).η e))) ^ p :=
        (measurable_const.mul (measurable_const.add (measurable_const.max
          (measurable_const.add (ty j).η_meas)))).pow_const p
      have hbd := (((integrable_const (1 : ℝ)).add (hTy'.2.2.2.2 j p hp)).const_mul
        (2 ^ p)).const_mul ((1 + R j) ^ p)
      refine hbd.mono' hm_j.stronglyMeasurable.aestronglyMeasurable ?_
      filter_upwards [hnn_ae j] with e he
      have h1r : 0 ≤ 1 + R j := by linarith [hR0 j]
      have hm0 : 0 ≤ max (0 : ℝ) (1 + (ty j).η e) := le_max_left _ _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg h1r (by linarith)) p),
        Real.mul_rpow h1r (by linarith)]
      dsimp only [Pi.add_apply]
      refine mul_le_mul_of_nonneg_left ((rpow_add_le_const_mul zero_le_one hm0 hp).trans_eq
        ?_) (Real.rpow_nonneg h1r p)
      rw [Real.one_rpow, max_eq_right he]
    have hbd_all := ((integrable_const (1 : ℝ)).add ((integrable_finsetSum Finset.univ fun j _ ↦
      hg_term j).const_mul (((n + 1 : ℕ) : ℝ) ^ p))).const_mul (2 ^ p)
    refine hbd_all.mono' (hf_meas.pow_const p).stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun e ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hf_ge1 e)) p)]
    have hsum_nn : 0 ≤ ∑ j : Fin (n + 1), (1 + R j) * (1 + max 0 (1 + (ty j).η e)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by linarith [hR0 j])
        (by linarith [le_max_left (0 : ℝ) (1 + (ty j).η e)])
    refine (rpow_add_le_const_mul zero_le_one hsum_nn hp).trans ?_
    rw [Real.one_rpow]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.rpow_nonneg (by norm_num) p)
    simpa only [Finset.sum_apply, Finset.card_fin] using rpow_finset_sum_le Finset.univ
      (g := fun j ↦ (1 + R j) * (1 + max 0 (1 + (ty j).η e)))
      (fun j _ ↦ mul_nonneg (by linarith [hR0 j])
        (by linarith [le_max_left (0 : ℝ) (1 + (ty j).η e)])) hp
  have h1_bound : ∀ᵐ e ∂ν, ∀ i : Fin (n + 1), ∀ z ∈ insert 0 (Set.range (ty i).ζ),
      ∀ φ ∈ barPhi i z, 1 + φ * (ty i).η e ≤ f e := by
    rw [ae_all_iff]; intro i
    refine (hnn_ae i).mono fun e he z hz φ hφ ↦ ?_
    have habs_η : |(ty i).η e| ≤ 1 + max 0 (1 + (ty i).η e) := by
      rw [max_eq_right he, abs_le]; constructor <;> linarith
    have h1 : 1 + φ * (ty i).η e ≤ 1 + (1 + R i) * (1 + max 0 (1 + (ty i).η e)) := by
      have := mul_le_mul ((hR i z hz φ hφ).trans (le_add_of_nonneg_left zero_le_one))
        habs_η (abs_nonneg ((ty i).η e)) (by linarith [hR0 i])
      linarith [(le_abs_self (φ * (ty i).η e)).trans_eq (abs_mul φ ((ty i).η e))]
    exact h1.trans (add_le_add le_rfl (Finset.single_le_sum
      (f := fun j ↦ (1 + R j) * (1 + max 0 (1 + (ty j).η e)))
      (fun j _ ↦ mul_nonneg (by linarith [hR0 j])
        (by linarith [le_max_left (0 : ℝ) (1 + (ty j).η e)])) (Finset.mem_univ i)))
  have h2_bound : ∀ i : Fin (n + 1), ∀ π : Fin (n + 1) → ℝ → ℝ,
      (∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) →
      ∀ᵐ e ∂ν, peerMeanJumpFactor ty π i e ≤ f e := by
    intro i π hπ; obtain ⟨δ, hδ0, _, hδ_ae⟩ := jump_lower_bound_all_types hTy hPhi
    have h_ae : ∀ᵐ e ∂ν, ∀ j ∈ Finset.univ.erase i,
        0 ≤ 1 + π j ((ty j).ζ e) * (ty j).η e ∧ 1 + π j ((ty j).ζ e) * (ty j).η e ≤ f e := by
      filter_upwards [h1_bound, ae_all_iff.mpr hδ_ae] with e he1 heδ j hj
      have hz : (ty j).ζ e ∈ insert (0 : ℝ) (Set.range (ty j).ζ) := Or.inr ⟨e, rfl⟩
      have hmem := hπ j (Finset.ne_of_mem_erase hj) ((ty j).ζ e) hz
      exact ⟨hδ0.le.trans (heδ j _ hmem), he1 j _ hz _ hmem⟩
    refine h_ae.mono fun e he ↦ ?_; rw [peerMeanJumpFactor_apply]
    by_cases hn0 : n = 0
    · subst hn0; have hemp : (Finset.univ.erase i : Finset (Fin 1)) = ∅ := by
        ext j; simp [Subsingleton.elim j i]
      rw [hemp, Finset.prod_empty]; exact hf_ge1 e
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      refine (Finset.prod_le_prod₀ (fun j hj ↦ Real.rpow_nonneg (he j hj).1 _) fun j hj ↦
        Real.rpow_le_rpow (he j hj).1 (he j hj).2 (by positivity)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        Nat.add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans (hf_ge1 e)),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
  exact ⟨f, hf_meas, hf_ge1, hf_int, h1_bound, h2_bound⟩

/-- Existence of `L^p(ν)` jump majorants (`\label{lemma:majorante}`, `main.tex` L395–415). -/
theorem exists_integrable_rpow_jump_majorants {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    {p : ℝ} (hp : 0 < p) :
    ∃ f g : E → ℝ, Measurable f ∧ Measurable g ∧ (∀ e, 1 ≤ f e) ∧ (∀ e, 1 ≤ g e) ∧
      Integrable (fun e ↦ (f e) ^ p) ν ∧ Integrable (fun e ↦ (g e) ^ p) ν ∧
      (∀ i : Fin (n + 1), ∀ z ∈ insert 0 (Set.range (ty i).ζ), ∀ φ ∈ barPhi i z,
        ∀ᵐ e ∂ν, 1 + φ * (ty i).η e ≤ f e) ∧
      (∀ i : Fin (n + 1), ∀ π : Fin (n + 1) → ℝ → ℝ,
        (∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) →
        ∀ᵐ e ∂ν, peerMeanJumpFactor ty π i e ≤ g e) := by
  obtain ⟨f, hf_m, hf1, hf_int, h1, h2⟩ := exists_uniform_jump_majorant hTy hPhi
  exact ⟨f, f, hf_m, hf_m, hf1, hf1, hf_int p hp, hf_int p hp,
    fun i z hz φ hφ ↦ h1.mono fun e he ↦ he i z hz φ hφ, h2⟩

end JumpMajorants

/-! ### 3. Exponential Lévy Representation of Peers' Geometric Mean Wealth -/

section PeerLevyTheorem

/-- Closed-form exponential Lévy representation of peers' geometric mean wealth
(`\eqref{eq:averageLevyStructure}`, `main.tex` L330–348). -/
theorem peerGeometricMeanWealth_eq_exp_levy {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    {π : Fin (n + 1) → ℝ → ℝ} (i : Fin (n + 1))
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, peerGeometricMeanWealth i
          (fun j ↦ multiAgentWealth (hB.coord_isFilteredPreBrownianReal (some j))
            (hB.coord_isFilteredPreBrownianReal none) N (ty j) (signalDrivenLift Ω (π j))) t ω =
        peerInitialGeomMean ty i * Real.exp (peerMeanDrift ty π i * (t : ℝ) +
          (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (ty j).σ * π j 0 * B (some j) t ω +
          peerMeanCommonVol ty π i * B none t ω +
          ∫ p in Set.Ioc 0 t ×ˢ Set.univ, Real.log (peerMeanJumpFactor ty π i p.2) ∂(N ω)) := by
  classical
  have := hB.isProbabilityMeasure
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  obtain ⟨δ, hδ0, hδ1, hδ_ae⟩ := jump_lower_bound_all_types hTy hPhi
  obtain ⟨f_maj, hf_meas, hf1, hf_int, h1_maj, _⟩ := exists_uniform_jump_majorant hTy hPhi
  let Good (e : E) : Prop := ∀ j ∈ Finset.univ.erase i,
    δ ≤ 1 + π j ((ty j).ζ e) * (ty j).η e ∧ 1 + π j ((ty j).ζ e) * (ty j).η e ≤ f_maj e
  let Bad : Set E := toMeasurable ν {e | ¬ Good e}
  have hBad_m : MeasurableSet Bad := measurableSet_toMeasurable ν _
  have hGood_ae : ∀ᵐ e ∂ν, Good e := by
    filter_upwards [ae_all_iff.mpr hδ_ae, h1_maj] with e heδ he1 j hj
    have hz : (ty j).ζ e ∈ insert (0 : ℝ) (Set.range (ty j).ζ) := Or.inr ⟨e, rfl⟩
    have hmem := hπ j (Finset.ne_of_mem_erase hj) ((ty j).ζ e) hz
    exact ⟨heδ j _ hmem, he1 j _ hz _ hmem⟩
  have hBad_null : ν Bad = 0 := (measure_toMeasurable _).trans (ae_iff.mp hGood_ae)
  have hNB_zero : ∀ᵐ ω ∂P, N ω (Set.Ioc 0 t ×ˢ Bad) = 0 := by
    have hb := congrArg (fun m ↦ m (Set.Ioc 0 t ×ˢ Bad)) hN.bind_eq
    rw [Measure.bind_apply (measurableSet_Ioc.prod hBad_m) hN.measurable.aemeasurable,
      Measure.prod_prod, hBad_null, mul_zero] at hb
    exact (lintegral_eq_zero_iff
      ((Measure.measurable_coe (measurableSet_Ioc.prod hBad_m)).comp hN.measurable)).mp hb
  let L_maj (e : E) : ℝ := max |Real.log δ| (f_maj e)
  have hL_meas : Measurable L_maj := measurable_const.max hf_meas
  have hL_int : Integrable L_maj ν :=
    ((integrable_const |Real.log δ|).add (hf_int 1 zero_lt_one |>.congr (.of_forall fun e ↦
      Real.rpow_one (f_maj e)))).mono' hL_meas.stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun e ↦ by
        rw [Real.norm_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
        exact max_le (le_add_of_nonneg_right (zero_le_one.trans (hf1 e)))
          (le_add_of_nonneg_left (abs_nonneg _)))
  have hL_N_int : ∀ᵐ ω ∂P,
      IntegrableOn (fun p : ℝ≥0 × E ↦ L_maj p.2) (Set.Ioc 0 t ×ˢ Set.univ) (N ω) := by
    have hint_prod : Integrable ((Set.Ioc 0 t ×ˢ (Set.univ : Set E)).indicator
        (fun p : ℝ≥0 × E ↦ L_maj p.2)) (nnvolume.prod ν) := by
      rw [integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)]
      exact integrableOn_const_time hL_int t
    filter_upwards [hN.ae_integrable
      ((hL_meas.comp measurable_snd).indicator (measurableSet_Ioc.prod MeasurableSet.univ))
      hint_prod] with ω hω
    exact (integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mp hω
  have h_log_bd {e : E} (he : e ∉ Bad) (j : Fin (n + 1)) (hj : j ∈ Finset.univ.erase i) :
      0 < 1 + π j ((ty j).ζ e) * (ty j).η e ∧
      |Real.log (1 + π j ((ty j).ζ e) * (ty j).η e)| ≤ L_maj e := by
    obtain ⟨hlo, hhi⟩ := (by_contra fun h ↦ he (subset_toMeasurable ν _ h) : Good e) j hj
    have hpos : 0 < 1 + π j ((ty j).ζ e) * (ty j).η e := hδ0.trans_le hlo
    refine ⟨hpos, ?_⟩
    by_cases h1 : 1 + π j ((ty j).ζ e) * (ty j).η e < 1
    · rw [abs_of_neg (Real.log_neg hpos h1)]
      exact (show -Real.log (1 + π j ((ty j).ζ e) * (ty j).η e) ≤ |Real.log δ| by
        rw [abs_of_nonpos (Real.log_nonpos hδ0.le hδ1)]
        linarith [Real.log_le_log hδ0 hlo]).trans (le_max_left _ _)
    · rw [abs_of_nonneg (Real.log_nonneg (not_lt.mp h1))]
      exact ((Real.log_le_log hpos hhi).trans ((Real.log_le_sub_one_of_pos
        (zero_lt_one.trans_le (hf1 e))).trans (by linarith))).trans (le_max_right _ _)
  have hW_id (j : Fin (n + 1)) :=
    ((hB.coord_isFilteredPreBrownianReal (some j)).stochasticExp_const_indist
      (hB_cont (some j)) ((ty j).σ * π j 0)).ae_eq_eval t
  have hW0_id (j : Fin (n + 1)) :=
    ((hB.coord_isFilteredPreBrownianReal none).stochasticExp_const_indist
      (hB_cont none) ((ty j).σ₀ * π j 0)).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr hW_id, ae_all_iff.mpr hW0_id, hNB_zero, hL_N_int]
    with ω hWω hW0ω hBadω hLω
  have hX_pos (j : Fin (n + 1)) : 0 < multiAgentWealth (hB.coord_isFilteredPreBrownianReal
      (some j)) (hB.coord_isFilteredPreBrownianReal none) N (ty j)
      (signalDrivenLift Ω (π j)) t ω := multiAgentWealth_pos_of_pos_exp _ _ _ _ _ _ _
  have hae_not_Bad : ∀ᵐ p : ℝ≥0 × E ∂(N ω), p ∉ Set.Ioc 0 t ×ˢ Bad := by
    rw [ae_iff]; convert hBadω using 2; ext p; simp [and_assoc]
  have hae_res : ∀ᵐ p : ℝ≥0 × E ∂((N ω).restrict (Set.Ioc 0 t ×ˢ Set.univ)), p.2 ∉ Bad :=
    (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
      (hae_not_Bad.mono fun p hp hmem hbad ↦ hp ⟨hmem.1, hbad⟩)
  have hlog_int (j : Fin (n + 1)) (hj : j ∈ Finset.univ.erase i) :
      IntegrableOn (fun p : ℝ≥0 × E ↦ Real.log (1 + π j ((ty j).ζ p.2) * (ty j).η p.2))
        (Set.Ioc 0 t ×ˢ Set.univ) (N ω) :=
    hLω.mono' ((Real.measurable_log.comp (measurable_const.add ((measurable_comp_of_finite_range
      (ty j).ζ_meas (hTy'.2.2.2.1 j) (π j)).mul (ty j).η_meas))).comp
      measurable_snd).stronglyMeasurable.aestronglyMeasurable
      (hae_res.mono fun p hp ↦ by rw [Real.norm_eq_abs]; exact (h_log_bd hp j hj).2)
  have hjump_sum : (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ∫ p in Set.Ioc 0 t ×ˢ Set.univ,
        Real.log (1 + π j ((ty j).ζ p.2) * (ty j).η p.2) ∂(N ω) =
      ∫ p in Set.Ioc 0 t ×ˢ Set.univ, Real.log (peerMeanJumpFactor ty π i p.2) ∂(N ω) := by
    rw [← integral_finsetSum (Finset.univ.erase i) hlog_int, ← integral_const_mul]
    refine integral_congr_ae (hae_res.mono fun p hp ↦ ?_)
    dsimp only; rw [peerMeanJumpFactor_apply, Real.log_prod fun j hj ↦
      (Real.rpow_pos_of_pos (h_log_bd hp j hj).1 _).ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ (Real.log_rpow (h_log_bd hp j hj).1 _).symm
  have hlog_X (j : Fin (n + 1)) : Real.log (multiAgentWealth (hB.coord_isFilteredPreBrownianReal
        (some j)) (hB.coord_isFilteredPreBrownianReal none) N (ty j)
        (signalDrivenLift Ω (π j)) t ω) = Real.log (ty j).x₀ + ((ty j).r + π j 0 *
        ((ty j).κ - (ty j).r) - (1 / 2 : ℝ) * ((ty j).σ ^ 2 + (ty j).σ₀ ^ 2) * (π j 0) ^ 2) *
        (t : ℝ) + (ty j).σ * π j 0 * B (some j) t ω + (ty j).σ₀ * π j 0 * B none t ω +
        ∫ p in Set.Ioc 0 t ×ˢ Set.univ, Real.log (1 + π j ((ty j).ζ p.2) * (ty j).η p.2)
          ∂(N ω) := by
    rw [multiAgentWealth_def]; simp only [signalDrivenLift_apply]
    rw [hWω j, hW0ω j, exponentialMartingale_def, exponentialMartingale_def,
      show ∫ _s in Set.Ioc 0 t, ((ty j).r + π j 0 * ((ty j).κ - (ty j).r)) ∂nnvolume =
        ((ty j).r + π j 0 * ((ty j).κ - (ty j).r)) * (t : ℝ) from by
        simp [Measure.real_def, nnvolume_Ioc, mul_comm]]
    rw [Real.log_mul (mul_pos (mul_pos (mul_pos (ty j).x₀_pos (Real.exp_pos _))
        (Real.exp_pos _)) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos (mul_pos (ty j).x₀_pos (Real.exp_pos _))
        (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos (ty j).x₀_pos (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (ty j).x₀_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, Real.log_exp, Real.log_exp]; ring
  rw [peerGeometricMeanWealth_def, Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦ hX_pos j),
    Real.log_prod fun j _ ↦ (hX_pos j).ne', mul_comm, peerInitialGeomMean_def,
    Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦ (ty j).x₀_pos),
    Real.log_prod fun j _ ↦ (ty j).x₀_pos.ne', ← Real.exp_add]
  congr 1; simp_rw [hlog_X, Finset.sum_add_distrib, mul_add, ← Finset.sum_mul]
  rw [← hjump_sum, peerMeanDrift_def, peerMeanCommonVol_def]; ring

end PeerLevyTheorem

end Papers.arxiv_2503_16039

end
