module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14333.GroupOperators

/-!
# Discrete Group Hausdorff Operators (Corollary 2.8(i))

Formalization of the discrete-group branch of Corollary 2.8(i) (Corollary 8(i),
`Bdd_Lq_Lp_arXiv.tex:292-295`) from A. R. Mirotin, *Boundedness of Hausdorff-type operators with
two-variable kernels on Lebesgue spaces* (`arXiv:2506.14333v1`), valid on arbitrary (possibly
uncountable, non-`σ`-finite) discrete groups `G` without `[SecondCountableTopology G]`,
`[SigmaCompactSpace G]`, or `[SigmaFinite μ]`.

## Main declarations

* `Papers.arxiv_2506_14333.ae_integrable_hausdorffDiscreteGroupOp`,
  `Papers.arxiv_2506_14333.eLpNorm_hausdorffDiscreteGroupOp_le`,
  `Papers.arxiv_2506_14333.memLp_hausdorffDiscreteGroupOp`,
  `Papers.arxiv_2506_14333.hausdorffDiscreteGroupOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffDiscreteGroupOpCLM`,
  `Papers.arxiv_2506_14333.coeFn_hausdorffDiscreteGroupOpCLM_of_ae_eq`,
  `Papers.arxiv_2506_14333.norm_hausdorffDiscreteGroupOpCLM_le`.

## Source correspondence

* Section 2, Corollary 2.8(i) (Corollary 8(i), `Bdd_Lq_Lp_arXiv.tex:292-295`):
  `ae_integrable_hausdorffDiscreteGroupOp`, `eLpNorm_hausdorffDiscreteGroupOp_le`,
  `memLp_hausdorffDiscreteGroupOp`, `hausdorffDiscreteGroupOpCLM`,
  `coeFn_hausdorffDiscreteGroupOpCLM`, `coeFn_hausdorffDiscreteGroupOpCLM_of_ae_eq`,
  `norm_hausdorffDiscreteGroupOpCLM_le`.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped Braconnier ENNReal NNReal

section DiscreteGroupOperators

section DiscreteHelpers

private lemma discrete_haar_singleton_pos {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] (ν : Measure G) [ν.IsHaarMeasure] :
    0 < ν {(1 : G)} :=
  (isOpen_discrete {(1 : G)}).measure_pos ν ⟨1, rfl⟩

private lemma discrete_haar_singleton_lt_top {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (ν : Measure G) [ν.IsHaarMeasure] :
    ν {(1 : G)} < ⊤ :=
  isCompact_singleton.measure_lt_top

private lemma discrete_haar_singleton_eq {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (ν : Measure G) [ν.IsHaarMeasure] (x : G) :
    ν {x} = ν {(1 : G)} := by
  have heval := congrArg (fun m : Measure G ↦ m {(1 : G)})
    (Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := ν) x⁻¹)
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at heval
  have hpre : (x⁻¹ * ·) ⁻¹' {(1 : G)} = {x} := by ext y; simp
  rwa [hpre] at heval

private lemma discrete_haar_finset {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (ν : Measure G) [ν.IsHaarMeasure]
    (F : Finset G) :
    ν (F : Set G) = (F.card : ℝ≥0∞) * ν {(1 : G)} := by
  have hbi : (F : Set G) = ⋃ x ∈ F, ({x} : Set G) := by ext x; simp
  rw [hbi, measure_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy])
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp [discrete_haar_singleton_eq ν]

private lemma discrete_haar_eq_smul_count {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] :
    ν = ν {(1 : G)} • Measure.count := by
  ext E _
  simp only [smul_apply, smul_eq_mul]
  by_cases hE : E.Finite
  · rw [← hE.coe_toFinset, discrete_haar_finset ν hE.toFinset, hE.coe_toFinset,
      Measure.count_apply_finite E hE, mul_comm]
  · have hinf : E.Infinite := hE
    rw [Measure.count_apply_infinite hinf,
      ENNReal.mul_top (discrete_haar_singleton_pos ν).ne', eq_top_iff]
    refine le_of_forall_lt fun r hr ↦ ?_
    have hpos_real : 0 < (ν {(1 : G)}).toReal := ENNReal.toReal_pos
      (discrete_haar_singleton_pos ν).ne' (discrete_haar_singleton_lt_top ν).ne
    obtain ⟨n, hn⟩ := exists_nat_gt (r.toReal / (ν {(1 : G)}).toReal)
    obtain ⟨F, hFE, hFcard⟩ := hinf.exists_subset_card_eq n
    have hlt_real : r.toReal < (n : ℝ) * (ν {(1 : G)}).toReal := (div_lt_iff₀ hpos_real).mp hn
    have hlt_enn : r < (n : ℝ≥0∞) * ν {(1 : G)} := by
      rw [← ENNReal.ofReal_toReal hr.ne, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_toReal (discrete_haar_singleton_lt_top ν).ne,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt_real)).mpr
        hlt_real
    exact hlt_enn.trans_le ((hFcard ▸ discrete_haar_finset ν F) ▸ measure_mono hFE)

private lemma discrete_measurePreserving_mulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] (φ : G ≃ₜ* G) :
    MeasurePreserving φ ν ν := by
  refine ⟨Measurable.of_discrete, ?_⟩
  rw [discrete_haar_eq_smul_count ν, Measure.map_smul _ Measurable.of_discrete.aemeasurable]
  congr 1
  ext E _
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
  have hpre : φ ⁻¹' E = φ.symm '' E := by
    ext x
    exact ⟨fun hx ↦ ⟨φ x, hx, φ.symm_apply_apply x⟩, fun ⟨y, hy, hx⟩ ↦ hx ▸ by simpa using hy⟩
  rw [hpre, φ.symm.injective.encard_image E]

private lemma discrete_null_eq_empty {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] {E : Set G} (hE : ν E = 0) :
    E = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hpos : 0 < ν {x} := (discrete_haar_singleton_eq ν x).symm ▸ discrete_haar_singleton_pos ν
  exact hpos.ne' (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans hE.le)
    zero_le)

private lemma discrete_aestronglyMeasurable {G : Type*} [MeasurableSpace G]
    [DiscreteMeasurableSpace G] {ρ : Measure G} (g : G → ℂ) :
    AEStronglyMeasurable g ρ :=
  (Measurable.of_discrete : Measurable g).stronglyMeasurable.aestronglyMeasurable

private lemma discrete_lintegral_eq_iSup_finset {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] (h : G → ℝ≥0∞) :
    ∫⁻ x, h x ∂ν = ⨆ F : Finset G, ∫⁻ x in (F : Set G), h x ∂ν := by
  have h1 : ∫⁻ x, h x ∂ν = ν {(1 : G)} * ∑' x : G, h x := by
    conv_lhs => rw [discrete_haar_eq_smul_count ν]
    rw [lintegral_smul_measure, lintegral_count, smul_eq_mul]
  have h2 : ∀ F : Finset G, ∫⁻ x in (F : Set G), h x ∂ν = ν {(1 : G)} * ∑ x ∈ F, h x := by
    intro F
    rw [lintegral_finset, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [discrete_haar_singleton_eq ν x, mul_comm]
  simp_rw [h1, h2, tsum_eq_iSup_sum, ENNReal.mul_iSup]

private lemma sigmaFinite_restrict_support_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Φ : Ω → ℂ} (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) :
    SigmaFinite (μ.restrict {u | Φ u ≠ 0}) := by
  let s : Set Ω := {u | Φ u ≠ 0}
  have hs : MeasurableSet s := (hΦ (measurableSet_singleton 0)).compl
  let B : ℕ → Set Ω := fun n ↦ sᶜ ∪ {u | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ‖Φ u‖ₑ}
  refine ⟨⟨⟨B, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hsub : B n ∩ s ⊆ {u | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ‖Φ u‖ₑ} := fun u hu ↦
      hu.1.elim (fun hnc ↦ absurd hu.2 hnc) id
    have hc_pos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    have hmarkov : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ {u | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ‖Φ u‖ₑ} ≤
        ∫⁻ u, ‖Φ u‖ₑ ∂μ := mul_meas_ge_le_lintegral hΦ.eNorm _
    have hfin : μ {u | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ‖Φ u‖ₑ} < ⊤ := by
      by_contra htop
      rw [top_le_iff.mp (not_lt.mp htop), ENNReal.mul_top hc_pos.ne'] at hmarkov
      exact not_lt_of_ge hmarkov hΦ_int.hasFiniteIntegral
    rw [Measure.restrict_apply' hs]
    exact (measure_mono hsub).trans_lt hfin
  · ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B]
    by_cases hu : u ∈ s
    · obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (eNorm_ne_zero.mpr hu)
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk
      exact ⟨k - 1, Or.inr ((Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)).symm ▸ hk.le)⟩
    · exact ⟨0, Or.inl hu⟩

end DiscreteHelpers

variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G] {μ : Measure Ω} {ν : Measure G}
  [ν.IsHaarMeasure]

private lemma discrete_eLpNorm_mono_pointwise {p : ℝ≥0∞} (hp : 1 ≤ p) {f : G → ℂ}
    (hf : MemLp f p ν) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : G, ‖f y‖ₑ ≤ C := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine ⟨eLpNorm f ∞ ν, hf.eLpNorm_lt_top, fun y ↦ ?_⟩
    have hemp : {z : G | ¬ ‖f z‖ₑ ≤ eLpNormEssSup f ν} = ∅ :=
      discrete_null_eq_empty ν (ae_iff.mp ae_le_eLpNormEssSup)
    rw [eLpNorm_exponent_top (discrete_aestronglyMeasurable f)]
    by_contra hnot
    exact Set.notMem_empty y (hemp ▸ hnot)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    let c : ℝ≥0∞ := ν {(1 : G)}
    have hc_pos : 0 < c := discrete_haar_singleton_pos ν
    have hc_lt : c < ⊤ := discrete_haar_singleton_lt_top ν
    refine ⟨(c⁻¹ * (eLpNorm f p ν) ^ p.toReal) ^ (1 / p.toReal), ?_, fun y ↦ ?_⟩
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hc_pos)
          (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hf.eLpNorm_lt_top.ne)).ne
    · have hsing : ‖f y‖ₑ ^ p.toReal * c ≤ (eLpNorm f p ν) ^ p.toReal := by
        calc
          ‖f y‖ₑ ^ p.toReal * c
              = ∫⁻ z in {y}, ‖f z‖ₑ ^ p.toReal ∂ν := by
                rw [lintegral_singleton, discrete_haar_singleton_eq ν y]
          _ ≤ ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂ν := setLIntegral_le_lintegral _ _
          _ = (eLpNorm f p ν) ^ p.toReal := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
                (discrete_aestronglyMeasurable f), one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
      have hpow : ‖f y‖ₑ ^ p.toReal ≤ c⁻¹ * (eLpNorm f p ν) ^ p.toReal := by
        calc
          ‖f y‖ₑ ^ p.toReal
              = (‖f y‖ₑ ^ p.toReal * c) * c⁻¹ := by
                rw [mul_assoc, ENNReal.mul_inv_cancel hc_pos.ne' hc_lt.ne, mul_one]
          _ ≤ (eLpNorm f p ν) ^ p.toReal * c⁻¹ := by gcongr
          _ = c⁻¹ * (eLpNorm f p ν) ^ p.toReal := mul_comm _ _
      calc
        ‖f y‖ₑ = (‖f y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [one_div, ENNReal.rpow_rpow_inv hp_pos.ne']
        _ ≤ (c⁻¹ * (eLpNorm f p ν) ^ p.toReal) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow hpow (by positivity)

/-- Slice integrability for `hausdorffOneVarOp` on an arbitrary (possibly uncountable) discrete
group `G` for `1 ≤ p ≤ ∞` with `Φ ∈ L¹(μ)`, without `[SecondCountableTopology G]`,
`[SigmaCompactSpace G]`, or `[SigmaFinite μ]`. -/
theorem ae_integrable_hausdorffDiscreteGroupOp {p : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)} (hA : Measurable A)
    {f : G → ℂ} (hf : MemLp f p ν) :
    ∀ᵐ x ∂ν, Integrable (fun u ↦ Φ u * f (A u x)) μ := by
  refine .of_forall fun x ↦ ?_
  obtain ⟨C, hC_lt, hC_bd⟩ := discrete_eLpNorm_mono_pointwise hp hf
  have hasm : AEStronglyMeasurable (fun u ↦ Φ u * f (A u x)) μ :=
    (hΦ.mul (ContinuousMulEquiv.measurable_comp_eval_const_of_discrete hA f x)).aestronglyMeasurable
  refine ⟨hasm, ?_⟩
  calc
    ∫⁻ u, ‖Φ u * f (A u x)‖ₑ ∂μ
        = ∫⁻ u, ‖Φ u‖ₑ * ‖f (A u x)‖ₑ ∂μ := by simp only [eNorm_mul]
    _ ≤ ∫⁻ u, ‖Φ u‖ₑ * C ∂μ := lintegral_mono fun u ↦ by gcongr; exact hC_bd (A u x)
    _ = (∫⁻ u, ‖Φ u‖ₑ ∂μ) * C := lintegral_mul_const _ hΦ.eNorm
    _ < ⊤ := ENNReal.mul_lt_top hΦ_int.hasFiniteIntegral hC_lt

/-- `L^p(ν) → L^p(ν)` seminorm bound for `hausdorffOneVarOp` on an arbitrary (possibly uncountable)
discrete group `G` for `1 ≤ p ≤ ∞` with `Φ ∈ L¹(μ)`, without `[SecondCountableTopology G]`,
`[SigmaCompactSpace G]`, or `[SigmaFinite μ]`. -/
theorem eLpNorm_hausdorffDiscreteGroupOp_le {p : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)} (hA : Measurable A)
    {f : G → ℂ} (hf : MemLp f p ν) :
    eLpNorm (hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f) p ν ≤ eLpNorm Φ 1 μ * eLpNorm f p ν := by
  classical
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top (discrete_aestronglyMeasurable _)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
    have hemp : {y : G | ¬ ‖f y‖ₑ ≤ eLpNormEssSup f ν} = ∅ :=
      discrete_null_eq_empty ν (ae_iff.mp ae_le_eLpNormEssSup)
    have hbd : ∀ y : G, ‖f y‖ₑ ≤ eLpNorm f ∞ ν := fun y ↦ by
      rw [eLpNorm_exponent_top (discrete_aestronglyMeasurable f)]
      by_contra hnot
      exact Set.notMem_empty y (hemp ▸ hnot)
    calc
      ‖hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f x‖ₑ
          ≤ ∫⁻ u, ‖Φ u * f (A u x)‖ₑ ∂μ := by
            simpa only [hausdorffOneVarOp_apply, smul_eq_mul] using
              eNorm_integral_le_lintegral_eNorm (fun u ↦ Φ u * f (A u x))
      _ = ∫⁻ u, ‖Φ u‖ₑ * ‖f (A u x)‖ₑ ∂μ := by simp only [eNorm_mul]
      _ ≤ ∫⁻ u, ‖Φ u‖ₑ * eLpNorm f ∞ ν ∂μ :=
          lintegral_mono fun u ↦ by gcongr; exact hbd (A u x)
      _ = eLpNorm Φ 1 μ * eLpNorm f ∞ ν := by
          rw [lintegral_mul_const _ hΦ.eNorm,
            eLpNorm_one_eq_lintegral_eNorm hΦ.aestronglyMeasurable]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    let Ω₀ : Set Ω := {u | Φ u ≠ 0}
    let μ₀ : Measure Ω := μ.restrict Ω₀
    have hσ₀ : SigmaFinite μ₀ := sigmaFinite_restrict_support_of_integrable hΦ hΦ_int
    have hres_eq : ∀ x : G,
        hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f x = ∫ u, Φ u * f (A u x) ∂μ₀ := fun x ↦ by
      simp only [hausdorffOneVarOp_apply, smul_eq_mul]
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero (.of_forall fun u hu ↦ ?_)).symm
      simp only [Ω₀, Set.mem_ofPred_eq, ne_eq, not_not] at hu
      simp [hu]
    have hfinset_le : ∀ F : Finset G,
        eLpNorm (hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f) p (ν.restrict (F : Set G)) ≤
          eLpNorm Φ 1 μ * eLpNorm f p ν := by
      intro F
      let νF : Measure G := ν.restrict (F : Set G)
      have hνF_lt : ν (F : Set G) < ⊤ :=
        (discrete_haar_finset ν F) ▸ ENNReal.mul_lt_top (ENNReal.natCast_ne_top F.card).lt_top
          (discrete_haar_singleton_lt_top ν)
      have _ : IsFiniteMeasure νF := ⟨by simp [νF, hνF_lt]⟩
      let HF : Ω × G → ℂ :=
        fun z ↦ ∑ y ∈ F, (Prod.snd ⁻¹' ({y} : Set G)).indicator (fun w ↦ Φ w.1 * f (A w.1 y)) z
      have hHF_meas : Measurable HF := Finset.measurable_sum F fun y _ ↦
        ((hΦ.comp measurable_fst).mul
          ((ContinuousMulEquiv.measurable_comp_eval_const_of_discrete hA f y).comp
            measurable_fst)).indicator
          (measurable_snd (MeasurableSet.of_discrete : MeasurableSet ({y} : Set G)))
      have hprod_null : (μ₀.prod νF) (Set.univ ×ˢ (F : Set G)ᶜ) = 0 := by
        rw [Measure.prod_prod]
        simp [νF, Measure.restrict_apply' (μ := ν) (MeasurableSet.of_discrete)]
      have hHF_ae : HF =ᵐ[μ₀.prod νF] Function.uncurry fun u x ↦ Φ u * f (A u x) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun z hz ↦ ?_) hprod_null
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_compl_iff,
          Finset.mem_coe, true_and, HF] at hz ⊢
        intro hzF
        apply hz
        simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, eq_comm (a := z.2)]
        rw [Finset.sum_ite_eq' F z.2 (fun y ↦ Φ z.1 * f (A z.1 y)),
          ite_eq_left_iff.mpr (absurd hzF)]
        rfl
      have hmink := eLpNorm_integral_le_lintegral_eLpNorm (μ := μ₀) (ν := νF) hp hptop
        (hHF_meas.aestronglyMeasurable.congr hHF_ae)
      rw [show hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f = fun x ↦ ∫ u, Φ u * f (A u x) ∂μ₀
        from funext hres_eq]
      refine hmink.trans ?_
      calc
        ∫⁻ u, eLpNorm (fun x ↦ Φ u * f (A u x)) p νF ∂μ₀
            = ∫⁻ u, ‖Φ u‖ₑ * eLpNorm (fun x ↦ f (A u x)) p νF ∂μ₀ :=
              lintegral_congr fun u ↦ by
                have hsm : (fun x ↦ Φ u * f (A u x)) = Φ u • fun x ↦ f (A u x) := rfl
                rw [hsm, eLpNorm_const_smul]
        _ ≤ ∫⁻ u, ‖Φ u‖ₑ * eLpNorm (fun x ↦ f (A u x)) p ν ∂μ₀ :=
              lintegral_mono fun u ↦ by
                gcongr
                exact Measure.restrict_le_self
        _ = ∫⁻ u, ‖Φ u‖ₑ * eLpNorm f p ν ∂μ₀ := lintegral_congr fun u ↦ by
              change ‖Φ u‖ₑ * eLpNorm (f ∘ A u) p ν = ‖Φ u‖ₑ * eLpNorm f p ν
              rw [eLpNorm_comp_measurePreserving (discrete_aestronglyMeasurable f)
                (discrete_measurePreserving_mulEquiv ν (A u))]
        _ ≤ ∫⁻ u, ‖Φ u‖ₑ * eLpNorm f p ν ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = eLpNorm Φ 1 μ * eLpNorm f p ν := by
            rw [lintegral_mul_const _ hΦ.eNorm,
              eLpNorm_one_eq_lintegral_eNorm hΦ.aestronglyMeasurable]
    let g : G → ℂ := hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f
    let C : ℝ≥0∞ := eLpNorm Φ 1 μ * eLpNorm f p ν
    have hg_int_le : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂ν ≤ C ^ p.toReal := by
      rw [discrete_lintegral_eq_iSup_finset ν (fun x ↦ ‖g x‖ₑ ^ p.toReal)]
      refine iSup_le fun F ↦ ?_
      calc
        ∫⁻ x in (F : Set G), ‖g x‖ₑ ^ p.toReal ∂ν
            = (eLpNorm g p (ν.restrict (F : Set G))) ^ p.toReal := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
                (discrete_aestronglyMeasurable g), one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
        _ ≤ C ^ p.toReal := ENNReal.rpow_le_rpow (hfinset_le F) hp_pos.le
    calc
      eLpNorm g p ν = (∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) :=
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (discrete_aestronglyMeasurable g)
      _ ≤ (C ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hg_int_le (by positivity)
      _ = C := by rw [one_div, ENNReal.rpow_rpow_inv hp_pos.ne']

/-- `MemLp` preservation for `hausdorffOneVarOp` on an arbitrary (possibly uncountable) discrete
group `G` for `1 ≤ p ≤ ∞` with `Φ ∈ L¹(μ)`. -/
theorem memLp_hausdorffDiscreteGroupOp {p : ℝ≥0∞} (hp : 1 ≤ p) {Φ : Ω → ℂ} (hΦ : Measurable Φ)
    (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)} (hA : Measurable A) {f : G → ℂ}
    (hf : MemLp f p ν) :
    MemLp (hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f) p ν :=
  (eLpNorm_hausdorffDiscreteGroupOp_le hp hΦ hΦ_int hA hf).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hΦ_int).eLpNorm_lt_top hf.eLpNorm_lt_top)

/-- Bundled bounded `ℂ`-linear one-variable Hausdorff operator `Lp ℂ p ν →L[ℂ] Lp ℂ p ν` on an
arbitrary (possibly uncountable) discrete group `G` for `1 ≤ p ≤ ∞` with `Φ ∈ L¹(μ)`, without
`[SecondCountableTopology G]`, `[SigmaCompactSpace G]`, or `[SigmaFinite μ]`. -/
@[nolint defsWithUnderscore]
noncomputable def hausdorffDiscreteGroupOpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)} (hA : Measurable A) :
    Lp ℂ p ν →L[ℂ] Lp ℂ p ν :=
  let hae_eq : ∀ {u v : G → ℂ}, u =ᵐ[ν] v → u = v := fun {u v} huv ↦ by
    ext y
    by_contra hne
    have hpos : 0 < ν {y} := (isOpen_discrete {y}).measure_pos ν ⟨y, rfl⟩
    have hle : ν {y} ≤ ν {z | u z ≠ v z} := measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [ae_iff.mp huv] at hle
    exact hpos.ne' (le_antisymm hle zero_le)
  let lm : Lp ℂ p ν →ₗ[ℂ] Lp ℂ p ν :=
    { toFun := fun f ↦ (memLp_hausdorffDiscreteGroupOp Fact.out hΦ hΦ_int hA (Lp.memLp f)).toLp
        (hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
        have hae_int : ∀ (k : G → ℂ), MemLp k p ν →
            ∀ y, Integrable (fun u ↦ Φ u * k (A u y)) μ := fun k hk y ↦ by
          have hint := ae_integrable_hausdorffDiscreteGroupOp Fact.out hΦ hΦ_int hA hk
          by_contra hnot
          have hpos : 0 < ν {y} := (isOpen_discrete {y}).measure_pos ν ⟨y, rfl⟩
          have hle : ν {y} ≤ ν {z | ¬ Integrable (fun u ↦ Φ u * k (A u z)) μ} :=
            measure_mono (Set.singleton_subset_iff.mpr hnot)
          rw [ae_iff.mp hint] at hle
          exact hpos.ne' (le_antisymm hle zero_le)
        rw [hae_eq (Lp.coeFn_add f g)]
        simp only [hausdorffOneVarOp_def, Pi.add_apply]
        exact hausdorffOp_add (hae_int f (Lp.memLp f) x) (hae_int g (Lp.memLp g) x)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
        rw [hae_eq (Lp.coeFn_smul c f)]
        simp only [hausdorffOneVarOp_def, Pi.smul_apply]
        exact hausdorffOp_const_smul (fun u _ ↦ Φ u) (fun u x ↦ A u x) μ c f x }
  LinearMap.mkContinuous lm (eLpNorm Φ 1 μ).toReal fun f ↦ by
    have hmem := memLp_hausdorffDiscreteGroupOp Fact.out hΦ hΦ_int hA (Lp.memLp f)
    change ‖hmem.toLp (hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f)‖ ≤
      (eLpNorm Φ 1 μ).toReal * ‖f‖
    rw [Lp.norm_toLp _ hmem, Lp.norm_def, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono
      (ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hΦ_int).eLpNorm_lt_top.ne
        (Lp.eLpNorm_ne_top f)) ?_
    exact eLpNorm_hausdorffDiscreteGroupOp_le Fact.out hΦ hΦ_int hA (Lp.memLp f)

/-- Almost-everywhere representative of `hausdorffDiscreteGroupOpCLM`. -/
theorem coeFn_hausdorffDiscreteGroupOpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)} (hA : Measurable A)
    (f : Lp ℂ p ν) :
    hausdorffDiscreteGroupOpCLM hΦ hΦ_int hA f =ᵐ[ν]
      hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f :=
  MemLp.coeFn_toLp (memLp_hausdorffDiscreteGroupOp Fact.out hΦ hΦ_int hA (Lp.memLp f))

/-- Almost-everywhere representative of `hausdorffDiscreteGroupOpCLM` evaluated against any
`ν`-a.e. equal function `g : G → ℂ`. -/
theorem coeFn_hausdorffDiscreteGroupOpCLM_of_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)} (hA : Measurable A)
    {f : Lp ℂ p ν} {g : G → ℂ} (hfg : (f : G → ℂ) =ᵐ[ν] g) :
    hausdorffDiscreteGroupOpCLM hΦ hΦ_int hA f =ᵐ[ν]
      hausdorffOneVarOp Φ (fun u x ↦ A u x) μ g := by
  have heq : (f : G → ℂ) = g := by
    ext x
    have hemp : {y : G | f y ≠ g y} = ∅ := discrete_null_eq_empty ν (ae_iff.mp hfg)
    by_contra hne
    exact Set.notMem_empty x (hemp ▸ hne)
  rw [← heq]
  exact coeFn_hausdorffDiscreteGroupOpCLM hΦ hΦ_int hA f

/-- Operator norm bound `‖T‖ ≤ ‖Φ‖_{L¹(μ)}` for `hausdorffDiscreteGroupOpCLM`. -/
theorem norm_hausdorffDiscreteGroupOpCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ* G)} (hA : Measurable A) :
    ‖hausdorffDiscreteGroupOpCLM (p := p) (ν := ν) hΦ hΦ_int hA‖ ≤ (eLpNorm Φ 1 μ).toReal := by
  dsimp only [hausdorffDiscreteGroupOpCLM]
  exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

end DiscreteGroupOperators

end Papers.arxiv_2506_14333
