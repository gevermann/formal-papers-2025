module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.Theorem1

import PaperLib.Analysis.Fourier.TruncatedHilbert
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Positive-Dimension Non-Vacuity Witness (`n = 1` Hyperplane) (`arXiv:2509.26547`)

Proves unconditionally under standard Lean axioms that the 1-dimensional hyperplane
$H_0 = \{x \in \mathbb{R}^2 : x_1 = 0\}$ equipped with $\mu_1 = \mathcal{H}^1|_{H_0}$ satisfies
all hypotheses and conclusion of `theorem1`, establishing positive-dimension non-vacuity of the
main theorem via
`PaperLib.Analysis.Fourier.TruncatedHilbert.integral_sq_truncatedHilbertTrunc_le`.

## Main declarations

* `Papers.«arxiv-2509.26547».hasBWGL_hyperplane_one`: unconditional witness that
  `μ₁ = μH[1].restrict (EuclideanSpace.hyperplane 1 0)` has `ediam μ₁.support = ⊤` and satisfies
  `HasBWGL 1 μ₁` via `theorem1`.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Theorem `teo1`,
  lines 341–344).

-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

private noncomputable def lineEmbed : ℝ →ₗᵢ[ℝ] Euc 1 where
  toFun t := EuclideanSpace.single (0 : Fin 2) t
  map_add' a b := by ext i; fin_cases i <;> simp [EuclideanSpace.single]
  map_smul' c a := by ext i; fin_cases i <;> simp [EuclideanSpace.single]
  norm_map' a := by simp [Real.norm_eq_abs]

private lemma lineEmbed_apply_zero (t : ℝ) : lineEmbed t 0 = t := by
  simp [lineEmbed, EuclideanSpace.single]

private lemma lineEmbed_apply_one (t : ℝ) : lineEmbed t 1 = 0 := by
  simp [lineEmbed, EuclideanSpace.single]

private lemma range_lineEmbed :
    Set.range (lineEmbed : ℝ → Euc 1) =
      (EuclideanSpace.hyperplane 1 0 : Set (Euc 1)) := by
  ext y
  rw [SetLike.mem_coe, EuclideanSpace.mem_hyperplane_iff]
  refine ⟨?_, fun hy ↦ ⟨y 0, ?_⟩⟩
  · rintro ⟨t, rfl⟩; exact lineEmbed_apply_one t
  · ext i; fin_cases i
    · exact lineEmbed_apply_zero (y 0)
    · simpa [Fin.last] using (lineEmbed_apply_one (y 0)).trans hy.symm

private lemma hyperplane_one_measure_eq :
    (μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))) =
      Measure.map (lineEmbed : ℝ → Euc 1) volume := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply lineEmbed.continuous.measurable hs,
    ← range_lineEmbed,
    show s ∩ Set.range (lineEmbed : ℝ → Euc 1) =
        (lineEmbed : ℝ → Euc 1) '' ((lineEmbed : ℝ → Euc 1) ⁻¹' s) by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨hys, t, hteq⟩ ↦ ⟨t, hteq ▸ hys, hteq⟩,
        fun ⟨t, hts, hteq⟩ ↦ ⟨hteq ▸ hts, t, hteq⟩⟩,
    lineEmbed.isometry.hausdorffMeasure_image (Or.inl zero_le_one),
    MeasureTheory.hausdorffMeasure_real]

private lemma hyperplane_one_isClosed :
    IsClosed (EuclideanSpace.hyperplane 1 0 : Set (Euc 1)) := by
  have heq : (EuclideanSpace.hyperplane 1 0 : Set (Euc 1)) =
      {x : Euc 1 | x (Fin.last 1) = 0} :=
    Set.ext fun _ ↦ EuclideanSpace.mem_hyperplane_iff
  rw [heq]
  exact EuclideanSpace.isClosed_hyperplaneSlice 1 0

private lemma hyperplane_one_support_eq :
    (μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))).support =
      (EuclideanSpace.hyperplane 1 0 : Set (Euc 1)) := by
  let μ₁ := μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))
  have hsub : μ₁.support ⊆ (EuclideanSpace.hyperplane 1 0 : Set (Euc 1)) := by
    intro x hx
    by_contra hxH
    have h0 : μ₁ (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))ᶜ = 0 := by
      rw [Measure.restrict_apply hyperplane_one_isClosed.measurableSet.compl,
        Set.compl_inter_self, measure_empty]
    have hnot : x ∉ μ₁.support := by
      rw [Measure.notMem_support_iff, Filter.eventually_smallSets]
      exact ⟨(EuclideanSpace.hyperplane 1 0 : Set (Euc 1))ᶜ,
        hyperplane_one_isClosed.isOpen_compl.mem_nhds hxH,
        fun u hu ↦ measure_mono_null hu h0⟩
    exact hnot hx
  refine Subset.antisymm hsub fun x hx ↦ ?_
  rw [← range_lineEmbed] at hx
  rcases hx with ⟨α, rfl⟩
  by_contra hnot
  rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hnot
  obtain ⟨U, hU, hU0⟩ := hnot
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hpos : 0 < μ₁ (Metric.ball (lineEmbed α) r) := by
    rw [show μ₁ = Measure.map (lineEmbed : ℝ → Euc 1) volume from hyperplane_one_measure_eq,
      Measure.map_apply lineEmbed.continuous.measurable measurableSet_ball,
      show (lineEmbed : ℝ → Euc 1) ⁻¹' Metric.ball (lineEmbed α) r = Metric.ball α r by
        ext t; simp [Metric.mem_ball],
      Real.volume_ball]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  exact hpos.ne' (hU0 (Metric.ball (lineEmbed α) r) hball)

private lemma hyperplane_one_isADRegular :
    IsADRegularMeasureWith 1 2
      (μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))) := by
  let μ₁ := μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))
  have hsupp : μ₁.support = (EuclideanSpace.hyperplane 1 0 : Set (Euc 1)) :=
    hyperplane_one_support_eq
  have hfin : IsFiniteMeasureOnCompacts μ₁ := ⟨fun K hK ↦ by
    rw [show μ₁ = Measure.map (lineEmbed : ℝ → Euc 1) volume from hyperplane_one_measure_eq,
      Measure.map_apply lineEmbed.continuous.measurable hK.measurableSet]
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    have hpre : (lineEmbed : ℝ → Euc 1) ⁻¹' K ⊆ Metric.ball (0 : ℝ) R := fun t ht ↦ by
      have htB := hR ht
      rw [Metric.mem_ball, dist_zero_right, ← lineEmbed.norm_map]
      simpa using htB
    exact (measure_mono hpre).trans_lt (by rw [Real.volume_ball]; exact ENNReal.ofReal_lt_top)⟩
  rw [isADRegularMeasureWith_iff]
  refine ⟨hfin, by norm_num, ⟨0, by rw [hsupp]; exact EuclideanSpace.mem_hyperplane_iff.mpr rfl⟩,
    ?_, fun _ x _ ↦ ?_, ?_⟩
  · have hball1 : μ₁ (Metric.ball (lineEmbed 0) 1) = ENNReal.ofReal 2 := by
      rw [show μ₁ = Measure.map (lineEmbed : ℝ → Euc 1) volume from hyperplane_one_measure_eq,
        Measure.map_apply lineEmbed.continuous.measurable measurableSet_ball,
        show (lineEmbed : ℝ → Euc 1) ⁻¹' Metric.ball (lineEmbed 0) 1 = Metric.ball (0 : ℝ) 1 by
          ext t; simp [Metric.mem_ball],
        Real.volume_ball]
      norm_num
    intro hzero
    have h0 : μ₁ (Metric.ball (lineEmbed 0) 1) = 0 := by
      have hsub : μ₁ (Metric.ball (lineEmbed 0) 1) ≤ μ₁ μ₁.support := by
        calc μ₁ (Metric.ball (lineEmbed 0) 1)
            ≤ μ₁ Set.univ := measure_mono (Set.subset_univ _)
          _ = μ₁ μ₁.support := by
              rw [hsupp]
              change (μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))) Set.univ =
                (μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1)))
                  (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))
              rw [Measure.restrict_apply_univ,
                Measure.restrict_apply hyperplane_one_isClosed.measurableSet, Set.inter_self]
      exact le_antisymm (hsub.trans hzero.le) bot_le
    rw [hball1] at h0
    norm_num at h0
  · rw [hyperplane_one_measure_eq,
      Measure.map_apply lineEmbed.continuous.measurable (measurableSet_singleton x)]
    exact (Set.Subsingleton.measure_zero
      (Set.subsingleton_singleton.preimage lineEmbed.isometry.injective) _)
  · intro x hx r hr _
    rw [hsupp, ← range_lineEmbed] at hx
    rcases hx with ⟨α, rfl⟩
    have hball : μ₁ (Metric.ball (lineEmbed α) r) = ENNReal.ofReal (2 * r) := by
      rw [show μ₁ = Measure.map (lineEmbed : ℝ → Euc 1) volume from hyperplane_one_measure_eq,
        Measure.map_apply lineEmbed.continuous.measurable measurableSet_ball,
        show (lineEmbed : ℝ → Euc 1) ⁻¹' Metric.ball (lineEmbed α) r = Metric.ball α r by
          ext t; simp [Metric.mem_ball],
        Real.volume_ball]
    rw [hball]
    refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
    · simp; linarith
    · simp

private lemma hyperplane_one_hasL2BoundedRiesz :
    HasL2BoundedRieszTransformWith 1 (6 * Real.pi)
      (μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))) := by
  let μ₁ := μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))
  have hμ₁_eq : μ₁ = Measure.map (lineEmbed : ℝ → Euc 1) volume := hyperplane_one_measure_eq
  have hι_emb : MeasurableEmbedding (lineEmbed : ℝ → Euc 1) :=
    lineEmbed.isometry.isClosedEmbedding.measurableEmbedding
  obtain ⟨ψ, hψ⟩ := exists_isEvenUnitCutoff
  rw [hasL2BoundedRieszTransformWith_iff]
  refine ⟨by positivity, fun ε hε f hf ↦ ?_⟩
  let g : ℝ → ℝ := fun β ↦ f (lineEmbed β)
  have hg2 : MemLp g 2 volume := by
    have hf' : MemLp f 2 (Measure.map (lineEmbed : ℝ → Euc 1) volume) := by
      rw [← hμ₁_eq]; exact hf
    exact hf'.comp_of_map lineEmbed.continuous.measurable.aemeasurable
  let K_ε : ℝ → ℝ := fun ρ ↦ if ε < |ρ| then ρ⁻¹ else 0
  have hK_meas : Measurable K_ε :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_id.inv measurable_const
  have hK_sq_int : Integrable (fun ρ : ℝ ↦ K_ε ρ ^ 2) volume := by
    let term1 : ℝ → ℝ := (Set.Ioi ε).indicator (fun ρ ↦ ρ ^ (-2 : ℝ))
    have ht1 : Integrable term1 volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hε).integrable_indicator measurableSet_Ioi
    have ht2 : Integrable (fun ρ : ℝ ↦ term1 (-ρ)) volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr ht1
    have hsum_eq : (fun ρ : ℝ ↦ K_ε ρ ^ 2) = fun ρ ↦ term1 ρ + term1 (-ρ) := by
      ext ρ
      dsimp only [K_ε, term1]
      by_cases hρ_pos : ε < ρ
      · have hneg : ¬ ε < -ρ := by linarith
        have habs : ε < |ρ| := hρ_pos.trans_le (le_abs_self ρ)
        have hmem : ρ ∈ Set.Ioi ε := hρ_pos
        have hnmem : -ρ ∉ Set.Ioi ε := hneg
        simp only [habs, ↓reduceIte]
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem, add_zero]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast, inv_pow]
      · by_cases hρ_neg : ε < -ρ
        · have habs : ε < |ρ| := hρ_neg.trans_le (neg_le_abs ρ)
          have hnmem : ρ ∉ Set.Ioi ε := hρ_pos
          have hmem : -ρ ∈ Set.Ioi ε := hρ_neg
          simp only [habs, ↓reduceIte]
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_mem hmem, zero_add]
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
            Real.rpow_natCast, inv_pow, neg_sq]
        · have habs : ¬ ε < |ρ| := fun h ↦ by
            rcases le_or_gt 0 ρ with h0 | h0
            · exact hρ_pos (by rwa [abs_of_nonneg h0] at h)
            · exact hρ_neg (by rwa [abs_of_neg h0] at h)
          simp [hρ_pos, hρ_neg, habs]
    rw [hsum_eq]
    exact ht1.add ht2
  have hK2 : MemLp K_ε 2 volume :=
    (memLp_two_iff_integrable_sq hK_meas.aestronglyMeasurable).mpr hK_sq_int
  have hK2_shift : ∀ α : ℝ, MemLp (fun β : ℝ ↦ K_ε (α - β)) 2 volume := fun α ↦ by
    have hmp : MeasurePreserving (fun β : ℝ ↦ α - β) volume volume := by
      convert (measurePreserving_add_left (volume : Measure ℝ) α).comp
        (Measure.measurePreserving_neg volume) using 1
      ext β; simp [sub_eq_add_neg]
    exact hK2.comp_measurePreserving hmp
  let T_real : (ℝ → ℝ) → ℝ → ℝ := fun G α ↦ ∫ β : ℝ, K_ε (α - β) * G β
  have hT_map_eq : ∀ α : ℝ,
      truncatedRieszTransform 1 μ₁ ε f (lineEmbed α) = lineEmbed (T_real g α) := fun α ↦ by
    rw [truncatedRieszTransform_apply, hμ₁_eq]
    let S := {y : Euc 1 | ε < dist (lineEmbed α) y}
    have hS_pre : (lineEmbed : ℝ → Euc 1) ⁻¹' S = {β : ℝ | ε < |α - β|} := by
      ext β; simp [S, lineEmbed.isometry.dist_eq, Real.dist_eq]
    have h_ker : ∀ β ∈ {β : ℝ | ε < |α - β|},
        f (lineEmbed β) • rieszLayerKernel 1 (lineEmbed α - lineEmbed β) =
          lineEmbed (K_ε (α - β) * g β) := fun β hβ ↦ by
      have hne : α - β ≠ 0 := by intro heq; simp [heq] at hβ; linarith
      have hnorm : ‖lineEmbed (α - β)‖ = |α - β| := by
        rw [lineEmbed.norm_map, Real.norm_eq_abs]
      rw [← map_sub, rieszLayerKernel_def, hnorm,
        show (-(↑(1 : ℕ) : ℝ) - 1) = (-2 : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, smul_smul,
        ← map_smul]
      congr 1
      have hβ' : ε < |α - β| := hβ
      simp only [K_ε, hβ', ↓reduceIte, g, smul_eq_mul]
      field_simp [hne]
    have hint_real : Integrable (fun β ↦ K_ε (α - β) * g β) volume :=
      (hK2_shift α).integrable_mul hg2
    have hS_meas : MeasurableSet {β : ℝ | ε < |α - β|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_const.sub measurable_id))
    rw [hι_emb.setIntegral_map, hS_pre]
    calc ∫ β in {β : ℝ | ε < |α - β|},
          f (lineEmbed β) • rieszLayerKernel 1 (lineEmbed α - lineEmbed β)
        = ∫ β in {β : ℝ | ε < |α - β|}, lineEmbed (K_ε (α - β) * g β) :=
          setIntegral_congr_fun hS_meas h_ker
      _ = ∫ β : ℝ, lineEmbed (K_ε (α - β) * g β) := by
          rw [← integral_indicator hS_meas]
          congr 1; ext β
          by_cases hβ : ε < |α - β|
          · simp [Set.indicator, hβ]
          · simp [Set.indicator, hβ, K_ε]
      _ = lineEmbed (T_real g α) :=
          lineEmbed.toContinuousLinearMap.integral_comp_comm hint_real
  let proj₀ : Euc 1 → ℝ := fun x ↦ x 0
  have hT_real_meas : AEStronglyMeasurable (T_real g) volume := by
    have hK_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K_ε (p.1 - p.2))
        (volume.prod volume) :=
      (hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    have hg_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2) (volume.prod volume) :=
      hg2.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (hK_prod.mul hg_prod).integral_prod_right'
  let F_ext : Euc 1 → Euc 1 := fun x ↦ lineEmbed (T_real g (proj₀ x))
  have hT_ae_F : truncatedRieszTransform 1 μ₁ ε f =ᵐ[μ₁] F_ext := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := (Set.range (lineEmbed : ℝ → Euc 1))ᶜ) (fun x hx ↦ ?_) ?_
    · intro hmem
      rcases hmem with ⟨α, rfl⟩
      apply hx
      simp only [F_ext, proj₀, lineEmbed_apply_zero]
      exact hT_map_eq α
    · rw [hμ₁_eq, Measure.map_apply lineEmbed.continuous.measurable
        (MeasurableSet.compl (range_lineEmbed ▸ hyperplane_one_isClosed.measurableSet))]
      simp
  have hT_lintegral :
      ∫⁻ α : ℝ, ENNReal.ofReal (T_real g α ^ 2) ∂volume ≤
        ENNReal.ofReal ((6 * Real.pi) ^ 2) * ∫⁻ α : ℝ, ENNReal.ofReal (g α ^ 2) ∂volume := by
    let g_k : ℕ → ℝ → ℝ := fun k ↦ (Set.Icc (-(k : ℝ)) k).indicator g
    have hg_k_bound : ∀ k : ℕ,
        ∫⁻ α : ℝ, ENNReal.ofReal (T_real (g_k k) α ^ 2) ∂volume ≤
          ENNReal.ofReal ((6 * Real.pi) ^ 2) * ∫⁻ α : ℝ, ENNReal.ofReal (g α ^ 2) ∂volume := by
      intro k
      have hg_k2 : MemLp (g_k k) 2 volume := hg2.indicator measurableSet_Icc.nullMeasurableSet
      have hg_k1 : Integrable (g_k k) volume := by
        have : IsFiniteMeasure (volume.restrict (Set.Icc (-(k : ℝ)) k)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        exact (IntegrableOn.integrable_indicator
          ((hg2.restrict (Set.Icc (-(k : ℝ)) k)).integrable one_le_two) measurableSet_Icc)
      let H_M : ℕ → ℝ → ℝ := fun M α ↦
        2 * Real.pi * truncatedHilbertTrunc ψ ((M : ℝ) + 1) ε (g_k k) α
      have hH_meas : ∀ M : ℕ, AEStronglyMeasurable (fun α ↦ ENNReal.ofReal (H_M M α ^ 2)) volume :=
        fun M ↦ by
        have h1 : Integrable (fun α ↦ truncatedHilbertTrunc ψ ((M : ℝ) + 1) ε (g_k k) α ^ 2)
            volume :=
          integrable_sq_truncatedHilbertTrunc hψ (r := (M : ℝ) + 1) (η := ε)
            (by positivity) hε hg_k1
        have h2 : AEStronglyMeasurable (fun α ↦ (2 * Real.pi) ^ 2 *
            truncatedHilbertTrunc ψ ((M : ℝ) + 1) ε (g_k k) α ^ 2) volume :=
          h1.aestronglyMeasurable.const_mul _
        refine ENNReal.continuous_ofReal.comp_aestronglyMeasurable ?_
        simpa only [H_M, mul_pow] using h2
      have hH_bound : ∀ M : ℕ,
          ∫⁻ α : ℝ, ENNReal.ofReal (H_M M α ^ 2) ∂volume ≤
            ENNReal.ofReal ((6 * Real.pi) ^ 2) * ∫⁻ α : ℝ, ENNReal.ofReal (g α ^ 2) ∂volume := by
        intro M
        have hsq_M : Integrable (fun α ↦ H_M M α ^ 2) volume := by
          have := (integrable_sq_truncatedHilbertTrunc hψ (r := (M : ℝ) + 1) (η := ε)
            (by positivity) hε hg_k1).const_mul ((2 * Real.pi) ^ 2)
          simpa only [H_M, mul_pow] using this
        have hsq_g : Integrable (fun α ↦ g_k k α ^ 2) volume := by
          simpa [Real.norm_eq_abs, sq_abs] using hg_k2.integrable_norm_pow two_ne_zero
        have hsq_g0 : Integrable (fun α ↦ g α ^ 2) volume := by
          simpa [Real.norm_eq_abs, sq_abs] using hg2.integrable_norm_pow two_ne_zero
        have hint_le : ∫ α : ℝ, H_M M α ^ 2 ≤ (6 * Real.pi) ^ 2 * ∫ α : ℝ, g_k k α ^ 2 := by
          have hhil := integral_sq_truncatedHilbertTrunc_le hψ (r := (M : ℝ) + 1) (η := ε)
            (by positivity) hε hg_k1 hg_k2
          calc ∫ α : ℝ, H_M M α ^ 2
              = (2 * Real.pi) ^ 2 * ∫ α : ℝ,
                  truncatedHilbertTrunc ψ ((M : ℝ) + 1) ε (g_k k) α ^ 2 := by
                simp only [H_M, mul_pow, integral_const_mul]
            _ ≤ (2 * Real.pi) ^ 2 * (9 * ∫ α : ℝ, g_k k α ^ 2) :=
                mul_le_mul_of_nonneg_left hhil (sq_nonneg _)
            _ = (6 * Real.pi) ^ 2 * ∫ α : ℝ, g_k k α ^ 2 := by ring
        rw [← ofReal_integral_eq_lintegral_ofReal hsq_M (ae_of_all _ fun _ ↦ sq_nonneg _),
          ← ofReal_integral_eq_lintegral_ofReal hsq_g0 (ae_of_all _ fun _ ↦ sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg (6 * Real.pi))]
        refine ENNReal.ofReal_le_ofReal (hint_le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
        refine integral_mono hsq_g hsq_g0 fun α ↦ ?_
        dsimp only [g_k]
        by_cases hα : α ∈ Set.Icc (-(k : ℝ)) k
        · simp [Set.indicator_of_mem hα]
        · simp [Set.indicator_of_notMem hα, sq_nonneg]
      have hlim : ∀ α : ℝ, Tendsto (fun M : ℕ ↦ ENNReal.ofReal (H_M M α ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (T_real (g_k k) α ^ 2))) := fun α ↦ by
        refine tendsto_const_nhds.congr' ?_
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨Nat.ceil (2 * (|α| + k)), fun M hM ↦ ?_⟩
        have hM_ge : 2 * (|α| + k) ≤ (M : ℝ) + 1 := by
          have := Nat.le_of_ceil_le hM
          linarith
        have hpt_eq : H_M M α = T_real (g_k k) α := by
          dsimp only [H_M, T_real]
          rw [truncatedHilbertTrunc_def, ← integral_const_mul]
          congr 1; ext β
          by_cases hβ : β ∈ Set.Icc (-(k : ℝ)) k
          · have hβ_abs : |β| ≤ (k : ℝ) := abs_le.mpr hβ
            have hdiff : |α - β| ≤ ((M : ℝ) + 1) / 2 := by
              have htri := abs_sub α β
              linarith
            have hcut := cutoffScale_eq_one hψ (by positivity : (0 : ℝ) < (M : ℝ) + 1) hdiff
            rw [truncatedHilbertKernel_def]
            by_cases hε' : ε < |α - β|
            · simp only [hε', ↓reduceIte, hcut, one_div, K_ε]
              have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
              field_simp [hpi]
            · simp [hε', K_ε]
          · simp [g_k, Set.indicator_of_notMem hβ]
        rw [hpt_eq]
      have hfat := lintegral_liminf_le' (μ := volume) (u := atTop)
        fun M ↦ (hH_meas M).aemeasurable
      have hlim_eq : (fun α ↦ liminf (fun M ↦ ENNReal.ofReal (H_M M α ^ 2)) atTop) =
          fun α ↦ ENNReal.ofReal (T_real (g_k k) α ^ 2) :=
        funext fun α ↦ (hlim α).liminf_eq
      rw [hlim_eq] at hfat
      exact hfat.trans (liminf_le_of_frequently_le' (Eventually.of_forall hH_bound).frequently)
    have hk_meas : ∀ k : ℕ, AEStronglyMeasurable (fun α ↦ ENNReal.ofReal (T_real (g_k k) α ^ 2))
        volume := fun k ↦ by
      have hk2 : MemLp (g_k k) 2 volume := hg2.indicator measurableSet_Icc.nullMeasurableSet
      have hK_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K_ε (p.1 - p.2))
          (volume.prod volume) :=
        (hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      have hgk_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g_k k p.2) (volume.prod volume) :=
        hk2.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hT_k_meas : AEStronglyMeasurable (T_real (g_k k)) volume :=
        (hK_prod.mul hgk_prod).integral_prod_right'
      exact ENNReal.continuous_ofReal.comp_aestronglyMeasurable (hT_k_meas.pow 2)
    have hk_lim : ∀ α : ℝ,
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal (T_real (g_k k) α ^ 2)) atTop
          (𝓝 (ENNReal.ofReal (T_real g α ^ 2))) := fun α ↦ by
      have htend : Tendsto (fun k : ℕ ↦ T_real (g_k k) α) atTop (𝓝 (T_real g α)) := by
        refine tendsto_integral_of_dominated_convergence (fun β ↦ |K_ε (α - β) * g β|)
          ?_ ?_ ?_ ?_
        · intro k
          exact ((hK_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
            (hg2.indicator measurableSet_Icc.nullMeasurableSet).aestronglyMeasurable
        · exact ((hK2_shift α).integrable_mul hg2).norm
        · intro k
          refine ae_of_all _ fun β ↦ ?_
          dsimp only [g_k]
          by_cases hβ : β ∈ Set.Icc (-(k : ℝ)) k
          · simp [Set.indicator_of_mem hβ, Real.norm_eq_abs]
          · rw [Set.indicator_of_notMem hβ, mul_zero, norm_zero]; positivity
        · refine ae_of_all _ fun β ↦ ?_
          refine tendsto_const_nhds.congr' ?_
          rw [Filter.EventuallyEq, Filter.eventually_atTop]
          obtain ⟨k₀, hk₀⟩ := exists_nat_ge |β|
          refine ⟨k₀, fun k hk ↦ ?_⟩
          have hmem : β ∈ Set.Icc (-(k : ℝ)) k :=
            abs_le.mp (hk₀.trans (by exact_mod_cast hk))
          simp [g_k, Set.indicator_of_mem hmem]
      exact (ENNReal.continuous_ofReal.continuousAt.comp
        ((continuous_pow 2).continuousAt)).tendsto.comp htend
    have hfat2 := lintegral_liminf_le' (μ := volume) (u := atTop)
      fun k ↦ (hk_meas k).aemeasurable
    have hlim2_eq : (fun α ↦ liminf (fun k ↦ ENNReal.ofReal (T_real (g_k k) α ^ 2)) atTop) =
        fun α ↦ ENNReal.ofReal (T_real g α ^ 2) :=
      funext fun α ↦ (hk_lim α).liminf_eq
    rw [hlim2_eq] at hfat2
    exact hfat2.trans (liminf_le_of_frequently_le' (Eventually.of_forall hg_k_bound).frequently)
  have heLp_eq : eLpNorm (truncatedRieszTransform 1 μ₁ ε f) 2 μ₁ = eLpNorm (T_real g) 2 volume := by
    rw [eLpNorm_congr_ae hT_ae_F, hμ₁_eq, hι_emb.eLpNorm_map_measure]
    have hF_comp : AEStronglyMeasurable (F_ext ∘ (lineEmbed : ℝ → Euc 1)) volume := by
      simpa only [Function.comp_def, F_ext, proj₀, lineEmbed_apply_zero] using
        lineEmbed.continuous.comp_aestronglyMeasurable hT_real_meas
    refine eLpNorm_congr_norm_ae hF_comp hT_real_meas (ae_of_all _ fun α ↦ ?_)
    dsimp only [Function.comp_apply, F_ext, proj₀]
    rw [lineEmbed_apply_zero, lineEmbed.norm_map]
  have heLp_le : eLpNorm (truncatedRieszTransform 1 μ₁ ε f) 2 μ₁ ≤
      ENNReal.ofReal (6 * Real.pi) * eLpNorm f 2 μ₁ := by
    rw [heLp_eq, show eLpNorm f 2 μ₁ = eLpNorm g 2 volume by
      rw [hμ₁_eq, hι_emb.eLpNorm_map_measure]; rfl]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hT_real_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg2.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hlhs : (∫⁻ α : ℝ, ‖T_real g α‖ₑ ^ (2 : ℝ) ∂volume) =
        ∫⁻ α : ℝ, ENNReal.ofReal (T_real g α ^ 2) ∂volume := by
      refine lintegral_congr_ae (ae_of_all _ fun α ↦ ?_)
      dsimp only
      rw [← ofReal_norm (T_real g α), ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
        Real.norm_eq_abs, sq_abs]
    have hrhs : (∫⁻ α : ℝ, ‖g α‖ₑ ^ (2 : ℝ) ∂volume) =
        ∫⁻ α : ℝ, ENNReal.ofReal (g α ^ 2) ∂volume := by
      refine lintegral_congr_ae (ae_of_all _ fun α ↦ ?_)
      dsimp only
      rw [← ofReal_norm (g α), ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
        Real.norm_eq_abs, sq_abs]
    rw [hlhs, hrhs]
    calc (∫⁻ α : ℝ, ENNReal.ofReal (T_real g α ^ 2) ∂volume) ^ (2 : ℝ)⁻¹
        ≤ (ENNReal.ofReal ((6 * Real.pi) ^ 2) *
            ∫⁻ α : ℝ, ENNReal.ofReal (g α ^ 2) ∂volume) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow hT_lintegral (by norm_num)
      _ = (ENNReal.ofReal ((6 * Real.pi) ^ 2)) ^ (2 : ℝ)⁻¹ *
            (∫⁻ α : ℝ, ENNReal.ofReal (g α ^ 2) ∂volume) ^ (2 : ℝ)⁻¹ :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (6 * Real.pi) *
            (∫⁻ α : ℝ, ENNReal.ofReal (g α ^ 2) ∂volume) ^ (2 : ℝ)⁻¹ := by
          rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  exact ⟨heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), heLp_le⟩

/-- Unconditional positive-dimension non-vacuity check: the 1-dimensional hyperplane
$H_0 = \{x \in \mathbb{R}^2 : x_1 = 0\}$ equipped with $\mu_1 = \mathcal{H}^1|_{H_0}$ has infinite
support diameter (`ediam = ⊤`), is $1$-ADR (`C = 2`), satisfies `HasBAUPP 1 μ₁`, has
$L^2(\mu_1)$-bounded $1$-Riesz transform (`C_R = 6π`, proved unconditionally from
`PaperLib.Analysis.Fourier.TruncatedHilbert.integral_sq_truncatedHilbertTrunc_le`), and
therefore satisfies `HasBWGL 1 μ₁` unconditionally via `theorem1`. -/
theorem hasBWGL_hyperplane_one :
    HasBWGL 1 (μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))) ∧
      Metric.ediam (μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))).support = ⊤ := by
  let μ₁ := μH[1].restrict (EuclideanSpace.hyperplane 1 0 : Set (Euc 1))
  have hbaupp : HasBAUPP 1 μ₁ := by
    rw [hasBAUPP_iff]
    refine fun ε hε ↦ ⟨0, le_rfl, fun x₀ _ r _ _ ↦ ?_⟩
    have hzero : ∀ x ∈ μ₁.support ∩ Metric.ball x₀ r, ∀ t ∈ Set.Ioo (0 : ℝ) r,
        (@ite ℝ≥0∞ (IsBAUPPAt 1 μ₁.support x t ε) (Classical.propDecidable _) 0 1) *
          ENNReal.ofReal t⁻¹ = 0 := by
      intro x hx t ht
      have hxH : x ∈ EuclideanSpace.hyperplane 1 0 :=
        SetLike.mem_coe.mp (hyperplane_one_support_eq ▸ hx.1)
      have hbat : IsBAUPPAt 1 μ₁.support x t ε := by
        have hbw := (isBWGLAt_hyperplane 1 0 hxH ht.1).mono hε.le
        rw [hyperplane_one_support_eq]
        exact hbw.isBAUPPAt
      simp only [hbat, ↓reduceIte, zero_mul]
    have hint0 : ∀ x ∈ μ₁.support ∩ Metric.ball x₀ r,
        ∫⁻ t in Set.Ioo (0 : ℝ) r,
          (@ite ℝ≥0∞ (IsBAUPPAt 1 μ₁.support x t ε) (Classical.propDecidable _) 0 1) *
            ENNReal.ofReal t⁻¹ ∂volume = 0 := fun x hx ↦ by
      rw [setLIntegral_congr_fun measurableSet_Ioo (hzero x hx)]
      simp
    have hclosed : MeasurableSet (μ₁.support ∩ Metric.ball x₀ r) :=
      Measure.isClosed_support.measurableSet.inter measurableSet_ball
    rw [setLIntegral_congr_fun hclosed hint0]
    simp
  have hdiam : Metric.ediam μ₁.support = ⊤ := by
    rw [hyperplane_one_support_eq, ← range_lineEmbed]
    refine ENNReal.eq_top_of_forall_nnreal_le fun R ↦ ?_
    have h0 : lineEmbed 0 ∈ Set.range (lineEmbed : ℝ → Euc 1) := ⟨0, rfl⟩
    have hR : lineEmbed (R : ℝ) ∈ Set.range (lineEmbed : ℝ → Euc 1) := ⟨(R : ℝ), rfl⟩
    have hed : (R : ℝ≥0∞) = edist (lineEmbed (R : ℝ)) (lineEmbed 0) := by
      rw [edist_dist, lineEmbed.isometry.dist_eq, dist_zero_right,
        Real.norm_of_nonneg R.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact hed.trans_le (Metric.edist_le_ediam_of_mem hR h0)
  exact ⟨theorem1 hyperplane_one_isADRegular.isADRegularMeasure hbaupp
    hyperplane_one_hasL2BoundedRiesz.hasL2BoundedRieszTransform, hdiam⟩

end Papers.arxiv_2509_26547
