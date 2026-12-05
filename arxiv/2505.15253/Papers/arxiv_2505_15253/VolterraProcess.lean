module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15253.ClusterLaplace
public import Papers.arxiv_2505_15253.PredictableIntensity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Backward Volterra Exponential Process and Predictability (`arXiv:2505.15253v1`)

Constructs the backward Volterra exponential martingale candidate `volterraRightM`, its predictable
left-limit modification `volterraPredM`, and the predictable measurability, pathwise left
continuity, and backward tail-hazard decay estimates needed for the Hawkes–Oakes cluster
representation of Théo Leblanc, *Exponential moments for Hawkes processes
under minimal assumptions* (`moment_exp_ECP_post_print.tex`,
Section 2, lines 196–217).

## Main declarations

* `measurable_fst_fullPredictableSigma`,
  `IsAdaptedPointProcess.measurable_measure_restrict`,
  `IsAdaptedPointProcess.measurable_setLIntegral`: adapted restriction and time-projection
  measurability helpers.
* `volterraPastWeightENN`, `volterraPastPhiENN`, `volterraLeftPhiENN`, `volterraPastHazardENN`,
  `volterraLeftHazardENN`, `volterraImmDefectENN`, `volterraRightExpENN`, `volterraLeftExpENN`,
  `volterraRightM`, `volterraLeftM`, `volterraGoodBaseEvent`, `volterraPredM`: backward Volterra
  exponential process and predictable left-limit modification.
* `measurable_volterraRightM`, `measurable_volterraLeftM_time`,
  `measurable_hawkesIntensityENN_time`, `measurable_hawkesIntensity_time`,
  `measurable_volterraPredM`: time and joint predictability.
* `ae_mem_volterraGoodBaseEvent`, `tendsto_lintegral_volterraPastHazardENN_zero`,
  `volterraRightExpENN_lt_top`: stationarity-based finiteness and `t₀ → -∞` hazard decay.

## Source correspondence

Corresponds to `moment_exp_ECP_post_print.tex`:
*  (lines 210–217): backward Volterra exponential process, predictability,
  and initial-history hazard vanishing.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Predictable measurability and adapted set-integral helpers -/

section PredictableHelpers

/-- The first-coordinate projection `(t, ω) ↦ t` is measurable with respect to
`fullPredictableSigma ℱ`. -/
theorem measurable_fst_fullPredictableSigma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ mΩ) :
    Measurable[fullPredictableSigma ℱ, inferInstance] (Prod.fst : ℝ × Ω → ℝ) := by
  let _ : MeasurableSpace (ℝ × Ω) := fullPredictableSigma ℱ
  have hgen : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom {S : Set ℝ | ∃ l u : ℝ, l < u ∧ Set.Ioc l u = S} :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ)
  rw [hgen]
  intro s hs
  induction hs with
  | basic _ hu =>
    rcases hu with ⟨l, u, _, rfl⟩
    have hpre : (Prod.fst : ℝ × Ω → ℝ) ⁻¹' Set.Ioc l u = Set.Ioc l u ×ˢ Set.univ := by
      ext p; simp
    rw [hpre]
    exact measurableSet_Ioc_prod_fullPredictableSigma l u MeasurableSet.univ
  | empty =>
    rw [Set.preimage_empty]
    exact MeasurableSet.empty
  | compl _ _ ih =>
    rw [Set.preimage_compl]
    exact ih.compl
  | iUnion _ _ ih =>
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion ih

/-- For an `ℱ`-adapted point process `N`, `ω ↦ (N ω m).toMeasure.restrict S` is `ℱ t`-measurable
whenever `S ⊆ Set.Iic t` is measurable. -/
theorem IsAdaptedPointProcess.measurable_measure_restrict {Ω M : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {N : Ω → M → PointConfig ℝ}
    (hadap : IsAdaptedPointProcess ℱ N) (t : ℝ) (m : M) {S : Set ℝ}
    (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Iic t) :
    Measurable[ℱ t, inferInstance] (fun ω ↦ (N ω m).toMeasure.restrict S) := by
  let _ : MeasurableSpace Ω := ℱ t
  refine Measure.measurable_measure.mpr fun E hE ↦ ?_
  simp_rw [Measure.restrict_apply hE]
  let B (n : ℕ) : Set ℝ := E ∩ S ∩ Set.Icc (-(n : ℝ)) (n : ℝ)
  have hBm (n : ℕ) : MeasurableSet (B n) := (hE.inter hSm).inter measurableSet_Icc
  have hBb (n : ℕ) : IsBounded (B n) :=
    (Metric.isBounded_Icc (-(n : ℝ)) (n : ℝ)).subset Set.inter_subset_right
  have hBsub (n : ℕ) : B n ⊆ Set.Iic t :=
    Set.inter_subset_left.trans (Set.inter_subset_right.trans hSsub)
  have hB_mono : Monotone B := fun _ _ hij ↦
    Set.inter_subset_inter_right _ (Set.Icc_subset_Icc (by gcongr) (by gcongr))
  have hB_union : (⋃ n : ℕ, B n) = E ∩ S := by
    ext x
    simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, hx, (abs_le.mp hn).1, (abs_le.mp hn).2⟩
  have heq : (fun ω ↦ (N ω m).toMeasure (E ∩ S)) =
      fun ω ↦ ⨆ n : ℕ, (((N ω m).pts ∩ B n).ncard : ℝ≥0∞) := by
    ext ω
    rw [← hB_union, hB_mono.measure_iUnion]
    refine iSup_congr fun n ↦ ?_
    rw [(N ω m).toMeasure_apply (hBm n), ← ((N ω m).finite_inter (hBb n)).cast_ncard_eq,
      ENat.toENNReal_coe]
  rw [heq]
  exact Measurable.iSup fun n ↦
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp
      (hadap t m (hBb n) (hBm n) (hBsub n))

/-- For an `ℱ`-adapted point process `N`, `ω ↦ ∫⁻ x in S, g x ∂(N ω m).toMeasure` is
`ℱ t`-measurable whenever `S ⊆ Set.Iic t` and `g` are measurable. -/
theorem IsAdaptedPointProcess.measurable_setLIntegral {Ω M : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {N : Ω → M → PointConfig ℝ}
    (hadap : IsAdaptedPointProcess ℱ N) (t : ℝ) (m : M) {S : Set ℝ}
    (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Iic t) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable[ℱ t, inferInstance] (fun ω ↦ ∫⁻ x in S, g x ∂(N ω m).toMeasure) := by
  let _ : MeasurableSpace Ω := ℱ t
  exact (Measure.measurable_lintegral hg).comp (hadap.measurable_measure_restrict t m hSm hSsub)

/-- Change of variables from `Set.Ici x` Lebesgue integral to `TauCeti.nnvolume`. -/
theorem lintegral_Ici_sub_eq_nnvolume {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (x : ℝ) :
    ∫⁻ s in Set.Ici x, g (Real.toNNReal (s - x)) ∂volume =
      ∫⁻ δ : ℝ≥0, g δ ∂TauCeti.nnvolume := by
  have hm_add : Measurable fun y : ℝ ↦ x + y := measurable_const.add measurable_id
  have hshift : ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))).map (fun y : ℝ ↦ x + y) =
      (volume : Measure ℝ).restrict (Set.Ici x) := by
    have hpre : (fun y : ℝ ↦ x + y) ⁻¹' Set.Ici x = Set.Ici (0 : ℝ) := by ext y; simp
    rw [← hpre, ← Measure.restrict_map hm_add measurableSet_Ici,
      (measurePreserving_add_left volume x).map_eq]
  have hmap : TauCeti.nnvolume.map (fun δ : ℝ≥0 ↦ x + (δ : ℝ)) =
      (volume : Measure ℝ).restrict (Set.Ici x) := by
    change Measure.map ((fun y : ℝ ↦ x + y) ∘ ((↑) : ℝ≥0 → ℝ)) TauCeti.nnvolume = _
    rw [← Measure.map_map hm_add NNReal.continuous_coe.measurable, TauCeti.map_coe_nnvolume, hshift]
  have hm_add_nn : Measurable fun δ : ℝ≥0 ↦ x + (δ : ℝ) :=
    hm_add.comp NNReal.continuous_coe.measurable
  have hm_rhs : Measurable fun s : ℝ ↦ g (Real.toNNReal (s - x)) :=
    hg.comp (continuous_real_toNNReal.measurable.comp (measurable_id.sub measurable_const))
  rw [← hmap, lintegral_map hm_rhs hm_add_nn]
  exact lintegral_congr fun δ ↦ by simp [Real.toNNReal_coe]

/-- Change of variables `u = s - x` between `Set.Iic t` and `Set.Ici (s - t)`. -/
theorem lintegral_Iic_sub_eq_Ici_sub {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) (t s : ℝ) :
    ∫⁻ x in Set.Iic t, g (Real.toNNReal (s - x)) ∂volume =
      ∫⁻ u in Set.Ici (s - t), g (Real.toNNReal u) ∂volume := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) s
  have hm_sub : Measurable fun x : ℝ ↦ s - x := measurable_const.sub measurable_id
  have hpre : (fun x : ℝ ↦ s - x) ⁻¹' Set.Ici (s - t) = Set.Iic t := by
    ext x; simp
  have hm_map : ((volume : Measure ℝ).restrict (Set.Iic t)).map (fun x : ℝ ↦ s - x) =
      volume.restrict (Set.Ici (s - t)) := by
    rw [← hpre, ← Measure.restrict_map hm_sub measurableSet_Ici, hmp.map_eq]
  rw [← hm_map]
  exact (lintegral_map (hg.comp continuous_real_toNNReal.measurable) hm_sub).symm

private lemma setLIntegral_toMeasure_eq_tsum {η : PointConfig ℝ} {S : Set ℝ}
    (hSm : MeasurableSet S) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in S, f x ∂η.toMeasure = ∑' x : η.pts, S.indicator f x.1 := by
  rw [← lintegral_indicator hSm, PointConfig.toMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun x ↦ ?_
  rw [lintegral_dirac' x.1 (hf.indicator hSm)]

private lemma setLIntegral_toMeasure_eq_sum_of_sub {η : PointConfig ℝ} {S : Set ℝ}
    (hSm : MeasurableSet S) {B : Set ℝ} (hb : IsBounded B) (hSB : S ⊆ B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in S, f x ∂η.toMeasure =
      ∑ x ∈ (η.finite_inter hb).toFinset, S.indicator f x := by
  classical
  rw [setLIntegral_toMeasure_eq_tsum hSm hf]
  let F := (η.finite_inter hb).toFinset
  let T : Set η.pts := {x : η.pts | x.1 ∈ F}
  have heq : (∑' x : η.pts, S.indicator f x.1) =
      ∑' x : η.pts, T.indicator (fun y : η.pts ↦ S.indicator f y.1) x := by
    refine tsum_congr fun x ↦ ?_
    by_cases hxF : x ∈ T
    · exact (Set.indicator_of_mem hxF (fun y : η.pts ↦ S.indicator f y.1)).symm
    · rw [Set.indicator_of_notMem hxF, Set.indicator_of_notMem]
      intro hxS
      exact hxF ((η.finite_inter hb).mem_toFinset.mpr ⟨x.2, hSB hxS⟩)
  rw [heq]
  let e : T ≃ F :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, ((η.finite_inter hb).mem_toFinset.mp y.2).1⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htsum : (∑' x : T, S.indicator f x.1.1) =
      ∑' y : F, S.indicator f y.1 := e.tsum_eq (fun y : F ↦ S.indicator f y.1)
  rw [← tsum_subtype T (fun x : η.pts ↦ S.indicator f x.1),
    htsum, tsum_fintype, Finset.sum_coe_sort F]

private lemma setLIntegral_toMeasure_Ioo_sub {η : PointConfig ℝ} {t₀ t b : ℝ}
    (htb : t ≤ b) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in Set.Ioo t₀ t, f x ∂η.toMeasure =
      ∑ x ∈ (η.finite_inter (Metric.isBounded_Ioc t₀ b)).toFinset,
        (Set.Iio t).indicator f x := by
  have hsub : Set.Ioo t₀ t ⊆ Set.Ioc t₀ b := fun _ hx ↦ ⟨hx.1, hx.2.le.trans htb⟩
  rw [setLIntegral_toMeasure_eq_sum_of_sub measurableSet_Ioo (Metric.isBounded_Ioc t₀ b) hsub hf]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx_lo : t₀ < x := ((η.finite_inter (Metric.isBounded_Ioc t₀ b)).mem_toFinset.mp hx).2.1
  by_cases hxt : x < t
  · rw [Set.indicator_of_mem (⟨hx_lo, hxt⟩ : x ∈ Set.Ioo t₀ t),
      Set.indicator_of_mem (hxt : x ∈ Set.Iio t)]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ioo t₀ t from fun h ↦ hxt h.2),
      Set.indicator_of_notMem hxt]

/-- Restriction-set congruence for `PointConfig.toMeasure` integrals when
`η.pts ∩ S₁ = η.pts ∩ S₂`. -/
theorem setLIntegral_toMeasure_congr_set {η : PointConfig ℝ} {S₁ S₂ : Set ℝ}
    (hSm₁ : MeasurableSet S₁) (hSm₂ : MeasurableSet S₂) (hpts : η.pts ∩ S₁ = η.pts ∩ S₂)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in S₁, f x ∂η.toMeasure = ∫⁻ x in S₂, f x ∂η.toMeasure := by
  rw [setLIntegral_toMeasure_eq_tsum hSm₁ hf, setLIntegral_toMeasure_eq_tsum hSm₂ hf]
  refine tsum_congr fun x ↦ ?_
  have hin : x.1 ∈ S₁ ↔ x.1 ∈ S₂ := by
    have h1 : x.1 ∈ η.pts ∩ S₁ ↔ x.1 ∈ η.pts ∩ S₂ := by rw [hpts]
    simpa [x.2] using h1
  by_cases hx : x.1 ∈ S₁
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hin.mp hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hin.mpr hx)]

/-- Splitting `∫⁻ x in Set.Iic t₁, f x ∂η.toMeasure` at a configuration point `t₁ ∈ η.pts`. -/
theorem setLIntegral_toMeasure_Iic_eq_Iio_add_dirac {η : PointConfig ℝ} {t₁ : ℝ}
    (ht₁ : t₁ ∈ η.pts) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in Set.Iic t₁, f x ∂η.toMeasure = (∫⁻ x in Set.Iio t₁, f x ∂η.toMeasure) + f t₁ := by
  have hpart : Set.Iic t₁ = Set.Iio t₁ ∪ {t₁} := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    exact le_iff_lt_or_eq
  have hdisj : Disjoint (Set.Iio t₁) {t₁} := Set.disjoint_singleton_right.mpr (lt_irrefl t₁)
  rw [hpart, lintegral_union (measurableSet_singleton t₁) hdisj]
  congr 1
  rw [Measure.restrict_singleton, PointConfig.toMeasure_singleton_apply, Set.indicator_of_mem ht₁,
    Pi.one_apply, one_smul, lintegral_dirac' _ hf]

/-- Evaluation of a Bochner integral over `(u, t₁]` against `η.toMeasure` when
`η.pts ∩ (u, t₁] = {t₁}`. -/
theorem setIntegral_toMeasure_Ioc_singleton {η : PointConfig ℝ} {u t₁ : ℝ}
    (hpts : η.pts ∩ Set.Ioc u t₁ = {t₁}) (f : ℝ → ℝ) :
    ∫ x in Set.Ioc u t₁, f x ∂η.toMeasure = f t₁ := by
  have hres : η.toMeasure.restrict (Set.Ioc u t₁) = Measure.dirac t₁ := by
    ext E hE
    rw [Measure.restrict_apply hE, η.toMeasure_apply (hE.inter measurableSet_Ioc),
      Measure.dirac_apply' _ hE]
    have hinter : η.pts ∩ (E ∩ Set.Ioc u t₁) = ({t₁} : Set ℝ) ∩ E := by
      calc η.pts ∩ (E ∩ Set.Ioc u t₁)
          = (η.pts ∩ Set.Ioc u t₁) ∩ E := by ext y; simp only [Set.mem_inter_iff]; tauto
        _ = ({t₁} : Set ℝ) ∩ E := by rw [hpts]
    rw [hinter]
    by_cases htE : t₁ ∈ E <;> simp [htE]
  rw [hres, integral_dirac]

/-- Vanishing of a Bochner integral over `(u, t₁]` against `η.toMeasure` when
`η.pts ∩ (u, t₁] = ∅`. -/
theorem setIntegral_toMeasure_Ioc_empty {η : PointConfig ℝ} {u t₁ : ℝ}
    (hpts : η.pts ∩ Set.Ioc u t₁ = ∅) (f : ℝ → ℝ) :
    ∫ x in Set.Ioc u t₁, f x ∂η.toMeasure = 0 := by
  have hzero : η.toMeasure (Set.Ioc u t₁) = 0 := by
    rw [η.toMeasure_apply measurableSet_Ioc, hpts, Set.encard_empty, ENat.toENNReal_zero]
  rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]

private lemma tendsto_indicator_Iio_nhdsWithin_Iio {α : Type*} [TopologicalSpace α] [Zero α]
    (x t : ℝ) (c : α) :
    Tendsto (fun s : ℝ ↦ (Set.Iio s).indicator (fun _ ↦ c) x) (nhdsWithin t (Set.Iio t))
      (nhds ((Set.Iio t).indicator (fun _ ↦ c) x)) := by
  by_cases hxt : x < t
  · rw [Set.indicator_of_mem (hxt : x ∈ Set.Iio t)]
    refine tendsto_const_nhds.congr' ?_
    have hmem : Set.Ioi x ∈ nhdsWithin t (Set.Iio t) :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hxt)
    filter_upwards [hmem] with s hs
    exact (Set.indicator_of_mem (hs : x ∈ Set.Iio s) (fun _ ↦ c)).symm
  · rw [Set.indicator_of_notMem hxt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    have hns : x ∉ Set.Iio s := fun h ↦ hxt (lt_trans h hs)
    exact (Set.indicator_of_notMem hns (fun _ ↦ c)).symm

end PredictableHelpers

/-! ### 2. Backward Volterra process definitions, predictability, and hazard decay -/

section VolterraProcess

/-- Extended backward hazard weight kernel integrating `h m m' (s - x) * (1 - L(m, s))` over
`s ∈ (t, b]` summed over offspring marks `m : M`. -/
def volterraPastWeightENN {M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (φ : M → ℝ → ℝ) (b : ℝ) (m' : M) (t x : ℝ) : ℝ≥0∞ :=
  ∑ m : M, ∫⁻ s in Set.Ioc t b,
    (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) * ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume

theorem volterraPastWeightENN_def {M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (φ : M → ℝ → ℝ) (b : ℝ) (m' : M) (t x : ℝ) :
    volterraPastWeightENN h φ b m' t x = ∑ m : M, ∫⁻ s in Set.Ioc t b,
      (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
        ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume := rfl

/-- Antitonicity of `volterraPastWeightENN` in the lower cutoff `t`. -/
theorem volterraPastWeightENN_antitone_left {M : Type*} [Fintype M]
    (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (b : ℝ) (m' : M) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (x : ℝ) :
    volterraPastWeightENN h φ b m' t₂ x ≤ volterraPastWeightENN h φ b m' t₁ x := by
  refine Finset.sum_le_sum fun m _ ↦ lintegral_mono' (Measure.restrict_mono ?_ le_rfl)
    fun _ ↦ le_rfl
  exact fun s hs ↦ ⟨ht.trans_lt hs.1, hs.2⟩

@[simp]
theorem volterraPastWeightENN_self_b {M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (φ : M → ℝ → ℝ) (b : ℝ) (m' : M) (x : ℝ) :
    volterraPastWeightENN h φ b m' b x = 0 := by
  simp [volterraPastWeightENN_def]

/-- Measurability of `x ↦ volterraPastWeightENN h φ b m' t x`. -/
theorem measurable_volterraPastWeightENN {M : Type*} [Fintype M] {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : ∀ m₁ m₂, Measurable (h m₁ m₂)) {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    (b : ℝ) (m' : M) (t : ℝ) :
    Measurable fun x : ℝ ↦ volterraPastWeightENN h φ b m' t x := by
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  have hj : Measurable fun p : ℝ × ℝ ↦
      (h m m' (Real.toNNReal (p.2 - p.1)) : ℝ≥0∞) *
        ENNReal.ofReal (clusterLaplaceDefect h φ m p.2) :=
    (ENNReal.continuous_coe.measurable.comp ((hh m m').comp
      (continuous_real_toNNReal.measurable.comp (measurable_snd.sub measurable_fst)))).mul
      ((ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m)).comp
        measurable_snd)
  exact hj.lintegral_prod_right'

/-- Whenever `x ≤ t`, `volterraPastWeightENN h φ b m' t x ≤ ∑ m, hawkesL1NormENN h m' m`. -/
theorem volterraPastWeightENN_le_sum_hawkesL1NormENN {M : Type*} [Fintype M]
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (φ : M → ℝ → ℝ) (b : ℝ) (m' : M) {t x : ℝ} (hxt : x ≤ t) :
    volterraPastWeightENN h φ b m' t x ≤ ∑ m : M, hawkesL1NormENN h m' m := by
  refine Finset.sum_le_sum fun m _ ↦ ?_
  calc
    ∫⁻ s in Set.Ioc t b,
        (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
          ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume
      ≤ ∫⁻ s in Set.Ici x, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) ∂volume := by
        refine lintegral_mono'
          (Measure.restrict_mono (fun (_ : ℝ) (hs : _ ∈ Set.Ioc t b) ↦ hxt.trans hs.1.le) le_rfl)
          fun s ↦ mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
            (clusterLaplaceDefect_le_one h φ m s))
    _ = hawkesL1NormENN h m' m := by
        rw [hawkesL1NormENN_def]
        exact lintegral_Ici_sub_eq_nnvolume
          (ENNReal.continuous_coe.measurable.comp (hh m m')) x

private lemma integrableOn_volterraKernel_Ioc {M : Type*} [Fintype M] {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : ∀ m₁ m₂, Measurable (h m₁ m₂)) (hA1 : SatisfiesAssumptionOne h)
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    (m' m : M) (t₀ b x : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (h m m' (Real.toNNReal (s - x)) : ℝ) *
      clusterLaplaceDefect h φ m s) (Set.Ioc t₀ b) volume := by
  have hm : Measurable fun s : ℝ ↦
      (h m m' (Real.toNNReal (s - x)) : ℝ) * clusterLaplaceDefect h φ m s :=
    (NNReal.continuous_coe.measurable.comp ((hh m m').comp
      (continuous_real_toNNReal.measurable.comp (measurable_id.sub measurable_const)))).mul
      (measurable_clusterLaplaceDefect h hφ_m m)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hnorm (s : ℝ) : ‖(h m m' (Real.toNNReal (s - x)) : ℝ) *
        clusterLaplaceDefect h φ m s‖ₑ =
      (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
        ENNReal.ofReal (clusterLaplaceDefect h φ m s) := by
    have hnn : 0 ≤ (h m m' (Real.toNNReal (s - x)) : ℝ) * clusterLaplaceDefect h φ m s :=
      mul_nonneg (NNReal.coe_nonneg _) (clusterLaplaceDefect_nonneg h φ m s)
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  simp_rw [hnorm]
  have hsub : Set.Ioc t₀ b ⊆ (Set.Ioc t₀ b ∩ Set.Iic x) ∪ Set.Ici x := fun s hs ↦ by
    by_cases hsx : s ≤ x
    · exact Or.inl ⟨hs, hsx⟩
    · exact Or.inr (not_le.mp hsx).le
  have h1 : ∫⁻ s in Set.Ioc t₀ b ∩ Set.Iic x, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
        ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume < ⊤ := by
    calc
      ∫⁻ s in Set.Ioc t₀ b ∩ Set.Iic x, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
          ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume
        ≤ ∫⁻ _ in Set.Ioc t₀ b ∩ Set.Iic x, (h m m' 0 : ℝ≥0∞) ∂volume := by
          refine setLIntegral_mono' (measurableSet_Ioc.inter measurableSet_Iic) fun s hs ↦ ?_
          rw [Real.toNNReal_of_nonpos (sub_nonpos.mpr hs.2)]
          exact mul_le_of_le_one_right'
            (ENNReal.ofReal_le_one.mpr (clusterLaplaceDefect_le_one h φ m s))
      _ = (h m m' 0 : ℝ≥0∞) * volume (Set.Ioc t₀ b ∩ Set.Iic x) := setLIntegral_const _ _
      _ ≤ (h m m' 0 : ℝ≥0∞) * volume (Set.Ioc t₀ b) :=
          mul_le_mul_right (measure_mono Set.inter_subset_left) _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp [Real.volume_Ioc])
  have h2 : ∫⁻ s in Set.Ici x, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
        ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume < ⊤ := by
    calc
      ∫⁻ s in Set.Ici x, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
          ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume
        ≤ ∫⁻ s in Set.Ici x, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) ∂volume :=
          setLIntegral_mono' measurableSet_Ici fun s _ ↦
            mul_le_of_le_one_right'
              (ENNReal.ofReal_le_one.mpr (clusterLaplaceDefect_le_one h φ m s))
      _ = hawkesL1NormENN h m' m := by
          rw [hawkesL1NormENN_def]
          exact lintegral_Ici_sub_eq_nnvolume
            (ENNReal.continuous_coe.measurable.comp (hh m m')) x
      _ < ⊤ := hA1.hawkesL1NormENN_lt_top m' m
  exact (lintegral_mono_set hsub).trans_lt ((lintegral_union_le _ _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨h1, h2⟩))

/-- Real interval-integral formula for `volterraPastWeightENN` when `t ≤ b`. -/
theorem volterraPastWeightENN_eq_ofReal_sum {M : Type*} [Fintype M]
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (hA1 : SatisfiesAssumptionOne h) {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    (m' : M) {t b x : ℝ} (htb : t ≤ b) :
    volterraPastWeightENN h φ b m' t x =
      ENNReal.ofReal (∑ m : M, ∫ s in t..b,
        (h m m' (Real.toNNReal (s - x)) : ℝ) * clusterLaplaceDefect h φ m s) := by
  have hint (m : M) : IntegrableOn (fun s : ℝ ↦ (h m m' (Real.toNNReal (s - x)) : ℝ) *
      clusterLaplaceDefect h φ m s) (Set.Ioc t b) volume :=
    integrableOn_volterraKernel_Ioc hh hA1 hφ_m m' m t b x
  have hnn (m : M) (s : ℝ) : 0 ≤ (h m m' (Real.toNNReal (s - x)) : ℝ) *
      clusterLaplaceDefect h φ m s :=
    mul_nonneg (NNReal.coe_nonneg _) (clusterLaplaceDefect_nonneg h φ m s)
  have hterm (m : M) : ∫⁻ s in Set.Ioc t b, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
        ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume =
      ENNReal.ofReal (∫ s in t..b, (h m m' (Real.toNNReal (s - x)) : ℝ) *
        clusterLaplaceDefect h φ m s) := by
    rw [intervalIntegral.integral_of_le htb, ofReal_integral_eq_lintegral_ofReal (hint m)
      (Eventually.of_forall fun s ↦ hnn m s)]
    refine lintegral_congr fun s ↦ ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [volterraPastWeightENN_def,
    ENNReal.ofReal_sum_of_nonneg fun m _ ↦
      intervalIntegral.integral_nonneg htb fun s _ ↦ hnn m s]
  exact Finset.sum_congr rfl fun m _ ↦ hterm m

/-- Continuity of `t ↦ volterraPastWeightENN h φ b m' t x` on `[t₀, b]`. -/
theorem continuousOn_volterraPastWeightENN {M : Type*} [Fintype M]
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (hA1 : SatisfiesAssumptionOne h) {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    (m' : M) {t₀ b : ℝ} (ht₀b : t₀ ≤ b) (x : ℝ) :
    ContinuousOn (fun t : ℝ ↦ volterraPastWeightENN h φ b m' t x) (Set.Icc t₀ b) := by
  have heq : Set.EqOn (fun t : ℝ ↦ volterraPastWeightENN h φ b m' t x)
      (fun t : ℝ ↦ ENNReal.ofReal (∑ m : M, ∫ s in t..b,
        (h m m' (Real.toNNReal (s - x)) : ℝ) * clusterLaplaceDefect h φ m s)) (Set.Icc t₀ b) :=
    fun t ht ↦ volterraPastWeightENN_eq_ofReal_sum hh hA1 hφ_m m' ht.2
  refine ContinuousOn.congr ?_ heq
  refine ENNReal.continuous_ofReal.continuousOn.comp
    (continuousOn_finsetSum Finset.univ fun m _ ↦ ?_) (Set.mapsTo_univ _ _)
  have hint_uIcc : IntegrableOn (fun s : ℝ ↦ (h m m' (Real.toNNReal (s - x)) : ℝ) *
      clusterLaplaceDefect h φ m s) (Set.uIcc t₀ b) volume := by
    rw [Set.uIcc_of_le ht₀b, integrableOn_Icc_iff_integrableOn_Ioc]
    exact integrableOn_volterraKernel_Ioc hh hA1 hφ_m m' m t₀ b x
  simpa only [Set.uIcc_of_le ht₀b] using
    intervalIntegral.continuousOn_primitive_interval_left hint_uIcc

/-- Past integrated test-function term `∑ m, ∫⁻ x ≤ t, φ m x dN^m` in the backward Volterra
exponent. -/
def volterraPastPhiENN {Ω M : Type*} [Fintype M] (N : Ω → M → PointConfig ℝ)
    (φ : M → ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑ m : M, ∫⁻ x in Set.Iic t, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure

theorem volterraPastPhiENN_def {Ω M : Type*} [Fintype M] (N : Ω → M → PointConfig ℝ)
    (φ : M → ℝ → ℝ) (t : ℝ) (ω : Ω) :
    volterraPastPhiENN N φ t ω =
      ∑ m : M, ∫⁻ x in Set.Iic t, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure := rfl

/-- Left-limit past integrated test-function term `∑ m, ∫⁻ x < t, φ m x dN^m`. -/
def volterraLeftPhiENN {Ω M : Type*} [Fintype M] (N : Ω → M → PointConfig ℝ)
    (φ : M → ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑ m : M, ∫⁻ x in Set.Iio t, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure

theorem volterraLeftPhiENN_def {Ω M : Type*} [Fintype M] (N : Ω → M → PointConfig ℝ)
    (φ : M → ℝ → ℝ) (t : ℝ) (ω : Ω) :
    volterraLeftPhiENN N φ t ω =
      ∑ m : M, ∫⁻ x in Set.Iio t, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure := rfl

/-- Past integrated future-hazard term `∑ m', ∫⁻ x ≤ t, volterraPastWeightENN ... t x dN^{m'}`. -/
def volterraPastHazardENN {Ω M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑ m' : M, ∫⁻ x in Set.Iic t, volterraPastWeightENN h φ b m' t x ∂(N ω m').toMeasure

theorem volterraPastHazardENN_def {Ω M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    volterraPastHazardENN h N φ b t ω =
      ∑ m' : M, ∫⁻ x in Set.Iic t, volterraPastWeightENN h φ b m' t x ∂(N ω m').toMeasure := rfl

/-- Left-limit past integrated future-hazard term
`∑ m', ∫⁻ x < t, volterraPastWeightENN ... t x dN^{m'}`. -/
def volterraLeftHazardENN {Ω M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑ m' : M, ∫⁻ x in Set.Iio t, volterraPastWeightENN h φ b m' t x ∂(N ω m').toMeasure

theorem volterraLeftHazardENN_def {Ω M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    volterraLeftHazardENN h N φ b t ω =
      ∑ m' : M, ∫⁻ x in Set.Iio t, volterraPastWeightENN h φ b m' t x ∂(N ω m').toMeasure := rfl

/-- Future immigrant-defect term `∑ m, μ m * ∫_{s ∈ (t, b]} (1 - L(m, s)) ds`. -/
def volterraImmDefectENN {M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (b t : ℝ) : ℝ≥0∞ :=
  ∑ m : M, (μ m : ℝ≥0∞) * ∫⁻ s in Set.Ioc t b, ENNReal.ofReal (clusterLaplaceDefect h φ m s)
    ∂volume

theorem volterraImmDefectENN_def {M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (b t : ℝ) :
    volterraImmDefectENN μ h φ b t =
      ∑ m : M, (μ m : ℝ≥0∞) * ∫⁻ s in Set.Ioc t b, ENNReal.ofReal (clusterLaplaceDefect h φ m s)
        ∂volume := rfl

@[simp]
theorem volterraImmDefectENN_self_b {M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (φ : M → ℝ → ℝ) (b : ℝ) :
    volterraImmDefectENN μ h φ b b = 0 := by
  simp [volterraImmDefectENN_def]

/-- Right-continuous total backward Volterra exponent at time `t`. -/
def volterraRightExpENN {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    ℝ≥0∞ :=
  volterraPastPhiENN N φ t ω + volterraPastHazardENN h N φ b t ω + volterraImmDefectENN μ h φ b t

theorem volterraRightExpENN_def {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    volterraRightExpENN μ h N φ b t ω =
      volterraPastPhiENN N φ t ω + volterraPastHazardENN h N φ b t ω +
        volterraImmDefectENN μ h φ b t := rfl

/-- Left-continuous total backward Volterra exponent at time `t`. -/
def volterraLeftExpENN {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    ℝ≥0∞ :=
  volterraLeftPhiENN N φ t ω + volterraLeftHazardENN h N φ b t ω + volterraImmDefectENN μ h φ b t

theorem volterraLeftExpENN_def {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    volterraLeftExpENN μ h N φ b t ω =
      volterraLeftPhiENN N φ t ω + volterraLeftHazardENN h N φ b t ω +
        volterraImmDefectENN μ h φ b t := rfl

/-- Right-continuous backward Volterra exponential martingale
`M_t = exp(-volterraRightExpENN ...)`. -/
def volterraRightM {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    ℝ :=
  ((ENNReal.expNeg (volterraRightExpENN μ h N φ b t ω) : ℝ≥0) : ℝ)

theorem volterraRightM_def {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    volterraRightM μ h N φ b t ω =
      ((ENNReal.expNeg (volterraRightExpENN μ h N φ b t ω) : ℝ≥0) : ℝ) := rfl

/-- Left-limit process `M_{t⁻} = exp(-volterraLeftExpENN ...)`. -/
def volterraLeftM {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    ℝ :=
  ((ENNReal.expNeg (volterraLeftExpENN μ h N φ b t ω) : ℝ≥0) : ℝ)

theorem volterraLeftM_def {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    volterraLeftM μ h N φ b t ω =
      ((ENNReal.expNeg (volterraLeftExpENN μ h N φ b t ω) : ℝ≥0) : ℝ) := rfl

/-- `ℱ t₀`-measurable event where initial past hazard at `t₀` is finite for every mark `m'`. -/
def volterraGoodBaseEvent {Ω M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (t₀ b : ℝ) : Set Ω :=
  {ω : Ω | ∀ m' : M,
    ∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t₀ x ∂(N ω m').toMeasure < ⊤}

theorem volterraGoodBaseEvent_def {Ω M : Type*} [Fintype M] (h : M → M → ℝ≥0 → ℝ≥0)
    (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (t₀ b : ℝ) :
    volterraGoodBaseEvent h N φ t₀ b =
      {ω : Ω | ∀ m' : M,
        ∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t₀ x ∂(N ω m').toMeasure < ⊤} := rfl

/-- Predictable restriction of `volterraLeftM` to `(t₀, b] × volterraGoodBaseEvent`. -/
def volterraPredM {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (t₀ b t : ℝ)
    (ω : Ω) : ℝ := by
  classical
  exact if t ∈ Set.Ioc t₀ b ∧ ω ∈ volterraGoodBaseEvent h N φ t₀ b then
    volterraLeftM μ h N φ b t ω
  else 0

theorem volterraPredM_of_mem {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) {t₀ b t : ℝ}
    {ω : Ω} (ht : t ∈ Set.Ioc t₀ b) (hω : ω ∈ volterraGoodBaseEvent h N φ t₀ b) :
    volterraPredM μ h N φ t₀ b t ω = volterraLeftM μ h N φ b t ω := by
  classical
  unfold volterraPredM
  rw [ite_eq_left_iff]
  intro hnot
  exact absurd ⟨ht, hω⟩ hnot

theorem volterraPredM_of_not_mem {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) {t₀ b t : ℝ}
    {ω : Ω} (hnot : ¬(t ∈ Set.Ioc t₀ b ∧ ω ∈ volterraGoodBaseEvent h N φ t₀ b)) :
    volterraPredM μ h N φ t₀ b t ω = 0 := by
  classical
  unfold volterraPredM
  rw [ite_eq_right_iff]
  intro hmem
  exact absurd hmem hnot

/-- Nonnegativity `0 ≤ volterraRightM μ h N φ b t ω`. -/
theorem volterraRightM_nonneg {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    0 ≤ volterraRightM μ h N φ b t ω :=
  NNReal.coe_nonneg _

/-- Upper bound `volterraRightM μ h N φ b t ω ≤ 1`. -/
theorem volterraRightM_le_one {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    volterraRightM μ h N φ b t ω ≤ 1 :=
  NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)

/-- Nonnegativity `0 ≤ volterraLeftM μ h N φ b t ω`. -/
theorem volterraLeftM_nonneg {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    0 ≤ volterraLeftM μ h N φ b t ω :=
  NNReal.coe_nonneg _

/-- Upper bound `volterraLeftM μ h N φ b t ω ≤ 1`. -/
theorem volterraLeftM_le_one {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (b t : ℝ) (ω : Ω) :
    volterraLeftM μ h N φ b t ω ≤ 1 :=
  NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)

/-- Nonnegativity `0 ≤ volterraPredM μ h N φ t₀ b t ω`. -/
theorem volterraPredM_nonneg {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (t₀ b t : ℝ)
    (ω : Ω) : 0 ≤ volterraPredM μ h N φ t₀ b t ω := by
  by_cases hcond : t ∈ Set.Ioc t₀ b ∧ ω ∈ volterraGoodBaseEvent h N φ t₀ b
  · rw [volterraPredM_of_mem _ _ _ _ hcond.1 hcond.2]
    exact volterraLeftM_nonneg μ h N φ b t ω
  · rw [volterraPredM_of_not_mem _ _ _ _ hcond]

/-- Upper bound `volterraPredM μ h N φ t₀ b t ω ≤ 1`. -/
theorem volterraPredM_le_one {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) (N : Ω → M → PointConfig ℝ) (φ : M → ℝ → ℝ) (t₀ b t : ℝ)
    (ω : Ω) : volterraPredM μ h N φ t₀ b t ω ≤ 1 := by
  by_cases hcond : t ∈ Set.Ioc t₀ b ∧ ω ∈ volterraGoodBaseEvent h N φ t₀ b
  · rw [volterraPredM_of_mem _ _ _ _ hcond.1 hcond.2]
    exact volterraLeftM_le_one μ h N φ b t ω
  · rw [volterraPredM_of_not_mem _ _ _ _ hcond]
    exact zero_le_one

/-- Measurability of `ω ↦ volterraRightM μ h N φ b t ω`. -/
theorem measurable_volterraRightM {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    {N : Ω → M → PointConfig ℝ} (hN : ∀ m, Measurable (fun ω ↦ N ω m))
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m)) (b t : ℝ) :
    Measurable (volterraRightM μ h N φ b t) := by
  refine NNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp ?_)
  refine (Measurable.add ?_ ?_).add measurable_const
  · refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
    exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp (hφ_m m))).comp
      (Measure.measurable_restrict measurableSet_Iic)).comp
        (PointConfig.measurable_toMeasure.comp (hN m))
  · refine Finset.measurable_sum Finset.univ fun m' _ ↦ ?_
    exact ((Measure.measurable_lintegral (measurable_volterraPastWeightENN hh hφ_m b m' t)).comp
      (Measure.measurable_restrict measurableSet_Iic)).comp
        (PointConfig.measurable_toMeasure.comp (hN m'))

/-- Time-measurability of `t ↦ volterraLeftM μ h N φ b t ω` for fixed sample `ω`. -/
theorem measurable_volterraLeftM_time {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (N : Ω → M → PointConfig ℝ) {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    (b : ℝ) (ω : Ω) :
    Measurable fun t : ℝ ↦ volterraLeftM μ h N φ b t ω := by
  refine NNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp ?_)
  have hm_phi : Measurable fun t : ℝ ↦ volterraLeftPhiENN N φ t ω := by
    refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
    have hj : Measurable fun p : ℝ × ℝ ↦ if p.2 < p.1 then ENNReal.ofReal (φ m p.2) else 0 :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        ((ENNReal.measurable_ofReal.comp (hφ_m m)).comp measurable_snd) measurable_const
    have heq : (fun t : ℝ ↦ ∫⁻ x in Set.Iio t, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure) =
        fun t : ℝ ↦ ∫⁻ x, (if x < t then ENNReal.ofReal (φ m x) else 0)
          ∂(N ω m).toMeasure := by
      ext t; rw [← lintegral_indicator measurableSet_Iio]
      exact lintegral_congr fun x ↦ by by_cases hx : x < t <;> simp [hx]
    rw [heq]
    exact hj.lintegral_prod_right'
  have hm_haz : Measurable fun t : ℝ ↦ volterraLeftHazardENN h N φ b t ω := by
    refine Finset.measurable_sum Finset.univ fun m' _ ↦ ?_
    have hj : Measurable fun p : ℝ × ℝ ↦
        if p.2 < p.1 then ∑ m : M, ∫⁻ s in Set.Ioc p.1 b,
          (h m m' (Real.toNNReal (s - p.2)) : ℝ≥0∞) *
            ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume
        else 0 := by
      refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        (Finset.measurable_sum Finset.univ fun m _ ↦ ?_) measurable_const
      have hj2 : Measurable fun q : (ℝ × ℝ) × ℝ ↦
          if q.1.1 < q.2 ∧ q.2 ≤ b then
            (h m m' (Real.toNNReal (q.2 - q.1.2)) : ℝ≥0∞) *
              ENNReal.ofReal (clusterLaplaceDefect h φ m q.2) else 0 :=
        Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_fst)
            measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
          ((ENNReal.continuous_coe.measurable.comp ((hh m m').comp
            (continuous_real_toNNReal.measurable.comp
              (measurable_snd.sub (measurable_snd.comp measurable_fst))))).mul
            ((ENNReal.measurable_ofReal.comp
              (measurable_clusterLaplaceDefect h hφ_m m)).comp measurable_snd))
          measurable_const
      have heq : (fun p : ℝ × ℝ ↦ ∫⁻ s in Set.Ioc p.1 b,
            (h m m' (Real.toNNReal (s - p.2)) : ℝ≥0∞) *
              ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume) =
          fun p : ℝ × ℝ ↦ ∫⁻ s, (if p.1 < s ∧ s ≤ b then
            (h m m' (Real.toNNReal (s - p.2)) : ℝ≥0∞) *
              ENNReal.ofReal (clusterLaplaceDefect h φ m s) else 0) ∂volume := by
        ext p; rw [← lintegral_indicator measurableSet_Ioc]
        exact lintegral_congr fun s ↦ by
          by_cases hs : p.1 < s ∧ s ≤ b
          · simp [Set.mem_Ioc, hs]
          · simp [Set.mem_Ioc, hs]
      rw [heq]
      exact hj2.lintegral_prod_right'
    have heq : (fun t : ℝ ↦ ∫⁻ x in Set.Iio t,
          volterraPastWeightENN h φ b m' t x ∂(N ω m').toMeasure) =
        fun t : ℝ ↦ ∫⁻ x, (if x < t then volterraPastWeightENN h φ b m' t x else 0)
          ∂(N ω m').toMeasure := by
      ext t; rw [← lintegral_indicator measurableSet_Iio]
      exact lintegral_congr fun x ↦ by by_cases hx : x < t <;> simp [hx]
    rw [heq]
    exact hj.lintegral_prod_right'
  have hm_imm : Measurable (volterraImmDefectENN μ h φ b) := by
    refine Finset.measurable_sum Finset.univ fun m _ ↦ measurable_const.mul ?_
    have hj : Measurable fun p : ℝ × ℝ ↦
        if p.1 < p.2 ∧ p.2 ≤ b then ENNReal.ofReal (clusterLaplaceDefect h φ m p.2)
        else 0 :=
      Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
        ((ENNReal.measurable_ofReal.comp
          (measurable_clusterLaplaceDefect h hφ_m m)).comp measurable_snd)
        measurable_const
    have heq : (fun t : ℝ ↦ ∫⁻ s in Set.Ioc t b,
          ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume) =
        fun t : ℝ ↦ ∫⁻ s, (if t < s ∧ s ≤ b then
          ENNReal.ofReal (clusterLaplaceDefect h φ m s) else 0) ∂volume := by
      ext t; rw [← lintegral_indicator measurableSet_Ioc]
      exact lintegral_congr fun s ↦ by
        by_cases hs : t < s ∧ s ≤ b
        · simp [Set.mem_Ioc, hs]
        · simp [Set.mem_Ioc, hs]
    rw [heq]
    exact hj.lintegral_prod_right'
  exact (hm_phi.add hm_haz).add hm_imm

/-- Time-measurability of `t ↦ hawkesIntensityENN μ h N m t ω` for fixed sample `ω`. -/
theorem measurable_hawkesIntensityENN_time {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (N : Ω → M → PointConfig ℝ) (m : M) (ω : Ω) :
    Measurable fun t : ℝ ↦ hawkesIntensityENN μ h N m t ω := by
  simp_rw [hawkesIntensityENN_def]
  refine (measurable_const : Measurable (fun _ : ℝ ↦ (μ m : ℝ≥0∞))).add
    (Finset.measurable_sum (Finset.univ : Finset M) fun m' _ ↦ ?_)
  have hj : Measurable fun p : ℝ × ℝ ↦
      if p.2 < p.1 then (h m m' (Real.toNNReal (p.1 - p.2)) : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (ENNReal.continuous_coe.measurable.comp ((hh m m').comp
        (continuous_real_toNNReal.measurable.comp (measurable_fst.sub measurable_snd))))
      measurable_const
  have heq : (fun t : ℝ ↦ ∫⁻ s in Set.Iio t,
        (h m m' (Real.toNNReal (t - s)) : ℝ≥0∞) ∂(N ω m').toMeasure) =
      fun t : ℝ ↦ ∫⁻ s, (if s < t then (h m m' (Real.toNNReal (t - s)) : ℝ≥0∞) else 0)
        ∂(N ω m').toMeasure := by
    ext t; rw [← lintegral_indicator measurableSet_Iio]
    exact lintegral_congr fun s ↦ by by_cases hs : s < t <;> simp [hs]
  rw [heq]
  exact hj.lintegral_prod_right'

/-- Time-measurability of `t ↦ hawkesIntensity μ h N m t ω` for fixed sample `ω`. -/
theorem measurable_hawkesIntensity_time {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (N : Ω → M → PointConfig ℝ) (m : M) (ω : Ω) :
    Measurable fun t : ℝ ↦ hawkesIntensity μ h N m t ω :=
  ENNReal.measurable_toReal.comp (measurable_hawkesIntensityENN_time μ hh N m ω)

private lemma measurableSet_volterraGoodBaseEvent {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {ℱ : Filtration ℝ mΩ} {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : ∀ m₁ m₂, Measurable (h m₁ m₂)) {N : Ω → M → PointConfig ℝ}
    (hadap : IsAdaptedPointProcess ℱ N) {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    (t₀ b : ℝ) :
    MeasurableSet[ℱ t₀] (volterraGoodBaseEvent h N φ t₀ b) := by
  let _ : MeasurableSpace Ω := ℱ t₀
  have heq : volterraGoodBaseEvent h N φ t₀ b =
      ⋂ m' : M, {ω : Ω | ∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t₀ x
        ∂(N ω m').toMeasure < ⊤} := by
    ext ω; simp [volterraGoodBaseEvent_def]
  rw [heq]
  refine MeasurableSet.iInter fun m' ↦ ?_
  exact measurableSet_lt (hadap.measurable_setLIntegral t₀ m' measurableSet_Iic Subset.rfl
    (measurable_volterraPastWeightENN hh hφ_m b m' t₀)) measurable_const

private lemma measurable_volterraPredM_at {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {ℱ : Filtration ℝ mΩ} (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : ∀ m₁ m₂, Measurable (h m₁ m₂)) {N : Ω → M → PointConfig ℝ}
    (hadap : IsAdaptedPointProcess ℱ N) {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    (t₀ b t : ℝ) :
    Measurable[ℱ t, inferInstance] (volterraPredM μ h N φ t₀ b t) := by
  let _ : MeasurableSpace Ω := ℱ t
  by_cases ht : t ∈ Set.Ioc t₀ b
  · have hgood : MeasurableSet[ℱ t] (volterraGoodBaseEvent h N φ t₀ b) :=
      ℱ.mono ht.1.le _ (measurableSet_volterraGoodBaseEvent hh hadap hφ_m t₀ b)
    have hleft_m : Measurable[ℱ t] (volterraLeftM μ h N φ b t) := by
      refine NNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp ?_)
      refine (Measurable.add ?_ ?_).add measurable_const
      · exact Finset.measurable_sum Finset.univ fun m _ ↦
          hadap.measurable_setLIntegral t m measurableSet_Iio Set.Iio_subset_Iic_self
            (ENNReal.measurable_ofReal.comp (hφ_m m))
      · exact Finset.measurable_sum Finset.univ fun m' _ ↦
          hadap.measurable_setLIntegral t m' measurableSet_Iio Set.Iio_subset_Iic_self
            (measurable_volterraPastWeightENN hh hφ_m b m' t)
    have heq : volterraPredM μ h N φ t₀ b t =
        (volterraGoodBaseEvent h N φ t₀ b).indicator (volterraLeftM μ h N φ b t) := by
      ext ω
      by_cases hω : ω ∈ volterraGoodBaseEvent h N φ t₀ b
      · rw [volterraPredM_of_mem _ _ _ _ ht hω, Set.indicator_of_mem hω]
      · rw [volterraPredM_of_not_mem _ _ _ _ (fun hmem ↦ hω hmem.2),
          Set.indicator_of_notMem hω]
    rw [heq]
    exact hleft_m.indicator hgood
  · have heq : volterraPredM μ h N φ t₀ b t = fun _ ↦ 0 := by
      ext ω; exact volterraPredM_of_not_mem _ _ _ _ (fun hmem ↦ ht hmem.1)
    rw [heq]
    exact measurable_const

private lemma continuousOn_volterraImmDefectENN {M : Type*} [Fintype M] (μ : M → ℝ≥0)
    (h : M → M → ℝ≥0 → ℝ≥0) {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    {t₀ b : ℝ} (ht₀b : t₀ ≤ b) :
    ContinuousOn (volterraImmDefectENN μ h φ b) (Set.Icc t₀ b) := by
  have hdef : Set.EqOn (volterraImmDefectENN μ h φ b)
      (fun t : ℝ ↦ ∑ m : M, ENNReal.ofReal
        ((μ m : ℝ) * ∫ s in t..b, clusterLaplaceDefect h φ m s)) (Set.Icc t₀ b) := by
    intro t ht
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hint : IntegrableOn (clusterLaplaceDefect h φ m) (Set.Ioc t b) volume :=
      IntegrableOn.of_bound (by simp [Real.volume_Ioc])
        ((measurable_clusterLaplaceDefect h hφ_m m).aestronglyMeasurable) 1
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (clusterLaplaceDefect_nonneg h φ m s)]
          exact clusterLaplaceDefect_le_one h φ m s)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      intervalIntegral.integral_of_le ht.2, ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun s ↦ clusterLaplaceDefect_nonneg h φ m s)]
  refine ContinuousOn.congr ?_ hdef
  refine continuousOn_finsetSum Finset.univ fun m _ ↦
    ENNReal.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
  refine ContinuousOn.mul continuousOn_const ?_
  have hint_uIcc : IntegrableOn (clusterLaplaceDefect h φ m) (Set.uIcc t₀ b) volume := by
    rw [Set.uIcc_of_le ht₀b]
    exact IntegrableOn.of_bound (by simp)
      ((measurable_clusterLaplaceDefect h hφ_m m).aestronglyMeasurable) 1
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (clusterLaplaceDefect_nonneg h φ m s)]
        exact clusterLaplaceDefect_le_one h φ m s)
  simpa only [Set.uIcc_of_le ht₀b] using
    intervalIntegral.continuousOn_primitive_interval_left hint_uIcc

private lemma continuousWithinAt_volterraPredM {Ω M : Type*} [Fintype M]
    (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (hA1 : SatisfiesAssumptionOne h) (N : Ω → M → PointConfig ℝ)
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    {t₀ b : ℝ} (ht₀b : t₀ < b) (ω : Ω) (t : ℝ) :
    ContinuousWithinAt (fun s ↦ volterraPredM μ h N φ t₀ b s ω) (Set.Iio t) t := by
  by_cases hω : ω ∈ volterraGoodBaseEvent h N φ t₀ b
  · rcases le_or_gt t t₀ with htt₀ | htt₀
    · have ht_nmem : t ∉ Set.Ioc t₀ b := fun hmem ↦ htt₀.not_gt hmem.1
      refine (continuousWithinAt_const :
        ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iio t) t).congr_of_eventuallyEq ?_
          (volterraPredM_of_not_mem _ _ _ _ (fun hmem ↦ ht_nmem hmem.1))
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      have hs_nmem : s ∉ Set.Ioc t₀ b := fun hmem ↦ (hs.trans_le htt₀).not_gt hmem.1
      exact volterraPredM_of_not_mem _ _ _ _ (fun hmem ↦ hs_nmem hmem.1)
    · by_cases htb : t ≤ b
      · have ht_mem : t ∈ Set.Ioc t₀ b := ⟨htt₀, htb⟩
        have hIoo_mem : Set.Ioo t₀ t ∈ nhdsWithin t (Set.Iio t) :=
          inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds htt₀)) self_mem_nhdsWithin
        have heq_ev : (fun s ↦ volterraPredM μ h N φ t₀ b s ω) =ᶠ[nhdsWithin t (Set.Iio t)]
            fun s ↦ volterraLeftM μ h N φ b s ω := by
          filter_upwards [hIoo_mem] with s hs
          exact volterraPredM_of_mem _ _ _ _ ⟨hs.1, hs.2.le.trans htb⟩ hω
        have heq_t : volterraPredM μ h N φ t₀ b t ω = volterraLeftM μ h N φ b t ω :=
          volterraPredM_of_mem _ _ _ _ ht_mem hω
        rw [ContinuousWithinAt, heq_t]
        refine Tendsto.congr' heq_ev.symm ?_
        refine (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp ?_
        have hphi : Tendsto (fun s ↦ volterraLeftPhiENN N φ s ω)
            (nhdsWithin t (Set.Iio t)) (nhds (volterraLeftPhiENN N φ t ω)) := by
          have hev : ∀ s ∈ Set.Ioc t₀ b,
              volterraLeftPhiENN N φ s ω =
                ∑ m : M, ((∫⁻ x in Set.Iic t₀, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure) +
                  ∑ x ∈ ((N ω m).finite_inter (Metric.isBounded_Ioc t₀ b)).toFinset,
                    (Set.Iio s).indicator (fun y ↦ ENNReal.ofReal (φ m y)) x) := by
            intro s hs
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hpart : Set.Iio s = Set.Iic t₀ ∪ Set.Ioo t₀ s := by
              ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
              refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hx ↦ hx.trans_lt hs.1) (fun hx ↦ hx.2)⟩
              by_cases hx : x ≤ t₀
              · exact Or.inl hx
              · exact Or.inr ⟨lt_of_not_ge hx, h⟩
            have hdisj : Disjoint (Set.Iic t₀) (Set.Ioo t₀ s) :=
              Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.not_gt hx₂.1
            nth_rw 1 [hpart]
            rw [lintegral_union measurableSet_Ioo hdisj,
              setLIntegral_toMeasure_Ioo_sub (f := fun y ↦ ENNReal.ofReal (φ m y))
                hs.2 ((hφ_m m).ennreal_ofReal)]
          rw [hev t ht_mem]
          refine Tendsto.congr' (by
            filter_upwards [hIoo_mem] with s hs
            exact (hev s ⟨hs.1, hs.2.le.trans htb⟩).symm) ?_
          refine tendsto_finsetSum Finset.univ fun m _ ↦ Tendsto.add tendsto_const_nhds ?_
          exact tendsto_finsetSum _ fun x _ ↦
            tendsto_indicator_Iio_nhdsWithin_Iio x t (ENNReal.ofReal (φ m x))
        have hhaz : Tendsto (fun s ↦ volterraLeftHazardENN h N φ b s ω)
            (nhdsWithin t (Set.Iio t)) (nhds (volterraLeftHazardENN h N φ b t ω)) := by
          have hev : ∀ s ∈ Set.Ioc t₀ b,
              volterraLeftHazardENN h N φ b s ω =
                ∑ m' : M, ((∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' s x
                    ∂(N ω m').toMeasure) +
                  ∑ x ∈ ((N ω m').finite_inter (Metric.isBounded_Ioc t₀ b)).toFinset,
                    (Set.Iio s).indicator (fun y ↦ volterraPastWeightENN h φ b m' s y) x) := by
            intro s hs
            refine Finset.sum_congr rfl fun m' _ ↦ ?_
            have hpart : Set.Iio s = Set.Iic t₀ ∪ Set.Ioo t₀ s := by
              ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
              refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hx ↦ hx.trans_lt hs.1) (fun hx ↦ hx.2)⟩
              by_cases hx : x ≤ t₀
              · exact Or.inl hx
              · exact Or.inr ⟨lt_of_not_ge hx, h⟩
            have hdisj : Disjoint (Set.Iic t₀) (Set.Ioo t₀ s) :=
              Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.not_gt hx₂.1
            nth_rw 1 [hpart]
            rw [lintegral_union measurableSet_Ioo hdisj,
              setLIntegral_toMeasure_Ioo_sub (f := volterraPastWeightENN h φ b m' s)
                hs.2 (measurable_volterraPastWeightENN hh hφ_m b m' s)]
          rw [hev t ht_mem]
          refine Tendsto.congr' (by
            filter_upwards [hIoo_mem] with s hs
            exact (hev s ⟨hs.1, hs.2.le.trans htb⟩).symm) ?_
          refine tendsto_finsetSum Finset.univ fun m' _ ↦ Tendsto.add ?_ ?_
          · refine Filter.tendsto_of_seq_tendsto fun u hu ↦ ?_
            let u' : ℕ → ℝ := fun n ↦ min b (max t₀ (u n))
            have hu_ev : ∀ᶠ n in atTop, u' n = u n := by
              have hmem := hu hIoo_mem
              filter_upwards [hmem] with n hn
              simp [u', hn.1.le, hn.2.le.trans htb]
            have hseq : (fun n ↦ ∫⁻ x in Set.Iic t₀,
                  volterraPastWeightENN h φ b m' (u' n) x ∂(N ω m').toMeasure) =ᶠ[atTop]
                ((fun s ↦ ∫⁻ x in Set.Iic t₀,
                  volterraPastWeightENN h φ b m' s x ∂(N ω m').toMeasure) ∘ u) :=
              hu_ev.mono fun n hn ↦ by dsimp only [Function.comp_apply]; rw [hn]
            refine Tendsto.congr' hseq ?_
            have hu'_mem (n : ℕ) : u' n ∈ Set.Icc t₀ b :=
              ⟨le_min ht₀b.le (le_max_left _ _), min_le_left _ _⟩
            have hcont_x (x : ℝ) : Tendsto (fun n ↦ volterraPastWeightENN h φ b m' (u' n) x)
                atTop (nhds (volterraPastWeightENN h φ b m' t x)) := by
              have hc := (continuousOn_volterraPastWeightENN hh hA1 hφ_m m'
                ht₀b.le x).continuousWithinAt (⟨htt₀.le, htb⟩ : t ∈ Set.Icc t₀ b)
              have hu'_t : Tendsto u' atTop (nhdsWithin t (Set.Icc t₀ b)) :=
                tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  ((hu.mono_right nhdsWithin_le_nhds).congr' (hu_ev.mono fun _ hn ↦ hn.symm))
                  (Eventually.of_forall hu'_mem)
              exact hc.tendsto.comp hu'_t
            exact tendsto_lintegral_of_dominated_convergence
              (fun x ↦ volterraPastWeightENN h φ b m' t₀ x)
              (fun n ↦ measurable_volterraPastWeightENN hh hφ_m b m' (u' n))
              (fun n ↦ Eventually.of_forall fun x ↦
                volterraPastWeightENN_antitone_left h φ b m' (hu'_mem n).1 x)
              (hω m').ne (Eventually.of_forall hcont_x)
          · refine tendsto_finsetSum _ fun x _ ↦ ?_
            by_cases hxt : x < t
            · rw [Set.indicator_of_mem (hxt : x ∈ Set.Iio t)]
              have hmem : Set.Ioi x ∩ Set.Ioo t₀ t ∈ nhdsWithin t (Set.Iio t) :=
                inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hxt)) hIoo_mem
              have hc := (continuousOn_volterraPastWeightENN hh hA1 hφ_m m'
                ht₀b.le x).continuousWithinAt (⟨htt₀.le, htb⟩ : t ∈ Set.Icc t₀ b)
              have htend : Tendsto (fun s ↦ volterraPastWeightENN h φ b m' s x)
                  (nhdsWithin t (Set.Iio t)) (nhds (volterraPastWeightENN h φ b m' t x)) :=
                hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  nhdsWithin_le_nhds (by
                    filter_upwards [hIoo_mem] with s hs
                    exact ⟨hs.1.le, hs.2.le.trans htb⟩))
              exact htend.congr' (by
                filter_upwards [hmem] with s hs
                exact (Set.indicator_of_mem (show x ∈ Set.Iio s from hs.1)
                  (fun y ↦ volterraPastWeightENN h φ b m' s y)).symm)
            · rw [Set.indicator_of_notMem hxt]
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
              have hns : x ∉ Set.Iio s := fun h ↦ hxt (lt_trans h hs)
              exact (Set.indicator_of_notMem hns
                (fun y ↦ volterraPastWeightENN h φ b m' s y)).symm
        have himm : Tendsto (volterraImmDefectENN μ h φ b)
            (nhdsWithin t (Set.Iio t)) (nhds (volterraImmDefectENN μ h φ b t)) :=
          ((continuousOn_volterraImmDefectENN μ h hφ_m ht₀b.le).continuousWithinAt
            ⟨htt₀.le, htb⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              nhdsWithin_le_nhds (by
                filter_upwards [hIoo_mem] with s hs
                exact ⟨hs.1.le, hs.2.le.trans htb⟩))
        exact (hphi.add hhaz).add himm
      · have hbt : b < t := not_le.mp htb
        have ht_nmem : t ∉ Set.Ioc t₀ b := fun hmem ↦ hbt.not_ge hmem.2
        have hmem : Set.Ioi b ∈ nhdsWithin t (Set.Iio t) :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hbt)
        refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iio t) t).congr_of_eventuallyEq ?_
            (volterraPredM_of_not_mem _ _ _ _ (fun hmem ↦ ht_nmem hmem.1))
        filter_upwards [hmem] with s (hs : b < s)
        have hs_nmem : s ∉ Set.Ioc t₀ b := fun hmem ↦ hs.not_ge hmem.2
        exact volterraPredM_of_not_mem _ _ _ _ (fun hmem ↦ hs_nmem hmem.1)
  · refine (continuousWithinAt_const :
      ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iio t) t).congr_of_eventuallyEq ?_
        (volterraPredM_of_not_mem _ _ _ _ (fun hmem ↦ hω hmem.2))
    exact Eventually.of_forall fun s ↦ volterraPredM_of_not_mem _ _ _ _ (fun hmem ↦ hω hmem.2)

/-- Joint predictability `Measurable[fullPredictableSigma ℱ, inferInstance]` of `volterraPredM`. -/
theorem measurable_volterraPredM {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {ℱ : Filtration ℝ mΩ} (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hh : ∀ m₁ m₂, Measurable (h m₁ m₂)) (hA1 : SatisfiesAssumptionOne h)
    {N : Ω → M → PointConfig ℝ} (hadap : IsAdaptedPointProcess ℱ N)
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m)) {t₀ b : ℝ} (ht₀b : t₀ < b) :
    Measurable[fullPredictableSigma ℱ, inferInstance]
      (fun p : ℝ × Ω ↦ volterraPredM μ h N φ t₀ b p.1 p.2) :=
  measurable_fullPredictableSigma_of_leftContinuous
    (fun t ↦ measurable_volterraPredM_at μ hh hadap hφ_m t₀ b t)
    (fun ω t ↦ continuousWithinAt_volterraPredM μ hh hA1 N hφ_m ht₀b ω t)

private lemma lintegral_volterraPastHazardENN_eq {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    (c : M → ℝ≥0) (hc : ∀ m' : M, P.bind (fun ω ↦ (N ω m').toMeasure) = (c m' : ℝ≥0∞) • volume)
    (t₀ b : ℝ) :
    ∫⁻ ω, volterraPastHazardENN h N φ b t₀ ω ∂P =
      ∑ m' : M, (c m' : ℝ≥0∞) * ∑ m : M, ∫⁻ s in Set.Ioc t₀ b,
        ENNReal.ofReal (clusterLaplaceDefect h φ m s) *
          (∫⁻ u in Set.Ici (s - t₀), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume) ∂volume := by
  have _ := hH.isProbabilityMeasure
  simp_rw [volterraPastHazardENN_def]
  have hm_term (m' : M) : Measurable fun ω ↦
      ∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t₀ x ∂(N ω m').toMeasure :=
    ((Measure.measurable_lintegral
      (measurable_volterraPastWeightENN hH.measurable_kernel hφ_m b m' t₀)).comp
        (Measure.measurable_restrict measurableSet_Iic)).comp
          (PointConfig.measurable_toMeasure.comp (hH.measurable_process m'))
  rw [lintegral_finsetSum Finset.univ fun m' _ ↦ hm_term m']
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  have hbind : (∫⁻ ω, ∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t₀ x
        ∂(N ω m').toMeasure ∂P) =
      (c m' : ℝ≥0∞) * ∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t₀ x ∂volume := by
    have hm_ind : Measurable ((Set.Iic t₀).indicator (volterraPastWeightENN h φ b m' t₀)) :=
      (measurable_volterraPastWeightENN hH.measurable_kernel hφ_m b m' t₀).indicator
        measurableSet_Iic
    have h1 := Measure.lintegral_bind (m := P)
      (PointConfig.measurable_toMeasure.comp (hH.measurable_process m')).aemeasurable
      hm_ind.aemeasurable
    simp_rw [lintegral_indicator measurableSet_Iic] at h1
    change (∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t₀ x
        ∂(P.bind fun ω ↦ (N ω m').toMeasure)) =
      ∫⁻ ω, ∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t₀ x ∂(N ω m').toMeasure ∂P at h1
    rw [← h1, hc m', Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  rw [hbind]
  congr 1
  have hm_swap (m : M) : Measurable fun x : ℝ ↦ ∫⁻ s in Set.Ioc t₀ b,
      (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
        ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume := by
    have hj : Measurable fun p : ℝ × ℝ ↦
        (h m m' (Real.toNNReal (p.2 - p.1)) : ℝ≥0∞) *
          ENNReal.ofReal (clusterLaplaceDefect h φ m p.2) :=
      (ENNReal.continuous_coe.measurable.comp ((hH.measurable_kernel m m').comp
        (continuous_real_toNNReal.measurable.comp (measurable_snd.sub measurable_fst)))).mul
        ((ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m)).comp
          measurable_snd)
    exact hj.lintegral_prod_right'
  simp_rw [volterraPastWeightENN_def]
  rw [lintegral_finsetSum Finset.univ fun m _ ↦ hm_swap m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hj : Measurable fun p : ℝ × ℝ ↦
      (h m m' (Real.toNNReal (p.2 - p.1)) : ℝ≥0∞) *
        ENNReal.ofReal (clusterLaplaceDefect h φ m p.2) :=
    (ENNReal.continuous_coe.measurable.comp ((hH.measurable_kernel m m').comp
      (continuous_real_toNNReal.measurable.comp (measurable_snd.sub measurable_fst)))).mul
      ((ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m)).comp
        measurable_snd)
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  simp_rw [mul_comm _ (ENNReal.ofReal (clusterLaplaceDefect h φ m s))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact lintegral_Iic_sub_eq_Ici_sub
    (ENNReal.continuous_coe.measurable.comp (hH.measurable_kernel m m')) t₀ s

/-- Under stationarity and `SatisfiesAssumptionOne h`, `P`-almost every `ω` belongs to
`volterraGoodBaseEvent h N φ t₀ b`. -/
theorem ae_mem_volterraGoodBaseEvent {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) (hA1 : SatisfiesAssumptionOne h)
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m)) (t₀ b : ℝ) :
    ∀ᵐ ω ∂P, ω ∈ volterraGoodBaseEvent h N φ t₀ b := by
  have _ := hH.isProbabilityMeasure
  choose c hc using fun m' : M ↦ hstat.exists_bind_toMeasure_eq_smul_volume
    (hH.measurable_process m') (hH.lintegral_Ioc_lt_top m' zero_lt_one)
  have hlt : ∫⁻ ω, volterraPastHazardENN h N φ b t₀ ω ∂P < ⊤ := by
    rw [lintegral_volterraPastHazardENN_eq hH hφ_m c hc t₀ b]
    refine ENNReal.sum_lt_top.mpr fun m' _ ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.sum_lt_top.mpr fun m _ ↦ ?_)
    calc
      ∫⁻ s in Set.Ioc t₀ b, ENNReal.ofReal (clusterLaplaceDefect h φ m s) *
          (∫⁻ u in Set.Ici (s - t₀), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume) ∂volume
        ≤ ∫⁻ _ in Set.Ioc t₀ b, 1 * hawkesL1NormENN h m' m ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ mul_le_mul'
            (ENNReal.ofReal_le_one.mpr (clusterLaplaceDefect_le_one h φ m s)) ?_
          calc
            ∫⁻ u in Set.Ici (s - t₀), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume
              ≤ ∫⁻ u in Set.Ici (0 : ℝ), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume :=
                lintegral_mono' (Measure.restrict_mono
                  (fun _ hu ↦ (sub_pos.mpr hs.1).le.trans hu) le_rfl) (fun _ ↦ le_rfl)
            _ = hawkesL1NormENN h m' m := by
                rw [hawkesL1NormENN_def]
                simpa only [Function.comp_def, sub_zero] using lintegral_Ici_sub_eq_nnvolume
                  (ENNReal.continuous_coe.measurable.comp (hH.measurable_kernel m m')) 0
      _ = hawkesL1NormENN h m' m * volume (Set.Ioc t₀ b) := by
          rw [one_mul, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (hA1.hawkesL1NormENN_lt_top m' m) (by simp [Real.volume_Ioc])
  have hm_haz : Measurable (volterraPastHazardENN h N φ b t₀) :=
    Finset.measurable_sum Finset.univ fun m' _ ↦
      ((Measure.measurable_lintegral
        (measurable_volterraPastWeightENN hH.measurable_kernel hφ_m b m' t₀)).comp
          (Measure.measurable_restrict measurableSet_Iic)).comp
            (PointConfig.measurable_toMeasure.comp (hH.measurable_process m'))
  filter_upwards [ae_lt_top hm_haz hlt.ne] with ω hω m'
  exact (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ m')).trans_lt hω

/-- As `n → ∞`, the expected past hazard at `t₀ n = a - (n + 1)` vanishes:
`∫⁻ ω, volterraPastHazardENN h N φ b (a - (n + 1)) ω ∂P → 0`. -/
theorem tendsto_lintegral_volterraPastHazardENN_zero {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) (hA1 : SatisfiesAssumptionOne h)
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t)
    (hφ_int : ∀ m, Integrable (φ m) volume) (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫⁻ ω, volterraPastHazardENN h N φ b (a - ((n + 1 : ℕ) : ℝ)) ω ∂P)
      atTop (nhds 0) := by
  have _ := hH.isProbabilityMeasure
  choose c hc using fun m' : M ↦ hstat.exists_bind_toMeasure_eq_smul_volume
    (hH.measurable_process m') (hH.lintegral_Ioc_lt_top m' zero_lt_one)
  simp_rw [lintegral_volterraPastHazardENN_eq hH hφ_m c hc _ b]
  have hzero_sum : (0 : ℝ≥0∞) = ∑ m' : M, (c m' : ℝ≥0∞) * ∑ m : M, 0 := by simp
  rw [hzero_sum]
  refine tendsto_finsetSum Finset.univ fun m' _ ↦ ENNReal.Tendsto.const_mul
    (tendsto_finsetSum Finset.univ fun m _ ↦ ?_) (Or.inr ENNReal.coe_ne_top)
  let t₀ (n : ℕ) : ℝ := a - ((n + 1 : ℕ) : ℝ)
  let F (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
    (Set.Ioc (t₀ n) b).indicator (fun s ↦
      ENNReal.ofReal (clusterLaplaceDefect h φ m s) *
        ∫⁻ u in Set.Ici (s - t₀ n), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume) s
  have hF_eq : ∀ n : ℕ,
      (∫⁻ s in Set.Ioc (a - ((n + 1 : ℕ) : ℝ)) b, ENNReal.ofReal (clusterLaplaceDefect h φ m s) *
          ∫⁻ u in Set.Ici (s - (a - ((n + 1 : ℕ) : ℝ))),
            (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume) =
        ∫⁻ s, F n s ∂volume := fun n ↦ (lintegral_indicator measurableSet_Ioc _).symm
  simp_rw [hF_eq]
  have hF_meas (n : ℕ) : Measurable (F n) := by
    have hj : Measurable fun p : ℝ × ℝ ↦
        if p.1 - t₀ n ≤ p.2 then (h m m' (Real.toNNReal p.2) : ℝ≥0∞) else 0 :=
      Measurable.ite (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)
        ((ENNReal.continuous_coe.measurable.comp ((hH.measurable_kernel m m').comp
          continuous_real_toNNReal.measurable)).comp measurable_snd) measurable_const
    have hint_m : Measurable fun s : ℝ ↦
        ∫⁻ u in Set.Ici (s - t₀ n), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume := by
      have heq : (fun s : ℝ ↦
            ∫⁻ u in Set.Ici (s - t₀ n), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume) =
          fun s : ℝ ↦ ∫⁻ u, (if s - t₀ n ≤ u then (h m m' (Real.toNNReal u) : ℝ≥0∞) else 0)
            ∂volume := by
        ext s
        rw [← lintegral_indicator measurableSet_Ici]
        exact lintegral_congr fun u ↦ by by_cases hu : s - t₀ n ≤ u <;> simp [hu]
      rw [heq]
      exact hj.lintegral_prod_right'
    exact ((ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m)).mul
      hint_m).indicator measurableSet_Ioc
  let bound (s : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (clusterLaplaceDefect h φ m s) * hawkesL1NormENN h m' m
  have hbound_lt : ∫⁻ s, bound s ∂volume ≠ ⊤ := by
    have hdef_int := integrable_clusterLaplaceDefect hA1 hφ_m hφ_nn hφ_int m
    have hdef_fin := hdef_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hdef_fin
    simp_rw [fun s ↦ Real.eNorm_eq_ofReal (clusterLaplaceDefect_nonneg h φ m s)] at hdef_fin
    have hbm : ∫⁻ s, bound s ∂volume =
        (∫⁻ s, ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume) *
          hawkesL1NormENN h m' m :=
      lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
        (measurable_clusterLaplaceDefect h hφ_m m))
    rw [hbm]
    exact (ENNReal.mul_lt_top hdef_fin (hA1.hawkesL1NormENN_lt_top m' m)).ne
  have h_bound (n : ℕ) : ∀ᵐ s ∂volume, F n s ≤ bound s := Eventually.of_forall fun s ↦ by
    dsimp only [F, bound]
    by_cases hs : s ∈ Set.Ioc (t₀ n) b
    · rw [Set.indicator_of_mem hs]
      refine mul_le_mul_right ?_ _
      calc
        ∫⁻ u in Set.Ici (s - t₀ n), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume
          ≤ ∫⁻ u in Set.Ici (0 : ℝ), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume :=
            lintegral_mono' (Measure.restrict_mono
              (fun _ hu ↦ (sub_pos.mpr hs.1).le.trans hu) le_rfl) (fun _ ↦ le_rfl)
        _ = hawkesL1NormENN h m' m := by
            rw [hawkesL1NormENN_def]
            simpa only [Function.comp_def, sub_zero] using lintegral_Ici_sub_eq_nnvolume
              (ENNReal.continuous_coe.measurable.comp (hH.measurable_kernel m m')) 0
    · rw [Set.indicator_of_notMem hs]; exact bot_le
  have h_lim : ∀ᵐ s ∂volume, Tendsto (fun n ↦ F n s) atTop (nhds 0) :=
    Eventually.of_forall fun s ↦ by
      by_cases hsb : s ≤ b
      · have hev_lt : ∀ᶠ n in atTop, t₀ n < s := by
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (a - s)
          refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
          have hle : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
          dsimp only [t₀]; linarith
        have htend_tail : Tendsto (fun n : ℕ ↦
              ∫⁻ u in Set.Ici (s - t₀ n), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume)
            atTop (nhds 0) := by
          let G (n : ℕ) (u : ℝ) : ℝ≥0∞ :=
            (Set.Ici (max 0 (s - t₀ n))).indicator
              (fun u ↦ (h m m' (Real.toNNReal u) : ℝ≥0∞)) u
          have hG_eq : (fun n : ℕ ↦
              ∫⁻ u in Set.Ici (s - t₀ n), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume) =ᶠ[atTop]
                fun n : ℕ ↦ ∫⁻ u, G n u ∂volume := by
            filter_upwards [hev_lt] with n hn
            rw [← lintegral_indicator measurableSet_Ici]
            exact lintegral_congr fun u ↦ by
              simp [G, max_eq_right (sub_pos.mpr hn).le]
          refine Tendsto.congr' hG_eq.symm ?_
          rw [← lintegral_zero (μ := (volume : Measure ℝ))]
          refine tendsto_lintegral_of_dominated_convergence
            (fun u ↦ (Set.Ici (0 : ℝ)).indicator
              (fun u ↦ (h m m' (Real.toNNReal u) : ℝ≥0∞)) u)
            (fun n ↦ (ENNReal.continuous_coe.measurable.comp ((hH.measurable_kernel m m').comp
              continuous_real_toNNReal.measurable)).indicator measurableSet_Ici)
            (fun n ↦ Eventually.of_forall fun u ↦ Set.indicator_le_indicator_of_subset
              (Set.Ici_subset_Ici.mpr (le_max_left _ _)) (fun _ ↦ bot_le) u)
            ?_ (Eventually.of_forall fun u ↦ ?_)
          · rw [lintegral_indicator measurableSet_Ici
              (fun u ↦ (h m m' (Real.toNNReal u) : ℝ≥0∞))]
            have heq : ∫⁻ u in Set.Ici (0 : ℝ), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume =
                hawkesL1NormENN h m' m := by
              rw [hawkesL1NormENN_def]
              simpa only [Function.comp_def, sub_zero] using lintegral_Ici_sub_eq_nnvolume
                (ENNReal.continuous_coe.measurable.comp (hH.measurable_kernel m m')) 0
            rw [heq]; exact (hA1.hawkesL1NormENN_lt_top m' m).ne
          · obtain ⟨N₁, hN₁⟩ := exists_nat_gt (u - s + a)
            refine tendsto_const_nhds.congr' ?_
            refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
            have hle : (N₁ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
            have hnot : u ∉ Set.Ici (max 0 (s - t₀ n)) := by
              intro hu
              have hu' : s - (a - ((n + 1 : ℕ) : ℝ)) ≤ u := (le_max_right _ _).trans hu
              linarith
            simp [G, hnot]
        have hF_ev : (fun n : ℕ ↦ F n s) =ᶠ[atTop] fun n : ℕ ↦
            ENNReal.ofReal (clusterLaplaceDefect h φ m s) *
              ∫⁻ u in Set.Ici (s - t₀ n), (h m m' (Real.toNNReal u) : ℝ≥0∞) ∂volume := by
          filter_upwards [hev_lt] with n hn
          dsimp only [F]
          exact Set.indicator_of_mem (show s ∈ Set.Ioc (t₀ n) b from ⟨hn, hsb⟩) _
        refine Tendsto.congr' hF_ev.symm ?_
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul htend_tail (Or.inr ENNReal.ofReal_ne_top)
      · have hnot : ∀ n : ℕ, s ∉ Set.Ioc (t₀ n) b := fun n hs ↦ hsb hs.2
        simp [F, hnot]
  simpa only [lintegral_zero] using
    tendsto_lintegral_of_dominated_convergence bound hF_meas h_bound hbound_lt h_lim

/-- Finiteness of `volterraRightExpENN μ h N φ b t ω` for `ω ∈ volterraGoodBaseEvent` and
`t ∈ [t₀, b]`. -/
theorem volterraRightExpENN_lt_top {Ω M : Type*} [Fintype M] {μ : M → ℝ≥0}
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (hA1 : SatisfiesAssumptionOne h) {N : Ω → M → PointConfig ℝ} {φ : M → ℝ → ℝ}
    {C a b t₀ : ℝ} (hφ_le : ∀ m t, φ m t ≤ C)
    (hφ_supp : ∀ m t, t ∉ Set.Ioc a b → φ m t = 0)
    {ω : Ω} (hω : ω ∈ volterraGoodBaseEvent h N φ t₀ b) {t : ℝ} (ht : t ∈ Set.Icc t₀ b) :
    volterraRightExpENN μ h N φ b t ω < ⊤ := by
  have hphi_lt : volterraPastPhiENN N φ t ω < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun m _ ↦ ?_
    calc
      ∫⁻ x in Set.Iic t, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure
        ≤ ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal C ∂(N ω m).toMeasure := by
          calc
            ∫⁻ x in Set.Iic t, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure
              = ∫⁻ x in Set.Iic t, (Set.Ioc a b).indicator (fun x ↦ ENNReal.ofReal (φ m x)) x
                  ∂(N ω m).toMeasure := by
                refine setLIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
                by_cases hx : x ∈ Set.Ioc a b
                · rw [Set.indicator_of_mem hx]
                · rw [Set.indicator_of_notMem hx, hφ_supp m x hx, ENNReal.ofReal_zero]
            _ ≤ ∫⁻ x, (Set.Ioc a b).indicator (fun _ ↦ ENNReal.ofReal C) x
                  ∂(N ω m).toMeasure := by
                refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x ↦ ?_)
                by_cases hx : x ∈ Set.Ioc a b
                · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
                  exact ENNReal.ofReal_le_ofReal (hφ_le m x)
                · simp [hx]
            _ = ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal C ∂(N ω m).toMeasure :=
                lintegral_indicator measurableSet_Ioc _
      _ = ENNReal.ofReal C * (N ω m).toMeasure (Set.Ioc a b) := setLIntegral_const _ _
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [(N ω m).toMeasure_apply measurableSet_Ioc]
          exact ENat.toENNReal_lt_top.mpr
            (encard_lt_top_iff.mpr ((N ω m).finite_inter (Metric.isBounded_Ioc a b)))
  have hhaz_lt : volterraPastHazardENN h N φ b t ω < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun m' _ ↦ ?_
    have hpart : Set.Iic t = Set.Iic t₀ ∪ Set.Ioc t₀ t := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h₁ ↦ h₁.trans ht.1) (fun h₂ ↦ h₂.2)⟩
      by_cases hx₀ : x ≤ t₀
      · exact Or.inl hx₀
      · exact Or.inr ⟨lt_of_not_ge hx₀, hx⟩
    have hdisj : Disjoint (Set.Iic t₀) (Set.Ioc t₀ t) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.not_gt h₂.1
    rw [hpart, lintegral_union measurableSet_Ioc hdisj]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · calc
        ∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t x ∂(N ω m').toMeasure
          ≤ ∫⁻ x in Set.Iic t₀, volterraPastWeightENN h φ b m' t₀ x ∂(N ω m').toMeasure :=
            setLIntegral_mono' measurableSet_Iic fun x _ ↦
              volterraPastWeightENN_antitone_left h φ b m' ht.1 x
        _ < ⊤ := hω m'
    · calc
        ∫⁻ x in Set.Ioc t₀ t, volterraPastWeightENN h φ b m' t x ∂(N ω m').toMeasure
          ≤ ∫⁻ _ in Set.Ioc t₀ t, ∑ m : M, hawkesL1NormENN h m' m ∂(N ω m').toMeasure :=
            setLIntegral_mono' measurableSet_Ioc fun x hx ↦
              volterraPastWeightENN_le_sum_hawkesL1NormENN hh φ b m' hx.2
        _ = (∑ m : M, hawkesL1NormENN h m' m) * (N ω m').toMeasure (Set.Ioc t₀ t) :=
            setLIntegral_const _ _
        _ < ⊤ := by
            refine ENNReal.mul_lt_top (ENNReal.sum_lt_top.mpr fun m _ ↦
              hA1.hawkesL1NormENN_lt_top m' m) ?_
            rw [(N ω m').toMeasure_apply measurableSet_Ioc]
            exact ENat.toENNReal_lt_top.mpr
              (encard_lt_top_iff.mpr ((N ω m').finite_inter (Metric.isBounded_Ioc t₀ t)))
  have himm_lt : volterraImmDefectENN μ h φ b t < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun m _ ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    calc
      ∫⁻ s in Set.Ioc t b, ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume
        ≤ ∫⁻ _ in Set.Ioc t b, 1 ∂volume :=
          setLIntegral_mono' measurableSet_Ioc fun s _ ↦
            ENNReal.ofReal_le_one.mpr (clusterLaplaceDefect_le_one h φ m s)
      _ = volume (Set.Ioc t b) := setLIntegral_one _
      _ < ⊤ := by simp [Real.volume_Ioc]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hphi_lt, hhaz_lt⟩, himm_lt⟩

end VolterraProcess

end Papers.arxiv_2505_15253
