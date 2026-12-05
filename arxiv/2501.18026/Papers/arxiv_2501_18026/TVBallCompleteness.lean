module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.FortetMourierSemigroup
public import PaperLib.MeasureTheory.Measure.FortetMourier
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension

/-!
# Completeness of Total-Variation Balls for `arXiv:2501.18026v1`

Formalizes Proposition 2.1 (`prop:completeness TV-ball`) from Section 2.1 of Hille, Lyons, and
Muntean (`arXiv:2501.18026v1`), proving that every total-variation ball
`{μ : FortetMourierMeasure S | μ.tvNorm ≤ R}` is complete (and closed) in the Fortet–Mourier norm
on any Polish complete metric space `S`, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsFiniteMeasure ρ] {f : α → ℝ} (hfm : AEStronglyMeasurable f ρ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f ρ :=
  Integrable.of_bound hfm C (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

section TVBallCompleteness

private lemma bcf_abs_le {S : Type*} [TopologicalSpace S] (g : S →ᵇ ℝ) (x : S) : |g x| ≤ ‖g‖ := by
  simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x

private lemma uniformContinuous_mul_bcf {S : Type*} [PseudoMetricSpace S] {g₁ g₂ : S →ᵇ ℝ}
    (h₁ : UniformContinuous g₁) (h₂ : UniformContinuous g₂) : UniformContinuous (g₁ * g₂) := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  let M : ℝ := ‖g₁‖ + ‖g₂‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, h₁'⟩ := Metric.uniformContinuous_iff.mp h₁ (ε / (2 * M)) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂'⟩ := Metric.uniformContinuous_iff.mp h₂ (ε / (2 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {x y} hxy ↦ ?_⟩
  have h1 := h₁' (hxy.trans_le (min_le_left _ _))
  have h2 := h₂' (hxy.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h1 h2 ⊢; change |g₁ x * g₂ x - g₁ y * g₂ y| < ε
  have htri : |g₁ x * g₂ x - g₁ y * g₂ y| ≤
      |g₁ x| * |g₂ x - g₂ y| + |g₁ x - g₁ y| * |g₂ y| := by
    rw [show g₁ x * g₂ x - g₁ y * g₂ y = g₁ x * (g₂ x - g₂ y) + (g₁ x - g₁ y) * g₂ y by ring]
    simpa [abs_mul] using abs_add_le (g₁ x * (g₂ x - g₂ y)) ((g₁ x - g₁ y) * g₂ y)
  have hbd : ‖g₁‖ * (ε / (2 * M)) + (ε / (2 * M)) * ‖g₂‖ < ε := by
    rw [show ‖g₁‖ * (ε / (2 * M)) + (ε / (2 * M)) * ‖g₂‖ =
      ((‖g₁‖ + ‖g₂‖) / M) * (ε / 2) by field_simp]
    exact (mul_lt_mul_of_pos_right ((div_lt_one hM).mpr (by simp [M])) (half_pos hε)).trans
      (by linarith)
  exact htri.trans_lt (lt_of_le_of_lt (add_le_add
    (mul_le_mul (bcf_abs_le g₁ x) h2.le (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul h1.le (bcf_abs_le g₂ y) (abs_nonneg _) (by positivity))) hbd)

private lemma integral_sub_right_bcf {S : Type*} [MeasurableSpace S]
    (μ : FortetMourierMeasure S) (g₁ g₂ : S → ℝ) (hg₁ : Measurable g₁)
    (hb₁ : ∃ C, ∀ x, |g₁ x| ≤ C) (hg₂ : Measurable g₂) (hb₂ : ∃ C, ∀ x, |g₂ x| ≤ C) :
    μ.integral (fun x ↦ g₁ x - g₂ x) = μ.integral g₁ - μ.integral g₂ := by
  have hneg : μ.integral (-g₂) = -μ.integral g₂ := μ.integral_neg_right g₂
  rw [show (fun x ↦ g₁ x - g₂ x) = g₁ + -g₂ from funext fun _ ↦ sub_eq_add_neg _ _,
    μ.integral_add_right hg₁ hb₁ hg₂.neg ⟨hb₂.choose, fun x ↦ by
      simpa [abs_neg] using hb₂.choose_spec x⟩, hneg, sub_eq_add_neg]

private lemma abs_integral_compl_le_of_eqOn_zero {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] {s : Set α} (hs : MeasurableSet s) {f : α → ℝ}
    (hfm : Integrable f ρ) (hf0 : ∀ x ∈ s, f x = 0) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂ρ| ≤ C * ρ.real sᶜ := by
  rw [← integral_add_compl hs hfm, setIntegral_eq_zero_of_forall_eq_zero hf0, zero_add]
  calc |∫ x in sᶜ, f x ∂ρ|
      ≤ ∫ x in sᶜ, |f x| ∂ρ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ _ in sᶜ, C ∂ρ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        integrableOn_const (Eventually.of_forall hC)
    _ = C * ρ.real sᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma norm_thickenedIndicator_le {S : Type*} [PseudoMetricSpace S] {δ : ℝ} (hδ : 0 < δ)
    (E : Set S) : ‖BoundedLipschitzMap.thickenedIndicator hδ E‖ ≤ max 1 δ⁻¹ := by
  refine BoundedLipschitzMap.norm_le_iff.mpr ⟨(BoundedContinuousFunction.norm_le (by
    positivity)).mpr fun x ↦ ?_, (BoundedLipschitzMap.lipConst_le_iff (by positivity)).mpr
      fun x y ↦ ?_⟩
  · rw [BoundedLipschitzMap.toBoundedContinuousFunction_apply,
      BoundedLipschitzMap.thickenedIndicator_apply, Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg _)]
    exact (mod_cast thickenedIndicator_le_one hδ E x :
      (_root_.thickenedIndicator hδ E x : ℝ) ≤ 1).trans (le_max_left _ _)
  · have hlip := NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hδ E)
    have hcoe : ((1 * δ.toNNReal⁻¹ : ℝ≥0) : ℝ) = δ⁻¹ := by
      rw [one_mul, NNReal.coe_inv, Real.coe_toNNReal _ hδ.le]
    have hdist : dist (_root_.thickenedIndicator hδ E x : ℝ)
        (_root_.thickenedIndicator hδ E y : ℝ) ≤ δ⁻¹ * dist x y := by
      simpa [hcoe, max_eq_left hδ.le] using hlip.dist_le_mul x y
    simpa [BoundedLipschitzMap.thickenedIndicator_apply] using
      hdist.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

private lemma bl_sum_apply {S ι : Type*} [PseudoMetricSpace S] (s : Finset ι)
    (f : ι → BoundedLipschitzMap S ℝ) (x : S) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def prodBL {S : Type*} [PseudoMetricSpace S]
    (χ : ℕ → BoundedLipschitzMap S ℝ) : ℕ → BoundedLipschitzMap S ℝ
  | 0 => 1
  | j + 1 => prodBL χ j * χ j

private lemma prodBL_mem_Icc {S : Type*} [PseudoMetricSpace S] (χ : ℕ → BoundedLipschitzMap S ℝ)
    (hχ : ∀ j x, 0 ≤ χ j x ∧ χ j x ≤ 1) (j : ℕ) (x : S) :
    0 ≤ prodBL χ j x ∧ prodBL χ j x ≤ 1 := by
  induction j with
  | zero => simp [prodBL]
  | succ j ih =>
    rw [prodBL, BoundedLipschitzMap.mul_apply]
    exact ⟨mul_nonneg ih.1 (hχ j x).1,
      (mul_le_mul ih.2 (hχ j x).2 (hχ j x).1 zero_le_one).trans_eq (mul_one _)⟩

private lemma prodBL_eq_zero_of_exists {S : Type*} [PseudoMetricSpace S]
    (χ : ℕ → BoundedLipschitzMap S ℝ) {M : ℕ} {x : S} (h : ∃ m < M, χ m x = 0) :
    prodBL χ M x = 0 := by
  induction M with
  | zero => obtain ⟨m, hm, _⟩ := h; exact absurd hm (Nat.not_lt_zero m)
  | succ M ih =>
    obtain ⟨m, hm, hxm⟩ := h
    rw [prodBL, BoundedLipschitzMap.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [ih ⟨m, hlt, hxm⟩, zero_mul]
    · rw [hxm, mul_zero]

private lemma sub_mul_prodBL_eq_sum {S : Type*} [PseudoMetricSpace S]
    (χ : ℕ → BoundedLipschitzMap S ℝ) (h : S →ᵇ ℝ) (M : ℕ) :
    h - h * (prodBL χ M).toBoundedContinuousFunction = ∑ j ∈ Finset.range M,
      (h * (prodBL χ j).toBoundedContinuousFunction) * (1 - (χ j).toBoundedContinuousFunction) := by
  induction M with
  | zero => ext x; simp [prodBL]
  | succ M ih =>
    rw [Finset.sum_range_succ]; ext x
    have hih := congrArg (fun φ : S →ᵇ ℝ ↦ φ x) ih
    change h x - h x * prodBL χ M x =
      (∑ j ∈ Finset.range M, (h * (prodBL χ j).toBoundedContinuousFunction) *
        (1 - (χ j).toBoundedContinuousFunction)) x at hih
    change h x - h x * (prodBL χ M x * χ M x) =
      (∑ j ∈ Finset.range M, (h * (prodBL χ j).toBoundedContinuousFunction) *
        (1 - (χ j).toBoundedContinuousFunction)) x + (h x * prodBL χ M x) * (1 - χ M x)
    rw [← hih]; ring

private lemma signedRieszMarkov_hilbertCube
    (ψ : StrongDual ℝ C(TopologicalSpace.HilbertCube, ℝ)) :
    ∃ ρ : RadonSignedMeasure TopologicalSpace.HilbertCube, ‖ρ‖ = ‖ψ‖ ∧
      ∀ f : C(TopologicalSpace.HilbertCube, ℝ),
        ψ f = ∫ x, f x ∂ρ.toSignedMeasure.toJordanDecomposition.posPart -
              ∫ x, f x ∂ρ.toSignedMeasure.toJordanDecomposition.negPart := by
  let _ : MetricSpace TopologicalSpace.HilbertCube :=
    TopologicalSpace.metrizableSpaceMetric TopologicalSpace.HilbertCube
  exact ⟨signedRieszMarkovEquiv ψ,
    (signedRieszMarkovEquiv (K := TopologicalSpace.HilbertCube)).norm_map ψ,
    fun f ↦ signedRieszMarkovEquiv_apply_integral ψ f⟩

private def ubLim {S : Type*} [MeasurableSpace S]
    (μseq : ℕ → FortetMourierMeasure S) (g : S → ℝ) : ℝ :=
  limUnder atTop fun n ↦ (μseq n).integral g

private lemma cauchySeq_integral_of_uniformContinuous {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {μseq : ℕ → FortetMourierMeasure S} {R : ℝ} (hR : 0 < R)
    (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R) (hμ_cauchy : CauchySeq μseq) {g : S →ᵇ ℝ}
    (hg : UniformContinuous g) : CauchySeq (fun n ↦ (μseq n).integral g) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  let η : ℝ := ε / (4 * R + 4)
  obtain ⟨f, hgf, _⟩ :=
    BoundedLipschitzMap.exists_norm_sub_lt_of_uniformContinuous g hg (by positivity : 0 < η)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hμ_cauchy (ε / (4 * (‖f‖ + 1))) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have herr (k : ℕ) : |(μseq k).integral g - (μseq k).integral f| ≤ R * η := by
    rw [← integral_sub_right_bcf (μseq k) g f g.continuous.measurable ⟨‖g‖, bcf_abs_le g⟩
      f.continuous.measurable ⟨‖f‖, f.norm_apply_le⟩]
    exact ((μseq k).abs_integral_le_tvNorm_mul (by positivity) fun x ↦ (hgf x).le).trans
      (mul_le_mul_of_nonneg_right (hμ_tv k) (by positivity))
  have hmn : |(μseq m).integral f - (μseq n).integral f| ≤ ε / 4 := by
    rw [← FortetMourierMeasure.integral_sub_boundedLipschitz]
    have hd : ‖μseq m - μseq n‖ < ε / (4 * (‖f‖ + 1)) := by
      simpa [dist_eq_norm] using hN m hm n hn
    exact (FortetMourierMeasure.abs_integral_boundedLipschitz_le _ f).trans
      ((mul_le_mul hd.le (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp))
  have hRη : R * η ≤ ε / 4 := by
    have hdiv : R / (4 * R + 4) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_four]; linarith
    exact (mul_le_mul_of_nonneg_right hdiv hε.le).trans_eq' (by simp only [η]; ring) |>.trans_eq
      (by ring)
  rw [Real.dist_eq]
  have htri : |(μseq m).integral g - (μseq n).integral g| ≤
      |(μseq m).integral g - (μseq m).integral f| + |(μseq m).integral f - (μseq n).integral f| +
        |(μseq n).integral g - (μseq n).integral f| := by
    rw [show (μseq m).integral g - (μseq n).integral g = ((μseq m).integral g - (μseq m).integral f)
      + ((μseq m).integral f - (μseq n).integral f) - ((μseq n).integral g - (μseq n).integral f)
      by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [herr m, herr n]

private lemma tendsto_ubLim {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {μseq : ℕ → FortetMourierMeasure S} {R : ℝ} (hR : 0 < R)
    (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R) (hμ_cauchy : CauchySeq μseq) {g : S →ᵇ ℝ}
    (hg : UniformContinuous g) : Tendsto (fun n ↦ (μseq n).integral g) atTop (𝓝 (ubLim μseq g)) :=
  tendsto_nhds_limUnder
    (cauchySeq_tendsto_of_complete (cauchySeq_integral_of_uniformContinuous hR hμ_tv hμ_cauchy hg))

private lemma abs_ubLim_le {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {μseq : ℕ → FortetMourierMeasure S} {R : ℝ} (hR : 0 < R)
    (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R) (hμ_cauchy : CauchySeq μseq) {g : S →ᵇ ℝ}
    (hg : UniformContinuous g) : |ubLim μseq g| ≤ R * ‖g‖ :=
  le_of_tendsto (tendsto_ubLim hR hμ_tv hμ_cauchy hg).abs (Eventually.of_forall fun n ↦
    ((μseq n).abs_integral_le_tvNorm_mul (norm_nonneg g) (bcf_abs_le g)).trans
      (mul_le_mul_of_nonneg_right (hμ_tv n) (norm_nonneg g)))

private lemma ubLim_add {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {μseq : ℕ → FortetMourierMeasure S} {R : ℝ} (hR : 0 < R)
    (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R) (hμ_cauchy : CauchySeq μseq) {g₁ g₂ : S →ᵇ ℝ}
    (hg₁ : UniformContinuous g₁) (hg₂ : UniformContinuous g₂) :
    ubLim μseq ⇑(g₁ + g₂) = ubLim μseq g₁ + ubLim μseq g₂ :=
  tendsto_nhds_unique ((tendsto_ubLim hR hμ_tv hμ_cauchy (hg₁.add hg₂)).congr fun n ↦
    (μseq n).integral_add_right g₁.continuous.measurable ⟨‖g₁‖, bcf_abs_le g₁⟩
      g₂.continuous.measurable ⟨‖g₂‖, bcf_abs_le g₂⟩)
    ((tendsto_ubLim hR hμ_tv hμ_cauchy hg₁).add (tendsto_ubLim hR hμ_tv hμ_cauchy hg₂))

private lemma ubLim_smul {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {μseq : ℕ → FortetMourierMeasure S} {R : ℝ} (hR : 0 < R)
    (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R) (hμ_cauchy : CauchySeq μseq) (c : ℝ) {g : S →ᵇ ℝ}
    (hg : UniformContinuous g) : ubLim μseq ⇑(c • g) = c * ubLim μseq g :=
  tendsto_nhds_unique ((tendsto_ubLim hR hμ_tv hμ_cauchy (hg.const_smul c)).congr fun n ↦
    (μseq n).integral_smul_right c g)
    ((tendsto_const_nhds (x := c)).mul (tendsto_ubLim hR hμ_tv hμ_cauchy hg))

private lemma ubLim_sub {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {μseq : ℕ → FortetMourierMeasure S} {R : ℝ} (hR : 0 < R)
    (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R) (hμ_cauchy : CauchySeq μseq) {g₁ g₂ : S →ᵇ ℝ}
    (hg₁ : UniformContinuous g₁) (hg₂ : UniformContinuous g₂) :
    ubLim μseq ⇑(g₁ - g₂) = ubLim μseq g₁ - ubLim μseq g₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g₂,
    ubLim_add hR hμ_tv hμ_cauchy hg₁ (hg₂.const_smul (-1)),
    ubLim_smul hR hμ_tv hμ_cauchy (-1) hg₂]; ring

private lemma ubLim_sum {S ι : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {μseq : ℕ → FortetMourierMeasure S} {R : ℝ} (hR : 0 < R)
    (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R) (hμ_cauchy : CauchySeq μseq) (s : Finset ι)
    (g : ι → S →ᵇ ℝ) (hg : ∀ i ∈ s, UniformContinuous (g i)) :
    ubLim μseq ⇑(∑ i ∈ s, g i) = ∑ i ∈ s, ubLim μseq (g i) := by
  classical
  have key : ∀ t : Finset ι, (∀ i ∈ t, UniformContinuous (g i)) →
      UniformContinuous (⇑(∑ i ∈ t, g i)) ∧
        ubLim μseq ⇑(∑ i ∈ t, g i) = ∑ i ∈ t, ubLim μseq (g i) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      intro _; refine ⟨by rw [Finset.sum_empty]; exact uniformContinuous_const, ?_⟩
      simp only [Finset.sum_empty, ubLim]
      have h0 : (fun n ↦ (μseq n).integral ⇑(0 : S →ᵇ ℝ)) = fun _ ↦ 0 := funext fun n ↦ by
        change (μseq n).integral (0 : S → ℝ) = 0; simp [FortetMourierMeasure.integral_def]
      rw [h0]; exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨0, tendsto_const_nhds⟩)
        tendsto_const_nhds
    | insert a t ha ih =>
      intro ht
      obtain ⟨huc, heq⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have ha_uc := ht a (Finset.mem_insert_self a t)
      exact ⟨by rw [Finset.sum_insert ha]; exact ha_uc.add huc,
        by rw [Finset.sum_insert ha, Finset.sum_insert ha,
          ubLim_add hR hμ_tv hμ_cauchy ha_uc huc, heq]⟩
  exact (key s hg).2

private lemma ubLim_tight_compact {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {μseq : ℕ → FortetMourierMeasure S} {R : ℝ} (hR : 0 < R)
    (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R) (hμ_cauchy : CauchySeq μseq) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∃ K : Set S, IsCompact K ∧ ∀ g : BoundedLipschitzMap S ℝ,
      ‖g.toBoundedContinuousFunction‖ ≤ 1 → (∀ x ∈ Metric.thickening δ K, g x = 0) →
        |ubLim μseq g| ≤ ε := by
  by_contra hcontra; push Not at hcontra
  have hstep : ∀ k : ℕ, ∃ (C : Fin k → Set S) (w : Fin k → BoundedLipschitzMap S ℝ),
      (∀ i, IsCompact (C i)) ∧ (∀ i, ‖(w i).toBoundedContinuousFunction‖ ≤ 1) ∧
      (∀ i x, x ∉ Metric.thickening (δ / 2) (C i) → w i x = 0) ∧
      (∀ i j, i < j → ∀ x ∈ Metric.thickening (δ / 2) (C i), w j x = 0) ∧
      (∀ i, ε / 4 ≤ |ubLim μseq (w i)|) := fun k ↦ by
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨C, w, hCc, hw_norm, hw_supp, hw_disj, hw_val⟩ := ih
      obtain ⟨g, hg_norm, hg_zero, hg_val⟩ := hcontra (⋃ i : Fin k, C i) (isCompact_iUnion hCc)
      let L : ℝ := 2 * (‖g‖ + 1) * max 1 (δ / 2)⁻¹
      have hL : 0 < L := by positivity
      obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp
        (tendsto_ubLim hR hμ_tv hμ_cauchy g.uniformContinuous) (ε / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hμ_cauchy ((ε / 4) / L) (by positivity)
      let nk : ℕ := max n₁ N₂
      have hnk_lim : ε * 3 / 4 < |(μseq nk).integral g| := by
        have hd : |(μseq nk).integral g - ubLim μseq g| < ε / 4 := by
          simpa [Real.dist_eq] using hn₁ nk (le_max_left _ _)
        rw [abs_sub_comm] at hd
        linarith [abs_sub_abs_le_abs_sub (ubLim μseq g) ((μseq nk).integral g)]
      let ρk : Measure S := (μseq nk).toSignedMeasure.totalVariation
      obtain ⟨Ck, _, hCk_c, hCk_lt⟩ := MeasurableSet.exists_isCompact_sdiff_lt (μ := ρk)
        MeasurableSet.univ (measure_ne_top ρk _) ((ENNReal.ofReal_pos.mpr (by positivity :
          0 < ε / 4)).ne')
      have hρk_compl : ρk.real Ckᶜ ≤ ε / 4 := by
        rw [Set.compl_eq_univ_sdiff Ck, measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCk_lt.le).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      let χk := BoundedLipschitzMap.thickenedIndicator (half_pos hδ) Ck
      let wk : BoundedLipschitzMap S ℝ := g * χk
      have hg_pt (x : S) : |g x| ≤ 1 := (bcf_abs_le g.toBoundedContinuousFunction x).trans hg_norm
      have hwk_norm : ‖wk.toBoundedContinuousFunction‖ ≤ 1 :=
        (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
          rw [BoundedLipschitzMap.toBoundedContinuousFunction_apply, BoundedLipschitzMap.mul_apply,
            Real.norm_eq_abs, abs_mul]
          have hχ1 : |χk x| ≤ 1 := by
            rw [BoundedLipschitzMap.thickenedIndicator_apply, abs_of_nonneg (NNReal.coe_nonneg _)]
            exact mod_cast thickenedIndicator_le_one (half_pos hδ) Ck x
          exact (mul_le_mul (hg_pt x) hχ1 (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
      have hwk_bl : ‖wk‖ ≤ L := (BoundedLipschitzMap.norm_mul_le_two_mul g χk).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith) zero_le_two)
        (norm_thickenedIndicator_le (half_pos hδ) Ck) (norm_nonneg _) (by positivity))
      have hnk_diff : |(μseq nk).integral g - (μseq nk).integral wk| ≤ ε / 4 := by
        rw [← integral_sub_right_bcf (μseq nk) g wk g.continuous.measurable ⟨‖g‖, g.norm_apply_le⟩
          wk.continuous.measurable ⟨‖wk‖, wk.norm_apply_le⟩, FortetMourierMeasure.integral_def]
        let μp := (μseq nk).toSignedMeasure.toJordanDecomposition.posPart
        let μn := (μseq nk).toSignedMeasure.toJordanDecomposition.negPart
        have hzero : ∀ x ∈ Ck, g x - wk x = 0 := fun x hx ↦ by
          rw [BoundedLipschitzMap.mul_apply, BoundedLipschitzMap.thickenedIndicator_apply,
            thickenedIndicator_one (half_pos hδ) Ck hx, NNReal.coe_one, mul_one, sub_self]
        have hbd : ∀ x, |g x - wk x| ≤ 1 := fun x ↦ by
          have hχ1 : χk x ≤ 1 := mod_cast thickenedIndicator_le_one (half_pos hδ) Ck x
          rw [BoundedLipschitzMap.mul_apply, show g x - g x * χk x = g x * (1 - χk x) by ring,
            abs_mul, abs_of_nonneg (sub_nonneg.mpr hχ1)]
          exact (mul_le_mul (hg_pt x) (sub_le_self _ (NNReal.coe_nonneg _))
            (sub_nonneg.mpr hχ1) zero_le_one).trans_eq (mul_one _)
        have hp := abs_integral_compl_le_of_eqOn_zero μp hCk_c.measurableSet
          (integrable_of_abs_le μp (g.continuous.sub wk.continuous).aestronglyMeasurable hbd)
          hzero hbd
        have hn := abs_integral_compl_le_of_eqOn_zero μn hCk_c.measurableSet
          (integrable_of_abs_le μn (g.continuous.sub wk.continuous).aestronglyMeasurable hbd)
          hzero hbd
        have hsum_real : μp.real Ckᶜ + μn.real Ckᶜ = ρk.real Ckᶜ := by
          simp only [ρk, SignedMeasure.totalVariation, measureReal_def, add_apply]
          exact (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)).symm
        change |∫ x, g x - wk x ∂μp| ≤ 1 * μp.real Ckᶜ at hp
        change |∫ x, g x - wk x ∂μn| ≤ 1 * μn.real Ckᶜ at hn
        rw [one_mul] at hp hn; exact (abs_sub _ _).trans (by linarith)
      have hwk_lim : ε / 4 ≤ |ubLim μseq wk| := by
        have hlim_close : |ubLim μseq wk - (μseq nk).integral wk| ≤ ε / 4 := by
          refine le_of_tendsto ((tendsto_ubLim hR hμ_tv hμ_cauchy
            (g := wk.toBoundedContinuousFunction) wk.uniformContinuous).sub
            tendsto_const_nhds).abs (eventually_atTop.mpr ⟨nk, fun m hm ↦ ?_⟩)
          change |(μseq m).integral wk - (μseq nk).integral wk| ≤ ε / 4
          rw [← FortetMourierMeasure.integral_sub_boundedLipschitz]
          have hd : ‖μseq m - μseq nk‖ < (ε / 4) / L := by
            simpa [dist_eq_norm] using hN₂ m (hm.trans' (le_max_right _ _)) nk (le_max_right _ _)
          exact (FortetMourierMeasure.abs_integral_boundedLipschitz_le _ wk).trans
            ((mul_le_mul hd.le hwk_bl (norm_nonneg _) (by positivity)).trans_eq (by field_simp))
        rw [abs_sub_comm] at hlim_close
        linarith [abs_sub_abs_le_abs_sub ((μseq nk).integral g) ((μseq nk).integral wk),
          abs_sub_abs_le_abs_sub ((μseq nk).integral wk) (ubLim μseq wk)]
      let C' : Fin (k + 1) → Set S := Fin.snoc C Ck
      let w' : Fin (k + 1) → BoundedLipschitzMap S ℝ := Fin.snoc w wk
      refine ⟨C', w', fun i ↦ ?_, fun i ↦ ?_, fun i x hx ↦ ?_, fun i j hij x hx ↦ ?_, fun i ↦ ?_⟩
      · rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
        · simpa [C'] using hCk_c
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
          simpa [C', Fin.snoc_castSucc] using hCc j
      · rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
        · simpa [w'] using hwk_norm
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
          simpa [w', Fin.snoc_castSucc] using hw_norm j
      · rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
        · simp only [C', w', Fin.snoc_last] at hx ⊢
          rw [BoundedLipschitzMap.mul_apply, BoundedLipschitzMap.thickenedIndicator_apply,
            thickenedIndicator_zero (half_pos hδ) Ck hx, NNReal.coe_zero, mul_zero]
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
          simpa [C', w', Fin.snoc_castSucc] using
            hw_supp j x (by simpa [C', Fin.snoc_castSucc] using hx)
      · rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hjl
        · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hij.ne
          simp only [C', w', Fin.snoc_last, Fin.snoc_castSucc] at hx ⊢
          rw [BoundedLipschitzMap.mul_apply]
          exact (hg_zero x (Metric.thickening_subset_of_subset δ (subset_iUnion C i')
            (Metric.thickening_mono (by linarith) _ hx))).symm ▸ (zero_mul _)
        · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjl.ne
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (lt_trans hij hjl).ne
          simpa [C', w', Fin.snoc_castSucc] using hw_disj i' j'
            (Fin.castSucc_lt_castSucc_iff.mp hij) x (by simpa [C', Fin.snoc_castSucc] using hx)
      · rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
        · simpa [w'] using hwk_lim
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
          simpa [w', Fin.snoc_castSucc] using hw_val j
  let M : ℕ := Nat.ceil (4 * R / ε) + 1
  obtain ⟨C, w, _, hw_norm, hw_supp, hw_disj, hw_val⟩ := hstep M
  let sgn : Fin M → ℝ := fun k ↦ if 0 ≤ ubLim μseq (w k) then 1 else -1
  let W : BoundedLipschitzMap S ℝ := ∑ k : Fin M, sgn k • w k
  have hW_norm : ‖W.toBoundedContinuousFunction‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
      rw [BoundedLipschitzMap.toBoundedContinuousFunction_apply, Real.norm_eq_abs,
        show W x = ∑ k : Fin M, (sgn k • w k) x from bl_sum_apply Finset.univ _ x]
      by_cases hex : ∃ k : Fin M, w k x ≠ 0
      · obtain ⟨k₀, hk₀⟩ := hex
        have huniq : ∀ k : Fin M, k ≠ k₀ → (sgn k • w k) x = 0 := fun k hne ↦ by
          have hx0 : x ∈ Metric.thickening (δ / 2) (C k₀) :=
            by_contra fun hxnot ↦ hk₀ (hw_supp k₀ x hxnot)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [BoundedLipschitzMap.smul_apply, smul_eq_mul,
              hw_supp k x (fun hx ↦ hk₀ (hw_disj k k₀ hlt x hx)), mul_zero]
          · rw [BoundedLipschitzMap.smul_apply, smul_eq_mul, hw_disj k₀ k hgt x hx0, mul_zero]
        rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ huniq k hne)
          (fun h ↦ absurd (Finset.mem_univ k₀) h), BoundedLipschitzMap.smul_apply, smul_eq_mul,
          abs_mul, show |sgn k₀| = 1 from by by_cases h : 0 ≤ ubLim μseq (w k₀) <;> simp [sgn, h],
          one_mul]
        exact (bcf_abs_le (w k₀).toBoundedContinuousFunction x).trans (hw_norm k₀)
      · push Not at hex; simp [BoundedLipschitzMap.smul_apply, hex]
  have hW_ub : |ubLim μseq W| ≤ R :=
    (abs_ubLim_le hR hμ_tv hμ_cauchy W.uniformContinuous).trans
      (mul_le_of_le_one_right hR.le hW_norm)
  let term : Fin M → S →ᵇ ℝ := fun k ↦ sgn k • (w k).toBoundedContinuousFunction
  have hW_bcf : (W : S → ℝ) = ⇑(∑ k : Fin M, term k) := funext fun x ↦ by
    rw [bl_sum_apply Finset.univ _ x, FunLike.coe_sum, Finset.sum_apply]; rfl
  have hW_sum : ubLim μseq W = ∑ k : Fin M, sgn k * ubLim μseq (w k) := by
    rw [show ubLim μseq ⇑W = ubLim μseq ⇑(∑ k : Fin M, term k) by simp only [ubLim, hW_bcf],
      ubLim_sum hR hμ_tv hμ_cauchy Finset.univ term fun k _ ↦ (w k).uniformContinuous.const_smul _]
    exact Finset.sum_congr rfl fun k _ ↦
      ubLim_smul hR hμ_tv hμ_cauchy (sgn k) (w k).uniformContinuous
  have hW_lb : (M : ℝ) * (ε / 4) ≤ ubLim μseq W := by
    rw [hW_sum, show (M : ℝ) * (ε / 4) = ∑ _ : Fin M, (ε / 4) by simp]
    exact Finset.sum_le_sum fun k _ ↦ by
      by_cases h : 0 ≤ ubLim μseq (w k)
      · simpa [sgn, h, abs_of_nonneg h] using hw_val k
      · simpa [sgn, h, abs_of_neg (lt_of_not_ge h)] using hw_val k
  have hM_gt : R < (M : ℝ) * (ε / 4) := by
    have hM1 : 4 * R / ε < (M : ℝ) := by
      change 4 * R / ε < ((Nat.ceil (4 * R / ε) + 1 : ℕ) : ℝ)
      push_cast; linarith [Nat.le_ceil (4 * R / ε)]
    exact (mul_lt_mul_of_pos_right hM1 (by positivity)).trans_eq' (by field_simp)
  linarith [(le_abs_self _).trans hW_ub]

private lemma ubLim_exists_compact_nhds_bound {S : Type*} [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {μseq : ℕ → FortetMourierMeasure S}
    {R : ℝ} (hR : 0 < R) (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R) (hμ_cauchy : CauchySeq μseq)
    (n : ℕ) :
    ∃ K : Set S, IsCompact K ∧ ∀ U : Set S, IsOpen U → K ⊆ U →
      ∀ h : S →ᵇ ℝ, UniformContinuous h → ‖h‖ ≤ 1 → (∀ x ∈ U, h x = 0) →
        |ubLim μseq h| ≤ 1 / ((n : ℝ) + 1) := by
  let ε : ℕ → ℝ := fun j ↦ (1 / ((n : ℝ) + 1)) / (2 : ℝ) ^ (j + 1)
  have hε : ∀ j, 0 < ε j := fun j ↦ by positivity
  have hcell : ∀ j : ℕ, ∃ F : Finset S, ∀ u : S →ᵇ ℝ, UniformContinuous u → ‖u‖ ≤ 1 →
      (∀ x ∈ (⋃ y ∈ F, Metric.closedBall y (1 / (2 * ((j : ℝ) + 1)))), u x = 0) →
      |ubLim μseq u| ≤ ε j := fun j ↦ by
    let rj : ℝ := 1 / (8 * ((j : ℝ) + 1))
    obtain ⟨Kj, hKjc, hKj⟩ :=
      ubLim_tight_compact hR hμ_tv hμ_cauchy (half_pos (hε j)) (by positivity : 0 < rj)
    obtain ⟨Fj, hFj⟩ := hKjc.elim_finite_subcover
      (fun y : S ↦ Metric.ball y (1 / (4 * ((j : ℝ) + 1)))) (fun _ ↦ Metric.isOpen_ball)
      fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩
    refine ⟨Fj, fun u hu_uc hu_norm hu_zero ↦ le_of_forall_pos_le_add fun η hη ↦ ?_⟩
    let η' : ℝ := min 1 (η / (R + 1))
    have hη' : 0 < η' := lt_min zero_lt_one (by positivity)
    obtain ⟨f, huf, hf_le⟩ :=
      BoundedLipschitzMap.exists_norm_sub_lt_of_uniformContinuous u hu_uc hη'
    let ψ : BoundedLipschitzMap S ℝ := 1 -
      BoundedLipschitzMap.thickenedIndicator (by positivity : 0 < rj) (Metric.thickening rj Kj)
    have hψ_mem (x : S) : 0 ≤ ψ x ∧ ψ x ≤ 1 := by
      have h1 : (_root_.thickenedIndicator (by positivity : 0 < rj)
          (Metric.thickening rj Kj) x : ℝ) ≤ 1 :=
        mod_cast thickenedIndicator_le_one (by positivity : 0 < rj) (Metric.thickening rj Kj) x
      rw [BoundedLipschitzMap.sub_apply, BoundedLipschitzMap.one_apply,
        BoundedLipschitzMap.thickenedIndicator_apply]
      exact ⟨by linarith, by linarith [NNReal.coe_nonneg (_root_.thickenedIndicator
        (by positivity : 0 < rj) (Metric.thickening rj Kj) x)]⟩
    have h_thick_sub : Metric.thickening (1 / (4 * ((j : ℝ) + 1))) Kj ⊆
        ⋃ y ∈ Fj, Metric.closedBall y (1 / (2 * ((j : ℝ) + 1))) := fun x hx ↦ by
      obtain ⟨z, hzK, hxz⟩ := Metric.mem_thickening_iff.mp hx
      obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (hFj hzK)
      refine mem_iUnion₂.mpr ⟨y, hyF, Metric.mem_closedBall.mpr (le_of_lt ?_)⟩
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ < 1 / (4 * ((j : ℝ) + 1)) + 1 / (4 * ((j : ℝ) + 1)) :=
            add_lt_add hxz (Metric.mem_ball.mp hzy)
        _ = 1 / (2 * ((j : ℝ) + 1)) := by field_simp; ring
    have hfψ_norm : ‖(f * ψ).toBoundedContinuousFunction‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
        rw [BoundedLipschitzMap.toBoundedContinuousFunction_apply, BoundedLipschitzMap.mul_apply,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_mem x).1]
        exact (mul_le_mul ((hf_le x).trans hu_norm) (hψ_mem x).2 (hψ_mem x).1
          zero_le_one).trans_eq (mul_one _)
    have hfψ_zero : ∀ x ∈ Metric.thickening rj Kj, (f * ψ) x = 0 := fun x hx ↦ by
      rw [BoundedLipschitzMap.mul_apply, BoundedLipschitzMap.sub_apply,
        BoundedLipschitzMap.one_apply, BoundedLipschitzMap.thickenedIndicator_apply,
        thickenedIndicator_one (by positivity : 0 < rj) (Metric.thickening rj Kj) hx,
        NNReal.coe_one, sub_self, mul_zero]
    have hΦ_fψ := hKj (f * ψ) hfψ_norm hfψ_zero
    have hdiff_norm : ‖u - (f * ψ).toBoundedContinuousFunction‖ ≤ η' :=
      (BoundedContinuousFunction.norm_le hη'.le).mpr fun x ↦ by
        rw [Real.norm_eq_abs]; change |u x - (f * ψ) x| ≤ η'
        by_cases hx : x ∈ Metric.thickening (1 / (4 * ((j : ℝ) + 1))) Kj
        · have hu0 := hu_zero x (h_thick_sub hx)
          rw [hu0, zero_sub, BoundedLipschitzMap.mul_apply, abs_neg, abs_mul,
            abs_of_nonneg (hψ_mem x).1]
          exact (mul_le_mul (by simpa [hu0] using (huf x).le) (hψ_mem x).2 (hψ_mem x).1
            hη'.le).trans_eq (mul_one _)
        · have hrj2 : rj + rj ≤ 1 / (4 * ((j : ℝ) + 1)) := by
            simp only [rj]; field_simp; norm_num
          have hx' : x ∉ Metric.thickening rj (Metric.thickening rj Kj) := fun h ↦ hx
            (Metric.thickening_mono hrj2 Kj (Metric.thickening_thickening_subset rj rj Kj h))
          have hψ1 : ψ x = 1 := by
            rw [BoundedLipschitzMap.sub_apply, BoundedLipschitzMap.one_apply,
              BoundedLipschitzMap.thickenedIndicator_apply,
              thickenedIndicator_zero (by positivity : 0 < rj) (Metric.thickening rj Kj) hx',
              NNReal.coe_zero, sub_zero]
          rw [BoundedLipschitzMap.mul_apply, hψ1, mul_one]; exact (huf x).le
    have hΦ_diff :
        |ubLim μseq u - ubLim μseq (f * ψ).toBoundedContinuousFunction| ≤ R * η' := by
      rw [← ubLim_sub hR hμ_tv hμ_cauchy hu_uc (f * ψ).uniformContinuous]
      exact (abs_ubLim_le hR hμ_tv hμ_cauchy (hu_uc.sub (f * ψ).uniformContinuous)).trans
        (mul_le_mul_of_nonneg_left hdiff_norm hR.le)
    have hRη : R * η' ≤ η :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le).trans
        ((mul_le_mul_of_nonneg_right (by linarith : R ≤ R + 1) (by positivity)).trans_eq
          (by field_simp))
    have hΦ_fψ' : |ubLim μseq (f * ψ).toBoundedContinuousFunction| ≤ ε j / 2 := hΦ_fψ
    linarith [abs_sub_abs_le_abs_sub (ubLim μseq u)
        (ubLim μseq (f * ψ).toBoundedContinuousFunction), half_le_self (hε j).le]
  choose F hF using hcell
  let B : ℕ → Set S := fun j ↦ ⋃ y ∈ F j, Metric.closedBall y (1 / (2 * ((j : ℝ) + 1)))
  let C : ℕ → Set S := fun j ↦ ⋃ y ∈ F j, Metric.closedBall y (1 / ((j : ℝ) + 1))
  have hC_closed : ∀ j, IsClosed (C j) := fun j ↦
    (F j).finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  let K : Set S := ⋂ j : ℕ, C j
  have hKc : IsCompact K := by
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨Metric.totallyBounded_iff.mpr fun r hr ↦ ?_, (isClosed_iInter hC_closed).isComplete⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hr)
    refine ⟨F j, (F j).finite_toSet, fun x hx ↦ ?_⟩
    obtain ⟨y, hyF, hyx⟩ := mem_iUnion₂.mp (mem_iInter.mp hx j)
    exact mem_iUnion₂.mpr ⟨y, hyF, Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hyx])⟩
  let χ : ℕ → BoundedLipschitzMap S ℝ := fun j ↦
    BoundedLipschitzMap.thickenedIndicator (by positivity : 0 < 1 / (2 * ((j : ℝ) + 1))) (B j)
  refine ⟨K, hKc, fun U hUo hKU h hh_uc hh_norm hh_zero ↦ ?_⟩
  have hfin : ∃ M : ℕ, (⋂ (j : ℕ) (_ : j < M), C j) ⊆ U := by
    by_contra hno; simp only [not_exists, not_subset] at hno
    choose x hx_int hxU using hno
    let ℱ : Ultrafilter S := Ultrafilter.of (Filter.map x atTop)
    have hC_mem : ∀ j, C j ∈ ℱ := fun j ↦ Ultrafilter.of_le _ (Filter.mem_map.mpr
      (eventually_atTop.mpr ⟨j + 1, fun M hM ↦ mem_iInter₂.mp (hx_int M) j hM⟩))
    have hU_mem : Uᶜ ∈ ℱ := Ultrafilter.of_le _ (Filter.mem_map.mpr (Eventually.of_forall hxU))
    have hℱ_cauchy : Cauchy (ℱ : Filter S) := by
      rw [Metric.cauchy_iff]; refine ⟨ℱ.neBot, fun r hr ↦ ?_⟩
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hr)
      obtain ⟨y, _, hy_mem⟩ := (Ultrafilter.finite_biUnion_mem_iff (F j).finite_toSet).mp (hC_mem j)
      exact ⟨Metric.closedBall y (1 / ((j : ℝ) + 1)), hy_mem, fun a ha b hb ↦ by
        calc dist a b ≤ dist a y + dist y b := dist_triangle a y b
          _ = dist a y + dist b y := by rw [dist_comm y b]
          _ ≤ 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) :=
              add_le_add (Metric.mem_closedBall.mp ha) (Metric.mem_closedBall.mp hb)
          _ < r := by linarith⟩
    obtain ⟨x_star, hx_star⟩ := CompleteSpace.complete hℱ_cauchy
    exact hUo.isClosed_compl.mem_of_tendsto hx_star hU_mem
      (hKU (mem_iInter.mpr fun j ↦ (hC_closed j).mem_of_tendsto hx_star (hC_mem j)))
  obtain ⟨M, hM⟩ := hfin
  have hχ_mem : ∀ j z, 0 ≤ χ j z ∧ χ j z ≤ 1 := fun j z ↦ ⟨NNReal.coe_nonneg _, by
    rw [BoundedLipschitzMap.thickenedIndicator_apply]
    exact mod_cast thickenedIndicator_le_one (by positivity : 0 < 1 / (2 * ((j : ℝ) + 1))) (B j) z⟩
  have h_prod_zero : ∀ z ∉ U, prodBL χ M z = 0 := fun z hzU ↦ by
    have hnot : z ∉ ⋂ (j : ℕ) (_ : j < M), C j := fun h ↦ hzU (hM h)
    simp only [mem_iInter, not_forall] at hnot
    obtain ⟨j, hjM, hjC⟩ := hnot
    refine prodBL_eq_zero_of_exists χ ⟨j, hjM, ?_⟩
    have hj_thick : z ∉ Metric.thickening (1 / (2 * ((j : ℝ) + 1))) (B j) := fun hth ↦ by
      obtain ⟨w, hwB, hzw⟩ := Metric.mem_thickening_iff.mp hth
      obtain ⟨y, hyF, hwy⟩ := mem_iUnion₂.mp hwB
      refine hjC (mem_iUnion₂.mpr ⟨y, hyF, Metric.mem_closedBall.mpr (le_of_lt ?_)⟩)
      calc dist z y ≤ dist z w + dist w y := dist_triangle z w y
        _ < 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
            linarith [Metric.mem_closedBall.mp hwy]
        _ = 1 / ((j : ℝ) + 1) := by field_simp; ring
    rw [BoundedLipschitzMap.thickenedIndicator_apply,
      thickenedIndicator_zero (by positivity : 0 < 1 / (2 * ((j : ℝ) + 1))) (B j) hj_thick]
    rfl
  let term : ℕ → S →ᵇ ℝ := fun j ↦
    (h * (prodBL χ j).toBoundedContinuousFunction) * (1 - (χ j).toBoundedContinuousFunction)
  have hterm_uc (j : ℕ) : UniformContinuous (term j) :=
    uniformContinuous_mul_bcf (uniformContinuous_mul_bcf hh_uc (prodBL χ j).uniformContinuous)
      (uniformContinuous_const.sub (χ j).uniformContinuous)
  have hh_eq : h = ∑ j ∈ Finset.range M, term j := by
    have h0 : h * (prodBL χ M).toBoundedContinuousFunction = 0 := by
      ext z; change h z * prodBL χ M z = 0
      by_cases hz : z ∈ U; · rw [hh_zero z hz, zero_mul]
      · rw [h_prod_zero z hz, mul_zero]
    simpa [h0, term] using sub_mul_prodBL_eq_sum χ h M
  have hsum_terms : ubLim μseq h = ∑ j ∈ Finset.range M, ubLim μseq (term j) := by
    rw [show ubLim μseq ⇑h = ubLim μseq ⇑(∑ j ∈ Finset.range M, term j) by simp only [ubLim, hh_eq]]
    exact ubLim_sum hR hμ_tv hμ_cauchy (Finset.range M) term fun j _ ↦ hterm_uc j
  rw [hsum_terms]
  have hterm_le : ∀ j ∈ Finset.range M, |ubLim μseq (term j)| ≤ ε j := fun j _ ↦
    hF j (term j) (hterm_uc j) ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
      have htz : term j z = h z * prodBL χ j z * (1 - χ j z) := rfl
      rw [htz, Real.norm_eq_abs, abs_mul, abs_mul]
      have hp := prodBL_mem_Icc χ hχ_mem j z; have hχ := hχ_mem j z
      rw [abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr hχ.2)]
      have h12 : |h z| * prodBL χ j z ≤ 1 :=
        (mul_le_mul ((bcf_abs_le h z).trans hh_norm) hp.2 hp.1 zero_le_one).trans_eq (mul_one _)
      exact (mul_le_mul h12 (sub_le_self _ hχ.1) (sub_nonneg.mpr hχ.2)
        zero_le_one).trans_eq (mul_one _))
      fun z hzB ↦ by
        have htz : term j z = h z * prodBL χ j z * (1 - χ j z) := rfl
        rw [htz, BoundedLipschitzMap.thickenedIndicator_apply,
          thickenedIndicator_one (by positivity : 0 < 1 / (2 * ((j : ℝ) + 1))) (B j) hzB,
          NNReal.coe_one, sub_self, mul_zero]
  have hgeom : ∑ j ∈ Finset.range M, ε j ≤ 1 / ((n : ℝ) + 1) := by
    have hsum_le : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
      rw [show (∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1)) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
      linarith [sum_geometric_two_le M]
    calc ∑ j ∈ Finset.range M, ε j
        = (1 / ((n : ℝ) + 1)) * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp [ε]; ring
      _ ≤ (1 / ((n : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 / ((n : ℝ) + 1) := mul_one _
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_le).trans hgeom)

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_le]
    exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
  · rw [min_eq_right ha, min_eq_left hb, abs_le]
    exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
  · simp [min_eq_right ha, min_eq_right hb]

private lemma uniformContinuous_urysohnHilbertCubeMap {S : Type*} [MetricSpace S] (d : ℕ → S) :
    UniformContinuous (TopologicalSpace.urysohnHilbertCubeMap d) := by
  rw [show TopologicalSpace.urysohnHilbertCubeMap d =
      fun x n ↦ TopologicalSpace.urysohnHilbertCubeCoord d x n from
    funext (TopologicalSpace.urysohnHilbertCubeMap_def d), uniformContinuous_pi]
  intro n
  refine UniformContinuous.subtype_mk ((LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_
    ).uniformContinuous) _
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  simpa only [min_comm _ (1 : ℝ)] using
    (abs_min_sub_min_le 1 (dist x (d n)) (dist y (d n))).trans (abs_dist_sub_le x y (d n))

private lemma hilbertCube_riesz_compl_le {S : Type*} [MetricSpace S]
    {ι : S → TopologicalSpace.HilbertCube} (hι_cont : Continuous ι)
    (ψ : StrongDual ℝ C(TopologicalSpace.HilbertCube, ℝ))
    (ρ : RadonSignedMeasure TopologicalSpace.HilbertCube)
    (hρ_int : ∀ f : C(TopologicalSpace.HilbertCube, ℝ),
      ψ f = ∫ x, f x ∂ρ.toSignedMeasure.toJordanDecomposition.posPart -
            ∫ x, f x ∂ρ.toSignedMeasure.toJordanDecomposition.negPart)
    {K : Set S} (hKc : IsCompact K) {c : ℝ}
    (hψ_bd : ∀ f : C(TopologicalSpace.HilbertCube, ℝ), (∀ y, |f y| ≤ 1) →
      (∃ W : Set TopologicalSpace.HilbertCube, IsOpen W ∧ ι '' K ⊆ W ∧ ∀ y ∈ W, f y = 0) →
        |ψ f| ≤ c) :
    ρ.toSignedMeasure.toJordanDecomposition.posPart.real (ι '' K)ᶜ +
      ρ.toSignedMeasure.toJordanDecomposition.negPart.real (ι '' K)ᶜ ≤ c := by
  let ρp := ρ.toSignedMeasure.toJordanDecomposition.posPart
  let ρn := ρ.toSignedMeasure.toJordanDecomposition.negPart
  have hKc_cl : IsClosed (ι '' K) := (hKc.image hι_cont).isClosed
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let hms := ρ.toSignedMeasure.toJordanDecomposition.mutuallySingular
  let A := hms.nullSet
  have hη4 : ENNReal.ofReal (η / 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨Cp, hCp_sub, hCp_c, hCp_lt⟩ := MeasurableSet.exists_isCompact_sdiff_lt (μ := ρp)
    (hKc_cl.measurableSet.compl.inter hms.measurableSet_nullSet.compl) (measure_ne_top _ _) hη4
  obtain ⟨Cn, hCn_sub, hCn_c, hCn_lt⟩ := MeasurableSet.exists_isCompact_sdiff_lt (μ := ρn)
    (hKc_cl.measurableSet.compl.inter hms.measurableSet_nullSet) (measure_ne_top _ _) hη4
  have hCp_Kn : Disjoint Cp (ι '' K) :=
    disjoint_compl_left.mono_left (hCp_sub.trans inter_subset_left)
  have hCn_Kn : Disjoint Cn (ι '' K) :=
    disjoint_compl_left.mono_left (hCn_sub.trans inter_subset_left)
  have hCp_Cn : Disjoint Cp Cn :=
    disjoint_compl_left.mono (hCp_sub.trans inter_subset_right) (hCn_sub.trans inter_subset_right)
  obtain ⟨f₁, hf₁_zero, hf₁_one, hf₁_mem⟩ := exists_continuous_zero_one_of_isClosed
    (hKc_cl.union hCn_c.isClosed) hCp_c.isClosed
    (disjoint_union_left.mpr ⟨hCp_Kn.symm, hCp_Cn.symm⟩)
  obtain ⟨f₂, hf₂_zero, hf₂_one, hf₂_mem⟩ := exists_continuous_zero_one_of_isClosed
    (hKc_cl.union hCp_c.isClosed) hCn_c.isClosed (disjoint_union_left.mpr ⟨hCn_Kn.symm, hCp_Cn⟩)
  let f : C(TopologicalSpace.HilbertCube, ℝ) :=
    ⟨fun y ↦ max 0 (2 * f₁ y - 1) - max 0 (2 * f₂ y - 1),
      (continuous_const.max ((continuous_const.mul f₁.continuous).sub continuous_const)).sub
        (continuous_const.max ((continuous_const.mul f₂.continuous).sub continuous_const))⟩
  have hf_le1 : ∀ y, |f y| ≤ 1 := fun y ↦ by
    have h1 : max 0 (2 * f₁ y - 1) ≤ 1 := max_le zero_le_one (by linarith [(hf₁_mem y).2])
    have h2 : max 0 (2 * f₂ y - 1) ≤ 1 := max_le zero_le_one (by linarith [(hf₂_mem y).2])
    change |max 0 (2 * f₁ y - 1) - max 0 (2 * f₂ y - 1)| ≤ 1
    rw [abs_le]; constructor <;> linarith [le_max_left (0 : ℝ) (2 * f₁ y - 1),
      le_max_left (0 : ℝ) (2 * f₂ y - 1)]
  have hψ_val : |ψ f| ≤ c := hψ_bd f hf_le1 ⟨(f₁ ⁻¹' Iio (1 / 2)) ∩ (f₂ ⁻¹' Iio (1 / 2)),
    (isOpen_Iio.preimage f₁.continuous).inter (isOpen_Iio.preimage f₂.continuous),
    fun y hy ↦ ⟨by simp [hf₁_zero (Or.inl hy)], by simp [hf₂_zero (Or.inl hy)]⟩,
    fun y hy ↦ by
      change max 0 (2 * f₁ y - 1) - max 0 (2 * f₂ y - 1) = 0
      rw [max_eq_left (by linarith [mem_Iio.mp hy.1]), max_eq_left (by linarith [mem_Iio.mp hy.2]),
        sub_self]⟩
  have h_compl_bound : ∀ (μ : Measure TopologicalSpace.HilbertCube) [IsFiniteMeasure μ]
      (N C0 : Set TopologicalSpace.HilbertCube), μ N = 0 → C0 ⊆ (ι '' K)ᶜ ∩ Nᶜ →
      μ (((ι '' K)ᶜ ∩ Nᶜ) \ C0) ≤ ENNReal.ofReal (η / 4) → μ.real ((ι '' K)ᶜ \ C0) ≤ η / 4 := by
    intro μ _ N C0 hN0 _ hC0lt; classical
    have hle : μ ((ι '' K)ᶜ \ C0) ≤ ENNReal.ofReal (η / 4) :=
      (measure_mono (show ((ι '' K)ᶜ \ C0) ⊆ N ∪ (((ι '' K)ᶜ ∩ Nᶜ) \ C0) from fun y hy ↦
        if hyN : y ∈ N then Or.inl hyN else Or.inr ⟨⟨hy.1, hyN⟩, hy.2⟩)).trans
        ((measure_union_le _ _).trans (by rw [hN0, zero_add]; exact hC0lt))
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hρp_compl := h_compl_bound ρp A Cp hms.measure_nullSet hCp_sub hCp_lt.le
  have hρn_compl := h_compl_bound ρn Aᶜ Cn hms.measure_compl_nullSet
    (by simpa only [compl_compl] using hCn_sub) (by simpa only [compl_compl] using hCn_lt.le)
  have h_piece (μ : Measure TopologicalSpace.HilbertCube) [IsFiniteMeasure μ]
      (C0 : Set TopologicalSpace.HilbertCube) (hC0m : MeasurableSet C0) (hC0sub : C0 ⊆ (ι '' K)ᶜ)
      (v : ℝ) (hfv : ∀ y ∈ C0, f y = v) (hrem_bd : μ.real ((ι '' K)ᶜ \ C0) ≤ η / 4) :
      v * μ.real C0 - η / 4 ≤ ∫ y, f y ∂μ ∧ ∫ y, f y ∂μ ≤ v * μ.real C0 + η / 4 := by
    have hfint := integrable_of_abs_le μ f.continuous.aestronglyMeasurable hf_le1
    have hf0 : ∀ y ∈ ι '' K, f y = 0 := fun y hy ↦ by
      change max 0 (2 * f₁ y - 1) - max 0 (2 * f₂ y - 1) = 0
      rw [hf₁_zero (Or.inl hy), hf₂_zero (Or.inl hy)]; norm_num
    have heq : ∫ y, f y ∂μ = v * μ.real C0 + ∫ y in (ι '' K)ᶜ \ C0, f y ∂μ := by
      rw [← integral_add_compl hKc_cl.measurableSet hfint,
        setIntegral_eq_zero_of_forall_eq_zero hf0, zero_add,
        ← integral_add_compl hC0m hfint.integrableOn, Measure.restrict_restrict hC0m,
        inter_eq_self_of_subset_left hC0sub, Measure.restrict_restrict hC0m.compl,
        show C0ᶜ ∩ (ι '' K)ᶜ = (ι '' K)ᶜ \ C0 by ext y; simp [and_comm],
        setIntegral_congr_fun hC0m hfv, setIntegral_const, smul_eq_mul, mul_comm]
    have hrem : |∫ y in (ι '' K)ᶜ \ C0, f y ∂μ| ≤ η / 4 := by
      calc |∫ y in (ι '' K)ᶜ \ C0, f y ∂μ|
          ≤ ∫ y in (ι '' K)ᶜ \ C0, |f y| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm ⇑f
        _ ≤ ∫ _ in (ι '' K)ᶜ \ C0, (1 : ℝ) ∂μ := integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ abs_nonneg _) integrableOn_const
            (Eventually.of_forall hf_le1)
        _ = μ.real ((ι '' K)ᶜ \ C0) := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ η / 4 := hrem_bd
    rw [heq]; obtain ⟨hlo, hhi⟩ := abs_le.mp hrem; exact ⟨by linarith, by linarith⟩
  have hp_bd := h_piece ρp Cp hCp_c.measurableSet (hCp_sub.trans inter_subset_left) 1
    (fun y hy ↦ by
      change max 0 (2 * f₁ y - 1) - max 0 (2 * f₂ y - 1) = 1
      rw [hf₁_one hy, hf₂_zero (Or.inr hy)]; norm_num) hρp_compl
  have hn_bd := h_piece ρn Cn hCn_c.measurableSet (hCn_sub.trans inter_subset_left) (-1)
    (fun y hy ↦ by
      change max 0 (2 * f₁ y - 1) - max 0 (2 * f₂ y - 1) = -1
      rw [hf₁_zero (Or.inr hy), hf₂_one hy]; norm_num) hρn_compl
  have hp_tot : ρp.real (ι '' K)ᶜ = ρp.real Cp + ρp.real ((ι '' K)ᶜ \ Cp) := by
    conv_lhs => rw [← union_sdiff_cancel (hCp_sub.trans inter_subset_left)]
    exact measureReal_union disjoint_sdiff_self_right
      (hKc_cl.measurableSet.compl.diff hCp_c.measurableSet)
  have hn_tot : ρn.real (ι '' K)ᶜ = ρn.real Cn + ρn.real ((ι '' K)ᶜ \ Cn) := by
    conv_lhs => rw [← union_sdiff_cancel (hCn_sub.trans inter_subset_left)]
    exact measureReal_union disjoint_sdiff_self_right
      (hKc_cl.measurableSet.compl.diff hCn_c.measurableSet)
  have hψ_eq := hρ_int f; linarith [(le_abs_self (ψ f)).trans hψ_val]

private def hilbertCubePartialInv {S : Type*} [Nonempty S]
    (ι : S → TopologicalSpace.HilbertCube) (K : ℕ → Set S)
    (y : TopologicalSpace.HilbertCube) : S := by
  classical exact if h : ∃ n x, x ∈ K n ∧ ι x = y then h.choose_spec.choose
    else Classical.arbitrary S

private lemma hilbertCubePartialInv_apply {S : Type*} [Nonempty S]
    {ι : S → TopologicalSpace.HilbertCube} (hι_inj : Function.Injective ι) (K : ℕ → Set S)
    {n : ℕ} {x : S} (hx : x ∈ K n) : hilbertCubePartialInv ι K (ι x) = x := by
  classical rw [hilbertCubePartialInv]; split_ifs with h
  · exact hι_inj h.choose_spec.choose_spec.2
  · exact absurd ⟨n, x, hx, rfl⟩ h

private lemma hilbertCubePartialInv_measurable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [Nonempty S] {ι : S → TopologicalSpace.HilbertCube} (hι_cont : Continuous ι)
    (hι_inj : Function.Injective ι) (K : ℕ → Set S) (hKc : ∀ n, IsCompact (K n)) :
    Measurable (hilbertCubePartialInv ι K) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  let Y_inf : Set TopologicalSpace.HilbertCube := ⋃ n : ℕ, ι '' K n
  have hY_meas : MeasurableSet Y_inf :=
    MeasurableSet.iUnion fun n ↦ ((hKc n).image hι_cont).isClosed.measurableSet
  have heq : hilbertCubePartialInv ι K ⁻¹' U =
      (⋃ n : ℕ, (ι '' K n) \ ι '' (K n \ U)) ∪ (hilbertCubePartialInv ι K ⁻¹' U ∩ Y_infᶜ) := by
    ext y
    simp only [mem_preimage, mem_union, mem_iUnion, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    by_cases hy : y ∈ Y_inf
    · refine ⟨fun hyU ↦ Or.inl ?_, ?_⟩
      · obtain ⟨n, x, hxK, rfl⟩ := mem_iUnion.mp hy
        exact ⟨n, ⟨x, hxK, rfl⟩, fun ⟨x', hx', hxx'⟩ ↦ by
          obtain rfl := hι_inj hxx'
          exact hx'.2 (by simpa [hilbertCubePartialInv_apply hι_inj K hxK] using hyU)⟩
      · rintro (⟨n, ⟨x, hxK, rfl⟩, hnot⟩ | ⟨_, hnot⟩)
        · rw [hilbertCubePartialInv_apply hι_inj K hxK]
          exact by_contra fun hxU ↦ hnot ⟨x, ⟨hxK, hxU⟩, rfl⟩
        · exact absurd hy hnot
    · refine ⟨fun hyU ↦ Or.inr ⟨hyU, hy⟩, ?_⟩
      rintro (⟨n, hmem, _⟩ | ⟨hyU, _⟩)
      · exact absurd (mem_iUnion.mpr ⟨n, hmem⟩) hy
      · exact hyU
  rw [heq]
  refine (MeasurableSet.iUnion fun n ↦ (((hKc n).image hι_cont).isClosed.measurableSet).diff
    ((((hKc n).diff hU).image hι_cont).isClosed.measurableSet)).union ?_
  have hval (y : TopologicalSpace.HilbertCube) (hy : y ∈ Y_infᶜ) :
      hilbertCubePartialInv ι K y = Classical.arbitrary S := by
    classical rw [hilbertCubePartialInv]; split_ifs with h
    · obtain ⟨n, x, hxK, rfl⟩ := h
      exact absurd (mem_iUnion.mpr ⟨n, ⟨x, hxK, rfl⟩⟩ : ι x ∈ Y_inf) hy
    · rfl
  by_cases h0 : Classical.arbitrary S ∈ U
  · rw [show hilbertCubePartialInv ι K ⁻¹' U ∩ Y_infᶜ = Y_infᶜ from by
      ext y; exact ⟨fun h ↦ h.2, fun hy ↦ ⟨by simpa [hval y hy] using h0, hy⟩⟩]; exact hY_meas.compl
  · rw [show hilbertCubePartialInv ι K ⁻¹' U ∩ Y_infᶜ = ∅ from by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hyU hy; rw [hval y hy] at hyU; exact h0 hyU]; exact MeasurableSet.empty

private lemma hilbertCube_limit_integral_eq {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [Nonempty S]
    {μseq : ℕ → FortetMourierMeasure S} {R : ℝ} (hR : 0 < R) (hμ_tv : ∀ n, (μseq n).tvNorm ≤ R)
    (hμ_cauchy : CauchySeq μseq) {ι : S → TopologicalSpace.HilbertCube} (hι_cont : Continuous ι)
    (hι_inj : Function.Injective ι) (hι_uc : UniformContinuous ι)
    (ψ : StrongDual ℝ C(TopologicalSpace.HilbertCube, ℝ))
    (hψ_eq : ∀ f : C(TopologicalSpace.HilbertCube, ℝ),
      ψ f = ubLim μseq ((BoundedContinuousFunction.mkOfCompact f).compContinuous ⟨ι, hι_cont⟩))
    (ρ : RadonSignedMeasure TopologicalSpace.HilbertCube)
    (hρ_int : ∀ f : C(TopologicalSpace.HilbertCube, ℝ),
      ψ f = ∫ x, f x ∂ρ.toSignedMeasure.toJordanDecomposition.posPart -
            ∫ x, f x ∂ρ.toSignedMeasure.toJordanDecomposition.negPart)
    (K : ℕ → Set S) (hKc : ∀ n, IsCompact (K n))
    (hK_bound : ∀ n, ∀ U : Set S, IsOpen U → K n ⊆ U → ∀ h : S →ᵇ ℝ, UniformContinuous h →
      ‖h‖ ≤ 1 → (∀ x ∈ U, h x = 0) → |ubLim μseq h| ≤ 1 / ((n : ℝ) + 1))
    (hρ_compl : ∀ n,
      ρ.toSignedMeasure.toJordanDecomposition.posPart.real (ι '' K n)ᶜ +
        ρ.toSignedMeasure.toJordanDecomposition.negPart.real (ι '' K n)ᶜ ≤ 1 / ((n : ℝ) + 1))
    (g : S →ᵇ ℝ) (hg_uc : UniformContinuous g) :
    (FortetMourierMeasure.ofMeasure
        (ρ.toSignedMeasure.toJordanDecomposition.posPart.map (hilbertCubePartialInv ι K)) -
      FortetMourierMeasure.ofMeasure
        (ρ.toSignedMeasure.toJordanDecomposition.negPart.map (hilbertCubePartialInv ι K))
      ).integral g = ubLim μseq g := by
  let inv' := hilbertCubePartialInv ι K
  let ρp := ρ.toSignedMeasure.toJordanDecomposition.posPart
  let ρn := ρ.toSignedMeasure.toJordanDecomposition.negPart
  let μ_star : FortetMourierMeasure S :=
    FortetMourierMeasure.ofMeasure (ρp.map inv') - FortetMourierMeasure.ofMeasure (ρn.map inv')
  change μ_star.integral g = ubLim μseq g
  have hinv'_meas : Measurable inv' := hilbertCubePartialInv_measurable hι_cont hι_inj K hKc
  let pull : C(TopologicalSpace.HilbertCube, ℝ) → S →ᵇ ℝ := fun f ↦
    (BoundedContinuousFunction.mkOfCompact f).compContinuous ⟨ι, hι_cont⟩
  have hpull_uc (f : C(TopologicalSpace.HilbertCube, ℝ)) : UniformContinuous (pull f) :=
    (CompactSpace.uniformContinuous_of_continuous f.continuous).comp hι_uc
  have hpull_norm (f : C(TopologicalSpace.HilbertCube, ℝ)) : ‖pull f‖ ≤ ‖f‖ :=
    (BoundedContinuousFunction.norm_compContinuous_le _ _).trans_eq
      (BoundedContinuousFunction.norm_mkOfCompact f)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : 0 < 4 * ‖g‖ + 2))
  let gK : C(↑(ι '' K n), ℝ) := ⟨fun y ↦ g (inv' y.1), by
    rw [continuous_iff_isClosed]; intro F hF
    have hcl : IsClosed (ι '' (K n ∩ g ⁻¹' F)) :=
      (((hKc n).inter_right (hF.preimage g.continuous)).image hι_cont).isClosed
    rw [show (fun y : ↑(ι '' K n) ↦ g (inv' y.1)) ⁻¹' F =
        Subtype.val ⁻¹' (ι '' (K n ∩ g ⁻¹' F)) from by
      ext ⟨y, hy⟩; simp only [mem_preimage, mem_image, mem_inter_iff]
      exact ⟨fun hyF ↦ let ⟨x, hxK, hx⟩ := hy; ⟨x, ⟨hxK, by
        simpa [inv', ← hx, hilbertCubePartialInv_apply hι_inj K hxK] using hyF⟩, hx⟩,
        fun ⟨x, ⟨hxK, hxF⟩, hxy⟩ ↦ by
          subst hxy; simpa [inv', hilbertCubePartialInv_apply hι_inj K hxK] using hxF⟩]
    exact hcl.preimage continuous_subtype_val⟩
  obtain ⟨f, hf_mem, hf_rest⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed gK
    (fun y ↦ Set.mem_Icc.mpr (abs_le.mp (bcf_abs_le g (inv' y.1))))
    ⟨0, by simp⟩ ((hKc n).image hι_cont).isClosed
  have hf_le : ∀ y, |f y| ≤ ‖g‖ := fun y ↦ abs_le.mpr (hf_mem y)
  have hf_eq : ∀ x ∈ K n, f (ι x) = g x := fun x hxK ↦ by
    simpa [gK, inv', hilbertCubePartialInv_apply hι_inj K hxK] using
      congrArg (fun φ : C(↑(ι '' K n), ℝ) ↦ φ ⟨ι x, ⟨x, hxK, rfl⟩⟩) hf_rest
  let h : S →ᵇ ℝ := g - pull f
  have hh_uc : UniformContinuous h := hg_uc.sub (hpull_uc f)
  have hf_norm : ‖f‖ ≤ ‖g‖ := (ContinuousMap.norm_le f (norm_nonneg g)).mpr fun y ↦ by
    simpa [Real.norm_eq_abs] using hf_le y
  have hh_norm : ‖h‖ ≤ 2 * ‖g‖ :=
    (norm_sub_le g (pull f)).trans (by linarith [hpull_norm f, hf_norm])
  have hΦ_diff : |ubLim μseq g - ψ f| ≤ (2 * ‖g‖ + 1) / ((n : ℝ) + 1) := by
    rw [hψ_eq f, (ubLim_sub hR hμ_tv hμ_cauchy hg_uc (hpull_uc f)).symm]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let η' : ℝ := η / (R + 1)
    have hη' : 0 < η' := by positivity
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hh_uc η' hη'
    let U₀ : Set S := Metric.thickening (δ / 4) (K n)
    have hrU : 0 < δ / 4 := div_pos hδ zero_lt_four
    let χ : BoundedLipschitzMap S ℝ := BoundedLipschitzMap.thickenedIndicator hrU U₀
    have hχ_mem (x : S) : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨NNReal.coe_nonneg _, by
      dsimp only [χ]
      rw [BoundedLipschitzMap.thickenedIndicator_apply]
      exact mod_cast thickenedIndicator_le_one hrU U₀ x⟩
    let h_small : S →ᵇ ℝ := h * χ.toBoundedContinuousFunction
    let h_big : S →ᵇ ℝ := h * (1 - χ.toBoundedContinuousFunction)
    have h_small_uc : UniformContinuous h_small :=
      uniformContinuous_mul_bcf hh_uc χ.uniformContinuous
    have h_big_uc : UniformContinuous h_big :=
      uniformContinuous_mul_bcf hh_uc (uniformContinuous_const.sub χ.uniformContinuous)
    have h_small_norm : ‖h_small‖ ≤ η' :=
      (BoundedContinuousFunction.norm_le hη'.le).mpr fun x ↦ by
        change |h x * χ x| ≤ η'; rw [abs_mul, abs_of_nonneg (hχ_mem x).1]
        by_cases hx : x ∈ Metric.thickening δ (K n)
        · obtain ⟨y, hyK, hxy⟩ := Metric.mem_thickening_iff.mp hx
          have hy0 : h y = 0 := by change g y - f (ι y) = 0; rw [hf_eq y hyK, sub_self]
          have hxy' : |h x| ≤ η' := by
            simpa [Real.dist_eq, hy0] using (hδ_uc hxy).le
          exact (mul_le_mul hxy' (hχ_mem x).2 (hχ_mem x).1 hη'.le).trans_eq (mul_one _)
        · have hx' : x ∉ Metric.thickening (δ / 4) U₀ := fun hmem ↦ hx
            (Metric.thickening_mono (by linarith) (K n)
              (Metric.thickening_thickening_subset (δ / 4) (δ / 4) (K n) hmem))
          have hχ0 : χ x = 0 := by
            dsimp only [χ]
            rw [BoundedLipschitzMap.thickenedIndicator_apply,
              thickenedIndicator_zero hrU U₀ hx', NNReal.coe_zero]
          rw [hχ0, mul_zero]; exact hη'.le
    have h_big_norm : ‖h_big‖ ≤ 2 * ‖g‖ + 1 :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ by
        change |h x * (1 - χ x)| ≤ 2 * ‖g‖ + 1
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_mem x).2)]
        exact (mul_le_mul ((bcf_abs_le h x).trans (hh_norm.trans (by linarith)))
          (sub_le_self _ (hχ_mem x).1) (sub_nonneg.mpr (hχ_mem x).2)
          (by positivity)).trans_eq (mul_one _)
    have h_big_bd : |ubLim μseq h_big| ≤ (2 * ‖g‖ + 1) / ((n : ℝ) + 1) := by
      have hb := hK_bound n U₀ Metric.isOpen_thickening
        (Metric.self_subset_thickening hrU (K n))
        ((2 * ‖g‖ + 1)⁻¹ • h_big) (h_big_uc.const_smul _) (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
          exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using h_big_norm))
        fun x hxU ↦ by
          change (2 * ‖g‖ + 1)⁻¹ * (h x * (1 - χ x)) = 0
          have hχ1 : χ x = 1 := by
            dsimp only [χ]
            rw [BoundedLipschitzMap.thickenedIndicator_apply,
              thickenedIndicator_one hrU U₀ hxU, NNReal.coe_one]
          rw [hχ1, sub_self, mul_zero, mul_zero]
      rw [ubLim_smul hR hμ_tv hμ_cauchy _ h_big_uc, abs_mul, abs_inv, abs_of_pos (by positivity),
        inv_mul_le_iff₀ (by positivity)] at hb
      linarith [show (2 * ‖g‖ + 1) * (1 / ((n : ℝ) + 1)) = (2 * ‖g‖ + 1) / ((n : ℝ) + 1) by ring]
    have h_small_bd : |ubLim μseq h_small| ≤ η :=
      (abs_ubLim_le hR hμ_tv hμ_cauchy h_small_uc).trans
        ((mul_le_mul_of_nonneg_left h_small_norm hR.le).trans
          ((mul_le_mul_of_nonneg_right (by linarith : R ≤ R + 1) (by positivity)).trans_eq
            (by simp only [η']; field_simp)))
    rw [show g - pull f = h_big + h_small from by
        ext x; change h x = h x * (1 - χ x) + h x * χ x; ring,
      ubLim_add hR hμ_tv hμ_cauchy h_big_uc h_small_uc]
    exact (abs_add_le _ _).trans (by linarith)
  have hμ_diff : |μ_star.integral g - ψ f| ≤ 2 * ‖g‖ / ((n : ℝ) + 1) := by
    have hmg : μ_star.integral g = ∫ y, g (inv' y) ∂ρp - ∫ y, g (inv' y) ∂ρn := by
      rw [FortetMourierMeasure.integral_sub g.continuous.measurable ⟨‖g‖, bcf_abs_le g⟩,
        FortetMourierMeasure.integral_ofMeasure, FortetMourierMeasure.integral_ofMeasure,
        MeasureTheory.integral_map hinv'_meas.aemeasurable g.continuous.aestronglyMeasurable,
        MeasureTheory.integral_map hinv'_meas.aemeasurable g.continuous.aestronglyMeasurable]
    have hint_gp := integrable_of_abs_le ρp
      (g.continuous.measurable.comp hinv'_meas).aestronglyMeasurable fun y ↦ bcf_abs_le g _
    have hint_gn := integrable_of_abs_le ρn
      (g.continuous.measurable.comp hinv'_meas).aestronglyMeasurable fun y ↦ bcf_abs_le g _
    have hint_fp := integrable_of_abs_le ρp f.continuous.aestronglyMeasurable hf_le
    have hint_fn := integrable_of_abs_le ρn f.continuous.aestronglyMeasurable hf_le
    have hKn_cl : IsClosed (ι '' K n) := ((hKc n).image hι_cont).isClosed
    have hzero : ∀ y ∈ ι '' K n, g (inv' y) - f y = 0 := by
      rintro y ⟨x, hxK, rfl⟩
      rw [show inv' (ι x) = x from hilbertCubePartialInv_apply hι_inj K hxK, hf_eq x hxK, sub_self]
    have hbd (y : TopologicalSpace.HilbertCube) : |g (inv' y) - f y| ≤ 2 * ‖g‖ :=
      (abs_sub _ _).trans (by linarith [bcf_abs_le g (inv' y), hf_le y])
    have hp := abs_integral_compl_le_of_eqOn_zero ρp hKn_cl.measurableSet (hint_gp.sub hint_fp)
      hzero hbd
    have hn := abs_integral_compl_le_of_eqOn_zero ρn hKn_cl.measurableSet (hint_gn.sub hint_fn)
      hzero hbd
    rw [hmg, hρ_int f, show (∫ y, g (inv' y) ∂ρp - ∫ y, g (inv' y) ∂ρn) -
        (∫ y, f y ∂ρp - ∫ y, f y ∂ρn) =
        (∫ y, (⇑g ∘ inv' - ⇑f) y ∂ρp) - (∫ y, (⇑g ∘ inv' - ⇑f) y ∂ρn) by
      change (∫ y, (⇑g ∘ inv') y ∂ρp - ∫ y, (⇑g ∘ inv') y ∂ρn) -
          (∫ y, f y ∂ρp - ∫ y, f y ∂ρn) =
        (∫ y, (⇑g ∘ inv') y - f y ∂ρp) - (∫ y, (⇑g ∘ inv') y - f y ∂ρn)
      rw [integral_sub hint_gp hint_fp, integral_sub hint_gn hint_fn]; ring]
    exact (abs_sub _ _).trans ((add_le_add hp hn).trans (by
      calc 2 * ‖g‖ * ρp.real (ι '' K n)ᶜ + 2 * ‖g‖ * ρn.real (ι '' K n)ᶜ
          = 2 * ‖g‖ * (ρp.real (ι '' K n)ᶜ + ρn.real (ι '' K n)ᶜ) := by ring
        _ ≤ 2 * ‖g‖ * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hρ_compl n) (by positivity)
        _ = 2 * ‖g‖ / ((n : ℝ) + 1) := by ring))
  rw [Real.dist_eq]
  have hlt : |μ_star.integral g - ubLim μseq g| < ε := calc
    |μ_star.integral g - ubLim μseq g| ≤ |μ_star.integral g - ψ f| + |ubLim μseq g - ψ f| := by
        rw [show μ_star.integral g - ubLim μseq g =
          (μ_star.integral g - ψ f) - (ubLim μseq g - ψ f) by ring]; exact abs_sub _ _
      _ ≤ 2 * ‖g‖ / ((n : ℝ) + 1) + (2 * ‖g‖ + 1) / ((n : ℝ) + 1) := add_le_add hμ_diff hΦ_diff
      _ = (4 * ‖g‖ + 1) / ((n : ℝ) + 1) := by ring
      _ ≤ (4 * ‖g‖ + 2) * (1 / ((n : ℝ) + 1)) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (4 * ‖g‖ + 2) * (ε / (4 * ‖g‖ + 2)) := mul_lt_mul_of_pos_left hn (by positivity)
      _ = ε := by field_simp
  exact hlt.le

private lemma isComplete_tvBall_pos_nonempty (S : Type*) [MetricSpace S] [CompleteSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [Nonempty S] {R : ℝ} (hR : 0 < R) :
    IsComplete {μ : FortetMourierMeasure S | μ.tvNorm ≤ R} := by
  rw [← completeSpace_coe_iff_isComplete]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let μseq : ℕ → FortetMourierMeasure S := fun n ↦ (u n : FortetMourierMeasure S)
  have hμ_tv : ∀ n, (μseq n).tvNorm ≤ R := fun n ↦ (u n).2
  have hμ_cauchy : CauchySeq μseq := Metric.cauchySeq_iff.mpr fun ε hε ↦
    Metric.cauchySeq_iff.mp hu ε hε
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
  let ι := TopologicalSpace.urysohnHilbertCubeMap d
  have hι_cont : Continuous ι := TopologicalSpace.continuous_urysohnHilbertCubeMap d
  have hι_inj : Function.Injective ι := TopologicalSpace.injective_urysohnHilbertCubeMap hd
  have hι_uc : UniformContinuous ι := uniformContinuous_urysohnHilbertCubeMap d
  let pull : C(TopologicalSpace.HilbertCube, ℝ) → S →ᵇ ℝ := fun f ↦
    (BoundedContinuousFunction.mkOfCompact f).compContinuous ⟨ι, hι_cont⟩
  have hpull_uc (f : C(TopologicalSpace.HilbertCube, ℝ)) : UniformContinuous (pull f) :=
    (CompactSpace.uniformContinuous_of_continuous f.continuous).comp hι_uc
  have hpull_norm (f : C(TopologicalSpace.HilbertCube, ℝ)) : ‖pull f‖ ≤ ‖f‖ :=
    (BoundedContinuousFunction.norm_compContinuous_le _ _).trans_eq
      (BoundedContinuousFunction.norm_mkOfCompact f)
  let ψ : StrongDual ℝ C(TopologicalSpace.HilbertCube, ℝ) := LinearMap.mkContinuous
    { toFun := fun f ↦ ubLim μseq (pull f)
      map_add' := fun f₁ f₂ ↦ by
        rw [show pull (f₁ + f₂) = pull f₁ + pull f₂ from by ext x; rfl]
        exact ubLim_add hR hμ_tv hμ_cauchy (hpull_uc f₁) (hpull_uc f₂)
      map_smul' := fun c f ↦ by
        rw [show pull (c • f) = c • pull f from by ext x; rfl, RingHom.id_apply, smul_eq_mul]
        exact ubLim_smul hR hμ_tv hμ_cauchy c (hpull_uc f) }
    R fun f ↦ (abs_ubLim_le hR hμ_tv hμ_cauchy (hpull_uc f)).trans
      (mul_le_mul_of_nonneg_left (hpull_norm f) hR.le)
  obtain ⟨ρ, hρ_norm, hρ_int⟩ := signedRieszMarkov_hilbertCube ψ
  let ρp := ρ.toSignedMeasure.toJordanDecomposition.posPart
  let ρn := ρ.toSignedMeasure.toJordanDecomposition.negPart
  have hρ_tv : ρp.real Set.univ + ρn.real Set.univ ≤ R := by
    have hrad : (FortetMourierMeasure.ofRadonSignedMeasure ρ).tvNorm = ‖ρ‖ := by
      rw [← FortetMourierMeasure.norm_toRadonSignedMeasure,
        FortetMourierMeasure.toRadonSignedMeasure_ofRadonSignedMeasure]
    rw [FortetMourierMeasure.tvNorm_eq_posPart_add_negPart, FortetMourierMeasure.posPart_def,
      FortetMourierMeasure.negPart_def, FortetMourierMeasure.ofMeasure_apply MeasurableSet.univ,
      FortetMourierMeasure.ofMeasure_apply MeasurableSet.univ] at hrad
    change ρp.real Set.univ + ρn.real Set.univ = ‖ρ‖ at hrad
    have hψ_norm : ‖ψ‖ ≤ R := LinearMap.mkContinuous_norm_le _ hR.le _
    linarith [hrad, hρ_norm, hψ_norm]
  choose K hKc hK_bound using fun n : ℕ ↦ ubLim_exists_compact_nhds_bound hR hμ_tv hμ_cauchy n
  have hρ_compl (n : ℕ) : ρp.real (ι '' K n)ᶜ + ρn.real (ι '' K n)ᶜ ≤ 1 / ((n : ℝ) + 1) :=
    hilbertCube_riesz_compl_le hι_cont ψ ρ hρ_int (hKc n) fun f hf1 ⟨W, hWo, hKW, hfW⟩ ↦
      hK_bound n (ι ⁻¹' W) (hWo.preimage hι_cont) (fun x hx ↦ hKW ⟨x, hx, rfl⟩)
        (pull f) (hpull_uc f) ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
          rw [Real.norm_eq_abs]; exact hf1 (ι x)) (fun x hx ↦ hfW (ι x) hx)
  let inv' := hilbertCubePartialInv ι K
  have hinv'_meas : Measurable inv' := hilbertCubePartialInv_measurable hι_cont hι_inj K hKc
  let μ_star : FortetMourierMeasure S :=
    FortetMourierMeasure.ofMeasure (ρp.map inv') - FortetMourierMeasure.ofMeasure (ρn.map inv')
  have hμ_star_tv : μ_star.tvNorm ≤ R := by
    rw [show μ_star = FortetMourierMeasure.ofMeasure (ρp.map inv') +
        -FortetMourierMeasure.ofMeasure (ρn.map inv') from sub_eq_add_neg _ _]
    refine (FortetMourierMeasure.tvNorm_add_le _ _).trans ?_
    rw [FortetMourierMeasure.tvNorm_neg, FortetMourierMeasure.tvNorm_ofMeasure,
      FortetMourierMeasure.tvNorm_ofMeasure, measureReal_def, measureReal_def,
      Measure.map_apply hinv'_meas MeasurableSet.univ,
      Measure.map_apply hinv'_meas MeasurableSet.univ]
    simpa [measureReal_def] using hρ_tv
  have hμ_star_eq (g : S →ᵇ ℝ) (hg : UniformContinuous g) : μ_star.integral g = ubLim μseq g :=
    hilbertCube_limit_integral_eq hR hμ_tv hμ_cauchy hι_cont hι_inj hι_uc ψ
      (fun _ ↦ rfl) ρ hρ_int K hKc hK_bound hρ_compl g hg
  refine ⟨⟨μ_star, hμ_star_tv⟩, tendsto_subtype_rng.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hμ_cauchy (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((FortetMourierMeasure.norm_le_iff (half_pos hε).le).mpr fun f hf ↦ ?_)
    (half_lt_self hε)
  rw [FortetMourierMeasure.integral_sub_boundedLipschitz]
  change |(μseq n).integral f - μ_star.integral f.toBoundedContinuousFunction| ≤ ε / 2
  rw [hμ_star_eq f.toBoundedContinuousFunction f.uniformContinuous]
  refine le_of_tendsto (tendsto_const_nhds.sub (tendsto_ubLim hR hμ_tv hμ_cauchy
    f.uniformContinuous)).abs (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
  change |(μseq n).integral f - (μseq m).integral f| ≤ ε / 2
  rw [← FortetMourierMeasure.integral_sub_boundedLipschitz]
  have hd : ‖μseq n - μseq m‖ < ε / 2 := by simpa [dist_eq_norm] using hN n hn m hm
  exact (FortetMourierMeasure.abs_integral_boundedLipschitz_le _ f).trans
    ((mul_le_mul hd.le hf (norm_nonneg _) (by positivity)).trans_eq (mul_one _))

/-- **Proposition 2.1 (`prop:completeness TV-ball`)**: for every real `R`, the total-variation
ball `{μ : FortetMourierMeasure S | μ.tvNorm ≤ R}` is complete in the Fortet–Mourier norm. -/
theorem isComplete_tvBall (S : Type*) [MetricSpace S] [CompleteSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (R : ℝ) :
    IsComplete {μ : FortetMourierMeasure S | μ.tvNorm ≤ R} := by
  rcases lt_trichotomy R 0 with hR | rfl | hR
  · have hemp : {μ : FortetMourierMeasure S | μ.tvNorm ≤ R} = ∅ := by
      ext μ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      linarith [FortetMourierMeasure.tvNorm_nonneg μ]
    rw [hemp]; exact isCompact_empty.isComplete
  · have hzero : {μ : FortetMourierMeasure S | μ.tvNorm ≤ (0 : ℝ)} = {0} := by
      ext μ; simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ norm_le_zero_iff.mp ((FortetMourierMeasure.norm_le_tvNorm μ).trans h),
        fun h ↦ by simp [h]⟩
    rw [hzero]; exact isCompact_singleton.isComplete
  · rcases isEmpty_or_nonempty S with hE | hNE
    · have : Subsingleton (FortetMourierMeasure S) := ⟨fun μ ν ↦
        FortetMourierMeasure.ext_of_forall_measurableSet fun s _ ↦ by
          rw [Set.eq_empty_of_isEmpty s]; change μ.toSignedMeasure ∅ = ν.toSignedMeasure ∅; simp⟩
      exact Set.subsingleton_of_subsingleton.isCompact.isComplete
    · exact isComplete_tvBall_pos_nonempty S hR

/-- Every total-variation ball `{μ : FortetMourierMeasure S | μ.tvNorm ≤ R}` is closed in the
Fortet–Mourier norm. -/
theorem isClosed_tvBall (S : Type*) [MetricSpace S] [CompleteSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (R : ℝ) :
    IsClosed {μ : FortetMourierMeasure S | μ.tvNorm ≤ R} :=
  (isComplete_tvBall S R).isClosed

end TVBallCompleteness

end Papers.arxiv_2501_18026
