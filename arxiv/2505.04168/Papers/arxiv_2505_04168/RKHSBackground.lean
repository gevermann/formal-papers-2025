module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.WeakStarMMD
public import PaperLib.MeasureTheory.OptimalTransport.CompactWassersteinExt
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# RKHS Background and Weak-* Metrization

Appendix B (`arXiv:2505.04168`, `sec:rkhs`, `main.tex:2352-2439`):
1. RKHS maximum mean discrepancy (`rkhsMMD`, `rkhsMMD_eq_iSup`, `main.tex:2359-2367`).
2. Existence of a bounded continuous PSD kernel whose RKHS MMD metrizes the weak-* topology on
   `ProbabilityMeasure V` for compact metric `V` (`exists_weakStar_bounded_rkhs`,
   `main.tex:2373-2379`).
3. Weak-* metrization of `ProbabilityMeasure (ProbabilityMeasure V)` by `W₁` built from the weak-*
   metrizing MMD (`wasserstein1_weakStar_metrizes`, `main.tex:2408-2418`).
4. Empirical MMD expectation `O(M^{-1/2})` and McDiarmid exponential concentration bounds
   (`rkhsMMD_empirical_expectation_le`, `rkhsMMD_empirical_concentration_le`,
   `main.tex:2420-2438`).
-/

public section

namespace Papers.arxiv_2505_04168

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.KernelMMD TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Topology

section RKHSAppendix

/-- Maximum mean discrepancy (MMD) distance on `ProbabilityMeasure V` induced by a
positive-semidefinite kernel `K` (`sec:rkhs` Definition, `main.tex:2359-2367`). -/
noncomputable abbrev rkhsMMD {V : Type*} [MeasurableSpace V] {K : V → V → ℝ}
    (hK : Matrix.PosSemidef K) (μ ν : ProbabilityMeasure V) : ℝ :=
  kernelMMD hK μ ν

/-- Variational RKHS unit-ball formula
`MMD_H(μ, ν) = sup_{‖f‖_H ≤ 1} |∫ f dμ - ∫ f dν|` (`sec:rkhs` Definition, `main.tex:2363-2366`).
-/
theorem rkhsMMD_eq_iSup {V : Type*} [TopologicalSpace V] [CompactSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) (μ ν : ProbabilityMeasure V) :
    let : RKHS ℝ hK.KolmogorovSpace V ℝ := hK.rkhs
    rkhsMMD hK μ ν =
      ⨆ (f : hK.KolmogorovSpace) (_ : ‖f‖ ≤ 1),
        |∫ x, f x ∂(μ : Measure V) - ∫ x, f x ∂(ν : Measure V)| :=
  kernelMMD_eq_iSup hK hKc μ ν

/-- **Weak-* Metrizing Bounded RKHS** (`sec:rkhs` Theorem, `main.tex:2373-2379`): for any compact
metric Borel space `V`, there exists a bounded jointly continuous PSD kernel `K` whose RKHS
(`hK.KolmogorovSpace`, equipped with `hK.rkhs`) induces the weak-* topology on
`ProbabilityMeasure V` via `rkhsMMD hK`. -/
theorem exists_weakStar_bounded_rkhs (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] :
    ∃ (K : V → V → ℝ) (hK : Matrix.PosSemidef K),
      Continuous (Function.uncurry K) ∧
      (∀ x, 0 ≤ K x x ∧ K x x ≤ 1) ∧
      (∀ x y, |K x y| ≤ 1) ∧
      (∃ m : MetricSpace (ProbabilityMeasure V),
        (∀ μ ν, @dist _ m.toDist μ ν = rkhsMMD hK μ ν) ∧
        m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (ProbabilityMeasure V))) ∧
      (∀ {α : Type*} {μs : α → ProbabilityMeasure V} {l : Filter α}
        {μ : ProbabilityMeasure V},
        Tendsto μs l (𝓝 μ) ↔ Tendsto (fun i ↦ rkhsMMD hK (μs i) μ) l (𝓝 0)) := by
  refine ⟨weakStarSeriesKernel V, posSemidef_weakStarSeriesKernel V,
    continuous_weakStarSeriesKernel V, fun x ↦ weakStarSeriesKernel_diag_le_one V x,
    fun x y ↦ ?_, ⟨weakStarMMDMetricSpace V, fun μ ν ↦ weakStarMMDMetricSpace_dist V μ ν,
      metricSpace_topology_eq V⟩,
    fun {_ _ _ _} ↦ tendsto_probabilityMeasure_iff_kernelMMD_tendsto_zero⟩
  have hK := posSemidef_weakStarSeriesKernel V
  have hcs := abs_real_inner_le_norm (hK.kolmogorovFeature x) (hK.kolmogorovFeature y)
  have hnx : ‖hK.kolmogorovFeature x‖ ≤ 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt ((hK.norm_kolmogorovFeature_sq x).symm ▸
      (weakStarSeriesKernel_diag_le_one V x).2)).trans_eq Real.sqrt_one
  have hny : ‖hK.kolmogorovFeature y‖ ≤ 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt ((hK.norm_kolmogorovFeature_sq y).symm ▸
      (weakStarSeriesKernel_diag_le_one V y).2)).trans_eq Real.sqrt_one
  rw [← hK.inner_kolmogorovFeature x y]
  exact hcs.trans ((mul_le_mul_of_nonneg_left hny (norm_nonneg _)).trans (by simpa using hnx))

private lemma tendsto_nhds_congr_topology {X : Type*} {m : MeasurableSpace X}
    {t₁ t₂ : TopologicalSpace X} (ht : t₁ = t₂) {h₁ : @OpensMeasurableSpace X t₁ m}
    {h₂ : @OpensMeasurableSpace X t₂ m} {Λs : ℕ → ProbabilityMeasure X}
    {Λ : ProbabilityMeasure X} :
    @Tendsto ℕ (ProbabilityMeasure X) Λs atTop
        (@nhds _ (@ProbabilityMeasure.instTopologicalSpace X m t₁ h₁) Λ) ↔
      @Tendsto ℕ (ProbabilityMeasure X) Λs atTop
        (@nhds _ (@ProbabilityMeasure.instTopologicalSpace X m t₂ h₂) Λ) := by
  subst ht; rfl

private lemma tendsto_probabilityMeasure_iff_wasserstein1 {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (Λs : ℕ → ProbabilityMeasure Y)
    (Λ : ProbabilityMeasure Y) :
    Tendsto Λs atTop (𝓝 Λ) ↔
      Tendsto (fun n ↦ (wassersteinEDist 1 (Λs n : Measure Y) (Λ : Measure Y)).toReal)
        atTop (𝓝 0) := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let νs (n : ℕ) : WassersteinSpace 1 Y :=
    WassersteinSpace.mk (Λs n) (WassersteinCompact.hasFiniteMoment_of_compactSpace 1 _)
  let ν₀ : WassersteinSpace 1 Y :=
    WassersteinSpace.mk Λ (WassersteinCompact.hasFiniteMoment_of_compactSpace 1 _)
  have hiff := WassersteinCompact.tendsto_wassersteinSpace_iff_tendsto_probabilityMeasure
    (X := Y) (l := atTop) ENNReal.one_ne_top (μs := νs) (μ := ν₀)
  simp only [νs, ν₀, WassersteinSpace.coe_mk] at hiff
  have hmet : Tendsto νs atTop (𝓝 ν₀) ↔
      Tendsto (fun n ↦ (wassersteinEDist 1 (Λs n : Measure Y) (Λ : Measure Y)).toReal)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
    simp only [Real.dist_eq, sub_zero, WassersteinSpace.dist_def, νs, ν₀,
      WassersteinSpace.coe_mk, abs_of_nonneg ENNReal.toReal_nonneg]
  exact hiff.symm.trans hmet

/-- Under the weak-* metrizing metric `weakStarMMDMetricSpace V`, `W₁` metrizes weak-* convergence
on `ProbabilityMeasure (ProbabilityMeasure V)` (`main.tex:2408-2418`). -/
theorem wasserstein1_weakStar_metrizes (V : Type*) [MetricSpace V] [CompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (Λs : ℕ → ProbabilityMeasure (ProbabilityMeasure V))
    (Λ : ProbabilityMeasure (ProbabilityMeasure V)) :
    Tendsto Λs atTop (𝓝 Λ) ↔
      let _ := weakStarMMDMetricSpace V
      Tendsto (fun n ↦ (wassersteinEDist 1 (Λs n : Measure (ProbabilityMeasure V))
        (Λ : Measure (ProbabilityMeasure V))).toReal) atTop (𝓝 0) := by
  have hO_W : @OpensMeasurableSpace (ProbabilityMeasure V)
      ProbabilityMeasure.instTopologicalSpace _ := inferInstance
  have htop :
      (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        ProbabilityMeasure.instTopologicalSpace :=
    metricSpace_topology_eq V
  have hC : @CompactSpace (ProbabilityMeasure V)
      (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    htop.symm ▸ (inferInstance : CompactSpace (ProbabilityMeasure V))
  have hB : @BorelSpace (ProbabilityMeasure V)
      (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
    htop.symm ▸ (inferInstance : BorelSpace (ProbabilityMeasure V))
  have hO_M : @OpensMeasurableSpace (ProbabilityMeasure V)
      (weakStarMMDMetricSpace V).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
    htop.symm ▸ hO_W
  have hmain := @tendsto_probabilityMeasure_iff_wasserstein1 (ProbabilityMeasure V)
    (weakStarMMDMetricSpace V) hC inferInstance hB Λs Λ
  exact (tendsto_nhds_congr_topology htop (h₁ := hO_M) (h₂ := hO_W)).symm.trans hmain

/-- Empirical RKHS MMD expectation bound `𝔼[MMD(μ, μ̂_M)] ≤ √(B / M)` (`main.tex:2420-2429`). -/
theorem rkhsMMD_empirical_expectation_le {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [T2Space V] [MeasurableSpace V] [BorelSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) {B : ℝ} (hKB : ∀ x, K x x ≤ B)
    (μ : ProbabilityMeasure V) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : ℕ) (hM : 0 < M) {X : Fin M → Ω → V}
    (hXm : ∀ m, Measurable (X m)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ m, P.map (X m) = (μ : Measure V)) :
    let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    ∫ ω, rkhsMMD hK μ (empiricalMeasureOfFintype (fun m ↦ X m ω)) ∂P ≤ Real.sqrt (B / M) :=
  integral_kernelMMD_empirical_le hK hKc hKB μ M hM hXm hX_indep hX_law

/-- McDiarmid exponential concentration inequality for the empirical RKHS MMD
(`main.tex:2430-2438`). -/
theorem rkhsMMD_empirical_concentration_le {V : Type*} [TopologicalSpace V] [CompactSpace V]
    [T2Space V] [MeasurableSpace V] [BorelSpace V] {K : V → V → ℝ} (hK : Matrix.PosSemidef K)
    (hKc : Continuous (Function.uncurry K)) {B : ℝ} (hB : 0 < B) (hKB : ∀ x, K x x ≤ B)
    (μ : ProbabilityMeasure V) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ℕ) (hM : 0 < M) {X : Fin M → Ω → V}
    (hXm : ∀ m, Measurable (X m)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ m, P.map (X m) = (μ : Measure V)) {t : ℝ} (ht : 0 ≤ t) :
    let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    P.real {ω | t + (∫ ω', rkhsMMD hK μ (empiricalMeasureOfFintype (fun m ↦ X m ω')) ∂P) ≤
        rkhsMMD hK μ (empiricalMeasureOfFintype (fun m ↦ X m ω))} ≤
      Real.exp (-(M : ℝ) * t ^ 2 / (2 * B)) :=
  measureReal_kernelMMD_empirical_ge_le hK hKc hB hKB μ M hM hXm hX_indep hX_law ht

end RKHSAppendix

end Papers.arxiv_2505_04168
