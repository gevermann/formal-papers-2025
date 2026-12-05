module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2506_02383.TopologicalEntropyProps

import Mathlib.MeasureTheory.Measure.Regular

/-!
# Rescaled Metric Entropy and Upper Variational Bound

Develops the localized rescaled metric entropy theory for $C^1$ vector fields on closed Riemannian
manifolds and proves the upper variational inequality bounding rescaled metric entropy by rescaled
topological entropy for Borel probability measures giving zero mass to the singular locus.

## Main declarations

- `Papers.arxiv_2506_02383.exists_finite_isRescaledMetricSpanningOn`,
  `Papers.arxiv_2506_02383.rescaledMetricSpanMincard_lt_top`: existence of finite rescaled
  `μ-(t, ε, δ)`-spanning sets and finiteness of `R^{μ*}(t, ε, δ, K)` when `μ (singSet X) = 0`.
- `Papers.arxiv_2506_02383.rescaledMetricCoverMincard_eq_univ`,
  `Papers.arxiv_2506_02383.rescaledMetricEntropyEReal_eq_univ`,
  `Papers.arxiv_2506_02383.rescaledMetricEntropy_eq_univ`: identification of `N_μ^*(t, ε, δ)`
  with `R^{μ*}(t, ε, δ, Set.univ)` for `δ < 1` and equality `e^*_μ(X) = e^*_μ(X, M)`.
- `Papers.arxiv_2506_02383.rescaledMetricEntropyOnEReal_le_rescaledTopEntropyOnEReal`,
  `Papers.arxiv_2506_02383.rescaledMetricEntropyOn_le_rescaledTopEntropyOn`,
  `Papers.arxiv_2506_02383.iSup_rescaledMetricEntropyOn_le_rescaledTopEntropyOn`: localized
  variational upper bound `sup_μ e^*_μ(X, K) ≤ e^*(X, K)` on compact subsets `K ⊆ regSet X`.
- `Papers.arxiv_2506_02383.rescaledMetricEntropyEReal_eq_iSup_compact`,
  `Papers.arxiv_2506_02383.rescaledMetricEntropy_eq_iSup_compact`: compact exhaustion formula
  `e^*_μ(X) = sup_{K ⊆ regSet X compact} e^*_μ(X, K)` when `μ (singSet X) = 0`.
- `Papers.arxiv_2506_02383.rescaledMetricEntropyEReal_le_rescaledTopEntropyEReal`,
  `Papers.arxiv_2506_02383.rescaledMetricEntropy_le_rescaledTopEntropy`,
  `Papers.arxiv_2506_02383.iSup_rescaledMetricEntropy_le_rescaledTopEntropy`: global upper bound
  `e^*_μ(X) ≤ e^*(X)` for Borel probability measures with `μ (singSet X) = 0`.

## Source correspondence

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Section 3 (`\label{hop}`, Lemmas `\label{paja}`) and Section 4
(`\label{hup}`, Proof of Item (1)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

section MetricEntropyMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]

/-- Monotonicity of `rescaledMetricSpanMincard` in the covered subset `K`. -/
lemma rescaledMetricSpanMincard_mono_set (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (t ε δ : ℝ) {K₁ K₂ : Set M} (hK : K₁ ⊆ K₂) :
    rescaledMetricSpanMincard X φ μ t ε δ K₁ ≤ rescaledMetricSpanMincard X φ μ t ε δ K₂ := by
  nth_rw 2 [rescaledMetricSpanMincard_def]
  refine le_iInf₂ fun F hF ↦ rescaledMetricSpanMincard_le_card ?_
  rw [isRescaledMetricSpanningOn_iff] at hF ⊢
  exact ⟨hF.1, lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left hK)) hF.2⟩

/-- Monotonicity of `rescaledMetricEntropyOnEReal` in the covered subset `K`. -/
lemma rescaledMetricEntropyOnEReal_mono_set (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) {K₁ K₂ : Set M} (hK : K₁ ⊆ K₂) :
    rescaledMetricEntropyOnEReal X φ μ K₁ ≤ rescaledMetricEntropyOnEReal X φ μ K₂ := by
  rw [rescaledMetricEntropyOnEReal_def, rescaledMetricEntropyOnEReal_def]
  refine iSup₂_le fun δ hδ ↦ le_iSup₂_of_le δ hδ (iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε ?_)
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact enatLogRate_mono_left ht (rescaledMetricSpanMincard_mono_set X φ μ t ε δ hK)

/-- Antitonicity of `rescaledMetricCoverMincard` in the radius `ε`. -/
lemma rescaledMetricCoverMincard_antitone_radius (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (t δ : ℝ) :
    Antitone (fun ε : ℝ ↦ rescaledMetricCoverMincard X φ μ t ε δ) := by
  intro ε₁ ε₂ hε
  dsimp only
  nth_rw 2 [rescaledMetricCoverMincard_def]
  refine le_iInf₂ fun F ⟨hFreg, hcov⟩ ↦ rescaledMetricCoverMincard_le_card hFreg ?_
  exact hcov.trans_le (measure_mono (iUnion₂_mono fun _ _ ↦ rescaledBowenBall_mono_radius hε))

/-- Antitonicity of `rescaledMetricCoverMincard` in the measure tolerance `δ`. -/
lemma rescaledMetricCoverMincard_antitone_delta (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (t ε : ℝ) :
    Antitone (fun δ : ℝ ↦ rescaledMetricCoverMincard X φ μ t ε δ) := by
  intro δ₁ δ₂ hδ
  dsimp only
  nth_rw 2 [rescaledMetricCoverMincard_def]
  refine le_iInf₂ fun F ⟨hFreg, hcov⟩ ↦ rescaledMetricCoverMincard_le_card hFreg ?_
  exact lt_of_le_of_lt (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hδ) 1) hcov

/-- Every topological rescaled `(t, ε, K)`-spanning set is a rescaled `μ-(t, ε, δ)`-spanning set
for `δ > 0`, yielding `R^{μ*}(t, ε, δ, K) ≤ R^*(t, ε, K)`. -/
lemma rescaledMetricSpanMincard_le_rescaledSpanMincardOn (X : (x : M) → TangentSpace I x)
    (φ : Flow ℝ M) (μ : Measure M) (t ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (K : Set M) :
    rescaledMetricSpanMincard X φ μ t ε δ K ≤ rescaledSpanMincardOn X φ t ε K := by
  rw [rescaledSpanMincardOn_def]
  refine le_iInf₂ fun F hF ↦ rescaledMetricSpanMincard_le_card ?_
  rw [isRescaledSpanningOn_iff] at hF
  rw [isRescaledMetricSpanningOn_iff]
  refine ⟨hF.1, ?_⟩
  rw [Set.sdiff_eq_empty.mpr hF.2, measure_empty]
  exact ENNReal.ofReal_pos.mpr hδ

/-- Extended localized upper bound `e^*_μ(X, K) ≤ e^*(X, K)` in `EReal` for any measure `μ` and
subset `K : Set M` (Lemma `short` in `EReal`). -/
theorem rescaledMetricEntropyOnEReal_le_rescaledTopEntropyOnEReal (X : (x : M) → TangentSpace I x)
    (φ : Flow ℝ M) (μ : Measure M) (K : Set M) :
    rescaledMetricEntropyOnEReal X φ μ K ≤ rescaledTopEntropyOnEReal X φ K := by
  rw [rescaledMetricEntropyOnEReal_def]
  refine iSup₂_le fun δ hδ ↦ iSup₂_le fun ε hε ↦ ?_
  have hδ_pos : 0 < δ := hδ
  rw [rescaledTopEntropyOnEReal_def]
  refine le_iSup₂_of_le ε hε ?_
  rw [rescaledTopEntropyOnScale_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact enatLogRate_mono_left ht
    (rescaledMetricSpanMincard_le_rescaledSpanMincardOn X φ μ t ε hδ_pos K)

/-- Supremum form of `rescaledMetricEntropyOnEReal_le_rescaledTopEntropyOnEReal` over Borel
probability measures vanishing on `singSet X`. -/
theorem iSup_rescaledMetricEntropyOnEReal_le_rescaledTopEntropyOnEReal
    (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) (K : Set M) :
    (⨆ (μ : Measure M) (_ : IsProbabilityMeasure μ ∧ μ (singSet X) = 0),
      rescaledMetricEntropyOnEReal X φ μ K) ≤ rescaledTopEntropyOnEReal X φ K :=
  iSup₂_le fun μ _ ↦ rescaledMetricEntropyOnEReal_le_rescaledTopEntropyOnEReal X φ μ K

end MetricEntropyMonotonicity

section MetricEntropyNonneg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M]

/-- Nonnegativity of `rescaledMetricEntropyOn`. -/
lemma rescaledMetricEntropyOn_nonneg (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) (K : Set M) :
    0 ≤ rescaledMetricEntropyOn X hv μ K := by
  rw [rescaledMetricEntropyOn_def]
  exact EReal.toReal_nonneg (rescaledMetricEntropyOnEReal_nonneg X (flowOfVecField X hv) μ K)

/-- Nonnegativity of `rescaledMetricEntropy`. -/
lemma rescaledMetricEntropy_nonneg (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) :
    0 ≤ rescaledMetricEntropy X hv μ := by
  rw [rescaledMetricEntropy_def]
  exact EReal.toReal_nonneg (rescaledMetricEntropyEReal_nonneg X (flowOfVecField X hv) μ)

end MetricEntropyNonneg

section ClosedManifoldBorel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M]

/-- Finite topological rescaled `(t, ε, K)`-spanning set for any compact subset `K ⊆ regSet X`. -/
private lemma exists_finset_isRescaledSpanningOn {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) {K : Set M} (hK : IsCompact K) (hKreg : K ⊆ regSet X) :
    ∃ F : Finset M, (F : Set M) ⊆ K ∧
      IsRescaledSpanningOn X (flowOfVecField X hv) t ε K F := by
  classical
  let φ := flowOfVecField X hv
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hK.elim_finite_subcover_image
    (fun x hx ↦ isOpen_rescaledBowenBall hv (hKreg hx) t ε)
    (fun x hx ↦ mem_biUnion hx (self_mem_rescaledBowenBall X φ t x hε))
  refine ⟨hFfin.toFinset, fun x hx ↦ hFsub (hFfin.mem_toFinset.mp hx), ?_⟩
  rw [isRescaledSpanningOn_iff]
  refine ⟨fun x hx ↦ hKreg (hFsub (hFfin.mem_toFinset.mp hx)), ?_⟩
  simpa using hFcov

variable [MeasurableSpace M] [BorelSpace M]

/-- **Lemma `paja`**: for a $C^1$ vector field `X` on a closed manifold `M` and a Borel probability
measure `μ` with `μ (singSet X) = 0`, every subset `K : Set M` (in particular every compact subset),
every `t : ℝ`, and `ε, δ > 0` admit a finite rescaled `μ-(t, ε, δ)`-spanning set `F : Finset M`. -/
theorem exists_finite_isRescaledMetricSpanningOn (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0)
    (K : Set M) (t : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ F : Finset M, IsRescaledMetricSpanningOn X (flowOfVecField X hv) μ t ε δ K F := by
  let φ := flowOfVecField X hv
  have hlt : μ (singSet X) < ENNReal.ofReal δ := by
    rw [hμ_sing]
    exact ENNReal.ofReal_pos.mpr hδ
  obtain ⟨U, hsingU, hUo, hμU⟩ := (singSet X).exists_isOpen_lt_of_lt (ENNReal.ofReal δ) hlt
  have hU_comp : IsCompact Uᶜ := hUo.isClosed_compl.isCompact
  have hU_reg : Uᶜ ⊆ regSet X := by
    rw [regSet_eq_compl_singSet]
    exact compl_subset_compl.mpr hsingU
  obtain ⟨F, _, hFspan⟩ := exists_finset_isRescaledSpanningOn hv t hε hU_comp hU_reg
  rw [isRescaledSpanningOn_iff] at hFspan
  refine ⟨F, isRescaledMetricSpanningOn_iff.mpr ⟨hFspan.1, ?_⟩⟩
  have hdiff_sub : K \ (⋃ x ∈ F, rescaledBowenBall X φ t x ε) ⊆ U := by
    intro y ⟨_, hyB⟩
    by_contra hyU
    exact hyB (hFspan.2 hyU)
  exact (measure_mono hdiff_sub).trans_lt hμU

/-- Finiteness of `R^{μ*}(t, ε, δ, K)` for every `K : Set M`, `t : ℝ`, and `ε, δ > 0` when
`μ` is a Borel probability measure with `μ (singSet X) = 0` (consequence of Lemma `paja`). -/
theorem rescaledMetricSpanMincard_lt_top (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0)
    (K : Set M) (t : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    rescaledMetricSpanMincard X (flowOfVecField X hv) μ t ε δ K < ⊤ := by
  obtain ⟨F, hF⟩ := exists_finite_isRescaledMetricSpanningOn X hv μ hμ_sing K t hε hδ
  exact (rescaledMetricSpanMincard_le_card hF).trans_lt (ENat.natCast_lt_top F.card)

/-- Equivalence between covering measure `> 1 - δ` and uncovered complement measure `< δ` for open
finite unions of rescaled Bowen balls when `δ ≤ 1`. -/
private lemma one_sub_lt_measure_biUnion_iff {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (t ε : ℝ) {δ : ℝ} (hδ1 : δ ≤ 1)
    {F : Finset M} (hFreg : (F : Set M) ⊆ regSet X) :
    (1 : ℝ≥0∞) - ENNReal.ofReal δ <
        μ (⋃ x ∈ F, rescaledBowenBall X (flowOfVecField X hv) t x ε) ↔
      μ (Set.univ \ ⋃ x ∈ F, rescaledBowenBall X (flowOfVecField X hv) t x ε) <
        ENNReal.ofReal δ := by
  let φ := flowOfVecField X hv
  set B := ⋃ x ∈ F, rescaledBowenBall X φ t x ε
  have hBo : IsOpen B :=
    isOpen_biUnion fun x hx ↦ isOpen_rescaledBowenBall hv (hFreg hx) t ε
  have hB_compl : μ (Set.univ \ B) = 1 - μ B := by
    rw [← compl_eq_univ_sdiff, measure_compl hBo.measurableSet (measure_ne_top μ B), measure_univ]
  rw [hB_compl]
  set d := ENNReal.ofReal δ
  have hd_le : d ≤ 1 := by
    calc d ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hδ1
      _ = 1 := ENNReal.ofReal_one
  have hd_ne_top : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb_le : μ B ≤ 1 := prob_le_one
  have hb_ne_top : μ B ≠ ⊤ := measure_ne_top μ B
  constructor
  · intro hlt
    refine ENNReal.sub_lt_of_lt_add hb_le ?_
    calc (1 : ℝ≥0∞) = (1 - d) + d := (tsub_add_cancel_of_le hd_le).symm
      _ < μ B + d := ENNReal.add_lt_add_right hd_ne_top hlt
      _ = d + μ B := add_comm _ _
  · intro hlt
    refine ENNReal.sub_lt_of_lt_add hd_le ?_
    calc (1 : ℝ≥0∞) = (1 - μ B) + μ B := (tsub_add_cancel_of_le hb_le).symm
      _ < d + μ B := ENNReal.add_lt_add_right hb_ne_top hlt
      _ = μ B + d := add_comm _ _

/-- For any Borel probability measure `μ`, `t, ε : ℝ`, and `δ ≤ 1` (in particular `0 < δ < 1`),
`N_μ^*(t, ε, δ) = R^{μ*}(t, ε, δ, Set.univ)`. -/
theorem rescaledMetricCoverMincard_eq_univ (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (t ε : ℝ) {δ : ℝ} (hδ1 : δ ≤ 1) :
    rescaledMetricCoverMincard X (flowOfVecField X hv) μ t ε δ =
      rescaledMetricSpanMincard X (flowOfVecField X hv) μ t ε δ Set.univ := by
  apply le_antisymm
  · rw [rescaledMetricSpanMincard_def]
    refine le_iInf₂ fun F hF ↦ ?_
    rw [isRescaledMetricSpanningOn_iff] at hF
    exact rescaledMetricCoverMincard_le_card hF.1
      ((one_sub_lt_measure_biUnion_iff hv μ t ε hδ1 hF.1).mpr hF.2)
  · rw [rescaledMetricCoverMincard_def]
    refine le_iInf₂ fun F ⟨hFreg, hcov⟩ ↦ rescaledMetricSpanMincard_le_card ?_
    rw [isRescaledMetricSpanningOn_iff]
    exact ⟨hFreg, (one_sub_lt_measure_biUnion_iff hv μ t ε hδ1 hFreg).mp hcov⟩

/-- **Lemma `babel` (extended `EReal` form)**: for any $C^1$ vector field `X` on a closed manifold
`M` and Borel probability measure `μ`, `e^*_μ(X) = e^*_μ(X, Set.univ)` in `EReal`. -/
theorem rescaledMetricEntropyEReal_eq_univ (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] :
    rescaledMetricEntropyEReal X (flowOfVecField X hv) μ =
      rescaledMetricEntropyOnEReal X (flowOfVecField X hv) μ Set.univ := by
  let φ := flowOfVecField X hv
  rw [rescaledMetricEntropyEReal_def, rescaledMetricEntropyOnEReal_def]
  apply le_antisymm
  · refine iSup₂_le fun δ hδ ↦ le_iSup₂_of_le δ hδ.1 (iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε ?_)
    have heq : (fun t : ℝ ↦ enatLogRate (rescaledMetricCoverMincard X φ μ t ε δ) t) =
        (fun t : ℝ ↦ enatLogRate (rescaledMetricSpanMincard X φ μ t ε δ Set.univ) t) := by
      ext t
      rw [rescaledMetricCoverMincard_eq_univ X hv μ t ε hδ.2.le]
    rw [heq]
  · refine iSup₂_le fun δ hδ ↦ iSup₂_le fun ε hε ↦ ?_
    have hδ_pos : 0 < δ := hδ
    set δ' := min δ (1 / 2)
    have hδ'_mem : δ' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min hδ_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    refine le_iSup₂_of_le δ' hδ'_mem (le_iSup₂_of_le ε hε ?_)
    refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [rescaledMetricCoverMincard_eq_univ X hv μ t ε hδ'_mem.2.le]
    exact enatLogRate_mono_left ht
      (rescaledMetricSpanMincard_antitone_delta X φ μ t ε Set.univ (min_le_left _ _))

/-- **Lemma `babel` (`ℝ`-valued form)**: for any $C^1$ vector field `X` on a closed manifold `M`
and Borel probability measure `μ`, `e^*_μ(X) = e^*_μ(X, Set.univ)`. -/
theorem rescaledMetricEntropy_eq_univ (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] :
    rescaledMetricEntropy X hv μ = rescaledMetricEntropyOn X hv μ Set.univ := by
  rw [rescaledMetricEntropy_def, rescaledMetricEntropyOn_def,
    rescaledMetricEntropyEReal_eq_univ X hv μ]

/-- **Lemma `singar` (extended `EReal` form)**: for a $C^1$ vector field `X` on a closed manifold
`M` and a Borel probability measure `μ` with `μ (singSet X) = 0`,
`e^*_μ(X) = sup_{K ⊆ regSet X compact} e^*_μ(X, K)` in `EReal`. -/
theorem rescaledMetricEntropyEReal_eq_iSup_compact (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0) :
    rescaledMetricEntropyEReal X (flowOfVecField X hv) μ =
      ⨆ (K : Set M) (_ : IsCompact K ∧ K ⊆ regSet X),
        rescaledMetricEntropyOnEReal X (flowOfVecField X hv) μ K := by
  let φ := flowOfVecField X hv
  rw [rescaledMetricEntropyEReal_eq_univ X hv μ]
  apply le_antisymm
  · rw [rescaledMetricEntropyOnEReal_def]
    refine iSup₂_le fun δ hδ ↦ iSup₂_le fun ε hε ↦ ?_
    have hδ_pos : 0 < δ := hδ
    have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
    have hlt : μ (singSet X) < ENNReal.ofReal (δ / 2) := by
      rw [hμ_sing]
      exact ENNReal.ofReal_pos.mpr hδ2_pos
    obtain ⟨U, hsingU, hUo, hμU⟩ :=
      (singSet X).exists_isOpen_lt_of_lt (ENNReal.ofReal (δ / 2)) hlt
    set K' : Set M := Uᶜ
    have hK'_comp : IsCompact K' := hUo.isClosed_compl.isCompact
    have hK'_reg : K' ⊆ regSet X := by
      rw [regSet_eq_compl_singSet]
      exact compl_subset_compl.mpr hsingU
    have hcard_le : ∀ t : ℝ,
        rescaledMetricSpanMincard X φ μ t ε δ Set.univ ≤
          rescaledMetricSpanMincard X φ μ t ε (δ / 2) K' := by
      intro t
      nth_rw 2 [rescaledMetricSpanMincard_def]
      refine le_iInf₂ fun F hF ↦ rescaledMetricSpanMincard_le_card ?_
      rw [isRescaledMetricSpanningOn_iff] at hF ⊢
      refine ⟨hF.1, ?_⟩
      set B := ⋃ x ∈ F, rescaledBowenBall X φ t x ε
      have hsub : Set.univ \ B ⊆ U ∪ (K' \ B) := by
        intro y ⟨_, hyB⟩
        by_cases hyU : y ∈ U
        · exact Or.inl hyU
        · exact Or.inr ⟨hyU, hyB⟩
      calc μ (Set.univ \ B) ≤ μ (U ∪ (K' \ B)) := measure_mono hsub
        _ ≤ μ U + μ (K' \ B) := measure_union_le _ _
        _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hμU hF.2
        _ = ENNReal.ofReal (δ / 2 + δ / 2) :=
            (ENNReal.ofReal_add hδ2_pos.le hδ2_pos.le).symm
        _ = ENNReal.ofReal δ := by rw [add_halves]
    refine le_iSup₂_of_le K' ⟨hK'_comp, hK'_reg⟩ ?_
    rw [rescaledMetricEntropyOnEReal_def]
    refine le_iSup₂_of_le (δ / 2) (mem_Ioi.mpr hδ2_pos) (le_iSup₂_of_le ε hε ?_)
    refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact enatLogRate_mono_left ht (hcard_le t)
  · exact iSup₂_le fun K _ ↦ rescaledMetricEntropyOnEReal_mono_set X φ μ (Set.subset_univ K)

/-- **Main Theorem Item (1) (extended `EReal` form)**: for a $C^1$ vector field `X` on a closed
manifold `M` and a Borel probability measure `μ` with `μ (singSet X) = 0`,
`e^*_μ(X) ≤ e^*(X)` in `EReal`. -/
theorem rescaledMetricEntropyEReal_le_rescaledTopEntropyEReal (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0) :
    rescaledMetricEntropyEReal X (flowOfVecField X hv) μ ≤
      rescaledTopEntropyEReal X (flowOfVecField X hv) := by
  let φ := flowOfVecField X hv
  rw [rescaledMetricEntropyEReal_eq_iSup_compact X hv μ hμ_sing,
    rescaledTopEntropyEReal_eq_iSup_compact X hv]
  refine iSup₂_le fun K hK ↦ le_iSup₂_of_le K hK ?_
  exact rescaledMetricEntropyOnEReal_le_rescaledTopEntropyOnEReal X φ μ K

end ClosedManifoldBorel

section ClosedRiemannianManifoldBorel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [CompactSpace M] [MeasurableSpace M]

/-- **Lemma `short` (`ℝ`-valued pointwise form)**: on any compact subset `K ⊆ regSet X` of a
closed Riemannian manifold `M`, `e^*_μ(X, K) ≤ e^*(X, K)` for every measure `μ`. -/
theorem rescaledMetricEntropyOn_le_rescaledTopEntropyOn (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) {K : Set M} (hK : IsCompact K) (hKreg : K ⊆ regSet X) :
    rescaledMetricEntropyOn X hv μ K ≤ rescaledTopEntropyOn X hv K := by
  let φ := flowOfVecField X hv
  rw [rescaledMetricEntropyOn_def, rescaledTopEntropyOn_def]
  exact EReal.toReal_le_toReal
    (rescaledMetricEntropyOnEReal_le_rescaledTopEntropyOnEReal X φ μ K)
    (lt_of_lt_of_le EReal.bot_lt_zero (rescaledMetricEntropyOnEReal_nonneg X φ μ K)).ne'
    (rescaledTopEntropyOnEReal_lt_top X hv hK hKreg).ne

/-- **Lemma `short` (`ℝ`-valued supremum form)**: on any compact subset `K ⊆ regSet X` of a closed
Riemannian manifold `M`, `sup_μ e^*_μ(X, K) ≤ e^*(X, K)` over all Borel probability measures `μ`
with `μ (singSet X) = 0`. -/
theorem iSup_rescaledMetricEntropyOn_le_rescaledTopEntropyOn (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hKreg : K ⊆ regSet X) :
    (⨆ (μ : Measure M) (_ : IsProbabilityMeasure μ ∧ μ (singSet X) = 0),
      rescaledMetricEntropyOn X hv μ K) ≤ rescaledTopEntropyOn X hv K := by
  refine ciSup_le fun μ ↦ ?_
  by_cases hμ : IsProbabilityMeasure μ ∧ μ (singSet X) = 0
  · simp only [ciSup_pos hμ]
    exact rescaledMetricEntropyOn_le_rescaledTopEntropyOn X hv μ hK hKreg
  · simp only [ciSup_neg hμ, Real.sSup_empty]
    exact rescaledTopEntropyOn_nonneg X hv K

variable [BorelSpace M]

/-- Finiteness of `rescaledMetricEntropyEReal` for any Borel probability measure `μ` on a closed
Riemannian manifold with `μ (singSet X) = 0`. -/
theorem rescaledMetricEntropyEReal_lt_top (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0) :
    rescaledMetricEntropyEReal X (flowOfVecField X hv) μ < ⊤ :=
  lt_of_le_of_lt (rescaledMetricEntropyEReal_le_rescaledTopEntropyEReal X hv μ hμ_sing)
    (rescaledTopEntropyEReal_lt_top X hv)

/-- Coercion of `rescaledMetricEntropy` back to `EReal` equals `rescaledMetricEntropyEReal` when
`μ` is a Borel probability measure with `μ (singSet X) = 0`. -/
theorem coe_rescaledMetricEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0) :
    (rescaledMetricEntropy X hv μ : EReal) =
      rescaledMetricEntropyEReal X (flowOfVecField X hv) μ := by
  rw [rescaledMetricEntropy_def]
  exact EReal.coe_toReal (rescaledMetricEntropyEReal_lt_top X hv μ hμ_sing).ne
    (lt_of_lt_of_le EReal.bot_lt_zero (rescaledMetricEntropyEReal_nonneg X _ μ)).ne'

/-- **Main Theorem Item (1)**: for a $C^1$ vector field `X` on a closed Riemannian manifold `M`
and a Borel probability measure `μ` with `μ (singSet X) = 0`,
`rescaledMetricEntropy X hv μ ≤ rescaledTopEntropy X hv`. -/
theorem rescaledMetricEntropy_le_rescaledTopEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0) :
    rescaledMetricEntropy X hv μ ≤ rescaledTopEntropy X hv := by
  rw [rescaledMetricEntropy_def, rescaledTopEntropy_def]
  exact EReal.toReal_le_toReal
    (rescaledMetricEntropyEReal_le_rescaledTopEntropyEReal X hv μ hμ_sing)
    (lt_of_lt_of_le EReal.bot_lt_zero (rescaledMetricEntropyEReal_nonneg X _ μ)).ne'
    (rescaledTopEntropyEReal_lt_top X hv).ne

/-- Supremum form of Main Theorem Item (1): `sup_μ e^*_μ(X) ≤ e^*(X)` over all Borel probability
measures `μ` with `μ (singSet X) = 0`. -/
theorem iSup_rescaledMetricEntropy_le_rescaledTopEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    (⨆ (μ : Measure M) (_ : IsProbabilityMeasure μ ∧ μ (singSet X) = 0),
      rescaledMetricEntropy X hv μ) ≤ rescaledTopEntropy X hv := by
  refine ciSup_le fun μ ↦ ?_
  by_cases hμ : IsProbabilityMeasure μ ∧ μ (singSet X) = 0
  · simp only [ciSup_pos hμ]
    have _ : IsProbabilityMeasure μ := hμ.1
    exact rescaledMetricEntropy_le_rescaledTopEntropy X hv μ hμ.2
  · simp only [ciSup_neg hμ, Real.sSup_empty]
    exact rescaledTopEntropy_nonneg X hv

/-- **Lemma `singar` (`ℝ`-valued form)**: for a $C^1$ vector field `X` on a closed Riemannian
manifold `M` and a Borel probability measure `μ` with `μ (singSet X) = 0`,
`e^*_μ(X) = sup_{K ⊆ regSet X compact} e^*_μ(X, K)`. -/
theorem rescaledMetricEntropy_eq_iSup_compact (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ_sing : μ (singSet X) = 0) :
    rescaledMetricEntropy X hv μ =
      ⨆ (K : Set M) (_ : IsCompact K ∧ K ⊆ regSet X), rescaledMetricEntropyOn X hv μ K := by
  let φ := flowOfVecField X hv
  have htop := rescaledMetricEntropyEReal_lt_top X hv μ hμ_sing
  have hK_le : ∀ S : Set M, IsCompact S ∧ S ⊆ regSet X →
      rescaledMetricEntropyOnEReal X φ μ S ≤ rescaledMetricEntropyEReal X φ μ := by
    intro S hS
    rw [rescaledMetricEntropyEReal_eq_iSup_compact X hv μ hμ_sing]
    exact le_iSup₂ (f := fun A (_ : IsCompact A ∧ A ⊆ regSet X) ↦
      rescaledMetricEntropyOnEReal X φ μ A) S hS
  have hK_toReal_le : ∀ S : Set M, IsCompact S ∧ S ⊆ regSet X →
      rescaledMetricEntropyOn X hv μ S ≤ rescaledMetricEntropy X hv μ := by
    intro S hS
    rw [rescaledMetricEntropyOn_def, rescaledMetricEntropy_def]
    exact EReal.toReal_le_toReal (hK_le S hS)
      (lt_of_lt_of_le EReal.bot_lt_zero (rescaledMetricEntropyOnEReal_nonneg X φ μ S)).ne'
      htop.ne
  apply le_antisymm
  · rw [← EReal.coe_le_coe_iff, coe_rescaledMetricEntropy X hv μ hμ_sing,
      rescaledMetricEntropyEReal_eq_iSup_compact X hv μ hμ_sing]
    refine iSup₂_le fun K hK ↦ ?_
    have hK_lt_top : rescaledMetricEntropyOnEReal X φ μ K < ⊤ :=
      lt_of_le_of_lt (hK_le K hK) htop
    have hK_coe : (rescaledMetricEntropyOn X hv μ K : EReal) =
        rescaledMetricEntropyOnEReal X φ μ K := by
      rw [rescaledMetricEntropyOn_def]
      exact EReal.coe_toReal hK_lt_top.ne
        (lt_of_lt_of_le EReal.bot_lt_zero (rescaledMetricEntropyOnEReal_nonneg X φ μ K)).ne'
    rw [← hK_coe, EReal.coe_le_coe_iff]
    have hbdd_outer : BddAbove (range fun S : Set M ↦
        ⨆ (_ : IsCompact S ∧ S ⊆ regSet X), rescaledMetricEntropyOn X hv μ S) := by
      refine ⟨rescaledMetricEntropy X hv μ, ?_⟩
      rintro _ ⟨S, rfl⟩
      by_cases hS : IsCompact S ∧ S ⊆ regSet X
      · simp only [ciSup_pos hS]
        exact hK_toReal_le S hS
      · simp only [ciSup_neg hS, Real.sSup_empty]
        exact rescaledMetricEntropy_nonneg X hv μ
    have hle := le_ciSup hbdd_outer K
    have hpos_eq : (⨆ (_ : IsCompact K ∧ K ⊆ regSet X), rescaledMetricEntropyOn X hv μ K) =
        rescaledMetricEntropyOn X hv μ K :=
      ciSup_pos hK
    rwa [hpos_eq] at hle
  · refine ciSup_le fun K ↦ ?_
    by_cases hK : IsCompact K ∧ K ⊆ regSet X
    · simp only [ciSup_pos hK]
      exact hK_toReal_le K hK
    · simp only [ciSup_neg hK, Real.sSup_empty]
      exact rescaledMetricEntropy_nonneg X hv μ

end ClosedRiemannianManifoldBorel

end

end Papers.arxiv_2506_02383
