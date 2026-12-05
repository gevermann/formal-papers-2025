module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang Liu, Yihan Wang, Yifan Zhu, Yibo
   Miao, Xiao-Shan Gao, "Provable Robust Overfitting Mitigation in Wasserstein Distributionally
   Robust Optimization", arXiv:2503.04315 (v1), https://arxiv.org/abs/2503.04315v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04315.Defs

import PaperLib.MeasureTheory.Constructions.UscMaximumSelection
import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Polish
import Papers.arxiv_2503_04315.GameEquilibria
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous

/-!
# Wasserstein Distributionally Robust Optimization Strong Duality (`arXiv:2503.04315v1`)

This module proves Appendix A.5 Lemma 22 (, Blanchet–Murthy / Mohajerin
Esfahani–Kuhn Wasserstein DRO strong duality) for upper semicontinuous, bounded-below losses on
nonempty compact metric Borel spaces via Sion's minimax theorem on weak-$*$ compact convex
couplings and Borel measurable argmax selection, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04315.wdroInner`: Kantorovich $c$-transform / inner Wasserstein dual
  integrand $\varphi(\lambda, z) = \sup_{\xi \in \mathcal{Z}} \{f(\xi) - \lambda d(z, \xi)^p\}$.
- `Papers.arxiv_2503_04315.wdro_dual_weak`: weak duality for `wassersteinBall` and `wdroInner`.
- `Papers.arxiv_2503_04315.wdro_dual_eq`: Wasserstein DRO strong duality (Appendix A.5 Lemma 22,
  ).

## Source correspondence

- `main.tex:1427-1435`: `wdroInner`, `wdro_dual_eq`.
-/

public section

namespace Papers.arxiv_2503_04315

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section Helpers

private lemma exists_max_of_usc_compact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] {f : Z → ℝ} (hf : UpperSemicontinuous f) :
    ∃ zMax : Z, ∀ z : Z, f z ≤ f zMax := by
  obtain ⟨zMax, -, hmax⟩ :=
    (hf.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
  exact ⟨zMax, fun z ↦ hmax (Set.mem_univ z)⟩

private lemma integrable_of_usc_bddBelow {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] {f : Z → ℝ}
    (hf_usc : UpperSemicontinuous f) (hf_bdd : BddBelow (Set.range f))
    (μ : Measure Z) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨zMax, hzMax⟩ := exists_max_of_usc_compact hf_usc
  obtain ⟨m, hm⟩ := hf_bdd
  exact Integrable.of_mem_Icc m (f zMax) hf_usc.measurable.aemeasurable
    (.of_forall fun z ↦ ⟨hm ⟨z, rfl⟩, hzMax z⟩)

private noncomputable def weakDualInv {Ω : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ₀ : ProbabilityMeasure Ω)
    (y : WeakDual ℝ (Ω →ᵇ ℝ)) : ProbabilityMeasure Ω := by
  classical
  exact if hy : y ∈ Set.range (ProbabilityMeasure.toWeakDualBCF (Ω := Ω)) then hy.choose else μ₀

private lemma weakDualInv_apply {Ω : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ₀ μ : ProbabilityMeasure Ω) :
    weakDualInv μ₀ (ProbabilityMeasure.toWeakDualBCF μ) = μ := by
  classical
  have hmem : ProbabilityMeasure.toWeakDualBCF μ ∈
      Set.range (ProbabilityMeasure.toWeakDualBCF (Ω := Ω)) := ⟨μ, rfl⟩
  dsimp only [weakDualInv]
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  exact injective_toWeakDualBCF hmem.choose_spec

private lemma continuousOn_weakDualInv {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ₀ : ProbabilityMeasure Ω)
    (S : Set (ProbabilityMeasure Ω)) :
    ContinuousOn (weakDualInv μ₀) (ProbabilityMeasure.toWeakDualBCF '' S) := by
  have hemb : IsClosedEmbedding (ProbabilityMeasure.toWeakDualBCF (Ω := Ω)) :=
    (continuous_toWeakDualBCF (Ω := Ω)).isClosedEmbedding injective_toWeakDualBCF
  exact (hemb.isInducing.continuousOn_iff.2 (continuousOn_id.congr fun y hy ↦ by
    obtain ⟨μ, rfl⟩ := hy; exact congrArg _ (weakDualInv_apply μ₀ μ))).mono
    (Set.image_subset_range _ _)

private lemma weakDualInv_aff {Ω : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ₀ : ProbabilityMeasure Ω)
    {μ₁ μ₂ : ProbabilityMeasure Ω} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (weakDualInv μ₀
      (a • ProbabilityMeasure.toWeakDualBCF μ₁ + b • ProbabilityMeasure.toWeakDualBCF μ₂) :
      Measure Ω) =
      (Real.toNNReal a) • (μ₁ : Measure Ω) + (Real.toNNReal b) • (μ₂ : Measure Ω) := by
  let a' : ℝ≥0 := Real.toNNReal a; let b' : ℝ≥0 := Real.toNNReal b
  have ha' : (a' : ℝ) = a := Real.coe_toNNReal a ha
  have hb' : (b' : ℝ) = b := Real.coe_toNNReal b hb
  have hab' : a' + b' = 1 := Subtype.ext (by simp [ha', hb', hab])
  let μmix : ProbabilityMeasure Ω :=
    ⟨a' • (μ₁ : Measure Ω) + b' • (μ₂ : Measure Ω), ⟨by
      simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
        ← ENNReal.coe_add, hab', ENNReal.coe_one]⟩⟩
  have hemb : ProbabilityMeasure.toWeakDualBCF μmix =
      a • ProbabilityMeasure.toWeakDualBCF μ₁ + b • ProbabilityMeasure.toWeakDualBCF μ₂ := by
    refine WeakDual.toStrongDual.injective ?_
    ext g
    simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
      ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
    change ∫ w, g w ∂((a' : ℝ≥0∞) • (μ₁ : Measure Ω) + (b' : ℝ≥0∞) • (μ₂ : Measure Ω)) = _
    rw [integral_add_measure
        ((BoundedContinuousFunction.integrable _ g).smul_measure ENNReal.coe_ne_top)
        ((BoundedContinuousFunction.integrable _ g).smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure,
      smul_eq_mul, smul_eq_mul, ENNReal.coe_toReal a', ENNReal.coe_toReal b', ha', hb']
  rw [← hemb, weakDualInv_apply]; rfl

end Helpers

section WDRODuality

/-- Inner Wasserstein dual integrand
$\varphi(\lambda, z) = \sup_{\xi \in \mathcal{Z}} \{f(\xi) - \lambda d(z, \xi)^p\}$. -/
noncomputable def wdroInner {Z : Type*} [PseudoMetricSpace Z] (p : ℝ≥0) (f : Z → ℝ)
    (l : ℝ) (z : Z) : ℝ :=
  MeasureTheory.correspondenceSup (fun _ : Z ↦ Set.univ)
    (fun w ξ ↦ f ξ - l * dist w ξ ^ (p : ℝ)) z

/-- Definitional equality for `wdroInner`. -/
theorem wdroInner_def {Z : Type*} [PseudoMetricSpace Z] (p : ℝ≥0) (f : Z → ℝ)
    (l : ℝ) (z : Z) :
    wdroInner p f l z =
      sSup ((fun ξ ↦ f ξ - l * dist z ξ ^ (p : ℝ)) '' Set.univ) := by
  rw [wdroInner, MeasureTheory.correspondenceSup_apply]

/-- Pointwise lower bound on `wdroInner` from any candidate $\xi \in \mathcal{Z}$. -/
theorem le_wdroInner {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (p : ℝ≥0) {f : Z → ℝ} (hf_usc : UpperSemicontinuous f) {l : ℝ} (z ξ : Z) :
    f ξ - l * dist z ξ ^ (p : ℝ) ≤ wdroInner p f l z := by
  have hslice : UpperSemicontinuous fun w ↦ f w - l * dist z w ^ (p : ℝ) :=
    hf_usc.add ((continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
      fun _ ↦ Or.inr (NNReal.coe_nonneg p))).neg.upperSemicontinuous)
  rw [wdroInner_def]
  exact le_csSup (UpperSemicontinuousOn.bddAbove_of_isCompact isCompact_univ
    (hslice.upperSemicontinuousOn Set.univ)) ⟨ξ, Set.mem_univ ξ, rfl⟩

private lemma wdro_kernel_usc_bddBelow {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] (p : ℝ≥0) {f : Z → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_bdd : BddBelow (Set.range f)) {l : ℝ} (hl : 0 ≤ l) :
    UpperSemicontinuous (Function.uncurry fun w ξ : Z ↦ f ξ - l * dist w ξ ^ (p : ℝ)) ∧
      BddBelow (Set.range fun q : Z × Z ↦ f q.2 - l * dist q.1 q.2 ^ (p : ℝ)) := by
  have h1 : UpperSemicontinuous fun q : Z × Z ↦ f q.2 := hf_usc.comp continuous_snd
  have h2 : Continuous fun q : Z × Z ↦ -(l * dist q.1 q.2 ^ (p : ℝ)) :=
    (continuous_const.mul (continuous_dist.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg p))).neg
  have husc : UpperSemicontinuous fun q : Z × Z ↦ f q.2 - l * dist q.1 q.2 ^ (p : ℝ) := by
    simpa [sub_eq_add_neg] using h1.add h2.upperSemicontinuous
  refine ⟨husc, ?_⟩
  obtain ⟨m, hm⟩ := hf_bdd
  obtain ⟨qMax, hqMax⟩ := exists_max_of_usc_compact (Z := Z × Z)
    (continuous_dist.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg p)).upperSemicontinuous
  exact ⟨m - l * dist qMax.1 qMax.2 ^ (p : ℝ), by
    rintro _ ⟨q, rfl⟩; nlinarith [hm ⟨q.2, rfl⟩, hqMax q]⟩

/-- Regularity and lower boundedness of the inner Wasserstein dual integrand `wdroInner`. -/
theorem wdroInner_usc_and_bddBelow {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] (p : ℝ≥0) {f : Z → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_bdd : BddBelow (Set.range f)) {l : ℝ} (hl : 0 ≤ l) :
    UpperSemicontinuous (wdroInner p f l) ∧ BddBelow (Set.range (wdroInner p f l)) := by
  obtain ⟨hF_usc, _⟩ := wdro_kernel_usc_bddBelow p hf_usc hf_bdd hl
  refine ⟨MeasureTheory.upperSemicontinuous_correspondenceSup (fun _ ↦ Set.univ_nonempty)
    (fun _ ↦ isCompact_univ)
    (UpperHemicontinuous.of_forall_isOpen fun _ _ _ hsub ↦ .of_forall fun _ ↦ hsub) hF_usc, ?_⟩
  obtain ⟨m, hm⟩ := hf_bdd
  refine ⟨m - l, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hle_sup := le_wdroInner p hf_usc (l := l) z z
  have hrpow_le : dist z z ^ (p : ℝ) ≤ 1 := by
    rw [dist_self]
    rcases (NNReal.coe_nonneg p).eq_or_lt with hp0 | hp_pos
    · simp [← hp0]
    · simp [Real.zero_rpow hp_pos.ne']
  nlinarith [hm ⟨z, rfl⟩]

private lemma integrable_fst_of_usc {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    {g : X → ℝ} (hg_usc : UpperSemicontinuous g) (hg_bdd : BddBelow (Set.range g))
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] : Integrable (fun w : X × Y ↦ g w.1) μ := by
  obtain ⟨xMax, hxMax⟩ := exists_max_of_usc_compact hg_usc; obtain ⟨m, hm⟩ := hg_bdd
  exact Integrable.of_mem_Icc m (g xMax) (hg_usc.measurable.comp measurable_fst).aemeasurable
    (.of_forall fun w ↦ ⟨hm ⟨w.1, rfl⟩, hxMax w.1⟩)

private lemma integrable_snd_of_usc {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {g : Y → ℝ} (hg_usc : UpperSemicontinuous g) (hg_bdd : BddBelow (Set.range g))
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] : Integrable (fun w : X × Y ↦ g w.2) μ := by
  obtain ⟨yMax, hyMax⟩ := exists_max_of_usc_compact hg_usc; obtain ⟨m, hm⟩ := hg_bdd
  exact Integrable.of_mem_Icc m (g yMax) (hg_usc.measurable.comp measurable_snd).aemeasurable
    (.of_forall fun w ↦ ⟨hm ⟨w.2, rfl⟩, hyMax w.2⟩)

private lemma coupling_dist_rpow_integral_le {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] {p : ℝ≥0} (hp : 1 ≤ p) (ε : ℝ≥0)
    {D' Q : ProbabilityMeasure Z} (hQ : Q ∈ wassersteinBall p ε D')
    {π : Measure (Z × Z)} [IsProbabilityMeasure π]
    (hlp : eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) (p : ℝ≥0∞) π =
      TauCeti.wassersteinEDist (p : ℝ≥0∞) D'.toMeasure Q.toMeasure) :
    Integrable (fun w : Z × Z ↦ dist w.1 w.2 ^ (p : ℝ)) π ∧
      ∫ w : Z × Z, dist w.1 w.2 ^ (p : ℝ) ∂π ≤ (ε : ℝ) ^ (p : ℝ) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    simpa only [ne_eq, ENNReal.coe_eq_zero] using (zero_lt_one.trans_le hp).ne'
  have hlint_le : ∫⁻ w, edist w.1 w.2 ^ (p : ℝ) ∂π ≤ (ε : ℝ≥0∞) ^ (p : ℝ) := by
    have h1 := ENNReal.rpow_le_rpow (hlp.trans_le ((mem_wassersteinBall_iff).1 hQ))
      (NNReal.coe_nonneg p)
    rwa [← ENNReal.coe_toReal p, TauCeti.eLpNorm_rpow_eq_lintegral hp0 ENNReal.coe_ne_top
      measurable_edist.aemeasurable] at h1
  obtain ⟨qMax, hqMax⟩ := exists_max_of_usc_compact (Z := Z × Z)
    (continuous_dist.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg p)).upperSemicontinuous
  have hdist_int : Integrable (fun w : Z × Z ↦ dist w.1 w.2 ^ (p : ℝ)) π :=
    Integrable.of_mem_Icc 0 (dist qMax.1 qMax.2 ^ (p : ℝ))
      (continuous_dist.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg p)).aemeasurable
      (.of_forall fun w ↦ ⟨Real.rpow_nonneg dist_nonneg _, hqMax w⟩)
  refine ⟨hdist_int, (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (NNReal.coe_nonneg ε) _)).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hdist_int
      (.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg ε) (NNReal.coe_nonneg p),
    ENNReal.ofReal_coe_nnreal]
  refine (lintegral_congr fun w ↦ ?_).trans_le hlint_le
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg p)]

private lemma integral_snd_coupling {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] {Q : ProbabilityMeasure Z}
    {π : Measure (Z × Z)} [IsProbabilityMeasure π] (hsnd : π.snd = Q.toMeasure)
    {g : Z → ℝ} (hg_usc : UpperSemicontinuous g) (hg_bdd : BddBelow (Set.range g)) :
    ∫ w : Z × Z, g w.2 ∂π = ∫ z, g z ∂(Q : Measure Z) := by
  rw [← hsnd, Measure.snd, integral_map measurable_snd.aemeasurable
    (integrable_of_usc_bddBelow hg_usc hg_bdd (Measure.map Prod.snd π)).aestronglyMeasurable]

private lemma exists_optimal_coupling {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {p : ℝ≥0} (hp : 1 ≤ p)
    (D' Q : ProbabilityMeasure Z) :
    ∃ (π : Measure (Z × Z)) (_ : IsProbabilityMeasure π),
      π.fst = D'.toMeasure ∧ π.snd = Q.toMeasure ∧
      eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) (p : ℝ≥0∞) π =
        TauCeti.wassersteinEDist (p : ℝ≥0∞) D'.toMeasure Q.toMeasure := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    simpa only [ne_eq, ENNReal.coe_eq_zero] using (zero_lt_one.trans_le hp).ne'
  obtain ⟨π, hπ, hlp⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist hp0
    ENNReal.coe_ne_top D'.toMeasure Q.toMeasure
    ⟨D'.toMeasure.prod Q.toMeasure, Measure.fst_prod, Measure.snd_prod⟩
  have hprob : IsProbabilityMeasure π := ⟨by
    have h := congrArg (fun m : Measure Z ↦ m Set.univ) hπ.1
    simpa [Measure.fst_apply MeasurableSet.univ] using h⟩
  exact ⟨π, hprob, hπ.1, hπ.2, hlp⟩

/-- Weak duality for $p$-Wasserstein DRO against any upper semicontinuous, bounded-below
dual potential $\varphi$ dominating $f(\xi) - \lambda d(w, \xi)^p$. -/
theorem wdro_dual_weak {Z : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] {p : ℝ≥0} (hp : 1 ≤ p) (ε : ℝ≥0)
    {D' Q : ProbabilityMeasure Z} (hQ : Q ∈ wassersteinBall p ε D') {f φ : Z → ℝ}
    (hf_usc : UpperSemicontinuous f) (hf_bdd : BddBelow (Set.range f))
    (hφ_usc : UpperSemicontinuous φ) (hφ_bdd : BddBelow (Set.range φ))
    {l : ℝ} (hl : 0 ≤ l) (hφ_ge : ∀ w ξ : Z, f ξ - l * dist w ξ ^ (p : ℝ) ≤ φ w) :
    ((∫ z, f z ∂(Q : Measure Z) : ℝ) : EReal) ≤
      ((l * (ε : ℝ) ^ (p : ℝ) + ∫ z, φ z ∂(D' : Measure Z) : ℝ) : EReal) := by
  rw [EReal.coe_le_coe_iff]
  obtain ⟨π, _, hfst, hsnd, hlp⟩ := exists_optimal_coupling hp D' Q
  obtain ⟨hdist_int, hdist_le⟩ := coupling_dist_rpow_integral_le hp ε hQ hlp
  have hφ_eq : ∫ w : Z × Z, φ w.1 ∂π = ∫ z, φ z ∂(D' : Measure Z) := by
    rw [← hfst, Measure.fst, integral_map measurable_fst.aemeasurable
      (integrable_of_usc_bddBelow hφ_usc hφ_bdd (Measure.map Prod.fst π)).aestronglyMeasurable]
  have hint := integral_mono (integrable_snd_of_usc hf_usc hf_bdd π)
    ((integrable_fst_of_usc hφ_usc hφ_bdd π).add (hdist_int.const_mul l))
    fun w ↦ by dsimp only [Pi.add_apply]; linarith [hφ_ge w.1 w.2]
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (integrable_fst_of_usc hφ_usc hφ_bdd π) (hdist_int.const_mul l),
    integral_const_mul, integral_snd_coupling hsnd hf_usc hf_bdd, hφ_eq] at hint
  exact (hint.trans (add_le_add_right (mul_le_mul_of_nonneg_left hdist_le hl)
    (∫ z, φ z ∂(D' : Measure Z)))).trans_eq (add_comm _ _)

/-- Appendix A.5 Lemma 22: strong duality for $p$-Wasserstein DRO with
upper semicontinuous, bounded-below losses on a nonempty compact metric Borel space. -/
theorem wdro_dual_eq {Z : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] {p : ℝ≥0} (hp : 1 ≤ p) (ε : ℝ≥0)
    (D' : ProbabilityMeasure Z) {f : Z → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_bdd : BddBelow (Set.range f)) :
    ⨆ Q ∈ wassersteinBall p ε D', ((∫ z, f z ∂(Q : Measure Z) : ℝ) : EReal) =
      ⨅ (l : ℝ) (_ : 0 ≤ l),
        ((l * (ε : ℝ) ^ (p : ℝ) +
          ∫ z, sSup ((fun ξ ↦ f ξ - l * dist z ξ ^ (p : ℝ)) '' Set.univ)
            ∂(D' : Measure Z) : ℝ) : EReal) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    simpa only [ne_eq, ENNReal.coe_eq_zero] using (zero_lt_one.trans_le hp).ne'
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le (NNReal.coe_le_coe.2 hp)
  refine le_antisymm (iSup₂_le fun Q hQ ↦ le_iInf₂ fun l hl ↦ ?_) ?_
  · obtain ⟨hφ_usc, hφ_bdd⟩ := wdroInner_usc_and_bddBelow p hf_usc hf_bdd hl
    simpa only [← wdroInner_def] using
      wdro_dual_weak hp ε hQ hf_usc hf_bdd hφ_usc hφ_bdd hl (le_wdroInner p hf_usc)
  let Pi0 : Set (ProbabilityMeasure (Z × Z)) := {π | π.map Prod.fst = D'}
  have hdiag_meas : Measurable (fun z : Z ↦ (z, z)) := measurable_id.prodMk measurable_id
  let πDiag : ProbabilityMeasure (Z × Z) := D'.map (fun z ↦ (z, z))
  have hDiag_mem : πDiag ∈ Pi0 := ProbabilityMeasure.toMeasure_injective (by
    simp [πDiag, Measure.map_map measurable_fst hdiag_meas, Function.comp_def])
  have hPi0_comp : IsCompact Pi0 :=
    (isClosed_eq (ProbabilityMeasure.continuous_map_of_measurable continuous_fst measurable_fst)
      continuous_const).isCompact
  have hPi0_conv : Convex ℝ≥0
      (((↑) : ProbabilityMeasure (Z × Z) → Measure (Z × Z)) '' Pi0) := by
    rintro _ ⟨π₁, hπ₁, rfl⟩ _ ⟨π₂, hπ₂, rfl⟩ a b _ _ hab
    refine ⟨⟨a • (π₁ : Measure (Z × Z)) + b • (π₂ : Measure (Z × Z)), ⟨by
        simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
          ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩,
      ProbabilityMeasure.toMeasure_injective ?_, rfl⟩
    change (a • (π₁ : Measure (Z × Z)) + b • (π₂ : Measure (Z × Z))).map Prod.fst =
      (D' : Measure Z)
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
      ← ProbabilityMeasure.toMeasure_map (ν := π₁), hπ₁,
      ← ProbabilityMeasure.toMeasure_map (ν := π₂), hπ₂, ← add_smul, hab, one_smul]
    · exact measurable_fst.aemeasurable
    · exact measurable_fst.aemeasurable
  let emb := ProbabilityMeasure.toWeakDualBCF (Ω := Z × Z)
  let Y : Set (WeakDual ℝ ((Z × Z) →ᵇ ℝ)) := emb '' Pi0
  let invProb := weakDualInv πDiag
  let K (l : ℝ) (y : WeakDual ℝ ((Z × Z) →ᵇ ℝ)) : ℝ :=
    l * (ε : ℝ) ^ (p : ℝ) +
      ∫ w : Z × Z, (f w.2 - l * dist w.1 w.2 ^ (p : ℝ)) ∂(invProb y : Measure (Z × Z))
  obtain ⟨qMax, hqMax⟩ := exists_max_of_usc_compact (Z := Z × Z)
    (continuous_dist.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg p)).upperSemicontinuous
  have hdist_int (π : ProbabilityMeasure (Z × Z)) :
      Integrable (fun w : Z × Z ↦ dist w.1 w.2 ^ (p : ℝ)) (π : Measure (Z × Z)) :=
    Integrable.of_mem_Icc 0 (dist qMax.1 qMax.2 ^ (p : ℝ))
      (continuous_dist.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg p)).aemeasurable
      (.of_forall fun w ↦ ⟨Real.rpow_nonneg dist_nonneg _, hqMax w⟩)
  have hf2_int (π : ProbabilityMeasure (Z × Z)) :
      Integrable (fun w : Z × Z ↦ f w.2) (π : Measure (Z × Z)) :=
    integrable_snd_of_usc hf_usc hf_bdd (π : Measure (Z × Z))
  have hK_aff_l (y : WeakDual ℝ ((Z × Z) →ᵇ ℝ)) (l : ℝ) :
      K l y = (∫ w, f w.2 ∂(invProb y : Measure (Z × Z))) +
        l * ((ε : ℝ) ^ (p : ℝ) -
          ∫ w, dist w.1 w.2 ^ (p : ℝ) ∂(invProb y : Measure (Z × Z))) := by
    dsimp [K]; rw [integral_sub (hf2_int _) ((hdist_int _).const_mul l), integral_const_mul]; ring
  have hK_usc_y : ∀ l ∈ Ici (0 : ℝ), UpperSemicontinuousOn (fun y ↦ K l y) Y := by
    intro l (hl : 0 ≤ l)
    obtain ⟨hg_usc, hg_bdd⟩ := wdro_kernel_usc_bddBelow p hf_usc hf_bdd hl
    exact continuousOn_const.upperSemicontinuousOn.add fun y hy r hr ↦
      (continuousOn_weakDualInv πDiag Pi0 y hy).eventually
        (upperSemicontinuous_integral_probabilityMeasure hg_usc hg_bdd (invProb y) r hr)
  have hK_qconc_y : ∀ l ∈ Ici (0 : ℝ), QuasiconcaveOn ℝ Y (fun y ↦ K l y) := by
    intro l _
    refine ConcaveOn.quasiconcaveOn ⟨convex_image_toWeakDualBCF_of_convex_toMeasure hPi0_conv, ?_⟩
    rintro _ ⟨π₁, -, rfl⟩ _ ⟨π₂, -, rfl⟩ a b ha hb hab
    dsimp [K, invProb, emb]
    rw [weakDualInv_aff πDiag ha hb hab, weakDualInv_apply, weakDualInv_apply]
    have hg_int (π : ProbabilityMeasure (Z × Z)) :
        Integrable (fun w : Z × Z ↦ f w.2 - l * dist w.1 w.2 ^ (p : ℝ)) (π : Measure (Z × Z)) :=
      (hf2_int π).sub ((hdist_int π).const_mul l)
    rw [integral_add_measure ((hg_int _).smul_measure_nnreal) ((hg_int _).smul_measure_nnreal),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]
    exact (by linear_combination (-(l * (ε : ℝ) ^ (p : ℝ))) * hab : _ = _).ge
  obtain ⟨yStar, hyStar, hminimax⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
      (⟨emb πDiag, πDiag, hDiag_mem, rfl⟩ : Y.Nonempty)
      (convex_image_toWeakDualBCF_of_convex_toMeasure hPi0_conv)
      (hPi0_comp.image continuous_toWeakDualBCF)
      (fun y _ ↦ (show Continuous fun l : ℝ ↦ K l y by
        rw [funext (hK_aff_l y)]
        exact continuous_const.add
          (continuous_id.mul continuous_const)).continuousOn.lowerSemicontinuousOn)
      (fun y _ ↦ ConvexOn.quasiconvexOn ⟨convex_Ici 0, fun l₁ _ l₂ _ a b ha hb hab ↦ by
        have heq : K (a * l₁ + b * l₂) y = a * K l₁ y + b * K l₂ y := by
          simp only [hK_aff_l y]
          linear_combination (-(∫ w, f w.2 ∂(invProb y : Measure (Z × Z)))) * hab
        exact heq.le⟩)
      hK_usc_y hK_qconc_y
  rcases hyStar with ⟨πStar, hπStar, rfl⟩
  have hmoment_le : ∫ w : Z × Z, dist w.1 w.2 ^ (p : ℝ) ∂(πStar : Measure (Z × Z)) ≤
      (ε : ℝ) ^ (p : ℝ) := by
    by_contra! hgt
    let Δ : ℝ := (∫ w : Z × Z, dist w.1 w.2 ^ (p : ℝ) ∂(πStar : Measure (Z × Z))) -
      (ε : ℝ) ^ (p : ℝ)
    have hΔ : 0 < Δ := sub_pos.2 hgt
    let A : ℝ := ∫ w : Z × Z, f w.2 ∂(πStar : Measure (Z × Z))
    let B : ℝ := ∫ z : Z, f z ∂(D' : Measure Z)
    have hf_diag : ∫ w : Z × Z, f w.2 ∂(πDiag : Measure (Z × Z)) = B := by
      change ∫ w : Z × Z, f w.2 ∂((D' : Measure Z).map fun z ↦ (z, z)) = B
      rw [integral_map hdiag_meas.aemeasurable (hf2_int πDiag).aestronglyMeasurable]
    have hd_diag : ∫ w : Z × Z, dist w.1 w.2 ^ (p : ℝ) ∂(πDiag : Measure (Z × Z)) = 0 := by
      change ∫ w : Z × Z, dist w.1 w.2 ^ (p : ℝ) ∂((D' : Measure Z).map fun z ↦ (z, z)) = 0
      rw [integral_map hdiag_meas.aemeasurable (hdist_int πDiag).aestronglyMeasurable]
      simp [dist_self, Real.zero_rpow hp_pos.ne']
    let l₀ : ℝ := max 0 ((A - B + 1) / Δ)
    have hK_star : K l₀ (emb πStar) ≤ B - 1 := by
      rw [hK_aff_l]; dsimp [invProb, emb]; rw [weakDualInv_apply]
      have hdiv : A - B + 1 ≤ l₀ * Δ := (div_le_iff₀ hΔ).1 (le_max_right 0 _)
      have hdiff : (ε : ℝ) ^ (p : ℝ) -
          ∫ w : Z × Z, dist w.1 w.2 ^ (p : ℝ) ∂(πStar : Measure (Z × Z)) = -Δ := by
        dsimp [Δ]; ring
      rw [hdiff]; change A + l₀ * (-Δ) ≤ _; nlinarith
    have hle2 : (B : EReal) ≤ ⨅ l ∈ Ici (0 : ℝ), ⨆ y ∈ Y, (K l y : EReal) := by
      refine le_iInf₂ fun l hl ↦ le_iSup₂_of_le (emb πDiag) ⟨πDiag, hDiag_mem, rfl⟩ ?_
      rw [EReal.coe_le_coe_iff, hK_aff_l]; dsimp [invProb, emb]
      rw [weakDualInv_apply, hf_diag, hd_diag]
      nlinarith [show (0 : ℝ) ≤ l from hl, Real.rpow_nonneg (NNReal.coe_nonneg ε) (p : ℝ)]
    have hcontra := hle2.trans (hminimax ▸ iInf₂_le l₀ (le_max_left 0 _))
    rw [EReal.coe_le_coe_iff] at hcontra; linarith
  let QStar : ProbabilityMeasure Z := πStar.map Prod.snd
  have hQStar_mem : QStar ∈ wassersteinBall p ε D' := by
    rw [mem_wassersteinBall_iff]
    have hW_pow := TauCeti.wassersteinEDist_rpow_le_lintegral (p := (p : ℝ≥0∞))
      measurable_edist hp0 ENNReal.coe_ne_top ⟨congrArg ProbabilityMeasure.toMeasure hπStar, rfl⟩
    rw [ENNReal.coe_toReal p] at hW_pow
    have hlint_eq : ∫⁻ w : Z × Z, edist w.1 w.2 ^ (p : ℝ) ∂(πStar : Measure (Z × Z)) =
        ENNReal.ofReal (∫ w : Z × Z, dist w.1 w.2 ^ (p : ℝ) ∂(πStar : Measure (Z × Z))) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hdist_int πStar)
        (.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg _)]
      exact lintegral_congr fun w ↦ by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg p)]
    have hW_le_pow : TauCeti.wassersteinEDist (p : ℝ≥0∞) D'.toMeasure QStar.toMeasure ^ (p : ℝ) ≤
        (ε : ℝ≥0∞) ^ (p : ℝ) := by
      calc _ ≤ ENNReal.ofReal (∫ w : Z × Z, dist w.1 w.2 ^ (p : ℝ) ∂(πStar : Measure (Z × Z))) :=
            hlint_eq ▸ hW_pow
        _ ≤ ENNReal.ofReal ((ε : ℝ) ^ (p : ℝ)) := ENNReal.ofReal_le_ofReal hmoment_le
        _ = (ε : ℝ≥0∞) ^ (p : ℝ) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg ε) (NNReal.coe_nonneg p),
              ENNReal.ofReal_coe_nnreal]
    have hrpow := ENNReal.rpow_le_rpow hW_le_pow (one_div_nonneg.2 hp_pos.le)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.rpow_one] at hrpow
  have h_sup_K_ge : ∀ l : ℝ, 0 ≤ l →
      ((l * (ε : ℝ) ^ (p : ℝ) + ∫ z, wdroInner p f l z ∂(D' : Measure Z) : ℝ) : EReal) ≤
        ⨆ y ∈ Y, (K l y : EReal) := by
    intro l hl
    obtain ⟨hF_usc, _⟩ := wdro_kernel_usc_bddBelow p hf_usc hf_bdd hl
    obtain ⟨σ, hσ_meas, -, -, hσ_val⟩ :=
      MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous
        (fun _ ↦ Set.univ_nonempty) (fun _ ↦ isCompact_univ)
        (UpperHemicontinuous.of_forall_isOpen fun _ _ _ hsub ↦ .of_forall fun _ ↦ hsub) hF_usc
    have hσp_meas : Measurable (fun z : Z ↦ (z, σ z)) := measurable_id.prodMk hσ_meas
    let πσ : ProbabilityMeasure (Z × Z) := D'.map (fun z ↦ (z, σ z))
    have hπσ_mem : πσ ∈ Pi0 := ProbabilityMeasure.toMeasure_injective (by
      simp [πσ, Measure.map_map measurable_fst hσp_meas, Function.comp_def])
    have hint_σ : Integrable (fun w : Z × Z ↦ f w.2 - l * dist w.1 w.2 ^ (p : ℝ))
        ((D' : Measure Z).map fun z ↦ (z, σ z)) :=
      (hf2_int πσ).sub ((hdist_int πσ).const_mul l)
    have hK_eq : K l (emb πσ) =
        l * (ε : ℝ) ^ (p : ℝ) + ∫ z, wdroInner p f l z ∂(D' : Measure Z) := by
      dsimp [K, invProb, emb]; rw [weakDualInv_apply]; congr 1
      change ∫ w : Z × Z, (f w.2 - l * dist w.1 w.2 ^ (p : ℝ))
          ∂((D' : Measure Z).map fun z ↦ (z, σ z)) = _
      rw [integral_map hσp_meas.aemeasurable hint_σ.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun z ↦ hσ_val z)
    exact hK_eq ▸ le_iSup₂_of_le (emb πσ) ⟨πσ, hπσ_mem, rfl⟩ le_rfl
  have hQStar_val : ∫ z, f z ∂(QStar : Measure Z) = K 0 (emb πStar) := by
    dsimp [K, invProb, emb]; rw [weakDualInv_apply]
    change ∫ z, f z ∂((πStar : Measure (Z × Z)).map Prod.snd) =
      0 * (ε : ℝ) ^ (p : ℝ) +
        ∫ w : Z × Z, (f w.2 - 0 * dist w.1 w.2 ^ (p : ℝ)) ∂(πStar : Measure (Z × Z))
    rw [integral_map measurable_snd.aemeasurable
      (integrable_of_usc_bddBelow hf_usc hf_bdd
        (Measure.map Prod.snd (πStar : Measure (Z × Z)))).aestronglyMeasurable]
    simp
  calc ⨅ (l : ℝ) (_ : 0 ≤ l),
        ((l * (ε : ℝ) ^ (p : ℝ) +
          ∫ z, sSup ((fun ξ ↦ f ξ - l * dist z ξ ^ (p : ℝ)) '' Set.univ)
            ∂(D' : Measure Z) : ℝ) : EReal)
      ≤ ⨅ l ∈ Ici (0 : ℝ), ⨆ y ∈ Y, (K l y : EReal) :=
        le_iInf₂ fun l hl ↦
          (iInf₂_le l hl).trans (by simpa only [wdroInner_def] using h_sup_K_ge l hl)
    _ = ⨅ l ∈ Ici (0 : ℝ), (K l (emb πStar) : EReal) := hminimax.symm
    _ ≤ ((K 0 (emb πStar) : ℝ) : EReal) := iInf₂_le 0 le_rfl
    _ = ((∫ z, f z ∂(QStar : Measure Z) : ℝ) : EReal) := by rw [hQStar_val]
    _ ≤ ⨆ Q ∈ wassersteinBall p ε D', ((∫ z, f z ∂(Q : Measure Z) : ℝ) : EReal) :=
        le_iSup₂_of_le QStar hQStar_mem le_rfl

end WDRODuality

end Papers.arxiv_2503_04315
