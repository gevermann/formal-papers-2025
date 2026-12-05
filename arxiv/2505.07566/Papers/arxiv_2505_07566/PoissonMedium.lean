module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SpatialMixing
public import Papers.arxiv_2505_07566.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Stationary Mixing Poisson--Boolean Random Medium Construction

Constructs a genuine stationary, translation-invariant, spatially $\alpha$-mixing random
refractive index medium from a unit-rate Poisson--Boolean model on $\mathbb{R}^d$ ($d \ge 1$)
under standard Lean axioms, establishing joint satisfiability of the standing random-medium
hypotheses in Sections 2.5 and 4.3--4.4 and Appendix A of Garnier--Giovangigli--Goepfert--Millien
(`arXiv:2505.07566`).

## Main declarations

* `exists_stationary_mixing_medium`: constructs a stationary spatially $\alpha$-mixing
  Poisson--Boolean refractive index field on $\mathbb{R}^d$ ($d \ge 1$) with
  $0 < n_- < n^\star < n_+$, mean $n^\star$, compactly supported mixing profile $\varphi$,
  decaying covariance majorant $\Phi$ with finite moments of all orders $p \ge 0$, and strictly
  positive covariance integral $\int_{\mathbb{R}^d} C(x)\,\mathrm{d}x > 0$.

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`)
Section 2.3 and Appendix A.
-/

noncomputable section

namespace Papers.arxiv_2505_07566

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise Topology

section PoissonBooleanMedium

open TauCeti.Probability

private structure PoissonPointSpace (d : ℕ) where
  toMeasure : Measure (EuclideanSpace ℝ (Fin d))
  isLocallyFinite : IsLocallyFiniteMeasure toMeasure

private lemma poissonPointSpace_ext {d : ℕ} {ω₁ ω₂ : PoissonPointSpace d}
    (h : ω₁.toMeasure = ω₂.toMeasure) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; congr

local instance instMeasurableSpacePoissonPointSpace (d : ℕ) :
    MeasurableSpace (PoissonPointSpace d) :=
  MeasurableSpace.comap PoissonPointSpace.toMeasure inferInstance

private lemma measurable_poissonToMeasure (d : ℕ) :
    Measurable (PoissonPointSpace.toMeasure :
      PoissonPointSpace d → Measure (EuclideanSpace ℝ (Fin d))) :=
  measurable_iff_comap_le.mpr le_rfl

private lemma measurableEmbedding_poissonToMeasure (d : ℕ) :
    MeasurableEmbedding (PoissonPointSpace.toMeasure :
      PoissonPointSpace d → Measure (EuclideanSpace ℝ (Fin d))) where
  injective _ _ h := poissonPointSpace_ext h
  measurable := measurable_poissonToMeasure d
  measurableSet_image' A hA := by
    obtain ⟨B, hB, rfl⟩ := hA
    have hrange : Set.range (PoissonPointSpace.toMeasure :
        PoissonPointSpace d → Measure (EuclideanSpace ℝ (Fin d))) =
        {μ : Measure (EuclideanSpace ℝ (Fin d)) | IsLocallyFiniteMeasure μ} := by
      ext μ
      exact ⟨fun ⟨ω, hω⟩ ↦ hω ▸ ω.isLocallyFinite, fun hμ ↦ ⟨⟨μ, hμ⟩, rfl⟩⟩
    rw [Set.image_preimage_eq_inter_range, hrange]
    exact hB.inter MeasureTheory.measurableSet_isLocallyFiniteMeasure

private lemma isLocallyFiniteMeasure_map_sub {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (_hμ : IsLocallyFiniteMeasure μ) (y : E) :
    IsLocallyFiniteMeasure (μ.map fun x : E ↦ x - y) := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨U, hzU, hU_open, hU_lt⟩ := μ.exists_isOpen_measure_lt_top (z + y)
  let V : Set E := (fun x : E ↦ x + y) ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage (continuous_id.add continuous_const)
  have hpre : (fun x : E ↦ x - y) ⁻¹' V = U := by ext x; simp [V]
  refine ⟨V, hV_open.mem_nhds (by simpa [V] using hzU), ?_⟩
  rw [Measure.map_apply (continuous_sub_right y).measurable hV_open.measurableSet, hpre]
  exact hU_lt

local instance instAddActionPoissonPointSpace (d : ℕ) :
    AddAction (EuclideanSpace ℝ (Fin d)) (PoissonPointSpace d) where
  vadd y ω :=
    ⟨ω.toMeasure.map (fun x ↦ x - y),
      isLocallyFiniteMeasure_map_sub ω.toMeasure ω.isLocallyFinite y⟩
  zero_vadd ω := poissonPointSpace_ext (by
    change ω.toMeasure.map (fun x ↦ x - (0 : EuclideanSpace ℝ (Fin d))) = ω.toMeasure
    simp only [sub_zero, Measure.map_id'])
  add_vadd y₁ y₂ ω := poissonPointSpace_ext (by
    change ω.toMeasure.map (fun x ↦ x - (y₁ + y₂)) =
      (ω.toMeasure.map (fun x ↦ x - y₂)).map (fun x ↦ x - y₁)
    rw [Measure.map_map (continuous_sub_right y₁).measurable
      (continuous_sub_right y₂).measurable]
    congr 1; ext x; dsimp only [Function.comp_apply]; abel_nf)

private lemma measurable_measure_open_section {E : Type*} [Nonempty E] [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {O : Set (E × E)} (hO : IsOpen O) :
    Measurable fun p : Measure E × E ↦ p.1 {x | (x, p.2) ∈ O} := by
  classical
  let B := TopologicalSpace.countableBasis E
  have _ : Countable B := (TopologicalSpace.countable_countableBasis E).to_subtype
  have _ : Nonempty B := by
    obtain ⟨x⟩ := ‹Nonempty E›
    obtain ⟨u, huB, _, _⟩ :=
      (TopologicalSpace.isBasis_countableBasis E).mem_nhds_iff.mp (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    exact ⟨⟨u, huB⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (B × B)
  let A (n : ℕ) : Set E :=
    if ((g n).1 : Set E) ×ˢ ((g n).2 : Set E) ⊆ O then ((g n).1 : Set E) else ∅
  let C (n : ℕ) : Set E :=
    if ((g n).1 : Set E) ×ˢ ((g n).2 : Set E) ⊆ O then ((g n).2 : Set E) else ∅
  have hA_open (n : ℕ) : IsOpen (A n) := by
    dsimp [A]; split_ifs
    · exact TopologicalSpace.isOpen_of_mem_countableBasis (g n).1.2
    · exact isOpen_empty
  have hC_open (n : ℕ) : IsOpen (C n) := by
    dsimp [C]; split_ifs
    · exact TopologicalSpace.isOpen_of_mem_countableBasis (g n).2.2
    · exact isOpen_empty
  have hO_eq : O = ⋃ n : ℕ, A n ×ˢ C n := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_prod]
    constructor
    · intro hxy
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp
        (by rw [← nhds_prod_eq]; exact hO.mem_nhds hxy : O ∈ 𝓝 x ×ˢ 𝓝 y)
      obtain ⟨u, huB, hxu, huU⟩ := (TopologicalSpace.isBasis_countableBasis E).mem_nhds_iff.mp hU
      obtain ⟨v, hvB, hyv, hvV⟩ := (TopologicalSpace.isBasis_countableBasis E).mem_nhds_iff.mp hV
      obtain ⟨n, hn⟩ := hg (⟨u, huB⟩, ⟨v, hvB⟩)
      have huv_O : u ×ˢ v ⊆ O := (Set.prod_mono huU hvV).trans hUV
      exact ⟨n, by simp [A, C, hn, huv_O, hxu, hyv]⟩
    · rintro ⟨n, hxn, hyn⟩
      dsimp [A, C] at hxn hyn
      split_ifs at hxn hyn with hsub
      · exact hsub ⟨hxn, hyn⟩
      · exact False.elim hxn
  let W (k : ℕ) (y : E) : Set E := ⋃ i : Fin k, if y ∈ C i then A i else ∅
  have hW_meas (k : ℕ) : Measurable fun p : Measure E × E ↦ p.1 (W k p.2) := by
    let mask (y : E) : Fin k → Bool := fun i ↦ if y ∈ C i then true else false
    have hmask : Measurable mask :=
      measurable_pi_iff.mpr fun i ↦
        Measurable.ite (hC_open i).measurableSet measurable_const measurable_const
    let S (v : Fin k → Bool) : Set E := ⋃ i : Fin k, if v i = true then A i else ∅
    have hS_meas (v : Fin k → Bool) : MeasurableSet (S v) :=
      (isOpen_iUnion fun i ↦ by split_ifs <;> [exact hA_open i; exact isOpen_empty]).measurableSet
    have hdecomp : (fun p : Measure E × E ↦ p.1 (W k p.2)) = fun p ↦
        ∑ v : Fin k → Bool,
          ((Set.univ : Set (Measure E)) ×ˢ {y : E | mask y = v}).indicator
            (fun q : Measure E × E ↦ q.1 (S v)) p := by
      ext ⟨μ, y⟩
      rw [Finset.sum_eq_single (mask y)]
      · have hWS : W k y = S (mask y) := by ext x; simp [W, S, mask]
        rw [Set.indicator_of_mem (by simp), hWS]
      · intro v _ hv
        exact Set.indicator_of_notMem (by simp [hv.symm]) _
      · simp
    rw [hdecomp]
    refine Finset.measurable_sum _ fun v _ ↦ ?_
    have hm_set : MeasurableSet ((Set.univ : Set (Measure E)) ×ˢ {y : E | mask y = v}) :=
      MeasurableSet.univ.prod ((measurableSet_singleton v).preimage hmask)
    exact ((Measure.measurable_coe (hS_meas v)).comp measurable_fst).indicator hm_set
  have hsup : (fun p : Measure E × E ↦ p.1 {x | (x, p.2) ∈ O}) =
      fun p ↦ ⨆ k : ℕ, p.1 (W k p.2) := by
    ext ⟨μ, y⟩
    have hmono : Monotone (fun k ↦ W k y) := fun k₁ k₂ hk x hx ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hk⟩, hi⟩
    have hunion : (⋃ k : ℕ, W k y) = {x | (x, y) ∈ O} := by
      ext x
      rw [Set.mem_iUnion, Set.mem_ofPred_eq, hO_eq]
      simp only [Set.mem_iUnion, Set.mem_prod]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hk
        by_cases hy : y ∈ C i
        · simp only [hy, ↓reduceIte] at hi; exact ⟨i.1, hi, hy⟩
        · simp [hy] at hi
      · rintro ⟨m, hxm, hym⟩
        exact ⟨m + 1, Set.mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_self m⟩, by simp [hym, hxm]⟩⟩
    rw [← hunion]
    exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop hmono)
      (tendsto_atTop_iSup fun k₁ k₂ hk ↦ measure_mono (hmono hk))
  rw [hsup]
  exact Measurable.iSup hW_meas

private lemma measurable_vadd_poissonPointSpace (d : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × PoissonPointSpace d ↦ p.1 +ᵥ p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  change Measurable (fun p : E × PoissonPointSpace d ↦ p.1 +ᵥ p.2)
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun p : E × PoissonPointSpace d ↦ p.1 +ᵥ p.2)
      (MeasurableSpace.comap PoissonPointSpace.toMeasure inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  refine Measurable.measure_of_isPiSystem_of_iUnion
    (C := {O : Set E | IsOpen O}) (B := fun n : ℕ ↦ Metric.ball (0 : E) n)
    (BorelSpace.measurable_eq (α := E))
    (fun _ h₁ _ h₂ _ ↦ Set.mem_ofPred.mpr ((Set.mem_ofPred.mp h₁).inter (Set.mem_ofPred.mp h₂)))
    (fun _ ↦ Set.mem_ofPred.mpr isOpen_ball) ?_ ?_ ?_
  · ext x; simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
    exact exists_nat_gt ‖x‖
  · intro p n
    have hpre : (fun x : E ↦ x - p.1) ⁻¹' Metric.ball (0 : E) n = Metric.ball p.1 n := by
      ext x; simp [dist_eq_norm]
    change (p.2.toMeasure.map (fun x ↦ x - p.1)) (Metric.ball (0 : E) n) ≠ ∞
    rw [Measure.map_apply (continuous_sub_right p.1).measurable isOpen_ball.measurableSet, hpre]
    have _ := p.2.isLocallyFinite
    exact ((measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall p.1 n).measure_lt_top).ne
  · intro O hO
    have hO' : IsOpen {q : E × E | q.1 - q.2 ∈ O} :=
      (Set.mem_ofPred.mp hO).preimage (continuous_fst.sub continuous_snd)
    have heq : (fun p : E × PoissonPointSpace d ↦ ((p.1 +ᵥ p.2).toMeasure) O) =
        fun p ↦ p.2.toMeasure {x : E | (x, p.1) ∈ {q : E × E | q.1 - q.2 ∈ O}} := by
      ext p
      change (p.2.toMeasure.map (fun x ↦ x - p.1)) O = _
      rw [Measure.map_apply (continuous_sub_right p.1).measurable
        (Set.mem_ofPred.mp hO).measurableSet]
      rfl
    change Measurable fun p : E × PoissonPointSpace d ↦ ((p.1 +ᵥ p.2).toMeasure) O
    rw [heq]
    exact (measurable_measure_open_section hO').comp
      ((measurable_poissonToMeasure d).comp measurable_snd |>.prodMk measurable_fst)

private def poissonBoolMeasure (d : ℕ) : Measure (PoissonPointSpace d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).poissonLaw.comap PoissonPointSpace.toMeasure

private lemma map_poissonToMeasure_poissonBoolMeasure (d : ℕ) :
    (poissonBoolMeasure d).map PoissonPointSpace.toMeasure =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).poissonLaw := by
  let Λ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have hPRM0 : IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun _ hf ↦ Measure.laplaceFunctional_poissonLaw Λ hf
  have hrange : Set.range (PoissonPointSpace.toMeasure :
      PoissonPointSpace d → Measure (EuclideanSpace ℝ (Fin d))) =
      {μ : Measure (EuclideanSpace ℝ (Fin d)) | IsLocallyFiniteMeasure μ} := by
    ext μ; exact ⟨fun ⟨ω, hω⟩ ↦ hω ▸ ω.isLocallyFinite, fun hμ ↦ ⟨⟨μ, hμ⟩, rfl⟩⟩
  have hae : ∀ᵐ μ ∂Λ.poissonLaw,
      μ ∈ Set.range (PoissonPointSpace.toMeasure :
        PoissonPointSpace d → Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [hrange]
    exact hPRM0.ae_isLocallyFiniteMeasure
  dsimp only [poissonBoolMeasure]
  rw [(measurableEmbedding_poissonToMeasure d).map_comap,
    Measure.restrict_eq_self_of_ae_mem hae]

private lemma isPoissonRandomMeasure_poissonBoolMeasure (d : ℕ) :
    IsPoissonRandomMeasure (poissonBoolMeasure d) PoissonPointSpace.toMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine isPoissonRandomMeasure_of_laplaceFunctional (measurable_poissonToMeasure d) fun f hf ↦ ?_
  have hL : (poissonBoolMeasure d).laplaceFunctional PoissonPointSpace.toMeasure f =
      ((poissonBoolMeasure d).map PoissonPointSpace.toMeasure).laplaceFunctional id f := by
    rw [Measure.laplaceFunctional_def, Measure.laplaceFunctional_def,
      lintegral_map _ (measurable_poissonToMeasure d)]
    · rfl
    · exact ENNReal.continuous_coe.measurable.comp
        (ENNReal.continuous_expNeg.measurable.comp (Measure.measurable_lintegral hf))
  rw [hL, map_poissonToMeasure_poissonBoolMeasure, Measure.laplaceFunctional_poissonLaw _ hf]

private lemma measurePreserving_vadd_poissonBoolMeasure (d : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun ω : PoissonPointSpace d ↦ y +ᵥ ω)
      (poissonBoolMeasure d) (poissonBoolMeasure d) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmeas : Measurable (fun ω : PoissonPointSpace d ↦ y +ᵥ ω) :=
    (measurable_vadd_poissonPointSpace d).comp (measurable_const.prodMk measurable_id)
  refine ⟨hmeas, ?_⟩
  have hmap_sub : Measurable (fun μ : Measure E ↦ μ.map (fun x : E ↦ x - y)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun μ : Measure E ↦ (μ.map (fun x : E ↦ x - y)) s) =
        fun μ ↦ μ ((fun x : E ↦ x - y) ⁻¹' s) :=
      funext fun μ ↦ Measure.map_apply (continuous_sub_right y).measurable hs
    rw [heq]
    exact Measure.measurable_coe ((continuous_sub_right y).measurable hs)
  have hpush : ((poissonBoolMeasure d).map (fun ω ↦ y +ᵥ ω)).map PoissonPointSpace.toMeasure =
      (poissonBoolMeasure d).map PoissonPointSpace.toMeasure := by
    let Λ : Measure E := volume
    have _ : IsProbabilityMeasure Λ.poissonLaw :=
      (isPoissonRandomMeasure_of_laplaceFunctional measurable_id
        fun _ hf ↦ Measure.laplaceFunctional_poissonLaw Λ hf).isProbabilityMeasure
    rw [Measure.map_map (measurable_poissonToMeasure d) hmeas]
    have hcomp : PoissonPointSpace.toMeasure ∘ (fun ω : PoissonPointSpace d ↦ y +ᵥ ω) =
        (fun μ : Measure E ↦ μ.map (fun x : E ↦ x - y)) ∘ PoissonPointSpace.toMeasure := rfl
    rw [hcomp, ← Measure.map_map hmap_sub (measurable_poissonToMeasure d),
      map_poissonToMeasure_poissonBoolMeasure]
    conv_rhs => rw [← Measure.map_id (μ := Λ.poissonLaw)]
    refine Measure.map_eq_of_laplaceFunctional_eq hmap_sub.aemeasurable measurable_id.aemeasurable
      fun f hf ↦ ?_
    rw [Measure.laplaceFunctional_map_measure _ _ (continuous_sub_right y).measurable hf]
    change Λ.poissonLaw.laplaceFunctional id (f ∘ fun x ↦ x - y) =
      Λ.poissonLaw.laplaceFunctional id f
    rw [Measure.laplaceFunctional_poissonLaw _ (hf.comp (continuous_sub_right y).measurable),
      Measure.laplaceFunctional_poissonLaw _ hf]
    congr 2
    exact lintegral_sub_right_eq_self (fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) y
  ext A hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply (measurable_poissonToMeasure d) hB,
    ← Measure.map_apply (measurable_poissonToMeasure d) hB, hpush]

private lemma measurableSet_mem_grainBall (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet {ω : PoissonPointSpace d | ω.toMeasure (Metric.ball x 1) ≠ 0} :=
  (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage
    ((Measure.measurable_coe isOpen_ball.measurableSet).comp (measurable_poissonToMeasure d))

private def grainInd (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (ω : PoissonPointSpace d) : ℝ :=
  {ω' : PoissonPointSpace d | ω'.toMeasure (Metric.ball x 1) ≠ 0}.indicator 1 ω

private lemma grainInd_eq_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {ω : PoissonPointSpace d}
    (h : ω.toMeasure (Metric.ball x 1) ≠ 0) : grainInd d x ω = 1 := by
  rw [grainInd, Set.indicator_of_mem h, Pi.one_apply]

private lemma grainInd_eq_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {ω : PoissonPointSpace d}
    (h : ω.toMeasure (Metric.ball x 1) = 0) : grainInd d x ω = 0 := by
  rw [grainInd, Set.indicator_of_notMem (by simp [h])]

private lemma grainInd_eq_indicator_set (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    grainInd d x =
      {ω : PoissonPointSpace d | ω.toMeasure (Metric.ball x 1) ≠ 0}.indicator 1 := rfl

private def poissonBoolField (d : ℕ) (nStar : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ω : PoissonPointSpace d) : ℝ :=
  let v := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let p0 := Real.exp (-v)
  nStar + (nStar / 2) * (grainInd d x ω - (1 - p0))

private lemma measurable_grainInd (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (grainInd d x) := by
  rw [grainInd_eq_indicator_set]
  exact measurable_const.indicator (measurableSet_mem_grainBall d x)

private lemma measurable_uncurry_poissonBoolField (d : ℕ) (nStar : ℝ) :
    Measurable (Function.uncurry (poissonBoolField d nStar)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let O : Set (E × E) := {q | dist q.1 q.2 < 1}
  have hO : IsOpen O := isOpen_lt continuous_dist continuous_const
  have hm_sec : Measurable fun p : E × PoissonPointSpace d ↦
      p.2.toMeasure {c | (c, p.1) ∈ O} :=
    (measurable_measure_open_section hO).comp
      ((measurable_poissonToMeasure d).comp measurable_snd |>.prodMk measurable_fst)
  have hset_eq : {p : E × PoissonPointSpace d |
      p.2.toMeasure (Metric.ball p.1 1) ≠ 0} =
      {p : E × PoissonPointSpace d | p.2.toMeasure {c | (c, p.1) ∈ O} ≠ 0} := by
    ext ⟨x, ω⟩
    have hb : {c : E | (c, x) ∈ O} = Metric.ball x 1 := by ext c; simp [O]
    change ω.toMeasure (Metric.ball x 1) ≠ 0 ↔ ω.toMeasure {c | (c, x) ∈ O} ≠ 0
    rw [hb]
  have hm_set : MeasurableSet {p : E × PoissonPointSpace d |
      p.2.toMeasure (Metric.ball p.1 1) ≠ 0} := by
    rw [hset_eq]
    exact (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage hm_sec
  have hind_eq : (fun p : E × PoissonPointSpace d ↦ grainInd d p.1 p.2) =
      {p : E × PoissonPointSpace d | p.2.toMeasure (Metric.ball p.1 1) ≠ 0}.indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext ⟨x, ω⟩
    change grainInd d x ω = _
    by_cases h : ω.toMeasure (Metric.ball x 1) = 0
    · rw [grainInd_eq_zero h, Set.indicator_of_notMem (by simp [h])]
    · rw [grainInd_eq_one h, Set.indicator_of_mem (s := {p | _}) (by exact h)]
  have hm_ind : Measurable fun p : E × PoissonPointSpace d ↦ grainInd d p.1 p.2 := by
    rw [hind_eq]
    exact measurable_const.indicator hm_set
  exact measurable_const.add (measurable_const.mul (hm_ind.sub measurable_const))

private lemma ennreal_expNeg_ofReal_toReal {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞)).toReal = Real.exp (-r) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hr, ENNReal.expNeg_coe, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.exp_pos _).le]
  rfl

private lemma poisson_measure_eq_zero_eq_expNeg {d : ℕ} {X : Type*} [MeasurableSpace X]
    {P : Measure (PoissonPointSpace d)} {N : PoissonPointSpace d → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) :
    P {ω | N ω A = 0} = (ENNReal.expNeg (Λ A) : ℝ≥0∞) := by
  rw [← P.laplaceFunctional_indicator_top h.measurable hA,
    h.laplaceFunctional_eq_expNeg (measurable_const.indicator hA)]
  have hfun : (fun x ↦ 1 - (ENNReal.expNeg (A.indicator (fun _ ↦ (∞ : ℝ≥0∞)) x) : ℝ≥0∞)) =
      A.indicator 1 := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hfun, lintegral_indicator_one hA]

private lemma volume_ball_unit (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball x 1) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ -x + z) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 = Metric.ball x 1 := by
    ext z; simp [dist_eq_norm, sub_eq_neg_add]
  rw [← hpre]
  exact (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (-x)).measure_preimage isOpen_ball.measurableSet.nullMeasurableSet

private lemma integral_ind_poissonBoolMeasure (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, grainInd d x ω ∂poissonBoolMeasure d) =
      1 - Real.exp (-volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hPRM := isPoissonRandomMeasure_poissonBoolMeasure d
  let _ := hPRM.isProbabilityMeasure
  let A : Set (PoissonPointSpace d) :=
    {ω | ω.toMeasure (Metric.ball x 1) ≠ 0}
  have hmA : MeasurableSet A := measurableSet_mem_grainBall d x
  rw [grainInd_eq_indicator_set, integral_indicator_one hmA, Measure.real_def]
  have hmA_compl : MeasurableSet {ω : PoissonPointSpace d | ω.toMeasure (Metric.ball x 1) = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe isOpen_ball.measurableSet).comp
      (measurable_poissonToMeasure d)) measurable_const
  have hPA : poissonBoolMeasure d A =
      1 - (ENNReal.expNeg ((volume : Measure E) (Metric.ball x 1)) : ℝ≥0∞) := by
    have hA_eq : A = {ω : PoissonPointSpace d | ω.toMeasure (Metric.ball x 1) = 0}ᶜ := rfl
    rw [hA_eq, prob_compl_eq_one_sub hmA_compl,
      poisson_measure_eq_zero_eq_expNeg hPRM isOpen_ball.measurableSet]
  have hball_vol : (volume : Measure E) (Metric.ball x 1) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1)) := by
    rw [volume_ball_unit d x, Measure.real_def,
      ENNReal.ofReal_toReal isBounded_ball.measure_lt_top.ne]
  rw [hPA, hball_vol, ENNReal.toReal_sub_of_le (by exact_mod_cast ENNReal.expNeg_le_one _)
    ENNReal.one_ne_top, ENNReal.toReal_one,
    ennreal_expNeg_ofReal_toReal measureReal_nonneg]

private lemma integral_ind_mul_poissonBoolMeasure (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, grainInd d x ω * grainInd d 0 ω ∂poissonBoolMeasure d) =
      1 - 2 * Real.exp (-volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) +
        Real.exp (-volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 *
          Real.exp (volume.real (Metric.ball x 1 ∩ Metric.ball 0 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let P := poissonBoolMeasure d
  have hPRM := isPoissonRandomMeasure_poissonBoolMeasure d
  let _ := hPRM.isProbabilityMeasure
  let A : Set (PoissonPointSpace d) := {ω | ω.toMeasure (Metric.ball x 1) ≠ 0}
  let B : Set (PoissonPointSpace d) := {ω | ω.toMeasure (Metric.ball (0 : E) 1) ≠ 0}
  have hmA : MeasurableSet A := measurableSet_mem_grainBall d x
  have hmB : MeasurableSet B := measurableSet_mem_grainBall d 0
  have hprod_eq : (fun ω : PoissonPointSpace d ↦ grainInd d x ω * grainInd d 0 ω) =
      (A ∩ B).indicator 1 := by
    ext ω
    by_cases hx : ω.toMeasure (Metric.ball x 1) = 0 <;>
      by_cases h0 : ω.toMeasure (Metric.ball (0 : E) 1) = 0
    · rw [grainInd_eq_zero hx, zero_mul,
        Set.indicator_of_notMem (s := A ∩ B) fun h ↦ h.1 hx]
    · rw [grainInd_eq_zero hx, zero_mul,
        Set.indicator_of_notMem (s := A ∩ B) fun h ↦ h.1 hx]
    · rw [grainInd_eq_zero h0, mul_zero,
        Set.indicator_of_notMem (s := A ∩ B) fun h ↦ h.2 h0]
    · rw [grainInd_eq_one hx, grainInd_eq_one h0, mul_one,
        Set.indicator_of_mem (s := A ∩ B) ⟨hx, h0⟩, Pi.one_apply]
  rw [hprod_eq, integral_indicator_one (hmA.inter hmB)]
  have hA_real : P.real A = 1 - Real.exp (-volume.real (Metric.ball (0 : E) 1)) := by
    rw [← integral_indicator_one hmA, ← integral_ind_poissonBoolMeasure d x,
      grainInd_eq_indicator_set]
  have hB_real : P.real B = 1 - Real.exp (-volume.real (Metric.ball (0 : E) 1)) := by
    rw [← integral_indicator_one hmB, ← integral_ind_poissonBoolMeasure d 0,
      grainInd_eq_indicator_set]
  let U : Set E := Metric.ball x 1 ∪ Metric.ball (0 : E) 1
  have hU_open : IsOpen U := isOpen_ball.union isOpen_ball
  have hmU_zero : MeasurableSet {ω : PoissonPointSpace d | ω.toMeasure U = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe hU_open.measurableSet).comp
      (measurable_poissonToMeasure d)) measurable_const
  have hAB_set : A ∪ B = {ω : PoissonPointSpace d | ω.toMeasure U = 0}ᶜ := by
    ext ω
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, A, B, U]
    constructor
    · rintro (h | h) h0
      · exact h (measure_mono_null Set.subset_union_left h0)
      · exact h (measure_mono_null Set.subset_union_right h0)
    · intro h
      by_contra hnot
      rw [not_or] at hnot
      push Not at hnot
      exact h (measure_union_null hnot.1 hnot.2)
  have hcap : P (A ∪ B) = 1 - (ENNReal.expNeg ((volume : Measure E) U) : ℝ≥0∞) := by
    rw [hAB_set, prob_compl_eq_one_sub hmU_zero,
      poisson_measure_eq_zero_eq_expNeg hPRM hU_open.measurableSet]
  have hunion_fin : (volume : Measure E) U < ∞ :=
    (isBounded_ball.union isBounded_ball).measure_lt_top
  have hAB_real : P.real (A ∪ B) =
      1 - Real.exp (-volume.real U) := by
    rw [Measure.real_def, hcap, ← ENNReal.ofReal_toReal hunion_fin.ne, ← Measure.real_def,
      ENNReal.toReal_sub_of_le (by exact_mod_cast ENNReal.expNeg_le_one _) ENNReal.one_ne_top,
      ENNReal.toReal_one, ennreal_expNeg_ofReal_toReal measureReal_nonneg]
  have hinc_P : P.real (A ∪ B) + P.real (A ∩ B) = P.real A + P.real B :=
    measureReal_union_add_inter hmB
  have hinc_V : volume.real U + volume.real (Metric.ball x 1 ∩ Metric.ball 0 1) =
      volume.real (Metric.ball x 1) + volume.real (Metric.ball (0 : E) 1) :=
    measureReal_union_add_inter isOpen_ball.measurableSet
      isBounded_ball.measure_lt_top.ne isBounded_ball.measure_lt_top.ne
  have hbx : volume.real (Metric.ball x 1) = volume.real (Metric.ball (0 : E) 1) := by
    rw [Measure.real_def, Measure.real_def, volume_ball_unit d x]
  have hexp_eq : Real.exp (-volume.real U) =
      Real.exp (-volume.real (Metric.ball (0 : E) 1)) ^ 2 *
        Real.exp (volume.real (Metric.ball x 1 ∩ Metric.ball 0 1)) := by
    have harg : -volume.real U =
        (-volume.real (Metric.ball (0 : E) 1) + -volume.real (Metric.ball (0 : E) 1)) +
          volume.real (Metric.ball x 1 ∩ Metric.ball 0 1) := by linarith
    rw [harg, Real.exp_add, Real.exp_add, sq]
  linarith

private lemma memLp_grainInd (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    MemLp (grainInd d z) 2 (poissonBoolMeasure d) := by
  let _ := (isPoissonRandomMeasure_poissonBoolMeasure d).isProbabilityMeasure
  refine MemLp.of_bound (measurable_grainInd d z).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases h : ω.toMeasure (Metric.ball z 1) = 0
  · rw [grainInd_eq_zero h]; norm_num
  · rw [grainInd_eq_one h]; norm_num

private lemma integral_poissonBoolField (d : ℕ) (nStar : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, poissonBoolField d nStar z ω ∂poissonBoolMeasure d = nStar := by
  let P := poissonBoolMeasure d
  let _ := (isPoissonRandomMeasure_poissonBoolMeasure d).isProbabilityMeasure
  let p0 := Real.exp (-volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hn_eq : poissonBoolField d nStar z =
      fun ω ↦ (nStar / 2) * grainInd d z ω + (nStar - (nStar / 2) * (1 - p0)) := by
    ext ω; dsimp only [poissonBoolField, p0]; ring
  rw [hn_eq, integral_add ((memLp_grainInd d z).integrable one_le_two |>.const_mul _)
      (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_ind_poissonBoolMeasure]
  dsimp only [p0]; ring

private lemma memLp_poissonBoolField (d : ℕ) (nStar : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    MemLp (poissonBoolField d nStar z) 2 (poissonBoolMeasure d) := by
  let _ := (isPoissonRandomMeasure_poissonBoolMeasure d).isProbabilityMeasure
  let p0 := Real.exp (-volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hn_eq : poissonBoolField d nStar z =
      fun ω ↦ (nStar / 2) * grainInd d z ω + (nStar - (nStar / 2) * (1 - p0)) := by
    ext ω; dsimp only [poissonBoolField, p0]; ring
  rw [hn_eq]
  exact ((memLp_grainInd d z).const_mul (nStar / 2)).add (memLp_const _)

private lemma poissonBoolField_covariance_eq (d : ℕ) (nStar : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let v := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let p0 := Real.exp (-v)
    fieldCovariance (poissonBoolMeasure d) (poissonBoolField d nStar) x =
      (nStar / 2) ^ 2 * p0 ^ 2 *
        (Real.exp (volume.real (Metric.ball x 1 ∩ Metric.ball 0 1)) - 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let P := poissonBoolMeasure d
  have hPRM := isPoissonRandomMeasure_poissonBoolMeasure d
  let _ := hPRM.isProbabilityMeasure
  let p0 := Real.exp (-volume.real (Metric.ball (0 : E) 1))
  let ind (z : E) (ω : PoissonPointSpace d) : ℝ := grainInd d z ω
  rw [fieldCovariance_apply,
    covariance_eq_sub (memLp_poissonBoolField d nStar x) (memLp_poissonBoolField d nStar 0),
    integral_poissonBoolField, integral_poissonBoolField]
  simp only [Pi.mul_apply]
  have heq : (fun ω ↦ poissonBoolField d nStar x ω * poissonBoolField d nStar 0 ω) =
      fun ω ↦ (nStar / 2) ^ 2 * (ind x ω * ind 0 ω) +
        (nStar / 2) * (nStar - (nStar / 2) * (1 - p0)) * ind x ω +
        (nStar / 2) * (nStar - (nStar / 2) * (1 - p0)) * ind 0 ω +
        (nStar - (nStar / 2) * (1 - p0)) ^ 2 := by
    ext ω; dsimp only [poissonBoolField, ind]; ring
  have hix_int : Integrable (ind x) P := (memLp_grainInd d x).integrable one_le_two
  have hi0_int : Integrable (ind 0) P := (memLp_grainInd d 0).integrable one_le_two
  have hix0_int : Integrable (fun ω ↦ ind x ω * ind 0 ω) P :=
    (memLp_grainInd d x).integrable_mul (memLp_grainInd d 0)
  have h1_int : Integrable (fun ω ↦ (nStar / 2) ^ 2 * (ind x ω * ind 0 ω)) P :=
    hix0_int.const_mul _
  have h2_int : Integrable (fun ω ↦
      (nStar / 2) * (nStar - (nStar / 2) * (1 - p0)) * ind x ω) P := hix_int.const_mul _
  have h3_int : Integrable (fun ω ↦
      (nStar / 2) * (nStar - (nStar / 2) * (1 - p0)) * ind 0 ω) P := hi0_int.const_mul _
  have h12_int : Integrable (fun ω ↦ (nStar / 2) ^ 2 * (ind x ω * ind 0 ω) +
      (nStar / 2) * (nStar - (nStar / 2) * (1 - p0)) * ind x ω) P := h1_int.add h2_int
  have h123_int : Integrable (fun ω ↦ (nStar / 2) ^ 2 * (ind x ω * ind 0 ω) +
      (nStar / 2) * (nStar - (nStar / 2) * (1 - p0)) * ind x ω +
      (nStar / 2) * (nStar - (nStar / 2) * (1 - p0)) * ind 0 ω) P := h12_int.add h3_int
  rw [heq, integral_add h123_int (integrable_const _), integral_add h12_int h3_int,
    integral_add h1_int h2_int, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  have h1 := integral_ind_poissonBoolMeasure d x
  have h2 := integral_ind_poissonBoolMeasure d 0
  have h12 := integral_ind_mul_poissonBoolMeasure d x
  change ∫ ω, ind x ω ∂P = 1 - p0 at h1
  change ∫ ω, ind 0 ω ∂P = 1 - p0 at h2
  change ∫ ω, ind x ω * ind 0 ω ∂P =
    1 - 2 * p0 + p0 ^ 2 * Real.exp (volume.real (Metric.ball x 1 ∩ Metric.ball 0 1)) at h12
  rw [h1, h2, h12]; ring

private lemma fieldSigma_le_comap_restrict (d : ℕ) (nStar : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → PoissonPointSpace d → ℝ)
    (hq_eq : ∀ a ω, q a ω = poissonBoolField d nStar a ω - nStar)
    {A U : Set (EuclideanSpace ℝ (Fin d))}
    (hAU : ∀ a ∈ A, Metric.ball a 1 ⊆ U) :
    fieldSigma q A ≤
      MeasurableSpace.comap (fun ω : PoissonPointSpace d ↦ ω.toMeasure.restrict U)
        inferInstance := by
  rw [fieldSigma_def]
  refine iSup₂_le fun a ha ↦ ?_
  let mU : MeasurableSpace (PoissonPointSpace d) :=
    MeasurableSpace.comap (fun ω : PoissonPointSpace d ↦ ω.toMeasure.restrict U) inferInstance
  have hqa_meas : Measurable[mU] (q a) := by
    have hset : {ω : PoissonPointSpace d | ω.toMeasure (Metric.ball a 1) ≠ 0} =
        (fun ω : PoissonPointSpace d ↦ ω.toMeasure.restrict U) ⁻¹'
          {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball a 1) ≠ 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        Measure.restrict_apply isOpen_ball.measurableSet, Set.inter_eq_left.mpr (hAU a ha)]
    have hm_set : MeasurableSet[mU]
        {ω : PoissonPointSpace d | ω.toMeasure (Metric.ball a 1) ≠ 0} := by
      rw [hset]
      exact ⟨{μ : Measure (EuclideanSpace ℝ (Fin d)) | μ (Metric.ball a 1) ≠ 0},
        (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage
          (Measure.measurable_coe isOpen_ball.measurableSet), rfl⟩
    have hind_m : Measurable[mU] (grainInd d a) := by
      rw [grainInd_eq_indicator_set]
      exact measurable_const.indicator hm_set
    let p0 := Real.exp (-volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    have hq_fn : q a = fun ω ↦ (nStar / 2) * (grainInd d a ω - (1 - p0)) := by
      ext ω; rw [hq_eq a ω]; dsimp only [poissonBoolField, p0]; ring
    rw [hq_fn]
    exact measurable_const.mul (hind_m.sub measurable_const)
  exact hqa_meas.comap_le

private theorem exists_stationary_mixing_medium_aux (d : ℕ) (_hd : 1 ≤ d) (nStar : ℝ)
    (hnStar : 0 < nStar) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : AddAction (EuclideanSpace ℝ (Fin d)) Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (n : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
      (nMin nMax : ℝ) (Φ φ : ℝ → ℝ),
      0 < nMin ∧ nMin < nStar ∧ nStar < nMax ∧
      (∀ x ω, n x ω ∈ Set.Icc nMin nMax) ∧
      (∀ x, ∫ ω, n x ω ∂P = nStar) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ p.1 +ᵥ p.2) ∧
      IsStationaryField P n ∧
      (∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (y +ᵥ ·) P P) ∧
      (∀ r, 0 ≤ φ r) ∧ Antitone φ ∧
      IsSpatialAlphaMixing (fun x ω ↦ n x ω - nStar) P φ ∧
      (∀ q : ℝ, 1 ≤ q →
        MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖z‖ / 2)))
          (ENNReal.ofReal q) volume) ∧
      (∀ r ≥ 0, 0 ≤ Φ r) ∧ AntitoneOn Φ (Set.Ici 0) ∧
      (∀ x, ‖fieldCovariance P n x‖ ≤ Φ ‖x‖) ∧
      (∀ p : ℝ, 0 ≤ p →
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume) ∧
      Measurable (fieldCovariance P n) ∧
      Integrable (fieldCovariance P n) volume ∧
      (∀ x, 0 ≤ fieldCovariance P n x) ∧
      0 < fieldCovariance P n 0 ∧
      (∀ x, 2 ≤ ‖x‖ → fieldCovariance P n x = 0) ∧
      0 < ∫ x, fieldCovariance P n x ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded S →
        ∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧ ∀ ω ∈ A, ∀ x ∈ S, n x ω = nMin) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let P := poissonBoolMeasure d
  have hPRM := isPoissonRandomMeasure_poissonBoolMeasure d
  have hProb : IsProbabilityMeasure P := hPRM.isProbabilityMeasure
  let n := poissonBoolField d nStar
  let v := volume.real (Metric.ball (0 : E) 1)
  let p0 := Real.exp (-v)
  have hv_pos : 0 < v := by
    dsimp only [v]; rw [Measure.real_def]
    exact ENNReal.toReal_pos (isOpen_ball.measure_pos _ (nonempty_ball.mpr zero_lt_one)).ne'
      isBounded_ball.measure_lt_top.ne
  have hp0_pos : 0 < p0 := Real.exp_pos _
  have hp0_lt : p0 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let nMin := nStar - (nStar / 2) * (1 - p0)
  let nMax := nStar + (nStar / 2) * p0
  let Φ : ℝ → ℝ := fun r ↦ if r < 2 then (nStar / 2) ^ 2 else 0
  let φ : ℝ → ℝ := fun r ↦ if r < 2 then 1 else 0
  have hrange : ∀ x ω, n x ω ∈ Set.Icc nMin nMax := fun x ω ↦ by
    dsimp only [n, poissonBoolField, nMin, nMax, v, p0]
    by_cases hx : ω.toMeasure (Metric.ball x 1) = 0
    · simp only [grainInd_eq_zero hx]
      constructor <;> nlinarith
    · simp only [grainInd_eq_one hx]
      constructor <;> nlinarith
  have hmean : ∀ x, ∫ ω, n x ω ∂P = nStar := integral_poissonBoolField d nStar
  have hstat : IsStationaryField P n := by
    refine isStationaryField_iff.mpr ⟨measurable_uncurry_poissonBoolField d nStar, fun x y ↦
      Filter.Eventually.of_forall fun ω ↦ ?_⟩
    have hcov_iff : ω.toMeasure (Metric.ball (x + y) 1) ≠ 0 ↔
        (y +ᵥ ω).toMeasure (Metric.ball x 1) ≠ 0 := by
      change ω.toMeasure (Metric.ball (x + y) 1) ≠ 0 ↔
        (ω.toMeasure.map fun z ↦ z - y) (Metric.ball x 1) ≠ 0
      rw [Measure.map_apply (continuous_sub_right y).measurable isOpen_ball.measurableSet]
      have hpre : (fun z : E ↦ z - y) ⁻¹' Metric.ball x 1 = Metric.ball (x + y) 1 := by
        ext z; simp [dist_eq_norm, sub_sub, add_comm x y]
      rw [hpre]
    have hind_eq : grainInd d (x + y) ω = grainInd d x (y +ᵥ ω) := by
      by_cases h : (y +ᵥ ω).toMeasure (Metric.ball x 1) = 0
      · have h' : ω.toMeasure (Metric.ball (x + y) 1) = 0 := by
          by_contra hx; exact (hcov_iff.mp hx) h
        rw [grainInd_eq_zero h, grainInd_eq_zero h']
      · have h' : ω.toMeasure (Metric.ball (x + y) 1) ≠ 0 := hcov_iff.mpr h
        rw [grainInd_eq_one h, grainInd_eq_one h']
    dsimp only [n, poissonBoolField]; rw [hind_eq]
  have hmix : IsSpatialAlphaMixing (fun x ω ↦ n x ω - nStar) P φ := by
    let q : E → PoissonPointSpace d → ℝ := fun x ω ↦ n x ω - nStar
    have hq_meas : ∀ z : E, Measurable (q z) := fun z ↦
      ((measurable_uncurry_poissonBoolField d nStar).comp
        (measurable_const.prodMk measurable_id)).sub measurable_const
    rw [isSpatialAlphaMixing_iff]
    intro A B r hr
    by_cases hr2 : r < 2
    · simp only [φ, hr2, ↓reduceIte]
      exact (alphaMixing_le_quarter (mA := fieldSigma q A) (mB := fieldSigma q B) (μ := P)
        (fieldSigma_le fun a _ ↦ hq_meas a)).trans (by norm_num)
    · have hr_ge : 2 ≤ r := not_lt.mp hr2
      simp only [φ, hr2, ↓reduceIte]
      let UA : Set E := ⋃ a ∈ A, Metric.ball a 1
      let UB : Set E := ⋃ b ∈ B, Metric.ball b 1
      have hUA_meas : MeasurableSet UA := (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet
      have hUB_meas : MeasurableSet UB := (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet
      have hdisj : Disjoint UA UB := by
        rw [Set.disjoint_iff]
        rintro z ⟨hzA, hzB⟩
        simp only [UA, Set.mem_iUnion, exists_prop, Metric.mem_ball] at hzA
        simp only [UB, Set.mem_iUnion, exists_prop, Metric.mem_ball] at hzB
        obtain ⟨a, ha, hza⟩ := hzA
        obtain ⟨b, hb, hzb⟩ := hzB
        have htri : dist a b ≤ dist a z + dist z b := dist_triangle a z b
        rw [dist_comm a z] at htri
        linarith [hr a ha b hb]
      have hindepFun := hPRM.indepFun_restrict hUA_meas hUB_meas hdisj
      have hmA_le := fieldSigma_le_comap_restrict d nStar q (fun _ _ ↦ rfl)
        (U := UA) (fun a ha ↦ Set.subset_biUnion_of_mem (u := fun z : E ↦ Metric.ball z 1) ha)
      have hmB_le := fieldSigma_le_comap_restrict d nStar q (fun _ _ ↦ rfl)
        (U := UB) (fun b hb ↦ Set.subset_biUnion_of_mem (u := fun z : E ↦ Metric.ball z 1) hb)
      have hindep_m : Indep
          (MeasurableSpace.comap (fun ω : PoissonPointSpace d ↦ ω.toMeasure.restrict UA)
            inferInstance)
          (MeasurableSpace.comap (fun ω : PoissonPointSpace d ↦ ω.toMeasure.restrict UB)
            inferInstance) P := by
        rw [Indep_iff]
        rintro t1 t2 ⟨s1, hs1, rfl⟩ ⟨s2, hs2, rfl⟩
        exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hindepFun) s1 s2 hs1 hs2
      have hindep_sig : Indep (fieldSigma q A) (fieldSigma q B) P :=
        indep_of_indep_of_le_right (indep_of_indep_of_le_left hindep_m hmA_le) hmB_le
      rw [alphaMixing_eq_zero_iff_indep.mpr hindep_sig]
  have hφ_memLp : ∀ q : ℝ, 1 ≤ q →
      MemLp (fun z : E ↦ Real.sqrt (φ (‖z‖ / 2))) (ENNReal.ofReal q) volume := fun q _ ↦ by
    have heq : (fun z : E ↦ Real.sqrt (φ (‖z‖ / 2))) =
        (Metric.ball (0 : E) 4).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      by_cases hz : z ∈ Metric.ball (0 : E) 4
      · have hz' : ‖z‖ / 2 < 2 := by rw [Metric.mem_ball, dist_zero_right] at hz; linarith
        simp [φ, hz, hz']
      · have hz' : ¬(‖z‖ / 2 < 2) := by
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hz; linarith
        simp [φ, hz, hz']
    rw [heq]
    exact memLp_indicator_const (ENNReal.ofReal q) measurableSet_ball.nullMeasurableSet 1
      (Or.inr isBounded_ball.measure_lt_top.ne)
  have hC_nn : ∀ x : E, 0 ≤ fieldCovariance P n x := fun x ↦ by
    rw [poissonBoolField_covariance_eq]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (sub_nonneg.mpr (Real.one_le_exp measureReal_nonneg))
  have hC_zero_pos : 0 < fieldCovariance P n 0 := by
    rw [poissonBoolField_covariance_eq]
    simp only [Set.inter_self]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero (by positivity)) (sq_pos_of_ne_zero hp0_pos.ne'))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hv_pos))
  have hC_vanish : ∀ x : E, 2 ≤ ‖x‖ → fieldCovariance P n x = 0 := fun x hx ↦ by
    rw [poissonBoolField_covariance_eq]
    have hdisj : Metric.ball x 1 ∩ Metric.ball (0 : E) 1 = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
        Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hzx
      have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
      rw [dist_eq_norm, norm_sub_rev] at hzx
      linarith
    rw [hdisj]; simp
  have hC_le : ∀ x : E, ‖fieldCovariance P n x‖ ≤ Φ ‖x‖ := fun x ↦ by
    rw [Real.norm_of_nonneg (hC_nn x)]
    by_cases hx : ‖x‖ < 2
    · simp only [Φ, hx, ↓reduceIte]
      rw [poissonBoolField_covariance_eq]
      have hsub : volume.real (Metric.ball x 1 ∩ Metric.ball 0 1) ≤ v := by
        dsimp only [v]; rw [Measure.real_def, Measure.real_def]
        exact ENNReal.toReal_mono isBounded_ball.measure_lt_top.ne
          (measure_mono Set.inter_subset_right)
      have hbd : p0 ^ 2 * (Real.exp (volume.real (Metric.ball x 1 ∩ Metric.ball 0 1)) - 1) ≤
          p0 ^ 2 * (Real.exp v - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr hsub) 1) (sq_nonneg _)
      have h1 : p0 ^ 2 * (Real.exp v - 1) = p0 * (1 - p0) := by
        dsimp only [p0]
        rw [sq, mul_sub, mul_one, mul_assoc, ← Real.exp_add, show -v + v = 0 by ring,
          Real.exp_zero, mul_one]
        ring
      have h2 : p0 * (1 - p0) ≤ 1 := by
        calc p0 * (1 - p0) ≤ 1 * (1 - p0) := mul_le_mul_of_nonneg_right hp0_lt.le (by linarith)
          _ ≤ 1 := by linarith
      nlinarith [sq_nonneg (nStar / 2)]
    · have hx2 : 2 ≤ ‖x‖ := not_lt.mp hx
      dsimp only [Φ]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, hC_vanish x hx2]
  have hC_meas : Measurable (fieldCovariance P n) := by
    let H : E × PoissonPointSpace d → ℝ := fun p ↦ (n p.1 p.2 - nStar) * (n 0 p.2 - nStar)
    have hH_meas : StronglyMeasurable H :=
      (((measurable_uncurry_poissonBoolField d nStar).sub measurable_const).mul
        (((measurable_uncurry_poissonBoolField d nStar).comp
          (measurable_const.prodMk measurable_snd)).sub measurable_const)).stronglyMeasurable
    have heq : fieldCovariance P n = fun x ↦ ∫ ω, H (x, ω) ∂P := by
      ext x
      have hL2 (z : E) : MemLp (n z) 2 P := memLp_poissonBoolField d nStar z
      rw [fieldCovariance_apply, covariance_eq_sub (hL2 x) (hL2 0), hmean x, hmean 0]
      simp only [Pi.mul_apply]
      have hx_int : Integrable (n x) P := (hL2 x).integrable one_le_two
      have h0_int : Integrable (n 0) P := (hL2 0).integrable one_le_two
      have hx0_int : Integrable (fun ω ↦ n x ω * n 0 ω) P := (hL2 x).integrable_mul (hL2 0)
      have hexp : (fun ω ↦ H (x, ω)) =
          fun ω ↦ n x ω * n 0 ω - nStar * n x ω - nStar * n 0 ω + nStar ^ 2 := by
        ext ω; dsimp only [H]; ring
      rw [hexp, integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul, hmean x, hmean 0]
      · ring
      · exact hx0_int
      · exact hx_int.const_mul _
      · exact hx0_int.sub (hx_int.const_mul _)
      · exact h0_int.const_mul _
      · exact (hx0_int.sub (hx_int.const_mul _)).sub (h0_int.const_mul _)
      · exact integrable_const _
    rw [heq]
    exact hH_meas.integral_prod_right'.measurable
  have hΦ_anti : AntitoneOn Φ (Set.Ici 0) := fun a _ b _ hab ↦ by
    dsimp only [Φ]
    by_cases ha : a < 2 <;> by_cases hb : b < 2 <;> simp only [ha, hb, ↓reduceIte]
    · exact le_rfl
    · exact sq_nonneg _
    · exact False.elim (ha (lt_of_le_of_lt hab hb))
    · exact le_rfl
  have hΦ_mom : ∀ p : ℝ, 0 ≤ p →
      Integrable (fun x : E ↦ Φ ‖x‖ * ‖x‖ ^ p) volume := fun p hp ↦ by
    have heq : (fun x : E ↦ Φ ‖x‖ * ‖x‖ ^ p) =
        (Metric.ball (0 : E) 2).indicator (fun x : E ↦ (nStar / 2) ^ 2 * ‖x‖ ^ p) := by
      ext x
      by_cases hx : x ∈ Metric.ball (0 : E) 2
      · have hx' : ‖x‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        simp [Φ, hx, hx']
      · have hx' : ¬(‖x‖ < 2) := by simpa [Metric.mem_ball, dist_zero_right] using hx
        simp [Φ, hx, hx']
    rw [heq, integrable_indicator_iff measurableSet_ball]
    refine IntegrableOn.of_bound isBounded_ball.measure_lt_top
      ((continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hp)).aestronglyMeasurable)
      ((nStar / 2) ^ 2 * (2 : ℝ) ^ p) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) p))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg x) hx'.le hp) (sq_nonneg _)
  have hC_int : Integrable (fieldCovariance P n) volume :=
    (hΦ_mom 0 le_rfl).mono' hC_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa using hC_le x)
  have hC_pos_int : 0 < ∫ x, fieldCovariance P n x := by
    let B := Metric.ball (0 : E) (1 / 2)
    have hB_pos : 0 < volume.real B := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos
        (isOpen_ball.measure_pos _ (nonempty_ball.mpr (by norm_num))).ne'
        isBounded_ball.measure_lt_top.ne
    let c0 := (nStar / 2) ^ 2 * p0 ^ 2 * (Real.exp (volume.real B) - 1)
    have hc0_pos : 0 < c0 :=
      mul_pos (mul_pos (sq_pos_of_ne_zero (by positivity)) (sq_pos_of_ne_zero hp0_pos.ne'))
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr hB_pos))
    have hle_B : ∀ x ∈ B, c0 ≤ fieldCovariance P n x := fun x hx ↦ by
      rw [poissonBoolField_covariance_eq]
      have hsub : B ⊆ Metric.ball x 1 ∩ Metric.ball (0 : E) 1 := fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hx hz
        refine ⟨?_, by simp [Metric.mem_ball, dist_zero_right]; linarith⟩
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le z x
          _ < 1 / 2 + 1 / 2 := add_lt_add hz hx
          _ = 1 := by norm_num
      have hvol : volume.real B ≤ volume.real (Metric.ball x 1 ∩ Metric.ball (0 : E) 1) := by
        rw [Measure.real_def, Measure.real_def]
        exact ENNReal.toReal_mono
          (isBounded_ball.subset Set.inter_subset_right).measure_lt_top.ne (measure_mono hsub)
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.exp_le_exp.mpr hvol) 1) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hconst_int : IntegrableOn (fun _ : E ↦ c0) B volume :=
      integrableOn_const isBounded_ball.measure_lt_top.ne
    have h1 : c0 * volume.real B = ∫ _ in B, c0 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ _ in B, c0 ≤ ∫ x in B, fieldCovariance P n x :=
      setIntegral_mono_on hconst_int hC_int.integrableOn isOpen_ball.measurableSet hle_B
    have h3 : ∫ x in B, fieldCovariance P n x ≤ ∫ x, fieldCovariance P n x :=
      setIntegral_le_integral hC_int (Filter.Eventually.of_forall hC_nn)
    linarith [mul_pos hc0_pos hB_pos]
  have hflat : ∀ S : Set E, Bornology.IsBounded S →
      ∃ A : Set (PoissonPointSpace d), MeasurableSet A ∧ 0 < P A ∧
        ∀ ω ∈ A, ∀ x ∈ S, n x ω = nMin := fun S hS_bdd ↦ by
    obtain ⟨R, hRS⟩ := hS_bdd.subset_ball (0 : E)
    let H : Set E := ⋃ s ∈ S, Metric.ball s 1
    have hH_open : IsOpen H := isOpen_biUnion fun _ _ ↦ isOpen_ball
    have hH_sub : H ⊆ Metric.ball (0 : E) (max R 0 + 1) := by
      intro c hc
      rcases Set.mem_iUnion₂.mp hc with ⟨s, hs, hcs⟩
      have hs0 : dist s 0 < max R 0 := (Metric.mem_ball.mp (hRS hs)).trans_le (le_max_left R 0)
      have hcs' : dist c s < 1 := Metric.mem_ball.mp hcs
      exact Metric.mem_ball.mpr (by linarith [dist_triangle c s 0])
    have hH_lt : (volume : Measure E) H < ⊤ :=
      (measure_mono hH_sub).trans_lt isBounded_ball.measure_lt_top
    let A : Set (PoissonPointSpace d) := {ω | ω.toMeasure H = 0}
    have hmA : MeasurableSet A :=
      measurableSet_eq_fun ((Measure.measurable_coe hH_open.measurableSet).comp
        (measurable_poissonToMeasure d)) measurable_const
    have hPA : P A = ENNReal.expNeg ((volume : Measure E) H) :=
      poisson_measure_eq_zero_eq_expNeg hPRM hH_open.measurableSet
    have hPA_pos : 0 < P A := by
      rw [hPA, ← ENNReal.ofReal_toReal hH_lt.ne]
      have htoReal : (ENNReal.expNeg (ENNReal.ofReal ((volume : Measure E) H).toReal)).toReal =
          Real.exp (-((volume : Measure E) H).toReal) :=
        ennreal_expNeg_ofReal_toReal ENNReal.toReal_nonneg
      exact (ENNReal.toReal_pos_iff.mp
        (by rw [ENNReal.coe_toReal, htoReal]; exact Real.exp_pos _)).1
    refine ⟨A, hmA, hPA_pos, fun ω hω x hx ↦ ?_⟩
    have hx_zero : ω.toMeasure (Metric.ball x 1) = 0 :=
      measure_mono_null (Set.subset_biUnion_of_mem (u := fun s : E ↦ Metric.ball s 1) hx) hω
    simp only [n, poissonBoolField, nMin, v, p0, grainInd_eq_zero hx_zero]
    ring
  refine ⟨PoissonPointSpace d, instMeasurableSpacePoissonPointSpace d,
    instAddActionPoissonPointSpace d, P, hProb, n, nMin, nMax, Φ, φ, ?_⟩
  refine ⟨by dsimp only [nMin]; nlinarith, by dsimp only [nMin]; nlinarith,
    by dsimp only [nMax]; nlinarith, hrange, hmean, measurable_vadd_poissonPointSpace d, hstat,
    measurePreserving_vadd_poissonBoolMeasure d,
    fun r ↦ by dsimp only [φ]; split_ifs <;> norm_num,
    fun a b hab ↦ ?_,
    hmix, hφ_memLp,
    fun r _ ↦ by dsimp only [Φ]; split_ifs <;> positivity,
    hΦ_anti, hC_le, hΦ_mom, hC_meas, hC_int, hC_nn, hC_zero_pos, hC_vanish, hC_pos_int, hflat⟩
  dsimp only [φ]
  by_cases ha : a < 2 <;> by_cases hb : b < 2 <;> simp only [ha, hb, ↓reduceIte]
  · exact le_rfl
  · exact zero_le_one
  · exact False.elim (ha (lt_of_le_of_lt hab hb))
  · exact le_rfl

end PoissonBooleanMedium

public section

/-- Existence of a genuine non-trivial stationary spatially $\alpha$-mixing random medium
satisfying all standing hypotheses of Sections 2.5 and 4.3--4.4 and Appendix A: a unit-rate
Poisson--Boolean model on $\mathbb{R}^d$ ($d \ge 1$) with open unit-ball grains, measurable
translation action, positive refractive index bounds $0 < n_- < n^\star < n_+$, mean $n^\star$,
compactly supported spatial $\alpha$-mixing profile $\varphi$, decaying nonnegative integrable
covariance $C$ bounded by $\Phi(\|\cdot\|)$ with all radial moments
$\int_{\mathbb{R}^d} \Phi(\|x\|)\|x\|^p\,\mathrm{d}x < \infty$ ($p \ge 0$), and strictly positive
integral $\int_{\mathbb{R}^d} C(x)\,\mathrm{d}x > 0$. -/
theorem exists_stationary_mixing_medium (d : ℕ) (hd : 1 ≤ d) (nStar : ℝ) (hnStar : 0 < nStar) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : AddAction (EuclideanSpace ℝ (Fin d)) Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (n : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
      (nMin nMax : ℝ) (Φ φ : ℝ → ℝ),
      0 < nMin ∧ nMin < nStar ∧ nStar < nMax ∧
      (∀ x ω, n x ω ∈ Set.Icc nMin nMax) ∧
      (∀ x, ∫ ω, n x ω ∂P = nStar) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ p.1 +ᵥ p.2) ∧
      IsStationaryField P n ∧
      (∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (y +ᵥ ·) P P) ∧
      (∀ r, 0 ≤ φ r) ∧ Antitone φ ∧
      IsSpatialAlphaMixing (fun x ω ↦ n x ω - nStar) P φ ∧
      (∀ q : ℝ, 1 ≤ q →
        MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖z‖ / 2)))
          (ENNReal.ofReal q) volume) ∧
      (∀ r ≥ 0, 0 ≤ Φ r) ∧ AntitoneOn Φ (Set.Ici 0) ∧
      (∀ x, ‖fieldCovariance P n x‖ ≤ Φ ‖x‖) ∧
      (∀ p : ℝ, 0 ≤ p →
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume) ∧
      Measurable (fieldCovariance P n) ∧
      Integrable (fieldCovariance P n) volume ∧
      (∀ x, 0 ≤ fieldCovariance P n x) ∧
      0 < fieldCovariance P n 0 ∧
      (∀ x, 2 ≤ ‖x‖ → fieldCovariance P n x = 0) ∧
      0 < ∫ x, fieldCovariance P n x := by
  obtain ⟨Ω, m, act, P, hP, n, nMin, nMax, Φ, φ, h⟩ :=
    exists_stationary_mixing_medium_aux d hd nStar hnStar
  exact ⟨Ω, m, act, P, hP, n, nMin, nMax, Φ, φ, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Extension of `exists_stationary_mixing_medium` additionally exposing a positive-probability
empty-grain event on every bounded spatial region $S \subseteq \mathbb{R}^d$, on which
$n(x, \omega) \equiv n_- < n^\star$ identically. -/
theorem exists_stationary_mixing_medium_with_empty_event (d : ℕ) (hd : 1 ≤ d) (nStar : ℝ)
    (hnStar : 0 < nStar) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : AddAction (EuclideanSpace ℝ (Fin d)) Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (n : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
      (nMin nMax : ℝ) (Φ φ : ℝ → ℝ),
      0 < nMin ∧ nMin < nStar ∧ nStar < nMax ∧
      (∀ x ω, n x ω ∈ Set.Icc nMin nMax) ∧
      (∀ x, ∫ ω, n x ω ∂P = nStar) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ p.1 +ᵥ p.2) ∧
      IsStationaryField P n ∧
      (∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (y +ᵥ ·) P P) ∧
      (∀ r, 0 ≤ φ r) ∧ Antitone φ ∧
      IsSpatialAlphaMixing (fun x ω ↦ n x ω - nStar) P φ ∧
      (∀ q : ℝ, 1 ≤ q →
        MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (φ (‖z‖ / 2)))
          (ENNReal.ofReal q) volume) ∧
      (∀ r ≥ 0, 0 ≤ Φ r) ∧ AntitoneOn Φ (Set.Ici 0) ∧
      (∀ x, ‖fieldCovariance P n x‖ ≤ Φ ‖x‖) ∧
      (∀ p : ℝ, 0 ≤ p →
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume) ∧
      Measurable (fieldCovariance P n) ∧
      Integrable (fieldCovariance P n) volume ∧
      (∀ x, 0 ≤ fieldCovariance P n x) ∧
      0 < fieldCovariance P n 0 ∧
      (∀ x, 2 ≤ ‖x‖ → fieldCovariance P n x = 0) ∧
      0 < ∫ x, fieldCovariance P n x ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded S →
        ∃ A : Set Ω, MeasurableSet A ∧ 0 < P A ∧ ∀ ω ∈ A, ∀ x ∈ S, n x ω = nMin) :=
  exists_stationary_mixing_medium_aux d hd nStar hnStar

end

end Papers.arxiv_2505_07566

end
