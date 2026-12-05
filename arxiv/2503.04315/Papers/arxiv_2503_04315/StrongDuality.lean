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

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2503_04315.GameEquilibria
import Papers.arxiv_2503_04315.KLDuality
import Papers.arxiv_2503_04315.WDRODuality
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Strong Duality of Statistically Robust WDRO (`arXiv:2503.04315v1`)

This module formalizes Proposition 12 and the nested supremum
identity (`main.tex:506-508`) of Liu–Wang–Zhu–Miao–Gao, *Provable Robust Overfitting Mitigation in
Wasserstein Distributionally Robust Optimization* (`arXiv:2503.04315v1`), chaining KL DRO
duality (`KLDuality`), a $\tau > 0$ margin shift, Sion's minimax theorem on the Wasserstein ball,
and WDRO strong duality (`WDRODuality`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04315.nested_ambiguity_sup_eq`: nested Wasserstein–KL supremum
  representation (`main.tex:506-508`).
- `strong_duality_srWdroLoss`: Proposition 12 for upper semicontinuous, bounded-below losses on
  nonempty compact
  metric Borel spaces.
- `Papers.arxiv_2503_04315.strong_duality_srWdroLoss_of_lossAssumption`: specialization of
  Proposition 12 to `LossAssumption`.

## Source correspondence

- `main.tex:455-463`, `506-508`, `1384-1415`:
  `nested_ambiguity_sup_eq`, `strong_duality_srWdroLoss`,
  `strong_duality_srWdroLoss_of_lossAssumption`.

## Formalization Notes

See `README.md#formalization-notes` for verified compiled statement discrepancies in
`arXiv:2503.04315v1`, including the LHS integration measure typo in Appendix A.5 Lemma 21
(, `main.tex:1422`).
-/

public section

namespace Papers.arxiv_2503_04315

open Filter MeasureTheory InformationTheory Metric Set Topology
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

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ τ : ℝ, 0 < τ → a ≤ b + (τ : EReal)) : a ≤ b := by
  induction b using EReal.rec with
  | bot => simpa using h 1 zero_lt_one
  | top => exact le_top
  | coe r =>
    by_contra! hlt
    induction a using EReal.rec with
    | bot => exact not_lt_bot hlt
    | top =>
      have h1 := h 1 zero_lt_one; rw [← EReal.coe_add] at h1
      exact (EReal.coe_lt_top (r + 1)).not_ge h1
    | coe x =>
      have hτ := h ((x - r) / 2) (by linarith [EReal.coe_lt_coe_iff.1 hlt])
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hτ
      linarith [EReal.coe_lt_coe_iff.1 hlt]

private lemma coe_sSup_eq_iSup_prob {α : Type*} {S : Set α} {g : α → ℝ}
    (hne : S.Nonempty) (hbdd : BddAbove (g '' S)) :
    ((sSup (g '' S) : ℝ) : EReal) = ⨆ x ∈ S, ((g x : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 (le_csSup hbdd ⟨x, hx, rfl⟩))
  by_cases htop : (⨆ x ∈ S, ((g x : ℝ) : EReal)) = ⊤
  · simp [htop]
  have hb : ∀ x ∈ S, (g x : EReal) ≤ ⨆ y ∈ S, ((g y : ℝ) : EReal) :=
    fun x hx ↦ le_iSup₂_of_le x hx le_rfl
  obtain ⟨x₀, hx₀⟩ := hne
  have hr : ((⨆ x ∈ S, ((g x : ℝ) : EReal)).toReal : EReal) = ⨆ x ∈ S, ((g x : ℝ) : EReal) :=
    EReal.coe_toReal htop (ne_of_gt ((EReal.bot_lt_coe (g x₀)).trans_le (hb x₀ hx₀)))
  rw [← hr, EReal.coe_le_coe_iff]
  refine csSup_le ⟨g x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.1 (hr.symm ▸ hb x hx)

private lemma isCompact_wassersteinBall {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (p ε : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    IsCompact (wassersteinBall p ε D₀) := by
  have hlsc : LowerSemicontinuous fun Q : ProbabilityMeasure Z ↦
      TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure Q.toMeasure :=
    (TauCeti.lowerSemicontinuous_wassersteinEDist (p : ℝ≥0∞)).comp
      (continuous_const.prodMk continuous_id)
  rw [wassersteinBall_def]
  exact (hlsc.isClosed_preimage (ε : ℝ≥0∞)).isCompact

private lemma convex_wassersteinBall_toMeasure {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {p : ℝ≥0} (hp : 1 ≤ p) (ε : ℝ≥0)
    (D₀ : ProbabilityMeasure Z) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure Z → Measure Z) '' wassersteinBall p ε D₀) := by
  rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b _ _ hab
  let Qmix : ProbabilityMeasure Z := ⟨a • (Q₁ : Measure Z) + b • (Q₂ : Measure Z), ⟨by
    simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩
  refine ⟨Qmix, ?_, rfl⟩
  rw [mem_wassersteinBall_iff] at hQ₁ hQ₂ ⊢
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    simpa only [ne_eq, ENNReal.coe_eq_zero] using (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < (p : ℝ≥0∞).toReal := ENNReal.toReal_pos hp0 ENNReal.coe_ne_top
  have habE : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  have hpow := TauCeti.wassersteinEDist_smul_add_smul_rpow_le (p := (p : ℝ≥0∞))
    measurable_edist habE D₀.toMeasure Q₁.toMeasure Q₂.toMeasure
  have hrhs : (a : ℝ≥0∞) * TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure Q₁.toMeasure ^
        (p : ℝ≥0∞).toReal +
      (b : ℝ≥0∞) * TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure Q₂.toMeasure ^
        (p : ℝ≥0∞).toReal ≤ (ε : ℝ≥0∞) ^ (p : ℝ≥0∞).toReal := by
    calc _ ≤ (a : ℝ≥0∞) * (ε : ℝ≥0∞) ^ (p : ℝ≥0∞).toReal +
              (b : ℝ≥0∞) * (ε : ℝ≥0∞) ^ (p : ℝ≥0∞).toReal := by gcongr
      _ = (ε : ℝ≥0∞) ^ (p : ℝ≥0∞).toReal := by rw [← add_mul, habE, one_mul]
  have hrpow := ENNReal.rpow_le_rpow (hpow.trans hrhs) (one_div_nonneg.2 hpr.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one,
    ENNReal.rpow_one] at hrpow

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

section SRWDROStrongDuality

/-- Nested supremum representation of `srWdroLoss` over the Wasserstein ball and KL ball
(`main.tex:506-508`). -/
theorem nested_ambiguity_sup_eq {Z : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] (p ε γ : ℝ≥0) {f : Z → ℝ}
    (hf_usc : UpperSemicontinuous f) (hf_bdd : BddBelow (Set.range f))
    (D₀ : ProbabilityMeasure Z) :
    (srWdroLoss p ε γ f D₀ : EReal) =
      ⨆ Q ∈ wassersteinBall p ε D₀, ⨆ D' ∈ klBall γ Q,
        ((∫ z, f z ∂(D' : Measure Z) : ℝ) : EReal) := by
  obtain ⟨zMax, hzMax⟩ := exists_max_of_usc_compact hf_usc
  have hbdd : BddAbove ((fun D' : ProbabilityMeasure Z ↦ ∫ z, f z ∂(D' : Measure Z)) ''
      ambiguitySet p ε γ D₀) := by
    refine ⟨f zMax, ?_⟩
    rintro _ ⟨D', -, rfl⟩
    simpa using integral_mono (integrable_of_usc_bddBelow hf_usc hf_bdd (D' : Measure Z))
      (integrable_const (f zMax)) hzMax
  rw [srWdroLoss_def, coe_sSup_eq_iSup_prob (ambiguitySet_nonempty measurable_edist p ε γ D₀) hbdd]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun D' hD' ↦ ?_
    rcases (mem_ambiguitySet_iff).1 hD' with ⟨Q, hW, hK⟩
    exact le_iSup₂_of_le Q ((mem_wassersteinBall_iff).2 hW)
      (le_iSup₂_of_le D' ((mem_klBall_iff).2 hK) le_rfl)
  · refine iSup₂_le fun Q hQ ↦ iSup₂_le fun D' hD' ↦ ?_
    exact le_iSup₂_of_le D'
      ((mem_ambiguitySet_iff).2 ⟨Q, (mem_wassersteinBall_iff).1 hQ, (mem_klBall_iff).1 hD'⟩) le_rfl

private noncomputable def klTiltedReal {Z : Type*} (γ : ℝ≥0) (f : Z → ℝ) (β η : ℝ) (z : Z) : ℝ :=
  β * Real.log β - β * Real.log (η - f z) + ((γ : ℝ) - 1) * β + η

private lemma klTiltedReal_eq_of_pos {Z : Type*} (γ : ℝ≥0) {f : Z → ℝ} {β η : ℝ} (hβ : 0 < β)
    {z : Z} (hz : f z < η) :
    klTiltedReal γ f β η z = β * Real.log (β / (η - f z)) + ((γ : ℝ) - 1) * β + η := by
  dsimp [klTiltedReal]; rw [Real.log_div hβ.ne' (sub_pos.2 hz).ne']; ring

private lemma klTiltedReal_usc_bddBelow {Z : Type*} [TopologicalSpace Z]
    (γ : ℝ≥0) {f : Z → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_bdd : BddBelow (Set.range f)) {β η : ℝ} (hβ : 0 ≤ β) (hlt : ∀ z, f z < η) :
    UpperSemicontinuous (klTiltedReal γ f β η) ∧ BddBelow (Set.range (klTiltedReal γ f β η)) := by
  obtain ⟨m, hm⟩ := hf_bdd
  have hlog_lsc : LowerSemicontinuous fun z ↦ Real.log (η - f z) :=
    lowerSemicontinuous_iff_isOpen_preimage.2 fun r ↦ by
      have heq : (fun z ↦ Real.log (η - f z)) ⁻¹' Set.Ioi r = f ⁻¹' Set.Iio (η - Real.exp r) := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
        rw [Real.lt_log_iff_exp_lt (sub_pos.2 (hlt z))]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      exact heq ▸ hf_usc.isOpen_preimage (η - Real.exp r)
  refine ⟨?_, ⟨β * Real.log β - β * Real.log (η - m) + ((γ : ℝ) - 1) * β + η, ?_⟩⟩
  · rcases hβ.eq_or_lt with hβ0 | hβ_pos
    · rw [← hβ0]
      convert (upperSemicontinuous_const : UpperSemicontinuous fun _ : Z ↦ η) using 1
      ext z; simp [klTiltedReal]
    · refine upperSemicontinuous_iff_isOpen_preimage.2 fun r ↦ ?_
      let c : ℝ := (β * Real.log β + ((γ : ℝ) - 1) * β + η - r) / β
      have heq : klTiltedReal γ f β η ⁻¹' Set.Iio r =
          (fun z ↦ Real.log (η - f z)) ⁻¹' Set.Ioi c := by
        ext z; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, klTiltedReal, c,
          div_lt_iff₀ hβ_pos]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      exact heq ▸ hlog_lsc.isOpen_preimage c
  · rintro _ ⟨z, rfl⟩
    have hlog_le : Real.log (η - f z) ≤ Real.log (η - m) :=
      Real.log_le_log (sub_pos.2 (hlt z)) (by linarith [hm ⟨z, rfl⟩])
    dsimp [klTiltedReal]; nlinarith

private lemma klTiltedReal_convex {Z : Type*} (γ : ℝ≥0) {f : Z → ℝ} (z : Z)
    {x₁ x₂ : ℝ × ℝ} (hx₁ : 0 ≤ x₁.1 ∧ f z < x₁.2) (hx₂ : 0 ≤ x₂.1 ∧ f z < x₂.2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    klTiltedReal γ f (a * x₁.1 + b * x₂.1) (a * x₁.2 + b * x₂.2) z ≤
      a * klTiltedReal γ f x₁.1 x₁.2 z + b * klTiltedReal γ f x₂.1 x₂.2 z := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  have hx1_nonneg : 0 ≤ a * x₁.1 + b * x₂.1 :=
    add_nonneg (mul_nonneg ha hx₁.1) (mul_nonneg hb hx₂.1)
  have hx2_gt : f z < a * x₁.2 + b * x₂.2 := by
    have h1 := mul_lt_mul_of_pos_left hx₁.2 ha_pos
    have h2 := mul_lt_mul_of_pos_left hx₂.2 hb_pos
    have h3 : a * f z + b * f z = f z := by linear_combination f z * hab
    linarith
  rcases hx1_nonneg.eq_or_lt with hx1_0 | hx1_pos
  · have hx₁_0 : x₁.1 = 0 := by
      have : a * x₁.1 = 0 := by linarith [mul_nonneg ha hx₁.1, mul_nonneg hb hx₂.1]
      exact (mul_eq_zero.1 this).resolve_left ha_pos.ne'
    have hx₂_0 : x₂.1 = 0 := by
      have : b * x₂.1 = 0 := by linarith [mul_nonneg ha hx₁.1, mul_nonneg hb hx₂.1]
      exact (mul_eq_zero.1 this).resolve_left hb_pos.ne'
    simp [klTiltedReal, hx₁_0, hx₂_0]
  let u : Bool → ℝ := fun i ↦ if i then a * x₁.1 else b * x₂.1
  let v : Bool → ℝ := fun i ↦ if i then a * (x₁.2 - f z) else b * (x₂.2 - f z)
  have hls := InformationTheory.sum_mul_log_div_le
    (s := (Finset.univ : Finset Bool)) (a := u) (b := v) Finset.univ_nonempty
    (by
      rintro (_ | _) _ <;> simp only [u, ↓reduceIte, Bool.false_eq_true]
      · exact mul_nonneg hb_pos.le hx₂.1
      · exact mul_nonneg ha_pos.le hx₁.1)
    (by
      rintro (_ | _) _ <;> simp only [v, ↓reduceIte, Bool.false_eq_true]
      · exact mul_pos hb_pos (sub_pos.2 hx₂.2)
      · exact mul_pos ha_pos (sub_pos.2 hx₁.2))
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, u, v] at hls
  have hv_sum : a * (x₁.2 - f z) + b * (x₂.2 - f z) = a * x₁.2 + b * x₂.2 - f z := by
    linear_combination -(f z) * hab
  have h_lhs : (a * x₁.1 + b * x₂.1) *
      Real.log ((a * x₁.1 + b * x₂.1) / (a * (x₁.2 - f z) + b * (x₂.2 - f z))) =
      (a * x₁.1 + b * x₂.1) * Real.log (a * x₁.1 + b * x₂.1) -
        (a * x₁.1 + b * x₂.1) * Real.log (a * x₁.2 + b * x₂.2 - f z) := by
    rw [hv_sum, Real.log_div hx1_pos.ne' (sub_pos.2 hx2_gt).ne']; ring
  have h_term (c β' η' : ℝ) (hc : 0 < c) (hβ' : 0 ≤ β') (hη' : f z < η') :
      (c * β') * Real.log ((c * β') / (c * (η' - f z))) =
        c * (β' * Real.log β' - β' * Real.log (η' - f z)) := by
    rcases hβ'.eq_or_lt with rfl | hβ'_pos
    · simp
    · rw [mul_div_mul_left _ _ hc.ne', Real.log_div hβ'_pos.ne' (sub_pos.2 hη').ne']; ring
  rw [h_lhs, h_term a x₁.1 x₁.2 ha_pos hx₁.1 hx₁.2, h_term b x₂.1 x₂.2 hb_pos hx₂.1 hx₂.2] at hls
  dsimp [klTiltedReal]
  have hlin : ((γ : ℝ) - 1) * (a * x₁.1 + b * x₂.1) + (a * x₁.2 + b * x₂.2) =
      a * (((γ : ℝ) - 1) * x₁.1 + x₁.2) + b * (((γ : ℝ) - 1) * x₂.1 + x₂.2) := by ring
  linarith

private lemma integral_klTiltedReal_le_klDualObj_add {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] {γ : ℝ≥0}
    (Q : ProbabilityMeasure Z) {f : Z → ℝ} (hf_usc : UpperSemicontinuous f)
    (hf_bdd : BddBelow (Set.range f)) {β η τ : ℝ} (hβ : 0 ≤ β) (hη : ∀ z, f z ≤ η)
    (hτ : 0 < τ) :
    ((∫ z, klTiltedReal γ f β (η + τ) z ∂(Q : Measure Z) : ℝ) : EReal) ≤
      klDualObj γ f Q β η + (τ : EReal) := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · simp [klTiltedReal, EReal.coe_add]
  by_cases hlt : ∀ z, f z < η
  · rw [klDualObj_of_forall_lt hf_usc hβ_pos.ne' hlt, ← EReal.coe_add, EReal.coe_le_coe_iff]
    obtain ⟨h1_usc, h1_bdd⟩ := klTiltedReal_usc_bddBelow γ hf_usc hf_bdd hβ_pos.le (η := η + τ)
      (fun z ↦ by linarith [hη z])
    obtain ⟨h2_usc, h2_bdd⟩ := klTiltedReal_usc_bddBelow γ hf_usc hf_bdd hβ_pos.le hlt
    have hint1 := integrable_of_usc_bddBelow h1_usc h1_bdd (Q : Measure Z)
    have hint2 := integrable_of_usc_bddBelow h2_usc h2_bdd (Q : Measure Z)
    have hpt : ∀ z, klTiltedReal γ f β (η + τ) z ≤ klTiltedReal γ f β η z + τ := fun z ↦ by
      have hlog : Real.log (η - f z) ≤ Real.log (η + τ - f z) :=
        Real.log_le_log (sub_pos.2 (hlt z)) (by linarith)
      dsimp [klTiltedReal]; nlinarith
    have hint := integral_mono hint1 (hint2.add (integrable_const τ)) hpt
    simp only [Pi.add_apply] at hint
    have hconst : ∫ _ : Z, τ ∂(Q : Measure Z) = τ := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_add hint2 (integrable_const τ), hconst] at hint
    have heq2 : ∫ z, klTiltedReal γ f β η z ∂(Q : Measure Z) =
        ∫ z, β * Real.log (β / (η - f z)) ∂(Q : Measure Z) + ((γ : ℝ) - 1) * β + η := by
      have hlog_int : Integrable (fun z ↦ β * Real.log (β / (η - f z))) (Q : Measure Z) := by
        have hsub : (fun z ↦ β * Real.log (β / (η - f z))) =
            fun z ↦ klTiltedReal γ f β η z - (((γ : ℝ) - 1) * β + η) := by
          ext z; rw [klTiltedReal_eq_of_pos γ hβ_pos (hlt z)]; ring
        rw [hsub]; exact hint2.sub (integrable_const _)
      simp_rw [klTiltedReal_eq_of_pos γ hβ_pos (hlt _), add_assoc]
      rw [integral_add hlog_int (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    linarith
  · rw [klDualObj_of_not_forall_lt hβ_pos.ne' hlt]; simp

/-- Proposition 12 (, `main.tex:455-463`, `1384-1415`): strong duality
for statistically robust WDRO over a nonempty compact metric Borel space for all $\gamma > 0$ and
$p \ge 1$. -/
theorem strong_duality_srWdroLoss {Z : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] {p : ℝ≥0} (hp : 1 ≤ p) (ε : ℝ≥0) {γ : ℝ≥0}
    (hγ : 0 < γ) (D₀ : ProbabilityMeasure Z) {f : Z → ℝ}
    (hf_usc : UpperSemicontinuous f) (hf_bdd : BddBelow (Set.range f)) :
    (srWdroLoss p ε γ f D₀ : EReal) =
      ⨅ (l : ℝ) (_ : 0 ≤ l) (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, f z ≤ η),
        srWdroDualObj p ε γ f D₀ l β η := by
  rw [nested_ambiguity_sup_eq p ε γ hf_usc hf_bdd D₀]
  simp_rw [kl_dual_eq hγ _ hf_usc hf_bdd]
  obtain ⟨zMax, hzMax⟩ := exists_max_of_usc_compact hf_usc
  obtain ⟨m, hm_lb⟩ := hf_bdd
  let M : ℝ := f zMax
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun Q hQ ↦ le_iInf₂ fun l hl ↦ le_iInf₂ fun β hβ ↦ le_iInf₂ fun η hη ↦ ?_
    rcases hβ.eq_or_lt with rfl | hβ_pos
    · refine (iInf₂_le_of_le 0 le_rfl (iInf₂_le η hη)).trans ?_
      rw [klDualObj_zero, srWdroDualObj_zero, EReal.coe_le_coe_iff]
      nlinarith [Real.rpow_nonneg (NNReal.coe_nonneg ε) (p : ℝ)]
    by_cases hmargin : ∃ τ > 0, ∀ ξ, f ξ + τ ≤ η
    · obtain ⟨τ, hτ, hmargin'⟩ := hmargin
      have hlt : ∀ ξ, f ξ < η := fun ξ ↦ by linarith [hmargin' ξ]
      let g : Z → ℝ := klTiltedReal γ f β η
      obtain ⟨hg_usc, hg_bdd⟩ := klTiltedReal_usc_bddBelow γ hf_usc ⟨m, hm_lb⟩ hβ_pos.le hlt
      obtain ⟨hw_usc, hw_bdd⟩ := wdroInner_usc_and_bddBelow p hg_usc hg_bdd hl
      have hinner_eq (z : Z) : (srWdroDualInner p γ f l β η z).toReal = wdroInner p g l z := by
        have h_sup : srWdroDualInner p γ f l β η z = (wdroInner p g l z : EReal) := by
          rw [srWdroDualInner_def, wdroInner_def]
          have hpen_usc : UpperSemicontinuous
              fun ξ ↦ -(l * dist z ξ ^ (p : ℝ)) :=
            (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
              fun _ ↦ Or.inr (NNReal.coe_nonneg p))).neg.upperSemicontinuous
          have hbdd_z : BddAbove ((fun ξ ↦ g ξ - l * dist z ξ ^ (p : ℝ)) '' Set.univ) :=
            UpperSemicontinuousOn.bddAbove_of_isCompact isCompact_univ
              ((hg_usc.add hpen_usc).upperSemicontinuousOn Set.univ)
          rw [coe_sSup_eq_iSup_prob Set.univ_nonempty hbdd_z]
          refine le_antisymm (iSup_le fun ξ ↦ ?_) (iSup₂_le fun ξ _ ↦ ?_)
          · rw [klDualIntegrand_of_lt hβ_pos.ne' (hlt ξ), ← EReal.coe_sub,
              ← klTiltedReal_eq_of_pos γ hβ_pos (hlt ξ)]
            exact le_iSup₂_of_le ξ (Set.mem_univ ξ) le_rfl
          · refine le_iSup_of_le ξ ?_
            rw [klDualIntegrand_of_lt hβ_pos.ne' (hlt ξ), ← EReal.coe_sub,
              ← klTiltedReal_eq_of_pos γ hβ_pos (hlt ξ)]
        rw [h_sup, EReal.toReal_coe]
      have hweak := wdro_dual_weak hp ε hQ hg_usc hg_bdd hw_usc hw_bdd hl
        (le_wdroInner p hg_usc)
      have hg_int_eq : ∫ z, g z ∂(Q : Measure Z) =
          ∫ z, β * Real.log (β / (η - f z)) ∂(Q : Measure Z) + ((γ : ℝ) - 1) * β + η := by
        have hg_int := integrable_of_usc_bddBelow hg_usc hg_bdd (Q : Measure Z)
        have hlog_int : Integrable (fun z ↦ β * Real.log (β / (η - f z))) (Q : Measure Z) := by
          have hsub : (fun z ↦ β * Real.log (β / (η - f z))) =
              fun z ↦ g z - (((γ : ℝ) - 1) * β + η) := by
            ext z; dsimp [g]; rw [klTiltedReal_eq_of_pos γ hβ_pos (hlt z)]; ring
          rw [hsub]; exact hg_int.sub (integrable_const _)
        simp_rw [g, klTiltedReal_eq_of_pos γ hβ_pos (hlt _), add_assoc]
        rw [integral_add hlog_int (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      refine (iInf₂_le_of_le β hβ_pos.le (iInf₂_le η hη)).trans ?_
      rw [klDualObj_of_pos_margin hβ_pos.ne' ⟨τ, hτ, hmargin'⟩,
        srWdroDualObj_of_pos_margin hβ_pos.ne' ⟨τ, hτ, hmargin'⟩, ← hg_int_eq]
      simp_rw [hinner_eq]; exact hweak
    · rw [srWdroDualObj_of_not_pos_margin hβ_pos.ne' hmargin]; exact le_top
  refine ereal_le_of_forall_pos_le_add fun τ hτ ↦ ?_
  let Xτ : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 ≤ x.1 ∧ M + τ ≤ x.2}
  let emb := ProbabilityMeasure.toWeakDualBCF (Ω := Z)
  let Y : Set (WeakDual ℝ (Z →ᵇ ℝ)) := emb '' wassersteinBall p ε D₀
  let invQ := weakDualInv D₀
  let Kτ (x : ℝ × ℝ) (y : WeakDual ℝ (Z →ᵇ ℝ)) : ℝ :=
    ∫ z, klTiltedReal γ f x.1 x.2 z ∂(invQ y : Measure Z)
  have hXτ_conv : Convex ℝ Xτ := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦
    ⟨add_nonneg (mul_nonneg ha hx₁.1) (mul_nonneg hb hx₂.1), by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hx₁.2 ha
      have h2 := mul_le_mul_of_nonneg_left hx₂.2 hb
      have h3 : a * (M + τ) + b * (M + τ) = M + τ := by linear_combination (M + τ) * hab
      linarith⟩
  have hKτ_lsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ Kτ x y) Xτ := by
    intro y _ x₀ hx₀
    let U : Set (ℝ × ℝ) := {x | x.1 ≤ x₀.1 + 1 ∧ x.2 ≤ x₀.2 + 1}
    have hU_open : IsOpen {x : ℝ × ℝ | x.1 < x₀.1 + 1 ∧ x.2 < x₀.2 + 1} :=
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
    have hU_nhds : U ∈ 𝓝[Xτ] x₀ := nhdsWithin_le_nhds
      (Filter.mem_of_superset (hU_open.mem_nhds ⟨by linarith, by linarith⟩)
        fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
    obtain ⟨C_ml, hC_ml⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := x₀.1 + 1)).exists_bound_of_continuousOn
        Real.continuous_mul_log.continuousOn
    let B : ℝ := max C_ml 0 + (x₀.1 + 1) * max |Real.log τ| |Real.log (x₀.2 + 1 - m)| +
      (|(γ : ℝ) - 1| * (x₀.1 + 1) + max |M + τ| |x₀.2 + 1|)
    refine ContinuousWithinAt.lowerSemicontinuousWithinAt
      (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
        obtain ⟨hu, hb⟩ := klTiltedReal_usc_bddBelow γ hf_usc ⟨m, hm_lb⟩ hx.1 (η := x.2)
          (fun z ↦ by linarith [hzMax z, hx.2])
        exact (integrable_of_usc_bddBelow hu hb (invQ y : Measure Z)).aestronglyMeasurable)
      (eventually_of_mem (inter_mem self_mem_nhdsWithin hU_nhds) fun x hx ↦ .of_forall fun z ↦ by
        obtain ⟨⟨hx1, hx2⟩, hx1_hi, hx2_hi⟩ := hx
        have h_mul_log : |x.1 * Real.log x.1| ≤ max C_ml 0 :=
          (Real.norm_eq_abs _ ▸ hC_ml x.1 ⟨hx1, hx1_hi⟩).trans (le_max_left _ _)
        have h_log2 : |Real.log (x.2 - f z)| ≤ max |Real.log τ| |Real.log (x₀.2 + 1 - m)| := by
          have hl1 : Real.log τ ≤ Real.log (x.2 - f z) :=
            Real.log_le_log hτ (by linarith [hzMax z])
          have hl2 : Real.log (x.2 - f z) ≤ Real.log (x₀.2 + 1 - m) :=
            Real.log_le_log (hτ.trans_le (by linarith [hzMax z]))
              (by linarith [hm_lb ⟨z, rfl⟩])
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (Real.log τ),
              le_max_left |Real.log τ| |Real.log (x₀.2 + 1 - m)|],
            by linarith [le_abs_self (Real.log (x₀.2 + 1 - m)),
              le_max_right |Real.log τ| |Real.log (x₀.2 + 1 - m)|]⟩
        have h_x2 : |x.2| ≤ max |M + τ| |x₀.2 + 1| :=
          abs_le.2 ⟨by linarith [neg_abs_le (M + τ), le_max_left |M + τ| |x₀.2 + 1|],
            by linarith [le_abs_self (x₀.2 + 1), le_max_right |M + τ| |x₀.2 + 1|]⟩
        dsimp [klTiltedReal]
        have htri : |x.1 * Real.log x.1 - x.1 * Real.log (x.2 - f z) + ((γ : ℝ) - 1) * x.1 + x.2| ≤
            |x.1 * Real.log x.1| + x.1 * |Real.log (x.2 - f z)| +
              |(γ : ℝ) - 1| * x.1 + |x.2| := by
          have h1 := abs_add_le (x.1 * Real.log x.1 - x.1 * Real.log (x.2 - f z) +
            ((γ : ℝ) - 1) * x.1) x.2
          have h2 := abs_add_le (x.1 * Real.log x.1 - x.1 * Real.log (x.2 - f z))
            (((γ : ℝ) - 1) * x.1)
          have h3 : |x.1 * Real.log x.1 - x.1 * Real.log (x.2 - f z)| ≤
              |x.1 * Real.log x.1| + x.1 * |Real.log (x.2 - f z)| := by
            calc _ ≤ |x.1 * Real.log x.1| + |x.1 * Real.log (x.2 - f z)| := abs_sub _ _
              _ = _ := by congr 1; rw [abs_mul, abs_of_nonneg hx1]
          rw [abs_mul, abs_of_nonneg hx1] at h2
          linarith
        have hprod1 : x.1 * |Real.log (x.2 - f z)| ≤
            (x₀.1 + 1) * max |Real.log τ| |Real.log (x₀.2 + 1 - m)| :=
          mul_le_mul hx1_hi h_log2 (abs_nonneg _) (by linarith)
        have hprod2 : |(γ : ℝ) - 1| * x.1 ≤ |(γ : ℝ) - 1| * (x₀.1 + 1) :=
          mul_le_mul_of_nonneg_left hx1_hi (abs_nonneg _)
        dsimp [B]; linarith)
      (integrable_const B) (.of_forall fun z ↦ by
        have hc1 : ContinuousAt (fun x : ℝ × ℝ ↦ x.1 * Real.log x.1) x₀ :=
          Real.continuous_mul_log.continuousAt.comp continuous_fst.continuousAt
        have hc2 : ContinuousAt (fun x : ℝ × ℝ ↦ x.1 * Real.log (x.2 - f z)) x₀ :=
          continuous_fst.continuousAt.mul
            ((Real.continuousAt_log (by linarith [hzMax z, hx₀.2])).comp
              (continuous_snd.continuousAt.sub continuousAt_const))
        exact (((hc1.sub hc2).add (continuousAt_const.mul continuous_fst.continuousAt)).add
          continuous_snd.continuousAt).continuousWithinAt))
  have hKτ_qconv : ∀ y ∈ Y, QuasiconvexOn ℝ Xτ (fun x ↦ Kτ x y) := by
    intro y _
    refine ConvexOn.quasiconvexOn ⟨hXτ_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hx_mem := hXτ_conv hx₁ hx₂ ha hb hab
    obtain ⟨hu, hb_⟩ := klTiltedReal_usc_bddBelow γ hf_usc ⟨m, hm_lb⟩ hx_mem.1
      (η := (a • x₁ + b • x₂).2) (fun z ↦ by linarith [hzMax z, hx_mem.2])
    obtain ⟨hu1, hb1⟩ := klTiltedReal_usc_bddBelow γ hf_usc ⟨m, hm_lb⟩ hx₁.1 (η := x₁.2)
      (fun z ↦ by linarith [hzMax z, hx₁.2])
    obtain ⟨hu2, hb2⟩ := klTiltedReal_usc_bddBelow γ hf_usc ⟨m, hm_lb⟩ hx₂.1 (η := x₂.2)
      (fun z ↦ by linarith [hzMax z, hx₂.2])
    have hint := integrable_of_usc_bddBelow hu hb_ (invQ y : Measure Z)
    have hint1 := integrable_of_usc_bddBelow hu1 hb1 (invQ y : Measure Z)
    have hint2 := integrable_of_usc_bddBelow hu2 hb2 (invQ y : Measure Z)
    dsimp [Kτ]
    have hmono := integral_mono hint ((hint1.const_mul a).add (hint2.const_mul b))
      (fun z ↦ klTiltedReal_convex γ z ⟨hx₁.1, by linarith [hzMax z, hx₁.2]⟩
        ⟨hx₂.1, by linarith [hzMax z, hx₂.2]⟩ ha hb hab)
    simpa [integral_add (hint1.const_mul a) (hint2.const_mul b), integral_const_mul] using hmono
  have hKτ_usc : ∀ x ∈ Xτ, UpperSemicontinuousOn (fun y ↦ Kτ x y) Y := by
    intro x hx
    obtain ⟨hu, hb⟩ := klTiltedReal_usc_bddBelow γ hf_usc ⟨m, hm_lb⟩ hx.1 (η := x.2)
      (fun z ↦ by linarith [hzMax z, hx.2])
    exact fun y hy r hr ↦ (continuousOn_weakDualInv D₀ (wassersteinBall p ε D₀) y hy).eventually
      (upperSemicontinuous_integral_probabilityMeasure hu hb (invQ y) r hr)
  have hKτ_qconc : ∀ x ∈ Xτ, QuasiconcaveOn ℝ Y (fun y ↦ Kτ x y) := by
    intro x hx
    refine ConcaveOn.quasiconcaveOn
      ⟨convex_image_toWeakDualBCF_of_convex_toMeasure
        (convex_wassersteinBall_toMeasure hp ε D₀), ?_⟩
    rintro _ ⟨Q₁, -, rfl⟩ _ ⟨Q₂, -, rfl⟩ a b ha hb hab
    dsimp [Kτ, invQ, emb]
    rw [weakDualInv_aff D₀ ha hb hab, weakDualInv_apply, weakDualInv_apply]
    obtain ⟨hu, hb_⟩ := klTiltedReal_usc_bddBelow γ hf_usc ⟨m, hm_lb⟩ hx.1 (η := x.2)
      (fun z ↦ by linarith [hzMax z, hx.2])
    have hint1 := integrable_of_usc_bddBelow hu hb_ (Q₁ : Measure Z)
    have hint2 := integrable_of_usc_bddBelow hu hb_ (Q₂ : Measure Z)
    rw [integral_add_measure hint1.smul_measure_nnreal hint2.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]
    exact le_rfl
  have hsion := Optimization.iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
    (⟨emb D₀, D₀, self_mem_wassersteinBall measurable_edist p ε D₀, rfl⟩ : Y.Nonempty)
    (convex_image_toWeakDualBCF_of_convex_toMeasure (convex_wassersteinBall_toMeasure hp ε D₀))
    ((isCompact_wassersteinBall p ε D₀).image continuous_toWeakDualBCF)
    hKτ_lsc hKτ_qconv hKτ_usc hKτ_qconc
  have hrhs_le : (⨅ (l : ℝ) (_ : 0 ≤ l) (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, f z ≤ η),
      srWdroDualObj p ε γ f D₀ l β η) ≤ ⨅ x ∈ Xτ, ⨆ y ∈ Y, (Kτ x y : EReal) := by
    refine le_iInf₂ fun x hx ↦ ?_
    have hη_all : ∀ z, f z ≤ x.2 := fun z ↦ by linarith [hzMax z, hx.2]
    rcases hx.1.eq_or_lt with hx1_0 | hx1_pos
    · have h_sup : (⨆ y ∈ Y, (Kτ x y : EReal)) = (x.2 : EReal) := by
        refine le_antisymm (iSup₂_le fun y _ ↦ ?_) ?_
        · dsimp [Kτ]; rw [← hx1_0]; simp [klTiltedReal]
        · refine le_iSup₂_of_le (emb D₀)
            ⟨D₀, self_mem_wassersteinBall measurable_edist p ε D₀, rfl⟩ ?_
          dsimp [Kτ]; rw [← hx1_0]; simp [klTiltedReal]
      rw [h_sup]
      refine (iInf₂_le_of_le 0 le_rfl (iInf₂_le_of_le 0 le_rfl (iInf₂_le x.2 hη_all))).trans ?_
      simp
    · obtain ⟨hu, hb⟩ := klTiltedReal_usc_bddBelow γ hf_usc ⟨m, hm_lb⟩ hx1_pos.le (η := x.2)
        (fun z ↦ by linarith [hzMax z, hx.2])
      have h_wdro := wdro_dual_eq hp ε D₀ hu hb
      have h_sup_eq : (⨆ y ∈ Y, (Kτ x y : EReal)) =
          ⨆ Q ∈ wassersteinBall p ε D₀,
            ((∫ z, klTiltedReal γ f x.1 x.2 z ∂(Q : Measure Z) : ℝ) : EReal) := by
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun y hy ↦ ?_
          rcases hy with ⟨Q, hQ, rfl⟩
          dsimp [Kτ, invQ, emb]; rw [weakDualInv_apply]
          exact le_iSup₂_of_le Q hQ le_rfl
        · refine iSup₂_le fun Q hQ ↦ ?_
          have h1 : ((∫ z, klTiltedReal γ f x.1 x.2 z ∂(Q : Measure Z) : ℝ) : EReal) =
              (Kτ x (emb Q) : EReal) := by dsimp [Kτ, invQ, emb]; rw [weakDualInv_apply]
          exact h1 ▸ le_iSup₂_of_le (emb Q) ⟨Q, hQ, rfl⟩ le_rfl
      rw [h_sup_eq, h_wdro]
      refine le_iInf₂ fun l hl ↦ ?_
      refine (iInf₂_le_of_le l hl
        (iInf₂_le_of_le x.1 hx1_pos.le (iInf₂_le x.2 hη_all))).trans ?_
      rw [srWdroDualObj_of_pos_margin hx1_pos.ne'
        ⟨τ, hτ, fun z ↦ by linarith [hzMax z, hx.2]⟩, EReal.coe_le_coe_iff]
      have hinner (z : Z) : (srWdroDualInner p γ f l x.1 x.2 z).toReal =
          sSup ((fun ξ ↦ klTiltedReal γ f x.1 x.2 ξ - l * dist z ξ ^ (p : ℝ)) '' Set.univ) := by
        have h_sup : srWdroDualInner p γ f l x.1 x.2 z =
            ((sSup ((fun ξ ↦ klTiltedReal γ f x.1 x.2 ξ - l * dist z ξ ^ (p : ℝ)) '' Set.univ) :
              ℝ) : EReal) := by
          rw [srWdroDualInner_def]
          have hpen_usc : UpperSemicontinuous
              fun ξ ↦ -(l * dist z ξ ^ (p : ℝ)) :=
            (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
              fun _ ↦ Or.inr (NNReal.coe_nonneg p))).neg.upperSemicontinuous
          have hbdd_z : BddAbove ((fun ξ ↦ klTiltedReal γ f x.1 x.2 ξ -
              l * dist z ξ ^ (p : ℝ)) '' Set.univ) :=
            UpperSemicontinuousOn.bddAbove_of_isCompact isCompact_univ
              ((hu.add hpen_usc).upperSemicontinuousOn Set.univ)
          rw [coe_sSup_eq_iSup_prob Set.univ_nonempty hbdd_z]
          refine le_antisymm (iSup_le fun ξ ↦ ?_) (iSup₂_le fun ξ _ ↦ ?_)
          · rw [klDualIntegrand_of_lt (γ := γ) hx1_pos.ne' (by linarith [hzMax ξ, hx.2]),
              ← EReal.coe_sub,
              ← klTiltedReal_eq_of_pos γ hx1_pos (by linarith [hzMax ξ, hx.2])]
            exact le_iSup₂_of_le ξ (Set.mem_univ ξ) le_rfl
          · refine le_iSup_of_le ξ ?_
            rw [klDualIntegrand_of_lt (γ := γ) hx1_pos.ne' (by linarith [hzMax ξ, hx.2]),
              ← EReal.coe_sub,
              ← klTiltedReal_eq_of_pos γ hx1_pos (by linarith [hzMax ξ, hx.2])]
        rw [h_sup, EReal.toReal_coe]
      simp_rw [hinner]; exact le_rfl
  have hlhs_le : (⨆ y ∈ Y, ⨅ x ∈ Xτ, (Kτ x y : EReal)) ≤
      (⨆ Q ∈ wassersteinBall p ε D₀,
        ⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, f z ≤ η), klDualObj γ f Q β η) + (τ : EReal) := by
    refine iSup₂_le fun y hy ↦ ?_
    rcases hy with ⟨Q, hQ, rfl⟩
    have h_inner : (⨅ x ∈ Xτ, (Kτ x (emb Q) : EReal)) ≤
        (⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, f z ≤ η), klDualObj γ f Q β η) + (τ : EReal) := by
      have h_all : ∀ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, f z ≤ η),
          (⨅ x ∈ Xτ, (Kτ x (emb Q) : EReal)) ≤ klDualObj γ f Q β η + (τ : EReal) := by
        intro β hβ η hη
        have hmem : (β, η + τ) ∈ Xτ := ⟨hβ, by linarith [hη zMax]⟩
        have hval : Kτ (β, η + τ) (emb Q) =
            ∫ z, klTiltedReal γ f β (η + τ) z ∂(Q : Measure Z) := by
          dsimp [Kτ, invQ, emb]; rw [weakDualInv_apply]
        calc ⨅ x ∈ Xτ, (Kτ x (emb Q) : EReal)
            ≤ (Kτ (β, η + τ) (emb Q) : EReal) := iInf₂_le (β, η + τ) hmem
          _ = ((∫ z, klTiltedReal γ f β (η + τ) z ∂(Q : Measure Z) : ℝ) : EReal) := by rw [hval]
          _ ≤ klDualObj γ f Q β η + (τ : EReal) :=
              integral_klTiltedReal_le_klDualObj_add Q hf_usc ⟨m, hm_lb⟩ hβ hη hτ
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      generalize hS : (⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, f z ≤ η), klDualObj γ f Q β η) = S
      rw [hS] at hc
      have h_ex : ∃ r : ℝ, S < (r : EReal) ∧ (r : EReal) + (τ : EReal) ≤ c := by
        cases S with
        | bot =>
          cases c with
          | bot => exact absurd hc (not_lt_of_ge bot_le)
          | top => exact ⟨0, EReal.bot_lt_coe 0, le_top⟩
          | coe c₀ =>
            refine ⟨c₀ - τ, EReal.bot_lt_coe _, ?_⟩
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
        | top => simp at hc
        | coe s₀ =>
          obtain ⟨r, hsr, hrc⟩ := EReal.exists_between_coe_real
            (show (s₀ : EReal) < c - (τ : EReal) by
              cases c with
              | bot => simp at hc
              | top => exact EReal.coe_lt_top _
              | coe c₀ =>
                rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hc
                rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith)
          refine ⟨r, hsr, ?_⟩
          cases c with
          | bot => simp at hrc
          | top => exact le_top
          | coe c₀ =>
            rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hrc
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
      obtain ⟨r, hSr, hrc⟩ := h_ex
      rw [← hS] at hSr
      simp only [iInf_lt_iff] at hSr
      obtain ⟨β, hβ, η, hη, hlt⟩ := hSr
      exact (h_all β hβ η hη).trans ((add_le_add hlt.le le_rfl).trans hrc)
    exact h_inner.trans (add_le_add (le_iSup₂_of_le Q hQ le_rfl) le_rfl)
  exact (hrhs_le.trans hsion.symm.le).trans hlhs_le

/-- Proposition 12 (, `main.tex:455-463`) specialized to a loss function
$L(\theta, z)$ satisfying `LossAssumption` at $\theta \in \Theta_0$. -/
theorem strong_duality_srWdroLoss_of_lossAssumption {Θ Z : Type*} [TopologicalSpace Θ]
    [MetricSpace Z] [CompactSpace Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    {Θ₀ : Set Θ} {p : ℝ≥0} (hp : 1 ≤ p) {L : Θ → Z → ℝ} (hL : LossAssumption Θ₀ p L)
    {θ : Θ} (hθ : θ ∈ Θ₀) (ε : ℝ≥0) {γ : ℝ≥0} (hγ : 0 < γ) (D₀ : ProbabilityMeasure Z) :
    (srWdroLoss p ε γ (L θ) D₀ : EReal) =
      ⨅ (l : ℝ) (_ : 0 ≤ l) (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, L θ z ≤ η),
        srWdroDualObj p ε γ (L θ) D₀ l β η :=
  strong_duality_srWdroLoss hp ε hγ D₀ (hL.usc_snd θ hθ)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact hL.nonneg θ hθ z⟩

end SRWDROStrongDuality

end Papers.arxiv_2503_04315
