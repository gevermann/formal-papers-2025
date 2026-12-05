module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Chugg, Tyron Lardy, Aaditya Ramdas,
   Peter Grünwald, "On admissibility in post-hoc hypothesis testing", arXiv:2508.00770,
   https://arxiv.org/abs/2508.00770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2508_00770.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# Type-I Risk as Supremum over Adversaries and Bayesian Decision Theory

This module formalizes the measurable-selection adversary representation of type-I risk and the
Bayesian post-hoc decision-theoretic results from Chugg, Lardy, Ramdas, and Grünwald,
*On admissibility in post-hoc hypothesis testing* (`arXiv:2508.00770`), under standard Lean axioms.

## Main results

- `Papers.arxiv_2508_00770.aemeasurable_eValueENNReal_of_jointlyMeasurable`,
  `Papers.arxiv_2508_00770.typeIRisk_eq_iSup_adversaries_ennreal`,
  `Papers.arxiv_2508_00770.typeIRisk_eq_iSup_adversaries_real`: type-I risk as supremum over
  measurable adversaries.
- `Papers.arxiv_2508_00770.compositeTypeIRisk_eq_iSup_adversaries`,
  `Papers.arxiv_2508_00770.compositeTypeIRisk_comp_eq_iSup_adversaries`: composite null
  extension.
- `Papers.arxiv_2508_00770.bayesian_postHoc_optimal`,
  `Papers.arxiv_2508_00770.postHocBayesRisk_eq_iInf`: post-hoc Bayes optimality of posterior
  expected-loss minimizers.
- `Papers.arxiv_2508_00770.lagrangian_bayesRisk_identity`,
  `Papers.arxiv_2508_00770.exists_lagrange_multiplier_bayesianTypeIRisk_le_one`: Lagrangian
  reformulation and existence of a Lagrange multiplier ensuring Bayesian type-I risk at most $1$.

## Source correspondence

Source file: `appendix.tex` (`arXiv:2508.00770`).

- Appendix B.2: `\label{lem:risk-as-adversary}` and
  `\label{cor:risk_as_adversary_composite}`.
- Appendix C: `\label{prop:bayesian-post-hoc-valid}` and the constrained
  Bayesian decision proposition.
-/

public section

namespace Papers.arxiv_2508_00770

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Type-I risk as supremum over adversaries -/

section RiskAsAdversary

private lemma iSup_min_nat_eq (a : ℝ≥0∞) : ⨆ N : ℕ, min a (N : ℝ≥0∞) = a := by
  refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _)
    (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hb.ne_top
  exact le_trans (le_min hb.le hN.le) (le_iSup (fun n : ℕ ↦ min a (n : ℝ≥0∞)) N)

private lemma toReal_iSup_eq_ciSup {ι : Type*} [Nonempty ι] {f : ι → ℝ≥0∞}
    (hfin : (⨆ i, f i) ≠ ∞) : (⨆ i, f i).toReal = ⨆ i, (f i).toReal := by
  have hbdd : BddAbove (Set.range fun i ↦ (f i).toReal) :=
    ⟨(⨆ i, f i).toReal, by rintro _ ⟨i, rfl⟩; exact ENNReal.toReal_mono hfin (le_iSup f i)⟩
  refine le_antisymm ?_ (ciSup_le fun i ↦ ENNReal.toReal_mono hfin (le_iSup f i))
  refine ENNReal.toReal_le_of_le_ofReal
    (le_trans ENNReal.toReal_nonneg (le_ciSup hbdd (Classical.arbitrary ι))) (iSup_le fun i ↦ ?_)
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin (le_iSup f i))]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)

/-- On standard Borel spaces with measurable type-I loss and jointly measurable $\delta$, the
associated e-variable $E_\delta(x) = \sup_b L_b(0, 1)\,\delta(x, b)$ is `AEMeasurable` with
respect to every s-finite measure on $\mathcal{X}$. -/
lemma aemeasurable_eValueENNReal_of_jointlyMeasurable
    {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Preorder ℬ]
    (μ : Measure 𝒳) [SFinite μ] (L : LossFamily ℬ) (hL : Measurable L.typeI)
    {δ : 𝒳 → ℬ → ℝ} (hδ : Measurable (Function.uncurry δ)) :
    AEMeasurable (eValueENNReal L δ) μ := by
  obtain ⟨t𝒳, _, _⟩ := StandardBorelSpace.polish (α := 𝒳)
  obtain ⟨tℬ, _, _⟩ := StandardBorelSpace.polish (α := ℬ)
  have hprod : Measurable (fun p : 𝒳 × ℬ ↦ ENNReal.ofReal (L.typeI p.2 * δ p.1 p.2)) :=
    ((hL.comp measurable_snd).mul hδ).ennreal_ofReal
  have hgen : Measurable[MeasurableSpace.generateFrom {T : Set 𝒳 | AnalyticSet T}]
      (eValueENNReal L δ) := by
    refine measurable_of_Ioi fun c ↦ ?_
    have hpre : (eValueENNReal L δ) ⁻¹' Ioi c =
        Prod.fst '' {p : 𝒳 × ℬ | c < ENNReal.ofReal (L.typeI p.2 * δ p.1 p.2)} := by
      ext x
      simp only [mem_preimage, mem_Ioi, eValueENNReal_def, lt_iSup_iff, mem_image, mem_ofPred_eq,
        Prod.exists, exists_and_right, exists_eq_right]
    rw [hpre]
    exact MeasurableSpace.measurableSet_generateFrom
      ((measurableSet_lt measurable_const hprod).analyticSet.image_of_continuous continuous_fst)
  exact (TauCeti.MeasureTheory.nullMeasurable_of_measurable_generateFrom_analyticSet μ hgen)
    |>.aemeasurable

/-- Pullback version of `aemeasurable_eValueENNReal_of_jointlyMeasurable` along a measurable
observation map $X : \Omega \to \mathcal{X}$. -/
lemma aemeasurable_eValueENNReal_comp_of_jointlyMeasurable
    {Ω 𝒳 ℬ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Preorder ℬ]
    (P : Measure Ω) [SFinite P] {X : Ω → 𝒳} (hX : Measurable X)
    (L : LossFamily ℬ) (hL : Measurable L.typeI)
    {δ : 𝒳 → ℬ → ℝ} (hδ : Measurable (Function.uncurry δ)) :
    AEMeasurable (fun ω ↦ eValueENNReal L δ (X ω)) P :=
  (aemeasurable_eValueENNReal_of_jointlyMeasurable (P.map X) L hL hδ).comp_measurable hX

/-- Type-I risk equals the supremum over all measurable adversaries $B : \mathcal{X} \to
\mathcal{B}$ for any finite measure on a standard Borel observation space $\mathcal{X}$. -/
theorem typeIRisk_eq_iSup_adversaries_measure
    {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Preorder ℬ] [Nonempty ℬ]
    (μ : Measure 𝒳) [IsFiniteMeasure μ] (L : LossFamily ℬ) (hL : Measurable L.typeI)
    {δ : 𝒳 → ℬ → ℝ} (hδ : Measurable (Function.uncurry δ)) :
    typeIRisk μ L δ =
      ⨆ (B : 𝒳 → ℬ) (_ : Measurable B),
        ∫⁻ x, ENNReal.ofReal (L.typeI (B x) * δ x (B x)) ∂μ := by
  refine le_antisymm ?_ (iSup₂_le fun B _ ↦ by
    rw [typeIRisk_def]; exact lintegral_mono fun x ↦ ofReal_mul_le_eValueENNReal L δ x (B x))
  obtain ⟨t𝒳, _, _⟩ := StandardBorelSpace.polish (α := 𝒳)
  obtain ⟨tℬ, _, _⟩ := StandardBorelSpace.polish (α := ℬ)
  set S : ℝ≥0∞ :=
    ⨆ (B : 𝒳 → ℬ) (_ : Measurable B), ∫⁻ x, ENNReal.ofReal (L.typeI (B x) * δ x (B x)) ∂μ
  have hmeas := aemeasurable_eValueENNReal_of_jointlyMeasurable μ L hL hδ
  let h : 𝒳 → ℝ≥0∞ := hmeas.mk (eValueENNReal L δ)
  have hstep : ∀ (N : ℕ) (ε : ℝ≥0), 0 < ε →
      ∫⁻ x, min (h x) (N : ℝ≥0∞) ∂μ ≤ S + (ε : ℝ≥0∞) * μ Set.univ := by
    intro N ε hε
    let R : Set (𝒳 × ℬ) :=
      {p | min (h p.1) (N : ℝ≥0∞) ≤ ENNReal.ofReal (L.typeI p.2 * δ p.1 p.2) + (ε : ℝ≥0∞)}
    have hR : MeasurableSet R :=
      measurableSet_le ((hmeas.measurable_mk.comp measurable_fst).min measurable_const)
        ((((hL.comp measurable_snd).mul hδ).ennreal_ofReal).add measurable_const)
    obtain ⟨B, hB_meas, hB_ae⟩ := hR.analyticSet.exists_measurable_ae_uniformization μ
    have hproj : ∀ᵐ x ∂μ, x ∈ Prod.fst '' R := by
      filter_upwards [hmeas.ae_eq_mk] with x hx
      by_cases hle : min (h x) (N : ℝ≥0∞) ≤ (ε : ℝ≥0∞)
      · exact ⟨(x, Classical.arbitrary ℬ), le_trans hle le_add_self, rfl⟩
      · have hlt : (ε : ℝ≥0∞) < min (h x) (N : ℝ≥0∞) := lt_of_not_ge hle
        have hsub : min (h x) (N : ℝ≥0∞) - (ε : ℝ≥0∞) < eValueENNReal L δ x :=
          lt_of_lt_of_le (ENNReal.sub_lt_self
            (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))
            (lt_of_le_of_lt zero_le hlt).ne' (ENNReal.coe_pos.mpr hε).ne')
            (hx.symm ▸ min_le_left _ _)
        rw [eValueENNReal_def, lt_iSup_iff] at hsub
        obtain ⟨b, hb⟩ := hsub
        exact ⟨(x, b), (tsub_add_cancel_of_le hlt.le).symm.trans_le (add_le_add hb.le le_rfl), rfl⟩
    calc ∫⁻ x, min (h x) (N : ℝ≥0∞) ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal (L.typeI (B x) * δ x (B x)) + (ε : ℝ≥0∞)) ∂μ :=
          lintegral_mono_ae (by filter_upwards [hproj, hB_ae] with x hx hBx using hBx hx)
      _ = (∫⁻ x, ENNReal.ofReal (L.typeI (B x) * δ x (B x)) ∂μ) + (ε : ℝ≥0∞) * μ Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ ≤ S + (ε : ℝ≥0∞) * μ Set.univ :=
          add_le_add (le_iSup₂ (f := fun (B : 𝒳 → ℬ) (_ : Measurable B) ↦
            ∫⁻ x, ENNReal.ofReal (L.typeI (B x) * δ x (B x)) ∂μ) B hB_meas) le_rfl
  have hN_le : ∀ N : ℕ, ∫⁻ x, min (h x) (N : ℝ≥0∞) ∂μ ≤ S := fun N ↦ by
    by_cases hμ0 : μ Set.univ = 0
    · simpa [hμ0] using hstep N 1 zero_lt_one
    · refine ENNReal.le_of_forall_pos_le_add fun d hd _ ↦ ?_
      have hμ_pos : 0 < (μ Set.univ).toNNReal :=
        ENNReal.toNNReal_pos hμ0 (measure_ne_top μ Set.univ)
      have hmul : ((d / (μ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) * μ Set.univ = (d : ℝ≥0∞) := by
        rw [ENNReal.coe_div hμ_pos.ne', ENNReal.coe_toNNReal (measure_ne_top μ Set.univ),
          ENNReal.div_mul_cancel hμ0 (measure_ne_top μ Set.univ)]
      simpa [hmul] using hstep N (d / (μ Set.univ).toNNReal) (div_pos hd hμ_pos)
  calc typeIRisk μ L δ
      = ∫⁻ x, h x ∂μ := by rw [typeIRisk_def, lintegral_congr_ae hmeas.ae_eq_mk]
    _ = ∫⁻ x, (⨆ N : ℕ, min (h x) (N : ℝ≥0∞)) ∂μ := by simp_rw [iSup_min_nat_eq]
    _ = ⨆ N : ℕ, ∫⁻ x, min (h x) (N : ℝ≥0∞) ∂μ :=
        lintegral_iSup (fun _ ↦ hmeas.measurable_mk.min measurable_const)
          (fun _ _ hmn _ ↦ min_le_min_left _ (Nat.cast_le.mpr hmn))
    _ ≤ S := iSup_le hN_le

/-- Extended-nonnegative adversary characterization of type-I risk for a measurable observation
$X : \Omega \to \mathcal{X}$ on a probability space $(\Omega, P)$. -/
theorem typeIRisk_eq_iSup_adversaries_ennreal
    {Ω 𝒳 ℬ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Preorder ℬ] [Nonempty ℬ]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    (L : LossFamily ℬ) (hL : Measurable L.typeI)
    {δ : 𝒳 → ℬ → ℝ} (hδ : Measurable (Function.uncurry δ)) :
    ∫⁻ ω, eValueENNReal L δ (X ω) ∂P =
      ⨆ (B : 𝒳 → ℬ) (_ : Measurable B),
        ∫⁻ ω, ENNReal.ofReal (L.typeI (B (X ω)) * δ (X ω) (B (X ω))) ∂P := by
  have hmeas := aemeasurable_eValueENNReal_of_jointlyMeasurable (P.map X) L hL hδ
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [← lintegral_map' hmeas hX.aemeasurable, ← typeIRisk_def,
    typeIRisk_eq_iSup_adversaries_measure (P.map X) L hL hδ]
  refine iSup_congr fun B ↦ iSup_congr fun hB ↦ lintegral_map ?_ hX
  exact ((hL.comp hB).mul (hδ.comp (measurable_id.prodMk hB))).ennreal_ofReal

/-- Bochner-integral adversary characterization of type-I risk: when $\delta$ has finite type-I
risk and nonnegative values, the real expectation of $E_\delta(X)$ equals the supremum over
measurable adversaries $B \in \mathbf{U}$ of $\mathbb{E}_P[L_{B(X)}(0, \delta(X, B(X)))]$. -/
theorem typeIRisk_eq_iSup_adversaries_real
    {Ω 𝒳 ℬ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Preorder ℬ] [Nonempty ℬ]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    (L : LossFamily ℬ) (hL : Measurable L.typeI)
    {δ : 𝒳 → ℬ → ℝ} (hδ : Measurable (Function.uncurry δ))
    (hδ_nonneg : ∀ x b, 0 ≤ δ x b) (hfin : typeIRisk (P.map X) L δ < ∞) :
    ∫ ω, eValueOfTest L δ (X ω) ∂P =
      ⨆ B : allAdversaries 𝒳 ℬ,
        ∫ ω, expectedTypeILoss L (B.1 (X ω)) (δ (X ω) (B.1 (X ω))) ∂P := by
  have hmeas_map := aemeasurable_eValueENNReal_of_jointlyMeasurable (P.map X) L hL hδ
  have hmeas_comp := hmeas_map.comp_measurable hX
  have hlint_lt : ∫⁻ ω, eValueENNReal L δ (X ω) ∂P < ∞ := by
    rwa [← lintegral_map' hmeas_map hX.aemeasurable, ← typeIRisk_def]
  have hlhs : ∫ ω, eValueOfTest L δ (X ω) ∂P = (∫⁻ ω, eValueENNReal L δ (X ω) ∂P).toReal := by
    simp_rw [eValueOfTest_def]; exact integral_toReal hmeas_comp (ae_lt_top' hmeas_comp hlint_lt.ne)
  have _ : Nonempty (allAdversaries 𝒳 ℬ) :=
    ⟨⟨fun _ ↦ Classical.arbitrary ℬ, mem_allAdversaries_iff.mpr measurable_const⟩⟩
  have hsup_eq :
      (⨆ (B : 𝒳 → ℬ) (_ : Measurable B),
        ∫⁻ ω, ENNReal.ofReal (L.typeI (B (X ω)) * δ (X ω) (B (X ω))) ∂P) =
      ⨆ B : allAdversaries 𝒳 ℬ,
        ∫⁻ ω, ENNReal.ofReal (L.typeI (B.1 (X ω)) * δ (X ω) (B.1 (X ω))) ∂P :=
    le_antisymm
      (iSup₂_le fun B hB ↦ le_iSup (fun B' : allAdversaries 𝒳 ℬ ↦
        ∫⁻ ω, ENNReal.ofReal (L.typeI (B'.1 (X ω)) * δ (X ω) (B'.1 (X ω))) ∂P)
        ⟨B, mem_allAdversaries_iff.mpr hB⟩)
      (iSup_le fun B ↦ le_iSup₂ (f := fun (B' : 𝒳 → ℬ) (_ : Measurable B') ↦
        ∫⁻ ω, ENNReal.ofReal (L.typeI (B' (X ω)) * δ (X ω) (B' (X ω))) ∂P)
        B.1 (mem_allAdversaries_iff.mp B.2))
  have hsup_ne :
      (⨆ B : allAdversaries 𝒳 ℬ,
        ∫⁻ ω, ENNReal.ofReal (L.typeI (B.1 (X ω)) * δ (X ω) (B.1 (X ω))) ∂P) ≠ ∞ := by
    rw [← hsup_eq, ← typeIRisk_eq_iSup_adversaries_ennreal P hX L hL hδ]; exact hlint_lt.ne
  rw [hlhs, typeIRisk_eq_iSup_adversaries_ennreal P hX L hL hδ, hsup_eq,
    toReal_iSup_eq_ciSup hsup_ne]
  refine iSup_congr fun B ↦ ?_
  have hB : Measurable B.1 := mem_allAdversaries_iff.mp B.2
  have hnn : 0 ≤ᵐ[P] fun ω ↦ L.typeI (B.1 (X ω)) * δ (X ω) (B.1 (X ω)) :=
    Eventually.of_forall fun ω ↦ mul_nonneg (L.typeI_nonneg _) (hδ_nonneg _ _)
  have hB_int : Integrable (fun ω ↦ L.typeI (B.1 (X ω)) * δ (X ω) (B.1 (X ω))) P :=
    ⟨(((hL.comp hB).comp hX).mul (hδ.comp (hX.prodMk (hB.comp hX)))).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr <| lt_of_le_of_lt
        (lintegral_mono fun ω ↦ ofReal_mul_le_eValueENNReal L δ (X ω) (B.1 (X ω))) hlint_lt⟩
  simp_rw [expectedTypeILoss_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hB_int hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Composite-null adversary characterization on $\mathcal{X}$. -/
theorem compositeTypeIRisk_eq_iSup_adversaries
    {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Preorder ℬ] [Nonempty ℬ]
    (Pset : Set (Measure 𝒳)) (hP : ∀ P ∈ Pset, IsProbabilityMeasure P)
    (L : LossFamily ℬ) (hL : Measurable L.typeI)
    {δ : 𝒳 → ℬ → ℝ} (hδ : Measurable (Function.uncurry δ)) :
    compositeTypeIRisk Pset L δ =
      ⨆ P ∈ Pset, ⨆ (B : 𝒳 → ℬ) (_ : Measurable B),
        ∫⁻ x, ENNReal.ofReal (L.typeI (B x) * δ x (B x)) ∂P := by
  rw [compositeTypeIRisk_def]
  refine iSup_congr fun P ↦ iSup_congr fun hPm ↦ ?_
  have _ : IsProbabilityMeasure P := hP P hPm
  exact typeIRisk_eq_iSup_adversaries_measure P L hL hδ

/-- Composite-null adversary characterization on $(\Omega, \mathcal{P}, X)$. -/
theorem compositeTypeIRisk_comp_eq_iSup_adversaries
    {Ω 𝒳 ℬ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Preorder ℬ] [Nonempty ℬ]
    (Pset : Set (Measure Ω)) (hP : ∀ P ∈ Pset, IsProbabilityMeasure P)
    {X : Ω → 𝒳} (hX : Measurable X) (L : LossFamily ℬ) (hL : Measurable L.typeI)
    {δ : 𝒳 → ℬ → ℝ} (hδ : Measurable (Function.uncurry δ)) :
    ⨆ P ∈ Pset, ∫⁻ ω, eValueENNReal L δ (X ω) ∂P =
      ⨆ P ∈ Pset, ⨆ (B : 𝒳 → ℬ) (_ : Measurable B),
        ∫⁻ ω, ENNReal.ofReal (L.typeI (B (X ω)) * δ (X ω) (B (X ω))) ∂P := by
  refine iSup_congr fun P ↦ iSup_congr fun hPm ↦ ?_
  have _ : IsProbabilityMeasure P := hP P hPm
  exact typeIRisk_eq_iSup_adversaries_ennreal P hX L hL hδ

end RiskAsAdversary

/-! ### Part 2: Relationship to Bayesian decision theory -/

section BayesianDecision

variable {Θ 𝒳 ℬ 𝒜 : Type*} [MeasurableSpace Θ]

/-- Marginal density $p(x) = \int_\Theta p(x \mid \theta)\,d\pi(\theta)$. -/
noncomputable def marginalDensity (π : Measure Θ) (p : Θ → 𝒳 → ℝ≥0∞) (x : 𝒳) : ℝ≥0∞ :=
  ∫⁻ θ, p θ x ∂π

/-- Definitional expansion of `marginalDensity`. -/
lemma marginalDensity_def (π : Measure Θ) (p : Θ → 𝒳 → ℝ≥0∞) (x : 𝒳) :
    marginalDensity π p x = ∫⁻ θ, p θ x ∂π := (rfl)

/-- Posterior measure $\pi(\cdot \mid x)$ with density $\theta \mapsto p(x \mid \theta) / p(x)$
relative to the prior $\pi$. -/
noncomputable def posteriorMeasure (π : Measure Θ) (p : Θ → 𝒳 → ℝ≥0∞) (x : 𝒳) : Measure Θ :=
  π.withDensity (fun θ ↦ p θ x / marginalDensity π p x)

/-- Definitional expansion of `posteriorMeasure`. -/
lemma posteriorMeasure_def (π : Measure Θ) (p : Θ → 𝒳 → ℝ≥0∞) (x : 𝒳) :
    posteriorMeasure π p x = π.withDensity (fun θ ↦ p θ x / marginalDensity π p x) := (rfl)

variable [MeasurableSpace 𝒳]

/-- Measurability of the marginal density $x \mapsto \int_\Theta p(x \mid \theta)\,d\pi(\theta)$. -/
lemma measurable_marginalDensity (π : Measure Θ) [SFinite π] {p : Θ → 𝒳 → ℝ≥0∞}
    (hp : Measurable (Function.uncurry p)) : Measurable (marginalDensity π p) :=
  hp.lintegral_prod_left

/-- Finite joint mass implies that the marginal density is $\mu$-a.e. finite. -/
lemma ae_marginalDensity_ne_top (π : Measure Θ) [SFinite π] (μ : Measure 𝒳) [SFinite μ]
    {p : Θ → 𝒳 → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    (hfin : ∫⁻ θ, ∫⁻ x, p θ x ∂μ ∂π < ∞) : ∀ᵐ x ∂μ, marginalDensity π p x ≠ ∞ := by
  have hint : ∫⁻ x, marginalDensity π p x ∂μ < ∞ := by
    simpa only [marginalDensity_def, ← lintegral_lintegral_swap hp.aemeasurable] using hfin
  exact (ae_lt_top (measurable_marginalDensity π hp) hint.ne).mono fun _ hx ↦ hx.ne

/-- Bayes disintegration identity relating the joint expectation to the marginal expectation of
the posterior expectation. -/
lemma lintegral_mul_density_eq_posterior (π : Measure Θ) [SFinite π] (μ : Measure 𝒳) [SFinite μ]
    {p : Θ → 𝒳 → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    (hmarg : ∀ᵐ x ∂μ, marginalDensity π p x ≠ ∞)
    {f : Θ → 𝒳 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ θ, ∫⁻ x, f θ x * p θ x ∂μ ∂π =
      ∫⁻ x, (∫⁻ θ, f θ x ∂(posteriorMeasure π p x)) * marginalDensity π p x ∂μ := by
  rw [lintegral_lintegral_swap (hf.mul hp).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hmarg] with x hmx
  have hpx : Measurable (fun θ ↦ p θ x) := hp.comp (measurable_id.prodMk measurable_const)
  have hfx : Measurable (fun θ ↦ f θ x) := hf.comp (measurable_id.prodMk measurable_const)
  by_cases hm0 : marginalDensity π p x = 0
  · rw [hm0, mul_zero]
    have hae0 : ∀ᵐ θ ∂π, p θ x = 0 :=
      (lintegral_eq_zero_iff hpx).mp (by simpa [marginalDensity_def] using hm0)
    exact (lintegral_congr_ae (hae0.mono fun _ hθ ↦ by simp [hθ])).trans lintegral_zero
  · rw [posteriorMeasure_def, lintegral_withDensity_eq_lintegral_mul π (hpx.div_const _) hfx,
      ← lintegral_mul_const _ ((hpx.div_const _).mul hfx)]
    refine lintegral_congr fun θ ↦ ?_
    simp only [Pi.mul_apply]; rw [mul_right_comm, ENNReal.div_mul_cancel hm0 hmx, mul_comm]

/-- Post-hoc Bayes risk $\mathbb{E}_{\theta \sim \pi} \mathbb{E}_{X \sim P_\theta}[L_{B(X)}(\theta,
\phi(X))]$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def postHocBayesRiskENNReal (π : Measure Θ) (μ : Measure 𝒳) (p : Θ → 𝒳 → ℝ≥0∞)
    (L : ℬ → Θ → 𝒜 → ℝ≥0∞) (B : 𝒳 → ℬ) (φ : 𝒳 → 𝒜) : ℝ≥0∞ :=
  ∫⁻ θ, ∫⁻ x, L (B x) θ (φ x) * p θ x ∂μ ∂π

/-- Definitional expansion of `postHocBayesRiskENNReal`. -/
lemma postHocBayesRiskENNReal_def (π : Measure Θ) (μ : Measure 𝒳) (p : Θ → 𝒳 → ℝ≥0∞)
    (L : ℬ → Θ → 𝒜 → ℝ≥0∞) (B : 𝒳 → ℬ) (φ : 𝒳 → 𝒜) :
    postHocBayesRiskENNReal π μ p L B φ = ∫⁻ θ, ∫⁻ x, L (B x) θ (φ x) * p θ x ∂μ ∂π := (rfl)

/-- Post-hoc Bayes optimality, pairwise form: minimizing the expected posterior loss at every $x$
minimizes the post-hoc Bayes risk against every competing decision rule. -/
theorem bayesian_postHoc_optimal (π : Measure Θ) [SFinite π] (μ : Measure 𝒳) [SFinite μ]
    {p : Θ → 𝒳 → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    (hmarg : ∀ᵐ x ∂μ, marginalDensity π p x ≠ ∞)
    (L : ℬ → Θ → 𝒜 → ℝ≥0∞) (B : 𝒳 → ℬ) {φStar φ : 𝒳 → 𝒜}
    (hφStar_meas : Measurable (Function.uncurry fun θ x ↦ L (B x) θ (φStar x)))
    (hφ_meas : Measurable (Function.uncurry fun θ x ↦ L (B x) θ (φ x)))
    (hopt : ∀ x a,
      ∫⁻ θ, L (B x) θ (φStar x) ∂(posteriorMeasure π p x) ≤
        ∫⁻ θ, L (B x) θ a ∂(posteriorMeasure π p x)) :
    postHocBayesRiskENNReal π μ p L B φStar ≤ postHocBayesRiskENNReal π μ p L B φ := by
  rw [postHocBayesRiskENNReal_def, postHocBayesRiskENNReal_def,
    lintegral_mul_density_eq_posterior π μ hp hmarg hφStar_meas,
    lintegral_mul_density_eq_posterior π μ hp hmarg hφ_meas]
  exact lintegral_mono fun x ↦ mul_le_mul_of_nonneg_right (hopt x (φ x)) zero_le

/-- Post-hoc Bayes optimality, infimum form: a measurable posterior expected-loss minimizer
achieves the infimum of the post-hoc Bayes risk over all measurable decision rules. -/
theorem postHocBayesRisk_eq_iInf [MeasurableSpace ℬ] [MeasurableSpace 𝒜]
    (π : Measure Θ) [SFinite π] (μ : Measure 𝒳) [SFinite μ]
    {p : Θ → 𝒳 → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    (hmarg : ∀ᵐ x ∂μ, marginalDensity π p x ≠ ∞)
    (L : ℬ → Θ → 𝒜 → ℝ≥0∞) (hL : Measurable (fun q : ℬ × Θ × 𝒜 ↦ L q.1 q.2.1 q.2.2))
    {B : 𝒳 → ℬ} (hB : Measurable B) {φStar : 𝒳 → 𝒜} (hφStar : Measurable φStar)
    (hopt : ∀ x a,
      ∫⁻ θ, L (B x) θ (φStar x) ∂(posteriorMeasure π p x) ≤
        ∫⁻ θ, L (B x) θ a ∂(posteriorMeasure π p x)) :
    postHocBayesRiskENNReal π μ p L B φStar =
      ⨅ (φ : 𝒳 → 𝒜) (_ : Measurable φ), postHocBayesRiskENNReal π μ p L B φ := by
  have hcomp : ∀ {φ : 𝒳 → 𝒜}, Measurable φ →
      Measurable (Function.uncurry fun θ x ↦ L (B x) θ (φ x)) := fun {φ} hφ ↦
    hL.comp ((hB.comp measurable_snd).prodMk (measurable_fst.prodMk (hφ.comp measurable_snd)))
  exact le_antisymm
    (le_iInf₂ fun φ hφ ↦ bayesian_postHoc_optimal π μ hp hmarg L B (hcomp hφStar) (hcomp hφ) hopt)
    (iInf₂_le φStar hφStar)

/-! ### Constrained Bayesian decision theory with Lagrange multiplier -/

/-- Extended-nonnegative Bayes risk of a binary decision rule $\delta : \mathcal{X} \to
\mathrm{Bool}$. -/
noncomputable def bayesRiskENNReal (π : Measure Θ) (μ : Measure 𝒳) (p : Θ → 𝒳 → ℝ≥0∞)
    (L : Θ → Bool → ℝ) (δ : 𝒳 → Bool) : ℝ≥0∞ :=
  ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (L θ (δ x)) * p θ x ∂μ ∂π

/-- Definitional expansion of `bayesRiskENNReal`. -/
lemma bayesRiskENNReal_def (π : Measure Θ) (μ : Measure 𝒳) (p : Θ → 𝒳 → ℝ≥0∞)
    (L : Θ → Bool → ℝ) (δ : 𝒳 → Bool) :
    bayesRiskENNReal π μ p L δ = ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (L θ (δ x)) * p θ x ∂μ ∂π := (rfl)

/-- Real-valued Bayes risk $B_\pi(\delta)$. -/
noncomputable def bayesRiskReal (π : Measure Θ) (μ : Measure 𝒳) (p : Θ → 𝒳 → ℝ≥0∞)
    (L : Θ → Bool → ℝ) (δ : 𝒳 → Bool) : ℝ :=
  (bayesRiskENNReal π μ p L δ).toReal

/-- Definitional expansion of `bayesRiskReal`. -/
lemma bayesRiskReal_def (π : Measure Θ) (μ : Measure 𝒳) (p : Θ → 𝒳 → ℝ≥0∞)
    (L : Θ → Bool → ℝ) (δ : 𝒳 → Bool) :
    bayesRiskReal π μ p L δ = (bayesRiskENNReal π μ p L δ).toReal := (rfl)

/-- Bayesian type-I risk $S_\pi(\delta)$ under the conditional null prior $\pi(\cdot \mid
\Theta_0)$. -/
noncomputable def bayesianTypeIRisk (π : Measure Θ) (Θ₀ : Set Θ) (μ : Measure 𝒳)
    (p : Θ → 𝒳 → ℝ≥0∞) (L : Θ → Bool → ℝ) (δ : 𝒳 → Bool) : ℝ :=
  (bayesRiskENNReal π[|Θ₀] μ p L δ).toReal

/-- Definitional expansion of `bayesianTypeIRisk`. -/
lemma bayesianTypeIRisk_def (π : Measure Θ) (Θ₀ : Set Θ) (μ : Measure 𝒳)
    (p : Θ → 𝒳 → ℝ≥0∞) (L : Θ → Bool → ℝ) (δ : 𝒳 → Bool) :
    bayesianTypeIRisk π Θ₀ μ p L δ = (bayesRiskENNReal π[|Θ₀] μ p L δ).toReal := (rfl)

/-- Lagrangian-reweighted loss scaling the null loss by $(\pi(\Theta_0) + \lambda) /
\pi(\Theta_0)$ on $\Theta_0$. -/
noncomputable def lagrangianLoss (π : Measure Θ) (Θ₀ : Set Θ) (L : Θ → Bool → ℝ) (lam : ℝ)
    (θ : Θ) (a : Bool) : ℝ := by
  classical
  exact if θ ∈ Θ₀ then ((π.real Θ₀ + lam) / π.real Θ₀) * L θ a else L θ a

/-- Evaluation of `lagrangianLoss` on $\Theta_0$. -/
@[simp]
lemma lagrangianLoss_of_mem {π : Measure Θ} {Θ₀ : Set Θ} {L : Θ → Bool → ℝ} {lam : ℝ}
    {θ : Θ} (hθ : θ ∈ Θ₀) (a : Bool) :
    lagrangianLoss π Θ₀ L lam θ a = ((π.real Θ₀ + lam) / π.real Θ₀) * L θ a := by
  simp [lagrangianLoss, hθ]

/-- Evaluation of `lagrangianLoss` outside $\Theta_0$. -/
@[simp]
lemma lagrangianLoss_of_not_mem {π : Measure Θ} {Θ₀ : Set Θ} {L : Θ → Bool → ℝ} {lam : ℝ}
    {θ : Θ} (hθ : θ ∉ Θ₀) (a : Bool) :
    lagrangianLoss π Θ₀ L lam θ a = L θ a := by
  simp [lagrangianLoss, hθ]

/-- Binary Bayes decision rule: rejects (`true`) iff the posterior expected loss of rejecting is
at most that of sustaining (`false`). -/
noncomputable def bayesBinaryRule (π : Measure Θ) (p : Θ → 𝒳 → ℝ≥0∞)
    (L : Θ → Bool → ℝ) (x : 𝒳) : Bool := by
  classical
  exact decide (∫⁻ θ, ENNReal.ofReal (L θ true) ∂(posteriorMeasure π p x) ≤
    ∫⁻ θ, ENNReal.ofReal (L θ false) ∂(posteriorMeasure π p x))

omit [MeasurableSpace 𝒳] in
/-- Characterization of when `bayesBinaryRule` outputs `true`. -/
@[simp]
lemma bayesBinaryRule_eq_true_iff (π : Measure Θ) (p : Θ → 𝒳 → ℝ≥0∞)
    (L : Θ → Bool → ℝ) (x : 𝒳) :
    bayesBinaryRule π p L x = true ↔
      ∫⁻ θ, ENNReal.ofReal (L θ true) ∂(posteriorMeasure π p x) ≤
        ∫⁻ θ, ENNReal.ofReal (L θ false) ∂(posteriorMeasure π p x) := by
  simp [bayesBinaryRule]

private lemma measurable_posteriorExpectedLoss (π : Measure Θ) [SFinite π]
    {p : Θ → 𝒳 → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    {g : Θ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x ↦ ∫⁻ θ, g θ ∂(posteriorMeasure π p x)) := by
  have hrew : (fun x ↦ ∫⁻ θ, g θ ∂(posteriorMeasure π p x)) =
      fun x ↦ ∫⁻ θ, (p θ x / marginalDensity π p x) * g θ ∂π := by
    ext x
    have hpx : Measurable (fun θ ↦ p θ x) := hp.comp (measurable_id.prodMk measurable_const)
    rw [posteriorMeasure_def, lintegral_withDensity_eq_lintegral_mul π (hpx.div_const _) hg]
    rfl
  rw [hrew]
  exact ((hp.div ((measurable_marginalDensity π hp).comp measurable_snd)).mul
    (hg.comp measurable_fst)).lintegral_prod_left

/-- The binary Bayes rule is measurable. -/
lemma measurable_bayesBinaryRule (π : Measure Θ) [SFinite π]
    {p : Θ → 𝒳 → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    {L : Θ → Bool → ℝ} (hL : ∀ a, Measurable (fun θ ↦ L θ a)) :
    Measurable (bayesBinaryRule π p L) := by
  have hs : MeasurableSet {x | bayesBinaryRule π p L x = true} := by
    simpa only [bayesBinaryRule_eq_true_iff] using measurableSet_le
      (measurable_posteriorExpectedLoss π hp (hL true).ennreal_ofReal)
      (measurable_posteriorExpectedLoss π hp (hL false).ennreal_ofReal)
  have hite : bayesBinaryRule π p L =
      fun x ↦ if bayesBinaryRule π p L x = true then true else false := by
    ext x; cases bayesBinaryRule π p L x <;> rfl
  rw [hite]; exact Measurable.ite hs measurable_const measurable_const

omit [MeasurableSpace 𝒳] in
/-- At every observation $x$, `bayesBinaryRule` minimizes posterior expected loss over `Bool`. -/
lemma bayesBinaryRule_isPosteriorOptimal (π : Measure Θ) (p : Θ → 𝒳 → ℝ≥0∞)
    (L : Θ → Bool → ℝ) (x : 𝒳) (a : Bool) :
    ∫⁻ θ, ENNReal.ofReal (L θ (bayesBinaryRule π p L x)) ∂(posteriorMeasure π p x) ≤
      ∫⁻ θ, ENNReal.ofReal (L θ a) ∂(posteriorMeasure π p x) := by
  by_cases h : ∫⁻ θ, ENNReal.ofReal (L θ true) ∂(posteriorMeasure π p x) ≤
      ∫⁻ θ, ENNReal.ofReal (L θ false) ∂(posteriorMeasure π p x)
  · rw [(bayesBinaryRule_eq_true_iff π p L x).mpr h]; cases a <;> [exact h; exact le_rfl]
  · have hfalse : bayesBinaryRule π p L x = false := by
      cases hbx : bayesBinaryRule π p L x
      · rfl
      · exact (h ((bayesBinaryRule_eq_true_iff π p L x).mp hbx)).elim
    rw [hfalse]; cases a <;> [exact le_rfl; exact le_of_not_ge h]

private lemma measurable_uncurry_bool_loss {L : Θ → Bool → ℝ}
    (hL : ∀ a, Measurable (fun θ ↦ L θ a)) {δ : 𝒳 → Bool} (hδ : Measurable δ) :
    Measurable (Function.uncurry fun θ x ↦ ENNReal.ofReal (L θ (δ x))) := by
  have heq : (Function.uncurry fun θ x ↦ ENNReal.ofReal (L θ (δ x))) =
      fun q : Θ × 𝒳 ↦ if δ q.2 = true then ENNReal.ofReal (L q.1 true)
        else ENNReal.ofReal (L q.1 false) := by
    ext ⟨θ, x⟩; cases h : δ x <;> simp [h]
  rw [heq]
  exact Measurable.ite ((measurableSet_singleton true).preimage (hδ.comp measurable_snd))
    ((hL true).ennreal_ofReal.comp measurable_fst) ((hL false).ennreal_ofReal.comp measurable_fst)

/-- `bayesBinaryRule` minimizes `bayesRiskReal` over all measurable binary decision rules. -/
theorem bayesBinaryRule_minimizes_bayesRiskReal (π : Measure Θ) [SFinite π]
    (μ : Measure 𝒳) [SFinite μ]
    {p : Θ → 𝒳 → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    (hmarg : ∀ᵐ x ∂μ, marginalDensity π p x ≠ ∞)
    {L : Θ → Bool → ℝ} (hL : ∀ a, Measurable (fun θ ↦ L θ a))
    (hfin : ∀ a, bayesRiskENNReal π μ p L (fun _ ↦ a) < ∞)
    {δ : 𝒳 → Bool} (hδ : Measurable δ) :
    bayesRiskReal π μ p L (bayesBinaryRule π p L) ≤ bayesRiskReal π μ p L δ := by
  have hle_enn :
      bayesRiskENNReal π μ p L (bayesBinaryRule π p L) ≤ bayesRiskENNReal π μ p L δ := by
    simpa only [bayesRiskENNReal_def, postHocBayesRiskENNReal_def] using
      bayesian_postHoc_optimal π μ hp hmarg
        (fun (_ : Unit) θ a ↦ ENNReal.ofReal (L θ a)) (fun _ ↦ ())
        (measurable_uncurry_bool_loss hL (measurable_bayesBinaryRule π hp hL))
        (measurable_uncurry_bool_loss hL hδ) (bayesBinaryRule_isPosteriorOptimal π p L)
  have hδ_fin : bayesRiskENNReal π μ p L δ < ∞ := by
    have hmt : Measurable (Function.uncurry fun θ x ↦ ENNReal.ofReal (L θ true) * p θ x) :=
      ((hL true).ennreal_ofReal.comp measurable_fst).mul hp
    calc bayesRiskENNReal π μ p L δ
        ≤ ∫⁻ θ, ∫⁻ x, (ENNReal.ofReal (L θ true) * p θ x +
            ENNReal.ofReal (L θ false) * p θ x) ∂μ ∂π :=
          lintegral_mono fun θ ↦ lintegral_mono fun x ↦ by
            cases δ x <;> [exact le_add_self; exact le_self_add]
      _ = ∫⁻ θ, ((∫⁻ x, ENNReal.ofReal (L θ true) * p θ x ∂μ) +
            ∫⁻ x, ENNReal.ofReal (L θ false) * p θ x ∂μ) ∂π :=
          lintegral_congr fun _ ↦
            lintegral_add_left (hmt.comp (measurable_const.prodMk measurable_id)) _
      _ = bayesRiskENNReal π μ p L (fun _ ↦ true) + bayesRiskENNReal π μ p L (fun _ ↦ false) := by
          rw [lintegral_add_left hmt.lintegral_prod_right, bayesRiskENNReal_def,
            bayesRiskENNReal_def]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨hfin true, hfin false⟩
  rw [bayesRiskReal_def, bayesRiskReal_def]; exact ENNReal.toReal_mono hδ_fin.ne hle_enn

/-- Lagrangian reformulation identity: for $\lambda \ge 0$ and finite Bayes risk,
$B_\pi(\delta) + \lambda (S_\pi(\delta) - 1) = B_\pi^{\widehat{L}_\lambda}(\delta) - \lambda$. -/
theorem lagrangian_bayesRisk_identity (π : Measure Θ) [IsFiniteMeasure π]
    {Θ₀ : Set Θ} (hΘ₀ : MeasurableSet Θ₀) (hπ₀ : 0 < π Θ₀)
    (μ : Measure 𝒳) (p : Θ → 𝒳 → ℝ≥0∞) (L : Θ → Bool → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {δ : 𝒳 → Bool} (hfin : bayesRiskENNReal π μ p L δ < ∞) :
    bayesRiskReal π μ p L δ + lam * (bayesianTypeIRisk π Θ₀ μ p L δ - 1) =
      bayesRiskReal π μ p (lagrangianLoss π Θ₀ L lam) δ - lam := by
  let g : Θ → ℝ≥0∞ := fun θ ↦ ∫⁻ x, ENNReal.ofReal (L θ (δ x)) * p θ x ∂μ
  let I₀ : ℝ≥0∞ := ∫⁻ θ in Θ₀, g θ ∂π
  let I₁ : ℝ≥0∞ := ∫⁻ θ in Θ₀ᶜ, g θ ∂π
  have hsum : bayesRiskENNReal π μ p L δ = I₀ + I₁ := by
    rw [bayesRiskENNReal_def, ← lintegral_add_compl g hΘ₀]
  have hI₀_ne : I₀ ≠ ∞ := ne_top_of_le_ne_top hfin.ne (hsum ▸ le_self_add)
  have hI₁_ne : I₁ ≠ ∞ := ne_top_of_le_ne_top hfin.ne (hsum ▸ le_add_self)
  have hπ₀_pos : 0 < π.real Θ₀ := ENNReal.toReal_pos hπ₀.ne' (measure_ne_top π Θ₀)
  set c : ℝ := (π.real Θ₀ + lam) / π.real Θ₀
  have hc_nn : 0 ≤ c := div_nonneg (add_nonneg hπ₀_pos.le hlam) hπ₀_pos.le
  have hLhat :
      bayesRiskENNReal π μ p (lagrangianLoss π Θ₀ L lam) δ = ENNReal.ofReal c * I₀ + I₁ := by
    rw [bayesRiskENNReal_def, ← lintegral_add_compl _ hΘ₀]
    congr 1
    · rw [← lintegral_const_mul' (ENNReal.ofReal c) g ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hΘ₀ fun θ hθ ↦ ?_
      rw [← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun _ ↦ ?_
      rw [lagrangianLoss_of_mem hθ, ENNReal.ofReal_mul hc_nn, mul_assoc]
    · exact setLIntegral_congr_fun hΘ₀.compl fun θ hθ ↦
        lintegral_congr fun _ ↦ by rw [lagrangianLoss_of_not_mem hθ]
  rw [bayesRiskReal_def, bayesRiskReal_def, bayesianTypeIRisk_def, hsum, hLhat,
    bayesRiskENNReal_def, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
    ENNReal.toReal_add hI₀_ne hI₁_ne,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₀_ne) hI₁_ne,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hc_nn,
    ← Measure.real_def]
  have hne : π.real Θ₀ ≠ 0 := hπ₀_pos.ne'
  simp only [c]; field_simp [hne]; ring

/-- Existence of a Lagrange multiplier for constrained Bayesian type-I risk control: there exists
$\lambda \ge 0$ such that the binary Bayes rule for $\widehat{L}_\lambda$ is measurable,
minimizes the Lagrangian Bayes risk, and satisfies $S_\pi(\delta_\lambda) \le 1$. -/
theorem exists_lagrange_multiplier_bayesianTypeIRisk_le_one
    (π : Measure Θ) [IsFiniteMeasure π] (μ : Measure 𝒳) [SFinite μ]
    {Θ₀ : Set Θ} (hΘ₀ : MeasurableSet Θ₀) (hπ₀ : 0 < π Θ₀)
    {p : Θ → 𝒳 → ℝ≥0∞} (hp : Measurable (Function.uncurry p))
    (hmarg : ∀ᵐ x ∂μ, marginalDensity π p x ≠ ∞)
    {L : Θ → Bool → ℝ} (hL_meas : ∀ a, Measurable (fun θ ↦ L θ a))
    (hL_null : ∀ θ ∈ Θ₀, L θ false = 0) (hL_alt : ∀ θ ∉ Θ₀, L θ true = 0)
    (hfin : ∀ a, bayesRiskENNReal π μ p L (fun _ ↦ a) < ∞) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      Measurable (bayesBinaryRule π p (lagrangianLoss π Θ₀ L lam)) ∧
      (∀ δ : 𝒳 → Bool, Measurable δ →
        bayesRiskReal π μ p (lagrangianLoss π Θ₀ L lam)
          (bayesBinaryRule π p (lagrangianLoss π Θ₀ L lam)) ≤
        bayesRiskReal π μ p (lagrangianLoss π Θ₀ L lam) δ) ∧
      bayesianTypeIRisk π Θ₀ μ p L
        (bayesBinaryRule π p (lagrangianLoss π Θ₀ L lam)) ≤ 1 := by
  classical
  have hπ₀_pos : 0 < π.real Θ₀ := ENNReal.toReal_pos hπ₀.ne' (measure_ne_top π Θ₀)
  let c : ℕ → ℝ := fun n ↦ (π.real Θ₀ + (n : ℝ)) / π.real Θ₀
  have hc_pos : ∀ n, 0 < c n := fun n ↦
    div_pos (add_pos_of_pos_of_nonneg hπ₀_pos (Nat.cast_nonneg n)) hπ₀_pos
  let E : Bool → 𝒳 → ℝ≥0∞ := fun a x ↦ ∫⁻ θ, ENNReal.ofReal (L θ a) ∂(posteriorMeasure π p x)
  have hE_meas : ∀ a, Measurable (E a) := fun a ↦
    measurable_posteriorExpectedLoss π hp (hL_meas a).ennreal_ofReal
  have hmarg_meas : Measurable (marginalDensity π p) := measurable_marginalDensity π hp
  have hLhat_meas : ∀ (n : ℕ) a, Measurable (fun θ ↦ lagrangianLoss π Θ₀ L (n : ℝ) θ a) := by
    intro n a
    have heq : (fun θ ↦ lagrangianLoss π Θ₀ L (n : ℝ) θ a) =
        fun θ ↦ if θ ∈ Θ₀ then c n * L θ a else L θ a := by
      ext θ; by_cases hθ : θ ∈ Θ₀ <;> simp [hθ, c]
    rw [heq]; exact Measurable.ite hΘ₀ (measurable_const.mul (hL_meas a)) (hL_meas a)
  let δn : ℕ → 𝒳 → Bool := fun n ↦ bayesBinaryRule π p (lagrangianLoss π Θ₀ L (n : ℝ))
  have hδn_meas : ∀ n, Measurable (δn n) := fun n ↦ measurable_bayesBinaryRule π hp (hLhat_meas n)
  have hδn_true : ∀ n x, δn n x = true ↔ ENNReal.ofReal (c n) * E true x ≤ E false x := fun n x ↦ by
    rw [bayesBinaryRule_eq_true_iff]
    have ht : ∀ θ, ENNReal.ofReal (lagrangianLoss π Θ₀ L (n : ℝ) θ true) =
        ENNReal.ofReal (c n) * ENNReal.ofReal (L θ true) := fun θ ↦ by
      by_cases hθ : θ ∈ Θ₀
      · rw [lagrangianLoss_of_mem hθ, ENNReal.ofReal_mul (hc_pos n).le]
      · rw [lagrangianLoss_of_not_mem hθ, hL_alt θ hθ, ENNReal.ofReal_zero, mul_zero]
    have hf : ∀ θ, ENNReal.ofReal (lagrangianLoss π Θ₀ L (n : ℝ) θ false) =
        ENNReal.ofReal (L θ false) := fun θ ↦ by
      by_cases hθ : θ ∈ Θ₀ <;> simp [hθ, hL_null]
    simp_rw [ht, hf, lintegral_const_mul' (ENNReal.ofReal (c n)) _ ENNReal.ofReal_ne_top]
    rfl
  let F : ℕ → 𝒳 → ℝ≥0∞ :=
    fun n x ↦ (if δn n x = true then E true x else 0) * marginalDensity π p x
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    (Measurable.ite ((measurableSet_singleton true).preimage (hδn_meas n))
      (hE_meas true) measurable_const).mul hmarg_meas
  have hE_int : ∀ a, ∫⁻ x, E a x * marginalDensity π p x ∂μ =
      bayesRiskENNReal π μ p L (fun _ ↦ a) := fun a ↦ by
    rw [bayesRiskENNReal_def]
    exact (lintegral_mul_density_eq_posterior π μ hp hmarg
      (f := fun θ _ ↦ ENNReal.ofReal (L θ a)) ((hL_meas a).ennreal_ofReal.comp measurable_fst)).symm
  have hae_E₀ : ∀ᵐ x ∂μ, E false x * marginalDensity π p x < ∞ :=
    ae_lt_top ((hE_meas false).mul hmarg_meas) (hE_int false ▸ (hfin false).ne)
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    filter_upwards [hae_E₀, hmarg] with x hxE₀ _
    by_cases hm0 : marginalDensity π p x = 0
    · simp [F, hm0]
    · by_cases hE₁0 : E true x = 0
      · simp [F, hE₁0]
      · have hE₀_ne : E false x ≠ ∞ := fun htop ↦
          (lt_irrefl ∞) (by rwa [htop, ENNReal.top_mul hm0] at hxE₀)
        have hev : ∀ᶠ n in atTop, F n x = 0 := by
          by_cases hE₁_top : E true x = ∞
          · refine Eventually.of_forall fun n ↦ ?_
            have hnot : ¬ (δn n x = true) := by
              rw [hδn_true, hE₁_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hc_pos n)).ne']
              exact not_le_of_gt hE₀_ne.lt_top
            simp [F, hnot]
          · have hE₁_pos : 0 < (E true x).toReal := ENNReal.toReal_pos hE₁0 hE₁_top
            obtain ⟨N, hN⟩ := exists_nat_gt ((E false x).toReal / (E true x).toReal * π.real Θ₀)
            refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
            have hcn_gt : (E false x).toReal / (E true x).toReal < c n := by
              have hn' : (E false x).toReal / (E true x).toReal * π.real Θ₀ < (n : ℝ) :=
                lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
              dsimp only [c]; rw [lt_div_iff₀ hπ₀_pos]; linarith
            have hlt_enn : E false x < ENNReal.ofReal (c n) * E true x := by
              rw [← ENNReal.ofReal_toReal hE₀_ne, ← ENNReal.ofReal_toReal hE₁_top,
                ← ENNReal.ofReal_mul (hc_pos n).le]
              exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hc_pos n) hE₁_pos)).mpr
                ((div_lt_iff₀ hE₁_pos).mp hcn_gt)
            have hnot : ¬ (δn n x = true) := by rw [hδn_true]; exact not_le_of_gt hlt_enn
            simp [F, hnot]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hF_tendsto : Tendsto (fun n ↦ ∫⁻ x, F n x ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
      (bound := fun x ↦ E true x * marginalDensity π p x) hF_meas
      (fun n ↦ Eventually.of_forall fun x ↦ by simp only [F]; split_ifs <;> simp)
      (hE_int true ▸ (hfin true).ne) hF_lim
  have hS_eq : ∀ n, bayesianTypeIRisk π Θ₀ μ p L (δn n) =
      ((π Θ₀)⁻¹ * ∫⁻ x, F n x ∂μ).toReal := fun n ↦ by
    rw [bayesianTypeIRisk_def, bayesRiskENNReal_def, ProbabilityTheory.cond,
      lintegral_smul_measure, smul_eq_mul]
    congr 2
    have hrestrict :
        ∫⁻ θ in Θ₀, ∫⁻ x, ENNReal.ofReal (L θ (δn n x)) * p θ x ∂μ ∂π =
          ∫⁻ θ, ∫⁻ x, (if δn n x = true then ENNReal.ofReal (L θ true) else 0) * p θ x ∂μ ∂π := by
      rw [← lintegral_add_compl
        (fun θ ↦ ∫⁻ x, (if δn n x = true then ENNReal.ofReal (L θ true) else 0) * p θ x ∂μ) hΘ₀]
      have hcompl : ∫⁻ θ in Θ₀ᶜ, ∫⁻ x,
          (if δn n x = true then ENNReal.ofReal (L θ true) else 0) * p θ x ∂μ ∂π = 0 :=
        setLIntegral_eq_zero hΘ₀.compl fun θ hθ ↦ by
          simpa using lintegral_congr fun x ↦ show
            (if δn n x = true then ENNReal.ofReal (L θ true) else 0) * p θ x = 0 by
            split_ifs <;> simp [hL_alt θ hθ]
      rw [hcompl, add_zero]
      exact setLIntegral_congr_fun hΘ₀ fun θ hθ ↦ lintegral_congr fun x ↦ by
        cases δn n x <;> simp [hL_null θ hθ]
    have hf_meas : Measurable (Function.uncurry fun θ x ↦
        if δn n x = true then ENNReal.ofReal (L θ true) else 0) :=
      Measurable.ite ((measurableSet_singleton true).preimage ((hδn_meas n).comp measurable_snd))
        ((hL_meas true).ennreal_ofReal.comp measurable_fst) measurable_const
    rw [hrestrict, lintegral_mul_density_eq_posterior π μ hp hmarg hf_meas]
    exact lintegral_congr fun x ↦ by simp only [F]; split_ifs <;> simp [E]
  have hS_tendsto : Tendsto (fun n ↦ (π Θ₀)⁻¹ * ∫⁻ x, F n x ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hF_tendsto (Or.inr (ENNReal.inv_ne_top.mpr hπ₀.ne'))
  obtain ⟨n, hn⟩ := (hS_tendsto.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
  refine ⟨(n : ℝ), Nat.cast_nonneg n, hδn_meas n, fun δ hδ ↦ ?_, ?_⟩
  · have hfin_hat :
        ∀ a, bayesRiskENNReal π μ p (lagrangianLoss π Θ₀ L (n : ℝ)) (fun _ ↦ a) < ∞ := by
      intro a
      have hc1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (c n) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hπ₀_pos).mpr
          (by rw [one_mul]; exact le_add_of_nonneg_right (Nat.cast_nonneg n)))
      calc bayesRiskENNReal π μ p (lagrangianLoss π Θ₀ L (n : ℝ)) (fun _ ↦ a)
          ≤ ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (c n) * (ENNReal.ofReal (L θ a) * p θ x) ∂μ ∂π :=
            lintegral_mono fun θ ↦ lintegral_mono fun x ↦ by
              by_cases hθ : θ ∈ Θ₀
              · rw [lagrangianLoss_of_mem hθ, ENNReal.ofReal_mul (hc_pos n).le, mul_assoc]
              · rw [lagrangianLoss_of_not_mem hθ]
                simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 zero_le
        _ = ENNReal.ofReal (c n) * bayesRiskENNReal π μ p L (fun _ ↦ a) := by
            simp_rw [lintegral_const_mul' (ENNReal.ofReal (c n)) _ ENNReal.ofReal_ne_top]
            rw [bayesRiskENNReal_def]
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin a)
    exact bayesBinaryRule_minimizes_bayesRiskReal π μ hp hmarg (hLhat_meas n) hfin_hat hδ
  · rw [hS_eq n]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hn.le)

end BayesianDecision

end Papers.arxiv_2508_00770

end
