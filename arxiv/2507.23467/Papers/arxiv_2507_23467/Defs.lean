module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Erraoui and José Luís da Silva,
"Identification of the residual term in multiplicative self-decomposition using Fox H-functions",
arXiv:2507.23467 (v2), https://arxiv.org/abs/2507.23467. Original paper copyright (c) 2025-2026
Mohamed Erraoui and José Luís da Silva, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.MellinTransform.Strip
public import PaperLib.Probability.LevyProcess.SelfDecomposable
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Self-Decomposability, Real Mellin Convolution, and Strip Uniqueness Foundations

Probabilistic and Mellin-transform foundations for Erraoui and da Silva (`arXiv:2507.23467v2`) in
standard Lean axioms: additive and multiplicative self-decomposability (`∗`, `∗ₘ`, `charFun`,
canonical `ProbabilityTheory.IsSelfDecomposable`, logarithmic bridge at law and random-variable
levels), real Mellin convolution (`realMellinConv`) and positive-power pushforward densities
(`rpowPDFReal`), strip Mellin integrability (`IsMellinStripIntegrable`), the Glaeske
strip-of-analyticity criterion, the general Mellin-factorization equivalence for multiplicative
self-decomposability, and the functional-equation uniqueness engine.

## Main declarations

* `Papers.«arxiv-2507.23467».IsMulSelfDecomposableLaw`,
  `Papers.«arxiv-2507.23467».IsSelfDecomposable`,
  `Papers.«arxiv-2507.23467».IsMulSelfDecomposable`,
  `Papers.«arxiv-2507.23467».identDistrib_rpow_mul_iff_map_eq_mconv`,
  `Papers.«arxiv-2507.23467».identDistrib_fst_rpow_mul_snd_iff`,
  `Papers.«arxiv-2507.23467».isMulSelfDecomposableLaw_iff_isSelfDecomposable_map_log`,
  `Papers.«arxiv-2507.23467».isMulSelfDecomposable_iff_isSelfDecomposable_log`
* `Papers.«arxiv-2507.23467».realMellinConv`, `Papers.«arxiv-2507.23467».realMellinConv_comm`,
  `Papers.«arxiv-2507.23467».ofReal_realMellinConv`,
  `Papers.«arxiv-2507.23467».mellin_ofReal_realMellinConv`,
  `Papers.«arxiv-2507.23467».mconv_withDensity_eq_withDensity_realMellinConv`,
  `Papers.«arxiv-2507.23467».IndepFun.hasLaw_mul_withDensity_realMellinConv`,
  `Papers.«arxiv-2507.23467».rpowPDFReal`,
  `Papers.«arxiv-2507.23467».map_rpow_withDensity_eq_withDensity_rpowPDFReal`,
  `Papers.«arxiv-2507.23467».mellinConvergent_ofReal_rpowPDFReal_iff`,
  `Papers.«arxiv-2507.23467».mellin_ofReal_rpowPDFReal`
* `Papers.«arxiv-2507.23467».IsMellinStripIntegrable`,
  `Papers.«arxiv-2507.23467».IsMellinStripIntegrable.continuousOn_mellin`,
  `Papers.«arxiv-2507.23467».isMellinStripIntegrable_and_analyticOnNhd_of_isBigO`,
  `Papers.«arxiv-2507.23467».integral_cpow_withDensity_eq_mellin`,
  `Papers.«arxiv-2507.23467».withDensity_eq_map_rpow_mconv_iff_mellin_eq_div`,
  `Papers.«arxiv-2507.23467».isMulSelfDecomposableLaw_iff_forall_exists_mellin_eq_mul`,
  `Papers.«arxiv-2507.23467».isMulSelfDecomposableLaw_iff_forall_exists_mellin_eq_div`,
  `Papers.«arxiv-2507.23467».isMulSelfDecomposableLaw_of_forall_exists_mellin_eq_div`,
  `Papers.«arxiv-2507.23467».mellin_eq_of_selfDecomp_strip`,
  `Papers.«arxiv-2507.23467».ae_eq_of_mellin_selfDecomp_strip`,
  `Papers.«arxiv-2507.23467».withDensity_eq_of_selfDecomp_strip`,
  `Papers.«arxiv-2507.23467».isMellinStripIntegrable_half_two_exp_neg`,
  `Papers.«arxiv-2507.23467».isSelfDecomposable_dirac_zero_and_not_mul`

## Source correspondence

* Section 1 (`\eqref{add-decomp}`, `\eqref{mult-decomp-Z}`, `\eqref{mult-decomp-U}`):
  `ProbabilityTheory.IsSelfDecomposable`, `ProbabilityTheory.IsARemainder`,
  `ProbabilityTheory.IsARemainder.charFun_eq`, `ProbabilityTheory.isARemainder_iff_charFun`,
  `IsSelfDecomposable`, `IsMulSelfDecomposableLaw`, `IsMulSelfDecomposable`,
  `identDistrib_rpow_mul_iff_map_eq_mconv`, `identDistrib_fst_rpow_mul_snd_iff`,
  `isMulSelfDecomposableLaw_iff_isSelfDecomposable_map_log`,
  `isMulSelfDecomposable_iff_isSelfDecomposable_log`.
* Section 2 (`\eqref{eq:Mellin-transform}`, strip of analyticity, `\eqref{eq:Mellin-convolution}`,
  general Mellin-factorization criterion):
  `isMellinStripIntegrable_and_analyticOnNhd_of_isBigO`, `realMellinConv`,
  `realMellinConv_comm`, `realMellinConv_eq_swap`, `mellin_ofReal_realMellinConv`,
  `mconv_withDensity_eq_withDensity_realMellinConv`, `rpowPDFReal`,
  `map_rpow_withDensity_eq_withDensity_rpowPDFReal`, `mellin_ofReal_rpowPDFReal`,
  `isMulSelfDecomposableLaw_iff_forall_exists_mellin_eq_mul`,
  `isMulSelfDecomposableLaw_iff_forall_exists_mellin_eq_div`.
* Sections 2, 3, and 6 (`\label{assumptionH}`, `\eqref{funct-eq}`, Assumption `(H')`):
  `IsMellinStripIntegrable`, `IsMellinStripIntegrable.continuousOn_mellin`,
  `integral_cpow_withDensity_eq_mellin`, `withDensity_eq_map_rpow_mconv_iff_mellin_eq_div`,
  `isMulSelfDecomposableLaw_of_forall_exists_mellin_eq_div`, `mellin_eq_of_selfDecomp_strip`,
  `ae_eq_of_mellin_selfDecomp_strip`, `withDensity_eq_of_selfDecomp_strip`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2507_23467

/-! ### 1. Additive and multiplicative self-decomposability -/

/-- A probability measure `μ` on `ℝ` concentrated on `(0, ∞)` (`μ (Iic 0) = 0`) is multiplicatively
self-decomposable if for every `α ∈ (0, 1)` there exists a probability measure `να` with
`να (Iic 0) = 0` and `μ = (μ.map (fun x : ℝ ↦ x ^ α)) ∗ₘ να`. -/
def IsMulSelfDecomposableLaw (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧ ∀ α ∈ Ioo (0 : ℝ) 1, ∃ να : Measure ℝ,
    IsProbabilityMeasure να ∧ να (Iic 0) = 0 ∧ μ = (μ.map (fun x : ℝ ↦ x ^ α)) ∗ₘ να
theorem isMulSelfDecomposableLaw_def (μ : Measure ℝ) :
    IsMulSelfDecomposableLaw μ = (IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, ∃ να : Measure ℝ,
        IsProbabilityMeasure να ∧ να (Iic 0) = 0 ∧ μ = (μ.map (fun x : ℝ ↦ x ^ α)) ∗ₘ να) := rfl
@[simp, grind =] theorem isMulSelfDecomposableLaw_iff {μ : Measure ℝ} :
    IsMulSelfDecomposableLaw μ ↔ IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, ∃ να : Measure ℝ,
        IsProbabilityMeasure να ∧ να (Iic 0) = 0 ∧ μ = (μ.map (fun x : ℝ ↦ x ^ α)) ∗ₘ να := Iff.rfl

/-- A multiplicatively self-decomposable law assigns zero mass to `(-∞, 0]`. -/
theorem IsMulSelfDecomposableLaw.measure_Iic_zero {μ : Measure ℝ}
    (hμ : IsMulSelfDecomposableLaw μ) : μ (Iic 0) = 0 := hμ.2.1
private lemma ae_pos_iff_measure_Iic_zero {μ : Measure ℝ} :
    (∀ᵐ x ∂μ, 0 < x) ↔ μ (Iic 0) = 0 := by rw [ae_iff]; simp only [not_lt, ← Iic_def]
/-- Almost-everywhere strict positivity under a multiplicatively self-decomposable law. -/
theorem IsMulSelfDecomposableLaw.ae_pos {μ : Measure ℝ}
    (hμ : IsMulSelfDecomposableLaw μ) : ∀ᵐ x ∂μ, 0 < x :=
  ae_pos_iff_measure_Iic_zero.mpr hμ.measure_Iic_zero

section RandomVariables
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A real random variable `X : Ω → ℝ` under `P : Measure Ω` is additively self-decomposable if `X`
is `P`-almost-everywhere measurable and `P.map X` satisfies `ProbabilityTheory.IsSelfDecomposable`.
-/
def IsSelfDecomposable (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  AEMeasurable X P ∧ ProbabilityTheory.IsSelfDecomposable (P.map X)
theorem isSelfDecomposable_def (X : Ω → ℝ) (P : Measure Ω) :
    IsSelfDecomposable X P =
      (AEMeasurable X P ∧ ProbabilityTheory.IsSelfDecomposable (P.map X)) := rfl
@[simp, grind =] theorem isSelfDecomposable_iff {X : Ω → ℝ} {P : Measure Ω} :
    IsSelfDecomposable X P ↔
      AEMeasurable X P ∧ ProbabilityTheory.IsSelfDecomposable (P.map X) := Iff.rfl

/-- A real random variable `Z : Ω → ℝ` under `P : Measure Ω` is multiplicatively self-decomposable
if `Z` is `P`-almost-everywhere measurable and `P.map Z` satisfies `IsMulSelfDecomposableLaw`. -/
def IsMulSelfDecomposable (Z : Ω → ℝ) (P : Measure Ω) : Prop :=
  AEMeasurable Z P ∧ IsMulSelfDecomposableLaw (P.map Z)
theorem isMulSelfDecomposable_def (Z : Ω → ℝ) (P : Measure Ω) :
    IsMulSelfDecomposable Z P = (AEMeasurable Z P ∧ IsMulSelfDecomposableLaw (P.map Z)) := rfl
@[simp, grind =] theorem isMulSelfDecomposable_iff {Z : Ω → ℝ} {P : Measure Ω} :
    IsMulSelfDecomposable Z P ↔ AEMeasurable Z P ∧ IsMulSelfDecomposableLaw (P.map Z) := Iff.rfl
theorem IdentDistrib.isSelfDecomposable_iff {X : Ω → ℝ} {Y : Ω' → ℝ}
    {P : Measure Ω} {Q : Measure Ω'} (hXY : IdentDistrib X Y P Q) :
    IsSelfDecomposable X P ↔ IsSelfDecomposable Y Q := by
  rw [Papers.arxiv_2507_23467.isSelfDecomposable_iff,
    Papers.arxiv_2507_23467.isSelfDecomposable_iff, hXY.map_eq]
  exact and_congr_left' ⟨fun _ ↦ hXY.aemeasurable_snd, fun _ ↦ hXY.aemeasurable_fst⟩
theorem IdentDistrib.isMulSelfDecomposable_iff {Z : Ω → ℝ} {W : Ω' → ℝ}
    {P : Measure Ω} {Q : Measure Ω'} (hZW : IdentDistrib Z W P Q) :
    IsMulSelfDecomposable Z P ↔ IsMulSelfDecomposable W Q := by
  rw [Papers.arxiv_2507_23467.isMulSelfDecomposable_iff,
    Papers.arxiv_2507_23467.isMulSelfDecomposable_iff, hZW.map_eq]
  exact and_congr_left' ⟨fun _ ↦ hZW.aemeasurable_snd, fun _ ↦ hZW.aemeasurable_fst⟩
theorem HasLaw.isSelfDecomposable_iff {X : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hX : HasLaw X μ P) : IsSelfDecomposable X P ↔ ProbabilityTheory.IsSelfDecomposable μ := by
  rw [Papers.arxiv_2507_23467.isSelfDecomposable_iff, hX.map_eq]
  exact and_iff_right hX.aemeasurable
theorem HasLaw.isMulSelfDecomposable_iff {Z : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hZ : HasLaw Z μ P) : IsMulSelfDecomposable Z P ↔ IsMulSelfDecomposableLaw μ := by
  rw [Papers.arxiv_2507_23467.isMulSelfDecomposable_iff, hZ.map_eq]
  exact and_iff_right hZ.aemeasurable

/-- For independent real random variables `Z` and `Zα` on a finite measure space `(Ω, P)`,
`IdentDistrib Z (fun ω ↦ Z ω ^ α * Zα ω) P P` is equivalent to
`P.map Z = ((P.map Z).map (fun x : ℝ ↦ x ^ α)) ∗ₘ (P.map Zα)`. -/
theorem identDistrib_rpow_mul_iff_map_eq_mconv {P : Measure Ω} [IsFiniteMeasure P]
    {Z Zα : Ω → ℝ} (hZ : AEMeasurable Z P) (hZα : AEMeasurable Zα P) (hind : Z ⟂ᵢ[P] Zα)
    (α : ℝ) : IdentDistrib Z (fun ω ↦ Z ω ^ α * Zα ω) P P ↔
      P.map Z = ((P.map Z).map (fun x : ℝ ↦ x ^ α)) ∗ₘ (P.map Zα) := by
  have hrpow_meas : Measurable (fun x : ℝ ↦ x ^ α) := by fun_prop
  have hZrpow_law := (hasLaw_map hrpow_meas.aemeasurable).fun_comp (hasLaw_map hZ)
  have hind_rpow : (fun ω ↦ Z ω ^ α) ⟂ᵢ[P] Zα := hind.comp hrpow_meas measurable_id
  have hfin₁ : IsFiniteMeasure ((P.map Z).map (fun x : ℝ ↦ x ^ α)) :=
    Measure.isFiniteMeasure_map _ _
  have hfin₂ : IsFiniteMeasure (P.map Zα) := Measure.isFiniteMeasure_map _ _
  have hprod_law := hind_rpow.hasLaw_fun_mul hZrpow_law (hasLaw_map hZα)
  exact ⟨fun h ↦ h.map_eq.trans hprod_law.map_eq,
    fun h ↦ ⟨hZ, hprod_law.aemeasurable, h.trans hprod_law.map_eq.symm⟩⟩

/-- Random-variable criterion for `IsMulSelfDecomposable` from independent positive residuals. -/
theorem isMulSelfDecomposable_of_forall_identDistrib {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω)
    (hdecomp : ∀ α ∈ Ioo (0 : ℝ) 1, ∃ Zα : Ω → ℝ, AEMeasurable Zα P ∧ Z ⟂ᵢ[P] Zα ∧
      (∀ᵐ ω ∂P, 0 < Zα ω) ∧ IdentDistrib Z (fun ω ↦ Z ω ^ α * Zα ω) P P) :
    IsMulSelfDecomposable Z P := by
  refine ⟨hZ, (isProbabilityMeasure_map_iff hZ).mpr ‹_›, ?_, fun α hα ↦ ?_⟩
  · exact ae_pos_iff_measure_Iic_zero.mp
      ((ae_map_iff hZ (measurableSet_lt measurable_const measurable_id)).mpr hZ_pos)
  · obtain ⟨Zα, hZα, hind, hZα_pos, hident⟩ := hdecomp α hα
    refine ⟨P.map Zα, (isProbabilityMeasure_map_iff hZα).mpr ‹_›, ?_,
      (identDistrib_rpow_mul_iff_map_eq_mconv hZ hZα hind α).mp hident⟩
    exact ae_pos_iff_measure_Iic_zero.mp
      ((ae_map_iff hZα (measurableSet_lt measurable_const measurable_id)).mpr hZα_pos)
end RandomVariables

private lemma indepFun_fst_snd_prod (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[μ.prod ν] (Prod.snd : ℝ × ℝ → ℝ) := by
  have hfst : (μ.prod ν).map Prod.fst = μ := by simp [Measure.map_fst_prod]
  have hsnd : (μ.prod ν).map Prod.snd = ν := by simp [Measure.map_snd_prod]
  have hσ₁ : SigmaFinite ((μ.prod ν).map Prod.fst) := hfst ▸ inferInstance
  have hσ₂ : SigmaFinite ((μ.prod ν).map Prod.snd) := hsnd ▸ inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map' measurable_fst.aemeasurable
    measurable_snd.aemeasurable hσ₁ hσ₂, hfst, hsnd]; exact Measure.map_id

/-- Canonical product-space realization of multiplicative self-decomposition on
`(ℝ × ℝ, μ.prod να)`. -/
theorem identDistrib_fst_rpow_mul_snd_iff {μ να : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure να] (α : ℝ) :
    IdentDistrib Prod.fst (fun p : ℝ × ℝ ↦ p.1 ^ α * p.2) (μ.prod να) (μ.prod να) ↔
      μ = (μ.map (fun x : ℝ ↦ x ^ α)) ∗ₘ να := by
  have hfst : (μ.prod να).map Prod.fst = μ := by simp [Measure.map_fst_prod]
  have hsnd : (μ.prod να).map Prod.snd = να := by simp [Measure.map_snd_prod]
  rw [identDistrib_rpow_mul_iff_map_eq_mconv measurable_fst.aemeasurable
    measurable_snd.aemeasurable (indepFun_fst_snd_prod μ να) α, hfst, hsnd]

private lemma map_exp_Iic_zero (ν : Measure ℝ) : (ν.map Real.exp) (Iic 0) = 0 := by
  have hpre : Real.exp ⁻¹' Iic (0 : ℝ) = ∅ := by ext y; simp [(Real.exp_pos y).not_ge]
  rw [Measure.map_apply Real.measurable_exp measurableSet_Iic, hpre, measure_empty]
private lemma map_log_map_exp (ν : Measure ℝ) : (ν.map Real.exp).map Real.log = ν := by
  rw [Measure.map_map Real.measurable_log Real.measurable_exp,
    show Real.log ∘ Real.exp = id from funext Real.log_exp, Measure.map_id]
private lemma map_exp_map_log_of_Iic_zero {ν : Measure ℝ} (hν : ν (Iic 0) = 0) :
    (ν.map Real.log).map Real.exp = ν := by
  rw [Measure.map_map Real.measurable_exp Real.measurable_log]
  have hae : (Real.exp ∘ Real.log) =ᵐ[ν] id :=
    (ae_pos_iff_measure_Iic_zero.mpr hν).mono fun _ hx ↦ Real.exp_log hx
  rw [Measure.map_congr hae, Measure.map_id]
private lemma map_rpow_Iic_zero {ν : Measure ℝ} (hν : ν (Iic 0) = 0) (α : ℝ) :
    (ν.map (fun x : ℝ ↦ x ^ α)) (Iic 0) = 0 := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  refine measure_mono_null (fun x hx ↦ ?_) hν
  by_contra hpos; exact not_lt_of_ge hx (Real.rpow_pos_of_pos (lt_of_not_ge hpos) α)
private lemma map_exp_conv (ξ₁ ξ₂ : Measure ℝ) [SFinite ξ₂] :
    (ξ₁ ∗ ξ₂).map Real.exp = (ξ₁.map Real.exp) ∗ₘ (ξ₂.map Real.exp) := by
  have hprod := Measure.map_prod_map ξ₁ ξ₂ Real.measurable_exp Real.measurable_exp
  rw [Measure.conv, Measure.mconv, hprod, Measure.map_map Real.measurable_exp measurable_add,
    Measure.map_map measurable_mul (Real.measurable_exp.prodMap Real.measurable_exp)]
  congr 1; ext ⟨u, v⟩; exact Real.exp_add u v
private lemma map_log_mconv {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Iic 0) = 0) (hν₂ : ν₂ (Iic 0) = 0) :
    (ν₁ ∗ₘ ν₂).map Real.log = (ν₁.map Real.log) ∗ (ν₂.map Real.log) := by
  have hfin₂ : IsFiniteMeasure (ν₂.map Real.log) := Measure.isFiniteMeasure_map _ _
  conv_lhs => rw [← map_exp_map_log_of_Iic_zero hν₁, ← map_exp_map_log_of_Iic_zero hν₂,
    ← map_exp_conv, map_log_map_exp]
private lemma map_exp_map_mul (ξ : Measure ℝ) (α : ℝ) :
    (ξ.map (fun u : ℝ ↦ α * u)).map Real.exp = (ξ.map Real.exp).map (fun x : ℝ ↦ x ^ α) := by
  rw [Measure.map_map Real.measurable_exp (measurable_const_mul α),
    Measure.map_map (by fun_prop) Real.measurable_exp]
  congr 1; ext u; dsimp only [Function.comp_def]
  rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]
private lemma map_log_map_rpow {ν : Measure ℝ} (hν : ν (Iic 0) = 0) (α : ℝ) :
    (ν.map (fun x : ℝ ↦ x ^ α)).map Real.log = (ν.map Real.log).map (fun u : ℝ ↦ α * u) := by
  conv_lhs => rw [← map_exp_map_log_of_Iic_zero hν, ← map_exp_map_mul, map_log_map_exp]

/-- **Logarithmic bridge between multiplicative and additive self-decomposability**: for any Borel
measure `μ` on `ℝ` with `μ (Iic 0) = 0`, `IsMulSelfDecomposableLaw μ` holds if and only if
`ProbabilityTheory.IsSelfDecomposable (μ.map Real.log)` holds. -/
theorem isMulSelfDecomposableLaw_iff_isSelfDecomposable_map_log {μ : Measure ℝ}
    (hμ0 : μ (Iic 0) = 0) :
    IsMulSelfDecomposableLaw μ ↔ ProbabilityTheory.IsSelfDecomposable (μ.map Real.log) := by
  constructor
  · rintro ⟨hprob, -, hres⟩
    have hprob_log : IsProbabilityMeasure (μ.map Real.log) :=
      (isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).mpr hprob
    refine ⟨hprob_log, fun α hα0 hα1 ↦ ?_⟩
    obtain ⟨να, hprob_ν, hν0, hdecomp⟩ := hres α ⟨hα0, hα1⟩
    refine ⟨να.map Real.log, hprob_log,
      (isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).mpr hprob_ν, ?_⟩
    calc
      μ.map Real.log = ((μ.map (fun x : ℝ ↦ x ^ α)) ∗ₘ να).map Real.log :=
        congrArg (·.map Real.log) hdecomp
      _ = ((μ.map Real.log).map (α * ·)) ∗ (να.map Real.log) := by
        rw [map_log_mconv (map_rpow_Iic_zero hμ0 α) hν0, map_log_map_rpow hμ0 α]
  · rintro ⟨hprob_log, hres⟩
    refine ⟨(isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).mp hprob_log, hμ0,
      fun α hα ↦ ?_⟩
    obtain ⟨μα, -, hprob_μα, hdecomp⟩ := hres α hα.1 hα.2
    refine ⟨μα.map Real.exp,
      (isProbabilityMeasure_map_iff Real.measurable_exp.aemeasurable).mpr hprob_μα,
      map_exp_Iic_zero μα, ?_⟩
    calc
      μ = (μ.map Real.log).map Real.exp := (map_exp_map_log_of_Iic_zero hμ0).symm
      _ = (μ.map (fun x : ℝ ↦ x ^ α)) ∗ₘ (μα.map Real.exp) := by
        rw [congrArg (·.map Real.exp) hdecomp, map_exp_conv, map_exp_map_mul,
          map_exp_map_log_of_Iic_zero hμ0]

/-- **Random-variable logarithmic equivalence**: for any almost-surely positive real random variable
`Z : Ω → ℝ` under `P : Measure Ω`, `Z` is multiplicatively self-decomposable if and only if
`fun ω ↦ Real.log (Z ω)` is additively self-decomposable. -/
theorem isMulSelfDecomposable_iff_isSelfDecomposable_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω) :
    IsMulSelfDecomposable Z P ↔ IsSelfDecomposable (fun ω ↦ Real.log (Z ω)) P := by
  have hae_meas : AEMeasurable Z P ↔ AEMeasurable (fun ω ↦ Real.log (Z ω)) P := by
    refine ⟨fun hZ ↦ Real.measurable_log.comp_aemeasurable hZ, fun hlog ↦ ?_⟩
    refine (Real.measurable_exp.comp_aemeasurable hlog).congr ?_
    exact hZ_pos.mono fun ω hω ↦ Real.exp_log hω
  have hmap_eq : ∀ hZ : AEMeasurable Z P,
      P.map (fun ω ↦ Real.log (Z ω)) = (P.map Z).map Real.log := fun hZ ↦ by
    rw [Measure.map_congr hZ.ae_eq_mk,
      Measure.map_congr (hZ.ae_eq_mk.mono fun ω hω ↦ congrArg Real.log hω),
      Measure.map_map Real.measurable_log hZ.measurable_mk]
    rfl
  constructor
  · rintro ⟨hZ, hlaw⟩
    refine ⟨hae_meas.mp hZ, ?_⟩
    rw [hmap_eq hZ]
    exact (isMulSelfDecomposableLaw_iff_isSelfDecomposable_map_log hlaw.measure_Iic_zero).mp hlaw
  · rintro ⟨hlog, hlaw_log⟩
    have hZ : AEMeasurable Z P := hae_meas.mpr hlog
    have hIic : (P.map Z) (Iic (0 : ℝ)) = 0 :=
      ae_pos_iff_measure_Iic_zero.mp
        ((ae_map_iff hZ (measurableSet_lt measurable_const measurable_id)).mpr hZ_pos)
    rw [hmap_eq hZ] at hlaw_log
    exact ⟨hZ,
      (isMulSelfDecomposableLaw_iff_isSelfDecomposable_map_log hIic).mpr hlaw_log⟩

/-! ### 2. Real Mellin convolution, product densities, and power pushforwards -/

/-- Real multiplicative Mellin convolution `(f ⋆ g)(x) = ∫ y in (0, ∞), f (x / y) * g y / y` of
two functions `f, g : ℝ → ℝ` (equal to `0` under Bochner totalization when non-integrable). -/
def realMellinConv (f g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), f (x / y) * g y / y
theorem realMellinConv_def (f g : ℝ → ℝ) (x : ℝ) :
    realMellinConv f g x = ∫ y in Ioi (0 : ℝ), f (x / y) * g y / y := rfl
@[simp, grind =] theorem realMellinConv_zero_left (g : ℝ → ℝ) (x : ℝ) :
    realMellinConv 0 g x = 0 := by simp [realMellinConv]
@[simp, grind =] theorem realMellinConv_zero_right (f : ℝ → ℝ) (x : ℝ) :
    realMellinConv f 0 x = 0 := by simp [realMellinConv]

/-- Coercion bridge identifying `(realMellinConv f g x : ℂ)` with `MeasureTheory.mellinMulConv`. -/
theorem ofReal_realMellinConv (f g : ℝ → ℝ) (x : ℝ) :
    (realMellinConv f g x : ℂ) =
      MeasureTheory.mellinMulConv (fun t ↦ (f t : ℂ)) (fun t ↦ (g t : ℂ)) x := by
  have hint : ((∫ y in Ioi (0 : ℝ), f (x / y) * g y / y : ℝ) : ℂ) =
      ∫ y in Ioi (0 : ℝ), ((f (x / y) * g y / y : ℝ) : ℂ) := integral_ofReal.symm
  rw [realMellinConv_def, hint, MeasureTheory.mellinMulConv_eq_integral]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [Complex.real_smul]; push_cast; ring

/-- Commutativity of `realMellinConv` at positive arguments `0 < x`. -/
theorem realMellinConv_comm (f g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    realMellinConv f g x = realMellinConv g f x := by
  apply Complex.ofReal_injective
  rw [ofReal_realMellinConv, ofReal_realMellinConv]; exact MeasureTheory.mellinMulConv_comm _ _ hx

/-- Symmetric integral formula `(f ⋆ g)(x) = ∫ y in (0, ∞), f y * g (x / y) / y` for `0 < x`. -/
theorem realMellinConv_eq_swap (f g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    realMellinConv f g x = ∫ y in Ioi (0 : ℝ), f y * g (x / y) / y := by
  rw [realMellinConv_comm f g hx]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Nonnegativity of `realMellinConv f g` when `f` and `g` are nonnegative. -/
theorem realMellinConv_nonneg {f g : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u) (hg : ∀ u, 0 ≤ g u) (x : ℝ) :
    0 ≤ realMellinConv f g x :=
  setIntegral_nonneg measurableSet_Ioi fun _ hy ↦
    div_nonneg (mul_nonneg (hf _) (hg _)) (le_of_lt hy)

/-- When `f` vanishes on `(-∞, 0]`, `realMellinConv f g x = 0` for all `x ≤ 0`. -/
theorem realMellinConv_of_nonpos {f : ℝ → ℝ} (hf : ∀ u ≤ 0, f u = 0) (g : ℝ → ℝ)
    {x : ℝ} (hx : x ≤ 0) : realMellinConv f g x = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  rw [hf (x / y) (div_nonpos_of_nonpos_of_nonneg hx (le_of_lt hy)), zero_mul, zero_div]

/-- Measurability of `realMellinConv f g` for Borel measurable `f, g : ℝ → ℝ`. -/
@[fun_prop]
theorem measurable_realMellinConv {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (realMellinConv f g) := by
  have hjoint : Measurable (fun p : ℝ × ℝ ↦ f (p.1 / p.2) * g p.2 / p.2) := by fun_prop
  exact hjoint.stronglyMeasurable.integral_prod_right'.measurable

/-- Mellin convergence of `(realMellinConv f g · : ℂ)` at `z` from Mellin convergence of `f` and
`g` at `z`. -/
theorem mellinConvergent_ofReal_realMellinConv {f g : ℝ → ℝ} {z : ℂ}
    (hf : MellinConvergent (fun x ↦ (f x : ℂ)) z) (hg : MellinConvergent (fun x ↦ (g x : ℂ)) z) :
    MellinConvergent (fun x ↦ (realMellinConv f g x : ℂ)) z := by
  rw [show (fun x ↦ (realMellinConv f g x : ℂ)) =
    MeasureTheory.mellinMulConv (fun t ↦ (f t : ℂ)) (fun t ↦ (g t : ℂ)) from
      funext (ofReal_realMellinConv f g)]
  exact hf.mellinMulConv hg

/-- **Mellin convolution multiplicativity** for real functions at `z : ℂ`. -/
theorem mellin_ofReal_realMellinConv {f g : ℝ → ℝ} {z : ℂ}
    (hf : MellinConvergent (fun x ↦ (f x : ℂ)) z) (hg : MellinConvergent (fun x ↦ (g x : ℂ)) z) :
    mellin (fun x ↦ (realMellinConv f g x : ℂ)) z =
      mellin (fun x ↦ (f x : ℂ)) z * mellin (fun x ↦ (g x : ℂ)) z := by
  rw [show (fun x ↦ (realMellinConv f g x : ℂ)) =
    MeasureTheory.mellinMulConv (fun t ↦ (f t : ℂ)) (fun t ↦ (g t : ℂ)) from
      funext (ofReal_realMellinConv f g)]
  exact MeasureTheory.mellin_mellinMulConv hf hg

private def ennrealMellinConv (f g : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f (x / y) * g y / y)
private lemma measurable_ennrealMellinConv {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (ennrealMellinConv f g) := by
  unfold ennrealMellinConv
  have hjoint : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f (p.1 / p.2) * g p.2 / p.2)) := by
    fun_prop
  exact hjoint.lintegral_prod_right'
private lemma lintegral_comp_mul_right_pos {y : ℝ} (hy : 0 < y) (H : ℝ → ℝ≥0∞) :
    (∫⁻ u : ℝ, H (u * y)) = ENNReal.ofReal y⁻¹ * ∫⁻ x : ℝ, H x := by
  have hmap : (∫⁻ x : ℝ, H x ∂volume.map (· * y)) = ∫⁻ u : ℝ, H (u * y) :=
    lintegral_map_equiv H (Homeomorph.mulRight₀ y hy.ne').toMeasurableEquiv
  rw [← hmap, Real.map_volume_mul_right hy.ne', abs_of_pos (inv_pos.mpr hy), lintegral_smul_measure,
    smul_eq_mul]
private lemma isFiniteMeasure_withDensity_of_integrable {h : ℝ → ℝ} (hh : Integrable h volume) :
    IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (h x))) := by
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm h) hh.2
private lemma mconv_withDensity_eq_withDensity_ennrealMellinConv
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_zero : ∀ x ≤ 0, g x = 0) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∗ₘ
      (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      volume.withDensity (ennrealMellinConv f g) := by
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hd_meas : Measurable (fun z : ℝ × ℝ ↦
      ENNReal.ofReal (f z.1) * ENNReal.ofReal (g z.2)) := by fun_prop
  have hφ_mul : Measurable (fun z : ℝ × ℝ ↦ φ (z.1 * z.2)) := hφ.comp measurable_mul
  rw [lintegral_mconv_eq_lintegral_prod hφ,
    prod_withDensity hf_meas.ennreal_ofReal hg_meas.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hd_meas hφ_mul,
    lintegral_prod_symm _ (hd_meas.mul hφ_mul).aemeasurable]; simp only [Pi.mul_apply]
  have hrestrict :
      (∫⁻ y : ℝ, ∫⁻ u : ℝ, (ENNReal.ofReal (f u) * ENNReal.ofReal (g y)) * φ (u * y)) =
        ∫⁻ y in Ioi (0 : ℝ), ∫⁻ u : ℝ,
          (ENNReal.ofReal (f u) * ENNReal.ofReal (g y)) * φ (u * y) := by
    rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]; simp [hg_zero y (le_of_not_gt hy)]
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      (∫⁻ u : ℝ, (ENNReal.ofReal (f u) * ENNReal.ofReal (g y)) * φ (u * y)) =
        ∫⁻ x : ℝ, ENNReal.ofReal (f (x / y) * g y / y) * φ x := fun y hy ↦ by
    have hy0 : 0 < y := hy
    let K : ℝ → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (f (x / y)) * ENNReal.ofReal (g y)) * φ x
    have hK_meas : Measurable K := by fun_prop
    have hK_comp : ∀ u : ℝ, K (u * y) =
        (ENNReal.ofReal (f u) * ENNReal.ofReal (g y)) * φ (u * y) := fun u ↦ by
      dsimp only [K]; rw [mul_div_cancel_right₀ u hy0.ne']
    rw [← lintegral_congr hK_comp, lintegral_comp_mul_right_pos hy0 K,
      ← lintegral_const_mul _ hK_meas]; refine lintegral_congr fun x ↦ ?_
    dsimp only [K]; rw [← mul_assoc]; congr 1
    rw [← ENNReal.ofReal_mul (hf_nn _), ← ENNReal.ofReal_mul (inv_nonneg.mpr hy0.le)]
    congr 1; rw [div_eq_mul_inv]; ring
  have hjoint_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (f (p.2 / p.1) * g p.1 / p.1) * φ p.2) := by fun_prop
  rw [hrestrict, setLIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ hinner y hy),
    lintegral_lintegral_swap hjoint_meas.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ennrealMellinConv hf_meas hg_meas) hφ]
  exact lintegral_congr fun x ↦ lintegral_mul_const _ (by fun_prop)

/-- **Product density theorem for multiplicative convolution**: if `f, g : ℝ → ℝ` are Borel
measurable, nonnegative, Lebesgue integrable on `ℝ`, and `g` vanishes on `(-∞, 0]`, then the
multiplicative convolution of their `withDensity` laws has Lebesgue density `realMellinConv f g`. -/
theorem mconv_withDensity_eq_withDensity_realMellinConv
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) (hg_zero : ∀ x ≤ 0, g x = 0) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∗ₘ
      (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (realMellinConv f g x)) := by
  have hfin_f := isFiniteMeasure_withDensity_of_integrable hf_int
  have hfin_g := isFiniteMeasure_withDensity_of_integrable hg_int
  have heq := mconv_withDensity_eq_withDensity_ennrealMellinConv hf_meas hg_meas hf_nn hg_zero
  have hfin_mconv : IsFiniteMeasure (volume.withDensity (ennrealMellinConv f g)) :=
    heq ▸ inferInstance
  have hlt_top : (∫⁻ x : ℝ, ennrealMellinConv f g x) < ⊤ := by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      (measure_lt_top (volume.withDensity (ennrealMellinConv f g)) univ)
  have hae_lt := ae_lt_top (measurable_ennrealMellinConv hf_meas hg_meas) hlt_top.ne
  rw [heq]; refine withDensity_congr_ae (hae_lt.mono fun x hx ↦ ?_)
  let k : ℝ → ℝ := fun y ↦ f (x / y) * g y / y
  have hk_meas : Measurable k := by fun_prop
  have hk_nn : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ k y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦
      div_nonneg (mul_nonneg (hf_nn _) (hg_nn _)) (le_of_lt hy)
  have hk_fin : HasFiniteIntegral k (volume.restrict (Ioi (0 : ℝ))) := by
    rw [HasFiniteIntegral]
    rwa [setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      Real.eNorm_eq_ofReal (div_nonneg (mul_nonneg (hf_nn _) (hg_nn _)) (le_of_lt hy))]
  exact (ofReal_integral_eq_lintegral_ofReal ⟨hk_meas.aestronglyMeasurable, hk_fin⟩ hk_nn).symm

/-- **Independent product law via real Mellin convolution**: if `X` and `Y` are independent real
random variables with nonnegative integrable Lebesgue densities `f` and `g` where `g` vanishes on
`(-∞, 0]`, then `X * Y` has Lebesgue density `realMellinConv f g`. -/
theorem IndepFun.hasLaw_mul_withDensity_realMellinConv
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {f g : ℝ → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P)
    (hY : HasLaw Y (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) P)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) (hg_zero : ∀ x ≤ 0, g x = 0) :
    HasLaw (fun ω ↦ X ω * Y ω)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (realMellinConv f g x))) P := by
  have hfin_f := isFiniteMeasure_withDensity_of_integrable hf_int
  have hfin_g := isFiniteMeasure_withDensity_of_integrable hg_int
  rw [← mconv_withDensity_eq_withDensity_realMellinConv hf_meas hg_meas hf_nn hg_nn hf_int hg_int
    hg_zero]
  exact hXY.hasLaw_fun_mul hX hY

/-- Real Lebesgue density of the positive power pushforward `X ^ α` (`0 < α`) of a positive random
variable `X` with density `ρ : ℝ → ℝ`, equal to `α⁻¹ * x ^ (α⁻¹ - 1) * ρ (x ^ α⁻¹)` when
`0 < α ∧ 0 < x` and `0` otherwise. -/
def rpowPDFReal (α : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < x then α⁻¹ * x ^ (α⁻¹ - 1) * ρ (x ^ α⁻¹) else 0
theorem rpowPDFReal_def (α : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    rpowPDFReal α ρ x = if 0 < α ∧ 0 < x then α⁻¹ * x ^ (α⁻¹ - 1) * ρ (x ^ α⁻¹) else 0 := rfl
@[simp, grind =] theorem rpowPDFReal_of_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (ρ : ℝ → ℝ) :
    rpowPDFReal α ρ x = α⁻¹ * x ^ (α⁻¹ - 1) * ρ (x ^ α⁻¹) := by simp [rpowPDFReal, hα, hx]
@[simp, grind =] theorem rpowPDFReal_of_nonpos_left {α : ℝ} (hα : α ≤ 0) (ρ : ℝ → ℝ) (x : ℝ) :
    rpowPDFReal α ρ x = 0 := by simp [rpowPDFReal, not_lt.mpr hα]
@[simp, grind =] theorem rpowPDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (α : ℝ) (ρ : ℝ → ℝ) :
    rpowPDFReal α ρ x = 0 := by simp [rpowPDFReal, not_lt.mpr hx]

/-- Nonnegativity of `rpowPDFReal α ρ` when `ρ` is nonnegative. -/
theorem rpowPDFReal_nonneg {ρ : ℝ → ℝ} (hρ : ∀ u, 0 ≤ ρ u) (α x : ℝ) : 0 ≤ rpowPDFReal α ρ x := by
  rw [rpowPDFReal_def]; split_ifs with h
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr h.1.le) (Real.rpow_nonneg h.2.le _)) (hρ _)
  · exact le_rfl

/-- Measurability of `rpowPDFReal α ρ` for Borel measurable `ρ : ℝ → ℝ`. -/
@[fun_prop] theorem measurable_rpowPDFReal {ρ : ℝ → ℝ} (hρ : Measurable ρ) (α : ℝ) :
    Measurable (rpowPDFReal α ρ) := by
  by_cases hα : 0 < α
  · rw [show rpowPDFReal α ρ = fun x ↦ if 0 < x then α⁻¹ * x ^ (α⁻¹ - 1) * ρ (x ^ α⁻¹) else 0 from
      funext fun x ↦ by simp [rpowPDFReal_def, hα]]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · rw [show rpowPDFReal α ρ = 0 from funext fun x ↦
      rpowPDFReal_of_nonpos_left (le_of_not_gt hα) ρ x]
    exact measurable_const

private lemma withDensity_restrict_Ioi_of_nonpos_zero {w : ℝ → ℝ} (hw : ∀ x ≤ 0, w x = 0) :
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (w x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
  rw [← withDensity_indicator measurableSet_Ioi]; congr 1; ext x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hw x (le_of_not_gt hx), ENNReal.ofReal_zero]

/-- **Positive-power pushforward density**: for `0 < α` and any `ρ : ℝ → ℝ` vanishing on `(-∞, 0]`,
pushing `volume.withDensity (ENNReal.ofReal ∘ ρ)` forward along `x ↦ x ^ α` produces
`volume.withDensity (ENNReal.ofReal ∘ rpowPDFReal α ρ)`. -/
theorem map_rpow_withDensity_eq_withDensity_rpowPDFReal
    {α : ℝ} (hα : 0 < α) {ρ : ℝ → ℝ} (hρ_zero : ∀ x ≤ 0, ρ x = 0) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).map (fun x : ℝ ↦ x ^ α) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (rpowPDFReal α ρ x)) := by
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (rpowPDFReal α ρ x)
  have himage : (fun t : ℝ ↦ t ^ α) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; refine ⟨fun ⟨t, ht, hty⟩ ↦ hty ▸ Real.rpow_pos_of_pos ht α, fun hy ↦
      ⟨y ^ α⁻¹, Real.rpow_pos_of_pos hy α⁻¹, Real.rpow_inv_rpow hy.le hα.ne'⟩⟩
  have hinj : InjOn (fun t : ℝ ↦ t ^ α) (Ioi (0 : ℝ)) := fun t₁ ht₁ t₂ ht₂ h ↦
    (Real.rpow_left_inj (le_of_lt ht₁) (le_of_lt ht₂) hα.ne').mp h
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := f) measurableSet_Ioi
    (fun t (ht : 0 < t) ↦ (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).hasDerivWithinAt) hinj
  have hjac : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal |α * t ^ (α - 1)| * f (t ^ α) = ENNReal.ofReal (ρ t) := fun t ht ↦ by
    have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
    have hderiv_pos : 0 < α * t ^ (α - 1) := mul_pos hα (Real.rpow_pos_of_pos ht _)
    dsimp only [f]
    rw [abs_of_pos hderiv_pos, rpowPDFReal_of_pos hα htα, ← ENNReal.ofReal_mul hderiv_pos.le,
      Real.rpow_rpow_inv ht.le hα.ne', ← Real.rpow_mul ht.le]; congr 1
    have hexp : α - 1 + α * (α⁻¹ - 1) = 0 := by field_simp [hα.ne']; ring
    calc
      (α * t ^ (α - 1)) * (α⁻¹ * t ^ (α * (α⁻¹ - 1)) * ρ t)
        = (α * α⁻¹) * (t ^ (α - 1) * t ^ (α * (α⁻¹ - 1))) * ρ t := by ring
      _ = ρ t := by rw [mul_inv_cancel₀ hα.ne', ← Real.rpow_add ht, hexp, Real.rpow_zero]; ring
  have hweight := withDensity_congr_ae (μ := volume.restrict (Ioi (0 : ℝ)))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hjac t ht)
  rw [hweight, himage, withDensity_restrict_Ioi_of_nonpos_zero hρ_zero,
    withDensity_restrict_Ioi_of_nonpos_zero (fun x hx ↦ rpowPDFReal_of_nonpos hx α ρ)] at hmap
  exact hmap

private lemma ofReal_rpowPDFReal_eq_of_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (ρ : ℝ → ℝ) :
    (rpowPDFReal α ρ x : ℂ) =
      (α⁻¹ : ℂ) • ((x : ℂ) ^ ((α⁻¹ - 1 : ℝ) : ℂ) • (ρ (x ^ α⁻¹) : ℂ)) := by
  rw [rpowPDFReal_of_pos hα hx, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_cpow hx.le]
  push_cast; ring
private lemma shift_arg_eq {α : ℝ} (hα : 0 < α) (z : ℂ) :
    (z + ((α⁻¹ - 1 : ℝ) : ℂ)) / ((α⁻¹ : ℝ) : ℂ) = (α : ℂ) * (z - 1) + 1 := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  push_cast; field_simp [hαc]; ring

/-- **Mellin convergence shift for `rpowPDFReal`**: for `0 < α`, `(rpowPDFReal α ρ · : ℂ)` is
Mellin convergent at `z` if and only if `(ρ · : ℂ)` is Mellin convergent at
`(α : ℂ) * (z - 1) + 1`. -/
theorem mellinConvergent_ofReal_rpowPDFReal_iff {α : ℝ} (hα : 0 < α) (ρ : ℝ → ℝ) (z : ℂ) :
    MellinConvergent (fun x ↦ (rpowPDFReal α ρ x : ℂ)) z ↔
      MellinConvergent (fun x ↦ (ρ x : ℂ)) ((α : ℂ) * (z - 1) + 1) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hcongr : MellinConvergent (fun x ↦ (rpowPDFReal α ρ x : ℂ)) z ↔
      MellinConvergent
        (fun x : ℝ ↦ (α⁻¹ : ℂ) • ((x : ℂ) ^ ((α⁻¹ - 1 : ℝ) : ℂ) • (ρ (x ^ α⁻¹) : ℂ))) z :=
    integrableOn_congr_fun (fun x hx ↦ by
      change (x : ℂ) ^ (z - 1) • (rpowPDFReal α ρ x : ℂ) = _
      rw [ofReal_rpowPDFReal_eq_of_pos hα hx ρ]) measurableSet_Ioi
  have hsmul :
      MellinConvergent
        (fun x : ℝ ↦ (α⁻¹ : ℂ) • ((x : ℂ) ^ ((α⁻¹ - 1 : ℝ) : ℂ) • (ρ (x ^ α⁻¹) : ℂ))) z ↔
      MellinConvergent (fun x : ℝ ↦ (x : ℂ) ^ ((α⁻¹ - 1 : ℝ) : ℂ) • (ρ (x ^ α⁻¹) : ℂ)) z :=
    ⟨fun h ↦ (h.const_smul (α : ℂ)).congr_fun
      (fun _ _ ↦ by simp only [smul_eq_mul]; field_simp [hαc]) measurableSet_Ioi,
     fun h ↦ h.const_smul (α⁻¹ : ℂ)⟩
  rw [hcongr, hsmul, MellinConvergent.cpow_smul,
    MellinConvergent.comp_rpow (f := fun x ↦ (ρ x : ℂ)) (inv_ne_zero hα.ne'), shift_arg_eq hα z]

/-- **Mellin transform of `rpowPDFReal`**: for `0 < α` and any `ρ : ℝ → ℝ` and `z : ℂ`,
`mellin (fun x ↦ (rpowPDFReal α ρ x : ℂ)) z =
  mellin (fun x ↦ (ρ x : ℂ)) ((α : ℂ) * (z - 1) + 1)`. -/
theorem mellin_ofReal_rpowPDFReal {α : ℝ} (hα : 0 < α) (ρ : ℝ → ℝ) (z : ℂ) :
    mellin (fun x ↦ (rpowPDFReal α ρ x : ℂ)) z =
      mellin (fun x ↦ (ρ x : ℂ)) ((α : ℂ) * (z - 1) + 1) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hcongr : mellin (fun x ↦ (rpowPDFReal α ρ x : ℂ)) z =
      mellin (fun x : ℝ ↦ (α⁻¹ : ℂ) • ((x : ℂ) ^ ((α⁻¹ - 1 : ℝ) : ℂ) • (ρ (x ^ α⁻¹) : ℂ))) z :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      change (x : ℂ) ^ (z - 1) • (rpowPDFReal α ρ x : ℂ) = _
      rw [ofReal_rpowPDFReal_eq_of_pos hα hx ρ]
  rw [hcongr, mellin_const_smul, mellin_cpow_smul,
    mellin_comp_rpow (fun x ↦ (ρ x : ℂ)) _ α⁻¹, shift_arg_eq hα z,
    abs_of_pos (inv_pos.mpr hα), inv_inv, Complex.real_smul, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hαc, one_mul]

/-! ### 3. Strip Mellin integrability and functional-equation uniqueness -/

/-- Strip Mellin integrability on `[0, ∞)` across `{z : ℂ | a < z.re ∧ z.re < b}`: for every
`z : ℂ` with `a < z.re` and `z.re < b`, `x ↦ (x : ℂ) ^ (z - 1) * (ρ x : ℂ)` is integrable on
`[0, ∞)`. -/
def IsMellinStripIntegrable (a b : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ z : ℂ, a < z.re → z.re < b →
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (ρ x : ℂ)) (Ici (0 : ℝ)) volume
theorem isMellinStripIntegrable_def (a b : ℝ) (ρ : ℝ → ℝ) :
    IsMellinStripIntegrable a b ρ = (∀ z : ℂ, a < z.re → z.re < b →
      IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (ρ x : ℂ)) (Ici (0 : ℝ)) volume) := rfl
@[simp, grind =] theorem isMellinStripIntegrable_iff {a b : ℝ} {ρ : ℝ → ℝ} :
    IsMellinStripIntegrable a b ρ ↔ ∀ z : ℂ, a < z.re → z.re < b →
      IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) * (ρ x : ℂ)) (Ici (0 : ℝ)) volume := Iff.rfl

/-- Equivalence between `IsMellinStripIntegrable a b ρ` and `MellinConvergent (fun x ↦ (ρ x : ℂ))`
throughout `{z : ℂ | a < z.re ∧ z.re < b}`. -/
theorem isMellinStripIntegrable_iff_mellinConvergent {a b : ℝ} {ρ : ℝ → ℝ} :
    IsMellinStripIntegrable a b ρ ↔
      ∀ z : ℂ, a < z.re → z.re < b → MellinConvergent (fun x ↦ (ρ x : ℂ)) z := by
  have hmeas_eq : volume.restrict (Ici (0 : ℝ)) = volume.restrict (Ioi (0 : ℝ)) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  simp only [isMellinStripIntegrable_iff, MellinConvergent, IntegrableOn, hmeas_eq, smul_eq_mul]
/-- Projection from `IsMellinStripIntegrable a b ρ` to `MellinConvergent` at `z` in the strip. -/
theorem IsMellinStripIntegrable.mellinConvergent {a b : ℝ} {ρ : ℝ → ℝ}
    (h : IsMellinStripIntegrable a b ρ) {z : ℂ} (haz : a < z.re) (hzb : z.re < b) :
    MellinConvergent (fun x ↦ (ρ x : ℂ)) z :=
  isMellinStripIntegrable_iff_mellinConvergent.mp h z haz hzb
/-- Monotonicity of `IsMellinStripIntegrable` under shrinking `[a', b'] ⊆ [a, b]`. -/
theorem IsMellinStripIntegrable.mono {a b a' b' : ℝ} {ρ : ℝ → ℝ}
    (h : IsMellinStripIntegrable a b ρ) (ha : a ≤ a') (hb : b' ≤ b) :
    IsMellinStripIntegrable a' b' ρ :=
  fun z haz hzb ↦ h z (ha.trans_lt haz) (hzb.trans_le hb)

/-- **Continuity of `mellin` on an open integrability strip**: if `IsMellinStripIntegrable a b ρ`
holds, then `mellin (fun x ↦ (ρ x : ℂ))` is continuous on `{z : ℂ | a < z.re ∧ z.re < b}`. -/
theorem IsMellinStripIntegrable.continuousOn_mellin {a b : ℝ} {ρ : ℝ → ℝ}
    (h : IsMellinStripIntegrable a b ρ) :
    ContinuousOn (mellin (fun x ↦ (ρ x : ℂ))) {z : ℂ | a < z.re ∧ z.re < b} := by
  refine continuousOn_of_forall_continuousAt fun z₀ hz₀ ↦ ?_
  obtain ⟨σ₁, haσ₁, hσ₁z⟩ := exists_between hz₀.1
  obtain ⟨σ₂, hzσ₂, hσ₂b⟩ := exists_between hz₀.2
  have h₁ := h.mellinConvergent (z := σ₁) (by simpa using haσ₁)
    (by simpa using hσ₁z.trans (hzσ₂.trans hσ₂b))
  have h₂ := h.mellinConvergent (z := σ₂) (by simpa using (haσ₁.trans hσ₁z).trans hzσ₂)
    (by simpa using hσ₂b)
  have hn₁ : IntegrableOn (fun t : ℝ ↦ t ^ (σ₁ - 1) * ‖(ρ t : ℂ)‖) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun h₁.norm (fun t ht ↦ by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.ofReal_re,
        Complex.one_re]) measurableSet_Ioi
  have hn₂ : IntegrableOn (fun t : ℝ ↦ t ^ (σ₂ - 1) * ‖(ρ t : ℂ)‖) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun h₂.norm (fun t ht ↦ by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.ofReal_re,
        Complex.one_re]) measurableSet_Ioi
  have hU_nhds : {z : ℂ | σ₁ < z.re ∧ z.re < σ₂} ∈ 𝓝 z₀ :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨hσ₁z, hzσ₂⟩
  refine continuousAt_of_dominated
    (bound := fun t : ℝ ↦ (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * ‖(ρ t : ℂ)‖) ?_ ?_ ?_ ?_
  · filter_upwards [hU_nhds] with z hz
    exact (h.mellinConvergent (haσ₁.trans hz.1) (hz.2.trans hσ₂b)).aestronglyMeasurable
  · filter_upwards [hU_nhds] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_or_gt 1 t with h1t | h1t
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht0.le _)
        (Real.rpow_le_rpow_of_exponent_le h1t (by linarith [hz.2]))
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_ge ht0 h1t.le (by linarith [hz.1]))
        (Real.rpow_nonneg ht0.le _)
  · exact IntegrableOn.congr_fun (hn₁.add hn₂)
      (fun _ _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (((differentiable_id.sub_const 1).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)))).continuous.continuousAt).smul
      continuousAt_const

/-- **Strip of analyticity of the Mellin transform** (Glaeske–Prudnikov–Skòrnik Theorem 1.5.18):
if `f : ℝ → ℝ` is locally integrable on `(0, ∞)` and satisfies `f(x) = O(x^(-a + ε))` as `x → 0⁺`
and `f(x) = O(x^(-b - ε))` as `x → +∞` for all small `ε > 0` with `a < b`, then
`IsMellinStripIntegrable a b f` holds and `mellin (fun x ↦ (f x : ℂ))` is complex-analytic on the
open vertical strip `{z : ℂ | a < z.re ∧ z.re < b}`. -/
theorem isMellinStripIntegrable_and_analyticOnNhd_of_isBigO {a b : ℝ} {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ioi (0 : ℝ)) volume)
    (hO : ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ,
      (f =O[𝓝[>] (0 : ℝ)] fun x : ℝ ↦ x ^ (-a + ε)) ∧
      (f =O[atTop] fun x : ℝ ↦ x ^ (-b - ε))) :
    IsMellinStripIntegrable a b f ∧
      AnalyticOnNhd ℂ (mellin (fun x ↦ (f x : ℂ))) {z : ℂ | a < z.re ∧ z.re < b} := by
  obtain ⟨δ, hδ, hOδ⟩ := hO
  have hfc : LocallyIntegrableOn (fun x : ℝ ↦ (f x : ℂ)) (Ioi (0 : ℝ)) volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp hf_loc
  have hε0 : 0 < δ / 2 := half_pos hδ
  have hε_mem : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨hε0, half_lt_self hδ⟩
  have hbot : (fun x : ℝ ↦ (f x : ℂ)) =O[𝓝[>] (0 : ℝ)] fun x : ℝ ↦ x ^ (-(a - δ / 2)) := by
    have h1 := (hOδ (δ / 2) hε_mem).1.norm_left
    refine Asymptotics.IsBigO.of_norm_left ?_
    simpa only [Complex.norm_real, sub_eq_add_neg, neg_add, neg_neg] using h1
  have htop : (fun x : ℝ ↦ (f x : ℂ)) =O[atTop] fun x : ℝ ↦ x ^ (-(b + δ / 2)) := by
    have h1 := (hOδ (δ / 2) hε_mem).2.norm_left
    refine Asymptotics.IsBigO.of_norm_left ?_
    simpa only [Complex.norm_real, neg_add, sub_eq_add_neg] using h1
  refine ⟨isMellinStripIntegrable_iff_mellinConvergent.mpr fun z haz hzb ↦ ?_, ?_⟩
  · exact mellinConvergent_of_isBigO_rpow hfc htop (by linarith) hbot (by linarith)
  · have hsub : {z : ℂ | a < z.re ∧ z.re < b} ⊆
        Complex.HadamardThreeLines.verticalStrip (a - δ / 2) (b + δ / 2) := fun z hz ↦
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact (MeasureTheory.analyticOnNhd_mellin_verticalStrip hfc htop hbot).mono hsub

/-- Expectation representation `∫ x, (x : ℂ) ^ (z - 1) ∂(volume.withDensity (ENNReal.ofReal ∘ ρ)) =
mellin (fun x ↦ (ρ x : ℂ)) z` for a measurable nonnegative density `ρ` vanishing on `(-∞, 0]`. -/
theorem integral_cpow_withDensity_eq_mellin {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0) (z : ℂ) :
    (∫ x : ℝ, (x : ℂ) ^ (z - 1) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) =
      mellin (fun x ↦ (ρ x : ℂ)) z := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable (ae_of_all _ hρ_nn),
    mellin, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, Complex.real_smul, smul_eq_mul, mul_comm]
  · rw [indicator_of_notMem hx, hρ_zero x (le_of_not_gt hx), zero_smul]

private lemma re_shift_mem_Ioo {a b α : ℝ} {z : ℂ} (ha : a < 1) (hb : 1 < b)
    (hα : α ∈ Ioo (0 : ℝ) 1) (haz : a < z.re) (hzb : z.re < b) :
    a < ((α : ℂ) * (z - 1) + 1).re ∧ ((α : ℂ) * (z - 1) + 1).re < b := by
  rw [show ((α : ℂ) * (z - 1) + 1).re = α * (z.re - 1) + 1 by simp]
  have hα0 : 0 < α := hα.1; have hα1 : 0 < 1 - α := sub_pos.mpr hα.2
  exact ⟨by nlinarith, by nlinarith⟩
private lemma integrable_of_mellinConvergent_one {ρ : ℝ → ℝ} (hρ_zero : ∀ x ≤ 0, ρ x = 0)
    (hconv : MellinConvergent (fun x ↦ (ρ x : ℂ)) 1) : Integrable ρ volume := by
  have hon_c : IntegrableOn (fun x : ℝ ↦ (ρ x : ℂ)) (Ioi (0 : ℝ)) volume :=
    hconv.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  have hon_r : IntegrableOn ρ (Ioi (0 : ℝ)) volume := by
    simpa [IntegrableOn] using (Complex.reCLM.integrable_comp hon_c)
  have hind_eq : (Ioi (0 : ℝ)).indicator ρ = ρ := by
    ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hρ_zero x (le_of_not_gt hx)]
  rwa [← hind_eq, integrable_indicator_iff measurableSet_Ioi]
private lemma mellin_one_eq_of_integral_Ioi {ρ : ℝ → ℝ} (h : ∫ x in Ioi (0 : ℝ), ρ x = 1) :
    mellin (fun x ↦ (ρ x : ℂ)) 1 = 1 := by
  have hcongr : mellin (fun x ↦ (ρ x : ℂ)) 1 = ∫ x in Ioi (0 : ℝ), (ρ x : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  have hint : (∫ x in Ioi (0 : ℝ), (ρ x : ℂ)) = ((∫ x in Ioi (0 : ℝ), ρ x : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcongr, hint, h, Complex.ofReal_one]
private lemma ae_eq_volume_of_mellin_vertical_one_eq {f g : ℝ → ℝ}
    (hf_zero : ∀ x ≤ 0, f x = 0) (hg_zero : ∀ x ≤ 0, g x = 0)
    (hf_conv : MellinConvergent (fun x ↦ (f x : ℂ)) (1 : ℝ))
    (hg_conv : MellinConvergent (fun x ↦ (g x : ℂ)) (1 : ℝ))
    (heq : ∀ y : ℝ, mellin (fun x ↦ (f x : ℂ)) ((1 : ℝ) + y * Complex.I) =
      mellin (fun x ↦ (g x : ℂ)) ((1 : ℝ) + y * Complex.I)) : f =ᵐ[volume] g := by
  have hae_Ioi := MeasureTheory.ae_eq_of_mellin_vertical_eq hf_conv hg_conv heq
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hae_Ioi
  filter_upwards [hae_Ioi] with x hx
  by_cases hpos : x ∈ Ioi (0 : ℝ)
  · exact Complex.ofReal_injective (hx hpos)
  · rw [hf_zero x (le_of_not_gt hpos), hg_zero x (le_of_not_gt hpos)]
private lemma mconv_rpow_withDensity_eq {a b α : ℝ} (ha : a < 1) (hb : 1 < b)
    (hα : α ∈ Ioo (0 : ℝ) 1) {ρ ρ_res : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0)
    (hρ_strip : IsMellinStripIntegrable a b ρ)
    (hres_meas : Measurable ρ_res) (hres_nn : ∀ x, 0 ≤ ρ_res x) (hres_zero : ∀ x ≤ 0, ρ_res x = 0)
    (hres_conv1 : MellinConvergent (fun x ↦ (ρ_res x : ℂ)) 1) :
    ((volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).map (fun x : ℝ ↦ x ^ α)) ∗ₘ
        volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_res x)) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (realMellinConv (rpowPDFReal α ρ) ρ_res x)) := by
  have hrpow_conv1 : MellinConvergent (fun x ↦ (rpowPDFReal α ρ x : ℂ)) 1 := by
    rw [mellinConvergent_ofReal_rpowPDFReal_iff hα.1]
    simpa using hρ_strip.mellinConvergent (by simpa using ha) (by simpa using hb)
  rw [map_rpow_withDensity_eq_withDensity_rpowPDFReal hα.1 hρ_zero,
    mconv_withDensity_eq_withDensity_realMellinConv (measurable_rpowPDFReal hρ_meas α) hres_meas
      (rpowPDFReal_nonneg hρ_nn α) hres_nn
      (integrable_of_mellinConvergent_one (fun x hx ↦ rpowPDFReal_of_nonpos hx α ρ) hrpow_conv1)
      (integrable_of_mellinConvergent_one hres_zero hres_conv1) hres_zero]
private lemma ae_eq_realMellinConv_of_withDensity_eq_mconv
    {a b α : ℝ} (ha : a < 1) (hb : 1 < b) (hα : α ∈ Ioo (0 : ℝ) 1) {ρ ρ_res : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0)
    (hρ_strip : IsMellinStripIntegrable a b ρ)
    (hres_meas : Measurable ρ_res) (hres_nn : ∀ x, 0 ≤ ρ_res x) (hres_zero : ∀ x ≤ 0, ρ_res x = 0)
    (hres_conv1 : MellinConvergent (fun x ↦ (ρ_res x : ℂ)) 1)
    (hdecomp : volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).map (fun x : ℝ ↦ x ^ α)) ∗ₘ
        volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_res x))) :
    ρ =ᵐ[volume] realMellinConv (rpowPDFReal α ρ) ρ_res := by
  rw [mconv_rpow_withDensity_eq ha hb hα hρ_meas hρ_nn hρ_zero hρ_strip hres_meas hres_nn
    hres_zero hres_conv1] at hdecomp
  have hae_enn := (withDensity_eq_iff_of_sigmaFinite hρ_meas.ennreal_ofReal.aemeasurable
    (measurable_realMellinConv (measurable_rpowPDFReal hρ_meas α)
      hres_meas).ennreal_ofReal.aemeasurable).mp hdecomp
  exact hae_enn.mono fun x hx ↦ (ENNReal.ofReal_eq_ofReal_iff (hρ_nn x)
    (realMellinConv_nonneg (rpowPDFReal_nonneg hρ_nn α) hres_nn x)).mp hx
private lemma isProbabilityMeasure_withDensity_of_integral_Ioi_eq_one
    {ρ : ℝ → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0)
    (hρ_int : Integrable ρ volume) (hρ_one : ∫ x in Ioi (0 : ℝ), ρ x = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn)]
  have hint_eq : (∫ x : ℝ, ρ x) = ∫ x in Ioi (0 : ℝ), ρ x := by
    rw [← integral_indicator measurableSet_Ioi]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hρ_zero x (le_of_not_gt hx)]
  rw [hint_eq, hρ_one, ENNReal.ofReal_one]
private lemma withDensity_Iic_zero_of_nonpos {w : ℝ → ℝ} (hw : ∀ x ≤ 0, w x = 0) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (w x))) (Iic (0 : ℝ)) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic]
  have h0 : EqOn (fun x : ℝ ↦ ENNReal.ofReal (w x)) 0 (Iic (0 : ℝ)) :=
    fun x (hx : x ≤ 0) ↦ by simp [hw x hx]
  rw [setLIntegral_congr_fun measurableSet_Iic h0]; simp

/-- **Mellin-ratio characterization of multiplicative self-decomposition**: for `a < 1 < b`,
`α ∈ (0, 1)`, and measurable nonnegative `ρ, ρ_res : ℝ → ℝ` vanishing on `(-∞, 0]` satisfying
`IsMellinStripIntegrable a b` with `mellin (Complex.ofReal ∘ ρ)` nonvanishing at shifted points,
`μ = (μ.map (· ^ α)) ∗ₘ ν` holds if and only if
`mellin (Complex.ofReal ∘ ρ_res) z =
  mellin (Complex.ofReal ∘ ρ) z / mellin (Complex.ofReal ∘ ρ) ((α : ℂ) * (z - 1) + 1)`
throughout `{z : ℂ | a < z.re ∧ z.re < b}`. -/
theorem withDensity_eq_map_rpow_mconv_iff_mellin_eq_div
    {a b α : ℝ} (ha : a < 1) (hb : 1 < b) (hα : α ∈ Ioo (0 : ℝ) 1) {ρ ρ_res : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0)
    (hρ_strip : IsMellinStripIntegrable a b ρ)
    (hρ_ne : ∀ z : ℂ, a < z.re → z.re < b →
      mellin (Complex.ofReal ∘ ρ) ((α : ℂ) * (z - 1) + 1) ≠ 0)
    (hres_meas : Measurable ρ_res) (hres_nn : ∀ x, 0 ≤ ρ_res x)
    (hres_zero : ∀ x ≤ 0, ρ_res x = 0) (hres_strip : IsMellinStripIntegrable a b ρ_res) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
        ((volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).map (fun x : ℝ ↦ x ^ α)) ∗ₘ
          volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_res x)) ↔
      ∀ z : ℂ, a < z.re → z.re < b → mellin (Complex.ofReal ∘ ρ_res) z =
        mellin (Complex.ofReal ∘ ρ) z / mellin (Complex.ofReal ∘ ρ) ((α : ℂ) * (z - 1) + 1) := by
  constructor
  · intro hdecomp z haz hzb
    have hae_real := ae_eq_realMellinConv_of_withDensity_eq_mconv ha hb hα hρ_meas hρ_nn hρ_zero
      hρ_strip hres_meas hres_nn hres_zero
      (hres_strip.mellinConvergent (by simpa using ha) (by simpa using hb)) hdecomp
    have hm_eq : mellin (fun x ↦ (ρ x : ℂ)) z =
        mellin (fun x ↦ (realMellinConv (rpowPDFReal α ρ) ρ_res x : ℂ)) z :=
      integral_congr_ae ((ae_restrict_of_ae hae_real).mono fun x hx ↦ by dsimp only; rw [hx])
    obtain ⟨hw_a, hw_b⟩ := re_shift_mem_Ioo ha hb hα haz hzb
    have hconv_rpow := (mellinConvergent_ofReal_rpowPDFReal_iff hα.1 ρ z).mpr
      (hρ_strip.mellinConvergent hw_a hw_b)
    rw [mellin_ofReal_realMellinConv hconv_rpow (hres_strip.mellinConvergent haz hzb),
      mellin_ofReal_rpowPDFReal hα.1] at hm_eq
    change mellin (fun x ↦ (ρ_res x : ℂ)) z =
      mellin (fun x ↦ (ρ x : ℂ)) z / mellin (fun x ↦ (ρ x : ℂ)) ((α : ℂ) * (z - 1) + 1)
    exact (eq_div_iff (hρ_ne z haz hzb)).mpr (by rw [mul_comm]; exact hm_eq.symm)
  · intro hratio
    have hres_conv1 := hres_strip.mellinConvergent (z := (1 : ℝ)) (by simpa using ha)
      (by simpa using hb)
    rw [mconv_rpow_withDensity_eq ha hb hα hρ_meas hρ_nn hρ_zero hρ_strip hres_meas hres_nn
      hres_zero (by simpa using hres_conv1)]
    have hprod_zero : ∀ x ≤ 0, realMellinConv (rpowPDFReal α ρ) ρ_res x = 0 :=
      fun x hx ↦ realMellinConv_of_nonpos (fun u hu ↦ rpowPDFReal_of_nonpos hu α ρ) ρ_res hx
    have hρ_conv1 := hρ_strip.mellinConvergent (z := (1 : ℝ)) (by simpa using ha)
      (by simpa using hb)
    have hrpow_conv1 : MellinConvergent (fun x ↦ (rpowPDFReal α ρ x : ℂ)) (1 : ℝ) := by
      rw [mellinConvergent_ofReal_rpowPDFReal_iff hα.1]; simpa using hρ_conv1
    have hprod_conv1 := mellinConvergent_ofReal_realMellinConv hrpow_conv1 hres_conv1
    have hvert : ∀ y : ℝ, mellin (fun x ↦ (ρ x : ℂ)) ((1 : ℝ) + y * Complex.I) =
        mellin (fun x ↦ (realMellinConv (rpowPDFReal α ρ) ρ_res x : ℂ))
          ((1 : ℝ) + y * Complex.I) := fun y ↦ by
      let z : ℂ := (1 : ℝ) + y * Complex.I
      have haz : a < z.re := by simp [z, ha]
      have hzb : z.re < b := by simp [z, hb]
      obtain ⟨hw_a, hw_b⟩ := re_shift_mem_Ioo ha hb hα haz hzb
      have hconv_rpow := (mellinConvergent_ofReal_rpowPDFReal_iff hα.1 ρ z).mpr
        (hρ_strip.mellinConvergent hw_a hw_b)
      have hr : mellin (fun x ↦ (ρ_res x : ℂ)) z = mellin (fun x ↦ (ρ x : ℂ)) z /
          mellin (fun x ↦ (ρ x : ℂ)) ((α : ℂ) * (z - 1) + 1) := hratio z haz hzb
      rw [mellin_ofReal_realMellinConv hconv_rpow (hres_strip.mellinConvergent haz hzb),
        mellin_ofReal_rpowPDFReal hα.1, hr]
      exact (mul_div_cancel₀ _ (hρ_ne z haz hzb)).symm
    have hae := ae_eq_volume_of_mellin_vertical_one_eq hρ_zero hprod_zero hρ_conv1 hprod_conv1 hvert
    exact withDensity_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma cpow_ofReal_pos_eq_exp_log {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ ((t : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * (Real.log x : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
  congr 1; ring

private lemma charFun_map_log_eq_integral_cpow {ν : Measure ℝ} (hν0 : ν (Iic (0 : ℝ)) = 0)
    (t : ℝ) :
    charFun (ν.map Real.log) t = ∫ x : ℝ, (x : ℂ) ^ (((1 : ℂ) + (t : ℂ) * Complex.I) - 1) ∂ν := by
  have hmeas_exp : AEStronglyMeasurable
      (fun u : ℝ ↦ Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I)) (ν.map Real.log) :=
    (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp ((t : ℂ) * (u : ℂ) * Complex.I)).aestronglyMeasurable
  rw [charFun_apply_real, integral_map Real.measurable_log.aemeasurable hmeas_exp]
  refine integral_congr_ae ((ae_pos_iff_measure_Iic_zero.mpr hν0).mono fun x hx ↦ ?_)
  dsimp only; rw [add_sub_cancel_left, cpow_ofReal_pos_eq_exp_log hx t]

private lemma integrable_cpow_withDensity_of_mellinConvergent {ρ : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0) {z : ℂ}
    (hconv : MellinConvergent (fun x ↦ (ρ x : ℂ)) z) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ (z - 1))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_meas.aemeasurable
    (ae_of_all _ hρ_nn)]
  have hind : (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ ρ x • (x : ℂ) ^ (z - 1)) =
      fun x : ℝ ↦ ρ x • (x : ℂ) ^ (z - 1) := by
    ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hρ_zero x (le_of_not_gt hx), zero_smul]
  rw [← hind, integrable_indicator_iff measurableSet_Ioi]
  exact hconv.congr_fun (fun x _ ↦ by
    change (x : ℂ) ^ (z - 1) • (ρ x : ℂ) = ρ x • (x : ℂ) ^ (z - 1)
    rw [smul_eq_mul, Complex.real_smul, mul_comm]) measurableSet_Ioi

private lemma cpow_rpow_of_pos {x α : ℝ} (hx : 0 < x) (z : ℂ) :
    ((x ^ α : ℝ) : ℂ) ^ (z - 1) = (x : ℂ) ^ ((α : ℂ) * (z - 1)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx α).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log (Real.rpow_pos_of_pos hx α).le, ← Complex.ofReal_log hx.le,
    Real.log_rpow hx]
  congr 1; push_cast; ring

private lemma lintegral_ofReal_rpow_withDensity_lt_top {ρ : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0) {σ : ℝ}
    (hconv : MellinConvergent (fun x ↦ (ρ x : ℂ)) (σ : ℂ)) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (σ - 1))
      ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) < ⊤ := by
  have hint := integrable_cpow_withDensity_of_mellinConvergent hρ_meas hρ_nn hρ_zero hconv
  have hfin : (∫⁻ x : ℝ, ENNReal.ofReal ‖(x : ℂ) ^ ((σ : ℂ) - 1)‖
      ∂volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) < ⊤ :=
    (hasFiniteIntegral_iff_norm _).mp hint.2
  have hae : (fun x : ℝ ↦ ENNReal.ofReal (x ^ (σ - 1))) =ᵐ[
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))]
      fun x : ℝ ↦ ENNReal.ofReal ‖(x : ℂ) ^ ((σ : ℂ) - 1)‖ := by
    refine (ae_pos_iff_measure_Iic_zero.mpr (withDensity_Iic_zero_of_nonpos hρ_zero)).mono
      fun x hx ↦ ?_
    dsimp only; rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re]
  rwa [lintegral_congr_ae hae]

private lemma lintegral_ofReal_rpow_ne_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Iic (0 : ℝ)) = 0) (r : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ r) ∂μ) ≠ 0 := by
  intro h0
  have hae : (fun x : ℝ ↦ ENNReal.ofReal (x ^ r)) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff' (by fun_prop)).mp h0
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [ae_pos_iff_measure_Iic_zero.mpr hμ0, hae] with x hx hfx
    have hpos : 0 < ENNReal.ofReal (x ^ r) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx r)
    exact hpos.ne' hfx
  have huniv : μ univ = 0 := by
    rw [← compl_empty]; exact measure_mono_null (fun _ _ ↦ id) (ae_iff.mp hfalse)
  exact one_ne_zero (measure_univ.symm.trans huniv)

/-- **General Mellin-factorization equivalence for multiplicative self-decomposability**
(Section 2): for an absolutely continuous probability law `μ = volume.withDensity (ofReal ∘ ρ)` on
`(0, ∞)` satisfying `IsMellinStripIntegrable a b ρ` with `a < 1 < b`, `μ` is multiplicatively
self-decomposable if and only if for every `α ∈ (0, 1)` there exists a probability measure `να` on
`(0, ∞)` whose complex Mellin moment `∫ y, (y : ℂ) ^ (z - 1) ∂να` exists on `{a < Re z < b}` and
satisfies `mellin (ofReal ∘ ρ) z = mellin (ofReal ∘ ρ) (α (z - 1) + 1) * ∫ y, y ^ (z - 1) ∂να`. -/
theorem isMulSelfDecomposableLaw_iff_forall_exists_mellin_eq_mul
    {a b : ℝ} (ha : a < 1) (hb : 1 < b) {ρ : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0)
    (hρ_one : ∫ x in Ioi (0 : ℝ), ρ x = 1) (hρ_strip : IsMellinStripIntegrable a b ρ) :
    IsMulSelfDecomposableLaw (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) ↔
      ∀ α ∈ Ioo (0 : ℝ) 1, ∃ να : Measure ℝ, IsProbabilityMeasure να ∧ να (Iic 0) = 0 ∧
        ∀ z : ℂ, a < z.re → z.re < b →
          Integrable (fun y : ℝ ↦ (y : ℂ) ^ (z - 1)) να ∧
          mellin (Complex.ofReal ∘ ρ) z =
            mellin (Complex.ofReal ∘ ρ) ((α : ℂ) * (z - 1) + 1) *
              ∫ y : ℝ, (y : ℂ) ^ (z - 1) ∂να := by
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hρ_int := integrable_of_mellinConvergent_one hρ_zero
    (hρ_strip.mellinConvergent (by simpa using ha) (by simpa using hb))
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_of_integral_Ioi_eq_one hρ_nn hρ_zero hρ_int hρ_one
  have hμ0 : μ (Iic (0 : ℝ)) = 0 := withDensity_Iic_zero_of_nonpos hρ_zero
  constructor
  · rintro ⟨-, -, hres⟩ α hα
    obtain ⟨να, hνα_prob, hνα0, hdecomp⟩ := hres α hα
    have hμ_rpow_prob : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ α)) :=
      (isProbabilityMeasure_map_iff (by fun_prop)).mpr hμ_prob
    have hμ_rpow0 : (μ.map (fun x : ℝ ↦ x ^ α)) (Iic (0 : ℝ)) = 0 := map_rpow_Iic_zero hμ0 α
    refine ⟨να, hνα_prob, hνα0, fun z haz hzb ↦ ?_⟩
    have hlt_μ : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (z.re - 1)) ∂μ) < ⊤ :=
      lintegral_ofReal_rpow_withDensity_lt_top hρ_meas hρ_nn hρ_zero
        (hρ_strip.mellinConvergent (by simpa using haz) (by simpa using hzb))
    have hprod_lt : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (z.re - 1)) ∂μ.map (fun x : ℝ ↦ x ^ α)) *
        (∫⁻ y : ℝ, ENNReal.ofReal (y ^ (z.re - 1)) ∂να) < ⊤ := by
      have hconv_l : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (z.re - 1)) ∂μ) =
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 * p.2) ^ (z.re - 1))
            ∂(μ.map (fun x : ℝ ↦ x ^ α)).prod να := by
        conv_lhs => dsimp only [μ]; rw [hdecomp]
        exact lintegral_mconv_eq_lintegral_prod (by fun_prop)
      have hae_prod : (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 * p.2) ^ (z.re - 1))) =ᵐ[
          (μ.map (fun x : ℝ ↦ x ^ α)).prod να] fun p : ℝ × ℝ ↦
          ENNReal.ofReal (p.1 ^ (z.re - 1)) * ENNReal.ofReal (p.2 ^ (z.re - 1)) := by
        have hpos_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.map (fun x : ℝ ↦ x ^ α)).prod να,
            0 < p.1 ∧ 0 < p.2 :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst |>.inter
            (measurableSet_lt measurable_const measurable_snd))).mpr
            ((ae_pos_iff_measure_Iic_zero.mpr hμ_rpow0).mono fun x hx ↦
              (ae_pos_iff_measure_Iic_zero.mpr hνα0).mono fun y hy ↦ ⟨hx, hy⟩)
        refine hpos_prod.mono fun p ⟨hp1, hp2⟩ ↦ ?_
        dsimp only
        rw [Real.mul_rpow hp1.le hp2.le, ENNReal.ofReal_mul (Real.rpow_nonneg hp1.le _)]
      rw [hconv_l, lintegral_congr_ae hae_prod] at hlt_μ
      rw [← lintegral_prod_mul (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ (z.re - 1)))
        (g := fun y : ℝ ↦ ENNReal.ofReal (y ^ (z.re - 1)))
        (by fun_prop) (by fun_prop)]
      exact hlt_μ
    have hμ_rpow_ne0 : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ (z.re - 1))
        ∂μ.map (fun x : ℝ ↦ x ^ α)) ≠ 0 := lintegral_ofReal_rpow_ne_zero hμ_rpow0 (z.re - 1)
    have hνα_lt : (∫⁻ y : ℝ, ENNReal.ofReal (y ^ (z.re - 1)) ∂να) < ⊤ := by
      rcases ENNReal.mul_lt_top_iff.mp hprod_lt with ⟨-, hlt⟩ | h0 | h0
      · exact hlt
      · exact absurd h0 hμ_rpow_ne0
      · rw [h0]; exact ENNReal.zero_lt_top
    have hνα_int : Integrable (fun y : ℝ ↦ (y : ℂ) ^ (z - 1)) να := by
      refine ⟨(by fun_prop : Measurable fun y : ℝ ↦ (y : ℂ) ^ (z - 1)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hae_norm : (fun y : ℝ ↦ ENNReal.ofReal ‖(y : ℂ) ^ (z - 1)‖) =ᵐ[να]
          fun y : ℝ ↦ ENNReal.ofReal (y ^ (z.re - 1)) :=
        (ae_pos_iff_measure_Iic_zero.mpr hνα0).mono fun y hy ↦ by
          dsimp only; rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, Complex.one_re]
      rwa [lintegral_congr_ae hae_norm]
    refine ⟨hνα_int, ?_⟩
    have hμ_int : Integrable (fun x : ℝ ↦ (x : ℂ) ^ (z - 1)) μ :=
      integrable_cpow_withDensity_of_mellinConvergent hρ_meas hρ_nn hρ_zero
        (hρ_strip.mellinConvergent haz hzb)
    have hLHS : mellin (Complex.ofReal ∘ ρ) z = ∫ x : ℝ, (x : ℂ) ^ (z - 1) ∂μ :=
      (integral_cpow_withDensity_eq_mellin hρ_meas hρ_nn hρ_zero z).symm
    have hfactor : (∫ x : ℝ, (x : ℂ) ^ (z - 1) ∂μ) =
        (∫ x : ℝ, (x : ℂ) ^ (z - 1) ∂μ.map (fun x : ℝ ↦ x ^ α)) *
          ∫ y : ℝ, (y : ℂ) ^ (z - 1) ∂να := by
      conv_lhs => dsimp only [μ]; rw [hdecomp]
      rw [integral_mconv (hdecomp ▸ hμ_int)]
      have hinner : ∀ᵐ x ∂μ.map (fun x : ℝ ↦ x ^ α),
          (∫ y : ℝ, ((x * y : ℝ) : ℂ) ^ (z - 1) ∂να) =
            (x : ℂ) ^ (z - 1) * ∫ y : ℝ, (y : ℂ) ^ (z - 1) ∂να := by
        refine (ae_pos_iff_measure_Iic_zero.mpr hμ_rpow0).mono fun x hx ↦ ?_
        rw [← integral_const_mul]
        refine integral_congr_ae ((ae_pos_iff_measure_Iic_zero.mpr hνα0).mono fun y hy ↦ ?_)
        dsimp only
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hy.le]
      rw [integral_congr_ae hinner, integral_mul_const]
    have hshift : (∫ x : ℝ, (x : ℂ) ^ (z - 1) ∂μ.map (fun x : ℝ ↦ x ^ α)) =
        mellin (Complex.ofReal ∘ ρ) ((α : ℂ) * (z - 1) + 1) := by
      rw [integral_map (by fun_prop) (by fun_prop : Measurable fun x : ℝ ↦
          (x : ℂ) ^ (z - 1)).aestronglyMeasurable]
      have hae_rpow : (fun x : ℝ ↦ ((x ^ α : ℝ) : ℂ) ^ (z - 1)) =ᵐ[μ]
          fun x : ℝ ↦ (x : ℂ) ^ (((α : ℂ) * (z - 1) + 1) - 1) :=
        (ae_pos_iff_measure_Iic_zero.mpr hμ0).mono fun x hx ↦ by
          dsimp only; rw [add_sub_cancel_right, cpow_rpow_of_pos hx z]
      rw [integral_congr_ae hae_rpow]
      exact integral_cpow_withDensity_eq_mellin hρ_meas hρ_nn hρ_zero _
    rw [hLHS, hfactor, hshift]
  · intro hfac
    refine ⟨hμ_prob, hμ0, fun α hα ↦ ?_⟩
    obtain ⟨να, hνα_prob, hνα0, hm⟩ := hfac α hα
    refine ⟨να, hνα_prob, hνα0, ?_⟩
    have hμ_log_prob : IsProbabilityMeasure (μ.map Real.log) :=
      (isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).mpr hμ_prob
    have hνα_log_prob : IsProbabilityMeasure (να.map Real.log) :=
      (isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).mpr hνα_prob
    have hrem : ProbabilityTheory.IsARemainder (μ.map Real.log) (να.map Real.log) α := by
      rw [ProbabilityTheory.isARemainder_iff_charFun]
      intro t
      let z : ℂ := 1 + (t : ℂ) * Complex.I
      have haz : a < z.re := by simp [z, ha]
      have hzb : z.re < b := by simp [z, hb]
      have h1 := (hm z haz hzb).2
      have hz_shift : (α : ℂ) * (z - 1) + 1 = 1 + ((α * t : ℝ) : ℂ) * Complex.I := by
        simp only [z]; push_cast; ring
      rw [hz_shift] at h1
      rw [charFun_map_log_eq_integral_cpow hμ0 t, charFun_map_log_eq_integral_cpow hμ0 (α * t),
        charFun_map_log_eq_integral_cpow hνα0 t,
        integral_cpow_withDensity_eq_mellin hρ_meas hρ_nn hρ_zero,
        integral_cpow_withDensity_eq_mellin hρ_meas hρ_nn hρ_zero]
      exact h1
    calc
      μ = (μ.map Real.log).map Real.exp := (map_exp_map_log_of_Iic_zero hμ0).symm
      _ = (((μ.map Real.log).map (α * ·)) ∗ (να.map Real.log)).map Real.exp :=
        congrArg (·.map Real.exp) hrem.eq_conv
      _ = (μ.map (fun x : ℝ ↦ x ^ α)) ∗ₘ να := by
        rw [map_exp_conv, map_exp_map_mul, map_exp_map_log_of_Iic_zero hμ0,
          map_exp_map_log_of_Iic_zero hνα0]

/-- **Quotient form of the general Mellin-factorization equivalence** (Section 2): when
`mellin (Complex.ofReal ∘ ρ)` does not vanish on `{a < Re z < b}`, `μ` is multiplicatively
self-decomposable if and only if for every `α ∈ (0, 1)` the quotient
`mellin (ofReal ∘ ρ) z / mellin (ofReal ∘ ρ) (α (z - 1) + 1)` is the Mellin transform
`∫ y, (y : ℂ) ^ (z - 1) ∂να` of a positive probability law `να` on `(0, ∞)`. -/
theorem isMulSelfDecomposableLaw_iff_forall_exists_mellin_eq_div
    {a b : ℝ} (ha : a < 1) (hb : 1 < b) {ρ : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0)
    (hρ_one : ∫ x in Ioi (0 : ℝ), ρ x = 1) (hρ_strip : IsMellinStripIntegrable a b ρ)
    (hρ_ne : ∀ z : ℂ, a < z.re → z.re < b → mellin (Complex.ofReal ∘ ρ) z ≠ 0) :
    IsMulSelfDecomposableLaw (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) ↔
      ∀ α ∈ Ioo (0 : ℝ) 1, ∃ να : Measure ℝ, IsProbabilityMeasure να ∧ να (Iic 0) = 0 ∧
        ∀ z : ℂ, a < z.re → z.re < b →
          Integrable (fun y : ℝ ↦ (y : ℂ) ^ (z - 1)) να ∧
          (∫ y : ℝ, (y : ℂ) ^ (z - 1) ∂να) =
            mellin (Complex.ofReal ∘ ρ) z /
              mellin (Complex.ofReal ∘ ρ) ((α : ℂ) * (z - 1) + 1) := by
  rw [isMulSelfDecomposableLaw_iff_forall_exists_mellin_eq_mul ha hb hρ_meas hρ_nn hρ_zero hρ_one
    hρ_strip]
  refine forall₂_congr fun α hα ↦ exists_congr fun να ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₃_congr fun z haz hzb ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨hw_a, hw_b⟩ := re_shift_mem_Ioo ha hb hα haz hzb
  have hne := hρ_ne _ hw_a hw_b
  exact ⟨fun h ↦ (eq_div_iff hne).mpr (by rw [mul_comm]; exact h.symm),
    fun h ↦ by rw [h, mul_div_cancel₀ _ hne]⟩

/-- Sufficient Mellin-ratio criterion for `IsMulSelfDecomposableLaw` of an absolutely continuous
probability measure `volume.withDensity (ENNReal.ofReal ∘ ρ)` on `(0, ∞)`. -/
theorem isMulSelfDecomposableLaw_of_forall_exists_mellin_eq_div
    {a b : ℝ} (ha : a < 1) (hb : 1 < b) {ρ : ℝ → ℝ}
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0)
    (hρ_one : ∫ x in Ioi (0 : ℝ), ρ x = 1) (hρ_strip : IsMellinStripIntegrable a b ρ)
    (hρ_ne : ∀ z : ℂ, a < z.re → z.re < b → mellin (Complex.ofReal ∘ ρ) z ≠ 0)
    (hres : ∀ α ∈ Ioo (0 : ℝ) 1, ∃ ρ_res : ℝ → ℝ,
      Measurable ρ_res ∧ (∀ x, 0 ≤ ρ_res x) ∧ (∀ x ≤ 0, ρ_res x = 0) ∧
        (∫ x in Ioi (0 : ℝ), ρ_res x = 1) ∧ IsMellinStripIntegrable a b ρ_res ∧
        ∀ z : ℂ, a < z.re → z.re < b → mellin (Complex.ofReal ∘ ρ_res) z =
          mellin (Complex.ofReal ∘ ρ) z / mellin (Complex.ofReal ∘ ρ) ((α : ℂ) * (z - 1) + 1)) :
    IsMulSelfDecomposableLaw (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  have hρ_int := integrable_of_mellinConvergent_one hρ_zero
    (hρ_strip.mellinConvergent (by simpa using ha) (by simpa using hb))
  refine ⟨isProbabilityMeasure_withDensity_of_integral_Ioi_eq_one hρ_nn hρ_zero hρ_int hρ_one,
    withDensity_Iic_zero_of_nonpos hρ_zero, fun α hα ↦ ?_⟩
  obtain ⟨ρ_res, hres_meas, hres_nn, hres_zero, hres_one, hres_strip, hratio⟩ := hres α hα
  have hres_int := integrable_of_mellinConvergent_one hres_zero
    (hres_strip.mellinConvergent (by simpa using ha) (by simpa using hb))
  exact ⟨volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_res x)),
    isProbabilityMeasure_withDensity_of_integral_Ioi_eq_one hres_nn hres_zero hres_int hres_one,
    withDensity_Iic_zero_of_nonpos hres_zero,
    (withDensity_eq_map_rpow_mconv_iff_mellin_eq_div ha hb hα hρ_meas hρ_nn hρ_zero hρ_strip
      (fun z haz hzb ↦
        hρ_ne _ (re_shift_mem_Ioo ha hb hα haz hzb).1 (re_shift_mem_Ioo ha hb hα haz hzb).2)
      hres_meas hres_nn hres_zero hres_strip).mpr hratio⟩

section MasterEngine

variable {a b α : ℝ} {ρ ρ₀ ρ_res : ℝ → ℝ}
  (ha : a < 1) (hb : 1 < b) (hα : α ∈ Ioo (0 : ℝ) 1)
  (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_zero : ∀ x ≤ 0, ρ x = 0)
  (hρ_one : ∫ x in Ioi (0 : ℝ), ρ x = 1) (hρ_strip : IsMellinStripIntegrable a b ρ)
  (hρ₀_one : ∫ x in Ioi (0 : ℝ), ρ₀ x = 1) (hρ₀_strip : IsMellinStripIntegrable a b ρ₀)
  (hρ₀_ne : ∀ z : ℂ, a < z.re → z.re < b → mellin (fun x ↦ (ρ₀ x : ℂ)) z ≠ 0)
  (hres_meas : Measurable ρ_res) (hres_nn : ∀ x, 0 ≤ ρ_res x) (hres_zero : ∀ x ≤ 0, ρ_res x = 0)
  (hres_conv : ∀ z : ℂ, a < z.re → z.re < b → MellinConvergent (fun x ↦ (ρ_res x : ℂ)) z)
  (hres_mellin : ∀ z : ℂ, a < z.re → z.re < b → mellin (fun x ↦ (ρ_res x : ℂ)) z =
    mellin (fun x ↦ (ρ₀ x : ℂ)) z / mellin (fun x ↦ (ρ₀ x : ℂ)) ((α : ℂ) * (z - 1) + 1))
  (hdecomp : volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
    ((volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))).map (fun x : ℝ ↦ x ^ α)) ∗ₘ
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_res x)))

include ha hb hα hρ_meas hρ_nn hρ_zero hρ_one hρ_strip hρ₀_one hρ₀_strip hρ₀_ne
  hres_meas hres_nn hres_zero hres_conv hres_mellin hdecomp

/-- **Master functional-equation Mellin identity**: under strip Mellin integrability on `(a, b)`
with `a < 1 < b`, `α ∈ (0, 1)`, and residual Mellin ratio matching `ρ₀`, `mellin ρ = mellin ρ₀` on
`{z : ℂ | a < z.re ∧ z.re < b}`. -/
theorem mellin_eq_of_selfDecomp_strip : ∀ z : ℂ, a < z.re → z.re < b →
    mellin (fun x ↦ (ρ x : ℂ)) z = mellin (fun x ↦ (ρ₀ x : ℂ)) z := by
  have hae_real := ae_eq_realMellinConv_of_withDensity_eq_mconv ha hb hα hρ_meas hρ_nn hρ_zero
    hρ_strip hres_meas hres_nn hres_zero
    (hres_conv 1 (by simpa using ha) (by simpa using hb)) hdecomp
  let h : ℂ → ℂ := fun z ↦ mellin (fun x ↦ (ρ x : ℂ)) z / mellin (fun x ↦ (ρ₀ x : ℂ)) z
  have hfeq : ∀ z : ℂ, a < z.re → z.re < b → h z = h ((α : ℂ) * (z - 1) + 1) := fun z haz hzb ↦ by
    obtain ⟨hw_a, hw_b⟩ := re_shift_mem_Ioo ha hb hα haz hzb
    have hconv_rpow := (mellinConvergent_ofReal_rpowPDFReal_iff hα.1 ρ z).mpr
      (hρ_strip.mellinConvergent hw_a hw_b)
    have hm_eq : mellin (fun x ↦ (ρ x : ℂ)) z =
        mellin (fun x ↦ (realMellinConv (rpowPDFReal α ρ) ρ_res x : ℂ)) z :=
      integral_congr_ae ((ae_restrict_of_ae hae_real).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [mellin_ofReal_realMellinConv hconv_rpow (hres_conv z haz hzb),
      mellin_ofReal_rpowPDFReal hα.1, hres_mellin z haz hzb] at hm_eq
    have hz_ne := hρ₀_ne z haz hzb; have hw_ne := hρ₀_ne _ hw_a hw_b
    dsimp only [h]; rw [hm_eq]; field_simp [hz_ne, hw_ne]
  have hiter : ∀ (n : ℕ) (z : ℂ), a < z.re → z.re < b →
      (a < (((α : ℂ) ^ n * (z - 1) + 1)).re ∧ (((α : ℂ) ^ n * (z - 1) + 1)).re < b) ∧
        h z = h ((α : ℂ) ^ n * (z - 1) + 1) := fun n ↦ by
    induction n with
    | zero => intro z haz hzb; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [haz, hzb]
    | succ n ih =>
      intro z haz hzb; obtain ⟨⟨hn_a, hn_b⟩, hn_eq⟩ := ih z haz hzb
      have hstep_arg : (α : ℂ) * (((α : ℂ) ^ n * (z - 1) + 1) - 1) + 1 =
          (α : ℂ) ^ (n + 1) * (z - 1) + 1 := by ring
      obtain ⟨hnext_a, hnext_b⟩ := re_shift_mem_Ioo ha hb hα hn_a hn_b
      rw [hstep_arg] at hnext_a hnext_b
      exact ⟨⟨hnext_a, hnext_b⟩, by rw [hn_eq, hfeq _ hn_a hn_b, hstep_arg]⟩
  have h1_nhds : {z : ℂ | a < z.re ∧ z.re < b} ∈ 𝓝 (1 : ℂ) :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
      ⟨by simpa using ha, by simpa using hb⟩
  have hcont_1 : ContinuousAt h 1 := (hρ_strip.continuousOn_mellin.continuousAt h1_nhds).div
    (hρ₀_strip.continuousOn_mellin.continuousAt h1_nhds)
    (hρ₀_ne 1 (by simpa using ha) (by simpa using hb))
  have h1_val : h 1 = 1 := by
    dsimp only [h]
    rw [mellin_one_eq_of_integral_Ioi hρ_one, mellin_one_eq_of_integral_Ioi hρ₀_one, div_one]
  intro z haz hzb
  have hnorm : ‖(α : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hα.1.le]; exact hα.2
  have htend_arg : Tendsto (fun n : ℕ ↦ (α : ℂ) ^ n * (z - 1) + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).mul_const (z - 1)).add_const 1
  have htend_h := hcont_1.tendsto.comp htend_arg
  rw [show (fun x ↦ h x) ∘ (fun n : ℕ ↦ (α : ℂ) ^ n * (z - 1) + 1) = fun _ ↦ h z from
    funext fun n ↦ ((hiter n z haz hzb).2).symm, h1_val] at htend_h
  exact (div_eq_one_iff_eq (hρ₀_ne z haz hzb)).mp (tendsto_const_nhds_iff.mp htend_h)

/-- **Master almost-everywhere density uniqueness**: under `mellin_eq_of_selfDecomp_strip` and `ρ₀`
vanishing on `(-∞, 0]`, `ρ =ᵐ[volume] ρ₀`. -/
theorem ae_eq_of_mellin_selfDecomp_strip (hρ₀_zero : ∀ x ≤ 0, ρ₀ x = 0) : ρ =ᵐ[volume] ρ₀ := by
  have hm := mellin_eq_of_selfDecomp_strip ha hb hα hρ_meas hρ_nn hρ_zero hρ_one hρ_strip
    hρ₀_one hρ₀_strip hρ₀_ne hres_meas hres_nn hres_zero hres_conv hres_mellin hdecomp
  exact ae_eq_volume_of_mellin_vertical_one_eq hρ_zero hρ₀_zero
    (hρ_strip.mellinConvergent (by simpa using ha) (by simpa using hb))
    (hρ₀_strip.mellinConvergent (by simpa using ha) (by simpa using hb))
    (fun y ↦ hm ((1 : ℝ) + y * Complex.I) (by simp [ha]) (by simp [hb]))

/-- **Master measure uniqueness**: under `ae_eq_of_mellin_selfDecomp_strip`,
`volume.withDensity (ENNReal.ofReal ∘ ρ) = volume.withDensity (ENNReal.ofReal ∘ ρ₀)`. -/
theorem withDensity_eq_of_selfDecomp_strip (hρ₀_zero : ∀ x ≤ 0, ρ₀ x = 0) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)) := by
  have hae := ae_eq_of_mellin_selfDecomp_strip ha hb hα hρ_meas hρ_nn hρ_zero hρ_one hρ_strip
    hρ₀_one hρ₀_strip hρ₀_ne hres_meas hres_nn hres_zero hres_conv hres_mellin hdecomp hρ₀_zero
  exact withDensity_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
end MasterEngine

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

/-- Concrete non-vacuity witness: `x ↦ if 0 < x then Real.exp (-x) else 0` satisfies
`IsMellinStripIntegrable (1 / 2) 2`. -/
theorem isMellinStripIntegrable_half_two_exp_neg :
    IsMellinStripIntegrable (1 / 2) 2 (fun x ↦ if 0 < x then Real.exp (-x) else 0) := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]; intro z haz _
  refine (Complex.GammaIntegral_convergent (by linarith : 0 < z.re)).congr_fun (fun x hx ↦ ?_)
    measurableSet_Ioi
  have hx0 : 0 < x := hx; simp [hx0, smul_eq_mul, mul_comm]

/-- Concrete sharpness witness: `Measure.dirac 0` is additively self-decomposable, whereas it is
not multiplicatively self-decomposable because it charges `(-∞, 0]`. -/
theorem isSelfDecomposable_dirac_zero_and_not_mul :
    ProbabilityTheory.IsSelfDecomposable (Measure.dirac 0) ∧
      ¬ IsMulSelfDecomposableLaw (Measure.dirac 0) := by
  refine ⟨ProbabilityTheory.isSelfDecomposable_dirac 0, fun h ↦ ?_⟩
  have h0 : (Measure.dirac (0 : ℝ)) (Iic 0) = 1 := by simp
  exact one_ne_zero (h0.symm.trans h.measure_Iic_zero)

end Papers.arxiv_2507_23467
