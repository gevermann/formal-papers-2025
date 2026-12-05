module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Bell Pan, Damon L. Woodard,
   "Efficient Generalization via Multimodal Co-Training under Data Scarcity and Distribution
   Shift", arXiv:2510.07509 (v1), https://arxiv.org/abs/2510.07509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07509.Preliminaries

import Mathlib.Tactic

/-!
# Distributional and Complexity Assumptions for Multimodal Co-Training

Formalization of the foundational distributional, classifier-quality, and model-learnability
assumptions for two-view binary multimodal co-training, together with measure-theoretic
conditional-independence bridges, quantitative conditional-dependence defect and independence
strength, and VC-dimension transfer for 0–1 misclassification error events.

## Main declarations

- `Papers.«arxiv-2510.07509».IsViewOneSufficient`,
  `Papers.«arxiv-2510.07509».IsViewTwoSufficient`,
  `Papers.«arxiv-2510.07509».IsMultiViewSufficient`,
  `Papers.«arxiv-2510.07509».IsViewOneSufficient.mono`,
  `Papers.«arxiv-2510.07509».IsViewTwoSufficient.mono`,
  `Papers.«arxiv-2510.07509».IsMultiViewSufficient.mono`: view sufficiency predicates and
  monotonicity.
- `Papers.«arxiv-2510.07509».AreViewsCondIndep`,
  `Papers.«arxiv-2510.07509».measureReal_inter_eq_mul_of_areViewsCondIndep`,
  `Papers.«arxiv-2510.07509».areViewsCondIndep_iff_condIndepFun`: class-conditional
  product-measure independence given $Y$, real-valued measure bridge, and equivalence with
  `viewOneProj ⟂ᵢ[labelProj, measurable_labelProj; P] viewTwoProj`.
- `Papers.«arxiv-2510.07509».condSliceGap`, `Papers.«arxiv-2510.07509».condDepDefect`,
  `Papers.«arxiv-2510.07509».condIndepStrength`,
  `Papers.«arxiv-2510.07509».condSliceGap_nonneg`,
  `Papers.«arxiv-2510.07509».condSliceGap_le`,
  `Papers.«arxiv-2510.07509».condSliceGap_compl_right`,
  `Papers.«arxiv-2510.07509».condSliceGap_compl_left`,
  `Papers.«arxiv-2510.07509».condSliceGap_eq_zero_iff`,
  `Papers.«arxiv-2510.07509».condSliceGap_add_le_condDepDefect`,
  `Papers.«arxiv-2510.07509».condDepDefect_nonneg`,
  `Papers.«arxiv-2510.07509».condDepDefect_le_one`,
  `Papers.«arxiv-2510.07509».condIndepStrength_nonneg`,
  `Papers.«arxiv-2510.07509».condIndepStrength_le_one`,
  `Papers.«arxiv-2510.07509».condDepDefect_eq_zero_iff`,
  `Papers.«arxiv-2510.07509».condIndepStrength_eq_one_iff`: conditional slice gap,
  dependence defect, and independence strength $\mathrm{indep} \in [0, 1]$.
- `Papers.«arxiv-2510.07509».HasBetterThanRandomError`,
  `Papers.«arxiv-2510.07509».HasClassCondErrorBound`,
  `Papers.«arxiv-2510.07509».HasClassCondErrorBound.trueError_le`,
  `Papers.«arxiv-2510.07509».HasReliablePseudoLabels`: better-than-random error,
  class-conditional error bounds, and pseudo-label reliability predicates.
- `Papers.«arxiv-2510.07509».viewOneSubsets`, `Papers.«arxiv-2510.07509».viewTwoSubsets`,
  `Papers.«arxiv-2510.07509».jointSubsets`, `Papers.«arxiv-2510.07509».HasBoundedVCDim`,
  `Papers.«arxiv-2510.07509».IsBoundedLoss`,
  `Papers.«arxiv-2510.07509».isBoundedLoss_zeroOneLoss`,
  `Papers.«arxiv-2510.07509».errorEventClass`,
  `Papers.«arxiv-2510.07509».hasVCDimLe_errorEventClass`,
  `Papers.«arxiv-2510.07509».countable_errorEventClass`,
  `Papers.«arxiv-2510.07509».viewOneJointClass`,
  `Papers.«arxiv-2510.07509».hasBoundedVCDim_viewOneJointClass`,
  `Papers.«arxiv-2510.07509».countable_viewOneJointClass`: VC-dimension bounds, bounded loss,
  and VC-dimension and countability transfer for 0–1 error events and lifted first-view
  hypothesis classes.

## Source correspondence

Formalizes Section 3.1 (`\label{ass:1}`, `\label{ass:2}`, `\label{ass:3}`, compiled lines
204–230) of Tianyu Bell Pan and Damon L. Woodard, *Efficient Generalization via Multimodal
Co-Training under Data Scarcity and Distribution Shift*, `arXiv:2510.07509v1`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_07509

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. View Sufficiency -/

section ViewSufficiency
variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- View sufficiency for the first modality: there exists a measurable classifier
$h^{*(1)} \in \mathcal{H}_1$ whose population risk under $\ell$ and $P$ is at most
$\varepsilon_{\mathrm{suff}}$. -/
def IsViewOneSufficient (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ)
    (ℋ₁ : Set (X₁ → Bool)) (εSuff : ℝ) : Prop :=
  ∃ hStar ∈ ℋ₁, Measurable hStar ∧ viewOneRisk P ℓ hStar ≤ εSuff

lemma isViewOneSufficient_def (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ)
    (ℋ₁ : Set (X₁ → Bool)) (εSuff : ℝ) :
    IsViewOneSufficient P ℓ ℋ₁ εSuff =
      (∃ hStar ∈ ℋ₁, Measurable hStar ∧ viewOneRisk P ℓ hStar ≤ εSuff) := rfl

@[simp, grind =]
theorem isViewOneSufficient_iff {P : Measure (X₁ × X₂ × Bool)} {ℓ : Bool → Bool → ℝ}
    {ℋ₁ : Set (X₁ → Bool)} {εSuff : ℝ} :
    IsViewOneSufficient P ℓ ℋ₁ εSuff ↔
      ∃ hStar ∈ ℋ₁, Measurable hStar ∧ viewOneRisk P ℓ hStar ≤ εSuff := Iff.rfl

/-- View sufficiency for the second modality: there exists a measurable classifier
$h^{*(2)} \in \mathcal{H}_2$ whose population risk under $\ell$ and $P$ is at most
$\varepsilon_{\mathrm{suff}}$. -/
def IsViewTwoSufficient (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ)
    (ℋ₂ : Set (X₂ → Bool)) (εSuff : ℝ) : Prop :=
  ∃ hStar ∈ ℋ₂, Measurable hStar ∧ viewTwoRisk P ℓ hStar ≤ εSuff

lemma isViewTwoSufficient_def (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ)
    (ℋ₂ : Set (X₂ → Bool)) (εSuff : ℝ) :
    IsViewTwoSufficient P ℓ ℋ₂ εSuff =
      (∃ hStar ∈ ℋ₂, Measurable hStar ∧ viewTwoRisk P ℓ hStar ≤ εSuff) := rfl

@[simp, grind =]
theorem isViewTwoSufficient_iff {P : Measure (X₁ × X₂ × Bool)} {ℓ : Bool → Bool → ℝ}
    {ℋ₂ : Set (X₂ → Bool)} {εSuff : ℝ} :
    IsViewTwoSufficient P ℓ ℋ₂ εSuff ↔
      ∃ hStar ∈ ℋ₂, Measurable hStar ∧ viewTwoRisk P ℓ hStar ≤ εSuff := Iff.rfl

/-- Simultaneous multi-view sufficiency: both view-specific hypothesis classes $\mathcal{H}_1$ and
$\mathcal{H}_2$ contain a measurable classifier with population risk at most
$\varepsilon_{\mathrm{suff}}$. -/
def IsMultiViewSufficient (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ)
    (ℋ₁ : Set (X₁ → Bool)) (ℋ₂ : Set (X₂ → Bool)) (εSuff : ℝ) : Prop :=
  IsViewOneSufficient P ℓ ℋ₁ εSuff ∧ IsViewTwoSufficient P ℓ ℋ₂ εSuff

lemma isMultiViewSufficient_def (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ)
    (ℋ₁ : Set (X₁ → Bool)) (ℋ₂ : Set (X₂ → Bool)) (εSuff : ℝ) :
    IsMultiViewSufficient P ℓ ℋ₁ ℋ₂ εSuff =
      (IsViewOneSufficient P ℓ ℋ₁ εSuff ∧ IsViewTwoSufficient P ℓ ℋ₂ εSuff) := rfl

@[simp, grind =]
theorem isMultiViewSufficient_iff {P : Measure (X₁ × X₂ × Bool)} {ℓ : Bool → Bool → ℝ}
    {ℋ₁ : Set (X₁ → Bool)} {ℋ₂ : Set (X₂ → Bool)} {εSuff : ℝ} :
    IsMultiViewSufficient P ℓ ℋ₁ ℋ₂ εSuff ↔
      IsViewOneSufficient P ℓ ℋ₁ εSuff ∧ IsViewTwoSufficient P ℓ ℋ₂ εSuff := Iff.rfl

/-- Monotonicity of `IsViewOneSufficient` under enlarging $\mathcal{H}_1 \subseteq \mathcal{H}_1'$
and relaxing $\varepsilon_{\mathrm{suff}} \le \varepsilon_{\mathrm{suff}}'$. -/
theorem IsViewOneSufficient.mono {P : Measure (X₁ × X₂ × Bool)} {ℓ : Bool → Bool → ℝ}
    {ℋ₁ ℋ₁' : Set (X₁ → Bool)} {εSuff εSuff' : ℝ}
    (h : IsViewOneSufficient P ℓ ℋ₁ εSuff) (hℋ : ℋ₁ ⊆ ℋ₁') (hε : εSuff ≤ εSuff') :
    IsViewOneSufficient P ℓ ℋ₁' εSuff' :=
  let ⟨hStar, hhStar, hmeas, hrisk⟩ := h
  ⟨hStar, hℋ hhStar, hmeas, hrisk.trans hε⟩

/-- Monotonicity of `IsViewTwoSufficient` under enlarging $\mathcal{H}_2 \subseteq \mathcal{H}_2'$
and relaxing $\varepsilon_{\mathrm{suff}} \le \varepsilon_{\mathrm{suff}}'$. -/
theorem IsViewTwoSufficient.mono {P : Measure (X₁ × X₂ × Bool)} {ℓ : Bool → Bool → ℝ}
    {ℋ₂ ℋ₂' : Set (X₂ → Bool)} {εSuff εSuff' : ℝ}
    (h : IsViewTwoSufficient P ℓ ℋ₂ εSuff) (hℋ : ℋ₂ ⊆ ℋ₂') (hε : εSuff ≤ εSuff') :
    IsViewTwoSufficient P ℓ ℋ₂' εSuff' :=
  let ⟨hStar, hhStar, hmeas, hrisk⟩ := h
  ⟨hStar, hℋ hhStar, hmeas, hrisk.trans hε⟩

/-- Monotonicity of `IsMultiViewSufficient` under enlarging both view hypothesis classes and
relaxing the risk threshold. -/
theorem IsMultiViewSufficient.mono {P : Measure (X₁ × X₂ × Bool)} {ℓ : Bool → Bool → ℝ}
    {ℋ₁ ℋ₁' : Set (X₁ → Bool)} {ℋ₂ ℋ₂' : Set (X₂ → Bool)} {εSuff εSuff' : ℝ}
    (h : IsMultiViewSufficient P ℓ ℋ₁ ℋ₂ εSuff)
    (hℋ₁ : ℋ₁ ⊆ ℋ₁') (hℋ₂ : ℋ₂ ⊆ ℋ₂') (hε : εSuff ≤ εSuff') :
    IsMultiViewSufficient P ℓ ℋ₁' ℋ₂' εSuff' :=
  ⟨h.1.mono hℋ₁ hε, h.2.mono hℋ₂ hε⟩

end ViewSufficiency

/-! ### 2. Conditional Independence of Views Given $Y$ and Independence Strength -/

section ConditionalIndependence
variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- Class-conditional independence of the two views given the Boolean label $Y$: for all
measurable rectangles $A \times B$ and each $y \in \{\mathrm{false}, \mathrm{true}\}$,
$P(A \times B \times \{y\}) \, P(\mathcal{X}_1 \times \mathcal{X}_2 \times \{y\}) =
P(A \times \mathcal{X}_2 \times \{y\}) \, P(\mathcal{X}_1 \times B \times \{y\})$. -/
def AreViewsCondIndep (P : Measure (X₁ × X₂ × Bool)) : Prop :=
  ∀ (A : Set X₁) (B : Set X₂), MeasurableSet A → MeasurableSet B → ∀ y : Bool,
    P (A ×ˢ B ×ˢ {y}) * P (Set.univ ×ˢ Set.univ ×ˢ {y}) =
      P (A ×ˢ Set.univ ×ˢ {y}) * P (Set.univ ×ˢ B ×ˢ {y})

lemma areViewsCondIndep_def (P : Measure (X₁ × X₂ × Bool)) :
    AreViewsCondIndep P =
      (∀ (A : Set X₁) (B : Set X₂), MeasurableSet A → MeasurableSet B → ∀ y : Bool,
        P (A ×ˢ B ×ˢ {y}) * P (Set.univ ×ˢ Set.univ ×ˢ {y}) =
          P (A ×ˢ Set.univ ×ˢ {y}) * P (Set.univ ×ˢ B ×ˢ {y})) := rfl

@[simp, grind =]
theorem areViewsCondIndep_iff {P : Measure (X₁ × X₂ × Bool)} :
    AreViewsCondIndep P ↔
      ∀ (A : Set X₁) (B : Set X₂), MeasurableSet A → MeasurableSet B → ∀ y : Bool,
        P (A ×ˢ B ×ˢ {y}) * P (Set.univ ×ˢ Set.univ ×ˢ {y}) =
          P (A ×ˢ Set.univ ×ˢ {y}) * P (Set.univ ×ˢ B ×ˢ {y}) := Iff.rfl

/-- Real-valued measure factorization for `AreViewsCondIndep` under any measure $P$. -/
theorem measureReal_inter_eq_mul_of_areViewsCondIndep {P : Measure (X₁ × X₂ × Bool)}
    (hIndep : AreViewsCondIndep P) {A : Set X₁} {B : Set X₂}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (y : Bool) :
    P.real (A ×ˢ B ×ˢ {y}) * P.real (Set.univ ×ˢ Set.univ ×ˢ {y}) =
      P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y}) := by
  simp only [Measure.real, ← ENNReal.toReal_mul]
  rw [areViewsCondIndep_iff.mp hIndep A B hA hB y]

private noncomputable def condSliceProb (P : Measure (X₁ × X₂ × Bool))
    (E : Set (X₁ × X₂ × Bool)) (y : Bool) : ℝ :=
  P.real (E ∩ (Set.univ ×ˢ Set.univ ×ˢ {y})) / P.real (Set.univ ×ˢ Set.univ ×ˢ {y})

private lemma measurableSet_labelSlice (y : Bool) :
    MeasurableSet ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ ({y} : Set Bool)) :=
  MeasurableSet.univ.prod (MeasurableSet.univ.prod (MeasurableSet.singleton y))

omit [MeasurableSpace X₁] [MeasurableSpace X₂] in
private lemma labelProj_preimage_singleton (y : Bool) :
    (labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {y} =
      (Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ ({y} : Set Bool) := by
  ext z; simp [labelProj_apply]

private lemma setIntegral_condSliceProb_slice (P : Measure (X₁ × X₂ × Bool))
    [IsFiniteMeasure P] {E : Set (X₁ × X₂ × Bool)} (hE : MeasurableSet E) (y : Bool) :
    ∫ z in (labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {y},
        condSliceProb P E (labelProj z) ∂P =
      ∫ z in (labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {y},
        E.indicator (1 : X₁ × X₂ × Bool → ℝ) z ∂P := by
  let S : Set (X₁ × X₂ × Bool) := Set.univ ×ˢ Set.univ ×ˢ {y}
  have hS_eq : (labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {y} = S := labelProj_preimage_singleton y
  have hS_meas : MeasurableSet S := measurableSet_labelSlice y
  rw [hS_eq]
  have hcongr : ∫ z in S, condSliceProb P E (labelProj z) ∂P =
      ∫ _ in S, condSliceProb P E y ∂P := by
    refine setIntegral_congr_fun hS_meas fun z hz ↦ ?_
    have hz' : z ∈ (labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {y} := hS_eq ▸ hz
    rw [show labelProj z = y by simpa [labelProj_apply] using hz']
  rw [hcongr, setIntegral_const, smul_eq_mul]
  have hrhs : ∫ z in S, E.indicator (1 : X₁ × X₂ × Bool → ℝ) z ∂P = P.real (E ∩ S) := by
    rw [setIntegral_indicator hE]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rw [hrhs, condSliceProb]
  by_cases hpy : P.real S = 0
  · have hPE0 : P.real (E ∩ S) = 0 :=
      measureReal_mono_null Set.inter_subset_right hpy (measure_ne_top P S)
    rw [hpy, hPE0, zero_mul]
  · exact mul_div_cancel₀ _ hpy

private lemma condExp_indicator_labelProj_ae_eq (P : Measure (X₁ × X₂ × Bool))
    [IsFiniteMeasure P] {E : Set (X₁ × X₂ × Bool)} (hE : MeasurableSet E) :
    (fun z : X₁ × X₂ × Bool ↦ condSliceProb P E (labelProj z)) =ᵐ[P]
      P⟦E | MeasurableSpace.comap labelProj inferInstance⟧ := by
  let g : X₁ × X₂ × Bool → ℝ := fun z ↦ condSliceProb P E (labelProj z)
  have hg_meas : Measurable[MeasurableSpace.comap labelProj inferInstance] g :=
    (Measurable.of_discrete : Measurable (condSliceProb P E)).comp (comap_measurable labelProj)
  have hg_int : Integrable g P := by
    let B : ℝ := max |condSliceProb P E true| |condSliceProb P E false|
    have hg_aestr : AEStronglyMeasurable g P :=
      (hg_meas.mono measurable_labelProj.comap_le le_rfl).stronglyMeasurable.aestronglyMeasurable
    refine (integrable_const B).mono' hg_aestr (ae_of_all P fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    cases hz : z.2.2 <;> simp [g, B, labelProj_apply, hz]
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_labelProj.comap_le
    ((integrable_indicator_iff hE).2 integrableOn_const)
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_meas.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨B, _, rfl⟩ := hs
  by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
  · rw [show B = Set.univ by ext b; cases b <;> simp [ht, hf], Set.preimage_univ]
    have huniv : (Set.univ : Set (X₁ × X₂ × Bool)) =
        ((labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {true}) ∪
          ((labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {false}) := by
      ext z; cases hz : z.2.2 <;> simp [labelProj_apply, hz]
    have hdisj : Disjoint ((labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {true})
        ((labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {false}) := by
      rw [Set.disjoint_left]; intro z h1 h2
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
      exact Bool.noConfusion (h1.symm.trans h2)
    have hf_meas : MeasurableSet ((labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {false}) :=
      measurable_labelProj (MeasurableSet.singleton false)
    rw [huniv, setIntegral_union hdisj hf_meas hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hdisj hf_meas
        ((integrable_indicator_iff hE).2 integrableOn_const).integrableOn
        ((integrable_indicator_iff hE).2 integrableOn_const).integrableOn,
      setIntegral_condSliceProb_slice P hE true, setIntegral_condSliceProb_slice P hE false]
    rfl
  · rw [show B = {true} by ext b; cases b <;> simp [ht, hf]]
    exact setIntegral_condSliceProb_slice P hE true
  · rw [show B = {false} by ext b; cases b <;> simp [ht, hf]]
    exact setIntegral_condSliceProb_slice P hE false
  · rw [show B = ∅ by ext b; cases b <;> simp [ht, hf], Set.preimage_empty]
    simp

/-- Equivalence between `AreViewsCondIndep P` and Mathlib's canonical conditional independence
`viewOneProj ⟂ᵢ[labelProj, measurable_labelProj; P] viewTwoProj` on standard Borel spaces. -/
theorem areViewsCondIndep_iff_condIndepFun [StandardBorelSpace X₁] [StandardBorelSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] :
    AreViewsCondIndep P ↔
      (viewOneProj ⟂ᵢ[labelProj, measurable_labelProj; P] viewTwoProj) := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_viewOneProj measurable_viewTwoProj,
    areViewsCondIndep_iff]
  have h1 : ∀ (A : Set X₁) (B : Set X₂) (y : Bool),
      (viewOneProj ⁻¹' A ∩ viewTwoProj ⁻¹' B) ∩
        ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ ({y} : Set Bool)) = A ×ˢ B ×ˢ {y} :=
    fun A B y ↦ by ext z; simp [viewOneProj_apply, viewTwoProj_apply, and_assoc]
  have h2 : ∀ (A : Set X₁) (y : Bool), ((viewOneProj : X₁ × X₂ × Bool → X₁) ⁻¹' A) ∩
      ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ ({y} : Set Bool)) = A ×ˢ Set.univ ×ˢ {y} :=
    fun A y ↦ by ext z; simp [viewOneProj_apply]
  have h3 : ∀ (B : Set X₂) (y : Bool), ((viewTwoProj : X₁ × X₂ × Bool → X₂) ⁻¹' B) ∩
      ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ ({y} : Set Bool)) = Set.univ ×ˢ B ×ˢ {y} :=
    fun B y ↦ by ext z; simp [viewTwoProj_apply]
  refine ⟨fun hIndep A B hA hB ↦ ?_, fun hCond A B hA hB y ↦ ?_⟩
  · have hae1 := condExp_indicator_labelProj_ae_eq P
      ((measurable_viewOneProj hA).inter (measurable_viewTwoProj hB))
    have hae2 := condExp_indicator_labelProj_ae_eq P (measurable_viewOneProj hA)
    have hae3 := condExp_indicator_labelProj_ae_eq P (measurable_viewTwoProj hB)
    refine hae1.symm.trans (Filter.EventuallyEq.trans ?_ (hae2.mul hae3))
    refine ae_of_all P fun z ↦ ?_
    simp only [condSliceProb, Pi.mul_apply, h1, h2, h3]
    set y := labelProj z
    set py := P.real (Set.univ ×ˢ Set.univ ×ˢ {y})
    by_cases hpy : py = 0
    · rw [hpy, div_zero, div_zero, div_zero, mul_zero]
    · have hmul := measureReal_inter_eq_mul_of_areViewsCondIndep hIndep hA hB y
      calc P.real (A ×ˢ B ×ˢ {y}) / py
          = (P.real (A ×ˢ B ×ˢ {y}) * py) / (py * py) := (mul_div_mul_right _ _ hpy).symm
        _ = (P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y})) / (py * py) := by
            rw [hmul]
        _ = (P.real (A ×ˢ Set.univ ×ˢ {y}) / py) * (P.real (Set.univ ×ˢ B ×ˢ {y}) / py) :=
            (div_mul_div_comm _ _ _ _).symm
  · have hae : (fun z : X₁ × X₂ × Bool ↦
        P.real (A ×ˢ B ×ˢ {labelProj z}) / P.real (Set.univ ×ˢ Set.univ ×ˢ {labelProj z})) =ᵐ[P]
        fun z ↦ (P.real (A ×ˢ Set.univ ×ˢ {labelProj z}) /
            P.real (Set.univ ×ˢ Set.univ ×ˢ {labelProj z})) *
          (P.real (Set.univ ×ˢ B ×ˢ {labelProj z}) /
            P.real (Set.univ ×ˢ Set.univ ×ˢ {labelProj z})) := by
      have h0 := (condExp_indicator_labelProj_ae_eq P
        ((measurable_viewOneProj hA).inter (measurable_viewTwoProj hB))).trans
        ((hCond A B hA hB).trans
          ((condExp_indicator_labelProj_ae_eq P (measurable_viewOneProj hA)).symm.mul
            (condExp_indicator_labelProj_ae_eq P (measurable_viewTwoProj hB)).symm))
      filter_upwards [h0] with z hz
      simpa only [condSliceProb, Pi.mul_apply, h1, h2, h3] using hz
    let S : Set (X₁ × X₂ × Bool) := Set.univ ×ˢ Set.univ ×ˢ {y}
    by_cases hPy : P S = 0
    · have hP_AB : P (A ×ˢ B ×ˢ {y}) = 0 :=
        measure_mono_null (Set.prod_mono (Set.subset_univ A)
          (Set.prod_mono (Set.subset_univ B) Subset.rfl)) hPy
      have hP_A : P (A ×ˢ Set.univ ×ˢ {y}) = 0 :=
        measure_mono_null (Set.prod_mono (Set.subset_univ A) Subset.rfl) hPy
      simp [S, hPy, hP_AB, hP_A]
    · have hpy_ne : P.real S ≠ 0 :=
        fun hzero ↦ hPy ((measureReal_eq_zero_iff (measure_ne_top P S)).mp hzero)
      have hratio : P.real (A ×ˢ B ×ˢ {y}) / P.real S =
          (P.real (A ×ˢ Set.univ ×ˢ {y}) / P.real S) *
            (P.real (Set.univ ×ˢ B ×ˢ {y}) / P.real S) := by
        by_contra hne
        have hsub : S ⊆ {z : X₁ × X₂ × Bool |
            P.real (A ×ˢ B ×ˢ {labelProj z}) / P.real (Set.univ ×ˢ Set.univ ×ˢ {labelProj z}) ≠
              (P.real (A ×ˢ Set.univ ×ˢ {labelProj z}) /
                  P.real (Set.univ ×ˢ Set.univ ×ˢ {labelProj z})) *
                (P.real (Set.univ ×ˢ B ×ˢ {labelProj z}) /
                  P.real (Set.univ ×ˢ Set.univ ×ˢ {labelProj z}))} := by
          intro z hz
          have hz' : z ∈ (labelProj : X₁ × X₂ × Bool → Bool) ⁻¹' {y} :=
            (labelProj_preimage_singleton y).symm ▸ hz
          have hly : labelProj z = y := by simpa [labelProj_apply] using hz'
          change P.real (A ×ˢ B ×ˢ {labelProj z}) /
              P.real (Set.univ ×ˢ Set.univ ×ˢ {labelProj z}) ≠
            (P.real (A ×ˢ Set.univ ×ˢ {labelProj z}) /
                P.real (Set.univ ×ˢ Set.univ ×ˢ {labelProj z})) *
              (P.real (Set.univ ×ˢ B ×ˢ {labelProj z}) /
                P.real (Set.univ ×ˢ Set.univ ×ˢ {labelProj z}))
          rw [hly]; exact hne
        exact hPy (measure_mono_null hsub (ae_iff.mp hae))
      have hreal_mul : P.real (A ×ˢ B ×ˢ {y}) * P.real S =
          P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y}) := by
        calc P.real (A ×ˢ B ×ˢ {y}) * P.real S
            = (P.real (A ×ˢ B ×ˢ {y}) / P.real S) * P.real S * P.real S := by
                rw [div_mul_cancel₀ _ hpy_ne]
          _ = ((P.real (A ×ˢ Set.univ ×ˢ {y}) / P.real S) *
                (P.real (Set.univ ×ˢ B ×ˢ {y}) / P.real S)) * (P.real S * P.real S) := by
                rw [mul_assoc, hratio]
          _ = P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y}) := by
                rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hpy_ne hpy_ne)]
      have hmul_eq : ∀ E₁ E₂ : Set (X₁ × X₂ × Bool),
          P E₁ * P E₂ = ENNReal.ofReal (P.real E₁ * P.real E₂) := fun E₁ E₂ ↦ by
        rw [Measure.real, Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top P _), ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hmul_eq, hmul_eq, hreal_mul]

/-- Per-slice conditional dependence gap on $A \subseteq \mathcal{X}_1$,
$B \subseteq \mathcal{X}_2$, and label $y \in \mathrm{Bool}$:
$|P(A \times B \times \{y\}) - P(A \times \mathcal{X}_2 \times \{y\})
P(\mathcal{X}_1 \times B \times \{y\}) / P(\mathcal{X}_1 \times \mathcal{X}_2 \times \{y\})|$
(defaulting to `0` when the $y$-slice has zero measure). -/
noncomputable def condSliceGap (P : Measure (X₁ × X₂ × Bool)) (A : Set X₁) (B : Set X₂)
    (y : Bool) : ℝ :=
  let py := P.real (Set.univ ×ˢ Set.univ ×ˢ {y})
  if py = 0 then 0 else
    |P.real (A ×ˢ B ×ˢ {y}) -
      P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y}) / py|

lemma condSliceGap_def (P : Measure (X₁ × X₂ × Bool)) (A : Set X₁) (B : Set X₂) (y : Bool) :
    condSliceGap P A B y =
      let py := P.real (Set.univ ×ˢ Set.univ ×ˢ {y})
      if py = 0 then 0 else
        |P.real (A ×ˢ B ×ˢ {y}) -
          P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y}) / py| := rfl

/-- Nonnegativity of `condSliceGap`. -/
theorem condSliceGap_nonneg (P : Measure (X₁ × X₂ × Bool)) (A : Set X₁) (B : Set X₂)
    (y : Bool) :
    0 ≤ condSliceGap P A B y := by
  dsimp only [condSliceGap]
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- Slice-measure upper bound `condSliceGap P A B y ≤ P.real (Set.univ ×ˢ Set.univ ×ˢ {y})`
under any finite measure $P$. -/
theorem condSliceGap_le (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {A : Set X₁} {B : Set X₂} (hA : MeasurableSet A) (hB : MeasurableSet B) (y : Bool) :
    condSliceGap P A B y ≤ P.real (Set.univ ×ˢ Set.univ ×ˢ {y}) := by
  dsimp only [condSliceGap]
  set S : Set (X₁ × X₂ × Bool) := Set.univ ×ˢ Set.univ ×ˢ {y}
  set py := P.real S
  split_ifs with hpy
  · exact measureReal_nonneg
  · have hpy_pos : 0 < py := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpy)
    have hsub_le : ∀ {E : Set (X₁ × X₂ × Bool)}, E ⊆ S → MeasurableSet E → P.real E ≤ py := by
      intro E hES hEm
      have hs := measureReal_sdiff hES hEm (measure_ne_top P S)
      linarith [show (0 : ℝ) ≤ P.real (S \ E) from measureReal_nonneg]
    have hpAB_le : P.real (A ×ˢ B ×ˢ {y}) ≤ py :=
      hsub_le (Set.prod_mono (Set.subset_univ A) (Set.prod_mono (Set.subset_univ B) Subset.rfl))
        (hA.prod (hB.prod (MeasurableSet.singleton y)))
    have hpA_le : P.real (A ×ˢ Set.univ ×ˢ {y}) ≤ py :=
      hsub_le (Set.prod_mono (Set.subset_univ A) Subset.rfl)
        (hA.prod (MeasurableSet.univ.prod (MeasurableSet.singleton y)))
    have hpB_le : P.real (Set.univ ×ˢ B ×ˢ {y}) ≤ py :=
      hsub_le (Set.prod_mono Subset.rfl (Set.prod_mono (Set.subset_univ B) Subset.rfl))
        (MeasurableSet.univ.prod (hB.prod (MeasurableSet.singleton y)))
    have hprod_nonneg : 0 ≤ P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y}) / py :=
      div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) hpy_pos.le
    have hprod_le : P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y}) / py ≤ py := by
      rw [div_le_iff₀ hpy_pos]
      exact mul_le_mul hpA_le hpB_le measureReal_nonneg hpy_pos.le
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [show (0 : ℝ) ≤ P.real (A ×ˢ B ×ˢ {y}) from measureReal_nonneg]
    · linarith

private lemma measureReal_prod_compl_right (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {A : Set X₁} (hA : MeasurableSet A) {B : Set X₂} (hB : MeasurableSet B) (y : Bool) :
    P.real (A ×ˢ Bᶜ ×ˢ {y}) = P.real (A ×ˢ Set.univ ×ˢ {y}) - P.real (A ×ˢ B ×ˢ {y}) := by
  have hdisj : Disjoint (A ×ˢ B ×ˢ {y}) (A ×ˢ Bᶜ ×ˢ {y}) := by
    rw [Set.disjoint_left]; intro z h1 h2; exact h2.2.1 h1.2.1
  have hunion : (A ×ˢ B ×ˢ {y}) ∪ (A ×ˢ Bᶜ ×ˢ {y}) = A ×ˢ Set.univ ×ˢ {y} := by
    ext z; simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, true_and]; tauto
  have hmeas : MeasurableSet (A ×ˢ Bᶜ ×ˢ {y}) :=
    hA.prod (hB.compl.prod (MeasurableSet.singleton y))
  have hadd := measureReal_union hdisj hmeas (measure_ne_top P _) (measure_ne_top P _)
  rw [hunion] at hadd; linarith

private lemma measureReal_prod_compl_left (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {A : Set X₁} (hA : MeasurableSet A) {B : Set X₂} (hB : MeasurableSet B) (y : Bool) :
    P.real (Aᶜ ×ˢ B ×ˢ {y}) = P.real (Set.univ ×ˢ B ×ˢ {y}) - P.real (A ×ˢ B ×ˢ {y}) := by
  have hdisj : Disjoint (A ×ˢ B ×ˢ {y}) (Aᶜ ×ˢ B ×ˢ {y}) := by
    rw [Set.disjoint_left]; intro z h1 h2; exact h2.1 h1.1
  have hunion : (A ×ˢ B ×ˢ {y}) ∪ (Aᶜ ×ˢ B ×ˢ {y}) = Set.univ ×ˢ B ×ˢ {y} := by
    ext z; simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, true_and]; tauto
  have hmeas : MeasurableSet (Aᶜ ×ˢ B ×ˢ {y}) :=
    hA.compl.prod (hB.prod (MeasurableSet.singleton y))
  have hadd := measureReal_union hdisj hmeas (measure_ne_top P _) (measure_ne_top P _)
  rw [hunion] at hadd; linarith

/-- Complement invariance of `condSliceGap` in the second modality $B \mapsto B^c$. -/
theorem condSliceGap_compl_right (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {A : Set X₁} {B : Set X₂} (hA : MeasurableSet A) (hB : MeasurableSet B) (y : Bool) :
    condSliceGap P A Bᶜ y = condSliceGap P A B y := by
  dsimp only [condSliceGap]
  set py := P.real (Set.univ ×ˢ Set.univ ×ˢ {y})
  split_ifs with hpy
  · rfl
  · rw [measureReal_prod_compl_right P hA hB y,
      measureReal_prod_compl_right P MeasurableSet.univ hB y, ← abs_neg]
    congr 1
    have hdiv : P.real (A ×ˢ Set.univ ×ˢ {y}) * (py - P.real (Set.univ ×ˢ B ×ˢ {y})) / py =
        P.real (A ×ˢ Set.univ ×ˢ {y}) -
          P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y}) / py := by
      rw [mul_sub, sub_div, mul_div_cancel_right₀ _ hpy]
    rw [hdiv]; ring

/-- Complement invariance of `condSliceGap` in the first modality $A \mapsto A^c$. -/
theorem condSliceGap_compl_left (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {A : Set X₁} {B : Set X₂} (hA : MeasurableSet A) (hB : MeasurableSet B) (y : Bool) :
    condSliceGap P Aᶜ B y = condSliceGap P A B y := by
  dsimp only [condSliceGap]
  set py := P.real (Set.univ ×ˢ Set.univ ×ˢ {y})
  split_ifs with hpy
  · rfl
  · rw [measureReal_prod_compl_left P hA hB y,
      measureReal_prod_compl_left P hA MeasurableSet.univ y, ← abs_neg]
    congr 1
    have hdiv : (py - P.real (A ×ˢ Set.univ ×ˢ {y})) * P.real (Set.univ ×ˢ B ×ˢ {y}) / py =
        P.real (Set.univ ×ˢ B ×ˢ {y}) -
          P.real (A ×ˢ Set.univ ×ˢ {y}) * P.real (Set.univ ×ˢ B ×ˢ {y}) / py := by
      rw [sub_mul, sub_div, mul_div_cancel_left₀ _ hpy]
    rw [hdiv]; ring

/-- Vanishing of `condSliceGap P A B y` is equivalent to exact slice factorization
$P(A \times B \times \{y\}) P(\mathcal{X}_1 \times \mathcal{X}_2 \times \{y\}) =
P(A \times \mathcal{X}_2 \times \{y\}) P(\mathcal{X}_1 \times B \times \{y\})$. -/
theorem condSliceGap_eq_zero_iff (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {A : Set X₁} {B : Set X₂} (hA : MeasurableSet A) (hB : MeasurableSet B) (y : Bool) :
    condSliceGap P A B y = 0 ↔
      P (A ×ˢ B ×ˢ {y}) * P (Set.univ ×ˢ Set.univ ×ˢ {y}) =
        P (A ×ˢ Set.univ ×ˢ {y}) * P (Set.univ ×ˢ B ×ˢ {y}) := by
  dsimp only [condSliceGap]
  set S : Set (X₁ × X₂ × Bool) := Set.univ ×ˢ Set.univ ×ˢ {y}
  split_ifs with hpy
  · have hPS : P S = 0 := (measureReal_eq_zero_iff (measure_ne_top P S)).mp hpy
    have hsub0 : ∀ {E : Set (X₁ × X₂ × Bool)}, E ⊆ S → MeasurableSet E → P E = 0 := by
      intro E hES hEm
      have hs := measureReal_sdiff hES hEm (measure_ne_top P S)
      rw [hpy] at hs
      have hr : P.real E = 0 := by
        linarith [show (0 : ℝ) ≤ P.real (S \ E) from measureReal_nonneg,
          show (0 : ℝ) ≤ P.real E from measureReal_nonneg]
      exact (measureReal_eq_zero_iff (measure_ne_top P E)).mp hr
    have hPA : P (A ×ˢ Set.univ ×ˢ {y}) = 0 :=
      hsub0 (Set.prod_mono (Set.subset_univ A) Subset.rfl)
        (hA.prod (MeasurableSet.univ.prod (MeasurableSet.singleton y)))
    have hPB : P (Set.univ ×ˢ B ×ˢ {y}) = 0 :=
      hsub0 (Set.prod_mono Subset.rfl (Set.prod_mono (Set.subset_univ B) Subset.rfl))
        (MeasurableSet.univ.prod (hB.prod (MeasurableSet.singleton y)))
    simp [S, hPS, hPA, hPB]
  · simp only [abs_eq_zero, sub_eq_zero, eq_div_iff hpy]
    have hne1 : P (A ×ˢ B ×ˢ {y}) * P S ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)
    have hne2 : P (A ×ˢ Set.univ ×ˢ {y}) * P (Set.univ ×ˢ B ×ˢ {y}) ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)
    rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul]
    rfl

/-- Total conditional-dependence defect $\sup_{A, B} (\mathrm{gap}(A, B, \mathrm{true}) +
\mathrm{gap}(A, B, \mathrm{false}))$ over measurable view rectangles $A \times B$. -/
noncomputable def condDepDefect (P : Measure (X₁ × X₂ × Bool)) : ℝ :=
  sSup { r : ℝ | ∃ (A : Set X₁) (B : Set X₂), MeasurableSet A ∧ MeasurableSet B ∧
    r = condSliceGap P A B true + condSliceGap P A B false }

lemma condDepDefect_def (P : Measure (X₁ × X₂ × Bool)) :
    condDepDefect P =
      sSup { r : ℝ | ∃ (A : Set X₁) (B : Set X₂), MeasurableSet A ∧ MeasurableSet B ∧
        r = condSliceGap P A B true + condSliceGap P A B false } := rfl

/-- Normalized conditional-independence strength $\mathrm{indep}(P) = 1 - \mathrm{defect}(P)
\in [0, 1]$, attaining `1` if and only if the two views are conditionally independent given
$Y$. -/
noncomputable def condIndepStrength (P : Measure (X₁ × X₂ × Bool)) : ℝ :=
  1 - condDepDefect P

lemma condIndepStrength_def (P : Measure (X₁ × X₂ × Bool)) :
    condIndepStrength P = 1 - condDepDefect P := rfl

private lemma bddAbove_condDepDefect_set (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P] :
    BddAbove { r : ℝ | ∃ (A : Set X₁) (B : Set X₂), MeasurableSet A ∧ MeasurableSet B ∧
      r = condSliceGap P A B true + condSliceGap P A B false } := by
  refine ⟨P.real (Set.univ ×ˢ Set.univ ×ˢ {true}) +
    P.real (Set.univ ×ˢ Set.univ ×ˢ {false}), ?_⟩
  rintro r ⟨A, B, hA, hB, rfl⟩
  exact add_le_add (condSliceGap_le P hA hB true) (condSliceGap_le P hA hB false)

private lemma zero_mem_condDepDefect_set (P : Measure (X₁ × X₂ × Bool)) :
    (0 : ℝ) ∈ { r : ℝ | ∃ (A : Set X₁) (B : Set X₂), MeasurableSet A ∧ MeasurableSet B ∧
      r = condSliceGap P A B true + condSliceGap P A B false } := by
  refine ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, ?_⟩
  have hemp : ∀ y : Bool, condSliceGap P (∅ : Set X₁) (∅ : Set X₂) y = 0 := by
    intro y; dsimp only [condSliceGap]; split_ifs <;> simp
  rw [hemp true, hemp false, add_zero]

/-- For every measurable rectangle $A \times B$, the sum of the `true` and `false` slice gaps is
bounded above by `condDepDefect P`. -/
theorem condSliceGap_add_le_condDepDefect (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P]
    {A : Set X₁} {B : Set X₂} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    condSliceGap P A B true + condSliceGap P A B false ≤ condDepDefect P :=
  le_csSup (bddAbove_condDepDefect_set P) ⟨A, B, hA, hB, rfl⟩

/-- Nonnegativity of `condDepDefect P` for any finite measure $P$. -/
theorem condDepDefect_nonneg (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P] :
    0 ≤ condDepDefect P :=
  le_csSup (bddAbove_condDepDefect_set P) (zero_mem_condDepDefect_set P)

private lemma measureReal_labelSlice_add (P : Measure (X₁ × X₂ × Bool))
    [IsProbabilityMeasure P] :
    P.real (Set.univ ×ˢ Set.univ ×ˢ {true}) + P.real (Set.univ ×ˢ Set.univ ×ˢ {false}) = 1 := by
  have hdisj : Disjoint ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ ({true} : Set Bool))
      ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ ({false} : Set Bool)) := by
    rw [Set.disjoint_left]; intro z h1 h2
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  have hunion : ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ ({true} : Set Bool)) ∪
      ((Set.univ : Set X₁) ×ˢ (Set.univ : Set X₂) ×ˢ ({false} : Set Bool)) = Set.univ := by
    ext z; cases hz : z.2.2 <;> simp [hz]
  rw [← measureReal_union hdisj (measurableSet_labelSlice false), hunion, probReal_univ]

/-- Unit upper bound `condDepDefect P ≤ 1` for any probability measure $P$. -/
theorem condDepDefect_le_one (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] :
    condDepDefect P ≤ 1 := by
  refine csSup_le ⟨0, zero_mem_condDepDefect_set P⟩ ?_
  rintro r ⟨A, B, hA, hB, rfl⟩
  linarith [condSliceGap_le P hA hB true, condSliceGap_le P hA hB false,
    measureReal_labelSlice_add P]

/-- Nonnegativity of `condIndepStrength P` for any probability measure $P$. -/
theorem condIndepStrength_nonneg (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] :
    0 ≤ condIndepStrength P :=
  sub_nonneg.mpr (condDepDefect_le_one P)

/-- Unit upper bound `condIndepStrength P ≤ 1` for any probability measure $P$. -/
theorem condIndepStrength_le_one (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] :
    condIndepStrength P ≤ 1 :=
  sub_le_self 1 (condDepDefect_nonneg P)

/-- Vanishing of `condDepDefect P` characterizes `AreViewsCondIndep P` under any finite
measure $P$. -/
theorem condDepDefect_eq_zero_iff (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P] :
    condDepDefect P = 0 ↔ AreViewsCondIndep P := by
  refine ⟨fun h0 ↦ areViewsCondIndep_iff.mpr fun A B hA hB y ↦ ?_, fun hIndep ↦ ?_⟩
  · have hsum : condSliceGap P A B true + condSliceGap P A B false ≤ 0 :=
      (condSliceGap_add_le_condDepDefect P hA hB).trans_eq h0
    have ht0 : condSliceGap P A B true = 0 := by
      linarith [condSliceGap_nonneg P A B true, condSliceGap_nonneg P A B false]
    have hf0 : condSliceGap P A B false = 0 := by
      linarith [condSliceGap_nonneg P A B true, condSliceGap_nonneg P A B false]
    cases y
    · exact (condSliceGap_eq_zero_iff P hA hB false).mp hf0
    · exact (condSliceGap_eq_zero_iff P hA hB true).mp ht0
  · refine le_antisymm ?_ (condDepDefect_nonneg P)
    refine csSup_le ⟨0, zero_mem_condDepDefect_set P⟩ ?_
    rintro r ⟨A, B, hA, hB, rfl⟩
    have ht0 : condSliceGap P A B true = 0 :=
      (condSliceGap_eq_zero_iff P hA hB true).mpr (areViewsCondIndep_iff.mp hIndep A B hA hB true)
    have hf0 : condSliceGap P A B false = 0 :=
      (condSliceGap_eq_zero_iff P hA hB false).mpr
        (areViewsCondIndep_iff.mp hIndep A B hA hB false)
    rw [ht0, hf0, add_zero]

/-- Unit conditional-independence strength `condIndepStrength P = 1` characterizes
`AreViewsCondIndep P` under any finite measure $P$. -/
theorem condIndepStrength_eq_one_iff (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P] :
    condIndepStrength P = 1 ↔ AreViewsCondIndep P := by
  rw [condIndepStrength_def, sub_eq_self, condDepDefect_eq_zero_iff]

end ConditionalIndependence

/-! ### 3. Initial Classifier Quality and Pseudo-Label Reliability -/

section ClassifierQualityAndReliability
variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]

/-- Better-than-random initial classifier quality with margin $\delta_0 > 0$:
$R_{0\text{–}1}(h) < \frac{1}{2} - \delta_0$. -/
def HasBetterThanRandomError (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool)
    (δ₀ : ℝ) : Prop :=
  0 < δ₀ ∧ trueError P h < 1 / 2 - δ₀

lemma hasBetterThanRandomError_def (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool)
    (δ₀ : ℝ) :
    HasBetterThanRandomError P h δ₀ = (0 < δ₀ ∧ trueError P h < 1 / 2 - δ₀) := rfl

@[simp, grind =]
theorem hasBetterThanRandomError_iff {P : Measure (X₁ × X₂ × Bool)} {h : X₁ × X₂ → Bool}
    {δ₀ : ℝ} :
    HasBetterThanRandomError P h δ₀ ↔ 0 < δ₀ ∧ trueError P h < 1 / 2 - δ₀ := Iff.rfl

/-- Class-conditional error rate bound with margin $0 \le \delta_0 \le \frac{1}{2}$: for each
Boolean class $y$, $P(h(X_1, X_2) \neq Y \land Y = y) \le (\frac{1}{2} - \delta_0) P(Y = y)$. -/
def HasClassCondErrorBound (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool)
    (δ₀ : ℝ) : Prop :=
  0 ≤ δ₀ ∧ δ₀ ≤ 1 / 2 ∧
    ∀ y : Bool, P.real {z : X₁ × X₂ × Bool | h (z.1, z.2.1) ≠ z.2.2 ∧ z.2.2 = y} ≤
      (1 / 2 - δ₀) * P.real {z : X₁ × X₂ × Bool | z.2.2 = y}

lemma hasClassCondErrorBound_def (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool)
    (δ₀ : ℝ) :
    HasClassCondErrorBound P h δ₀ =
      (0 ≤ δ₀ ∧ δ₀ ≤ 1 / 2 ∧
        ∀ y : Bool, P.real {z : X₁ × X₂ × Bool | h (z.1, z.2.1) ≠ z.2.2 ∧ z.2.2 = y} ≤
          (1 / 2 - δ₀) * P.real {z : X₁ × X₂ × Bool | z.2.2 = y}) := rfl

@[simp, grind =]
theorem hasClassCondErrorBound_iff {P : Measure (X₁ × X₂ × Bool)} {h : X₁ × X₂ → Bool}
    {δ₀ : ℝ} :
    HasClassCondErrorBound P h δ₀ ↔
      0 ≤ δ₀ ∧ δ₀ ≤ 1 / 2 ∧
        ∀ y : Bool, P.real {z : X₁ × X₂ × Bool | h (z.1, z.2.1) ≠ z.2.2 ∧ z.2.2 = y} ≤
          (1 / 2 - δ₀) * P.real {z : X₁ × X₂ × Bool | z.2.2 = y} := Iff.rfl

/-- Under a probability measure $P$, a class-conditional error bound with margin $\delta_0$ on a
measurable classifier $h$ implies `trueError P h ≤ 1 / 2 - δ₀`. -/
theorem HasClassCondErrorBound.trueError_le {P : Measure (X₁ × X₂ × Bool)}
    [IsProbabilityMeasure P] {h : X₁ × X₂ → Bool} {δ₀ : ℝ}
    (hc : HasClassCondErrorBound P h δ₀) (hh : Measurable h) :
    trueError P h ≤ 1 / 2 - δ₀ := by
  rw [trueError_eq_measureReal P hh]
  let Etrue : Set (X₁ × X₂ × Bool) := {z | h (z.1, z.2.1) ≠ z.2.2 ∧ z.2.2 = true}
  let Efalse : Set (X₁ × X₂ × Bool) := {z | h (z.1, z.2.1) ≠ z.2.2 ∧ z.2.2 = false}
  have hunionE : errorEvent h = Etrue ∪ Efalse := by
    ext z; rw [mem_errorEvent_iff]; cases hz : z.2.2 <;> simp [Etrue, Efalse, hz]
  have hdisjE : Disjoint Etrue Efalse := by
    rw [Set.disjoint_left]; intro z h1 h2; exact Bool.noConfusion (h1.2.symm.trans h2.2)
  have hmeasEfalse : MeasurableSet Efalse :=
    (measurableSet_errorEvent hh).inter (measurable_labelProj (MeasurableSet.singleton false))
  rw [hunionE, measureReal_union hdisjE hmeasEfalse]
  let Ytrue : Set (X₁ × X₂ × Bool) := {z | z.2.2 = true}
  let Yfalse : Set (X₁ × X₂ × Bool) := {z | z.2.2 = false}
  have hunionY : Ytrue ∪ Yfalse = Set.univ := by
    ext z; cases hz : z.2.2 <;> simp [Ytrue, Yfalse, hz]
  have hdisjY : Disjoint Ytrue Yfalse := by
    rw [Set.disjoint_left]; intro z h1 h2; exact Bool.noConfusion (h1.symm.trans h2)
  have hsumY : P.real Ytrue + P.real Yfalse = 1 := by
    rw [← measureReal_union hdisjY (measurable_labelProj (MeasurableSet.singleton false)),
      hunionY, probReal_univ]
  have hsum_le : P.real Etrue + P.real Efalse ≤
      (1 / 2 - δ₀) * (P.real Ytrue + P.real Yfalse) := by
    linarith [hc.2.2 true, hc.2.2 false]
  rwa [hsumY, mul_one] at hsum_le

/-- Pseudo-label reliability on a selection region $S \subseteq \mathcal{X}_1 \times
\mathcal{X}_2$ with error tolerance $\eta \ge 0$:
$P(h(X_1, X_2) \neq Y \land (X_1, X_2) \in S) \le \eta \, P((X_1, X_2) \in S)$. -/
def HasReliablePseudoLabels (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool)
    (S : Set (X₁ × X₂)) (η : ℝ) : Prop :=
  0 ≤ η ∧
    P.real {z : X₁ × X₂ × Bool | h (z.1, z.2.1) ≠ z.2.2 ∧ (z.1, z.2.1) ∈ S} ≤
      η * P.real {z : X₁ × X₂ × Bool | (z.1, z.2.1) ∈ S}

lemma hasReliablePseudoLabels_def (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool)
    (S : Set (X₁ × X₂)) (η : ℝ) :
    HasReliablePseudoLabels P h S η =
      (0 ≤ η ∧
        P.real {z : X₁ × X₂ × Bool | h (z.1, z.2.1) ≠ z.2.2 ∧ (z.1, z.2.1) ∈ S} ≤
          η * P.real {z : X₁ × X₂ × Bool | (z.1, z.2.1) ∈ S}) := rfl

@[simp, grind =]
theorem hasReliablePseudoLabels_iff {P : Measure (X₁ × X₂ × Bool)} {h : X₁ × X₂ → Bool}
    {S : Set (X₁ × X₂)} {η : ℝ} :
    HasReliablePseudoLabels P h S η ↔
      0 ≤ η ∧
        P.real {z : X₁ × X₂ × Bool | h (z.1, z.2.1) ≠ z.2.2 ∧ (z.1, z.2.1) ∈ S} ≤
          η * P.real {z : X₁ × X₂ × Bool | (z.1, z.2.1) ∈ S} := Iff.rfl

end ClassifierQualityAndReliability

/-! ### 4. Bounded Hypothesis Complexity, Bounded Loss, and VC Error-Event Transfer -/

section ComplexityAndErrorEvents

/-- Family of positive decision regions $\{x_1 \in \mathcal{X}_1 \mid h_1(x_1) = \mathrm{true}\}$
induced by a first-view hypothesis class $\mathcal{H}_1$. -/
def viewOneSubsets {X₁ : Type*} (ℋ₁ : Set (X₁ → Bool)) : Set (Set X₁) :=
  { S : Set X₁ | ∃ h₁ ∈ ℋ₁, S = {x₁ | h₁ x₁ = true} }

lemma viewOneSubsets_def {X₁ : Type*} (ℋ₁ : Set (X₁ → Bool)) :
    viewOneSubsets ℋ₁ = { S : Set X₁ | ∃ h₁ ∈ ℋ₁, S = {x₁ | h₁ x₁ = true} } := rfl

@[simp, grind =]
theorem mem_viewOneSubsets_iff {X₁ : Type*} {ℋ₁ : Set (X₁ → Bool)} {S : Set X₁} :
    S ∈ viewOneSubsets ℋ₁ ↔ ∃ h₁ ∈ ℋ₁, S = {x₁ | h₁ x₁ = true} := Iff.rfl

/-- Family of positive decision regions $\{x_2 \in \mathcal{X}_2 \mid h_2(x_2) = \mathrm{true}\}$
induced by a second-view hypothesis class $\mathcal{H}_2$. -/
def viewTwoSubsets {X₂ : Type*} (ℋ₂ : Set (X₂ → Bool)) : Set (Set X₂) :=
  { S : Set X₂ | ∃ h₂ ∈ ℋ₂, S = {x₂ | h₂ x₂ = true} }

lemma viewTwoSubsets_def {X₂ : Type*} (ℋ₂ : Set (X₂ → Bool)) :
    viewTwoSubsets ℋ₂ = { S : Set X₂ | ∃ h₂ ∈ ℋ₂, S = {x₂ | h₂ x₂ = true} } := rfl

@[simp, grind =]
theorem mem_viewTwoSubsets_iff {X₂ : Type*} {ℋ₂ : Set (X₂ → Bool)} {S : Set X₂} :
    S ∈ viewTwoSubsets ℋ₂ ↔ ∃ h₂ ∈ ℋ₂, S = {x₂ | h₂ x₂ = true} := Iff.rfl

/-- Family of positive decision regions $\{u \in \mathcal{X}_1 \times \mathcal{X}_2 \mid
h(u) = \mathrm{true}\}$ induced by a joint hypothesis class $\mathcal{H}$. -/
def jointSubsets {X₁ X₂ : Type*} (ℋ : Set (X₁ × X₂ → Bool)) : Set (Set (X₁ × X₂)) :=
  { S : Set (X₁ × X₂) | ∃ h ∈ ℋ, S = {u | h u = true} }

lemma jointSubsets_def {X₁ X₂ : Type*} (ℋ : Set (X₁ × X₂ → Bool)) :
    jointSubsets ℋ = { S : Set (X₁ × X₂) | ∃ h ∈ ℋ, S = {u | h u = true} } := rfl

@[simp, grind =]
theorem mem_jointSubsets_iff {X₁ X₂ : Type*} {ℋ : Set (X₁ × X₂ → Bool)}
    {S : Set (X₁ × X₂)} :
    S ∈ jointSubsets ℋ ↔ ∃ h ∈ ℋ, S = {u | h u = true} := Iff.rfl

/-- Bounded Vapnik–Chervonenkis dimension $d_{\mathrm{VC}}(\mathcal{H}) \le d$ for a joint
binary classifier class $\mathcal{H} \subseteq (\mathcal{X}_1 \times \mathcal{X}_2 \to
\mathrm{Bool})$. -/
def HasBoundedVCDim {X₁ X₂ : Type*} (ℋ : Set (X₁ × X₂ → Bool)) (d : ℕ) : Prop :=
  HasVCDimLe (jointSubsets ℋ) d

lemma hasBoundedVCDim_def {X₁ X₂ : Type*} (ℋ : Set (X₁ × X₂ → Bool)) (d : ℕ) :
    HasBoundedVCDim ℋ d = HasVCDimLe (jointSubsets ℋ) d := rfl

@[simp, grind =]
theorem hasBoundedVCDim_iff {X₁ X₂ : Type*} {ℋ : Set (X₁ × X₂ → Bool)} {d : ℕ} :
    HasBoundedVCDim ℋ d ↔ HasVCDimLe (jointSubsets ℋ) d := Iff.rfl

/-- Nonnegative bounded loss predicate: $0 \le M$ and $0 \le \ell(\hat{y}, y) \le M$ for all
Boolean predictions $\hat{y}$ and true labels $y$. -/
def IsBoundedLoss (ℓ : Bool → Bool → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ yHat y, 0 ≤ ℓ yHat y ∧ ℓ yHat y ≤ M

lemma isBoundedLoss_def (ℓ : Bool → Bool → ℝ) (M : ℝ) :
    IsBoundedLoss ℓ M = (0 ≤ M ∧ ∀ yHat y, 0 ≤ ℓ yHat y ∧ ℓ yHat y ≤ M) := rfl

@[simp, grind =]
theorem isBoundedLoss_iff {ℓ : Bool → Bool → ℝ} {M : ℝ} :
    IsBoundedLoss ℓ M ↔ 0 ≤ M ∧ ∀ yHat y, 0 ≤ ℓ yHat y ∧ ℓ yHat y ≤ M := Iff.rfl

/-- The binary 0–1 loss `zeroOneLoss` is bounded with constant `1`. -/
theorem isBoundedLoss_zeroOneLoss : IsBoundedLoss zeroOneLoss 1 :=
  ⟨zero_le_one, fun yHat y ↦ ⟨zeroOneLoss_nonneg yHat y, zeroOneLoss_le_one yHat y⟩⟩

/-- Family of 0–1 misclassification events $\{\mathrm{errorEvent}(h) : h \in \mathcal{H}\}$
associated with a joint hypothesis class $\mathcal{H}$. -/
def errorEventClass {X₁ X₂ : Type*} (ℋ : Set (X₁ × X₂ → Bool)) :
    Set (Set (X₁ × X₂ × Bool)) :=
  { E | ∃ h ∈ ℋ, E = errorEvent h }

lemma errorEventClass_def {X₁ X₂ : Type*} (ℋ : Set (X₁ × X₂ → Bool)) :
    errorEventClass ℋ = { E | ∃ h ∈ ℋ, E = errorEvent h } := rfl

@[simp, grind =]
theorem mem_errorEventClass_iff {X₁ X₂ : Type*} {ℋ : Set (X₁ × X₂ → Bool)}
    {E : Set (X₁ × X₂ × Bool)} :
    E ∈ errorEventClass ℋ ↔ ∃ h ∈ ℋ, E = errorEvent h := Iff.rfl

/-- VC-dimension preservation under passing from a joint classifier class $\mathcal{H}$ to its
0–1 error-event class `errorEventClass ℋ`. -/
theorem hasVCDimLe_errorEventClass {X₁ X₂ : Type*} {ℋ : Set (X₁ × X₂ → Bool)} {d : ℕ}
    (hvc : HasBoundedVCDim ℋ d) :
    HasVCDimLe (errorEventClass ℋ) d := by
  classical
  rw [hasVCDimLe_iff]
  intro S hcard hshat
  have hinj : Set.InjOn (inputProj : X₁ × X₂ × Bool → X₁ × X₂) (S : Set (X₁ × X₂ × Bool)) := by
    intro z₁ hz₁ z₂ hz₂ hproj
    by_contra hne
    have hT : ({z₁, z₂} : Set (X₁ × X₂ × Bool)) ⊆ (S : Set (X₁ × X₂ × Bool)) := by
      intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hz2
      · exact Finset.mem_coe.mp hz₁
      · rw [Set.mem_singleton_iff.mp hz2]; exact Finset.mem_coe.mp hz₂
    obtain ⟨E, hE, hSE⟩ := hshat hT
    obtain ⟨h, _, rfl⟩ := mem_errorEventClass_iff.mp hE
    have hz1_err := ((Set.mem_inter_iff z₁ _ _).mp (hSE.symm ▸ Set.mem_insert z₁ {z₂})).2
    have hz2_err :=
      ((Set.mem_inter_iff z₂ _ _).mp (hSE.symm ▸ Set.mem_insert_of_mem z₁ rfl)).2
    rw [mem_errorEvent_iff] at hz1_err hz2_err
    have hproj' : (z₁.1, z₁.2.1) = (z₂.1, z₂.2.1) := by simpa [inputProj_apply] using hproj
    rw [hproj'] at hz1_err
    have hy : z₁.2.2 = z₂.2.2 := by
      cases hb1 : z₁.2.2 <;> cases hb2 : z₂.2.2 <;>
        cases hb : h (z₂.1, z₂.2.1) <;> simp_all
    exact hne (Prod.ext (Prod.ext_iff.mp hproj').1 (Prod.ext (Prod.ext_iff.mp hproj').2 hy))
  let S' : Finset (X₁ × X₂) := S.image inputProj
  have hcard' : S'.card = d + 1 := (Finset.card_image_of_injOn hinj).trans hcard
  have hshat' : ShattersSet (jointSubsets ℋ) (S' : Set (X₁ × X₂)) := by
    intro U hU
    let T : Set (X₁ × X₂ × Bool) :=
      {z : X₁ × X₂ × Bool | z ∈ (S : Set (X₁ × X₂ × Bool)) ∧
        ((inputProj z ∈ U) ↔ (z.2.2 = false))}
    have hT : T ⊆ (S : Set (X₁ × X₂ × Bool)) := fun z hz ↦ hz.1
    obtain ⟨E, hE, hSE⟩ := hshat hT
    obtain ⟨h, hh, rfl⟩ := mem_errorEventClass_iff.mp hE
    refine ⟨{u | h u = true}, mem_jointSubsets_iff.mpr ⟨h, hh, rfl⟩, Subset.antisymm ?_ ?_⟩
    · rintro u ⟨huS', huC⟩
      obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp huS')
      have hu_true : h (z.1, z.2.1) = true := by simpa [inputProj_apply] using huC
      have hz_err_iff : z ∈ errorEvent h ↔ z.2.2 = false := by
        rw [mem_errorEvent_iff, hu_true]
        cases z.2.2 <;> decide
      have hzT_iff : z ∈ T ↔ z.2.2 = false := by
        have hmem : z ∈ (S : Set (X₁ × X₂ × Bool)) ∩ errorEvent h ↔ z ∈ errorEvent h :=
          (Set.mem_inter_iff z _ _).trans (and_iff_right (Finset.mem_coe.mp hzS))
        rw [← hSE, hmem, hz_err_iff]
      have hiff : (inputProj z ∈ U ↔ z.2.2 = false) ↔ z.2.2 = false := by
        simpa [T, Finset.mem_coe.mp hzS] using hzT_iff
      cases hz2 : z.2.2 <;> simp_all
    · intro u huU
      obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hU huU))
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem inputProj hzS), ?_⟩
      have huU' : (z.1, z.2.1) ∈ U := by simpa [inputProj_apply] using huU
      have hz_iff : z ∈ T ↔ z.2.2 = false := by
        simp [T, Finset.mem_coe.mp hzS, inputProj_apply, huU']
      have hz_err_iff : z ∈ errorEvent h ↔ z.2.2 = false := by
        have hmem : z ∈ (S : Set (X₁ × X₂ × Bool)) ∩ errorEvent h ↔ z ∈ errorEvent h :=
          (Set.mem_inter_iff z _ _).trans (and_iff_right (Finset.mem_coe.mp hzS))
        rw [← hmem, hSE, hz_iff]
      rw [mem_errorEvent_iff] at hz_err_iff
      change h (inputProj z) = true
      rw [inputProj_apply]
      cases hz2 : z.2.2 <;> cases hh2 : h (z.1, z.2.1) <;> simp_all
  exact (hasBoundedVCDim_iff.mp hvc) S' hcard' hshat'

/-- Countability transfers from a joint classifier class $\mathcal{H}$ to its 0–1 error-event
class `errorEventClass ℋ`. -/
theorem countable_errorEventClass {X₁ X₂ : Type*} {ℋ : Set (X₁ × X₂ → Bool)}
    (hcount : ℋ.Countable) :
    (errorEventClass ℋ).Countable := by
  have heq : errorEventClass ℋ = errorEvent '' ℋ := by
    ext E; simp [mem_errorEventClass_iff, eq_comm]
  rw [heq]
  exact hcount.image errorEvent

/-- Lifting of a first-view hypothesis class $\mathcal{H}_1 \subseteq (\mathcal{X}_1 \to
\mathrm{Bool})$ to joint classifiers $(x_1, x_2) \mapsto h_1(x_1)$. -/
def viewOneJointClass {X₁ X₂ : Type*} (ℋ₁ : Set (X₁ → Bool)) : Set (X₁ × X₂ → Bool) :=
  { h | ∃ h₁ ∈ ℋ₁, h = fun u ↦ h₁ u.1 }

lemma viewOneJointClass_def {X₁ X₂ : Type*} (ℋ₁ : Set (X₁ → Bool)) :
    viewOneJointClass (X₂ := X₂) ℋ₁ = { h | ∃ h₁ ∈ ℋ₁, h = fun u ↦ h₁ u.1 } := rfl

@[simp, grind =]
theorem mem_viewOneJointClass_iff {X₁ X₂ : Type*} {ℋ₁ : Set (X₁ → Bool)}
    {h : X₁ × X₂ → Bool} :
    h ∈ (viewOneJointClass ℋ₁ : Set (X₁ × X₂ → Bool)) ↔
      ∃ h₁ ∈ ℋ₁, h = fun u ↦ h₁ u.1 := Iff.rfl

/-- Lifting a first-view hypothesis class $\mathcal{H}_1$ to `viewOneJointClass ℋ₁` preserves the
VC-dimension upper bound $d_1$. -/
theorem hasBoundedVCDim_viewOneJointClass {X₁ X₂ : Type*} {ℋ₁ : Set (X₁ → Bool)} {d₁ : ℕ}
    (hvc : HasVCDimLe (viewOneSubsets ℋ₁) d₁) :
    HasBoundedVCDim (viewOneJointClass ℋ₁ : Set (X₁ × X₂ → Bool)) d₁ := by
  classical
  rw [hasBoundedVCDim_iff, hasVCDimLe_iff]
  intro S hcard hshat
  have hinj : Set.InjOn (Prod.fst : X₁ × X₂ → X₁) (S : Set (X₁ × X₂)) := by
    intro u₁ hu₁ u₂ hu₂ hfst
    by_contra hne
    have hT : ({u₁} : Set (X₁ × X₂)) ⊆ (S : Set (X₁ × X₂)) :=
      Set.singleton_subset_iff.mpr (Finset.mem_coe.mp hu₁)
    obtain ⟨C, hC, hSC⟩ := hshat hT
    obtain ⟨h, hh, rfl⟩ := mem_jointSubsets_iff.mp hC
    obtain ⟨h₁, _, rfl⟩ := mem_viewOneJointClass_iff.mp hh
    have hu1_mem : h₁ u₁.1 = true :=
      ((Set.mem_inter_iff u₁ _ _).mp (hSC.symm ▸ Set.mem_singleton u₁)).2
    have hu2_mem : u₂ ∈ (S : Set (X₁ × X₂)) ∩ {u | h₁ u.1 = true} :=
      ⟨Finset.mem_coe.mp hu₂, by simpa [hfst] using hu1_mem⟩
    rw [hSC, Set.mem_singleton_iff] at hu2_mem
    exact hne hu2_mem.symm
  let S₁ : Finset X₁ := S.image Prod.fst
  have hcard₁ : S₁.card = d₁ + 1 := (Finset.card_image_of_injOn hinj).trans hcard
  have hshat₁ : ShattersSet (viewOneSubsets ℋ₁) (S₁ : Set X₁) := by
    intro T₁ hT₁
    let T : Set (X₁ × X₂) := {u | u ∈ (S : Set (X₁ × X₂)) ∧ u.1 ∈ T₁}
    have hT : T ⊆ (S : Set (X₁ × X₂)) := fun _ hu ↦ hu.1
    obtain ⟨C, hC, hSC⟩ := hshat hT
    obtain ⟨h, hh, rfl⟩ := mem_jointSubsets_iff.mp hC
    obtain ⟨h₁, hh₁, rfl⟩ := mem_viewOneJointClass_iff.mp hh
    refine ⟨{x₁ | h₁ x₁ = true}, mem_viewOneSubsets_iff.mpr ⟨h₁, hh₁, rfl⟩,
      Subset.antisymm ?_ ?_⟩
    · rintro x₁ ⟨hxS₁, hxC₁⟩
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS₁)
      have hu_mem : u ∈ (S : Set (X₁ × X₂)) ∩ {u | h₁ u.1 = true} :=
        ⟨Finset.mem_coe.mp huS, hxC₁⟩
      rw [hSC] at hu_mem; exact hu_mem.2
    · intro x₁ hxT₁
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT₁ hxT₁))
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst huS), ?_⟩
      have huT : u ∈ T := ⟨Finset.mem_coe.mp huS, hxT₁⟩
      rw [← hSC] at huT; exact huT.2
  exact hvc S₁ hcard₁ hshat₁

/-- Countability transfers from $\mathcal{H}_1$ to `viewOneJointClass ℋ₁`. -/
theorem countable_viewOneJointClass {X₁ X₂ : Type*} {ℋ₁ : Set (X₁ → Bool)}
    (hcount : ℋ₁.Countable) :
    (viewOneJointClass ℋ₁ : Set (X₁ × X₂ → Bool)).Countable := by
  have heq : (viewOneJointClass ℋ₁ : Set (X₁ × X₂ → Bool)) =
      (fun h₁ (u : X₁ × X₂) ↦ h₁ u.1) '' ℋ₁ := by
    ext h; simp [mem_viewOneJointClass_iff, eq_comm]
  rw [heq]; exact hcount.image _

end ComplexityAndErrorEvents

end Papers.arxiv_2510_07509
