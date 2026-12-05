module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Cao, Nianyu Yi, "A linear,
   unconditionally stable, second order decoupled method for the Ericksen-Leslie model with SAV
   approach", arXiv:2503.19424, https://arxiv.org/abs/2503.19424. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19424.PCSAVDecoupled
public import Papers.arxiv_2503_19424.PCSAVECTScheme

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Two-Dimensional Rectangular Gauss–Green Domains, Numerical Examples, and Joint Non-Vacuity

This module constructs a genuine two-dimensional open-rectangle Gauss–Green boundary bundle
`rectGaussGreenBundle2` on $\Omega = (a_0, b_0) \times (a_1, b_1) \subset \mathbb{R}^2$ and
proves `MeasureTheory.IsGaussGreenBoundaryDomain` for it, covering the computational domains
$[0,1]^2$ and $[-1,1]^2$ of Section 4 (`Examples 4.1–4.3`). It also formalizes the exact fields
and initial data of Examples 4.1–4.3 and
establishes joint non-vacuity witnesses for the continuous Ericksen–Leslie systems, the first-step
Euler scheme, the coupled and decoupled PCSAV schemes (`Scheme 2.1`), and the coupled and decoupled
PCSAV-ECT schemes (`Scheme 3.1`) on genuine nontrivial unit-director configurations on both
$[0,1]^2 \subset \mathbb{R}^2$ and $B_1(0) \subset \mathbb{R}^3$.

## Main declarations

- `Papers.arxiv_2503_19424.rect2`, `Papers.arxiv_2503_19424.closedRect2`,
  `Papers.arxiv_2503_19424.rectGaussGreenBundle2`,
  `Papers.arxiv_2503_19424.isGaussGreenBoundaryDomain_rect2`:
  two-dimensional open rectangle $(a_0, b_0) \times (a_1, b_1)$ equipped with 1D perimeter
  Lebesgue measure and outward unit normal satisfying `MeasureTheory.IsGaussGreenBoundaryDomain`.
- `Papers.arxiv_2503_19424.example41Director`, `Papers.arxiv_2503_19424.example41Velocity`,
  `Papers.arxiv_2503_19424.example41Pressure`,
  `Papers.arxiv_2503_19424.example41Director_norm_eq_one`,
  `Papers.arxiv_2503_19424.example41Velocity_div_eq_zero`,
  `Papers.arxiv_2503_19424.example41Velocity_boundary_eq_zero`,
  `Papers.arxiv_2503_19424.example41Pressure_integral_eq_zero`:
  exact analytical fields and structural properties of `Example 4.1`.
- `Papers.arxiv_2503_19424.example42InitDirector`,
  `Papers.arxiv_2503_19424.example42InitDirector_norm_eq_one`,
  `Papers.arxiv_2503_19424.example43InitDirector`,
  `Papers.arxiv_2503_19424.example43InitDirector_norm_lt_one`:
  initial director fields of `Example 4.2` and `Example 4.3`.
- `Papers.arxiv_2503_19424.pcsavStep_nonvacuous_rect2`,
  `Papers.arxiv_2503_19424.pcsavStep_nonvacuous_ball3`,
  `Papers.arxiv_2503_19424.pcsavDecoupledStep_nonvacuous_rect2`,
  `Papers.arxiv_2503_19424.pcsavECTStep_nonvacuous_ball3`,
  `Papers.arxiv_2503_19424.pcsavECTDecoupledStep_nonvacuous_rect2`,
  `Papers.arxiv_2503_19424.continuousEricksenLeslie_nonvacuous_rect2`:
  joint non-vacuity witnesses on genuine domains and unit-director fields.

## Source correspondence

- `review1_SAVFEM4NLCF.tex` (`arXiv:2503.19424`), Sections 2–4:
  - Example 4.1 (`\label{621}`, lines 840–849): `example41Director`, `example41Velocity`,
    `example41Pressure`, and verification lemmas.
  - Example 4.2 (`\label{62}`, lines 944–951): `example42InitDirector`,
    `example42InitDirector_norm_eq_one`.
  - Example 4.3 (`\label{63}`, lines 1132–1139): `example43InitDirector`,
    `example43InitDirector_norm_lt_one`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_19424

open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace Topology

section RectangleGaussGreen2

/-- Open two-dimensional rectangle $(a_0, b_0) \times (a_1, b_1) \subset \mathbb{R}^2$. -/
def rect2 (a₀ b₀ a₁ b₁ : ℝ) : Set (SpaceVec 2) :=
  {x | a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁}

/-- Closed two-dimensional rectangle $[a_0, b_0] \times [a_1, b_1] \subset \mathbb{R}^2$. -/
def closedRect2 (a₀ b₀ a₁ b₁ : ℝ) : Set (SpaceVec 2) :=
  {x | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁}

lemma rect2_subset_closedRect2 (a₀ b₀ a₁ b₁ : ℝ) :
    rect2 a₀ b₀ a₁ b₁ ⊆ closedRect2 a₀ b₀ a₁ b₁ := by
  intro x hx
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩

lemma isOpen_rect2 (a₀ b₀ a₁ b₁ : ℝ) : IsOpen (rect2 a₀ b₀ a₁ b₁) := by
  have h0 : Continuous fun x : SpaceVec 2 ↦ x 0 :=
    (EuclideanSpace.proj 0 : SpaceVec 2 →L[ℝ] ℝ).continuous
  have h1 : Continuous fun x : SpaceVec 2 ↦ x 1 :=
    (EuclideanSpace.proj 1 : SpaceVec 2 →L[ℝ] ℝ).continuous
  have heq : rect2 a₀ b₀ a₁ b₁ =
      ((fun x : SpaceVec 2 ↦ x 0) ⁻¹' Ioo a₀ b₀) ∩
        ((fun x : SpaceVec 2 ↦ x 1) ⁻¹' Ioo a₁ b₁) := by
    ext x; simp [rect2, and_assoc]
  rw [heq]
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

lemma isClosed_closedRect2 (a₀ b₀ a₁ b₁ : ℝ) : IsClosed (closedRect2 a₀ b₀ a₁ b₁) := by
  have h0 : Continuous fun x : SpaceVec 2 ↦ x 0 :=
    (EuclideanSpace.proj 0 : SpaceVec 2 →L[ℝ] ℝ).continuous
  have h1 : Continuous fun x : SpaceVec 2 ↦ x 1 :=
    (EuclideanSpace.proj 1 : SpaceVec 2 →L[ℝ] ℝ).continuous
  have heq : closedRect2 a₀ b₀ a₁ b₁ =
      ((fun x : SpaceVec 2 ↦ x 0) ⁻¹' Icc a₀ b₀) ∩
        ((fun x : SpaceVec 2 ↦ x 1) ⁻¹' Icc a₁ b₁) := by
    ext x; simp [closedRect2, and_assoc]
  rw [heq]
  exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)

lemma isCompact_closedRect2 (a₀ b₀ a₁ b₁ : ℝ) : IsCompact (closedRect2 a₀ b₀ a₁ b₁) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedRect2 a₀ b₀ a₁ b₁) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : SpaceVec 2)]
  refine ⟨|a₀| + |b₀| + |a₁| + |b₁|, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  obtain ⟨h0l, h0u, h1l, h1u⟩ := hx
  have ha0 : 0 ≤ |a₀| := abs_nonneg a₀
  have hb0 : 0 ≤ |b₀| := abs_nonneg b₀
  have ha1 : 0 ≤ |a₁| := abs_nonneg a₁
  have hb1 : 0 ≤ |b₁| := abs_nonneg b₁
  have hx0 : |x 0| ≤ |a₀| + |b₀| := by
    rw [abs_le]
    constructor <;> linarith [h0l, h0u, neg_abs_le a₀, le_abs_self b₀]
  have hx1 : |x 1| ≤ |a₁| + |b₁| := by
    rw [abs_le]
    constructor <;> linarith [h1l, h1u, neg_abs_le a₁, le_abs_self b₁]
  have hsq : ‖x‖ ^ 2 ≤ (|a₀| + |b₀| + |a₁| + |b₁|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  nlinarith [norm_nonneg x]

lemma closure_rect2 {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    closure (rect2 a₀ b₀ a₁ b₁) = closedRect2 a₀ b₀ a₁ b₁ := by
  apply Subset.antisymm
  · exact closure_minimal (rect2_subset_closedRect2 a₀ b₀ a₁ b₁) (isClosed_closedRect2 a₀ b₀ a₁ b₁)
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c : SpaceVec 2 := WithLp.toLp 2 ![(a₀ + b₀) / 2, (a₁ + b₁) / 2]
    let δ : ℝ := min (1 / 2) (ε / (2 * (‖c - x‖ + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1m : 0 ≤ 1 - δ := by linarith
    have hc0 : c 0 = (a₀ + b₀) / 2 := rfl
    have hc1 : c 1 = (a₁ + b₁) / 2 := rfl
    refine ⟨δ • c + (1 - δ) • x, ?_, ?_⟩
    · simp only [rect2, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hc1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith [hx.1]
      · nlinarith [hx.2.1]
      · nlinarith [hx.2.2.1]
      · nlinarith [hx.2.2.2]
    · rw [dist_eq_norm]
      have hsub : x - (δ • c + (1 - δ) • x) = (-δ) • (c - x) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      have hδ_le : δ ≤ ε / (2 * (‖c - x‖ + 1)) := min_le_right _ _
      have hpos_den : 0 < 2 * (‖c - x‖ + 1) := by positivity
      calc δ * ‖c - x‖
        _ ≤ (ε / (2 * (‖c - x‖ + 1))) * ‖c - x‖ :=
            mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
        _ < (ε / (2 * (‖c - x‖ + 1))) * (2 * (‖c - x‖ + 1)) := by
            refine mul_lt_mul_of_pos_left ?_ (div_pos hε hpos_den)
            linarith [norm_nonneg (c - x)]
        _ = ε := div_mul_cancel₀ ε hpos_den.ne'

lemma frontier_rect2 {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    frontier (rect2 a₀ b₀ a₁ b₁) = closedRect2 a₀ b₀ a₁ b₁ \ rect2 a₀ b₀ a₁ b₁ := by
  rw [(isOpen_rect2 a₀ b₀ a₁ b₁).frontier_eq, closure_rect2 h₀ h₁]

/-- Left boundary edge parametrization $y \mapsto (a_0, y) \in \mathbb{R}^2$. -/
def rect2Left (a₀ y : ℝ) : SpaceVec 2 := WithLp.toLp 2 ![a₀, y]

/-- Right boundary edge parametrization $y \mapsto (b_0, y) \in \mathbb{R}^2$. -/
def rect2Right (b₀ y : ℝ) : SpaceVec 2 := WithLp.toLp 2 ![b₀, y]

/-- Bottom boundary edge parametrization $t \mapsto (t, a_1) \in \mathbb{R}^2$. -/
def rect2Bottom (a₁ t : ℝ) : SpaceVec 2 := WithLp.toLp 2 ![t, a₁]

/-- Top boundary edge parametrization $t \mapsto (t, b_1) \in \mathbb{R}^2$. -/
def rect2Top (b₁ t : ℝ) : SpaceVec 2 := WithLp.toLp 2 ![t, b₁]

private lemma continuous_toLp2 {α : Type*} [TopologicalSpace α] {f₀ f₁ : α → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) :
    Continuous fun t ↦ (WithLp.toLp 2 ![f₀ t, f₁ t] : SpaceVec 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> assumption)

lemma continuous_rect2Left (a₀ : ℝ) : Continuous (rect2Left a₀) :=
  continuous_toLp2 continuous_const continuous_id

lemma continuous_rect2Right (b₀ : ℝ) : Continuous (rect2Right b₀) :=
  continuous_toLp2 continuous_const continuous_id

lemma continuous_rect2Bottom (a₁ : ℝ) : Continuous (rect2Bottom a₁) :=
  continuous_toLp2 continuous_id continuous_const

lemma continuous_rect2Top (b₁ : ℝ) : Continuous (rect2Top b₁) :=
  continuous_toLp2 continuous_id continuous_const

/-- Canonical `MeasureTheory.GaussGreenBundle 2` on the open rectangle
$(a_0, b_0) \times (a_1, b_1) \subset \mathbb{R}^2$, equipped with 2D Lebesgue volume, 1D perimeter
Lebesgue measure along the four edges, and outward unit normal vector field. -/
def rectGaussGreenBundle2 (a₀ b₀ a₁ b₁ : ℝ) : GaussGreenBundle 2 where
  interiorSet := rect2 a₀ b₀ a₁ b₁
  boundarySet := frontier (rect2 a₀ b₀ a₁ b₁)
  interiorMeasure := volume
  boundaryMeasure :=
    Measure.map (rect2Left a₀) (volume.restrict (Icc a₁ b₁)) +
    Measure.map (rect2Right b₀) (volume.restrict (Icc a₁ b₁)) +
    Measure.map (rect2Bottom a₁) (volume.restrict (Icc a₀ b₀)) +
    Measure.map (rect2Top b₁) (volume.restrict (Icc a₀ b₀))
  outwardNormal := fun x ↦
    if x 0 = a₀ ∧ a₁ < x 1 ∧ x 1 < b₁ then -basisVec 2 0
    else if x 0 = b₀ ∧ a₁ < x 1 ∧ x 1 < b₁ then basisVec 2 0
    else if x 1 = a₁ then -basisVec 2 1
    else basisVec 2 1

/-- Every non-degenerate open rectangle $(a_0, b_0) \times (a_1, b_1) \subset \mathbb{R}^2$
($a_0 < b_0$, $a_1 < b_1$) satisfies `MeasureTheory.IsGaussGreenBoundaryDomain` with respect to
`rectGaussGreenBundle2 a₀ b₀ a₁ b₁`. -/
theorem isGaussGreenBoundaryDomain_rect2 {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    IsGaussGreenBoundaryDomain (rect2 a₀ b₀ a₁ b₁) (rectGaussGreenBundle2 a₀ b₀ a₁ b₁) := by
  let Ω := rect2 a₀ b₀ a₁ b₁
  let D := rectGaussGreenBundle2 a₀ b₀ a₁ b₁
  let μL := Measure.map (rect2Left a₀) (volume.restrict (Icc a₁ b₁))
  let μR := Measure.map (rect2Right b₀) (volume.restrict (Icc a₁ b₁))
  let μB := Measure.map (rect2Bottom a₁) (volume.restrict (Icc a₀ b₀))
  let μT := Measure.map (rect2Top b₁) (volume.restrict (Icc a₀ b₀))
  have hfr : frontier Ω = closedRect2 a₀ b₀ a₁ b₁ \ Ω := frontier_rect2 h₀ h₁
  have hfin_Icc : ∀ (a b : ℝ), IsFiniteMeasure (volume.restrict (Icc a b)) := fun a b ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hfinL : IsFiniteMeasure μL :=
    Measure.isFiniteMeasure_map (volume.restrict (Icc a₁ b₁)) (rect2Left a₀)
  have hfinR : IsFiniteMeasure μR :=
    Measure.isFiniteMeasure_map (volume.restrict (Icc a₁ b₁)) (rect2Right b₀)
  have hfinB : IsFiniteMeasure μB :=
    Measure.isFiniteMeasure_map (volume.restrict (Icc a₀ b₀)) (rect2Bottom a₁)
  have hfinT : IsFiniteMeasure μT :=
    Measure.isFiniteMeasure_map (volume.restrict (Icc a₀ b₀)) (rect2Top b₁)
  have hfin_bd : IsFiniteMeasure D.boundaryMeasure := by
    change IsFiniteMeasure (μL + μR + μB + μT)
    infer_instance
  have hmem_frL : ∀ y ∈ Icc a₁ b₁, rect2Left a₀ y ∈ frontier Ω := by
    intro y hy; rw [hfr]
    refine ⟨⟨le_rfl, h₀.le, hy.1, hy.2⟩, fun h ↦ h.1.ne rfl⟩
  have hmem_frR : ∀ y ∈ Icc a₁ b₁, rect2Right b₀ y ∈ frontier Ω := by
    intro y hy; rw [hfr]
    refine ⟨⟨h₀.le, le_rfl, hy.1, hy.2⟩, fun h ↦ h.2.1.ne rfl⟩
  have hmem_frB : ∀ t ∈ Icc a₀ b₀, rect2Bottom a₁ t ∈ frontier Ω := by
    intro t ht; rw [hfr]
    refine ⟨⟨ht.1, ht.2, le_rfl, h₁.le⟩, fun h ↦ h.2.2.1.ne rfl⟩
  have hmem_frT : ∀ t ∈ Icc a₀ b₀, rect2Top b₁ t ∈ frontier Ω := by
    intro t ht; rw [hfr]
    refine ⟨⟨ht.1, ht.2, h₁.le, le_rfl⟩, fun h ↦ h.2.2.2.ne rfl⟩
  have hcomplL : μL (frontier Ω)ᶜ = 0 := by
    rw [Measure.map_apply (continuous_rect2Left a₀).measurable
        isClosed_frontier.measurableSet.compl,
      Measure.restrict_apply ((continuous_rect2Left a₀).measurable
        isClosed_frontier.measurableSet.compl)]
    have hemp : rect2Left a₀ ⁻¹' (frontier Ω)ᶜ ∩ Icc a₁ b₁ = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ hy.1 (hmem_frL y hy.2)
    rw [hemp, measure_empty]
  have hcomplR : μR (frontier Ω)ᶜ = 0 := by
    rw [Measure.map_apply (continuous_rect2Right b₀).measurable
        isClosed_frontier.measurableSet.compl,
      Measure.restrict_apply ((continuous_rect2Right b₀).measurable
        isClosed_frontier.measurableSet.compl)]
    have hemp : rect2Right b₀ ⁻¹' (frontier Ω)ᶜ ∩ Icc a₁ b₁ = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ hy.1 (hmem_frR y hy.2)
    rw [hemp, measure_empty]
  have hcomplB : μB (frontier Ω)ᶜ = 0 := by
    rw [Measure.map_apply (continuous_rect2Bottom a₁).measurable
        isClosed_frontier.measurableSet.compl,
      Measure.restrict_apply ((continuous_rect2Bottom a₁).measurable
        isClosed_frontier.measurableSet.compl)]
    have hemp : rect2Bottom a₁ ⁻¹' (frontier Ω)ᶜ ∩ Icc a₀ b₀ = ∅ :=
      eq_empty_of_forall_notMem fun t ht ↦ ht.1 (hmem_frB t ht.2)
    rw [hemp, measure_empty]
  have hcomplT : μT (frontier Ω)ᶜ = 0 := by
    rw [Measure.map_apply (continuous_rect2Top b₁).measurable
        isClosed_frontier.measurableSet.compl,
      Measure.restrict_apply ((continuous_rect2Top b₁).measurable
        isClosed_frontier.measurableSet.compl)]
    have hemp : rect2Top b₁ ⁻¹' (frontier Ω)ᶜ ∩ Icc a₀ b₀ = ∅ :=
      eq_empty_of_forall_notMem fun t ht ↦ ht.1 (hmem_frT t ht.2)
    rw [hemp, measure_empty]
  have hcompl : D.boundaryMeasure (frontier Ω)ᶜ = 0 := by
    change (μL + μR + μB + μT) (frontier Ω)ᶜ = 0
    simp [hcomplL, hcomplR, hcomplB, hcomplT]
  have hproj0_cont : Continuous fun x : SpaceVec 2 ↦ x 0 :=
    (EuclideanSpace.proj 0 : SpaceVec 2 →L[ℝ] ℝ).continuous
  have hproj1_cont : Continuous fun x : SpaceVec 2 ↦ x 1 :=
    (EuclideanSpace.proj 1 : SpaceVec 2 →L[ℝ] ℝ).continuous
  have hmeas_ν : Measurable D.outwardNormal := by
    have hs1 : MeasurableSet {x : SpaceVec 2 | x 0 = a₀ ∧ a₁ < x 1 ∧ x 1 < b₁} :=
      ((isClosed_singleton (x := a₀)).preimage hproj0_cont).measurableSet.inter
        ((isOpen_lt (continuous_const (y := a₁)) hproj1_cont).measurableSet.inter
          (isOpen_lt hproj1_cont (continuous_const (y := b₁))).measurableSet)
    have hs2 : MeasurableSet {x : SpaceVec 2 | x 0 = b₀ ∧ a₁ < x 1 ∧ x 1 < b₁} :=
      ((isClosed_singleton (x := b₀)).preimage hproj0_cont).measurableSet.inter
        ((isOpen_lt (continuous_const (y := a₁)) hproj1_cont).measurableSet.inter
          (isOpen_lt hproj1_cont (continuous_const (y := b₁))).measurableSet)
    have hs3 : MeasurableSet {x : SpaceVec 2 | x 1 = a₁} :=
      ((isClosed_singleton (x := a₁)).preimage hproj1_cont).measurableSet
    exact measurable_const.ite hs1
      (measurable_const.ite hs2 (measurable_const.ite hs3 measurable_const))
  have hunit_all : ∀ x : SpaceVec 2, ‖D.outwardNormal x‖ = 1 := by
    intro x
    simp only [D, rectGaussGreenBundle2]
    split_ifs <;> simp [basisVec_def, PiLp.norm_single]
  rw [isGaussGreenBoundaryDomain_iff]
  refine ⟨rfl, rfl, rfl, hfin_bd, hcompl, hmeas_ν, fun x _ ↦ hunit_all x, fun F hF ↦ ?_⟩
  have hdiv_cont : Continuous (fderivDivergence F) := by
    rw [fderivDivergence_def]
    simp_rw [Fin.sum_univ_two]
    have hcomp_cont : ∀ j : Fin 2, Continuous fun x : SpaceVec 2 ↦
        (fderiv ℝ (fun y : SpaceVec 2 ↦ F y j) x) (basisVec 2 j) := by
      intro j
      let pj : SpaceVec 2 →L[ℝ] ℝ := EuclideanSpace.proj j
      exact ((pj.contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcomp_cont 0).add (hcomp_cont 1)
  have hint_div : IntegrableOn (fderivDivergence F) Ω volume :=
    (hdiv_cont.continuousOn.integrableOn_compact
      (isCompact_closedRect2 a₀ b₀ a₁ b₁)).mono_set (rect2_subset_closedRect2 a₀ b₀ a₁ b₁)
  have hint_flux :
      IntegrableOn (fun x ↦ ⟪F x, D.outwardNormal x⟫) (frontier Ω) D.boundaryMeasure := by
    obtain ⟨C, hC⟩ :=
      (isCompact_closedRect2 a₀ b₀ a₁ b₁).exists_bound_of_continuousOn hF.continuous.continuousOn
    have hmeas_f : Measurable fun x ↦ ⟪F x, D.outwardNormal x⟫ :=
      (continuous_inner (𝕜 := ℝ)).measurable.comp (hF.continuous.measurable.prodMk hmeas_ν)
    refine Integrable.mono' (integrable_const C) hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    calc ‖⟪F x, D.outwardNormal x⟫‖
      _ ≤ ‖F x‖ * ‖D.outwardNormal x‖ := norm_inner_le_norm _ _
      _ = ‖F x‖ := by rw [hunit_all x, mul_one]
      _ ≤ C := hC x (hfr ▸ hx).1
  refine ⟨hint_div, hint_flux, ?_⟩
  let φ : SpaceVec 2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  let eL : (ℝ × ℝ) ≃L[ℝ] SpaceVec 2 :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have heL_apply : ∀ z : ℝ × ℝ, eL z = WithLp.toLp 2 ![z.1, z.2] := fun _ ↦ rfl
  have hφ_symm : ∀ z : ℝ × ℝ, φ.symm z = eL z := fun _ ↦ rfl
  have hmp : MeasurePreserving φ volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hpre_rect : φ ⁻¹' (Ioo a₀ b₀ ×ˢ Ioo a₁ b₁) = Ω := by
    ext x
    simp [φ, Ω, rect2, and_assoc]
  have hae_box : (Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ : Set (ℝ × ℝ)) =ᵐ[volume.prod volume]
      Icc (a₀, a₁) (b₀, b₁) := by
    rw [Icc_prod_eq]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  let f : ℝ × ℝ → ℝ := fun z ↦ F (eL z) 0
  let g : ℝ × ℝ → ℝ := fun z ↦ F (eL z) 1
  let f' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun z ↦
    (fderiv ℝ (fun y ↦ F y 0) (eL z)).comp eL.toContinuousLinearMap
  let g' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun z ↦
    (fderiv ℝ (fun y ↦ F y 1) (eL z)).comp eL.toContinuousLinearMap
  have hf_diff : ∀ z : ℝ × ℝ, HasFDerivAt f (f' z) z := by
    intro z
    have hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) (eL z) :=
      ((EuclideanSpace.proj 0 : SpaceVec 2 →L[ℝ] ℝ).contDiff.comp hF).differentiable
        one_ne_zero (eL z)
    exact hF0.hasFDerivAt.comp z eL.hasFDerivAt
  have hg_diff : ∀ z : ℝ × ℝ, HasFDerivAt g (g' z) z := by
    intro z
    have hF1 : DifferentiableAt ℝ (fun y ↦ F y 1) (eL z) :=
      ((EuclideanSpace.proj 1 : SpaceVec 2 →L[ℝ] ℝ).contDiff.comp hF).differentiable
        one_ne_zero (eL z)
    exact hF1.hasFDerivAt.comp z eL.hasFDerivAt
  have hdiv_prod : ∀ z : ℝ × ℝ, f' z (1, 0) + g' z (0, 1) = fderivDivergence F (eL z) := by
    intro z
    have hb0 : eL (1, 0) = basisVec 2 0 := by ext i; fin_cases i <;> simp [eL, basisVec_def]
    have hb1 : eL (0, 1) = basisVec 2 1 := by ext i; fin_cases i <;> simp [eL, basisVec_def]
    simp only [f', g', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hb0, hb1, fderivDivergence_apply, Fin.sum_univ_two]
  have hint_prod : IntegrableOn (fun z ↦ f' z (1, 0) + g' z (0, 1)) (Icc (a₀, a₁) (b₀, b₁)) := by
    have hcont_fg : Continuous (fun z ↦ f' z (1, 0) + g' z (0, 1)) := by
      simp_rw [hdiv_prod]
      exact hdiv_cont.comp eL.continuous
    exact hcont_fg.continuousOn.integrableOn_compact isCompact_Icc
  have hvol_eq : ∫ x in Ω, fderivDivergence F x =
      (((∫ t in a₀..b₀, F (rect2Top b₁ t) 1) - ∫ t in a₀..b₀, F (rect2Bottom a₁ t) 1) +
        ∫ y in a₁..b₁, F (rect2Right b₀ y) 0) - ∫ y in a₁..b₁, F (rect2Left a₀ y) 0 := by
    have h1 : ∫ x in Ω, fderivDivergence F x =
        ∫ z in Ioo a₀ b₀ ×ˢ Ioo a₁ b₁, fderivDivergence F (φ.symm z) ∂(volume.prod volume) := by
      have hpre_symm : φ.symm ⁻¹' Ω = Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ := by
        ext z; simp [φ, Ω, rect2, and_assoc]
      rw [← hpre_symm, hmp.symm.setIntegral_preimage_emb φ.symm.measurableEmbedding]
    rw [h1, setIntegral_congr_set hae_box]
    simp_rw [hφ_symm, ← hdiv_prod]
    change ∫ x in Icc (a₀, a₁) (b₀, b₁), (f' x) (1, 0) + (g' x) (0, 1) = _
    rw [MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g f' g'
      (a₀, a₁) (b₀, b₁) ⟨h₀.le, h₁.le⟩
      (((EuclideanSpace.proj 0 : SpaceVec 2 →L[ℝ] ℝ).continuous.comp
        (hF.continuous.comp eL.continuous)).continuousOn)
      (((EuclideanSpace.proj 1 : SpaceVec 2 →L[ℝ] ℝ).continuous.comp
        (hF.continuous.comp eL.continuous)).continuousOn)
      (fun z _ ↦ hf_diff z) (fun z _ ↦ hg_diff z) hint_prod]
    rfl
  let flux : SpaceVec 2 → ℝ := fun x ↦ ⟪F x, D.outwardNormal x⟫
  have hint_flux_univ : Integrable flux D.boundaryMeasure := by
    rw [← integrableOn_univ, ← union_compl_self (frontier Ω)]
    refine IntegrableOn.union hint_flux ?_
    exact integrableOn_empty.congr_set_ae (ae_eq_empty.mpr hcompl)
  have hint_flux123 : Integrable flux (μL + μR + μB) :=
    hint_flux_univ.left_of_add_measure
  have hint_flux12 : Integrable flux (μL + μR) :=
    hint_flux123.left_of_add_measure
  have hint_fluxL : Integrable flux μL := hint_flux12.left_of_add_measure
  have hint_fluxR : Integrable flux μR := hint_flux12.right_of_add_measure
  have hint_fluxB : Integrable flux μB := hint_flux123.right_of_add_measure
  have hint_fluxT : Integrable flux μT := hint_flux_univ.right_of_add_measure
  have hbd_split : ∫ x in frontier Ω, flux x ∂D.boundaryMeasure =
      (∫ x, flux x ∂μL) + (∫ x, flux x ∂μR) + (∫ x, flux x ∂μB) + (∫ x, flux x ∂μT) := by
    rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)]
    change ∫ x, flux x ∂(μL + μR + μB + μT) = _
    rw [integral_add_measure hint_flux123 hint_fluxT,
      integral_add_measure hint_flux12 hint_fluxB,
      integral_add_measure hint_fluxL hint_fluxR]
  have hL_eval : ∫ x, flux x ∂μL = -∫ y in a₁..b₁, F (rect2Left a₀ y) 0 := by
    change ∫ x, flux x ∂(Measure.map (rect2Left a₀) (volume.restrict (Icc a₁ b₁))) = _
    rw [integral_map (continuous_rect2Left a₀).aemeasurable hint_fluxL.aestronglyMeasurable,
      ← setIntegral_congr_set Ioo_ae_eq_Icc]
    have hpt : EqOn (fun y ↦ flux (rect2Left a₀ y))
        (fun y ↦ -F (rect2Left a₀ y) 0) (Ioo a₁ b₁) := by
      intro y hy
      have hc0 : rect2Left a₀ y 0 = a₀ := rfl
      have hc1 : rect2Left a₀ y 1 = y := rfl
      simp [flux, D, rectGaussGreenBundle2, hc0, hc1, hy.1, hy.2, basisVec_def, PiLp.inner_apply,
        Fin.sum_univ_two]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_neg,
      setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le h₁.le]
  have hR_eval : ∫ x, flux x ∂μR = ∫ y in a₁..b₁, F (rect2Right b₀ y) 0 := by
    change ∫ x, flux x ∂(Measure.map (rect2Right b₀) (volume.restrict (Icc a₁ b₁))) = _
    rw [integral_map (continuous_rect2Right b₀).aemeasurable hint_fluxR.aestronglyMeasurable,
      ← setIntegral_congr_set Ioo_ae_eq_Icc]
    have hpt : EqOn (fun y ↦ flux (rect2Right b₀ y))
        (fun y ↦ F (rect2Right b₀ y) 0) (Ioo a₁ b₁) := by
      intro y hy
      have hc0 : rect2Right b₀ y 0 = b₀ := rfl
      have hc1 : rect2Right b₀ y 1 = y := rfl
      simp [flux, D, rectGaussGreenBundle2, hc0, hc1, h₀.ne', hy.1, hy.2, basisVec_def,
        PiLp.inner_apply, Fin.sum_univ_two]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt,
      setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le h₁.le]
  have hB_eval : ∫ x, flux x ∂μB = -∫ t in a₀..b₀, F (rect2Bottom a₁ t) 1 := by
    change ∫ x, flux x ∂(Measure.map (rect2Bottom a₁) (volume.restrict (Icc a₀ b₀))) = _
    rw [integral_map (continuous_rect2Bottom a₁).aemeasurable hint_fluxB.aestronglyMeasurable,
      ← setIntegral_congr_set Ioo_ae_eq_Icc]
    have hpt : EqOn (fun t ↦ flux (rect2Bottom a₁ t))
        (fun t ↦ -F (rect2Bottom a₁ t) 1) (Ioo a₀ b₀) := by
      intro t _
      have hc0 : rect2Bottom a₁ t 0 = t := rfl
      have hc1 : rect2Bottom a₁ t 1 = a₁ := rfl
      simp [flux, D, rectGaussGreenBundle2, hc0, hc1, basisVec_def, PiLp.inner_apply,
        Fin.sum_univ_two]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_neg,
      setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le h₀.le]
  have hT_eval : ∫ x, flux x ∂μT = ∫ t in a₀..b₀, F (rect2Top b₁ t) 1 := by
    change ∫ x, flux x ∂(Measure.map (rect2Top b₁) (volume.restrict (Icc a₀ b₀))) = _
    rw [integral_map (continuous_rect2Top b₁).aemeasurable hint_fluxT.aestronglyMeasurable,
      ← setIntegral_congr_set Ioo_ae_eq_Icc]
    have hpt : EqOn (fun t ↦ flux (rect2Top b₁ t))
        (fun t ↦ F (rect2Top b₁ t) 1) (Ioo a₀ b₀) := by
      intro t _
      have hc0 : rect2Top b₁ t 0 = t := rfl
      have hc1 : rect2Top b₁ t 1 = b₁ := rfl
      simp [flux, D, rectGaussGreenBundle2, hc0, hc1, h₁.ne', basisVec_def, PiLp.inner_apply,
        Fin.sum_univ_two]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt,
      setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le h₀.le]
  rw [hvol_eq, hbd_split, hL_eval, hR_eval, hB_eval, hT_eval]
  ring

end RectangleGaussGreen2

section NumericalExamples

/-- Phase angle $a(t, x) = 0.25\pi(1 - \cos(2\pi x_0)) + \pi t$ of `Example 4.1`. -/
def example41Angle (t : ℝ) (x : SpaceVec 2) : ℝ :=
  0.25 * Real.pi * (1 - Real.cos (2 * Real.pi * x 0)) + Real.pi * t

/-- Exact director field $\mathbf{d}(t, x) = (\cos a, \sin a)^t$ of `Example 4.1`. -/
def example41Director (t : ℝ) (x : SpaceVec 2) : SpaceVec 2 :=
  WithLp.toLp 2 ![Real.cos (example41Angle t x), Real.sin (example41Angle t x)]

/-- Exact velocity field
$\mathbf{u}(t, x) = (\sin^2(\pi x_0)\sin(2\pi x_1)\sin t, -\sin(2\pi x_0)\sin^2(\pi x_1)\sin t)^t$
of `Example 4.1`. -/
def example41Velocity (t : ℝ) (x : SpaceVec 2) : SpaceVec 2 :=
  WithLp.toLp 2
    ![(Real.sin (Real.pi * x 0)) ^ 2 * Real.sin (2 * Real.pi * x 1) * Real.sin t,
      -(Real.sin (2 * Real.pi * x 0) * (Real.sin (Real.pi * x 1)) ^ 2 * Real.sin t)]

/-- Exact pressure field $p(t, x) = (x_0 x_1 - 0.25)\cos(\pi t)$ of `Example 4.1`. -/
def example41Pressure (t : ℝ) (x : SpaceVec 2) : ℝ :=
  (x 0 * x 1 - 0.25) * Real.cos (Real.pi * t)

/-- The exact director field of `Example 4.1` satisfies the unit-length constraint
$\|\mathbf{d}(t, x)\| = 1$ everywhere. -/
theorem example41Director_norm_eq_one (t : ℝ) (x : SpaceVec 2) :
    ‖example41Director t x‖ = 1 := by
  have hsq : ‖example41Director t x‖ ^ 2 = 1 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      example41Director]
    exact Real.cos_sq_add_sin_sq (example41Angle t x)
  nlinarith [norm_nonneg (example41Director t x)]

/-- The exact velocity field of `Example 4.1` is pointwise divergence-free:
$\nabla \cdot \mathbf{u}(t, x) = 0$. -/
theorem example41Velocity_div_eq_zero (t : ℝ) (x : SpaceVec 2) :
    divVec (example41Velocity t) x = 0 := by
  simp only [divVec_def, gradVec_apply, Fin.sum_univ_two]
  have hx0 : HasDerivAt (fun s : ℝ ↦
      (Real.sin (Real.pi * s)) ^ 2 * Real.sin (2 * Real.pi * x 1) * Real.sin t)
      (2 * Real.sin (Real.pi * x 0) * (Real.cos (Real.pi * x 0) * Real.pi) *
        Real.sin (2 * Real.pi * x 1) * Real.sin t) (x 0) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi (x 0) := by
      simpa using (hasDerivAt_id (x 0)).const_mul Real.pi
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
        (Real.cos (Real.pi * x 0) * Real.pi) (x 0) :=
      (Real.hasDerivAt_sin (Real.pi * x 0)).comp (x 0) hlin
    have hpow : HasDerivAt (fun s : ℝ ↦ (Real.sin (Real.pi * s)) ^ 2)
        (2 * Real.sin (Real.pi * x 0) * (Real.cos (Real.pi * x 0) * Real.pi)) (x 0) := by
      simp_rw [sq]
      convert hsin.mul hsin using 1
      ring
    exact (hpow.mul_const (Real.sin (2 * Real.pi * x 1))).mul_const (Real.sin t)
  have hx1 : HasDerivAt (fun s : ℝ ↦
      -(Real.sin (2 * Real.pi * x 0) * (Real.sin (Real.pi * s)) ^ 2 * Real.sin t))
      (-(Real.sin (2 * Real.pi * x 0) *
        (2 * Real.sin (Real.pi * x 1) * (Real.cos (Real.pi * x 1) * Real.pi)) *
        Real.sin t)) (x 1) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi (x 1) := by
      simpa using (hasDerivAt_id (x 1)).const_mul Real.pi
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
        (Real.cos (Real.pi * x 1) * Real.pi) (x 1) :=
      (Real.hasDerivAt_sin (Real.pi * x 1)).comp (x 1) hlin
    have hpow : HasDerivAt (fun s : ℝ ↦ (Real.sin (Real.pi * s)) ^ 2)
        (2 * Real.sin (Real.pi * x 1) * (Real.cos (Real.pi * x 1) * Real.pi)) (x 1) := by
      simp_rw [sq]
      convert hsin.mul hsin using 1
      ring
    exact ((hpow.const_mul (Real.sin (2 * Real.pi * x 0))).mul_const (Real.sin t)).neg
  have hp0 : DifferentiableAt ℝ (fun y : SpaceVec 2 ↦ y 0) x :=
    (EuclideanSpace.proj 0 : SpaceVec 2 →L[ℝ] ℝ).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun y : SpaceVec 2 ↦ y 1) x :=
    (EuclideanSpace.proj 1 : SpaceVec 2 →L[ℝ] ℝ).differentiableAt
  have hf0 : (fderiv ℝ (fun y : SpaceVec 2 ↦ example41Velocity t y 0) x) (basisVec 2 0) =
      2 * Real.sin (Real.pi * x 0) * (Real.cos (Real.pi * x 0) * Real.pi) *
        Real.sin (2 * Real.pi * x 1) * Real.sin t := by
    let g0 : ℝ → SpaceVec 2 := fun s ↦ s • basisVec 2 0 + x 1 • basisVec 2 1
    have hg0x : g0 (x 0) = x := by
      ext i; fin_cases i <;> simp [g0, basisVec_def]
    have hg0 : HasDerivAt g0 (basisVec 2 0) (x 0) := by
      change HasDerivAt (fun s : ℝ ↦ s • basisVec 2 0 + x 1 • basisVec 2 1) (basisVec 2 0) (x 0)
      simpa using ((hasDerivAt_id (x 0)).smul_const (basisVec 2 0)).add_const
        (x 1 • basisVec 2 1)
    have hdiff : DifferentiableAt ℝ (fun y : SpaceVec 2 ↦ example41Velocity t y 0) (g0 (x 0)) := by
      rw [hg0x]
      have hs0 : DifferentiableAt ℝ (fun y : SpaceVec 2 ↦ Real.sin (Real.pi * y 0)) x :=
        Real.differentiable_sin.differentiableAt.comp x (hp0.const_mul Real.pi)
      have hs1 : DifferentiableAt ℝ (fun y : SpaceVec 2 ↦ Real.sin (2 * Real.pi * y 1)) x :=
        Real.differentiable_sin.differentiableAt.comp x (hp1.const_mul (2 * Real.pi))
      have hprod := ((hs0.mul hs0).mul hs1).mul_const (Real.sin t)
      convert hprod using 1
      ext y
      simp [example41Velocity, sq]
    have hcomp : HasDerivAt ((fun y : SpaceVec 2 ↦ example41Velocity t y 0) ∘ g0)
        ((fderiv ℝ (fun y : SpaceVec 2 ↦ example41Velocity t y 0) x) (basisVec 2 0)) (x 0) := by
      have h := hdiff.hasFDerivAt.comp_hasDerivAt (x 0) hg0
      rwa [hg0x] at h
    have hfun_eq : ((fun y : SpaceVec 2 ↦ example41Velocity t y 0) ∘ g0) =
        fun s : ℝ ↦ (Real.sin (Real.pi * s)) ^ 2 * Real.sin (2 * Real.pi * x 1) * Real.sin t := by
      ext s
      have hs0 : g0 s 0 = s := by simp [g0, basisVec_def]
      have hs1 : g0 s 1 = x 1 := by simp [g0, basisVec_def]
      simp [example41Velocity, hs0, hs1]
    rw [hfun_eq] at hcomp
    exact hcomp.unique hx0
  have hf1 : (fderiv ℝ (fun y : SpaceVec 2 ↦ example41Velocity t y 1) x) (basisVec 2 1) =
      -(Real.sin (2 * Real.pi * x 0) *
        (2 * Real.sin (Real.pi * x 1) * (Real.cos (Real.pi * x 1) * Real.pi)) *
        Real.sin t) := by
    let g1 : ℝ → SpaceVec 2 := fun s ↦ x 0 • basisVec 2 0 + s • basisVec 2 1
    have hg1x : g1 (x 1) = x := by
      ext i; fin_cases i <;> simp [g1, basisVec_def]
    have hg1 : HasDerivAt g1 (basisVec 2 1) (x 1) := by
      change HasDerivAt (fun s : ℝ ↦ x 0 • basisVec 2 0 + s • basisVec 2 1) (basisVec 2 1) (x 1)
      simpa using ((hasDerivAt_id (x 1)).smul_const (basisVec 2 1)).const_add
        (x 0 • basisVec 2 0)
    have hdiff : DifferentiableAt ℝ (fun y : SpaceVec 2 ↦ example41Velocity t y 1) (g1 (x 1)) := by
      rw [hg1x]
      have hs0 : DifferentiableAt ℝ (fun y : SpaceVec 2 ↦ Real.sin (2 * Real.pi * y 0)) x :=
        Real.differentiable_sin.differentiableAt.comp x (hp0.const_mul (2 * Real.pi))
      have hs1 : DifferentiableAt ℝ (fun y : SpaceVec 2 ↦ Real.sin (Real.pi * y 1)) x :=
        Real.differentiable_sin.differentiableAt.comp x (hp1.const_mul Real.pi)
      have hprod := ((hs0.mul (hs1.mul hs1)).mul_const (Real.sin t)).neg
      convert hprod using 1
      ext y
      simp [example41Velocity, sq]
    have hcomp : HasDerivAt ((fun y : SpaceVec 2 ↦ example41Velocity t y 1) ∘ g1)
        ((fderiv ℝ (fun y : SpaceVec 2 ↦ example41Velocity t y 1) x) (basisVec 2 1)) (x 1) := by
      have h := hdiff.hasFDerivAt.comp_hasDerivAt (x 1) hg1
      rwa [hg1x] at h
    have hfun_eq : ((fun y : SpaceVec 2 ↦ example41Velocity t y 1) ∘ g1) =
        fun s : ℝ ↦
          -(Real.sin (2 * Real.pi * x 0) * (Real.sin (Real.pi * s)) ^ 2 * Real.sin t) := by
      ext s
      have hs0 : g1 s 0 = x 0 := by simp [g1, basisVec_def]
      have hs1 : g1 s 1 = s := by simp [g1, basisVec_def]
      simp [example41Velocity, hs0, hs1]
    rw [hfun_eq] at hcomp
    exact hcomp.unique hx1
  rw [hf0, hf1]
  have h2x0 : Real.sin (2 * Real.pi * x 0) =
      2 * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 0) := by
    have heq : 2 * Real.pi * x 0 = 2 * (Real.pi * x 0) := by ring
    rw [heq, Real.sin_two_mul]
  have h2x1 : Real.sin (2 * Real.pi * x 1) =
      2 * Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 1) := by
    have heq : 2 * Real.pi * x 1 = 2 * (Real.pi * x 1) := by ring
    rw [heq, Real.sin_two_mul]
  rw [h2x0, h2x1]
  ring

/-- The exact velocity field of `Example 4.1` vanishes identically on $\partial([0,1]^2)$. -/
theorem example41Velocity_boundary_eq_zero (t : ℝ) {x : SpaceVec 2}
    (hx : x ∈ frontier (rect2 0 1 0 1)) :
    example41Velocity t x = 0 := by
  rw [frontier_rect2 zero_lt_one zero_lt_one] at hx
  obtain ⟨⟨h0l, h0u, h1l, h1u⟩, hnot⟩ := hx
  have hsin0 : ∀ s : ℝ, s = 0 ∨ s = 1 →
      Real.sin (Real.pi * s) = 0 ∧ Real.sin (2 * Real.pi * s) = 0 := by
    intro s hs
    rcases hs with rfl | rfl
    · simp
    · constructor
      · simp
      · have heq : 2 * Real.pi * (1 : ℝ) = 2 * Real.pi := by ring
        rw [heq, Real.sin_two_pi]
  have hedge : (x 0 = 0 ∨ x 0 = 1) ∨ (x 1 = 0 ∨ x 1 = 1) := by
    by_contra h
    push Not at h
    exact hnot ⟨lt_of_le_of_ne h0l (Ne.symm h.1.1), lt_of_le_of_ne h0u h.1.2,
      lt_of_le_of_ne h1l (Ne.symm h.2.1), lt_of_le_of_ne h1u h.2.2⟩
  ext i
  rcases hedge with h0 | h1
  · obtain ⟨hs1, hs2⟩ := hsin0 (x 0) h0
    fin_cases i <;> simp [example41Velocity, hs1, hs2]
  · obtain ⟨hs1, hs2⟩ := hsin0 (x 1) h1
    fin_cases i <;> simp [example41Velocity, hs1, hs2]

/-- Initial director field $\mathbf{d}_0(x) = (\sin a, \cos a)^t$ with
$a = 2\pi(\cos x_0 - \sin x_1)$ of `Example 4.2`. -/
def example42InitDirector (x : SpaceVec 2) : SpaceVec 2 :=
  let a := 2 * Real.pi * (Real.cos (x 0) - Real.sin (x 1))
  WithLp.toLp 2 ![Real.sin a, Real.cos a]

/-- The initial director field of `Example 4.2` has unit length $\|\mathbf{d}_0(x)\| = 1$. -/
theorem example42InitDirector_norm_eq_one (x : SpaceVec 2) :
    ‖example42InitDirector x‖ = 1 := by
  have hsq : ‖example42InitDirector x‖ ^ 2 = 1 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      example42InitDirector]
    exact Real.sin_sq_add_cos_sq _
  nlinarith [norm_nonneg (example42InitDirector x)]

/-- Initial regularized defect director field
$\mathbf{d}^0(x) = \tilde{\mathbf{d}} / \sqrt{|\tilde{\mathbf{d}}|^2 + 0.05^2}$ with
$\tilde{\mathbf{d}} = (x_0^2 + x_1^2 - 0.5^2, x_1)$ of `Example 4.3`. -/
def example43InitDirector (x : SpaceVec 2) : SpaceVec 2 :=
  let dTil : SpaceVec 2 := WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2 - 0.5 ^ 2, x 1]
  (1 / Real.sqrt (‖dTil‖ ^ 2 + 0.05 ^ 2)) • dTil

/-- The regularized defect initial director field of `Example 4.3` satisfies
$\|\mathbf{d}^0(x)\| < 1$ everywhere on $\mathbb{R}^2$. -/
theorem example43InitDirector_norm_lt_one (x : SpaceVec 2) :
    ‖example43InitDirector x‖ < 1 := by
  let dTil : SpaceVec 2 := WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2 - 0.5 ^ 2, x 1]
  have hpos : 0 < ‖dTil‖ ^ 2 + 0.05 ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (‖dTil‖ ^ 2 + 0.05 ^ 2) := Real.sqrt_pos.mpr hpos
  have hnorm : ‖example43InitDirector x‖ = ‖dTil‖ / Real.sqrt (‖dTil‖ ^ 2 + 0.05 ^ 2) := by
    change ‖(1 / Real.sqrt (‖dTil‖ ^ 2 + 0.05 ^ 2)) • dTil‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsqrt_pos),
      one_div, inv_mul_eq_div]
  rw [hnorm, div_lt_one hsqrt_pos]
  calc ‖dTil‖ = Real.sqrt (‖dTil‖ ^ 2) := (Real.sqrt_sq (norm_nonneg dTil)).symm
    _ < Real.sqrt (‖dTil‖ ^ 2 + 0.05 ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

end NumericalExamples

section JointNonVacuityWitnesses

private lemma basisVec_norm_one {d : ℕ} (j : Fin d) : ‖basisVec d j‖ = 1 := by
  rw [basisVec_def]
  simp only [PiLp.norm_single, norm_one]

private lemma extrap2Vec_const {d : ℕ} (v : SpaceVec d) :
    extrap2Vec (fun _ ↦ v) (fun _ ↦ v) = fun _ ↦ v := by
  funext x
  rw [extrap2Vec_def]
  module

private lemma bdf2DiffVec_const {d : ℕ} (v : SpaceVec d) :
    bdf2DiffVec (fun _ ↦ v) (fun _ ↦ v) (fun _ ↦ v) = fun _ ↦ 0 := by
  funext x
  rw [bdf2DiffVec_def]
  module

private lemma bdf2DiffScalarField_zero {d : ℕ} :
    bdf2DiffScalarField (fun _ : SpaceVec d ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x
  rw [bdf2DiffScalarField_def]
  ring

private lemma convectVec_zero_left {d : ℕ} (w : SpaceVec d → SpaceVec d) :
    convectVec (fun _ ↦ 0) w = fun _ ↦ 0 := by
  ext x i
  simp only [convectVec_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero]

private lemma gradVec_const {d : ℕ} (v : SpaceVec d) :
    gradVec (fun _ ↦ v) = fun _ _ _ ↦ 0 := by
  ext x i j
  simp only [gradVec_apply, fderiv_const_apply, zero_apply]

private lemma laplacianVec_const {d : ℕ} (v : SpaceVec d) :
    laplacianVec (fun _ ↦ v) = fun _ ↦ 0 := by
  ext x i
  simp only [laplacianVec_apply, laplacianScalar_def, fderiv_const_apply, zero_apply,
    Finset.sum_const_zero, PiLp.zero_apply]

private lemma gradScalar_zero {d : ℕ} :
    gradScalar (fun _ : SpaceVec d ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  ext x j
  simp only [gradScalar_apply, fderiv_const_apply, zero_apply, PiLp.zero_apply]

private lemma divVec_zero {d : ℕ} :
    divVec (fun _ : SpaceVec d ↦ (0 : SpaceVec d)) = fun _ ↦ 0 := by
  ext x
  simp only [divVec_def, gradVec_const, Finset.sum_const_zero]

private lemma gradVecTransposeMul_zero_right {d : ℕ} (f : SpaceVec d → SpaceVec d) :
    gradVecTransposeMul f (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext x j
  simp only [gradVecTransposeMul_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma dtVec_const {d : ℕ} (v : SpaceVec d) (t : ℝ) :
    dtVec (fun _ _ ↦ v) t = fun _ ↦ 0 := by
  ext x i
  simp only [dtVec_def, deriv_const', PiLp.zero_apply]

private lemma dtScalar_zero {d : ℕ} (t : ℝ) :
    dtScalar (fun _ (_ : SpaceVec d) ↦ (0 : ℝ)) t = fun _ ↦ 0 := by
  ext x
  simp only [dtScalar_def, deriv_const']

private lemma gradVecFrobNormSq_const {d : ℕ} (v : SpaceVec d) (x : SpaceVec d) :
    gradVecFrobNormSq (fun _ ↦ v) x = 0 := by
  simp only [gradVecFrobNormSq_def, gradVec_const, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero]

private lemma divMat_ericksenStress_const {d : ℕ} (v : SpaceVec d) (x : SpaceVec d) :
    divMat (ericksenStress (fun _ ↦ v)) x = 0 := by
  ext i
  simp only [divMat_def, ericksenStress_def, gradVec_const, mul_zero, Finset.sum_const_zero,
    fderiv_const_apply, zero_apply, PiLp.zero_apply]

private lemma isPCSAVStep_const_director {d : ℕ} (Ω : Set (SpaceVec d))
    (D : MeasureTheory.GaussGreenBundle d) (v : SpaceVec d) (sPrev sCurr sNext : ℝ)
    (hs : (1 / (2 * (1 : ℝ))) * bdf2DiffReal sNext sCurr sPrev = -(sNext / 1)) :
    IsPCSAVStep Ω D 1 1 1 1 1 1 1
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ v) (fun _ ↦ v) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) sPrev sCurr
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ v) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) sNext := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x _
    simp only [bdf2DiffVec_const, extrap2Vec_const, convectVec_zero_left, smul_zero, add_zero]
  · intro x _
    simp only [laplacianVec_const, neg_zero, zero_smul, add_zero]
  · intro x _
    simp only [bdf2DiffScalarField_zero, bdf2DiffVec_const, mul_zero, smul_zero, inner_zero_right]
  · intro x _
    simp only [bdf2DiffVec_const, extrap2Vec_const, convectVec_zero_left, divVec_zero,
      laplacianVec_const, gradScalar_zero, gradVecTransposeMul_zero_right, smul_zero, add_zero,
      sub_zero]
  · intro _ _; rfl
  · intro x _
    have hphi : (fun y : SpaceVec d ↦
        (0 : ℝ) - 0 + 1 * divVec (fun _ : SpaceVec d ↦ (0 : SpaceVec d)) y) = fun _ ↦ 0 := by
      ext y; simp only [divVec_zero, sub_self, mul_zero, add_zero]
    rw [hphi, gradScalar_zero]
    simp only [smul_zero, sub_self, add_zero]
  · intro x _; simp only [divVec_zero]
  · intro x _; simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero]
  · simp only [hs, extrap2Vec_const, convectVec_zero_left, l2InnerVec_def, inner_zero_left,
      integral_zero, sub_self, mul_zero, add_zero]

/-- Joint non-vacuity witness for `IsPCSAVStep` (`Scheme 2.1`) and
`MeasureTheory.IsGaussGreenBoundaryDomain` on the unit square
$\Omega = (0,1)^2 \subset \mathbb{R}^2$ with a nontrivial unit-length director field
$\mathbf{d} \equiv \mathbf{e}_0$ ($\|\mathbf{d}\| = 1$) and nonzero SAV variable $s = e^{-1}$. -/
theorem pcsavStep_nonvacuous_rect2 :
    ∃ (uPrev uCurr dPrev dCurr : SpaceVec 2 → SpaceVec 2)
      (pCurr : SpaceVec 2 → ℝ)
      (qPrev qCurr : SpaceVec 2 → ℝ)
      (wPrev wCurr : SpaceVec 2 → SpaceVec 2)
      (sPrev sCurr : ℝ)
      (uStar uNext dNext : SpaceVec 2 → SpaceVec 2)
      (pNext qNext : SpaceVec 2 → ℝ)
      (wNext : SpaceVec 2 → SpaceVec 2)
      (sNext : ℝ),
      IsGaussGreenBoundaryDomain (rect2 0 1 0 1) (rectGaussGreenBundle2 0 1 0 1) ∧
      (∀ x, ‖dNext x‖ = 1) ∧
      0 < sNext ∧
      IsPCSAVStep (rect2 0 1 0 1) (rectGaussGreenBundle2 0 1 0 1)
        1 1 1 1 1 1 1
        uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
        uStar uNext dNext pNext qNext wNext sNext := by
  let e₀ : SpaceVec 2 := basisVec 2 0
  let dConst : SpaceVec 2 → SpaceVec 2 := fun _ ↦ e₀
  let uZero : SpaceVec 2 → SpaceVec 2 := fun _ ↦ 0
  let pZero : SpaceVec 2 → ℝ := fun _ ↦ 0
  refine ⟨uZero, uZero, dConst, dConst, pZero, pZero, pZero, uZero, uZero, -1, 1,
    uZero, uZero, dConst, pZero, pZero, uZero, 1,
    isGaussGreenBoundaryDomain_rect2 zero_lt_one zero_lt_one,
    fun _ ↦ basisVec_norm_one 0, zero_lt_one, ?_⟩
  refine isPCSAVStep_const_director (rect2 0 1 0 1) (rectGaussGreenBundle2 0 1 0 1) e₀ (-1) 1 1 ?_
  rw [bdf2DiffReal_def]
  norm_num

/-- Joint non-vacuity witness for `IsPCSAVStep` (`Scheme 2.2`) on the 3D unit ball
$\Omega = B_1(0) \subset \mathbb{R}^3$ (`MeasureTheory.ballGaussGreenBundle3 0 1`) with nontrivial
unit-length director $\mathbf{d} \equiv \mathbf{e}_0$. -/
theorem pcsavStep_nonvacuous_ball3 :
    ∃ (uPrev uCurr dPrev dCurr : SpaceVec 3 → SpaceVec 3)
      (pCurr : SpaceVec 3 → ℝ)
      (qPrev qCurr : SpaceVec 3 → ℝ)
      (wPrev wCurr : SpaceVec 3 → SpaceVec 3)
      (sPrev sCurr : ℝ)
      (uStar uNext dNext : SpaceVec 3 → SpaceVec 3)
      (pNext qNext : SpaceVec 3 → ℝ)
      (wNext : SpaceVec 3 → SpaceVec 3)
      (sNext : ℝ),
      IsGaussGreenBoundaryDomain (Metric.ball (0 : SpaceVec 3) 1)
        (MeasureTheory.ballGaussGreenBundle3 0 1) ∧
      (∀ x, ‖dNext x‖ = 1) ∧
      IsPCSAVStep (Metric.ball (0 : SpaceVec 3) 1) (MeasureTheory.ballGaussGreenBundle3 0 1)
        1 1 1 1 1 1 1
        uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
        uStar uNext dNext pNext qNext wNext sNext := by
  let e₀ : SpaceVec 3 := basisVec 3 0
  let dConst : SpaceVec 3 → SpaceVec 3 := fun _ ↦ e₀
  let uZero : SpaceVec 3 → SpaceVec 3 := fun _ ↦ 0
  let pZero : SpaceVec 3 → ℝ := fun _ ↦ 0
  refine ⟨uZero, uZero, dConst, dConst, pZero, pZero, pZero, uZero, uZero, 0, 0,
    uZero, uZero, dConst, pZero, pZero, uZero, 0,
    MeasureTheory.isGaussGreenBoundaryDomain_ball3 0 zero_lt_one,
    fun _ ↦ basisVec_norm_one 0, ?_⟩
  refine isPCSAVStep_const_director (Metric.ball (0 : SpaceVec 3) 1)
    (MeasureTheory.ballGaussGreenBundle3 0 1) e₀ 0 0 0 ?_
  rw [bdf2DiffReal_def]
  norm_num

/-- Joint non-vacuity witness for the decoupled PCSAV subproblems `IsPCSAVDecoupledStep` on
$\Omega = (-1,1)^2 \subset \mathbb{R}^2$ (`Example 4.2` domain) with nontrivial unit director
$\mathbf{d} \equiv \mathbf{e}_0$ and $K^{n+1} = 3/5 > 0$. -/
theorem pcsavDecoupledStep_nonvacuous_rect2 :
    ∃ (uPrev uCurr dPrev dCurr : SpaceVec 2 → SpaceVec 2)
      (pCurr : SpaceVec 2 → ℝ)
      (qPrev qCurr : SpaceVec 2 → ℝ)
      (wPrev wCurr : SpaceVec 2 → SpaceVec 2)
      (sPrev sCurr : ℝ)
      (dHat dBreve uStarHat uStarBreve uHat uBreve : SpaceVec 2 → SpaceVec 2)
      (pHat pBreve : SpaceVec 2 → ℝ)
      (wHat wBreve : SpaceVec 2 → SpaceVec 2)
      (kNext : ℝ),
      IsGaussGreenBoundaryDomain (rect2 (-1) 1 (-1) 1) (rectGaussGreenBundle2 (-1) 1 (-1) 1) ∧
      0 < kNext ∧
      IsPCSAVDecoupledStep (rect2 (-1) 1 (-1) 1) (rectGaussGreenBundle2 (-1) 1 (-1) 1)
        1 1 1 1 1 1 1
        uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
        dHat dBreve uStarHat uStarBreve uHat uBreve pHat pBreve wHat wBreve kNext := by
  let e₀ : SpaceVec 2 := basisVec 2 0
  let dConst : SpaceVec 2 → SpaceVec 2 := fun _ ↦ e₀
  let uZero : SpaceVec 2 → SpaceVec 2 := fun _ ↦ 0
  let pZero : SpaceVec 2 → ℝ := fun _ ↦ 0
  let sVal : ℝ := savExp 1 1
  refine ⟨uZero, uZero, dConst, dConst, pZero, pZero, pZero, uZero, uZero, sVal, sVal,
    dConst, uZero, uZero, uZero, uZero, uZero, pZero, pZero, uZero, uZero, (3 / 5 : ℝ),
    isGaussGreenBoundaryDomain_rect2 (by norm_num) (by norm_num), by norm_num, ?_⟩
  dsimp only [dConst, uZero, pZero]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x _
    simp only [bdf2DiffVec_const, laplacianVec_const, inner_zero_right, mul_zero, zero_smul,
      smul_zero, add_zero, sub_zero]
  · intro x _
    simp only [extrap2Vec_const, convectVec_zero_left, laplacianVec_const, inner_zero_right,
      mul_zero, zero_smul, smul_zero, add_zero, sub_zero]
  · intro x _
    simp only [bdf2DiffVec_const, extrap2Vec_const, convectVec_zero_left, divVec_zero,
      laplacianVec_const, gradScalar_zero, smul_zero, add_zero, sub_zero]
  · intro _ _; rfl
  · intro x _
    simp only [extrap2Vec_const, convectVec_zero_left, divVec_zero, laplacianVec_const,
      gradVecTransposeMul_zero_right, smul_zero, add_zero, sub_zero]
  · intro _ _; rfl
  · intro x _
    have hphi : (fun y : SpaceVec 2 ↦
        (0 : ℝ) - 0 + 1 * divVec (fun _ : SpaceVec 2 ↦ (0 : SpaceVec 2)) y) = fun _ ↦ 0 := by
      ext y; simp only [divVec_zero, sub_self, mul_zero, add_zero]
    rw [hphi, gradScalar_zero]
    simp only [smul_zero, sub_self, add_zero]
  · intro x _; simp only [divVec_zero]
  · intro x _; simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero]
  · intro x _
    have hphi : (fun y : SpaceVec 2 ↦
        (0 : ℝ) + 1 * divVec (fun _ : SpaceVec 2 ↦ (0 : SpaceVec 2)) y) = fun _ ↦ 0 := by
      ext y; simp only [divVec_zero, mul_zero, add_zero]
    rw [hphi, gradScalar_zero]
    simp only [smul_zero, sub_self, add_zero]
  · intro x _; simp only [divVec_zero]
  · intro x _; simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero]
  · intro x _
    simp only [bdf2DiffVec_const, smul_zero]
  · intro x _
    simp only [extrap2Vec_const, convectVec_zero_left, add_zero, smul_zero]
  · rw [pcsavCoeffA_def, pcsavCoeffB_def]
    simp only [extrap2Vec_const, convectVec_zero_left, l2InnerVec_def, inner_zero_left,
      integral_zero, add_zero, mul_one, sVal]
    ring

/-- Joint non-vacuity witness for `IsPCSAVECTStep` (`Scheme 3.1`) on $B_1(0) \subset \mathbb{R}^3$
and `IsPCSAVECTDecoupledStep` on $(0,1)^2 \subset \mathbb{R}^2$. -/
theorem pcsavECT_schemes_nonvacuous :
    (∃ (uPrev uCurr dPrev dCurr : SpaceVec 3 → SpaceVec 3)
      (pCurr : SpaceVec 3 → ℝ)
      (qPrev qCurr : SpaceVec 3 → ℝ)
      (wPrev wCurr : SpaceVec 3 → SpaceVec 3)
      (sPrev sCurr : ℝ)
      (uStar uNext dNext : SpaceVec 3 → SpaceVec 3)
      (pNext qNext : SpaceVec 3 → ℝ)
      (wNext : SpaceVec 3 → SpaceVec 3)
      (sNext : ℝ),
      (∀ x, ‖dNext x‖ = 1) ∧
      IsPCSAVECTStep (Metric.ball (0 : SpaceVec 3) 1) (MeasureTheory.ballGaussGreenBundle3 0 1)
        1 1 1 1 1 1 1
        uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
        uStar uNext dNext pNext qNext wNext sNext) ∧
    (∃ (uPrev uCurr dPrev dCurr : SpaceVec 2 → SpaceVec 2)
      (pCurr : SpaceVec 2 → ℝ)
      (qPrev qCurr : SpaceVec 2 → ℝ)
      (wPrev wCurr : SpaceVec 2 → SpaceVec 2)
      (sPrev sCurr : ℝ)
      (dHat dBreve uStarHat uStarBreve uHat uBreve : SpaceVec 2 → SpaceVec 2)
      (pHat pBreve : SpaceVec 2 → ℝ)
      (wHat wBreve : SpaceVec 2 → SpaceVec 2)
      (kNext : ℝ),
      IsPCSAVECTDecoupledStep (rect2 0 1 0 1) (rectGaussGreenBundle2 0 1 0 1)
        1 1 1 1 1 1 1
        uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
        dHat dBreve uStarHat uStarBreve uHat uBreve pHat pBreve wHat wBreve kNext) := by
  refine ⟨?_, ?_⟩
  · let e₀ : SpaceVec 3 := basisVec 3 0
    let dConst : SpaceVec 3 → SpaceVec 3 := fun _ ↦ e₀
    let uZero : SpaceVec 3 → SpaceVec 3 := fun _ ↦ 0
    let pZero : SpaceVec 3 → ℝ := fun _ ↦ 0
    refine ⟨uZero, uZero, dConst, dConst, pZero, pZero, pZero, uZero, uZero, 0, 0,
      uZero, uZero, dConst, pZero, pZero, uZero, 0,
      fun _ ↦ basisVec_norm_one 0, ?_⟩
    dsimp only [dConst, uZero, pZero]
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro x _
      simp only [bdf2DiffVec_const, extrap2Vec_const, convectVec_zero_left, smul_zero, add_zero]
    · intro x _
      simp only [laplacianVec_const, neg_zero, zero_smul, add_zero]
    · intro x _
      simp only [bdf2DiffScalarField_zero, bdf2DiffVec_const, mul_zero, smul_zero, inner_zero_right]
    · intro x _
      simp only [bdf2DiffVec_const, extrap2Vec_const, convectVec_zero_left, laplacianVec_const,
        gradScalar_zero, gradVecTransposeMul_zero_right, smul_zero, add_zero, sub_zero]
    · intro _ _; rfl
    · intro x _
      have hphi : (fun y : SpaceVec 3 ↦
          (0 : ℝ) - 0 + 1 * divVec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) y) = fun _ ↦ 0 := by
        ext y; simp only [divVec_zero, sub_self, mul_zero, add_zero]
      rw [hphi, gradScalar_zero]
      simp only [smul_zero, sub_self, add_zero]
    · intro x _; simp only [divVec_zero]
    · intro x _; simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero]
    · rw [bdf2DiffReal_def]
      simp only [extrap2Vec_const, convectVec_zero_left, l2InnerVec_def, inner_zero_left,
        integral_zero, sub_self, mul_zero, add_zero, zero_div, neg_zero]
  · let e₀ : SpaceVec 2 := basisVec 2 0
    let dConst : SpaceVec 2 → SpaceVec 2 := fun _ ↦ e₀
    let uZero : SpaceVec 2 → SpaceVec 2 := fun _ ↦ 0
    let pZero : SpaceVec 2 → ℝ := fun _ ↦ 0
    let sVal : ℝ := savExp 1 1
    refine ⟨uZero, uZero, dConst, dConst, pZero, pZero, pZero, uZero, uZero, sVal, sVal,
      dConst, uZero, uZero, uZero, uZero, uZero, pZero, pZero, uZero, uZero, (3 / 5 : ℝ), ?_⟩
    dsimp only [dConst, uZero, pZero]
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x _
      simp only [bdf2DiffVec_const, laplacianVec_const, inner_zero_right, mul_zero, zero_smul,
        smul_zero, add_zero, sub_zero]
    · intro x _
      simp only [extrap2Vec_const, convectVec_zero_left, laplacianVec_const, inner_zero_right,
        mul_zero, zero_smul, smul_zero, add_zero, sub_zero]
    · intro x _
      simp only [bdf2DiffVec_const, laplacianVec_const, gradScalar_zero, smul_zero, add_zero,
        sub_zero]
    · intro _ _; rfl
    · intro x _
      simp only [extrap2Vec_const, convectVec_zero_left, laplacianVec_const,
        gradVecTransposeMul_zero_right, smul_zero, add_zero, sub_zero]
    · intro _ _; rfl
    · intro x _
      have hphi : (fun y : SpaceVec 2 ↦
          (0 : ℝ) - 0 + 1 * divVec (fun _ : SpaceVec 2 ↦ (0 : SpaceVec 2)) y) = fun _ ↦ 0 := by
        ext y; simp only [divVec_zero, sub_self, mul_zero, add_zero]
      rw [hphi, gradScalar_zero]
      simp only [smul_zero, sub_self, add_zero]
    · intro x _; simp only [divVec_zero]
    · intro x _; simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero]
    · intro x _
      have hphi : (fun y : SpaceVec 2 ↦
          (0 : ℝ) + 1 * divVec (fun _ : SpaceVec 2 ↦ (0 : SpaceVec 2)) y) = fun _ ↦ 0 := by
        ext y; simp only [divVec_zero, mul_zero, add_zero]
      rw [hphi, gradScalar_zero]
      simp only [smul_zero, sub_self, add_zero]
    · intro x _; simp only [divVec_zero]
    · intro x _; simp only [PiLp.zero_apply, zero_mul, Finset.sum_const_zero]
    · intro x _
      simp only [bdf2DiffVec_const, smul_zero]
    · intro x _
      simp only [extrap2Vec_const, convectVec_zero_left, add_zero, smul_zero]
    · rw [pcsavECTCoeffA_def, pcsavECTCoeffB_def]
      simp only [extrap2Vec_const, convectVec_zero_left, l2InnerVec_def, inner_zero_left,
        integral_zero, add_zero, mul_zero, mul_one, sVal]
      ring

/-- Joint non-vacuity witness for the continuous Ericksen–Leslie systems
(`IsSimplifiedEricksenLeslie`, `IsPenalizedEricksenLeslie`, `IsAuxiliaryEricksenLeslie`,
`IsSAVEricksenLeslie`, `IsECTSAVEricksenLeslie`) and the first-step Euler scheme
(`IsFirstStepScheme`) on $\Omega = (0,1)^2 \subset \mathbb{R}^2$ with unit director
$\mathbf{d} \equiv \mathbf{e}_0$. -/
theorem continuousAndFirstStep_nonvacuous_rect2 :
    ∃ (u dField w : ℝ → SpaceVec 2 → SpaceVec 2) (p q : ℝ → SpaceVec 2 → ℝ) (s : ℝ → ℝ),
      (∀ t x, ‖dField t x‖ = 1) ∧
      IsSimplifiedEricksenLeslie (rect2 0 1 0 1) 1 1 1 u dField p 0 ∧
      IsPenalizedEricksenLeslie (rect2 0 1 0 1) 1 1 1 1 u dField p 0 ∧
      IsAuxiliaryEricksenLeslie (rect2 0 1 0 1) 1 1 1 1 u dField w p 0 ∧
      IsSAVEricksenLeslie (rect2 0 1 0 1) 1 1 1 1 1 u dField w p q s 0 ∧
      IsECTSAVEricksenLeslie (rect2 0 1 0 1) 1 1 1 1 1 u dField w p q s 0 ∧
      IsFirstStepScheme (rect2 0 1 0 1) (rectGaussGreenBundle2 0 1 0 1)
        1 1 1 1 1 (u 0) (dField 0) (u 1) (dField 1) (p 1) := by
  let e₀ : SpaceVec 2 := basisVec 2 0
  let dField : ℝ → SpaceVec 2 → SpaceVec 2 := fun _ _ ↦ e₀
  let u : ℝ → SpaceVec 2 → SpaceVec 2 := fun _ _ ↦ 0
  let p : ℝ → SpaceVec 2 → ℝ := fun _ _ ↦ 0
  let s : ℝ → ℝ := fun t ↦ savExp t 1
  have hpen0 : glPenaltyForce 1 e₀ = 0 := by
    rw [glPenaltyForce_def, basisVec_norm_one]
    norm_num
  have hpenE0 : glPenaltyForceEuler 1 e₀ e₀ = 0 := by
    rw [glPenaltyForceEuler_def, basisVec_norm_one]
    norm_num
  have hds : deriv s 0 = -(s 0 / 1) := by
    have hd := deriv_savExp 0 1
    simpa only [s, div_one] using hd
  refine ⟨u, dField, u, p, p, s, fun _ _ ↦ basisVec_norm_one 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [dField, u, p]
    intro x _
    refine ⟨?_, ?_, ?_, basisVec_norm_one 0⟩
    · simp only [dtVec_const, convectVec_zero_left, laplacianVec_const, gradVecFrobNormSq_const,
        mul_zero, zero_smul, add_zero, sub_zero, smul_zero]
    · simp only [dtVec_const, convectVec_zero_left, laplacianVec_const, gradScalar_zero,
        divMat_ericksenStress_const, add_zero, sub_zero, smul_zero]
    · simp only [divVec_zero]
  · dsimp only [dField, u, p]
    intro x _
    refine ⟨?_, ?_, ?_⟩
    · simp only [dtVec_const, convectVec_zero_left, laplacianVec_const, hpen0, neg_zero, smul_zero,
        add_zero]
    · simp only [dtVec_const, convectVec_zero_left, laplacianVec_const, gradScalar_zero,
        divMat_ericksenStress_const, add_zero, sub_zero, smul_zero]
    · simp only [divVec_zero]
  · dsimp only [dField, u, p]
    intro x _
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [dtVec_const, convectVec_zero_left, smul_zero, add_zero]
    · simp only [laplacianVec_const, hpen0, neg_zero, add_zero]
    · simp only [dtVec_const, convectVec_zero_left, laplacianVec_const, gradScalar_zero,
        gradVecTransposeMul_zero_right, add_zero, sub_zero, smul_zero]
    · simp only [divVec_zero]
  · refine ⟨?_, ?_⟩
    · dsimp only [dField, u, p]
      intro x _
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [dtVec_const, convectVec_zero_left, smul_zero, add_zero]
      · simp only [laplacianVec_const, neg_zero, zero_smul, add_zero]
      · simp only [dtScalar_zero, dtVec_const, mul_zero, inner_zero_right]
      · simp only [dtVec_const, convectVec_zero_left, divVec_zero, laplacianVec_const,
          gradScalar_zero, gradVecTransposeMul_zero_right, add_zero, sub_zero, smul_zero]
      · simp only [divVec_zero]
    · simp only [hds, dField, u, convectVec_zero_left, gradVecTransposeMul_zero_right,
        l2InnerVec_def, inner_zero_left, integral_zero, sub_self, mul_zero, add_zero]
  · refine ⟨?_, ?_⟩
    · dsimp only [dField, u, p]
      intro x _
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [dtVec_const, convectVec_zero_left, smul_zero, add_zero]
      · simp only [laplacianVec_const, neg_zero, zero_smul, add_zero]
      · simp only [dtScalar_zero, dtVec_const, mul_zero, inner_zero_right]
      · simp only [dtVec_const, convectVec_zero_left, laplacianVec_const, gradScalar_zero,
          gradVecTransposeMul_zero_right, add_zero, sub_zero, smul_zero]
      · simp only [divVec_zero]
    · simp only [hds, dField, u, convectVec_zero_left, gradVecTransposeMul_zero_right,
        l2InnerVec_def, inner_zero_left, integral_zero, sub_self, mul_zero, add_zero]
  · dsimp only [dField, u, p]
    refine ⟨fun x _ ↦ ?_, fun _ _ ↦ rfl, fun x _ ↦ ?_⟩
    · simp only [hpenE0, convectVec_zero_left, laplacianVec_const, gradScalar_zero, divVec_zero,
        gradVecTransposeMul_zero_right, sub_self, smul_zero, add_zero, and_self]
    · simp only [sub_self, mul_zero, Finset.sum_const_zero]

end JointNonVacuityWitnesses

end Papers.arxiv_2503_19424

