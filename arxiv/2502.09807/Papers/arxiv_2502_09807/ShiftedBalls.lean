module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
public import PaperLib.MeasureTheory.Geometric.WeightedJarnikDim
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
import PaperLib.MeasureTheory.Geometric.GaugeAhlfors
import PaperLib.MeasureTheory.Geometric.MassTransference
import PaperLib.MeasureTheory.Geometric.MassTransferenceTree
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Shifted Mass Transference Principle for Balls on Product Ahlfors-Regular Spaces

Product Ahlfors-regular metric-measure spaces, Cassels's scaling lemma for balls, the
Beresnevich--Velani Mass Transference Principle on product Ahlfors-regular spaces, and its shifted
extension for translated shrinking balls.

## Main declarations

- `Papers.arxiv_2502_09807.IsAhlforsProbFactor`, `Papers.arxiv_2502_09807.prodSet`,
  `Papers.arxiv_2502_09807.prodMeasure`, `Papers.arxiv_2502_09807.prodRect`,
  `Papers.arxiv_2502_09807.prodRectPow`
- `Papers.arxiv_2502_09807.isProbabilityMeasure_prodMeasure`,
  `Papers.arxiv_2502_09807.prodMeasure_compl_eq_zero`,
  `Papers.arxiv_2502_09807.isAhlforsRegularUpTo_prodMeasure`,
  `Papers.arxiv_2502_09807.isAhlforsProbFactor_unitInterval`,
  `Papers.arxiv_2502_09807.prodSet_unitInterval_eq`,
  `Papers.arxiv_2502_09807.prodMeasure_unitInterval_eq`
- `Papers.arxiv_2502_09807.gaugeHausdorffMeasure_ball_inter_prodSet_limsup_eq`,
  `Papers.arxiv_2502_09807.gaugeHausdorffMeasure_prodSet_inter_limsup_eq`
- `Papers.arxiv_2502_09807.measure_limsup_ball_diff_eq_zero_eventually`,
  `Papers.arxiv_2502_09807.measure_limsup_ball_eq_eventually`,
  `Papers.arxiv_2502_09807.measure_limsup_ball_diff_eq_zero`,
  `Papers.arxiv_2502_09807.measure_limsup_ball_eq`
- `Papers.arxiv_2502_09807.gaugeHausdorffMeasure_ball_inter_prodSet_limsup_shift_eq`,
  `Papers.arxiv_2502_09807.gaugeHausdorffMeasure_prodSet_inter_limsup_shift_eq`

## Source correspondence

- `main.tex` (`arXiv:2502.09807`, Section 3 `\label{prelim}`):
  - `\label{MTP}`: Beresnevich--Velani Mass Transference Principle on product Ahlfors-regular
    spaces (`gaugeHausdorffMeasure_ball_inter_prodSet_limsup_eq`,
    `gaugeHausdorffMeasure_prodSet_inter_limsup_eq`).
  - `\label{CI_balls}`: Cassels's scaling lemma for balls
    (`measure_limsup_ball_diff_eq_zero_eventually`, `measure_limsup_ball_eq_eventually`,
    `measure_limsup_ball_diff_eq_zero`, `measure_limsup_ball_eq`).
  - `\label{new}`: Shifted Mass Transference Principle for balls
    (`gaugeHausdorffMeasure_ball_inter_prodSet_limsup_shift_eq`,
    `gaugeHausdorffMeasure_prodSet_inter_limsup_shift_eq`).

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09807

/-! ### Product Ahlfors-Regular Space Setup -/

section ProductSetup

/-- A metric-measure factor `(X, μ, δ)` in the product Ahlfors-regular setup: `X` is a bounded,
locally compact subset of `α`, `μ` is a Borel probability measure with `Measure.support μ = X`,
`δ > 0`, and `μ` is uniformly locally Ahlfors `δ`-regular on `X`. -/
def IsAhlforsProbFactor {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (X : Set α) (μ : Measure α) (δ : ℝ) : Prop :=
  Bornology.IsBounded X ∧
    (∀ z ∈ X, ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (X ∩ Metric.closedBall z ρ)) ∧
    IsProbabilityMeasure μ ∧
    Measure.support μ = X ∧
    0 < δ ∧
    ∃ c₁ c₂ : ℝ, ∃ R₀ : ℝ≥0∞, MeasureTheory.IsAhlforsRegularUpTo μ δ c₁ c₂ R₀ X

/-- Definitional unfolding of `MeasureTheory.IsAhlforsProbFactor`. -/
theorem isAhlforsProbFactor_def {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (X : Set α) (μ : Measure α) (δ : ℝ) :
    IsAhlforsProbFactor X μ δ =
      (Bornology.IsBounded X ∧
        (∀ z ∈ X, ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (X ∩ Metric.closedBall z ρ)) ∧
        IsProbabilityMeasure μ ∧
        Measure.support μ = X ∧
        0 < δ ∧
        ∃ c₁ c₂ : ℝ, ∃ R₀ : ℝ≥0∞, MeasureTheory.IsAhlforsRegularUpTo μ δ c₁ c₂ R₀ X) := rfl

@[simp, grind =]
theorem isAhlforsProbFactor_iff {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {X : Set α} {μ : Measure α} {δ : ℝ} :
    IsAhlforsProbFactor X μ δ ↔
      Bornology.IsBounded X ∧
        (∀ z ∈ X, ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (X ∩ Metric.closedBall z ρ)) ∧
        IsProbabilityMeasure μ ∧
        Measure.support μ = X ∧
        0 < δ ∧
        ∃ c₁ c₂ : ℝ, ∃ R₀ : ℝ≥0∞, MeasureTheory.IsAhlforsRegularUpTo μ δ c₁ c₂ R₀ X := Iff.rfl

/-- Boundedness projection from `IsAhlforsProbFactor`. -/
theorem IsAhlforsProbFactor.isBounded {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ) :
    Bornology.IsBounded X := h.1

/-- Local compactness projection from `IsAhlforsProbFactor`. -/
theorem IsAhlforsProbFactor.exists_isCompact_inter_closedBall {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ)
    {z : α} (hz : z ∈ X) : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (X ∩ Metric.closedBall z ρ) :=
  h.2.1 z hz

/-- Probability-measure projection from `IsAhlforsProbFactor`. -/
theorem IsAhlforsProbFactor.isProbabilityMeasure {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ) :
    IsProbabilityMeasure μ := h.2.2.1

/-- Support equality `Measure.support μ = X` from `IsAhlforsProbFactor`. -/
theorem IsAhlforsProbFactor.support_eq {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ) :
    Measure.support μ = X := h.2.2.2.1

/-- Strict positivity `0 < δ` of the regularity exponent in `IsAhlforsProbFactor`. -/
theorem IsAhlforsProbFactor.δ_pos {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ) : 0 < δ :=
  h.2.2.2.2.1

/-- Ahlfors-regularity projection from `IsAhlforsProbFactor`. -/
theorem IsAhlforsProbFactor.exists_isAhlforsRegularUpTo {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ) :
    ∃ c₁ c₂ : ℝ, ∃ R₀ : ℝ≥0∞, MeasureTheory.IsAhlforsRegularUpTo μ δ c₁ c₂ R₀ X :=
  h.2.2.2.2.2

/-- Closedness of `X` from `Measure.support μ = X`. -/
theorem IsAhlforsProbFactor.isClosed {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ) : IsClosed X :=
  h.support_eq ▸ μ.isClosed_support

/-- Complement nullity `μ Xᶜ = 0` on a separable pseudometric space. -/
theorem IsAhlforsProbFactor.measure_compl_eq_zero {α : Type*} [PseudoMetricSpace α]
    [SeparableSpace α] [MeasurableSpace α]
    {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ) : μ Xᶜ = 0 := by
  have : SecondCountableTopology α := UniformSpace.secondCountable_of_separable α
  rw [← h.support_eq]
  exact μ.measure_compl_support

/-- Full measure `μ X = 1` on a separable Borel pseudometric space. -/
theorem IsAhlforsProbFactor.measure_eq_one {α : Type*} [PseudoMetricSpace α]
    [SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ) : μ X = 1 := by
  have := h.isProbabilityMeasure
  have hsum := measure_add_measure_compl (μ := μ) (s := X) h.isClosed.measurableSet
  rw [h.measure_compl_eq_zero, add_zero, measure_univ] at hsum
  exact hsum

/-- Nonemptiness of `X` on a separable Borel pseudometric space. -/
theorem IsAhlforsProbFactor.nonempty {α : Type*} [PseudoMetricSpace α]
    [SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    {X : Set α} {μ : Measure α} {δ : ℝ} (h : IsAhlforsProbFactor X μ δ) : X.Nonempty :=
  nonempty_of_measure_ne_zero (by rw [h.measure_eq_one]; exact one_ne_zero)

/-- Cartesian product `∏_{j=1}^n X_j` inside the sup-norm product space `∀ j, E j`. -/
def prodSet {n : ℕ} {E : Fin n → Type*} (X : ∀ j, Set (E j)) : Set (∀ j, E j) :=
  Set.univ.pi X

/-- Definitional unfolding of `MeasureTheory.prodSet`. -/
theorem prodSet_def {n : ℕ} {E : Fin n → Type*} (X : ∀ j, Set (E j)) :
    prodSet X = Set.univ.pi X := rfl

@[simp, grind =]
theorem mem_prodSet_iff {n : ℕ} {E : Fin n → Type*} {X : ∀ j, Set (E j)} {x : ∀ j, E j} :
    x ∈ prodSet X ↔ ∀ j, x j ∈ X j := by
  simp [prodSet_def]

/-- Product measure `∏_{j=1}^n μ_j` on `∀ j, E j`. -/
noncomputable def prodMeasure {n : ℕ} {E : Fin n → Type*} [∀ j, MeasurableSpace (E j)]
    (μ : ∀ j, Measure (E j)) : Measure (∀ j, E j) :=
  Measure.pi μ

/-- Definitional unfolding of `MeasureTheory.prodMeasure`. -/
theorem prodMeasure_def {n : ℕ} {E : Fin n → Type*} [∀ j, MeasurableSpace (E j)]
    (μ : ∀ j, Measure (E j)) : prodMeasure μ = Measure.pi μ := rfl

@[simp]
theorem prodMeasure_pi {n : ℕ} {E : Fin n → Type*} [∀ j, MeasurableSpace (E j)]
    (μ : ∀ j, Measure (E j)) [∀ j, SigmaFinite (μ j)] (s : ∀ j, Set (E j)) :
    (prodMeasure μ) (Set.univ.pi s) = ∏ j : Fin n, (μ j) (s j) := by
  rw [prodMeasure_def, Measure.pi_pi]

/-- Open hyperrectangle `R(x, r) = ∏_{j=1}^n B(x_j, r_j)` in the product space `∀ j, E j`. -/
def prodRect {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (x : ∀ j, E j) (r : Fin n → ℝ) : Set (∀ j, E j) :=
  Set.univ.pi fun j ↦ Metric.ball (x j) (r j)

/-- Definitional unfolding of `MeasureTheory.prodRect`. -/
theorem prodRect_def {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (x : ∀ j, E j) (r : Fin n → ℝ) :
    prodRect x r = Set.univ.pi fun j ↦ Metric.ball (x j) (r j) := rfl

@[simp, grind =]
theorem mem_prodRect_iff {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    {x y : ∀ j, E j} {r : Fin n → ℝ} :
    y ∈ prodRect x r ↔ ∀ j, dist (y j) (x j) < r j := by
  simp [prodRect_def]

/-- When all coordinate radii equal `r > 0`, `prodRect x (fun _ ↦ r)` coincides with the open ball
`Metric.ball x r` in the sup metric on `∀ j, E j`. -/
theorem prodRect_const {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (x : ∀ j, E j) {r : ℝ} (hr : 0 < r) :
    prodRect x (fun _ ↦ r) = Metric.ball x r := by
  ext y; simp [mem_prodRect_iff, Metric.mem_ball, dist_pi_lt_iff hr]

/-- Power-scaled open hyperrectangle `R(x, r^a) = ∏_{j=1}^n B(x_j, r^{a_j})`. -/
noncomputable def prodRectPow {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (x : ∀ j, E j) (r : ℝ) (a : Fin n → ℝ) : Set (∀ j, E j) :=
  prodRect x (fun j ↦ r ^ a j)

/-- Definitional unfolding of `MeasureTheory.prodRectPow`. -/
theorem prodRectPow_def {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (x : ∀ j, E j) (r : ℝ) (a : Fin n → ℝ) :
    prodRectPow x r a = prodRect x (fun j ↦ r ^ a j) := rfl

@[simp, grind =]
theorem mem_prodRectPow_iff {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    {x y : ∀ j, E j} {r : ℝ} {a : Fin n → ℝ} :
    y ∈ prodRectPow x r a ↔ ∀ j, dist (y j) (x j) < r ^ a j := by
  simp [prodRectPow_def]

/-- The product measure `prodMeasure μ` of Ahlfors probability factors is a probability measure. -/
theorem isProbabilityMeasure_prodMeasure {n : ℕ} {E : Fin n → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, MeasurableSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j)) :
    IsProbabilityMeasure (prodMeasure μ) := by
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  rw [prodMeasure_def]; infer_instance

/-- Complement nullity `(prodMeasure μ) (prodSet X)ᶜ = 0` for Ahlfors probability factors. -/
theorem prodMeasure_compl_eq_zero {n : ℕ} {E : Fin n → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j)) :
    (prodMeasure μ) (prodSet X)ᶜ = 0 := by
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have : IsProbabilityMeasure (prodMeasure μ) := isProbabilityMeasure_prodMeasure hX
  have hmeas : MeasurableSet (prodSet X) :=
    MeasurableSet.univ_pi fun j ↦ (hX j).isClosed.measurableSet
  have hprod : (prodMeasure μ) (prodSet X) = 1 := by
    rw [prodSet_def, prodMeasure_pi]
    exact Finset.prod_eq_one fun j _ ↦ (hX j).measure_eq_one
  have hsum := measure_add_measure_compl (μ := prodMeasure μ) hmeas
  rw [hprod, measure_univ] at hsum
  exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hsum)

private lemma isBounded_prodSet {n : ℕ} {E : Fin n → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, MeasurableSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j)) :
    Bornology.IsBounded (prodSet X) :=
  Bornology.isBounded_pi.mpr (Or.inr fun j ↦ (hX j).isBounded)

private lemma closedBall_pi_eq {n : ℕ} {E : Fin n → Type*} [∀ j, PseudoMetricSpace (E j)]
    (z : ∀ j, E j) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall z r = Set.univ.pi fun j ↦ Metric.closedBall (z j) r := by
  ext y; simp [Metric.mem_closedBall, dist_pi_le_iff hr]

private lemma exists_isCompact_prodSet_inter_closedBall {n : ℕ} {E : Fin n → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, MeasurableSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {z : ∀ j, E j} (hz : z ∈ prodSet X) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (prodSet X ∩ Metric.closedBall z ρ) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, one_pos, Set.Subsingleton.isCompact fun a _ b _ ↦ funext fun j ↦ Fin.elim0 j⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    choose ρ_fn hρ_pos hρ_comp using fun j ↦
      (hX j).exists_isCompact_inter_closedBall (mem_prodSet_iff.mp hz j)
    let ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_fn
    have hρ : 0 < ρ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hρ_pos j
    refine ⟨ρ, hρ, ?_⟩
    rw [show prodSet X ∩ Metric.closedBall z ρ =
        Set.univ.pi fun j ↦ X j ∩ Metric.closedBall (z j) ρ by
      rw [prodSet_def, closedBall_pi_eq z hρ.le, ← Set.pi_inter_distrib]]
    refine isCompact_univ_pi fun j ↦ ?_
    have hj_sub : X j ∩ Metric.closedBall (z j) ρ =
        (X j ∩ Metric.closedBall (z j) (ρ_fn j)) ∩ Metric.closedBall (z j) ρ := by
      ext w; simp only [mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Metric.closedBall_subset_closedBall
        (Finset.inf'_le ρ_fn (Finset.mem_univ j)) h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hj_sub]; exact (hρ_comp j).inter_right Metric.isClosed_closedBall

/-- Product Ahlfors regularity: if each factor `μ j` is Ahlfors `(δ j, c₁ j, c₂ j)`-regular on
`X j` up to scale `R₀ j`, then `prodMeasure μ` is Ahlfors `(∑ j, δ j, ∏ j, c₁ j, ∏ j, c₂ j)`-regular
on `prodSet X` up to scale `Finset.univ.inf R₀`. -/
theorem isAhlforsRegularUpTo_prodMeasure {n : ℕ} {E : Fin n → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, MeasurableSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} [∀ j, SigmaFinite (μ j)]
    {δ c₁ c₂ : Fin n → ℝ} {R₀ : Fin n → ℝ≥0∞}
    (hreg : ∀ j, MeasureTheory.IsAhlforsRegularUpTo (μ j) (δ j) (c₁ j) (c₂ j) (R₀ j) (X j)) :
    MeasureTheory.IsAhlforsRegularUpTo (prodMeasure μ) (∑ j : Fin n, δ j)
      (∏ j : Fin n, c₁ j) (∏ j : Fin n, c₂ j) (Finset.univ.inf R₀) (prodSet X) := by
  have hinf_pos : ∀ s : Finset (Fin n), 0 < s.inf R₀ := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih => simp [lt_min_iff, (hreg a).R₀_pos, ih]
  refine ⟨Finset.sum_nonneg fun j _ ↦ (hreg j).nonneg_dim,
    Finset.prod_pos fun j _ ↦ (hreg j).c₁_pos,
    Finset.prod_pos fun j _ ↦ (hreg j).c₂_pos,
    hinf_pos Finset.univ, fun x hx r hr hrR ↦ ?_⟩
  have hr_lt : ∀ j : Fin n, ENNReal.ofReal r < R₀ j := fun j ↦
    hrR.trans_le (Finset.inf_le (Finset.mem_univ j))
  rw [show prodSet X ∩ Metric.closedBall x r =
      Set.univ.pi fun j ↦ X j ∩ Metric.closedBall (x j) r by
    rw [prodSet_def, closedBall_pi_eq x hr.le, ← Set.pi_inter_distrib], prodMeasure_pi]
  have hlow_prod : ENNReal.ofReal ((∏ j : Fin n, c₁ j) * r ^ (∑ j : Fin n, δ j)) =
      ∏ j : Fin n, ENNReal.ofReal (c₁ j * r ^ δ j) := by
    rw [Real.rpow_sum_of_pos hr, ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        mul_nonneg (hreg j).c₁_pos.le (Real.rpow_nonneg hr.le _)]
  have hup_prod : ENNReal.ofReal ((∏ j : Fin n, c₂ j) * r ^ (∑ j : Fin n, δ j)) =
      ∏ j : Fin n, ENNReal.ofReal (c₂ j * r ^ δ j) := by
    rw [Real.rpow_sum_of_pos hr, ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        mul_nonneg (hreg j).c₂_pos.le (Real.rpow_nonneg hr.le _)]
  rw [hlow_prod, hup_prod]
  refine ⟨?_, ?_⟩
  · gcongr with j; exact (hreg j).le_measure_inter_closedBall (mem_prodSet_iff.mp hx j) hr (hr_lt j)
  · gcongr with j; exact (hreg j).measure_inter_closedBall_le (mem_prodSet_iff.mp hx j) hr (hr_lt j)

/-- Unit interval witness: `([0, 1], volume.restrict [0, 1], 1)` is an Ahlfors probability
factor. -/
theorem isAhlforsProbFactor_unitInterval :
    IsAhlforsProbFactor (Set.Icc (0 : ℝ) 1) ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      1 := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  have hsupp : μ₀.support = Set.Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · exact (Measure.support_restrict_subset (μ := volume) (s := Set.Icc 0 1)).trans
        (inter_subset_left.trans_eq isClosed_Icc.closure_eq)
    · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ μ₀.support := by
        have h1 := Measure.interior_inter_support (μ := (volume : Measure ℝ)) (s := Set.Icc 0 1)
        rwa [interior_Icc, Measure.support_eq_univ, inter_univ] at h1
      simpa [closure_Ioo (zero_ne_one' ℝ)] using (closure_mono hsub).trans
        μ₀.isClosed_support.closure_eq.subset
  refine ⟨Metric.isBounded_Icc 0 1,
    fun z _ ↦ ⟨1, one_pos, isCompact_Icc.inter_right Metric.isClosed_closedBall⟩,
    hprob, hsupp, one_pos, 1, 2, 1, zero_le_one, one_pos, two_pos, zero_lt_one,
    fun x hx r hr hr1 ↦ ?_⟩
  have hr_le1 : r ≤ 1 := (ENNReal.ofReal_lt_one.mp hr1).le
  have hg := isGaugeAhlforsRegularUpTo_volume_Icc
  have hinter : μ₀ (Set.Icc 0 1 ∩ Metric.closedBall x r) = μ₀ (Metric.closedBall x r) := by
    rw [Measure.restrict_apply (measurableSet_Icc.inter measurableSet_closedBall),
      Measure.restrict_apply measurableSet_closedBall, inter_comm (Set.Icc 0 1), inter_assoc,
      inter_self]
  rw [hinter, Real.rpow_one]
  exact ⟨hg.le_measure_closedBall hx hr hr_le1, hg.measure_closedBall_le hx hr hr_le1⟩

/-- The product of `n` copies of `[0, 1]` equals `Set.Icc (0 : Fin n → ℝ) 1`. -/
theorem prodSet_unitInterval_eq (n : ℕ) :
    prodSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) = Set.Icc (0 : Fin n → ℝ) 1 := by
  ext x; simp only [mem_prodSet_iff, Set.mem_Icc, Pi.le_def]
  exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩⟩

/-- The product of `n` copies of `volume.restrict [0, 1]` equals Lebesgue measure restricted to the
unit cube `[0, 1]^n`. -/
theorem prodMeasure_unitInterval_eq (n : ℕ) :
    prodMeasure (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.Icc (0 : Fin n → ℝ) 1) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ isAhlforsProbFactor_unitInterval.isProbabilityMeasure
  have : ∀ _ : Fin n, SigmaFinite ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ inferInstance
  rw [prodMeasure_def]
  refine Measure.pi_eq
    (μ := fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← prodSet_unitInterval_eq, prodSet_def,
    ← Set.pi_inter_distrib, volume_pi_pi]
  exact Finset.prod_congr rfl fun j _ ↦ (Measure.restrict_apply (hs j)).symm

end ProductSetup

/-! ### Fine-Scale Vitali Density and Single-Space Cassels Helper -/

section CasselsHelper

private lemma measure_diff_eq_zero_of_forall_fine_pos_density {α : Type*}
    [PseudoMetricSpace α] [SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {K F₀ E : Set α}
    (hD : MeasureTheory.IsLocallyDoublingOn ν K) (hF₀ : F₀ ⊆ K)
    (hE : NullMeasurableSet E ν) {c : ℝ} (hc : 0 < c)
    (hdens : ∀ y ∈ F₀, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧
      ENNReal.ofReal c * ν (Metric.ball y r) ≤ ν (E ∩ Metric.ball y r)) :
    ν (F₀ \ E) = 0 := by
  classical
  obtain ⟨C₅, hC₅_pos, hfive⟩ := hD.ball_five_mul_le
  set F : Set α := F₀ \ E
  set H : Set α := toMeasurable ν F \ E
  have hFH : F ⊆ H := fun x hx ↦ ⟨subset_toMeasurable ν F hx, hx.2⟩
  have hH_meas : NullMeasurableSet H ν := (measurableSet_toMeasurable ν F).nullMeasurableSet.diff hE
  have hstep : ∀ ε : ℝ≥0∞, ε ≠ 0 → ENNReal.ofReal c * ν F ≤ ENNReal.ofReal C₅ * ε := by
    intro ε hε
    obtain ⟨V, hHV, hV_open, hνV⟩ := H.exists_isOpen_lt_add (measure_ne_top ν H) hε
    have hEV_sub : E ∩ V ⊆ V \ H := fun y ⟨hyE, hyV⟩ ↦ ⟨hyV, fun hyH ↦ hyH.2 hyE⟩
    have hEV_le : ν (E ∩ V) ≤ ε :=
      (measure_mono hEV_sub).trans
        (measure_sdiff_lt_of_lt_add hH_meas hHV (measure_ne_top ν H) hνV).le
    have hrad : ∀ x ∈ F, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Metric.ball x r ⊆ V ∧
        ν (Metric.ball x (5 * r)) ≤ ENNReal.ofReal C₅ * ν (Metric.ball x r) ∧
        ENNReal.ofReal c * ν (Metric.ball x r) ≤ ν (E ∩ Metric.ball x r) := by
      intro x hx
      obtain ⟨δ, hδ_pos, hδV⟩ := Metric.isOpen_iff.mp hV_open x (hHV (hFH hx))
      obtain ⟨r₀, hr₀_pos, h5⟩ := hfive x (hF₀ hx.1)
      obtain ⟨r, hr_pos, hr_le, h1⟩ :=
        hdens x hx.1 (min 1 (min (δ / 2) r₀)) (lt_min one_pos (lt_min (half_pos hδ_pos) hr₀_pos))
      have hr_δ : r < δ := by
        linarith [hr_le.trans ((min_le_right _ _).trans (min_le_left _ _)), hδ_pos]
      exact ⟨r, hr_pos, hr_le.trans (min_le_left _ _), (Metric.ball_subset_ball hr_δ.le).trans hδV,
        h5 r hr_pos (hr_le.trans ((min_le_right _ _).trans (min_le_right _ _))), h1⟩
    let r_fn : α → ℝ := fun x ↦ if hx : x ∈ F then (hrad x hx).choose else 0
    have hr_spec : ∀ x ∈ F, 0 < r_fn x ∧ r_fn x ≤ 1 ∧ Metric.ball x (r_fn x) ⊆ V ∧
        ν (Metric.ball x (5 * r_fn x)) ≤ ENNReal.ofReal C₅ * ν (Metric.ball x (r_fn x)) ∧
        ENNReal.ofReal c * ν (Metric.ball x (r_fn x)) ≤ ν (E ∩ Metric.ball x (r_fn x)) :=
      fun x hx ↦ by simp only [r_fn, hx, ↓reduceDIte]; exact (hrad x hx).choose_spec
    obtain ⟨u, huF, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball F id r_fn 1
        (fun x hx ↦ (hr_spec x hx).2.1) 5 (by norm_num)
    have hu_cnt : u.Countable := hu_disj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ ⟨x, Metric.mem_ball_self (hr_spec x (huF hx)).1⟩)
    have hF_cov : F ⊆ ⋃ y ∈ u, Metric.ball y (5 * r_fn y) := fun x hx ↦ by
      obtain ⟨y, hyu, hxy⟩ := hu_cov x hx
      exact mem_biUnion hyu (hxy (Metric.mem_ball_self (hr_spec x hx).1))
    have hdisj_E : u.Pairwise (AEDisjoint ν on fun y ↦ E ∩ Metric.ball y (r_fn y)) :=
      (hu_disj.mono fun _ ↦ inter_subset_right).aedisjoint
    have hmeas_E : ∀ y ∈ u, NullMeasurableSet (E ∩ Metric.ball y (r_fn y)) ν :=
      fun _ _ ↦ hE.inter Metric.isOpen_ball.measurableSet.nullMeasurableSet
    have h_union_sub : (⋃ y ∈ u, E ∩ Metric.ball y (r_fn y)) ⊆ E ∩ V :=
      iUnion₂_subset fun y hy ↦ inter_subset_inter_right E (hr_spec y (huF hy)).2.2.1
    have hsum_le :
        ν (⋃ y ∈ u, Metric.ball y (5 * r_fn y)) ≤ ∑' y : u, ν (Metric.ball y (5 * r_fn y)) := by
      have := hu_cnt.toEncodable; rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
    calc ENNReal.ofReal c * ν F
        ≤ ENNReal.ofReal c * ν (⋃ y ∈ u, Metric.ball y (5 * r_fn y)) := by gcongr
      _ ≤ ENNReal.ofReal c * ∑' y : u, ν (Metric.ball y (5 * r_fn y)) := by gcongr
      _ ≤ ENNReal.ofReal c * ∑' y : u, (ENNReal.ofReal C₅ * ν (Metric.ball y (r_fn y))) := by
          gcongr with y; exact (hr_spec y (huF y.2)).2.2.2.1
      _ = ENNReal.ofReal C₅ * ∑' y : u, (ENNReal.ofReal c * ν (Metric.ball y (r_fn y))) := by
          simp_rw [ENNReal.tsum_mul_left]; ring
      _ ≤ ENNReal.ofReal C₅ * ∑' y : u, ν (E ∩ Metric.ball y (r_fn y)) := by
          gcongr with y; exact (hr_spec y (huF y.2)).2.2.2.2
      _ = ENNReal.ofReal C₅ * ν (⋃ y ∈ u, E ∩ Metric.ball y (r_fn y)) := by
          rw [measure_biUnion₀ hu_cnt hdisj_E hmeas_E]
      _ ≤ ENNReal.ofReal C₅ * ν (E ∩ V) := by gcongr
      _ ≤ ENNReal.ofReal C₅ * ε := by gcongr
  have hprod_zero : ENNReal.ofReal c * ν F = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
    have hC₅_ne0 : ENNReal.ofReal C₅ ≠ 0 := (ENNReal.ofReal_pos.mpr hC₅_pos).ne'
    have hε_ne0 : (δ : ℝ≥0∞) / ENNReal.ofReal C₅ ≠ 0 := by
      simp [ENNReal.div_eq_zero_iff, hδ.ne', ENNReal.ofReal_ne_top]
    simpa [ENNReal.mul_div_cancel hC₅_ne0 ENNReal.ofReal_ne_top] using hstep _ hε_ne0
  exact (mul_eq_zero.mp hprod_zero).resolve_left (ENNReal.ofReal_pos.mpr hc).ne'

private lemma cassels_balls_single {α : Type*}
    [PseudoMetricSpace α] [SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {K : Set α} {δ c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (hreg : MeasureTheory.IsAhlforsRegularUpTo ν δ c₁ c₂ R₀ K) (hK : ν Kᶜ = 0)
    {x : ℕ → α} (hx : ∀ i, x i ∈ K) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {U : ℕ → Set α} (hU_meas : ∀ i, MeasurableSet (U i))
    (hU_sub : ∀ᶠ i in Filter.atTop, U i ⊆ Metric.ball (x i) (r i))
    {c : ℝ} (hc : 0 < c)
    (hU_le : ∀ᶠ i in Filter.atTop, ENNReal.ofReal c * ν (Metric.ball (x i) (r i)) ≤ ν (U i)) :
    ν (Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop \
        Filter.limsup U Filter.atTop) = 0 := by
  have hD : MeasureTheory.IsLocallyDoublingOn ν K := hreg.isLocallyDoublingOn hK
  obtain ⟨R_real, -, hR_pos_e, hR_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hreg.R₀_pos
  have hR_pos : 0 < R_real := ENNReal.ofReal_pos.mp hR_pos_e
  have hinter : ∀ A : Set α, ν (K ∩ A) = ν A := fun A ↦ by
    refine le_antisymm (measure_mono inter_subset_right) ?_
    have hsub : A ⊆ (K ∩ A) ∪ Kᶜ := fun y hy ↦ by
      by_cases hyK : y ∈ K <;> [exact Or.inl ⟨hyK, hy⟩; exact Or.inr hyK]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hK, add_zero]))
  have hev_R : ∀ᶠ i in Filter.atTop, 2 * r i < R_real :=
    (hr_tend.const_mul 2).eventually (gt_mem_nhds (by simpa using hR_pos))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp ((hU_sub.and hU_le).and hev_R)
  let B_lim := Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop
  let U_lim := Filter.limsup U Filter.atTop
  let c_dens : ℝ := c * c₁ / (4 ^ δ * c₂)
  have hcdens_pos : 0 < c_dens :=
    div_pos (mul_pos hc hreg.c₁_pos) (mul_pos (Real.rpow_pos_of_pos (by norm_num) δ) hreg.c₂_pos)
  have htail : ∀ m ≥ m₀, ν ((K ∩ B_lim) \ ⋃ i ≥ m, U i) = 0 := fun m hm ↦ by
    let E_m := ⋃ i ≥ m, U i
    have hEm_meas : MeasurableSet E_m :=
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hU_meas _
    refine measure_diff_eq_zero_of_forall_fine_pos_density hD inter_subset_left
      hEm_meas.nullMeasurableSet hcdens_pos fun y ⟨hyK, hyB⟩ ε hε ↦ ?_
    have hfreq := Filter.mem_limsup_iff_frequently_mem.mp hyB
    have hev_ε : ∀ᶠ i in Filter.atTop, m ≤ i ∧ 2 * r i ≤ ε :=
      (Filter.eventually_ge_atTop m).and
        ((hr_tend.const_mul 2).eventually (ge_mem_nhds (by simpa using hε)))
    obtain ⟨i, hiB, him, hi2ε⟩ := (hfreq.and_eventually hev_ε).exists
    obtain ⟨⟨hi_sub, hi_le⟩, hi_R⟩ := hm₀ i (hm.trans him)
    have h2ri : 0 < 2 * r i := mul_pos two_pos (hr i)
    refine ⟨2 * r i, h2ri, hi2ε, ?_⟩
    have h2R₀ : ENNReal.ofReal (2 * r i) < R₀ := (ENNReal.ofReal_le_ofReal hi_R.le).trans_lt hR_lt
    have hhalfR₀ : ENNReal.ofReal (r i / 2) < R₀ :=
      (ENNReal.ofReal_le_ofReal (by linarith [hr i])).trans_lt h2R₀
    have hup : ν (Metric.ball y (2 * r i)) ≤ ENNReal.ofReal (c₂ * (2 * r i) ^ δ) :=
      (measure_mono Metric.ball_subset_closedBall).trans <| by
        rw [← hinter]; exact hreg.measure_inter_closedBall_le hyK h2ri h2R₀
    have hlow : ENNReal.ofReal (c₁ * (r i / 2) ^ δ) ≤ ν (Metric.ball (x i) (r i)) := by
      refine (hreg.le_measure_inter_closedBall (hx i) (half_pos (hr i)) hhalfR₀).trans ?_
      rw [hinter]; exact measure_mono (Metric.closedBall_subset_ball (by linarith [hr i]))
    have hUi_sub : U i ⊆ E_m ∩ Metric.ball y (2 * r i) := fun z hz ↦
      ⟨mem_iUnion₂.mpr ⟨i, him, hz⟩, Metric.mem_ball.mpr <| by
        have h1 := Metric.mem_ball.mp (hi_sub hz)
        have h2 := Metric.mem_ball.mp hiB
        linarith [dist_triangle z (x i) y, dist_comm y (x i)]⟩
    have halg : c_dens * (c₂ * (2 * r i) ^ δ) = c * (c₁ * (r i / 2) ^ δ) := by
      dsimp only [c_dens]
      rw [show (2 * r i : ℝ) = 4 * (r i / 2) by ring,
        Real.mul_rpow (by norm_num) (half_pos (hr i)).le]
      field_simp [hreg.c₂_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) δ).ne']
    calc ENNReal.ofReal c_dens * ν (Metric.ball y (2 * r i))
        ≤ ENNReal.ofReal c_dens * ENNReal.ofReal (c₂ * (2 * r i) ^ δ) := by gcongr
      _ = ENNReal.ofReal (c * (c₁ * (r i / 2) ^ δ)) := by
          rw [← ENNReal.ofReal_mul hcdens_pos.le, halg]
      _ = ENNReal.ofReal c * ENNReal.ofReal (c₁ * (r i / 2) ^ δ) := ENNReal.ofReal_mul hc.le
      _ ≤ ENNReal.ofReal c * ν (Metric.ball (x i) (r i)) := by gcongr
      _ ≤ ν (U i) := hi_le
      _ ≤ ν (E_m ∩ Metric.ball y (2 * r i)) := measure_mono hUi_sub
  have hKB_null : ν ((K ∩ B_lim) \ U_lim) = 0 := by
    have hsub : (K ∩ B_lim) \ U_lim ⊆ ⋃ k : ℕ, (K ∩ B_lim) \ ⋃ i ≥ m₀ + k, U i := by
      intro y ⟨hyKB, hyU⟩
      dsimp only [U_lim] at hyU
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hyU
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter] at hyU
      push Not at hyU
      obtain ⟨N, hN⟩ := hyU
      refine mem_iUnion.mpr ⟨N, hyKB, fun hmem ↦ hN ?_⟩
      rcases mem_iUnion₂.mp hmem with ⟨i, hi, hyi⟩
      exact mem_iUnion₂.mpr ⟨i, by omega, hyi⟩
    exact measure_mono_null hsub (measure_iUnion_null fun k ↦ htail (m₀ + k) (by omega))
  have hB_sub : B_lim \ U_lim ⊆ ((K ∩ B_lim) \ U_lim) ∪ Kᶜ := fun y ⟨hyB, hyU⟩ ↦ by
    by_cases hyK : y ∈ K <;> [exact Or.inl ⟨⟨hyK, hyB⟩, hyU⟩; exact Or.inr hyK]
  exact measure_mono_null hB_sub (measure_union_null hKB_null hK)

end CasselsHelper

/-! ### Theorem 3.1: Beresnevich--Velani Mass Transference Principle on Product Spaces -/

section MassTransferenceBalls

private lemma prodMeasure_diff_limsup_eq_zero_of_monotoneOn {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (hn : 1 ≤ n) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hmono : MonotoneOn (fun t : ℝ ↦ f t / t ^ (∑ j : Fin n, δ j)) (Set.Ioi 0))
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ prodSet X, ∀ ρ : ℝ, 0 < ρ →
      (prodMeasure μ) (Metric.ball z ρ ∩
        Filter.limsup (fun i ↦ Metric.ball (x i) (f (r i) ^ (1 / ∑ j : Fin n, δ j)))
          Filter.atTop) = (prodMeasure μ) (Metric.ball z ρ)) :
    (prodMeasure μ) (prodSet X \
      Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) = 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have : IsProbabilityMeasure (prodMeasure μ) := isProbabilityMeasure_prodMeasure hX
  let Δ : ℝ := ∑ j : Fin n, δ j
  have hΔ_pos : 0 < Δ := Finset.sum_pos (fun j _ ↦ (hX j).δ_pos) Finset.univ_nonempty
  choose c₁ c₂ R₀ hreg_fac using fun j ↦ (hX j).exists_isAhlforsRegularUpTo
  have hreg := isAhlforsRegularUpTo_prodMeasure hreg_fac
  have hcompl := prodMeasure_compl_eq_zero hX
  let M : ℝ := max (f 1) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := one_pos.trans_le hM_ge1
  let k : ℝ := M ^ (1 / Δ)
  have hk_ge1 : 1 ≤ k := Real.one_le_rpow hM_ge1 (by positivity)
  have hk_pos : 0 < k := one_pos.trans_le hk_ge1
  let Ef := Filter.limsup (fun i ↦ Metric.ball (x i) (f (r i) ^ (1 / Δ))) Filter.atTop
  let Ek := Filter.limsup (fun i ↦ Metric.ball (x i) (k * r i)) Filter.atTop
  let E₀ := Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop
  have hEf_sub_Ek : Ef ⊆ Ek := by
    refine Filter.limsup_le_limsup ?_
    filter_upwards [hr_tend.eventually (gt_mem_nhds one_pos)] with i hi1
    change Metric.ball (x i) (f (r i) ^ (1 / Δ)) ⊆ Metric.ball (x i) (k * r i)
    refine Metric.ball_subset_ball ?_
    have hrat : f (r i) / (r i) ^ Δ ≤ M := by
      have h1 := hmono (mem_Ioi.mpr (hr i)) (mem_Ioi.mpr one_pos) hi1.le
      dsimp only at h1; rw [Real.one_rpow, div_one] at h1
      exact h1.trans (le_max_left _ _)
    have hfri : f (r i) ≤ M * (r i) ^ Δ :=
      (div_le_iff₀ (Real.rpow_pos_of_pos (hr i) Δ)).mp hrat
    calc f (r i) ^ (1 / Δ)
        ≤ (M * (r i) ^ Δ) ^ (1 / Δ) :=
          Real.rpow_le_rpow (hf.pos (hr i)).le hfri (by positivity)
      _ = k * r i := by
          rw [Real.mul_rpow hM_pos.le (Real.rpow_pos_of_pos (hr i) Δ).le,
            ← Real.rpow_mul (hr i).le, mul_one_div_cancel hΔ_pos.ne', Real.rpow_one]
  obtain ⟨R_bdd, hR_bdd⟩ := (isBounded_prodSet hX).subset_ball (x 0)
  let R_big : ℝ := max R_bdd 1
  have hR_big_pos : 0 < R_big := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsub_ball : prodSet X ⊆ Metric.ball (x 0) R_big :=
    hR_bdd.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hEf_meas : MeasurableSet Ef := by
    dsimp only [Ef]; rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
  have hB_diff_Ef : (prodMeasure μ) (Metric.ball (x 0) R_big \ Ef) = 0 := by
    have hadd := measure_inter_add_sdiff (Metric.ball (x 0) R_big) hEf_meas (μ := prodMeasure μ)
    rw [hfull (x 0) (hx 0) R_big hR_big_pos] at hadd
    exact ENNReal.add_right_inj (measure_ne_top _ _) |>.mp (hadd.trans (add_zero _).symm)
  have hK_diff_Ek : (prodMeasure μ) (prodSet X \ Ek) = 0 := by
    have hsub_diff : prodSet X \ Ek ⊆ Metric.ball (x 0) R_big \ Ef :=
      fun y ⟨hyK, hyEk⟩ ↦ ⟨hsub_ball hyK, fun hyEf ↦ hyEk (hEf_sub_Ek hyEf)⟩
    exact measure_mono_null hsub_diff hB_diff_Ef
  obtain ⟨R_real, -, hR_pos_e, hR_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hreg.R₀_pos
  have hR_pos : 0 < R_real := ENNReal.ofReal_pos.mp hR_pos_e
  have hinter : ∀ A : Set (∀ j, E j), (prodMeasure μ) (prodSet X ∩ A) = (prodMeasure μ) A :=
    fun A ↦ by
      refine le_antisymm (measure_mono inter_subset_right) ?_
      have hsub : A ⊆ (prodSet X ∩ A) ∪ (prodSet X)ᶜ := fun y hy ↦ by
        by_cases hyK : y ∈ prodSet X <;> [exact Or.inl ⟨hyK, hy⟩; exact Or.inr hyK]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hcompl, add_zero]))
  have hEk_diff_E0 : (prodMeasure μ) (Ek \ E₀) = 0 := by
    let c_rat : ℝ := (∏ j, c₁ j) / ((2 * k) ^ Δ * ∏ j, c₂ j)
    have hc_rat_pos : 0 < c_rat :=
      div_pos hreg.c₁_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) Δ) hreg.c₂_pos)
    refine cassels_balls_single hreg hcompl hx (fun i ↦ mul_pos hk_pos (hr i))
      (by simpa using hr_tend.const_mul k) (fun _ ↦ Metric.isOpen_ball.measurableSet)
      (Eventually.of_forall fun i ↦
        Metric.ball_subset_ball (le_mul_of_one_le_left (hr i).le hk_ge1))
      hc_rat_pos ?_
    filter_upwards [(hr_tend.const_mul k).eventually (gt_mem_nhds (by simpa using hR_pos))]
      with i hiR
    have hkR₀ : ENNReal.ofReal (k * r i) < Finset.univ.inf R₀ :=
      (ENNReal.ofReal_le_ofReal hiR.le).trans_lt hR_lt
    have hhalfR₀ : ENNReal.ofReal (r i / 2) < Finset.univ.inf R₀ :=
      (ENNReal.ofReal_le_ofReal (by nlinarith [hr i, hk_ge1])).trans_lt hkR₀
    have hup : (prodMeasure μ) (Metric.ball (x i) (k * r i)) ≤
        ENNReal.ofReal ((∏ j, c₂ j) * (k * r i) ^ Δ) :=
      (measure_mono Metric.ball_subset_closedBall).trans <| by
        rw [← hinter]; exact hreg.measure_inter_closedBall_le (hx i) (mul_pos hk_pos (hr i)) hkR₀
    have hlow : ENNReal.ofReal ((∏ j, c₁ j) * (r i / 2) ^ Δ) ≤
        (prodMeasure μ) (Metric.ball (x i) (r i)) := by
      refine (hreg.le_measure_inter_closedBall (hx i) (half_pos (hr i)) hhalfR₀).trans ?_
      rw [hinter]; exact measure_mono (Metric.closedBall_subset_ball (by linarith [hr i]))
    have halg : c_rat * ((∏ j, c₂ j) * (k * r i) ^ Δ) = (∏ j, c₁ j) * (r i / 2) ^ Δ := by
      dsimp only [c_rat]
      rw [show k * r i = (2 * k) * (r i / 2) by ring,
        Real.mul_rpow (by positivity) (half_pos (hr i)).le]
      field_simp [hreg.c₂_pos.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 2 * k) Δ).ne']
    calc ENNReal.ofReal c_rat * (prodMeasure μ) (Metric.ball (x i) (k * r i))
        ≤ ENNReal.ofReal c_rat * ENNReal.ofReal ((∏ j, c₂ j) * (k * r i) ^ Δ) := by gcongr
      _ = ENNReal.ofReal ((∏ j, c₁ j) * (r i / 2) ^ Δ) := by
          rw [← ENNReal.ofReal_mul hc_rat_pos.le, halg]
      _ ≤ (prodMeasure μ) (Metric.ball (x i) (r i)) := hlow
  refine measure_mono_null (fun y ⟨hyK, hyE0⟩ ↦ ?_) (measure_union_null hK_diff_Ek hEk_diff_E0)
  by_cases hyEk : y ∈ Ek <;> [exact Or.inr ⟨hyEk, hyE0⟩; exact Or.inl ⟨hyK, hyEk⟩]

/-- **Theorem 3.1 (Beresnevich--Velani Mass Transference Principle on product Ahlfors-regular
spaces, local ball form; `\label{MTP}`)**: if `f` is a dimension function with `t ↦ f(t) / t^δ`
either monotone or antitone on `(0, ∞)` (where `δ = ∑ j, δ j`) and the `f(r_i)^{1/δ}`-transformed
`limsup` set has full `prodMeasure μ`-measure in every ball centered in `prodSet X`, then the
original `limsup` set has full `gaugeHausdorffMeasure f`-measure in every ball centered in
`prodSet X`. -/
theorem gaugeHausdorffMeasure_ball_inter_prodSet_limsup_eq {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (hn : 1 ≤ n) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hmono_or_anti : MonotoneOn (fun t : ℝ ↦ f t / t ^ (∑ j : Fin n, δ j)) (Set.Ioi 0) ∨
      AntitoneOn (fun t : ℝ ↦ f t / t ^ (∑ j : Fin n, δ j)) (Set.Ioi 0))
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ prodSet X, ∀ ρ : ℝ, 0 < ρ →
      (prodMeasure μ) (Metric.ball z ρ ∩
        Filter.limsup (fun i ↦ Metric.ball (x i) (f (r i) ^ (1 / ∑ j : Fin n, δ j)))
          Filter.atTop) = (prodMeasure μ) (Metric.ball z ρ))
    {z : ∀ j, E j} (hz : z ∈ prodSet X) {ρ : ℝ} (hρ : 0 < ρ) :
    gaugeHausdorffMeasure f
      (Metric.ball z ρ ∩ prodSet X ∩
        Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) =
      gaugeHausdorffMeasure f (Metric.ball z ρ ∩ prodSet X) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have : ∀ j, SecondCountableTopology (E j) :=
    fun j ↦ UniformSpace.secondCountable_of_separable (E j)
  let Δ : ℝ := ∑ j : Fin n, δ j
  have hΔ_pos : 0 < Δ := Finset.sum_pos (fun j _ ↦ (hX j).δ_pos) Finset.univ_nonempty
  choose c₁ c₂ R₀ hreg_fac using fun j ↦ (hX j).exists_isAhlforsRegularUpTo
  have hreg := isAhlforsRegularUpTo_prodMeasure hreg_fac
  have hcompl := prodMeasure_compl_eq_zero hX
  have hloc : ∀ w ∈ prodSet X, ∃ r' > 0, IsCompact (prodSet X ∩ Metric.closedBall w r') :=
    fun w hw ↦ exists_isCompact_prodSet_inter_closedBall hX hw
  rcases hmono_or_anti with hmono | hanti
  · have hdiff_μ :=
      prodMeasure_diff_limsup_eq_zero_of_monotoneOn hn hX hf hmono hx hr hr_tend hfull
    obtain ⟨r₀, -, hr₀_pos_e, hr₀R⟩ := ENNReal.lt_iff_exists_real_btwn.mp hreg.R₀_pos
    have hgreg := hreg.isGaugeAhlforsRegularUpTo hcompl (ENNReal.ofReal_pos.mp hr₀_pos_e) hr₀R
    let E₀ := Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop
    have hHg_null : gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ Δ) (prodSet X \ E₀) = 0 :=
      hgreg.gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero
        (isDoublingDimensionFunction_rpow hΔ_pos) sdiff_subset hdiff_μ
    have hsub_diff : (Metric.ball z ρ ∩ prodSet X) \ (Metric.ball z ρ ∩ prodSet X ∩ E₀) ⊆
        prodSet X \ E₀ := fun y ⟨⟨hyB, hyK⟩, hyW⟩ ↦ ⟨hyK, fun hyE ↦ hyW ⟨⟨hyB, hyK⟩, hyE⟩⟩
    exact gaugeHausdorffMeasure_eq_of_diff_eq_zero_of_monotoneOn_div hf
      (isDimensionFunction_rpow hΔ_pos) hmono inter_subset_left
      (measure_mono_null hsub_diff hHg_null)
  · exact hreg.gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div hΔ_pos hcompl hf hanti
      hloc hx hr hr_tend (by simpa only [one_div] using hfull) hz hρ

/-- **Theorem 3.1 (Beresnevich--Velani Mass Transference Principle on product Ahlfors-regular
spaces, global form; `\label{MTP}`)**: global counterpart of
`gaugeHausdorffMeasure_ball_inter_prodSet_limsup_eq` on `prodSet X`, deduced immediately by
enclosing the bounded set `prodSet X` inside a large ball centered at `x 0 ∈ prodSet X`. -/
theorem gaugeHausdorffMeasure_prodSet_inter_limsup_eq {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (hn : 1 ≤ n) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hmono_or_anti : MonotoneOn (fun t : ℝ ↦ f t / t ^ (∑ j : Fin n, δ j)) (Set.Ioi 0) ∨
      AntitoneOn (fun t : ℝ ↦ f t / t ^ (∑ j : Fin n, δ j)) (Set.Ioi 0))
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ prodSet X, ∀ ρ : ℝ, 0 < ρ →
      (prodMeasure μ) (Metric.ball z ρ ∩
        Filter.limsup (fun i ↦ Metric.ball (x i) (f (r i) ^ (1 / ∑ j : Fin n, δ j)))
          Filter.atTop) = (prodMeasure μ) (Metric.ball z ρ)) :
    gaugeHausdorffMeasure f
      (prodSet X ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) =
      gaugeHausdorffMeasure f (prodSet X) := by
  obtain ⟨R_bdd, hR_bdd⟩ := (isBounded_prodSet hX).subset_ball (x 0)
  let R : ℝ := max R_bdd 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsub : prodSet X ⊆ Metric.ball (x 0) R :=
    hR_bdd.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hinter_eq : Metric.ball (x 0) R ∩ prodSet X = prodSet X := inter_eq_right.mpr hsub
  simpa only [hinter_eq] using gaugeHausdorffMeasure_ball_inter_prodSet_limsup_eq
    hn hX hf hmono_or_anti hx hr hr_tend hfull (hx 0) hR_pos

end MassTransferenceBalls

/-! ### Lemma 3.1: Cassels's Scaling Lemma for Balls -/

section CasselsBalls

/-- **Lemma 3.1 (Cassels's Scaling Lemma for balls, eventual form; `\label{CI_balls}`)**: if
`U i ⊆ B(x_i, r_i)` and `c₂ * μ(B(x_i, r_i)) ≤ μ(U_i)` hold eventually as `i → ∞` with `r_i → 0`,
then `(prodMeasure μ) (limsup B(x_i, r_i) \ limsup U_i) = 0`. -/
theorem measure_limsup_ball_diff_eq_zero_eventually {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {U : ℕ → Set (∀ j, E j)} (hU_meas : ∀ i, MeasurableSet (U i))
    (hU_sub : ∀ᶠ i in Filter.atTop, U i ⊆ Metric.ball (x i) (r i))
    (hU_le : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ i in Filter.atTop,
      ENNReal.ofReal c₂ * (prodMeasure μ) (Metric.ball (x i) (r i)) ≤ (prodMeasure μ) (U i)) :
    (prodMeasure μ) (Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop \
      Filter.limsup U Filter.atTop) = 0 := by
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have : IsProbabilityMeasure (prodMeasure μ) := isProbabilityMeasure_prodMeasure hX
  have : ∀ j, SecondCountableTopology (E j) :=
    fun j ↦ UniformSpace.secondCountable_of_separable (E j)
  choose c₁_f c₂_f R₀_f hreg_fac using fun j ↦ (hX j).exists_isAhlforsRegularUpTo
  obtain ⟨c₂, hc₂_pos, hU_ev⟩ := hU_le
  exact cassels_balls_single (isAhlforsRegularUpTo_prodMeasure hreg_fac)
    (prodMeasure_compl_eq_zero hX) hx hr hr_tend hU_meas hU_sub hc₂_pos hU_ev

/-- **Lemma 3.1 (Cassels's Scaling Lemma for balls, eventual measure equality;
`\label{CI_balls}`)**: under the eventual hypotheses of
`measure_limsup_ball_diff_eq_zero_eventually`,
`(prodMeasure μ) (limsup B(x_i, r_i)) = (prodMeasure μ) (limsup U_i)`. -/
theorem measure_limsup_ball_eq_eventually {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {U : ℕ → Set (∀ j, E j)} (hU_meas : ∀ i, MeasurableSet (U i))
    (hU_sub : ∀ᶠ i in Filter.atTop, U i ⊆ Metric.ball (x i) (r i))
    (hU_le : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ i in Filter.atTop,
      ENNReal.ofReal c₂ * (prodMeasure μ) (Metric.ball (x i) (r i)) ≤ (prodMeasure μ) (U i)) :
    (prodMeasure μ) (Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) =
      (prodMeasure μ) (Filter.limsup U Filter.atTop) := by
  have hdiff := measure_limsup_ball_diff_eq_zero_eventually hX hx hr hr_tend hU_meas hU_sub hU_le
  have hsub : Filter.limsup U Filter.atTop ⊆
      Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop :=
    Filter.limsup_le_limsup hU_sub
  refine le_antisymm ?_ (measure_mono hsub)
  calc (prodMeasure μ) (Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop)
      = (prodMeasure μ) (Filter.limsup U Filter.atTop ∪
          (Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop \
            Filter.limsup U Filter.atTop)) := by rw [Set.union_sdiff_cancel hsub]
    _ ≤ (prodMeasure μ) (Filter.limsup U Filter.atTop) +
          (prodMeasure μ) (Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop \
            Filter.limsup U Filter.atTop) := measure_union_le _ _
    _ = (prodMeasure μ) (Filter.limsup U Filter.atTop) := by rw [hdiff, add_zero]

/-- **Lemma 3.1 (Cassels's Scaling Lemma for balls, null-difference form; `\label{CI_balls}`)**:
if `U_i ⊆ B(x_i, r_i)` and `c₂ * μ(B(x_i, r_i)) ≤ μ(U_i)` hold for all `i ∈ ℕ`, then
`(prodMeasure μ) (limsup B(x_i, r_i) \ limsup U_i) = 0`. -/
theorem measure_limsup_ball_diff_eq_zero {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {U : ℕ → Set (∀ j, E j)} (hU_meas : ∀ i, MeasurableSet (U i))
    (hU_sub : ∀ i, U i ⊆ Metric.ball (x i) (r i))
    (hU_le : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ i,
      ENNReal.ofReal c₂ * (prodMeasure μ) (Metric.ball (x i) (r i)) ≤ (prodMeasure μ) (U i)) :
    (prodMeasure μ) (Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop \
      Filter.limsup U Filter.atTop) = 0 := by
  obtain ⟨c₂, hc₂, hU⟩ := hU_le
  exact measure_limsup_ball_diff_eq_zero_eventually hX hx hr hr_tend hU_meas
    (Eventually.of_forall hU_sub) ⟨c₂, hc₂, Eventually.of_forall hU⟩

/-- **Lemma 3.1 (Cassels's Scaling Lemma for balls, measure-equality form; `\label{CI_balls}`)**:
under the hypotheses of `measure_limsup_ball_diff_eq_zero`,
`(prodMeasure μ) (limsup B(x_i, r_i)) = (prodMeasure μ) (limsup U_i)`. -/
theorem measure_limsup_ball_eq {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {x : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {U : ℕ → Set (∀ j, E j)} (hU_meas : ∀ i, MeasurableSet (U i))
    (hU_sub : ∀ i, U i ⊆ Metric.ball (x i) (r i))
    (hU_le : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ i,
      ENNReal.ofReal c₂ * (prodMeasure μ) (Metric.ball (x i) (r i)) ≤ (prodMeasure μ) (U i)) :
    (prodMeasure μ) (Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) =
      (prodMeasure μ) (Filter.limsup U Filter.atTop) := by
  obtain ⟨c₂, hc₂, hU⟩ := hU_le
  exact measure_limsup_ball_eq_eventually hX hx hr hr_tend hU_meas
    (Eventually.of_forall hU_sub) ⟨c₂, hc₂, Eventually.of_forall hU⟩

end CasselsBalls

/-! ### Theorem 3.2: Shifted Mass Transference Principle for Balls -/

section ShiftedMassTransferenceBalls

private lemma dist_add_self_eq_dist_zero {n : ℕ} {E : Fin n → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, AddCommGroup (E j)]
    [∀ j, IsIsometricVAdd (E j) (E j)] (a b : ∀ j, E j) :
    dist (a + b) a = dist (0 : ∀ j, E j) b := by
  have hpt : ∀ j, dist ((a + b) j) (a j) = dist (0 : E j) (b j) := fun j ↦ by
    change dist (a j + b j) (a j) = dist 0 (b j)
    simpa [dist_comm] using dist_add_left (a j) (b j) 0
  calc dist (a + b) a = (Finset.univ.sup fun j ↦ nndist ((a + b) j) (a j) : ℝ≥0) := rfl
    _ = (Finset.univ.sup fun j ↦ nndist (0 : E j) (b j) : ℝ≥0) := by
        congr 2; funext j; exact NNReal.eq (hpt j)
    _ = dist (0 : ∀ j, E j) b := rfl

private lemma fullMeasure_shifted_transformed_balls {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, AddCommGroup (E j)] [∀ j, IsIsometricVAdd (E j) (E j)]
    (hn : 1 ≤ n) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    {x γ : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X) (hxγ : ∀ i, x i + γ i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hshift : ∃ K : ℝ, ∀ᶠ i in Filter.atTop,
      dist (0 : ∀ j, E j) (γ i) / f (r i) ^ (1 / ∑ j : Fin n, δ j) ≤ K)
    (hfull : ∀ z ∈ prodSet X, ∀ ρ : ℝ, 0 < ρ →
      (prodMeasure μ) (Metric.ball z ρ ∩
        Filter.limsup (fun i ↦ Metric.ball (x i) (f (r i) ^ (1 / ∑ j : Fin n, δ j)))
          Filter.atTop) = (prodMeasure μ) (Metric.ball z ρ))
    {z : ∀ j, E j} (hz : z ∈ prodSet X) {ρ : ℝ} (hρ : 0 < ρ) :
    (prodMeasure μ) (Metric.ball z ρ ∩
      Filter.limsup (fun i ↦ Metric.ball (x i + γ i) (f (r i) ^ (1 / ∑ j : Fin n, δ j)))
        Filter.atTop) = (prodMeasure μ) (Metric.ball z ρ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  let Δ : ℝ := ∑ j : Fin n, δ j
  have hΔ_pos : 0 < Δ := Finset.sum_pos (fun j _ ↦ (hX j).δ_pos) Finset.univ_nonempty
  let rf : ℕ → ℝ := fun i ↦ f (r i) ^ (1 / Δ)
  have hrf_pos : ∀ i, 0 < rf i := fun i ↦ Real.rpow_pos_of_pos (hf.pos (hr i)) _
  have hrf_tend : Filter.Tendsto rf Filter.atTop (𝓝 0) := by
    have hfr_tend : Filter.Tendsto (fun i ↦ f (r i)) Filter.atTop (𝓝 0) :=
      hf.tendsto_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hr_tend (Eventually.of_forall hr))
    have h := hfr_tend.rpow_const (p := 1 / Δ) (Or.inr (one_div_nonneg.mpr hΔ_pos.le))
    rwa [Real.zero_rpow (one_div_ne_zero hΔ_pos.ne')] at h
  obtain ⟨K_sh, hK_ev⟩ := hshift
  let k : ℝ := max K_sh 1
  have hk_ge1 : 1 ≤ k := le_max_right _ _
  have hk1_pos : 0 < k + 1 := by linarith
  choose c₁ c₂ R₀ hreg_fac using fun j ↦ (hX j).exists_isAhlforsRegularUpTo
  have hreg := isAhlforsRegularUpTo_prodMeasure hreg_fac
  have hcompl := prodMeasure_compl_eq_zero hX
  obtain ⟨R_real, -, hR_pos_e, hR_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hreg.R₀_pos
  have hR_pos : 0 < R_real := ENNReal.ofReal_pos.mp hR_pos_e
  have hinter : ∀ A : Set (∀ j, E j), (prodMeasure μ) (prodSet X ∩ A) = (prodMeasure μ) A :=
    fun A ↦ by
      refine le_antisymm (measure_mono inter_subset_right) ?_
      have hsub : A ⊆ (prodSet X ∩ A) ∪ (prodSet X)ᶜ := fun y hy ↦ by
        by_cases hyK : y ∈ prodSet X <;> [exact Or.inl ⟨hyK, hy⟩; exact Or.inr hyK]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hcompl, add_zero]))
  have hsub_ev : ∀ᶠ i in Filter.atTop,
      Metric.ball (x i + γ i) (rf i) ⊆ Metric.ball (x i) ((k + 1) * rf i) := by
    filter_upwards [hK_ev] with i hi y hy
    rw [Metric.mem_ball] at hy ⊢
    have hdist_γ : dist (x i + γ i) (x i) ≤ k * rf i := by
      rw [dist_add_self_eq_dist_zero]
      exact (div_le_iff₀ (hrf_pos i)).mp (hi.trans (le_max_left _ _))
    linarith [dist_triangle y (x i + γ i) (x i)]
  let c_rat : ℝ := (∏ j, c₁ j) / ((2 * (k + 1)) ^ Δ * ∏ j, c₂ j)
  have hc_rat_pos : 0 < c_rat :=
    div_pos hreg.c₁_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) Δ) hreg.c₂_pos)
  have hle_ev : ∀ᶠ i in Filter.atTop,
      ENNReal.ofReal c_rat * (prodMeasure μ) (Metric.ball (x i) ((k + 1) * rf i)) ≤
        (prodMeasure μ) (Metric.ball (x i + γ i) (rf i)) := by
    filter_upwards [(hrf_tend.const_mul (k + 1)).eventually
      (gt_mem_nhds (by simpa using hR_pos))] with i hiR
    have hkR₀ : ENNReal.ofReal ((k + 1) * rf i) < Finset.univ.inf R₀ :=
      (ENNReal.ofReal_le_ofReal hiR.le).trans_lt hR_lt
    have hhalfR₀ : ENNReal.ofReal (rf i / 2) < Finset.univ.inf R₀ :=
      (ENNReal.ofReal_le_ofReal (by nlinarith [hrf_pos i, hk_ge1])).trans_lt hkR₀
    have hup : (prodMeasure μ) (Metric.ball (x i) ((k + 1) * rf i)) ≤
        ENNReal.ofReal ((∏ j, c₂ j) * ((k + 1) * rf i) ^ Δ) :=
      (measure_mono Metric.ball_subset_closedBall).trans <| by
        rw [← hinter]
        exact hreg.measure_inter_closedBall_le (hx i) (mul_pos hk1_pos (hrf_pos i)) hkR₀
    have hlow : ENNReal.ofReal ((∏ j, c₁ j) * (rf i / 2) ^ Δ) ≤
        (prodMeasure μ) (Metric.ball (x i + γ i) (rf i)) := by
      refine (hreg.le_measure_inter_closedBall (hxγ i) (half_pos (hrf_pos i)) hhalfR₀).trans ?_
      rw [hinter]; exact measure_mono (Metric.closedBall_subset_ball (by linarith [hrf_pos i]))
    have halg : c_rat * ((∏ j, c₂ j) * ((k + 1) * rf i) ^ Δ) = (∏ j, c₁ j) * (rf i / 2) ^ Δ := by
      dsimp only [c_rat]
      rw [show (k + 1) * rf i = (2 * (k + 1)) * (rf i / 2) by ring,
        Real.mul_rpow (by positivity) (half_pos (hrf_pos i)).le]
      field_simp [hreg.c₂_pos.ne',
        (Real.rpow_pos_of_pos (by positivity : 0 < 2 * (k + 1)) Δ).ne']
    calc ENNReal.ofReal c_rat * (prodMeasure μ) (Metric.ball (x i) ((k + 1) * rf i))
        ≤ ENNReal.ofReal c_rat * ENNReal.ofReal ((∏ j, c₂ j) * ((k + 1) * rf i) ^ Δ) := by gcongr
      _ = ENNReal.ofReal ((∏ j, c₁ j) * (rf i / 2) ^ Δ) := by
          rw [← ENNReal.ofReal_mul hc_rat_pos.le, halg]
      _ ≤ (prodMeasure μ) (Metric.ball (x i + γ i) (rf i)) := hlow
  have hdiff_null := measure_limsup_ball_diff_eq_zero_eventually hX hx
    (fun i ↦ mul_pos hk1_pos (hrf_pos i)) (by simpa using hrf_tend.const_mul (k + 1))
    (fun _ ↦ Metric.isOpen_ball.measurableSet) hsub_ev ⟨c_rat, hc_rat_pos, hle_ev⟩
  let Ef := Filter.limsup (fun i ↦ Metric.ball (x i) (rf i)) Filter.atTop
  let Ef_sh := Filter.limsup (fun i ↦ Metric.ball (x i + γ i) (rf i)) Filter.atTop
  have hEf_sub : Ef ⊆ Filter.limsup (fun i ↦ Metric.ball (x i) ((k + 1) * rf i)) Filter.atTop :=
    Filter.limsup_le_limsup (Eventually.of_forall fun i ↦
      Metric.ball_subset_ball (le_mul_of_one_le_left (hrf_pos i).le (by linarith)))
  have hEf_diff : (prodMeasure μ) (Ef \ Ef_sh) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hEf_sub) hdiff_null
  refine le_antisymm (measure_mono inter_subset_left) ?_
  have hcov : Metric.ball z ρ ∩ Ef ⊆ (Metric.ball z ρ ∩ Ef_sh) ∪ (Ef \ Ef_sh) :=
    fun y ⟨hyB, hyEf⟩ ↦ by
      by_cases hySh : y ∈ Ef_sh <;> [exact Or.inl ⟨hyB, hySh⟩; exact Or.inr ⟨hyEf, hySh⟩]
  calc (prodMeasure μ) (Metric.ball z ρ)
      = (prodMeasure μ) (Metric.ball z ρ ∩ Ef) := (hfull z hz ρ hρ).symm
    _ ≤ (prodMeasure μ) (Metric.ball z ρ ∩ Ef_sh) + (prodMeasure μ) (Ef \ Ef_sh) :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ = (prodMeasure μ) (Metric.ball z ρ ∩ Ef_sh) := by rw [hEf_diff, add_zero]

/-- **Theorem 3.2 (Shifted Mass Transference Principle for balls, local ball form;
`\label{new}`)**: if `x_i + γ_i ∈ prodSet X` and `dist 0 (γ_i) / f(r_i)^{1/δ}` is eventually
bounded above, full `prodMeasure μ`-measure of the unshifted transformed `limsup` set transfers to
full `gaugeHausdorffMeasure f`-measure of the shifted `limsup` set
`limsup_i B(x_i + γ_i, r_i)` in every ball centered in `prodSet X`. -/
theorem gaugeHausdorffMeasure_ball_inter_prodSet_limsup_shift_eq {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, AddCommGroup (E j)] [∀ j, IsIsometricVAdd (E j) (E j)]
    (hn : 1 ≤ n) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hmono_or_anti : MonotoneOn (fun t : ℝ ↦ f t / t ^ (∑ j : Fin n, δ j)) (Set.Ioi 0) ∨
      AntitoneOn (fun t : ℝ ↦ f t / t ^ (∑ j : Fin n, δ j)) (Set.Ioi 0))
    {x γ : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X) (hxγ : ∀ i, x i + γ i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hshift : ∃ K : ℝ, ∀ᶠ i in Filter.atTop,
      dist (0 : ∀ j, E j) (γ i) / f (r i) ^ (1 / ∑ j : Fin n, δ j) ≤ K)
    (hfull : ∀ z ∈ prodSet X, ∀ ρ : ℝ, 0 < ρ →
      (prodMeasure μ) (Metric.ball z ρ ∩
        Filter.limsup (fun i ↦ Metric.ball (x i) (f (r i) ^ (1 / ∑ j : Fin n, δ j)))
          Filter.atTop) = (prodMeasure μ) (Metric.ball z ρ))
    {z : ∀ j, E j} (hz : z ∈ prodSet X) {ρ : ℝ} (hρ : 0 < ρ) :
    gaugeHausdorffMeasure f
      (Metric.ball z ρ ∩ prodSet X ∩
        Filter.limsup (fun i ↦ Metric.ball (x i + γ i) (r i)) Filter.atTop) =
      gaugeHausdorffMeasure f (Metric.ball z ρ ∩ prodSet X) :=
  gaugeHausdorffMeasure_ball_inter_prodSet_limsup_eq hn hX hf hmono_or_anti hxγ hr hr_tend
    (fun _ hw _ hr' ↦
      fullMeasure_shifted_transformed_balls hn hX hf hx hxγ hr hr_tend hshift hfull hw hr')
    hz hρ

/-- **Theorem 3.2 (Shifted Mass Transference Principle for balls, global form; `\label{new}`)**:
global counterpart of `gaugeHausdorffMeasure_ball_inter_prodSet_limsup_shift_eq` on `prodSet X`. -/
theorem gaugeHausdorffMeasure_prodSet_inter_limsup_shift_eq {n : ℕ} {E : Fin n → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, AddCommGroup (E j)] [∀ j, IsIsometricVAdd (E j) (E j)]
    (hn : 1 ≤ n) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ : Fin n → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hmono_or_anti : MonotoneOn (fun t : ℝ ↦ f t / t ^ (∑ j : Fin n, δ j)) (Set.Ioi 0) ∨
      AntitoneOn (fun t : ℝ ↦ f t / t ^ (∑ j : Fin n, δ j)) (Set.Ioi 0))
    {x γ : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X) (hxγ : ∀ i, x i + γ i ∈ prodSet X)
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hshift : ∃ K : ℝ, ∀ᶠ i in Filter.atTop,
      dist (0 : ∀ j, E j) (γ i) / f (r i) ^ (1 / ∑ j : Fin n, δ j) ≤ K)
    (hfull : ∀ z ∈ prodSet X, ∀ ρ : ℝ, 0 < ρ →
      (prodMeasure μ) (Metric.ball z ρ ∩
        Filter.limsup (fun i ↦ Metric.ball (x i) (f (r i) ^ (1 / ∑ j : Fin n, δ j)))
          Filter.atTop) = (prodMeasure μ) (Metric.ball z ρ)) :
    gaugeHausdorffMeasure f
      (prodSet X ∩ Filter.limsup (fun i ↦ Metric.ball (x i + γ i) (r i)) Filter.atTop) =
      gaugeHausdorffMeasure f (prodSet X) :=
  gaugeHausdorffMeasure_prodSet_inter_limsup_eq hn hX hf hmono_or_anti hxγ hr hr_tend
    fun _ hw _ hr' ↦
      fullMeasure_shifted_transformed_balls hn hX hf hx hxγ hr hr_tend hshift hfull hw hr'

end ShiftedMassTransferenceBalls


end Papers.arxiv_2502_09807
