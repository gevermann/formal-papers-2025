module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chen, X. Zhang, "Composition Operators
   on $\bf H^{p,q,s}(B_{n})$ of $\bf \mathbb{C}^{n}$", arXiv:2505.08661,
   https://arxiv.org/abs/2505.08661. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_08661/README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_08661.Spaces

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Composition Operators and Symbol Boundary Conditions (`arXiv:2505.08661`)

This module formalizes Definition 1.5 (the composition operator `C_φ g = g ∘ φ`), boundedness and
compactness of `C_φ` on `H^{p,q,s}(B_n)`, from `H^{p'}(B_n)` to `H^{p,q,s}(B_n)`, and on
`H^p(B_n)`, as well as the symbol supremum norm `‖φ‖_∞`, boundary condition `(3.1)`, and
Carleson-type kernel condition `(3.3)`.

## Main declarations

* `compOp`, `compOp_def`, `compOp_apply`, `compOp_add`, `compOp_smul`,
  `IsHolomorphicSelfMap.compOp_differentiableOn`.
* `IsBoundedCompOpOnHpqs`, `IsBoundedCompOpHardyToHpqs`, `IsBoundedCompOpOnHardy`.
* `IsCompactCompOpOnHpqs`, `IsCompactCompOpHardyToHpqs`, `IsCompactCompOpOnHardy`.
* `symbolSupNorm`, `norm_le_symbolSupNorm`, `symbolSupNorm_le_one`, `symbolSupNorm_lt_one_iff`.
* `CompactBoundaryCondition`, `compactBoundaryCondition_of_symbolSupNorm_lt_one`.
* `HpqsKernelCondition`, `hpqsKernelCondition_def`, `hpqsKernelCondition_iff`.

## Source correspondence

Corresponds to `Composition_Operators.tex`:
* Definition 1.5 (`C_φ`, lines 144–150).
* Condition `(3.1)` (`CompactBoundaryCondition`, line 257) and `‖φ‖_∞ < 1` (line 260).
* Condition `(3.3)` (`HpqsKernelCondition`, line 271).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08661

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

section CompositionOperators

/-- Composition operator `C_φ g = g ∘ φ` (Definition 1.5). -/
def compOp {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (g : EuclideanSpace ℂ (Fin n) → ℂ) : EuclideanSpace ℂ (Fin n) → ℂ :=
  g ∘ φ

/-- Defining equality for `compOp`. -/
theorem compOp_def {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (g : EuclideanSpace ℂ (Fin n) → ℂ) : compOp φ g = g ∘ φ := by
  rfl

/-- Evaluation of `compOp`. -/
@[simp]
theorem compOp_apply {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (g : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    compOp φ g z = g (φ z) := by
  rfl

/-- Additivity of `compOp`. -/
theorem compOp_add {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (f g : EuclideanSpace ℂ (Fin n) → ℂ) :
    compOp φ (f + g) = compOp φ f + compOp φ g := by
  rfl

/-- Scalar linearity of `compOp`. -/
theorem compOp_smul {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (c : ℂ) (g : EuclideanSpace ℂ (Fin n) → ℂ) :
    compOp φ (c • g) = c • compOp φ g := by
  rfl

/-- `compOp φ` preserves holomorphicity on `B_n` when `φ` is a holomorphic self-map of `B_n`. -/
theorem IsHolomorphicSelfMap.compOp_differentiableOn {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} (hφ : IsHolomorphicSelfMap φ)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ (compOp φ g) (Metric.ball 0 1) :=
  hg.comp hφ.differentiableOn hφ.mapsTo

/-- Boundedness of `C_φ` on `H^{p,q,s}(B_n)`. -/
def IsBoundedCompOpOnHpqs {n : ℕ} (p q s : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  ∃ C > 0, ∀ g : EuclideanSpace ℂ (Fin n) → ℂ,
    MemHpqsSpace p q s g →
      MemHpqsSpace p q s (compOp φ g) ∧ lpqsNorm p q s (compOp φ g) ≤ C * lpqsNorm p q s g

/-- Defining equality for `IsBoundedCompOpOnHpqs`. -/
theorem isBoundedCompOpOnHpqs_def {n : ℕ} (p q s : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsBoundedCompOpOnHpqs p q s φ =
      (∃ C > 0, ∀ g : EuclideanSpace ℂ (Fin n) → ℂ,
        MemHpqsSpace p q s g →
          MemHpqsSpace p q s (compOp φ g) ∧
            lpqsNorm p q s (compOp φ g) ≤ C * lpqsNorm p q s g) := by
  rfl

/-- Equivalence characterization for `IsBoundedCompOpOnHpqs`. -/
@[simp]
theorem isBoundedCompOpOnHpqs_iff {n : ℕ} {p q s : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsBoundedCompOpOnHpqs p q s φ ↔
      ∃ C > 0, ∀ g : EuclideanSpace ℂ (Fin n) → ℂ,
        MemHpqsSpace p q s g →
          MemHpqsSpace p q s (compOp φ g) ∧ lpqsNorm p q s (compOp φ g) ≤ C * lpqsNorm p q s g := by
  rfl

/-- Boundedness of `C_φ : H^{p'}(B_n) → H^{p,q,s}(B_n)`. -/
def IsBoundedCompOpHardyToHpqs {n : ℕ} (p' p q s : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  ∃ C > 0, ∀ g : EuclideanSpace ℂ (Fin n) → ℂ,
    MemHardySpace p' g →
      MemHpqsSpace p q s (compOp φ g) ∧ lpqsNorm p q s (compOp φ g) ≤ C * hardyNorm p' g

/-- Equivalence characterization for `IsBoundedCompOpHardyToHpqs`. -/
@[simp]
theorem isBoundedCompOpHardyToHpqs_iff {n : ℕ} {p' p q s : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsBoundedCompOpHardyToHpqs p' p q s φ ↔
      ∃ C > 0, ∀ g : EuclideanSpace ℂ (Fin n) → ℂ,
        MemHardySpace p' g →
          MemHpqsSpace p q s (compOp φ g) ∧ lpqsNorm p q s (compOp φ g) ≤ C * hardyNorm p' g := by
  rfl

/-- Boundedness of `C_φ` on `H^p(B_n)`. -/
def IsBoundedCompOpOnHardy {n : ℕ} (p : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  ∃ C > 0, ∀ g : EuclideanSpace ℂ (Fin n) → ℂ,
    MemHardySpace p g →
      MemHardySpace p (compOp φ g) ∧ hardyNorm p (compOp φ g) ≤ C * hardyNorm p g

/-- Equivalence characterization for `IsBoundedCompOpOnHardy`. -/
@[simp]
theorem isBoundedCompOpOnHardy_iff {n : ℕ} {p : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsBoundedCompOpOnHardy p φ ↔
      ∃ C > 0, ∀ g : EuclideanSpace ℂ (Fin n) → ℂ,
        MemHardySpace p g →
          MemHardySpace p (compOp φ g) ∧ hardyNorm p (compOp φ g) ≤ C * hardyNorm p g := by
  rfl

/-- Compactness of `C_φ` on `H^{p,q,s}(B_n)`: boundedness plus sequential precompactness of
images of norm-bounded sequences in `H^{p,q,s}(B_n)`. -/
def IsCompactCompOpOnHpqs {n : ℕ} (p q s : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  IsBoundedCompOpOnHpqs p q s φ ∧
    ∀ h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
      (∀ k, MemHpqsSpace p q s (h k)) →
      (∃ M : ℝ, ∀ k, lpqsNorm p q s (h k) ≤ M) →
      ∃ (σ : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ),
        StrictMono σ ∧ MemHpqsSpace p q s g ∧
          Tendsto (fun k ↦ lpqsNorm p q s (compOp φ (h (σ k)) - g)) atTop (𝓝 0)

/-- Defining equality for `IsCompactCompOpOnHpqs`. -/
theorem isCompactCompOpOnHpqs_def {n : ℕ} (p q s : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsCompactCompOpOnHpqs p q s φ =
      (IsBoundedCompOpOnHpqs p q s φ ∧
        ∀ h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
          (∀ k, MemHpqsSpace p q s (h k)) →
          (∃ M : ℝ, ∀ k, lpqsNorm p q s (h k) ≤ M) →
          ∃ (σ : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ),
            StrictMono σ ∧ MemHpqsSpace p q s g ∧
              Tendsto (fun k ↦ lpqsNorm p q s (compOp φ (h (σ k)) - g)) atTop (𝓝 0)) := by
  rfl

/-- Equivalence characterization for `IsCompactCompOpOnHpqs`. -/
@[simp]
theorem isCompactCompOpOnHpqs_iff {n : ℕ} {p q s : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsCompactCompOpOnHpqs p q s φ ↔
      IsBoundedCompOpOnHpqs p q s φ ∧
        ∀ h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
          (∀ k, MemHpqsSpace p q s (h k)) →
          (∃ M : ℝ, ∀ k, lpqsNorm p q s (h k) ≤ M) →
          ∃ (σ : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ),
            StrictMono σ ∧ MemHpqsSpace p q s g ∧
              Tendsto (fun k ↦ lpqsNorm p q s (compOp φ (h (σ k)) - g)) atTop (𝓝 0) := by
  rfl

/-- Compactness of `C_φ : H^{p'}(B_n) → H^{p,q,s}(B_n)`. -/
def IsCompactCompOpHardyToHpqs {n : ℕ} (p' p q s : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  IsBoundedCompOpHardyToHpqs p' p q s φ ∧
    ∀ h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
      (∀ k, MemHardySpace p' (h k)) →
      (∃ M : ℝ, ∀ k, hardyNorm p' (h k) ≤ M) →
      ∃ (σ : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ),
        StrictMono σ ∧ MemHpqsSpace p q s g ∧
          Tendsto (fun k ↦ lpqsNorm p q s (compOp φ (h (σ k)) - g)) atTop (𝓝 0)

/-- Equivalence characterization for `IsCompactCompOpHardyToHpqs`. -/
@[simp]
theorem isCompactCompOpHardyToHpqs_iff {n : ℕ} {p' p q s : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsCompactCompOpHardyToHpqs p' p q s φ ↔
      IsBoundedCompOpHardyToHpqs p' p q s φ ∧
        ∀ h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
          (∀ k, MemHardySpace p' (h k)) →
          (∃ M : ℝ, ∀ k, hardyNorm p' (h k) ≤ M) →
          ∃ (σ : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ),
            StrictMono σ ∧ MemHpqsSpace p q s g ∧
              Tendsto (fun k ↦ lpqsNorm p q s (compOp φ (h (σ k)) - g)) atTop (𝓝 0) := by
  rfl

/-- Compactness of `C_φ` on `H^p(B_n)`. -/
def IsCompactCompOpOnHardy {n : ℕ} (p : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  IsBoundedCompOpOnHardy p φ ∧
    ∀ h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
      (∀ k, MemHardySpace p (h k)) →
      (∃ M : ℝ, ∀ k, hardyNorm p (h k) ≤ M) →
      ∃ (σ : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ),
        StrictMono σ ∧ MemHardySpace p g ∧
          Tendsto (fun k ↦ hardyNorm p (compOp φ (h (σ k)) - g)) atTop (𝓝 0)

/-- Equivalence characterization for `IsCompactCompOpOnHardy`. -/
@[simp]
theorem isCompactCompOpOnHardy_iff {n : ℕ} {p : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsCompactCompOpOnHardy p φ ↔
      IsBoundedCompOpOnHardy p φ ∧
        ∀ h : ℕ → EuclideanSpace ℂ (Fin n) → ℂ,
          (∀ k, MemHardySpace p (h k)) →
          (∃ M : ℝ, ∀ k, hardyNorm p (h k) ≤ M) →
          ∃ (σ : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin n) → ℂ),
            StrictMono σ ∧ MemHardySpace p g ∧
              Tendsto (fun k ↦ hardyNorm p (compOp φ (h (σ k)) - g)) atTop (𝓝 0) := by
  rfl

/-- Compactness of `C_φ` on `H^{p,q,s}(B_n)` implies boundedness. -/
theorem IsCompactCompOpOnHpqs.isBounded {n : ℕ} {p q s : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (h : IsCompactCompOpOnHpqs p q s φ) : IsBoundedCompOpOnHpqs p q s φ :=
  ((isCompactCompOpOnHpqs_iff).mp h).1

/-- Compactness of `C_φ : H^{p'} → H^{p,q,s}` implies boundedness. -/
theorem IsCompactCompOpHardyToHpqs.isBounded {n : ℕ} {p' p q s : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (h : IsCompactCompOpHardyToHpqs p' p q s φ) : IsBoundedCompOpHardyToHpqs p' p q s φ :=
  ((isCompactCompOpHardyToHpqs_iff).mp h).1

/-- Compactness of `C_φ` on `H^p(B_n)` implies boundedness. -/
theorem IsCompactCompOpOnHardy.isBounded {n : ℕ} {p : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (h : IsCompactCompOpOnHardy p φ) : IsBoundedCompOpOnHardy p φ :=
  ((isCompactCompOpOnHardy_iff).mp h).1

/-- The supremum norm `‖φ‖_∞ = sup_{z ∈ B_n} |φ(z)|` of a self-map `φ : B_n → B_n`. -/
noncomputable def symbolSupNorm {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : ℝ :=
  sSup ((fun z : EuclideanSpace ℂ (Fin n) ↦ ‖φ z‖) '' Metric.ball 0 1)

/-- Defining equality for `symbolSupNorm`. -/
theorem symbolSupNorm_def {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    symbolSupNorm φ = sSup ((fun z : EuclideanSpace ℂ (Fin n) ↦ ‖φ z‖) '' Metric.ball 0 1) := by
  rfl

/-- `symbolSupNorm φ` is always nonnegative for self-maps (and indeed any function). -/
theorem symbolSupNorm_nonneg {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    0 ≤ symbolSupNorm φ := by
  rw [symbolSupNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

/-- For any self-map `φ` of `B_n`, `‖φ z‖ ≤ symbolSupNorm φ` and `symbolSupNorm φ ≤ 1`. -/
theorem norm_le_symbolSupNorm {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1) :
    ‖φ z‖ ≤ symbolSupNorm φ := by
  rw [symbolSupNorm_def]
  have hbdd : BddAbove ((fun w : EuclideanSpace ℂ (Fin n) ↦ ‖φ w‖) '' Metric.ball 0 1) :=
    ⟨1, fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ (mem_ball_zero_iff.mp (hmaps hw)).le⟩
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- For any self-map `φ` of `B_n`, `symbolSupNorm φ ≤ 1`. -/
theorem symbolSupNorm_le_one {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    symbolSupNorm φ ≤ 1 := by
  rw [symbolSupNorm_def]
  have hne : ((fun w : EuclideanSpace ℂ (Fin n) ↦ ‖φ w‖) '' Metric.ball 0 1).Nonempty :=
    ⟨_, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩⟩
  exact csSup_le hne fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ (mem_ball_zero_iff.mp (hmaps hw)).le

/-- Characterization `symbolSupNorm φ < 1` as uniform strict contraction into a smaller closed ball
`closedBall 0 ρ` (`ρ < 1`). -/
theorem symbolSupNorm_lt_one_iff {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    symbolSupNorm φ < 1 ↔
      ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ‖φ z‖ ≤ ρ := by
  constructor
  · intro hlt
    exact ⟨symbolSupNorm φ, ⟨symbolSupNorm_nonneg φ, hlt⟩,
      fun z hz ↦ norm_le_symbolSupNorm hmaps hz⟩
  · rintro ⟨ρ, ⟨_, hρ1⟩, hle⟩
    rw [symbolSupNorm_def]
    have hne : ((fun w : EuclideanSpace ℂ (Fin n) ↦ ‖φ w‖) '' Metric.ball 0 1).Nonempty :=
      ⟨_, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩⟩
    exact (csSup_le hne fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ hle w hw).trans_lt hρ1

/-- Boundary condition `(3.1)`: `lim_{|w| → 1⁻} (1 - |w|^2) / (1 - |φ(w)|^2) = 0`. -/
def CompactBoundaryCondition {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  ∀ ε > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
    ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, r < ‖w‖ →
      (1 - ‖w‖ ^ 2) / (1 - ‖φ w‖ ^ 2) < ε

/-- Defining equality for `CompactBoundaryCondition`. -/
theorem compactBoundaryCondition_def {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    CompactBoundaryCondition φ =
      (∀ ε > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
        ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, r < ‖w‖ →
          (1 - ‖w‖ ^ 2) / (1 - ‖φ w‖ ^ 2) < ε) := by
  rfl

/-- Equivalence characterization for `CompactBoundaryCondition`. -/
@[simp]
theorem compactBoundaryCondition_iff {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    CompactBoundaryCondition φ ↔
      ∀ ε > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
        ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, r < ‖w‖ →
          (1 - ‖w‖ ^ 2) / (1 - ‖φ w‖ ^ 2) < ε := by
  rfl

/-- A strict contraction (`symbolSupNorm φ < 1`) automatically satisfies `(3.1)`. -/
theorem compactBoundaryCondition_of_symbolSupNorm_lt_one {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) (hlt : symbolSupNorm φ < 1) :
    CompactBoundaryCondition φ := by
  rw [compactBoundaryCondition_iff]
  intro ε hε
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hle⟩ := (symbolSupNorm_lt_one_iff hmaps).mp hlt
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  set δ : ℝ := min 1 (ε * (1 - ρ ^ 2))
  have hδ : 0 < δ := lt_min one_pos (mul_pos hε h1ρ)
  set r : ℝ := max 0 (1 - δ / 2)
  refine ⟨r, ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩, fun w hw hrw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w_lt : 1 - ‖w‖ < δ / 2 := by linarith [le_max_right 0 (1 - δ / 2)]
  have h1w2_lt : 1 - ‖w‖ ^ 2 < δ := by nlinarith [norm_nonneg w]
  have hφ_den : 1 - ρ ^ 2 ≤ 1 - ‖φ w‖ ^ 2 := by
    have hnw := hle w hw
    nlinarith [norm_nonneg (φ w)]
  calc (1 - ‖w‖ ^ 2) / (1 - ‖φ w‖ ^ 2)
      ≤ (1 - ‖w‖ ^ 2) / (1 - ρ ^ 2) :=
        div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w]) h1ρ hφ_den
    _ < δ / (1 - ρ ^ 2) := (div_lt_div_iff_of_pos_right h1ρ).mpr h1w2_lt
    _ ≤ (ε * (1 - ρ ^ 2)) / (1 - ρ ^ 2) :=
        (div_le_div_iff_of_pos_right h1ρ).mpr (min_le_right _ _)
    _ = ε := mul_div_cancel_right₀ ε h1ρ.ne'

/-- Kernel Carleson-type condition `(3.3)` for `s, β` and self-map `φ : B_n → B_n`. -/
def HpqsKernelCondition {n : ℕ} (s β : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  ∃ C > 0, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
    ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∫ ξ, ((1 - ‖a‖ ^ 2) ^ s *
            ‖1 - ⟪φ (ρ • (ξ : EuclideanSpace ℂ (Fin n))), φ a⟫_ℂ‖ ^ (2 * s)) /
          ((1 - ‖φ a‖ ^ 2) ^ s *
            ‖1 - ⟪φ (ρ • (ξ : EuclideanSpace ℂ (Fin n))),
              r • (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ ((n : ℝ) + 1 + β) *
            ‖1 - ⟪ρ • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ ^ (2 * s))
          ∂(Complex.unitSphereMeasure n) ≤
        C / (1 - r * ρ) ^ (β + 1)

/-- Defining equality for `HpqsKernelCondition`. -/
theorem hpqsKernelCondition_def {n : ℕ} (s β : ℝ)
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    HpqsKernelCondition s β φ =
      (∃ C > 0, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
          ∀ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            ∫ ξ, ((1 - ‖a‖ ^ 2) ^ s *
                ‖1 - ⟪φ (ρ • (ξ : EuclideanSpace ℂ (Fin n))), φ a⟫_ℂ‖ ^ (2 * s)) /
              ((1 - ‖φ a‖ ^ 2) ^ s *
                ‖1 - ⟪φ (ρ • (ξ : EuclideanSpace ℂ (Fin n))),
                  r • (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ ((n : ℝ) + 1 + β) *
                ‖1 - ⟪ρ • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ ^ (2 * s))
              ∂(Complex.unitSphereMeasure n) ≤
            C / (1 - r * ρ) ^ (β + 1)) := by
  rfl

/-- Equivalence characterization for `HpqsKernelCondition`. -/
@[simp]
theorem hpqsKernelCondition_iff {n : ℕ} {s β : ℝ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    HpqsKernelCondition s β φ ↔
      ∃ C > 0, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
          ∀ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            ∫ ξ, ((1 - ‖a‖ ^ 2) ^ s *
                ‖1 - ⟪φ (ρ • (ξ : EuclideanSpace ℂ (Fin n))), φ a⟫_ℂ‖ ^ (2 * s)) /
              ((1 - ‖φ a‖ ^ 2) ^ s *
                ‖1 - ⟪φ (ρ • (ξ : EuclideanSpace ℂ (Fin n))),
                  r • (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ ((n : ℝ) + 1 + β) *
                ‖1 - ⟪ρ • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ ^ (2 * s))
              ∂(Complex.unitSphereMeasure n) ≤
            C / (1 - r * ρ) ^ (β + 1) := by
  rfl

end CompositionOperators

end Papers.arxiv_2505_08661
