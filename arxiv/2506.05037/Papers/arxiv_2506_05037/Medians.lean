module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.NullMeasurable

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Medians of extended-real measurable functions

This module formalizes medians and quantile medians (`\theta`-medians) of almost-everywhere finite
extended-real measurable functions, together with their sublevel/superlevel measure bounds and
difference estimates, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.05037».erealAbs`, `Papers.«arxiv-2506.05037».measurable_ereal_abs`,
  `Papers.«arxiv-2506.05037».abs_sub_coe`: extended-real absolute value `max x (-x)`,
  measurability of `EReal.abs`, and real-difference coercion helper.
- `Papers.«arxiv-2506.05037».InL0`: predicate asserting measurability and almost-everywhere
  finiteness for functions `X → EReal`.
- `Papers.«arxiv-2506.05037».qmedian` and `Papers.«arxiv-2506.05037».median`: `\theta`-median and
  `(1 / 2)`-median of an `EReal`-valued function over a set `E`.
- `Papers.«arxiv-2506.05037».sublevelSet` and `Papers.«arxiv-2506.05037».superlevelSet`:
  median sublevel and superlevel sets `E^{u,-}` and `E^{u,+}`.
- `Papers.«arxiv-2506.05037».abs_median_le_median_abs`,
  `Papers.«arxiv-2506.05037».median_add_const`,
  `Papers.«arxiv-2506.05037».median_abs_le_laverage_rpow`:
  absolute-value, translation, and `L^p`-average inequalities for medians.
- `Papers.«arxiv-2506.05037».exists_subset_abs_median_sub_const_le` and
  `Papers.«arxiv-2506.05037».exists_subset_abs_median_sub_median_le`:
  half-measure subset estimates for differences involving medians.

## Source correspondence

Corresponds to Section 3 (Medians) of `AV_Limit_at_infinity.tex`,
generalized where natural to `θ`-medians (`0 < θ < 1`) for downstream quasicontinuity arguments.
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open MeasureTheory Set Filter ENNReal
open scoped Topology

noncomputable section

section ERealHelpers

/-- Extended-real absolute value `max x (-x)` valued in `EReal`. -/
def erealAbs (x : EReal) : EReal :=
  max x (-x)

theorem erealAbs_def (x : EReal) : erealAbs x = max x (-x) :=
  rfl

@[simp]
theorem erealAbs_top : erealAbs ⊤ = ⊤ := by
  simp [erealAbs]

@[simp]
theorem erealAbs_bot : erealAbs ⊥ = ⊤ := by
  simp [erealAbs]

@[simp]
theorem erealAbs_coe (r : ℝ) : erealAbs (r : EReal) = (|r| : ℝ) := by
  rw [erealAbs, ← EReal.coe_neg]
  rcases le_total r (-r) with h | h
  · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), abs_eq_max_neg, max_eq_right h]
  · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), abs_eq_max_neg, max_eq_left h]

@[simp]
theorem erealAbs_zero : erealAbs 0 = 0 := by
  simpa using erealAbs_coe 0

theorem erealAbs_nonneg (x : EReal) : 0 ≤ erealAbs x := by
  cases x with
  | bot => simp
  | top => simp
  | coe r => simp

@[simp]
theorem erealAbs_neg (x : EReal) : erealAbs (-x) = erealAbs x := by
  simp [erealAbs, max_comm]

theorem le_erealAbs (x : EReal) : x ≤ erealAbs x :=
  le_max_left x (-x)

theorem neg_le_erealAbs (x : EReal) : -x ≤ erealAbs x :=
  le_max_right x (-x)

theorem erealAbs_le_iff {x y : EReal} : erealAbs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  rw [erealAbs, max_le_iff, EReal.neg_le, and_comm]

theorem erealAbs_eq_coe_abs (x : EReal) : erealAbs x = (x.abs : EReal) := by
  cases x with
  | bot => simp
  | top => simp
  | coe r => rw [erealAbs_coe, EReal.coe_abs]

@[simp]
theorem toENNReal_erealAbs (x : EReal) : (erealAbs x).toENNReal = x.abs := by
  rw [erealAbs_eq_coe_abs, EReal.toENNReal_coe]

@[simp]
theorem erealAbs_eq_zero_iff {x : EReal} : erealAbs x = 0 ↔ x = 0 := by
  cases x <;> simp

theorem erealAbs_ne_bot (x : EReal) : erealAbs x ≠ ⊥ :=
  ((EReal.bot_lt_coe 0).trans_le (erealAbs_nonneg x)).ne'

@[simp]
theorem erealAbs_eq_top_iff {x : EReal} : erealAbs x = ⊤ ↔ x = ⊥ ∨ x = ⊤ := by
  cases x <;> simp

theorem erealAbs_ne_top_iff {x : EReal} : erealAbs x ≠ ⊤ ↔ x ≠ ⊥ ∧ x ≠ ⊤ := by
  simp [not_or]

private lemma measurable_ereal_neg : Measurable (fun x : EReal ↦ -x) :=
  EReal.measurable_of_measurable_real <| by
    simpa using measurable_neg.coe_real_ereal

theorem measurable_erealAbs : Measurable erealAbs :=
  EReal.measurable_of_measurable_real <| by
    simpa [erealAbs_coe] using continuous_abs.measurable.coe_real_ereal

theorem measurable_ereal_abs : Measurable EReal.abs :=
  EReal.measurable_of_measurable_real <| by
    simpa [EReal.abs_def] using continuous_abs.measurable.ennreal_ofReal

theorem abs_sub_comm_ereal (x y : EReal) : (x - y).abs = (y - x).abs := by
  cases x <;> cases y <;> simp [EReal.abs_def, abs_sub_comm, ← EReal.coe_sub]

theorem abs_sub_eq_top_left {x y : EReal} (hx : x = ⊥ ∨ x = ⊤) : (x - y).abs = ⊤ := by
  rcases hx with rfl | rfl <;> cases y <;> simp

theorem abs_sub_eq_top_right {x y : EReal} (hy : y = ⊥ ∨ y = ⊤) : (x - y).abs = ⊤ := by
  rw [abs_sub_comm_ereal]
  exact abs_sub_eq_top_left hy

theorem abs_sub_coe (x y : ℝ) : ((x : EReal) - (y : EReal)).abs = ENNReal.ofReal |x - y| := by
  rw [← EReal.coe_sub, EReal.abs_def]

theorem abs_add_le_ereal (x y : EReal) : (x + y).abs ≤ x.abs + y.abs := by
  cases x with
  | bot => simp
  | top => simp
  | coe rx =>
    cases y with
    | bot => simp
    | top => simp
    | coe ry =>
      rw [← EReal.coe_add, EReal.abs_def, EReal.abs_def, EReal.abs_def,
        ← ENNReal.ofReal_add (abs_nonneg rx) (abs_nonneg ry)]
      exact ENNReal.ofReal_le_ofReal (abs_add_le rx ry)

theorem abs_sub_le_add_ereal (x y z : EReal) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  cases x with
  | bot => simp
  | top => cases y <;> simp
  | coe rx =>
    cases z with
    | bot => cases y <;> simp
    | top => cases y <;> simp
    | coe rz =>
      cases y with
      | bot => simp
      | top => simp
      | coe ry =>
        simp only [abs_sub_coe, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le rx ry rz)

theorem abs_erealAbs_sub_le (x y : EReal) : (erealAbs x - erealAbs y).abs ≤ (x - y).abs := by
  cases x with
  | bot => cases y <;> simp
  | top => cases y <;> simp
  | coe rx =>
    cases y with
    | bot => simp
    | top => simp
    | coe ry =>
      simp only [erealAbs_coe, abs_sub_coe]
      exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub rx ry)

end ERealHelpers

section L0

variable {X : Type*} [MeasurableSpace X]

/-- `InL0 μ u` asserts that `u : X → EReal` belongs to `L^0(X)`, i.e., `u` is measurable and
finite `μ`-almost everywhere. -/
def InL0 (μ : Measure X) (u : X → EReal) : Prop :=
  Measurable u ∧ ∀ᵐ x ∂μ, u x ≠ ⊥ ∧ u x ≠ ⊤

theorem InL0_def {μ : Measure X} {u : X → EReal} :
    InL0 μ u ↔ Measurable u ∧ ∀ᵐ x ∂μ, u x ≠ ⊥ ∧ u x ≠ ⊤ :=
  Iff.rfl

theorem InL0_iff {μ : Measure X} {u : X → EReal} :
    InL0 μ u ↔ Measurable u ∧ (∀ᵐ x ∂μ, u x ≠ ⊥) ∧ ∀ᵐ x ∂μ, u x ≠ ⊤ := by
  simp only [InL0_def, eventually_and]

namespace InL0

variable {μ : Measure X} {u v : X → EReal}

theorem measurable (hu : InL0 μ u) : Measurable u :=
  hu.1

theorem ae_finite (hu : InL0 μ u) : ∀ᵐ x ∂μ, u x ≠ ⊥ ∧ u x ≠ ⊤ :=
  hu.2

theorem ae_ne_bot (hu : InL0 μ u) : ∀ᵐ x ∂μ, u x ≠ ⊥ :=
  hu.2.mono fun _ h ↦ h.1

theorem ae_ne_top (hu : InL0 μ u) : ∀ᵐ x ∂μ, u x ≠ ⊤ :=
  hu.2.mono fun _ h ↦ h.2

theorem coe_toReal_ae (hu : InL0 μ u) : ∀ᵐ x ∂μ, ((u x).toReal : EReal) = u x :=
  hu.2.mono fun _ h ↦ EReal.coe_toReal h.2 h.1

theorem erealAbs (hu : InL0 μ u) : InL0 μ (fun x ↦ Papers.arxiv_2506_05037.erealAbs (u x)) :=
  ⟨measurable_erealAbs.comp hu.1,
    hu.2.mono fun _ hx ↦ ⟨erealAbs_ne_bot _, erealAbs_ne_top_iff.mpr hx⟩⟩

theorem neg (hu : InL0 μ u) : InL0 μ (fun x ↦ -u x) :=
  ⟨measurable_ereal_neg.comp hu.1,
    hu.2.mono fun _ hx ↦ ⟨by simp [hx.2], by simp [hx.1]⟩⟩

theorem add_const (hu : InL0 μ u) (c : ℝ) : InL0 μ (fun x ↦ u x + (c : EReal)) :=
  ⟨hu.1.add measurable_const,
    hu.2.mono fun _ hx ↦
      ⟨(EReal.add_ne_bot_iff).mpr ⟨hx.1, EReal.coe_ne_bot c⟩,
        EReal.add_ne_top hx.2 (EReal.coe_ne_top c)⟩⟩

theorem const_add (hu : InL0 μ u) (c : ℝ) : InL0 μ (fun x ↦ (c : EReal) + u x) := by
  simpa only [add_comm] using hu.add_const c

theorem sub_const (hu : InL0 μ u) (c : ℝ) : InL0 μ (fun x ↦ u x - (c : EReal)) := by
  simpa only [sub_eq_add_neg, ← EReal.coe_neg] using hu.add_const (-c)

theorem const_mul (hu : InL0 μ u) (c : ℝ) : InL0 μ (fun x ↦ (c : EReal) * u x) :=
  ⟨measurable_const.mul hu.1,
    hu.2.mono fun x hx ↦ by
      cases h : u x with
      | bot => exact (hx.1 h).elim
      | top => exact (hx.2 h).elim
      | coe r =>
        dsimp only
        rw [h, ← EReal.coe_mul]
        exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩

theorem mul_const (hu : InL0 μ u) (c : ℝ) : InL0 μ (fun x ↦ u x * (c : EReal)) := by
  simpa only [mul_comm] using hu.const_mul c

theorem add (hu : InL0 μ u) (hv : InL0 μ v) : InL0 μ (fun x ↦ u x + v x) :=
  ⟨hu.1.add hv.1,
    (hu.2.and hv.2).mono fun _ ⟨hx, hy⟩ ↦
      ⟨EReal.add_ne_bot_iff.mpr ⟨hx.1, hy.1⟩, EReal.add_ne_top hx.2 hy.2⟩⟩

theorem sub (hu : InL0 μ u) (hv : InL0 μ v) : InL0 μ (fun x ↦ u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem max (hu : InL0 μ u) (hv : InL0 μ v) : InL0 μ (fun x ↦ Max.max (u x) (v x)) :=
  ⟨hu.1.max hv.1,
    (hu.2.and hv.2).mono fun x ⟨hx, hy⟩ ↦ by
      dsimp only
      rcases le_total (u x) (v x) with h | h
      · rw [max_eq_right h]; exact hy
      · rw [max_eq_left h]; exact hx⟩

theorem min (hu : InL0 μ u) (hv : InL0 μ v) : InL0 μ (fun x ↦ Min.min (u x) (v x)) :=
  ⟨hu.1.min hv.1,
    (hu.2.and hv.2).mono fun x ⟨hx, hy⟩ ↦ by
      dsimp only
      rcases le_total (u x) (v x) with h | h
      · rw [min_eq_left h]; exact hx
      · rw [min_eq_right h]; exact hy⟩

theorem const (μ : Measure X) (c : ℝ) : InL0 μ (fun _ ↦ (c : EReal)) :=
  ⟨measurable_const, ae_of_all _ fun _ ↦ ⟨EReal.coe_ne_bot c, EReal.coe_ne_top c⟩⟩

theorem of_real (μ : Measure X) {f : X → ℝ} (hf : Measurable f) :
    InL0 μ (fun x ↦ (f x : EReal)) :=
  ⟨hf.coe_real_ereal, ae_of_all _ fun x ↦ ⟨EReal.coe_ne_bot (f x), EReal.coe_ne_top (f x)⟩⟩

theorem of_continuous [TopologicalSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hf : Continuous f) : InL0 μ (fun x ↦ (f x : EReal)) :=
  of_real μ hf.measurable

theorem of_ennreal {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ᵐ x ∂μ, f x ≠ ⊤) :
    InL0 μ (fun x ↦ (f x : EReal)) :=
  ⟨hf.coe_ereal_ennreal,
    hfin.mono fun x hx ↦ ⟨EReal.coe_ennreal_ne_bot (f x), EReal.coe_ennreal_eq_top_iff.not.mpr hx⟩⟩

theorem congr_ae [μ.IsComplete] (hu : InL0 μ u) (huv : u =ᵐ[μ] v) : InL0 μ v :=
  ⟨hu.1.congr_ae huv, (hu.2.and huv).mono fun _ ⟨hfin, heq⟩ ↦ heq ▸ hfin⟩

end InL0

/-- Continuous real-valued functions belong to `L^0(X)`. -/
theorem continuous_inL0 [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : Continuous f) :
    InL0 μ (fun x ↦ (f x : EReal)) :=
  InL0.of_continuous μ hf

end L0

section Medians

variable {X : Type*} [MeasurableSpace X]

/-- The `θ`-median `m_u^θ(E)` of `u : X → EReal` over `E`, defined as
`sInf {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E}`. -/
def qmedian (θ : ℝ) (μ : Measure X) (u : X → EReal) (E : Set X) : ℝ :=
  sInf {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E}

theorem qmedian_def (θ : ℝ) (μ : Measure X) (u : X → EReal) (E : Set X) :
    qmedian θ μ u E = sInf {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E} :=
  rfl

/-- The median (or `(1 / 2)`-median) `m_u(E)` of `u : X → EReal` over `E`. -/
def median (μ : Measure X) (u : X → EReal) (E : Set X) : ℝ :=
  qmedian (1 / 2) μ u E

theorem median_eq_qmedian (μ : Measure X) (u : X → EReal) (E : Set X) :
    median μ u E = qmedian (1 / 2) μ u E :=
  rfl

private lemma ennreal_ofReal_half_mul (c : ℝ≥0∞) : ENNReal.ofReal (1 / 2 : ℝ) * c = c / 2 := by
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hhalf, mul_comm, ENNReal.div_eq_inv_mul, mul_comm]

theorem median_def (μ : Measure X) (u : X → EReal) (E : Set X) :
    median μ u E = sInf {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < μ E / 2} := by
  simp only [median, qmedian, ennreal_ofReal_half_mul]

/-- The `θ`-median sublevel set `{x ∈ E | u x ≤ (qmedian θ μ u E : EReal)}`. -/
def qmedianSublevel (θ : ℝ) (E : Set X) (u : X → EReal) (μ : Measure X) : Set X :=
  {x ∈ E | u x ≤ (qmedian θ μ u E : EReal)}

/-- The `θ`-median superlevel set `{x ∈ E | (qmedian θ μ u E : EReal) ≤ u x}`. -/
def qmedianSuperlevel (θ : ℝ) (E : Set X) (u : X → EReal) (μ : Measure X) : Set X :=
  {x ∈ E | (qmedian θ μ u E : EReal) ≤ u x}

/-- The median sublevel set `E^{u,-} = {x ∈ E | u x ≤ m_u(E)}`. -/
def sublevelSet (E : Set X) (u : X → EReal) (μ : Measure X) : Set X :=
  qmedianSublevel (1 / 2) E u μ

/-- The median superlevel set `E^{u,+} = {x ∈ E | m_u(E) ≤ u x}`. -/
def superlevelSet (E : Set X) (u : X → EReal) (μ : Measure X) : Set X :=
  qmedianSuperlevel (1 / 2) E u μ

theorem qmedianSublevel_def (θ : ℝ) (E : Set X) (u : X → EReal) (μ : Measure X) :
    qmedianSublevel θ E u μ = {x ∈ E | u x ≤ (qmedian θ μ u E : EReal)} :=
  rfl

theorem qmedianSuperlevel_def (θ : ℝ) (E : Set X) (u : X → EReal) (μ : Measure X) :
    qmedianSuperlevel θ E u μ = {x ∈ E | (qmedian θ μ u E : EReal) ≤ u x} :=
  rfl

theorem sublevelSet_def (E : Set X) (u : X → EReal) (μ : Measure X) :
    sublevelSet E u μ = {x ∈ E | u x ≤ (median μ u E : EReal)} :=
  rfl

theorem superlevelSet_def (E : Set X) (u : X → EReal) (μ : Measure X) :
    superlevelSet E u μ = {x ∈ E | (median μ u E : EReal) ≤ u x} :=
  rfl

@[simp]
theorem mem_qmedianSublevel {θ : ℝ} {E : Set X} {u : X → EReal} {μ : Measure X} {x : X} :
    x ∈ qmedianSublevel θ E u μ ↔ x ∈ E ∧ u x ≤ (qmedian θ μ u E : EReal) :=
  Iff.rfl

@[simp]
theorem mem_qmedianSuperlevel {θ : ℝ} {E : Set X} {u : X → EReal} {μ : Measure X} {x : X} :
    x ∈ qmedianSuperlevel θ E u μ ↔ x ∈ E ∧ (qmedian θ μ u E : EReal) ≤ u x :=
  Iff.rfl

@[simp]
theorem mem_sublevelSet {E : Set X} {u : X → EReal} {μ : Measure X} {x : X} :
    x ∈ sublevelSet E u μ ↔ x ∈ E ∧ u x ≤ (median μ u E : EReal) :=
  Iff.rfl

@[simp]
theorem mem_superlevelSet {E : Set X} {u : X → EReal} {μ : Measure X} {x : X} :
    x ∈ superlevelSet E u μ ↔ x ∈ E ∧ (median μ u E : EReal) ≤ u x :=
  Iff.rfl

theorem qmedianSublevel_subset (θ : ℝ) (E : Set X) (u : X → EReal) (μ : Measure X) :
    qmedianSublevel θ E u μ ⊆ E :=
  fun _ hx ↦ hx.1

theorem qmedianSuperlevel_subset (θ : ℝ) (E : Set X) (u : X → EReal) (μ : Measure X) :
    qmedianSuperlevel θ E u μ ⊆ E :=
  fun _ hx ↦ hx.1

theorem sublevelSet_subset (E : Set X) (u : X → EReal) (μ : Measure X) :
    sublevelSet E u μ ⊆ E :=
  qmedianSublevel_subset _ _ _ _

theorem superlevelSet_subset (E : Set X) (u : X → EReal) (μ : Measure X) :
    superlevelSet E u μ ⊆ E :=
  qmedianSuperlevel_subset _ _ _ _

theorem qmedianSublevel_union_qmedianSuperlevel (θ : ℝ) (E : Set X) (u : X → EReal)
    (μ : Measure X) : qmedianSublevel θ E u μ ∪ qmedianSuperlevel θ E u μ = E := by
  ext x
  simp only [mem_union, mem_qmedianSublevel, mem_qmedianSuperlevel]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases le_total (u x) (qmedian θ μ u E : EReal) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

theorem sublevelSet_union_superlevelSet (E : Set X) (u : X → EReal) (μ : Measure X) :
    sublevelSet E u μ ∪ superlevelSet E u μ = E :=
  qmedianSublevel_union_qmedianSuperlevel _ _ _ _

theorem measurableSet_qmedianSublevel {θ : ℝ} {E : Set X} {u : X → EReal} {μ : Measure X}
    (hE : MeasurableSet E) (hu : Measurable u) : MeasurableSet (qmedianSublevel θ E u μ) :=
  hE.inter (hu measurableSet_Iic)

theorem measurableSet_qmedianSuperlevel {θ : ℝ} {E : Set X} {u : X → EReal} {μ : Measure X}
    (hE : MeasurableSet E) (hu : Measurable u) : MeasurableSet (qmedianSuperlevel θ E u μ) :=
  hE.inter (hu measurableSet_Ici)

theorem measurableSet_sublevelSet {E : Set X} {u : X → EReal} {μ : Measure X}
    (hE : MeasurableSet E) (hu : InL0 μ u) : MeasurableSet (sublevelSet E u μ) :=
  measurableSet_qmedianSublevel hE hu.measurable

theorem measurableSet_superlevelSet {E : Set X} {u : X → EReal} {μ : Measure X}
    (hE : MeasurableSet E) (hu : InL0 μ u) : MeasurableSet (superlevelSet E u μ) :=
  measurableSet_qmedianSuperlevel hE hu.measurable

private lemma ennreal_ofReal_mul_pos {θ : ℝ} (hθ : 0 < θ) {c : ℝ≥0∞} (hc : 0 < c) :
    0 < ENNReal.ofReal θ * c :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hθ).ne' hc.ne'

private lemma ennreal_ofReal_mul_lt_self {θ : ℝ} (hθ : θ < 1) {c : ℝ≥0∞}
    (hc_pos : 0 < c) (hc_top : c < ⊤) : ENNReal.ofReal θ * c < c := by
  have h1 : ENNReal.ofReal θ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hθ
  calc ENNReal.ofReal θ * c = c * ENNReal.ofReal θ := mul_comm _ _
    _ < c * 1 := ENNReal.mul_lt_mul_right hc_pos.ne' hc_top.ne h1
    _ = c := mul_one c

private lemma qmedianSet_upward_closed {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    {a b : ℝ} (ha : μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E) (hab : a ≤ b) :
    μ {x ∈ E | (b : EReal) < u x} < ENNReal.ofReal θ * μ E := by
  refine lt_of_le_of_lt (measure_mono ?_) ha
  intro x hx
  exact ⟨hx.1, (EReal.coe_le_coe hab).trans_lt hx.2⟩

/-- For `u ∈ L^0(X)` and measurable `E` with `0 < μ E < ⊤`, the defining upper set for
`qmedian θ μ u E` (`0 < θ`) is nonempty. -/
theorem qmedianSet_nonempty {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ : 0 < θ) (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E}.Nonempty := by
  let A : ℕ → Set X := fun n ↦ {x ∈ E | ((n : ℝ) : EReal) < u x}
  have hA_meas : ∀ n, NullMeasurableSet (A n) μ :=
    fun n ↦ (hE.inter (hu.measurable measurableSet_Ioi)).nullMeasurableSet
  have hA_anti : Antitone A := fun m n hmn x hx ↦
    ⟨hx.1, (EReal.coe_le_coe (Nat.cast_le.mpr hmn)).trans_lt hx.2⟩
  have hA0_sub : A 0 ⊆ E := fun _ hx ↦ hx.1
  have hA_fin : ∃ n, μ (A n) ≠ ∞ :=
    ⟨0, (measure_mono hA0_sub).trans_lt hE_top |>.ne⟩
  have h_inter_null : μ (⋂ n, A n) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hu.ae_ne_top)
    rw [mem_iInter] at hx
    rw [mem_ofPred_eq, not_not]
    by_contra hx_top
    cases hux : u x with
    | bot =>
      have h0 := (hx 0).2
      rw [hux] at h0
      exact not_lt_of_ge bot_le h0
    | top => exact hx_top hux
    | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_ge r
      have hn' := (hx n).2
      rw [hux, EReal.coe_lt_coe_iff] at hn'
      exact not_lt_of_ge hn hn'
  have h_tend := tendsto_measure_iInter_atTop hA_meas hA_anti hA_fin
  rw [h_inter_null] at h_tend
  have hpos := ennreal_ofReal_mul_pos hθ hE_pos
  obtain ⟨n, hn⟩ := (h_tend.eventually (gt_mem_nhds hpos)).exists
  exact ⟨(n : ℝ), hn⟩

/-- For `u ∈ L^0(X)` and `E` with `0 < μ E < ⊤`, the defining upper set for `qmedian θ μ u E`
(`θ < 1`) is bounded below. -/
theorem qmedianSet_bddBelow {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ : θ < 1) (hu : InL0 μ u) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    BddBelow {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E} := by
  let B : ℕ → Set X := fun n ↦ {x ∈ E | ((-(n : ℝ) : ℝ) : EReal) < u x}
  have hB_mono : Monotone B := fun m n hmn x hx ↦
    ⟨hx.1, (EReal.coe_le_coe (neg_le_neg (Nat.cast_le.mpr hmn))).trans_lt hx.2⟩
  have h_union : μ (⋃ n, B n) = μ E := by
    refine le_antisymm (measure_mono (iUnion_subset fun _ _ hx ↦ hx.1)) ?_
    have hsub : E ⊆ (⋃ n, B n) ∪ {x | u x = ⊥} := by
      intro x hxE
      by_cases hx_bot : u x = ⊥
      · exact Or.inr hx_bot
      · refine Or.inl (mem_iUnion.mpr ?_)
        cases hux : u x with
        | bot => exact (hx_bot hux).elim
        | top => exact ⟨0, hxE, by rw [hux]; simp⟩
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_gt (-r)
          refine ⟨n, hxE, ?_⟩
          rw [hux, EReal.coe_lt_coe_iff]
          linarith
    have hbot0 : μ {x | u x = ⊥} = 0 := by simpa using ae_iff.mp hu.ae_ne_bot
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hbot0]))
  have h_tend := tendsto_measure_iUnion_atTop (μ := μ) hB_mono
  change Tendsto (fun n ↦ μ (B n)) atTop (𝓝 (μ (⋃ n, B n))) at h_tend
  rw [h_union] at h_tend
  have hlt := ennreal_ofReal_mul_lt_self hθ hE_pos hE_top
  obtain ⟨n, hn⟩ := (h_tend.eventually (lt_mem_nhds hlt)).exists
  refine ⟨-(n : ℝ), fun a ha ↦ ?_⟩
  by_contra! ha_lt
  have hsub : B n ⊆ {x ∈ E | (a : EReal) < u x} :=
    fun x hx ↦ ⟨hx.1, (EReal.coe_lt_coe ha_lt).trans hx.2⟩
  exact absurd (hn.trans_le (measure_mono hsub)) (lt_asymm ha)

/-- Combined nonemptiness and bounded-below witness for the defining set of `qmedian θ μ u E`. -/
theorem qmedian_finite_witness {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E}.Nonempty ∧
      BddBelow {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E} :=
  ⟨qmedianSet_nonempty hθ0 hu hE hE_pos hE_top, qmedianSet_bddBelow hθ1 hu hE_pos hE_top⟩

theorem medianSet_nonempty {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < μ E / 2}.Nonempty := by
  simpa only [ennreal_ofReal_half_mul] using
    qmedianSet_nonempty (θ := 1 / 2) (by norm_num) hu hE hE_pos hE_top

theorem medianSet_bddBelow {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    BddBelow {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < μ E / 2} := by
  simpa only [ennreal_ofReal_half_mul] using
    qmedianSet_bddBelow (θ := 1 / 2) (by norm_num) hu hE_pos hE_top

/-- Combined nonemptiness and bounded-below witness for the defining set of `median μ u E`. -/
theorem median_finite_witness {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < μ E / 2}.Nonempty ∧
      BddBelow {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < μ E / 2} :=
  ⟨medianSet_nonempty hu hE hE_pos hE_top, medianSet_bddBelow hu hE_pos hE_top⟩

theorem measure_gt_qmedian_lt_of_lt {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) {a : ℝ} (ha : qmedian θ μ u E < a) :
    μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E := by
  obtain ⟨b, hb_mem, hba⟩ := exists_lt_of_csInf_lt (qmedianSet_nonempty hθ0 hu hE hE_pos hE_top) ha
  exact qmedianSet_upward_closed hb_mem hba.le

theorem le_measure_gt_qmedian_of_lt {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ1 : θ < 1) (hu : InL0 μ u) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {a : ℝ} (ha : a < qmedian θ μ u E) :
    ENNReal.ofReal θ * μ E ≤ μ {x ∈ E | (a : EReal) < u x} := by
  by_contra! hlt
  exact absurd (csInf_le (qmedianSet_bddBelow hθ1 hu hE_pos hE_top) hlt) ha.not_ge

/-- Strict superlevel measure upper bound at the `θ`-median:
`μ {x ∈ E | (qmedian θ μ u E : EReal) < u x} ≤ ENNReal.ofReal θ * μ E`. -/
theorem measure_gt_qmedian_le {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    μ {x ∈ E | (qmedian θ μ u E : EReal) < u x} ≤ ENNReal.ofReal θ * μ E := by
  let S : ℕ → Set X := fun n ↦ {x ∈ E | ((qmedian θ μ u E + 1 / ((n : ℝ) + 1) : ℝ) : EReal) < u x}
  have hS_mono : Monotone S := fun m n hmn x hx ↦ by
    refine ⟨hx.1, lt_of_le_of_lt (EReal.coe_le_coe ?_) hx.2⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    gcongr
  have hS_union : ⋃ n, S n = {x ∈ E | (qmedian θ μ u E : EReal) < u x} := by
    ext x
    simp only [S, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hxE, hxn⟩
      refine ⟨hxE, lt_of_le_of_lt (EReal.coe_le_coe ?_) hxn⟩
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · rintro ⟨hxE, hxm⟩
      cases hux : u x with
      | bot =>
        rw [hux] at hxm
        exact (not_lt_of_ge bot_le hxm).elim
      | top => exact ⟨0, hxE, EReal.coe_lt_top _⟩
      | coe r =>
        rw [hux, EReal.coe_lt_coe_iff] at hxm
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxm)
        refine ⟨n, hxE, ?_⟩
        rw [EReal.coe_lt_coe_iff]
        linarith
  have h_tend := tendsto_measure_iUnion_atTop (μ := μ) hS_mono
  change Tendsto (fun n ↦ μ (S n)) atTop (𝓝 (μ (⋃ n, S n))) at h_tend
  rw [hS_union] at h_tend
  refine le_of_tendsto h_tend (Eventually.of_forall fun n ↦ ?_)
  have hlt : qmedian θ μ u E < qmedian θ μ u E + 1 / ((n : ℝ) + 1) :=
    lt_add_of_pos_right _ (by positivity)
  exact (measure_gt_qmedian_lt_of_lt hθ0 hu hE hE_pos hE_top hlt).le

/-- Non-strict superlevel measure lower bound at the `θ`-median:
`ENNReal.ofReal θ * μ E ≤ μ (qmedianSuperlevel θ E u μ)`. -/
theorem measure_qmedianSuperlevel_ge {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    ENNReal.ofReal θ * μ E ≤ μ (qmedianSuperlevel θ E u μ) := by
  let S : ℕ → Set X := fun n ↦ {x ∈ E | ((qmedian θ μ u E - 1 / ((n : ℝ) + 1) : ℝ) : EReal) < u x}
  have hS_meas : ∀ n, NullMeasurableSet (S n) μ :=
    fun n ↦ (hE.inter (hu.measurable measurableSet_Ioi)).nullMeasurableSet
  have hS_anti : Antitone S := fun m n hmn x hx ↦ by
    refine ⟨hx.1, lt_of_le_of_lt (EReal.coe_le_coe ?_) hx.2⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm_pos hmn'
    linarith
  have hS0_sub : S 0 ⊆ E := fun _ hx ↦ hx.1
  have hS_fin : ∃ n, μ (S n) ≠ ∞ :=
    ⟨0, (measure_mono hS0_sub).trans_lt hE_top |>.ne⟩
  have hS_inter : ⋂ n, S n = qmedianSuperlevel θ E u μ := by
    ext x
    simp only [S, mem_iInter, mem_ofPred_eq, mem_qmedianSuperlevel]
    constructor
    · intro hx
      refine ⟨(hx 0).1, ?_⟩
      cases hux : u x with
      | bot =>
        have h0 := (hx 0).2
        rw [hux] at h0
        exact (not_lt_of_ge bot_le h0).elim
      | top => simp
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        by_contra! hr
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
        have hxn := (hx n).2
        rw [hux, EReal.coe_lt_coe_iff] at hxn
        linarith
    · rintro ⟨hxE, hxm⟩ n
      refine ⟨hxE, lt_of_lt_of_le (EReal.coe_lt_coe ?_) hxm⟩
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have h_tend := tendsto_measure_iInter_atTop hS_meas hS_anti hS_fin
  rw [hS_inter] at h_tend
  refine ge_of_tendsto h_tend (Eventually.of_forall fun n ↦ ?_)
  refine le_measure_gt_qmedian_of_lt hθ1 hu hE_pos hE_top ?_
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

private lemma measure_sub_complement_ge {μ : Measure X} {E A B : Set X}
    (hA : MeasurableSet A)
    (h_eq_inter : E ∩ A = {x ∈ E | x ∈ A})
    (h_eq_diff : E \ A = B)
    {a b : ℝ≥0∞} (hab : a + b = μ E) (hb : μ B ≤ b) (hb_top : b ≠ ⊤) :
    a ≤ μ {x ∈ E | x ∈ A} := by
  have hsplit : μ (E ∩ A) + μ (E \ A) = μ E := measure_inter_add_sdiff E hA
  rw [h_eq_inter, h_eq_diff] at hsplit
  have hB_top : μ B ≠ ⊤ := (hb.trans_lt (lt_top_iff_ne_top.mpr hb_top)).ne
  have hle : a + μ B ≤ μ {x ∈ E | x ∈ A} + μ B := by
    calc a + μ B ≤ a + b := add_le_add_right hb a
      _ = μ E := hab
      _ = μ {x ∈ E | x ∈ A} + μ B := hsplit.symm
  exact (ENNReal.add_le_add_iff_right hB_top).mp hle

/-- Non-strict sublevel measure lower bound at the `θ`-median:
`ENNReal.ofReal (1 - θ) * μ E ≤ μ (qmedianSublevel θ E u μ)`. -/
theorem measure_qmedianSublevel_ge {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    ENNReal.ofReal (1 - θ) * μ E ≤ μ (qmedianSublevel θ E u μ) := by
  have hgt := measure_gt_qmedian_le hθ0 hu hE hE_pos hE_top
  have hsum : ENNReal.ofReal (1 - θ) * μ E + ENNReal.ofReal θ * μ E = μ E := by
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1.le) hθ0.le, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  have hb_top : ENNReal.ofReal θ * μ E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_top.ne
  refine measure_sub_complement_ge (A := {x | u x ≤ (qmedian θ μ u E : EReal)})
    (B := {x ∈ E | (qmedian θ μ u E : EReal) < u x}) (hu.measurable measurableSet_Iic)
    rfl ?_ hsum hgt hb_top
  ext x
  simp [not_le]

/-- Strict sublevel measure upper bound at the `θ`-median:
`μ {x ∈ E | u x < (qmedian θ μ u E : EReal)} ≤ ENNReal.ofReal (1 - θ) * μ E`. -/
theorem measure_lt_qmedian_le {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    μ {x ∈ E | u x < (qmedian θ μ u E : EReal)} ≤ ENNReal.ofReal (1 - θ) * μ E := by
  have hge := measure_qmedianSuperlevel_ge hθ1 hu hE hE_pos hE_top
  have hsum : μ {x ∈ E | u x < (qmedian θ μ u E : EReal)} +
      μ (qmedianSuperlevel θ E u μ) = μ E := by
    have h : μ (E ∩ {x | (qmedian θ μ u E : EReal) ≤ u x}) +
        μ (E \ {x | (qmedian θ μ u E : EReal) ≤ u x}) = μ E :=
      measure_inter_add_sdiff E (hu.measurable measurableSet_Ici)
    have heq1 : E ∩ {x | (qmedian θ μ u E : EReal) ≤ u x} = qmedianSuperlevel θ E u μ := rfl
    have heq2 : E \ {x | (qmedian θ μ u E : EReal) ≤ u x} =
        {x ∈ E | u x < (qmedian θ μ u E : EReal)} := by
      ext x
      simp [not_le]
    rw [heq1, heq2, add_comm] at h
    exact h
  have hsum_theta : ENNReal.ofReal (1 - θ) * μ E + ENNReal.ofReal θ * μ E = μ E := by
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1.le) hθ0.le, sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  have hle : μ {x ∈ E | u x < (qmedian θ μ u E : EReal)} + ENNReal.ofReal θ * μ E ≤
      ENNReal.ofReal (1 - θ) * μ E + ENNReal.ofReal θ * μ E := by
    calc μ {x ∈ E | u x < (qmedian θ μ u E : EReal)} + ENNReal.ofReal θ * μ E
        ≤ μ {x ∈ E | u x < (qmedian θ μ u E : EReal)} + μ (qmedianSuperlevel θ E u μ) :=
          add_le_add_right hge _
      _ = μ E := hsum
      _ = ENNReal.ofReal (1 - θ) * μ E + ENNReal.ofReal θ * μ E := hsum_theta.symm
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_top.ne)).mp hle

theorem measure_gt_median_lt_of_lt {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {a : ℝ} (ha : median μ u E < a) : μ {x ∈ E | (a : EReal) < u x} < μ E / 2 := by
  simpa only [ennreal_ofReal_half_mul] using
    measure_gt_qmedian_lt_of_lt (θ := 1 / 2) (by norm_num) hu hE hE_pos hE_top ha

theorem le_measure_gt_median_of_lt {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {a : ℝ} (ha : a < median μ u E) : μ E / 2 ≤ μ {x ∈ E | (a : EReal) < u x} := by
  simpa only [ennreal_ofReal_half_mul] using
    le_measure_gt_qmedian_of_lt (θ := 1 / 2) (by norm_num) hu hE_pos hE_top ha

theorem measure_gt_median_le {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    μ {x ∈ E | (median μ u E : EReal) < u x} ≤ μ E / 2 := by
  simpa only [median, ennreal_ofReal_half_mul] using
    measure_gt_qmedian_le (θ := 1 / 2) (by norm_num) hu hE hE_pos hE_top

theorem measure_lt_median_le {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    μ {x ∈ E | u x < (median μ u E : EReal)} ≤ μ E / 2 := by
  have h := measure_lt_qmedian_le (θ := 1 / 2) (by norm_num) (by norm_num) hu hE hE_pos hE_top
  norm_num only [one_sub_div] at h
  rwa [ennreal_ofReal_half_mul] at h

/-- Half-measure lower bound for the median sublevel set `E^{u,-}`:
`μ E ≤ 2 * μ (sublevelSet E u μ)`. -/
theorem two_mul_measure_sublevelSet_ge {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    μ E ≤ 2 * μ (sublevelSet E u μ) := by
  have h := measure_qmedianSublevel_ge (θ := 1 / 2) (by norm_num) (by norm_num) hu hE hE_pos hE_top
  norm_num only [one_sub_div] at h
  rw [ennreal_ofReal_half_mul] at h
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp h |>.trans_eq (mul_comm _ _)

/-- Half-measure lower bound for the median superlevel set `E^{u,+}`:
`μ E ≤ 2 * μ (superlevelSet E u μ)`. -/
theorem two_mul_measure_superlevelSet_ge {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    μ E ≤ 2 * μ (superlevelSet E u μ) := by
  have h := measure_qmedianSuperlevel_ge (θ := 1 / 2) (by norm_num) hu hE hE_pos hE_top
  rw [ennreal_ofReal_half_mul] at h
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp h |>.trans_eq (mul_comm _ _)

end Medians

section BasicProperties

variable {X : Type*} [MeasurableSpace X]

private lemma measure_gt_le_of_ae_le {μ : Measure X} {u v : X → EReal} {E : Set X}
    (huv : ∀ᵐ x ∂μ, x ∈ E → u x ≤ v x) (a : ℝ) :
    μ {x ∈ E | (a : EReal) < u x} ≤ μ {x ∈ E | (a : EReal) < v x} := by
  have hnull : μ ({x ∈ E | (a : EReal) < u x} \ {x ∈ E | (a : EReal) < v x}) = 0 :=
    measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_ofPred_eq, not_forall] at hx ⊢
      exact ⟨hx.1.1, fun hle ↦ hx.2 ⟨hx.1.1, hx.1.2.trans_le hle⟩⟩) (ae_iff.mp huv)
  calc μ {x ∈ E | (a : EReal) < u x}
      ≤ μ (({x ∈ E | (a : EReal) < u x} \ {x ∈ E | (a : EReal) < v x}) ∪
          {x ∈ E | (a : EReal) < v x}) := measure_mono (subset_sdiff_union _ _)
    _ ≤ μ ({x ∈ E | (a : EReal) < u x} \ {x ∈ E | (a : EReal) < v x}) +
          μ {x ∈ E | (a : EReal) < v x} := measure_union_le _ _
    _ = μ {x ∈ E | (a : EReal) < v x} := by rw [hnull, zero_add]

theorem qmedian_congr_ae {θ : ℝ} {μ : Measure X} {u v : X → EReal} {E : Set X}
    (huv : u =ᵐ[μ] v) : qmedian θ μ u E = qmedian θ μ v E := by
  have hset : ∀ a : ℝ, μ {x ∈ E | (a : EReal) < u x} = μ {x ∈ E | (a : EReal) < v x} :=
    fun a ↦ le_antisymm
      (measure_gt_le_of_ae_le (huv.mono fun _ h _ ↦ h.le) a)
      (measure_gt_le_of_ae_le (huv.mono fun _ h _ ↦ h.ge) a)
  simp only [qmedian, hset]

theorem median_congr_ae {μ : Measure X} {u v : X → EReal} {E : Set X} (huv : u =ᵐ[μ] v) :
    median μ u E = median μ v E :=
  qmedian_congr_ae huv

theorem qmedian_congr_ae_restrict {θ : ℝ} {μ : Measure X} {u v : X → EReal} {E : Set X}
    (hE : MeasurableSet E) (huv : u =ᵐ[μ.restrict E] v) :
    qmedian θ μ u E = qmedian θ μ v E := by
  have hae : ∀ᵐ x ∂μ, x ∈ E → u x = v x := (ae_restrict_iff' hE).mp huv
  have hset : ∀ a : ℝ, μ {x ∈ E | (a : EReal) < u x} = μ {x ∈ E | (a : EReal) < v x} :=
    fun a ↦ le_antisymm
      (measure_gt_le_of_ae_le (hae.mono fun _ h hx ↦ (h hx).le) a)
      (measure_gt_le_of_ae_le (hae.mono fun _ h hx ↦ (h hx).ge) a)
  simp only [qmedian, hset]

theorem median_congr_ae_restrict {μ : Measure X} {u v : X → EReal} {E : Set X}
    (hE : MeasurableSet E) (huv : u =ᵐ[μ.restrict E] v) : median μ u E = median μ v E :=
  qmedian_congr_ae_restrict hE huv

theorem qmedian_mono_ae {θ : ℝ} {μ : Measure X} {u v : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hv : InL0 μ v)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    (huv : u ≤ᵐ[μ.restrict E] v) : qmedian θ μ u E ≤ qmedian θ μ v E := by
  refine csInf_le_csInf (qmedianSet_bddBelow hθ1 hu hE_pos hE_top)
    (qmedianSet_nonempty hθ0 hv hE hE_pos hE_top) fun a ha ↦ ?_
  exact (measure_gt_le_of_ae_le ((ae_restrict_iff' hE).mp huv) a).trans_lt ha

theorem qmedian_mono {θ : ℝ} {μ : Measure X} {u v : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hv : InL0 μ v)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    (huv : ∀ x ∈ E, u x ≤ v x) : qmedian θ μ u E ≤ qmedian θ μ v E :=
  qmedian_mono_ae hθ0 hθ1 hu hv hE hE_pos hE_top ((ae_restrict_iff' hE).mpr (ae_of_all _ huv))

theorem median_mono_ae {μ : Measure X} {u v : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hv : InL0 μ v) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (huv : u ≤ᵐ[μ.restrict E] v) :
    median μ u E ≤ median μ v E :=
  qmedian_mono_ae (by norm_num) (by norm_num) hu hv hE hE_pos hE_top huv

theorem median_mono {μ : Measure X} {u v : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hv : InL0 μ v) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (huv : ∀ x ∈ E, u x ≤ v x) :
    median μ u E ≤ median μ v E :=
  qmedian_mono (by norm_num) (by norm_num) hu hv hE hE_pos hE_top huv

theorem qmedian_anti_theta {θ₁ θ₂ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < 1) (hu : InL0 μ u)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    qmedian θ₂ μ u E ≤ qmedian θ₁ μ u E := by
  refine csInf_le_csInf (qmedianSet_bddBelow hθ₂ hu hE_pos hE_top)
    (qmedianSet_nonempty hθ₁ hu hE hE_pos hE_top) fun a ha ↦ ?_
  change μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ₂ * μ E
  refine ha.trans_le ?_
  gcongr

theorem median_le_qmedian {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) (hu : InL0 μ u)
    (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    median μ u E ≤ qmedian θ μ u E :=
  qmedian_anti_theta hθ0 hθ (by norm_num) hu hE hE_pos hE_top

theorem qmedian_const {θ : ℝ} {μ : Measure X} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c : ℝ) :
    qmedian θ μ (fun _ ↦ (c : EReal)) E = c := by
  have hset : {a : ℝ | μ {x ∈ E | (a : EReal) < (c : EReal)} < ENNReal.ofReal θ * μ E} =
      Ici c := by
    ext a
    simp only [mem_ofPred_eq, EReal.coe_lt_coe_iff, mem_Ici]
    by_cases hac : a < c
    · have heq : {x ∈ E | a < c} = E := by ext x; simp [hac]
      rw [heq]
      constructor
      · intro h
        exact absurd (h.trans_le (ennreal_ofReal_mul_lt_self hθ1 hE_pos hE_top).le) (lt_irrefl _)
      · intro hca
        exact absurd (hac.trans_le hca) (lt_irrefl _)
    · have hca : c ≤ a := not_lt.mp hac
      have heq : {x ∈ E | a < c} = ∅ := by ext x; simp [hac]
      rw [heq, measure_empty]
      simp [ennreal_ofReal_mul_pos hθ0 hE_pos, hca]
  rw [qmedian, hset, csInf_Ici]

theorem median_const {μ : Measure X} {E : Set X} (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c : ℝ) :
    median μ (fun _ ↦ (c : EReal)) E = c :=
  qmedian_const (by norm_num) (by norm_num) hE_pos hE_top c

theorem le_qmedian_of_ae_le {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) {m : ℝ}
    (hm : ∀ᵐ x ∂μ.restrict E, (m : EReal) ≤ u x) : m ≤ qmedian θ μ u E := by
  have h := qmedian_mono_ae hθ0 hθ1 (InL0.const μ m) hu hE hE_pos hE_top hm
  rwa [qmedian_const hθ0 hθ1 hE_pos hE_top m] at h

theorem le_qmedian_of_forall_le {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) {m : ℝ}
    (hm : ∀ x ∈ E, (m : EReal) ≤ u x) : m ≤ qmedian θ μ u E :=
  le_qmedian_of_ae_le hθ0 hθ1 hu hE hE_pos hE_top ((ae_restrict_iff' hE).mpr (ae_of_all _ hm))

theorem qmedian_le_of_ae_le {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) {M : ℝ}
    (hM : ∀ᵐ x ∂μ.restrict E, u x ≤ (M : EReal)) : qmedian θ μ u E ≤ M := by
  have h := qmedian_mono_ae hθ0 hθ1 hu (InL0.const μ M) hE hE_pos hE_top hM
  rwa [qmedian_const hθ0 hθ1 hE_pos hE_top M] at h

theorem qmedian_le_of_forall_le {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) {M : ℝ}
    (hM : ∀ x ∈ E, u x ≤ (M : EReal)) : qmedian θ μ u E ≤ M :=
  qmedian_le_of_ae_le hθ0 hθ1 hu hE hE_pos hE_top ((ae_restrict_iff' hE).mpr (ae_of_all _ hM))

theorem le_median_of_ae_le {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {m : ℝ} (hm : ∀ᵐ x ∂μ.restrict E, (m : EReal) ≤ u x) : m ≤ median μ u E :=
  le_qmedian_of_ae_le (by norm_num) (by norm_num) hu hE hE_pos hE_top hm

theorem le_median_of_forall_le {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {m : ℝ} (hm : ∀ x ∈ E, (m : EReal) ≤ u x) : m ≤ median μ u E :=
  le_qmedian_of_forall_le (by norm_num) (by norm_num) hu hE hE_pos hE_top hm

theorem median_le_of_ae_le {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {M : ℝ} (hM : ∀ᵐ x ∂μ.restrict E, u x ≤ (M : EReal)) : median μ u E ≤ M :=
  qmedian_le_of_ae_le (by norm_num) (by norm_num) hu hE hE_pos hE_top hM

theorem median_le_of_forall_le {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {M : ℝ} (hM : ∀ x ∈ E, u x ≤ (M : EReal)) : median μ u E ≤ M :=
  qmedian_le_of_forall_le (by norm_num) (by norm_num) hu hE hE_pos hE_top hM

theorem qmedian_nonneg_of_nonneg {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (hu_nn : ∀ x ∈ E, 0 ≤ u x) :
    0 ≤ qmedian θ μ u E :=
  le_qmedian_of_forall_le hθ0 hθ1 hu hE hE_pos hE_top (m := 0) (by simpa using hu_nn)

theorem median_nonneg_of_nonneg {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    (hu_nn : ∀ x ∈ E, 0 ≤ u x) : 0 ≤ median μ u E :=
  qmedian_nonneg_of_nonneg (by norm_num) (by norm_num) hu hE hE_pos hE_top hu_nn

theorem qmedian_const_mul {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) {c : ℝ} (hc : 0 ≤ c) :
    qmedian θ μ (fun x ↦ (c : EReal) * u x) E = c * qmedian θ μ u E := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [EReal.coe_zero, zero_mul]
    exact qmedian_const hθ0 hθ1 hE_pos hE_top 0
  · have hiff : ∀ (a : ℝ) (y : EReal),
        (a : EReal) < (c : EReal) * y ↔ ((a / c : ℝ) : EReal) < y := by
      intro a y
      cases y with
      | bot => simp [EReal.coe_mul_bot_of_pos hc_pos]
      | top => simp [EReal.coe_mul_top_of_pos hc_pos]
      | coe r =>
        rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, div_lt_iff₀ hc_pos]
        ring_nf
    let S₁ : Set ℝ := {a : ℝ | μ {x ∈ E | (a : EReal) < (c : EReal) * u x} < ENNReal.ofReal θ * μ E}
    let S : Set ℝ := {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E}
    have hmem : ∀ a : ℝ, a ∈ S₁ ↔ a / c ∈ S := fun a ↦ by
      simp only [S₁, S, mem_ofPred_eq, hiff]
    have hne : S.Nonempty := qmedianSet_nonempty hθ0 hu hE hE_pos hE_top
    have hbdd : BddBelow S := qmedianSet_bddBelow hθ1 hu hE_pos hE_top
    have hne₁ : S₁.Nonempty := by
      obtain ⟨b, hb⟩ := hne
      exact ⟨c * b, (hmem (c * b)).mpr (by simpa [mul_div_cancel_left₀ _ hc_pos.ne'] using hb)⟩
    have hbdd₁ : BddBelow S₁ := by
      obtain ⟨m, hm⟩ := hbdd
      refine ⟨c * m, fun a ha ↦ ?_⟩
      have hm' : m ≤ a / c := hm ((hmem a).mp ha)
      rwa [le_div_iff₀ hc_pos, mul_comm] at hm'
    rw [qmedian, qmedian]
    change sInf S₁ = c * sInf S
    refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ hc_pos]
      refine le_csInf hne fun b hb ↦ ?_
      rw [inv_mul_le_iff₀ hc_pos]
      exact csInf_le hbdd₁
        ((hmem (c * b)).mpr (by simpa [mul_div_cancel_left₀ _ hc_pos.ne'] using hb))
    · refine le_csInf hne₁ fun a ha ↦ ?_
      rw [← le_div_iff₀' hc_pos]
      exact csInf_le hbdd ((hmem a).mp ha)

theorem median_const_mul {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {c : ℝ} (hc : 0 ≤ c) :
    median μ (fun x ↦ (c : EReal) * u x) E = c * median μ u E :=
  qmedian_const_mul (by norm_num) (by norm_num) hu hE hE_pos hE_top hc

end BasicProperties

section MedianProperties

variable {X : Type*} [MeasurableSpace X]

/-- Bound on `|qmedian θ μ u E|` in terms of `qmedian θ μ (fun x ↦ erealAbs (u x)) E` when
`0 < θ ≤ 1 / 2`. -/
theorem abs_qmedian_le_qmedian_abs {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    |qmedian θ μ u E| ≤ qmedian θ μ (fun x ↦ erealAbs (u x)) E := by
  have hθ1 : θ < 1 := hθ.trans_lt (by norm_num)
  have hu_abs : InL0 μ (fun x ↦ erealAbs (u x)) := hu.erealAbs
  have h_upper : qmedian θ μ u E ≤ qmedian θ μ (fun x ↦ erealAbs (u x)) E :=
    qmedian_mono hθ0 hθ1 hu hu_abs hE hE_pos hE_top fun x _ ↦ le_erealAbs (u x)
  have h_lower : -qmedian θ μ u E ≤ qmedian θ μ (fun x ↦ erealAbs (u x)) E := by
    refine le_csInf (qmedianSet_nonempty hθ0 hu_abs hE hE_pos hE_top) fun a ha ↦ ?_
    rw [neg_le]
    by_contra! hm
    have hgt : μ {x ∈ E | (qmedian θ μ u E : EReal) < u x} ≤ ENNReal.ofReal θ * μ E :=
      measure_gt_qmedian_le hθ0 hu hE hE_pos hE_top
    have hsub1 : {x ∈ E | ((-a : ℝ) : EReal) ≤ u x} ⊆
        {x ∈ E | (qmedian θ μ u E : EReal) < u x} :=
      fun x hx ↦ ⟨hx.1, (EReal.coe_lt_coe hm).trans_le hx.2⟩
    have hsub2 : {x ∈ E | u x < ((-a : ℝ) : EReal)} ⊆
        {x ∈ E | (a : EReal) < erealAbs (u x)} := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      by_contra! hle
      rw [erealAbs_le_iff, ← EReal.coe_neg] at hle
      exact not_lt_of_ge hle.1 hx.2
    have h_m1 : μ {x ∈ E | ((-a : ℝ) : EReal) ≤ u x} ≤ ENNReal.ofReal θ * μ E :=
      (measure_mono hsub1).trans hgt
    have h_m2 : μ {x ∈ E | u x < ((-a : ℝ) : EReal)} < ENNReal.ofReal θ * μ E :=
      (measure_mono hsub2).trans_lt ha
    have h_split : μ {x ∈ E | ((-a : ℝ) : EReal) ≤ u x} +
        μ {x ∈ E | u x < ((-a : ℝ) : EReal)} = μ E := by
      have h : μ (E ∩ {x | ((-a : ℝ) : EReal) ≤ u x}) +
          μ (E \ {x | ((-a : ℝ) : EReal) ≤ u x}) = μ E :=
        measure_inter_add_sdiff E (hu.measurable measurableSet_Ici)
      have heq1 : E ∩ {x | ((-a : ℝ) : EReal) ≤ u x} =
          {x ∈ E | ((-a : ℝ) : EReal) ≤ u x} := rfl
      have heq2 : E \ {x | ((-a : ℝ) : EReal) ≤ u x} =
          {x ∈ E | u x < ((-a : ℝ) : EReal)} := by
        ext x
        simp [not_le]
      rwa [heq1, heq2] at h
    have hsubE : {x ∈ E | ((-a : ℝ) : EReal) ≤ u x} ⊆ E := fun _ hx ↦ hx.1
    have h_m1_top : μ {x ∈ E | ((-a : ℝ) : EReal) ≤ u x} ≠ ∞ :=
      (measure_mono hsubE).trans_lt hE_top |>.ne
    have h_lt_sum : μ E < ENNReal.ofReal θ * μ E + ENNReal.ofReal θ * μ E := by
      nth_rw 1 [← h_split]
      exact ENNReal.add_lt_add_of_le_of_lt h_m1_top h_m1 h_m2
    have h_sum_le : ENNReal.ofReal θ * μ E + ENNReal.ofReal θ * μ E ≤ μ E := by
      calc ENNReal.ofReal θ * μ E + ENNReal.ofReal θ * μ E
          = (ENNReal.ofReal θ + ENNReal.ofReal θ) * μ E := (add_mul _ _ _).symm
        _ ≤ 1 * μ E := by
            gcongr
            rw [← ENNReal.ofReal_add hθ0.le hθ0.le, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ = μ E := one_mul _
    exact absurd (h_lt_sum.trans_le h_sum_le) (lt_irrefl _)
  exact abs_le.mpr ⟨neg_le.mp h_lower, h_upper⟩

/-- Bound on `|median μ u E|` in terms of `median μ (fun x ↦ erealAbs (u x)) E`. -/
theorem abs_median_le_median_abs {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    |median μ u E| ≤ median μ (fun x ↦ erealAbs (u x)) E :=
  abs_qmedian_le_qmedian_abs (by norm_num) (le_refl _) hu hE hE_pos hE_top

/-- Translation invariance of `θ`-medians under addition of a real constant `c`. -/
theorem qmedian_add_const {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c : ℝ) :
    qmedian θ μ u E + c = qmedian θ μ (fun x ↦ u x + (c : EReal)) E := by
  have hiff : ∀ (a : ℝ) (y : EReal),
      (a : EReal) < y + (c : EReal) ↔ ((a - c : ℝ) : EReal) < y := by
    intro a y
    cases y with
    | bot => simp
    | top => exact iff_of_true (EReal.coe_lt_top _) (EReal.coe_lt_top _)
    | coe r =>
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, sub_lt_iff_lt_add]
  let S₁ : Set ℝ := {a : ℝ | μ {x ∈ E | (a : EReal) < u x + (c : EReal)} < ENNReal.ofReal θ * μ E}
  let S : Set ℝ := {a : ℝ | μ {x ∈ E | (a : EReal) < u x} < ENNReal.ofReal θ * μ E}
  have hmem : ∀ a : ℝ, a ∈ S₁ ↔ a - c ∈ S := fun a ↦ by
    simp only [S₁, S, mem_ofPred_eq, hiff]
  have hne : S.Nonempty := qmedianSet_nonempty hθ0 hu hE hE_pos hE_top
  have hbdd : BddBelow S := qmedianSet_bddBelow hθ1 hu hE_pos hE_top
  have hne₁ : S₁.Nonempty := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨b + c, (hmem (b + c)).mpr (by simpa [add_sub_cancel_right] using hb)⟩
  have hbdd₁ : BddBelow S₁ := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨m + c, fun a ha ↦ le_sub_iff_add_le.mp (hm ((hmem a).mp ha))⟩
  rw [qmedian, qmedian]
  change sInf S + c = sInf S₁
  refine le_antisymm ?_ ?_
  · refine le_csInf hne₁ fun a ha ↦ ?_
    exact le_sub_iff_add_le.mp (csInf_le hbdd ((hmem a).mp ha))
  · rw [← sub_le_iff_le_add]
    refine le_csInf hne fun b hb ↦ ?_
    rw [sub_le_iff_le_add]
    exact csInf_le hbdd₁ ((hmem (b + c)).mpr (by simpa [add_sub_cancel_right] using hb))

/-- Translation invariance of medians under addition of a real constant `c`. -/
theorem median_add_const {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c : ℝ) :
    median μ u E + c = median μ (fun x ↦ u x + (c : EReal)) E :=
  qmedian_add_const (by norm_num) (by norm_num) hu hE hE_pos hE_top c

/-- Translation equivariance of `θ`-medians under subtraction of a real constant `c`. -/
theorem qmedian_sub_const {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c : ℝ) :
    qmedian θ μ u E - c = qmedian θ μ (fun x ↦ u x - (c : EReal)) E := by
  simpa only [sub_eq_add_neg, ← EReal.coe_neg] using
    qmedian_add_const hθ0 hθ1 hu hE hE_pos hE_top (-c)

/-- Translation equivariance of medians under subtraction of a real constant `c`. -/
theorem median_sub_const {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c : ℝ) :
    median μ u E - c = median μ (fun x ↦ u x - (c : EReal)) E :=
  qmedian_sub_const (by norm_num) (by norm_num) hu hE hE_pos hE_top c

/-- `p`-th power Chebyshev bound for the `θ`-median of `erealAbs ∘ u` over `E`. -/
theorem rpow_qmedian_abs_le_laverage_rpow {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (qmedian θ μ (fun x ↦ erealAbs (u x)) E) ^ p ≤
      (ENNReal.ofReal θ)⁻¹ * ⨍⁻ x in E, (u x).abs ^ p ∂μ := by
  let v : X → EReal := fun x ↦ erealAbs (u x)
  have hv : InL0 μ v := hu.erealAbs
  let m : ℝ := qmedian θ μ v E
  let S : Set X := qmedianSuperlevel θ E v μ
  have hS_ge : ENNReal.ofReal θ * μ E ≤ μ S :=
    measure_qmedianSuperlevel_ge hθ1 hv hE hE_pos hE_top
  have h_pt : ∀ x ∈ S, ENNReal.ofReal m ^ p ≤ (u x).abs ^ p := by
    intro x hx
    have hx' : (m : EReal) ≤ v x := hx.2
    have hle : ENNReal.ofReal m ≤ (u x).abs := by
      rw [← EReal.real_coe_toENNReal, ← toENNReal_erealAbs (u x)]
      exact EReal.toENNReal_le_toENNReal hx'
    exact ENNReal.rpow_le_rpow hle hp.le
  have h_int : ENNReal.ofReal m ^ p * μ S ≤ ∫⁻ x in E, (u x).abs ^ p ∂μ := by
    calc ENNReal.ofReal m ^ p * μ S
        = ∫⁻ _ in S, ENNReal.ofReal m ^ p ∂μ := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ x in S, (u x).abs ^ p ∂μ :=
          setLIntegral_mono' (measurableSet_qmedianSuperlevel hE hv.measurable) h_pt
      _ ≤ ∫⁻ x in E, (u x).abs ^ p ∂μ :=
          lintegral_mono_set (qmedianSuperlevel_subset θ E v μ)
  have h_mul : ENNReal.ofReal θ * (μ E * ENNReal.ofReal m ^ p) ≤ ∫⁻ x in E, (u x).abs ^ p ∂μ := by
    calc ENNReal.ofReal θ * (μ E * ENNReal.ofReal m ^ p)
        = (ENNReal.ofReal θ * μ E) * ENNReal.ofReal m ^ p := by ring
      _ ≤ μ S * ENNReal.ofReal m ^ p := by gcongr
      _ = ENNReal.ofReal m ^ p * μ S := mul_comm _ _
      _ ≤ ∫⁻ x in E, (u x).abs ^ p ∂μ := h_int
  have h_avg : ENNReal.ofReal θ * ENNReal.ofReal m ^ p ≤ ⨍⁻ x in E, (u x).abs ^ p ∂μ := by
    rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (.inl hE_pos.ne') (.inl hE_top.ne)]
    calc ENNReal.ofReal θ * ENNReal.ofReal m ^ p * μ E
        = ENNReal.ofReal θ * (μ E * ENNReal.ofReal m ^ p) := by ring
      _ ≤ ∫⁻ x in E, (u x).abs ^ p ∂μ := h_mul
  have hθ_pos' : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ0).ne'
  rw [← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl hθ_pos') (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h_avg

/-- `L^p`-average upper bound for `qmedian θ μ (fun x ↦ erealAbs (u x)) E` using `EReal.abs`. -/
theorem qmedian_abs_le_laverage_rpow' {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (qmedian θ μ (fun x ↦ erealAbs (u x)) E) ≤
      ((ENNReal.ofReal θ)⁻¹ * ⨍⁻ x in E, (u x).abs ^ p ∂μ) ^ (1 / p) := by
  have hpow := ENNReal.rpow_le_rpow
    (rpow_qmedian_abs_le_laverage_rpow hθ0 hθ1 hu hE hE_pos hE_top hp)
    (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hpow

/-- `L^p`-average upper bound for `qmedian θ μ (fun x ↦ erealAbs (u x)) E`. -/
theorem qmedian_abs_le_laverage_rpow {θ : ℝ} {μ : Measure X} {u : X → EReal} {E : Set X}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (qmedian θ μ (fun x ↦ erealAbs (u x)) E) ≤
      ((ENNReal.ofReal θ)⁻¹ * ⨍⁻ x in E, (erealAbs (u x)).toENNReal ^ p ∂μ) ^ (1 / p) := by
  simpa only [toENNReal_erealAbs] using
    qmedian_abs_le_laverage_rpow' hθ0 hθ1 hu hE hE_pos hE_top hp

private lemma ennreal_inv_ofReal_half : (ENNReal.ofReal (1 / 2 : ℝ))⁻¹ = 2 := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]
  norm_num

/-- `L^p`-average upper bound for `median μ (fun x ↦ erealAbs (u x)) E`. -/
theorem median_abs_le_laverage_rpow {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (median μ (fun x ↦ erealAbs (u x)) E) ≤
      (2 * ⨍⁻ x in E, (erealAbs (u x)).toENNReal ^ p ∂μ) ^ (1 / p) := by
  have h := qmedian_abs_le_laverage_rpow (θ := 1 / 2) (by norm_num) (by norm_num)
    hu hE hE_pos hE_top hp
  rwa [ennreal_inv_ofReal_half] at h

/-- `L^p`-average upper bound for `median μ (fun x ↦ erealAbs (u x)) E` using `EReal.abs`. -/
theorem median_abs_le_laverage_rpow' {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (median μ (fun x ↦ erealAbs (u x)) E) ≤
      (2 * ⨍⁻ x in E, (u x).abs ^ p ∂μ) ^ (1 / p) := by
  simpa only [toENNReal_erealAbs] using median_abs_le_laverage_rpow hu hE hE_pos hE_top hp

/-- Integral-average form of `median_abs_le_laverage_rpow'` over `E`. -/
theorem median_abs_le_setLIntegral_rpow {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (median μ (fun x ↦ erealAbs (u x)) E) ≤
      (2 * (∫⁻ x in E, (u x).abs ^ p ∂μ) / μ E) ^ (1 / p) := by
  have h := median_abs_le_laverage_rpow' hu hE hE_pos hE_top hp
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul] at h
  rwa [ENNReal.div_eq_inv_mul, mul_left_comm]

/-- Real-valued version of `median_abs_le_laverage_rpow'` when the `L^p`-average is finite. -/
theorem median_abs_le_toReal_laverage_rpow {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {p : ℝ} (hp : 0 < p) (hfin : ⨍⁻ x in E, (u x).abs ^ p ∂μ ≠ ⊤) :
    median μ (fun x ↦ erealAbs (u x)) E ≤
      (2 * (⨍⁻ x in E, (u x).abs ^ p ∂μ).toReal) ^ (1 / p) := by
  have h := median_abs_le_laverage_rpow' hu hE hE_pos hE_top hp
  have h_top : (2 * ⨍⁻ x in E, (u x).abs ^ p ∂μ) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hp.le)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin)
  rw [ENNReal.ofReal_le_iff_le_toReal h_top, ← ENNReal.toReal_rpow,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  exact h

/-- Combined bound `|median μ u E| ≤ (2 * ⨍⁻ x in E, (u x).abs ^ p ∂μ) ^ (1 / p)` in `ℝ≥0∞`. -/
theorem abs_median_le_laverage_rpow {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal |median μ u E| ≤ (2 * ⨍⁻ x in E, (u x).abs ^ p ∂μ) ^ (1 / p) :=
  (ENNReal.ofReal_le_ofReal (abs_median_le_median_abs hu hE hE_pos hE_top)).trans
    (median_abs_le_laverage_rpow' hu hE hE_pos hE_top hp)

/-- Combined statement of the absolute-value, constant-translation, and `L^p`-average median
properties. -/
theorem median_prps {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) :
    |median μ u E| ≤ median μ (fun x ↦ erealAbs (u x)) E ∧
      (∀ c : ℝ, median μ u E + c = median μ (fun x ↦ u x + (c : EReal)) E) ∧
      (∀ {p : ℝ}, 0 < p → ENNReal.ofReal (median μ (fun x ↦ erealAbs (u x)) E) ≤
        (2 * ⨍⁻ x in E, (erealAbs (u x)).toENNReal ^ p ∂μ) ^ (1 / p)) :=
  ⟨abs_median_le_median_abs hu hE hE_pos hE_top,
    median_add_const hu hE hE_pos hE_top,
    fun hp ↦ median_abs_le_laverage_rpow hu hE hE_pos hE_top hp⟩

end MedianProperties

section DifferenceEstimates

variable {X : Type*} [MeasurableSpace X]

private lemma ofReal_abs_sub_le_abs_sub_of_le {m c : ℝ} {y : EReal}
    (hcm : c ≤ m) (hmy : (m : EReal) ≤ y) :
    ENNReal.ofReal |m - c| ≤ (y - (c : EReal)).abs := by
  cases y with
  | bot => exact absurd hmy (not_le_of_gt (EReal.bot_lt_coe m))
  | top => simp
  | coe r =>
    rw [abs_sub_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmr : m ≤ r := EReal.coe_le_coe_iff.mp hmy
    rw [abs_of_nonneg (sub_nonneg.mpr hcm)]
    exact (sub_le_sub_right hmr c).trans (le_abs_self (r - c))

private lemma ofReal_abs_sub_le_abs_sub_of_ge {m c : ℝ} {y : EReal}
    (hmc : m ≤ c) (hym : y ≤ (m : EReal)) :
    ENNReal.ofReal |m - c| ≤ (y - (c : EReal)).abs := by
  cases y with
  | bot => simp
  | top => exact absurd hym (not_le_of_gt (EReal.coe_lt_top m))
  | coe r =>
    rw [abs_sub_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrm : r ≤ m := EReal.coe_le_coe_iff.mp hym
    rw [abs_of_nonpos (sub_nonpos.mpr hmc), neg_sub]
    refine (sub_le_sub_left hrm c).trans ?_
    rw [← neg_sub]
    exact neg_le_abs (r - c)

private lemma ofReal_abs_sub_le_abs_sub_pair {m₁ m₂ : ℝ} {x y : EReal}
    (hm : m₁ ≤ m₂) (hxm : x ≤ (m₁ : EReal)) (hmy : (m₂ : EReal) ≤ y) :
    ENNReal.ofReal |m₁ - m₂| ≤ (x - y).abs := by
  cases x with
  | bot => simp
  | top => exact absurd hxm (not_le_of_gt (EReal.coe_lt_top m₁))
  | coe rx =>
    cases y with
    | bot => exact absurd hmy (not_le_of_gt (EReal.bot_lt_coe m₂))
    | top => simp
    | coe ry =>
      rw [abs_sub_coe]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrx : rx ≤ m₁ := EReal.coe_le_coe_iff.mp hxm
      have hry : m₂ ≤ ry := EReal.coe_le_coe_iff.mp hmy
      rw [abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
      refine (sub_le_sub hry hrx).trans ?_
      rw [← neg_sub]
      exact neg_le_abs (rx - ry)

/-- Quantile-median variant of the half-measure constant-shift estimate. -/
theorem exists_subset_abs_qmedian_sub_const_le {θ : ℝ} {μ : Measure X} {u : X → EReal}
    {E : Set X} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : InL0 μ u) (hE : MeasurableSet E)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c : ℝ) :
    ∃ E_tilde ⊆ E, MeasurableSet E_tilde ∧
      min (ENNReal.ofReal θ) (ENNReal.ofReal (1 - θ)) * μ E ≤ μ E_tilde ∧
      ∀ x ∈ E_tilde, ENNReal.ofReal |qmedian θ μ u E - c| ≤ (u x - (c : EReal)).abs := by
  by_cases hcm : c ≤ qmedian θ μ u E
  · refine ⟨qmedianSuperlevel θ E u μ, qmedianSuperlevel_subset θ E u μ,
      measurableSet_qmedianSuperlevel hE hu.measurable, ?_, ?_⟩
    · refine le_trans ?_ (measure_qmedianSuperlevel_ge hθ1 hu hE hE_pos hE_top)
      gcongr
      exact min_le_left _ _
    · exact fun x hx ↦ ofReal_abs_sub_le_abs_sub_of_le hcm hx.2
  · have hmc : qmedian θ μ u E ≤ c := (not_le.mp hcm).le
    refine ⟨qmedianSublevel θ E u μ, qmedianSublevel_subset θ E u μ,
      measurableSet_qmedianSublevel hE hu.measurable, ?_, ?_⟩
    · refine le_trans ?_ (measure_qmedianSublevel_ge hθ0 hθ1 hu hE hE_pos hE_top)
      gcongr
      exact min_le_right _ _
    · exact fun x hx ↦ ofReal_abs_sub_le_abs_sub_of_ge hmc hx.2

/-- For every `c : ℝ`, there is a measurable subset `E_tilde ⊆ E` with `μ E ≤ 2 * μ E_tilde`
such that `|median μ u E - c| ≤ |(u x - c)|` (in `ℝ≥0∞`) for all `x ∈ E_tilde`. -/
theorem exists_subset_abs_median_sub_const_le {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c : ℝ) :
    ∃ E_tilde ⊆ E, MeasurableSet E_tilde ∧ μ E ≤ 2 * μ E_tilde ∧
      ∀ x ∈ E_tilde, ENNReal.ofReal |median μ u E - c| ≤ (u x - (c : EReal)).abs := by
  by_cases hcm : c ≤ median μ u E
  · exact ⟨superlevelSet E u μ, superlevelSet_subset E u μ,
      measurableSet_superlevelSet hE hu, two_mul_measure_superlevelSet_ge hu hE hE_pos hE_top,
      fun x hx ↦ ofReal_abs_sub_le_abs_sub_of_le hcm hx.2⟩
  · exact ⟨sublevelSet E u μ, sublevelSet_subset E u μ,
      measurableSet_sublevelSet hE hu, two_mul_measure_sublevelSet_ge hu hE hE_pos hE_top,
      fun x hx ↦ ofReal_abs_sub_le_abs_sub_of_ge (not_le.mp hcm).le hx.2⟩

/-- Real-valued pointwise version of `exists_subset_abs_median_sub_const_le` at points where `u x`
is finite. -/
theorem exists_subset_abs_median_sub_const_le_real {μ : Measure X} {u : X → EReal} {E : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (c : ℝ) :
    ∃ E_tilde ⊆ E, MeasurableSet E_tilde ∧ μ E ≤ 2 * μ E_tilde ∧
      ∀ x ∈ E_tilde, u x ≠ ⊥ → u x ≠ ⊤ → |median μ u E - c| ≤ |(u x).toReal - c| := by
  obtain ⟨E_tilde, hsub, hmeas, hμ, hle⟩ :=
    exists_subset_abs_median_sub_const_le hu hE hE_pos hE_top c
  refine ⟨E_tilde, hsub, hmeas, hμ, fun x hx hbot htop ↦ ?_⟩
  have h1 := hle x hx
  rw [← EReal.coe_toReal htop hbot, abs_sub_coe, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h1
  exact h1

/-- For measurable sets `E, F` of positive finite measure, there exist measurable subsets
`E_tilde ⊆ E` and `F_tilde ⊆ F` with `μ E ≤ 2 * μ E_tilde`, `μ F ≤ 2 * μ F_tilde`, and
`|median μ u E - median μ u F| ≤ |(u x - u y)|` (in `ℝ≥0∞`) for all `x ∈ E_tilde`,
`y ∈ F_tilde`. -/
theorem exists_subset_abs_median_sub_median_le {μ : Measure X} {u : X → EReal} {E F : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (hF_pos : 0 < μ F) (hF_top : μ F < ⊤) :
    ∃ E_tilde ⊆ E, ∃ F_tilde ⊆ F, MeasurableSet E_tilde ∧ MeasurableSet F_tilde ∧
      μ E ≤ 2 * μ E_tilde ∧ μ F ≤ 2 * μ F_tilde ∧
      ∀ x ∈ E_tilde, ∀ y ∈ F_tilde,
        ENNReal.ofReal |median μ u E - median μ u F| ≤ (u x - u y).abs := by
  by_cases hm : median μ u E ≤ median μ u F
  · exact ⟨sublevelSet E u μ, sublevelSet_subset E u μ,
      superlevelSet F u μ, superlevelSet_subset F u μ,
      measurableSet_sublevelSet hE hu, measurableSet_superlevelSet hF hu,
      two_mul_measure_sublevelSet_ge hu hE hE_pos hE_top,
      two_mul_measure_superlevelSet_ge hu hF hF_pos hF_top,
      fun x hx y hy ↦ ofReal_abs_sub_le_abs_sub_pair hm hx.2 hy.2⟩
  · have hm' : median μ u F ≤ median μ u E := (not_le.mp hm).le
    refine ⟨superlevelSet E u μ, superlevelSet_subset E u μ,
      sublevelSet F u μ, sublevelSet_subset F u μ,
      measurableSet_superlevelSet hE hu, measurableSet_sublevelSet hF hu,
      two_mul_measure_superlevelSet_ge hu hE hE_pos hE_top,
      two_mul_measure_sublevelSet_ge hu hF hF_pos hF_top, fun x hx y hy ↦ ?_⟩
    rw [abs_sub_comm, abs_sub_comm_ereal]
    exact ofReal_abs_sub_le_abs_sub_pair hm' hy.2 hx.2

/-- Real-valued pointwise version of `exists_subset_abs_median_sub_median_le` at points where
`u x` and `u y` are finite. -/
theorem exists_subset_abs_median_sub_median_le_real {μ : Measure X} {u : X → EReal} {E F : Set X}
    (hu : InL0 μ u) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE_pos : 0 < μ E) (hE_top : μ E < ⊤) (hF_pos : 0 < μ F) (hF_top : μ F < ⊤) :
    ∃ E_tilde ⊆ E, ∃ F_tilde ⊆ F, MeasurableSet E_tilde ∧ MeasurableSet F_tilde ∧
      μ E ≤ 2 * μ E_tilde ∧ μ F ≤ 2 * μ F_tilde ∧
      ∀ x ∈ E_tilde, ∀ y ∈ F_tilde,
        u x ≠ ⊥ → u x ≠ ⊤ → u y ≠ ⊥ → u y ≠ ⊤ →
          |median μ u E - median μ u F| ≤ |(u x).toReal - (u y).toReal| := by
  obtain ⟨E_tilde, hE_sub, F_tilde, hF_sub, hE_m, hF_m, hμE, hμF, hle⟩ :=
    exists_subset_abs_median_sub_median_le hu hE hF hE_pos hE_top hF_pos hF_top
  refine ⟨E_tilde, hE_sub, F_tilde, hF_sub, hE_m, hF_m, hμE, hμF,
    fun x hx y hy hx_bot hx_top hy_bot hy_top ↦ ?_⟩
  have h1 := hle x hx y hy
  rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot, abs_sub_coe,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h1
  exact h1

end DifferenceEstimates

section NonVacuity

/-- Non-vacuity witness on `ℝ` with a Borel measure `μ`: the hypotheses of `InL0`, `median_prps`,
`exists_subset_abs_median_sub_const_le`, and `exists_subset_abs_median_sub_median_le` are jointly
satisfied on `E = Icc (0 : ℝ) 1` and `F = Icc (1 : ℝ) 2` for `u x = (x : EReal)`. -/
theorem exists_median_witness_real :
    ∃ (μ : Measure ℝ) (E F : Set ℝ) (u : ℝ → EReal),
      InL0 μ u ∧ MeasurableSet E ∧ MeasurableSet F ∧
        0 < μ E ∧ μ E < ⊤ ∧ 0 < μ F ∧ μ F < ⊤ ∧
        |median μ u E| ≤ median μ (fun x ↦ erealAbs (u x)) E ∧
        0 ≤ median μ u F := by
  let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2
  let E : Set ℝ := Icc 0 1
  let F : Set ℝ := Icc 1 2
  let u : ℝ → EReal := fun x ↦ (x : EReal)
  have hu : InL0 μ u := continuous_inL0 μ continuous_id
  have hE : MeasurableSet E := measurableSet_Icc
  have hF : MeasurableSet F := measurableSet_Icc
  have hE_vol : μ E = 2 := by
    simp [μ, E, Measure.dirac_apply' _ hE, one_add_one_eq_two]
  have hF_vol : μ F = 2 := by
    simp [μ, F, Measure.dirac_apply' _ hF, one_add_one_eq_two]
  have hE_pos : 0 < μ E := by simp [hE_vol]
  have hE_top : μ E < ⊤ := by simp [hE_vol]
  have hF_pos : 0 < μ F := by simp [hF_vol]
  have hF_top : μ F < ⊤ := by simp [hF_vol]
  refine ⟨μ, E, F, u, hu, hE, hF, hE_pos, hE_top, hF_pos, hF_top,
    abs_median_le_median_abs hu hE hE_pos hE_top,
    median_nonneg_of_nonneg hu hF hF_pos hF_top fun x hx ↦ ?_⟩
  exact EReal.coe_nonneg.mpr (by linarith [hx.1])

end NonVacuity

end

end Papers.arxiv_2506_05037
