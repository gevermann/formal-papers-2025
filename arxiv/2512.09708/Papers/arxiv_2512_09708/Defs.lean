module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "A simple geometric proof
   for the characterisation of e-merging functions", arXiv:2512.09708,
   https://arxiv.org/abs/2512.09708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# E-Variables, E-Merging Functions, and Discrete Empirical Calibration

This module establishes the foundational definitions and discrete calibration bounds for
e-merging and generalised e-merging functions:

- **Null-hypothesis e-variables**: `Papers.«arxiv-2512.09708».IsNullEVariable` packages Borel
  measurability of `E : 𝒳 → ℝ≥0` together with `ProbabilityTheory.IsEVariable` under every
  probability measure `P ∈ ℋ`, with `lintegral`, domination, null-set monotonicity, constant,
  and Dirac-singleton characterizations.
- **E-merging and generalised e-merging functions**:
  `Papers.«arxiv-2512.09708».IsEMergingFunction` (monotone maps preserving null e-variables) and
  `Papers.«arxiv-2512.09708».IsGeneralisedEMerging` (Borel measurable maps preserving null
  e-variables). Testing on a lifted Dirac space shows that every e-merging function is
  automatically Borel measurable and hence a generalised e-merging function
  (`Papers.«arxiv-2512.09708».IsEMergingFunction.isGeneralisedEMerging`).
- **Affine e-merging functions**: `Papers.«arxiv-2512.09708».affineEMerging` realizes the
  canonical subconvex affine calibrators `1 + ∑ k, w k * (u k - 1)` for `w ≥ 0`, `∑ k, w k ≤ 1`,
  showing every Borel function dominated by such an affine map is generalised e-merging.
- **Empirical discrete distribution and linear growth bound**:
  `Papers.«arxiv-2512.09708».finiteWeightedMeasure` on `ULift.{u} (Fin n)` proves that every
  generalised e-merging function satisfies `∑ j, q j * F (u j) ≤ 1` whenever
  `∑ j, q j • u j = 1` (`Papers.«arxiv-2512.09708».eMerging_convexComb_le_one`), yielding the
  global linear growth bound `(F u : ℝ) ≤ 2 + ∑ k, (u k : ℝ)`
  (`Papers.«arxiv-2512.09708».eMerging_le_two_add_sum`).

## Main declarations

- `Papers.«arxiv-2512.09708».IsNullEVariable`,
  `Papers.«arxiv-2512.09708».isNullEVariable_iff_lintegral_le_one`,
  `Papers.«arxiv-2512.09708».IsNullEVariable.mono`,
  `Papers.«arxiv-2512.09708».IsNullEVariable.mono_null`,
  `Papers.«arxiv-2512.09708».isNullEVariable_singleton_dirac_iff`.
- `Papers.«arxiv-2512.09708».IsEMergingFunction`,
  `Papers.«arxiv-2512.09708».IsEMergingFunction.measurable`,
  `Papers.«arxiv-2512.09708».IsGeneralisedEMerging`,
  `Papers.«arxiv-2512.09708».IsEMergingFunction.isGeneralisedEMerging`,
  `Papers.«arxiv-2512.09708».IsGeneralisedEMerging.mono`,
  `Papers.«arxiv-2512.09708».isGeneralisedEMerging_const`.
- `Papers.«arxiv-2512.09708».affineEMerging`,
  `Papers.«arxiv-2512.09708».coe_affineEMerging_of_weights`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_affineEMerging`,
  `Papers.«arxiv-2512.09708».isGeneralisedEMerging_affineEMerging`,
  `Papers.«arxiv-2512.09708».isGeneralisedEMerging_of_le_affine`.
- `Papers.«arxiv-2512.09708».finiteWeightedMeasure`,
  `Papers.«arxiv-2512.09708».integral_finiteWeightedMeasure`,
  `Papers.«arxiv-2512.09708».eMerging_convexComb_le_one`,
  `Papers.«arxiv-2512.09708».eMerging_le_two_add_sum`.

## Source correspondence

From `main.tex` (`arXiv:2512.09708v3`):

- Section *Characterisation of the e-merging functions* (`main.tex`, lines 52–60, 74–76):
  `Papers.«arxiv-2512.09708».IsNullEVariable`,
  `Papers.«arxiv-2512.09708».IsEMergingFunction`,
  `Papers.«arxiv-2512.09708».IsGeneralisedEMerging`,
  `Papers.«arxiv-2512.09708».IsEMergingFunction.isGeneralisedEMerging`,
  `Papers.«arxiv-2512.09708».affineEMerging`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_affineEMerging`,
  `Papers.«arxiv-2512.09708».isGeneralisedEMerging_of_le_affine`.
- Lemma 1 (`main.tex`, lines 83–85): `Papers.«arxiv-2512.09708».eMerging_convexComb_le_one`,
  proved via `Papers.«arxiv-2512.09708».finiteWeightedMeasure` and
  `Papers.«arxiv-2512.09708».integral_finiteWeightedMeasure`, together with the linear growth
  bound `Papers.«arxiv-2512.09708».eMerging_le_two_add_sum`.
-/

public section

namespace Papers.arxiv_2512_09708

open Filter Function MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

universe u

/-! ### Null-hypothesis e-variables -/

section NullEVariable

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- A nonnegative measurable function `E : 𝒳 → ℝ≥0` is an *e-variable for the null hypothesis*
`ℋ : Set (ProbabilityMeasure 𝒳)` if its real coercion is an e-variable under every `P ∈ ℋ`. -/
def IsNullEVariable (ℋ : Set (ProbabilityMeasure 𝒳)) (E : 𝒳 → ℝ≥0) : Prop :=
  Measurable E ∧ ∀ P ∈ ℋ, IsEVariable (fun x ↦ (E x : ℝ)) (P : Measure 𝒳)

/-- Definitional expansion of `IsNullEVariable`. -/
lemma isNullEVariable_def (ℋ : Set (ProbabilityMeasure 𝒳)) (E : 𝒳 → ℝ≥0) :
    IsNullEVariable ℋ E =
      (Measurable E ∧ ∀ P ∈ ℋ, IsEVariable (fun x ↦ (E x : ℝ)) (P : Measure 𝒳)) :=
  propext Iff.rfl

/-- Characterization of `IsNullEVariable`. -/
lemma isNullEVariable_iff {ℋ : Set (ProbabilityMeasure 𝒳)} {E : 𝒳 → ℝ≥0} :
    IsNullEVariable ℋ E ↔
      Measurable E ∧ ∀ P ∈ ℋ, IsEVariable (fun x ↦ (E x : ℝ)) (P : Measure 𝒳) :=
  Iff.rfl

/-- Every null e-variable is Borel measurable. -/
protected lemma IsNullEVariable.measurable {ℋ : Set (ProbabilityMeasure 𝒳)} {E : 𝒳 → ℝ≥0}
    (h : IsNullEVariable ℋ E) : Measurable E :=
  h.1

/-- Every null e-variable for `ℋ` is an e-variable under each `P ∈ ℋ`. -/
protected lemma IsNullEVariable.isEVariable {ℋ : Set (ProbabilityMeasure 𝒳)} {E : 𝒳 → ℝ≥0}
    (h : IsNullEVariable ℋ E) {P : ProbabilityMeasure 𝒳} (hP : P ∈ ℋ) :
    IsEVariable (fun x ↦ (E x : ℝ)) (P : Measure 𝒳) :=
  h.2 P hP

/-- Every null e-variable for `ℋ` is `P`-integrable for each `P ∈ ℋ`. -/
protected lemma IsNullEVariable.integrable {ℋ : Set (ProbabilityMeasure 𝒳)} {E : 𝒳 → ℝ≥0}
    (h : IsNullEVariable ℋ E) {P : ProbabilityMeasure 𝒳} (hP : P ∈ ℋ) :
    Integrable (fun x ↦ (E x : ℝ)) (P : Measure 𝒳) :=
  (h.isEVariable hP).integrable

/-- Every null e-variable for `ℋ` has `P`-integral at most `1` for each `P ∈ ℋ`. -/
protected lemma IsNullEVariable.integral_le_one {ℋ : Set (ProbabilityMeasure 𝒳)} {E : 𝒳 → ℝ≥0}
    (h : IsNullEVariable ℋ E) {P : ProbabilityMeasure 𝒳} (hP : P ∈ ℋ) :
    ∫ x, (E x : ℝ) ∂(P : Measure 𝒳) ≤ 1 :=
  (h.isEVariable hP).integral_le_one

/-- Characterization of `IsNullEVariable` in terms of Lebesgue integrals: `E` is a null
e-variable for `ℋ` iff `E` is measurable and `∫⁻ x, (E x : ℝ≥0∞) ∂P ≤ 1` for every `P ∈ ℋ`. -/
lemma isNullEVariable_iff_lintegral_le_one {ℋ : Set (ProbabilityMeasure 𝒳)} {E : 𝒳 → ℝ≥0} :
    IsNullEVariable ℋ E ↔
      Measurable E ∧ ∀ P ∈ ℋ, ∫⁻ x, (E x : ℝ≥0∞) ∂(P : Measure 𝒳) ≤ 1 := by
  refine and_congr_right fun hE ↦ forall₂_congr fun P _ ↦ ?_
  constructor
  · intro h
    rw [lintegral_coe_eq_integral E h.integrable, ENNReal.ofReal_le_one]
    exact h.integral_le_one
  · intro hlint
    have hint : Integrable (fun x ↦ (E x : ℝ)) (P : Measure 𝒳) := by
      refine ⟨(NNReal.continuous_coe.measurable.comp hE).stronglyMeasurable.aestronglyMeasurable,
        ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      simpa using hlint.trans_lt ENNReal.one_lt_top
    refine ⟨hint, Eventually.of_forall fun x ↦ (E x).coe_nonneg, ?_⟩
    rw [← ENNReal.ofReal_le_one, ← lintegral_coe_eq_integral E hint]
    exact hlint

/-- Every null e-variable for `ℋ` has Lebesgue integral at most `1` under each `P ∈ ℋ`. -/
protected lemma IsNullEVariable.lintegral_le_one {ℋ : Set (ProbabilityMeasure 𝒳)} {E : 𝒳 → ℝ≥0}
    (h : IsNullEVariable ℋ E) {P : ProbabilityMeasure 𝒳} (hP : P ∈ ℋ) :
    ∫⁻ x, (E x : ℝ≥0∞) ∂(P : Measure 𝒳) ≤ 1 :=
  (isNullEVariable_iff_lintegral_le_one.mp h).2 P hP

@[simp]
lemma isNullEVariable_empty (E : 𝒳 → ℝ≥0) :
    IsNullEVariable (∅ : Set (ProbabilityMeasure 𝒳)) E ↔ Measurable E := by
  simp [isNullEVariable_iff]

@[simp]
lemma isNullEVariable_zero (ℋ : Set (ProbabilityMeasure 𝒳)) :
    IsNullEVariable ℋ (0 : 𝒳 → ℝ≥0) := by
  refine ⟨measurable_const, fun P _ ↦ ?_⟩
  have hz : (fun x : 𝒳 ↦ ((0 : 𝒳 → ℝ≥0) x : ℝ)) = 0 := by ext; simp
  rw [hz]
  exact isEVariable_zero (P : Measure 𝒳)

@[simp]
lemma isNullEVariable_one (ℋ : Set (ProbabilityMeasure 𝒳)) :
    IsNullEVariable ℋ (1 : 𝒳 → ℝ≥0) := by
  refine ⟨measurable_const, fun P _ ↦ ?_⟩
  have ho : (fun x : 𝒳 ↦ ((1 : 𝒳 → ℝ≥0) x : ℝ)) = 1 := by ext; simp
  rw [ho]
  exact isEVariable_one (P : Measure 𝒳)

/-- Any constant `c ≤ 1` defines a null e-variable under any null hypothesis `ℋ`. -/
lemma isNullEVariable_const (ℋ : Set (ProbabilityMeasure 𝒳)) {c : ℝ≥0} (hc : c ≤ 1) :
    IsNullEVariable ℋ (fun _ ↦ c) := by
  refine ⟨measurable_const, fun P _ ↦ ⟨integrable_const (c : ℝ),
    Eventually.of_forall fun _ ↦ c.coe_nonneg, ?_⟩⟩
  simpa using NNReal.coe_le_coe.mpr hc

/-- Over a nonempty null hypothesis `ℋ`, a constant `c` is a null e-variable iff `c ≤ 1`. -/
lemma isNullEVariable_const_iff {ℋ : Set (ProbabilityMeasure 𝒳)} (hℋ : ℋ.Nonempty) (c : ℝ≥0) :
    IsNullEVariable ℋ (fun _ ↦ c) ↔ c ≤ 1 := by
  refine ⟨fun h ↦ ?_, isNullEVariable_const ℋ⟩
  rcases hℋ with ⟨P, hP⟩
  have hle := h.integral_le_one hP
  simp only [integral_const, probReal_univ, one_smul] at hle
  exact NNReal.coe_le_coe.mp hle

/-- Pointwise domination: a measurable `E₁ ≤ E₂` bounded by a null e-variable `E₂` is a null
e-variable. -/
protected theorem IsNullEVariable.mono {ℋ : Set (ProbabilityMeasure 𝒳)} {E₁ E₂ : 𝒳 → ℝ≥0}
    (h : IsNullEVariable ℋ E₂) (hm : Measurable E₁) (hle : E₁ ≤ E₂) :
    IsNullEVariable ℋ E₁ := by
  refine ⟨hm, fun P hP ↦ (h.isEVariable hP).mono ?_ ?_ ?_⟩
  · exact (NNReal.continuous_coe.measurable.comp hm).stronglyMeasurable.aestronglyMeasurable
  · exact Eventually.of_forall fun x ↦ (E₁ x).coe_nonneg
  · exact Eventually.of_forall fun x ↦ NNReal.coe_le_coe.mpr (hle x)

/-- Antitonicity in the null hypothesis: shrinking `ℋ₁ ⊆ ℋ₂` preserves `IsNullEVariable`. -/
protected lemma IsNullEVariable.mono_null {ℋ₁ ℋ₂ : Set (ProbabilityMeasure 𝒳)} {E : 𝒳 → ℝ≥0}
    (h : IsNullEVariable ℋ₂ E) (hsub : ℋ₁ ⊆ ℋ₂) :
    IsNullEVariable ℋ₁ E :=
  ⟨h.measurable, fun P hP ↦ h.2 P (hsub hP)⟩

/-- For a singleton Dirac null hypothesis `{δ_{x₀}}`, `E` is a null e-variable iff `E` is
measurable and `E x₀ ≤ 1`. -/
lemma isNullEVariable_singleton_dirac_iff (x₀ : 𝒳) (E : 𝒳 → ℝ≥0) :
    IsNullEVariable ({⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩} :
      Set (ProbabilityMeasure 𝒳)) E ↔ Measurable E ∧ E x₀ ≤ 1 := by
  rw [isNullEVariable_iff_lintegral_le_one]
  refine and_congr_right fun hE ↦ ?_
  have hmem : ∀ p : ProbabilityMeasure 𝒳 → Prop,
      (∀ P ∈ ({⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩} :
        Set (ProbabilityMeasure 𝒳)), p P) ↔
        p ⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩ :=
    fun p ↦ ⟨fun h ↦ h _ rfl, fun h P hP ↦ hP ▸ h⟩
  rw [hmem, ProbabilityMeasure.coe_mk,
    lintegral_dirac' x₀ (show Measurable (fun x ↦ (E x : ℝ≥0∞)) from
      ENNReal.continuous_coe.measurable.comp hE),
    ENNReal.coe_le_one_iff]

end NullEVariable

/-! ### E-merging and generalised e-merging functions -/

section EMerging

/-- An *e-merging function* of arity `K` is a coordinatewise monotone map `(Fin K → ℝ≥0) → ℝ≥0`
that sends every `K`-tuple of null e-variables (over any space `𝒳 : Type u` and null `ℋ`) to a
null e-variable. -/
def IsEMergingFunction {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) : Prop :=
  Monotone F ∧
    ∀ (𝒳 : Type u) [MeasurableSpace 𝒳] (ℋ : Set (ProbabilityMeasure 𝒳))
      (E : Fin K → 𝒳 → ℝ≥0),
      (∀ k, IsNullEVariable ℋ (E k)) → IsNullEVariable ℋ (fun x ↦ F (fun k ↦ E k x))

/-- Definitional expansion of `IsEMergingFunction`. -/
lemma isEMergingFunction_def {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) :
    IsEMergingFunction.{u} F =
      (Monotone F ∧
        ∀ (𝒳 : Type u) [MeasurableSpace 𝒳] (ℋ : Set (ProbabilityMeasure 𝒳))
          (E : Fin K → 𝒳 → ℝ≥0),
          (∀ k, IsNullEVariable ℋ (E k)) → IsNullEVariable ℋ (fun x ↦ F (fun k ↦ E k x))) :=
  propext Iff.rfl

/-- Characterization of `IsEMergingFunction`. -/
lemma isEMergingFunction_iff {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0} :
    IsEMergingFunction.{u} F ↔
      Monotone F ∧
        ∀ (𝒳 : Type u) [MeasurableSpace 𝒳] (ℋ : Set (ProbabilityMeasure 𝒳))
          (E : Fin K → 𝒳 → ℝ≥0),
          (∀ k, IsNullEVariable ℋ (E k)) → IsNullEVariable ℋ (fun x ↦ F (fun k ↦ E k x)) :=
  Iff.rfl

/-- Every e-merging function is coordinatewise monotone. -/
protected lemma IsEMergingFunction.monotone {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsEMergingFunction.{u} F) : Monotone F :=
  hF.1

/-- An e-merging function maps any `K`-tuple of null e-variables to a null e-variable. -/
protected lemma IsEMergingFunction.isNullEVariable {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsEMergingFunction.{u} F) {𝒳 : Type u} [MeasurableSpace 𝒳]
    {ℋ : Set (ProbabilityMeasure 𝒳)} {E : Fin K → 𝒳 → ℝ≥0}
    (hE : ∀ k, IsNullEVariable ℋ (E k)) :
    IsNullEVariable ℋ (fun x ↦ F (fun k ↦ E k x)) :=
  hF.2 𝒳 ℋ E hE

/-- Every e-merging function is automatically Borel measurable, proved by testing on the
coordinate projections over `ULift.{u} (Fin K → ℝ≥0)` with the Dirac measure at `0`. -/
protected theorem IsEMergingFunction.measurable {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsEMergingFunction.{u} F) : Measurable F := by
  let ℋ : Set (ProbabilityMeasure (ULift.{u} (Fin K → ℝ≥0))) :=
    {⟨Measure.dirac (ULift.up 0), Measure.dirac.isProbabilityMeasure⟩}
  let E : Fin K → ULift.{u} (Fin K → ℝ≥0) → ℝ≥0 := fun k x ↦ x.down k
  have hE : ∀ k, IsNullEVariable ℋ (E k) := fun k ↦
    (isNullEVariable_singleton_dirac_iff (ULift.up (0 : Fin K → ℝ≥0)) (E k)).2
      ⟨(measurable_pi_apply k).comp MeasurableEquiv.ulift.measurable, by simp [E]⟩
  have hcomp : Measurable (fun x : ULift.{u} (Fin K → ℝ≥0) ↦ F (fun k ↦ E k x)) :=
    (hF.isNullEVariable hE).measurable
  exact hcomp.comp MeasurableEquiv.ulift.symm.measurable

/-- A *generalised e-merging function* of arity `K` is a Borel measurable map
`(Fin K → ℝ≥0) → ℝ≥0` that sends every `K`-tuple of null e-variables (over any space `𝒳 : Type u`
and null `ℋ`) to a null e-variable. -/
def IsGeneralisedEMerging {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) : Prop :=
  Measurable F ∧
    ∀ (𝒳 : Type u) [MeasurableSpace 𝒳] (ℋ : Set (ProbabilityMeasure 𝒳))
      (E : Fin K → 𝒳 → ℝ≥0),
      (∀ k, IsNullEVariable ℋ (E k)) → IsNullEVariable ℋ (fun x ↦ F (fun k ↦ E k x))

/-- Definitional expansion of `IsGeneralisedEMerging`. -/
lemma isGeneralisedEMerging_def {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) :
    IsGeneralisedEMerging.{u} F =
      (Measurable F ∧
        ∀ (𝒳 : Type u) [MeasurableSpace 𝒳] (ℋ : Set (ProbabilityMeasure 𝒳))
          (E : Fin K → 𝒳 → ℝ≥0),
          (∀ k, IsNullEVariable ℋ (E k)) → IsNullEVariable ℋ (fun x ↦ F (fun k ↦ E k x))) :=
  propext Iff.rfl

/-- Characterization of `IsGeneralisedEMerging`. -/
lemma isGeneralisedEMerging_iff {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0} :
    IsGeneralisedEMerging.{u} F ↔
      Measurable F ∧
        ∀ (𝒳 : Type u) [MeasurableSpace 𝒳] (ℋ : Set (ProbabilityMeasure 𝒳))
          (E : Fin K → 𝒳 → ℝ≥0),
          (∀ k, IsNullEVariable ℋ (E k)) → IsNullEVariable ℋ (fun x ↦ F (fun k ↦ E k x)) :=
  Iff.rfl

/-- Every generalised e-merging function is Borel measurable. -/
protected lemma IsGeneralisedEMerging.measurable {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) : Measurable F :=
  hF.1

/-- A generalised e-merging function maps any `K`-tuple of null e-variables to a null
e-variable. -/
protected lemma IsGeneralisedEMerging.isNullEVariable {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) {𝒳 : Type u} [MeasurableSpace 𝒳]
    {ℋ : Set (ProbabilityMeasure 𝒳)} {E : Fin K → 𝒳 → ℝ≥0}
    (hE : ∀ k, IsNullEVariable ℋ (E k)) :
    IsNullEVariable ℋ (fun x ↦ F (fun k ↦ E k x)) :=
  hF.2 𝒳 ℋ E hE

/-- Every e-merging function is a generalised e-merging function. -/
protected theorem IsEMergingFunction.isGeneralisedEMerging {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsEMergingFunction.{u} F) : IsGeneralisedEMerging.{u} F :=
  ⟨hF.measurable, hF.2⟩

/-- Pointwise domination: any Borel measurable function `F₁ ≤ F₂` bounded by a generalised
e-merging function `F₂` is a generalised e-merging function. -/
protected theorem IsGeneralisedEMerging.mono {K : ℕ} {F₁ F₂ : (Fin K → ℝ≥0) → ℝ≥0}
    (h : IsGeneralisedEMerging.{u} F₂) (hm : Measurable F₁) (hle : F₁ ≤ F₂) :
    IsGeneralisedEMerging.{u} F₁ := by
  refine ⟨hm, fun 𝒳 _ ℋ E hE ↦ ?_⟩
  refine (h.isNullEVariable hE).mono ?_ fun x ↦ hle (fun k ↦ E k x)
  exact hm.comp (Measurable.of_eval fun k ↦ (hE k).measurable)

/-- Any constant function `c ≤ 1` is a generalised e-merging function. -/
lemma isGeneralisedEMerging_const {K : ℕ} {c : ℝ≥0} (hc : c ≤ 1) :
    IsGeneralisedEMerging.{u} (fun _ : Fin K → ℝ≥0 ↦ c) :=
  ⟨measurable_const, fun _ _ ℋ _ _ ↦ isNullEVariable_const ℋ hc⟩

end EMerging

/-! ### Affine e-merging functions -/

section AffineEMerging

/-- The affine e-merging function `u ↦ max 0 (1 + ∑ k, w k * (u k - 1))` associated to a weight
vector `w : Fin K → ℝ`. -/
def affineEMerging {K : ℕ} (w : Fin K → ℝ) (u : Fin K → ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (1 + ∑ k, w k * ((u k : ℝ) - 1))

/-- Definitional expansion of `affineEMerging`. -/
lemma affineEMerging_def {K : ℕ} (w : Fin K → ℝ) (u : Fin K → ℝ≥0) :
    affineEMerging w u = Real.toNNReal (1 + ∑ k, w k * ((u k : ℝ) - 1)) := by
  rw [affineEMerging]

/-- When `w` has nonnegative entries summing to at most `1`, `1 + ∑ k, w k * (u k - 1)` is
automatically nonnegative, so the real coercion of `affineEMerging w u` equals it verbatim. -/
lemma coe_affineEMerging_of_weights {K : ℕ} {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k ≤ 1) (u : Fin K → ℝ≥0) :
    (affineEMerging w u : ℝ) = 1 + ∑ k, w k * ((u k : ℝ) - 1) := by
  have hrew : 1 + ∑ k, w k * ((u k : ℝ) - 1) = (1 - ∑ k, w k) + ∑ k, w k * (u k : ℝ) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    ring
  have hnn : 0 ≤ 1 + ∑ k, w k * ((u k : ℝ) - 1) := by
    rw [hrew]
    exact add_nonneg (sub_nonneg.mpr hw1)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw0 k) (u k).coe_nonneg)
  exact Real.coe_toNNReal _ hnn

/-- `affineEMerging w` is continuous for every weight vector `w`. -/
lemma continuous_affineEMerging {K : ℕ} (w : Fin K → ℝ) : Continuous (affineEMerging w) := by
  refine continuous_real_toNNReal.comp (continuous_const.add (continuous_finsetSum _ fun k _ ↦ ?_))
  exact continuous_const.mul
    ((NNReal.continuous_coe.comp (continuous_apply k)).sub continuous_const)

/-- `affineEMerging w` is Borel measurable for every weight vector `w`. -/
lemma measurable_affineEMerging {K : ℕ} (w : Fin K → ℝ) : Measurable (affineEMerging w) :=
  (continuous_affineEMerging w).measurable

/-- `affineEMerging w` is coordinatewise monotone when all weights `w k` are nonnegative. -/
lemma monotone_affineEMerging {K : ℕ} {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k) :
    Monotone (affineEMerging w) := by
  intro u v huv
  refine Real.toNNReal_le_toNNReal ?_
  refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) 1
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (NNReal.coe_le_coe.mpr (huv k)) 1) (hw0 k)

/-- If `∀ k, 0 ≤ w k` and `∑ k, w k ≤ 1`, then `affineEMerging w` is an e-merging function. -/
theorem isEMergingFunction_affineEMerging {K : ℕ} {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k ≤ 1) : IsEMergingFunction.{u} (affineEMerging w) := by
  refine ⟨monotone_affineEMerging hw0, fun 𝒳 _ ℋ E hE ↦ ?_⟩
  refine ⟨(measurable_affineEMerging w).comp (Measurable.of_eval fun k ↦ (hE k).measurable),
    fun P hP ↦ ?_⟩
  have hval : (fun x : 𝒳 ↦ (affineEMerging w (fun k ↦ E k x) : ℝ)) =
      fun x ↦ (1 - ∑ k, w k) + ∑ k, w k * (E k x : ℝ) := by
    ext x
    rw [coe_affineEMerging_of_weights hw0 hw1]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    ring
  have hint_sum : Integrable (fun x ↦ ∑ k, w k * (E k x : ℝ)) (P : Measure 𝒳) :=
    integrable_finsetSum _ fun k _ ↦ ((hE k).integrable hP).const_mul (w k)
  have hint : Integrable (fun x ↦ (affineEMerging w (fun k ↦ E k x) : ℝ)) (P : Measure 𝒳) := by
    rw [hval]
    exact (integrable_const (1 - ∑ k, w k)).add hint_sum
  refine ⟨hint, Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _, ?_⟩
  rw [hval, integral_add (integrable_const _) hint_sum, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun k _ ↦ ((hE k).integrable hP).const_mul (w k)]
  simp_rw [integral_const_mul]
  have hsum_le : ∑ k, w k * ∫ x, (E k x : ℝ) ∂(P : Measure 𝒳) ≤ ∑ k, w k := by
    calc ∑ k, w k * ∫ x, (E k x : ℝ) ∂(P : Measure 𝒳)
        ≤ ∑ k, w k * 1 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left ((hE k).integral_le_one hP) (hw0 k)
      _ = ∑ k, w k := by simp
  linarith

/-- If `∀ k, 0 ≤ w k` and `∑ k, w k ≤ 1`, then `affineEMerging w` is a generalised e-merging
function. -/
theorem isGeneralisedEMerging_affineEMerging {K : ℕ} {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k ≤ 1) : IsGeneralisedEMerging.{u} (affineEMerging w) :=
  (isEMergingFunction_affineEMerging hw0 hw1).isGeneralisedEMerging

/-- Sufficient condition for generalised e-merging: any Borel measurable `F : (Fin K → ℝ≥0) → ℝ≥0`
dominated by `1 + ∑ k, w k * (u k - 1)` for weights `w ≥ 0` with `∑ k, w k ≤ 1` is a generalised
e-merging function. -/
theorem isGeneralisedEMerging_of_le_affine {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : Measurable F) {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k ≤ 1)
    (hle : ∀ u, (F u : ℝ) ≤ 1 + ∑ k, w k * ((u k : ℝ) - 1)) :
    IsGeneralisedEMerging.{u} F := by
  refine (isGeneralisedEMerging_affineEMerging hw0 hw1).mono hF fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_affineEMerging_of_weights hw0 hw1 u]
  exact hle u

end AffineEMerging

/-! ### Empirical discrete distribution, convex-combination lemma, and linear growth bound -/

section EmpiricalLemma

/-- The discrete measure `∑ j, (q j : ℝ≥0∞) • δ_{ULift.up j}` on `ULift.{u} (Fin n)` with
canonical discrete measurable structure. -/
noncomputable def finiteWeightedMeasure {n : ℕ} (q : Fin n → ℝ≥0) :
    Measure (ULift.{u} (Fin n)) :=
  Measure.sum fun j : Fin n ↦ (q j : ℝ≥0∞) • Measure.dirac (ULift.up j)

/-- Definitional expansion of `finiteWeightedMeasure`. -/
lemma finiteWeightedMeasure_def {n : ℕ} (q : Fin n → ℝ≥0) :
    finiteWeightedMeasure.{u} q =
      Measure.sum fun j : Fin n ↦ (q j : ℝ≥0∞) • Measure.dirac (ULift.up j) := by
  rw [finiteWeightedMeasure]

@[simp]
lemma finiteWeightedMeasure_univ {n : ℕ} (q : Fin n → ℝ≥0) :
    finiteWeightedMeasure.{u} q Set.univ = ∑ j : Fin n, (q j : ℝ≥0∞) := by
  rw [finiteWeightedMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp

/-- `finiteWeightedMeasure q` is a finite measure for every weight vector `q : Fin n → ℝ≥0`. -/
scoped instance isFiniteMeasure_finiteWeightedMeasure {n : ℕ} (q : Fin n → ℝ≥0) :
    IsFiniteMeasure (finiteWeightedMeasure.{u} q) := by
  refine ⟨?_⟩
  rw [finiteWeightedMeasure_univ]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top

/-- When `∑ j, q j = 1`, `finiteWeightedMeasure q` is a probability measure. -/
lemma isProbabilityMeasure_finiteWeightedMeasure {n : ℕ} {q : Fin n → ℝ≥0}
    (hq : ∑ j : Fin n, q j = 1) :
    IsProbabilityMeasure (finiteWeightedMeasure.{u} q) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [finiteWeightedMeasure_univ, ← ENNReal.ofNNReal_finsetSum, hq, ENNReal.coe_one]

/-- Integration against `finiteWeightedMeasure q` reduces to the finite weighted sum
`∑ j, (q j : ℝ) * f (ULift.up j)`. -/
lemma integral_finiteWeightedMeasure {n : ℕ} (q : Fin n → ℝ≥0) (f : ULift.{u} (Fin n) → ℝ) :
    ∫ x, f x ∂(finiteWeightedMeasure.{u} q) = ∑ j : Fin n, (q j : ℝ) * f (ULift.up j) := by
  have := isFiniteMeasure_finiteWeightedMeasure.{u} q
  have hint : Integrable f (finiteWeightedMeasure.{u} q) := Integrable.of_finite
  rw [finiteWeightedMeasure] at hint ⊢
  rw [integral_sum_measure hint, tsum_fintype]
  simp [integral_dirac, NNReal.smul_def]

/-- **Convex-combination bound for generalised e-merging functions**: for any generalised
e-merging function `F`, vectors `u : Fin n → Fin K → ℝ≥0`, and probability weights `q : Fin n → ℝ`
with `∀ j, q j ∈ Set.Icc 0 1` and `∑ j, q j = 1`, if `∑ j, q j * u j k = 1` for every `k`, then
`∑ j, q j * (F (u j) : ℝ) ≤ 1`. -/
theorem eMerging_convexComb_le_one {K n : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) {u : Fin n → Fin K → ℝ≥0} {q : Fin n → ℝ}
    (hq0 : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1) (hq1 : ∑ j, q j = 1)
    (hmean : ∀ k, ∑ j, q j * (u j k : ℝ) = 1) :
    ∑ j, q j * (F (u j) : ℝ) ≤ 1 := by
  let qnn : Fin n → ℝ≥0 := fun j ↦ Real.toNNReal (q j)
  have hqnn_coe : ∀ j, (qnn j : ℝ) = q j := fun j ↦ Real.coe_toNNReal _ (hq0 j).1
  have hqnn1 : ∑ j : Fin n, qnn j = 1 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one, hqnn_coe]
    exact hq1
  have hprob : IsProbabilityMeasure (finiteWeightedMeasure.{u} qnn) :=
    isProbabilityMeasure_finiteWeightedMeasure hqnn1
  let Q : ProbabilityMeasure (ULift.{u} (Fin n)) := ⟨finiteWeightedMeasure.{u} qnn, hprob⟩
  let ℋ : Set (ProbabilityMeasure (ULift.{u} (Fin n))) := {Q}
  let E : Fin K → ULift.{u} (Fin n) → ℝ≥0 := fun k x ↦ u x.down k
  have hE : ∀ k, IsNullEVariable ℋ (E k) := by
    intro k
    refine ⟨Measurable.of_discrete, fun P hP ↦ ?_⟩
    have hPQ : P = Q := hP
    subst hPQ
    refine ⟨Integrable.of_finite, Eventually.of_forall fun x ↦ (E k x).coe_nonneg, ?_⟩
    change ∫ x, (u x.down k : ℝ) ∂(finiteWeightedMeasure.{u} qnn) ≤ 1
    rw [integral_finiteWeightedMeasure]
    simp only [hqnn_coe]
    exact (hmean k).le
  have hFE : IsNullEVariable ℋ (fun x ↦ F (fun k ↦ E k x)) := hF.isNullEVariable hE
  have hint_le : ∫ x, (F (fun k ↦ E k x) : ℝ) ∂(Q : Measure (ULift.{u} (Fin n))) ≤ 1 :=
    hFE.integral_le_one (mem_singleton Q)
  change ∫ x, (F (u x.down) : ℝ) ∂(finiteWeightedMeasure.{u} qnn) ≤ 1 at hint_le
  rw [integral_finiteWeightedMeasure] at hint_le
  simpa only [hqnn_coe] using hint_le

/-- **Linear growth bound**: every generalised e-merging function `F` satisfies
`(F u : ℝ) ≤ 2 + ∑ k, (u k : ℝ)` for all `u : Fin K → ℝ≥0`, proved by applying
`eMerging_convexComb_le_one` with `n = 2`. -/
theorem eMerging_le_two_add_sum {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) (u : Fin K → ℝ≥0) :
    (F u : ℝ) ≤ 2 + ∑ k, (u k : ℝ) := by
  let S : ℝ := ∑ k, (u k : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ (u k).coe_nonneg
  have h2S_pos : 0 < 2 + S := by linarith
  let q : Fin 2 → ℝ := fun j ↦ if j = 0 then (2 + S)⁻¹ else (1 + S) / (2 + S)
  have hq0_val : q 0 = (2 + S)⁻¹ := rfl
  have hq1_val : q 1 = (1 + S) / (2 + S) := by simp [q]
  have hq1_pos : 0 < q 1 := by
    rw [hq1_val]
    exact div_pos (by linarith) h2S_pos
  have hq0 : ∀ j : Fin 2, q j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Fin.forall_fin_two, hq0_val, hq1_val]
    refine ⟨⟨inv_nonneg.mpr h2S_pos.le, inv_le_one_of_one_le₀ (by linarith)⟩,
      ⟨div_nonneg (by linarith) h2S_pos.le, (div_le_one h2S_pos).mpr (by linarith)⟩⟩
  have hq1 : ∑ j : Fin 2, q j = 1 := by
    rw [Fin.sum_univ_two, hq0_val, hq1_val]
    field_simp
    ring
  have hv_nn : ∀ k : Fin K, 0 ≤ (1 - q 0 * (u k : ℝ)) / q 1 := fun k ↦ by
    refine div_nonneg (sub_nonneg.mpr ?_) hq1_pos.le
    have huk : (u k : ℝ) ≤ S :=
      Finset.single_le_sum (fun i _ ↦ (u i).coe_nonneg) (Finset.mem_univ k)
    rw [hq0_val, inv_mul_le_iff₀ h2S_pos, mul_one]
    linarith
  let v : Fin K → ℝ≥0 := fun k ↦ Real.toNNReal ((1 - q 0 * (u k : ℝ)) / q 1)
  let uPair : Fin 2 → Fin K → ℝ≥0 := fun j ↦ if j = 0 then u else v
  have hmean : ∀ k : Fin K, ∑ j : Fin 2, q j * (uPair j k : ℝ) = 1 := fun k ↦ by
    rw [Fin.sum_univ_two]
    have h0 : uPair 0 k = u k := rfl
    have h1 : uPair 1 k = v k := by simp [uPair]
    rw [h0, h1, show (v k : ℝ) = (1 - q 0 * (u k : ℝ)) / q 1 from Real.coe_toNNReal _ (hv_nn k)]
    have hq1_ne : q 1 ≠ 0 := hq1_pos.ne'
    field_simp
    ring
  have hcomb : ∑ j : Fin 2, q j * (F (uPair j) : ℝ) ≤ 1 :=
    eMerging_convexComb_le_one hF hq0 hq1 hmean
  rw [Fin.sum_univ_two] at hcomb
  have hu0 : uPair 0 = u := rfl
  have hu1 : uPair 1 = v := by simp [uPair]
  rw [hu0, hu1] at hcomb
  have hterm1 : 0 ≤ q 1 * (F v : ℝ) := mul_nonneg (hq0 1).1 (F v).coe_nonneg
  have hle1 : q 0 * (F u : ℝ) ≤ 1 := by linarith
  rw [hq0_val, inv_mul_le_iff₀ h2S_pos, mul_one] at hle1
  exact hle1

end EmpiricalLemma

end Papers.arxiv_2512_09708
