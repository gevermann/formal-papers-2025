module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Progressive σ-Algebra and Progressive Product Measure

This module provides the pure-`Mathlib` progressive σ-algebra `progMeasurableSpace`, the
clamping map `toIic`, the finite time and ambient product measures `timeMeasure` and
`prodAmbMeasure`, the trimmed progressive measure `progMeasure`, and the iterated Bochner
integral identity `integral_progMeasure_eq_iterated` on $[0, T] \times \Omega$, using standard
Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_00561

section ProgressiveMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The progressive σ-algebra on `Set.Iic T × Ω` relative to a filtration `ℱ`: a subset
`S ⊆ Set.Iic T × Ω` is progressively measurable iff its restriction to `Set.Iic t × Ω` is
measurable in `Subtype.instMeasurableSpace.prod (ℱ t)` for every `t ≤ T`. -/
@[instance_reducible]
def progMeasurableSpace (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSpace (Set.Iic T × Ω) where
  MeasurableSet' S := ∀ t (ht : t ≤ T),
    MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
      ((fun p : Set.Iic t × Ω ↦ ((⟨p.1.1, p.1.2.trans ht⟩ : Set.Iic T), p.2)) ⁻¹' S)
  measurableSet_empty := fun t _ ↦ @MeasurableSet.empty _ (Subtype.instMeasurableSpace.prod (ℱ t))
  measurableSet_compl _ h t ht := (h t ht).compl
  measurableSet_iUnion _ h t ht := by
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun i ↦ h i t ht

/-- Characterization of measurable sets in `progMeasurableSpace ℱ T`. -/
theorem measurableSet_progMeasurableSpace_iff (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (S : Set (Set.Iic T × Ω)) :
    MeasurableSet[progMeasurableSpace ℱ T] S ↔
      ∀ t (ht : t ≤ T),
        MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
          ((fun p : Set.Iic t × Ω ↦ ((⟨p.1.1, p.1.2.trans ht⟩ : Set.Iic T), p.2)) ⁻¹' S) := by
  rfl

/-- Every progressively measurable set is measurable in the ambient product σ-algebra
`Subtype.instMeasurableSpace.prod mΩ`. -/
theorem progMeasurableSpace_le (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    progMeasurableSpace ℱ T ≤ Subtype.instMeasurableSpace.prod mΩ := by
  intro S hS
  exact (MeasurableSpace.prod_mono le_rfl (ℱ.le T)) _ (hS T le_rfl)

/-- The clamping projection `ℝ → Set.Iic T` mapping `r ↦ min r.toNNReal T`. -/
def toIic (T : ℝ≥0) (r : ℝ) : Set.Iic T :=
  ⟨min r.toNNReal T, min_le_right _ _⟩

/-- Unapplied definitional formula for `toIic`. -/
theorem toIic_def (T : ℝ≥0) :
    toIic T = fun r ↦ ⟨min r.toNNReal T, min_le_right _ _⟩ := by
  rfl

/-- Evaluation formula for `toIic`. -/
@[simp]
theorem toIic_apply (T : ℝ≥0) (r : ℝ) :
    toIic T r = ⟨min r.toNNReal T, min_le_right _ _⟩ := by
  rfl

/-- The clamping projection `toIic T` is measurable. -/
theorem measurable_toIic (T : ℝ≥0) : Measurable (toIic T) := by
  rw [toIic_def]
  exact (continuous_real_toNNReal.min continuous_const).measurable.subtype_mk

/-- On `[0, T]`, `toIic T` preserves the real coordinate. -/
theorem toIic_coe_of_mem {T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    ((toIic T r).1 : ℝ) = r := by
  have hle : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
  simp [toIic_apply, min_eq_left hle, Real.coe_toNNReal r hr.1]

/-- On `[0, T]`, `toIic T` agrees with `Real.toNNReal`. -/
theorem toIic_val_of_mem {T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    (toIic T r).1 = r.toNNReal := by
  simp [toIic_apply, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

/-- Finite Lebesgue time measure pushed forward onto `Set.Iic T`. -/
def timeMeasure (T : ℝ≥0) : Measure (Set.Iic T) :=
  (volume.restrict (Icc (0 : ℝ) T)).map (toIic T)

/-- Definitional formula for `timeMeasure`. -/
theorem timeMeasure_def (T : ℝ≥0) :
    timeMeasure T = (volume.restrict (Icc (0 : ℝ) T)).map (toIic T) := by
  rfl

/-- `timeMeasure T` is a finite measure on `Set.Iic T`. -/
instance isFiniteMeasure_timeMeasure (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) := by
  rw [timeMeasure_def]
  have _ : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact Measure.isFiniteMeasure_map (volume.restrict (Icc (0 : ℝ) T)) (toIic T)

/-- Ambient product measure on `Set.Iic T × Ω`. -/
def prodAmbMeasure (P : Measure Ω) (T : ℝ≥0) : Measure (Set.Iic T × Ω) :=
  (timeMeasure T).prod P

/-- Definitional formula for `prodAmbMeasure`. -/
theorem prodAmbMeasure_def (P : Measure Ω) (T : ℝ≥0) :
    prodAmbMeasure P T = (timeMeasure T).prod P := by
  rfl

/-- `prodAmbMeasure P T` is a finite measure whenever `P` is finite. -/
instance isFiniteMeasure_prodAmbMeasure (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ≥0) :
    IsFiniteMeasure (prodAmbMeasure P T) := by
  rw [prodAmbMeasure_def]
  infer_instance

/-- The progressive measure on `(Set.Iic T × Ω, progMeasurableSpace ℱ T)` obtained by trimming
`prodAmbMeasure P T` to `progMeasurableSpace ℱ T`. -/
def progMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    @Measure (Set.Iic T × Ω) (progMeasurableSpace ℱ T) :=
  (prodAmbMeasure P T).trim (progMeasurableSpace_le ℱ T)

/-- Definitional formula for `progMeasure`. -/
theorem progMeasure_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    progMeasure ℱ P T = (prodAmbMeasure P T).trim (progMeasurableSpace_le ℱ T) := by
  rfl

/-- `progMeasure ℱ P T` is a finite measure whenever `P` is finite. -/
theorem isFiniteMeasure_progMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (T : ℝ≥0) : @IsFiniteMeasure _ (progMeasurableSpace ℱ T) (progMeasure ℱ P T) := by
  refine ⟨?_⟩
  rw [progMeasure_def, MeasureTheory.trim_measurableSet_eq (progMeasurableSpace_le ℱ T)
    (@MeasurableSet.univ _ (progMeasurableSpace ℱ T))]
  exact measure_lt_top _ _

private theorem prodAmbMeasure_eq_map (P : Measure Ω) [SFinite P] (T : ℝ≥0) :
    prodAmbMeasure P T =
      ((volume.restrict (Icc (0 : ℝ) T)).prod P).map (Prod.map (toIic T) id) := by
  rw [prodAmbMeasure_def, timeMeasure_def]
  have h := Measure.map_prod_map (volume.restrict (Icc (0 : ℝ) T)) P
    (measurable_toIic T) measurable_id
  simpa only [Measure.map_id] using h

private theorem integral_prodAmbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {g : Set.Iic T × Ω → E}
    (hg : AEStronglyMeasurable g (prodAmbMeasure P T)) :
    ∫ p, g p ∂(prodAmbMeasure P T) =
      ∫ q : ℝ × Ω, g (toIic T q.1, q.2) ∂((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
  rw [prodAmbMeasure_eq_map P T] at hg ⊢
  exact integral_map ((measurable_toIic T).prodMap measurable_id).aemeasurable hg

/-- Bochner integral of a `progMeasurableSpace ℱ T`-strongly measurable function against
`progMeasure ℱ P T` equals the iterated `P`-expectation of the `[0, T]` time integral. -/
theorem integral_progMeasure_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {f : Set.Iic T × Ω → E}
    (hf_sm : StronglyMeasurable[progMeasurableSpace ℱ T] f)
    (hf_int : Integrable[progMeasurableSpace ℱ T] f (progMeasure ℱ P T)) :
    ∫ p, f p ∂(progMeasure ℱ P T) =
      ∫ ω, (∫ s in Icc (0 : ℝ) T, f (toIic T s, ω)) ∂P := by
  rw [progMeasure_def]
  refine (integral_trim (progMeasurableSpace_le ℱ T) hf_sm).symm.trans ?_
  have hf_amb_sm : StronglyMeasurable f := hf_sm.mono (progMeasurableSpace_le ℱ T)
  have hf_amb_int : Integrable f (prodAmbMeasure P T) :=
    ⟨hf_amb_sm.aestronglyMeasurable, by
      rw [HasFiniteIntegral, ← lintegral_trim (progMeasurableSpace_le ℱ T) hf_sm.eNorm]
      exact hf_int.2⟩
  rw [integral_prodAmbMeasure hf_amb_sm.aestronglyMeasurable]
  have hf_prod_int : Integrable (fun q : ℝ × Ω ↦ f (toIic T q.1, q.2))
      ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
    rw [prodAmbMeasure_eq_map P T] at hf_amb_int
    exact (integrable_map_measure hf_amb_sm.aestronglyMeasurable
      ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hf_amb_int
  exact integral_prod_symm _ hf_prod_int

end ProgressiveMeasure

end Papers.arxiv_2507_00561

end
