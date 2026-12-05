module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Papers.arxiv_2507_06896.ExpansivityProjective
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# Uniform Bernoulli Product Measure on 1D Configuration Space

This module defines the uniform Bernoulli product probability measure `uniformConfigMeasure` on
`ℤ → S` and measure invariance `IsMeasureInvariant` for Section 6 ("Expansivity") of
`samplepaper.tex` (`arXiv:2507.06896`), and proves the exact
cylinder-measure formula `uniformConfigMeasure_cylinder`, strictly under standard Lean axioms.

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 6).
-/

public section

namespace Papers.arxiv_2507_06896

open MeasureTheory Topology
open scoped ENNReal

@[instance_reducible]
private noncomputable def discreteMetric (S : Type*) : MetricSpace S := by
  classical
  exact @MetricSpace.ofDistTopology S ⊥
    (fun x y ↦ if x = y then 0 else 1)
    (fun x ↦ by simp)
    (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      by_cases hxz : x = z
      · subst hxz
        simp only [↓reduceIte]
        exact add_nonneg (by split_ifs <;> [exact le_rfl; exact zero_le_one])
          (by split_ifs <;> [exact le_rfl; exact zero_le_one])
      · simp only [hxz, ↓reduceIte]
        by_cases hxy : x = y
        · subst hxy
          simp [hxz]
        · simp only [hxy, ↓reduceIte]
          exact le_add_of_le_of_nonneg le_rfl (by split_ifs <;> [exact le_rfl; exact zero_le_one]))
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, one_pos, fun y hy ↦ by
      by_cases hxy : x = y
      · rwa [← hxy]
      · simp only [hxy, ↓reduceIte, lt_self_iff_false] at hy⟩, fun _ ↦ trivial⟩)
    (fun x y h ↦ by
      by_contra hne
      simp only [hne, ↓reduceIte, one_ne_zero] at h)

private noncomputable def uniformConfigMeasureNonempty (S : Type*) [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] : Measure (ℤ → S) :=
  let _ : MetricSpace S := discreteMetric S
  have _ : CompactSpace S := Finite.compactSpace
  have _ : DiscreteTopology S := ⟨rfl⟩
  have _ : T0Space S := inferInstance
  have _ : BorelSpace S := ⟨by
    have htop : (‹MeasurableSpace S›) = ⊤ := by
      ext s
      simp [Set.Countable.measurableSet (Set.to_countable s)]
    exact htop.trans borel_eq_top_of_countable.symm⟩
  have _ : ∀ J : Finset ℤ, IsFiniteMeasure (uniformFinsetMeasure S J) := fun J ↦
    have _ := isProbabilityMeasure_uniformFinsetMeasure (S := S) J
    inferInstance
  projectiveLimit (α := fun _ : ℤ ↦ S) (uniformFinsetMeasure S)
    (isProjectiveMeasureFamily_uniformFinsetMeasure S)

private lemma isProjectiveLimit_uniformConfigMeasureNonempty (S : Type*) [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    IsProjectiveLimit (α := fun _ : ℤ ↦ S) (uniformConfigMeasureNonempty S)
      (uniformFinsetMeasure S) := by
  let _ : MetricSpace S := discreteMetric S
  have _ : CompactSpace S := Finite.compactSpace
  have _ : DiscreteTopology S := ⟨rfl⟩
  have _ : T0Space S := inferInstance
  have _ : BorelSpace S := ⟨by
    have htop : (‹MeasurableSpace S›) = ⊤ := by
      ext s
      simp [Set.Countable.measurableSet (Set.to_countable s)]
    exact htop.trans borel_eq_top_of_countable.symm⟩
  have _ : ∀ J : Finset ℤ, IsFiniteMeasure (uniformFinsetMeasure S J) := fun J ↦
    have _ := isProbabilityMeasure_uniformFinsetMeasure (S := S) J
    inferInstance
  exact isProjectiveLimit_projectiveLimit (α := fun _ : ℤ ↦ S)
    (isProjectiveMeasureFamily_uniformFinsetMeasure S)

/-! ### Uniform Bernoulli product measure and measure invariance -/

/-- The uniform Bernoulli product probability measure `μ` on `ℤ → S` assigning mass
`(1 / |S|)^|D|` to each cylinder `Cyl(c, D)`. -/
noncomputable def uniformConfigMeasure (S : Type*) [Fintype S]
    [MeasurableSpace S] : Measure (ℤ → S) := by
  classical
  exact if h : Nonempty S ∧ MeasurableSingletonClass S then
    @uniformConfigMeasureNonempty S _ h.1 _ h.2
  else 0

private lemma uniformConfigMeasure_eq_nonempty (S : Type*) [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    uniformConfigMeasure S = uniformConfigMeasureNonempty S := by
  classical
  exact dite_eq_left ⟨inferInstance, inferInstance⟩

/-- On an empty state alphabet, `uniformConfigMeasure S` vanishes. -/
theorem uniformConfigMeasure_eq_zero_of_isEmpty (S : Type*) [Fintype S]
    [MeasurableSpace S] [IsEmpty S] :
    uniformConfigMeasure S = 0 := by
  classical
  rw [uniformConfigMeasure]
  exact dite_eq_right fun ⟨⟨x⟩, _⟩ ↦ IsEmpty.false x

/-- Measure invariance `H_θ(μ) = μ` formalized as `MeasurePreserving (globalTransition θ) μ μ`. -/
@[expose] def IsMeasureInvariant {S : Type*} [MeasurableSpace (ℤ → S)]
    (θ : ℤ → GradedLocalRule S) (μ : Measure (ℤ → S)) : Prop :=
  MeasurePreserving (globalTransition θ) μ μ

/-- Definitional expansion of `IsMeasureInvariant`. -/
theorem isMeasureInvariant_def {S : Type*} [MeasurableSpace (ℤ → S)]
    (θ : ℤ → GradedLocalRule S) (μ : Measure (ℤ → S)) :
    IsMeasureInvariant θ μ = MeasurePreserving (globalTransition θ) μ μ := rfl

/-- Under the uniform product measure on `ℤ → S`, every cylinder `Cyl(c, D)` has measure
`|S|⁻¹ ^ |D|`. -/
theorem uniformConfigMeasure_cylinder {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (c : ℤ → S) (D : Finset ℤ) :
    uniformConfigMeasure S (cylinder c D) = (Fintype.card S : ℝ≥0∞)⁻¹ ^ D.card := by
  have hcyl :
      cylinder c D = MeasureTheory.cylinder (α := fun _ : ℤ ↦ S) D {fun x : D ↦ c x.1} := by
    ext e
    constructor
    · intro he
      exact funext fun x ↦ he x.1 x.2
    · intro he x hx
      exact congrFun he ⟨x, hx⟩
  rw [hcyl, uniformConfigMeasure_eq_nonempty,
    (isProjectiveLimit_uniformConfigMeasureNonempty S).measure_cylinder D
      (measurableSet_singleton _),
    uniformFinsetMeasure_apply_singleton]

end Papers.arxiv_2507_06896
