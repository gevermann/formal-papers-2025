module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Kwietniak, Jian Li, Habibeh
   Pourmand, "A note on logarithmic mean equicontinuity", arXiv:2502.04610,
   https://arxiv.org/abs/2502.04610, DOI: https://doi.org/10.1007/s10884-025-10457-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
public import PaperLib.Dynamics.Ergodic.ErgodicBasin
public import Papers.arxiv_2502_04610.CesaroUniqueErgodicity
public import Papers.arxiv_2502_04610.HarmonicAverages

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Logarithmic Mean Equicontinuity and Sensitivity with Respect to an Ergodic Measure

This module formalizes Section 4 of Dominik Kwietniak, Jian Li, and Habibeh Pourmand,
*A note on logarithmic mean equicontinuity*
(`Log-mean-equi20250825.tex`, `arXiv:2502.04610v2`), under standard
Lean axioms:

1. **Measure-relative mean and logarithmic mean equicontinuity and sensitivity**:
   `IsMeasureMeanEquicontinuous`, `IsMeasureMeanSensitive`,
   `IsMeasureLogMeanEquicontinuous`, and `IsMeasureLogMeanSensitive`, together
   with `μ.real` characterizations on finite measure spaces, unconditional domination implications
   on bounded spaces, isometric equicontinuity, and mutual exclusivity on compact metric Borel
   spaces.
2. **García-Ramos ergodic dichotomy**: for any ergodic Borel probability measure `μ` on a compact
   metric space `X`, the system `(X, T)` is either `μ`-mean equicontinuous or `μ`-mean sensitive
   (`isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_ergodic`), proved via
   ergodic preimage saturation, finite disjointification, inner regularity by compact subsets, and
   positive separation of pairwise disjoint compact sets.
3. **Li's almost-everywhere `liminf` characterization of `μ`-mean sensitivity**: if `T` preserves a
   Borel probability measure `μ` on a compact metric space `X` and is `μ`-mean sensitive, there
   exists `δ > 0` such that `(μ.prod μ)`-almost every pair `(x, y)` has Cesàro orbit-distance
   `liminf` at least `δ`
   (`exists_pos_ae_liminf_cesaro_dist_ge_of_isMeasureMeanSensitive` and
   `exists_pos_ae_liminf_cesaro_dist_ge_of_ergodic`).
4. **Equivalence of Cesàro and logarithmic measure-relative sensitivity and equicontinuity**: for
   every ergodic Borel probability measure `μ` on a compact metric space `X`, `μ`-mean sensitivity
   is equivalent to `μ`-logarithmic mean sensitivity
   (`isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic`), `μ`-mean
   equicontinuity is equivalent to `μ`-logarithmic mean equicontinuity
   (`isMeasureMeanEquicontinuous_iff_isMeasureLogMeanEquicontinuous_of_ergodic`), and
   `(X, T)` satisfies the logarithmic ergodic dichotomy
   (`isMeasureLogMeanEquicontinuous_or_isMeasureLogMeanSensitive_of_ergodic`).
5. **Weak-mixing sensitivity criterion and `[Nontrivial]` separation witnesses**: every weakly
   mixing Borel probability system with non-trivial measure support is `μ`-mean sensitive and
   `μ`-logarithmically mean sensitive, realized concretely by the two-sided fair Bernoulli shift on
   `ℤ → Bool`, whereas irrational rotations on `AddCircle (1 : ℝ)` are ergodic and `μ`-mean and
   `μ`-logarithmically mean equicontinuous.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2502_04610`:

- `IsMeasureMeanEquicontinuous`, `IsMeasureMeanSensitive`,
  `IsMeasureLogMeanEquicontinuous`, `IsMeasureLogMeanSensitive`: measure-relative
  mean and logarithmic mean equicontinuity and sensitivity predicates.
- `not_isMeasureMeanEquicontinuous_and_isMeasureMeanSensitive`,
  `not_isMeasureLogMeanEquicontinuous_and_isMeasureLogMeanSensitive`: mutual exclusivity
  on compact metric Borel probability spaces.
- `isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_ergodic`,
  `isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_mem_ergodicProbMeasures`:
  ergodic dichotomy between `μ`-mean equicontinuity and `μ`-mean sensitivity.
- `exists_pos_ae_liminf_cesaro_dist_ge_of_isMeasureMeanSensitive`,
  `exists_pos_ae_liminf_cesaro_dist_ge_of_ergodic`,
  `exists_pos_ae_liminf_cesaro_dist_ge_of_mem_ergodicProbMeasures`: `(μ.prod μ)`-a.e.
  Cesàro `liminf` lower bound under `μ`-mean sensitivity.
- `isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic`,
  `isMeasureMeanEquicontinuous_iff_isMeasureLogMeanEquicontinuous_of_ergodic`,
  `isMeasureLogMeanEquicontinuous_or_isMeasureLogMeanSensitive_of_ergodic`: ergodic
  equivalences and logarithmic dichotomy.
- `IsWeaklyMixing.isMeasureMeanSensitive_of_exists_measurableSet`,
  `isMeasureMeanEquicontinuous_addCircle_irrational_add_left`,
  `isMeasureMeanSensitive_twoSidedBernoulliShift_bool`,
  `exists_nontrivial_ergodic_isMeasureMeanEquicontinuous`,
  `exists_nontrivial_ergodic_isMeasureMeanSensitive`: weak-mixing criterion and concrete
  `[Nontrivial]` compact metric Borel ergodic witnesses.

## Source correspondence

Corresponds to `Log-mean-equi20250825.tex`, Section 4
(`lines 714–829`):
- Lines `721–733` & `754–764` (Definitions 4.1 & 4.4):
  `IsMeasureMeanEquicontinuous`, `IsMeasureMeanSensitive`,
  `IsMeasureLogMeanEquicontinuous`, `IsMeasureLogMeanSensitive`,
  `not_isMeasureMeanEquicontinuous_and_isMeasureMeanSensitive`,
  `not_isMeasureLogMeanEquicontinuous_and_isMeasureLogMeanSensitive`.
- `\label{thm:dict-mu-mean-eq}` (`lines 737–741`):
  `isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_ergodic`,
  `isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_mem_ergodicProbMeasures`.
- `\label{thm:mu-mean-sensitive}` (`lines 744–751`):
  `exists_pos_ae_liminf_cesaro_dist_ge_of_isMeasureMeanSensitive`,
  `exists_pos_ae_liminf_cesaro_dist_ge_of_ergodic`,
  `exists_pos_ae_liminf_cesaro_dist_ge_of_mem_ergodicProbMeasures`.
- `\label{prop:mu-mean-sen}` (`lines 766–799`):
  `isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_measurePreserving`,
  `isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic`,
  `isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_mem_ergodicProbMeasures`.
- `\label{thm:mu-log-mean-eq}` (`lines 801–824`):
  `isMeasureMeanEquicontinuous_iff_isMeasureLogMeanEquicontinuous_of_ergodic`,
  `isMeasureMeanEquicontinuous_iff_logMean_of_mem_ergodicProbMeasures`,
  `isMeasureLogMeanEquicontinuous_or_isMeasureLogMeanSensitive_of_ergodic`.
-/

@[expose] public section

namespace Papers.arxiv_2502_04610

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Measure-Relative Mean and Logarithmic Mean Equicontinuity and Sensitivity -/

private lemma measure_pos_iff_measureReal_pos {X : Type*} [MeasurableSpace X] {B : Set X}
    {μ : Measure X} [IsFiniteMeasure μ] :
    0 < μ B ↔ 0 < μ.real B := by
  rw [pos_iff_ne_zero, measureReal_def]
  exact ⟨fun h0 ↦ ENNReal.toReal_pos h0 (measure_ne_top μ B),
    fun hpos h0 ↦ hpos.ne' (by simp [h0])⟩

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A transformation `T : X → X` on a pseudometric measurable space is `μ`-mean equicontinuous if
for every `η ∈ (0, 1)` there exists a measurable subset `Xη ⊆ X` with `ENNReal.ofReal η < μ Xη`
such that for every `ε > 0` there exists `δ > 0` with `orbitBesicovitchDist T x y < ε` for all
`x, y ∈ Xη` satisfying `dist x y < δ`. -/
def IsMeasureMeanEquicontinuous (T : X → X) (μ : Measure X) : Prop :=
  ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∃ Xη : Set X, MeasurableSet Xη ∧ ENNReal.ofReal η < μ Xη ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Xη, ∀ y ∈ Xη, dist x y < δ → orbitBesicovitchDist T x y < ε

/-- Definitional unfolding of `IsMeasureMeanEquicontinuous`. -/
lemma isMeasureMeanEquicontinuous_def (T : X → X) (μ : Measure X) :
    IsMeasureMeanEquicontinuous T μ =
      (∀ η ∈ Set.Ioo (0 : ℝ) 1, ∃ Xη : Set X, MeasurableSet Xη ∧ ENNReal.ofReal η < μ Xη ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Xη, ∀ y ∈ Xη,
          dist x y < δ → orbitBesicovitchDist T x y < ε) := rfl

@[simp, grind =]
lemma isMeasureMeanEquicontinuous_iff {T : X → X} {μ : Measure X} :
    IsMeasureMeanEquicontinuous T μ ↔
      ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∃ Xη : Set X, MeasurableSet Xη ∧ ENNReal.ofReal η < μ Xη ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Xη, ∀ y ∈ Xη,
          dist x y < δ → orbitBesicovitchDist T x y < ε := Iff.rfl

/-- A transformation `T : X → X` on a pseudometric measurable space is `μ`-mean sensitive if there
exists `ε > 0` such that every measurable subset `B ⊆ X` with `0 < μ B` contains points `x, y ∈ B`
satisfying `ε ≤ orbitBesicovitchDist T x y`. -/
def IsMeasureMeanSensitive (T : X → X) (μ : Measure X) : Prop :=
  ∃ ε > 0, ∀ B : Set X, MeasurableSet B → 0 < μ B →
    ∃ x ∈ B, ∃ y ∈ B, ε ≤ orbitBesicovitchDist T x y

/-- Definitional unfolding of `IsMeasureMeanSensitive`. -/
lemma isMeasureMeanSensitive_def (T : X → X) (μ : Measure X) :
    IsMeasureMeanSensitive T μ =
      (∃ ε > 0, ∀ B : Set X, MeasurableSet B → 0 < μ B →
        ∃ x ∈ B, ∃ y ∈ B, ε ≤ orbitBesicovitchDist T x y) := rfl

@[simp, grind =]
lemma isMeasureMeanSensitive_iff {T : X → X} {μ : Measure X} :
    IsMeasureMeanSensitive T μ ↔
      ∃ ε > 0, ∀ B : Set X, MeasurableSet B → 0 < μ B →
        ∃ x ∈ B, ∃ y ∈ B, ε ≤ orbitBesicovitchDist T x y := Iff.rfl

/-- A transformation `T : X → X` on a pseudometric measurable space is `μ`-logarithmically mean
equicontinuous if for every `η ∈ (0, 1)` there exists a measurable subset `Xη ⊆ X` with
`ENNReal.ofReal η < μ Xη` such that for every `ε > 0` there exists `δ > 0` with
`orbitLogMeanDist T x y < ε` for all `x, y ∈ Xη` satisfying `dist x y < δ`. -/
def IsMeasureLogMeanEquicontinuous (T : X → X) (μ : Measure X) : Prop :=
  ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∃ Xη : Set X, MeasurableSet Xη ∧ ENNReal.ofReal η < μ Xη ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Xη, ∀ y ∈ Xη, dist x y < δ → orbitLogMeanDist T x y < ε

/-- Definitional unfolding of `IsMeasureLogMeanEquicontinuous`. -/
lemma isMeasureLogMeanEquicontinuous_def (T : X → X) (μ : Measure X) :
    IsMeasureLogMeanEquicontinuous T μ =
      (∀ η ∈ Set.Ioo (0 : ℝ) 1, ∃ Xη : Set X, MeasurableSet Xη ∧ ENNReal.ofReal η < μ Xη ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Xη, ∀ y ∈ Xη,
          dist x y < δ → orbitLogMeanDist T x y < ε) := rfl

@[simp, grind =]
lemma isMeasureLogMeanEquicontinuous_iff {T : X → X} {μ : Measure X} :
    IsMeasureLogMeanEquicontinuous T μ ↔
      ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∃ Xη : Set X, MeasurableSet Xη ∧ ENNReal.ofReal η < μ Xη ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Xη, ∀ y ∈ Xη,
          dist x y < δ → orbitLogMeanDist T x y < ε := Iff.rfl

/-- A transformation `T : X → X` on a pseudometric measurable space is `μ`-logarithmically mean
sensitive if there exists `ε > 0` such that every measurable subset `B ⊆ X` with `0 < μ B` contains
points `x, y ∈ B` satisfying `ε ≤ orbitLogMeanDist T x y`. -/
def IsMeasureLogMeanSensitive (T : X → X) (μ : Measure X) : Prop :=
  ∃ ε > 0, ∀ B : Set X, MeasurableSet B → 0 < μ B →
    ∃ x ∈ B, ∃ y ∈ B, ε ≤ orbitLogMeanDist T x y

/-- Definitional unfolding of `IsMeasureLogMeanSensitive`. -/
lemma isMeasureLogMeanSensitive_def (T : X → X) (μ : Measure X) :
    IsMeasureLogMeanSensitive T μ =
      (∃ ε > 0, ∀ B : Set X, MeasurableSet B → 0 < μ B →
        ∃ x ∈ B, ∃ y ∈ B, ε ≤ orbitLogMeanDist T x y) := rfl

@[simp, grind =]
lemma isMeasureLogMeanSensitive_iff {T : X → X} {μ : Measure X} :
    IsMeasureLogMeanSensitive T μ ↔
      ∃ ε > 0, ∀ B : Set X, MeasurableSet B → 0 < μ B →
        ∃ x ∈ B, ∃ y ∈ B, ε ≤ orbitLogMeanDist T x y := Iff.rfl

/-- Real-valued measure characterization of `IsMeasureMeanEquicontinuous` for a
probability measure `μ`. -/
theorem isMeasureMeanEquicontinuous_iff_measureReal {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] :
    IsMeasureMeanEquicontinuous T μ ↔
      ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∃ Xη : Set X, MeasurableSet Xη ∧ η < μ.real Xη ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Xη, ∀ y ∈ Xη,
          dist x y < δ → orbitBesicovitchDist T x y < ε := by
  rw [isMeasureMeanEquicontinuous_iff]
  refine forall₂_congr fun η hη ↦ exists_congr fun Xη ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_lt_iff_lt_toReal hη.1.le (measure_ne_top μ Xη)]

/-- Real-valued measure characterization of `IsMeasureMeanSensitive` for a probability
measure `μ`. -/
theorem isMeasureMeanSensitive_iff_measureReal {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] :
    IsMeasureMeanSensitive T μ ↔
      ∃ ε > 0, ∀ B : Set X, MeasurableSet B → 0 < μ.real B →
        ∃ x ∈ B, ∃ y ∈ B, ε ≤ orbitBesicovitchDist T x y := by
  rw [isMeasureMeanSensitive_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ forall₂_congr fun B _ ↦ ?_
  rw [measure_pos_iff_measureReal_pos]

/-- Real-valued measure characterization of `IsMeasureLogMeanEquicontinuous` for a
probability measure `μ`. -/
theorem isMeasureLogMeanEquicontinuous_iff_measureReal {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] :
    IsMeasureLogMeanEquicontinuous T μ ↔
      ∀ η ∈ Set.Ioo (0 : ℝ) 1, ∃ Xη : Set X, MeasurableSet Xη ∧ η < μ.real Xη ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Xη, ∀ y ∈ Xη,
          dist x y < δ → orbitLogMeanDist T x y < ε := by
  rw [isMeasureLogMeanEquicontinuous_iff]
  refine forall₂_congr fun η hη ↦ exists_congr fun Xη ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_lt_iff_lt_toReal hη.1.le (measure_ne_top μ Xη)]

/-- Real-valued measure characterization of `IsMeasureLogMeanSensitive` for a probability
measure `μ`. -/
theorem isMeasureLogMeanSensitive_iff_measureReal {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] :
    IsMeasureLogMeanSensitive T μ ↔
      ∃ ε > 0, ∀ B : Set X, MeasurableSet B → 0 < μ.real B →
        ∃ x ∈ B, ∃ y ∈ B, ε ≤ orbitLogMeanDist T x y := by
  rw [isMeasureLogMeanSensitive_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ forall₂_congr fun B _ ↦ ?_
  rw [measure_pos_iff_measureReal_pos]

/-- Every isometry on a pseudometric probability space has `orbitBesicovitchDist T x y = dist x y`
and is therefore `μ`-mean equicontinuous. -/
theorem Isometry.isMeasureMeanEquicontinuous {T : X → X} (hT : Isometry T)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IsMeasureMeanEquicontinuous T μ := by
  have hiter : ∀ k : ℕ, ∀ x y : X, dist (T^[k] x) (T^[k] y) = dist x y := fun k ↦ by
    induction k with
    | zero => intro x y; rfl
    | succ k ih =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hT.dist_eq, ih]
  have horb : ∀ x y : X, orbitBesicovitchDist T x y = dist x y := fun x y ↦ by
    refine orbitBesicovitchDist_eq_of_tendsto ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [hiter, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn0, one_mul]
  intro η hη
  refine ⟨Set.univ, MeasurableSet.univ, ?_, fun ε hε ↦ ⟨ε, hε, fun x _ y _ hxy ↦ ?_⟩⟩
  · rw [measure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hη.2
  · rwa [horb]

end Definitions

section BoundedComparisons

variable {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [MeasurableSpace X]

/-- On a bounded pseudometric measurable space, `μ`-mean equicontinuity implies `μ`-logarithmic
mean equicontinuity. -/
theorem IsMeasureMeanEquicontinuous.isMeasureLogMeanEquicontinuous {T : X → X} {μ : Measure X}
    (h : IsMeasureMeanEquicontinuous T μ) :
    IsMeasureLogMeanEquicontinuous T μ := by
  intro η hη
  obtain ⟨Xη, hXη_meas, hXη_lt, hXη_eq⟩ := h η hη
  refine ⟨Xη, hXη_meas, hXη_lt, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_lt⟩ := hXη_eq ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy ↦
    (orbitLogMeanDist_le_orbitBesicovitchDist T x y).trans_lt (hδ_lt x hx y hy hxy)⟩

/-- On a bounded pseudometric measurable space, `μ`-logarithmic mean sensitivity implies `μ`-mean
sensitivity. -/
theorem IsMeasureLogMeanSensitive.isMeasureMeanSensitive {T : X → X} {μ : Measure X}
    (h : IsMeasureLogMeanSensitive T μ) :
    IsMeasureMeanSensitive T μ := by
  obtain ⟨ε, hε, hsens⟩ := h
  refine ⟨ε, hε, fun B hB_meas hB_pos ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hle⟩ := hsens B hB_meas hB_pos
  exact ⟨x, hx, y, hy, hle.trans (orbitLogMeanDist_le_orbitBesicovitchDist T x y)⟩

/-- Every isometry on a bounded pseudometric probability space is `μ`-logarithmically mean
equicontinuous. -/
theorem Isometry.isMeasureLogMeanEquicontinuous {T : X → X} (hT : Isometry T)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IsMeasureLogMeanEquicontinuous T μ :=
  (Isometry.isMeasureMeanEquicontinuous hT μ).isMeasureLogMeanEquicontinuous

end BoundedComparisons

section MutualExclusivity

private lemma exists_measurable_inter_ball_pos {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {S : Set X}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < μ S) {r : ℝ} (hr : 0 < r) :
    ∃ z : X, MeasurableSet (S ∩ Metric.ball z r) ∧ 0 < μ (S ∩ Metric.ball z r) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z : X ↦ Metric.ball z r)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  have hcov : S ⊆ ⋃ z ∈ s, (S ∩ Metric.ball z r) := fun x hxS ↦ by
    obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact mem_iUnion₂.mpr ⟨z, hzs, hxS, hxz⟩
  by_contra! hall
  have hzero : μ S = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc μ S ≤ μ (⋃ z ∈ s, (S ∩ Metric.ball z r)) := measure_mono hcov
      _ ≤ ∑ z ∈ s, μ (S ∩ Metric.ball z r) := measure_biUnion_finset_le s _
      _ = 0 := Finset.sum_eq_zero fun z _ ↦
          nonpos_iff_eq_zero.mp (hall z (hS_meas.inter Metric.isOpen_ball.measurableSet))
  exact hS_pos.ne' hzero

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact metric Borel probability space, a system cannot be simultaneously `μ`-mean
equicontinuous and `μ`-mean sensitive. -/
theorem not_isMeasureMeanEquicontinuous_and_isMeasureMeanSensitive {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] :
    ¬ (IsMeasureMeanEquicontinuous T μ ∧ IsMeasureMeanSensitive T μ) := by
  rintro ⟨heq, hsens⟩
  obtain ⟨ε, hε, hsens_B⟩ := isMeasureMeanSensitive_iff_measureReal.mp hsens
  obtain ⟨Xη, hXη_meas, hXη_gt, hXη_eq⟩ :=
    isMeasureMeanEquicontinuous_iff_measureReal.mp heq (1 / 2) ⟨by norm_num, by norm_num⟩
  have hXη_pos : 0 < μ Xη := measure_pos_iff_measureReal_pos.mpr (by linarith)
  obtain ⟨δ, hδ, hδ_lt⟩ := hXη_eq ε hε
  obtain ⟨z, hB_meas, hB_pos⟩ :=
    exists_measurable_inter_ball_pos hXη_meas hXη_pos (half_pos hδ)
  obtain ⟨x, ⟨hxX, hxz⟩, y, ⟨hyX, hyz⟩, hge⟩ :=
    hsens_B (Xη ∩ Metric.ball z (δ / 2)) hB_meas (measure_pos_iff_measureReal_pos.mp hB_pos)
  have hxy : dist x y < δ := by
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist x z + dist y z := by rw [dist_comm z y]
      _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hxz) (Metric.mem_ball.mp hyz)
      _ = δ := add_halves δ
  exact (hδ_lt x hxX y hyX hxy).not_ge hge

/-- On a compact metric Borel probability space, a system cannot be simultaneously
`μ`-logarithmically mean equicontinuous and `μ`-logarithmically mean sensitive. -/
theorem not_isMeasureLogMeanEquicontinuous_and_isMeasureLogMeanSensitive {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] :
    ¬ (IsMeasureLogMeanEquicontinuous T μ ∧ IsMeasureLogMeanSensitive T μ) := by
  rintro ⟨heq, hsens⟩
  obtain ⟨ε, hε, hsens_B⟩ := isMeasureLogMeanSensitive_iff_measureReal.mp hsens
  obtain ⟨Xη, hXη_meas, hXη_gt, hXη_eq⟩ :=
    isMeasureLogMeanEquicontinuous_iff_measureReal.mp heq (1 / 2) ⟨by norm_num, by norm_num⟩
  have hXη_pos : 0 < μ Xη := measure_pos_iff_measureReal_pos.mpr (by linarith)
  obtain ⟨δ, hδ, hδ_lt⟩ := hXη_eq ε hε
  obtain ⟨z, hB_meas, hB_pos⟩ :=
    exists_measurable_inter_ball_pos hXη_meas hXη_pos (half_pos hδ)
  obtain ⟨x, ⟨hxX, hxz⟩, y, ⟨hyX, hyz⟩, hge⟩ :=
    hsens_B (Xη ∩ Metric.ball z (δ / 2)) hB_meas (measure_pos_iff_measureReal_pos.mp hB_pos)
  have hxy : dist x y < δ := by
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist x z + dist y z := by rw [dist_comm z y]
      _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hxz) (Metric.mem_ball.mp hyz)
      _ = δ := add_halves δ
  exact (hδ_lt x hxX y hyX hxy).not_ge hge

/-- If `(X, T)` is `μ`-mean equicontinuous on a compact metric Borel probability space, then it is
not `μ`-mean sensitive. -/
theorem IsMeasureMeanEquicontinuous.not_isMeasureMeanSensitive {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (h : IsMeasureMeanEquicontinuous T μ) :
    ¬ IsMeasureMeanSensitive T μ :=
  fun hsens ↦ not_isMeasureMeanEquicontinuous_and_isMeasureMeanSensitive ⟨h, hsens⟩

/-- If `(X, T)` is `μ`-mean sensitive on a compact metric Borel probability space, then it is not
`μ`-mean equicontinuous. -/
theorem IsMeasureMeanSensitive.not_isMeasureMeanEquicontinuous {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (h : IsMeasureMeanSensitive T μ) :
    ¬ IsMeasureMeanEquicontinuous T μ :=
  fun heq ↦ not_isMeasureMeanEquicontinuous_and_isMeasureMeanSensitive ⟨heq, h⟩

/-- If `(X, T)` is `μ`-logarithmically mean equicontinuous on a compact metric Borel probability
space, then it is not `μ`-logarithmically mean sensitive. -/
theorem IsMeasureLogMeanEquicontinuous.not_isMeasureLogMeanSensitive {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (h : IsMeasureLogMeanEquicontinuous T μ) :
    ¬ IsMeasureLogMeanSensitive T μ :=
  fun hsens ↦ not_isMeasureLogMeanEquicontinuous_and_isMeasureLogMeanSensitive ⟨h, hsens⟩

/-- If `(X, T)` is `μ`-logarithmically mean sensitive on a compact metric Borel probability space,
then it is not `μ`-logarithmically mean equicontinuous. -/
theorem IsMeasureLogMeanSensitive.not_isMeasureLogMeanEquicontinuous {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (h : IsMeasureLogMeanSensitive T μ) :
    ¬ IsMeasureLogMeanEquicontinuous T μ :=
  fun heq ↦ not_isMeasureLogMeanEquicontinuous_and_isMeasureLogMeanSensitive ⟨heq, h⟩

end MutualExclusivity

/-! ### 2. García-Ramos Ergodic Dichotomy -/

section ErgodicDichotomy

private lemma innerRegularCompactLTTop_of_compactMetric {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ.InnerRegularCompactLTTop := by
  have hopen_closed : μ.InnerRegularWRT IsClosed IsOpen :=
    Measure.InnerRegularWRT.of_pseudoMetrizableSpace μ
  have _ : μ.WeaklyRegular := Measure.InnerRegularWRT.weaklyRegular_of_finite μ hopen_closed
  have hcompact_open : μ.InnerRegularWRT IsCompact IsOpen :=
    (Measure.InnerRegularWRT.isCompact_isClosed μ).trans hopen_closed
  exact ⟨Measure.InnerRegularWRT.measurableSet_of_isOpen hcompact_open
    fun _ _ hK hU ↦ hK.inter_right hU.isClosed_compl⟩

private lemma biUnion_range_disjointed {α : Type*} (G : ℕ → Set α) (n : ℕ) :
    (⋃ k ∈ Finset.range n, disjointed G k) = ⋃ k ∈ Finset.range n, G k := by
  ext x
  simp only [mem_iUnion, Finset.mem_range]
  refine ⟨fun ⟨k, hk, hx⟩ ↦ ⟨k, hk, disjointed_subset G k hx⟩, fun ⟨k, hk, hx⟩ ↦ ?_⟩
  classical
  have hex : ∃ j, x ∈ G j := ⟨k, hx⟩
  refine ⟨Nat.find hex, (Nat.find_min' hex hx).trans_lt hk, ?_⟩
  rw [disjointed_eq_inter_compl]
  exact ⟨Nat.find_spec hex, mem_iInter₂.mpr fun i hi ↦ Nat.find_min hex hi⟩

private lemma exists_compact_equicontinuous_level {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : Ergodic T μ) {ε : ℝ} (hε : 0 < ε) {α : ℝ≥0∞} (hα : 0 < α)
    (hnsens : ¬ IsMeasureMeanSensitive T μ) :
    ∃ (E : Set X) (δ : ℝ), MeasurableSet E ∧ μ Eᶜ ≤ α ∧ 0 < δ ∧
      ∀ x ∈ E, ∀ y ∈ E, dist x y < δ → orbitBesicovitchDist T x y < ε := by
  have _ : μ.InnerRegularCompactLTTop := innerRegularCompactLTTop_of_compactMetric μ
  have hex_B : ∃ B : Set X, MeasurableSet B ∧ 0 < μ B ∧
      ∀ u ∈ B, ∀ v ∈ B, orbitBesicovitchDist T u v < ε := by
    by_contra! hall
    exact hnsens ⟨ε, hε, hall⟩
  obtain ⟨B, hB_meas, hB_pos, hB_lt⟩ := hex_B
  let G : ℕ → Set X := fun k ↦ T^[k] ⁻¹' B
  have hG_meas : ∀ k, MeasurableSet (G k) := fun k ↦ (hμ.measurable.iterate k) hB_meas
  let A : Set X := ⋃ k : ℕ, G k
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion hG_meas
  have hpre_sub : T ⁻¹' A ⊆ A := fun x hx ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨k + 1, by simpa only [G, mem_preimage, Function.iterate_succ_apply]
      using hk⟩
  have hAc_zero : μ Aᶜ = 0 := by
    have hpre_ae : (T ⁻¹' A : Set X) ≤ᵐ[μ] A :=
      ae_subset.mpr (by rw [sdiff_eq_empty.mpr hpre_sub, measure_empty])
    rcases hμ.ae_empty_or_univ_of_preimage_ae_le hA_meas.nullMeasurableSet hpre_ae with h0 | h1
    · have hA_pos : 0 < μ A := hB_pos.trans_le (measure_mono fun x hx ↦ mem_iUnion.mpr ⟨0, hx⟩)
      exact absurd (ae_eq_empty.mp h0) hA_pos.ne'
    · exact ae_eq_univ.mp h1
  let U : ℕ → Set X := fun K ↦ ⋃ k ∈ Finset.range (K + 1), G k
  have hU_meas : ∀ K, MeasurableSet (U K) := fun K ↦
    Finset.measurableSet_biUnion (Finset.range (K + 1)) fun k _ ↦ hG_meas k
  have hUc_anti : Antitone (fun K ↦ (U K)ᶜ) := fun K₁ K₂ hle ↦
    compl_subset_compl.mpr (biUnion_subset_biUnion_left
      (Finset.range_mono (Nat.add_le_add_right hle 1)))
  have hUc_inter : (⋂ K : ℕ, (U K)ᶜ) = Aᶜ := by
    rw [← compl_iUnion]
    congr 1
    ext x
    simp only [U, A, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨K, k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, k, Nat.lt_succ_self k, hk⟩⟩
  have hUc_tendsto : Tendsto (fun K ↦ μ (U K)ᶜ) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun K ↦ (hU_meas K).compl.nullMeasurableSet)
      hUc_anti ⟨0, measure_ne_top μ _⟩
    rwa [hUc_inter, hAc_zero] at ht
  have hα2 : 0 < α / 2 := ENNReal.div_pos hα.ne' ENNReal.ofNat_ne_top
  obtain ⟨K, hK_lt⟩ := (hUc_tendsto.eventually (gt_mem_nhds hα2)).exists
  let C : ℕ → Set X := disjointed G
  have hC_meas : ∀ k, MeasurableSet (C k) := MeasurableSet.disjointed hG_meas
  have hC_disj : Pairwise (Disjoint on C) := disjoint_disjointed G
  let β : ℝ≥0∞ := (α / 2) / ((K : ℝ≥0∞) + 1)
  have hβ_ne : β ≠ 0 := (ENNReal.div_pos hα2.ne' (by finiteness)).ne'
  choose F hFC hF_comp hCF_lt using fun k : ℕ ↦
    (hC_meas k).exists_isCompact_sdiff_lt (measure_ne_top μ (C k)) hβ_ne
  let I : Finset ℕ := Finset.range (K + 1)
  let E : Set X := ⋃ k ∈ I, F k
  have hE_comp : IsCompact E := I.finite_toSet.isCompact_biUnion fun k _ ↦ hF_comp k
  have hE_meas : MeasurableSet E := hE_comp.isClosed.measurableSet
  have hEc_sub : Eᶜ ⊆ (U K)ᶜ ∪ ⋃ k ∈ I, (C k \ F k) := by
    intro x hxE
    by_cases hxU : x ∈ U K
    · right
      have hxC : x ∈ ⋃ k ∈ I, C k := by rwa [biUnion_range_disjointed G (K + 1)]
      obtain ⟨k, hkI, hxk⟩ := mem_iUnion₂.mp hxC
      exact mem_iUnion₂.mpr ⟨k, hkI, hxk, fun hxFk ↦ hxE (mem_iUnion₂.mpr ⟨k, hkI, hxFk⟩)⟩
    · exact Or.inl hxU
  have hEc_le : μ Eᶜ ≤ α := by
    have hsum_le : ∑ k ∈ I, μ (C k \ F k) ≤ α / 2 := by
      calc ∑ k ∈ I, μ (C k \ F k) ≤ ∑ _k ∈ I, β := Finset.sum_le_sum fun k _ ↦ (hCF_lt k).le
        _ = ((K : ℝ≥0∞) + 1) * β := by
            simp only [I, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]
        _ = α / 2 := ENNReal.mul_div_cancel (by positivity) (by finiteness)
    calc μ Eᶜ ≤ μ ((U K)ᶜ ∪ ⋃ k ∈ I, (C k \ F k)) := measure_mono hEc_sub
      _ ≤ μ (U K)ᶜ + μ (⋃ k ∈ I, (C k \ F k)) := measure_union_le _ _
      _ ≤ α / 2 + ∑ k ∈ I, μ (C k \ F k) :=
          add_le_add hK_lt.le (measure_biUnion_finset_le I _)
      _ ≤ α / 2 + α / 2 := add_le_add le_rfl hsum_le
      _ = α := ENNReal.add_halves α
  let D : Set (X × X) := ⋃ i ∈ I, ⋃ j ∈ I.erase i, F i ×ˢ F j
  have hD_comp : IsCompact D :=
    I.finite_toSet.isCompact_biUnion fun i _ ↦
      (I.erase i).finite_toSet.isCompact_biUnion fun j _ ↦ (hF_comp i).prod (hF_comp j)
  have hD_pos : ∀ p ∈ D, 0 < dist p.1 p.2 := by
    intro p hp
    obtain ⟨i, _, hp'⟩ := mem_iUnion₂.mp hp
    obtain ⟨j, hj_er, hp_prod⟩ := mem_iUnion₂.mp hp'
    have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
    refine dist_pos.mpr fun heq ↦ ?_
    exact Set.disjoint_left.mp (hC_disj hji.symm) (hFC i hp_prod.1) (heq ▸ hFC j hp_prod.2)
  have hex_δ : ∃ δ > 0, ∀ p ∈ D, δ ≤ dist p.1 p.2 := by
    rcases D.eq_empty_or_nonempty with hemp | hDne
    · exact ⟨1, zero_lt_one, fun _ hp ↦ False.elim (by simp [hemp] at hp)⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hD_comp.exists_isMinOn hDne continuous_dist.continuousOn
      exact ⟨dist p₀.1 p₀.2, hD_pos p₀ hp₀, fun p hp ↦ hmin hp⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hex_δ
  refine ⟨E, δ, hE_meas, hEc_le, hδ_pos, fun x hxE y hyE hxy ↦ ?_⟩
  obtain ⟨i, hiI, hxi⟩ := mem_iUnion₂.mp hxE
  obtain ⟨j, hjI, hyj⟩ := mem_iUnion₂.mp hyE
  have hij : i = j := by
    by_contra hne
    have hpD : (x, y) ∈ D :=
      mem_iUnion₂.mpr ⟨i, hiI, mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hne, hjI⟩,
        ⟨hxi, hyj⟩⟩⟩
    exact hxy.not_ge (hδ_le (x, y) hpD)
  subst hij
  have hxB : T^[i] x ∈ B := disjointed_subset G i (hFC i hxi)
  have hyB : T^[i] y ∈ B := disjointed_subset G i (hFC i hyj)
  rw [← orbitBesicovitchDist_iterate T i x y]
  exact hB_lt (T^[i] x) hxB (T^[i] y) hyB

/-- **García-Ramos dichotomy**: for any ergodic Borel probability measure `μ` on a compact metric
space `X`, the system `(X, T)` is either `μ`-mean equicontinuous or `μ`-mean sensitive. -/
theorem isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_ergodic
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Ergodic T μ) :
    IsMeasureMeanEquicontinuous T μ ∨ IsMeasureMeanSensitive T μ := by
  rw [or_iff_not_imp_right]
  intro hnsens η hη
  let τ : ℝ := 1 - η
  have hτ_pos : 0 < τ := sub_pos.mpr hη.2
  choose E δ hE_meas hEc_le hδ_pos hE_dist using fun m : ℕ ↦
    exists_compact_equicontinuous_level hμ
      (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
      (show (0 : ℝ≥0∞) < ENNReal.ofReal ((τ / 2) * ((1 / 2 : ℝ) ^ (m + 1))) by
        exact ENNReal.ofReal_pos.mpr (by positivity))
      hnsens
  let Xη : Set X := ⋂ m : ℕ, E m
  have hXη_meas : MeasurableSet Xη := MeasurableSet.iInter hE_meas
  have hcompl_lt : μ Xηᶜ < ENNReal.ofReal τ := by
    have hgeom : HasSum (fun m : ℕ ↦ (τ / 2) * ((1 / 2 : ℝ) ^ (m + 1))) (τ / 2) := by
      have h0 : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) (1 - (1 / 2 : ℝ))⁻¹ :=
        hasSum_geometric_of_lt_one (by positivity) (by norm_num)
      have h1 : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) 1 := by
        simpa only [show (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 by norm_num] using
          h0.mul_left (1 / 2 : ℝ)
      simpa only [← pow_succ', mul_one] using h1.mul_left (τ / 2)
    have htsum_ennreal :
        (∑' m : ℕ, ENNReal.ofReal ((τ / 2) * ((1 / 2 : ℝ) ^ (m + 1)))) =
          ENNReal.ofReal (τ / 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable, hgeom.tsum_eq]
    calc μ Xηᶜ = μ (⋃ m : ℕ, (E m)ᶜ) := by rw [compl_iInter]
      _ ≤ ∑' m : ℕ, μ (E m)ᶜ := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((τ / 2) * ((1 / 2 : ℝ) ^ (m + 1))) := by
          gcongr with m
          exact hEc_le m
      _ = ENNReal.ofReal (τ / 2) := htsum_ennreal
      _ < ENNReal.ofReal τ := ENNReal.ofReal_lt_ofReal_iff hτ_pos |>.mpr (half_lt_self hτ_pos)
  have hXη_gt : ENNReal.ofReal η < μ Xη := by
    by_contra! hle
    have hadd_lt : μ Xη + μ Xηᶜ < ENNReal.ofReal η + ENNReal.ofReal τ :=
      ENNReal.add_lt_add_of_le_of_lt (measure_ne_top μ Xη) hle hcompl_lt
    have hlhs : μ Xη + μ Xηᶜ = 1 := by rw [measure_add_measure_compl hXη_meas, measure_univ]
    have hrhs : ENNReal.ofReal η + ENNReal.ofReal τ = 1 := by
      rw [← ENNReal.ofReal_add hη.1.le hτ_pos.le]
      simp [τ]
    rw [hlhs, hrhs] at hadd_lt
    exact lt_irrefl (1 : ℝ≥0∞) hadd_lt
  refine ⟨Xη, hXη_meas, hXη_gt, fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact ⟨δ m, hδ_pos m, fun x hx y hy hxy ↦
    (hE_dist m x (mem_iInter.mp hx m) y (mem_iInter.mp hy m) hxy).trans hm⟩

/-- Specialization of `isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_ergodic`
to `μ ∈ ergodicProbMeasures T`. -/
theorem isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_mem_ergodicProbMeasures
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : ProbabilityMeasure X} (hμ : μ ∈ ergodicProbMeasures T) :
    IsMeasureMeanEquicontinuous T (μ : Measure X) ∨
      IsMeasureMeanSensitive T (μ : Measure X) :=
  isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_ergodic
    (mem_ergodicProbMeasures_iff.mp hμ)

end ErgodicDichotomy

/-! ### 3. Almost-Everywhere Liminf Characterization of Measure-Relative Mean Sensitivity -/

section MeanSensitiveLiminf

private lemma toReal_limsup_ofReal_eq {u : ℕ → ℝ} {M : ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (huM : ∀ n, u n ≤ M) :
    (limsup (fun n ↦ ENNReal.ofReal (u n)) atTop).toReal = limsup u atTop := by
  have hM0 : 0 ≤ M := (hu0 0).trans (huM 0)
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨M, huM⟩
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hu0)
  set L : ℝ := limsup u atTop
  have hL0 : 0 ≤ L :=
    le_limsup_of_frequently_le (Frequently.of_forall hu0) hbdd_le
  set E : ℝ≥0∞ := limsup (fun n ↦ ENNReal.ofReal (u n)) atTop
  have hE_le : E ≤ ENNReal.ofReal L := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hev : ∀ᶠ n in atTop, u n < L + (ε : ℝ) :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right L hε_pos) hbdd_le
    have hev_enn : ∀ᶠ n in atTop,
        ENNReal.ofReal (u n) ≤ ENNReal.ofReal L + (ε : ℝ≥0∞) := by
      refine hev.mono fun n hn ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hL0 ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hn.le
    exact limsup_le_of_le (by isBoundedDefault) hev_enn
  have hL_le : ENNReal.ofReal L ≤ E := by
    rcases hL0.eq_or_lt with hL_eq | hL_pos
    · simp [← hL_eq]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rcases le_or_gt L (ε : ℝ) with hLε | hεL
      · exact (ENNReal.ofReal_le_ofReal hLε).trans
          (by simpa only [ENNReal.ofReal_coe_nnreal] using le_add_left le_rfl)
      · have hfreq : ∃ᶠ n in atTop, L - (ε : ℝ) < u n :=
          frequently_lt_of_lt_limsup hcobdd_le (sub_lt_self L (NNReal.coe_pos.mpr hε))
        have hle_E : ENNReal.ofReal (L - (ε : ℝ)) ≤ E :=
          le_limsup_of_frequently_le
            (hfreq.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn.le) (by isBoundedDefault)
        calc ENNReal.ofReal L
            = ENNReal.ofReal ((L - (ε : ℝ)) + (ε : ℝ)) := by ring_nf
          _ = ENNReal.ofReal (L - (ε : ℝ)) + (ε : ℝ≥0∞) := by
              rw [ENNReal.ofReal_add (sub_nonneg.mpr hεL.le) ε.coe_nonneg,
                ENNReal.ofReal_coe_nnreal]
          _ ≤ E + (ε : ℝ≥0∞) := by gcongr
  have hEq : E = ENNReal.ofReal L := le_antisymm hE_le hL_le
  rw [hEq, ENNReal.toReal_ofReal hL0]

private lemma measurable_orbitBesicovitchDist_uncurry {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Measurable T) :
    Measurable (fun p : X × X ↦ orbitBesicovitchDist T p.1 p.2) := by
  let a : ℕ → X × X → ℝ := fun n p ↦ (∑ k ∈ Finset.range n, dist (T^[k] p.1) (T^[k] p.2)) / (n : ℝ)
  have ha_meas : ∀ n : ℕ, Measurable (a n) := fun n ↦ by
    refine (Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_).div_const (n : ℝ)
    exact continuous_dist.measurable.comp
      (((hT.iterate k).comp measurable_fst).prodMk ((hT.iterate k).comp measurable_snd))
  have ha0 : ∀ p n, 0 ≤ a n p := fun _ _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg _)
  let D : ℝ := Metric.diam (Set.univ : Set X)
  have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
  have haD : ∀ p n, a n p ≤ D := fun p n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [a, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, div_zero]
      exact Metric.diam_nonneg
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [div_le_iff₀ hn_pos]
      calc ∑ k ∈ Finset.range n, dist (T^[k] p.1) (T^[k] p.2)
          ≤ ∑ _k ∈ Finset.range n, D :=
            Finset.sum_le_sum fun _ _ ↦
              Metric.dist_le_diam_of_mem hbdd (mem_univ _) (mem_univ _)
        _ = D * (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have heq : (fun p : X × X ↦ orbitBesicovitchDist T p.1 p.2) =
      fun p : X × X ↦ (limsup (fun n ↦ ENNReal.ofReal (a n p)) atTop).toReal := by
    ext p
    rw [toReal_limsup_ofReal_eq (ha0 p) (haD p), orbitBesicovitchDist_def, besicovitchDist_def]
  rw [heq]
  exact (Measurable.limsup fun n ↦ (ha_meas n).ennreal_ofReal).ennreal_toReal

/-- **Li's almost-everywhere `liminf` characterization of `μ`-mean sensitivity** (general
measure-preserving form): if `T : X → X` preserves a Borel probability measure `μ` on a compact
metric space `X` and is `μ`-mean sensitive, then there exists `δ > 0` such that for
`(μ.prod μ)`-almost every `p ∈ X × X`,
`δ ≤ liminf_{n → ∞} (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] p.1) (T^[k] p.2)`. -/
theorem exists_pos_ae_liminf_cesaro_dist_ge_of_isMeasureMeanSensitive
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ)
    (hsens : IsMeasureMeanSensitive T μ) :
    ∃ δ > 0, ∀ᵐ p ∂(μ.prod μ),
      δ ≤ Filter.liminf
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] p.1) (T^[k] p.2))
        Filter.atTop := by
  obtain ⟨ε₀, hε₀, hsens_B⟩ := hsens
  let δ : ℝ := ε₀ / 2
  have hδ : 0 < δ := half_pos hε₀
  have hmeas_orb : Measurable (fun p : X × X ↦ orbitBesicovitchDist T p.1 p.2) :=
    measurable_orbitBesicovitchDist_uncurry hmp.measurable
  let G : Set (X × X) := { p : X × X | orbitBesicovitchDist T p.1 p.2 < δ }
  have hG_meas : MeasurableSet G := hmeas_orb measurableSet_Iio
  have hG_null : (μ.prod μ) G = 0 := by
    by_contra hne
    have hpos : 0 < (μ.prod μ) G := pos_iff_ne_zero.mpr hne
    rw [Measure.prod_apply hG_meas] at hpos
    have hex_x : ∃ x₀ : X, 0 < μ (Prod.mk x₀ ⁻¹' G) := by
      by_contra! hall
      have h0 : ∀ x : X, μ (Prod.mk x ⁻¹' G) = 0 := fun x ↦ nonpos_iff_eq_zero.mp (hall x)
      simp_rw [h0, lintegral_const, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x₀, hx₀_pos⟩ := hex_x
    let B : Set X := Prod.mk x₀ ⁻¹' G
    have hB_meas : MeasurableSet B := measurable_prodMk_left hG_meas
    obtain ⟨y₁, hy₁, y₂, hy₂, hge⟩ := hsens_B B hB_meas hx₀_pos
    have hlt : orbitBesicovitchDist T y₁ y₂ < ε₀ := by
      calc orbitBesicovitchDist T y₁ y₂
          ≤ orbitBesicovitchDist T y₁ x₀ + orbitBesicovitchDist T x₀ y₂ :=
            orbitBesicovitchDist_triangle T y₁ x₀ y₂
        _ = orbitBesicovitchDist T x₀ y₁ + orbitBesicovitchDist T x₀ y₂ := by
            rw [orbitBesicovitchDist_comm T y₁ x₀]
        _ < δ + δ := add_lt_add hy₁ hy₂
        _ = ε₀ := add_halves ε₀
    exact hlt.not_ge hge
  have hae_orb : ∀ᵐ p ∂(μ.prod μ), δ ≤ orbitBesicovitchDist T p.1 p.2 := by
    rw [ae_iff]
    convert hG_null using 2
    ext p
    simp [G]
  let φ : X × X → ℝ := fun p ↦ dist p.1 p.2
  have hφ_int : Integrable φ (μ.prod μ) :=
    continuous_dist.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have hae_birk :=
    (hmp.prod hmp).ae_tendsto_bochner_birkhoffAverage_condExp hφ_int
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hae_orb, hae_birk] with p hp_ge hp_tend
  have hba_eq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] p.1) (T^[k] p.2)) =
      fun n : ℕ ↦ birkhoffAverage ℝ (Prod.map T T) φ n p := by
    ext n
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Prod.map_iterate, φ]
    rfl
  have hp_ces := hp_tend.congr fun n ↦ (congrFun hba_eq n).symm
  have horb_eq := orbitBesicovitchDist_eq_of_tendsto hp_ces
  rwa [hp_ces.liminf_eq, ← horb_eq]

/-- **Li's almost-everywhere `liminf` characterization of `μ`-mean sensitivity** (ergodic form): if
`μ` is an ergodic Borel probability measure for `T : X → X` on a compact metric space `X` and
`(X, T)` is `μ`-mean sensitive, then there exists `δ > 0` such that `(μ.prod μ)`-almost every pair
`p ∈ X × X` satisfies
`δ ≤ liminf_{n → ∞} (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] p.1) (T^[k] p.2)`. -/
theorem exists_pos_ae_liminf_cesaro_dist_ge_of_ergodic
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Ergodic T μ)
    (hsens : IsMeasureMeanSensitive T μ) :
    ∃ δ > 0, ∀ᵐ p ∂(μ.prod μ),
      δ ≤ Filter.liminf
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] p.1) (T^[k] p.2))
        Filter.atTop :=
  exists_pos_ae_liminf_cesaro_dist_ge_of_isMeasureMeanSensitive hμ.toMeasurePreserving hsens

/-- Specialization of `exists_pos_ae_liminf_cesaro_dist_ge_of_ergodic` to
`μ ∈ ergodicProbMeasures T`. -/
theorem exists_pos_ae_liminf_cesaro_dist_ge_of_mem_ergodicProbMeasures
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : ProbabilityMeasure X} (hμ : μ ∈ ergodicProbMeasures T)
    (hsens : IsMeasureMeanSensitive T (μ : Measure X)) :
    ∃ δ > 0, ∀ᵐ p ∂((μ : Measure X).prod (μ : Measure X)),
      δ ≤ Filter.liminf
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, dist (T^[k] p.1) (T^[k] p.2))
        Filter.atTop :=
  exists_pos_ae_liminf_cesaro_dist_ge_of_ergodic (mem_ergodicProbMeasures_iff.mp hμ) hsens

end MeanSensitiveLiminf

/-! ### 4. Equivalence of Cesàro and Logarithmic Measure-Relative Sensitivity and Equicontinuity -/

section ErgodicEquivalences

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- For any `T`-invariant Borel probability measure `μ` on a compact metric space `X`, `μ`-mean
sensitivity is equivalent to `μ`-logarithmic mean sensitivity. -/
theorem isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_measurePreserving
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ) :
    IsMeasureMeanSensitive T μ ↔ IsMeasureLogMeanSensitive T μ := by
  refine ⟨fun hsens ↦ ?_, IsMeasureLogMeanSensitive.isMeasureMeanSensitive⟩
  obtain ⟨δ, hδ, hae⟩ := exists_pos_ae_liminf_cesaro_dist_ge_of_isMeasureMeanSensitive hmp hsens
  have hae_log : ∀ᵐ p ∂(μ.prod μ), δ ≤ orbitLogMeanDist T p.1 p.2 := by
    filter_upwards [hae] with p hp
    exact hp.trans ((liminf_cesaro_dist_le_liminf_harmonic_dist T p.1 p.2).trans
      (liminf_harmonic_dist_le_orbitLogMeanDist T p.1 p.2))
  refine ⟨δ, hδ, fun B _ hB_pos ↦ ?_⟩
  have hBB_pos : 0 < (μ.prod μ) (B ×ˢ B) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hB_pos.ne' hB_pos.ne'
  have hne : ((B ×ˢ B) ∩ { p : X × X | δ ≤ orbitLogMeanDist T p.1 p.2 }).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : B ×ˢ B ⊆ { p : X × X | ¬ δ ≤ orbitLogMeanDist T p.1 p.2 } := fun p hp hge ↦
      Set.eq_empty_iff_forall_notMem.mp hemp p ⟨hp, hge⟩
    exact hBB_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_log))
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hge⟩ := hne
  exact ⟨x, hx, y, hy, hge⟩

/-- For any ergodic Borel probability measure `μ` on a compact metric space `X`, `(X, T)` is
`μ`-mean sensitive if and only if it is `μ`-logarithmically mean sensitive. -/
theorem isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Ergodic T μ) :
    IsMeasureMeanSensitive T μ ↔ IsMeasureLogMeanSensitive T μ :=
  isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_measurePreserving hμ.toMeasurePreserving

/-- Specialization of `isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic`
to `μ ∈ ergodicProbMeasures T`. -/
theorem isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_mem_ergodicProbMeasures
    {T : X → X} {μ : ProbabilityMeasure X} (hμ : μ ∈ ergodicProbMeasures T) :
    IsMeasureMeanSensitive T (μ : Measure X) ↔
      IsMeasureLogMeanSensitive T (μ : Measure X) :=
  isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic
    (mem_ergodicProbMeasures_iff.mp hμ)

/-- For any ergodic Borel probability measure `μ` on a compact metric space `X`, `(X, T)` is
`μ`-mean equicontinuous if and only if it is `μ`-logarithmically mean equicontinuous. -/
theorem isMeasureMeanEquicontinuous_iff_isMeasureLogMeanEquicontinuous_of_ergodic
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Ergodic T μ) :
    IsMeasureMeanEquicontinuous T μ ↔ IsMeasureLogMeanEquicontinuous T μ := by
  refine ⟨IsMeasureMeanEquicontinuous.isMeasureLogMeanEquicontinuous, fun hlog ↦ ?_⟩
  rcases isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_ergodic hμ with heq | hsens
  · exact heq
  · exact False.elim (hlog.not_isMeasureLogMeanSensitive
      ((isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic hμ).mp hsens))

/-- Specialization of
`isMeasureMeanEquicontinuous_iff_isMeasureLogMeanEquicontinuous_of_ergodic` to
`μ ∈ ergodicProbMeasures T`. -/
theorem isMeasureMeanEquicontinuous_iff_logMean_of_mem_ergodicProbMeasures
    {T : X → X} {μ : ProbabilityMeasure X} (hμ : μ ∈ ergodicProbMeasures T) :
    IsMeasureMeanEquicontinuous T (μ : Measure X) ↔
      IsMeasureLogMeanEquicontinuous T (μ : Measure X) :=
  isMeasureMeanEquicontinuous_iff_isMeasureLogMeanEquicontinuous_of_ergodic
    (mem_ergodicProbMeasures_iff.mp hμ)

/-- **Logarithmic ergodic dichotomy**: for any ergodic Borel probability measure `μ` on a compact
metric space `X`, `(X, T)` is either `μ`-logarithmically mean equicontinuous or
`μ`-logarithmically mean sensitive. -/
theorem isMeasureLogMeanEquicontinuous_or_isMeasureLogMeanSensitive_of_ergodic
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Ergodic T μ) :
    IsMeasureLogMeanEquicontinuous T μ ∨ IsMeasureLogMeanSensitive T μ := by
  rcases isMeasureMeanEquicontinuous_or_isMeasureMeanSensitive_of_ergodic hμ with heq | hsens
  · exact Or.inl heq.isMeasureLogMeanEquicontinuous
  · exact Or.inr ((isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic hμ).mp hsens)

/-- Specialization of
`isMeasureLogMeanEquicontinuous_or_isMeasureLogMeanSensitive_of_ergodic` to
`μ ∈ ergodicProbMeasures T`. -/
theorem isMeasureLogMeanEquicontinuous_or_sensitive_of_mem_ergodicProbMeasures
    {T : X → X} {μ : ProbabilityMeasure X} (hμ : μ ∈ ergodicProbMeasures T) :
    IsMeasureLogMeanEquicontinuous T (μ : Measure X) ∨
      IsMeasureLogMeanSensitive T (μ : Measure X) :=
  isMeasureLogMeanEquicontinuous_or_isMeasureLogMeanSensitive_of_ergodic
    (mem_ergodicProbMeasures_iff.mp hμ)

end ErgodicEquivalences

/-! ### 5. Weak-Mixing Sensitivity and Concrete `[Nontrivial]` Separation Witnesses -/

section WeakMixingAndWitnesses

/-- Every weakly mixing transformation on a compact metric Borel probability space `(X, μ)` whose
measure is not `{0, 1}`-trivial (`∃ A, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0`) is `μ`-mean
sensitive. -/
theorem IsWeaklyMixing.isMeasureMeanSensitive_of_exists_measurableSet
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hwm : IsWeaklyMixing T μ)
    (hnondeg : ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) :
    IsMeasureMeanSensitive T μ := by
  obtain ⟨A, hA_meas, hA_ne, hAc_ne⟩ := hnondeg
  have hTT : Ergodic (Prod.map T T) (μ.prod μ) :=
    hwm.measurePreserving.isWeaklyMixing_iff_ergodic_prod_self.mp hwm
  let φ : X × X → ℝ := fun p ↦ dist p.1 p.2
  have hφ_int : Integrable φ (μ.prod μ) :=
    continuous_dist.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  let c : ℝ := ∫ p, φ p ∂(μ.prod μ)
  have hc_nonneg : 0 ≤ c := integral_nonneg fun _ ↦ dist_nonneg
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne hc_nonneg fun hc0 ↦ ?_
    have hae_zero : ∀ᵐ p ∂(μ.prod μ), φ p = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ dist_nonneg) hφ_int).mp hc0.symm
    have hsub : A ×ˢ Aᶜ ⊆ { p : X × X | φ p ≠ 0 } := fun p ⟨hp1, hp2⟩ h0 ↦
      hp2 (dist_eq_zero.mp h0 ▸ hp1)
    have hprod_zero : (μ.prod μ) (A ×ˢ Aᶜ) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae_zero)
    rw [Measure.prod_prod, mul_eq_zero] at hprod_zero
    exact hprod_zero.elim hA_ne hAc_ne
  have hae_tend := hTT.ae_tendsto_bochner_birkhoffAverage_integral hφ_int
  have hae_eq : ∀ᵐ p ∂(μ.prod μ), orbitBesicovitchDist T p.1 p.2 = c := by
    filter_upwards [hae_tend] with p hp
    refine orbitBesicovitchDist_eq_of_tendsto (hp.congr fun n ↦ ?_)
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Prod.map_iterate, φ]
    rfl
  refine ⟨c, hc_pos, fun B _ hB_pos ↦ ?_⟩
  have hBB_pos : 0 < (μ.prod μ) (B ×ˢ B) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hB_pos.ne' hB_pos.ne'
  have hne : ((B ×ˢ B) ∩ { p : X × X | orbitBesicovitchDist T p.1 p.2 = c }).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : B ×ˢ B ⊆ { p : X × X | orbitBesicovitchDist T p.1 p.2 ≠ c } := fun p hp heq ↦
      Set.eq_empty_iff_forall_notMem.mp hemp p ⟨hp, heq⟩
    exact hBB_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_eq))
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, heq⟩ := hne
  exact ⟨x, hx, y, hy, heq.symm.le⟩

/-- Every weakly mixing transformation on a compact metric Borel probability space `(X, μ)` whose
measure is not `{0, 1}`-trivial is `μ`-logarithmically mean sensitive. -/
theorem IsWeaklyMixing.isMeasureLogMeanSensitive_of_exists_measurableSet
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hwm : IsWeaklyMixing T μ)
    (hnondeg : ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) :
    IsMeasureLogMeanSensitive T μ :=
  (isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic hwm.ergodic).mp
    (IsWeaklyMixing.isMeasureMeanSensitive_of_exists_measurableSet hwm hnondeg)

private lemma nontrivial_addCircle_unit : Nontrivial (AddCircle (1 : ℝ)) := by
  refine ⟨0, ↑((1 : ℝ) / 2), fun h ↦ ?_⟩
  have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h.symm) (by norm_num)

/-- **Irrational circle rotation witness**: for any irrational `r : ℝ`, left rotation by
`(↑r : AddCircle (1 : ℝ))` on the nontrivial compact metric Borel space `AddCircle (1 : ℝ)` with
normalized Haar probability measure `AddCircle.haarAddCircle` is continuous, ergodic, `μ`-mean
equicontinuous, and `μ`-logarithmically mean equicontinuous, and is neither `μ`-mean sensitive nor
`μ`-logarithmically mean sensitive. -/
theorem isMeasureMeanEquicontinuous_addCircle_irrational_add_left {r : ℝ} (hr : Irrational r) :
    Nontrivial (AddCircle (1 : ℝ)) ∧
      Continuous ((↑r : AddCircle (1 : ℝ)) + ·) ∧
      Ergodic ((↑r : AddCircle (1 : ℝ)) + ·)
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) ∧
      IsMeasureMeanEquicontinuous ((↑r : AddCircle (1 : ℝ)) + ·)
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) ∧
      IsMeasureLogMeanEquicontinuous ((↑r : AddCircle (1 : ℝ)) + ·)
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) ∧
      ¬ IsMeasureMeanSensitive ((↑r : AddCircle (1 : ℝ)) + ·)
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) ∧
      ¬ IsMeasureLogMeanSensitive ((↑r : AddCircle (1 : ℝ)) + ·)
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) := by
  let a : AddCircle (1 : ℝ) := ↑r
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  have ha_ord : addOrderOf a = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hr
  have herg : Ergodic (a + ·) μ := AddCircle.ergodic_add_left_haarAddCircle.mpr ha_ord
  have hiso : Isometry (a + ·) := Isometry.of_dist_eq fun x y ↦ dist_add_left a x y
  have hmeq : IsMeasureMeanEquicontinuous (a + ·) μ := Isometry.isMeasureMeanEquicontinuous hiso μ
  have hlmeq : IsMeasureLogMeanEquicontinuous (a + ·) μ := hmeq.isMeasureLogMeanEquicontinuous
  exact ⟨nontrivial_addCircle_unit, continuous_const_add a, herg, hmeq, hlmeq,
    hmeq.not_isMeasureMeanSensitive, hlmeq.not_isMeasureLogMeanSensitive⟩

section TwoSidedBernoulliWitness

attribute [local instance] twoSidedShiftMetricSpace

/-- **Two-sided fair Bernoulli shift witness**: on `ℤ → Bool` equipped with
`Dynamics.twoSidedShiftMetricSpace Bool` and the product fair-coin probability measure
`Measure.infinitePi (fun _ : ℤ ↦ MeasureTheory.uniformBoolMeasure)`, the two-sided shift
`MeasureTheory.coordShift (α := Bool) (· + (1 : ℤ))` is continuous, ergodic, `μ`-mean sensitive,
and `μ`-logarithmically mean sensitive, and is neither `μ`-mean equicontinuous nor
`μ`-logarithmically mean equicontinuous. -/
theorem isMeasureMeanSensitive_twoSidedBernoulliShift_bool :
    Nontrivial (ℤ → Bool) ∧
      CompactSpace (ℤ → Bool) ∧
      BorelSpace (ℤ → Bool) ∧
      Continuous (coordShift (α := Bool) (· + (1 : ℤ))) ∧
      Ergodic (coordShift (α := Bool) (· + (1 : ℤ)))
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) ∧
      IsMeasureMeanSensitive (coordShift (α := Bool) (· + (1 : ℤ)))
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) ∧
      IsMeasureLogMeanSensitive (coordShift (α := Bool) (· + (1 : ℤ)))
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) ∧
      ¬ IsMeasureMeanEquicontinuous (coordShift (α := Bool) (· + (1 : ℤ)))
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) ∧
      ¬ IsMeasureLogMeanEquicontinuous (coordShift (α := Bool) (· + (1 : ℤ)))
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) := by
  let T : (ℤ → Bool) → (ℤ → Bool) := coordShift (α := Bool) (· + (1 : ℤ))
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  have hT_cont : Continuous T :=
    continuous_pi fun k ↦ by simpa only [T, coordShift_apply] using continuous_apply (k + 1)
  have hbern : IsBernoulli T μ := isBernoulli_coordShift_add_one uniformBoolMeasure
  have hnondeg : ∃ A : Set (ℤ → Bool), MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0 := by
    let A : Set (ℤ → Bool) := (fun ω : ℤ → Bool ↦ ω 0) ⁻¹' {true}
    have hA_meas : MeasurableSet A := measurable_pi_apply 0 (measurableSet_singleton true)
    have hμA : μ A = (2 : ℝ≥0∞)⁻¹ := by
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
        Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
    have hμAc : μ Aᶜ = (2 : ℝ≥0∞)⁻¹ := by
      have hcompl : Aᶜ = (fun ω : ℤ → Bool ↦ ω 0) ⁻¹' {false} := by
        ext ω; dsimp only [A]; cases ω 0 <;> simp
      rw [hcompl, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false),
        Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
    exact ⟨A, hA_meas, by rw [hμA]; norm_num, by rw [hμAc]; norm_num⟩
  have hsens : IsMeasureMeanSensitive T μ :=
    IsWeaklyMixing.isMeasureMeanSensitive_of_exists_measurableSet hbern.isWeaklyMixing hnondeg
  have hlsens : IsMeasureLogMeanSensitive T μ :=
    (isMeasureMeanSensitive_iff_isMeasureLogMeanSensitive_of_ergodic hbern.ergodic).mp hsens
  exact ⟨inferInstance, inferInstance, inferInstance, hT_cont, hbern.ergodic, hsens, hlsens,
    hsens.not_isMeasureMeanEquicontinuous, hlsens.not_isMeasureLogMeanEquicontinuous⟩

end TwoSidedBernoulliWitness

/-- There exists a `[Nontrivial]` compact metric Borel ergodic probability system that is both
`μ`-mean equicontinuous and `μ`-logarithmically mean equicontinuous (and neither `μ`-mean sensitive
nor `μ`-logarithmically mean sensitive). -/
theorem exists_nontrivial_ergodic_isMeasureMeanEquicontinuous :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : Nontrivial X) (T : X → X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ),
      Continuous T ∧ Ergodic T μ ∧
        IsMeasureMeanEquicontinuous T μ ∧ IsMeasureLogMeanEquicontinuous T μ ∧
        ¬ IsMeasureMeanSensitive T μ ∧ ¬ IsMeasureLogMeanSensitive T μ := by
  obtain ⟨hnt, hcont, herg, hmeq, hlmeq, hnsens, hnlsens⟩ :=
    isMeasureMeanEquicontinuous_addCircle_irrational_add_left irrational_sqrt_two
  exact ⟨AddCircle (1 : ℝ), inferInstance, inferInstance, inferInstance, inferInstance, hnt,
    ((↑(Real.sqrt 2) : AddCircle (1 : ℝ)) + ·), AddCircle.haarAddCircle, inferInstance,
    hcont, herg, hmeq, hlmeq, hnsens, hnlsens⟩

/-- There exists a `[Nontrivial]` compact metric Borel ergodic probability system that is both
`μ`-mean sensitive and `μ`-logarithmically mean sensitive (and neither `μ`-mean equicontinuous nor
`μ`-logarithmically mean equicontinuous). -/
theorem exists_nontrivial_ergodic_isMeasureMeanSensitive :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : Nontrivial X) (T : X → X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ),
      Continuous T ∧ Ergodic T μ ∧
        IsMeasureMeanSensitive T μ ∧ IsMeasureLogMeanSensitive T μ ∧
        ¬ IsMeasureMeanEquicontinuous T μ ∧ ¬ IsMeasureLogMeanEquicontinuous T μ := by
  obtain ⟨hnt, hcomp, hbor, hcont, herg, hsens, hlsens, hnmeq, hnlmeq⟩ :=
    isMeasureMeanSensitive_twoSidedBernoulliShift_bool
  exact ⟨ℤ → Bool, twoSidedShiftMetricSpace Bool, hcomp, inferInstance, hbor, hnt,
    coordShift (α := Bool) (· + (1 : ℤ)), Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure,
    inferInstance, hcont, herg, hsens, hlsens, hnmeq, hnlmeq⟩

end WeakMixingAndWitnesses

end Papers.arxiv_2502_04610

end
